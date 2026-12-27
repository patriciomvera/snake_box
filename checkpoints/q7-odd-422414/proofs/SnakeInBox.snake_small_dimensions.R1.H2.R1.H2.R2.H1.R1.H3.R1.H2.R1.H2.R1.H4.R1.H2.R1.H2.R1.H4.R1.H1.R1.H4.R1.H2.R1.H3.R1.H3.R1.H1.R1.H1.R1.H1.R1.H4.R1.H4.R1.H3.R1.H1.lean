import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369420854) (lf 90119) (lf 90119)) (lf 3288719377) (lf 133604958691475) (lf 8658067569)) (node (node (lf 44531361898509) (lf 16643981413) (lf 44531361898509) (lf 44531361898509)) (lf 828762948696850582) (lf 1117012018962530504) (lf 3547567)) (node (lf 981886983751221386) (lf 630857) (lf 127558852591782) (lf 3359091)) (node (lf 11879653543) (lf 7315497035) (lf 1085497268139327664) (lf 1015832))) (node (node (node (lf 10134610055) (lf 133053390143546) (lf 10134610055) (lf 10134610055)) (lf 63225610018867) (lf 102762974726248130400632852) (lf 3383707)) (node (node (lf 14161191059) (lf 136355683172466) (lf 14161191059) (lf 14161191059)) (lf 136901614297257) (lf 14698504347) (lf 3539279)) (node (lf 1400995) (lf 56630687883271) (lf 132506789404841) (lf 3375485)) (node (lf 90068884478223274941366282) (lf 52232104534087) (lf 133605898215603) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 15369617486) (lf 5033517067) (lf 5033517067)) (lf 6863008549520194945170) (lf 52232775720983) (lf 3424553)) (node (lf 1237015) (lf 12550824091) (lf 1810641) (lf 3473755)) (node (lf 30239724216359) (lf 5436416071) (lf 1630362445917274154) (lf 11677319184)) (node (lf 7315365933) (lf 1712209) (lf 136905641074869) (lf 15435874339))) (node (node (node (lf 13691363466) (lf 14630559834) (lf 13691363466) (lf 13691363466)) (lf 12685058197) (lf 118211594469526) (lf 3424567)) (node (lf 48929945329673) (lf 12685099188) (lf 1908965) (lf 3309929)) (node (lf 127005875364007) (lf 50033081294923) (lf 130307430383788) (lf 286744)) (node (lf 1360113478899417126) (lf 1728595) (lf 136905573990584) (lf 117659421818926)))) (node (node (node (node (lf 1138823) (lf 133053121708086) (lf 1138823) (lf 1138823)) (lf 7583703085) (lf 1089990970954121427) (lf 1056881)) (node (node (lf 10035389090457605750796) (lf 15435907174) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3825655861) (lf 12765570287955625001034) (lf 3260741)) (node (lf 10478164998020038606860) (lf 1876169) (lf 62129454243913) (lf 3277173)) (node (lf 11879653513) (lf 7315496973) (lf 64329148424243) (lf 12482723868))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 14295916693) (lf 3375389)) (node (lf 12013756563) (lf 136351858458792) (lf 68725718605901) (lf 3293523)) (node (lf 10773348927599370633250) (lf 127007486189767) (lf 136905372803241) (lf 3473789)) (node (lf 102816082649227) (lf 12322848423588720623630) (lf 66528306159701) (lf 12482723875))) (node (node (node (lf 10403045515) (lf 133054732320846) (lf 10403045515) (lf 10403045515)) (lf 3825639475) (lf 12617996333166656897046) (lf 3391789)) (node (lf 47830433718279) (lf 4094124085) (lf 63229100089443) (lf 3342687)) (node (lf 30239724199943) (lf 7047094345) (lf 62129722712141) (lf 13825064976)) (node (lf 12684992683) (lf 62127843434513) (lf 2039929) (lf 16107044899))) (node (node (node (lf 43431850270731) (lf 131956025983066) (lf 43431850270731) (lf 43431850270731)) (lf 31339772796967) (lf 66526426882121) (lf 3359035)) (node (lf 10330573028832560971784) (lf 175925887434800) (lf 57731273482311) (lf 3457387)) (node (lf 8486285992611741450374) (lf 58829979607051) (lf 62129454063665) (lf 12482723864)) (node (lf 97318524510375) (lf 63228026216531) (lf 1794235) (lf 126455514972206)))) (node (node (node (node (lf 1335435) (lf 113262180548666) (lf 1335435) (lf 1335435)) (lf 132503030849709) (lf 1089990970954113170) (lf 3293443)) (node (node (lf 1812127763) (lf 15436054630) (lf 1812127763) (lf 1812127763)) (lf 66524279136281) (lf 12765570287405265141786) (lf 3490121)) (node (lf 1237135) (lf 125358554317000) (lf 66528037642313) (lf 3375481)) (node (lf 32438747504683) (lf 13758980237) (lf 1666395641519685682) (lf 14630469660))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3195173)) (node (lf 1220629) (lf 32439015923739) (lf 14832853205) (lf 3408215)) (node (lf 1417385) (lf 118211393151111) (lf 8855486620552901755048) (lf 3408255)) (node (lf 837765199679471754) (lf 114912858300559) (lf 68727597867093) (lf 13825064995))) (node (node (node (lf 13624369291) (lf 14362124374) (lf 13624369291) (lf 13624369291)) (lf 93091568025198314593337364) (lf 119311441748167) (lf 3457327)) (node (lf 118209782145171) (lf 68723570860085) (lf 126459139874978) (lf 3342691)) (node (lf 88858040197222780681601030) (lf 14027399367) (lf 68727060930637) (lf 1875984)) (node (lf 15906250925) (lf 14027448525) (lf 13872528070710125199416) (lf 16643981347))) (node (node (node (lf 11745222795) (lf 15435874405) (lf 11745222795) (lf 11745222795)) (lf 1396146124410372118) (lf 66526426767385) (lf 3522875)) (node (lf 32437539397643) (lf 175930450837552) (lf 1612345848116068390) (lf 3342701)) (node (lf 3288670247) (lf 120410282221707) (lf 13577380161131920359472) (lf 14630469656)) (node (lf 792729753094504590) (lf 102157552558725185994768402) (lf 68726792364093) (lf 136351119769646)))) (node (node (node (node (lf 1543626759) (lf 15369453626) (lf 1543626759) (lf 1543626759)) (lf 131953275027624) (lf 6241853525) (lf 3449251)) (node (node (lf 5570256915) (lf 1015914) (lf 5570256915) (lf 5570256915)) (lf 8120639529) (lf 14832853195) (lf 3408207)) (node (lf 352291) (lf 43435608825863) (lf 108807751456828358694338600) (lf 3473785)) (node (lf 58827831894059) (lf 14832738445) (lf 16443662515) (lf 16107044892))) (node (node (node (lf 1138699) (lf 1015875) (lf 1138699) (lf 1138699)) (lf 102816485367955) (lf 1761367) (lf 3326245)) (node (lf 46731190542357) (lf 12685107379) (lf 6376087631) (lf 3539287)) (node (lf 1876141) (lf 963883583378350214) (lf 59930564976683) (lf 3539327)) (node (lf 3020251149) (lf 936862535504150670) (lf 112434676557187076642734132) (lf 14630469667))) (node (node (node (lf 15944059559947) (lf 131955757547606) (lf 15944059559947) (lf 15944059559947)) (lf 16443154611) (lf 118761685926086) (lf 3326259)) (node (lf 118209782145159) (lf 8389107765) (lf 860261) (lf 3457383)) (node (lf 127005338443943) (lf 15638077641) (lf 110016824881924623227781164) (lf 16241278992)) (node (lf 1433647) (lf 16174948559) (lf 136905641107641) (lf 100067235512366))) (node (node (node (lf 13892706439) (lf 16107044965) (lf 13892706439) (lf 13892706439)) (lf 100617327796375) (lf 16711885015) (lf 3440961)) (node (lf 14698111123) (lf 680003) (lf 128108608413863) (lf 3441009)) (node (lf 7046832169) (lf 119860459298954) (lf 132506990739664) (lf 868376)) (node (lf 96218677297294) (lf 133605092925651) (lf 14020102025498287898684) (lf 113261912113206))))) (node (node (node (node (node (lf 548871) (lf 126456051843126) (lf 548871) (lf 548871)) (lf 7583703087) (lf 133605361377491) (lf 1056893)) (node (node (lf 44531361898505) (lf 16644874360) (lf 44531361898505) (lf 44531361898505)) (lf 101167352037526) (lf 1794139) (lf 3178821)) (node (lf 51129237069845) (lf 11953940565911115726914) (lf 127008761233574) (lf 3391859)) (node (lf 12416524455) (lf 6241787981) (lf 1990771) (lf 1335324))) (node (node (node (lf 11208351879) (lf 136351925076026) (lf 11208351879) (lf 11208351879)) (lf 32439150206995) (lf 14564368595) (lf 3457297)) (node (node (lf 10403111059) (lf 16241361010) (lf 10403111059) (lf 10403111059)) (lf 101717040857256) (lf 990912328639266970) (lf 3211601)) (node (lf 1466531) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3391869)) (node (lf 102816082665643) (lf 43435743043599) (lf 1099011914909499570) (lf 11678277678))) (node (node (node (lf 9597722763) (lf 126457662455886) (lf 9597722763) (lf 9597722763)) (lf 8929043885775664726162) (lf 52232641470535) (lf 3162411)) (node (lf 30238247673875) (lf 12550758555) (lf 1777873) (lf 3490139)) (node (lf 56628003282983) (lf 5973286983) (lf 1630361895557480490) (lf 12214255632)) (node (lf 7315234829) (lf 62127843434573) (lf 1117027414004498644) (lf 15436374118))) (node (node (node (lf 13691617421) (lf 15369715802) (lf 13691617421) (lf 13691617421)) (lf 16443220149) (lf 1777753) (lf 3473719)) (node (lf 10330428896601853558792) (lf 12685099180) (lf 1941733) (lf 3342697)) (node (lf 127005338427527) (lf 58829979639883) (lf 1974385) (lf 1335320)) (node (lf 1360113478899417102) (lf 50033618231379) (lf 136904768684216) (lf 119858445107246)))) (node (node (node (node (lf 1204359) (lf 136351656640566) (lf 1204359) (lf 1204359)) (lf 3288670225) (lf 981902380739747986) (lf 3162371)) (node (node (lf 10035389090457605750792) (lf 131956831289446) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3825655849) (lf 12765570287955625000986) (lf 3293509)) (node (lf 10478164998020038557708) (lf 1745101) (lf 62129454243881) (lf 3309941)) (node (lf 15637815465) (lf 14027432139) (lf 63228563054643) (lf 548892))) (node (node (node (lf 13356032135) (lf 14630469699) (lf 13356032135) (lf 13356032135)) (lf 63225610002451) (lf 14832836821) (lf 3391773)) (node (lf 14161240211) (lf 1531963) (lf 68725718605853) (lf 3342675)) (node (lf 1384611) (lf 113812943986823) (lf 136904835670185) (lf 3539325)) (node (lf 837765199746654370) (lf 12322848423588720590862) (lf 66528306159669) (lf 12483584058))) (node (node (node (lf 11476787339) (lf 136353267253326) (lf 11476787339) (lf 11476787339)) (lf 7852171315) (lf 12617969311018801217558) (lf 3359023)) (node (lf 47832447000599) (lf 4094124077) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 56628540203047) (lf 7047159881) (lf 62129722712109) (lf 14362001424)) (node (lf 15906218155) (lf 62127843418129) (lf 66528306077785) (lf 16107462768))) (node (node (node (lf 25839664226311) (lf 133055537627226) (lf 25839664226311) (lf 25839664226311)) (lf 1396146674501828646) (lf 48934106505241) (lf 3391803)) (node (lf 1269787) (lf 1441222253529727024) (lf 57731273252903) (lf 3506539)) (node (lf 8486322021408760414342) (lf 99739700883462732043010058) (lf 13577380161132188991568) (lf 548888)) (node (lf 97318524510351) (lf 50033618214931) (lf 16242131130) (lf 11677810734)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 1744981) (lf 3326211)) (node (node (lf 3422740499) (lf 16107044970) (lf 3422740499) (lf 3422740499)) (lf 3825639449) (lf 121510733439179) (lf 3260747)) (node (lf 10403111055) (lf 1630279) (lf 66528037642281) (lf 3408249)) (node (lf 58827026571307) (lf 14832771277) (lf 1666395090623021106) (lf 1875996))) (node (node (node (lf 40133852274697) (lf 868419) (lf 40133852274697) (lf 40133852274697)) (lf 102816619602099) (lf 14832803989) (lf 3227941)) (node (lf 15944596496403) (lf 1414163272303001642) (lf 14832853197) (lf 3424599)) (node (lf 1482921) (lf 127007486173319) (lf 9150634525732254580904) (lf 3441023)) (node (lf 1417261) (lf 114912858267791) (lf 68727597867061) (lf 13825761358))) (node (node (node (lf 13624500363) (lf 15369683030) (lf 13624500363) (lf 13624500363)) (lf 12416622771) (lf 119311441748119) (lf 3522863)) (node (lf 12282159239) (lf 68723570860077) (lf 133056209641634) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 14564270279) (lf 68727060930605) (lf 15435874320)) (node (lf 15906349229) (lf 132505178595533) (lf 13872528070710125068344) (lf 16644333688))) (node (node (node (lf 13892706443) (lf 15436914790) (lf 13892706443) (lf 13892706443)) (lf 101717107957927) (lf 14564384981) (lf 3350935)) (node (lf 50029725442059) (lf 1441222253529727024) (lf 1612345298024710182) (lf 3285391)) (node (lf 3825541159) (lf 120410416439435) (lf 132507057856721) (lf 827416)) (node (lf 96768768688294) (lf 102158438002440724053245970) (lf 14020102025498824900700) (lf 11677958190)))) (node (node (node (node (lf 2617368583) (lf 126456320278586) (lf 2617368583) (lf 2617368583)) (lf 131953275011240) (lf 5973385237) (lf 3482023)) (node (node (lf 5570453523) (lf 133057014022256) (lf 5570453523) (lf 5570453523)) (lf 8120639513) (lf 121510733373595) (lf 3440975)) (node (lf 417827) (lf 56630687948871) (lf 108807751488355205353373736) (lf 3539321)) (node (lf 58827026554891) (lf 8707854109071898132620) (lf 16309313747) (lf 16241279004))) (node (node (node (lf 1812062219) (lf 117661569302606) (lf 1812062219) (lf 1812062219)) (lf 102816619585683) (lf 52232775721043) (lf 3162407)) (node (lf 12080816274) (lf 12685107371) (lf 6376054863) (lf 3359067)) (node (lf 1876149) (lf 1035941177416278150) (lf 58830516477995) (lf 196624)) (node (lf 7315234859) (lf 114363102478478) (lf 136905641320661) (lf 14631067738))) (node (node (node (lf 24740957921293) (lf 133055269191766) (lf 24740957921293) (lf 24740957921293)) (lf 12685090997) (lf 972895731106496662) (lf 3391797)) (node (lf 963870385950048390) (lf 4094009373) (lf 893029) (lf 3506535)) (node (lf 100616656707719) (lf 15638143177) (lf 132507057627309) (lf 16643981328)) (node (lf 26941189349415) (lf 16174948557) (lf 136904835801273) (lf 102266258800686))) (node (node (node (lf 113811198697607) (lf 16108003440) (lf 113811198697607) (lf 113811198697607)) (lf 828762948696850582) (lf 136903762043081) (lf 3473729)) (node (lf 12550627467) (lf 811075) (lf 127558852821190) (lf 3457393)) (node (lf 7046897705) (lf 1679437) (lf 132506990739632) (lf 16107044888)) (node (lf 1450033) (lf 118211795902611) (lf 1056863) (lf 117659958689846))))) (node (node (node (node (node (lf 548875) (lf 12214681654) (lf 548875) (lf 548875)) (lf 62125695688721) (lf 120410953375891) (lf 8658034801)) (node (node (lf 44531361882121) (lf 1015909) (lf 44531361882121) (lf 44531361882121)) (lf 100617260679318) (lf 52233044189267) (lf 3195205)) (node (lf 51129237020685) (lf 1679561) (lf 1908841) (lf 3424627)) (node (lf 15637749927) (lf 7315529805) (lf 64329148555347) (lf 11677319196))) (node (node (node (lf 13355835527) (lf 12483264570) (lf 13355835527) (lf 13355835527)) (lf 63225878454323) (lf 14832804051) (lf 3424537)) (node (node (lf 12013723795) (lf 16644014200) (lf 12013723795) (lf 12013723795)) (lf 136351858475188) (lf 1810525) (lf 3162451)) (node (lf 1859747) (lf 98531217821732469624815622) (lf 136904835915945) (lf 3416479)) (node (lf 96218878664843) (lf 12322848423588720623686) (lf 2007157) (lf 12214255651))) (node (node (node (lf 10403029131) (lf 13825294414) (lf 10403029131) (lf 10403029131)) (lf 8929061900174174208146) (lf 52232641470487) (lf 3244331)) (node (lf 47830433718291) (lf 846779546229620890) (lf 14765719760) (lf 3539291)) (node (lf 30239321546759) (lf 7047028807) (lf 1941613) (lf 12482723856)) (node (lf 90673421238059478307651596) (lf 62127843434569) (lf 1103514964915290292) (lf 868387))) (node (node (node (lf 1171471) (lf 126458467762266) (lf 1171471) (lf 1171471)) (lf 9002857885867424759956) (lf 66526426882133) (lf 3506487)) (node (lf 10330573028832560988180) (lf 12685050028) (lf 2007269) (lf 3359083)) (node (lf 127005875298439) (lf 50033081278475) (lf 62129722695729) (lf 11677319192)) (node (lf 1360113478899384334) (lf 63227757764691) (lf 1990875) (lf 11677769774)))) (node (node (node (node (lf 1335431) (lf 12214829110) (lf 1335431) (lf 1335431)) (lf 7583703081) (lf 1089988771796639890) (lf 3187075)) (node (node (lf 10035389090457605734408) (lf 133056342933606) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3825655833) (lf 12765570287955624935450) (lf 3342661)) (node (lf 1269911) (lf 1876173) (lf 66527500755017) (lf 3342709)) (node (lf 15637881001) (lf 14832738507) (lf 1666395641519816786) (lf 13825064988))) (node (node (node (lf 7305658333200028598407) (lf 827459) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225878437907) (lf 16443449557) (lf 3522845)) (node (lf 14161436819) (lf 33539064487979) (lf 68725718556701) (lf 3391829)) (node (lf 1417379) (lf 127008023060679) (lf 9150666052579048063176) (lf 3359103)) (node (lf 783720904639398026) (lf 12322848423038629232654) (lf 68727329415253) (lf 548899))) (node (node (node (lf 13624270987) (lf 13825441870) (lf 13624270987) (lf 13624270987)) (lf 4094107701) (lf 12617996333166656798742) (lf 3408175)) (node (lf 12282159251) (lf 4094124061) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 56628003266567) (lf 7047028745) (lf 68726792478797) (lf 14630469648)) (node (lf 12685025453) (lf 62127843385361) (lf 66527500640313) (lf 16241279011))) (node (node (node (lf 43431850270727) (lf 136354072559706) (lf 43431850270727) (lf 43431850270727)) (lf 1396146674501828630) (lf 66526426882073) (lf 3473723)) (node (lf 32437539397651) (lf 175930450870328) (lf 1612345848116297798) (lf 3178861)) (node (lf 8486322024707295297670) (lf 120410416455883) (lf 13577380161132188991536) (lf 13825064984)) (node (lf 97318524477583) (lf 63227757748243) (lf 68727329366109) (lf 131953073193006)))) (node (node (node (node (lf 89070240874630) (lf 119859250413626) (lf 89070240874630) (lf 89070240874630)) (lf 97318457409704) (lf 6241820755) (lf 3350935)) (node (node (lf 5570224147) (lf 16241279082) (lf 5570224147) (lf 5570224147)) (lf 8120639541) (lf 14832853203) (lf 3342667)) (node (lf 10335993998) (lf 47834058006599) (lf 62129453998121) (lf 3424633)) (node (lf 58827831877675) (lf 15906513101) (lf 16443662563) (lf 15435874332))) (node (node (node (lf 11275411590) (lf 16107044931) (lf 11275411590) (lf 11275411590)) (lf 100617462112403) (lf 16443416725) (lf 3260709)) (node (lf 46732801122323) (lf 1414163272303001626) (lf 121510666338508) (lf 3473751)) (node (lf 1876137) (lf 127008023044231) (lf 9150666052578913616040) (lf 3473791)) (node (lf 3288703019) (lf 113813078204559) (lf 66528305913909) (lf 14362001443))) (node (node (node (lf 7453250302387237781643) (lf 126458199326806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685058227) (lf 119311441649815) (lf 3162419)) (node (lf 14429642887) (lf 68723570860061) (lf 1876069) (lf 3408231)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 62129722466349) (lf 868368)) (node (lf 15906218125) (lf 14027448521) (lf 13872528070709319761976) (lf 1015843))) (node (node (node (lf 113811198697611) (lf 868453) (lf 113811198697611) (lf 113811198697611)) (lf 101717107957911) (lf 136903762043093) (lf 3375425)) (node (lf 50031738724379) (lf 581699) (lf 128108608643271) (lf 3375473)) (node (lf 7046766631) (lf 119860593524939) (lf 132507057856689) (lf 1875992)) (node (lf 96768768688270) (lf 102158438020455122562727954) (lf 14020102025498824900668) (lf 102266795671606)))) (node (node (node (node (lf 2617434119) (lf 12483117114) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 7852499029) (lf 3514795)) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (lf 66524279021593) (lf 14698569931) (lf 3457359)) (node (lf 811043) (lf 47834057990151) (lf 136905372803303) (lf 3187075)) (node (lf 58827831861259) (lf 1695823) (lf 16309313715) (lf 16643981340))) (node (node (node (lf 2885804043) (lf 119860592590926) (lf 2885804043) (lf 2885804043)) (lf 133603213631667) (lf 48934106587207) (lf 3211559)) (node (lf 14228299922) (lf 102816351084699) (lf 1576312102422495310) (lf 3391835)) (node (lf 1026919682631073954) (lf 1035945575462789254) (lf 1630362445917470794) (lf 229392)) (node (lf 4094042157) (lf 114363102445710) (lf 136905641320629) (lf 1335397))) (node (node (node (lf 42333143965709) (lf 136353804124246) (lf 42333143965709) (lf 42333143965709)) (lf 12416622741) (lf 118761685926038) (lf 3359031)) (node (lf 48929945346069) (lf 8389107757) (lf 958565) (lf 3539303)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 131957302001868) (lf 1015824)) (node (lf 26941189349391) (lf 16174948553) (lf 136905574121688) (lf 11677491246))) (node (node (node (lf 13892968591) (lf 16241279077) (lf 13892968591) (lf 13892968591)) (lf 101167352135846) (lf 16711885013) (lf 3506497)) (node (lf 14698111115) (lf 598083) (lf 127558852821158) (lf 3482023)) (node (lf 7046766601) (lf 5436448843) (lf 132506990543024) (lf 16241279000)) (node (lf 3288719405) (lf 133605361361107) (lf 25636634718) (lf 119858981978166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953610063926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288702993) (lf 133605092909203) (lf 1056889)) (node (node (lf 10035244958226898321416) (lf 1876092) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1515577) (lf 51133398278219) (lf 3227973)) (node (lf 10478164998020038606868) (lf 1745097) (lf 66528037642343) (lf 3506547)) (node (lf 12416589993) (lf 7315628109) (lf 64329148555315) (lf 12214255644))) (node (node (node (lf 11208417415) (lf 13825065027) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 16443416787) (lf 3522841)) (node (lf 14161207443) (lf 136351858475176) (lf 51133398294557) (lf 3277139)) (node (lf 434217) (lf 118211393167559) (lf 136905372803273) (lf 3441021)) (node (lf 102815948431499) (lf 12322785372643846045710) (lf 68727597867123) (lf 12215148598))) (node (node (node (lf 11476770955) (lf 131955220676686) (lf 11476770955) (lf 11476770955)) (lf 1482805) (lf 12617996333166656897094) (lf 3309867)) (node (lf 30238247673863) (lf 1548349) (lf 1859683) (lf 3318163)) (node (lf 56628540153895) (lf 5973352521) (lf 68727060930667) (lf 548880)) (node (lf 11879686315) (lf 44535523123217) (lf 1117027413064843444) (lf 1335402))) (node (node (node (lf 25839664226315) (lf 14630600794) (lf 25839664226315) (lf 25839664226315)) (lf 1499191) (lf 48934106603545) (lf 3522871)) (node (lf 10330573028832560988168) (lf 4094107697) (lf 1892455) (lf 3391851)) (node (lf 6715398561535624495238) (lf 58829174300683) (lf 62129722499121) (lf 12214255640)) (node (lf 1360112928808026126) (lf 63228026200147) (lf 1990843) (lf 15369355310)))) (node (node (node (node (lf 1204363) (lf 12482797626) (lf 1204363) (lf 1204363)) (lf 7583703057) (lf 1089990970819895442) (lf 3195139)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 8120639543) (lf 12765561280206010400794) (lf 3211591)) (node (lf 1269903) (lf 1876181) (lf 66527500754985) (lf 3252619)) (node (lf 1400875) (lf 15906480331) (lf 1666395641519816754) (lf 14362001436))) (node (node (node (lf 13745036271623) (lf 1876035) (lf 13745036271623) (lf 13745036271623)) (lf 92484965266054652776169490) (lf 14564368533) (lf 3178789)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 68725718491165) (lf 3359063)) (node (lf 1482915) (lf 127008023109831) (lf 9150666052579048063144) (lf 3383707)) (node (lf 837764100167843978) (lf 114912858300615) (lf 68727329415221) (lf 1335363))) (node (node (node (lf 11476885643) (lf 119861129461846) (lf 11476885643) (lf 11476885643)) (lf 7852204085) (lf 12617996332616565440534) (lf 3440943)) (node (lf 14429642899) (lf 8389107771) (lf 106994141370980030466244642) (lf 3309923)) (node (lf 56628540137479) (lf 99135754527527676485877768) (lf 68726792478765) (lf 827408)) (node (lf 11879686285) (lf 12396716465226540220488) (lf 13872528070710125199448) (lf 16241680498))) (node (node (node (lf 43433863553039) (lf 14630748250) (lf 43433863553039) (lf 43433863553039)) (lf 1396146674501730326) (lf 66526426865689) (lf 3506491)) (node (lf 50029725442067) (lf 175930450870320) (lf 1612345848116297766) (lf 3244397)) (node (lf 1384489) (lf 113813212455051) (lf 13577380161132188794928) (lf 14362001432)) (node (lf 96218744414351) (lf 63228026183699) (lf 68727329366077) (lf 133052584837166)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 131953275027628) (lf 7852433491) (lf 3416479)) (node (node (lf 3422773267) (lf 16643981418) (lf 3422773267) (lf 3422773267)) (lf 3825541145) (lf 121510733439131) (lf 3359055)) (node (lf 319523) (lf 56630151028807) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 32438747488267) (lf 15906611405) (lf 16443662547) (lf 868380))) (node (node (node (lf 13423149193) (lf 16643981379) (lf 13423149193) (lf 13423149193)) (lf 133602945179827) (lf 9003002018649834406036) (lf 3309861)) (node (lf 29139004497941) (lf 1414163272302936090) (lf 6376087639) (lf 3490135)) (node (lf 1482925) (lf 1035945575865450695) (lf 59930565173291) (lf 3506559)) (node (lf 4094009387) (lf 114363102478534) (lf 112434528969722038816768052) (lf 14362632278))) (node (node (node (lf 1155085) (lf 14362165334) (lf 1155085) (lf 1155085)) (lf 12148170901) (lf 118211661586583) (lf 3309875)) (node (lf 14429905047) (lf 4094074909) (lf 827491) (lf 3424615)) (node (lf 100617059377319) (lf 14564335817) (lf 110016382146554406048989228) (lf 16107044880)) (node (lf 8707709976289488486540) (lf 132505178595529) (lf 136905641238745) (lf 1335420))) (node (node (node (lf 11745222791) (lf 1876074) (lf 11745222791) (lf 11745222791)) (lf 101717107859607) (lf 14564384969) (lf 3408193)) (node (lf 12550627475) (lf 614467) (lf 128108608643239) (lf 3408241)) (node (lf 3825606697) (lf 113263389532298) (lf 132506789224625) (lf 15435874328)) (node (lf 96768768655502) (lf 120410953392339) (lf 14020102025498824769596) (lf 12214362166)))) (node (node (node (node (lf 4765048839) (lf 131953878499386) (lf 4765048839) (lf 4765048839)) (lf 32439284441139) (lf 7852433429) (lf 3547567)) (node (node (lf 12013707411) (lf 16107143280) (lf 12013707411) (lf 12013707411)) (lf 136901614297269) (lf 14698569883) (lf 3490127)) (node (lf 1368227) (lf 56630151012359) (lf 132506789404873) (lf 3219847)) (node (lf 90067113590792198824411146) (lf 52232238784587) (lf 16309182643) (lf 1015836))) (node (node (node (lf 2885902347) (lf 13825253454) (lf 2885902347) (lf 2885902347)) (lf 133602945163411) (lf 52232775721031) (lf 3309863)) (node (lf 14228553877) (lf 12550824107) (lf 1810649) (lf 3440987)) (node (lf 1368103) (lf 1035945575865442438) (lf 1630362445917470762) (lf 1335312)) (node (lf 7315267629) (lf 113813011087502) (lf 134706483601589) (lf 1876131))) (node (node (node (lf 11543879818) (lf 14362312790) (lf 11543879818) (lf 11543879818)) (lf 16443187381) (lf 118761685827734) (lf 3408183)) (node (lf 48932092846103) (lf 8389107741) (lf 1876195) (lf 3211625)) (node (lf 100617059360903) (lf 1663051) (lf 131957302001836) (lf 229400)) (node (lf 26941189316623) (lf 1080978823360118984) (lf 136905574121656) (lf 113261375242286))) (node (node (node (lf 927837190347636870) (lf 16242221170) (lf 927837190347636870) (lf 927837190347636870)) (lf 101167352135830) (lf 16711885001) (lf 3522881)) (node (lf 14698373275) (lf 630851) (lf 1044962122311188646) (lf 3539313)) (node (lf 89464347826477860678582280) (lf 6241755211) (lf 132506722107568) (lf 16643981336)) (node (lf 3288719401) (lf 120410819158163) (lf 8658067577) (lf 12214640694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d02453c40308b1 0x13b2454c20f0406 0x13ba455c2f505f6 0xc42456c117023a) (w 0xd441dd48af86ae 0x22a42b848b1877e 0x1b4e39786d29167 0x1c5c32748b58cea)) (q (w 0x22e63978674916f 0x1c5233fc61f0cfd 0x22f633c88bb8e2e 0x22fe38a87170df1) (w 0x192a460c20f05e1 0x141c2e748c38e5e 0x231e39b85fc918b 0x1cb42fe48c98c3a))) (q (q (w 0x233638888cb8c42 0x1c42467c29b0ba5 0x141c46284ed0da6 0x234e397866891a3) (w 0x4a434586c70c6d 0x23342e948d58606 0x236630d86d891af 0x60c13f48db89e6)) (q (w 0x237e46688c491bb 0x192a470c7110ba1 0xa1c13f464b9172 0x23960c2853491c7) (w 0x22ba473c0210779 0x23ae1de88e98716 0x1cb4476c72f0de9 0x141c2fe857111df)))) (q (q (q (w 0x23ce182837891e3 0x1bd247ac14b03c1 0x23e60f088f79186 0x1ce247dc20305e1) (w 0x1e6247ec5fd0c3e 0x4fc14248ff859a 0x23ae47583be9203 0x78a459c5071165)) (q (w 0x17342b849038332 0x18bc38e8654920b 0x45232ac1290462 0xa3c135490781ae) (w 0xd5427c85329213 0x243616782ea9217 0x15ea487c25f0b8d 0x15b2488c57f072a))) (q (q (w 0x151c28385d5117e 0x8442bd49138bfe 0x24562a2854710d2 0x19d2120c2530481) (w 0x108c474491791a6 0x24660b084fc91d3 0x5248dc07d1075 0x1f43fc491d8f6e)) (q (w 0x1c400a491f8fb2 0x248e3ec87a71243 0x24863eb89210fe5 0x1a7a492c6fd0d39) (w 0x1864330469f8d96 0x1c8c3928676924f 0x1aea495c2ef1253 0x187433746bb8e5e))))) (q (q (q (q (w 0x24be392866a925b 0x52496c92d0d85 0x1aec39047bb8f76 0x21bc25b885e9263) (w 0x24d63eb80149267 0xc423d5c7ab0029 0xcbc1db493787aa 0x24de25989369273)) (q (w 0x199a399c7330bf9 0x1f441e48fd91fa 0x12ec427493b8fc6 0x1cc41e493d8972) (w 0x186c328493f8f76 0x250e33d81e51283 0xc424a2c8c30e41 0x12dc3fe494787a2))) (q (q (w 0x12dc43149498ff6 0x1efc00a494b90a6 0x1976397865c8f7f 0x19d24a6c8bd0ba5) (w 0x2546137894f8cba 0x1aca30ec61d0cc9 0x1cbc35746b38e2e 0x1e9e3d3801492a7)) (q (w 0x19444aac6fd0e69 0x194a328c1e50bfa 0x6940fa46538c3e 0x2566147885c92af) (w 0x584142495b8ff6 0x257e392872292bb 0x1aba4b0c1850279 0x1f40fa46af9172)))) (q (q (q (w 0x214c3db813c92c7 0x259634183028f6f 0x1f5e44387d70279 0x185609486150c71) (w 0x178c27285bd12c1 0x117231cc11f0bc2 0x48c1424961880a 0x3dc3dd4967823e)) (q (w 0x4524b4c0ff01f6 0x25b607d896b80e2 0xbba4b7c07d0229 0x3e400a49719286) (w 0x25d6397869692e7 0x1ac435ec7250d79 0x224428e889e92ef 0x21341ec889e92f3))) (q (q (w 0x216428e885492f7 0x25fe46c86b492fb 0x22dc330498189e2 0x22de38b869a8cc3) (w 0x7e24c1c1610a01 0xcf4029898582c2 0x261e03a83bd0776 0x262644683e910c9)) (q (w 0x262e16782cd0f3d 0x17f417788b90e59 0x1e5245cc2df0e5b 0x7e24c6c81b059a) (w 0xb7c3f9498f8352 0xb7c44c49918f0a 0x141c27849938f2e 0x1e8e3d18014932b)))))) (q (q (q (q (q (w 0x524b3c9670029 0x6a40fa47b38f66 0x26661fd845c932f 0x14ca0b4c11f02d1) (w 0x266e2be857b06b2 0x177a39bc6cb0e6d 0x9fa4cec4e109ca 0xd6c2bf499f8476)) (q (w 0x186c37d49a186ae 0x1b9639786e49347 0xccc1de49a58e22 0xb540cc82b6934f) (w 0xa9c09982a49353 0xa9e10082f0854b 0x17ec100894305e1 0x1c1638b87049287))) (q (q (w 0xefc4d5c38b06f1 0x1cbc38049ad877a 0x1cbe0c382148e03 0x17dc4d7c92905d9) (w 0x26ce0a589429363 0x1bd24dac9290bed 0x1c442ea49b78e02 0x17dc30c87269373)) (q (w 0x138c2b047158e2a 0x1c4e4af87129377 0xad24dec5d10be6 0x270617689bf922e) (w 0x6640f3866104d5 0x1c7430549c38452 0x4a4003862f138b 0x27260c9819b138f)))) (q (q (q (w 0x1c0a4e5c5a90ba5 0x1c0438849cd8e4a 0x27460cc81e6939f 0x1c0e38187250da9) (w 0xbba4e9c28f112d 0x192c17749d585be 0x80416789d783c6 0x182c00349d98bf6)) (q (w 0xd4419e460b8c1a 0x276e4af86f68c1b 0x17d24eec0290779 0x169c2c849df8b4a) (w 0xefc30683ba93c3 0xbba4f1c3730c1b 0x71c0d749e5922e 0x19ac392864c93cf))) (q (q (w 0xa34147877e93d3 0x27b648b82b693d7 0x27be2fd82cf05da 0x27c641181990fe1) (w 0x19c24f9c3d70621 0x169c2fb461f8c3e 0x27d616a85f68ce3 0x13ca4fbc0c10229)) (q (w 0x186c33149f98296 0x19a40c782b693f7 0xbc2310c62103f2 0x141c4dc4669851e) (w 0x27f628385d49373 0x19ea34bc8ed0d2d 0xb344e0461b8c36 0x186c37d48ed8bf6))))) (q (q (q (q (w 0x23b237dc2f10c37 0x253c13649c18452 0x1ba2500c2ed13ff 0x280e33686e98dfa) (w 0x7260e481cd03e9 0x1b62502c18103e9 0x8a415a49fb93f6 0x282639286e6940f)) (q (w 0x280c29f4a0b8cbe 0x109c2064a03856e 0x283e1eb83bc941b 0x78a508c61f0565) (w 0x15142bc48f791ee 0x1a9638e86a49427 0xc0c1f88a158d06 0x286628284ec942f))) (q (q (w 0x21b250dc5a71099 0x12c449b497392e6 0x28761ec84c4926f 0x287e03c807d0f45) (w 0x1d5a460c5fb1181 0x1752510c7ed0402 0x80c5104a2388da 0x22a45104a2583b2)) (q (w 0x27f62fd89fc9443 0x17e2513c13f04dd 0xffc2514a298a8e 0x28b64a986f49457) (w 0x28be03c80270229 0x117419384730621 0xd4c19d4a3188c2 0x28d6230845d1467)))) (q (q (q (w 0x28de23b832708bd 0x109426283af08bd 0x28dc51883110846 0x150c1d084f29473) (w 0x185c30c86e70dae 0x6640f3864d0c9e 0x127c08a43a18992 0x18662a3856e8c2f)) (q (w 0x5a2326c7170dad 0xcbc1df464f91ba 0x237602483ba8dcf 0x131251dc4b30621) (w 0xac2304a3d8962 0x10ac1884a3f804e 0x290e03e83ba9483 0x2916011802b0771))) (q (q (w 0x117a523c327076d 0x452524c0270056 0x4dc10d4a4b81f2 0x23a6474845e949b) (w 0x15e42be818b0a65 0x11cc23b8310949f 0x294e198846094a3 0x117c1c583510621)) (q (w 0x19840f04a55898a 0x11fc1884a5784de 0x116e528845a94b3 0x116a52dc1310551) (w 0x117a22dc38d0926 0x1094188449394a2 0x178c12f85c494bb 0x12c451d4a5f8bba))))))) (q (q (q (q (q (q (w 0x298e24a845c94c3 0x29962d3846d0ba5 0x85e10c8131042d 0x86627889fb04dd) (w 0x27ee28285a50bb9 0xa1c533c5050bc5 0x29ae12982a294d3 0x17742f0818d0a61)) (q (w 0x61c0c585e294db 0x7dc0fc81a50436 0x29c6374854094df 0x17e24a3c3d5128d) (w 0x6642a381e3128a 0x1f41df49458bf6 0x29d61ec83b694e7 0x29de3dd84b71239))) (q (q (w 0x5253cc64f0509 0x12e443147638ec6 0x19841374a7b9082 0x1c4e286828cc3) (w 0xcc01786838606 0x39407380b90166 0x87c11389c6938b 0x212c25c886c94fb)) (q (w 0x4ae095801494ff 0x2a063dd84b90f65 0x297a541c3dd0621 0x1fe2542c5dd09ca) (w 0x280a543c7fd0972 0x12e43b84a038332 0x8f41424a898eda 0x20f425b883a9517)))) (q (q (q (w 0x12ec4204a8d927a 0x12ec48e4a8f90a6 0x12ec42b4a918f66 0x12ec3a44a93908a) (w 0x12ec3f04a958e96 0x12ec4234a978fbe 0x12dc40a4a9990b2 0x3d43c74a9b9026)) (q (w 0x12dc4324a9d909e 0x12dc3f14a9f90aa 0x12dc3b84aa18fc2 0xa343b24aa38ede) (w 0x12ac2fc4aa58fb2 0x21a2553c5fb0a8e 0x1342554c859096e 0xd4c19c44d189be))) (q (q (w 0x2ab64df82ee9557 0x2abe295847b0bb9 0x2ac62ee818d0bc1 0x253e136894f05e1) (w 0x2ace0fd81f51441 0x107c1c481c311a9 0x17dc2fc82950532 0x1c8417681070212)) (q (w 0x9fa0e1c6750c52 0x169c46b4389846a 0x2ad635e87308c53 0x39a55bc5fd0912) (w 0x1a0a14ec031053a 0x14021b0c36106ca 0x11721b2c35906a2 0xb7c1764ab988f2))))) (q (q (q (q (w 0x25341764abb8c06 0xe5c2b0494d8c0e 0x150c15885928ac3 0x2afe2a3853c957b) (w 0x1a0a560c51d0afd 0x15fa1f1c3eb07c6 0x1754561c1fb0a0a 0x2b1e14d82f1158b)) (q (w 0x2a0a52cc47d14b1 0x7442b04a8387b6 0x1182564c57f0af2 0x28140fc4acb865e) (w 0x237602888dc940b 0x1b0a566c7310bf9 0x22a417848c99192 0x23f647e826c959f))) (q (q (w 0x1876136861d0d6d 0x1bf439ac7350bf9 0x2b461d6869d8d3a 0x2b4e0ae852109f9) (w 0x1ada56ac18102d1 0x2b3239bc5fd0e6e 0x2b663918ad78e4a 0x1c943984adb8be6)) (q (w 0x1a3418147238e46 0x17f44aa86d88d1b 0x1cc603981148db3 0x17724aac9290bf1) (w 0x1b2c35b45738ae6 0x17f439185f88d6f 0x2b7633f8aba8e47 0x15aa333c6810ccd)))) (q (q (q (w 0xa422e4adf8782 0x941db4ae188b2 0xb5415a4ae38776 0x2b9e1ec8ae295cb) (w 0x1162574c66704e1 0xcf2575cae10676 0x29b2576c3b715c6 0x11e42624aef88f2)) (q (w 0x9fc013816895e3 0xe542624af384fa 0x109c5364af5872e 0x17f257bc31114b2) (w 0x141c27648ef91de 0x2bee053827e95f3 0x149427e81830bc5 0x2bfe0ae84fc95fb))) (q (q (w 0x1a1c1814b018a4a 0x13f401583388d0f 0xccc2814b0389f6 0x13ec4728502960b) (w 0x19ae56b866a91cb 0x14742ee4ad7856e 0x2c264c885f6960f 0x17da585c1850a61)) (q (w 0x1a2c1814b0d8b4a 0x2c3e14d87648d17 0x22ca588c29b05d9 0x5d428d4b1391de) (w 0x2baa58ac4ed09e6 0x28541814b1788f2 0x1b0e36586c2942b 0x2c663f488df0fd9)))))) (q (q (q (q (q (w 0x2c4e3f68b130fd1 0x293a58dc30b07bd 0x19ac15a4b1d87b2 0x2a5c2398aea8cd7) (w 0x1b5e45b86d6963f 0x122a45bc69d0749 0xe9255ac5fd156a 0xcbc22c4b218636)) (q (w 0x2c9628e85789647 0x2532593c13f09dd 0xc4c1d54b298536 0x2cb614682f09657) (w 0x2cbe13f802704f9 0x1342459c3c11165 0x48c12244d1824a 0x59e08f8166848b))) (q (q (w 0x170a0b6c11f02d9 0x13942e245c389ca 0x134e09284d28b8b 0x6aa121c1230485) (w 0x4840d741ab8242 0x6b609081ac835f 0x242a0b5c11f02d5 0x1394487490b89c2)) (q (w 0x171e27285c6921f 0x14ba0d8c1210361 0x1384296452f89c2 0x14c627085308a5b) (w 0x157229ac4e10a69 0x138c2af455d89c6 0x14ce27085328abf 0x287a120c1230481)))) (q (q (q (w 0x4844f34a1f80e6 0x68608c81a093cf 0x145a462c6051189 0xbd4192451789b2) (w 0xdae17b836a864b 0x146a28cc4d90a31 0x13742dc451b89b2 0x16de26e85b68b73)) (q (w 0x8ba118c11b0461 0x45c0a8422f8236 0x156626d855882a3 0xfd22abc4db0aad) (w 0xbe41f843f585f2 0xfce17c83f287e3 0x5520cfc119033d 0x45c0a94155822e))) (q (q (w 0xc8e17a832282a7 0x132a266c11d0999 0x47426744cb823a 0x234630288d0899f) (w 0x19524b9c7d312e5 0x4644e446558236 0xd8617b83609393 0x22e21f1c2f907c5)) (q (w 0x1c453748b98c06 0x1846308800694df 0x1a309c613000d 0x18bc09440078c1e) (w 0x18be31881288c1f 0x4a2318c6330251 0x18dc09446338c6a 0x5fe320817e8253))))) (q (q (q (q (w 0x9420e2c6490389 0x1a1418142518cb6 0xc0e34483028c6b 0x10821a7c691069d) (w 0x1b2425e44218d5a 0x17f639c85fc897b 0x712315c7250c55 0x1c9412841c58e4a)) (q (w 0x1086392842084a3 0x5fa312c7170c49 0x1bf4311417f8e2e 0xd3e365834e8c47) (w 0x18b2313c6810c4d 0x1c74366462d8d02 0x18ee38e863a8c6f 0x1a320c71d0c85))) (q (q (w 0x1c7c31740078e3e 0x18d638f86348c5f 0x1a1a318c70f0c61 0x1bcc34946438e1e) (w 0x18ce37986328c93 0x1aa2181c6f30605 0x1b1c308465b8d8e 0x1a06363868a8c23)) (q (w 0x184a32cc6730cb1 0x47c00a46138ce6 0x4be0978014823f 0x52092c1250029) (w 0x48c00a41218242 0x4b609680148247 0x52339c7af0029 0x1f0c00a46858f7a)))) (q (q (q (w 0x1a263e780148d0f 0x52345c7cb0029 0x1f4c00a46918f06 0x1aa63e380148d27) (w 0x4f200ac73f0029 0x4409e400d801a 0x4e009813c8023 0x132a09ec2fb0999)) (q (w 0xbec26744cb85f6 0x4f626b813c899b 0x1332265c4d70995 0x137c26944cd89ae) (w 0x134e0c2890a899f 0x261a356c6031219 0x25fc27646c78012 0x11a423286808d93))) (q (q (w 0x11a630187f288cb 0x2c82365c313076d 0x1bce3ef86cd86c6 0x141c2b585470fe5) (w 0x1fb457b87f10fd6 0x1c3e35e86988dfb 0x1e1407a82d50cd5 0xf041ec86f28e2f)) (q (w 0x4c4299857e8de7 0x293c38ec9bb03a2 0x1c9607a8ae48e3f 0x1f8c39ccaa10e2d) (w 0x1cfe3ed87f3043a 0x17e43f685451639 0x234c5668721154e 0x3d416a82b5125e)))))))) (q (q (q (q (q (q (q (w 0x1e0e3f384a50f0a 0x1e0c21b82570175 0x95e052821d0fd6 0x95c2f082750481) (w 0x11cc22e8aeb014a 0x1f8c3f383110e7e 0x179c3ed87f30b46 0x95e3f9860309a2)) (q (w 0x1cd449286f31625 0x1fa43f187e11542 0x13141e087f30bfe 0x1e0e58785d08e7f) (w 0x151c2b586f91176 0x2bac50e87ed0a0e 0x13142ff83c10e7e 0x16ec21887f30fe2))) (q (q (w 0x1fa412b85a5085a 0x95e3f587e70622 0x15b42fa82e70ba1 0x232c4d1895f0e22) (w 0x1bf237cc735159a 0x1cd449289a30de6 0xc441fc87e10fd6 0x11a41e087e90fce)) (q (w 0x108c21287e3098a 0xc4412b83f91542 0xa1212bc5e50fce 0x3409146fd8046) (w 0x4441dd473f8022 0xa6c07a88ec8f5f 0x1d9438b87850f7b 0x179c10e87f30fb6)))) (q (q (q (w 0x1c5e3f184d10b46 0x1e123e1c2cd05d9 0xa6c55d47c781ea 0x17f433f87650f0a) (w 0xe3452a47cb8fe2 0xef41dd845108ae 0x1f7c20383d1143e 0x1fcc3e584b91542)) (q (w 0xc2c3f387f10e2e 0x279238bc7e304ae 0x1e140fd872505aa 0xf6c26283970afa) (w 0x1ce23e7c7e714da 0x1fcc3ed87cf08f2 0x13442d185e7043a 0x1ce638b87e304ae))) (q (q (w 0xadc24785390bf1 0x19dc46986bb12be 0xb5407a82ef0cea 0x179c2be87db03f6) (w 0x12941cb87850fe6 0x1f9c53683db098a 0x1f3e1f087eb04ae 0x11240658a790fb1)) (q (w 0x29c05688c70d6e 0x2a8420587650016 0x1f3c23184790fc2 0xc2c38b873907c2) (w 0x15f238bc7e304ae 0x11a438b4739872e 0x5dc1a388d48e2f 0x17442e7841b0372))))) (q (q (q (q (w 0x42415b856b0ada 0x187c4d188bb020e 0x1cac39487270c5a 0x3d428385470bee) (w 0x2b243c287ed05aa 0x1f943f384a50726 0x1fac1bd87a10fba 0x12e458941b98fe6)) (q (w 0xf041ed83d10fbe 0x91c29981b9098a 0x179c2e387db0266 0x169412b830b0fd2) (w 0xa6c17841b98fe2 0x1c6c33f87651152 0x118c3f487ed118a 0x106e38988c4868f))) (q (q (w 0x18b6286850f11a9 0x14cc1a382151221 0x6e42e38133026e 0x1f8c12b830b0fe2) (w 0x1b320dcc7170b4a 0x2bac25c87e10d3a 0x13141e083d10fbe 0x1f7c3d7845c868f)) (q (w 0x1c8446584b91542 0xe4c3c282d50bee 0xd1c3f184a5071a 0x1fac3f182570fd2) (w 0x1f6c38b87f30b4a 0x12ac4fa42578bce 0x2a8446587210f0a 0x179c3ed825708f2)))) (q (q (q (w 0x16943f181b90fe6 0x29c53c41b98e2e 0x165c0dc42578016 0x232c33a41b98e2e) (w 0x171e477856e868f 0x2bb20dcc4690371 0x17940dc471386da 0x1c5e107856e8373)) (q (w 0xedc394c04d06f1 0x2c8c3ef47af877a 0x1f4e25c8aa10f9f 0x15e42bf81d11375) (w 0x2afc374873491db 0x22da485c7eb0fda 0x2a8245bc4590626 0x15ba486c3fd07f2))) (q (q (w 0x18524bfc3c11152 0x2324246498785ba 0x12943c280f513cb 0x12324fac3630fb6) (w 0x12ac07a85f91262 0x29563c2893185aa 0xd8c3ed87ed0a8e 0x1fcc2f287e30fbe)) (q (w 0x70a572c7eb0bce 0x1e1418a84ab01ea 0x231c465869f074a 0x1e843ee87e50fe2) (w 0x2c1a0e1c7e1059e 0xfe445b4af78b76 0x13141e08af70386 0x1c442618ac68387)))))) (q (q (q (q (q (w 0x1d943f888cb0cea 0x2b940e1846314b2 0x1fac3ef836313ea 0x1fcc3f383110372) (w 0x17943f185e70fb6 0x1fb42a387228387 0x27d63f582d5116f 0x13d42d1821d0cd5)) (q (w 0x27d41ec8a7511da 0x109421884a506be 0x1e1407a87f305aa 0x2b960fd82ee93eb) (w 0x1fb433f83d90afa 0x12342a285470d8a 0xb5407a89f51262 0x1fcc3f584a50f0a))) (q (q (w 0xb3c30d82ee93eb 0x151c454897f1627 0x2c8650e87ed163b 0x1fcc3f589f5098a) (w 0x19d41678b1093eb 0x179c3ed87f31196 0x27d452c87650fe2 0x1f9c18881b90386)) (q (w 0x17943f185e70fb6 0x12e423987ce8387 0x1f8c0e1890d1542 0x1f9c18881b90bca) (w 0x1f3e477856a8387 0x268c2b7490d8a0a 0xc4c26388e493eb 0x25d437283a50a7a)))) (q (q (q (w 0xf04454856f0dea 0x12944c887229623 0x2cc61a382f08e47 0x102a599c95505dd) (w 0x7443974b35814e 0x2ce630986d0966f 0x17d234ec69d0751 0x24e43ef4b3b93b6)) (q (w 0x175259ec35f06c6 0x141459fc2f1117a 0x2d062be857903f6 0x44009800d0f45) (w 0x2d1600581009687 0x1faa5a3c19511a9 0x14e415b48b7916e 0xb545668723125e))) (q (q (w 0x27943c280f50f0a 0x1fac3c280f5094a 0x1c8e2f387db0fe6 0x1f7c2a383631621) (w 0x1f9c1ed83d10fda 0x1fcc3f581c30372 0x1fac59e848093cb 0x13140e1830b0372)) (q (w 0x1e12391c72313ca 0x1f1c24689e58956 0xa6c17686750d76 0x1fc43918765059e) (w 0x1c8e2f387db0fe6 0x1f1e11f80cd04fd 0x1f7c2a3836314a9 0x1fac1ed83d10fda))))) (q (q (q (q (w 0x70c2f387db0fe6 0x2c4628e8ac894ab 0x19fc3a0820f05dd 0xb542a385f90e56) (w 0x8744714b3d8fda 0x15140fd8b3291c7 0x2cf428e85790afe 0x1fac3c282cf0956)) (q (w 0x1f6c3918a550fe6 0x171a391c1b90bce 0x288439645c78a8e 0x17943f14a559322) (w 0x101c23047238e46 0xef450f80cf167b 0x12e43ef83d1065e 0x11825a4c7e31542))) (q (q (w 0x17945a44b4b866a 0x6e60dc81c30e46 0x6e20e1c47d15ed 0x1c1434d41b988d2) (w 0xc7c1d547238b1a 0x1c3c2444b4980da 0xd8c25c83e90de6 0x1f8a379c3d90fbe)) (q (w 0x1b0c36d470f8fa6 0xc6c27684890fa7 0xd1c55d4b4d86c6 0x2d461a382ec969f) (w 0x17e45a9c5450af9 0x2b3445c895f03f6 0x17cc2a387ea96ab 0x169c3f68ad916af)))) (q (q (q (w 0x12940dc87ef0fe2 0x1f6414885d096b3 0x1fa406b85070eca 0x2a843878b1f1462) (w 0x2d5c39388bb16b2 0x109421584a50fda 0x1fbc3f885a70962 0x1f9c18887f30372)) (q (w 0x1584098853296af 0xeb25acca4f11da 0x1c443c14b5b924a 0x130447685051196) (w 0x6e43f787f10b4e 0x2d623c1cb570fe6 0x1e0c3878b1f07b2 0x12c4212842b16ae))) (q (q (w 0xbca3c1c7e70622 0x22a4179c72b0cfe 0xa1c3f989910bf2 0x12943f687eb0a8e) (w 0xcf41de4b578fe6 0x2d76026800916b3 0x1f7c5768b5f86f2 0x1fac26486f3169a)) (q (w 0xfa45ab8b070fd2 0x12c43f184a50fc2 0x14142f081b90fde 0x10ac21887830bba) (w 0x122a379c7e70622 0x1c962fb87250b12 0x2d5e2b586970749 0xd8c5ab83c90e81))))))) (q (q (q (q (q (q (w 0x2c8c3ef87eb0a8e 0x14143f387ed14da 0x2d5e22c83130bba 0x1fac26486d909d9) (w 0xc4c5ab8b070fd2 0x1fcc21286f308b2 0x6e43f784b10fc6 0x10c43c185dd0a0a)) (q (w 0x1bce3f383110856 0x94c12d82c50bd5 0x4341dd82a300a6 0x33c06b8a1f0f46) (w 0x11745708a6d07b2 0x1bcc550870f163e 0x10c43c18ab10bc2 0x6e421584b1084a))) (q (q (w 0x17da379c7e70622 0x12ac16f870f9256 0x8c08f47838b4e 0xb7c38a85d28f47) (w 0x163238ac5a70956 0x1a043704b1f8b4a 0x145c30986e296af 0x18bc36f851696c3)) (q (w 0x2aec25589b496c7 0xa6c2d387851322 0x14f437486b4936b 0xd8c18d84c9088e) (w 0x269455f4b6587d2 0x26962d384c9118a 0x1bea5b3c3f715d5 0x1d9445988a90536)))) (q (q (q (w 0x1f7c50e87ed098a 0x26d43f946fb8972 0x6e43f787f10eca 0xb3c58782ec9167) (w 0x1f6c3f988cb0cea 0x1fc445987e30bd2 0x154c2a888d49167 0x26d64af85f48aa7)) (q (w 0x2da614d82cf1299 0x133c4724b6b8b4e 0x28743f4832f16db 0x12e423987df0df6) (w 0xc440dc87e31542 0x22cc3f886f30fce 0x2dbe5908a968df7 0x1f6455d822913fd))) (q (q (w 0x30406b8785161e 0x13145b783f708ba 0x2c3e16f8b2893ff 0x27fc23187650f0a) (w 0x1fac3ed87f30b4e 0x1fc445986fb0bd2 0x1f9c18881b90fde 0xa1c55d46fb8de6)) (q (w 0x2cdc2bc48b38bc2 0x2ca61ef84c493ff 0x1f9c188847d0de6 0x14745814b378df6) (w 0xa1c2d285e096df 0xb7c55d8b718bee 0x19d439087850956 0x1f9c188847d1196))))) (q (q (q (q (w 0x1cb25b9c7f30df6 0x3d43924b75859e 0x186c2b847258956 0x13b25bcc2f116ef) (w 0x2c5c26487e10636 0x141428e84270fd2 0xbb414385e30bc2 0x232c39986750c9a)) (q (w 0x1f7c3f58b37059e 0x1bec3f3831108fa 0x1f6c3f981b90fde 0x2c845b987e30bd2) (w 0x17a43f587db0fe6 0x1bcc2628b730fc6 0x1f9c18886fb08fa 0x35c0b384fc9643))) (q (q (w 0x2b84267851d15fa 0xf7c1fb8aeb08ba 0x1f7c54b84b90fc6 0xc4423e84c50372) (w 0x24ac5534b378fce 0x27ec2b8492b85be 0x19ec4af89a30bee 0x264425582ef0cee)) (q (w 0xbba5b9c7850fe6 0x22a45b94b7796ee 0x1fb426283c10fc6 0x1fca5b9c47d143a) (w 0x17a43f587db163a 0x11f450e87ed098a 0x1bec5908b3716e6 0x1bce3f383110de6)))) (q (q (q (w 0x103c12bc0ad04ad 0x2c760fd87828df7 0x1182584c95f1611 0x14142bc4b21804a) (w 0x2dce1b18ab6966f 0xc9631a868f0649 0x2d0a55bc35f156d 0x28541f94b438fce)) (q (w 0x2dee2a385f287e7 0x117c22c80a7081d 0x155e377855696fb 0xeb2377c5051425) (w 0xc7618e844d0032 0xfc25bfc38f06ed 0x2e062c7858d0136 0x117a5a5c0d91695))) (q (q (w 0xdfc29e4b838626 0x1a43094b85870e 0x2e2630a86e2970f 0x2dea50aca151701) (w 0xd5427e4b8b8b4e 0x2cdc2764b8d8a06 0x2e3e19a845e966f 0x9fa5c8c67505e1)) (q (w 0xa643564b938152 0x2c245664b95841a 0x2e5e18d84469613 0x13141ee83db0de5) (w 0xc1c1968b7c9733 0xc1418384b49737 0x1f2e3e587f2973b 0x147e182851f11d9)))))) (q (q (q (q (q (w 0x9f25cfc35b09f5 0xa1c1764ba1847a 0xa1c2d285de9747 0x18c432281a0974b) (w 0x2e9e06a8b8e8343 0x297a5d4c0d508bd 0xac0b34bab86aa 0x9125d6c4fd09f6)) (q (w 0x2ebe142828304a6 0x2caa5d8c0d302ca 0x2cae08a845f00ca 0xc425d9c2870bbd) (w 0x11d41884bb58a4e 0xd4c581447588f6 0x10c452f4bb789f6 0x2eee28e8b071773))) (q (q (w 0x22be2158393115d 0x2ef6183852714bd 0xbba5dfc2cf05d9 0x15ac3f64bc1859e) (w 0x297a5e1c5050a4e 0x297a5e2c30706b2 0x2f14379830b121a 0x1f2c26283c10fce)) (q (w 0x1fb43f987eb0a8e 0x159c2fc490d9732 0x232c39082df1172 0x183c320819e8acf) (w 0x2f1e2828a5e8c83 0x1fb42b385471785 0x1fcc3f58a5f177a 0x232c37a8785094a)))) (q (q (q (w 0x243425884b30de6 0x159e3f387cb0fc6 0x243639987050b19 0xf1c18a8033069d) (w 0x244430a868d0a0a 0x81c1058293095a 0x22e455d8b5503f6 0x1e143a08a5505be)) (q (w 0xdec3d087dd0fca 0x1fcc46388cb0cea 0x1f9c52c84630986 0x1f2c23c87e10eca) (w 0x8ec142434f8ace 0x2d5614f85e08acf 0x178a5e1c2630b89 0x2f2e2928bc98542))) (q (q (w 0x1bca5e6c1c70429 0x2bc25e7c3070616 0x15c25e8c38b071a 0x4cc2e24b139626) (w 0x16142f94bd38a62 0x242c39089e516e6 0xd3c1b187ef1196 0x14743f587ed0a8e)) (q (w 0x2f3c3e587e714be 0x2df43f049e58fe6 0x151459b83130636 0x19345048a830a7a) (w 0x13243998acd1216 0x1f9c3f989e50fd2 0x1fac1b187ef0906 0x2e5a485cbcf069e))))) (q (q (q (q (w 0x1a0a39bc73707d2 0xc543c280f3094e 0x11242238491018a 0x1a7c35b86c3063a) (w 0x1fac1b18b73118e 0xdec3f0876507d2 0x242c2318a5908f2 0x1f943f387ef069e)) (q (w 0xd3e3e587a10fba 0x9fa253c5bd16a9 0x142c2a9490b9746 0x1fcc5a7878493cb) (w 0x6e423f85e1050e 0x2c2259bc7cb069e 0x2c263f98b370b4a 0x6e423f83590989))) (q (q (w 0x2b3a59bc7cb069e 0x178c14388cb0cea 0x11fc58484a5166e 0x2b3e3e5834f0372) (w 0x2cde0dc847f1731 0x129459b8acf0fd9 0xd3e3e5834f1612 0x1c92567c35f0d95)) (q (w 0x2b3c244472585aa 0x2b3e4a986bb088e 0x2bb2584c32f09f5 0x13b259bc3b706a6) (w 0x24e418987e90992 0x17042f04b55876e 0xcc4473845e972f 0x2e66213831091cf)))) (q (q (q (w 0x2e8e294851d02d1 0x2cca5eac20d0c29 0xc9c5be4b339322 0x12c1dd4bd7860e) (w 0x1a3e31a868e97b3 0x19525eac20917a9 0x8c0b342498492 0x1a0438585b68cab)) (q (w 0x2f6e1c68a408e17 0x11725eec355076d 0x15e25efc40701a2 0xf4c4f94be1871e) (w 0xf5c29388ec93e7 0xf5c5234be38622 0x2f96203845c948f 0xef25f3c1870afd))) (q (q (w 0x1ca619789390e52 0x23b238ec38f0e39 0x1c745274be197c2 0x23b25f4caed0e3b) (w 0xc142f287af06aa 0xe3452e4beb87ae 0x233646685d497db 0x128a5f7c51d1611)) (q (w 0x13b25f8c461076a 0x8a45004bf38692 0x2fde0c0821497eb 0x2fe625183b50229) (w 0x2c125fdc19d0a85 0xccc2804bfd82ca 0x108c2074bff82ca 0x117c0538b229803))))))))) (q (q (q (q (q (q (q (q (w 0xd6c4724c03865e 0x1adc3834c0589f6 0x301e2d285908e0f 0x59a50fc0f9143d) (w 0xfa42244c098302 0x30361f484469817 0x2532607c5a71631 0x101c22c4c118b4e)) (q (w 0x232c4dc4c13864e 0x30561828b6c9373 0xcbc3f88a4f181d 0x1f7c5e7894708f2) (w 0x303e23187e7069e 0x1f7c58c832f1829 0x2c663f887e7069e 0x2adc1f081111595))) (q (q (w 0x2ade1de83b70e3a 0x2adc607854515b5 0x29443f885a71632 0x2f3c4a3847908ee) (w 0x160c3f3834f0fbe 0x1e143f987e30956 0x15f45104ab788c6 0xbbc2fc81fb0a8a)) (q (w 0x2b3c33a87211322 0x118c55b87e107d2 0xd3c3ef8bcf128e 0x1fcc3f184ab0fce) (w 0x2f1c3f84ab78f0a 0x257c3f58b8b16aa 0x1fb43998acd0c9a 0x1e143f987e30956)))) (q (q (q (w 0x131425a838d0b06 0x1f9c5e78947156e 0x2d52567c34f0fbe 0x15e428287eb0db2) (w 0x12d41c68af5159e 0x2f3c4a38ab7098a 0x1b661a787df0fce 0x22da496c92d056d)) (q (w 0x1f8c25588b79322 0x1fc2567c7850fe6 0x2b3c5dd857d163a 0x2bd41c686d915da) (w 0x2adc26284b5060a 0x1f7c5e789470fc6 0x160c3c287e7069e 0x287c25146d98fe6))) (q (q (w 0xdb41db83bb08a2 0x2f3c4a38a510966 0x287e3f3834f0fbe 0x23b255bc499076d) (w 0x2f3c4a386f306b6 0x156c5fb4acf8fce 0x14742bc857f09fa 0xc1438984cf0902)) (q (w 0x251c50f8a55159e 0x1f9c1a787df179e 0x116a50fc6d90b06 0xc9c1de83b70222) (w 0xd3c3ef8bcf128e 0x116e25986f30fce 0x251c26284a5116d 0xd3c3ef87e7179e))))) (q (q (q (q (w 0x2ada45bc7f3143e 0x7ec5994a558652 0x149c2bc857f0a8a 0x10f42e74acf8fe6) (w 0x1c1445d84ed0b1a 0x141426487330c9a 0x1fac28f8ac90fd2 0x1f8456787f10b4e)) (q (w 0x12cc37988b708b6 0x1b6450f84c5094a 0xd3c3ef8bcf128e 0x1f2a21ec7f30fce) (w 0x251c25a84c508fe 0x1f9c1a787df179e 0x10f43f781b9060a 0xd3e21e87ef0bca))) (q (q (w 0xd3a21ec3530f5d 0x147427d434f88d2 0x11a62f28a5e88b7 0x177c36cc42d0b89) (w 0x16cc2d885528f97 0x9c053811e916f 0x2b3e198845e943f 0x203258cc29b1015)) (q (w 0xb542fc4b1d85be 0x117c21188ea9667 0x154a5aaca530662 0x18625c5c5110a26) (w 0xb641764bc78c36 0x27b45e04bf7852a 0xa4c1764c0f859e 0x443d34c158592)))) (q (q (q (w 0x1e1a60bc8010026 0x169c2c64b1d963a 0x8c0f68c089833 0x305e0068c169813) (w 0xefa60dc21103e9 0x108c2054c1d80ea 0x28140b581f8983f 0x28ee2158a3a9843)) (q (w 0x308e0fb89e703f1 0xef2612c15909f9 0x108c59a4c2780fa 0x12444bb8446966b) (w 0x22d645a84ee92ef 0x2cfa60bc801182d 0x5aa59fc2030a0e 0x5640f94c29830a))) (q (q (w 0x30b61cb8a4e9857 0x280a617c0f51351 0x2ee42ee4a0385aa 0x297c5e98a6c9773) (w 0x26de4db856a97a7 0x90a381c7030b19 0x287c22f4c3184b2 0x15dc0fa4c3388b2)) (q (w 0x30de09f81f8986b 0x15b427781db0a7d 0x17ec4d188d90dd2 0x30ee32981e29873) (w 0x23de30c819911ed 0x292a61ec28d1365 0xa345004a4b819e 0x30fe1668a018bf6)))))) (q (q (q (q (q (w 0xbc24a7c28d129d 0x300422f4c4192a2 0x294e1988a531887 0x6ba622c0a50245) (w 0x308c610816b0262 0xef2623cc21009e 0x308a4d5ca731356 0xef2624c1f9009e)) (q (w 0x153c2fa48e991d2 0x25464a882ec9897 0x31362fd82cd051a 0x253a627c4051469) (w 0x2f1c5e0494f8bf6 0xddc2514bc7841e 0x314e0b0828298a3 0x25462fd89eb12a1))) (q (q (w 0x3156090811f03f1 0x29ca62bc1cb0af5 0x60c029816b065e 0x316603e81f703ea) (w 0xeec19780531841 0xa346204c5b877a 0x35406787ba98bb 0x140c0c2816698bf)) (q (w 0x2ce42664c6189f6 0x65c00c80930452 0x9bc13584f30332 0x197436981e103ca) (w 0x17ec17886751186 0x27a415b44cd8296 0x318e16682ee9673 0x133614682010999)))) (q (q (q (w 0x269a632c2291401 0x32c62649a780f2 0x27a64f482b298cf 0x31a63b780cf0ec5) (w 0x3182635c32f0a05 0x91413f4c6d865e 0x2ebc0b481330306 0x31c6621846098df)) (q (w 0x31ce0a68143138d 0x1d1263ac4c90b19 0x2cec2b64c77840a 0x178c2f085050b4a) (w 0x31062fd8c409677 0xc8e17a868f0645 0x782347c9cd0b21 0x8a41354c798ca6))) (q (q (w 0x1384584887298f7 0x80c5964c7d89be 0x1b9c4748aca965b 0x192c0f048e9865e) (w 0x31fe1b783ba8c97 0x320617d84d7138d 0x150a641c28d04dd 0x52c40d4c8586be)) (q (w 0x138c2bc887a990f 0xd5422f4c8989c2 0x63c4f74c8b86b6 0x2ac412d82a2991b) (w 0x75402a4c8f8bc2 0xb3c50041d58396 0x945194a018452 0x2eba519c46108ba))))) (q (q (q (q (w 0x79a648cc6f0046 0x118c5c149e993d2 0x324e02581b09707 0x325601180250a05) (w 0x276264bc5a70ba1 0x8045e049d98332 0x224c4ec889e9933 0x326e40f87570fda)) (q (w 0x327606980cd1239 0x327e004800f01b5 0x233a650cc9d0229 0x34c62248cf88da) (w 0x3a2651c28304fa 0x133c2814ca5816e 0x283e1958a0e994f 0xf5c47683550779))) (q (q (w 0x32a628e84fc87af 0xb4610f82d10565 0x32ae2fd80cb18b9 0x12dc3a68aa30402) (w 0x6642f38a9a995b 0x1534324836a995f 0x14fc2a186a700ce 0x112c4e483f513ae)) (q (w 0x13f418984c710ce 0x16cc2d885050a02 0x11b42e985d51822 0x254c25b882b10c2) (w 0x19e445d86750dca 0xfd610085fb05e2 0x2aa420f80330aa5 0x118c28e80e501ce)))) (q (q (q (w 0x169412585e10bbe 0x192641587b910c2 0x154c31a86a3079d 0x41401980670112) (w 0x12b407280e7138a 0x154c5544089895e 0x224231846b143a 0x1ee44308a8d127a)) (q (w 0x12b425284b71056 0x2a6c2f3886a8113 0xf3e10f8221020b 0x17ec32480890bed) (w 0x15b45544089896e 0x177c324c5050a3a 0xf3c04485f50b4a 0x24f416f83f510da))) (q (q (w 0x257c065894f096e 0x268c33c86250cee 0xa34178867b0c46 0x1922044c2010bf6) (w 0x8ac08243f58bf6 0x21bc0448227020b 0x2a8c10080cb129e 0x50454f87910e9a)) (q (w 0x32b409f814b0292 0x8044b84089896e 0x1d343c882cd0c93 0x2a454d811500ca) (w 0x17ec066827f0476 0x9fc16081008d47 0x1a8c3dd8027145e 0x2243fe8ca3027e))))))) (q (q (q (q (q (q (w 0x14fa044c4b7151a 0x29da351c1990992 0x21ba4b8c0d3019a 0x2722517c86b0b4e) (w 0x20ac4308199020a 0x32c61148c3e820b 0x2aa4437861910cd 0xbc433d89a307b2)) (q (w 0x8041e08089050e 0x2a3425b85fb0e9a 0x32d61c683789967 0x4140f180650776) (w 0x32cc26288c310ce 0x32b41e781410292 0x2a8c065826d151a 0x80417886750cba))) (q (q (w 0x22414385fb0e9a 0x32d45224105896e 0x219c0cc8a9b12d2 0x7940f08065022a) (w 0xf3e2628a8d027e 0x16942218a190bb9 0x21ac264858f0b26 0x4044d38a8b153e)) (q (w 0x12dc54680a90f76 0x2a2e4b88285043a 0x78c11d81991535 0x4540328079127e) (w 0x1b4c546893d1516 0x32cc1e782850e02 0x17ec17886751186 0x1d341008089050e)))) (q (q (q (w 0x12dc08287fd12e2 0x133a082c4b710ce 0x4fc27e83cf8b06 0xbc433a88c303ca) (w 0x1d3410082870bf6 0x22408285db096e 0x21ac6578866927f 0x19d446181e3127e)) (q (w 0x22414385fb05e2 0x24fe25b874d0402 0x25c4142823b1535 0x52c43387fd0332) (w 0x78c09f893f153e 0xbc433a88c303ca 0xa1c2fd874d0402 0x219a49fc4b70112))) (q (q (w 0x4fc0f08a8b8332 0x2a407b82851536 0x30406587fd022a 0x24fc0328067138a) (w 0x1e4441587b910c2 0x189433a88c31546 0x1d3410082f10cf2 0x118c04482870bf6)) (q (w 0x252c0828a5906f6 0x92c117493f896e 0x21ac26485930b1a 0x45408082ab0bce) (w 0x32c06286110cae 0x21844e280c1088a 0x5c3c8882b0f72 0x78a117c4b70f76))))) (q (q (q (q (w 0x219c11780670336 0x1eec03c89a7153e 0x130c52c837b127e 0x2a344a5810508c6) (w 0x19d438088c31546 0x80417886790c4a 0xa1c2fd84b70e9a 0x27fc2bf41058112)) (q (w 0x8fc267419b87b2 0x1404142833314ee 0xa94546897109fa 0x183c0c88a9a845f) (w 0x91c08a860b01ee 0x23c032806700d6 0x29dc0f281e10552 0x144c0b2813f0306))) (q (q (w 0x2aa459f8a9f045e 0x25c42ea85050336 0x41443682a508da 0x19d433c88c31176) (w 0x1d34551820105e2 0x2a342fd8089050e 0x12dc41587b910c2 0x2a2c15b406783b2)) (q (w 0x1554307408981d6 0x2dc059856f0c16 0x39c07283cb005e 0x222082c5fb138a) (w 0x4544b48a9b059a 0x11b428981050182 0x20ac3dc886110da 0x19c03980390012)))) (q (q (q (w 0x19d44698aa30f22 0x19ec4d186790c4a 0x8042fd828705e2 0x22654684b70e9a) (w 0x6cc1a68ca50251 0xa8437180110a32 0x1ff43098611053e 0x41406580c50192)) (q (w 0x12dc41587b910c2 0x8be2e482870072 0x1a3402e83cb0119 0x2cc064834d8c26) (w 0x145407480e70172 0x1ee4430822f02fa 0xa1c01c84b71056 0x2cc035834c845f))) (q (q (w 0x5f40ba80e303ca 0x18bc16b810a869b 0x2341c3855501c2 0x18d402e83cb0ade) (w 0x11041a685190dbe 0x1724117846708d6 0x21844a584e70112 0x19c01c882b0f72)) (q (w 0x19d44618aa30f22 0x19e431286770c56 0xbc433d86231346 0x1d3410085fb050e) (w 0x152c0e2405d896e 0x80416d819300b6 0xdbc19e83b88113 0x244a58a5908fe)))))) (q (q (q (q (q (w 0x38a046ca8d00e6 0x21430981e5003a 0x42c08380970102 0x185405b82d704a2) (w 0x19dc31586751186 0x17ec17886790c4a 0x111408240818402 0x1a3405c84670842)) (q (w 0x13142d284a50102 0x25fc1e5808d0bba 0x20ac3dc88610ade 0x1894551803903b2) (w 0x22433d89a30cf2 0xbc433b806710ce 0x1e443a682010bf6 0x151c4994081896e))) (q (q (w 0x21b44338081010b 0x2a7c283850b0a12 0x2aa425b828700ba 0x17654681d90336) (w 0x15b4040c08510cd 0x7640cd8aa900ba 0xbc433d89a3151a 0x1d3410085fb050e)) (q (w 0x2142b6405d896e 0xbc433d89a3010b 0x1d3410085fb050e 0x12dc433805d0a0a) (w 0xef41aa8b5c8113 0x22455483d90c1a 0x19c039800909ce 0x288a044c05d151a)))) (q (q (q (w 0x20455440e18bf6 0x21b4040c51d07ea 0x14140448a9f01c2 0x19ec45d89a300ba) (w 0x17ec14382f10cf2 0x12dc3a682011546 0x2162fd808480bb 0x2261ec852716b1)) (q (w 0x20443380851552 0x22ec4d180e110da 0x17ec17886790cf6 0x2a3403380730012) (w 0x12dc3a682011546 0xd5419e40818a0a 0x42e0eb8010810b 0x10c41dc836f0969))) (q (q (w 0x1cc04684c50bc2 0x2360048085151a 0x257c16f85470be9 0x29b437b886f0b4a) (w 0xf041ea84c30ae2 0x219c0448aa9011a 0x1cc004894b0bf6 0x2262828791151a)) (q (w 0x1bfc33f89d510dd 0x2362fd83c10ae2 0x29642f084310989 0x2341dd836f0622) (w 0x22428e85231552 0x1414040829b10da 0x2a3403380731296 0x1d341008aa30f22))))) (q (q (q (q (w 0x2962040c05d096e 0x178c044c4c318fe 0x2a3403380731296 0x2d8202ec08100ba) (w 0x41418080b3005e 0xa744e280e501ce 0x218427388dd13ee 0xe425b882b0f72)) (q (w 0x3202046c46d00e6 0x284c2a0853d0326 0x39c05b80b3005e 0x23741af89f701ca) (w 0x143c4338aa90c1a 0x1ee40468a9f0a0e 0x19c03980390012 0x11b40408791151a))) (q (q (w 0x268c31286750dca 0x19e445d80e10cf6 0x1d3410085fb05e2 0x12dc02e886d0536) (w 0x22dc499402f9546 0x144c288897f00cf 0x174c01783d91552 0x19ec45d89a301c2)) (q (w 0x11b414d82f10cf2 0x2a8c100805d10da 0x1ee443085fb0e9a 0x2a340ec84b71056) (w 0x1761a9833c805f 0x13145548b250901 0xe341c78547067a 0xde42a083050616)))) (q (q (q (w 0x4fc0fc818f10ce 0x19d432e86e504de 0x3041dd835f1576 0xa44b88949051a) (w 0x24ec5468aa1077a 0x1e44551893d005e 0x19d2040c933096e 0x319c176813f0c42)) (q (w 0x23614685fb059a 0x150c2f384c910d5 0x219c17886750dca 0x7e40fb818f03f6) (w 0x25a44d3802b153e 0x17ec146808d1536 0xd7c1de8aa30f22 0x4540758a8d0776))) (q (q (w 0x24f425b893b0102 0xa12046c02f1542 0x25a401581f9057a 0x242a082c115077a) (w 0x1e4454d82cd0bf6 0x1ff408281010152 0x20408a8a8d011a 0x2a8449e84b71276)) (q (w 0x23cc19e419b805e 0xadc0c781f902c2 0x2c0cd867511a6 0x41454d8101059a) (w 0x454075808d0ffa 0xef41dd87910102 0xbc49d8a8d1542 0x1312040c93d096e)))))))) (q (q (q (q (q (q (q (w 0x1b1c1838353096a 0x1441b78115193e 0x24ec1dd83bd0102 0x2a340178aa1127a) (w 0x22f44fe4081896e 0x17ec14d846d05e2 0x89428489e4811b 0x2a6c15a85f50ae2)) (q (w 0x25a4469895f1346 0x19d433b867b01d6 0xbc408a886b05be 0x9dc2d285bb10de) (w 0x21b42f185dd050e 0x5842988a9f011a 0x32ac3fe815702be 0x1ee443085fb027e))) (q (q (w 0x2a8449e893b1056 0xf045518791005e 0x251c20984c307aa 0xf64554820f1296) (w 0x12dc3a68a8d0102 0x61c26185e2820b 0x7e40e3821b0316 0x4140fb808107b2)) (q (w 0xbc49d8a8d1542 0x19a0cdc93d096e 0x3842e9856f0a22 0x19e433d88bb1346) (w 0x21b414d846d05e2 0x71c10d816f0336 0x83c08281f903ee 0x2041e083d91552)))) (q (q (q (w 0x2a8449d874d1546 0x21843dc882b005e 0x2a3449e85fb096e 0x16402d89c6805f) (w 0x3bc059810680cf 0x416264858e8103 0xeaa0b7c5270af1 0xf242b8419b8636)) (q (w 0xa76304889e845f 0xb3c16dca110bf9 0x67c3088646869b 0x440068688870f) (w 0x343d543f590fe 0x7ca210c8190022 0x440068121023e 0x7cc02487a28883))) (q (q (w 0x4c210444583ea 0xb142f382428843 0x110600984408487 0x125e24b8425081d) (w 0xb7c25582f31451 0x15fc1ca89ba85e7 0xb0c0fc45158af6 0x1c403b812e8aab)) (q (w 0x69403b81208c43 0x191e10881f303ee 0x1b1e011807d02d1 0x7ca37bcb8d0671) (w 0x140a3d1c1870306 0x109420548b78626 0x102e22f840a9217 0x7e249fc0770229))))) (q (q (q (q (w 0x11e4154497f82be 0x27960b0807e93ab 0x129426249ff9466 0x2bbc64585dc9423) (w 0x288e541857e9427 0x1b4630a86d10279 0x52545c3630749 0x310a54dc07700e2)) (q (w 0x24fa5acca3f0056 0x2d6c360493f81aa 0x259a5adc4890626 0x57c1424b6181ae) (w 0x300c2ed8b0898cf 0x32961fd831098ff 0x452655c2bf0509 0x2122656c0d5004a))) (q (q (w 0x169c44a4caf9436 0x1d742d387589967 0x32e62d3886a996f 0x90a638c5e718e1) (w 0x200a65dc2c5014a 0x12ac4064cbd8992 0xc242708b02997f 0x32540b181f69983)) (q (w 0x179c26784fc9987 0x8401381f6998b 0x17841ad8b0a998f 0x2c2c2f14cc98bbe) (w 0x33242e2842d060e 0x33360f4827c9997 0x1e8c0fb804b035d 0x333e0c381830262)))) (q (q (q (w 0x80c668c5070ad9 0xc1c541851e99a7 0x335e28e857a99ab 0x1a7625c83630d39) (w 0x131266cc06503e9 0xd8c2464cdb9506 0x1b5e36b84ec99bb 0xcea381c70309d9)) (q (w 0x337e2078b7d0016 0x1f3e30085470f9d 0x634670c35b0a69 0x49c1184ce38bb6) (w 0x184431f865702aa 0xacc15b801b012e 0x230c46981e103c6 0x49e0cc82eb0cea))) (q (q (w 0x234c0f1803b056d 0x49c33a863f9186 0x18fa093c19905d6 0x66429f463f8332) (w 0x339629284fc8caf 0x56427e818b03ed 0xb8409b82e299cf 0xcf41c687ae85c3)) (q (w 0x236c39a42e395da 0x11b43b348db8992 0xd6429a4ce99016 0x4e40e9899a99d7) (w 0x34c0af802c99db 0x30d42984cef80ee 0xc1c58d4c3586b2 0x297c678c4c51637)))))) (q (q (q (q (q (w 0x3f408f4cf39772 0xd8c44c4cf581f2 0x33e612c827c99ef 0x33ee25983710945) (w 0x33f622c835515d5 0x91267fc04b03e5 0x3406141827d014a 0x7da62dc07518b5)) (q (w 0x1c1c2c94cff99fe 0x7da383c3e91816 0x3152681c18b030a 0x15540d48115019e) (w 0x3dc4b34d0583f2 0x341e06b890701f6 0x4521ebc30507ad 0xb0c0d4812b019e))) (q (q (w 0x34146838c2102d6 0x22c2682c07d0bd6 0x1452684c30506f2 0x3344cf4d0b8a52) (w 0x265e0388996933f 0x45407d80f7023d 0x8742d282649a1b 0x41c15a85f70162)) (q (w 0xb54315892f12be 0x1fec23b8a3a9a1f 0x20041ce84bb150e 0xbe21c802e9a23) (w 0x2f0a59ac4531669 0x2ac24b4d138862 0x15862718560892f 0x3272585c4e11615)))) (q (q (q (w 0x180c5e04c9d81ae 0x186630086189783 0x19c239fc0130e7d 0x180451446718bfe) (w 0x302e25b8c0a9453 0x1b32633c0d918cd 0xc245de46cd8972 0x2fde2ff8bf6977b)) (q (w 0x3202650c9071941 0x18146694c81823a 0x1c562ff871499a7 0x2ec21f9c2f907e5) (w 0x13743854bb18016 0x1cde25c87368e17 0x316a62cc00918b1 0x18245e34c5b8012))) (q (q (w 0xe1e08c8386978f 0x342a664c99d1991 0x181446f4d0b8262 0x18a62ff862891bf) (w 0x1c4a18ec4bb0639 0x17fc3c14713860a 0x24ae300892a8f07 0x2c4a4d8c6031361)) (q (w 0x136c2a94b138c02 0x25de25b89768aa7 0x31ca5c5c4d91715 0x13643164c73822e) (w 0xbce30482f28c5b 0x2d324ffc02313fd 0x17fc37c4b4d8976 0x2d063038b408df3))))) (q (q (q (q (w 0x2b1a59dc6011675 0x12dc6064ac78c0e 0x345623d8bd6981b 0x303a638c5e918e1) (w 0x180c64c4c0f8c06 0x2cb63048b2c9933 0x26aa5b9c4b916e5 0x180c5ba49ab80fa)) (q (w 0xd36301834c96eb 0x2d92179c20f05e5 0x182459f4b658976 0x23de30088f6967f) (w 0x126e028849b06f1 0x2c82210c8190841 0x57c5d74b218042 0x346616f89b09a2f))) (q (q (w 0x7d268dc06513ed 0x13242774d1d821e 0x2d160048b449a3f 0x152c690c54911a9) (w 0xac27c8c289a47 0x349e00f81509a4b 0x7cc67f81cb035d 0x34ae18289ba9a53)) (q (w 0xe22696c31b09e1 0x33d408a4389819a 0x34c628285149a5f 0x912699c25504fd) (w 0x2c0b44d358152 0x138c2bd4d37848a 0xc6c4484d3989c2 0xcec22f4d3b909a)))) (q (q (q (w 0x34ae69585329a7b 0x34d269fc95f1451 0x34d608a827f04b2 0x26ac6a0cd090679) (w 0x3516029860c9a87 0x14d627e8b8d0a69 0x22925c6c3890025 0xcf26a3c8910a0e)) (q (w 0x13c1df88b1120e 0x109459448b180a6 0x542594c3070616 0x2e2428c4d498c7a) (w 0x283e03c8a0e8a33 0x47a5c4c11f1945 0x31526a5cca302be 0x177a6a6c0cd01a6))) (q (q (w 0x96413f4d4f84c6 0x141c4504d518bbe 0x141c44b4d53911a 0x4c62a4d559112) (w 0x4400986929aaf 0x140a6acc883001a 0x3345c946f78dee 0x352c6a6896f1727)) (q (w 0x33408a4d5b80fa 0x216c2d3885e9abb 0x1bdc2bb8a429abf 0xd8c2a14d6189fa) (w 0x35962d285a29ac7 0xde19b803719dd 0x33be0fb84d30779 0xc8a6b3c3e90b19))))))) (q (q (q (q (q (q (w 0x169c4434d6988de 0x75a6b5c88310fe 0x492030c55d00c2 0x137c00680110026) (w 0x35b6119873e8abb 0x17126b7c013023d 0xf244244d71884e 0x169c44d4d738eb2)) (q (w 0x12ac4364d75913e 0x6dc3204d778f3a 0x35ee08c80411af3 0x9926bec0bd04c9) (w 0x202a214c429084e 0x1fea6bfc8090b4e 0x10c45e94ce999d2 0x14c41ac8bdc9b03))) (q (q (w 0x360e28385d097bb 0x41c05980b700cd 0xb7c51440678212 0x28a44ed86189b0b) (w 0x361e4d1861893b7 0x9fa6c4c0290505 0x2e8611e8ba1004e 0x9c0ad8d6d04fd)) (q (w 0x36365ea868c9b17 0x117423083531481 0x363e2368c0a9483 0x364601180210505) (w 0x364e1ac83570bc5 0x365611e82330b89 0x2a0c6cbc55b0af9 0x9fa6ccca5908fa)))) (q (q (q (w 0x366e11d82c50146 0x9fa695cd2b0a29 0x58413e4d9d81a2 0x17fc56c86709b3f) (w 0x368606b8c5295b3 0x7dc61180531ac1 0x58437b807d130a 0x9b26b0c4cf1762)) (q (w 0x1343b14da38452 0x29c1db83bd11ce 0x2a8a6d2c45f08b2 0x24dc45784251646) (w 0x1d8a6d3c775128e 0xe340398a511806 0x1dd41978939077a 0xc426d4cda7134e))) (q (q (w 0x2a8c25884b314aa 0x369e3ba8da71b52 0x15e43bd85470ef1 0x19dc4af85f90a8a) (w 0x1cec16f820105de 0x290c1db876506aa 0x1d7c2fd84a50932 0x12cc3ba84b10622)) (q (w 0x83c4954da98f02 0x13b41898da49b57 0x80417786750da6 0x2ee42828d050eca) (w 0x17ec3ba85830992 0x239c16f8da70eee 0x2a8c23c875f0e76 0x179c3b44d059b52))))) (q (q (q (q (w 0xbbc33a88d3185e 0x369616f85fb0402 0x126c1bc890718b5 0x1d9403e8a43071a) (w 0x1d7c682877d1b4a 0x36a43b88aa30e76 0x8043c1449b8ef2 0x1174203877d0ebe)) (q (w 0x1cc39d8c690ec6 0xbc52183bb0eca 0x12fc55188e70ee2 0x31a66d4849b0efe) (w 0x1c743bd8dab0e75 0x1dd43af8b9d18d2 0x1dc424d87791b4e 0x44422f449b9b52))) (q (q (w 0x31a61938477077a 0x2dda24dc49b0f01 0x2dde2fd82df041e 0x2bbc3af877f0a0e) (w 0x10c439d8aa30f02 0xf644a389370ef6 0x1ddc24d83c107aa 0x26c224dc7751b4e)) (q (w 0x2a22682c2df13d6 0x34626d2c49b092a 0x17742f185a5050e 0x169c2f2877c9b4f) (w 0x1d9c6d3877f1a0a 0x116422e835501ae 0xc4452887811b4a 0x12c4259876f0ebe)))) (q (q (q (w 0x126c3b68a890976 0x33ba24dc4a50eea 0x343544cef80fa 0x341643b80130022) (w 0x3696009800d0241 0x369e421814b0ff1 0x21926d4c51d1759 0x282c1354dad8992)) (q (w 0x8a4264814b0cae 0xe0420b8b569b5f 0x163c1a281790a36 0x13bc27985430b26) (w 0x13240cc8daf03c2 0x198c37488d91282 0x8a4135865f139a 0x297457046638296))) (q (q (w 0x2d5e114881c94bb 0x8626d7c06f1091 0x6bc0fa42198296 0x5ac00480231b63) (w 0x36d600880149b67 0x44009800d0d0d 0x4c1fa4db790e6 0x5340a189c887eb)) (q (w 0x31e663c85fc829b 0x36e6405814b111d 0x36ee1aa835b114d 0x36f61a88357114d) (w 0xbba6dfc6010e69 0x19643864dc18406 0x8c612582310b6e 0x51c08285af0251)))))) (q (q (q (q (q (w 0x654281861110aa 0x4fc00e8091007e 0x31ec6d189c10566 0x1ed442d878f0452) (w 0x232c25d882910a2 0x19d432e88d30e02 0xcfa048c60305da 0x45454b80770dee)) (q (w 0x4fc06080eb0332 0x31ec6d182b50566 0x19d432e88d31196 0xb3c1ce82ed0122) (w 0x1dba048c2290c06 0x216c0488659851a 0x139427085dc8123 0x12c021810a9b87))) (q (q (w 0xc6c1b188888087 0x2222085c3ab0752 0x79448188050296 0x371e35688989b8b) (w 0x3726356829d05d5 0x2556356860312a9 0x372e30486071139 0x352a6e6c28f1661)) (q (w 0x328a6e7c997133e 0x4dc52d4dd199fe 0x24b6496848c94b7 0x24226e9c6030bf1) (w 0xb644c34dd58cce 0x16dc5ea870c930f 0x50428b4dd7849e 0x169c2d986d09bb3)))) (q (q (q (w 0x58c58246d18bea 0x78c00d8154960b 0x740a9415583c2 0x183c31d815482a7) (w 0x121420a8a1682ab 0x2be469384ee890b 0x183c369863b0a0e 0x349e374853e942f)) (q (w 0x1bda6edc07503e9 0x26d433b4ddd992a 0x377e0af81f6936b 0x285250fc373143d) (w 0xdcc1dd4a158e02 0x378e07b891c9bc3 0x33926f2c51d0bbd 0x18c42ab4ce582b2))) (q (q (w 0x335c0e585148aaf 0x84c10887b68c63 0x118c2528a1c9bcf 0x216c6af8c111362) (w 0x37ae075896e9bd3 0x234c6d182b50182 0x26aa6f6c2290cba 0x7e461080090056)) (q (w 0x37c6107822e9bdf 0x37ce03e8a8d1195 0xf642a28b410b6d 0x17dc2fc841f01ba) (w 0x12ac083870d10b2 0x31c3c78613154e 0x7e409f826f0ede 0x63c0ce821f044e))))) (q (q (q (q (w 0x2a3454e89ef056a 0x213c3da88291196 0x18ac33a88d30cba 0x180c176867712be) (w 0x14e424640dd859e 0x37cc06e4df58bf2 0x180c3fd82ed0cea 0x160c3fd8659059e)) (q (w 0x37640988570bca 0x20ec42b84cf0121 0x180c17686751bda 0x1fec32c885b059e) (w 0x2a0a048c81301ba 0xf4438940dd8386 0x2c362528b0c8e27 0x30a26f6c5e51539))) (q (q (w 0x251c2624c298046 0x105e20b85b89be7 0x288a2dcc63b0c1d 0x24442f4df78a4e) (w 0x37e6114866a8123 0x277a6fdc20316e9 0xd1428d49df8a8a 0x1d2a28dc4ef09e6)) (q (w 0x192c3564dfd8402 0x38061cb83109bff 0x195a4d0c57d1342 0x183c367854f027a) (w 0x8a4113860b0c22 0x1b9431f82b305a2 0x19d40a4814111a6 0x66416786ad1bfe)))) (q (q (q (w 0x37fe32c8dfe8c7f 0x37fc0a586590c7d 0x20a442b81991bfa 0x1f843fd87b510a2) (w 0x246409885f0122 0x65c0a4814114f9 0x66416d41498322 0x105432d83f08323)) (q (w 0x163c20b8592832f 0x105e21589a085b7 0x15fa31fc4630989 0x37d415b465b87b2) (w 0x19dc46986bb12be 0xa843db49a18cea 0x156c5da4dff853e 0x16025dac57d0afe))) (q (q (w 0x168a4efc5df13be 0x9fa701c279166a 0x18e42de8e03046e 0x380e0fa81a50f6e) (w 0x922702c1990565 0x92615b82b3012e 0x9f467f8cc71889 0x332a703c16118a6)) (q (w 0x164a664ccc904b2 0x6bc0f94e098992 0x63457f4e0b99fe 0xe061c0855895ff) (w 0x19d414c88d30491 0x49e0cc82ef024e 0x13245668a090a85 0x1854371851a9c1b)))))))))) (q (w 0x3846107874a9c1f 0xbb4709c29b0edd 0x180c46586751c2b 0x2174409885f059e) (w 0x7ec1438e069c2f 0xb3c3018bc105da 0x386e2ce82849c33 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(23,14630510679),(27,569517103203583688025312657543),(33,584376614251204040031361687691),(46,1035947225669755014),(48,72543076295233322559553674),(51,3166841946425577600608726120151796729356886022),(64,85837127803408787347546131),(66,1049465171377447046),(68,9187505488733301489803),(70,36574175471426185153871897),(72,117660227911766),(110,9187573055923462897873),(112,113643491624267574021652505),(130,13651113095330943262770),(133,827013462945659626067772170254),(143,91819019944070),(144,94018043199622),(145,98416089710726),(146,124804368777350),(147,95792025181538502719688635937603803228816682808344610),(148,14905419600110310195234),(149,92918531571846),(150,95117554827398),(151,99515601338502),(158,194621209362531),(164,2028404386284037923464322595741730),(166,2170472873464402218495466168180754),(168,10846928735012546469894),(169,10847144907794660253719),(170,411078048925814595148352666896638757109794),(179,819750800968704134),(180,1035923583082487942),(181,1035927981128999046),(182,1035927981531652230),(183,1121528814205796553),(191,127243279689435022388150280),(200,38689574254271261716135983),(203,14942281583953877557266),(205,100949106390486919353589774),(207,10994520702001000833034),(208,2150183021712667094620374800023562),(213,102266259734699),(214,95669055742090),(215,102266125508746),(216,102266259726474),(220,133604085973038),(225,1121529914053157077),(226,126034501461787381667807244),(228,103915594293390),(234,8744666513181148037259),(267,16107577518),(268,31435871654542306642878486),(279,111225898279992691517685777),(280,36272091640008663909163026),(288,837771247731761298),(289,56826413423925238221193362),(290,1089973376486105234),(292,52174511276858908223245567086349860904),(296,126034796609696959604080660),(299,1035943925054292115),(334,16107184252),(338,16644513974),(339,1441222253261217809),(360,11585118260682304167978),(365,921139219441970303187357696050),(368,1548474),(369,569519219266552935536223912070),(377,37783101309053011734274065),(385,14794739153262386675778),(398,103375480398456633684475911),(401,247614002861602096447494873094),(402,2069053393575331976329668780900358),(419,21542994014),(422,563001634427650090),(423,11677712430),(432,2028466290842674116885172300431366),(434,127007620407462),(437,12175256455500821782538),(448,13429788193594314154028),(451,163425616307353245215308726278),(452,101167352160403),(464,2332742054721694262400277683683342),(487,1859699),(491,132505044328590),(497,2028466291749516060052333485178886),(504,12470404365078758055954),(505,282280555275775397087943393298),(506,8929251051358054056050),(517,65894427117316265315844242),(523,8892357585753643548848),(525,14056963983500848717912),(528,837768498281513018),(532,7859263338288086687922),(542,8043757811619606397129),(544,8412526042313250930856),(546,792729753094414482),(557,1121528813870399686),(562,122408203798455938494070850),(564,9187523509179930837204),(570,1121521666105204940),(578,2028476197083329784508317662986258),(585,1026938926232289430),(587,133055739748507),(589,14831837208),(595,1121529912375042229),(606,1837520880809984078),(613,194620672491619),(614,17115737447974693725267195275279278097),(615,1982691),(616,1884387),(617,136355079839911),(650,132506721845420),(651,13282160193960348811304),(652,2434149150677748454006948261855266),(653,891425031574052344718489354278),(655,132506654998729),(662,1117024664621465800),(663,1117024664621465768),(664,1080992019110232232),(665,1117020816129196200),(666,9150666051479267508390),(681,2535581007851665260734022372622370),(682,842269348727054478),(683,2271899778577775211286597128749090),(684,13429788193594314162220),(686,124806650757288),(687,16108069036),(688,15906611372),(691,842273746773524627),(697,9187577559523492823249),(731,13724918087124272185396),(732,10884029392041627942946),(737,136355885498580),(738,134706416484532),(739,38690238422652149052342320),(766,28992077918),(773,14351864145614343323654),(774,8486466158039661658246),(775,14315123789751604543522),(776,14942159955973048975366),(777,15089733908562725388294),(778,15089887040847405711394),(779,120410684440718),(780,13577366650333239574576),(781,3023169),(782,1544765462205054998),(783,3547451),(784,99517547561103),(785,3481873),(786,3449113),(787,3547417),(788,4612231017210527285304),(789,3416349),(790,2454431560583041301546289728946210),(791,14499591230488700059682),(792,9187564043776405405867),(793,14794739135668052885538),(794,14499591248083033849922),(795,3187043),(796,9187573042176412975271),(797,3186983),(799,14765654105),(800,2028384577127457100133599765872650),(801,14647165200672710262850),(803,1085463729074913426),(804,4722636724688360972302),(805,1445681871819456550),(806,3449191),(807,69519986937908557633470598),(808,4722789847626051534862),(809,3547439),(810,819750800968704143),(811,13355929156955920621615),(812,117653516001335),(813,132506722099376),(814,3383607),(816,1364621477110136854),(817,163354646046384696539016463816118745096239),(819,3547447),(820,1441222257623359536),(821,4722789854223926706202),(824,14020088512500852293692),(825,80273610948675),(831,3547457),(832,14942313105852063088706),(833,2028448957264014187361744988487686),(834,80273610948709),(835,1035908187906162790),(836,1089951383434608754),(837,1080944184179867760),(838,15052993570294320398402),(839,1878064824006098994),(840,80273610948636),(841,1116972981198831736),(843,3023183),(846,4722848418062922276878),(847,3514703),(849,109412029912708484048576559),(850,3187027),(852,80273610948714),(854,1441220604195176496),(855,2810177),(857,3449175),(859,3514711),(861,3383643),(862,3416411),(865,3514715),(867,1035941725024346255),(868,1544791853705740358),(869,114363102478407),(870,100949254004974105169363023),(872,4237315833064323790512311869682493201234329634),(873,3383655),(875,1508763056686776390),(876,134706416525492),(882,3383659),(883,1040449725315760270),(884,3481963),(887,132505110683753),(889,918844286824349742),(891,8523413693231168536710),(892,37783396497502685851615326),(893,73148498570860252624249006),(894,824256598411174023),(896,3383667),(897,35063091988392191936053318),(898,3449203),(899,284755831186615783449415794710),(901,297140974714950986839901093940),(903,4722929496600915443760),(905,1035948325181448397),(906,37783396492986990253768733),(907,13577380161132188794897),(910,74962293182703809416749256),(911,74962293182703809416757448),(913,1508769654561849426),(914,63145348290971402350547985950191345693),(916,8523377664984039940300),(918,70375052902448),(919,101716705263788),(920,113809789468811),(921,28186771550),(922,28455207006),(923,38689869442725882091987023),(924,1085489020191482032),(927,1026919683100868776),(945,80273610948632),(961,4612231017210325631005),(977,101716571013289),(979,819735405792378934),(981,837749804301860922),(983,981899081869263046),(985,927821796849270862),(987,963869287847886934),(989,981864992377716826),(990,36573511334576542389084185),(991,125903880405126),(993,1441222253462618141),(995,133603012305043),(997,9187568547375093317812),(999,4612194984016132948048),(1001,2941275),(1003,98967590600828),(1107,1094495120471548102),(1108,11677868081),(1109,196819561537603),(1110,196819561537571),(1111,125359158403281),(1112,69520872404140442883547270),(1113,11807037737636243415069),(1114,1445712661903589414),(1115,127008760971335),(1116,68725785362461),(1117,3449209),(1118,3088705),(1119,3088753),(1120,1441214009541328913),(1121,3383599),(1122,13872496542763753201752),(1123,28723642462),(1124,23287824478),(1125,27717009502),(1126,4722911475605470642232),(1127,13872528070710125060121),(1128,36574286196931022469922886),(1129,3383611),(1130,2028448957264014187371642338213922),(1131,4722911482202540408888),(1132,3481959),(1133,38689869460746878073749542),(1134,114363102093451),(1135,4464634545523806421080),(1136,15200693644017212915768),(1137,100615380738099),(1138,74962256293719262832951494),(1139,972895730972352647),(1140,8523422700980246069390),(1141,8412692695292820635790),(1142,132506722107596),(1143,24764219486),(1144,38690090848697360352673840),(1145,119860392173706),(1146,11142297321521979711530),(1147,309519165923712734181814820878),(1148,1661854653933240358),(1149,1441222257086496815),(1150,4722789852024635015190),(1151,131948912025659),(1152,100617260548135),(1153,11142315338119512449038),(1154,911162559004888571988586995760),(1155,118209782169742),(1156,1396182408629731366),(1157,995415378779332754),(1158,4722888963654916227154),(1159,136355885252793),(1160,132506722082992),(1161,309521583996834513706558095408),(1162,574470071142725062103885766746),(1163,2629947),(1164,1044962122311065775),(1165,963866537121988686),(1166,963850593868234838),(1167,819733752497750062),(1168,657604169671082030),(1169,6715272446999947296814),(1170,3481935),(1171,3449143),(1172,3121473),(1173,37783101309055213106495517),(1174,232760536037143348928926007322),(1175,3416379),(1176,316950432973840415854866948125),(1177,119861129740383),(1178,80273610948732),(1179,1026942225773895887),(1180,1040449725382910154),(1181,981863339888590894),(1182,119861129502799),(1183,118209245298823),(1184,3481903),(1185,3505133601425021083662),(1186,20771479611372406942638275606601916430),(1187,125358554357967),(1188,981902378725531702),(1189,125908712865887),(1190,544999332492312632),(1191,3505129099475332309014),(1192,9150012935513577930774),(1193,3383639),(1194,37782916774041237999517744),(1195,792729753295634571),(1196,1117010361103884343),(1197,1117010367546572857),(1198,1040432131183337622),(1199,3416445),(1200,986407080079573139),(1201,113811266068650),(1202,14315123807345938333762),(1203,824241204979908742),(1204,102814740168794),(1205,96217603424395),(1206,102816082477195),(1207,113811198787734),(1208,8043744287073070301279),(1209,9150283194377475915866),(1210,3383631),(1211,27506309415048039130251290),(1212,1121524408642306150),(1213,114907287519310),(1214,9187528005075795230806),(1215,824254950485901447),(1216,1544791853705510950),(1217,1044962120432017583),(1218,1040432130981970062),(1219,15089999657227509891106),(1220,8929260079443331440723),(1221,499771),(1222,126456320278589),(1223,842269348726947979),(1224,11677442094),(1225,868413),(1226,13208413754460270542886),(1227,102816149790859),(1228,972895731307430035),(1229,74962293209726508034556072),(1230,16711983288),(1231,102816686727315),(1232,53337869788816368869501550652037750810),(1233,3481969),(1234,309521584070648513799190675530),(1235,127007553347719),(1236,94905289007684416478355482),(1237,981898531509231754),(1238,981898531508961418),(1239,209465555517496),(1240,563013731270230072),(1241,31133344988682524920258574),(1242,11843386224801097809980),(1243,13688060625574446301264),(1244,38690090848697360352739384),(1245,15906472108),(1246,316950433453554850310979813432),(1247,1445688469694595098),(1248,34760122461037761619271706),(1249,284758549978280187073805991950),(1250,3122240455364105195389349438561857214248787978),(1251,2028404384168011861222355525255174),(1252,2170465435547780508135207559380998),(1253,113643749955256794804297784),(1254,3416435),(1255,3088755),(1256,11142315338119445266446),(1257,136346555850807),(1258,977399329055998120),(1259,4722636725238720970766),(1260,37782879894063338901086222),(1261,37783101309053563100954672),(1262,936862532081139847),(1263,63143380716532037536631632982621265980),(1264,13651153631026661179442),(1265,69521315265629591570571398),(1266,69823066965553753801965702),(1267,102266461053066),(1268,18136064235225958058344462),(1269,16643465271),(1270,1445688469694529562),(1271,4612113892831339560986),(1272,9150422825756194070571),(1273,1085492868750647503),(1274,15680308985535077679152),(1275,10335928343),(1276,13208332681418425950255),(1277,136903694131305),(1278,113643491664804369251631160),(1279,532377693099126095157727977610),(1280,37783175041968518790848534),(1281,309517654766519280688571850778),(1282,96218677321870),(1283,11585073225236054728730),(1284,3416427),(1285,2974007),(1286,1103514963975757970),(1287,132505044328583),(1288,14497218653),(1289,616567892894588977933123772566),(1290,562165746292053944971454513336003915743298),(1291,4605268598939598189212183455571010747722170402),(1292,1612416766616289350),(1293,927808051544481870),(1294,132505916866767),(1295,8080624277619236724887),(1296,16107552817),(1297,1085495068847669424),(1298,16106528815),(1299,1396207697464320022),(1300,14020088508102268911676),(1301,8117553797862142460051),(1302,3023191),(1303,1089990964712218714),(1304,8412683686994054316182),(1305,8486470663288824971407),(1306,8486470663288824971398),(1307,118211393167510),(1308,8412683685344585539734),(1309,1026942225773961416),(1310,120411020501200),(1311,118211594215559),(1312,8412710711340798935190),(1313,114363102478511),(1314,936862535503896711),(1315,1085485721589465289),(1316,118761685573767),(1317,120410952851598),(1318,131953543487656),(1319,74962293209726508034818248),(1320,125358889951436),(1321,73148055835488931839885447),(1322,8523391177981945307337),(1323,16926990832651539952484374),(1324,136904500256972),(1325,16644513965),(1326,68916926151810173283926151),(1327,9187568547375831777492),(1328,125359158419656),(1329,995415928669397142),(1330,930969599781064652067789275161),(1331,136903694680169),(1332,136903694032953),(1333,101717040849064),(1334,75264635363109006095352008),(1335,9187559531376926834827),(1336,1914089222441615402),(1337,113813011087535),(1338,132505044336838),(1339,8043744266731232739423),(1340,8486326530506415587462),(1341,125908712800351),(1342,16616688732438838669006218255830958086),(1343,1117012568180719711),(1344,8043708237934213775455),(1345,132506453704913),(1346,1121529363693240532),(1347,981897980679020598),(1348,119860592631832),(1349,100949253964441708053258310),(1350,119861130412127),(1351,125908444364895),(1352,7896134285344537362527),(1353,117661569466463),(1354,117661569376272),(1355,963883581632667694),(1356,1080981572138434655),(1357,96217066496016),(1358,981902372282785819),(1359,1035947775424774239),(1360,981902378188660782),(1361,119861129502744),(1362,100067235536942),(1363,940872212958198064136441004061),(1364,1080983771698561119),(1365,977398780709625990),(1366,4722636731286236299290),(1367,1121530462063894697),(1368,136905573990569),(1369,131952805003313),(1370,4722789871818260496410),(1371,995415928132460742),(1372,136903627784342),(1373,175930249510941),(1374,7505387856700126030729720984199195),(1375,13356005721448725102666),(1376,1121528813870252208),(1377,132505110650929),(1378,931003754997659810073753878577),(1379,113650834045464184061886489),(1380,1085495068847743184),(1381,1040449725517127830),(1382,27918336094),(1383,972895730904776839),(1384,4722789864670293966862),(1385,1085494518957400233),(1386,1035925232752582790),(1387,4722789854223926640666),(1388,4612231017210527318076),(1389,4722929496601989464156),(1390,238052656480285),(1391,13577744960948678787176),(1392,118761685926023),(1393,114363102478471),(1394,175933739761724),(1395,132505044336775),(1396,1950088878576943126),(1397,8486475169637500305608),(1398,8486466158589753508040),(1399,75264635363109006095343816),(1400,136903963369680),(1401,8486331036855090659496),(1402,15906570445),(1403,9187573055923462799573),(1404,13208413754460270772294),(1405,950360688727310483),(1406,1121523315976634537),(1407,1040455771153162409),(1408,1121523315976364201),(1409,8560329705974331457736),(1410,1040455772629491847),(1411,1121530463808970968),(1412,1044962122311327951),(1413,1080992019110232231),(1414,14020628999432590827580),(1415,4612231017759879962649),(1416,9187564043226448634064),(1417,4612194982365254606896),(1418,7302553858654636807934968194465862),(1419,9187514494833246453960),(1420,1116992766971658265),(1421,131955691233486),(1422,12214313014),(1423,1666466560019808338),(1424,118211594018951),(1425,1040450275608510671),(1426,1121528814205984976),(1427,1612380482799722594),(1428,1080982672120635598),(1429,827009236169686802115452338255),(1430,1441214006856900633),(1431,101167352135815),(1432,70375052869680),(1433,114852675792881974466011165),(1434,119861331779735),(1435,8486479672687237652682),(1436,1364623676401860634),(1437,616559428347343398083389521968),(1438,1094492920239800467),(1439,4464621029226359226415),(1440,8892393607397393498168),(1441,810743601982406702),(1442,119859250946183),(1443,145657470096019569166547312004427082432546),(1444,100949106390483070995275783),(1445,1040449725516931207),(1446,2170475350252355925755882562535503),(1447,576529478088851485),(1448,70375052902456),(1449,132505111232621),(1450,8412683685340961161351),(1451,837732759723499571),(1452,73148055835466941607329927),(1453,492728548786953075409384194062),(1454,69521130771167260804972683),(1455,569518312424587249826945130696),(1456,968374534997622918),(1457,2271889873848535090615370251567138),(1458,284758853980834210783664201807),(1459,69521315274641193637101768),(1460,4612231017759880208409),(1461,4612231017210124394521),(1462,74962330121229603719151814),(1463,75264524642109967228846280),(1464,940909693458729988909940834361),(1465,4722848418613416312911),(1466,68725785452592),(1467,37783101295544413486030865),(1468,4722875446807511892016),(1469,114852675792886373922201692),(1470,8929206035155875692742),(1471,130305953980554),(1472,916177787583101432530488442964),(1473,118207567044679),(1474,1630361895557636173),(1475,1012658830855501803807421095942),(1476,828762946549137542),(1477,2535600816102142132265419658395682),(1478,8412544060559849750675),(1479,1040450275608019079),(1480,226507985715248),(1481,101167351947411),(1482,11806479223655571611689),(1483,1121515068766748853),(1484,1103507267192979656),(1485,8929264583050610270409),(1486,14832845001),(1487,1040455773300793542),(1488,1094477526137757831),(1489,9187564044322335940742),(1490,136904767873081),(1491,127008090284167),(1492,118761685827719),(1493,75264561522081818073440455),(1494,8560329705972183711912),(1495,8929061901822569136274),(1496,1089998115900416135),(1497,136905574121529),(1498,75264524628591471362441389),(1499,8560329705974532849870),(1500,9187568547375831818456),(1501,75264561580636860640370904),(1502,1121529364297220297),(1503,1441222257891827768),(1504,175930249535536),(1505,134706416484541),(1506,9187568545176003158217),(1507,4612194984014522048529),(1508,1121523865061089449),(1509,1121523315305275561),(1510,97318457401512),(1511,117109666349102),(1512,136903627743435),(1513,616567288431679170618536394952),(1514,15089945614031377539106),(1515,8929206035155875651785),(1516,936862535503929483),(1517,1026942225639629000),(1518,8855486620551492485288),(1519,1094493471136735379),(1520,132506722107595),(1521,9187564041576107335884),(1522,1094493471136465043),(1523,1085495067505270953),(1524,614091105752709610040880390344),(1525,133606837706953),(1526,1026942225236975816),(1527,9187564043226314367183),(1528,544759813907237043329574289551),(1529,13208332681419164295238),(1530,38689869249053503781265430),(1531,175930250043445),(1532,66499000698578623949652118),(1533,13355924648406880313355),(1534,1040455772629557383),(1535,1044962121035997319),(1536,1089990971155439762),(1537,1040450275608486035),(1538,74962256293719262833090758),(1539,1666466560019677234),(1540,100067437764751),(1541,12618090910408166268950),(1542,12618090910408166268998),(1543,562982392235900954),(1544,4612231017210124402744),(1545,8966090515553747280019),(1546,1441222253462593561),(1547,819754099772031030),(1548,13651153631026661310546),(1549,1085463729074946190),(1550,932356186829086859),(1551,981904030141407378),(1552,8486322025257252274310),(1553,837765749099577482),(1554,1044962122311000233),(1555,114363102445743),(1556,1049465169229701263),(1557,1040428282691272873),(1558,614091105752709613889171071176),(1559,94905289007702009469853725),(1560,1103514961828012178),(1561,972895730300936330),(1562,70428415436174596618125454),(1563,96218677100583),(1564,8620303888645783627377463232553007),(1565,1950085030084952078),(1566,31133344984174525769981966),(1567,28714165179373609868795926),(1568,3505133605823738855446),(1569,73148055835491134084399250),(1570,98416425255046),(1571,69520097636387947350704262),(1572,837765749099683982),(1573,114852675792886373519163437),(1574,28714165179367012799029270),(1575,69521315270132641979064454),(1576,66499000698578074529382538),(1577,1040432681274695830),(1578,788210208669253766),(1579,1085495065357689003),(1580,64987400589598832329089163),(1581,7933036814229268979851),(1582,4722614207239979999254),(1583,981902926401323098),(1584,8523413684433464967302),(1585,1441222253462552605),(1586,34760122465543010514051094),(1587,968374537145409671),(1588,118211460325577),(1589,1040455773166624934),(1590,69823804979453883109982342),(1591,599232499111764944048062873734),(1592,968382784086392978),(1593,2089335797133173826439968242941962),(1594,13651113095330943262802),(1595,837731656990597167),(1596,4722789847626051567654),(1597,11437499272096421175334),(1598,125908511481958),(1599,75264155684704447117074579),(1600,29922832695026112912244742),(1601,1396146123604959254),(1602,1630414672719790122),(1603,8486339975326613233703),(1604,15369633904),(1605,128107534688406),(1606,6309349475392850165786),(1607,1121530462130905270),(1608,599232499111764944048062873743),(1609,102266259726479),(1610,127008760782983),(1611,113643749973274493660758072),(1612,1441220604195102737),(1613,8855274920576304275470),(1614,100615448510550),(1615,117659959222411),(1616,824243403734728790),(1617,101167352037514),(1618,8412683687543608770707),(1619,133056410730662),(1620,1121528813870399654),(1621,842273747109200022),(1622,118210855911559),(1623,1089984367642452046),(1624,34760122461037210118594582),(1625,1089939837421527146),(1626,121510666264714),(1627,133049028091920),(1628,8929205985121787617370),(1629,56826413423925238221193367),(1630,8486321992267675230262),(1631,819706265579470877),(1632,1040457423172321486),(1633,1040455770549117063),(1634,127558852501670),(1635,96768768532615),(1636,616567288431679170616388640935),(1637,616567288431679170616388649127),(1638,6789226075725338370219),(1639,102266997956777),(1640,111225898316026438285582384),(1641,13577348635934797389871),(1642,132506655162569),(1643,1121528814205984944),(1644,96768768688143),(1645,1085492869287575764),(1646,104576031423286146071388186),(1647,4908912642396202648349303235002568),(1648,1117024664621359272),(1649,131957033476281),(1650,1121523315976298665),(1651,1040455770481959054),(1652,1117010367546597430),(1653,1117024664621293736),(1654,74962293182682366792278184),(1655,9150634513636217192623),(1656,1080984871345234126),(1657,75264561576133810768773326),(1658,120407731691654),(1659,68175828475979),(1660,1103483076057931942),(1661,986403780873633931),(1662,8597218685024632193230),(1663,96768768655499),(1664,8929061902373466046630),(1665,128104850071694),(1666,98967590600810),(1667,968376736503939206),(1668,981898531710288010),(1669,136905372336297),(1670,842264949606695046),(1671,69289822828910869462437631637948964890),(1672,8154438261760695328822),(1673,134706416558269),(1674,9187568539678377894089),(1675,73146875099735434166681735),(1676,563013731270197277),(1677,10334953487),(1678,96768768688283),(1679,13208386729564038815782),(1680,153825742750172195952898288667683769876514),(1681,18777556488058129388781529378379333666),(1682,128106460790951),(1683,1914089222441812010),(1684,1067455378080784550),(1685,74962293214230104172232872),(1686,13208337187767973437478),(1687,986380137682550918),(1688,132502963716201),(1689,851281496925184150),(1690,74055635513298410416554126),(1691,599232499111751435999570624679),(1692,16175112368),(1693,1035941172315086919),(1694,69521204589668203077222534),(1695,15385147569556775731260),(1696,569518312424582741825109966982),(1697,569518312424582728630970433670),(1698,69521130766643865874161798),(1699,1117019159747502185),(1700,14462490573459618586630),(1701,828762948495360138),(1702,824254949210833034),(1703,1121523863249158325),(1704,9187523484988258820246),(1705,9150675058121249792105),(1706,1117019159009247337),(1707,564555066033151200969620537478),(1708,1116991675178483832),(1709,932346290217803914),(1710,100615649910926),(1711,1089988765688963158),(1712,73148904457777767224107183),(1713,13355924648408021327914),(1714,1094498968359288949),(1715,13651113095330339184727),(1716,20106601897586539520666268628722851846),(1717,136355684065397),(1718,8412557571359201657000),(1719,68915413320611904489603206),(1720,134706416476340),(1721,1089984367172657233),(1722,1090003059340124272),(1723,1117012562744901725),(1724,2028392006581302911773276692037642),(1725,247610677466957843638193053736),(1726,73752297262757529670533266),(1727,9150675031733708955702),(1728,5050926655077383331691285249196232),(1729,113643749955257346237980728),(1730,14020088508102268911645),(1731,15680295474736128458800),(1732,896317493198766215),(1733,68915671629080378624761991),(1734,2292159898610742275262896285294626),(1735,103367622207080622914215958),(1736,101167351849095),(1737,136903225057464),(1738,1103498469489172659),(1739,1085481873164337325),(1740,9187564041576442626221),(1741,6936818046012461760659),(1742,968375087236792467),(1743,1040432681274720431),(1744,1040449723772100783),(1745,11437499272096421175318),(1746,8412526040113959207050),(1747,8486430115490425069607),(1748,75264524642109965081100456),(1749,37783101309055213106339857),(1750,8486484121854260568154),(1751,8929151935873978343439),(1752,6862981525173181726858),(1753,569508639837294579293726507175),(1754,68915413320611903080284176),(1755,1035926881885814886),(1756,9150620988537844391975),(1757,1094502817254269129),(1758,1094495120404390089),(1759,233104854622302),(1760,1441222257086529583),(1761,16711983320),(1762,91282385702865980080119822),(1763,1441210158834712624),(1764,11806997104073990668336),(1765,16644964481),(1766,576527279065587760),(1767,842274297670402223),(1768,828762948562706598),(1769,1711436585126035516),(1770,1950125162796302374),(1771,2434178864865948503441732438204450),(1772,891350682082698669771368816679),(1773,932341891634380939),(1774,8523413693231168536719),(1775,824255500577259655),(1776,986402681496125579),(1777,7896048721899419648086),(1778,1121530463808970936),(1779,8892294512816187367510),(1780,4908939875867808660333392436887608),(1781,113811198754843),(1782,1094492362967048219),(1783,69521278340602505079373966),(1784,13577380161131920351249),(1785,1026941675816779983),(1786,517286689427102108695301729244003095109658),(1787,9187564041576107286704),(1788,38689869402176441069002778),(1789,563012082136997935),(1790,117653515935791),(1791,9187442420744721891414),(1792,1067478470845169864),(1793,186346119816440083542518367503231674789393712565805142),(1794,11585037196439035723823),(1795,1040432681274704047),(1796,13651108587333000773682),(1797,837766299459616934),(1798,38689869460746878073782314),(1799,487304290122605574901487157182466651111458),(1800,117655328178225),(1801,117655865049145),(1802,11806880047871235375164),(1803,1117010367815073878),(1804,11806956639305094635579),(1805,1094499516303065238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a341ec8beb17d1 0x173a5f4c8530bca 0x18b424284ed0686 0x26c1128b850a9e) (w 0x41433885f5082a 0x1c044af88bb18ea 0x19dc33c86d30dca 0x385404dc4c90cea)) (q (w 0x20a45f4885b1abe 0xb3c30187b510a2 0x385c42e881310be 0x3342242c85710aa) (w 0x19ec0fa89a303f6 0xa6c4f782ed031e 0x2a3403e876f153a 0x385640982cf0c06))) (q (q (w 0x2e543908209142d 0x26c2fa8bf71782 0x179442d8d5f0992 0x121442c85471c2a) (w 0x2144414885510ae 0xb3c30182670f6a 0x24442e881310be 0x1e3a242c7e11c2e)) (q (w 0xa6c6464a178956 0x1f43b78a9d130a 0x2e560488813151a 0x17d42a38d6110b1) (w 0x215c5ca85e51abe 0x121470c867712be 0x180c04887e11c2e 0x2174409885f059e)))) (q (q (q (w 0x2e566fe8b74890b 0x49a5fbcded1025 0x2144414854f1bfa 0x180c04882670f6a) (w 0x195a093c813059e 0x7f437487210da2 0x303c33688d303fe 0x6641678603056e)) (q (w 0x217a093c12717ee 0x334a368c813172a 0x80c2a38bc10c36 0x204c42a8be910b2) (w 0x385c242885d10be 0x2144093461b90ae 0x139c40985830f6a 0x217442f88570c36))) (q (q (w 0x32643a54127890a 0x1ed442888290136 0x37a204dc2cf0c06 0x186e40982cf1c26) (w 0x37f45cac64b1781 0x186c5d886f7027e 0x26c42a8199099e 0x49c42d8d5f10ae)) (q (w 0x217c42e84851c2e 0x2f0204dc0911026 0x21641018547136a 0x49c6af88570136) (w 0xb3c301885d090a 0x17d204dc81310be 0x151c42c412793f6 0x186e54e8812890b))))) (q (q (q (q (w 0xb3c3018a171341 0x55c0388e029343 0x13443e38dd11a96 0xbb470c81fb050e) (w 0x17ac30d89a11782 0x204c42f82cf0c06 0x213c42b80910136 0x37f430d8c0e9343)) (q (w 0x204c4d087e10332 0xd1a4d0c85710be 0x2c9a1a3c85f0c06 0x15f44ef8d290a0a) (w 0x244424285f4936b 0x178c2ef8a590b4a 0x1c8432684ef0a0a 0x1324465813f0e66))) (q (q (w 0x7ec14388551ba2 0xd1c5e082ed1c32 0x214c3f085e510b6 0x204c42f82cf0c06) (w 0x268442b80910136 0x107c11843478da2 0xad404081070bee 0x19dc469862b12be)) (q (w 0x22c2083c4ab0cea 0x7dc0fa8d5b02be 0xbb470c81fb050e 0x160c3c781071782) (w 0x17ac30d807d0ede 0x180c133884f151a 0x1724409885f059e 0x41e048809b068e)))) (q (q (q (w 0x25bc65080d313c5 0x2c34262423180fa 0x103467d441f8bc2 0x214c52c847d090b) (w 0x178c2bb841e8c37 0x37fc5c68d4b0c36 0x107e42982110426 0x1b9455f839f0c31)) (q (w 0xe7e33d89a30cea 0x1b466cc8a3d1769 0x22c648e83771455 0xdc458807112ad) (w 0x1b4454183db0962 0x214c6ff8d99177a 0xde68582310bca 0x2a0c277847d14cd))) (q (q (w 0xdc6e889b5027e 0xe7c42c841f006f 0x217c42982311076 0x19dc4af86750da6) (w 0x216c42b88550992 0x2472118c0910bca 0x3e407e8c9d1a2e 0x214c01b439f8122)) (q (w 0x19d4369839f10be 0x2154264867712be 0x2442f2885b10ae 0xdc7088858806f) (w 0xb3c301823103f6 0x17941cf881310be 0x33430d8a6e806f 0x1bdc03e896f1942)))))) (q (q (q (q (q (w 0x133c0b08bb11ac2 0x8c604885e5073e 0x17dc094822d032d 0x257c103810518ea) (w 0x13bc36a874b139a 0x178c2f085050b4a 0xb3c30187b510a2 0x352a0cbc4c91026)) (q (w 0x3664665441f8c36 0x65c20f8389171a 0x4fc0ab876f182a 0x7ec14381771ba2) (w 0x215401b8bc105da 0x179442d839f0462 0x180c42981070906 0x26c409885f059e))) (q (q (w 0xde1a388570122 0x26e6fe8a9d181d 0x1d2c309806f0979 0x6c46982b3045a) (w 0x2e5442d86750076 0x17945e08c0f13ae 0x66404d84831bfa 0x215c1a380370fc2)) (q (w 0x20a442f8603059e 0x340200dc8130f6a 0x2ce4481403782ae 0x361c33d403b8332) (w 0x1e6c2d3879e8137 0x65e03781e2820f 0x2272118c2010cd1 0xbe4227434796a6)))) (q (q (q (w 0x7dc1a7439f85ea 0x7ec032813f03be 0x107e10582f083bf 0x27e225ec2df0f19) (w 0x73466b461b8636 0x1ec0fc41d383a6 0x22c629285008da3 0x36523e5c7cb0bc5)) (q (w 0x19d415349578862 0xa3439d49a19196 0x2c643b349b58e86 0x80c39649df93d6) (w 0x285e0088da493f7 0x236a328c14b0ca1 0xfd251ec14b0636 0x1bc4eb43f590fe))) (q (q (w 0xa3c3a14a678402 0x14c5bf4a9d8eb6 0x1e6416f889e961b 0x1bb630586ec9633) (w 0xbe44158b731065 0x20f407a878c964f 0x2d4e0ae8d009673 0x2dfe26e84d90b9d)) (q (w 0xa0a5cac1810af5 0x794178813f050e 0x2fde28e85e297d3 0x305617688fb1631) (w 0x323600680131b69 0x225a669c2010e85 0xb3439e49f193e2 0x1c2e1a4870a9ab7))))) (q (q (q (q (w 0x361e30382031b99 0x17824fdc60913f5 0xd8c3cb4d999b2a 0x36d618d84f29b4b) (w 0x211a50cca190bc5 0x212a6f4c8450a8e 0x35626f6c7f9051e 0x1a4260bcc17051e)) (q (w 0x37f6008800d0026 0x4400680130d15 0x1ee441588d49bff 0x1b942a14e0390c2) (w 0x384e39585f69c23 0x1a0a642c1991909 0x71c50b43e587ca 0x385e0a58d1e9c2b))) (q (q (w 0x225c45086631045 0x225a331c8371102 0x360e44488931b06 0x38664118199112d) (w 0x22943ce8c2f10d9 0x224a617c823112e 0x27a270ec81f0332 0x31dc40f49e98332)) (q (w 0x4400687ba98ef 0x21ec6ff4e1f8026 0x388618d888a9bff 0x323270fc8631c3d) (w 0x1bc3a64c8d8ea2 0x8140f24e23907a 0x3896434874d1c46 0x117a713cde91099)))) (q (q (q (w 0x3640924e29980a 0x31f47144e2b81a2 0x66444c4e29865e 0x287c49c4e2d904a) (w 0x23946758b231736 0xcbc63e8b09180a 0x38a250fc53509ce 0x4cc5a94b9b89ce)) (q (w 0x1a8e2a386a296a7 0x2df2714c4e109f5 0x38be1978b23084e 0x35ba718c32f08bd) (w 0x23aa6b7c011001a 0x148428a4e33865e 0x15f41c787ae9c6b 0x2aaa71bc32f1272))) (q (q (w 0x8ba71cc02908aa 0x3402477c20511de 0x3402665c99d1996 0x32ca69bcaf31a6e) (w 0x151c56d4cb38a8e 0x5740c584fc9c77 0x37f63c98dfc9c7b 0x328a71fca2910d1)) (q (w 0x23a2720cb8902ca 0x1bc4254e4380e6 0x36bc3ac4e458eb6 0x11a66e184689b5f) (w 0x66a66ac30919a9 0x12e4545419b8976 0x37c63048df09517 0x23ea6a8c29f1aa1))))))) (q (q (q (q (q (q (w 0x181466848fb8c12 0x266e69c899a99a3 0x34ca5e2c3091789 0x136428c4d3384b6) (w 0x2ca62118b288a33 0x35e2320c1190c81 0x136c2ab4d798232 0x37de1838df68aaf)) (q (w 0x42a0a4c11b0291 0x46c53e410b896e 0x2ed609c8bb494fb 0x2b4251ec4bb1479) (w 0x26746644ad18972 0x337625c8cdc9993 0x25521abc3571789 0x181c1184955859e))) (q (q (w 0x12de25b87068463 0x171a383c6071b99 0x34e420b45c78c02 0x34c0668120882f) (w 0x210c65788c4978b 0x1cc0914dcd908e 0x3fc5ac8d069c8f 0x310a5acc0d7021e)) (q (w 0x285a621cb21004a 0x71c0d64e498396 0x19ac07a87969c97 0x8143aa4e4d8322) (w 0x12da727c1991c3a 0x3d43cf44b78992 0x205425587889ca3 0x395618d88649ca7)))) (q (q (q (w 0x66a72bc44d1816 0xf2447b4e598792 0x396e1cf882891ef 0x1de272ec4af1665) (w 0x219a72fc85708da 0x2312726c1911c9a 0x48a45fccd1117e 0x169c45f4e618476)) (q (w 0x58429a48bf8a8e 0x3996236877a9cc7 0x399e42a846d0eed 0x207c40d846d117d) (w 0x1da440988251042 0x34ac4cd4813903a 0x17d42558106917f 0x266e2fa8cb90bf2))) (q (q (w 0x22fa65cc54d1cb9 0x6147054ced99da 0x397628a88bf1a57 0xc8e277801f0645) (w 0x340668081811a6d 0x37a41e08de10d51 0x334411785710a8e 0x16bc46a4e698a0e)) (q (w 0x2ccc2fa8b85083a 0x4cc01b4e6b85aa 0x2e6c0c28a1e806f 0x23da50fcb0918d6) (w 0x12ac41e4205840a 0x12cc66a831091ef 0x63c1594b9b8962 0x2de05b82509cdb))))) (q (q (q (q (w 0x285a737c23b1b39 0x55c67f4e718346 0x367611f8d9c9ce7 0x2cfa4b0c0d112c1) (w 0x80c0f04e758536 0x8ec0688a789cef 0x267c4b6868a9cf3 0x39f616382c49cf7)) (q (w 0x154e3e288330aa5 0x2eba6c6cd8d19a1 0xa1273fc285015a 0x193c2b34e818b3e) (w 0x3dc348464f8476 0x192e32582ee9d07 0x3a1607c8c9d12cd 0x25ba743c071120d))) (q (q (w 0x3ec3494e89819a 0xc6c4244e8b81ee 0xc1c2118d3c9d1b 0x4742c94d3d881e) (w 0x14c5ec4e8f8236 0x3a461f48e0897b3 0x302c2268e8d1119 0x34f669e8a349d1b)) (q (w 0x107a749c0c112d5 0x804481441f8532 0x39ce1098e729d2b 0x3a563bc8e950e75) (w 0xc14186838f149d 0x7ca74bc7af076e 0x353274cc21302ae 0x2b457d4e9b8222)))) (q (q (q (w 0x25ac4b7837695f7 0x182c20989649d3b 0x3a7e0078039081a 0x3a8609c82151a71) (w 0x3a1621c80fd1d09 0xf92751c4c91ac5 0x238c15a43e587da 0x19f633e866f05da)) (q (w 0x308a752c46308b9 0x17942f48baf0042 0x303a753c00b0012 0x57c7534ea98332) (w 0x3aae25083be9d4f 0x3aaa030c2e100c1 0x3aae0058baf0056 0x2ab2756c0d300f2))) (q (q (w 0x17947564aad8bf6 0x192c0cc8a929d5b 0x20443a482cd0402 0x6c09f84bb0f1a) (w 0x34c00585fb175e 0x3a9c2f28ead152e 0x257c0938c389d5b 0x151c17786770cf6)) (q (w 0x49e10185fb05be 0x17a47564c398992 0x11e424f845c9d5b 0x26b2756cead01b2) (w 0xb041428eaf8056 0x2a344b880790036 0x3ac6756802f0012 0x2d14160c2c10509)))))) (q (q (q (q (q (w 0x36423c845f0056 0x2eba756cead1d62 0x34c08a80230bca 0x3812758cead0016) (w 0x19d414288d3043a 0x17ec32582ef027e 0xdb452c4eb38332 0x3ac62f48eb09d6b)) (q (w 0x2454680791941 0x3ade758802f1d5a 0x11e422f80251941 0x3ac40178eb701b2) (w 0x3aca756c0091d5a 0x1e344088eb1859a 0x2a5c00d82010976 0x17945d78a9302be))) (q (q (w 0x17a454a80d30016 0x1de404688929d6f 0x1d7a75cc8971112 0xb343ce8799011a) (w 0x1da275dceb3131a 0x208c40f881b011a 0x17947554ebb9d76 0x3adc03c811501fe)) (q (w 0x61c10d4eab81a6 0x229404687809d6f 0x10ec21f87029d7b 0x57c03d8c228877) (w 0x7e40c38e70887f 0x127c4834e7183ee 0x2c5d78c91147e 0xb7c6084ebf81b2)))) (q (q (q (w 0x36bc4ec87589d83 0x3b0e41088951146 0x21343ae806f0741 0x1e221d0c8251132) (w 0xe8460882cf05be 0x264460843a19d86 0x3afa762c7ef0fe6 0x17a47558ea70bca)) (q (w 0xcd42018ca69d4f 0x3aac75381651696 0x7940378cb69697 0x230c7628dcd0ba6) (w 0xbc433c88bb0cea 0x17526e6ca210bf6 0x1b4c45d84ed1ad2 0xf2c1e686750cf2))) (q (q (w 0x141c1078b791182 0x1c721e5c29b0bf6 0x2aa45738a0f07b2 0x179c42d84c90796) (w 0x24f44a58017153e 0x1d2c4288ead10ba 0x32845a288571546 0xbc0048a8d00f2)) (q (w 0x594160493d9696 0xbc6508b45127a 0x244b88a8d00f2 0x2d14483493d9696) (w 0x210a5a2c93d1696 0x294a650c8650972 0x2d641604a538016 0x310e0058c428583))))) (q (q (q (q (w 0x211a6b4c5e71689 0x1d32753c8690972 0x8c7404eab8972 0x24f406c8d691642) (w 0x32bc25c8a2e9643 0x241c1608b44945f 0x2d2c0058b211886 0xa02160c93d01b2)) (q (w 0x31ac2d0850119c6 0x16864c58e048503 0x22944118c99122e 0x1abc22549178eb6) (w 0x17ec14d846d05e2 0x24f607e87308d5f 0x6a590c07d18a9 0xef25a2c02f0bce))) (q (q (w 0xa6c5bc4b4b809a 0x2bba6b4c5fb0a0e 0x35c5a24e058b76 0xfe45184e818bca) (w 0x243a756c3d1128e 0x36742d1847908e6 0x8fc2038bdf121f 0x225c758879c9b3b)) (q (w 0xa6c1794ebf9046 0x370c43b88871ab2 0x21ec3ba87930ea2 0x4ec09a813910c6) (w 0x241c46e8ead0986 0x13446ce896700e6 0x17945a28e810582 0x23046ad87449d8f)))) (q (q (q (w 0x27545094d5b85da 0x7d410d813714b6 0x1c44b58ccf009e 0x167c2cb8a7904fe) (w 0x28d420389670bce 0x2d147408ec714f6 0x28c2509c2c10bca 0x2f5a518ca37194a)) (q (w 0x268c56f4ca588ee 0x23141af8719166e 0x151c2fd8463134a 0x2f1c00a47198a0e) (w 0x2b7e24a8cfc918b 0x17ec2a389b718e9 0x210c046876c936f 0x12ec3b64e818976))) (q (q (w 0x3b2625d884a9d8f 0x1a1c34485a70e31 0x24d434586930d52 0x3b2e0cc89d68e33) (w 0x4bc09582a91711 0xf0422189b69713 0x1324262843b11a2 0x1a2438c85a70a0e)) (q (w 0x247434986a90d0e 0x1fba221c9350d16 0x1fa43f887f3134a 0x3ae42628ebb08c6) (w 0x326c510835f0762 0x95c032801b0946 0x33407c8e89022a 0x278a38cc5e91426)))))))) (q (q (q (q (q (q (q (w 0x1c6422188d180e6 0x106a221ca130582 0x17cc28384c90876 0x1a1c34485a70a8e) (w 0x1a2c48e86930d52 0x3b2a20dc5fb126a 0xa6c4098ec51316 0x3aec3f885fb08da)) (q (w 0x6c24d8a211d72 0x1cc03e841b019a 0x17a424c860d00ca 0x284c1608443094a) (w 0x258425f8bf08837 0x25bc08a896704ae 0x35c21dce85127a 0x3a0220dc2c10836))) (q (q (w 0x6a221c01b041e 0x2a542f484431d92 0x31ba221c41b1532 0x10145c48e870bd2) (w 0x110c06b8e85146a 0x106e50982c10836 0x3a6c6fe81271685 0x4b4097812b14b2)) (q (w 0x2eba093c2c10f7e 0x17a43898127023e 0x1aa434386890992 0x284c16089350d16) (w 0x49e16088d10836 0x341421086e50d45 0x1f5c1fa8db71686 0x1c4c17880610cea)))) (q (q (q (w 0x326c51082870542 0x85c11a80651996 0x193c53c81150362 0x3c06680f91d12) (w 0x284c16085fb024e 0x25844b341278836 0x49c06b8479127a 0x39aa093c41b0582)) (q (w 0x14fc2b681950a16 0xf34372895f1346 0x2f1c33a86770cf6 0x20442648de91782) (w 0x210c424884d0f1a 0x12ec41f88270f62 0x17ec2f4801b1526 0x284c54a8a99041e))) (q (q (w 0x2eac19d41b1824e 0x28d46e1845f07ee 0x49c0d880d708f2 0x49e50982c10836) (w 0x83c3c7892b1265 0xbc42788570e96 0x49c11acaa90363 0x1de475887688837)) (q (w 0x1ef43ed44219cea 0x1086210893b0eca 0x10843af8e750f09 0x110e75f87f08843) (w 0x206c4c68eb30fd1 0x3ac43f645f39112 0x1084449881f0f32 0xe7409384430be6))))) (q (q (q (q (w 0xb0453c821d1442 0x3042210c41b01ae 0x17ce448888d131a 0x95c22e84630841) (w 0xb044838e891cf2 0x36c2210c41b01ae 0x1f40ab8a5b0436 0x2a45c98a79050a)) (q (w 0xb044b3842101ee 0x2f4a054c41b01ae 0x370c22e8a6d084e 0x329406b80a908f2) (w 0x2a6509841b024e 0x2a40398d070bd5 0x49c50982c10836 0x106e2fd8d5a8153))) (q (q (w 0x141c2788b8313f9 0x19e445d86750da6 0x33cc6458bd28843 0xb1420d46a388f2) (w 0x29fc154842104b6 0x4fc0ab81ef0d46 0x2ac1428287120e 0xfec056825715f6)) (q (w 0x3a9c06b8a351a7a 0x2a453d8a8d1942 0x2a61608a13024e 0x49e38e84e117c1) (w 0xe5c47684e10e3d 0x108674b8327149e 0x2cdc093835b17c1 0x126450e8a590d47)))) (q (q (q (w 0x23b42708085076e 0x2a41ec82c10e26 0xcf418288ec8e33 0x1c5238ece97010a) (w 0xbc427878f0536 0xf64160871c8e3f 0x193a38ec7190152 0xdbc6138a7712e2)) (q (w 0xb0452c8b3700ba 0x1c644a580a907b2 0x2ef417147bd8e3a 0xb042f587bd143a) (w 0x1c645a280a907b2 0xb0421d47198e3a 0x15e221dc71901ae 0x17aa38ec4e109c6))) (q (q (w 0x1cc0918e791b3a 0x134452183bb14f2 0x11e45288a4f071e 0xf6438e843b0582) (w 0x2a438c80d7146e 0x29e412b8e468877 0x11745f68a430776 0x28dc38e843b143a)) (q (w 0xb041ec871901ae 0xb7c4a6443b8152 0x1e342d38b0e8e33 0x2124426884b0eda) (w 0x118c3dec01b0976 0x2e341088d008f7f 0x176c548857d0712 0x2f841b8838f0a52)))))) (q (q (q (q (q (w 0x17a43df8a8f0582 0x2a421d8a8d0bca 0x176c0f6857e8713 0x128c03f8afb1cfe) (w 0x2a4406680f9022a 0x11f418883890582 0x17a43df847f151e 0x2a421d8a8d0bca)) (q (w 0x3c07e84848713 0x11fc54783110712 0x17942f487bf08fa 0x11fc51d843b151a) (w 0x2a342f285e90f7e 0x3b221c4c43b151e 0x12163de801b08da 0x149c1ae8bc90069))) (q (q (w 0xd762b0857c806b 0xd42f285e90909 0x12cc258849b0622 0x2a340548389098a) (w 0xb0421d8a8f067e 0x6c2428ec6806b 0x210c7048848867f 0x10ec2f48a8c8713)) (q (w 0xddc07c8a2a890b 0x1ef654684b11522 0x32640cc8e110ce9 0x30d413b85e28f7f) (w 0x1efc54b8e7303f2 0xd7c0268053022a 0x1324408884d152a 0x12ec42488431526)))) (q (q (q (w 0xcfc3de80fd0036 0x2a0c26185e5090a 0x2a401a83db151e 0x1efe21d8a8d0582) (w 0x92c1168c73152d 0x13bc1c48c750c8e 0x6cc369870104ee 0x10c0088675022a)) (q (w 0x15dc143829f1576 0x17742f08ab10a0a 0x128c1f084270ae6 0x3c01c80fd0f7e) (w 0x204454984c90f7a 0x210c424884d0f1a 0xcfc25d883f104e 0x1794242801b05c2))) (q (q (w 0xf6c54184b10986 0xb045468a8f006a 0x313a01ac43b0152 0x33f4564404381a2) (w 0xd5419d422d892a 0x1c42f48c908713 0x10c201890712ce 0xb0406b8a351d0a)) (q (w 0x2052242c43b006a 0x21322b9c8110972 0x2cca3dec86f0972 0x20f43c688110956) (w 0x380c0ca8c0e8f7f 0x1efc25c8867102a 0x1754287850d0b62 0x19e44af88bb0ba6))))) (q (q (q (q (w 0x7ec12382f10cee 0x39cc72e80eb0022 0x167c5408a7912d6 0x28d42fd85eb080e) (w 0x118c65082c101ae 0x29fc544829b06f6 0x2944527855b0a8a 0x11dc5788a7b0f7a)) (q (w 0x121401a80a9098a 0x7bc73e450d8876 0x39e42b3823b129a 0x179c638810f145e) (w 0x2a2414d850d1a0e 0x131453f846308a2 0xb0406b8a3515e2 0x143621d8485006a))) (q (q (w 0x143e22f8b9d0675 0x11e423b8c2d14a1 0x121453d850d0a1e 0x10ec05482c101ae) (w 0x130c22f4485806a 0x12141ee833b01ae 0xb04054843b006a 0x2a62118480806b)) (q (w 0x10ee1b988dd0945 0x2e2406680f917f1 0x121619480a90876 0x1214286ce291809) (w 0x5f402c80869027 0x16bc34685190c26 0x17d42b683cd083a 0x3242a3861912aa)))) (q (q (q (w 0x1f743ed87f31322 0x1d043f287a10f0a 0x112c3f587650fde 0x257c4d1862303ca) (w 0x19ec0d988c312a6 0xbc400986750cee 0x23c143829f027e 0x103457d8e7f06f6)) (q (w 0x326c2518a5907c2 0x194088810f0626 0x290c1dd83b71442 0x118c27385fb1d6a) (w 0x11f42e485e90036 0xb0426288131602 0x16601a85e5099e 0x9dc4c58eb30fcd))) (q (q (w 0x21dc48c84fd1152 0x138443d899d1032 0x1314267881300b2 0xd416085e90bca) (w 0x21e4c589e880b3 0x1da4047c29b1285 0x21e48b80870e8a 0x225c3bc808f0ea9)) (q (w 0x2e24057821d010e 0x12840328111027e 0x140c2178bcf0876 0x12040548a75077a) (w 0x287416085fb090a 0x179426785e91ac2 0x21e02c80350a3e 0x14742bf81d10429))))))) (q (q (q (q (q (q (w 0x133c5698087164a 0x1642f485e51ac2 0xb544a24059806a 0x206443b87931152) (w 0xc44379887b110e 0xeec1db80650652 0x17ec2f484991486 0x12c425984a5006a)) (q (w 0x21c38e8b9a810f 0x6c402cc03500b2 0x24642ad8214810f 0x2c9428e8a590afe) (w 0x24cc569871f10ba 0x6c2f384cf10b6 0x252c26284631546 0xbc0438859006a))) (q (q (w 0x346449940a980b2 0x6c14d85e71abe 0x6c60178aa30f1e 0x1640d9c02f10ba) (w 0x23b2194c0a9094a 0xca4592851d072e 0xbc04388590152 0x192a02cc03500b2)) (q (w 0x204454b8199059a 0x12ec09f81610f1a 0x133c00d8a930dee 0x2a5410785e50bd2) (w 0xb0454680350bf6 0xcfa043c0591532 0xca62f280a98bd2 0x1bdc5db8ba3067d)))) (q (q (q (w 0x2e6c2678d61098a 0x2a3c04385e50bd2 0xd41608059151a 0x30cc0928c6a80b3) (w 0x2cf2043c32f1806 0x10ee26781251c56 0x118410a8a5b15f5 0x58471b811f019a)) (q (w 0x10ec4728c6b15a6 0x11e423b8a5106da 0xcbc1de804d010e 0x139c1608c7d1272) (w 0x2db221dc059006a 0x1162201c40308a2 0x398a242c32d092a 0x13403f8da1199e))) (q (q (w 0x133c28684510946 0x241c26285e50bd2 0xd421d80591d0a 0x12fc531451f8582) (w 0x147e02c80d70a3e 0xcb429188a71771 0x2bc425984b10622 0xd428f84791b86)) (q (w 0x64c094451f80b2 0x1c7e41388450d02 0x1d0625c83c90e99 0x12e44e585ab0e3d) (w 0x7847128daf0232 0x144c5bf85d303ca 0x3a9c2fd85d50a22 0x1f7c25c87e28e3f))))) (q (q (q (q (w 0x288409f871f0f43 0x1754282891909fa 0x19d433c88c31176 0x1c7e26780350bf6) (w 0x1efa3efceab0e91 0x2f1c40a47e59bd2 0x1f9425c83c910ce 0x1c7c2f387bd0fcb)) (q (w 0x1f7c460867712be 0x2944544837b0536 0x3a9c2fd84c508c6 0x1645788a7f14f6) (w 0xa1238fc43b0a3e 0x204e48387e793ca 0x1f9675385fb0fc9 0x241c00780ad0fcd))) (q (q (w 0x117424b8425081e 0x35c01a82c1097e 0x1c7c02c843b0a3e 0x1cac33f841a892f) (w 0x179c13f87e5050e 0x1f7c22e87bd0b3e 0x16406b8ea7097e 0x10ec28f84970e3e)) (q (w 0x1e3425c8790892f 0x58470d89188a3f 0x15fc0fd8eb30372 0x12e4729850510ce) (w 0x179c3df85f90baa 0x19e4517895f1176 0xb7c55d894d0cee 0x2d042a287bd0a3e)))) (q (q (q (w 0x17ec53f8a890536 0x118c57880d70876 0xd402c84c508ee 0x262c324471f892e) (w 0x17ec412875d0fe6 0x19fc55d873c8c93 0x1754762871b1286 0xb7c4f447bf8bf6)) (q (w 0x1da43bc8765043a 0xa1c14d827f0ebe 0x1efe32480d70f7e 0x1d6c3f882010885) (w 0x4fc27d85050f7e 0x33ec0388baf08a2 0x118c57880d7001e 0x17a438e84c514a2))) (q (q (w 0x125c01a85e5099e 0x1c7c742890700ca 0x27523dfc0590582 0x5846d0828504a6) (w 0x241c56987bf00fe 0x1c7c2f28e85099e 0x35c21d82c1098a 0x1c7e24b803500b2)) (q (w 0x29fc517829b1361 0x147c24d8bbb05be 0x10ec3de84a5097e 0x125c38e871f1736) (w 0x13e4142443b806a 0x1efe22e845f0b3e 0x1c7c21d8ac9097e 0xd438e805901ae)))))) (q (q (q (q (q (w 0x23e430c4059892e 0x125e1fc8b228877 0x139c63e894714a2 0x1f9e7508cda8e3f) (w 0x194c5e081e50fb5 0x23c3f547db8cfe 0x1bfc30c87790eaa 0x326c51084430fb6)) (q (w 0x13e432484690fce 0x17a45d7813f02ba 0x11744b383f71d0e 0x130c260896108be) (w 0xb04742890700ca 0xd406b80590782 0x246452d872e811f 0x1514282827f0af6))) (q (q (w 0x17d42e8821d098e 0x257c45d89e10b1a 0x19dc33c886b0e02 0x26c455d84ab0cea) (w 0x2c1c53f8a2f0536 0x2a241f0842705be 0x2a0c528845d0a3e 0x35c02c85fb07b6)) (q (w 0x23c3de8a7b006a 0x11a626180588887 0x3c05580ad1025 0xb042218b1b081e) (w 0x23c234845d00b2 0x124a047c03501ae 0x23c1e88c7d065e 0x16401a84e701ae)))) (q (q (q (w 0x1e345bb884c811f 0x141428e84bb1532 0xd5c5818a950036 0xd42f4833f099e) (w 0x23c54680590782 0x2274357877a8157 0x27c43578768867f 0x1de221dc43b0332)) (q (w 0x2d4a221c8970d5e 0x262c325449395fe 0x4fc21d88251c5a 0xf0419f84430a6a) (w 0x17ec1e886f3006a 0x1641ec8a2107aa 0x11ac65c8e9e867f 0x1ac607844b01da))) (q (q (w 0x326c70e895312be 0x1e64449877b103e 0x20d443c889f0eae 0x2de433a86770f92) (w 0x1784282828705e2 0x1bcc510833f0bba 0xf6404783c10bf6 0x124c02c83d107aa)) (q (w 0xf8401a80ab099e 0x5845378e6280d7 0x128c1898a0d00d6 0x3f41b980c1077e) (w 0x1641ec8073127a 0x124c04784690036 0xd405585e9099e 0x1eac462893480d7))))) (q (q (q (q (w 0xb04035868b0d52 0x2ac02c83d90782 0x13844a3406b8bd2 0xecc25184fb07fe) (w 0x33407c81150762 0x2ac02c84cf00d6 0x8d402c84c1006a 0x16404780ab07b2)) (q (w 0x1f92047c5e500d7 0x2a0c16f8287135e 0xfe428f87df04fe 0x1ef406b845d0b3e) (w 0x17ec53d8a8d08d2 0x1ac2f3808f00b2 0x35c63e8eac8157 0x139c2f380ab0036))) (q (q (w 0x23c017806b00b2 0x28c6284035806a 0x17ec5fa4059801e 0x17ec4d785f480d7) (w 0x2ae1b68a50811f 0x1ca41c78c090af9 0x287c49c8c6b1c66 0x282c29e42c1899e)) (q (w 0xcfe09f84c704de 0x24e4394836f010d 0x174410e8d648763 0x2b7a1ffc5fb04da) (w 0x220c188443b8a46 0x1f62221c47908ee 0x1e1c40188051872 0x201c40688091016)))) (q (q (q (w 0x32c44124469806a 0x14ac24c8bdc8c93 0x24e41c687288a57 0x26f2210c4210c97) (w 0x360453646af8bf6 0x1f965b587628fb7 0x25cc3d58689126a 0x128c2f480f901fa)) (q (w 0x292c09647e78906 0x15f403f8521042a 0x1f9c1c7837117c2 0x118c01a8c6108a2) (w 0x2d02409ca51099e 0xd440587670536 0x3b0c72289c2907f 0x1182462c823112e))) (q (q (w 0xcd464a80d50c2e 0x1fd230bc4cf1026 0x20143a1881393b2 0x19401a880d1246) (w 0x17ce2f9888e91a3 0xe86331814b0741 0xe84331cec50fe1 0x23441d0c9eb0be6)) (q (w 0x114c24f81150bd2 0x23b623187e7080a 0x1f643fa84c91405 0x20243c38803100a) (w 0x3fc1d08035101a 0x204c3ec48f981d6 0xd440688050e86 0x1942f483a11027))))))))) (q (q (q (q (q (q (q (q (w 0x23b406a88f9022a 0x185c0938a4f0a8a 0x308a1d0c56308c6 0x3f424f8c55147e) (w 0x1f9a30bc1151496 0x23b623180d508a6 0x1eac34987e50d11 0x1c43f384051242)) (q (w 0x118c476861700ee 0x2e4346461783b2 0xe9c01883c701d2 0x65403283130c1e) (w 0x454230860b0c26 0x31c06180f10566 0x270412382290182 0x25d431282d51962))) (q (q (w 0x225c3ad882311a6 0x22943ce8d590efe 0x22843e888371102 0x2d0433a86791096) (w 0x7ec10889eb05e2 0x12842be883f0a42 0x49c1c78be1093a 0xe842f4861706be)) (q (w 0x29441bd84630bf6 0x1f6403788128173 0xe8601a87f90e86 0x1e1c3b38d7f161d) (w 0x184e01a880d1016 0x22343ca8ec11121 0x1d7438c873c8fcb 0x20fe3f289b3196e)))) (q (q (q (w 0x20fc44789b30eb5 0x2e2331c663107f 0x128408a40b98e3a 0xcd43f3837100fe) (w 0x133c23188e50806 0x2694343440394a2 0x1a4c3548689126a 0xdc61af83710d16)) (q (w 0x1a266e6814b1d89 0x1a243f88db91189 0xd41d089eb0be6 0x100e23184030bd2) (w 0x1fd42f9c3c9178d 0x20343fc88050e86 0x2c644a64689900e 0xf241d348c59aea))) (q (q (w 0x22ec2e98caf196e 0x106c33a867912ea 0x2272476c5fb118a 0x225c3ad88230be6) (w 0x27ac476884b114a 0x45418980650d12 0xd7c24e84a108c2 0xd420185e90c2e)) (q (w 0x14341b8440388c6 0x114c08684550946 0x118c20180cf01aa 0x8121b8ca51099e) (w 0x1fc4411889d00de 0x212c45288970eb6 0x27f445e841a840b 0xb3401d4403918a))))) (q (q (q (q (w 0x1d0c3ec87f500de 0x114e3fc8787100a 0x19e445d8d6b0ba5 0x220c3a88c171182) (w 0x4ec09a813910f6 0xd42fd80b906e2 0x1c6205cc5e508c6 0x17a1b8c7bd145e)) (q (w 0xdc428f4045808a 0x2a1c4f58a7f08c6 0x394a30bc0350172 0x230c71189030bce) (w 0x147c2558abb0cea 0x3a40188a7c8fb3 0x9944e280b1018e 0xadc10e819d032a))) (q (q (w 0xcc34148ed955a 0x40c4e280e9018e 0x394c47680ed01e2 0x84c70f85e705c2) (w 0x1ee443387d90372 0x7ec2fc84ab1056 0x2d042bf85450ab6 0xdec3ef8035150e)) (q (w 0x25342d885a509ba 0x257c33a88d305be 0x175428286250cee 0x1ef455d86791176) (w 0x23da019c5fb0a3e 0x17ec2b785f90e82 0x3a42a3855281d3 0x83c16f85b10b66)))) (q (q (q (w 0x144c28887bd0fbe 0x22ec4d185d50ba6 0x19dc33c867b12be 0x185c0198ea71182) (w 0x2a243ef89eb14a2 0x2a1c53d8a7f0a3e 0xd42fd82a50172 0x83c4fa403388c6)) (q (w 0x32bc65b867b0792 0x2e62fd894d05da 0x41c3af8b690f11 0x34443fc40e98f3e) (w 0x1c643c94103806a 0x28ec2a9c8871ad6 0x126c14885e508c6 0x185e23984b30886))) (q (q (w 0x151c38cc4b910cd 0x209a3a0cea71bd2 0x1f123ecc5fb164e 0x3a9a476cb8b1452) (w 0xe5c3ec88ed1682 0x17e44a685b30b62 0xb7c252867712be 0x2aec33c88bb0baa)) (q (w 0x29ec3de8a510a3e 0x29fc14885fb08c6 0xcc081849b0c2e 0x40e38c88448067) (w 0x2e230bc03513bd 0x1c6616f894d1966 0x272c2b785ab1a45 0x268c28985110ba6)))))) (q (q (q (q (q (w 0x19e433d8b791176 0x213410788c10792 0x1f5441c88850eba 0x231438c88a31132) (w 0x2e0444a48ed8bf6 0x18dc35285470996 0x172c2838965011e 0x35cc2b544cb89b2)) (q (w 0x17ec2e88cb30b4e 0x132e41984ca8c6f 0x83c46083c90135 0x1e7c3c6873d0f2e) (w 0xcc26246a58f32 0xb7c6b589b08067 0x221c3c985e511ef 0x129425984b10622))) (q (q (w 0x32da30bc6170066 0x23c2e58caf1be2 0x14e424740b98172 0x20459c89ef07e6) (w 0x137441e88451022 0x18ac33a86bb1362 0x2aec33b895f0bf2 0x20628f82df0bf6)) (q (w 0x343c07680f10c15 0x5140dc82111c3e 0x4a4018817f0282 0x1ee443388150a9e) (w 0x259434080810972 0x19e43ec8035150e 0x17e43a089b109ba 0x17ec55d867712be)))) (q (q (q (w 0x11c40fd851f05be 0x15f417085050a42 0x179c2bc8b41149e 0x1f7c24d82a50872) (w 0x16cc2d885a7145e 0x15343a085451362 0x19dc4af85f90206 0xd4543828f1576)) (q (w 0xcc25285fb14fe 0x29ec3de851f05be 0x83c04640338c2e 0xcc2f28a8c8103) (w 0x3b625d884c811b 0x23401980a91519 0x236236876c8067 0x204c6e28c8703c9))) (q (q (w 0xd42f383bb00ca 0xbcc40340a99486 0x2a20a0c7870e86 0x288417886751186) (w 0x108449c8a430372 0xcc2fd830d071a 0x20120bfc03513be 0x28844a787fd0282)) (q (w 0x304622821d18b6 0x108452e845d0b46 0x134418784250862 0x277c0bf8729096a) (w 0xcc01a84bf0936 0x1fcc03e8c208283 0x3d415b818f1c5a 0x239c41283b11316))))) (q (q (q (q (w 0x1e7c43780350bce 0x1d74460867511a6 0xd4406828f097e 0x5044438421113e) (w 0x277c55d41418066 0x1cac33f817f806a 0x1e741f9c2df1452 0x229444b8421113a)) (q (w 0x129401981411106 0x22ec56280a88283 0x17ec33a86791186 0x5fc118873c8153) (w 0x6e403288130152 0x179c49c8a430776 0x277c2318b41071e 0x5042628a51006a))) (q (q (w 0x166c56540a98066 0xcbc719850d0222 0x16c0ca81c4891f 0x222c316854f040e) (w 0x20d44498757103e 0x222202dc2df0f92 0x16c4fe8865154e 0x16cc4af88bb0baa)) (q (w 0x253433b86790b62 0x16e2fd82df02fe 0x1e5c3ca820f1225 0x123c02d87990e7a) (w 0x277c23984630bce 0x2a4528837b006a 0x16e0a084c50066 0x22443f983130999)))) (q (q (q (w 0x24e45218a75104a 0x118c5a0838f0bce 0x203441c87d514a2 0x1d742628781006a) (w 0x17542478d468153 0x227c46086791176 0x17ec02d875d0152 0x277c23984630066)) (q (w 0x16e01a8141098a 0x1e4c3a882f31911 0x2a64318877110e 0x179c6138c2f0fe1) (w 0x17e42a28a4f065e 0x19dc44e88d312be 0xb7c0bf82f30cea 0x225c3ce875b0956))) (q (q (w 0x2a402d886d114a 0xd44ef80330bf6 0x2254179886a80b7 0x41c2d38cb71aea) (w 0x151c28386ae820f 0xb7c58c87970f2a 0x13ba083c1071362 0x19d41e586d3029e)) (q (w 0x22444608d470992 0x203444c875d113e 0x287c08388a3110a 0xe7425284210936) (w 0xd44ef84cf0872 0x19441f86128283 0x49c52183bb1d8a 0xd44ef805b0066))))))) (q (q (q (q (q (q (w 0x26943ac41c588c6 0x23041af87550eba 0x1c6c762867f1486 0x71446289fd167e) (w 0x118c23982c10fca 0xd44ef8141098a 0x293a0a0c05b0066 0x13142a284730582)) (q (w 0x22744af84210bf2 0xb7c0bf82f30cee 0x1e746bb875b13d6 0x21b402d80330bf6) (w 0x225c45280351016 0x27ac054405b8282 0x16e02d80351002 0x31544b780f7188d))) (q (q (w 0x309c62d833108aa 0x3172054c03500fa 0x83c1e5814f018e 0x13542fd87750ea2) (w 0x13240a0c0351002 0xb060678be4838b 0x227c43484ab020d 0xb7c4cd43cb8f32)) (q (w 0x346439e44218bf6 0x2092247ccb70eba 0x33c51844cd9316 0x221c4f588f68a73) (w 0x29842f287931002 0x16c01a84c5094a 0x2b8c22887e68b37 0x28ec2f28463076e)))) (q (q (q (w 0x166c02d80330156 0x8542bf887a8157 0x21dc05484c90282 0x4e409a8439073a) (w 0x137c2708b0910e6 0x2ac44185e510fe 0x16e02d80330b36 0x2a626284a50366)) (q (w 0x220c23685e50aa5 0x126c0548a6110a6 0x16c01a84c513be 0x2ae2f380908153) (w 0x50601a805b005e 0x21744ac87150f1d 0x213c4a480a908c6 0xbc0a0885b006a))) (q (q (w 0x327c08a414180b6 0x1ebc1bc83b511ba 0x50449941b3806a 0x11462f2814180b6) (w 0x19fc153817f0eb9 0x1754677871b0de6 0x2d045f085050aea 0x120418584630bf6)) (q (w 0x277c054803300b6 0x35fc406459b806a 0x141427e813f04de 0x197445d85d30baa) (w 0x45433a86790182 0x239446283b50836 0x17a425080e90b36 0x133c01a89df0bf6))))) (q (q (q (q (w 0x120421189a70fce 0xcc530845100b6 0x3a605484630282 0x1a8c3f285e90805) (w 0x2a402d846301d2 0xcc228803513be 0x17a441140338282 0x1dfc3ce80cb1962)) (q (w 0xcc42e880b1142 0x50402d803508a2 0x16c18784808067 0x14d2019c0330152) (w 0x21aa02dc11f0256 0x1312054c8490972 0xcc5468477173a 0x299c59c82b681d3))) (q (q (w 0x3a2095c2cd0332 0x6c20a0c03318d2 0xbc0a0885d094a 0x50421e84c48283) (w 0x3a601980e9060a 0x276a0a0c4770909 0x26341e481b1841e 0x1d4c44588911112)) (q (w 0x35d42fb43b59086 0x2132201c89f1632 0x100c2838e691be2 0x19dc33d895f1346) (w 0x207a21ec5fb05e2 0x276a228c89b1962 0x229444b83c905be 0x1a94107843d1096)))) (q (q (q (w 0x1d6a21ec03513be 0x114421e8481891e 0x3040678111076a 0x1a245208ae10d4a) (w 0x17942f48495045a 0xd44ef8309060a 0x13140a0849b094a 0x50601980e908ee)) (q (w 0x8b616f85a71361 0xca21dac20f1ad1 0x217a0a0c0e90282 0x12ec3c640ed81da) (w 0x34fc33b43298f1e 0x1794074443d9532 0x216c25d8848890b 0x1e1c6bf8d188973))) (q (q (w 0x118c508459b806a 0xcc63481408b67 0x1e3c04087948c2f 0xb7c39e82df1632) (w 0x227c1078ebc8103 0x295401946a39122 0x2ada357c0e90282 0xcc1848ac906aa)) (q (w 0x382074c0e90282 0x357c6ba88bb1aa6 0xbb44d886790b4e 0xd44ef85fb0102) (w 0x204351885e8103 0x20601a89df091e 0x1e7444b83f31139 0x1abc0748081114a)))))) (q (q (q (q (q (w 0x121430b84a50936 0x1d9474a87688103 0xd4c2678b9e81c3 0x3a4331861281d3) (w 0xd4c61388eb00ca 0x121404084c508c6 0x5040198309060e 0x23a019c03513be)) (q (w 0x32c4a7408185be 0x11e45838740811f 0x53c4e340e9951a 0x253c62e8227028e) (w 0x143c62a80c10072 0x22ac456824709ba 0x177428286750da6 0x1cbc3108ca103f6))) (q (q (w 0x2e7453d8a6d0afa 0x19dc4af85f90a8a 0xa8c09b85fb05da 0x26c42d285e11562) (w 0x2a241468af1094a 0x1ef428f82df150e 0xd40198a8d08f2 0x245248c228283)) (q (w 0x40c2b9854f0282 0x15f439785e70c42 0xa8c09b85450582 0x11e453685e11562) (w 0x17e40748b9d14f6 0x17ec176867712be 0xa3425289b10b4a 0xb7c01a8a871512)))) (q (q (q (w 0x1ef45468af10a3e 0x16944d840e98066 0x5062f185dd050e 0xd43fd84bb0ff1) (w 0x1db425d876e844f 0x3a62f280e886a7 0xfe42f082410b45 0x30f434342418b76)) (q (w 0x19403988d1002a 0x2f4452183bb0372 0x2e7401a8241096a 0xec426882c10936) (w 0x12fc01980e911ce 0x2dec3cb40e98bce 0x19dc16f8b1912be 0xd562fd82f11362))) (q (q (w 0x2aa198c3311751 0x3a6017803501d2 0xbc0748af10155 0x2cea055c033006a) (w 0x1e1c40382df0a8e 0xd54143828d100a 0xa8c4ce40e9806a 0x1fd21aac13b026a)) (q (w 0xfce40287871352 0x2df2055c5e50155 0x132427684250626 0x1d045dd8ca1162e) (w 0x14143de80a90206 0x17e453d8a8d1772 0xb7c2fd867712be 0x2aec33a86d3094a))))) (q (q (q (q (w 0x2a1c146851f0f7a 0x126c25f8b9d006a 0x123e6f88754890b 0xd545dc843b14c1) (w 0x10ee01a84bf090a 0xa345de843d05d9 0x89c5498a6105be 0x17ec21d832901da)) (q (w 0x121424d84bf094a 0x201a076c03506aa 0x10ee3fc87431be2 0x3b605580ed0065) (w 0x204221ec51d176d 0x24425d80cb1962 0x17a4113c227006a 0x2a3419483530972))) (q (q (w 0x2ac01980ed15e2 0x316c5e8837881db 0xca601980351486 0x151409b872f0af9) (w 0x257c2f085f90546 0x2aec4d886770b4a 0xcc01a85fb05be 0xa9a242c4bf094a)) (q (w 0x143e264814b116a 0x1e5c3cd87950f0a 0x1fca309c5fb0e7a 0x228c44c88910a1e) (w 0x17ec30984850eba 0x2ee42948bbb0a0a 0x2ac019803506aa 0x12143c3450f897e)))) (q (q (q (w 0x2ee4294850f101a 0x2ac019803506aa 0x8043874485897e 0x1e1c3a185a505be) (w 0x2a9414685e1101a 0x17ec1948485050e 0xcc076849b094a 0x1f6a194c4bf006a)) (q (w 0xcc468a83290762 0xd5425f80ed0156 0x6ca194c0350066 0x2e745dd8aed071a) (w 0x3b41aa84bf0156 0x8d401a83290066 0x148c29541b38652 0x12fc0558bb914c2))) (q (q (w 0x12c401a835517c6 0xcc07681b30966 0x207c6c288248367 0x2a82194c789103a) (w 0x13b40a58313184e 0x2a7c28284c909de 0x17e42a28b250af2 0x19dc55486d312be)) (q (w 0xb7c55d82f30cea 0x213c07685fb0956 0x1d2c3c780ab10b6 0xd44a4828d005e) (w 0xcc0d98af11546 0x2bc4017885710be 0x342a1d8c0330366 0x147427e84858302)))))))) (q (q (q (q (q (w 0x32c070449b9b52 0x38646189530896 0xbbc146898b0ed1 0x2884070867505e2) (w 0x204c25183e10936 0x2441898065021e 0x17a457683b70776 0x17ec1aa8eb51486)) (q (w 0x118c57880ed006a 0xcc0d984c508fe 0xce1d880ab099e 0x2ae01983c10769) (w 0x153c23880311c05 0x14fc07280e30a9a 0x99426380f50162 0x4427e89ef0b7e))) (q (q (w 0x191c1098577031e 0x87410f81f703f2 0x4446268c3f027e 0x15cc1708a810182) (w 0x179c5758ae108ba 0xd454382c107f2 0x1f7c54683db14a2 0xcc53d8a830826)) (q (w 0xc63de8a890a3e 0x24c06380690c15 0x5f44848c410116 0x387c123812902ea) (w 0x259434081fb0426 0x1ee441e89150af6 0x11c425585051056 0x151426d854d0a9e)))) (q (q (q (w 0x10841b886710ba2 0x17ec01880a9145e 0x1f7c01a8a870782 0xcc53d8a830826) (w 0x147c3de82df1512 0x26cc3708dd88063 0x20ac71186811286 0x174426d854d08e2)) (q (w 0x28bc21083710f06 0x4ac2b985e70152 0x188c01887a10402 0x1b944af88bb0c4a) (w 0x19e433d865d11a6 0x1ef40bf86750cee 0x1f7c2b18a7f0bf6 0xcc53d8a830826))) (q (q (w 0x27ac1528a890a3e 0x2302018c035150e 0x27ac034c20f0136 0x2a1c01983c10fbe) (w 0xf040344093806a 0x24c3de40698066 0xc608180311d4e 0x2a3406780d51501)) (q (w 0x2bdc1fc8b168127 0xa8c2f1409b88f2 0x2c1c57e851d0b82 0x1e8467f80928163) (w 0xc4c09f814b08be 0x14142bb84ed09de 0x2c5c26484270bba 0x133c05480b11942))))) (q (q (q (q (w 0x3a9c3698a830136 0xcc55d80690cea 0x1f7c28f8a7b0206 0xc45448479051a) (w 0x1ef401a8a87151a 0xf740348ea68063 0x2a1c14880330fbe 0x2a243de8a7f006a)) (q (w 0x1ef2049c0310206 0x24c6c9828700d2 0xc41ee8ea70fbe 0x2222018c0330206) (w 0x10c42d140938156 0xf2c44e40a9884a 0x2ae019803107b2 0x351c0348107112d))) (q (q (w 0x2ac240820f16f2 0xf0401a85fb13be 0x386019803107b2 0x39601983d10e3d) (w 0x53c0a3862b00cd 0x254425580f50cee 0x21a4445881f02fe 0x1e643ab889f1632)) (q (w 0x201c3e4883510f2 0x24c44b4067806a 0x83c5bc8d4700d2 0x277c01983c10bf6) (w 0x141c1ff4093806a 0x24c3a1875b0ea6 0x19d433c865d1176 0xf642f380670836)))) (q (q (w 0x277c26880330062 0x3ab41fc80c1006a 0xc40728033128e 0x1d44148806880cf) (w 0x200443b888710f6 0xf6401a80671106 0x2de2033c0330062 0x1dec4ef8507041e)) (q (w 0x17ec3bf87770e76 0xcc1ec83c1006a 0x19e018806701ca 0x1d343ae84ab0e79) (w 0x277c05580e10126 0x19c2678a1f006a 0x19e019803107b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(13,14362820694),(23,14630510679),(24,14631419999),(25,1704031),(26,1499231),(27,8929061902373466005673),(29,32340979549718945017839630),(33,69521315270132644193656966),(34,11543994509),(44,66499000698578074529357971),(45,74962256293718157952106630),(46,1035947225669755014),(48,72543076286226123304812682),(51,1117012568784494617),(53,34760122465543010581405718),(64,4612208495364166582301),(66,1049465171377447046),(67,8523368657784717525126),(68,9187505488733301489803),(70,927808049665204302),(71,3505273217412321640473),(72,117660227911766),(77,75264598474116210959696072),(84,1094498969097773234),(88,75264524642109967363121334),(91,1032477053826637493076628840473),(92,61149396659299293439878382403463905336),(110,9187573055923462897873),(114,1094501717474140255),(116,5050914267814729385773009723588633),(130,13651113095330943262770),(133,100953791849970842697588750),(143,91819019944070),(144,94018043199622),(145,98416089710726),(146,124804368777350),(147,9150670554527931392200),(148,14905419600110310195234),(150,95117554827398),(151,99515601338502),(158,194621209362531),(160,9187523502576551821372),(164,247607957310063223079140941863),(166,2170472873464402218495466168180754),(168,10846928735012546469894),(169,10847144907794660253719),(170,411078048925814595148352666896638757109794),(179,819750800968704134),(180,1035923583082487942),(181,1035927981128999046),(182,1035927981531652230),(183,1121528814205796553),(191,1441288228589789213),(200,38689574254271261716135983),(203,11142189231282564972561),(205,12322888959833724805134),(207,10994520702001000833034),(208,2150183021712667094620374800023562),(213,102266259734699),(214,95669055742090),(215,102266125508746),(216,37783101309053563100954641),(220,133604085973038),(225,1121529914053157077),(226,4644971415486526349133484617547854),(228,103915594293390),(233,1121528813870096557),(234,8744666513181148037259),(239,51680335159311),(258,9150666037732687855736),(267,16107577518),(268,31435871654542306642878486),(275,64685132245673788167135257),(278,4612231017210392805405),(279,111225898279992691517685777),(280,1441218404903411729),(282,131956026818655),(288,5050921698480637400433887798542482),(289,56826413423925238221193362),(290,1089973376486105234),(292,52174511276858908223245567086349860904),(296,126034796609696959604080660),(299,1035943925054292115),(320,330794342172799683370721218246018749218966),(334,16107184252),(338,16644513974),(339,1441222253261217809),(352,133605160050835),(360,11585118260682304167978),(365,921139219441970303187357696050),(368,1548474),(369,569519219266552935536223912070),(377,37783101309053011734274065),(385,14794739153262386675778),(398,103375480398456633684475911),(401,487301631484064890391735115939970007236679),(402,2069053393575331976329668780900358),(404,1711499812279124026),(408,118761685901447),(415,562075254473510201339326947350),(419,9150521906047507890285),(422,563001634427650090),(423,11677712430),(425,117661569376280),(426,16711983286),(427,136905439715529),(430,1085489020191244460),(432,2028466290842674116885172300431366),(434,127007620407462),(437,12175256455500821782538),(448,13429788193594314154028),(451,163425616307353245215308726278),(452,1049465170840576134),(463,1540282755446235158),(464,927843789497425974),(487,1859699),(491,132505044328590),(497,2028466291749516060052333485178886),(498,19109680895795185690677187267669344262),(504,12470404365078758055954),(505,94907539848267665450065946),(506,1089970077414260850),(513,114856882168455734454255708),(517,65894427117316265315844242),(523,1085489020795486384),(527,1441222257623244817),(532,7859263338288086687922),(541,13577884615422711234614),(542,75264524642109967430238414),(543,7637789816663504404615),(544,8412526042313250930856),(545,977399330868134008),(546,792729753094414482),(552,4908937391521744335752157070565398),(553,62266542718699615767887898),(557,1121528813870399686),(562,122408203798455938494070850),(564,599235523049776077893129723958),(570,1121521666105204940),(576,1117025754669318160),(578,136905372278951),(583,1657386792393703503),(585,8929264587446643253417),(587,8966158070098450620623),(589,9187564043226314096814),(595,1121529912375042229),(603,284758551601751309691830812694),(604,1089988771393192031),(606,113258086907965),(613,18581704685975291896815330179570900602095383067525610482401336),(614,12483264573),(615,1982691),(616,1884387),(617,136355079839911),(646,9150666051479267909830),(650,132506721845420),(651,13282160193960348811304),(652,297137347494716228791800496162),(653,891425031574052344718489354278),(662,1117024664621465800),(663,1117024664621465768),(664,1080992019110232232),(665,1117020816129196200),(666,9150666051479267508390),(668,1026938926433665171),(681,9150675057571963535416),(682,842269348727054478),(683,277331515939561726010775109666),(684,13429788193594314162220),(686,124806650757288),(687,16108069036),(688,15906611372),(691,842273746773524627),(717,74962329603240870652870710),(720,1414189110826254383),(729,13959405657),(731,13724918087124272185396),(732,10884029392041627942946),(737,136355885498580),(738,134706416484532),(739,4612194984015461744688),(761,4612194984014454939665),(766,28992077918),(773,14351864145614343323654),(774,8486466158039661658246),(775,14315123789751604543522),(776,14942159955973048975366),(778,15089887040847405711394),(780,13577366650333239574576),(781,108202661326189092844003375),(782,1544765462205054998),(783,3547451),(784,99517547561103),(785,3481873),(786,3449113),(787,3547417),(788,4612231017210527285304),(789,3416349),(790,2454431560583041301546289728946210),(791,14499591230488700059682),(792,9187564043776405405867),(793,14794739135668052885538),(794,14499591248083033849922),(795,62481180327850433147260166987009744952),(796,9187573042176412975271),(797,3186983),(799,14765654105),(800,247605539200129040543652315146),(801,14647165200672710262850),(803,1085463729074913426),(804,460551175557748524923203297302),(805,8523391177432659263695),(806,3449191),(807,69520134534379144305860742),(808,38689426680315922522431502),(809,3547439),(810,819750800968704143),(811,13355929156955920621615),(812,117653516001335),(813,132506722099376),(814,3383607),(816,1364621477110136854),(819,3547447),(820,1441222257623359536),(821,4722789854223926706202),(824,14020088512500852293692),(825,80273610948675),(830,129361814882706616266219546),(831,3547457),(832,14942313105852063088706),(833,2028448957264014187361744988487686),(834,80273610948709),(835,1035908187906162790),(836,1080977172750319670),(837,1080944184179867760),(838,15052993570294320398402),(839,1878064824006098994),(840,80273610948636),(841,1116972981198831736),(843,3023183),(846,4722848418062922276878),(847,3514703),(850,1080977166642380828),(852,80273610948714),(854,1441220604195176496),(857,3449175),(859,3514711),(861,3383643),(862,3416411),(865,3514715),(867,1035941725024346255),(868,1544791853705740358),(869,114363102478407),(870,100949254004974105169363023),(872,932341341542989959),(875,1508763056686776390),(876,134706416525492),(883,1040449725315760270),(884,3481963),(886,13466420430076284846086),(887,132505110683753),(891,8523413693231168536710),(892,37783396497502685851615326),(893,73148498570860252624249006),(894,824256598411174023),(896,3383667),(897,35063091988392191936053318),(898,3449203),(899,66526762164272),(901,2434178864865653283477311055216692),(905,1035948325181448397),(907,13577380161132188794897),(908,4908853193163286303250483272679453),(910,16175112400),(913,1508769654561849426),(914,63145348290971402350547985950191345693),(918,70375052902448),(919,101716705263788),(920,113809789468811),(921,28186771550),(922,28455207006),(923,38689869442725882091987023),(924,1085489020191482032),(927,1026919683100868776),(945,80273610948632),(961,4612231017210325631005),(977,101716571013289),(979,819735405792378934),(981,837749804301860922),(983,981899081869263046),(985,927821796849270862),(987,963869287847886934),(989,981864992377716826),(991,73450840764777346622742678),(993,1441222253462618141),(995,133603012305043),(997,1121529363692978356),(999,4612194984016132948048),(1001,2941275),(1003,98967590600828),(1107,1094495120471548102),(1108,11677868081),(1109,196819561537603),(1110,196819561537571),(1111,125359158403281),(1112,1121523314097201318),(1113,11807037737636243415069),(1115,127008760971335),(1116,68725785362461),(1117,3449209),(1118,3088705),(1119,9150670554525783654568),(1120,1441214009541328913),(1121,3383599),(1123,28723642462),(1124,23287824478),(1125,27717009502),(1126,4722911475605470642232),(1127,13872528070710125060121),(1128,6862846399589624045622),(1129,3383611),(1130,2028448957264014187371642338213922),(1131,4722911482202540408888),(1132,3481959),(1133,38689869460746878073749542),(1134,114363102093451),(1135,4464634545523806421080),(1136,15200693644017212915768),(1137,100615380738099),(1138,74962256293719262832951494),(1139,972895730972352647),(1140,8523422700980246069390),(1141,8412692695292820635790),(1142,599235522163904476957613948957),(1143,38689795660254835544285201),(1144,38690090848697360352673840),(1145,119860392173706),(1146,11142297321521979711530),(1149,175929444204591),(1150,4722789852024635015190),(1151,131948912025659),(1152,100617260548135),(1153,11142315338119512449038),(1154,911162559004888571988586995760),(1155,118209782169742),(1156,1396182408629731366),(1157,995415378779332754),(1158,4722888963654916227154),(1159,601707171408358357520178626707),(1160,132506722082992),(1164,1044962122311065775),(1165,963866537121988686),(1166,963850593868234838),(1167,819733752497750062),(1170,3481935),(1171,3449143),(1172,3121473),(1174,232760536037143348928926007322),(1175,3416379),(1176,316950432973840415854866948125),(1178,80273610948732),(1179,1026942225773895887),(1180,1040449725382910154),(1182,120410416005259),(1183,118209245298823),(1184,3481903),(1187,125358554357967),(1190,544999332492312632),(1192,9150012935513577930774),(1195,1103503417291497651),(1197,1117010367546572857),(1198,1040432131183337622),(1199,3416445),(1201,113811266068650),(1202,14315123807345938333762),(1203,824241204979908742),(1204,102814740168794),(1205,96217603424395),(1206,102816082477195),(1207,113811198787734),(1210,3383631),(1211,27506309415048039130251290),(1212,1121524408642306150),(1213,114907287519310),(1214,9187528005075795230806),(1215,824254950485901447),(1216,1544791853705510950),(1217,1044962120432017583),(1218,1040432130981970062),(1219,15089999657227509891106),(1220,8929260079443331440723),(1221,499771),(1222,126456320278589),(1223,842269348726947979),(1225,868413),(1226,13208413754460270542886),(1227,102816149790859),(1228,972895731307430035),(1230,16711983288),(1231,102816686727315),(1232,576512433108410385),(1233,3481969),(1235,127007553347719),(1237,981898531509231754),(1238,981898531508961418),(1240,563013731270230072),(1242,12214280208),(1244,38690090848697360352739384),(1245,15906472108),(1247,1445688469694595098),(1252,2170465435547780508135207559380998),(1254,3416435),(1255,3088755),(1256,11142315338119445266446),(1257,136346555850807),(1259,4722636725238720970766),(1262,936862532081139847),(1263,16644489273),(1267,102266461053066),(1269,16643465271),(1270,1445688469694529562),(1272,1116994973847191595),(1273,1085492868750647503),(1275,10335928343),(1276,13208332681418425950255),(1277,62128715694127),(1279,532377693099126095157727977610),(1280,37783175041968518790848534),(1282,96218677321870),(1283,11585073225236054728730),(1284,3416427),(1287,132505044328583),(1290,562165746292053944971454513336003915743298),(1291,1026919682631098536),(1292,108208048306936699987705926),(1293,927808051544481870),(1294,132505916866767),(1295,74962330121229603585056975),(1296,16107552817),(1297,1085495068847669424),(1298,16106528815),(1299,1396207697464320022),(1300,14020088508102268911676),(1302,3023191),(1304,8412683685344585105555),(1305,8486470663288824971407),(1306,8486470663288824971398),(1308,8412683685344585539734),(1309,1026942225773961416),(1310,316947410622438421332469669935),(1313,114363102478511),(1314,936862535503896711),(1315,1085485721589465289),(1316,118761685573767),(1318,131953543487656),(1319,74962293209726508034818248),(1320,125358889951436),(1321,8929206034605582499975),(1323,16926990832651539952484374),(1324,136904500256972),(1325,16644513965),(1327,9187568547375831777492),(1328,125359158419656),(1330,930969599781064652067789275161),(1332,136903694032953),(1333,101717040849064),(1334,75264635363109006095352008),(1335,9187559531376926834827),(1336,1914089222441615402),(1337,113813011087535),(1338,132505044336838),(1340,8486326530506415587462),(1345,132506453704913),(1346,1121529363693240532),(1349,12322906976431257542726),(1357,96217066496016),(1358,136351656124432),(1364,1080983771698561119),(1365,977398780709625990),(1367,1121530462063894697),(1368,136905573990569),(1369,131952805003313),(1370,4722789871818260496410),(1372,136903627784342),(1373,175930249510941),(1374,7505387856700126030729720984199195),(1375,13356005721448725102666),(1376,1121528813870252208),(1377,132505110650929),(1379,113650834045464184061886489),(1380,1085495068847743184),(1381,1040449725517127830),(1382,27918336094),(1383,972895730904776839),(1384,4722776353871411855374),(1385,1085494518957400233),(1386,1035925232752582790),(1387,4722789854223926640666),(1388,4612231017210527318076),(1389,4722929496601989464156),(1390,238052656480285),(1392,118761685926023),(1393,114363102478471),(1394,175933739761724),(1395,132505044336775),(1396,1950088878576943126),(1397,8486475169637500305608),(1398,8486466158589753508040),(1399,75264635363109006095343816),(1400,136903963369680),(1401,8486331036855090659496),(1402,15906570445),(1403,9187573055923462799573),(1404,13208413754460270772294),(1405,116010826260627),(1406,1121523315976634537),(1408,1121523315976364201),(1409,8560329705974331457736),(1410,1040455772629491847),(1411,1121530463808970968),(1412,1044962122311327951),(1413,1080992019110232231),(1414,130305953980587),(1416,9187564043226448634064),(1417,4612194982365254606896),(1418,7302553858654636807934968194465862),(1419,9187514494833246453960),(1420,16107044925),(1421,131955691233486),(1422,12214313014),(1423,1666466560019808338),(1424,932341339932147846),(1425,1040450275608510671),(1426,1121528814205984976),(1428,131955691249870),(1429,827009236169686802115452338255),(1430,1441214006856900633),(1431,101167352135815),(1432,70375052869680),(1434,119861331779735),(1435,8486479672687237652682),(1436,981897973699403803),(1443,145657470096019569166547312004427082432546),(1444,100949106390483070995275783),(1445,936862535571259531),(1446,2170475350252355925755882562535503),(1447,576529478088851485),(1448,70375052902456),(1450,8412683685340961161351),(1451,837732759723499571),(1452,73147945028910507017592978),(1453,492728548786953075409384194062),(1454,69521130771167260804972683),(1455,569518312424587249826945130696),(1456,968374534997622918),(1457,2271889873848535090615370251567138),(1458,284758853980834210783664201807),(1459,69521315274641193637101768),(1463,75264524642109967228846280),(1464,940909693458729988909940834361),(1465,4722848418613416312911),(1466,68725785452592),(1467,37783101295544413486030865),(1468,4722875446807511892016),(1469,114852675792886373922201692),(1470,8929206035155875692742),(1472,916177787583101432530488442964),(1474,1630361895557636173),(1475,1012658830855501803807421095942),(1476,1116993322700849286),(1478,8412544060559849750675),(1479,1040450275608019079),(1480,226507985715248),(1482,1085497268139008167),(1483,1121515068766748853),(1484,1103507267192979656),(1485,1085494519091929307),(1486,14832845001),(1488,1094477526137757831),(1489,9187564044322335940742),(1490,136904767873081),(1491,127008090284167),(1494,8560329705972183711912),(1495,8929061901822569136274),(1496,1089998115900416135),(1497,136905574121529),(1498,9187564032779745624237),(1499,8560329705974532849870),(1500,9187568547375831818456),(1501,75264561580636860640370904),(1502,1121529364297220297),(1503,1441222257891827768),(1504,175930249535536),(1505,134706416484541),(1506,100616790794378),(1507,4612194984014522048529),(1508,1121523865061089449),(1509,1121523315305275561),(1510,97318457401512),(1511,117109666349102),(1512,136903627743435),(1513,616567288431679170618536394952),(1514,15089945614031377539106),(1515,8929206035155875651785),(1516,114363102224523),(1517,1026942225639629000),(1518,8855486620551492485288),(1519,1094493471136735379),(1520,132506722107595),(1521,9187564041576107335884),(1523,1085495067505270953),(1524,792372905794208221731897073678),(1525,133606837706953),(1526,1026942225236975816),(1527,9187564043226314367183),(1529,13208332681419164295238),(1531,1121528813870317752),(1533,13355924648406880313355),(1534,1040455772629557383),(1535,1044962121035997319),(1536,1089990971155439762),(1539,1666466560019677234),(1540,100067437764751),(1541,12618090910408166268950),(1542,12618090910408166268998),(1543,562982392235900954),(1544,4612231017210124402744),(1545,8966090515553747280019),(1546,1441283830744285231),(1547,9150404814659709632569),(1548,13651153631026661310546),(1549,1085463729074946190),(1550,932356186829086859),(1551,981904030141407378),(1552,8486322025257252274310),(1553,837765749099577482),(1554,1044962122311000233),(1555,114363102445743),(1556,1049465169229701263),(1557,1040428282691272873),(1559,11585672290856436957231),(1560,1103514961828012178),(1561,972895730300936330),(1563,96218677100583),(1565,1950085030084952078),(1569,8929206034601757237383),(1572,837765749099683982),(1573,114852675792886373519163437),(1577,1040432681274695830),(1578,788210208669253766),(1579,1085495065357689003),(1580,64987400589598832329089163),(1581,7933036814229268979851),(1582,4722614207239979999254),(1583,981902926401323098),(1585,1441222253462552605),(1586,34760122465543010514051094),(1587,968374537145409671),(1589,1040455773166624934),(1590,69823804979453883109982342),(1592,968382784086392978),(1593,2089335797133173826439968242941962),(1595,1080966169043017775),(1596,4722789847626051567654),(1597,11437499272096421175334),(1599,75264155684704447117074579),(1600,29922832695026112912244742),(1601,1396146123604959254),(1602,13356356998920520818735),(1605,128107534688406),(1606,98967590600720),(1607,1121530462130905270),(1609,102266259726479),(1611,113643749973274493660758072),(1612,1441220604195102737),(1614,100615448510550),(1615,117659959222411),(1617,101167352037514),(1619,133056410730662),(1620,1121528813870399654),(1621,842273747109200022),(1622,118210855911559),(1623,1089984367642452046),(1624,34760122461037210118594582),(1626,121510666264714),(1627,133049028091920),(1629,56826413423925238221193367),(1630,8486321992267675230262),(1631,819706265579470877),(1632,1040457423172321486),(1633,1040455770549117063),(1634,127558852501670),(1635,96768768532615),(1636,75264561576132708304052391),(1638,6789226075725338370219),(1639,102266997956777),(1640,13577348635934797389872),(1641,100059182407727),(1642,16175128777),(1643,1121528814205984944),(1644,96768768688143),(1645,1085492869287575764),(1646,12765628834750780792858),(1647,4908912642396202648349303235002568),(1648,1117024664621359272),(1649,131957033476281),(1650,1121523315976298665),(1651,1040455770481959054),(1652,1117010367546597430),(1653,1117024664621293736),(1654,9150670554526656102568),(1656,1080984871345234126),(1658,120407731691654),(1659,68175828475979),(1660,1103483076057931942),(1661,986403780873633931),(1662,8597218685024632193230),(1663,96768768655499),(1665,128104850071694),(1666,98967590600810),(1667,968376736503939206),(1668,981898531710288010),(1669,136905372336297),(1670,842264949606695046),(1673,134706416558269),(1674,9187568539678377894089),(1675,73146875099735434166681735),(1676,563013731270197277),(1677,10334953487),(1678,96768768688283),(1679,13208386729564038815782),(1680,153825742750172195952898288667683769876514),(1682,128106460790951),(1683,1914089222441812010),(1684,1067455378080784550),(1685,8597020504648110669993),(1686,13208337187767973437478),(1687,986380137682550918),(1688,132502963716201),(1689,103916131229846),(1690,74055635513298410416554126),(1691,599232499111769452597506064552),(1692,16175112368),(1693,1035941172315086919),(1694,599232500292500697545736077446),(1696,569518312424582741825109966982),(1697,569518312424582728630970433670),(1698,69521130766643865874161798),(1700,14462490573459618586630),(1701,828762948495360138),(1702,824254949210833034),(1703,1121523863249158325),(1704,1121523862846480534),(1706,1117019159009247337),(1707,564555066033151200969620537478),(1708,1116991675178483832),(1710,100615649910926),(1711,1089988765688963158),(1713,13355924648408021327914),(1715,13651113095330339184727),(1717,136355684065397),(1718,8412557571359201657000),(1719,1026919682631073959),(1720,134706416476340),(1721,1089984367172657233),(1722,1090003059340124272),(1723,1117012562744901725),(1724,247606446115881703097323814922),(1725,247610677466957843638193053736),(1726,73752297262757529670533266),(1727,9150675031733708955702),(1729,931005871798895127404382863416),(1730,14020088508102268911645),(1731,544997683627483183),(1732,896317493198766215),(1733,68915671629080378624761991),(1734,4103501831972760588003893858323376422833782818),(1735,103367622207080622914215958),(1736,101167351849095),(1738,1103498469489172659),(1739,1085481873164337325),(1740,75263602219316446341030067),(1741,6936818046012461760659),(1743,1040432681274720431),(1745,11437499272096421175318),(1746,50033081278492),(1747,8486430115490425069607),(1749,37783101309055213106339857),(1750,8486484121854260568154),(1751,1089984367172116495),(1753,569508639837294579293726507175),(1754,13208332681419566997542),(1755,1035926881885814886),(1757,1094502817254269129),(1758,1094495120404390089),(1759,233104854622302),(1760,1441222257086529583),(1761,16711983320),(1762,91282385702865980080119822),(1763,1441210158834712624),(1764,11806997104073990668336),(1765,16644964481),(1767,842274297670402223),(1768,828762948562706598),(1769,1711436585126035516),(1770,1950125162796302374),(1771,2434178864865948503441732438204450),(1773,932341891634380939),(1774,8523413693231168536719),(1775,824255500577259655),(1776,986402681496125579),(1777,7896048721899419648086),(1778,1121530463808970936),(1779,8892294512816187367510),(1780,1080977168656080974),(1781,113811198754843),(1782,1117005969499996217),(1783,69521278340602505079373966),(1784,1657386792259280913),(1785,1026941675816779983),(1786,517286689427102108695301729244003095109658),(1787,1121528813668868272),(1788,38689869402176441069002778),(1789,563012082136997935),(1791,1080962878159519856),(1792,1067478470845169864),(1793,539769061058762446553242501160),(1794,616567590663134074275762970824),(1795,1040432681274704047),(1797,837766299459616934),(1798,38689869460746878073782314),(1799,487304290122605574901487157182466651111458),(1801,15938563409164618137660),(1802,1026919682966642856),(1803,108203104088588605979025455),(1804,1116994970222714923),(1806,1080966172666880043),(1808,8855473044873370263623),(1809,981897974504611855),(1810,91282754799957857779703846),(1811,131955220652110),(1813,1022435325195247754),(1814,102262903267371),(1815,74055635715979087561023695),(1816,1040450275608486038),(1817,69823878775441777262977166),(1818,1085494515601866921),(1819,72846304009446391815987376),(1820,119310837670039),(1821,38690238436166247341867100),(1822,1040455771018895529),(1823,940906973449409311594649436220),(1824,1040432681274458250),(1825,8523422700980246069387),(1826,1117005965338992655),(1828,1067478468093370536),(1829,97318457401482),(1830,65891179958851513948192815),(1831,8855274857350157426731),(1832,68175828312091),(1834,8486484108109022879815),(1835,6937153602757642903437406078885910),(1836,100949475365900790123339790),(1837,1540348726613663766),(1838,74962293182680717524852908),(1839,117655865213017),(1840,842273747645841542),(1841,74962256293718160435437736),(1842,1080930438539321431),(1843,1035945570160394329),(1845,19084608424911073897227272737965378333444705984738815713230877),(1846,1414224295265525810),(1847,968376736571383955),(1848,68915671633582329186009230),(1849,1085468127255666827),(1851,1360149213027319846),(1852,69521167570066619963170950),(1853,594267742928275589939755794544),(1857,842258351731556380),(1858,986406528176316550),(1859,968374536943911051),(1860,932345739924947091),(1861,1116995522328051832),(1862,6937183316948720518830955654995990),(1863,203417369329699),(1864,111829881547431942942285874),(1865,96217603334167),(1866,1360119526213222414),(1868,1085468127255675049),(1869,100617059229834),(1870,918845936159113366),(1873,109412029908202684592807978),(1874,118211594076249),(1876,4612167936026331176986),(1878,8966144558749409992854),(1879,8043712753078981705863),(1882,9187505489833484738763),(1883,131953811923116),(1889,8929151975460893876271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cec3bd89eb05e5 0x1e043b887790ece 0xc41ec80350ebe 0x8d2033c0670066) (w 0x19c018803307b2 0x3dc07d868a80cf 0x14c162845080d3 0x1b9c12980c1021a)) (q (w 0x2bbc15180e51c86 0x16942f08ab1191e 0x1dec255828d1a32 0xd440383d50f32) (w 0x14e41ec868b00e6 0xcc401983d11b86 0xe74434897b08f2 0x19c018803307b2))) (q (q (w 0xa1c0fd8b788127 0x13ec2f08c590a0a 0x21c2678e2f18da 0xd42fd832f01ca) (w 0xc401983310782 0x2ae049806708f2 0x22444448dab0ea5 0x2ac04988650f2a)) (q (w 0x39616f875e81c3 0x19fc46082ef051a 0xf042fd86190dfe 0x2f3a076c20f0066) (w 0x317409f814b14de 0x40e2fd89350f02 0x219c3cb84ab01d1 0x83c08180ed0ef2)))) (q (q (q (w 0x24c1e885390662 0x109c22e80c10b4a 0xf641ea80ab14da 0x19c23c8dc3128e) (w 0x38607080330062 0x1cf42a3828d0101 0x3843aa875d0e76 0x2ac53685a50126)) (q (w 0xf6423c8dc307aa 0x24e03380330062 0x1e9c070c1a91841 0xd42f5809308d2) (w 0xf4429c83310b92 0x109c22e81111c0a 0xf641ea80ab14da 0x19c23c8dc3128e))) (q (q (w 0xefa033c0330062 0x36ac427409386f2 0x1d2c1ec8aa910ae 0xbc018878f0066) (w 0xbc033885f00ce 0x1ac64b8822805f 0x7e42828bcf1d86 0x19e409f88bb09fa)) (q (w 0x17ec16f817f12a2 0x1794267803513be 0x262c0354031805e 0x277c01887890f36) (w 0xc601785e5006a 0x5f430580b301c5 0x1744123812900da 0x443408965074e))))) (q (q (q (q (w 0x11c44ba88bb0c4a 0x19d433c82110a9e 0x2814040894d095e 0x166c16f817f03ea) (w 0x1d9c3c383a11afe 0x1e943ff87f91016 0x14c01c80310fee 0x444251835f06ee)) (q (w 0x17a418980c1021a 0xfdc2f2845908ba 0x17ec1ed8a830826 0xcc26084c30782) (w 0xc601a89df005e 0x2e1a033c5e5005d 0x254404580c3018e 0x145c0ba820b02fa))) (q (q (w 0x12bc340868d0dc2 0x100c238846f0ba2 0x22ec31188ed1aea 0x19dc33c867b12be) (w 0x1e6458c877b02fe 0x22743e4883510f2 0x17ec0188847100e 0x139c01a89df0782)) (q (w 0x1d12018c03300ce 0x11742f480c100d6 0x2a0c04085f107ee 0x1d5c65b84810e7a) (w 0xc43a1875b0eb2 0xbc01984c300ce 0x2a0a018c03513be 0xcc26183dd16ce)))) (q (q (q (w 0x19d42578a148103 0x1324238846f1a32 0x222c4768d7502fe 0x21e43cc877b1136) (w 0xc4040889d106a 0x277c21c802f0906 0x2072018c067006a 0x11742f480c100d6)) (q (w 0x1e5c54182df07ee 0xc440288951126 0x277c01780330986 0x2542018c067006a) (w 0x15ec67a8c0913ee 0x145c5d384fd02ea 0x17445c084c910e6 0x1c0445d86e10d4e))) (q (q (w 0x19e423886810606 0x154c25684af0cea 0x1dd468c82df02fe 0x21ec43f8d6b0f26) (w 0x20bc441880110ee 0xc426a84e109c6 0x130c4ef8067099e 0x120c01980350bf6)) (q (w 0x1922018c439005e 0x1e7c3c085e90182 0x228c52883f708ba 0x227c03383db1506) (w 0xd40188887101a 0x1162018c02f0066 0x2f1c410406b86a2 0x132a040c759112a)))))) (q (q (q (q (q (w 0x14442a88547095a 0x18dc38c80b90ce2 0x1a9416f802f0906 0x3b43ad408b8ac6) (w 0x1a24040808b112e 0x19d438080330782 0x19e445d867712be 0x1a940bf867b1346)) (q (w 0x17a42b1803513be 0x19c0188439005e 0x88416b80b68117 0x152c2a4868d0c2a) (w 0x268c28985cb0ade 0x11bc33b867b16f2 0x23b44608471041e 0x17ec3cf87810eba))) (q (q (w 0x22642b180330782 0x228c44288390faa 0x229401a880d051e 0xc601880670116) (w 0x128a033c9370065 0x117422c83af021a 0xf441888a5107ee 0x19e033803307aa)) (q (w 0x21ca045c031005e 0x17941fa8b09038a 0x1384441887710f6 0x4ec26f81350272) (w 0xc41ce83d90116 0xc621c802f0066 0xcc5308dbd06ad 0xc42045c4791b86)))) (q (q (q (w 0x128c5e883df0162 0xd458b845d021a 0x22c6e180670066 0x25ac3f6408b88f2) (w 0x114411480c10b42 0x19d42f488d3103e 0xa343458abb01fa 0x224c3cc889b0ef6)) (q (w 0x101401a889f100e 0x370c5418bd3174e 0xcc1ab808b07ee 0x11e401785e5099e) (w 0x28043a240ab8062 0x31743af40b38e76 0x4fc059820f16ee 0x17a428180810d12))) (q (q (w 0xd42fd80c108ae 0x2a0c5e980670782 0x22c1fb8a5f0a0a 0x370c267803306ae) (w 0xc401785e508f2 0x22a458940678156 0xcc1e087451536 0x2ddc0768796816f)) (q (w 0x4542f488d1016e 0x10141e08067093e 0x2f4c5d38a5f0a0a 0x22c1fb8dc31506) (w 0x1794267803306ae 0x2ac0188479005e 0x83c1468b7880cf 0x19c406875d0f02))))) (q (q (q (q (w 0xfdc52f85050156 0xd42fd83570116 0x133c6e180330782 0xc423c802f0bca) (w 0x19e16f81b08063 0x1e32045c0ed0e75 0x12ec1a984b9044e 0x179401a80310122)) (q (w 0x32c63240ab805e 0x1dec40f8b191136 0x1de205bc035100e 0x2d5c047408b8116) (w 0x32c059820f01da 0xd401880910116 0x1d0c5e387f48117 0xd4040808b100a))) (q (q (w 0x32c2040c0330782 0x2094451879f0196 0x2dc040880d0f02 0x179401a80310122) (w 0xcc05583d9005e 0x452017c02f0bd2 0x27c4607403180f2 0x7e438388a51046)) (q (w 0x2b242be8d2503f6 0x2cc2019c02f04ce 0x27ac0198dcb1566 0x7e42294033805e) (w 0x15f43df8d2503f6 0xd622f85e71592 0x230c35d848b1c49 0xa1c09f82f10cea)))) (q (q (q (w 0x261413f8285069e 0xd46e586891566 0x117c2f384a50066 0x12d4186859f07c2) (w 0xce017845d084a 0xca44338e231205 0x230c35d895f0916 0xd601786750cee)) (q (w 0xd447d8b1905d1 0x29bc1a78a25006b 0x177414387bf1a4a 0xcec0198b070bc2) (w 0x12d4004804f15ea 0x101c21285970202 0x2e7422e845f07c2 0x179c252810f021a))) (q (q (w 0x2092019c02f01d6 0xbc44c580818c06 0xb3c496408b85d2 0x1d743a283630332) (w 0x8043a487550e9a 0xbc0fd81f5069e 0x2ae3838804811f 0xea059c02f1195)) (q (w 0x52205bc8971c8a 0x664137883310ea 0x1ccc56b8e4d124e 0x1bc01d40b9805e) (w 0x1fe440287430077 0x1d7401d884c8187 0x30c05c85ff1132 0x17fc44f403b816e))))))) (q (q (q (q (q (q (w 0x337443740b78c0a 0xca05cc899109a 0x23c75440338982 0x1aa449a80f5069e) (w 0x1eac090869118aa 0x44406780d518be 0x180c5b940c3805e 0x1ecc3dd86a9126a)) (q (w 0x4541f08407004a 0x179c061845d08be 0x27b2061c033094a 0x1540fd808b031e) (w 0x2bd41cc838d0afa 0x22a063c98b0982 0x33fc10e81fb137e 0x116427a84d30152))) (q (q (w 0x14cc06384b5084a 0x2b245ce85e71a06 0x22e4c584c10e3a 0x15f402981d50355) (w 0xd3c01d81fb011e 0x179c252898b0116 0x232201dc02f0982 0x20744128cdd0c06)) (q (w 0x129401d88151022 0x21ba01dc02f0bce 0x874736408b9ca2 0xe34047c26500aa) (w 0x3c25a80bd0732 0xdd4031808e818f 0x44063830b0866 0xdd2031cd030422)))) (q (q (q (w 0x71c02a408f871a 0x62c0318215039e 0x257c2fc85450afa 0x169433a867711a6) (w 0x22c30189b105da 0x2b2404784a51316 0x180c5a740638e3a 0xec03188250f12)) (q (w 0x179c17084c113be 0x2d4201dc02f054a 0x18e0178dcb1316 0x20943c482f3103d) (w 0x31e40a881d0e8a 0x4444ef803b00c6 0xee2f380c101ae 0x234c48180ab185d))) (q (q (w 0x262c17486751186 0x1c1c4114063805e 0x18e01780630fea 0x18c0fd857d1449) (w 0x230c5c8406393be 0x81451281e5016e 0xa145648287027e 0x2bd403187bf04fe)) (q (w 0x1940dc84b5061a 0x25ac212859f0676 0xec22e845f022a 0x13045ce80090bce) (w 0xadc5ba808a8077 0x262c174867511a6 0x22e43c44063805e 0x7ec0c78063104a))))) (q (q (q (q (w 0x17842be8055050e 0x12d42cb8af50732 0x23c588809b15d6 0xec6e184c1173a) (w 0xbc2f380330186 0x28140e7821a80c7 0xbb2055c05503ea 0x1b0c33a80b90c06)) (q (w 0x2de15b866f11a6 0x3692071ce3f10cd 0x257c071848901ea 0xbb433a86770d76) (w 0x22c22c860307c2 0x177405b84f91672 0x60c151816b0b7a 0x2ac0c781a50c72))) (q (q (w 0xbc4c5800914de 0x1e5c02b81088157 0x2dc0c7819900aa 0x28a43cc40579316) (w 0x22c07180f50f2e 0x19dc315895f00ae 0x2ac0dc8a211b92 0x1da202bc0c71316)) (q (w 0x1db43bd873b0be6 0x15c14687790f02 0x179c25280630d12 0x30c01d8b9d011e) (w 0x8bc3aa40578066 0x275c4d181991c3a 0x22c6e486030cf6 0xd4063898b1672)))) (q (q (q (w 0x2c1c1438505144a 0x165c19d85e10bba 0x117422f81b907c2 0x15c032811100e2) (w 0x2e7400485e7094a 0xd601980c30076 0x165c19d87bf0bb9 0xd406b845d08be)) (q (w 0x30c00480330076 0x34a42be4033973a 0xee0178b74806b 0x15e012802108bd) (w 0x18e2ff86011139 0x241c22f80570675 0x12fc019405781ae 0x3d416a892c8067))) (q (q (w 0x1ce2047c363005e 0x14a45e440ab8726 0x30e6e18a6c816f 0x37c2063c363157d) (w 0x21d41b040e38a0e 0xa5430740e98f8a 0x225c302889281db 0x41e4ef82f08207)) (q (w 0x2292084c02f0e59 0x2d42095c6030c0e 0x277c5a84149805e 0x12f44264175805e) (w 0x5fe301886e82fb 0x3702033c3c900cd 0x52c3a141839252 0x4c471a41b18ea6)))))) (q (q (q (q (q (w 0x117c1f08b5a8367 0x22c20e2c02f08ba 0x58c28141d582b2 0x60c5144205866a) (w 0x87e301829c8307 0x2baa113c1a90241 0x201a11ac4250856 0x1cca148c88b0296)) (q (w 0xbc383429d805e 0xbce0178ab485af 0x337a181cb3504fd 0x8d60198aeb046a) (w 0x482194ccaf1095 0xcc61428c6701a2 0x123219ac02f088d 0xbc244433b805e))) (q (q (w 0xd86017844c86a7 0x11221b8c02f089d 0xbc2484375805e 0xe7601783a88733) (w 0xe921d0c02f0755 0xbc1d643a5805e 0xea601788b8874f 0x23f21d5c02f0c51)) (q (w 0xbc46b43ad805e 0xec601786f8875f 0x2b321dac02f0bf9 0xbc46343b7805e) (w 0xf7e01787348797 0x24c21fac02f0e49 0xbc5a443ff805e 0x106e0178b2a8807)))) (q (q (q (w 0xd321a7c02f069d 0xbc3e7434d805e 0x10ae01788da8843 0x237a219c02f1219) (w 0xbc56d4447805e 0x112e0178ad88893 0x24b2226c02f0cd5 0xbc6df444f805e)) (q (w 0x114e0178df488a3 0x171a0c8c02f0321 0xbc6fd4469805e 0x11c60178e0c88df) (w 0x1942240c02f18f1 0xbc0ef4483805e 0x12260178ad683bf 0x361a1cfc02f073d))) (q (q (w 0xbc4fd448b805e 0x12460178df8891b 0x38ea24fc02f1371 0xbc47744b9805e) (w 0x12f60178e568977 0x396a25fc02f1199 0xbc4d044cb805e 0x13d60178e8c89ab)) (q (w 0x25fa017c02f11e1 0x3ac1cc450f8042 0x2bb41c78b5e8a23 0x228a289c3d90afa) (w 0x298411a45178c06 0x147e0fa834e846b 0x532295c06500de 0xba40f181e50526))))) (q (q (q (q (w 0xfac350867f0ca6 0xc6c1b18977074e 0xfae35b8360829b 0xcd229cc60310bd) (w 0x152e69d88910d92 0xf6459b871d1d69 0x73c022455188f2 0x2032022c57d0736)) (q (w 0x18741ba45538c06 0x15ee30187808ae7 0xcd22cbc6031121 0xc0c2d1459b9302) (w 0x16fe30188868607 0xef42e3c02b1b11 0xc0c11f81231b22 0x17ee0cc88f48be7))) (q (q (w 0x1b4435c81b90ca6 0xc4c19e802b06c2 0x10f419f85008bfb 0xf840458976867f) (w 0xcfc2688d3b0b46 0x94c14f85530196 0x15e42a2855b0fae 0x118c14385db030e)) (q (w 0xd8c2f388250a72 0x17940bf8899109a 0x1b3404183a6867f 0x189c492875d01ce) (w 0xa341b086b90d6a 0x532041c3630196 0x6e4037898b0116 0x8dc3eb82110eba)))) (q (q (q (w 0x34ec041880d0606 0x3794294897909a2 0x158c0fd833f0bbe 0x11e429c847f08c6) (w 0x16fc52c85e502fe 0x1e0444c88851072 0x39e42685e7104a 0xd20a6c2370605)) (q (w 0xa3410c834f1b66 0x34ec0a685530196 0x176c4bc87d709a2 0x342c5da85050a3a) (w 0x1cba19fc5630afe 0x37945928c230ab6 0xcdc012802b0012 0x14e419f80e71556))) (q (q (w 0x296454185e508f2 0x179c2df86030f02 0x290c10a40e788fe 0x288c5f081870ab6) (w 0x2a0c28e8de5164a 0x309c10a433f8b7e 0x52c3308dc48a03 0x19428082110372)) (q (w 0x32c14685fd077a 0x14a42ed85f30aa6 0x2d745f081fb13ce 0x13442cb8b370a26) (w 0x1e0441280e7067e 0x2a0c52c86031132 0x17942f385390b7e 0x39e23f847908c6)))))))) (q (q (q (q (q (q (q (w 0x52c065828d14ad 0x9f40cc85970aa6 0x84c0c081b909fa 0x15e40fd855b0fae) (w 0x20945418a591446 0x11e444c885f0f02 0x16642ca860308fe 0x175c2de84e50bce)) (q (w 0x1d72073c0e70bb2 0x6e6301884d00de 0xcfe0738dc31505 0x139618d86d7074d) (w 0x1312280c6031099 0x1312073c0e7067e 0x2ea19fc0e708fa 0x27e21b85a3013e))) (q (q (w 0x226401d81df0335 0x236436684f1103a 0xe9205dc31b124a 0x1b6c34f86cd01d2) (w 0x11ac142813f09e2 0xcd406080c9018a 0x167c05d86b506e2 0x179c268809f07c2)) (q (w 0x17742828413094e 0x15ec2cb831b0b76 0x2ec35a409f88fa 0x10dc1f085e706e2) (w 0x154c15180cb04ba 0x1414558857b013e 0xc6c2ee83c10bc2 0x14e428081c30b2e)))) (q (q (q (w 0x287404d85bb067e 0x145c073847d060e 0x26c2f2817e8137 0x16ec700409b8a2e) (w 0xba204fc5dd0af2 0x32d205dc603099a 0x39e1718aed0012 0xe9c2788065186d)) (q (w 0x38b449288d9069e 0x2e422786c1031e 0x20940458363059a 0xc6c30188990f3e) (w 0x14142cb80e70a02 0x145c2f3809f1622 0x5fc2df809b094a 0x149c56440b98a72))) (q (q (w 0x70e301889881d3 0x16fc04d80e90171 0x53404185528173 0x8443eb84d11132) (w 0xc6c2bd846302fe 0x180c29c85970a02 0x262c07a844e8107 0x22644128e2d06c6)) (q (w 0x20c1a7879f0bce 0x175c2ed85010c06 0x105c2bc8b370a52 0x2f6c52c8397164a) (w 0x129428b80b908fe 0x20e0bf85bf0136 0x1940f182010eb9 0xd7c33683bb1282))))) (q (q (q (q (w 0x262c07a844f056e 0x12942f388251c5a 0x5fc04d85170066 0x116205cc6030106) (w 0x902074ca7517da 0xb0406b85e709a2 0x14745e88a39096a 0xcc23c8b9d013e)) (q (w 0x26c2df80830a2e 0x1e7c05c834f1486 0x20c28b80330c06 0x20e04d84c10136) (w 0x61c0e886030fad 0xf742df8df702de 0x2e6301875c813f 0x17742f185bd013d))) (q (q (w 0x20c530847f0a4e 0x20e04d85170b7e 0x36da04dc0cb0ae5 0x8c0b5409f8636) (w 0x5be53084c4829b 0x7d2120c4c30bc1 0x215a12ec1f31852 0x12d2085c3630216)) (q (w 0x1462055ccdb0156 0xba62b8856f0382 0x35c219fc0211885 0x104e5838bf704be) (w 0x331220bc25f0545 0x2c221bc51d090a 0x290c37d444f899e 0x35c22e8bed084a)))) (q (q (q (w 0x7ec703834e890b 0x370417684cd850e 0x33e42f044f185de 0xa419c4573853e) (w 0xa840ea847f18a6 0x133c37b41d59796 0x314c70381c70a1e 0xccc65341c782c2)) (q (w 0x3444cc433982ca 0x167e06c8ace8b33 0x178c2f085271731 0x17f664585308be7) (w 0x1a0a309c187006d 0x78230bc4150132 0x74456041e182e6 0x95c51a41d1964a))) (q (q (w 0x5ec28c42578016 0x5560f081548c3b 0x78633f865317d1 0xeda311c0711835) (w 0x7ec084462592be 0x18a616f8dc08c4f 0x2d62315c6fd14f1 0x1d409146379742)) (q (w 0x8ec08f46398da2 0x1926141827f02be 0x3432328c1610a05 0x155408a466182c6) (w 0x19ae1ec81d08cc7 0x19b620480bf015d 0x35407b86370505 0xbce1f482f28c6f)))))) (q (q (q (q (q (w 0x2d32337c3e90731 0x133c5db46718992 0xa404246798a3a 0x26a33dc8eb022a) (w 0xb142a9821d051a 0x8545e68283039a 0x19ec03e86c70222 0x118c075808b104a)) (q (w 0x15f4592857b08fa 0x2f8429485db071e 0x5fc1f48a5907b6 0x11e429c85bf1d6a) (w 0x22e095821f0106 0x50c062824b1391 0x302c2c68593069e 0x1c1461384ef0a86))) (q (q (w 0xc8446c86e90d66 0x25dc36086bf0626 0xfa4264808b0732 0x2f840bf850512f2) (w 0x20c1af8eb51132 0x11e429c84630ac6 0x4ac52c83db0af6 0x87c44288390b7e)) (q (w 0x177c09986d88117 0x19ac560872f042a 0x22c5768a430a3a 0x11fc23c80830b06) (w 0x16fc0958a5907b6 0x132444c408b843e 0xfa444885050a96 0xe5c0bf8b250af2)))) (q (q (q (w 0x11fc23180831476 0x29641ed84790a72 0x22c10f85bf0256 0x5fc1f4859a8137) (w 0x10340fc84a3027e 0x8540078071008e 0x141429481cf00be 0x15e4022857d0736)) (q (w 0x11f423180830b06 0x29641ed84790a72 0x11610f85bf0256 0x195c0c78d1d069d) (w 0x187c50480eb056e 0xf8436e86d50946 0x14142ba854b09da 0x17a441282cd0992))) (q (q (w 0x20c44c8b6502fe 0x34ec0228545043e 0x224409584790a72 0x22c28084630136) (w 0x352c1a740478f3e 0x195c143880d00bf 0x187c50480bb140e 0xb3436e86d50cfe)) (q (w 0x852062c79f104a 0x4fc0fc802d0312 0x6bc49a80c509e6 0x3f4087810d01f2) (w 0x2d940bf84c901d6 0x20c23c85391132 0x1404231812b043e 0x1632016c1fb0116))))) (q (q (q (q (w 0x19fc4e680bb174a 0xf8419a86b90d62 0x24440fd802d0946 0x13240bf85e9008e) (w 0x15142ad889916ca 0x224469d8337008a 0x14e423f84630106 0x26c045850108f2)) (q (w 0x87c2df812b14b2 0x87c04185830cf2 0xb6045812b08f2 0x6ec01e86ed0ab1) (w 0x282418e853d0a86 0x1b6c36a869f0d6e 0x152c27684e507da 0x226426485790a0a))) (q (q (w 0xdec23185630106 0xd7c28088390faa 0xe3c5928d3b1122 0x16fc52c83db005a) (w 0x4ac23c8539043e 0x2e8c651402d8116 0x2f841b780790bb6 0xf6c6138a75077a)) (q (w 0xb6301802c808b 0xb42df8bb91439 0x4ac10f80830b06 0x149c53080e6808f) (w 0xf6450e8bbb008e 0x87c04185830b7e 0x70a023c02d0256 0x29840bf83e90ce2)))) (q (q (q (w 0x14e456485050a4e 0x165c25280470a02 0x160c2df84c51776 0x4ac10f802d0106) (w 0x160c2df8bb88117 0x87c016812b0106 0x440068d568137 0xc6c22d85968177)) (q (w 0x14e4095821f0626 0x128a062c0470a02 0x17a40868081190a 0xfa410e817f050a) (w 0x1694213858d0b1e 0x154c09f809b0bba 0x13b430d84f30a0a 0x2a0c29c802d0992))) (q (q (w 0x273450481c30b7e 0xe8434d864d0d32 0x20c2c184cf018a 0x87c0dc85010256) (w 0x26e04583c1008e 0x16432380111d35 0x8a409f8553050a 0x19342c784f3043a)) (q (w 0xf6c34c869b139a 0x2ee40e184c9018a 0x177421385c10b4a 0x2042df8a83005a) (w 0x26c1a785e9199e 0x160c2678b6f0b2e 0x11c04583dd0106 0x306a087c21f0256))))))) (q (q (q (q (q (q (w 0x19405d821118ae 0x17a4667810f0742 0xd3c06283c10a02 0x133c5b785970136) (w 0x11c1ee80830b06 0x4ac01685dd0b82 0x16fc10f808b1506 0xfa43918a8a821f)) (q (w 0x17742d2810f02fe 0xf042808539005a 0x2dbc2cb84c9018a 0x22c1ee8583099e) (w 0x87c04181c3008e 0x9dc697410f8256 0x4fc63d855302be 0x1942f481f70102))) (q (q (w 0x1a7c54583a102fe 0x13b436e86db0cce 0xd3c08785050aee 0xf0428082870136) (w 0x2dbc2cb84c9018a 0x22c1ee8583099e 0x87c04181c3008e 0x352c2a9409b8256)) (q (w 0x128c11481a501f2 0xd7c040834f142e 0x163c2f481b90a56 0x27340bf83a1074a) (w 0x1b6c36a83e90d3e 0x10c42e084ed0e06 0x141429485770b4a 0x26c2f185f30bc2)))) (q (q (q (w 0x3145b785970992 0x11c2808539005a 0x2a0c1ee83db0782 0x133c04580b90b7e) (w 0x4ac10f80830b06 0x6a408f40478386 0x7dc2958a490bd6 0x160c03281b9069e)) (q (w 0xf6428080b90106 0x17742bb83fb07ee 0x11c2df8a83084e 0x20610f802d0256) (w 0x92c18f8c73070d 0xfc26d81bb012e 0x13b445584ef157a 0x358c29e858d0b26))) (q (q (w 0x28244e6864d0732 0x132434c869b0d7a 0x2041ce408b86c6 0x14041e083630116) (w 0xfdc0bf83e10b2e 0x2c5c21385dd0a0a 0xf640418583177a 0x11c2df821f1506)) (q (w 0x2060e1802d0256 0x104c22e80d7089d 0x11c04185830102 0x16fc541812b005a) (w 0x316c1a74081843e 0x154c1518219025e 0x165c5308485019e 0x239c5dc85290a0a))))) (q (q (q (q (w 0x2eec11a80e90626 0x20c2c18bbd0b7e 0x109422e80c1043e 0x131421885e1050e) (w 0xb409580470102 0x4dc03e872e8117 0x1f410a40978546 0x26e2f085c5026e)) (q (w 0xeec04d8485012d 0x22c055831117a2 0x14a45dd823514c2 0x16fc04084c51772) (w 0x20c2c18047177a 0xb610f812b005a 0x6bc00480751a89 0x7cc1a740478356))) (q (q (w 0x7ec4b18a208103 0x22e114881e8107 0x1d6a04bc313074d 0x33f42ee409b8402) (w 0x31654185788173 0x2872074c0b31721 0x237439840e781ce 0x4ae01680e8821f)) (q (w 0x37820a1c3e906e1 0xb4059417f80e6 0x6e601681488313 0xb417641c3858e) (w 0xac00480928433 0x34c5d7421f9746 0x2cc37a431d8016 0xd4427d43378ae2)))) (q (q (q (w 0x268c48243519606 0xeda1cbc3df01d2 0xfb635e839b805a 0x113e2c989cd0735) (w 0xeb223fc02d0795 0x1adc1b843ad805a 0x140631285f489cb 0x11fa295c02d0865)) (q (w 0x80c07445398d6e 0x42e085839c8a97 0x4222a9c68f076d 0x24941ef4559805a) (w 0x165e53883de8af7 0x353a2cdc1fb05ad 0x105c2f145bf84b6 0x1ba41ef44178bba))) (q (q (w 0x151c30085008b8b 0x7d40a681f28a03 0x186e0168482829b 0x152a323c3a90f1d) (w 0x58c368454b8c12 0x83c32c82f08caf 0x19d401687fb0e96 0x13fa32cc02d0166)) (q (w 0x5640fb857f0766 0x13fe3db8de70a42 0x378a338c17916c5 0x14540f482c501f6) (w 0x19e609b85bf04a6 0x2b040d183b303e9 0x147427d8de709fe 0x2edc33c84ff90ba)))))) (q (q (q (q (q (w 0x13ec01585df160e 0x19e642e851d09fa 0x97c5de84ff16dd 0xeea27fc85d0bb2) (w 0x27cc28a8be11812 0x2edc36c842d026e 0x24433c84ff17ee 0x217428e84fd10a6)) (q (w 0x1fea216c65910b2 0x2aec3c744ff8b36 0x256c2e8871b0cfe 0x176642f85ff0b92) (w 0x15fc27d83b306a1 0x21640fa85d90a0a 0x17663fd859b0cb2 0x17244ad80b311c1))) (q (q (w 0x19ee28a85050cf3 0x357c2ec81a309fe 0x2164048842d0bfe 0x19ea216c85f0cb2) (w 0x196442c80910346 0x145227fc85f0bfe 0x13fc0a6825d0262 0x1fec2cd865910b2)) (q (w 0x9a428d44ff885a 0x261c2c786e304d3 0x42446c87050516 0x13241ef829d01d2) (w 0x21543da885110ae 0x342c0a6459b83f6 0x246a2ecc65910b2 0x7dc094861106ce)))) (q (q (q (w 0x4fc0a3854f0456 0x13bc29f858f003e 0x1ba438284ed048e 0xa7428287b711b2) (w 0x342c264847107be 0x63c0d188570a2a 0x2144016859b0bb2 0x216c3fd88290f6a)) (q (w 0x217c32c88590122 0x13fc42e842d10aa 0xc5c1ec883a8457 0x15342be86150d1a) (w 0x14fc0a385450a9e 0x236437484ed09de 0x145426483df0a0a 0x17640c781a310ae))) (q (q (w 0x20a43da88510122 0x215432c88590ff6 0x217401685ad0b5e 0x14fa238c85f0b4e) (w 0xa2c2f7853d1af6 0xf7c07481090dd2 0x11c40fd88570992 0x215411585af005a)) (q (w 0x1fec428885f085a 0x76442d80910556 0x1b645fb422b899e 0xd8c42b442d9bca) (w 0xe7441d85e9109e 0xf2c34f874b00de 0x8ac3f080911076 0x196442c83d90782))))) (q (q (q (q (w 0x13fe6af867888e3 0x13fc70b897d10b9 0x216c32c87fb0a0a 0x8ac1ef88d90fc2) (w 0x15fc0fd86468457 0x216442b885f0456 0x8ae01684710cb2 0xed2238c3630b2d)) (q (w 0x179c11544ff805a 0xd8c1cc40918122 0x1ff43fc880507d2 0x165e31285f88457) (w 0x7940f38e4f18ed 0x166e2bd86cc83cf 0x16b633a8711158d 0xf0e1e283c30d19))) (q (q (w 0x176607a82cd0911 0x1896016820f0211 0xf2a323c2cd0ab1 0x196618d83eb87d6) (w 0xa7233cc20f0075 0xb3c2cb467b805a 0x1a0e2d384488b2f 0xbb4103820b01d9)) (q (w 0xf8c19a40ed85de 0x2bc423c823487c7 0xa1c15c827e8d13 0xb1c1da867f05da) (w 0x9cc73d42ed805a 0xbb40af81a3058a 0xb140f781148d1f 0x55c43d868f1ada)))) (q (q (q (w 0xbb60af806905da 0x7346ff468f8506 0x1a6612d81f30f46 0x39c234dc1fb01d1) (w 0x1a3c11982ed00ee 0x25b411d868b10f6 0x1a2a176c2ed050a 0xbb406680d3132e)) (q (w 0x1a866ff81870d1f 0xbb2351c21b19fd 0x12416246a5819a 0x84352812f0352) (w 0x12612d82ed04ea 0x7e2097c1330d45 0x1a84024812f178a 0xb12024c2ed04ee))) (q (q (w 0x21ec73886990226 0x4dc176827504ee 0xb12024c0490346 0x143c0fc827900d2) (w 0x366c345807105da 0x44e176850f0092 0x55c34781cd0435 0x12408982b904fa)) (q (w 0xbb40d48bc48093 0x118c50c40498092 0x132414e86590c9a 0x12ac3cb41138636) (w 0x17142a1412f9132 0x143e147882285db 0xbb22e2cae90769 0x1a660cc868f805a))))))))) (q (q (q (q (q (q (q (q (w 0xd32350ca090735 0xb40c846a3831e 0xbec29e88328323 0xb424046a585ee) (w 0x17d420e85b68903 0x2cc39082cf0b2e 0xc1c1ad8d988d4f 0x8cc11e87cb0a62)) (q (w 0x1abe108873e86b7 0x1afe1198e9903e6 0x17844ab8cf11b29 0x1cfc1ad81c708f2) (w 0x267435f8233047a 0x71e13c81a904ea 0x21144218e911075 0x19621adc83d1092))) (q (q (w 0x108c2f046c1805a 0x1862363cd71081a 0x34c73046198406 0x50e18d81428d93) (w 0x1afa369c3d90779 0x156c0eb46d58352 0x21ac082886683af 0x1fa425b87e28ab7)) (q (w 0x1b5e3f787e10fd6 0x1b6e3a986590e95 0x196632c898906e9 0x217c3c782010751) (w 0xd6c36d86590dbb 0x1b5c14e86b30e0a 0xb41888cfb008a 0x30410e847d08c6)))) (q (q (q (w 0x149c11d86c701f6 0x2404282790daa 0x26743e586c901ae 0x8f413a8233085a) (w 0x19664c48590808b 0x66c1b883e91b5d 0x2232363c31b0ab6 0x215a32cc6c70cb2)) (q (w 0x19644be885b020a 0x1acc382869f06b6 0xf042f4829d0796 0x36542628a1d179e) (w 0x1142f085a512ae 0x8743e5842d005a 0x158c0608233047a 0x9e413a899d0daa))) (q (q (w 0xef2022c6c901ae 0x2402e80730986 0x263a216c0d70d92 0x2142f1465980e6) (w 0x14142b88b18810b 0xf0451281090bc6 0x2cc37a8085077a 0x1cc0048275005a)) (q (w 0x1b5c2168045010b 0x9e4364865901ae 0x10b610e823d0182 0x15c444f83a90f31) (w 0x11404286c88d8f 0xd3c216846301ae 0x21613c86c90cb2 0xb405986f50d8d))))) (q (q (q (q (w 0x2f3c2628a250782 0x9d42f08d9512ae 0x2240168505008a 0x13f4270865900e6) (w 0x9e4042823d099e 0x28b46f840858d92 0x210c3a98c0b0113 0x1d52216c88d10ca)) (q (w 0x23646f884ed0992 0x12f418d86b51346 0x20f425b88448d6b 0x22427a44b78d6a) (w 0x12dc424886b0eb2 0xfa42ad4089885a 0x12f441e44b78b22 0x17843808c068ab7))) (q (q (w 0x10b46f884630dea 0x223442187531312 0x62c0e3442d9116 0x1b2413c81a903e2) (w 0x12dc4e683b6838f 0x8f410e802d0b4a 0x178423180888d6b 0x1f2c282842d0d6a)) (q (w 0x9d402280850466 0x22610e823d0182 0x2244498113108d 0x1f2c282842d005a) (w 0x9d402280850466 0x22610e823d0182 0x35cc6f886970d99 0x2124435889b0eb2)))) (q (q (q (w 0x14142168089112a 0x9d402280850f96 0x87411e82330182 0x21426780090dee) (w 0x8f413c86c901ae 0x1bc0e387e08113 0x1bd44ba839d00ca 0x1d2c1b18df10792)) (q (w 0x215c42c883b109e 0x2143e585050112 0x11413a8233047a 0x1cf2022c5e901ae) (w 0x3740e8408585be 0xf241d040898272 0x44e1a4861c81bb 0x71e14f85bd1bc9))) (q (q (w 0x8dc2de8303094d 0x29141414303853e 0x10b652c85e2873b 0x382a02ec45500b9) (w 0xef2220c44102ae 0x2f7230ec3bf0716 0xa0a34bcb0b11e6 0x34423046b5808a)) (q (w 0x9f2363c32f080e 0x14a42bf46b58d6a 0x56c15086b48d93 0x1b362718e4882b7) (w 0x3a0a221c4730885 0xc246fb46d581f6 0x1b5e0058e788613 0x2efa021c00b0085)))))) (q (q (q (q (q (w 0x69431146db8c06 0x193e005864e8c47 0x18a2047c4ab011d 0x17fc53246298c12) (w 0x107e303841e8dc3 0x2bb2303c71d149d 0x370c5dc46e596ba 0x16605380588dcf)) (q (w 0x6820c1c6010305 0x2b422e41a18232 0x19c626c86708ddb 0x12e2379c07d1a85) (w 0x181401744b98c02 0x13c630484f0805f 0xf92300c2f90c2d 0x370c5e943e585f2))) (q (q (w 0xa061408aca8c13 0x17230bc02d05dd 0x181424f405d8052 0x1bb605286ec893f) (w 0x165a341c5ff0d05 0x40c6c145978c06 0x95e06882568207 0x1212140c32f0501)) (q (w 0x7f4338448597ae 0xb4e1698c4a8c07 0x1be609c8d9714a1 0x42c1d08e55109d) (w 0x21a472c88648217 0x1d5a37dc84f0e9a 0x15ec72c46fd80de 0x273425b89888dff)))) (q (q (q (w 0xfe422e44b78aa6 0xa6c411455381ae 0x6040d947018ed2 0x2e5427e416782ce) (w 0x62c61541b38a42 0x33dc4374703984a 0xe5e10783968e0f 0x2272287c50f0fe9)) (q (w 0x1b6a387c807051e 0xb7c4124715851e 0x227a38cc98b0f12 0x1aba38dc7810b5a) (w 0x18e40fc46af8426 0x1c761ec8bd88c73 0x1c7e30384770989 0x211a391c5e91845))) (q (q (w 0x84c36447259c42 0x1ca651081088d93 0xacc01f81b50341 0x35c13f41a1856a) (w 0x2d2c52342b5850e 0x7d2193c32713e6 0x58c0fc472d8576 0x1cd629c8c0a8e67)) (q (w 0x243a0b7c55102dd 0x8fc20386c709a2 0x19fc459440797be 0xb40834739876a) (w 0xb41da873f8cfe 0x225a3abc1fb0e83 0x225a334c8050cd2 0x14243e888371a42))))) (q (q (q (q (w 0x15bc26c85070a16 0xb45b944d98ae2 0xbce01682f28f0b 0x2be23c4c02d07bd) (w 0x191a3c7c31b0992 0x11b42d647a18402 0x1e8e14687708b5b 0x1dc23d5c78f0d0d)) (q (w 0xb4427886d119e 0x1ee6374853c8f6b 0x222a38bc3c90e2d 0x226c43488931d22) (w 0x13404347bd90b2 0x1364738939077a 0xca043c32309d9 0xc6c21543238bca))) (q (q (w 0x1f1c42e813f1142 0xb414382b504f6 0xa6c3af427b819a 0x1efe2c18bbc856b) (w 0x14f23e4c1a31835 0x13ba1bec37d070a 0x2b020b9c17b02e6 0x206a1c2ccd7072a)) (q (w 0x20123e7c81d0992 0x1f46f747d9997a 0x1f7e016857a8fb7 0x28922e2c13f0b89) (w 0x12c45f147e187b2 0x34c01844b18966 0x224416f87948fc7 0xee4014839c8f2b)))) (q (q (q (w 0xce62f383388fcb 0xc1419583590f5d 0x39a1acc5310657 0x176c1ac83d90a4e) (w 0x39e19c818d0bd2 0x14bc29988f315cd 0xce42f4800901ce 0x1a5c35a40e7831a)) (q (w 0x14b20c6c00902b6 0x87a0c6c18d0656 0x36440af802b0c3a 0x24651421f8d6a) (w 0x21f46b388508657 0xd6626e84d710c2 0x342429981850655 0x2419c818d043e))) (q (q (w 0x39c6c885e901ce 0x63636e874a81cf 0x19bc43783a90f21 0xb451280e8843f) (w 0x3ada296c2870657 0x57c36881f70346 0x14b6296834f00f6 0x26b225bc4b7076d)) (q (w 0x17a4004807b0b8e 0x6341a7452f8a5a 0x841ce418d8a5e 0x177c45245338fca) (w 0xf042b7802f0bde 0x87c3ca835f0a66 0x16943f180eb091a 0x14b4073818d096e))))))) (q (q (q (q (q (q (w 0xf2c3618a21069e 0x27343de80b30dea 0xce4016852f076e 0x228a017c5e70bd2) (w 0x1ef4017879b0c52 0x27341da867f069e 0xb419c852f076e 0x2cba017c5e90bce)) (q (w 0xbe296802f043a 0xe3c1bc418d87b2 0x240c68ae30af2 0xbe01780e70bd2) (w 0x39e1438a2101d1 0x2b8a0c6c0d30509 0x227a19cc393071a 0x14745ff438d869a))) (q (q (w 0x2ff42f284ce8727 0x2e3c1408a528a5b 0x2ff40b280091c56 0xe4c6718e408503) (w 0x14be5ff800b0012 0xce626283390f5d 0x1ec649821700c1 0xce41e88379077e)) (q (w 0xccc29784a7001a 0x245ff84e10a4a 0xe4c2968281005e 0x14b4140802f063a) (w 0x345a006c1650726 0x11e42cf40618016 0x2408087e2842f 0x39c1ce41018016)))) (q (q (q (w 0x34c0168eb51486 0x40400685510986 0x191a073c217005e 0x1e4c43d8281841e) (w 0x154407388190ea2 0x85c0178101001a 0x7ec6ef8a20801b 0x39c38c810881cf)) (q (w 0x85c0178079005a 0x39c2588a1c81cf 0xbc080800d1b86 0x844ee400d842e) (w 0x406004843e81cf 0x386004807501c1 0xed210bc1331499 0x12e43cb431d83c2))) (q (q (w 0x1cf219cc79d0b4e 0x13141e08605072e 0xeac2318339094a 0x1d7a19cc79d056a) (w 0x2bc21bcc2b50dc2 0x83c3aa43938782 0x35bc2ae8ca8872f 0x19540138b54873b)) (q (w 0xca1dfcc6b18da 0x22bc24b443f8c96 0x125e019843f13e6 0x129e2948be70bc5) (w 0x2eba035c06b15d5 0x1bdc00580291956 0x2ec2258c4cf194e 0x1bdc01280290cc6))))) (q (q (q (q (w 0x1d7a012c1610ca2 0xf0437744b98956 0x4746b187c48a4b 0x1c3435341198232) (w 0xd345ea85870a5b 0x1ba42a382d10a7e 0x14041da861f08a2 0x2f54296452f859e)) (q (w 0x161c385856c8a5b 0xb4429f834d0a5e 0x187c22886e91346 0xb3c280841d076a) (w 0xb462a385970706 0xe0c1688349168d 0x1ab4234856d0516 0xed433f84511346))) (q (q (w 0x165c1678501083a 0x287c00d42d18a8e 0x16141d283351096 0x160c35b869f0a76) (w 0xe8400c83608693 0x2641b583f10c22 0xd242c98abf090e 0xd141a58509111e)) (q (w 0x220441b87d10d1a 0x1ba41e586b70d3e 0x18c1db89cd08a2 0xb3c280841d0ac6) (w 0x208c0ce85470b2e 0x146200cc6ab0d2a 0x641808b850992 0x165c22886e90ad2)))) (q (q (q (w 0x18c2a3852d17aa 0x82409488230ac6 0x66440820d0fa2 0x10841e189631095) (w 0x8a450384cf0032 0x14b41a7818f0b06 0x7ec101852f17aa 0x220441b87d105a2)) (q (w 0x158c03183b50c3e 0x165c1678501083a 0x6641188970a8e 0x19fc00c82890db5) (w 0x208c2b18063076a 0x10ac18d801a8033 0x1f1c05688a113fe 0x3340a4828704f6))) (q (q (w 0x57c038888f0d26 0x7cc0fa813f02c2 0x208c1578897005a 0x63c0fd89631096) (w 0x277c135406393e2 0x202c0fd81f3027e 0x1e7204cc3b50cce 0x18c04c427b8c8e)) (q (w 0x27c40c7802d04f6 0x1a4a031c8230562 0x14dc28d409980ea 0x22342fa813f0492) (w 0x381c2db8dd11042 0x1fbc371870d1b9e 0x1d6410382010c2a 0xa6c149828d1012)))))) (q (q (q (q (q (w 0xb7c55d8287052e 0x21f43e6879b095a 0xed430f867f03f6 0xedc4af83df11b2) (w 0xa5e3be85171146 0x169445082410af9 0x17dc143829b0a8a 0xa5c0a4895f0bf2)) (q (w 0x1df40fd8517076e 0x226c451879b05be 0xa12120c759041e 0x1ad41224297978a) (w 0x17840b486ed04b2 0x1352122cbf715e6 0x7a428a42af805a 0xb412082ee8563))) (q (q (w 0xb444a83b50cfe 0xb461ec83ba8483 0x1222177c1311a55 0x14741a84301805a) (w 0x94c4ae434583a2 0xdae28e86308693 0x13ea1c1c1610acd 0xe86560851d0766)) (q (w 0x33821d9c7df1515 0x196c1a843b788f2 0x34f21e1c51d1582 0x39bc22f85e90b8e) (w 0x1e6c16f824087e3 0xb425f42419146 0x381c11b86ae88a3 0x4043b144879b3e)))) (q (q (q (w 0x76c2f38407069e 0x1a041a0899513be 0x16c40bb81b50252 0x10842b68541049e) (w 0x141c2a38447093e 0x118c3b9876b0ec2 0x236405986f506f6 0x1de42ff83df0dd2)) (q (w 0xdbc1af84790efe 0x4a63ba8a510eda 0xe3c09486070ef5 0x251c528847708f2) (w 0x1ddc23987750eda 0x3a541a741298f02 0x1942f3876900fa 0x1dd43b689470776))) (q (q (w 0x17fc1da865308e6 0x4a423c877f0f02 0x23643658af88253 0x1db44a3860507be) (w 0x11e43bf84730eea 0x9340db862c836b 0x1ba42e785f50a7e 0xf7c20a87110e42)) (q (w 0xeac34184330166 0x1e042a285a70bfe 0xdec3b587610c0e 0x6de3bb84c90efe) (w 0x13640fd81db0101 0x63c0dd813f0682 0xbb42778af90a7a 0x1bd446c86e9010e))))) (q (q (q (q (w 0xf7c2d585a906be 0x141c22381b50166 0x13240db877b0c0a 0x1dcc3bb81290482) (w 0x1dfc23b84630872 0x251c528837b08f2 0x1de423987750eda 0xd3c016831c810f)) (q (w 0x30240f680d103f6 0x287c63587631c6e 0x11e42c184cf067e 0xdb4719806506de) (w 0x11cc4a380871272 0x4a63ba8a510eda 0x7ec2f3803b0ed1 0x4a41208e370f02))) (q (q (w 0x251c043893906da 0x1dd4528876d08e6 0x131c55f87808253 0x1ba4094877b0a1a) (w 0xcbc3bc847907be 0x251c043893906be 0xb43ba876d08e6 0x4a616f844a810f)) (q (w 0x277a0dac06f0e75 0x2b440da834f1232 0x173c28284fb0626 0x17fc1b180b30e22) (w 0x1e043b885a70756 0x179c2f48241099e 0x1de423c877f08c6 0x151406241b5810e)))) (q (q (q (w 0x14042fa85050ef6 0x902062c7750b9e 0x3142d381b78bca 0x11e43bf847308c6) (w 0x1de405987210e22 0x1e040da8769059e 0x23c3af40c5805a 0x23e3bc80870332)) (q (w 0x1b142be867f15c9 0xffc07a833b0a8a 0x1d7c18ec2cf0956 0x1dc41b181b50ed2) (w 0x17fc3bc8087018a 0x2a0c23c877f0f02 0x112a19dc77508e6 0xffc3af433f85aa))) (q (q (w 0x17fc19d877b0a8e 0x3143b883630f02 0x11e43bf81b50ed2 0x1402062c0870ef2) (w 0x16c46c641b58b4e 0x111c1e286f5049e 0x151c21080b3097e 0x118c3b9876b0ec2)) (q (w 0x1de43ba8a5106f6 0x1dfc2838605010e 0x1e04062877708f2 0x10542fb424f8ef6) (w 0x163c112862d059e 0x1c8438285cf05a6 0x2cc14e84330e22 0x13243c085ff0b4e)))))))) (q (q (q (q (q (q (w 0xdec3b587610482 0x15fa112c77f0eee 0xd3c37c88bf05de 0x1dc45e0808f03f6) (w 0x17fc1da867f0bca 0x1da4112877f0f02 0x31412784731506 0x11e43ba8a510ef2)) (q (w 0xd8c3dc408f88c6 0x1dc41ef85450992 0x179c2f486070482 0x1e042ff87790eee) (w 0x31404384770efe 0x1dd4239824f1506 0x902043c479011e 0x1dfc2d3808f8bce))) (q (q (w 0x896100873a818b 0x17fc25280e50bed 0x179c1f840e58f02 0x2aec14389df01ae) (w 0x1c840728a1d0ebe 0x21c1da80b30cfe 0x1e043bf85ff018a 0x3964ef86da818b)) (q (w 0x17fc1da867f0ed2 0x93e062877f0f02 0x131466d83f900d5 0xc9c3b142d3943a) (w 0xc1c19342ef9826 0x2bd42a984b4864f 0x1d8c193860714c2 0x21c2cf877517be)))) (q (q (q (w 0x902127c3d9049e 0xb3c3bf824f0896 0x129406287690f02 0x7ec6dd8580849f) (w 0x151412081090066 0x8d41ee85970896 0x21c3ba84a5049e 0x1e04167877f0bfe)) (q (w 0x17d2019c0c50ed2 0x1c8414a84c90aae 0x81c10584330952 0x2cc22581090292) (w 0x1cec1f087710b4e 0xb4c03583f70482 0xcc50e84c519b6 0x17fc0628769059e))) (q (q (w 0x21c3ba87610efe 0xce3bb87810ac6 0x1dc425c8b730ef1 0x1ac01683f707c2) (w 0x21c3ba8af119b6 0x1ae3b680330f02 0x1ac11a83231779 0x1ae01980870eea)) (q (w 0x1dd418382ef1779 0x1cc1608762818b 0x3141888bd10776 0x1ac1ec808711ce) (w 0x2a20a4c0330eea 0x9d453540a989a2 0x10c455c85e10152 0x129c50e8149084a))))) (q (q (q (q (w 0xcc043806b07b2 0x287421887388153 0x1d9a0a4c087005a 0x290c3b28483090a) (w 0x2f440fd83bb00ca 0x2a40a483110156 0xb4062816f0ebe 0x1ac50e83d911ce)) (q (w 0x21c3ba87770066 0xcbc02640338f02 0x229c24b404d87b2 0x1ac5cd8b7c80d7) (w 0x1ae2628459084a 0x1a0a054c1fb0f05 0x1dfc054857d0a8a 0x1dc421f82411776))) (q (q (w 0x1ac1968a610ebe 0x1e043ba84c5094a 0x4a2035c0870066 0x1dfc3c080a98956) (w 0x2a2a055c75f0482 0xb7c70940c58af6 0x1e043af84ab15ba 0x2c1c14385a5005a)) (q (w 0x21c01980ab17ee 0x2eb4311839c8157 0x32a457e825f04ee 0x117428e8bf7160e) (w 0x19fc06b80e48253 0x4a42f48769076a 0xf6c02c8ae10ec6 0xf74530845d009a)))) (q (q (q (w 0x2ac3b883f7099e 0x21c019806b1506 0x1dfc2ff87810eea 0x133c02c87630252) (w 0x29841ed804d0f02 0xfdc570845d07ba 0x1ac54180ab0ee2 0x16601980870eea)) (q (w 0x1de42f280c50ee1 0x116418985ff0eda 0x16457b83f90efe 0x13403583c11506) (w 0x21c3ba87810066 0x136143812a8067 0x1dec39d820f0c92 0x1d9c06b896d0066))) (q (q (w 0x1314373810680b3 0x11a42b683c10a0a 0x83c39d406b8a8e 0x19fc37a806b0157) (w 0x1e043bc83b50166 0xcc3bd80870bce 0x16602c8267005a 0xb408482df0f01)) (q (w 0x1d7c019877b0406 0x1d7a02cc0590eca 0xcc3bd873b0502 0x5d202cc0590ed2) (w 0x2dc436d406b805a 0x13240634087859e 0x3961f68cdc818f 0x8a463d81db0565)))))) (q (q (q (w 0x526114834c8253 0xfa43b8846d10d9 0x4520bac36106e2 0x302c04841db9466) (w 0x3a2a11ac46308f2 0x3fc4d6424f8cae 0x1f431381f48583 0x3072177c02d058e)) (q (w 0x5cc6bc854306be 0x225c21584c90626 0x1ba46cd86930072 0xf7c143824d11b2) (w 0x57c44780e90212 0x7e44c281fb027e 0x764155888103ea 0xb417785e70482))) (w 0x1d3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14499438098204019736582),(6,136903090692231),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(12,9150422798818159239223),(13,14362820694),(18,73148535500378296238399663),(22,129),(23,963884132261617799),(24,113809789468807),(25,16174997528),(26,8892267494516890919078),(27,8929061902373466005673),(29,8389091376),(33,8486488680436113793171),(34,1121499123834839191),(35,8486466158038588162219),(36,1080966727188471920),(38,1515568),(43,69521204589668203077492890),(44,1761304),(45,74962256293718157952106630),(46,126458401448087),(47,828762946549137454),(48,8929061901823173116039),(49,1116994970222682139),(51,37783101309053563033591825),(52,1080966725309087856),(53,16644489276),(64,96768433111086),(65,131955288260657),(66,8389107728),(67,940931153109909575861313175611),(68,1121529914053157037),(69,8855274888140710928435),(70,927808049665204302),(71,1532018),(72,14362787926),(73,8043712773423704948874),(75,1504311682250915854),(76,74961038556363733322481784),(77,136347495309359),(79,69519876230419213707763783),(84,563016481593057309),(85,7583703064),(88,75264524642109967363121334),(89,3383424),(91,1121528812863414441),(92,75264635318065312367788238),(93,8412526041763293757582),(97,9187577558973267247304),(98,4722848418062922276934),(99,896306371617738378730550288463),(110,12322933991431280402446),(112,8486434621845811880075),(113,13577348635934461648913),(114,481935743771074586),(115,114363102060679),(116,614080828296620211927614865528),(118,960738189273935737059862134801),(128,932347389729431687),(129,113648177709826064551591992),(130,13651113095330943262770),(131,1441288232415264816),(133,100953792421997814362005518),(135,114363102052491),(137,297137347494756763937762803746),(140,199017712181283),(143,91819019944070),(144,94018043199622),(145,98416089710726),(146,124804368777350),(147,9150670554527931392200),(148,6369444173129812637842476311650351),(149,458800),(150,95117554827398),(151,7114301531),(158,194621209362531),(160,9187523502576551821372),(161,103367400792108542871592982),(164,563013179299782698),(166,8486322025807343861928),(168,10846928735012546469894),(169,10847144907794660253719),(170,411078048925822023393198867443441444667426),(173,1121499123834757255),(179,8892371075109162901638),(180,1035923583082487942),(181,1035927981128999046),(182,1035927981531652230),(183,616566985831280373339457708232),(186,103372308143959300899389462),(190,13825065021),(191,120410483581067),(193,4612194984015327363119),(196,413),(198,100617260679303),(200,481918149437308975),(203,11142189231282564972561),(205,12322888959833724805134),(207,10994520702001000833034),(208,52174349017582079009859655311515041832),(213,102266259734699),(214,95669055742090),(215,102266125508746),(216,1035927973007777808),(217,1085497268072366249),(218,4612231017211802509372),(219,1794162),(220,491576),(225,1548344),(226,534855082268526168386226962446),(227,9187573055923462529205),(228,103915594293390),(232,1121528813870252205),(233,1121528813870096557),(234,75264155630656302175609001),(235,72845344643625127272333452),(237,8486470663288825004182),(239,3288653839),(240,130872972157224901929197582),(243,11142914386688873906190),(258,1040455773166362759),(267,16107610289),(268,21475328056),(271,104580126695043351846453274),(274,3288719384),(275,842269349062525062),(277,856720401243530424248489656346),(278,4612231017210392805405),(279,111225898279992691517685777),(280,1441218404903411729),(282,103372345032980684209872918),(288,1982578),(289,56826413423925238221193362),(290,41377130308681979111114787106384576646),(292,52174511276858908223245567086349860904),(295,614088082589425677049554755704),(296,126034796609696959604080660),(299,8486470661088258408595),(302,8597218666330316988586),(308,59822521210098784730594229708680224808),(317,136347495391280),(320,62126366629905),(328,8855473083357954695207),(331,824256599820648586),(334,3440768),(338,16644513974),(339,1441222253261217809),(343,3758481425),(344,8892375574860365389991),(346,8120639516),(352,7637843862056713961610),(360,132505044336782),(361,73451135908185523753779415),(363,8120623152),(365,921139219441970303187357696050),(368,1548474),(369,569519219266552935536223912070),(372,4103511361042210280158765329497078970909524002),(374,576519582752784426),(375,113812138483882),(377,517964540790104090),(384,32989308600346),(385,9187573047676252905653),(388,136905372541104),(398,596749967801102736074274725917),(402,2069053393575331976329668780900358),(404,1117025762320228430),(405,16106586159),(408,64986515114354248252702858),(410,1540279456911474758),(411,576522881690370096),(412,1116961434783064092),(415,4612231017210392829981),(418,75264524642109967228846253),(419,9150521906047507890285),(420,8523229028602338467990),(422,68723436568618),(423,1425454),(424,8560329705974331482318),(425,1558296054712647754),(426,16711983286),(427,136905439715529),(428,1666464917665529957),(429,916148777569752264777151397938),(430,1085489020191244460),(432,1540279456911376406),(434,127007620407462),(437,1121528813869990059),(440,1540278906820018198),(442,1540279456911474710),(444,13872514559911175839772),(446,1630361895557537869),(448,13429788193594314154028),(449,8523238035801190350995),(450,1121528813870227632),(451,163425616307353245215308726278),(452,1049465170840576134),(454,1080925487179907114),(457,136903963369553),(459,7584170033),(460,1558295504352788506),(461,416),(462,75264524642111064458494120),(463,188022327369750),(464,75264524642109966758838415),(466,1504246261309063238),(467,1504245711217672206),(468,8389001245),(469,563016481593032760),(470,30790016974870),(471,576527280542253112),(472,4612231017761558331496),(473,481935193277063238),(474,3539072),(475,1080992018237939880),(479,571997215260460429914624344232),(481,9187564043226314358960),(485,3506304),(487,1859699),(491,132505044328590),(495,3473536),(497,465522895143708307142464802077541291606022),(498,2332724718724998253256490438705158),(501,576509136654090262),(502,347),(505,94907539848267665450065946),(506,7708172398800220013494626989596701),(513,12322888955985366491143),(515,1094492920844050579),(517,65894427117316265315844242),(521,9187568552323835429075),(523,1121523865061081256),(525,100953275899619970961244239),(527,175929980952593),(532,7859263338288086687922),(533,4722884455657577693222),(534,1121523865866567864),(537,576524531696156754),(539,1121528813870080169),(541,13577884615422711234614),(542,75264524642109967430238414),(544,68915634731086982579347628),(545,119311441690744),(546,792729753094414482),(548,576529479565672540),(549,563016481593065532),(550,576493741612089370),(551,63228495937586),(552,66527433523256),(553,63145347830456800377835441619514777626),(557,1121528813870399686),(562,122408203798455938494070850),(564,563012083009585200),(567,68727060521007),(568,4722852930459380867114),(570,1121521666105204940),(575,428),(576,26391433527334),(579,73451135912689120964960431),(581,66528037232687),(582,7583793199),(583,1657386792393703503),(584,4722884429816101527578),(585,8929264587446643253417),(589,9187564043226314096814),(595,1121528812863619241),(600,73148535446330701119840422),(603,599232500292108834897782300722),(605,4722875446807444709393),(606,846820508149126327687409426454),(613,188030850195478),(614,1040432123062132782),(615,1982691),(616,1884387),(617,136355079839911),(626,1932092074401251350),(632,1441278886633414716),(634,846824135369716858559388114966),(639,432),(640,563013732679901244),(646,9150666051479267909830),(647,1116994974383554617),(648,1558330689328922698),(649,72846267115957694573904048),(650,132506721845420),(653,891425031574052344718489354278),(655,96768432914478),(658,132498466873425),(661,63779392733266),(664,1080992019110232232),(666,9150666051479267508390),(668,343),(677,7583760431),(680,9187564042676088807631),(682,842269348727054478),(683,277331515939561726010775109666),(684,491568),(685,6937153602761000305435512970862614),(687,16108069036),(688,15906611372),(691,842273746773524627),(697,1121515066753458342),(716,972895731307700371),(717,38689574294820702671994959),(720,1414189110826254383),(726,15201202598604196995097),(729,13959405657),(732,10884029392041627942946),(735,136904768463029),(737,136355885498580),(738,752171510206447638),(748,576510784042254365),(761,75264524628593670587252920),(765,91277847448039477437923375),(766,8855486620552029077654),(768,2028471242300489109506482273075206),(769,277330306866150144393750110242),(772,75264561576132710451806408),(773,14351864145614343323654),(774,8486466158039661658246),(775,14315123789751604543522),(777,8929061901823307538601),(778,15089887040847405711394),(779,21475328048),(780,13577366650333239574575),(781,463901001410535438),(782,113813212414094),(783,3547451),(784,99517547561103),(785,132502896615563),(786,7583793169),(788,1441220607818981405),(789,8486326530506415587471),(791,14499591230488700059682),(793,14794739135668052885538),(794,14499591248083033849922),(795,7932942225992777425031),(796,7637758287067730985106),(797,3186983),(799,14765654105),(800,247605539200129040543652315146),(801,14647165200672710262850),(803,3959816221),(806,3449191),(807,8486344547653704138899),(808,1040455772025577647),(809,3547439),(812,932347938948300939),(813,132506722099376),(814,3383607),(816,8523238031402606968974),(817,842269348727013518),(819,3547447),(820,11807033199945849847856),(821,1121528813870244013),(822,4908882930626186248010804323598483),(823,12765664862997775466522),(824,277330306866150144393750085666),(825,80273610948675),(828,68727060520977),(829,420),(830,129361814882706616266219546),(831,3547457),(833,563016481593196636),(834,80273610948709),(835,1035908187906162790),(836,75264118800223499019993288),(837,1080944184179867760),(839,58830449360938),(840,80273610948636),(841,1116972981198831736),(844,481939041164943407),(845,11879317560),(846,4722848418062922276878),(847,3514703),(848,363),(849,94016633266226),(850,24294293571),(852,80273610948714),(854,1441220604195176496),(855,8892357563211104788655),(857,3449175),(858,1121499123901980838),(859,3514711),(861,3383643),(862,3416411),(863,596756014607177867081553363110),(864,463919145969901590),(865,3514715),(867,8966158069548157690003),(868,1121528812326477993),(870,130304208887976),(872,932341341542989959),(873,132505044304014),(874,102814740168732),(875,8486470650642897944723),(876,134706416525492),(877,175930249535544),(880,113643639274792352479641625),(882,8486466158589753491595),(883,1121529363693281496),(884,3481963),(889,69521278372141446366052486),(891,8523413693231168536710),(893,827016490278295077662042480654),(894,1080925488522059791),(895,38689795655747387625971726),(896,136351924568121),(897,1040455770481967273),(898,3449203),(899,119855089573963),(903,1117024661197946937),(905,1035948325181448397),(906,1441220608355950647),(907,13577380161132188786705),(908,1523773),(909,15201053933637005607000),(910,132505044082827),(911,74962293209726507498004688),(913,986384536802803850),(914,8855473096552094556231),(916,131953073324092),(918,851283145722814606),(919,101716705263788),(920,113809789468811),(921,1040427732599685255),(922,517963990832963606),(923,38689869442725882091987023),(927,238060911902768),(928,16644489264),(939,16644489393),(945,80273610948632),(961,4612231017210325631005),(962,481935743771099215),(964,424),(967,886401642377635721902182555727),(970,15435874365),(976,32438747373585),(977,119852807692343),(979,819735405792378934),(981,487322567697236210098364656279447784841295),(985,927821796849270862),(986,13873068555998300373082),(987,963869287847886934),(989,981864992377716826),(990,916148777938741191646431281202),(991,1121528812863561843),(993,1441222253462618141),(995,133603012305043),(996,1085470326278955150),(997,1121529363692978356),(999,1035930176594927674),(1001,2941275),(1003,98967590600828),(1004,1035927977571672118),(1005,8486484172436829233322),(1007,335),(1008,114912857038895),(1109,196819561537603),(1110,196819561537571),(1115,127008760971335),(1117,3449209),(1118,3088705),(1119,9150670554525783654568),(1129,3383611),(1130,2028448957264014187371642338213922),(1132,3481959),(1137,100615380738099),(1138,74962256293719262832951494),(1140,8523422700980246069390),(1146,11142297321521979711530),(1151,131948912025659),(1152,100617260548135),(1153,11142315338119512449038),(1155,118209782169742),(1156,1396182408629731366),(1157,995415378779332754),(1164,1044962122311065775),(1166,963850593868234838),(1167,819733752497750062),(1170,3481935),(1171,3449143),(1175,3416379),(1178,80273610948732),(1182,120410416005259),(1183,118209245298823),(1184,3481903),(1187,125358554357967),(1198,1040432131183337622),(1199,3416445),(1201,113811266068650),(1203,824241204979908742),(1204,102814740168794),(1205,96217603424395),(1206,102816082477195),(1207,113811198787734),(1217,1044962120432017583),(1218,1040432130981970062),(1222,126456320278589),(1225,868413),(1227,102816149790859),(1230,16711983288),(1231,102816686727315),(1233,3481969),(1235,127007553347719),(1237,981898531509231754),(1238,981898531508961418),(1242,12214280208),(1245,15906472108),(1254,3416435),(1255,3088755),(1256,11142315338119445266446),(1257,136346555850807),(1263,16644489273),(1273,1085492868750647503),(1276,13208332681418425950255),(1282,96218677321870),(1284,3416427),(1287,132505044328583),(1291,1026919682631098536),(1293,927808051544481870),(1294,132505916866767),(1295,74962330121229603585056975),(1296,16107552817),(1297,1085495068847669424),(1298,16106528815),(1299,1396207697464320022),(1300,14020088508102268911676),(1304,8412683685344585105555),(1306,8486470663288824971398),(1310,316947410622438421332469669935),(1321,8929206034605582499975),(1324,136904500256972),(1325,16644513965),(1328,125359158419656),(1332,136903694032953),(1337,113813011087535),(1340,8486326530506415587462),(1345,132506453704913),(1346,1121529363693240532),(1357,96217066496016),(1358,136351656124432),(1367,1121530462063894697),(1372,136903627784342),(1373,175930249510941),(1374,7505387856700126030729720984199195),(1375,13356005721448725102666),(1376,1121528813870252208),(1377,132505110650929),(1381,1040449725517127830),(1385,1085494518957400233),(1386,1035925232752582790),(1395,132505044336775),(1397,8486475169637500305608),(1398,8486466158589753508040),(1399,75264635363109006095343816),(1401,8486331036855090659496),(1402,15906570445),(1404,13208413754460270772294),(1405,116010826260627),(1408,1121523315976364201),(1409,8560329705974331457736),(1410,1040455772629491847),(1411,1121530463808970968),(1412,1044962122311327951),(1414,130305953980587),(1418,7302553858654636807934968194465862),(1420,16107044925),(1421,131955691233486),(1422,12214313014),(1423,1666466560019808338),(1424,932341339932147846),(1425,1040450275608510671),(1426,1121528814205984976),(1428,131955691249870),(1430,1441214006856900633),(1450,8412683685340961161351),(1456,968374534997622918),(1463,75264524642109967228846280),(1465,4722848418613416312911),(1469,114852675792886373922201692),(1470,8929206035155875692742),(1476,1116993322700849286),(1478,8412544060559849750675),(1483,1121515068766748853),(1485,1085494519091929307),(1489,9187564044322335940742),(1495,8929061901822569136274),(1496,1089998115900416135),(1497,136905574121529),(1498,9187564032779745624237),(1504,175930249535536),(1505,134706416484541),(1506,100616790794378),(1516,114363102224523),(1520,132506722107595),(1521,9187564041576107335884),(1525,133606837706953),(1527,9187564043226314367183),(1529,13208332681419164295238),(1531,1121528813870317752),(1533,13355924648406880313355),(1536,1089990971155439762),(1541,12618090910408166268950),(1542,12618090910408166268998),(1544,4612231017210124402744),(1546,1441283830744285231),(1547,9150404814659709632569),(1548,13651153631026661310546),(1549,1085463729074946190),(1550,932356186829086859),(1551,981904030141407378),(1552,8486322025257252274310),(1553,837765749099577482),(1555,114363102445743),(1560,1103514961828012178),(1561,972895730300936330),(1565,1950085030084952078),(1572,837765749099683982),(1577,1040432681274695830),(1578,788210208669253766),(1585,1441222253462552605),(1589,1040455773166624934),(1590,69823804979453883109982342),(1592,968382784086392978),(1597,11437499272096421175334),(1599,75264155684704447117074579),(1600,29922832695026112912244742),(1601,1396146123604959254),(1606,98967590600720),(1612,1441220604195102737),(1614,100615448510550),(1615,117659959222411),(1617,101167352037514),(1620,1121528813870399654),(1622,118210855911559),(1627,133049028091920),(1629,56826413423925238221193367),(1631,819706265579470877),(1632,1040457423172321486),(1633,1040455770549117063),(1634,127558852501670),(1635,96768768532615),(1636,75264561576132708304052391),(1638,6789226075725338370219),(1639,102266997956777),(1640,13577348635934797389872),(1641,100059182407727),(1642,16175128777),(1643,1121528814205984944),(1644,96768768688143),(1645,1085492869287575764),(1646,12765628834750780792858),(1650,1121523315976298665),(1651,1040455770481959054),(1652,1117010367546597430),(1653,1117024664621293736),(1654,9150670554526656102568),(1658,120407731691654),(1663,96768768655499),(1665,128104850071694),(1666,98967590600810),(1667,968376736503939206),(1669,136905372336297),(1673,134706416558269),(1674,9187568539678377894089),(1677,10334953487),(1679,13208386729564038815782),(1682,128106460790951),(1683,1914089222441812010),(1684,1067455378080784550),(1686,13208337187767973437478),(1688,132502963716201),(1689,103916131229846),(1690,74055635513298410416554126),(1691,599232499111769452597506064552),(1692,16175112368),(1693,1035941172315086919),(1694,599232500292500697545736077446),(1696,569518312424582741825109966982),(1700,14462490573459618586630),(1702,824254949210833034),(1704,1121523862846480534),(1706,1117019159009247337),(1708,1116991675178483832),(1710,100615649910926),(1713,13355924648408021327914),(1717,136355684065397),(1719,1026919682631073959),(1720,134706416476340),(1723,1117012562744901725),(1724,247606446115881703097323814922),(1726,73752297262757529670533266),(1730,14020088508102268911645),(1733,68915671629080378624761991),(1735,103367622207080622914215958),(1743,1040432681274720431),(1745,11437499272096421175318),(1747,8486430115490425069607),(1750,8486484121854260568154),(1754,13208332681419566997542),(1755,1035926881885814886),(1761,16711983320),(1763,1441210158834712624),(1768,828762948562706598),(1769,1711436585126035516),(1770,1950125162796302374),(1771,2434178864865948503441732438204450),(1773,932341891634380939),(1774,8523413693231168536719),(1778,1121530463808970936),(1780,1080977168656080974),(1781,113811198754843),(1782,1117005969499996217),(1784,1657386792259280913),(1785,1026941675816779983),(1793,539769061058762446553242501160),(1795,1040432681274704047),(1799,487304290122605574901487157182466651111458),(1802,1026919682966642856),(1804,1116994970222714923),(1806,1080966172666880043),(1811,131955220652110),(1814,102262903267371),(1816,1040450275608486038),(1819,72846304009446391815987376),(1820,119310837670039),(1822,1040455771018895529),(1824,1040432681274458250),(1825,8523422700980246069387),(1829,97318457401482),(1838,74962293182680717524852908),(1839,117655865213017),(1840,842273747645841542),(1841,74962256293718160435437736),(1842,1080930438539321431),(1843,1035945570160394329),(1845,19084608424911073897227272737965378333444705984738815713230877),(1847,968376736571383955),(1849,1085468127255666827),(1851,1360149213027319846),(1858,986406528176316550),(1859,968374536943911051),(1860,932345739924947091),(1861,1116995522328051832),(1863,203417369329699),(1864,111829881547431942942285874),(1865,96217603334167),(1866,1360119526213222414),(1868,1085468127255675049),(1869,100617059229834),(1870,918845936159113366),(1873,109412029908202684592807978),(1874,118211594076249),(1878,8966144558749409992854),(1879,8043712753078981705863),(1882,9187505489833484738763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4c07b823b0589 0xbbc074807500f6 0xb14052896e81d3 0x171431c40a585de) (w 0x874074880b014a 0x29601682ef058a 0x42603d8eaf0da1 0xb020b9c66709fd)) (q (w 0x2407b844503da 0x93c61080a50056 0x3dc22280e903da 0x2640fc40e9814a) (w 0x29407b80e90da2 0x29603e8a048133 0x1f408a80c10131 0x424349409981ee))) (q (q (w 0xd7c55f889c81d3 0x1ba460e83bd07b2 0x132421583df0626 0x4260168075111e) (w 0x13ec1de857719d5 0x11a41ec889c83db 0x3a46ed81fb0782 0x17a445288970132)) (q (w 0xcd42d98352849f 0xd7c1e586b70d86 0x21741f4824f0776 0x4240f68313065e) (w 0x1d46ed81f9027e 0x90444b84cf01d2 0x17a42f388a510da 0x1d601680a50132)))) (q (q (q (w 0xb444b869d10d9 0x2dcc2f684328133 0xd8c1ef86e90a7a 0x2fcc06240a5805a) (w 0xe1c322831f0c86 0x19341b182ed033e 0x1c7a074c02d053a 0x337404c84a50782)) (q (w 0x2174074803f007a 0x2941f783e907ce 0x22742a2854d0a9e 0x1b0c37480c70a7a) (w 0xd8c1e583df05da 0x17a426488a510da 0x223c2f38241112e 0x7641558881106e))) (q (q (w 0xfe01680751096 0x2641d383410649 0x220441b8001007a 0x1d6a000c86d06c6) (w 0x190c18c80c5078e 0x40cf83870c8a 0x76444088370a9a 0x14f40dd83cb0d3e)) (q (w 0xf7c3748d6306c6 0x17da000c02d10da 0xf601682c71aee 0x15f403283c10131) (w 0x22742a286af1836 0x35646bb8b7b0892 0x1c0c05987211106 0x7ec08340c5805a))))) (q (q (q (q (w 0xb404c83c10afa 0x4fc145826a81d3 0x19403681f91902 0x153c44e875b01d2) (w 0x91c45285450a8e 0x112201cc0391016 0x8e434980391aee 0xf416280c50466)) (q (w 0x229400085850b16 0x212c15584cf040a 0x199c33f858300ea 0xfbc0598721076a) (w 0x21b41f4885d07ce 0x6016803f09ce 0x225c0008d7716e5 0x1d442585e70482))) (q (q (w 0x3a2a01cc02d10da 0xf241a3403d80ee 0x21b404c84710782 0x212c01688970bd2) (w 0x1f403281eb031e 0x35dc452406d8eb6 0x17a4436800116e6 0x225c03685e70482)) (q (w 0xb403e884b007a 0xf601683368003 0x10ca036cd551125 0x1d601683e90b4e) (w 0x5dc11482890341 0x6c40378da68133 0x31637e88468167 0x902074c2370481)))) (q (q (q (w 0x168c12041078b7a 0x67e2c185c28213 0x9020d0c59d0481 0xb417841bb8b2a) (w 0x81601682ea83db 0x174a11bc583081d 0xb42ea424f805a 0xb0601685ce853b)) (q (w 0x902175c02d0ba1 0xff412042ed87f2 0xbc6200824085df 0x103218cc5830811) (w 0x160c208431f8b06 0xc96016856e8647 0x15b2193c02d0ad5 0xb42fa432d805a))) (q (q (w 0xcee01685f6866f 0x9021a0c5830bd5 0x16ec120423d847a 0x8fe11f8240868f) (w 0x2a121b6c02d0ae1 0x160c5be436f8b06 0xebe01683ae876b 0xfd21e2c7c70481)) (q (w 0x160c5d843cb805a 0xd5e2c1835687bb 0x34521efc02d0e6d 0x2fac12043e78b06) (w 0xfc62c18bae87df 0x2f0a1fac5830c11 0xb463143f98b06 0xffe2c186e687fb)))))) (q (q (q (q (q (w 0x10aa200c5831a25 0xb41174409805a 0x10362c18cb6845f 0x34d2207c5831ad5) (w 0xb422644118b06 0x10862c186d8882b 0x3322212c02d08a5 0xb4153442b8b06)) (q (w 0x10c60168a3c854f 0x39aa219c02d0921 0x160c50f443f805a 0x11262c18d36888f) (w 0xda226c02d0975 0x160c27a40378b06 0x11a6016867c88a7 0x902239c58314a5))) (q (q (w 0x160c69e44779d5a 0x12162c184928907 0x104a194c5830651 0xb417444138b06) (w 0x12262c1861285d3 0x19b20f0c02d03c1 0x160c61844918b06 0x125e2c18d708927)) (q (w 0x3b224fc02d0f85 0xb423840ed805a 0x12a6016859a88e3 0x9021f5c02d07d5) (w 0x160c3e541c7838e 0xd6e2c1835a895b 0x3002044c0890481 0xb437f44b58b06)))) (q (q (q (w 0x12ee0168c148973 0x902181c3030481 0x160c3de44bf8d8e 0x13560168728899f) (w 0x1c5a26cc02d0bb1 0x101c12044f5805a 0x145e0168668880f 0x12da28cc02d0d35)) (q (w 0xd6225bc583005a 0x160c03043598b06 0x962c1802480c3 0x12c2122c5830489) (w 0x121c12044b18b06 0xc76016831c890f 0x21a120c2d30481 0x23fc40f402d805a))) (q (q (w 0x219c0cc8e76810f 0x31c2169c81510d2 0x35400586630056 0x8de59482368a5b) (w 0x14b2297c5050875 0x12ac072452d80ee 0x1b54075893501cb 0x2c8435487b312d2)) (q (w 0x14ce07b80fb0a5a 0x9aa29bc0e50d21 0x19041c3828b028a 0x16bc2c285890d1e) (w 0x374c3c2833b0a9e 0xb7c25580f301de 0x76449a85370d22 0x1c8434286730556))))) (q (q (q (q (w 0xd8c33d89270312 0x3be2968b210f66 0x14b407785e90f75 0x3be29686a9011e) (w 0x2bc2178261017d 0x304401c40bf88ba 0x118c3bc828d08f2 0x504225803881e7)) (q (w 0x7cc0798c331a4a 0x14cc1338d05039a 0xaec1638899011e 0xe62f48867025e) (w 0x1782079c28f0459 0x225c6f285df076e 0x1e5c01c825b01e6 0x22642f48867025e))) (q (q (w 0xae405f83fb07f2 0xf3c3818533019e 0x224a01cc2bb011e 0xe5c44b814d1a16) (w 0x6e42ac828f03f6 0x99c16382bb0072 0x2abc577403981de 0xbaa05fc8771a16)) (q (w 0xa3c2d381031a62 0x2fa079c8990002 0x37205fc133092e 0x1d541cb822f09d2) (w 0xe242eb83b48207 0x14ac08188930a2a 0x1bd444488450b4a 0x40e23f869f0312)))) (q (q (q (w 0x99414389930371 0x3cc05f8a170206 0x1c4416281a303d6 0xf841fd80a1015a) (w 0x19429681db0312 0x33c4b78877022a 0x169c17540bf8a66 0x32a4000828f01e7)) (q (w 0x33142828df11126 0x226404783cf0eaa 0x225a081c7110dea 0x349448484210bbe) (w 0x9ac230845d050e 0xb1410e8239015a 0x249c081813f03de 0x45413381890cf6))) (q (q (w 0x14cc067896f108a 0xe42f4808f017e 0x36143c8403981de 0xe4c1b184a510d2) (w 0x454032841b074e 0x6e205fc45f0626 0x5060be8103851a 0x5041d380bf0e0d)) (q (w 0x11e402c845f0626 0x1c842f4811500ca 0x2fe23f869f0312 0xe241fd84790769) (w 0x33c05f851d03b6 0xbaa05fc08f0bd2 0x117a0a0cded0652 0x169c2318707012e))))))) (q (q (q (q (q (q (w 0x62438882eb08a2 0x1c4204bc47f0d3e 0x25c0a081458312 0x141405f8001051e) (w 0x454032896f0a5a 0x99c067808f0bd2 0x132433840bf8a66 0x14ac103820f05b2)) (q (w 0x11741f082d70372 0x50412784630696 0x1d244268329028a 0x33c047896f0f62) (w 0x5062e4853304ce 0xe9c2bf836310d1 0x106c18983c10ad2 0x7ec08a806508be))) (q (q (w 0x83c261871a83b7 0x118c1d783ab081a 0x11fc16b869f03b6 0x1940a080970312) (w 0x33c04785e9022a 0xdba04bc0bf0a66 0x423c845d07f6 0x23c08a80970283)) (q (w 0x25e05f8533019e 0x2fc04b828f0281 0x14cc0678115011e 0x1e9a01cc0ef0072) (w 0x11e40e2409796c2 0x1ff465f8786817f 0x247c1b18065017e 0x1ff4299811503b2)))) (q (q (q (w 0x1e1c16f81b8817f 0x20142f480bf13be 0xb1205fc0cf101a 0x159c14381ef0386) (w 0x45405f8e6f0476 0x14b401c8097019e 0x7ec2ac40398a66 0x3be01c8997017f)) (q (w 0x37944ef83ad1639 0x30844b680c1042e 0x87403889970a5a 0x90c129808f0926) (w 0xb1c162800f1d0e 0x14cc01c81a901de 0xb5421282b68073 0x47a077c0f50956))) (q (q (w 0x9ba0a0c93f12d6 0xf2c3c3417382e6 0x1fe20e2c0fd0ffa 0x58425841db88e2) (w 0x1e242648d2683e7 0x8be4218845045b 0x1ba42388dad0a7d 0x118c57a424f8f12)) (q (w 0x63c2a2824e8697 0xb3c2c38336870f 0x13243e78891069a 0x1e2439086e90a7e) (w 0x15141c385e90312 0x15140c7822f031e 0x225c0978682870f 0x22642a284e30d12))))) (q (q (q (q (w 0xc141c385e910ce 0xe260e589bb072a 0xe2442b834b07bd 0x72c2f489bb10ce) (w 0x22242a2818f045e 0x3a4c0a1434b870e 0xc2c18f438990ce 0x72c2b089bb0946)) (q (w 0xe241c9c04f001e 0x6bc02781ab0036 0xe2623f86b70396 0xd341148e871009) (w 0x6bc02781ab1132 0xd2c1c4881d0396 0x15140c7822f1112 0x398a1a5c387161a))) (q (q (w 0x115436685750ae6 0x194424281f707e2 0x3c1e781611232 0xe1e0e581ab0096) (w 0x7ca1c4c65309fd 0xdaa0f9c1610662 0x202a0f4cca903d2 0xbaa0a4c8230292)) (q (w 0x1c8419b4145828a 0xcc628782cf0312 0x512158c2b109f9 0x5160a485a70662) (w 0x22941148dd509fd 0x4fc0a28825101a 0xac4282857519fe 0x157c1c9838703d2)))) (q (q (q (w 0x2c340c785450682 0x72c0d5834b079e 0x34a42ba84fc828b 0x204423888148293) (w 0x67c1528d7c8663 0x59c27e85210d9a 0x241a583cf0936 0x6a415f82bb001e)) (q (w 0x5142af89bb0616 0x9dc08a43878396 0x99468383cf0dee 0x38e46a84393833e) (w 0x116c5b7829f048a 0xe4a122cad30a3a 0xaec025804f017a 0x914007830b057e))) (q (q (w 0xc141c38ad30d9a 0x6a40e5855f1376 0xf3c1a58009028a 0x1bdc752829c8097) (w 0x27408a81ef0002 0xa944ef82650142 0xb0c15d8cc3057e 0xc2c0cf867b1176)) (q (w 0x141415f81f303d2 0x1b342ba8cc30242 0xf3c0d682b10a42 0x6bc4dd855f0696) (w 0x2072025c1cb0096 0x38e4262404f8662 0x257469485751306 0x146445f40a182c2)))))) (q (q (q (q (q (w 0x26ec1ca855f0142 0x333c366856104a6 0x12c04781cb0356 0x3a466640a1854a) (w 0x39cc24386cd117e 0x23c0d581af09c6 0x397205ec1cb0abe 0x21bc35680e983f6)) (q (w 0x117c00d4145902a 0x9bc23284630182 0x4fc69286cf053a 0xac40a4813d0a0a) (w 0x14fc263814509ce 0x19d438886670dd2 0x1ff40c484ff0f12 0x1514415886110ce))) (q (q (w 0xdec2af81ab031e 0x23c0db81cb1376 0x4f602580a1017a 0x4220a2c1db1009) (w 0x9bc10e80c10816 0x1694231814504d6 0x13fc175829d0cce 0x349427b800f036e)) (q (w 0x14142ba8cff027e 0x157c0d5818f0a8a 0x26ec185808f035e 0x12c05080bd0396) (w 0x2132050c711027a 0x13c6e384710d5a 0x28428a81fb009f 0x6dc0c785450cea)))) (q (q (q (w 0x12c0e5855f011e 0x13a050c189027a 0x28427f867f01d2 0x6ac0c78545027a) (w 0x23c0db81cb0abe 0xa3c0a240a18096 0xa1c05e818f0a8a 0x1ff2074c04b0142)) (q (w 0xa1c05e80e9051e 0x28602581b70142 0x212c44b847110d9 0x6dc0c785450142) (w 0x134418140a18096 0x62433a40bd838e 0x7ec143804f01d3 0x1b34083836b1bca))) (q (q (w 0x26ec1ca81ab0d92 0x6dc0e5855f0142 0x15140c7804b011e 0x15d45d9804e827b) (w 0x13fc694867f03f6 0x63c2a2813d02d6 0x2f408381af0012 0x23c0d586c90d9a)) (q (w 0x157c05089bb072a 0x13e02581b70396 0x7ec2ba8bb30409 0x7a40b58d29059e) (w 0x19fc374853f098e 0x21bc40a84ff0f12 0x41c05e804f10ce 0xe5405086c90d9a))))) (q (q (q (q (w 0x6ac4dd855f0012 0x12c04781b7035e 0x12e0e5818f0a8a 0x2f641dd807d0359) (w 0x72c4dd83d3071e 0x102440d404f8096 0x13c2af40a1903a 0x141c68f404f8396)) (q (w 0x584169834e820f 0x44c196413d827e 0x277c1d54113864a 0x20344058463028b) (w 0x14bc27d414988f2 0x1fe43608803164a 0x29642318eb50716 0xc543fc416b9002))) (q (q (w 0x67400b8a7307ca 0xfcc15b87a7069e 0x128c07581c501f2 0xf8418987a50ffe) (w 0x1e1c3fa82d5100a 0x5c1c7816a802f 0xdec25983cf0bd2 0x1c8437a880114b2)) (q (w 0x13fc30f86c30312 0x1adc60587fd06ea 0x118c1f5831308fe 0x5e0a48091101a) (w 0x200c3ec81510a35 0xf6c560863b0dbe 0xa4c403860f0c5e 0x83c1058201040e)))) (q (q (q (w 0x1d0c1d48abb03f6 0x19d43c387a50ffe 0x172433d864d0312 0x5c52c87670192) (w 0x524048880d1002 0x5c0a2880a802f 0x10ea00bc463101a 0xcda064c5050a3a)) (q (w 0xaca0a2c67712be 0x19430d406380c6 0x5ae0d28dda8293 0x1c24371826905b5) (w 0xa2414586330c2a 0x6ae0ff8e0e833b 0x6be09881a30299 0x54e136815304d5))) (q (q (w 0xc620e2cd030175 0x3041b041c78846 0x76e26f8cc08397 0xaba0f9c0770e65) (w 0xa3415741ff8536 0x2c1c12f839c848b 0x84e109821117ee 0x19bc35483630f65)) (q (w 0x3ac07b896904a7 0xa3c10c425f87da 0x3a2c19989aa84d3 0x1cfc35c426d81fe) (w 0x21b418983e906e2 0x9b408a80c11356 0xc4c29c817484db 0x17a413642b19356)))))))) (q (q (q (q (q (q (q (w 0x7ec0c5821b0a3a 0x1f432c81f709fa 0x17a40ba418b879e 0x277c13786650d6e) (w 0x202c74581150182 0x118c1f5426d80fa 0x11fa15bc159082e 0x30415b42bb89ca)) (q (w 0xc4c03e80f7022a 0x327c4b642b789f2 0xadc169cb21057f 0xf3c582831304da) (w 0x85a0c5c18b027e 0x85e61389970aee 0x71410b85e91359 0xf3c0c584fb09c2))) (q (q (w 0xe0c113418b80fa 0xbc4c28659178a 0xac20e2c07d02c2 0x3c06085c90bd2) (w 0x62c03e80f7022a 0x2c120c5c1c50122 0x7140c582d3079e 0x62c1e786f68317)) (q (w 0x8e408f41c580ee 0x1c403b825f058a 0x85e0b0809103de 0x30413787350f45) (w 0x118c0e3811f015e 0x268c2df85e10192 0x97c33d8789124e 0x17a41308091027e)))) (q (q (q (w 0x32612d826304aa 0x22ec22584ab06f1 0x9a440641c78cf6 0x169c0e387b484ab) (w 0x13fc45d867f04aa 0x32400080910cf6 0x35bc10b82c70bd2 0x7140ac816103b6)) (q (w 0x3260c5807700e2 0x56616380bf0e59 0x249c175826f1015 0x2c0c282867b1176) (w 0x9942d2819f060e 0x47c11c809d054a 0xf3c33089df0182 0x27615f8163027e))) (q (q (w 0x1acc2f488b702e9 0x67e1e780910cf6 0x87c0be836310d9 0x3fc115851705ae) (w 0xe6c35e811501d6 0x67a0e2c4ff0cfe 0x7ec04881c50182 0x1e4a04ec09d03ee)) (q (w 0x339c3eb80bb05be 0x5641e7806b013a 0x86a035c0c90316 0xf3c67281f71952) (w 0x11c42f88784813b 0x1ff43d1826e82b3 0x20346418780833f 0x5f40ac8992838b))))) (q (q (q (q (w 0x249c0cf81c507d2 0x30409f80910cf6 0x1e9a0acc6610bd2 0xb1410e823904e2) (w 0x249c12f8159031e 0x3040b1813f0cf6 0x1efa0acc0910cc2 0x23520e3cb6f087a)) (q (w 0x6fc20c83430236 0xcdc19d83710b22 0x67c0e283e90e6a 0x1acc493831106f6) (w 0xe6c4af867b0e0a 0x17842d285c1027e 0x15640dc828702ee 0x1cd40cf411b848e))) (q (q (w 0x30433d892708c6 0x5661638158833f 0x46c183852306dd 0x17a41ac819f02b2) (w 0x198406084cb193e 0x1c1405d809d027e 0xf3c33d8ce50d66 0x1ac0c581db0122)) (q (w 0xf3c012409d8192 0x961a7818b013a 0x27633f87210059 0x326514895f0735) (w 0x8b208dc73510c5 0x30474e41598a8e 0x1834379811b00a2 0xdbc03e802f08c6)))) (q (q (q (w 0x1f5c20780a51082 0x36dc26483e90a56 0xe448c88770f6e 0xc3409c81350276) (w 0x23c43184e1061e 0x30408d405189be 0xdbc017846314f2 0x29410e88831082)) (q (w 0x36dc2648e9100ea 0xfa43eb84e1061e 0x1edc33d870510c6 0x23c09a813b0272) (w 0x220c236877480eb 0xc4c60684631b86 0x1d427084df09f6 0x218c028867b0d66))) (q (q (w 0x4d409d81390f6e 0xdba028c877011e 0xc3c18688830886 0x12ac16f844b09c2) (w 0x4d43eb80510f26 0x23c43181390276 0x1d6167888680a3 0x21040ed809f0765)) (q (w 0x13842bc83d90782 0x4ec09c87b709c6 0x12ac3c9409f826a 0x21dc04f887b0192) (w 0x4d403a88630fae 0x1d4204fc1390276 0x3232052c0750c4a 0x4e409a813b0402)))))) (q (q (q (q (q (w 0x21ec05f8d388237 0x29640c8075014a 0x23c40c405180a2 0xa1c4ce8c168317) (w 0x67e09c81350276 0x6e204fc09f0315 0x1d6028819f00ea 0x67c3eb86e10ee9)) (q (w 0xd54441867b1176 0x4e43db809f00a2 0x206204fc1350276 0x46c16b407580ea) (w 0x200403a8039069e 0x27c02883551106 0x182028c0a50bd2 0x364239406181b2))) (q (q (w 0x23c2f4832280eb 0x2962a5881e813f 0xf3c1b282ef0621 0x8428180e70c3a) (w 0x288430b402180a2 0xe41fb83408237 0x1c8a09ac051128e 0x1f406d8c9f004e)) (q (w 0x4d605381350646 0x36c64f80291359 0x1f409a82ed05de 0x4d60288947014e) (w 0xf440888c9f0125 0x1444a382ef05da 0x24c18982ba8127 0xbb404883e10182)))) (q (q (q (w 0x1d02049c051128e 0x36c63681398186 0x4e209dc3cf014e 0xc8c01480270042) (w 0xf5409d80d5014e 0x108c3f0842707b2 0x24c09a834f128e 0x29c06d402180a2)) (q (w 0x115c08883bc804f 0x39c01340938042 0x242a010c0210126 0x35c05384c5092a) (w 0xc7c0db40278042 0x29c0138c1f0846 0x1c62013c02101ae 0x24e1ec84d5013e))) (q (q (w 0x7dc0b58161008d 0x1562023c1fb0106 0x27c023809f0e32 0xf64088809318aa) (w 0x8406980d7004e 0xa1c13e4021814e 0x1aa40a58408804f 0x422023c7a70d0e)) (q (w 0x2cc61d408389a2 0xc42049c48109fe 0x144472409f80a2 0x2ce0288a82814f) (w 0x42009c0510025 0x1445f1401180a2 0x426028847481cf 0x23a209ac05116a9))))) (q (q (q (q (w 0x14466d413980a2 0x62e02889f28277 0x2e320cfc0511445 0x1446c541c580a2) (w 0x85e0288a1683b7 0x2e6a10fc0511c85 0x14423b422d80a2 0x9560288a30848f)) (q (w 0x298212dc0511d69 0x14405d425f80a2 0x98602885f28177 0x1a22131c0511c29) (w 0x144220426580a2 0x9f602886be84db 0x10b20b7c05102dd 0x1441df42a580a2))) (q (q (w 0xade028839c8563 0x90215fc0511be5 0x144243424180a2 0x146028821285a7) (w 0x6e42ac841d1bad 0x1ad2064c5010192 0x76e09b829f03b6 0x3062109c6a1157d)) (q (w 0xd3a16ac2f905f6 0xbbe17d82f70d32 0x847184303901e 0x33641d343059646) (w 0x11fc347869f031e 0xc1e17d82f705ea 0x151416b8b25106d 0xe94352830b8782)))) (q (q (q (w 0x11fc1cd869f1412 0xc1c0fd82f705ea 0x1a940ee830a860f 0x1a7c50483a7074a) (w 0xbd423f839b0d1e 0xc1c1a782fb05ee 0x1f240124307904e 0x23c183843900fa)) (q (w 0x273c14e430b83b2 0x141441b828f05aa 0xc145848bef08c6 0xc1c41c830b1052) (w 0xac214ec08f079e 0x32c3b541b38366 0x6cc41484cb05ab 0x1adc50486a50a8a))) (q (q (w 0xf3c14e847f0736 0x6ce1838267011e 0xe640b18cf51055 0xbe417b80eb1892) (w 0x308c1468a2682c7 0x58c4b78c9f0ed6 0x1ae435886670d7a 0x99c03e82d5073e)) (q (w 0x10e418381b30606 0xcbc1ec8c2682c7 0x6cc18181631052 0x2645e04163860e) (w 0x20ca04cc2cf0db6 0x169c295416382c6 0xaea0d9c2f905f6 0xe6214ec2f905ea))))))) (q (q (q (q (q (q (w 0xb5617c82f71bd6 0x13b41d285250a79 0x1e2432689250dd2 0xbec17b82f50cf6) (w 0x20cc0b188310607 0x14141ec8578860f 0xbd433d864d09da 0x1e24374853d0a8a)) (q (w 0x58c418883305f6 0x58e183882705ee 0x1e243748abf1071 0x1b0c06082d4860f) (w 0xbe417a847f0576 0xbdc18388328617 0x58e0b1883505f6 0xbbe40782ef1065))) (q (q (w 0x3bc3c54307811e 0x19dc46986bb12be 0xa1c0fd82050cea 0xc1c0b082d3006a) (w 0x1fdc047880f059e 0x6dc415883902c6 0xecc41340359066 0x6dc41582f507b2)) (q (w 0xd601a83c11066 0x12941818a1d104d 0x1b0c1f1835308c6 0xbdc17a847f0d6e) (w 0xc3d6882d05fe 0x20cc17e82f9000a 0x20c441481b71056 0x1aec04e4003806a)))) (q (q (q (w 0x90425283530d8a 0x20ac17c82f708f2 0x20e40018035036e 0x1dac14d81b88007) (w 0xc41b8839059e 0xbba001c08f101e 0x6dc415808f0616 0x209a002c8271052)) (q (w 0x3ac483403580e6 0xd437586c30732 0x101c0cc86730a86 0xbe417d82f71066) (w 0x6dc415808f101e 0x58c3fb800d000a 0xb342344035904e 0xb5407586c30f16))) (q (q (w 0x23c40780d71d0e 0x1441381b71056 0x1f7404ec1630fee 0x342038673006a) (w 0x1441381630fee 0x27604e8306806b 0x19cc11f84bf14f1 0x1fdc06b807d00f2)) (q (w 0x274002882702c6 0xe643e98af8813b 0x241c09c80eb1062 0xbec17b82f501ae) (w 0x20d40b187f705f2 0x209c0db882b0006 0x27401a8837000a 0x83c33f83fc800b))))) (q (q (q (q (w 0xe643c587470d8a 0xbe417b890701d6 0x23c4078003106a 0x58c3fb81b71056) (w 0x1af428881148007 0x20a415d839b0182 0xbe417b82f50006 0xe9a001c1b71056)) (q (w 0xc03280358fbe 0xe17b82f5000a 0xc17c82fb089d 0x6e416f8838800b) (w 0xbdc17a8034813b 0xd40378746806b 0x27604e878a806b 0xcd404e80df0ed5))) (q (q (w 0xbd414e847f0d6e 0x92c301409d85f2 0x14ac095854b08a2 0x20dc3b5829b000a) (w 0x20a4182846308f2 0xbec01a8827013a 0xc17e82f90f5a 0x240201ac7dd09ce)) (q (w 0x87432684f301ae 0xbec17a80050cf6 0x58c3fb80351062 0x14142ee8836813b) (w 0xcd445584630b96 0x19ec35b85a50c9a 0xbec17a847f0a56 0xd4418800305f2)))) (q (q (q (w 0x20e201ac09d1052 0x27600188370366 0xf3c65482131069 0xc17d82f71066) (w 0x58c3fb803502c2 0x132a01ac09d1072 0xa142ee80c108f2 0x13cc455813f0a0a)) (q (w 0x1adc10e85a50c9a 0x11fc002852b0cf6 0xbec17a80351062 0x1fdc04e800305f2) (w 0x56c10b400382c6 0x12440f400583b6 0x27601c834e806b 0x45c08e8db50f81))) (q (q (w 0x476197850c81bf 0x240a0adc0870371 0x35720b1c8930712 0x250444989d100ca) (w 0xa120d9c0f90f12 0x8740d9813f019a 0x387440f889f069a 0x8a41c641b3869e)) (q (w 0xd3c70e81b3100e 0x185a0d9c81f036e 0xacc0c781f503f6 0x1974497867511fe) (w 0x308c09f82710cbe 0x3c4b7807d0182 0x207c11481b301f2 0x3a2440341f5836e)))))) (q (q (q (q (q (w 0x17a407c81b303ea 0x7d626488928367 0x6cc007800b00fd 0x6ce06680f9022a) (w 0x227413f842b1945 0xa1c14d81fb1c0e 0x3c3cc815b07fa 0x17a440f81890cea)) (q (w 0x3340d9877b036e 0xa3424f87988367 0x1dec0d98807040b 0x17a440f81890cea) (w 0x84e14682a68367 0x3d424f88e30829 0xaac3cc80870483 0x1dea043c1890cea))) (q (q (w 0x8160c48675040a 0x6cc43480cd010d 0x21c1028806810f 0x201c01a811a810f) (w 0x2c640c481030cea 0x18d201ac0870ef6 0xc30540878006 0x1e00180068367)) (q (w 0x5ca001c003087d 0x5ce403834f0522 0x1aa0b3c16702d9 0x130425140398072) (w 0x24f4010817f01fa 0x8040f1406b86e6 0x5b6244821a81fb 0x156410c820f1539)))) (q (q (q (w 0x1520bfc4ff0cfe 0x1d4a02ac1a5039e 0x6c63aa81b10812 0x1e220cbc201032d) (w 0x6e20e7cd1f11b2 0xb2417441e3850e 0x4ac2ac86f502f6 0x229201ec189007a)) (q (w 0x4d20bdc7810536 0xd9c5fd40d981b2 0x2d411182508497 0x18bc16482950b6a) (w 0x54431e8007010e 0x21e0d9860e800f 0x2c1a045c08b100d 0x314a05ac3850212))) (q (q (w 0xce43cc41b38692 0x4fc13842238f3e 0x117c25a846084a3 0xa46611834e84e3) (w 0x7dc0fc818704c5 0x98e38c8432830f 0x1a2a00cc0191149 0x7c41a7429d806a)) (q (w 0x20a155c1fb03e3 0xaee1768083868e 0xd3a16ac211069d 0xb3c08141a38346) (w 0x1ff41ef880285d3 0xb2c0aa42ef8ff2 0xbd639a855a82ab 0xbbc33d80cb0d66))))) (q (q (q (q (w 0xbbe60d834e8197 0x6ba17bc6c9069d 0x22c26741af8422 0x262045c39b139a) (w 0xe6c49781890cea 0x314a108c46f0133 0xb3c0644187830e 0x54e2dc81528193)) (q (w 0x61e0b081b3030d 0x6e20d9c29b093d 0xbee14382f98e32 0x22f416042d385a6) (w 0x15e40fd85051782 0xb0217ec5a70afa 0x19fc45d8bc11586 0x151419b872b0e4e))) (q (q (w 0xb062d382cf05fa 0xc120c3c187069d 0x8340a9411d823a 0x5fa17ec2cb0592) (w 0xbfe3c38807059a 0xc0e4c280531845 0xaca17ec2fd04d1 0xeac3c04305832a)) (q (w 0x207c0da8824860f 0x620dac823103a 0x8ba00cc70f051e 0x134141424f849e) (w 0xa3c24582fc809b 0x1f04401822905ae 0x62433a888b10e2 0x1a3a147c67b124e)))) (q (q (q (w 0xb6c156853f0702 0xb2c30a86f10e1a 0xab633d87050592 0x6560ca81bf0a7d) (w 0xab40bc8171039d 0x5e626481b90256 0x5442e6801d0d81 0x132418d840909da)) (q (w 0x2be400f8d48803b 0x41c0ca82030c5e 0x1dcc3b087770992 0xc9a0cac7790ef6) (w 0x8620dfc37d0a92 0xb020a2c545028a 0x1c0417542c18c7e 0x207c0c485070e22))) (q (q (w 0xd3a16bc5a71036 0xa6c0ad41f983f2 0x4041a742db8ef6 0xf5c09382d08203) (w 0x136c19b412787b2 0x50c43642eb89ba 0x14439742fd911e 0xd1421e8ac117ee)) (q (w 0x2462185c51d06a2 0x8340f6430d879e 0xc4607484f0861f 0x15f2187c28b061d) (w 0x125c22e404f809e 0x2d61c280b50212 0x1efa18cc3cf0615 0xa8401b431f88f6))))))))) (q (q (q (q (q (q (q (q (w 0x16940a28cd6806f 0x2c1c02882cf050e 0x14600b880d17ee 0x26643a80991131) (w 0x2c7a0a2c34d1121 0xc8e57580c307c2 0x1802046c08d1095 0x286c082432586fe)) (q (w 0x1e62082c8431096 0x1e72193c89f01de 0x3bc3a6432d86f2 0x21b2077c75d0e7a) (w 0xcbe41188a50796 0x34ec43783c90765 0xcc644f875d109a 0xd3a02dc12500b5))) (q (q (w 0x57c1a7412582ae 0x1ee03d834e82af 0x1fa03bc077069d 0x7dc1a7407f83b2) (w 0x6b60ec81ac82bf 0xd3a0fbc1d90429 0x5841a741a98352 0x1c6038834e82c3)) (q (w 0xd3a0f7c1ef069d 0x7ac1a7407d80fa 0x6960d2834e83d7 0x1cba0b4c1d902d1) (w 0x7241a7421583b2 0xcce610834e8393 0xd3a19ac9ab069d 0x764636433998aa)))) (q (q (q (w 0xd0e2aa834e8677 0xd3a1a2c445069d 0x2a6c1a74349999e 0xd4667f834e8697) (w 0xd3a1a9c96f069d 0x7645d143559a9a 0xd96663834e86c3 0xd3a1b3c621069d)) (q (w 0x26141a7436b932e 0xdce379834e86e3 0x2bca1bacdd1069d 0x764224437983b2) (w 0xdf60ec86d686f7 0x193a1bfce99069d 0x25ac1a7438183b2 0xe1674d834e8707))) (q (q (w 0xd3a1c3ce73069d 0x76456a438992da 0xe360ec849a8717 0xd3a0eac1d5069d) (w 0x764315425d84ba 0x95e0ec8256871f 0xd3a05dc0bb069d 0x258c1a743938c46)) (q (w 0x126024834e872b 0x392a0a6c14d069d 0x9b41a7439983b2 0xe766cf834e84db) (w 0x135213ec27d069d 0x7640b3439f83b2 0xac60ec82b082cf 0xd3a1d2ccc3069d))))) (q (q (q (q (w 0x3841a743a78fb6 0xfe01f834e81c3 0xd3a000c001069d 0x5041a74227844e) (w 0x46e0ec811a8283 0xd3a0d7c1af069d 0x7a41a7416b82d6 0x7ce0f9834e83d3)) (q (w 0xd3a1d5cb21069d 0x31241a740398072 0x5b60b6834e875f 0xd3a0b9c1d902e5) (w 0xc341a7405580aa 0xb4e169834e83b3 0xd3a01bc037069d 0x1841a743038606))) (q (q (w 0x146028834e80c3 0x1d12186c2c70ab1 0x163a1a7c12b041e 0x1621dac4dd09ae) (w 0x1da21dbc7190206 0xd3e40f834f051a 0x40a1ddc2010e89 0xf2e3b483bf8e32)) (q (w 0x4aa1dfc3bf0f01 0x143c17c43e3841e 0x45c0a943e584ce 0x31ec16582c902e2) (w 0x13fc33381b90256 0x8a433d8705076a 0x187c09486ac82a7 0x4a6167867f0cce)))) (q (q (q (w 0x223a0b8c0f906a5 0xb24043428f851e 0x45c0a780950412 0x31ec6d1812b0372) (w 0x8a41da84ff0cce 0x19d4187867b0e0a 0x25612580878312 0x94208bc0eb04c5)) (q (w 0x1ac1a982910182 0xb646bc414f80fa 0xa24104864084a3 0x10412881b90ab2) (w 0xc3c4128159157e 0x206c3e7881d103e 0x28240c48675102e 0x7d444540418736))) (q (q (w 0x946146877683eb 0x13fc3338117029d 0x1d4a08bc0410452 0x2520a7c8910cf2) (w 0x282413381050032 0x1c1426485930736 0x21a04ac2290cf6 0x21343c0824b051a)) (q (w 0x13242c9839b1412 0x416114867b0e0a 0x41417480ab0075 0x10408b8099029e) (w 0xefa020c041040a 0x10413383a70d46 0x2e2082c34f0452 0x18c21940b988f2)))))) (q (q (q (q (q (w 0x187c0c4867504d2 0x21a031c22909fe 0xd6c748824b0f46 0xf842d280b90122) (w 0x99c26485930b1e 0xe6c504867b0e0a 0x25414740878452 0x21c0a7409584ce)) (q (w 0x1040828099012a 0xedc0454087869e 0x1061338041010e 0x211444484b90ea9) (w 0x224c5968778810f 0x22e02081890cea 0x52c2fd82e718f5 0x204204ac2290322))) (q (q (w 0xe8c1e080650772 0x18640f3831306be 0x20940a589f9157e 0x206c3e7881d103e) (w 0x13fc32981890dea 0xe6c504867b0c9a 0x2540a240b98082 0x22c082c2290332)) (q (w 0x194c33380410172 0x1c414e404189fe 0x63c1d2851f0156 0x1e0401d834d03f6) (w 0xf2c1148153051a 0x10602084e7079e 0x22e2a382dd0225 0x19d440f8b2d0ed1)))) (q (q (q (w 0x226205cc0410312 0x8a41da88930422 0x8a42d0867b0e0a 0x10427f861f0172) (w 0x99c00c82f88083 0x1dec3b080c88033 0xb3c17482eb0ef2 0xd3c1df81890e42)) (q (w 0x6602080190b92 0x1060c981fd11e9 0x132415683050339 0x282432684ff0c3e) (w 0x1c1411483b50736 0x1de205cc28b0cf6 0x13fc3338653012a 0x2e44484095851a))) (q (q (w 0x342c0a640b98faa 0xec1a681fb031e 0x1f540bc40b98172 0x62433a86db02a6) (w 0x8a41da839b1412 0x2e605c867b0e0a 0x86409582d90355 0x19ec32681890cea)) (q (w 0xa241458e0e8193 0x20940a580410192 0x205c40e87cf1036 0x194c00c85630f52) (w 0x10633d864d09fe 0x25644480950251 0x18a05cc5c90171 0x8a404c80b90e32))))) (q (q (q (q (w 0x642b182670796 0x104118874480c7 0x10603181890cea 0x10408280951131) (w 0x18c27f86670ca6 0x18e16a8bb48083 0x13e17b804f0299 0x1db204ac041036d)) (q (w 0x1dc41e083d90952 0x13c04887770ef2 0x7ec3bf8059036e 0xefc38a82e90076) (w 0x19d4020801904ce 0x1dfa020c3cb0312 0x1e7a04cc71505d2 0x38b404a886f09b2))) (q (q (w 0x1cea04ac0410796 0x10404a82e91932 0x1060c486750796 0xf940c486750131) (w 0x11e40584095877e 0x26628e83c3033e 0xa343b4803b0f01 0x264058c1fb0256)) (q (w 0x10404a8267079e 0x2c428a40998032 0x25428e80990112 0x19ba00cc0190082) (w 0x1c1423f86c3157a 0xfa41cd8a090cf6 0x22641cb803a8083 0xd540b883388113)))) (q (q (q (w 0x9b204ac07d00d6 0x1c041f1409982d6 0x1d0a058c81f0e8a 0x1e1c32380b9841e) (w 0x643fa88070193 0x3442028ab8820b 0x9cc13b80ae81a3 0x14c406182a5086a)) (q (w 0x126426282bf06ae 0x1c4c12d84a1093a 0xa4419c80d10c1a 0xdc080834100d6) (w 0xa5414d8194815f 0x6e4197855902ee 0x282438c8223036a 0x187c36187210c9a))) (q (q (w 0x11fc0c4867b0736 0x1f404a80af09fe 0x2be08281010032 0x43a061cd411359) (w 0x101c06b83ab048e 0x14c05f839481a3 0x1c64068860d06e6 0x404057807d012a)) (q (w 0xbfc3fa40af820a 0x2e42ac40bf8032 0x6841ce40b9900e 0x5b410d8e3d0692) (w 0x7e4148815f034a 0x2bc082816100fa 0x277c24f8786815f 0x643fa81890cea))))))) (q (q (q (q (q (q (w 0x287424c834081a3 0x2bc00b807d05a2 0xd7c18e41138032 0x20341ec82d10f0e) (w 0x44c03e81b70ffa 0x44e05780190fea 0xc7c0848b97013d 0x40404a8340813f)) (q (w 0xb5404c40958226 0x26605783870022 0x4a041c2f10105 0x20c0c5806305ee) (w 0x18e0db80bd047e 0x20e03e8127015d 0x6dc1d580bd0131 0x254041800d00c6))) (q (q (w 0xa42031c113015e 0x58403e81f90e3a 0x18e08980af00c6 0x289419586470569) (w 0x1c0405240838162 0x20e0418062812b 0x208c44e820304f5 0xaba04cc0630106)) (q (w 0x29603187450e02 0x1cf204cc1270131 0x19d414d81b3055e 0x3f43ad40af8312) (w 0x2bc74a40fd9c32 0x29404c806501fa 0x26603184ff0ca6 0x152c32982c902a9)))) (q (q (q (w 0x2be10184ff091a 0x3574329806503cd 0x16c27f813f19ea 0x12141ee80630a6a) (w 0x16e0358099079e 0x87c09c807912cd 0x1dea080c0d7080e 0x397c2368199015e)) (q (w 0x29c1ea83bc8227 0xc4c0898c0c814f 0x2540f38065014e 0x4f41ac83e91d1e) (w 0x4fc35b86530e0a 0x11fc27f867b0036 0x6402d811d0a6a 0xf3c24284e700c6))) (q (q (w 0x1c6a02dc0d10132 0x287416084630312 0x2641ec8563045a 0x16e1a0805b014a) (w 0x6242ac85ad0449 0x6c04183d90e32 0x18c068805b0202 0x134c651405b8132)) (q (w 0x21b4143865b00d6 0x191c26c849f03f6 0x1ae0c486750f3a 0x1ac1de806501f9) (w 0x2bc329889d07b2 0x22043e88e1909fe 0x6402d88231016 0x16e04c84e700c6))))) (q (q (q (q (w 0x22a035c3cf0719 0x9d422e4083849a 0xd1c2f082bb05da 0x5ba045c0e70212) (w 0x2561ec85510f7e 0x26603c80d50269 0x2bea052c0d71595 0x40405283cf18fe)) (q (w 0x22c1e9810e814b 0x3406b8407012e 0x19d438c811a8117 0x29e03180978312) (w 0x1e1c1668cd30ab1 0x18c057c0190fea 0x16c04a834081cf 0x176c6514095814e))) (q (q (w 0x144c5f08a1d0716 0x22c57686e505c6 0x39c00681b707de 0x6405383d9012a) (w 0x7da045c05b00c6 0x18c1e7806b1602 0x22c1ec8ac10cd6 0x32a2035c0a700b6)) (q (w 0x7dc6f281810376 0x19ac560806b042a 0x18c04580a707b2 0x34c1f8405b80b6) (w 0x502031c00b02ae 0x120c06b80431d0a 0x18406b83f102c2 0x1c44b3406b80b6)))) (q (q (q (w 0x1aa045c18700ee 0x2092021c05b0086 0xec204ac82305ae 0x1e3c194884d1bd2) (w 0x29e3c488d90a0e 0x39e3ad86791149 0x2540a78089014e 0x2fc021801b00b6)) (q (w 0x127c107873c812b 0x2bec14380b10256 0x18406b8a350906 0x25427f867f017e) (w 0x38c3a2406180b6 0x16c41188111036 0xda41908006814f 0x2be40df81c1079a))) (q (q (w 0x33442ac836d0082 0x83c20f84c9020e 0x643a48845107a 0x1ba44d1839b00b6) (w 0x141c45684ff0cfe 0x123a003c78911b2 0x268c28380070f1e 0x1e073878911b2)) (q (w 0x106107898d0ab1 0x29c00380b18ea6 0x114a003c7891346 0x12f2046c83d011a) (w 0x23418d82fd1cce 0xd64003408d82ea 0x19ec38280610036 0x1dc3454007812a)))))) (q (q (q (q (q (w 0x18601a835102be 0xfc2026c1fb0099 0x39943604095806a 0x102409f80950182) (w 0x10c00d87251126 0x222c02d8847017e 0xf7a053c007113a 0x21a4035801b1cca)) (q (w 0x211c445889d014e 0x16c05f8007006a 0xc8c1ab84c4800f 0x29e33d870508f2) (w 0x2032071c2fb0505 0x19d439084a5005a 0x1fd43ec8189014e 0x16c00c84790086))) (q (q (w 0xa4c2dc40a7800e 0x4ac2ac81510382 0x83c1e4840309ea 0x13b428587690e8a) (w 0x204418d80a10f9e 0x16c00c87a9102e 0x1e2446c89251346 0x83c01d884c8143)) (q (w 0xa01dc05b0e92 0x1cf43ae85090aca 0x82410784ed0e9e 0x2242ac84c9041a) (w 0xec06f831b0e32 0x1ba446c801b0142 0x29c0c487210f12 0x3243fa40038162)))) (q (q (q (w 0x50c3d940a18032 0x17f41b740a78f76 0x11e403580d70b32 0x29a409540b1806e) (w 0xf7c1078df108c6 0x16c40888150e8a 0x902064c1890dea 0x37e3a6873d059a)) (q (w 0x141414384110bbd 0x12e46f8812b00ca 0x1bd433a80df041e 0x39e064803b0312) (w 0x50c3c882810e99 0x32401d80e70182 0x1adc05080b10036 0x286001800708fe))) (q (q (w 0x200c06b804101bd 0x13fc33f881b0032 0x222418a83b28083 0x1d4c10783c9007a) (w 0x206c2e480410036 0x219402d88430f82 0xe00380030142 0x118c2f1828702b5)) (q (w 0x141404a80c107d6 0x7d420484ed027e 0x6c46c87251126 0xd4445806b0f12) (w 0x640038003100e 0x3ba001c1b700b6 0x1c640448617041e 0x1c8427f861f0cfe))))) (q (q (q (q (w 0x1d1423f86c30312 0xc9c4494007841e 0x1564003881f10d2 0x13fc30f80030e32) (w 0x11fc36181890e42 0x120c01583f08007 0x16c06b825704e2 0x207c0628162800f)) (q (w 0x106275844c807b 0x1bc06e84eb03c9 0x204440d87451be2 0x1044c6406b80b6) (w 0xec03780dd03ca 0x268c03582cd0e7a 0x2504492839f144a 0x289401e80030f12))) (q (q (w 0xc42001c00300b6 0x2fc001803b8e32 0xf416d889c807b 0xc01d8104807b) (w 0xc0c02a821a8077 0x1a2c0ea8071075e 0x18404580d301ae 0x4140b0803b006a)) (q (w 0x25c001805b007a 0x6e426685588007 0x2044696881a8077 0x149c1ff403d80b6) (w 0xfdc059813b04ca 0x10623c800300b6 0xc00c80510fe9 0x146001851d03b2)))) (q (q (q (w 0x1e5a02ac393117d 0x1e32030c7550f42 0xaca035c7490f42 0x1cf4166849f11c6) (w 0x1840cc806b032e 0x187c32981890cea 0x155a037c05b09fe 0x18ec19b84af003a)) (q (w 0x3b410385a7067e 0x1db439d87810036 0x10c3b987770ec2 0xa6414d8701056a) (w 0x6e42ac803b052a 0x19d439088d90e32 0x16c00c81890f12 0x7600180d10ac6))) (q (q (w 0x6e42ac829b0449 0x66a00ec01d0e32 0x102458a81df078e 0xc6c37188970992) (w 0x10c44786150036 0x236410582070526 0x191c0dc803b124a 0x1f4444085630f12)) (q (w 0x1dfc3ad805b1096 0xc068879d059a 0x9ea01dc01d1046 0x208c3ad803b0402) (w 0xa9a00ec341003a 0x1cf201dc7450e02 0x194c0cb874d09b2 0x664030404389fe)))))))) (q (q (q (q (q (q (w 0x19d401d806b0086 0xfc201dc05b0312 0x50c3bb4043823e 0xbd2035c76d0ee2) (w 0xc92044c47f0d6e 0x150c016801f062e 0x2034277858d09da 0xc0407887d9100a)) (q (w 0x1694282825d031e 0x1ba438285e10bc6 0xa1c33a872111b2 0x6243c4867b03f6) (w 0xb3440185590372 0x1fe400b878700a2 0x643fa87a50ffe 0x3e41f8401f80b6))) (q (q (w 0x7400f806319ea 0xddc1c881d6805b 0x71457d825f0946 0x7ec14381ef0612) (w 0x10c2ac81b901c6 0x16c0168383022a 0x1c641708063006e 0xb600e801f0006)) (q (w 0x15f425184290165 0x9e412f804b00a6 0x7ec1ba83090a3e 0xe4c05d829f0ab2) (w 0xb41c2810d0222 0xc02d82e10e32 0xd0400e801f006e 0xdea016c0af003f)))) (q (q (q (w 0x2dc2f0837904b2 0x30404440378006 0x16c01b828308c6 0x35c0208ab88087) (w 0x72a020c02d003a 0xdc18d806f08c6 0xa1c3a987490e8a 0x1c642ac81b90402)) (q (w 0x1adc01680410036 0x16c00f801d08fe 0x1414037803c8083 0x87425b85a50bbe) (w 0x4fc04480c104fe 0xa1c01b804308c6 0x1c00d87190372 0x7c3c488d90082))) (q (q (w 0x1e016801d00b6 0x1e1c16681e317ed 0xc00c87f5002e 0xc02d8318802f) (w 0x2ae423c84128037 0x5c001801b01ae 0x6dc003c01d000e 0x17c0928054802f)) (q (w 0x7ec1438375078a 0xc38c85590372 0x5c01d800701a2 0x3d4072880c8037) (w 0x1c169401d8f0e 0xec06880030036 0x1fe200dc007036e 0x5c3fe805b003a))))) (q (q (q (q (w 0x5e00c88050fea 0x461c983870021 0x4417d83c500bd 0x1c00b81b7017a) (w 0x922001c0030036 0x80430f81990e9e 0x13fc030817703fa 0x156200bc1b90ab2)) (q (w 0x5c38c80030776 0x1c6400380030032 0x3ca003c5e90007 0x225c44c806d13a6) (w 0x5e0c48711100a 0xa00cc2330005 0x3fc001401b8472 0x7e07d8002803b))) (q (q (w 0xa016c2bd0005 0x3dc00140378586 0xf616280028077 0xa020c08f0005) (w 0x68c0014043847a 0x1460d480028097 0xa029c23b0005 0x69c00140558572)) (q (w 0x1864b4800280b7 0xa031c5670005 0x32ec001406d8686 0x22e121800280df) (w 0xa047c36b0005 0x39bc001409586fa 0x2861c08002812f 0xa057c3890005)))) (q (q (q (w 0x3a2c00140b1933e 0x2de36a80028167 0xa034c0690005 0x18dc00140bb886e) (w 0x1260248002817b 0xa05fc6b50005 0x9f40014045808a 0x3260708002818b)) (q (w 0xa017c02f0005 0x4001403f807e 0x34611380028003 0xa06ec1af0005) (w 0xe4001409d813a 0x9601280028073 0xa06fc1db0005 0x1400140e19cc2))) (q (q (w 0xbc03d80d88007 0xa8409280be800b 0x1ff475187f880f7 0x389c11740d99006) (w 0x37412e851481c7 0x85c14f80be81cf 0x1ee03d804b03de 0xe025800301a1)) (q (w 0xac014806d06a5 0x32403e80c3066a 0x18407287b28057 0xec00f80eb016e) (w 0x34c03b811480db 0xcd401480c281cb 0x27403e80c906a6 0x29e05386868187)))))) (q (q (q (q (q (w 0x3260038037074d 0x3b602280af01c1 0x14403d8bc50229 0x17e058805e80f7) (w 0x7ec058c30d0079 0x23e057808f008a 0x2194437815910cd 0xb7c30b40ef90d2)) (q (w 0x2012078c787101a 0x3a407840d981b2 0x3ce14681ec81d3 0x88a015c09d0055) (w 0x277c00b83311576 0x13fc33f802b0122 0x1eca00bc007013a 0x5f207ac6a90f56))) (q (q (w 0x4540dc80650216 0x3de23f869f0182 0xf040fd835d0989 0x277c04680f70e82) (w 0x11fc35b80dd0122 0x39a046c09d0056 0xc1a01bc0370eae 0x30408a800113be)) (q (w 0x23423180cb0112 0x2440158017006e 0x1a2a00bc09d000e 0xd2c3d986870972) (w 0x102015c06500ee 0x1c0614017802e 0x27464f80ae806f 0x7ec07980e8811b)))) (q (q (q (w 0xce4060836500d6 0x11fc35b8091022a 0xdc00384ff0cfe 0xac061c08d013a) (w 0xdc04e8091011a 0x40c0a187948057 0x1ac06c80ef01c6 0x45419980c1031e)) (q (w 0x1e24374847f0d6e 0x185a046c09d0122 0x13fc33f81030156 0x5f406386fa8197) (w 0x32c05c40c78f2a 0x21c19880c70197 0x2c01a808d00ca 0x1ba423f869f0056))) (q (q (w 0x24401b80070f12 0x22a015c041013a 0x102043c0d105ca 0xd9c043408d8186) (w 0xac06e808d00ee 0x21bc2a68e02810f 0x93c1108147037a 0xeb4137812b1d46)) (q (w 0xa344c9879502fa 0x36423584670206 0x3040c7808900d6 0x1adc04881150666) (w 0x1ba427f866708fe 0x1db2044c09d0f12 0x2c2046c17d0206 0x4c0fd81eb0036))))) (q (q (q (q (w 0x4e06e82f7009e 0xf04085808d123d 0x2c04480650026 0x1a7c0158041010e) (w 0x27401b800708fe 0x5e0648013802e 0xbcc3378363025d 0x1e443d18aba8037)) (q (w 0x23400d802b90de 0x13fc33f847f0d86 0x3ac048822b006f 0x7400b847f0d86) (w 0x4e020809d0026 0x2fa00bc157023d 0x7ec676404f8856 0x18a043c2c70ab2))) (q (q (w 0x2f14068811503de 0x14600980e500a2 0x6e430b829b0155 0x19fc024803d058e) (w 0x14401f801309fe 0x1c413c81f8807f 0x14401f80e1015e 0xa5a01fc01301ca)) (q (w 0x7c01d8017005a 0x226009803f005b 0x7404e800506e5 0x3d448e4005803e) (w 0x23601d801f0166 0x34c03b804d03e1 0x1e2446c8005011a 0x2e22024c049013a)))) (q (q (q (w 0x2240248043031a 0xfc00f803b002e 0x21c01e403f8026 0x4c01f805106fe) (w 0x6400880e08087 0xfc00980e50086 0x66009802d0023 0x63403082531239)) (q (w 0x11fc3618019018a 0x7c01d8017000a 0xfc020801101d6 0x17a008c09d0026) (w 0xb1c0dc808f050e 0x4c008807b007a 0x4407680128033 0x6600980e50032))) (w 0x30406980a71939 0x5b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136349039394862),(1,1121496924006006830),(2,1035941726030880814),(3,219),(6,136903090692231),(8,16644882478),(9,15436529710),(10,80273610948624),(11,824250550828744750),(12,15436300334),(13,12765664862997775507482),(14,1794203),(15,1269899),(16,14161666199),(18,1040449173210423342),(19,100617260679225),(21,175936490913847),(22,6937153602761000611713826629435507),(23,117661637206151),(24,113809789468807),(25,16174997528),(26,16107331696),(27,8043708220888360345626),(28,9150625492140961980462),(29,1269907),(30,103366039781530),(32,114),(34,136901480046743),(35,569507429583138232027809628207),(37,11611234350),(39,75264487744095128357593203),(41,12282388627),(42,1548467),(43,69521204589668203077492890),(44,1761304),(45,11611234443),(46,126458401448087),(47,101167351808046),(48,10402971738),(49,100616455241875),(51,37783101309053563033591825),(52,131951798304880),(53,846820508149536170096906666006),(54,927826744383086699),(55,6936795525814429106327),(56,9597706286),(58,8043748803868984664179),(59,9597673518),(62,13892706350),(63,927820147581829167),(64,96768433111086),(65,61147023404446352143336129904047947810),(66,8389107728),(69,6936795525814429106322),(72,14362787926),(73,8486430115488411803690),(74,1035946124077326383),(75,118209849516179),(76,14430101639),(77,136347495309359),(78,1761326),(79,75264524570040276549542003),(80,1035928529676689455),(82,9187518998432672309395),(84,563016481593057309),(89,136349844815992),(90,616566985868115293249096302707),(91,10402971676),(92,131953609637942),(93,136905372786857),(94,968375087236604039),(95,136901547188390),(101,131953610072124),(108,896338109720951417928390459434),(111,136901480063111),(112,100617327558790),(116,12214255664),(120,175934074699824),(140,199017712181283),(143,91819019944070),(144,94018043199622),(145,98416089710726),(147,1117025214175764622),(149,458800),(150,95117554827398),(164,644071375254192175),(176,127005875298350),(179,1085467576962695215),(180,1035920284480225327),(185,72544035498868365467181078),(186,103372308143959300899389462),(189,16644014137),(190,13825065021),(191,136351656583228),(193,4612194984015327363119),(196,413),(214,94569476735023),(216,8486321992265191776272),(220,491576),(225,1548344),(227,75264524642109967228846195),(228,103915459821614),(231,517972787999858726),(232,1121528813870252205),(233,1121528813870096557),(240,15975704609030874193934),(244,9187564043226314006574),(249,127005002620974),(251,97318323159087),(255,66523607801873),(265,1441182120482643985),(266,101716705247279),(267,98967590625448),(273,136355548913692),(282,103372345032980684209872918),(283,8855419056111653896307),(290,30239724085265),(296,126450682765367),(298,968387733029568659),(304,9187564034978970435768),(306,9187514494833112236232),(308,175929981108279),(312,8043748798918967836787),(341,765703205647949870),(343,3758481425),(344,69823804979453883109933103),(347,9187564043223227007144),(362,132503030833198),(375,1085462629361762350),(389,9187564043226314358990),(390,1548336),(399,1121528812796452979),(406,13873068504864365666332),(413,69823804979453883109654575),(418,792727003308638254),(425,113809789468718),(427,136903225057395),(429,916145150349553544317935140914),(432,9187564044321865908271),(440,1040432130646196270),(454,9187564043226314096687),(455,8486326530504804917295),(460,97318255804463),(461,416),(463,16106618927),(464,75264524642109966758838415),(468,8389001245),(481,9187564043226314358960),(487,1859699),(491,132505044328590),(499,9187460451637516640371),(506,75264487744112722489966707),(508,134704403030131),(512,134705007009907),(521,9187564043225643245683),(536,34760565381070958293868591),(547,74962256293718162583183475),(552,66527433523256),(575,428),(576,26391433527334),(584,4422095196012588364345445438349427),(585,1103481976277581939),(595,1121528812863619241),(598,1121523862913581171),(605,175937967030319),(639,432),(649,72846267115957694573904048),(666,9150666051479267508390),(677,7583760431),(684,491568),(781,463901001410535438),(788,1441220607818981405),(809,3547439),(819,3547447),(821,1121528813870244013),(823,12765664862997775466522),(829,420),(831,3547457),(852,80273610948714),(859,3514711),(865,3514715),(873,132505044304014),(884,3481963),(891,8523413693231168536710),(898,3449203),(920,113809789468811),(945,80273610948632),(961,4612231017210325631005),(964,424),(970,15435874365),(977,119852807692343),(979,819735405792378934),(985,927821796849270862),(991,1121528812863561843),(1155,118209782169742),(1171,3449143),(1178,80273610948732),(1203,824241204979908742),(1225,868413),(1235,127007553347719),(1238,981898531508961418),(1242,12214280208),(1263,16644489273),(1284,3416427),(1287,132505044328583),(1298,16106528815),(1325,16644513965),(1372,136903627784342),(1385,1085494518957400233),(1395,132505044336775),(1397,8486475169637500305608),(1402,15906570445),(1409,8560329705974331457736),(1412,1044962122311327951),(1421,131955691233486),(1456,968374534997622918),(1463,75264524642109967228846280),(1516,114363102224523),(1589,1040455773166624934),(1620,1121528813870399654),(1622,118210855911559),(1642,16175128777),(1652,1117010367546597430),(1677,10334953487),(1689,103916131229846),(1710,100615649910926),(1735,103367622207080622914215958),(1774,8523413693231168536719),(1819,72846304009446391815987376),(1824,1040432681274458250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x38409580770555 0x11fc35b802d050a 0x17c0018017050e 0x6400f803b000a) (w 0x4c00880070082 0x201c134889c8007 0x1d0c1078782800b 0xd12008c80d0ffa)) (q (w 0x2dbc05a806f0146 0xb5417783570742 0x2ec15b81d103a6 0xc02083cf03d2) (w 0x5e01c80408027 0x1ba00cc0030096 0xb603e83530392 0x62433a817f0009))) (q (q (w 0x41358010800b 0x87401a811513be 0xb1c01e808b00de 0x249c29a813f000a) (w 0x4c41e780070cf6 0x6404e80250446 0x5a002c0410006 0x160018005026e)) (q (w 0xc02581f30259 0x5c008c03b003e 0x1312002c003000a 0x2c6c23e85e10802) (w 0x9bc11a87a2802f 0xfe424885e10182 0x1c409682a3002e 0xb1c02a81c90172)))) (q (q (q (w 0xf3c37b813f000e 0x19ec493847f0d6e 0x4400281f3005a 0x9409b81310096) (w 0x1d0a00bc003013a 0x66173820f04d6 0xa3408c80830f01 0x64078812b0056)) (q (w 0xd4065899302fa 0x5c01e808b043a 0x19d437a86e9124e 0x6243c4867b027e) (w 0x139c1e780070dee 0xb40f980050b92 0x9409b804b0022 0x160208003013a))) (q (q (w 0x9ac2828ce908a1 0x70c01e821d1606 0x13fc3338cd513be 0x409b802d079e) (w 0xb54040813f05de 0x4c04e80250096 0xc01281370022 0x60208005013a)) (q (w 0xdc403e83cf1bb9 0x58404e80250096 0x602080030002 0x21bc4528d8f0f01) (w 0x2c240c282b08007 0x4cc256400598d6 0x4605f836102d2 0x1d7a009c2df0305))))) (q (q (q (q (w 0xa343c0877b0c52 0x48c01e40178976 0x1c4d640198242 0xc403c8029004b) (w 0x2d8405280948053 0x3400080d70e62 0xcec2a58172805b 0x1cc406083cf13be)) (q (w 0xbe03a802e8063 0x1d5201ac38d0001 0x8043a487530862 0x1bda01cc0d90126) (w 0x32b4138403f82ce 0x2e003800b01aa 0x27a021cd330079 0x16c5ec821707a6))) (q (q (w 0x178c2498529007a 0x156414382c70bc2 0x11c0d88201055e 0xf3c19d831300ba) (w 0x92023c0cf0002 0xf2012c3d7067a 0x15f41cc81f7039a 0x64100830c8093)) (q (w 0x45200cc001002a 0x19fc00b404b80fe 0x13651284ff01d2 0x2009c4ab0025) (w 0x2143ae4051809a 0xa1c02ac2af0372 0x2bac1ed826100b7 0x59c65487bf04ca)))) (q (q (q (w 0x41e7847900a2 0x1764ef805480a3 0x3c2028c00100a2 0x94200bca25002e) (w 0x26d410080f10c36 0x17e27f867f00aa 0x17c01fc03f002d 0x45427f80650cfe)) (q (w 0x41e7805101b6 0x3c067804a80a3 0x77414680f08097 0x17c035803900aa) (w 0x13fc33f847f0d6e 0xe6048839b1412 0x1fc08a80c1007e 0x1c02584ff0cfe))) (q (q (w 0x41e78051001e 0x1460038236807f 0x144209831f00ad 0x14606b84791572) (w 0x1540f0829b0135 0x12c032805109fe 0x12e02c80d7120e 0x21743a581ff0edd)) (q (w 0x454022803c80a3 0x7942408065031e 0xb1c14380bf027e 0x13fc1cf812b0ca6) (w 0x16c008403d944a 0xf3c01e81c70023 0xa6c3ad40458002 0x1541d482010e76)))))) (q (q (q (q (q (w 0x5ec0c48711065a 0x166028805500af 0x401f804b008a 0x1164023804c807f) (w 0xfc010800108f2 0x8409380308043 0x1400c873100e6 0x8601f83cf0002)) (q (w 0x8406d87310031 0x129c0244021807e 0x2b41e88af507ea 0x2ae41f3825507f6) (w 0x1c02e800f08f2 0xf3c00080cf000a 0x1e52002c021007e 0x3c42ac80250292))) (q (q (w 0x1541c689b50402 0xfc1e78001002e 0x13fc33f8021001e 0x16000805d000a) (w 0x111c52d82151c6d 0x954050809707a2 0x35c016873112ce 0x8600383cf0002)) (q (w 0xf0c3358ad303ed 0x41e7803d0022 0xea400180508023 0x11fc35b8a250446) (w 0xc18986d28007 0x1cc403980c102ea 0x11fc35b80070032 0x14010801100a2)))) (q (q (q (w 0x10a001c001007e 0x57452d82a9035a 0x334031827f071e 0xc00780531aba) (w 0xfc00280210022 0x1600580038002 0xc2c02f8d1b0071 0x1c01483cf009a)) (q (w 0x1400180090002 0x2fa002c00100ba 0x34c08a802300b6 0x1c0058058800f) (w 0xe0008003000a 0x24d2002c04f04fd 0x242003c6a900da 0x3a401b82130066))) (q (q (w 0x15400b89b50402 0x7407584ff0cfe 0xaba004c0030002 0x2e08f8015004e) (w 0x24d403484ab00cd 0x2dc35487b3002a 0x3e01d801f00c2 0xec00f8e410009)) (q (w 0x3c069805b0006 0x1a002c0010006 0x1e001803b003e 0x2152007c1651951) (w 0x2192008c857039e 0x4400d8867039e 0x4fc10e850506b6 0x2fc05e827f095a))))) (q (q (q (q (w 0x1543618705050e 0x37c069847f0cf6 0x1c007801d01d6 0xf3c0018009000a) (w 0x48c00540058002 0xec00f8001000f 0x15c02840098006 0x17402a8287017a)) (q (w 0x4002805d0012 0x91400a40058006 0xec00f87630f4e 0x2601780088017) (w 0x1aa449a801300d1 0x1340068061016e 0x1401d801f0002 0x19bc015400f8006))) (q (q (w 0x7ec361867f01d2 0xd7c048847f09fe 0x283c57380990a26 0x3ac000800b006a) (w 0x140078003003a 0x34003400b879e 0xec00f80010016 0x132003c003000a)) (q (w 0xc00e80010012 0x269c0934001800a 0x2ca004c3d900f2 0x18405b89350152) (w 0xec00f80010012 0x10400380050006 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h79 h80 h95 h96 h97 h112 h117 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4043,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u32 Z1190 32),Z2100,(R u63 Z3266 63)⟩,⟨⟨Z357,Z4149,Z357,Z357⟩,(R Z1391 u123 123),(R Z2273 u76 76),Z3620⟩,⟨(R Z669 u78 78),(R u34 Z1719 34),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),(R Z2911 u128 128),(R (R Z3939 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1239,Z2140,Z3341⟩,⟨⟨(R u65 Z441 65),Z4165,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1429,(R u125 Z2322 125),Z3688⟩,⟨(R u82 (R u65 Z862 65) 82),Z1766,Z2680,Z3873⟩,⟨Z1046,Z1969,Z2958,Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4107,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1282,Z2177,Z3510⟩,⟨Z512,(R u125 Z1492 125),(R u112 (R u80 Z2476 80) 112),Z3738⟩,⟨Z922,(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),(R Z3900 u72 72)⟩,⟨(R u18 Z1094 18),Z2011,Z3007,Z4005⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z4125,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R u82 Z1331 82),(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨Z580,(R (R (R Z1549 u78 78) u96 96) u126 126),(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨Z961,Z1854,(R (R Z2804 u117 117) u126 126),(R Z3920 u76 76)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2064,(R (R Z3120 u123 123) u128 128),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4047,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u32 Z1197 32),(R Z2111 u97 97),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R Z377 u16 16),(R Z4153 u117 117),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u32 Z1395 32),(R Z2297 u61 61),Z3637⟩,⟨(R Z695 u16 16),(R u98 Z1737 98),Z2653,Z3847⟩,⟨(R u82 Z1008 82),(R u34 Z1924 34),Z2922,(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,(R u98 Z2152 98),Z3451⟩,⟨(R u65 Z449 65),(R (R Z1446 u76 76) u96 96),Z2337,Z3704⟩,⟨(R u18 (R Z900 u2 2) 18),Z1778,Z2691,Z3877⟩,⟨Z1063,(R Z1982 u55 55),Z2968,Z3985⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4111,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1290 18),(R Z2193 u59 59),Z3528⟩,⟨Z521,(R u32 Z1501 32),Z2499,Z3757⟩,⟨Z934,(R u34 Z1811 34),Z2756,(R Z3906 u72 72)⟩,⟨(R u82 Z1107 82),Z2021,Z3071,Z4009⟩⟩,⟨⟨⟨Z304,Z4129,Z304,Z304⟩,Z1343,Z2231,Z3589⟩,⟨(R Z591 u16 16),(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2597,Z3806⟩,⟨Z966,Z1872,Z2878,(R Z3924 u76 76)⟩,⟨Z1156,Z2076,(R u127 (R u125 Z3166 125) 127),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4053,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1212,(R Z2116 u97 97),Z3325⟩,⟨⟨(R u1 Z417 1),(R Z4157 u126 126),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1404,(R Z2302 u61 61),Z3658⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2664,Z3858⟩,⟨Z1025,(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61),(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,Z1259,(R u98 Z2160 98),Z3489⟩,⟨Z459,Z1464,(R u112 Z2356 112),Z3718⟩,⟨(R u82 Z906 82),Z1790,Z2696,Z3882⟩,⟨(R Z1075 u117 117),Z1988,Z2977,Z3993⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4116,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1311,Z2198,Z3540⟩,⟨Z554,Z1507,(R (R Z2537 u97 97) u117 117),Z3774⟩,⟨Z938,(R u98 Z1826 98),Z2767,(R Z3911 u72 72)⟩,⟨(R u82 Z1115 82),(R u112 Z2039 112),(R Z3093 u59 59),Z4013⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4141,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1367 u31 31) u59 59),Z2243,Z3596⟩,⟨Z626,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨(R u18 Z971 18),Z1887,(R Z2884 u55 55),(R Z3930 u76 76)⟩,⟨(R Z1176 u95 95),Z2086,Z3197,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4058,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1233 u72 72) u96 96),(R u34 Z2128 34),Z3333⟩,⟨⟨(R u1 Z424 1),(R (R Z4161 u117 117) u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1412 32),(R u125 Z2310 125),Z3682⟩,⟨(R u18 (R u1 Z836 1) 18),Z1753,Z2671,Z3862⟩,⟨Z1038,(R u98 Z1949 98),(R u125 Z2945 125),(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z194,(R Z4101 u126 126),Z194,Z194⟩,Z1267,Z2170,Z3496⟩,⟨Z472,(R u125 Z1480 125),(R u63 Z2396 63),Z3724⟩,⟨(R u82 Z912 82),(R Z1794 u97 97),Z2710,Z3886⟩,⟨(R u18 Z1082 18),(R Z2006 u111 111),Z2991,Z3997⟩⟩,⟨⟨⟨Z249,Z4120,Z249,Z249⟩,(R u82 Z1323 82),(R (R Z2217 u111 111) u123 123),Z3561⟩,⟨Z558,(R u32 Z1513 32),(R u34 (R u18 Z2557 18) 34),Z3789⟩,⟨Z950,(R u98 Z1837 98),Z2779,(R Z3915 u72 72)⟩,⟨Z1129,(R u112 Z2045 112),Z3113,Z4017⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4145,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1381,(R u112 Z2255 112),Z3616⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1668 1) 34),Z2630,Z3828⟩,⟨(R u18 Z983 18),(R (R Z1903 u97 97) u117 117),(R (R Z2906 u119 119) u128 128),(R (R Z3935 u76 76) u117 117)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2093,(R Z3201 u61 61),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4044,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u32 Z1191 32),Z2102,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z360,Z4150,Z360,Z360⟩,(R (R Z1392 u95 95) u123 123),Z2276,Z3632⟩,⟨Z678,(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),Z2912,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1241,(R u98 Z2145 98),Z3395⟩,⟨⟨(R u65 Z443 65),(R Z4166 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1441 u76 76) u96 96),(R Z2324 u111 111),Z3690⟩,⟨(R u82 (R u65 Z864 65) 82),Z1768,Z2681,Z3874⟩,⟨Z1051,Z1971,(R Z2962 u123 123),Z3982⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4108,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1285,Z2181,Z3517⟩,⟨Z515,(R u125 Z1493 125),(R u112 (R u80 Z2479 80) 112),Z3739⟩,⟨Z924,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),(R Z3901 u72 72)⟩,⟨(R u18 Z1095 18),Z2014,(R Z3012 u126 126),Z4006⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),Z4126,(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,(R u82 Z1332 82),Z2223,Z3577⟩,⟨(R Z586 u16 16),(R (R (R Z1550 u78 78) u96 96) u126 126),(R u98 (R u82 Z2586 82) 98),Z3800⟩,⟨Z962,Z1866,Z2859,(R Z3921 u76 76)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2065,(R (R Z3122 u123 123) u128 128),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1199 32),(R Z2112 u97 97),Z3317⟩,⟨⟨(R Z378 u16 16),Z4154,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u32 Z1399 32),(R Z2299 u61 61),Z3639⟩,⟨(R Z697 u16 16),(R u98 Z1739 98),Z2654,Z3848⟩,⟨(R u82 Z1009 82),(R u98 Z1932 98),Z2932,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1251,(R u98 Z2154 98),Z3452⟩,⟨(R u65 Z450 65),Z1447,Z2339,Z3706⟩,⟨(R u82 Z901 82),Z1779,Z2693,Z3879⟩,⟨(R Z1071 u117 117),(R Z1983 u55 55),Z2969,Z3986⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4112,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1297 18),(R Z2194 u59 59),Z3536⟩,⟨Z522,(R u32 Z1502 32),Z2511,Z3763⟩,⟨Z935,(R u34 Z1813 34),Z2757,(R Z3907 u72 72)⟩,⟨(R u82 Z1109 82),Z2027,Z3085,Z4010⟩⟩,⟨⟨⟨Z306,Z4130,Z306,Z306⟩,(R (R Z1363 u31 31) u59 59),Z2232,Z3591⟩,⟨Z618,(R u32 (R Z1628 u31 31) 32),Z2604,Z3808⟩,⟨Z967,Z1874,(R Z2880 u55 55),(R Z3926 u76 76)⟩,⟨Z1158,Z2077,(R (R u125 (R Z3175 u117 117) 125) u126 126),(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1215,Z2117,Z3327⟩,⟨⟨(R u1 Z420 1),(R Z4158 u117 117),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1406 32),Z2307,Z3666⟩,⟨(R u79 Z761 79),Z1746,Z2665,Z3859⟩,⟨Z1027,(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z159,(R Z4093 u117 117),Z159,Z159⟩,Z1262,(R u98 Z2161 98),Z3491⟩,⟨Z460,(R (R Z1469 u31 31) u61 61),(R u112 Z2357 112),Z3719⟩,⟨(R u82 Z907 82),Z1791,Z2697,Z3883⟩,⟨Z1076,Z1991,Z2978,Z3994⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4117,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1316 82),Z2200,Z3543⟩,⟨(R u79 Z555 79),Z1509,(R (R Z2539 u97 97) u117 117),Z3784⟩,⟨Z940,(R u98 Z1827 98),Z2768,(R Z3912 u72 72)⟩,⟨(R u82 Z1120 82),Z2040,(R Z3094 u59 59),Z4014⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4142,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1369,(R u112 Z2250 112),Z3613⟩,⟨Z627,(R u32 (R Z1632 u16 16) 32),(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u18 Z972 18),Z1893,Z2897,(R Z3932 u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2088,(R Z3198 u61 61),(R Z4033 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4059,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1234 u72 72) u96 96),(R u34 Z2132 34),Z3335⟩,⟨⟨(R u1 Z426 1),Z4162,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1413 32),Z2311,Z3683⟩,⟨(R u18 (R u1 Z838 1) 18),Z1763,Z2673,Z3864⟩,⟨Z1039,Z1955,(R u125 Z2955 125),(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4103,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1273,Z2171,Z3498⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R u125 Z1482 125),(R u63 Z2399 63),Z3733⟩,⟨(R u82 Z914 82),(R Z1795 u97 97),Z2719,(R (R Z3895 u72 72) u76 76)⟩,⟨(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),Z2994,Z3998⟩⟩,⟨⟨⟨Z261,Z4121,Z261,Z261⟩,(R u82 Z1325 82),(R Z2218 u111 111),Z3564⟩,⟨(R Z562 u76 76),(R u32 Z1514 32),(R u34 (R u18 Z2560 18) 34),Z3791⟩,⟨Z951,(R u98 Z1839 98),Z2795,(R Z3916 u72 72)⟩,⟨Z1130,(R u112 Z2051 112),Z3117,Z4018⟩⟩,⟨⟨⟨Z345,Z4146,Z345,Z345⟩,(R Z1388 u95 95),Z2257,Z3617⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2641 u119 119) u123 123),Z3829⟩,⟨(R u18 Z985 18),Z1905,(R (R Z2907 u119 119) u128 128),(R Z3936 u76 76)⟩,⟨Z1182,Z2094,(R u63 Z3235 63),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4045 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1192,Z2103,(R u63 Z3269 63)⟩,⟨⟨Z366,(R Z4151 u126 126),Z366,Z366⟩,(R (R Z1393 u95 95) u123 123),Z2277,Z3633⟩,⟨Z689,(R u98 Z1735 98),Z2647,Z3837⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),Z2920,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4064 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1242,(R u98 Z2148 98),Z3434⟩,⟨⟨(R u65 Z446 65),(R Z4167 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1443 u76 76) u96 96),Z2329,Z3697⟩,⟨(R u82 (R u65 Z866 65) 82),Z1770,Z2682,Z3875⟩,⟨Z1052,(R Z1979 u55 55),Z2965,Z3983⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4109 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1286,Z2183,Z3521⟩,⟨Z516,(R Z1494 u95 95),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3741⟩,⟨Z925,(R u34 Z1802 34),Z2753,(R Z3902 u72 72)⟩,⟨Z1100,Z2017,(R Z3016 u126 126),(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z300,Z4127,Z300,Z300⟩,Z1337,Z2226,Z3578⟩,⟨(R Z588 u16 16),(R (R (R Z1552 u78 78) u96 96) u126 126),(R u98 (R u82 Z2587 82) 98),Z3801⟩,⟨Z963,Z1867,Z2872,(R Z3922 u76 76)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2067,(R u127 (R u125 Z3162 125) 127),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4049 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1200 32),(R Z2114 u97 97),Z3318⟩,⟨⟨(R Z379 u16 16),Z4155,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u32 Z1400 32),(R Z2300 u61 61),Z3641⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1740 98),Z2655,Z3849⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,Z1254,(R u98 Z2157 98),Z3458⟩,⟨(R u65 Z452 65),Z1452,Z2348,Z3708⟩,⟨(R u82 Z902 82),Z1780,Z2694,Z3880⟩,⟨(R Z1072 u117 117),(R Z1984 u55 55),Z2971,Z3989⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4113 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1299 18),(R Z2195 u59 59),Z3538⟩,⟨(R u79 Z550 79),(R u32 Z1503 32),Z2512,Z3765⟩,⟨Z936,(R u34 Z1815 34),Z2761,(R Z3908 u72 72)⟩,⟨(R u82 Z1113 82),Z2030,Z3091,Z4011⟩⟩,⟨⟨⟨Z307,Z4131,Z307,Z307⟩,(R (R Z1364 u31 31) u59 59),Z2233,Z3594⟩,⟨Z624,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨Z969,Z1880,(R Z2881 u55 55),(R Z3928 u76 76)⟩,⟨Z1161,Z2080,Z3194,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4055,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1229 u72 72) u96 96),(R u34 Z2122 34),Z3328⟩,⟨⟨(R u1 Z421 1),(R Z4159 u117 117),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1407 32),(R u125 Z2308 125),Z3670⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1751,Z2666,Z3860⟩,⟨Z1032,(R u98 Z1943 98),(R u125 Z2943 125),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z4095,(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,Z1264,(R u98 Z2163 98),Z3493⟩,⟨Z469,(R (R Z1470 u31 31) u61 61),(R (R Z2380 u78 78) u126 126),Z3721⟩,⟨(R u82 Z909 82),Z1792,Z2699,Z3884⟩,⟨(R u18 Z1077 18),Z1997,Z2981,Z3995⟩⟩,⟨⟨⟨Z244,Z4118,Z244,Z244⟩,(R u82 Z1319 82),Z2205,Z3553⟩,⟨(R u79 Z556 79),Z1510,Z2541,Z3786⟩,⟨Z941,(R u98 Z1828 98),Z2769,(R (R Z3913 u72 72) u117 117)⟩,⟨(R u82 Z1121 82),(R u112 Z2042 112),(R Z3096 u59 59),(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z342,(R Z4143 u117 117),Z342,Z342⟩,Z1370,Z2252,Z3614⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),Z2623,Z3826⟩,⟨(R u18 Z974 18),(R (R Z1899 u97 97) u117 117),Z2898,(R Z3933 u76 76)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2089,(R Z3199 u61 61),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4060 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,(R u34 Z2134 34),Z3337⟩,⟨⟨(R u65 Z434 65),Z4163,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1414,(R u125 Z2319 125),Z3684⟩,⟨(R u18 (R u1 Z840 1) 18),Z1764,Z2678,Z3866⟩,⟨Z1043,Z1958,(R u125 Z2956 125),(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4104,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1274,Z2172,Z3500⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),Z1490,(R (R Z2404 u15 15) u48 48),Z3735⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),(R (R Z3896 u72 72) u78 78)⟩,⟨(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),Z2995,Z4003⟩⟩,⟨⟨⟨Z262,Z4122,Z262,Z262⟩,(R u82 Z1328 82),(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨Z569,(R u32 Z1515 32),(R u34 (R u18 Z2561 18) 34),Z3792⟩,⟨Z952,Z1850,(R (R Z2800 u117 117) u126 126),(R (R Z3917 u72 72) u126 126)⟩,⟨Z1132,(R u112 Z2054 112),(R (R Z3118 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4147,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2261 112),Z3618⟩,⟨(R u79 Z659 79),(R u34 Z1714 34),(R (R Z2642 u119 119) u123 123),Z3830⟩,⟨(R u18 Z986 18),(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128),(R Z3937 u76 76)⟩,⟨(R u32 Z1184 32),Z2096,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4046,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u32 Z1196 32),Z2106,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z374 u16 16),(R Z4152 u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1394,Z2281,Z3635⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),Z2652,Z3840⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z2921,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4079,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,(R u98 Z2151 98),Z3439⟩,⟨(R u65 Z447 65),(R (R Z1445 u76 76) u96 96),Z2336,Z3703⟩,⟨(R u18 Z891 18),Z1777,Z2690,Z3876⟩,⟨Z1057,(R Z1981 u55 55),Z2966,Z3984⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4110,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1288,(R Z2191 u59 59),Z3524⟩,⟨Z520,Z1500,Z2488,Z3756⟩,⟨Z926,(R u34 Z1810 34),Z2755,(R Z3904 u72 72)⟩,⟨(R u82 Z1103 82),Z2018,(R Z3017 u126 126),(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z303,(R Z4128 u117 117),Z303,Z303⟩,Z1341,Z2227,Z3579⟩,⟨(R Z590 u16 16),(R u32 Z1617 32),Z2594,Z3803⟩,⟨Z964,Z1868,Z2875,(R Z3923 u76 76)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2070,(R u127 (R u125 Z3163 125) 127),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1202 32),(R Z2115 u97 97),Z3319⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,(R u32 Z1401 32),(R Z2301 u61 61),Z3644⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1742 98),Z2656,Z3854⟩,⟨Z1023,(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),(R Z3950 u78 78)⟩⟩,⟨⟨⟨Z146,Z4088,Z146,Z146⟩,Z1256,(R u98 Z2158 98),Z3488⟩,⟨Z455,Z1455,Z2349,Z3716⟩,⟨(R u82 Z903 82),Z1789,Z2695,Z3881⟩,⟨(R Z1074 u117 117),Z1985,Z2972,Z3991⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4114,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3539⟩,⟨(R u79 Z551 79),(R u32 Z1504 32),Z2513,Z3773⟩,⟨Z937,Z1824,Z2762,(R Z3910 u72 72)⟩,⟨(R u82 Z1114 82),(R Z2032 u48 48),(R Z3092 u59 59),Z4012⟩⟩,⟨⟨⟨Z310,(R Z4132 u126 126),Z310,Z310⟩,(R (R Z1366 u31 31) u59 59),Z2239,Z3595⟩,⟨Z625,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨Z970,Z1882,(R Z2883 u55 55),(R Z3929 u76 76)⟩,⟨Z1167,Z2083,Z3195,Z4031⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,(R (R Z1232 u72 72) u96 96),(R u34 Z2125 34),Z3331⟩,⟨⟨(R u1 Z423 1),(R Z4160 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1411 32),Z2309,Z3680⟩,⟨(R u18 (R u1 Z833 1) 18),Z1752,Z2670,Z3861⟩,⟨Z1037,(R u98 Z1948 98),(R u125 Z2944 125),(R (R Z3956 u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4099,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,Z1265,Z2166,Z3495⟩,⟨Z471,(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3722⟩,⟨(R u82 Z910 82),(R Z1793 u97 97),Z2707,Z3885⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),Z2989,Z3996⟩⟩,⟨⟨⟨Z247,(R Z4119 u117 117),Z247,Z247⟩,(R u82 Z1322 82),Z2211,Z3560⟩,⟨(R u79 Z557 79),(R u32 Z1512 32),(R u34 (R u18 Z2551 18) 34),Z3787⟩,⟨Z948,(R u98 Z1836 98),Z2776,(R Z3914 u72 72)⟩,⟨Z1126,Z2043,Z3111,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z4144 u117 117),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1375,(R u112 Z2254 112),Z3615⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1666 1) 34),Z2624,Z3827⟩,⟨(R u18 Z981 18),(R (R Z1901 u97 97) u117 117),Z2904,(R Z3934 u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2091,(R Z3200 u61 61),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1236,(R u34 Z2137 34),Z3339⟩,⟨⟨(R u65 Z440 65),(R Z4164 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1424,(R u125 Z2321 125),Z3686⟩,⟨(R u82 (R u65 Z859 65) 82),Z1765,Z2679,Z3868⟩,⟨Z1044,Z1960,(R u125 Z2957 125),(R (R Z3960 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4106,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1277,Z2175,Z3505⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R u125 Z1491 125),(R u112 (R u80 Z2474 80) 112),Z3737⟩,⟨Z917,(R Z1798 u97 97),(R (R Z2722 u55 55) u61 61),(R Z3899 u72 72)⟩,⟨(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),Z3001,Z4004⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R Z4123 u126 126),(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R u82 Z1329 82),(R (R Z2221 u111 111) u123 123),Z3574⟩,⟨Z575,(R u32 Z1516 32),(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨Z960,Z1852,(R (R Z2801 u117 117) u126 126),(R (R Z3918 u76 76) u78 78)⟩,⟨Z1135,(R Z2060 u72 72),(R (R Z3119 u123 123) u128 128),Z4022⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4148,(R Z349 u72 72),(R Z349 u72 72)⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2266 112),Z3619⟩,⟨(R u79 Z660 79),(R u34 Z1715 34),(R Z2643 u119 119),Z3832⟩,⟨Z995,(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128),(R Z3938 u76 76)⟩,⟨(R u32 Z1187 32),Z2097,(R u63 Z3265 63),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
