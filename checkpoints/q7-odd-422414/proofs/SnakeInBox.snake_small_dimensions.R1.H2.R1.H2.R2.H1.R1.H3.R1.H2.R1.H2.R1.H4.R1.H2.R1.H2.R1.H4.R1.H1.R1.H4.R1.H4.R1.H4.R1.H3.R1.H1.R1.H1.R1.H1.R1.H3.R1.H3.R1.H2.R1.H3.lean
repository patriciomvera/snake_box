import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2578003 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1876070) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884478223274941366282) (lf 132505178595533) (lf 3408175)) (node (lf 25840603750407) (lf 132503030800529) (lf 990912328639266970) (lf 3359083)) (node (lf 86871553228934) (lf 103366643761306) (lf 1630362445917470794) (lf 119856968712216)) (node (lf 1302673) (lf 7047094345) (lf 16443580633) (lf 11677491246))) (node (node (node (lf 2617434119) (lf 138554572243056) (lf 2617434119) (lf 2617434119)) (lf 3288703019) (lf 1728595) (lf 3391803)) (node (lf 6420178585566483398790) (lf 102816485367955) (lf 139103053766813) (lf 3391859)) (node (lf 50031738724379) (lf 8389107757) (lf 139104396091627) (lf 119857237147676)) (node (lf 1384611) (lf 99739700883462732043010058) (lf 1139544861982818492) (lf 827446))) (node (node (lf 1812062219) (lf 26941189349415) (lf 14295916693) (lf 3342661)) (node (lf 5570224147) (lf 16443220149) (lf 1810649) (lf 3383707)) (node (lf 120407194820755) (lf 175930450837552) (lf 13577380161132188991568) (lf 10604027934)) (node (lf 56628540137479) (lf 7315529805) (lf 3514795) (lf 13825065027))) (node (node (lf 15944059559947) (lf 3288719405) (lf 1777865) (lf 3391835)) (node (lf 1237015) (lf 12416622745) (lf 57731273482279) (lf 119856431841296)) (node (lf 14832345243) (lf 1876169) (lf 1666395641519816754) (lf 13825761358)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 3473695) (lf 119860592590926)))) (node (node (node (node (lf 1597575) (lf 16108003440) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 114912858284177) (lf 3522863)) (node (lf 81605370723237347941498886) (lf 1080961228892078224) (lf 51133398294557) (lf 3506539)) (node (lf 10330573028832560988168) (lf 4094124085) (lf 130307900137643) (lf 128653061865496)) (node (lf 1253521) (lf 13490512009) (lf 14020102025498824900700) (lf 11677769774))) (node (node (lf 13355786375) (lf 7315267629) (lf 7718264915) (lf 3277117)) (node (lf 10035389073414974177288) (lf 3825639475) (lf 14832738461) (lf 3178869)) (node (lf 50029859659787) (lf 95509714816837451367415836) (lf 139104127639725) (lf 128653330300956)) (node (lf 1876137) (lf 120410282221707) (lf 1056893) (lf 16107044918))) (node (node (lf 5033385995) (lf 1360113478899417126) (lf 14832803989) (lf 3440975)) (node (lf 10403111059) (lf 30239992635415) (lf 1859683) (lf 3506559)) (node (lf 120409073868947) (lf 680003) (lf 132507057856721) (lf 131951999451166)) (node (lf 92370185240710) (lf 15906480331) (lf 3375377) (lf 1597541))) (node (node (lf 918828892453707914) (lf 62125695688721) (lf 1794139) (lf 3318163)) (node (lf 2080579607) (lf 33539064487979) (lf 1612345848116068390) (lf 131951059927056)) (node (lf 1288081172555055126) (lf 1026937276964864194) (lf 68727329415253) (lf 835619)) (node (lf 15637881001) (lf 936862535504150670) (lf 3195173) (lf 128656685744206)))) (node (node (node (node (lf 1335443) (lf 15704342630) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 16174948557) (lf 3359031)) (node (lf 113811198713999) (lf 63225878454323) (lf 14832853205) (lf 3342701)) (node (lf 17044376608787) (lf 33539064504349) (lf 129207784521898) (lf 86871887822876)) (node (lf 352291) (lf 8560262142083443769480) (lf 139104664527069) (lf 131953073193006))) (node (node (lf 11208417415) (lf 12684992683) (lf 116562394103954) (lf 3473729)) (node (lf 11879456909) (lf 7852204085) (lf 9298154428528259072156) (lf 3252619)) (node (lf 85232590957988797898440714) (lf 139100905906333) (lf 139104127393965) (lf 10603487262)) (node (lf 1026919682631073954) (lf 129207314768011) (lf 3227907) (lf 113262180548666))) (node (node (lf 11476770955) (lf 97318524510375) (lf 1540282755513466902) (lf 3211601)) (node (lf 14161240211) (lf 1396146124410372118) (lf 827491) (lf 86871082516496)) (node (lf 8043618171440365453450) (lf 1728707) (lf 132506990739664) (lf 11678277678)) (node (lf 7046766631) (lf 15906611405) (lf 3522841) (lf 15704342595))) (node (node (lf 25839664226311) (lf 7583703081) (lf 12765570287405265141786) (lf 3408231)) (node (lf 2080563219) (lf 1414163272303001642) (lf 62129454243881) (lf 86871619387416)) (node (lf 10671579287) (lf 5302181895) (lf 16980549813) (lf 16107044899)) (node (lf 32438747504683) (lf 1712209) (lf 3326245) (lf 14630559834)))) (node (node (node (node (lf 1006706695) (lf 131957099724906) (lf 1006706695) (lf 1006706695)) (lf 8633859947400709554314) (lf 14027399313) (lf 3506487)) (node (lf 96217938911367) (lf 63225610002451) (lf 139103053766869) (lf 3457393)) (node (lf 32437539397651) (lf 68723570860061) (lf 68726792478765) (lf 10469425180)) (node (lf 1400995) (lf 58829979639883) (lf 139104597410012) (lf 548918))) (node (node (lf 13745036271623) (lf 15906250925) (lf 6241853525) (lf 3178821)) (node (lf 1543675923) (lf 16443154611) (lf 778319) (lf 3375485)) (node (lf 120407194837147) (lf 175925887434800) (lf 9298240007367613317292) (lf 102265185058846)) (node (lf 56628540153895) (lf 1679437) (lf 3326211) (lf 128655343566906))) (node (node (lf 13624270987) (lf 96768768688270) (lf 5973385241) (lf 3473751)) (node (lf 29139004497941) (lf 3825655833) (lf 1876195) (lf 9664118800)) (node (lf 10478164998020038606868) (lf 1679555) (lf 1085497268139327664) (lf 12483584058)) (node (lf 7046897705) (lf 43435743043599) (lf 3522845) (lf 933955))) (node (node (lf 43433863553039) (lf 97318524493969) (lf 120960977617098) (lf 3178857)) (node (lf 3691175943) (lf 103916399648939) (lf 16175145129) (lf 10200989720)) (node (lf 10671595673) (lf 113263053914246) (lf 2007257) (lf 16912449571)) (node (lf 58827831894059) (lf 44535523123217) (lf 3244331) (lf 131956025983066))))) (node (node (node (node (node (lf 1138823) (lf 15704342629) (lf 1138823) (lf 1138823)) (lf 90068884532266470469812234) (lf 114912858316945) (lf 3440943)) (node (lf 43432789794823) (lf 797232803100295312) (lf 120410617757850) (lf 3391851)) (node (lf 31337759301653) (lf 846779546229620890) (lf 1630362445917470762) (lf 10201374744)) (node (lf 10537345169) (lf 14027399367) (lf 134155989614776) (lf 13087653934))) (node (node (node (lf 4764917767) (lf 16912449650) (lf 4764917767) (lf 4764917767)) (lf 4094009387) (lf 6107603027) (lf 3440955)) (node (lf 7600770206283894702214) (lf 102266662445218) (lf 16980353237) (lf 3424627)) (node (lf 32437673615379) (lf 8389107741) (lf 132507057873101) (lf 10469810204)) (node (lf 1482915) (lf 120410416455883) (lf 1056863) (lf 1876022))) (node (node (lf 2885804043) (lf 26941189349391) (lf 14832836821) (lf 3244363)) (node (lf 3422773267) (lf 31339772796967) (lf 1810641) (lf 3408255)) (node (lf 102815008776331) (lf 1441222253529727024) (lf 13577380161132188991536) (lf 15369224222)) (node (lf 88858040197222780681601030) (lf 7315628109) (lf 3547567) (lf 13826023502))) (node (node (lf 24740957921293) (lf 3288719401) (lf 14564270233) (lf 3473755)) (node (lf 17044108140563) (lf 12416524441) (lf 57731273252903) (lf 15369109520)) (node (lf 14832607389) (lf 1745101) (lf 1666395641519685682) (lf 14630469667)) (node (lf 11879653513) (lf 114912858300559) (lf 3490079) (lf 13825253454)))) (node (node (node (node (lf 1204363) (lf 933989) (lf 1204363) (lf 1204363)) (lf 129205167038635) (lf 16174948559) (lf 3211569)) (node (lf 96216999387271) (lf 1466419) (lf 68725718605901) (lf 3539307)) (node (lf 12416393367) (lf 4094124077) (lf 129758144512202) (lf 131951596797976)) (node (lf 86871888822416) (lf 14564335817) (lf 14020102025498824900668) (lf 15369355310))) (node (node (lf 10134610055) (lf 4094009357) (lf 6107586579) (lf 3350935)) (node (lf 10035389090457605750796) (lf 4094074931) (lf 16980353181) (lf 3277173)) (node (lf 50031738740763) (lf 139100906021045) (lf 139104396091597) (lf 131951865233436)) (node (lf 1482925) (lf 129207314800843) (lf 1056881) (lf 933942))) (node (node (lf 5033517067) (lf 1360113478899417102) (lf 9003002018649834406036) (lf 3457359)) (node (lf 12013723795) (lf 1396146674501828646) (lf 63229100089443) (lf 3539327)) (node (lf 120409073868939) (lf 811075) (lf 132507057856689) (lf 10604134430)) (node (lf 1384489) (lf 13758980237) (lf 3490065) (lf 1876163))) (node (node (lf 1171471) (lf 3288702993) (lf 12765570287955625001034) (lf 3514795)) (node (lf 1677910023) (lf 33539064487963) (lf 1612345298024710182) (lf 9664610320)) (node (lf 1288081172555055118) (lf 1630279) (lf 68727329415221) (lf 1335398)) (node (lf 15637749897) (lf 114363102478478) (lf 3227941) (lf 131955220676686)))) (node (node (node (node (lf 1597587) (lf 16107044966) (lf 1597587) (lf 1597587)) (lf 129205167022219) (lf 14027432081) (lf 3408183)) (node (lf 96217938911371) (lf 63225475784723) (lf 14832853197) (lf 3285391)) (node (lf 17044376608779) (lf 68723570860085) (lf 1941613) (lf 10469269532)) (node (lf 417827) (lf 1663051) (lf 139104664527037) (lf 11677876270))) (node (node (lf 13355901063) (lf 15906218155) (lf 119860928987282) (lf 3506497)) (node (lf 14027202705) (lf 4094074901) (lf 778331) (lf 3449251)) (node (lf 87421711769747) (lf 851282596235411612) (lf 9298240007368016167116) (lf 10940039198)) (node (lf 1368103) (lf 8043708269824413548682) (lf 3260675) (lf 119859250413626))) (node (node (lf 13624254603) (lf 97318524510351) (lf 1540282755513368598) (lf 3359063)) (node (lf 14161436819) (lf 1515577) (lf 860261) (lf 9663963152)) (node (lf 33537051025421) (lf 1859779) (lf 132506990739632) (lf 442403)) (node (lf 3825606697) (lf 8707854109071898132620) (lf 3244315) (lf 15705071722))) (node (node (lf 43431850270727) (lf 7583703057) (lf 121510733439179) (lf 3424615)) (node (lf 3691175955) (lf 1414163272303001626) (lf 13282128667113555558440) (lf 10200834072)) (node (lf 10671579279) (lf 56630151012359) (lf 16443416757) (lf 16107462768)) (node (lf 58827026571307) (lf 62127843434573) (lf 3162407) (lf 15369715802)))) (node (node (node (node (lf 1543626759) (lf 15704408170) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 132505178546321) (lf 3522871)) (node (lf 113810124955783) (lf 63225878437907) (lf 121510733455517) (lf 3482023)) (node (lf 50029725442067) (lf 4094074909) (lf 68727060930637) (lf 102265050841116)) (node (lf 1466531) (lf 50033081278475) (lf 139104597409980) (lf 1597494))) (node (node (lf 40133852274697) (lf 15906349229) (lf 14564368595) (lf 3195205)) (node (lf 1812111379) (lf 12685090997) (lf 778271) (lf 3391869)) (node (lf 102814874558611) (lf 1441222253529727024) (lf 1974385) (lf 13087522846)) (node (lf 30239724199943) (lf 5436448843) (lf 3350935) (lf 131953878499386))) (node (node (lf 11476885643) (lf 96768768655502) (lf 5973286937) (lf 3490135)) (node (lf 46731190542357) (lf 3825639449) (lf 1908965) (lf 102264245534736)) (node (lf 10478164998020038606860) (lf 1745091) (lf 64329148424243) (lf 1597475)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 3359007) (lf 1597554))) (node (node (lf 25840603750411) (lf 132503030849705) (lf 990912328639266970) (lf 3211625)) (node (lf 86871620378770) (lf 103916399583387) (lf 15638012073) (lf 102264782405656)) (node (lf 1302685) (lf 1646665) (lf 1908953) (lf 16912769148)) (node (lf 58827026554891) (lf 62127843434513) (lf 3309867) (lf 14630666330))))) (node (node (node (node (node (lf 1204359) (lf 15705350250) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 14027448521) (lf 3457327)) (node (lf 43433863536647) (lf 1080961229026328720) (lf 1810525) (lf 3441003)) (node (lf 31337759301641) (lf 102816283967642) (lf 1630362445917274154) (lf 15369175064)) (node (lf 1286297) (lf 14564270279) (lf 2072701) (lf 113261375242286))) (node (node (lf 9597689991) (lf 7315234859) (lf 7718215763) (lf 3506491)) (node (lf 7600842263877932630150) (lf 98968060313746) (lf 14832803997) (lf 3473779)) (node (lf 50029859659795) (lf 68723570810909) (lf 132507057873069) (lf 15369207836)) (node (lf 1417385) (lf 129206509478091) (lf 25636634718) (lf 835638))) (node (node (lf 5033287691) (lf 26941189316623) (lf 16443449557) (lf 3342667)) (node (lf 10134659219) (lf 31339772796951) (lf 1777873) (lf 3441023)) (node (lf 120407194820747) (lf 581699) (lf 13577380161132188794928) (lf 10604036126)) (node (lf 88859811084653856798556166) (lf 14027432139) (lf 3383707) (lf 14630469699))) (node (node (lf 774704907479523466) (lf 3288719377) (lf 1777817) (lf 3490139)) (node (lf 1677910035) (lf 101716906541208) (lf 1612345848116297798) (lf 9664512016)) (node (lf 1302559) (lf 1876173) (lf 1666395090623021106) (lf 14631067738)) (node (lf 15637815465) (lf 113813078204559) (lf 3522847) (lf 15369617486)))) (node (node (node (node (lf 1335435) (lf 1876082) (lf 1335435) (lf 1335435)) (lf 102816082649227) (lf 14027448465) (lf 3277107)) (node (lf 96217938927759) (lf 32439284441139) (lf 51133398229021) (lf 3178861)) (node (lf 7969822186296669536392) (lf 4094124061) (lf 129758144512170) (lf 10201481240)) (node (lf 1335331) (lf 15638077641) (lf 14020102025498824769596) (lf 11677777966))) (node (node (lf 11208351879) (lf 7315365933) (lf 7718199315) (lf 3375425)) (node (lf 11879456911) (lf 7852171315) (lf 139103053717661) (lf 3309941)) (node (lf 50031738707987) (lf 139100906021037) (lf 139104396091565) (lf 10469916700)) (node (lf 1876141) (lf 120410416439435) (lf 3162371) (lf 16912449590))) (node (node (lf 9597722763) (lf 1360113478899384334) (lf 5570617367) (lf 3490127)) (node (lf 14161207443) (lf 1396146674501828630) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 6862900449933387776138) (lf 1630403) (lf 132507057660081) (lf 138549069316126)) (node (lf 3288670247) (lf 14832771277) (lf 3522833) (lf 835651))) (node (node (lf 17043571204107) (lf 7583703085) (lf 12765570287955625000986) (lf 3162467)) (node (lf 3691192343) (lf 32439015923739) (lf 1908841) (lf 138548129792016)) (node (lf 1288081172555022350) (lf 5302198343) (lf 13724936101521842143284) (lf 15704342563)) (node (lf 8560118009301034123400) (lf 114363102445710) (lf 3260709) (lf 13825359950)))) (node (node (node (node (lf 873787397950750854) (lf 933990) (lf 873787397950750854) (lf 873787397950750854)) (lf 6862972516324592599178) (lf 132505178579089) (lf 3424567)) (node (lf 113810124955787) (lf 32439284424723) (lf 16980353243) (lf 3375473)) (node (lf 32437673631771) (lf 33539064438813) (lf 68727060930667) (lf 10940022812)) (node (lf 811043) (lf 50033081294923) (lf 139104664395965) (lf 138550143057966))) (node (node (lf 13356032135) (lf 12685025453) (lf 1744981) (lf 3522881)) (node (lf 7674638247921714299016) (lf 12416622771) (lf 6376087631) (lf 3187075)) (node (lf 87421711769739) (lf 1135011022027194524) (lf 8855504637150434525356) (lf 95668115193886)) (node (lf 30239724216359) (lf 8634004080183119200394) (lf 3285391) (lf 12483076154))) (node (node (lf 10403045515) (lf 792729753094504590) (lf 1540282755110715414) (lf 3408215)) (node (lf 7748434236364146507923) (lf 3825655861) (lf 893029) (lf 10939924496)) (node (lf 51129237069837) (lf 11953940565911115726914) (lf 132506990543024) (lf 1335350)) (node (lf 3288670217) (lf 1695823) (lf 3375389) (lf 16107044931))) (node (node (lf 25840603766799) (lf 91882494582086001678942224) (lf 121510733373595) (lf 3457383)) (node (lf 30238650327047) (lf 1414163272302936090) (lf 13282160193960214593576) (lf 10939990040)) (node (lf 10671546511) (lf 113812943986823) (lf 1135041811574325428) (lf 933923)) (node (lf 58827831877675) (lf 44535523155985) (lf 3309863) (lf 14630568026)))) (node (node (node (node (lf 2617368583) (lf 138554169589866) (lf 2617368583) (lf 2617368583)) (lf 8633913991695749628042) (lf 16174948497) (lf 3309881)) (node (lf 113811198697607) (lf 92484965266054652776169490) (lf 139103053766861) (lf 3539313)) (node (lf 32437539397643) (lf 8389107765) (lf 68727060930605) (lf 13087506460)) (node (lf 1859747) (lf 58829174300683) (lf 139104597278908) (lf 13825065014))) (node (node (lf 110511187435657) (lf 8707709976289488486540) (lf 14832804051) (lf 3227973)) (node (lf 1812127763) (lf 16443187381) (lf 6375989279) (lf 3416479)) (node (lf 120409073885339) (lf 175930450870328) (lf 62129722695729) (lf 113260301500446)) (node (lf 56628540203047) (lf 6241755211) (lf 3449251) (lf 12483182650))) (node (node (lf 13624369291) (lf 96218677297294) (lf 1777877) (lf 3539287)) (node (lf 86321931657363) (lf 3825541145) (lf 1941733) (lf 13087408144)) (node (lf 10537361549) (lf 1679561) (lf 63228563054643) (lf 1597603)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 3408159) (lf 16912449603))) (node (node (lf 43432789794827) (lf 132503030849681) (lf 120960977617050) (lf 3309929)) (node (lf 83573018345606) (lf 103366643826858) (lf 1080992018976014504) (lf 13087473688)) (node (lf 10671562897) (lf 7047028807) (lf 1908921) (lf 11677384750)) (node (lf 58827831861259) (lf 12396716465226540220488) (lf 3326251) (lf 138553095848026))))) (node (node (node (node (node (lf 1335431) (lf 16107044965) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 132505178595529) (lf 3506479)) (node (lf 43433863667727) (lf 1080961229026295952) (lf 68725718605909) (lf 3457387)) (node (lf 10330573028832560988180) (lf 1548349) (lf 1630361895557480490) (lf 10201382936)) (node (lf 1286289) (lf 15638012103) (lf 68727329366109) (lf 119858445107246))) (node (node (lf 11208302727) (lf 4094042157) (lf 63227623530515) (lf 3522875)) (node (lf 10035244958226898321416) (lf 1482805) (lf 16980353229) (lf 3506547)) (node (lf 32437673615371) (lf 68723570745373) (lf 139104127639757) (lf 10469818396)) (node (lf 1482921) (lf 129207314784459) (lf 8658067569) (lf 15704342582))) (node (node (lf 2885902347) (lf 25841409253391) (lf 16443482325) (lf 3408207)) (node (lf 12013707411) (lf 31339772698647) (lf 14765719760) (lf 3473791)) (node (lf 120409073901723) (lf 614467) (lf 13577380161131920359472) (lf 128653464518686)) (node (lf 96218610196615) (lf 14832738507) (lf 3244303) (lf 14631329882))) (node (node (lf 918820095555379338) (lf 7583703087) (lf 14564270233) (lf 3539291)) (node (lf 30238650343447) (lf 1531963) (lf 1612345848116297766) (lf 128652524994576)) (node (lf 17044242358287) (lf 1876181) (lf 2007157) (lf 1335397)) (node (lf 12416524425) (lf 114363102478534) (lf 3178789) (lf 13825261646)))) (node (node (node (node (lf 1597579) (lf 16913309820) (lf 1597579) (lf 1597579)) (lf 129205167055019) (lf 132505178595473) (lf 3309875)) (node (lf 113810124972175) (lf 63225610018867) (lf 68725718605853) (lf 3244397)) (node (lf 1269787) (lf 8389107771) (lf 129758144315562) (lf 138548666662936)) (node (lf 319523) (lf 15638143177) (lf 14020102025498287898684) (lf 128654538260526))) (node (node (lf 13355835527) (lf 11879686315) (lf 120410819158163) (lf 3408193)) (node (lf 14026940559) (lf 4094107701) (lf 139103053652125) (lf 3342709)) (node (lf 50031738707979) (lf 139100906021021) (lf 132507057627309) (lf 138548935098396)) (node (lf 1876149) (lf 129206509461643) (lf 3187075) (lf 13087752250))) (node (node (lf 10403029131) (lf 1360112928808026126) (lf 1540282755513466950) (lf 3539279)) (node (lf 12013756563) (lf 1396146674501730326) (lf 125359560868002) (lf 85771570872336)) (node (lf 8043492070650799079562) (lf 1663171) (lf 132506789224625) (lf 11677319203)) (node (lf 3825541159) (lf 15906513101) (lf 3375385) (lf 1597542))) (node (node (lf 43431850270731) (lf 3288670225) (lf 12765570287955624935450) (lf 3359079)) (node (lf 30238650327059) (lf 11584825526706189451290) (lf 62129454243913) (lf 85772107743256)) (node (lf 10551960965571011592206) (lf 6912860231) (lf 16980549845) (lf 15704809578)) (node (lf 1400875) (lf 113813011087502) (lf 3309861) (lf 138552290541646)))) (node (node (node (node (lf 1105927) (lf 16912449638) (lf 1105927) (lf 1105927)) (lf 8633913991695816810658) (lf 16174948553) (lf 3473719)) (node (lf 113811198697611) (lf 63225878470707) (lf 14832853149) (lf 3408241)) (node (lf 50029859676187) (lf 68723570860077) (lf 68726792478797) (lf 95667980976156)) (node (lf 1368227) (lf 58829174317131) (lf 139104127525053) (lf 12482723894))) (node (node (lf 7305658333200028598407) (lf 11879686285) (lf 7852433491) (lf 3547567)) (node (lf 1204243) (lf 12685058227) (lf 6376087583) (lf 3219847)) (node (lf 102815008792731) (lf 4094107697) (lf 9298226494919463764140) (lf 10603642910)) (node (lf 56628003282983) (lf 8634058123378647646346) (lf 3293443) (lf 12483084346))) (node (node (lf 11476787339) (lf 96768768688294) (lf 1777753) (lf 3424599)) (node (lf 15944596496403) (lf 3825655849) (lf 958565) (lf 95667175669776)) (node (lf 10478020865789331144716) (lf 1646787) (lf 132506722107568) (lf 12482723875)) (node (lf 7046832169) (lf 44535523139655) (lf 3490077) (lf 16107724912))) (node (node (lf 43432789811215) (lf 132503030849709) (lf 120410684874907) (lf 3506535)) (node (lf 3691241495) (lf 1414162721943142426) (lf 16175145161) (lf 95667712540696)) (node (lf 87421510402190) (lf 109964519030918) (lf 2007273) (lf 1335410)) (node (lf 32438747488267) (lf 62127843434569) (lf 3162411) (lf 128657491050586)))) (node (node (node (node (lf 4764852231) (lf 16107061360) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 8855378520966094717072) (lf 3359035)) (node (lf 113811198828687) (lf 92487031319405306755432466) (lf 121510733389981) (lf 3359091)) (node (lf 50029725442059) (lf 4094009373) (lf 110016824881924623227781164) (lf 113260167282716)) (node (lf 10773348927599370633250) (lf 58829979607051) (lf 139104060407996) (lf 14630469686))) (node (node (lf 756688309946753158) (lf 1433647) (lf 16443416787) (lf 3293509)) (node (lf 3422740499) (lf 12685058197) (lf 14832836817) (lf 3359103)) (node (lf 102815008776339) (lf 175930450870320) (lf 62129722499121) (lf 119857371365406)) (node (lf 56628003266567) (lf 7315497035) (lf 3482023) (lf 138550948364346))) (node (node (lf 13624500363) (lf 1450033) (lf 14564368537) (lf 3359067)) (node (lf 810733705035423890) (lf 11511025036863824265240) (lf 2007269) (lf 113259361976336)) (node (lf 12684861595) (lf 1745097) (lf 1666395641519816786) (lf 13825064995)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 3440927) (lf 16913031292))) (node (node (lf 43433863536651) (lf 132503030833297) (lf 120960977551514) (lf 3342697)) (node (lf 86871620378758) (lf 103366643826842) (lf 1925227) (lf 113259898847256)) (node (lf 1302681) (lf 5973352521) (lf 1777849) (lf 102266258800686)) (node (lf 90067113590792198824411146) (lf 14027448525) (lf 3359023) (lf 835685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209613982670dad 0xfaa413c38b06d1 0x1392414c3ef0706 0x1b04337482b86d6) (w 0x18b436085da8cdf 0x20b6360862c8bb7 0x5a22edc5db067d 0x32417f482f8256)) (q (w 0x20c620183ea8193 0x18ca419c5c30c69 0x20d62f183410b82 0x17fa41bc2730681) (w 0x1b242d248398d82 0x20f62f185c11077 0x1afc2d2483f82da 0x1b0430f46bf8b8a))) (q (q (w 0x18fc33485ee9083 0x19d2421c355033e 0x211627586758b7e 0x11e22ffc82d0bfd) (w 0xd4c28548478756 0xf144134849869e 0xda2426c3ed1097 0x1792201c4030812)) (q (w 0x19ac2e544098b86 0x1796107825c8b97 0xd02427c1bd0491 0xc34395485184ce) (w 0x2156095816a90a7 0x92a426c84d07dd 0x10341f6485783f2 0xcee187833a90b3)))) (q (q (q (w 0x216e11882330b35 0x1542420c8410c59 0xeac394485d8a42 0x93242fc7210e3e) (w 0x1784430c5bf0c0a 0x1484285486382da 0x192e34d864a90cb 0x1932433c4650b05)) (q (w 0x16f430a48698cd6 0x1aec35e862e8b7b 0x1cfa435c33f0c2b 0x1b0432f486d8966) (w 0x21be2e086248cbf 0x1774438c6bd0c41 0x21be437866490e7 0x1d963e387650029))) (q (q (w 0x5243ac65f0d71 0x5243bc77b0fbe 0xda23acc7af0eb2 0x169243cc493080a) (w 0x128c1b446c58d8a 0xe8c23f487b894e 0xf7c39e487d893a 0x1e1c04f87e090ff)) (q (w 0x220e2df86049103 0xda2430c8610c61 0x12ec3a6488587fe 0x222625d873c910f) (w 0x222e00780130299 0x1e7a444c4b91111 0x12cc3f9488d8966 0xd3c1a88478911f))))) (q (q (q (q (w 0x224e36086109123 0x225e16788958c5a 0x178c16785c10c31 0x137426f85989133) (w 0x195e35986569137 0x227e229889d8bbe 0x177a329c6c10ca5 0x170c34e48a18b7a)) (q (w 0x18b231ac6350a8e 0x229619f88a38d7e 0x1d563cd87550029 0x1694302869b0d8d) (w 0x1822454c24d114f 0x195c32446098b86 0x127624e83689157 0x178a456c6bd0d75))) (q (q (w 0x27c0bb45e38b82 0x22c604f8258915f 0x17b414f85b50c19 0x22ce31c83548b6b) (w 0x22d626e84df0b35 0x1dee407877b0361 0x16ee0cf85bb0be1 0x5da2f8c0cd08f9)) (q (w 0x4fc3b248b7828e 0x5da45cc1470286 0x143a45dc1430126 0xa2c17f48bd841e) (w 0x2186430833e917f 0x21ea460c49508f9 0x1af433048c3882e 0x1d22463c655118b)))) (q (q (q (w 0x230e3a1874d1186 0xf7c464c64b0bc1 0x2336214873e9197 0x13a4467c6750cb1) (w 0x234e44b833891a3 0x1fac46ac8cb02d9 0x23543c248d78e92 0x5b443f48d58e6a)) (q (w 0x16fc2e085e10c9a 0x1cd22e0c6050c0e 0xd341bb46058976 0x21fe25d87428c9b) (w 0x1cd444fc89f02d9 0x236e359864891b3 0x1cea436c4bb10d9 0x10a43fa48dd8976))) (q (q (w 0x1cba470c81511bf 0x2292471c30f061a 0xc3439348e58646 0xc343de48e78f6e) (w 0xc8c3ca48e98e5a 0x20d40b648eb8e2e 0x1d443c18014906b 0x1f0c3b080148ea3)) (q (w 0x23b626587468ec3 0x45439348ef8e96 0x1b22478c7b70e8a 0xe3c2ab46c98cd6) (w 0x16fc34c48f38716 0x8c411d850e91eb 0x23e6360868091ef 0x1a8a47dc2650681)))))) (q (q (q (q (q (w 0x23f631186a38d66 0x1a0234fc6c10d3d 0xa0a340c33d105a 0x58c19a46c183c2) (w 0x163430a833c905b 0x1e7c0de87f491ff 0x140447c86b89203 0x241635e86129207)) (q (w 0xbfa483c4dd0a6d 0xcf2484c2b50576 0x8c410c490b8c5a 0x16b2486c2ff060a) (w 0x42f3890f8d6a 0x7cc0fd8911833e 0x1a8635e86a09227 0x23ea48ac1f9049d))) (q (q (w 0x17fc19f49178c5a 0x99418785ff8496 0x248cc1f90b46 0x19322d6c5af0b5a) (w 0x2c07e45af8706 0x22b434b491b8006 0x247648d81768d2f 0x5da48fc03307d9)) (q (w 0x24722f8c1410be2 0x16bc1f54921828a 0x171448545af87de 0x86a485c2cf0c22) (w 0x248e12e825b045e 0x24960cb819904b9 0x210417a49239246 0x249e0a3847c9083)))) (q (q (q (w 0xda2494c1bd059d 0x170c313492b880e 0x189e07081768b87 0x133a496c1bd09d5) (w 0x1442497c19d09b2 0xbd2498c05b00ba 0x171412e861f03de 0x24ce1d583ee8c3f)) (q (w 0x24d602b80590a21 0x18c249bc5210a19 0x159c2cc45bf8b7e 0x24ee01a825a9273) (w 0x1a6249ec20f04b1 0x18b41a045bf8b7e 0x24fe29085988d33 0xb3224ec4990939))) (q (q (w 0x16724a0c33d112a 0x144c49c49438572 0x1a0428049458abe 0x12142b3859c8d03) (w 0x25260a4847c928f 0x16624a5c69b0d0d 0x9624a6c59f0582 0x9624a7c2330472)) (q (w 0x167c4a8c231046a 0x76c12c494f929e 0x76c01881c892a7 0x9724aac25904ba) (w 0xbca4abc92300b6 0x24943a84959852e 0x1af4341495b802a 0x10c24aec6130d07))))) (q (q (q (q (w 0x101c1f6495f887e 0x258e2a6853492c3 0x259618385130b3d 0x120a4b3c5c305e1) (w 0x13924b4c34f06a2 0x124443c496b89da 0x25b620584c690f3 0x27c3a8496f892a)) (q (w 0xeac24149718136 0xc140cc890c92e7 0x20de2d18836921b 0x25d63c882650dd1) (w 0x25d24bbc23f04ce 0x14542c74975904a 0x26c018817692f3 0x25f628a854492f7))) (q (q (w 0x11fa359c6b30ce5 0x1541f5497f8926 0x260e24983689303 0xda24c2c49308f1) (w 0x27c1f549878886 0x262e1e3847c9313 0xda24c6c1ab0511 0x2414330498f88c2)) (q (w 0x26462488982920b 0xa1614381a50509 0x1402143c28b0609 0x240c2c74945928a) (w 0x252c28249038b46 0x221620288849327 0xf9a4cac09f07dd 0x1bd400a49978816)))) (q (q (q (w 0x243c31c46f58dfa 0xe431cc3550002 0x36c06b80398076 0x244201dc1070212) (w 0x5206dc28d052a 0x105c1b441a18342 0x12e425987e0921f 0x266e25c87e49333)) (q (w 0x16624cec25f0ab1 0x12e43e14445888a 0x268625c87e8933f 0x1e124d1c4b90dbd) (w 0x12e43f549a58972 0x26a625987b2934f 0xa5c40a81bd0f25 0x171430882cd059e))) (q (q (w 0x17162d183410c5a 0x1e1a308c4b30fe9 0x12cc38049ab8966 0x1df416c86f6935b) (w 0xb640de8706935f 0x26c616682d1135e 0xf9a4d9c4b30ff1 0x12542ce49b58756)) (q (w 0xb3444a8340936f 0x26ee03a86d89373 0x16d40cf49bd8efa 0x262e4c584828b6b) (w 0x26fe25d80e902d1 0x1b0a4e0c6bd0bb9 0x169423589c3918a 0x11b448282cc938b))))))) (q (q (q (q (q (q (w 0x18e2482c429052e 0xed21cac3950736 0x271e23e847900ba 0x272616688a102d9) (w 0x272e2d483230679 0xbfa29bc3d10a6d 0xbb42b249cd828e 0x145428042ed8a0e)) (q (w 0x19864e08660939f 0x108e21584230c71 0x117e231845f06d1 0x243a231c45d131d) (w 0x45c237490f8822 0x8e429b498f8732 0x198a4e0c5570aa2 0x11ac343c6870d36))) (q (q (w 0xb0417e469b8a0e 0x4540b449d18572 0x254e4a9825c93a7 0x1a9a4c0c05d1301) (w 0x2756332855f0cd6 0x275e1d285270a15 0x20fa41ec83d02d1 0x228416649d980ee)) (q (w 0x114444e816c9143 0x1694364865a93b7 0x277636185a48d93 0x1aee35d86bd0d85) (w 0x163a320c64106a9 0x1b1c2d246c38c2a 0x277e07b816c8d8f 0x196a4f0c17f0ded)))) (q (q (q (w 0x1aec2c7465b8cd6 0x5fc07e46bb8b4a 0x278607689e093c7 0x1cd403b80f711a9) (w 0x6240bf83f10dae 0x1b2a46ac785098e 0x27962d282f70b86 0x1b2c30dc6370c35)) (q (w 0xf9a4f3c5a5059a 0xbca4f4c3eb005e 0x102c4f449eb8632 0x1af635e89dc93db) (w 0xdda4f7c08f0e69 0x5a21bbc3e713d2 0xf3c26349f181ee 0x27d61b489f387a2))) (q (q (w 0x188231ec63d06a9 0x1af617a86218d7a 0xdda4fbc39306ed 0xda444289f9874a) (w 0x27864f0873493f7 0x1bda4c2c3a71309 0x115c232845301d2 0x18fe31f835493fb)) (q (w 0x139427581d109e9 0x1996335866493ff 0xb32500c14b0905 0x18841794a0381ee) (w 0x142c02f83b28c43 0x236c3394a058a1a 0x236e25185988ce7 0x270e2d289c308d9))))) (q (q (q (q (w 0x5aa503c36f07b5 0xb641a04a0980ee 0x1dc465816a9417 0x24be1a9892e9197) (w 0xde22bac4df0ae9 0x66c1524379869a 0x8560cc8214854b 0x86a10bc199042d)) (q (w 0x66410c421b8332 0xece1a783b28433 0x10ca218c3510861 0x65c0e4443386a2) (w 0xa8e0cd82a28393 0xeda10ec1990439 0x137429a43b7869e 0xed61a783b48a6b))) (q (q (w 0x13f2425c34f1095 0x137429c44fd89b6 0x14ce26e85328a73 0x257a4b8c09512e1) (w 0x674267495f86a2 0x8060c88200833b 0x80a1d0c3470741 0x134c27942038322)) (q (w 0x13ce26984f4899f 0xa7a27ac4d70ad9 0x64c14e429f8326 0x70e0c781c2853b) (w 0x7fa28fc4d50a3d 0x63c0e241ff8322 0x13360ca84cc838b 0x20ba2b6c4dd12c5)))) (q (q (q (w 0x1cec461482f896e 0x249649289549187 0x244a490c0951241 0xd1c1ca49138322) (w 0x108e1a48422872b 0x2392465c4bd1195 0x12ec4fe48e58b52 0x236630288d892ab)) (q (w 0x22dbc5b70001 0x16c400045b98b72 0x62d980008b63 0x67a2d9c5e7033d) (w 0x17ac0cf45e78bd2 0x17ae2f6819e8bd3 0xd520cfc5ef033d 0x1b2c2d243558c76))) (q (q (w 0x175e33585d68b4b 0x17422e6c6370b99 0x18dc2ec45d18c6e 0x17b635a866c8bb3) (w 0x17da2f7c6b50be5 0x1adc2f345f38d6a 0xd5635b83548bcf 0x17a22d8c6b10b61)) (q (w 0x1ac431e45e98d62 0x634980008bef 0x16da2f5c6930bd5 0x19a431f45b78cd2) (w 0x17f631585fc8c6f 0x522dcc62b0b71 0x68c00a4197832e 0x6360c680148347)))))) (q (q (q (q (q (w 0x520ccc1990029 0x1d9c00a419b8336 0x18ee39980148c57 0x5231ec76b0029) (w 0x1dcc00a463f8eee 0x19ae38a80148cd3 0x52336c76f0029 0x1c0d840158daa)) (q (w 0x3600681b0800f 0x6c2008c0110361 0xd2c26641b18eba 0xd4c0ce44cd89a2) (w 0x6363ad818c833b 0x6c2315c7c90c55 0xf3c2b641b18f96 0x18ee39d863a8adb))) (q (q (w 0x18fa31ec7cf0c79 0x1f5c334463f8fb6 0x19ae38e866a8cd3 0x52336c7d30cd9) (w 0x16a419d40158dba 0x1a4e25d89f08677 0x1392358c4b31209 0xdac1f346b5919e)) (q (w 0x11540b383e08d6f 0x231432b864b08e2 0x1b2e4ee86c50d8e 0x191a36ac399140d) (w 0x4844f54715918a 0x34003819a8e67 0x1d9e186833c8ebb 0x15523b5c3991389)))) (q (q (q (w 0x16c10c476f87a2 0x2c068890c8ee7 0x1f2e2db860e8eef 0xf82467c3a306ed) (w 0x45c34948ab9156 0x258e4638470920b 0xeda4e2c16b0e69 0x27ae1f683e700b2)) (q (w 0x15442ab8239120d 0x273c4a586c693e3 0x14d24fec78f0f22 0x1512503c59d0476) (w 0x28361f8840d104a 0xcfa507c3210b75 0x284e4128a1191d6 0x4842c7887508dd))) (q (q (w 0x18e243ac319091e 0x263a50ac37106da 0x228c1a04a17891e 0x1b0e361833e9433) (w 0x286250dc0570431 0x1c3a849af935e 0x5423a8c00d0022 0x45c4df4a19800a)) (q (w 0x1e4428a86ba943b 0x3a446c46bb8f1e 0x28864ba88a4943f 0x2882508c1851421) (w 0x288e0c0817b11d6 0x28962af86a30c91 0x289e039837307bd 0x272a514c71508d5))))) (q (q (q (q (w 0xb644e546158c2a 0x45c39a817f0dee 0x1afc462862d08da 0x12143be842913ba) (w 0x129438b84a30f2a 0x1e2c1b484910f0e 0x12444d587930f06 0x28ae3c1878b06d2)) (q (w 0x139423586650ced 0xcf2516c39906de 0x144c2aa4a2f9146 0x22b412f858f1463) (w 0x28ce47589dd11ca 0x164001864d07d9 0xddc51bc3b7146b 0x1ccc2ad846c9473))) (q (q (w 0x144c285455b8b1a 0x28ee18388a48e67 0x14e251ec32f0b39 0x142c2888a3f8466) (w 0xcfc4b28a0c9483 0x209435f862d0d2a 0xb40cb4a43881a 0x18de31b867c948b)) (q (w 0x1962523c5b90cfd 0x113c2808a499296 0x10a41cc836f0996 0x29361d5847e9497) (w 0xfba527c14708fd 0x146c4214a5180d6 0x3a441f451b8a3a 0x195c07684548a3b)))) (q (q (q (w 0x235421486c50dee 0x1e143c6877d06de 0x1e2c1b4845d1456 0x294e3c987870f06) (w 0x15bc503ca070b31 0x290c50889ae94ab 0x103435f862d104a 0x294c4b684c70f22)) (q (w 0x1e2c1b4845d1456 0x43c23e4a118f06 0x294e2b785989487 0x295e210839308f1) (w 0x195c434845507b6 0x1bdc07686c51076 0xfc43c2836f11aa 0x1df43c6845d098e))) (q (q (w 0x29661d58a4091ab 0x29643c785151419 0x1e442c286bf0d2a 0x24c417d8214941b) (w 0x14d41d5847f0a22 0x15bc2ce85990476 0x23544b68a0d0f2a 0x28ac50884c7033a)) (q (w 0x1e0c3c5836908ba 0x235618788a4833b 0x156e24781210ab5 0x243231ac635067d) (w 0x26c423f828b0756 0x18b43bf8893028e 0xb6407688370b8a 0x5fc49086f7104a)))))))) (q (q (q (q (q (q (q (w 0x1b5c4d5877d0c0a 0x26944b6840d0f22 0x28ac22e819d098e 0x6763c5878306d2) (w 0x181608b848f08d9 0x22fa4d2c2c10b3d 0x275423549b1821e 0x2836276855093ab)) (q (w 0xcfa508c3c70a15 0x1e2c3a84a2b84be 0xe6426585008ea3 0x296e28985210f1e) (w 0x12b625684af06d1 0x1112257c5bb0d21 0xe0c2a844458886 0xe342a94a5d870e))) (q (q (w 0x6c1f04a5f8aaa 0xed2530c37108a6 0xb1414e4a638792 0x148c1d3850a94cb) (w 0xf0c1de850094cf 0x29ae2dd867e94d3 0x29b60a583b108fd 0xa92506ca0d09c9)) (q (w 0x29c61808a6f856e 0xe3c42e4a73860a 0x3442184a758716 0xe9c4c28a7788fe) (w 0x113a4c2c3630926 0x34c3bb4a7986de 0x142c10585388eef 0x10440ce4a7b8a22)))) (q (q (q (w 0x11fa53ec4c7082e 0xed423f4a7f8726 0x10c400580d11503 0x24bc5024a83938e) (w 0x16ec3574a058a42 0x2a1e169833c950b 0x126e24f849b06d1 0x142c28883d1147d)) (q (w 0x17a42fc8200893f 0x1c5c5198794947f 0x2a2629585989467 0x11fc21083931289) (w 0x3c422a494588fa 0x148c2854a8b885a 0x2a3e27b8368951b 0x209e22183cd104d))) (q (q (w 0x11e2548c5230aa1 0x23dc2cf4a7794ee 0xc3c19e48f78a52 0x2a56187833e9527) (w 0x7fc2b582910ac1 0x1d3c3c485fd0b76 0x14a4196859e8bfb 0x15c4195859c952f)) (q (w 0xc0406782a49533 0xe4c53b4a9b85fa 0xdbc0ce83db06be 0x1e3441d8869130a) (w 0x1e1c54ec4c707e2 0x19042b4855e953f 0x13c411085fd0842 0x1504281847909de))))) (q (q (q (q (w 0xe4c1ce83970a8a 0x27f434a86a30d06 0x132c35f86c513ba 0x1e4c3c087890f1a) (w 0x1e3c28a84c707e2 0x29f43c88795153e 0x97c4d745418f0e 0x13dc487855702fe)) (q (w 0x163a2fec78b0f06 0x1ae419188e50a7e 0x243c519453f8d7e 0xf6a519c78b0f06) (w 0x1e4424f83930a7e 0x12143ca836f1466 0x21a449784970e2e 0x1504248878d1076))) (q (q (w 0x17cc0ff453f8f0e 0xe742818a7d8b66 0x14541928319064e 0x17f43c886bb13fa) (w 0xdbc27284eb03a2 0x12143ca874f0f12 0x1b1435984970e2e 0x1e3c26589dd0d06)) (q (w 0x124c0ce878d0f26 0x17f63c385410922 0xc9419383971085 0x115435d89fd084a) (w 0x7443be80f71466 0x1e241b784e509d6 0x12143ca874f0f02 0x196c1bd84970e2e)))) (q (q (q (w 0x132c36286b31076 0x6743c687930f1e 0x1e1c2a084910926 0xc9629f85fd0e6a) (w 0x1e1c19284951539 0xe5e1e28a76864f 0xc9424a84c706c6 0x1a8c2af44258f0e)) (q (w 0xd7c541453f8d8a 0x12541938425033a 0x1e1c1ea8783064a 0xc9e03b8834864b) (w 0x15641b784cb12d5 0x288c472825f0f1a 0x1b14359817b0e2e 0x262a212c7950f1e))) (q (q (w 0x5a4228810f0842 0x10942a0c73501d2 0x115c53b884b0792 0x119437b849308ba) (w 0x261441d865b0bc6 0x1e1c3c1878b08c6 0xcfa212c793064a 0x15040c08a21133a)) (q (w 0x16642cf8581060e 0x109453b884b0792 0x20ec31685e30cb6 0x119424986f70d7e) (w 0xc9422b846308ba 0xc963c587830f0e 0x15d2212c4ed09d1 0xcc42cf42c18582)))))) (q (q (q (q (q (w 0x1506117828289d3 0x17f61af83630339 0x196c22a80f713c1 0x1e343be836f1076) (w 0xc963c983250852 0xb8c37b80ed0ef9 0x20d647c89ce8f13 0x2a42421c42914f1)) (q (w 0x122431c484b921e 0x8ec2ce496b823e 0x27860738168933b 0x28861e883c908f1) (w 0xc02511c3cd06d1 0xe4c35b4a33828e 0x156e18c855a8d6f 0x197c22786b708d5))) (q (q (w 0xd8c53b46538ca6 0xdda24fca59093e 0x211a35bc3e7070a 0x25c44e24a798876) (w 0xe8c53b497180d6 0x2a461198214938b 0x9d613a85e70c15 0x157c2b282ad09e9)) (q (w 0x182e2b78368855b 0x2a76223843f108d 0x271252aca5506d1 0x294c1b44a9f86c6) (w 0xeac24f4aa1893a 0x2a8e47586c2893f 0x193401980290219 0x15ac1478560954b)))) (q (q (q (w 0x144402b83ea954f 0x110c53c4aa9875e 0x2a361d28a8c94f3 0xf9a4c3c3c7130d) (w 0xe944184aab870e 0x2ab61e485509063 0x27c2495c4011255 0xda42038aaf89ee)) (q (w 0x27e61ae89f89563 0x148453a844506d1 0x2ace07b882e888b 0xa7255acaad13e1) (w 0x7bc283429d8c1a 0x2ae6497849e956f 0x250255dc42f08f9 0x7f42834abd852e))) (q (q (w 0x2afe32d86a683fb 0x1cd2560c5670ac5 0x43c4b8816b0282 0xdd41f6497180d6) (w 0x2b1621484509587 0x2552563c429089d 0x22141f6836b0d92 0x1e2c19287850bfa)) (q (w 0x10a44ed49558f06 0x1e4c22b89db81d2 0x1bdc3c3895500d6 0x3a41b588d89593) (w 0x1e0c23183a307ce 0x236639a84570f16 0x61437b817b098e 0x1e0c3c585fd110a))))) (q (q (q (q (w 0x1cd4564895500d6 0x2214263817b030a 0x1e2c19287850bfa 0x231c22a49558f06) (w 0x25d44d74acb88d6 0x2b2c2148792959b 0xfb41c9836b01d2 0x1e142fe888507d6)) (q (w 0x1bdc3c1878b064a 0x1ac28e8734959f 0x61439a86f7159e 0x121424b878702f6) (w 0x1b24563451d92aa 0x27ba364c3ed06d6 0x11944ba86c91592 0x163c12f85130aaa))) (q (q (w 0x18b435c88eb067e 0x221422b84290ca6 0x1e2c19287850bfa 0x1e543c3848f0f06) (w 0xbd2329c51d0e2e 0xd741bb486f90de 0x194c26384b1078e 0x1e0c3c585fd110a)) (q (w 0x194e28e83250f0a 0x236441981811425 0x1bdc1f5806b0b4a 0x221423184650746) (w 0x1e2c19287850bfa 0x194c3c8851d0f06 0xe144da89f091b3 0x17f4442819d071e)))) (q (q (q (w 0x27121c7c7830f16 0x23641c788eb8926 0x194c19287850bfa 0xfac4b88300871f) (w 0x140c3bf839303de 0x132c183831913fa 0x127c3c786bb0a2a 0x16944ee84090d06)) (q (w 0x147438b878d125e 0x22142638791090a 0x1e143c1878b0bfa 0x1e54329838f064a) (w 0x144c12f8aa28d77 0x1e5427b85510aae 0x1214249819d0d76 0x2214329838f098e))) (q (q (w 0x1e2c19287850bfa 0xe3e3c9851d0f06 0x1476231849314ed 0x1cd40c08825135d) (w 0x1e44364806b13b6 0x1e2c2fe88850dee 0x119419287850f06 0x194e3c9878708ae)) (q (w 0x97c2c08a3b0b41 0x21ec29585550aa2 0x17f4442846108c6 0x1e141c787830f16) (w 0x2b322d0c653064a 0x45c39a817f0302 0x12143c384291386 0x131c25587170f26))))))) (q (q (q (q (q (q (w 0x1e2c2fe88850b42 0xe3c19287850f06 0x1b040c489ae8ca7 0x1644296825f0b06) (w 0x21ec27b85510aae 0x17f444285a1098e 0x194c1c787830f16 0x118a2d0c3250f0a)) (q (w 0x168424a84c7138a 0x1e2c2fe8885071e 0xc9619287850f06 0xc941c7c5a90f29) (w 0x17f609086b08b43 0x160426085270b31 0x16ac192465388c6 0x1aee07389c88d63))) (q (q (w 0x1b261cc8a290da9 0x1ad2358c6b10f21 0x1e3c1b788430996 0x154427686530f1a) (w 0x115c231852b0f26 0x2b2a329c78b0f06 0x10a439a86f701d2 0xdbc3c981810312)) (q (w 0xe642c1878d0d82 0x155c3c7852d0b22 0x21ec27b885d0aa2 0x1e0c32984c7090a) (w 0x16843c287870f16 0x15242cc46538d62 0x1dfe43486888e2f 0x24fc52d878f0daa)))) (q (q (q (w 0x1e142b7878d0b32 0x1e0c48784a307e2 0x1ac432987930f16 0x2b2a329c7870b42) (w 0xf442a848258726 0x16042cc48d986d2 0x1e444aac52b0aa2 0x118c43d83ff0b56)) (q (w 0xc943c5878308c2 0x20924b8c5a10ca6 0x1cd437b83eb01d2 0x6040c480ad0852) (w 0xdac2c186c10f26 0x155c4f5852d0b22 0x1e4427b885d0aa2 0x121432987870b56))) (q (q (w 0x129c3c1878b10f6 0x16841928971098e 0x102c2d587908f0f 0x194c1928787104b) (w 0x1cd403b8a1e8ca7 0xc1406984308f0f 0x5ec199814708fa 0x1d4414086d70f0e)) (q (w 0x1e3411a836f0432 0x16042d587910ab2 0xea42cf85990ae2 0x261453b86f70792) (w 0x1e0c231846508ba 0x1e5424a84570f16 0xc9432987850b52 0x118c22e83968753))))) (q (q (q (q (w 0x16a43ca84950752 0x194c192878b0f06 0x11844678462872f 0xe5c329878b0f06) (w 0xea41ff84628753 0xe5e1cb878b0f06 0x194c26384950b41 0x16dc35643a9872e)) (q (w 0x289c156829900de 0x192c35082cd07be 0x197432c86550c36 0x1df43a8878908aa) (w 0x132c21082d30576 0x1e3c4e3858306de 0x14b42a487930f1a 0x2a8436b89b7127e))) (q (q (w 0x107420b84350ade 0x1254358890f0822 0x1e2c3c185a10b0a 0xe5c329874f0f02) (w 0xea61d483f10f0a 0x20942638495071d 0xc9432983970752 0xe3e090846c864b)) (q (w 0xe5e2d985f30405 0x92a099c1330ea9 0xc3445243a983de 0x168610783048ab3) (w 0x4ca329c30d067d 0x84c1824133826a 0x16fe2df897c826b 0xc7419e82b10b19)))) (q (q (q (w 0x98413185b28b1b 0x49409485b68d63 0x12a425283688daf 0xcf23a8c4c70e9f) (w 0x67a3c0c30905b6 0x120a3c1c26104c6 0xadc1824785828e 0x343aa47878602)) (q (w 0x1e2600387a30022 0x9623c5c20f0601 0x1e3610788bd0a9a 0x1e3e4a981c904b9) (w 0x11e2412c4431305 0x95a068c47f01a2 0x3a444f48bd8436 0x11744258462913f))) (q (q (w 0x110c21d847c9097 0x260e04f83ec92e3 0xfbc4d7c3c5076d 0x22ac42149c59306) (w 0x258c42148ab86de 0x231c22749638852 0x4fc3aa49ef88e2 0xf241d949fd8286)) (q (w 0x1e22509c5110a1a 0x77c0e447898f46 0xc0406782fc943f 0x28a611a8554944f) (w 0x28ee08b84b702d5 0x11f2506c6751419 0xc8c3884a5b893a 0xae615c82a49547)))))) (q (q (q (q (q (w 0x92a2f4c5e90c85 0x210419f46438c12 0x168c16c89409593 0x2b3615b83349283) (w 0xc344a04acf846a 0x26e616c89b895a3 0x66a44bc8970681 0x10f4511419b8196)) (q (w 0xe0c511c48308fe 0x26be4d783ec8707 0x168c18682d91215 0x2b4e11189109217) (w 0x26e256ac20d14e5 0x16fc54a49b98b46 0x65c12e45bf84e6 0xd3c4ca4ad78332))) (q (q (w 0xb6444b4ad9869a 0x2b6e14b8940912f 0x932485c0ed1215 0x2a442854add837a) (w 0xdac2754a918a22 0xfbc1c183ea95bf 0x2b861d585108707 0x6de0df81b71221)) (q (w 0x21ae191886b12f1 0x16ca571c2970ac5 0x1a842b14ae58be6 0x2ba6304824895cf) (w 0x282a575c2970595 0x13444884a0b84ce 0x15444044aed8696 0xb02577c4db09ba)))) (q (q (q (w 0x8ec29c42c18b2a 0x2bc61328a948b2b 0x1e4440c89191041 0x120a3c8c7bb0dd2) (w 0x3340bb4af38862 0xea41824af58282 0x26e4316828b1072 0xea613385a31416)) (q (w 0x2804218843d08fd 0x2bde21e84309403 0xfb24b0c37512c1 0x27c620389f1070e) (w 0xa36146831305e1 0xc4e2d180ed112d 0x5fc37089ad04ca 0x225e259886d0302))) (q (q (w 0xd561aa865107f9 0x2b421fec5310b3d 0x6f444b4531852e 0x1fda328c88d0c22) (w 0xe1c32648978996 0x2be61c2864c95a3 0x83c1db835d0c99 0x1fec29889a9060a)) (q (w 0x2234070817107d6 0x22041f680330336 0x5fc4d687c70972 0x12cc436817b0e42) (w 0x2bee4cc86511356 0xcf40d9861f0c59 0xb642d1830d1216 0x141c26587fa8c3f))))) (q (q (q (q (w 0x1fdc1a0862d11f2 0x96c0f7820f04be 0x22e401a861104ba 0x168c16c861f1352) (w 0x5fc4d6817b0e42 0x26641f5839307da 0x220457d8177021e 0x19444d584b90966)) (q (w 0x1846259879f10da 0xfac308805d1239 0x266432884b91102 0x1846436817f0966) (w 0x26b40d983130f3d 0x102c4d9827302fe 0x60437089990c22 0x1fda30fc86d0966))) (q (q (w 0x26a447a820f12fa 0x1ff41a085310c62 0x15bc07682d90ff6 0x1c842d18583111a) (w 0xfc40bf89ad02f6 0x131444787c7110a 0x78437089b304e6 0x974117828903ca)) (q (w 0x96c308840b0302 0x22044cc89ab0c3e 0x12e4259886d0ca2 0x18403189108c23) (w 0x18e265856080c3 0x144230fc4f70aa1 0x1b42328c50d0792 0x1b7a440c079010e)))) (q (q (q (w 0x2236440873d00ea 0x93a45cc36f07bd 0x21c41f48a7914e 0x22a60de88a89217) (w 0x25fa4d4c0f708a1 0x45438f497f874e 0x1caa4d5c7b10e7a 0x26ce3dd8749022a)) (q (w 0x272257dc5250a19 0x16ac41049c981ee 0x131c0b084b095fb 0x204c1b783e082c3) (w 0x16541804aff8fd6 0x16922cac6510a1a 0x2c06187896792ce 0x7fe0ff85b70bf5))) (q (q (w 0x203400680070c7d 0x2c162aa87a89607 0xf72583c3f107f6 0x65c12b47158e2a) (w 0x6c400680070332 0x95c02a8a449613 0x167c3d64a4584b2 0x2912585c485091e)) (q (w 0x445844b0d944e 0x2c3658683009613 0x1d0c003800d0c75 0x241a587c7430022) (w 0xf3e2a98557079e 0xbf2588c0d30905 0x77412b4b138576 0xcb454d4b1583c2))))))))) (q (q (q (q (q (q (q (q (w 0x26764ce8598962f 0x82458cc5290a19 0x8144a883009637 0x2c4e15a8b12963b) (w 0x154a58fc90f0aad 0xe641ed4b218a42 0x2c961cc83dc9647 0x262e241898b0769)) (q (w 0x1e72593c2a50609 0x132c3d24b2986de 0x2cb61e885349657 0x284a597c1dd04b5) (w 0x83c2884b31841e 0xd741af84b09667 0x166c596859c8963 0x95259ac2bd165b))) (q (q (w 0x9e613c81c70116 0x104e209841906d1 0x1066015803104b5 0x2cde13d8277161d) (w 0x154a104c20915f5 0x15c10d4b3983c2 0x7740d28b1504b6 0xa045874b3b83c2)) (q (w 0x2fc5324b3d84fe 0x269449f4a658552 0x21ec2cf49a58a42 0x21ec529890e967f) (w 0x1cec3a1852d082e 0x15c4195859a9683 0x2c4c3b989089687 0x155c27b887a8ee7)))) (q (q (q (w 0x2d1654c87430e76 0x8625a3c53b1185 0x2c4c0c5805b04fa 0x12ac2c182e11212) (w 0x2d142a5887b08c2 0x2a645a18521168e 0x16143a1873b0ae2 0x16440f08582968b)) (q (w 0x118427c85510aae 0x1d0c39d887b1186 0x62a461c53b0b0a 0x160c2ce82e3065e) (w 0x155c487841d0ade 0x2d1e27c87430e76 0x15bc5a4c90f098d 0x2d1c0f08b4b8b06))) (q (q (w 0x230c27c87430e76 0x2d362958462968f 0x2d1c2bc8b4f8b32 0x2c3c46187430e76) (w 0x17041264b45968a 0xdbc07681bd04ca 0x222439a86d1111a 0x1d1459d83f1083a)) (q (w 0x2d242b7893f0aae 0x1cec17181e10de2 0x1cf427c87370e86 0x230c5a588c312da) (w 0x2d143a1873b09f2 0x15944db88cc8b83 0xb3447786130d42 0x1bc407682970a42))))) (q (q (q (q (w 0xb8439b874b0b36 0x1ce42c182d30576 0x166a39ac5710e8a 0x1c5c26348cd8a42) (w 0x15c439a84f710f6 0x1d0c39d85c1161e 0x1cd62bd85c1968a 0x166a5a2c5970aa1)) (q (w 0x209c5a28571169a 0x2c3a5a2c73b0e86 0x1cd42e08b451186 0x1d0c39d8b4e8e6b) (w 0x170639a85c10af2 0x11ba39ac6090cb9 0x106c1b448c38732 0x2d1609e847c8837))) (q (q (w 0x140a339c67309c9 0xeac1f54b4783f2 0x103404883ea9697 0x132c42286c6969b) (w 0x2d3e2148aca908b 0x2d461af8363083d 0x2d4e12d805704ad 0x2d56205841d1119)) (q (w 0x10a45628abf0ac9 0x7940ef825a957f 0x27c61ae89f083bf 0x20a61ae83b71051) (w 0x1d825abc4f9079d 0x66a0cbc19715b2 0x2d6617f8301041a 0x1e72034c05300d1)))) (q (q (q (w 0x8e42b64b5b810e 0xb0622382c08adb 0x72229bc4dd0a6d 0xd3c4c34b5d806a) (w 0x2a562d48a94930f 0x1d724bec5a712f9 0x101c30f475d8022 0x25e62d38978880f)) (q (w 0x2b124d4c4bb1351 0x12d44c74ac58966 0x1b5625a86d4931f 0x2822302c4b70c09) (w 0x12d450b4a09897a 0x215625b8854942f 0x2a2a421c4b51085 0x12ec4ef4a8b8976))) (q (q (w 0x2bb60ca8aec93bf 0x16fa5afc891138d 0x25a451145bf8b56 0x7fe0c881fe9447) (w 0x29825abc1a516ad 0xd744674a618972 0x23fe2d488fe919f 0x281228dc4d50a35)) (q (w 0x12d44b14a0586ae 0x27be25989ee92c7 0x1632565c4b31595 0x12dc4ed458d8b52) (w 0x6de0c781b693b7 0x2a0a44fc4bb113d 0x117428e4a839122 0x28b625c8a2c8a3b)))))) (q (q (q (q (q (w 0x3fa365c4bd0d95 0xeca07dc0fb000a 0x3fe285850d00be 0x2b1a3aec1b10eb9) (w 0x16a45784ac78966 0x2b560058ad495e3 0x1daa505c5ab1415 0xd74502476b896a)) (q (w 0x22ae25c88aa940b 0x2712364c4b90d91 0x16a446a49c5813e 0x2c062d48b0091ab) (w 0x292a5a7c4b3169d 0x8cc29a4a4b8972 0x16c42e3808896c3 0x171e13e8b1e8113))) (q (q (w 0x139a313c06b0c4d 0xc50c4b638996 0x2d961d583829433 0x96a5b3c035143d) (w 0xf3a5b4c06b0366 0x13742a94b6b89da 0xdbc40b4b6d89b6 0x20a43264b6f8fde)) (q (w 0x16ba5b9c9c516e3 0x107c2634b7580be 0x2dde1af8363087a 0x1434285805f0429) (w 0x133e53584ce96f3 0x247a5bdc09b12c1 0x194429c4b7d813a 0x4456b45398a1a)))) (q (q (q (w 0xc1d785ae96ff 0x2e0e1cc85069703 0x167a05ac0910169 0x10a42af4b858a5a) (w 0x2e2624a859e970f 0x1432033c0670479 0x88c53e4b8b841e 0x18a62f58628971b)) (q (w 0xfba5c7c4ed0b05 0x53a49dc09d1276 0x176513830100ba 0x2aae27e838d1555) (w 0x1ade35b834d07cd 0x2c4417f4b91898a 0xd6453d4b118292 0x18253dc353069e))) (q (q (w 0x56c0ac80d701b2 0x25e434b897c81af 0x56e13e825881b3 0x17234bc1ab1669) (w 0x8e4286405d88ea 0xe4c2414b358a72 0x15c02f83ea9727 0x2e5e0a48a44972b)) (q (w 0xdda5ccc36f0e79 0x2e6e1d589b5069a 0xb0616084c10b05 0xbfa5cec2970599) (w 0xc8c4304b9f8656 0x1c2c37c8269037a 0x168c37e87051562 0x27c37b806b0e1e))))) (q (q (q (q (w 0x1bc4383808f0d9a 0x9cc36148618976 0x1c2c36685150646 0x1c2443089f10302) (w 0x1bbc2d184850756 0x1c142488369092e 0x125438784930dfa 0x1c22361c4bb0de2)) (q (w 0x1544287870b0a2a 0x18bc456858f0a26 0x9942ff833f03de 0x1ac04786cd0646) (w 0xf9c1f586f7070e 0x168c24286c31312 0x12441b484970dde 0x1c3c24986fd0e0a))) (q (q (w 0x26b425d86f1092a 0xc8c13986348d87 0x130c36146358b46 0x1bde25c86fe8d87) (w 0x4437a46c38d86 0x1c140038705001a 0x34003866c90c3 0x289a4d6c8050022)) (q (w 0x1c0cc49f1840a 0x1c3b04ba18022 0x2e8e3f28011001a 0x2e963f381bd0f39) (w 0x1fd25d3c1150e41 0x4ac5d34ba98996 0x2d1c4ae82ca974f 0x257614b84cb037a)))) (q (q (q (w 0x13cc1df84370c6d 0x15942b0837d03ae 0x92427384eb0a0e 0x220c26581f912ba) (w 0x1a8430b894b0cea 0x6f414b82cb0c26 0x19e10e80668c27 0x1e9a10ec2970f71)) (q (w 0x96231bc79703f2 0x2d1e001802d0436 0x2eae090812b0e21 0x1be25d6c1170e35) (w 0x1e725d7c0f701d2 0x52592c7a7164a 0x1c31e4bb1801a 0x2ece400800d0022))) (q (q (w 0x1692581c0111605 0x103c2ab4ae995d2 0x2ede2d386c6976b 0x2b4a5dcc0f7059d) (w 0x2eee12682490086 0x2c625dec11513c1 0x10244ef4b198416 0x99c19f4bbf8c9e)) (q (w 0x2f0e16c833c9783 0x67a14ac29505a1 0xac626b81cf0562 0x2b8a431c08710c5) (w 0xe644084ae38852 0x2f161ef83dd06de 0x215c3d381bd1021 0xb8c5d14857849a))))))) (q (q (q (q (q (q (w 0x21bc2374bc785c2 0x2f260e3825a90df 0x283a5e5c5a90b1d 0x8ec5864a0f863a) (w 0x9340218202979b 0x840e24bcf8492 0x293609e8a4c97a3 0x7bc5e9c94b0a05)) (q (w 0x2f5e09385ac97ab 0x2eda49dc2891275 0x143a5dbc51517a6 0x21b21d3c523074e) (w 0x22ba5ecc8890756 0x43c0bb4bdb821e 0x7bc12f825897bb 0x2f86035825a97bf))) (q (q (w 0x952475c36311d5 0x3d42d64be38366 0x263e330898e97cb 0x297c24e4be79412) (w 0x287e0168a1e97d3 0x13d25f5c885098d 0x17bc2d94437886e 0xb8c27c858289eb)) (q (w 0xade15b894297db 0x18824a1c4f7163d 0xc542d94bef852e 0x2fc613388d4862b) (w 0x13ca212c36b0849 0x2fce27384eb06fa 0x155447983d106d1 0x93c0b382d091e7)))) (q (q (q (w 0x2f5e0918bd697eb 0x6ec0da8bf78b66 0xbc41468bf5062e 0x170c30d860913ca) (w 0x3bc5f2428d8b4a 0x259e0fc8966862f 0x15925f2c4851271 0x133421bc561086e)) (q (w 0x16cc2dd85ed0d5e 0x20403d85b6899b 0x7c60f882488bdb 0x23ca5fac5210aa9) (w 0x102c2ab48f38886 0x24d402d838297f3 0x8e4287405b8a22 0x14bc5474bfb845e))) (q (q (w 0x106a297c5550aae 0x106e2978415882a 0xaf615e82bb0b35 0x22f2547c4cb0ac9) (w 0x228c42848bd96a6 0xf601e810c9147 0x147a257c4af0a3d 0xe4c1f44bfd877e)) (q (w 0x30062b88b2c97ff 0x132c4ee86830a0d 0x301633f8bf29807 0x117c2634c078b76) (w 0xa7e3e5829e9813 0xf3a3e5c07713bd 0x8c419a4c0b840a 0x4c2606c2ff060a))))) (q (q (q (q (w 0x96a098c5b10ba6 0x13e43d445d3813a 0xd2422a4c0f8f12 0x96c1924c11868a) (w 0x97c03581b3048a 0x64c061829e9827 0x30561b583e8853f 0x305e16b826f0681)) (q (w 0x3dc450c8a10d25 0xca631483289833 0x24b2314c3230e3d 0xb542d94c1b86de) (w 0x1f40418130983b 0x308604e825c983f 0x1b5a611c06b13bd 0x1afc48b4c258102))) (q (q (w 0x1b6416c86cc922f 0x13e41408556984f 0x2d6c39b4281881e 0x2ebc07686f096b7) (w 0x82e1058afa9853 0x2e82615c2671149 0x53a5d0c1b1001a 0x1b9a616c011001a)) (q (w 0x2c0a617c6e90a42 0x1e42ff4b03901a 0x142453145ff84ca 0xc8c4104a6380be) (w 0x45c3fc4c318e56 0x16b43464c338e56 0x263e4c78a3a986b 0x30b65d08c2d0609)))) (q (q (q (w 0x2b8a61bcb410b81 0x1e7a61cc95911fa 0x49431c4c3b81ee 0xa1e08782868c73) (w 0x30f60018005029d 0x30fe19e88511861 0x2ec2616c75d1859 0x1b625d8c0070022)) (q (w 0x16ac6154c4184ca 0x310e1b784ea9857 0x311600780130c79 0x311e3f485150fd5) (w 0x19a2624c4a10b3d 0x312e00680070022 0x31362a9823b079d 0x16da627c8f90a0d))) (q (q (w 0xfa2096c12d025e 0x10842404c5180d6 0x4a41cf847098a7 0x315e1178ba098ab) (w 0x6f45b14c5983ca 0x31760438a3a98b7 0x317e3dd81f91031 0x31863df88550e99)) (q (w 0x318e36d81150d9d 0x4400680070ec9 0x312e4048c4a98cb 0x3192633c36f1025) (w 0x1b8c5d84c658fe6 0x31a607489d29763 0x31763978c5d0fdd 0x230a623cc470fdd)))))) (q (q (q (q (q (w 0x2a42635c16b0cc2 0x14845bc4c6d8756 0x2e0649a8b8096f3 0x1ff2630cc610ff9) (w 0x1b6a637c7bf0256 0x5a403a86e10256 0x111c2ba4c7182da 0x31ce10985108aeb)) (q (w 0x31d64e9882f0e41 0xac263bc44b06d1 0x12e445c42b1831e 0x1a5e15d86969173) (w 0x3152591c4b51645 0xd6446744b7896e 0x27e61ac89f8919f 0x218a064c0cb0191))) (q (q (w 0x16ac4284863897a 0x133e26984ce90a3 0x29f221dc43b16ed 0x6445c64a7d8322) (w 0x272625d89c896ef 0x12ba4a1c35f1285 0x12cc5e244af89aa 0x36e0c980da971b)) (q (w 0x106a297c1ad0a5d 0x12f4485441b835a 0x17602e8300897b 0x250a25ac4b51185) (w 0x12cc55f435786ae 0x230e5b688f28967 0x2a0220dc27f0835 0x262c218843d06c6)))) (q (q (q (w 0x242e1198ba091e7 0x1cba4a1cb990e89 0xdbc3fa4a818242 0x2e662298ac5157f) (w 0x14e25e2c3fb1171 0x4843fa45398476 0x29ec5864c558e4e 0x414e4a7b841e)) (q (w 0x2dbc03b889e853b 0x1d34376870f0fde 0x31ee0258a7c98f3 0x143c63ec25307d5) (w 0x31fe08a82f28a1f 0x2841f74c818632 0x241a6800f069e 0x2eac5d3873e9907))) (q (q (w 0x321e24a8478990b 0x922644c2051741 0x51423f4c8b84ce 0xfc460a4c8d875a) (w 0x1db43e8851a991f 0x324656c8ad68fa3 0x1c2a649c1830e0d 0x128423e4c9582fa)) (q (w 0x2bee57d8acc992f 0x32660c981950ac9 0x2de2547c429151d 0x2fa264dc9370462) (w 0x11ea5f4cb6d0b2e 0x132c5c14c9d8746 0xdac20783ec993f 0x328e25d87469943))))) (q (q (q (q (w 0x10c2652c3a308c5 0x2104329443b8876 0xeac4978a90994f 0x26da655c0031953) (w 0x26da656ca9d02be 0xeac2888a5905f6 0x9740f08c88995f 0x22144f44c8984b6)) (q (w 0x27c6484cb18012 0x32ce43d84c69923 0x1d1265ac4bb0c75 0x12ec3a44cb78976) (w 0x2c0a58a009973 0xfe01f83909403 0x32ee1a6834f07cd 0x29da55dc1411575))) (q (q (w 0xa0a65ec3630792 0x13742a84cbf841e 0x14dc2aa4cc189b6 0x7e4627862c9987) (w 0xd3c6524af195e2 0x329625d8738989f 0x20da55ec5a31579 0x1cda662c69d1066)) (q (w 0x12ec3a54cc78976 0x23ac44884629993 0x332e263887f1112 0x1b42500c3ad1401) (w 0x16fc6524ccd8976 0x1a54139897c999f 0x332426589cf11f2 0x32e41f884790726)))) (q (q (q (w 0x221c2068ccd0816 0x32dc65188891996 0x2e3e1698b8e99a3 0x191406c8a690741) (w 0xa6417e85b9060e 0x6440f7804b0516 0x273c2818565068e 0x25f434a88f90d3e)) (q (w 0x32d400b82730a2a 0x33242658ccf1402 0x32dc6688421085e 0xfc41ea84691946) (w 0x22142058cb9198e 0x332c443840d199a 0x2ae443f88891122 0xd1e4448ccb0816))) (q (q (w 0xa5c4ac88fd0ac9 0x12ec498874b0992 0x43c6638ca5029a 0x13244978cae8993) (w 0x11fc210830702be 0x2f64423859d01a2 0x22141a38a550ade 0x102c20283ff10fe)) (q (w 0x21b444488911996 0x9cc662897c868f 0x125c25d87108993 0x94c05044bb868e) (w 0x32c45548511015a 0x2ac41ab83ab1696 0x12441b48879092a 0x23741a38493125e)))))))) (q (q (q (q (q (q (q (w 0xf9a322c87f1112 0x15841c982c315be 0x19bc47c869f139e 0x132c2d185890d72) (w 0xc8c48145898a2a 0x160c1c383e70726 0x132c16985890ace 0x127c65186150a2a)) (q (w 0x32dc3228cb9125e 0x221c43c84bb1992 0x12144448cc7092a 0x2374231849106d2) (w 0x162643f83470926 0x162430ac32312f1 0x32e4497849f1946 0x125444384bb0c8a))) (q (q (w 0x21b41a384851112 0x1df448c8796868f 0x6043d687a70db2 0x13c03244bb868e) (w 0x162625c87ee809f 0xedc1f289811239 0x9cc06c43e593d6 0x191625c871e81b3)) (q (w 0x19be06985a10149 0x5da34fc4b90fd9 0xea43df486d8336 0x208c3ca80ed0a62) (w 0xd1c0bd87ad0e5e 0x132c41a862c8753 0x20d607689b88f2b 0xc4a43fc4b90f39)))) (q (q (q (w 0x1d7c3f3851b0372 0x269c25c82730f82 0x22b42c785130c3e 0xcf42b4856b0c5e) (w 0xc8c16c837b11fe 0x162443f869f1322 0x266c4cf86451346 0x12143618999092a)) (q (w 0x6040bf817b0b46 0x14c43d84313868e 0x146e43f84b901da 0x23e42c485150a09) (w 0x15e44d3862d0b32 0xc1c0f78555067a 0x1ddc17f830504a6 0xe4c21880d315ea))) (q (q (w 0x51c23f847d197a 0xb644c289a10a36 0x1bdc34f845d08c6 0x26644cf864510fe) (w 0x168c18984c71336 0xc4e1a3817f02f6 0x15440f2822f197d 0x2ac22b4c5550a1a)) (q (w 0x6945ae48879982 0xb02444c9230436 0xbfc58e83350576 0x2b5c45780cb1112) (w 0xdd41c384750f1e 0x5ec04f89831312 0x5fc3088921092a 0x32e1898cbb068e))))) (q (q (q (q (w 0x171438d86150f71 0x1e4425d83a901da 0x22b40bd806b02e6 0x6044ba83410c5e) (w 0x1efa1d4c3470b46 0x1c6c3dc87bb0c2a 0x1df42658af08977 0x1e9c3d587a50db2)) (q (w 0x38425d85c50f5a 0xfac1c9847502ee 0x1b0c242817b0752 0xd0431788ad02fe) (w 0x124465d888712ea 0xc4c30884950926 0xea61a385a30302 0x1e9c38c86150f51))) (q (q (w 0x243414588350f5a 0x18bc45683a9028e 0x12140bd85a30682 0x25d40bf89210d86) (w 0x124c2488cbb110e 0x6041898611092a 0x21ac3d443a9868e 0xb643d687a70e32)) (q (w 0x5ec2d189750752 0x5fc36184850302 0x124465d8887068e 0xc4c30884950926) (w 0x11d401988ae8753 0x260c4c480cb0c9a 0x184418983470752 0x1b041608b108197)))) (q (q (q (w 0x33041ab82330332 0x14442858a91070e 0x29645cd898913da 0x32ec06583ab136a) (w 0x12542498921125e 0xd1c0c0817f0c22 0x132c34040cb8626 0x1dec19182d90a2a)) (q (w 0x203444d88011012 0x1c943828cc1100a 0x6bc0d481ad0f46 0x184453b8393189e) (w 0xd1c0bf817b0b46 0x32c263845d0626 0xea644789fa8467 0x32ec1d483ab14ed))) (q (q (w 0x131c22e84610466 0x130c065c3130196 0x32c1f884c88467 0x4fc0a186688627) (w 0xb6419186ee8753 0x1a744198837067e 0x32c1f885a312fa 0x8343c744bb84e6)) (q (w 0x17160bd83468993 0x1bac40d85bf0f79 0x1bac189881a8c5f 0x1a761e283b48d03) (w 0x1b6c16c830f1579 0xc8c06c46c38d9a 0x20243eb836881b3 0x16602c81768f23)))))) (q (q (q (q (q (w 0x2b6a435c4bb0d99 0x1eec618881f01da 0xd1c0bd87a90e16 0x21ae4358708910f) (w 0x9cc25d821d1069 0x5ec43580ed0d86 0x16fc3cb421d868e 0x18bc10e87a70db2)) (q (w 0x14c210ec0cb07e2 0x1efc411872f01da 0x221c10e87ad0e1e 0x1a7a10ec34702f6) (w 0x3b416c830f157a 0x21fc37b85890f62 0x102c10e44b98972 0x87625c80cb081a))) (q (q (w 0x137c26d82e50b05 0x16225cc1af0352 0x11fc1e283b51236 0xd1c0a380cb0986) (w 0x23e455b40598c22 0x14c6145862d060a 0xb644a084cb067a 0x1c2c40f8c311026)) (q (w 0x102c2d187a91032 0x5dc070817b0726 0x32c119847f07c6 0x1641a38611028e) (w 0x1e544e5462f843a 0x12ee25d86cf0dca 0xa3c47a87d10a89 0x13c427788350c62)))) (q (q (q (w 0x204431a8273106e 0x1a0425d86e70e52 0xfc42d1886b05b2 0x10d40bd8393081a) (w 0x11fc1f18af50862 0x164119847d0196 0xd1c308821d028e 0x2e3c18944bb8c5e)) (q (w 0x1e9c36c87190c6a 0x5ec20683f10976 0xf8c57a895f098a 0x8cc23e80cb08fe) (w 0x184410e814700b2 0x20d2189c62f068e 0x9cc41b84cb0a62 0x1c3c411881705b2))) (q (q (w 0xc4c3d6881d0dda 0x8cc23f83930c5e 0x8740a38059081a 0x87630880cb068e) (w 0x5ec322851b0d3d 0x2952189c6f7068e 0x32c1ff840b080a 0x184424a88911136)) (q (w 0x12ec02c83128977 0x1661a3817f043a 0x28ca10ec20f0149 0x51c02c830515f6) (w 0x2e9412444bb868e 0x83c0ce82650bfe 0x168c20b84bb03de 0xd1c0a3897f0196))))) (q (q (q (q (w 0x8742f8419d80b2 0x67421d8595000a 0xc8c4e5862d1072 0x162432289a305b2) (w 0x5ec0c0887f0dee 0x51c1198a6d08fa 0xd1c189892f1332 0x26c0bb419d80b2)) (q (w 0x18444978a58843b 0x67420583ff00b2 0x6761a3817f0196 0x10ea119c52101fd) (w 0x125402c895f127e 0x17c2189c19d1332 0x11f418980050cde 0x191428d814714da))) (q (q (w 0x1641a3817b0302 0x1a7c0ce8999092a 0xc4e1a3817f0dee 0xd4144825b1955) (w 0xccc49981a70346 0x221454e89b702e6 0x2244646889b028e 0x1714068847f11ee)) (q (w 0x103430883ab092a 0x1640ce83130816 0x1ff202cc3470196 0x4ac23640cb9502) (w 0x1dc376419d80b2 0x39c16c83268347 0x61c37d86db04e6 0x672189c059030a)))) (q (q (q (w 0x21ba0cec82f0cc2 0xc6602c81210632 0x229a193c05911a9 0x2c3a1a3c059037a) (w 0x155c2aa84f90a4a 0x2fec1e6876e8877 0x61c37643cd878e 0x13be46284b48977)) (q (w 0x1afa28dc0790029 0x9f412d453180b2 0x16444c81688b13 0x17162908a5e8b47) (w 0x2292308cbab05e5 0x45c5f3462f80b2 0x1ee438d87390db6 0x16451746318f62))) (q (q (w 0x1916551874c8c6b 0x30aa314c6290fdd 0x16a43fe466f80b2 0x1c7c302873c8d03) (w 0x1a7e1fd80d88c0b 0x1afe37281bd0db1 0x2f22361c05918d5 0x16a457e46f784f6)) (q (w 0x83610681988edf 0xcf412f83071619 0x1f4602c88a28f2b 0x20d640981bd0f51) (w 0x1b62362c0590d89 0x1e541a048378302 0x21ae02c89c28f2b 0x1641cc871508d5))))))) (q (q (q (q (q (q (w 0x5a602c81688e2b 0x113a0b6c05902d9 0x1640b5444f80b2 0x5be02c816e82d7) (w 0x11b2237c05908dd 0x164235446d80b2 0x114e02c845288d7 0x114222ac05908a9)) (q (w 0x164238445180b2 0xf7602c83dc88e3 0xf6a1efc05907bd 0x1641f043db80b2) (w 0x20fe02c883e87c3 0x239243fc05911ad 0x1644e9488780b2 0x226602c89e6911f))) (q (q (w 0x27722d2c0590b49 0x16441d48a380b2 0x1b1e02c86c69077 0x2792452c05913a9) (w 0x16441e48a780b2 0x156e02c855a907b 0xc9243ac05910e9 0x16434d432580b2)) (q (w 0x235602c8afe8d37 0xe3a46bc0591601 0x164422438f80b2 0x14fe02c853e908b) (w 0x27822acc0590ab1 0x16459248dd80b2 0x188602c862091cb 0x2ef2437c05910dd)))) (q (q (q (w 0x1645db48f780b2 0x23fe02c896691fb 0xa32481c05917e1 0x164601428d80b2) (w 0x247602c8ae89233 0x304a454c0591151 0x16435e492180b2 0x250602c89d88d7b)) (q (w 0x2fba35dc0590d75 0x1645cc496780b2 0x266602c8c7492f3 0x31a24cdc05918e1) (w 0x164608499f80b2 0x16602c89169343 0xfd403780730845 0xdbc1cc86d507c2))) (q (q (w 0x70408f829e80df 0xb3c16684b5061a 0x20cc30d88c50672 0x2b2c037864f0c8e) (w 0x1f64405839906de 0x24940bb406f8eea 0x27c4148b951302 0x62c076806f0fda)) (q (w 0xb8440a87ab0e1a 0x160c37582a705a6 0x97c13d881b1606 0x217429685910b8e) (w 0x187c27b83570e5a 0x1fec1bd8461082e 0x125443d84a30956 0x28da037c7db101a))))) (q (q (q (q (w 0x102c2aa83770792 0x245e2bc859880e7 0x255423149a38792 0x30a408b85a2934f) (w 0x1b040c481810e96 0x1e4c2c181bd05a6 0x1bc2c887fb0e5a 0x20543d584950956)) (q (w 0x121411c84f708c2 0x168e2d4882280df 0xd5c30f896d00de 0x26e6205880d08c2) (w 0x102c231857b1559 0x25b443d85a29387 0x20344dc83771386 0x131a4dcc40b0fb6))) (q (q (w 0x11841ab861f00de 0x1f6c659406f901a 0x1bc43d89a7101a 0x1be2d187db101a) (w 0x20543d58bbf1171 0x1fb40bd874b00ee 0x107437583f11372 0x7bc1cc8504934f)) (q (w 0xc945af82570ff6 0xce422a82650842 0x192441986830cae 0x206c3f6864f0c8e) (w 0x1e4644832493a7 0x3b44e988b900d6 0xccc0ee82e30e1a 0x160c16982bb1606)))) (q (q (q (w 0x15b42a4852d060e 0x16743d5836f0a26 0xfc43f6880d0b32 0xc924e9c815127e) (w 0x2756035807904b2 0x26e443d856f13a5 0x10743758411082e 0x1f6c406890f08ba)) (q (w 0x1d2a037c06f134e 0x1bc2d149a793be 0x168e32d845280df 0x26e65d78c290e6d) (w 0x2dbc40b86b5089d 0x1adc6608c4e8d6b 0x57402749d38816 0x15541e980b1046e))) (q (q (w 0x5762d487ac809f 0x205a4ecc5a90e1d 0x234422749dd8b52 0xd4c26c890e91a3) (w 0x203e2d4880e93c3 0xc624f2c5a90fbd 0x1e43764319891e 0x227a4f3c5a90fde)) (q (w 0x19cc1f04a01810e 0x16a43f7467386de 0x28ce2d4874c945f 0x22e2534c0f702b9) (w 0x16a440e4a6d9242 0x227644e84549503 0x1bb201fc379007d 0x941c843798b52)))))) (q (q (q (q (q (w 0x27243d24025805e 0x222c4b4402f8e8a 0x10845218958953b 0x5b422a87370e72) (w 0x192420485c30cae 0x290e1b788b90c9e 0xb612c802d0391 0x306a551c991098d)) (q (w 0x1acc0b6873711de 0x22e432786490812 0x2d4c051825a91df 0xa5c0174aa98392) (w 0x3fa017c7a50f6e 0x11b2556c4110a92 0xdda558c5dd118a 0x212c2c14ab98a12))) (q (q (w 0x95c50f82589097 0x1f842148604943f 0x20bc5d646058fde 0xe645654abd82d2) (w 0x1dc0b64acb8852 0x208c191872c95af 0x2b7e46483de95b7 0x5aa574c2730dd5)) (q (w 0x73c5694af1822a 0x92c05e80470042 0x18240b6816b049a 0x28a2569c2af0812) (w 0x7642674a298a5a 0x2bee2cf8822899f 0x20cc1a08ad3067d 0x41c05d816895a7)))) (q (q (q (w 0x10242d240bb81c6 0x4d257fc16f15fb 0x20cc2d241358286 0x2c3612f862e9603) (w 0x2f02592c1f9114d 0xe144da4b8f8646 0x26bc1f7438b8716 0x1e3a5ccc36b135f)) (q (w 0x130c1f64b9b841e 0x14342928594975b 0x21ae214886a8b2b 0x30625dbc89d02dd) (w 0xfc41ed4bbd852e 0x2f262148470977f 0x14025ecc2bb0b39 0x9ec1924be78d0e))) (q (q (w 0x1986330847097df 0x1f4c516c4cb1459 0x1c2c0c486e897e3 0x31e25fdca1d1412) (w 0x227a601c46508ae 0x265c1f5836b00d6 0x213433a882a913f 0x2b14265806b0cb2)) (q (w 0x1a04276881713b6 0xe94627881d156a 0x1d340748c03113e 0x115c037818702f6) (w 0x104423289d908ba 0x1dbc40789e508c6 0x203c4f289c2909b 0x104423083770ede))))) (q (q (q (q (w 0x1dbc40789e508c6 0x132c285881c913f 0x205c49784ed0d6a 0xf4434085510852) (w 0x118422b806f104a 0x203c4f284630822 0x2342412c89f0ede 0x11ec0d986810852)) (q (w 0x24c028843104ba 0x194141818b0016 0x13b427c82370162 0x1544027855507a6) (w 0x1174232845700de 0x203c4f284630822 0x1474340404f8ede 0x144c291881d1496))) (q (q (w 0x1bc40b8b6f009e 0x227c517884d08ae 0x203c4f28463104a 0x30d428f404f8ede) (w 0x141c112804300a3 0x196c3418a610a02 0x10b433b867110d2 0x13b435a84e50ce6)) (q (w 0x1bc40e84cb0aa2 0x1de41dc84570a76 0x205c1c98a2f0fba 0x104402783c916de) (w 0x1dbc40789e508c6 0x6042b44065913e 0x45c0658a330f7e 0x1944c2868112c6)))) (q (q (q (w 0xe4c1e48817125e 0x1cbc44f8a2f009e 0x104422b806f109a 0x1dbc40789e508c6) (w 0x2bd4218404f8b52 0x2c62bd8ab480cb 0x69c0f085751095 0x2b41298540846f)) (q (w 0xeac5a583b98a22 0xee61dc83ea87a7 0x277c141809f1465 0x154411c806b015a) (w 0x11ac333840902ba 0x10a424283b90726 0x279411b83d30d02 0x25b44978bf91382))) (q (q (w 0x13c205806f101e 0x60451944318ede 0x2d3c12e80f70506 0x10c41f6836b16ba) (w 0x1a041dc83930a12 0x8e40ae823707a6 0x27945fc85511382 0x25b449784850816)) (q (w 0x1dbc037804f101e 0x2d3c5348a328773 0x12144c8868106d6 0xee427b83770726) (w 0x203c4b689e50816 0x10c63b7804f00de 0x5fc4ec80ed02b9 0x12141b58b4f0862)))))))))) (q (q (q (q (q (w 0xddc4c883930d02 0x1bc407896d13ca 0xee427b840b009e 0x277c0ae44318ede) (w 0x150616c82ce88f7 0x5742b4c1bd01da 0x5fc04f89d9064a 0x2774035847b1466)) (q (w 0x11ec21883ec88f7 0x11ac33384090c36 0xddc34083930852 0x12141dc84f71322) (w 0x203c4f2840b12da 0xee6027876f00de 0x28ca1d9c3c70765 0x3b407b89d902fe))) (q (q (w 0x11ee2d487be8863 0x199c2e1895902b9 0x238c39780cb071e 0x1bc34084290b52) (w 0x1cd422a40cb8ede 0x57407682650496 0x6044ec86ed13ce 0x16a462e8a3302fe)) (q (w 0xee451789dd06de 0x10243b7806f0852 0x57421884550cba 0x2cc4288832503de) (w 0x12141d980cb08f6 0x28bc4ee836f125e 0x10a402784c70772 0xe3e3b7806f0d02)))) (q (q (q (w 0xe4c63980cb08f5 0x1bc3408431169e 0x12141c7815d0ede 0x131c4ee836f125e) (w 0x32e1dc8a2f009e 0xe3e005893115e5 0xb843508ac11095 0x19422a818b0caa)) (q (w 0x28bc4ee836f0842 0x10c427b84910772 0x203c4f2899102ba 0x13c3b7806f098e) (w 0x5fc16c89d880cb 0x16f43498b9d1466 0xbdc31286230bc6 0x171c0328483021e))) (q (q (w 0x7bc485838f1522 0x187c248892f0a22 0x10c427b8357046e 0x26440ae847b052e) (w 0x131c40789e50196 0x1963b7804f00de 0x7240138b5d0721 0x6044318a32804f)) (q (w 0x27741928283037a 0x142403242f784be 0x9c17b825d0bca 0x149411b815d0862) (w 0x264427b861f06ae 0xee451789e50196 0x1dbc027880f098e 0x6742f2847a80cb))))) (q (w 0x2ebc2148283004e 0x28cc3408525046e 0x61427b861f06ae 0x1d3c0bd8497030e) (w 0x131c24289e500ca 0x1dbc027806f101e 0xcb 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(18,8560262142083443318919),(19,8560262142083443523751),(22,792729753094520999),(23,6862900427389841899534),(28,16617053857904989653505839888341221385),(29,3122240455364105195389349438561857214248787978),(30,65289410679054060817121425),(31,4706053881015902406469498419937414),(39,16913211521),(40,20605305834435705607050464214988701702),(44,70372502659089),(45,581900735574761486513669161099),(46,66800641758581733673123996),(48,16616688715103144019930474951534026758),(49,13651113095330943262770),(50,1135036312673435777),(51,321265438430319699119964784956359499186314),(52,918845935957803149),(55,16174293106),(57,72846414689906435489808560),(68,1582191371073917348503010435743750),(88,9298244509317235081419),(90,62871780364736984255660168),(93,86448526675474818955157523),(100,103366643605651),(101,9298217478922773430401),(104,120960977551507),(107,3166841946425577600608726120151796729356886022),(108,37783101309053563100700689),(109,2028404386284037923462673126735878),(125,10604445847),(127,8707921672962785788108),(150,122407096840672632358789126),(152,1825580289944514897476308764278790),(153,716158662817660982),(154,1058448728715944075),(173,1085463728873414798),(174,16912490550),(176,76170370389031857075880091),(180,157232243359766),(181,157232243359758),(182,157232243326990),(183,1288046537603203086),(198,80273610948643),(203,52896666536813259746492494),(204,873792345753075846),(205,873796744135131270),(206,3394610782212584628246),(207,14905419600110310195234),(208,873791246241448070),(209,9297807599670978142223),(216,107214464712872),(219,2089335797133173826439968242941962),(225,10846928735012546469894),(226,10847144907794660253702),(228,11275657350),(239,128104850071694),(248,11142099159290017587238),(254,13355924648406880313355),(255,163425616307353245215308726278),(256,10994736874783114616842),(257,10994736881380184383498),(260,1085496717980590253),(261,1085496717980688557),(262,7158178969948368552070),(266,837765199746654346),(267,1053944579064430763),(268,1053937981860438154),(269,1053944578930204810),(270,932332544376094855),(281,76473450479738995181469900),(283,5111763978252108718679098043801769),(314,2271877479334687806636249575604240),(316,788223404620783751),(320,132505044066449),(322,131953275027600),(323,102815746121755),(326,174245343079359018887799839951105105870879),(330,11437247068317056942099),(334,1338782651207984607975840436797446),(335,282270278373146871828672757766),(337,12483723443),(338,12081062034),(342,112443752373284640605765714),(344,1819518574713471015),(347,139102986346675),(348,16443138194),(350,139104060121269),(352,127558181429432),(374,7505387856700126030729720984199195),(393,460561149675456769519721570335),(394,960671695881713977011655163933),(395,117570471175457090184601610),(396,4612095886679368613917),(402,1425454),(403,8389091376),(404,2515266397298923014271456770277404),(413,1441220604195176496),(419,4722830383870988599310),(426,277328795044833386145847509058),(427,132506453614768),(443,936862535504167106),(444,138548129832976),(449,68916852324294334302339214),(453,1058466323519627465),(458,2028466290842674116885172300431366),(459,2150183023526277184971203076702218),(464,12175256455500821782538),(467,1085496717511073962),(468,8855279415932480438384),(473,995415378242396298),(474,1053955576194228362),(475,1053962173263995018),(476,16913129601),(486,1085496717645291693),(487,9298244509318241452204),(489,71032730817083462227730600),(493,1504246261309063238),(494,1504246261309063182),(495,1504246261309030414),(496,1504245711217672206),(498,579421832517504857892661223576),(510,1139531665762648237),(513,8412670175645416308881),(515,132506990534857),(516,3547423),(521,1026937277300359313),(522,8892357580805304238225),(524,96768768532615),(525,1085484071449370769),(529,247615513981974117185715519494),(530,1612416773058781222),(536,138547122593815),(537,14631461010),(539,112443752373284640605503538),(541,72846451538343741617324062),(546,76473450479740094625972418),(551,188022394601542),(552,188022394601494),(553,188022394503190),(554,188021991850006),(559,1026940025743884441),(561,125358889861314),(565,1558296054712647754),(566,1558296054712647706),(567,1558296054712582170),(568,1558295504352788506),(573,138550948405306),(589,8412710713539151020189),(590,9335079443522806939842),(591,9298240006267967594703),(598,9335079443521531822237),(599,307042983687456028022492430370),(600,1135028616763613340),(601,4243192539750364233750),(602,12765628834750780792858),(603,12765628834200420605963),(604,15369699480),(605,138549002207248),(606,576504186167091222),(612,842269347116310662),(614,503638508409663170661393010583121042931746),(615,31738066224965565326655522),(628,1139540462862180509),(631,15385066493217537122330),(633,1621357445551554600),(634,10884029392041627942946),(638,131957033337000),(647,71335294263840300300902575),(653,44131105699797614385815567),(654,1026941126127993026),(655,13429788193594314162220),(663,8892285521011236274349),(664,3383424),(665,1135039063399416012),(666,1080994218401956012),(667,1135037413930541228),(668,76171182140359338062487722),(671,576524531696156754),(672,1396146123604959254),(684,70372703993885),(685,7708172398800220013494626989596701),(692,1396172513025056793),(694,130307833077937),(708,1085463728604979342),(710,1711543788650594357),(714,76170997623352613229904026),(720,1058448728716075162),(721,235851150311446),(722,3539072),(726,14351864145614343323654),(727,113813010628742),(728,14647012050793696149510),(729,14315123789751604543522),(730,2312442300355490579888528234397714),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,3449143),(735,4612194984014522048529),(736,1139543208419901470),(737,3547451),(738,1139543212648112304),(739,72846340947968885301567633),(741,3514641),(742,3547409),(744,3547417),(745,932341891634348167),(747,3514653),(748,3547421),(749,157788509012016),(753,3514655),(754,1058448728514674830),(755,14499591230488700059682),(756,12212194965348715659298),(757,14794739135668052885538),(758,122406174417886809864421391),(759,3186983),(760,990912325216264334),(761,3186987),(763,14647165200672710262850),(766,284754017687061764280986869782),(767,4722722300228710776849),(770,856730677555827116400691798094),(772,3547439),(773,9335156008563756302530),(776,94906506713487256108621874),(777,19109924334234076596652248870003597359),(778,14020088508102268911645),(781,3547447),(783,132506990543049),(784,576493741612089370),(787,87421509361679),(788,1135020366264647741),(789,80273610948709),(791,8590426160),(792,4746593934771556941725176964014138),(794,8590426168),(795,1053944571010342955),(796,136128068440738034159215693611858126782470),(797,711649014735487006),(798,80273610948710),(799,80273610948722),(800,15052993570294320398402),(801,1950085030084952078),(802,1134993977985441822),(805,3481935),(806,13423403142),(808,129207784546474),(809,1441222253462552605),(811,3449175),(813,3514711),(815,3383643),(816,1292583126337929242),(818,3514715),(820,1080944184179867760),(821,702641815480746012),(822,1053922586415644778),(823,7583793199),(826,3481959),(832,138553095888986),(833,3416427),(835,2974043),(841,157233854013466),(843,1139542662825058485),(844,226507985715248),(845,32342381650910976496189482),(846,1053957225595887754),(847,37783101309053563033591825),(848,3416435),(849,3449203),(856,14315123789751940145186),(857,3449191),(859,119310971953354),(861,2066283061724846432270),(862,576493741612023834),(863,79167991635984),(864,833263249520951440),(865,32342160285471891861487630),(866,3440768),(867,3473536),(868,32342566118351713591754831),(869,38688983904428153849298975),(874,12322906983029065515087),(875,122407096840658888262115334),(890,684627416971264024),(891,1085463728806281351),(906,32342160285473544417697806),(907,9335151512112900833489),(921,129207784521837),(935,1026942224498704541),(936,8412688189493700214941),(938,80273610948662),(940,837749804301860922),(942,1026919683100868776),(944,927821796849270862),(946,981864992377716826),(947,1441222253462618141),(949,4722848418613416312911),(951,16913399937),(953,8633918501343362138284),(955,1053958323832209555),(957,1135006073687965820),(959,2974031),(960,1441222253462593561),(961,14905419600110645796898),(962,986403780672577695),(963,102816485294234),(964,98967590600758),(965,1058449279075868826),(966,72846451542859436610936974),(967,96218677100678),(968,1080980472493310064),(970,96721223748140282277789752),(997,1288072927828500497),(1000,70376327938095),(1031,16913309825),(1043,1026942225639678146),(1044,8634058125027780444298),(1045,1612398074985767010),(1046,1135028614817284268),(1047,1288079525166702614),(1048,1058459725644046478),(1049,3547457),(1050,131948911910951),(1051,10670751760),(1052,3383599),(1053,3506304),(1054,70370824765462),(1055,70370824732686),(1056,1445688469694529562),(1057,12618090917005437370447),(1058,4722884455657577693222),(1059,1058466873409683663),(1060,15839617219),(1061,73753367385609378744254648),(1063,11142297321521979711530),(1064,175929444204591),(1065,1080949679992578107),(1066,1288079525166702606),(1067,11142887295272188502030),(1068,113812742217870),(1069,139104596893867),(1070,1139543212648366288),(1071,7490080713748104462364),(1072,810742502202212376),(1074,1139543212648317130),(1075,134155989352601),(1076,3514703),(1077,576523980396781594),(1078,58639506901844915670564998),(1079,27808651491857247890653210),(1080,3416379),(1081,2580767),(1082,38690238400125353480118301),(1083,1134987379708313724),(1084,8412710713539755106498),(1085,1139536064882999490),(1086,1139531116141191322),(1087,594273484366368259789723713550),(1088,711647911263723535),(1089,3481903),(1090,1026937277300465858),(1091,8389001245),(1092,70729503089362892556976266),(1093,878304192523108507),(1094,927828394320977935),(1095,1288061931101593622),(1096,14765744323),(1097,3383607),(1098,2629943),(1099,8634058074443668545626),(1100,576491542320398358),(1101,16980418780),(1102,157785422086166),(1104,2066283061724846440470),(1105,3408000),(1106,35063091961364546388115530),(1107,576493191252230170),(1108,4722830383871055749134),(1109,34760417753075722844979214),(1110,3416445),(1111,932341340804694166),(1112,932341891634380959),(1113,14315123807345938333762),(1114,16980418748),(1115,986391133402873998),(1116,1504258905759932430),(1117,842269348257251467),(1118,8633913992795529773222),(1119,103366643630131),(1120,139102919475354),(1121,8892326058356624605360),(1122,3416411),(1123,2842967),(1124,2744607),(1125,2951834874649078087697),(1126,1139544862318485692),(1127,120410483581133),(1129,2213861520664070242326),(1130,12323506018405763858446),(1131,68723436568618),(1132,596757225045801650684908077250),(1133,139104597410005),(1134,1288059732078313497),(1135,119854485782611),(1136,14630568019),(1137,138548934582331),(1138,100953939941839588544659470),(1139,102265051201597),(1140,102265051299901),(1141,14698537165),(1142,8633787858466026315806),(1143,579403694755822357093411897358),(1144,837756402579324955),(1145,8634062628074497917066),(1146,3481969),(1147,10551803352778528759833),(1148,3383659),(1149,1441222253261217809),(1150,563012083009732650),(1151,4722848401019082522671),(1152,119852807610407),(1153,68727060521007),(1154,1288079524898267165),(1155,1135037413930401964),(1156,102816753819802),(1157,1067478468093370536),(1158,8633918497494601515146),(1159,1085492868750647490),(1160,2028404384168011861222355525255174),(1161,2170465435547780508135207559380998),(1162,11142315338119445266446),(1163,139104060408025),(1164,4722884455657577725994),(1165,10201784459),(1166,576487143736950822),(1167,936862532081139847),(1168,3288653839),(1169,8633913992245169733770),(1170,96218677174414),(1171,990912328639144095),(1172,11437445227251558113302),(1173,8892357580805304344770),(1174,13208332681418425950255),(1175,227),(1176,129207784136843),(1177,1058466322848465038),(1178,129207784038539),(1179,1139543212648317098),(1180,139104060407925),(1181,594273788221420419294094819463),(1182,1058448728581857422),(1183,1139544862318485724),(1184,576504185093275665),(1185,113260301443102),(1186,7505387898412236316570225952514146),(1187,139100838338653),(1188,990912328639144083),(1189,3481963),(1190,139104060407989),(1191,1139531663749259406),(1192,103915594293390),(1193,96218677321870),(1194,9335137989768072790221),(1195,8633913992245169840270),(1196,11585073225236054728730),(1197,7157994304219489812526),(1198,284758853980834193189330411567),(1199,16443400338),(1200,1085481323139809415),(1201,34760417753075722844979226),(1202,139102985756733),(1203,4722884429816101527578),(1204,14698438810),(1205,136128400889713847613745612530154444308486),(1206,132505916866767),(1207,1139543211574493391),(1208,120411087610010),(1209,1058466323049865370),(1210,131953073455153),(1211,131951059410991),(1212,12618554794363924897814),(1213,932336942758183047),(1214,13577366650333239574576),(1215,129207314784410),(1216,114363102093451),(1217,936862535235526815),(1218,15772377293),(1219,1026942225639629000),(1220,936862535503962271),(1221,8634062630277010899082),(1222,1080963428250878096),(1223,32342160285471891861512206),(1224,1026942225773822146),(1225,1914089222441615402),(1226,932356186829086879),(1227,132505044336838),(1228,10552519480646496935958),(1229,86446239720610822038478870),(1230,139104597278893),(1231,1288061931101593625),(1232,22951780374),(1233,1139531666568093899),(1234,1139543212648267957),(1235,1288116362497417230),(1236,1540279456575709215),(1237,7600896314770914394139),(1238,1053941280395296874),(1239,8634058125027579117706),(1240,103366642786331),(1241,8855274911783164182555),(1242,1058466322915647686),(1243,139104597270716),(1244,10604445719),(1245,648548036309671951),(1246,783705503623798799),(1247,157232243359769),(1248,76171219020335037466517712),(1250,70730204160225930347012234),(1251,70730278001252019864174786),(1252,252231819058208782),(1253,175930249510941),(1254,986391685037965471),(1255,13356005721448725102666),(1256,134702725243050),(1257,132505849766095),(1258,792726998207307791),(1259,1139539913509298381),(1261,4243161012899879788558),(1262,16912490598),(1263,157233854013454),(1264,132506386596049),(1265,87421309042822),(1266,16913031297),(1267,9298086833846346965007),(1268,114363102478471),(1269,8634058125577939419334),(1270,132505044336775),(1271,3357703783267290365978),(1272,846779546028318867),(1273,15906570445),(1274,8744783630414852456642),(1275,936862535369900107),(1276,129206576603341),(1277,8670996651920655450306),(1278,842260551895662646),(1279,891425031278863905493223014470),(1280,3246982779829504696345),(1281,1396146674501828639),(1282,9335137998014477091017),(1283,9335151511563212128460),(1284,1288072926217846801),(1285,1441214006856900633),(1286,128457260727661745998151750),(1287,15089999657227509891106),(1288,1062978719844114637),(1289,8670987648019868237962),(1290,2028448958170856148560897942634506),(1291,104576695564619044209549341),(1292,981886983818403975),(1293,1053937981860438159),(1294,1288079523287638041),(1295,128104917229738),(1296,130306826453197),(1297,8412701700842472407194),(1298,1508769654561849426),(1299,103366643761299),(1300,1139543210836074669),(1301,175933739761724),(1302,284758551638698843234070315087),(1303,138552290582606),(1304,132505111232621),(1305,138549069357086),(1306,936862535571275915),(1307,70730204164734479723225288),(1308,70730204164734479723200706),(1309,1288079523287638030),(1310,1139544860908806301),(1311,2150183021712667094620374800023562),(1312,9298240006267967471818),(1313,299484874279729870011832978810465929052174),(1314,7158129430352400441490),(1315,13318846477486608433158),(1316,2974039),(1317,34760602292582301121052751),(1318,8670960626971927077021),(1319,990912328102273183),(1320,113813011087375),(1321,139104060408021),(1322,626470204061682465020520759490),(1323,120960976576587),(1324,76171182131347190535807180),(1325,76472970792326687394119834),(1326,132506990485703),(1327,132506990485680),(1328,12619077197076688879623),(1329,130305953980587),(1330,1378133375638200343),(1331,1085496717980950733),(1333,13318999609771288756258),(1334,12322888955985366753319),(1335,12685041810),(1336,842271548018737298),(1337,102815746965650),(1338,1139543212648243401),(1339,120960977633482),(1340,1058466323519676623),(1341,76171182131326297667141807),(1342,247605539200129040543652315146),(1343,120960977158219),(1344,138554169630826),(1345,8634067138824843673804),(1346,13761721467540317995042),(1347,175934276632636),(1348,1139544862318362829),(1349,1540294299177181203),(1350,1085496717980852429),(1351,13651108587333000847410),(1352,8670987639222433071242),(1353,1441222257891827768),(1354,175930249535536),(1355,1139539913106481325),(1356,139102986395829),(1357,103366643843242),(1358,986395533261389980),(1359,120960977592525),(1360,76473265980769211464089794),(1361,8412701704691165757634),(1362,7969894269181756645524),(1363,13651153627726985224245),(1364,62266173752289652630487174),(1365,1080992017566744744),(1366,72846451650959023888015566),(1367,9298244509316631068873),(1368,1292583676697788442),(1369,1288079525166899231),(1370,9298244509318241714379),(1371,1630397080533745738),(1372,71637525718743957460500651),(1373,990912328840241299),(1374,10552375365460568563734),(1375,119852807872583),(1377,936862535436583047),(1378,1540294300586934294),(1379,1540294300586934342),(1380,4722636731286102032410),(1381,34760565331533561416171542),(1382,1135011021960085660),(1383,1135011021960126620),(1384,15637995654),(1385,8782600301256811027701615930105870),(1386,102816082509963),(1387,1288072926217814033),(1388,113812541137055),(1389,138548935016509),(1390,11142297321521979711502),(1391,1292577078822617102),(1392,1058470171944542378),(1393,13651113095329869160503),(1394,11031603344631304355874),(1395,1878064824006098994),(1396,79172488536113),(1397,11437499272096421175334),(1398,29922832695026112912244742),(1399,15369633904),(1400,1288061931101593614),(1402,986404327542382734),(1403,14832787602),(1404,14564253830),(1405,1062970470955974770),(1406,2351232),(1407,576477796478664718),(1408,2629760),(1409,98967590600818),(1410,1062963873080803382),(1411,8707655880860848537617),(1412,8412526042313250930856),(1413,8707709930654252056605),(1414,11879317564),(1415,810742502202261534),(1416,986399381686542483),(1417,102816753819818),(1418,101716571013289),(1419,1139513522142945450),(1420,1139539913509134509),(1421,1139539913509036205),(1422,842269349196808334),(1423,8892375604000108069040),(1424,1139543212648366256),(1425,12322906976431257542726),(1426,4722848400468722704410),(1427,842272097774551186),(1428,113256610455606),(1429,63229100056630),(1430,9335151511563211866284),(1431,833262699832221838),(1432,71032730812578761746538634),(1433,1058470170803527855),(1434,9298240006267967250602),(1435,8892141388779454971934),(1436,1085497268139139241),(1437,1053944579802652841),(1438,8892141388778314014750),(1439,9335115476166841483452),(1440,9335137983717805637662),(1441,139104060137653),(1442,990912328639144093),(1443,70729023428980979902242951),(1444,8892357585203820658882),(1445,1058466322915647630),(1446,113813010899089),(1447,4243165518151660650518),(1448,1080981022584717456),(1449,96768768655499),(1450,1085482419764977679),(1451,1135039612953428137),(1452,58639839069350577686372486),(1453,927828388281180175),(1455,8634067138824709456076),(1456,1080994218401956011),(1457,13208386729564038815782),(1458,71032804604059206437519502),(1459,15637995687),(1460,96768767614991),(1461,9298244509314483322985),(1462,16175112368),(1463,138552290541639),(1464,70730204160226477888061574),(1465,579421832480467229814060826758),(1466,932339140640465030),(1467,247606446115881703097323814922),(1468,76473450479738993033724076),(1469,1085481323139948679),(1470,936862533691826311),(1471,4624869764775942602002249773301894),(1472,129207784562827),(1473,13355924648408021327914),(1474,1139543211641372845),(1475,1666395641519816795),(1476,139104060399804),(1477,1062978719843836079),(1478,12323478933583933595662),(1479,11806492736653476880413),(1480,14564319434),(1481,120410617364555),(1482,114363102224523),(1483,66195846802871445708161179),(1484,8634058125023820988487),(1485,1058448728514478214),(1486,11437499272096421175318),(1487,1139513522210095258),(1488,1026919682631098536),(1489,927840490828922958),(1490,113254932537383),(1491,981870484633411611),(1492,981847947866824794),(1493,711654509138894875),(1494,121509928026254),(1495,10200801303),(1496,810742502202146832),(1497,98967590600806),(1498,1085495067438088337),(1499,3025581297106457640974),(1500,1396146674501730335),(1501,3367548648892260790728930442054176270729756678),(1502,4243016880121228550170),(1503,1504317179809054790),(1504,1441222257086529583),(1505,1441222253529718809),(1506,12322934004626023915534),(1507,927843239607869518),(1508,1558308699096301594),(1509,1711436585126035516),(1510,71636012991137276994363562),(1511,747805852612901954708832616486),(1512,10847144907794660253719),(1513,1914089222441812010),(1514,1914123857125269602),(1515,117570471193471488694116358),(1516,1139544860908789941),(1517,932341340804661275),(1518,87421241901083),(1519,96216797290539),(1520,96768768655375),(1521,792729753094307879),(1522,139104059564125),(1523,1562808451506913354),(1524,76473450416684750496833712),(1525,8412706208291061620930),(1526,1099010814726447257),(1527,132503030800430),(1528,4746566678630266878120133080531023),(1529,108816532138533191453835302),(1530,1139543212648169648),(1531,16616688732437931716369072554770653190),(1532,132506722099376),(1533,708174242152894938502601613338),(1534,13429788193594314154028),(1535,936862535235256395),(1536,9335133493863080435884),(1538,123323641973908741550309414),(1539,59485224696296469153607600217912557602),(1540,8412706203892478132377),(1541,623994626214584604382704558251),(1542,9298001285247925452954),(1543,1049437680767467574),(1546,936862535503691847),(1547,1441222253194059793),(1548,252231819058208794),(1549,13208332681419029930031),(1550,117269494108169190139822114),(1551,14955417426364607916704153666395979791),(1552,932341341542989959),(1553,157239759790111),(1554,1002758937318736161087940681743),(1555,83572547854352),(1556,86871619592215),(1558,564566551271195428713596698780),(1559,9335119933581074186256),(1561,8855419025868774957083),(1563,1139543210902929438),(1564,35063091929821754662772762),(1565,119852807479319),(1566,981871590655615111),(1567,96723363809133164656787503),(1568,79168461479983),(1569,1612345298024783910),(1570,13087326310),(1571,9298240005716868702286),(1572,1139540462795194525),(1573,1080962878159519856),(1574,9298244509318241558704),(1576,936862535504150543),(1577,990912328102002771),(1578,981870487519322139),(1579,1026919682966642856),(1580,1049464069583937707),(1581,108203104088588605979025455),(1583,8855491099955487432747),(1584,86447494243346119557873678),(1585,6862891436128740794384),(1586,981883686357368922),(1587,131948912173127),(1590,71032730817082911062605962),(1591,9298140900131283918875),(1595,4949472510447811734961015806771348),(1597,247610677356250354299502420008),(1598,7674777890848593273003),(1599,11584825526706189361181),(1600,11585118260681968443421),(1601,932352336927637648),(1602,981871590654828571),(1603,139102919475402),(1605,1360149213027319846),(1607,932356183070220359),(1608,7637740263871517638790),(1609,86321394401304),(1610,1080951331475030040),(1611,1139531116342124698),(1612,203417369329699),(1613,76473450479738993235148974),(1614,8117553796213210980506),(1615,109412029908202684592807978),(1616,1085481319381712967),(1619,38687840102695747849527322),(1620,8670956116773820547210),(1622,76473229046745369064743067),(1623,4949502225542595383057993164087451),(1629,13960339651),(1630,130306893635789),(1632,16175112400),(1633,76171219020328988810018988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2578003,get4 s2578003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2578003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a042148a2d1501 0x270427684f71322 0x12141dc8a2f13ca 0x1bc40784c713ba) (w 0xfa17bc76f009e 0x13dc1ab8025046e 0xe3e3a78187030a 0x2b401f817f0145)) (q (w 0x13dc1ab8025046e 0xe3c0658991126a 0x131c49782f700ca 0x13c3b7880f13ca) (w 0x10c40ae40258772 0x196324865708aa 0x28bc4ee836f1172 0x9403583f10772))) (q (q (w 0x193c204816a8147 0x43c0b983dd1466 0x1a0423c847d0726 0x130c05184210852) (w 0xee4517876f00de 0x28e035802507e2 0x212a065c4c30049 0x2e7457182d30ace)) (q (w 0x197432a861b0d42 0x1a04556842908aa 0x941dc880f13ca 0x10c43b7806f125e) (w 0x295c22a423782ba 0x1864325865b07b6 0x15cc42542f78c2e 0x97413d854f1742)))) (q (q (q (w 0x6f4192825b0412 0x2e7416882d30366 0x28bc14b823705ee 0x9448783f10772) (w 0x2774051880f13ca 0x10c43b7806f125e 0x1a4a104c0cb02ba 0xe4c08783db1192)) (q (w 0x22e211bc47908fa 0x1964192864b13ce 0x10a42a68455127a 0xee4517868101fe) (w 0x94208841d07e2 0x1bc49789dd0146 0x11ec0ae84310ede 0x1e34192438f8412))) (q (q (w 0x22e41ed89e70726 0x10741f883b9145e 0x8dc51945758ede 0x195c22a8421124e) (w 0x11ec1c785750c92 0x27740ae84310412 0x941f883b9145e 0x2772051c0cb0146)) (q (w 0x28bc05180cb86de 0x1c5bf40a38772 0xa5c0ae4209801a 0x293c210847b0aca) (w 0xe4c4c88b5f1466 0xf7c1ed868100ee 0x19c443486a11646 0xdbc26584e50cee))))) (q (q (q (q (w 0x203c4f284ed13ba 0xfc41dc8a2f00de 0x10741bc84170822 0x28c540876f004a) (w 0x28cc1c98a4e846f 0x192c23d8ad707b6 0x197432c8b9d0812 0x574218845505ee)) (q (w 0x108421f858305a6 0x13c037899116be 0x10441f883b9145e 0x203c4f2890f082e) (w 0x1dbc012841d06f2 0x2c8a027c2370146 0x13c340842900ca 0xee4517876f00de))) (q (q (w 0x28c540802507e2 0x961dc8a2f0196 0x13e03b8adf15ad 0xb84360809f0315) (w 0x282032c0ad0356 0xb94008817f04ee 0x862051c0ad00ca 0x8bc5ca83b718fa)) (q (w 0x5762d587908197 0x129c065840b080a 0x57211bc0250946 0x77c0f085830ade) (w 0xa2420283ff04a6 0x8dc263840b050a 0x29521bcc025045e 0x5741b3835b0946)))) (q (q (q (w 0xe3e012840507fe 0x86c001809716e9 0x43c2364217842e 0x286c0018b748773) (w 0x102c1c744318432 0x13dc1db8376871f 0x155c65d8b950a56 0x16ac40f447b8aaa)) (q (w 0x2624171818a8aeb 0x1a5c42d84310022 0x9426384ab0b06 0xd845ca89e90332) (w 0x2eda218ccbb06ee 0x26cc3d480f70852 0x1fe230bc7490ff2 0x291a30cc5ab0852))) (q (q (w 0x13ac4ff84550042 0x1a9c1cf86750cb6 0x132c2af869b0d4a 0x201c3fc88191026) (w 0x18642d587710faa 0x2dc2ba84310ace 0xddc568819906f6 0x27ac1db836b13d2)) (q (w 0x12140f78cbb172a 0xe3c23d84c7094e 0x2e82010c02506f2 0x21ba1bcc2e305c2) (w 0x1fe439587bb061a 0x4843dd438f8b56 0x16ac1c787f90e56 0x12ac24289890726)))))) (q (q (q (q (q (w 0x3dc0ce438f804a 0x1fe43a487bb0f52 0x7bc107838f0b56 0x3b422a419d890a) (w 0xf9c0bf836b0e16 0x11ac48283930e92 0x181c46286570bc6 0x6f412486010c06)) (q (w 0x1fe439588130f52 0x67419289770b56 0x121425585750c32 0x840f78025098e) (w 0xe3e0bf870a833b 0xce43a4843185b2 0x20e42f1862d120a 0x25d40de82490c0e))) (q (q (w 0x160a124c5ab064a 0xccc0d382bb1556 0x1ea44098249041e 0xc1c012885b03de) (w 0x2ef2124c5ab0e56 0x11ee3dd812b05b2 0x61419787490e16 0x1fe412487a902f6)) (q (w 0x15d42cc85090b56 0x15bc01084a30b3a 0x10141ff815d004a 0x69c49d419d833a) (w 0x24ac4fc83688493 0x21ec49f4601880e 0x101c300856f0c07 0x940ce85211092)))) (q (q (q (w 0x102c66040218042 0x860ce80210c0f 0x155a016c02d04ad 0x28e20cec4f903c2) (w 0x15542ab852b09ee 0x272212bccbb17ea 0x2cdc3c48759052e 0x27c03280a3185a)) (q (w 0xdd43c7806b012e 0x14b4290828313d6 0x12ac253887b080e 0xb4c0ce896d00de) (w 0x95c65d86070042 0x131a032c0250816 0x942a585830b22 0xedc1e384c68147))) (q (q (w 0xddc4978a35126e 0x95c03280a3080e 0x84012840b1976 0x13402983ea80cb) (w 0xb042c8823d00ce 0x27ac43d83870b06 0x131c25584a71976 0x841428b17035a)) (q (w 0x185a026c02500ca 0x1e3c035809f0b56 0x21ec1b58375162e 0x840268cbb13d6) (w 0x131c2ba84ab094e 0x13601281ad00ca 0x14a4029c92f0a19 0x1360128021009a))))) (q (q (q (q (w 0x30e2033c5ab1895 0x1ea43dd8121061a 0x160c16085671536 0x1fe43c8872b09f6) (w 0x8402680670b56 0x15d425584a70946 0x13603284c7004a 0x22c4192897515b9)) (q (w 0x182420489050e92 0x1ea4409846b0cce 0x1ac2d587f90e56 0x13f41c9838707da) (w 0x15c414485831556 0x186402681a70356 0x12ac24280210aea 0x1360328025098e))) (q (q (w 0xbf42ba85fd0f75 0xb8438587a901da 0x121401082b50576 0x1cac3fc804d05a6) (w 0x9426384ab0b56 0x186c494406780ca 0x11544c4865d064a 0x2d3c40986190726)) (q (w 0xe44076836b0aea 0x7a43d4870b0316 0x19c62582e303ce 0x12142d587f90f22) (w 0x131c25584a70946 0x134169802500ca 0xa5c60c874880cf 0x15d43dd817f0242)))) (q (q (q (w 0x9458b87a905ca 0x1cac0d281ab05a6 0x13403385ab0ff2 0x8401284c70956) (w 0x22c44ba404d80ca 0xa1c3dd406784be 0x197c5ce82cd08e2 0xe4c19c862d1126)) (q (w 0x15d428883070852 0x24bc503859d00ce 0x1fe4251856f0042 0x5fc38580ed05b2) (w 0x10141ff815d004a 0x1942d587a9009a 0x28e14b87ba80cf 0x14442ba83931791))) (q (q (w 0x1774462892f140e 0x19c3a48c33120a 0x15bc010872b0f52 0xffc0ae80250946) (w 0x16ac3fc804d080a 0xcbc23d402180ca 0x942ce87a90aea 0x6143a4870b0b56)) (q (w 0x16ac3fc802102f6 0x57401284a30ade 0x194026840507fe 0x85412483328043) (w 0x1444657815f0332 0x14a42ce847f01a2 0x2a842b78b810756 0x226c202815d14aa))))))) (q (q (q (q (q (q (w 0x125426388eb1122 0x136010892f004a 0x160a032c0df0895 0x160a033c4f9033a) (w 0x25bc026415f85c2 0x1184010c0250042 0x6765228324809b 0x118a0f3c25d0649)) (q (w 0xd3c1d184951136 0x29da0f4c0250042 0x94010849508ba 0x32ec1bb41e983d2) (w 0x8f6026840b042b 0x1adc124c3ff02b9 0x8f4010804d08ba 0xa1e49c855e847b))) (q (q (w 0x7ec072802300a1 0x2b1c23583c303e6 0x19942808507158a 0x1a94353894b0cb6) (w 0x11740ae40518852 0x8401283a5088a 0xdd611e834f009a 0x2be44f7803317b5)) (q (w 0xe4622b898306d6 0x94026898712a9 0x8f41a7802108c6 0xc9402882868787) (w 0x20643ea87710b0a 0xcbc2cd40518852 0x20bc2af87bb0ace 0x197432a84090d42)))) (q (q (q (w 0x1d240c580e9158a 0x10a426580510722 0x204c38588190aea 0x118c1e483c30ff2) (w 0x115c012898706ea 0xd3c1c981e9009a 0x8423285ab047a 0x922028c5ab15de)) (q (w 0x8422e80510816 0x16ac3dd4021809a 0x1462d5872a809b 0x1d220f4c5ab0ff1) (w 0x16ac385423d8b56 0x45c43e81e88493 0x118a143c025021e 0x15d21bac9551976))) (q (q (w 0x23ac1c8c1e90852 0x26fc2ef865708a2 0x5740c38051050e 0x924074846108ba) (w 0x840c0823d0312 0x226c263837508ae 0x10340104287804a 0x297405683ec86eb)) (q (w 0xb6430943c38aaa 0x1fd43cf87f70f66 0x2d3c3e287f10e02 0x121403785c1175e) (w 0xdac0c081890a76 0xe4c25185c7064a 0xe1c5fc80ad07d6 0x14b4253852113d6))))) (q (q (q (q (w 0x181c43d84950786 0x841ba82871976 0x2b41f5805d004a 0x27ac1c38bf9046e) (w 0x6041e185210b2e 0x843038cbb10f6 0xa1c25584a7092a 0x11b2056c02506ea)) (q (w 0x8de2ee88c50722 0x9240f48485137e 0x6240c0823d022e 0x12ac056805103d2) (w 0x840128287092a 0xe1c4f5402186ea 0xa1e33284b4815b 0x210c2898a0d0cb1))) (q (q (w 0xdd6265836f1496 0x179a1c8c68d0a3d 0x63c0e8867b03e6 0x139427589ff0a06) (w 0x118a0e8c6751296 0x1f0c23143c38fa6 0x1254541447b8042 0x1f1c1ba8c4489f7)) (q (w 0x11ec23183c30012 0xdd603784c508ae 0x200423588c71085 0x1fcc24283990852) (w 0xdd43f2889b100a 0x115c010802509f6 0x25521bac06f08ba 0x13140128375094e)))) (q (q (q (w 0x136c2c0860286eb 0xdd4290885d1092 0xdd623084c5004a 0x7fa1e1c5ab1025) (w 0xbb4112801d0186 0x13ac02084b30a0e 0x2354265836f1496 0x19d432587d51026)) (q (w 0x11c435086591296 0x10a42288655118a 0x115c01085ab0732 0x7fe1ba8575047e) (w 0x22ac4b1806b17b9 0x384074823d0786 0x92422b857503fe 0x7fe1cc837508ca))) (q (q (w 0x1ba403c88ab0ae9 0x16ac500823d0302 0x7fc19283c306de 0x119412484570732) (w 0x129c4d141ff86ea 0x9422e846102ba 0x5742538a7706ea 0x7fc0f4846108ba)) (q (w 0x1faa0ffc02506ea 0x245a112c0210b56 0x129c2d588190a4e 0x94230845d02ba) (w 0x5761ba822503fe 0x10a436a84cb1449 0x20642f2832483ff 0x6cc0de804d00d6)))))) (q (q (q (q (q (w 0xb3c5ce88b91646 0x197432c861b0c96 0x1ea416c80ed08aa 0x10a41e1836f0b56) (w 0x30cc46542ed8aea 0x6240c2823d0dd2 0xdbc176870b02fe 0x131c1f885ab0786)) (q (w 0x26da1bac1e902ba 0x13223dc5710576 0x2e7419281b30bca 0xbdc04382d9059e) (w 0x8f44dc887f0492 0x29540c08189015e 0x841af836316a2 0x131c1f888090fae))) (q (q (w 0x1ea4012837502ba 0xf0c1b785750b56 0x13e07b804e815f 0x2e7421089270099) (w 0x92416c80ed08aa 0x195c027823d02fe 0xf6c32786490c36 0x104c53b86e90726)) (q (w 0xf0c2ba836f015e 0x131c1f883750f52 0x16ac40487d702ba 0x5fc1768248809b) (w 0x94026849503d2 0x2be1b783c2809f 0xbb61cc84cb1149 0x116414c81c10729)))) (q (q (q (w 0x186c01d82cd059e 0x11541cd865d0ba2 0xb640768619169e 0x1dc43d483c30aea) (w 0xdec24288070faa 0x12ac028849503d2 0x9240c086e907ea 0x13443d804f02fe)) (q (w 0x16ac40487d7004a 0x8dc5fd403b815e 0x121401d823d1866 0x14424a81e90b56) (w 0xee012804d0956 0x243c5a485910aa1 0x2e82026c56f0aee 0xbfc2c181e1056a))) (q (q (w 0x165c27b83570602 0x187a027c52d10f6 0x1ba028c87b0986 0x22e2057c03b0852) (w 0x7bc03585030efe 0x314265830502ee 0x1fdc3fa813f018e 0xafc4e3833301be)) (q (w 0x167449f85130a5a 0x243c261844b0b32 0x5ec01083f10822 0x1084057804d00de) (w 0x940ae803b02fe 0xc7c0dc8a6a81bf 0x1acc19c82cf13fe 0x1a2c34288330c36))))) (q (q (q (q (w 0x248c17e81ef0a06 0xa9c15a80030132 0x784632803f004e 0xdbc16c80ed0d82) (w 0x14b42cb825f0996 0x1c843cf85830a26 0x1fd43b187010fe2 0x281430f83570fee)) (q (w 0x21ec24a837b09ee 0x1340bf80df098e 0x5ec29d80210302 0x2bc037802502ba) (w 0x12543f940df8076 0x2bc01280df1136 0xd3c64387c681bf 0x2bc210802501be))) (q (q (w 0x14ac2908b5e815f 0x2c02f8b2681bf 0x7a611a85528373 0xe642658be708d5) (w 0x243e987c7188a 0x131c242887b092a 0x144c26e84f70a92 0xfc436a42378a42)) (q (w 0x19942358485098e 0x132c280868910d2 0x2854591423d8732 0x122424684c707e2) (w 0x11ac08d811f090a 0xe64434866508e2 0x5ec39387690ffe 0x31c63b411b8f9a)))) (q (q (q (w 0x29bc2c9801301a6 0x31543db83050602 0xf72124c4dd021e 0x11c4331864b13aa) (w 0xfc420b854d0492 0x5ec0c084c70dca 0x2c4c47342498a56 0x97c0f0833905ca)) (q (w 0xb4c3e78b1f02fe 0x92425185910b06 0x18cc344850503de 0x5ec1cc823d0236) (w 0x1bc11b851309ba 0x940ae803b015e 0x19645ea825c8237 0x9c01f84550132))) (q (q (w 0x78414180ed06de 0x16442c18b1f0f3e 0x845a48369121e 0x8dc295852d0a26) (w 0x1fd42658181015e 0x1f1c0bf870100de 0x940ae803b09ba 0x29b416742498236)) (q (w 0x20cc30d864b0672 0xdbc22a865d0cb2 0x1e7c172c30701da 0x131c16983f10b3a) (w 0x9242b784a30b06 0x46c3fa817f0e02 0xec057806f046e 0x1e9a08dc02502ba)))))))) (q (q (q (q (q (q (q (w 0xb4c1f8859d05ca 0x15bc2518583098e 0x23141dc804e8493 0xc04c86551246) (w 0xdbc013803f08aa 0x1e9c0f0828301da 0x12142c88583163e 0x9245a48369121e)) (q (w 0x20440c0817f0e12 0x8408d87d30fee 0x1484295852d09ba 0xec057806f046e) (w 0x23ca08dc02502ba 0xccc0a38a4f0372 0x2aec4db85830576 0x12544488b490ade))) (q (q (w 0x14b429082370236 0x5ec057802109ba 0xec037802502ba 0x6e62b788da8237) (w 0x21243e381ff0fa5 0x21243e942379122 0x2d2411b87ce8493 0xfc42cc856709be)) (q (w 0x8de0dc806f098e 0x1f3c3e382ed0fa5 0x159c26f804d0466 0x1bc49780af0042) (w 0x8dc2538495090a 0x940ae803b0236 0x2ecc36489ac85cb 0x7a41f881e118ca)))) (q (q (q (w 0x166c2a885530466 0x129c1728583057a 0x24bc11b8485092a 0x2bc0ae8021004a) (w 0x1f3a0f4c11b0076 0x21ec3e3823317e2 0x16642428495094e 0x13dc26d84ed0042)) (q (w 0x46c0f48577125e 0x9401d80af00de 0x1254502887a815f 0x8f448287a48237) (w 0x187c2e385130d9e 0x128c0ae887b09ee 0x102466080250956 0x1bc214846b0cce))) (q (q (w 0x7a624283990076 0x19ac0c48a1d0df9 0x240078013002a 0x11ac333840903d2) (w 0xec03784290732 0x130c01284ab090a 0x21ec27b85c683d3 0x33040f487c70dc2)) (q (w 0xec0438077064a 0x7a626180250946 0x170443d852d0c3d 0x130c0f4873b0e86) (w 0x7a6057803b004a 0x195c238816708a9 0x1b543238649118a 0x10a4372839906de))))) (q (q (q (q (w 0x107461b80770dc2 0x940f484c707e2 0xec03780af02ba 0x2124305893e83d3) (w 0x1dc37186e7185e 0x104420b841d186e 0x46a11bc53b098e 0x14ec3738c2f1092)) (q (w 0x2fd43e9887a85cb 0x3304172827d06ae 0x130c0438077064a 0x1d0c08d874685cb) (w 0x7a411b82e50e76 0x2bc0ae8021004a 0x4c00a41e98076 0x2cbc5844237801e))) (q (q (w 0x15342ce85830576 0xc942b7852d0a92 0x105c5aa890f1542 0x131c448889b0822) (w 0x155a172c06b092a 0xb940f442ed89ee 0x2bc01d815d004a 0xb9624a802483d3)) (q (w 0x23ba17bc52d09d1 0x2ecc3c4832501ee 0x24fc1f881e91612 0x2bc4ce85c10a9a) (w 0x2a842a4858308f6 0x15bc2638411082e 0x226c01d815d1692 0xdd601282e51122)))) (q (q (q (w 0x62c1978a43005d 0xb4c1ba82e31372 0x16742a483070b06 0x105c20e856f1542) (w 0x131c5a483f10822 0xb94448889b00de 0x2bc01d815d004a 0x192c5c6402f83d2)) (q (w 0xfc42b785e1127e 0x1e942638b4913be 0xbc0f487f50f9e 0x6942e0815d0352) (w 0xb8e01d8025015e 0x26e408b81850e31 0x5b44ef816b1876 0x6942e0802f03d2))) (q (q (w 0xb9601d8025015e 0x192c45c83f1098d 0x7a40ae82e50bc2 0x128c58f42e385c6) (w 0xb8c27c81a903c2 0x160a172c0250076 0x13e40d482e5009a 0xb96012815d0076)) (q (w 0xdbc07b8acb0fa5 0x1f1c3e787550466 0x3c00983590fb6 0xb8c24282e50012) (w 0x6942e0802f0042 0x9401d892f015e 0x13dc20b855085c7 0xb9601d80250a5a)))))) (q (q (q (q (q (w 0x4c39d898f0cd5 0x12ac43d8009001e 0x1b0c095863086b3 0xbdc20e8b41065a) (w 0x841ac84c70b3e 0x6b40f480af02ba 0x13fc01d80250a5a 0x7fc3e742e585ca)) (q (w 0xfc42b3856f1692 0xb9424284c70b32 0x14b40d6806f02ba 0x1420ffc03b004a) (w 0x6b429681ff0492 0x2d22172c0250076 0x92417282f794a6 0x940d6852d03fe))) (q (q (w 0xbda0ffc03b02ba 0x2f642c142e58492 0x14842a489ad0ae2 0xd6444d82e486b3) (w 0x3fc40242e5898e 0x20121acc9e1121e 0xda21bac4db10ba 0x9241ac83750c3e)) (q (w 0xd6617284a70946 0x1774462842908d9 0x148439481171476 0xb9424284ab06b2) (w 0x4ac027871a85cb 0x1644361810f022e 0x13745a484850956 0xaec4ef8788809f)))) (q (q (q (w 0x160c327859d0812 0x131c1f8854907ba 0xb941cc856f0946 0x1bc0ff80af0b82) (w 0xec0f4802f05c6 0xd66012802102ba 0x13c3e784290479 0x1704172851306b2)) (q (w 0xb8c03781ff015e 0x57401d81e9005e 0x157a027c0250042 0x2314350846b17ca) (w 0x132c1b783e10c8e 0x215211ec4290732 0x1eda1acc12b0cc2 0xd621bacbb31686))) (q (q (w 0xb941cc83750852 0x1704010802f00de 0x7a417181ff015e 0x940ae803b009e) (w 0x1704172804f047a 0xbc17181ff015e 0x7a401d806f0042 0x160a027c02502ba)) (q (w 0x131c2ce82bb0e2e 0x74419241ff8ae2 0x144c1b785c70bc2 0x30a415e818b02da) (w 0x160c265879f05c2 0x46c1bd84f70fee 0x7fc25184ab10f6 0x8415385710fea))))) (q (q (q (q (w 0x1cfc03781e90a76 0x1f1c3f987f1015e 0x57401d802f009e 0x1fcc02840af804a) (w 0xb8c0578c650a5a 0x13c012803b0f8e 0x319429682f7005e 0x13c3e387f3015e)) (q (w 0x9401d802f05c6 0x1f0c17b402f82ba 0x840ae80250fca 0xc9201dc02f044a) (w 0xb4c17386131676 0x9945d288d2809f 0xa3c54240518f3a 0xce416682ad04d6))) (q (q (w 0x20cc30d86a30852 0x288c34586850fc2 0x7bc17d83b50a06 0x1441928b1516a6) (w 0x1bfc076804f0f62 0xb4c5e381dd0f3a 0x15345d185830396 0xec289852d0a92)) (q (w 0x1f9c3f483070996 0x15bc36f893f0b3a 0x107420b8411086a 0x16142638b4903fe) (w 0x16ac3af87c10fc6 0x843e187e500de 0x940ae802f044a 0x140c343846c8077)))) (q (q (q (w 0x97448481ef021e 0x62c00180991246 0x9c5e38429007e 0x2e8c28985910b06) (w 0x9f413d82770c3e 0x12543f084ab090a 0x21ec27b84c30aae 0x46c3f487e70996)) (q (w 0x1f940ae87c30076 0x894010806f004a 0x1dcc3d8403f805e 0xb4c0f0895d1746) (w 0x187c2c185130a5a 0x13dc3f287c3009a 0x1e7401f83250fd2 0x21ec27b84c30aae))) (q (q (w 0x1f0c037803b0236 0x9411287e502ba 0x86010802f0fce 0x5aa012c5310d31) (w 0x22a43cb402f80ea 0x1eaa01dc8570f6e 0x1ac41f403f8996 0x14624e859c809f)) (q (w 0x1be3de8b4f0f65 0x2664057c87305e9 0x17044dc806f174e 0xcc5528a19115e) (w 0x94c1f6836b15a2 0x7bc5d08b431936 0xedc1b489370892 0x121425683071452))))))) (q (q (q (q (q (q (w 0x166c1c98a35078e 0x15f42a583770b32 0x330427b84f90aee 0x92037c257125e) (w 0x57612f811b8042 0x5720e8c021107d 0x1bc2c1825705a6 0x220c01d41dd8ae2)) (q (w 0x6843638593144e 0xc9436082830b06 0x27c04a809b011e 0x25612f802100d6) (w 0x32c04a83e507d5 0xc9457e899a812b 0x1e3c1528281060a 0xc005800d1302))) (q (q (w 0x11520d0c3eb076e 0x13c0d041e18852 0x8404a85c11372 0x95c065852d1982) (w 0x1bc42e85510a56 0x3dc0f0404f83ba 0x256581878918ca 0x164c1928a9b0075)) (q (w 0x220c04a806704f6 0x1ac36286c70cae 0x95c065852d04be 0x19e29589eb06d6) (w 0x220c07b89bd0075 0xc1419286c70342 0x26043c782a50502 0xedc001800b001a)))) (q (q (q (w 0x842e0806707d6 0x32c296825f1982 0x13c0bf82570a56 0x1bc42e855103ba) (w 0xee03581d0801b 0x3665d896f0019 0xc1c027c0210c69 0x266455e87b280cf)) (q (w 0x36205800c80df 0x25627c8b390b05 0x6862908849167d 0x3fe28583c501fd) (w 0x24dc1e682310b3d 0x37c2cc41dd8a5a 0x160c1868a8681bf 0x127425084f70e3e))) (q (q (w 0x108421487e101be 0xa5c2b085650ace 0x1b1435187e50f86 0x343ce85310c5a) (w 0x125406f41e98042 0x1fb421084290fc2 0x1cf206fc567001a 0x251408781470d26)) (q (w 0x1a0c36286a3092a 0x8441d85e31146 0x1fb40f487b10f3a 0x2a1c2c141ff801a) (w 0xc1c1968ba309f2 0x2e8a112c59d1532 0x2e7c2cb832d012a 0x1214435810f05fe))))) (q (q (q (q (w 0xa2c0ff87e1044a 0x1a8c2b380df0aca 0x84298862d0d8a 0x343f681e90f62) (w 0x10a40ff87e0812b 0x1fb401080950a7e 0x1f9c3f684cb001a 0x12541d94095801a)) (q (w 0x142c02f893f01bf 0x2543f489370a42 0x2c3459041e9801a 0xc1c1188ba309f2) (w 0x7a42b880df0b3e 0x8449b850b00be 0x3404a87e90a42 0xc5c0b44095925e))) (q (q (w 0x83c3ca40df80f6 0x7fe32d845483d3 0x5aa112c0211075 0x8f6043883b0bc6) (w 0x18e212bcae71145 0x122c2438471096e 0x1dac1b8836d118a 0xa0e1cc86cb1146)) (q (w 0xab626b84d10a7d 0xaf60c881950a0d 0x1b2c15683450505 0x228c34182bd0852) (w 0xf6422a42838732 0x18ba156c47102de 0x192c36342bd8042 0xb96207855485c7)))) (q (q (q (w 0x1b1a17bc9930d8d 0x31ec28143399296 0x44c18b4359939e 0xe5616c802486eb) (w 0x26e21dcc0d30549 0x16ac3e843c38312 0xaac05f85b4879b 0x186c19e82cb059e)) (q (w 0x1694138826d1066 0x8429843e5804a 0x112611a802c882f 0x131c2ce856f1109) (w 0x121e0d58c0088f7 0x166a245c3070579 0x160a24ec32b13a2 0x2f341e744ad88be))) (q (q (w 0xb0c5f944b38aa6 0x126e24d8a4c896f 0x169217bc39905ed 0x302c25944e98042) (w 0x10a41cc84708967 0x1e7c3ce87a709f7 0x1d2a295c7ab0a17 0x1cf439f874709f6)) (q (w 0x15262ac879689f7 0x28da056c35d0159 0x24421bbc377078e 0xbd4021801b03ea) (w 0x20ec2f1883d02d6 0x1df22afc8a310e2 0x97c0f781f9148a 0x170c186855905ea)))))) (q (q (q (q (q (w 0x1e9c3cd87970b4a 0xc47942f5821e 0xb8c36a4559800a 0x8448c87a48aeb) (w 0x15f60f783930f56 0x1e9a2c8c1a50391 0xc40cd457d8afa 0x16ba2dac5e50b42)) (q (w 0x16d40cd83050afa 0x27f4457809f15aa 0x1014550457d8f36 0x25f420587a88b8f) (w 0x23e434a85c70f5a 0x1e8c3d584cb0a0e 0x15b43d283f10f36 0x1e6c2da87a7135e))) (q (q (w 0xe4c1e2825f115e 0x1eb22e3c09f07de 0x221438c81b90632 0x1e7c3cd87a302f6) (w 0x1e5c49189330a12 0xfbc0f783930b8e 0xcc20c8b7d1842 0xc04f88af12f6)) (q (w 0x171e0bd81508633 0x179418c80050006 0xc3465345df813e 0x4e438c80210bc3) (w 0x7bc12f87970bbe 0x43c610825b0bca 0x2a6a2efc09f0632 0xa242fec1ab12a2)))) (q (q (q (w 0x83c49e80b30816 0x177c01a8983038e 0xd449985c7013e 0xc6400280030bbe) (w 0x15b44a645c7813e 0x71c4a78789168e 0x1ea22efc0031246 0x60420586d90b7e)) (q (w 0x11d41f885df0f5a 0xd41f78983135e 0xc6400187971246 0x16fe2e387a7013e) (w 0xfc420580d90f51 0x1b6459f8b0b0f5a 0x1e6c3d180b30ada 0x1e7c09b87191052))) (q (q (w 0xbec3d3809f04b6 0x51c4e280351842 0xc642df85c70006 0xfe01f850681b3) (w 0x2c2c23786631296 0x32c1f583c90726 0x96c0f782fb01b2 0x1c6401a87a51842)) (q (w 0x51c09b879f138a 0x43c2e387a70b7e 0x32e04f80030632 0x85a06cc09f0f1d) (w 0x27c06c8889040e 0x248a103c0cb0afa 0xfbc02f821b0b22 0x32c2be809f040e))))) (q (q (q (q (w 0x81e065809f0f1e 0x178206cc0cb01b1 0x1b643d4802104e6 0x4cc38c81810816) (w 0x7bc2be8797021e 0x2102099c0cb01b2 0x9cc18686530242 0x211c3d480210f3e)) (q (w 0x130c20586d90e32 0x3343cb818102f6 0x7bc2be8133115e 0x81c06c82110eaa) (w 0xc3435e41338196 0x5ec38c82178242 0x4cc5a5879f0042 0x1e5c10380d903de))) (q (q (w 0x32e04f80cb0afa 0x4843c781ef0d79 0x843cb830d01b3 0x29245c141338f3e) (w 0x1eac21484cb08aa 0x7bc3d2836f040f 0x66c2da83050f4e 0x4cc4fe817701c2)) (q (w 0x32c3ce879b0f3e 0x2c1c1ed41338016 0x142419382e304be 0x1e5c3d2892506de) (w 0x6043d685b50db2 0x5dc24a898b0726 0x5042f88af50906 0x1e6c00580210266)))) (q (q (q (w 0x246a099c0cb0f3a 0x86e0a2817702fe 0x1d5410d80d90f3d 0x1e5c18680210266) (w 0x3644fe8ad481b3 0x1e7a06cc1330eaa 0x1e941b78559040e 0x1e743cd85b50f4e)) (q (w 0x7bc2a480e10006 0x1064010825d04be 0x36406581770062 0x81e38c81710267) (w 0x86e01082730c5d 0x167a18cc797061a 0x1ea429089a50666 0x1c6424a894f0632))) (q (q (w 0xc9c5ef86bc8633 0xc3417a83190f5a 0x14001879702a2 0x1c64099810f01b2) (w 0x54601081810db2 0x12d428285131615 0xbd61cc865f11f2 0xfa18cc4851531)) (q (w 0x1e9c0f783990672 0xcce3d2893d04b2 0x152c43d84c1004d 0xcac24e859d0ada) (w 0x1e8c3c4828913a2 0x9e12885fd0f36 0x35e1a182dd01ad 0x12d433388330bb2))))))))) (q (q (q (q (q (q (q (q (w 0x9c3d6848f0646 0x1d4c3cc87a10f4e 0x9e12f80210db2 0x9c1a1c92f1661) (w 0xc3ce81c70666 0x1be4010810f002e 0xc6414340278f3e 0xfe1cc803f0d12)) (q (w 0x35e247832301ad 0x144c3238b0b09dd 0xfec2a2836b1646 0x9ec0f187a9006e) (w 0x1eb43d2803f18ae 0x18b42ea869501ae 0xbec12f87a705ea 0x97412d85e503de))) (q (q (w 0x5440a3879f004e 0x5fc36c80210df2 0x4cc08782070302 0x1e843d180d9002e) (w 0x32c3ce87530f32 0xc3415e40278e32 0xfe0b98026806f 0x35e1b785a31075)) (q (w 0x19042bd843513e9 0xfd41fc83570aae 0x1ea42dd83f1160e 0x9ac13787811172) (w 0x18b4434825f04e6 0x1e8c298883b006e 0x1d4c3cc879b0f42 0x840bf86f90f4a)))) (q (q (q (w 0x2c1206cc06b0f3a 0x124c3d689070d3e 0x1e9c24284c3092a 0x131c1e28a828267) (w 0x8141298133149e 0x262c21780d3060a 0x26404987550f3a 0x1b6401f80d90f2e)) (q (w 0x32c38c8027011a 0x55401c80a88267 0x17344628471023e 0x193c3238489091a) (w 0xe61cc83dd0e2a 0xfc426384850ed5 0x4cc3cf84290072 0x1d4c3cc87a10f4e))) (q (q (w 0x1be405b806b0f3a 0x23436c802102fe 0x24c04c87550e32 0xd0a01cc0cb004e) (w 0x24bc2ca40a988d2 0x1e7c23e8495066a 0x168415080d30152 0x1e5c01c820f0f16)) (q (w 0x1c6404686d901b2 0x24c04c8755007e 0x25aa01cc0cb004e 0x1dac530836d07ea) (w 0xe6456388e50a56 0x1e643d084690852 0x21a43d5879d0ea6 0x1e9c41d86650cb6))))) (q (q (q (q (w 0xf741298b068267 0x2a0c1c983050792 0x262c4b88a4f01a6 0x32c3ce81330f3e) (w 0x2dc04686d900d6 0x115c04c80930eaa 0x1e7a099c83b10d2 0x168406980a9124e)) (q (w 0x1eac01c84c10266 0xfc01080d90f2e 0x26404687550db2 0x32c38c80270126) (w 0xe61398326804f 0x2442013c17b004d 0x75400c82270566 0x4241a080bb020e))) (q (q (w 0xe144c3403f82da 0x204a054c3eb07da 0xfc19e40bb8996 0x32e01088a2807f) (w 0x36640e848f0e51 0x1cfa099c3390a0d 0x54656384531876 0x1eea0aac9a70f55)) (q (w 0x29c20eac7f90256 0x4ca09ac1350426 0x7bc46b41e38042 0xa1e01088fe840f) (w 0x320217ac297114d 0x169c41d431990e6 0xce622280948667 0xd0e5ce88951525)))) (q (q (q (w 0x2a4a1b6c5230c01 0x2bf442a43859602 0xc2c5fb816a87b7 0x102407a82d505ae) (w 0x169441f80250c5e 0xc242d943f58042 0xfe60b3831705e6 0x20f444c8bd71839)) (q (w 0x16942e180db07f2 0x29fc3fd40db8042 0x20c06d43f9821e 0xfd418582d700fa) (w 0x14c4316833f0682 0x62437543f58042 0x16e1d5805a8833 0x7965fa81e510b9))) (q (q (w 0x179221ac17f0e95 0x76e107825903b6 0x12b2222c2d90d75 0xb845a185710a4e) (w 0x3dc44e89de85c3 0x122641388c288a7 0x1f9a246c2770eb9 0x1f843f687e9151e)) (q (w 0x12b6133897c893b 0x1a20f0c36f03c1 0xcb41fe40698796 0x18c3fb43cb894e) (w 0x18c39443fd8ff6 0x158c21483fc80c7 0x12d64bc87e087fb 0x130601089750c5d)))))) (q (q (q (q (q (w 0x1b3a277c0870e89 0x99c2a3452b8646 0xe0426745498042 0x221456189fa8703) (w 0x156601a89ae899f 0x15f61a6834f07dd 0x16461f783c507d9 0x2c5a18cc319111d)) (q (w 0x2d8429a859d8356 0xd7c2b780508b47 0x169e27c855680a3 0x242a064c0c902ed) (w 0x99c62f45b589ba 0xd5e1b083568b7f 0x2f022e3c5a91525 0xe3405645cd8b56))) (q (q (w 0x1461b38050815b 0x2e3a1b3c3d11979 0x2db424443d18b56 0x176666089c08913) (w 0x8222efc8b5167d 0x64451f41b18362 0xd0e2d483428413 0x14ca170c1af05c1)) (q (w 0x27c5b945338b46 0x4d600581348b47 0xcfa267c009099d 0xd6c02845e18042) (w 0x16e007805a80a3 0x5aa1adc20f0b29 0x165603a82650bb6 0x277a06fc0df02d5)))) (q (q (q (w 0xeda098c1310082 0x71c12a43b78792 0x7414f42558132 0x97c5f045db8082) (w 0x17f626984e68be3 0x1806238855d1705 0xf7e5c68abf07bd 0x1b843fc8bc50fe9)) (q (w 0x68e0d1874c8c07 0x2f12305c0790dd1 0xff447042e385c6 0x89212bc2570d42) (w 0x31642a843fd8bc6 0x194429180ff0aaa 0x154608b871881ff 0x1b42309c0ff0465))) (q (q (w 0x1faa30bc74904e6 0x1efa30cc749010e 0x188e471871b0646 0x113a246c27b0919) (w 0x2bdc241462586de 0x8417a463188fe 0x4fc01a819685eb 0x319c3f541978bca)) (q (w 0x1e9407b87448bcb 0x6cc0de81e68c67 0x110c41388d883cf 0x1e9407687068887) (w 0xfa312c62508a2 0x9ec2d3403f8082 0x26a459486328b4f 0x113c4a18451089e))))) (q (q (q (q (w 0x163411485b2889f 0xcfc19e81d30b1e 0x11c1108208867f 0x184231cc2f305e2) (w 0x2a8a308c711061a 0x185c317464193a6 0x192600189ae8c8f 0x1ca2325c17f0e71)) (q (w 0xe641ee464f861a 0x45c5d5871a8ca7 0x5a232acba70f66 0x282436c46599562) (w 0x20ec07b85e30f3a 0xc34337465d907a 0x198616c87008cbf 0x204a323c0210c8d))) (q (q (w 0x207c3fc8819151e 0x19c607680d68cc7 0x83c1a9834f0a21 0x1ac40f885b28ce7) (w 0xd1a0f8c2d505ae 0xa5233bc1f700fe 0x11844fd429581e6 0x73c273445d88ba)) (q (w 0xd8c1b6446183b2 0xda449582ec86db 0xc3442087668d03 0x3fe53380fe8d0b) (w 0x1a1e3dc84cb0f6d 0x1922344cb2b0f4d 0x27c12e878f006a 0x19260fc884e84bb)))) (q (q (q (w 0xe2e53c838b06d1 0xf82345c67f09e5 0x17ec101469790d2 0x114e03584528d33) (w 0x1a6e2908a110465 0x1a7e206840b12ed 0x20aa352c25f110d 0x1d456946a789da)) (q (w 0x1f643a586eb0d6b 0x1ad613286b48d6f 0x13443f88b871015 0x61439346bb89ae) (w 0x61438346c18e0e 0x95e12b88a28d87 0x1b263728a8f0dcd 0x1d1439f8a8f0e8d))) (q (q (w 0x1b5636486e08d97 0x247a36fc6b50b49 0x25c26446e38056 0x69c4c644c98006) (w 0x114e1b584528dfb 0x143238ac1890d9d 0x1e642af45398a72 0x64405f82c50f42)) (q (w 0x188441e826f0552 0xc3c19386350d7a 0x9cc37345a98b52 0x1c7e0c38ae88e2f) (w 0x83c29c8b3514f5 0x264049863e8e6b 0x1d0e5b287ec8c7f 0x2e1202dc05b18d9))))))) (q (q (q (q (q (q (w 0x15a440a476f865a 0x1e4c2d2861b0f56 0x1622b4c70d0042 0x105c31640598042) (w 0x1e4c13284188ee7 0x5fc35b44198ad2 0x1e4c40587750312 0x106620c85690042)) (q (w 0x15a619181850e59 0x106601084190b49 0x16cc06f81110b59 0x30423840df85ae) (w 0x20ec3328125107a 0x11c60bd88e88223 0x96412f83950f55 0x16ac0bf870d0832))) (q (q (w 0x83c3c58173103e 0x966183841908e2 0xacc00c82eb053d 0x41c08482cd0082) (w 0x174430d81550d26 0x1eac07b87d90812 0x14453b40198e96 0x102455987fb0942)) (q (w 0x23a43d580210b4a 0xc1c20c8b330f7a 0x14649782590e96 0xeac0f38a630b3d) (w 0xbac3fd82d10942 0x1e2c3de88e91566 0x1a4c0aa810f00d6 0x186c02887ab01ee)))) (q (q (q (w 0x106401085a50812 0x205412c874b060e 0x20f417582cc80a3 0x41e2d2861b01ce) (w 0x5a2084c0211079 0x79e3ec816d0bb6 0x966640887315e1 0x177a0d0c5c50341)) (q (w 0x8435e429f94be 0xe5601088a68567 0xb32238c2050b39 0x1eac1f280e703ce) (w 0xc3418d81810e96 0x62438f870d0e5a 0x9cc2de85e30dd6 0x1dd401286c51076))) (q (q (w 0x112a0f3c5ab1016 0x3c415643e58ae6 0x17c4d742ad8856 0x17c414442b87de) (w 0xb202fc64d0b5e 0x14d45b0859d834a 0x7a42e387bc8a6b 0xfb20f4c4190fb6)) (q (w 0x16ae2ab825b16ce 0x20f431a82eb1131 0x1d3c56d42eb8042 0x17463ed880d10f6) (w 0x614396832315f5 0xc1c16c870d0ba2 0x176e010862f004a 0x1fb235bc25f0ada))))) (q (q (q (q (w 0x9cc2ed46718ce2 0xda420989f30dd6 0x176a209c7db101a 0x106437582730a6a) (w 0x207c20983630d6e 0xc1c4d84413898a 0x23dc5e188990f7a 0x1c3407388dd05b2)) (q (w 0x61c0c4874b0e5a 0x1024298862d0302 0x2c443fd44c58b4a 0x194c474863f076a) (w 0x24840bd825b16a6 0x2504167874b0366 0x169430d881b0832 0x943f6883b10d2))) (q (q (w 0xb640768635060e 0xfe41ee43b58e1a 0x1d2c03b8a091476 0xed40c2817f0e5a) (w 0x104c20584110fda 0x21a426184c50dd6 0x842d2883b0812 0x25021dac3f10d6e)) (q (w 0xfe6375802101ee 0x17442ab857b098d 0xb64012863504be 0x841da817f0e1a) (w 0x28c21fcc3f90e96 0x1744411858f1456 0x1f6c406848510f6 0x119438644138042)))) (q (q (q (w 0x1316010802505b2 0x6241fc82150fd9 0x287c0f785050726 0x1b1c4a5881b0aae) (w 0x131412f85550a26 0x18b435c8413098e 0xed420c80210a62 0x1c3410a867087f3)) (q (w 0x7bc282839307f2 0x155c2aa8a1f0a26 0x131c22b84c504be 0x18b435c894b0826) (w 0x205401085310d8e 0xfe620c83b51036 0x8429886b90c29 0x121443d872d1046))) (q (q (w 0x1f6c40684c70ea2 0xfe440f83b51036 0x5b416c803e876b 0x1d2c38680e711ba) (w 0x9cc37581810312 0x131431685cf0812 0x115c01085310b4a 0x202c3ec8775076a)) (q (w 0x18d201fc3f9103e 0x62438682d903ce 0x1fec482843483cf 0x23a4299859f092a) (w 0x15a441181850e5a 0x9418382d90e1a 0x79c37582730c5e 0x102401f835d0a76)))))) (q (q (q (q (q (w 0x24143fd41e78b4a 0x5fc5a4874b092a 0x1f6c1af835d08be 0x97c1ab43b5901a) (w 0xed438682d9004a 0x207c2d284090e5a 0x621dac03f03ce 0x131c16c8bc308ae)) (q (w 0x6140bd84ab0e1a 0x14c431685a5076a 0xd7c0f3881f121e 0x2abc40687db007e) (w 0x20340f3881f121e 0xfc1af835d0fb6 0x1d0c3fd40198042 0x24140358077021e))) (q (q (w 0x1bac3a581550d26 0x6140c4817f0e5a 0x1c3400c87db101a 0x842d2840905b2) (w 0x208c0d08050807f 0x940f4830704be 0x14c4316803f0c6a 0x6600c880d0042)) (q (w 0x1eaa012c54b143d 0x109c2b240198032 0x1a3c2d685f70526 0x14f428f84af0d1a) (w 0x11400f822903ae 0x2d8c127891d06fa 0x1b1c33a85a50c12 0x4cc1df88a30d42)))) (q (q (q (w 0x4c40b4403f8996 0x15544198a2a80a3 0x48423785130cce 0x4c6187848f10ea) (w 0x1bba099c0210ed5 0x9cc366415582f6 0x2bac12082f083cf 0x7e414641e9852e)) (q (w 0x1b6403b879c851b 0x1c2c07687a88527 0x33e06782b8876b 0x2ffa1fcc62705a1) (w 0x102c1f5441386d6 0xd3c4cb87c28833 0x12544484427869a 0x11be2ae8018886b))) (q (q (w 0x13a2257c06b0f1d 0x147e16884c58c36 0x14043b585870a7d 0x841cc86c71296) (w 0x14d607b81d08a63 0x18ba2a5c6170235 0x15a601087bb10a6 0xab211ec0210479)) (q (w 0xb5431c42ad824a 0x1d822c3c1d3052e 0x38444c451b8a36 0x1e45d2458f8042) (w 0x182c3f545a58d7e 0x1cec04387c28b9f 0xd0601083408ba3 0x150a2a2c0210a89))))) (q (q (q (q (w 0x842c545438042 0xcf6010833c8b17 0x22622a3c0210a8d 0x8436245db8042) (w 0x182e01086c68bef 0x1e022adc0210ab5 0x8442246278042 0x14fe010853e8c5f)) (q (w 0x2f0a310c0210c41 0x8448c46358042 0x18fe010891c8c73 0x22a2333c02111f5) (w 0x8425e46718042 0x1a360108c16897b 0x259a2ffc0210bfd 0x841a3468f8042))) (q (q (w 0x1ade0108794868f 0x2b4a189c0210625 0x8443546bd8042 0x1b1e01087668d8b) (w 0x35a2afc0210abd 0x8414140d78042 0xbde01082f68507 0x2bfa2bac0210ae9)) (q (w 0x8417146eb8042 0x1656010859485c7 0x1972386c021187d 0x8410b465d8042) (w 0x1c7e0108b24842f 0xcfa1edc02107b5 0x8433b433f8042 0x1b7e01086de8cef)))) (q (q (q (w 0x1ad212bc02104ad 0x8434246b58042 0x41e01081068d0b 0x2b22088c0210221) (w 0x8401f472d8042 0xe160108384807f 0xa32098c0210261 0x8842f040218042)) (q (w 0xb142d9830b05de 0x170c41982d705aa 0xf6233803c851b 0x1802177c2730235) (w 0xb6402744678732 0x24c108878e8c03 0x131416740938006 0x131614b85da8423))) (q (q (w 0x1d0e30584cb17a5 0x140a3a5c7e70fd2 0x182c4a582f71752 0x1ee431787b68ec3) (w 0x15141c085428ecf 0x1edc62d87968703 0x1aac21b476b8f72 0x1ea416c84c48eeb)) (q (w 0xa5c38f44c58e16 0x1dfe0f781e28e3f 0x14fa3c0c9650a89 0x2a24344878d8ace) (w 0x796253841103ca 0x1141c086390f4d 0x16dc289852703de 0x67c053859f1536)))))))) (q (q (q (q (q (w 0x414183831f00c2 0x9cc08d82bd05b6 0x1e240e581e50f52 0x118c25383cb1532) (w 0x1e8c3cc87530f42 0x1a542e484290f36 0x1c645638023082e 0x2b1423286f901ca)) (q (w 0x115c3cf82250cb6 0x40c0308156814f 0x484363862705ba 0x1e840538797061a) (w 0x175431687990ea6 0x1c645638023082e 0x2b1423286f901ca 0x115c3cf82250cb6))) (q (q (w 0x2b1423289b9106e 0x1e7c22b82250cb6 0x118c1b3891680c3 0x18424a879b0f46) (w 0x1e7406b87a480c3 0x1e6c2318493153e 0x196c562879f0f46 0x2fca053c457044a)) (q (w 0x19ec3d286890386 0xb6c2d985e70bde 0x9cc137826504d6 0x60436c88871396) (w 0x1c643a987a1130a 0x17dc35984170c5a 0x16b4191833e8207 0x1e7c24786c5023e)))) (q (q (q (w 0x26e407280eb0206 0x29c23184650df2 0x1e8c3cc87530f42 0x1ae431687190f36) (w 0x18603087ad082e 0x2b5c0878c9d0f39 0x10840c386d9137e 0x196c56284510f3e)) (q (w 0x12a437c82250bc6 0x1e8c2318465175e 0x1cdc03084570f36 0x39632b85f6814f) (w 0x5ec05340eb958a 0x9f4176406180c2 0xee4dc803a814f 0x40e3cb83850f59))) (q (q (w 0x4163be80270e6d 0x1e9c344851506b1 0x17843cb83210e6a 0xd0416e82db0efa) (w 0x1b6436f82730072 0x252c0c281870df2 0x1eb420b860b0c5a 0x1cdc3cc87530f42)) (q (w 0x47e3d4892f02f6 0x105c15e86950f01 0x131c36c83f104e6 0x1ea408f84ab030e) (w 0x26e40e8411f80c2 0x55e39b896d0526 0xf6c0e1cb330f2d 0x7961ea807711ca))))) (q (q (q (q (w 0x7943ce803b0831 0xee11288690e6e 0xe4c0f2c42908d5 0x19940f2426f8f3e) (w 0x70c3d341e5844a 0x1e74149839907b6 0x1ac22c89da8387 0x70c1ea841906aa)) (q (w 0x9bc01d81e50776 0x89436f86650efa 0x1cdc3cc87530f42 0x1be436c853b125e) (w 0x1d3c24b879f06f6 0x1e8c0c28157090a 0x61c030817b0f36 0x182a01dc019023e))) (q (q (w 0x1e4338411f8cea 0x1e612f8277064a 0x1a3a0abc2d902b9 0xd3c3d78481021e) (w 0xb0c2b041c386a2 0x1ee43438b63009e 0x17dc35186b30f6e 0x158c0878c5283cb)) (q (w 0xf140f282970d1e 0x17dc35185671452 0x70c27b8aa109da 0xc1c118892f126e) (w 0x643b7852d0b3e 0x154c24a899d035a 0x14b424a859f046a 0x14b4255859e8387)))) (q (q (q (w 0x2bac39c41e58662 0x12dc21b42359772 0x17ac2dd86ab0cfe 0xa7a137c2d505ae) (w 0x9bc0ae804f060e 0x14ec3d787b50eae 0x1acc296821f0b0a 0x301a149c5f70d46)) (q (w 0xbb60de82dd84c6 0xcc60d282050059 0xc940de85fd05d9 0x14ec08d815d0662) (w 0x5762fb86b3043e 0x57413782c30bf9 0x159c2b08193051e 0x14ec149832d0b36))) (w 0x1acc296821f0b0a 0xce20aec5f70d46 0x774119824907aa 0x77629681ad09fe))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,139104395919567),(8,1026919682631073939),(10,657604719695413264),(12,114),(16,20771357899574858552920570202153041951),(18,1085497817961980074),(19,11745353782),(22,96768768688296),(23,1288055334031802385),(27,3959816221),(28,68727060520977),(29,1286198),(30,7416419864085382987921),(31,1382802750310584181911351040286974821047517218),(38,9335156015712192626882),(39,491576),(40,389297982911288834015222608748924360605702),(41,15839617194),(44,3758481425),(45,71032804635591001771557038),(46,66800641758581733673123996),(47,70730204160226479834251398),(48,14563565622),(49,916146356987535491015058538524),(50,4949452702198146668784348896100498),(51,1548344),(52,111611974221965),(55,10552519497145680912406),(57,72846414689906435489808560),(60,72844311558362866643296273),(68,1582191371073917348503010435743750),(73,129204361617547),(74,139104395919438),(81,8855274888140710928435),(83,1085481872895893649),(84,8412710712440176369806),(86,1053970420540760265),(87,1292566082363932698),(88,9298244509317235081419),(90,62871780364736984255660168),(93,1080927140004585571),(100,6936818032266620067982),(101,416),(103,16443138203),(104,120960977551507),(107,56630755057686),(108,9298212941231439978587),(109,136123914096138964260731154650329780404230),(111,26125456894393832926306953222071927337215678562310),(114,343),(117,63228026224662),(125,10604445847),(127,72846451628441024945823924),(129,138550947807286),(130,3624255518),(131,2250768520160596975641),(132,2080587798),(136,50032745373715),(141,458800),(143,359),(150,122407096840672632358789126),(152,72845455040316057116434461),(153,481935743771099215),(154,1058448727440834699),(168,12618554818005236908102),(170,87421375184920),(171,11878719513),(173,1085463728873414798),(174,626470504042125620598811344951),(175,1099005866924220569),(176,76170370389031857075880091),(180,157232243359766),(181,157232243359758),(182,157232243326990),(183,1288046537603203086),(198,80273610948643),(203,4766859013517517274544288597885006),(204,873792345753075846),(205,873796744135131270),(206,7158129427602614665262),(207,14905419600110310195234),(208,9335137998015148032176),(209,9297870661063897899023),(216,8412526041763293757582),(219,2089335797133173826439968242941962),(220,16980476117),(225,1139543211574140983),(226,10847144907794660253702),(228,11275657350),(232,2080555022),(234,8855419042361449373723),(237,1058448728514699406),(238,9335137998015014060205),(239,128104850071694),(240,12618090917005437296662),(241,58830449360938),(242,139104395567261),(243,684626315781218328),(244,6369444173129812637842476311650351),(248,7870322672225898957079418149060642),(254,13355924648406880313355),(255,235850747658262),(256,10994736874783114616842),(257,10994736881380184383498),(259,94016633266226),(260,262473513392659557448776220682),(261,1085496717980688557),(262,7158178969948368552070),(264,30790016876566),(266,114363102478536),(267,50031738830877),(268,1053937981860438154),(269,7583793169),(270,932332544376094855),(274,428),(282,93698613920561147794612262),(283,107212048482320),(286,43433863667738),(298,6494042137350383067271),(299,1053962167357694002),(300,4611951758295274070030),(302,8634058125026035843231),(311,4126125166682962754164105734556009662746296354),(314,2271877479334687806636249575604240),(316,788223404620783751),(320,132505044066449),(321,4612203991214515150879),(322,131953275027600),(323,481918149437308975),(326,8783244030076981211564326233784343),(330,1396148323769171987),(334,1338782651207984607975840436797446),(335,9335137998562622144688),(337,12483723443),(338,12081062034),(342,104584702257691367454269459),(344,1819518574713471015),(345,32989308600346),(347,139102986346675),(348,16443138194),(350,491568),(352,127558181429432),(366,487302960712060675306353483506986502111266),(368,76473229105281717518114969),(369,508963388043436046),(370,1085497266461343889),(373,265743168031678486),(375,7583760401),(378,517946396431958042),(379,486447589735653418),(393,56220843398669593917972511),(394,960671695881713977011655163933),(395,117570471175457090184601610),(396,4611951758295274070038),(402,1425454),(403,8389091376),(404,2515266397298923014271456770277404),(408,102816149790893),(409,28723617905),(412,76473450479740093753475150),(413,1441220604195176496),(414,21475328056),(415,960756330244797695202607726626),(416,21475295280),(417,4612203964823887077398),(419,463901001343385614),(427,16174882992),(429,76170997623352613364146330),(435,15906595021),(438,8892389114798654726338),(442,963137299869344482792659181591),(443,70730314890235468211355842),(444,1026922431410167961),(448,7464206541237453734074509424951330),(449,68916852324294334302339214),(453,71032804604064704868483266),(455,131952066560024),(456,14315231909132372639788),(458,32438948806682),(459,2150183023526277184971203076702218),(464,12175256455500821782538),(467,1085496717511073962),(468,8855279415932480438384),(473,995415378242396298),(474,131951596797975),(475,1067481769178652810),(476,14161445043),(481,10604388375),(485,139101979762861),(486,7583760431),(487,9298244509318241452204),(488,1441220607818981405),(489,71032730817083462227730600),(494,1504246261309063182),(495,12323479003402921959438),(496,1504245711217672206),(498,8117540287063797440660),(506,247611886577249404253492232223),(508,93697617778333783217717263),(510,287),(513,8412670175645416308881),(515,132506990534857),(516,3547423),(521,936862531476611143),(522,8892357580805304238225),(523,413),(525,1085484071449370769),(529,247615513981974117185715519494),(530,1612416773058781222),(531,16174833742),(533,8634058125027579355278),(536,1080951329259986999),(537,14631461010),(538,16980336835),(539,112443752373284640605503538),(541,72846451538343741617324062),(545,72846340947973834647601346),(546,247725469376651278),(548,851276548451680424),(551,1540344332862292050),(552,188022394601494),(553,896294946431492127),(554,188021991850006),(558,1058471271321952450),(559,1026940025743884441),(560,1612345298024603689),(561,125358889861314),(563,7343088965789655503642497999257626),(566,1558296054712647706),(567,6644457523),(568,139100771705005),(573,76472970796833586026135740),(579,1139542662825083061),(580,1085489020795371696),(581,1548336),(582,8892357563211104788655),(589,581900735316453022437379367069),(590,13651644576718465384498),(591,9298240006267967594703),(598,13577366650333239574575),(599,96218677035023),(600,1135028616763613340),(601,623994626214584608231733461167),(602,103371201285271682999320598),(604,15369699480),(605,138549002207248),(606,43433863667734),(608,131953073455164),(610,8855121765753380364310),(612,113812004266123),(614,503638508409663170661393010583121042931746),(615,8670996651920654975111),(628,432),(631,711624821519540239),(633,1621357445551554600),(634,10884029392041627942946),(637,104580717454789898750115866),(638,131957033337000),(645,104580717454789895864631322),(647,71335294263840300300902575),(653,62265066808017147323080719),(654,1026941126127993026),(655,30239925518358),(661,702640715096104976),(663,8892285521011236274349),(664,37783175096033157212422223),(665,1080994218401956027),(666,3691241486),(667,1135037413930541228),(668,9298240006267967348906),(671,63779392733266),(672,1396146123604959254),(673,1657386792527921200),(674,1657386792527724592),(675,1657386792259289136),(676,1657386792259289135),(677,1080950781651648542),(680,702611573272993819),(684,70730204160208885702017159),(685,940939013525403965817992208413),(687,145657469730896578290034604044681771958290),(692,1080966175620202544),(694,130307833077937),(698,481941791085035599),(702,13893132430),(707,52174531574135881641439197620817240110),(708,1085463728604979342),(709,1711436585663037500),(710,1711543788650594357),(711,83016886444082),(712,113813212414094),(714,270241818246070289),(718,96768768712874),(720,1058448728716075162),(721,70730204160213284889378950),(722,927820691229958159),(723,132505111224489),(724,4612167936025190154257),(725,8892267506061763010702),(726,14351864145614343323654),(727,113813010628742),(728,14647012050793696149510),(729,14315123789751604543522),(730,130304208887976),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,3449143),(735,8855491099951259574315),(736,1139543208419901470),(737,3547451),(738,1139543212648112304),(739,175930249535544),(741,3514641),(742,175929444237359),(743,8855364976076176875535),(744,927848736225615887),(745,932341891634348167),(747,3514653),(748,9298244509318241820880),(749,30790016974870),(751,1139540461520175292),(752,21475328048),(753,3514655),(754,131955220676679),(756,12212194965348715659298),(757,14794739135668052885538),(758,122406174417886809864421391),(760,96218407903247),(761,3186987),(763,420),(767,355817359065563153),(768,4026982425),(769,100954161356840806317154318),(770,856730677555827116400691798094),(771,16175112399),(772,3547439),(773,424),(776,94906506713487256041439262),(777,626470506330030860124707995828),(778,14020088508102268911645),(779,1080950781651591198),(780,8855364983772758269967),(781,3547447),(783,132506990543049),(784,32989308665882),(785,138550948626493),(786,1540314641350672463),(788,1135020366264647741),(789,80273610948709),(791,517972787932479526),(792,120410080493714),(793,10604036119),(794,175925887426585),(795,1053944571010342955),(796,517972787932512298),(797,711649014735487006),(798,80273610948710),(799,26391433527334),(800,72846193333481700828184770),(801,1950085030084952078),(802,1134993977985441822),(803,1080950781651681310),(804,91277847448039477437923375),(805,102264849514526),(806,13423403142),(807,1053928081825701947),(808,129207784546474),(809,12322906976431257542670),(810,8043618172539943247899),(811,3449175),(812,3394610782210705539094),(813,3514711),(814,113259361591322),(815,62126366777373),(816,981868287690743863),(817,13651671607113128214578),(818,3514715),(819,175925618925585),(820,1080944184179867760),(821,702641815480746012),(822,1053922586415644778),(823,7583793199),(824,463901001410535438),(825,129205704024239),(826,3481959),(827,3800385095994014294027),(832,72846193301955953479401648),(833,3416427),(834,265743167159246874),(835,1053944575104409658),(836,128650578780214),(837,1837530227665338408),(838,175925551767569),(839,517946946456313882),(841,157233854013466),(843,1932087675817869326),(844,14905446625006609326090),(845,76473450479738995382894798),(846,1053957225595887754),(847,114912857038895),(848,3416435),(849,3449203),(850,11879292957),(851,1612416773058781282),(856,14315123789751940145186),(857,3449191),(858,130869909619361766283927569),(859,11806790008317905551416),(861,24832065637),(862,1072086299601816100144589037582),(863,79167991635984),(864,6845333528),(865,10536927256),(866,63228093358106),(867,175925820325917),(868,111834272039161269097742352),(869,111834272372451282633768990),(874,111834272372443586052374544),(875,122407096840658888262115334),(879,3689646078158121984017),(881,114363102060679),(885,17044175241230),(890,684627416971264024),(891,1085463728806281351),(894,131953543487632),(902,11807051246232075173935),(906,85772174852112),(907,1053921485226065969),(911,4243233054552609906714),(918,270248416456818714),(921,129207784521837),(922,9298240006267967332527),(929,517973337956999210),(933,8634004031248475471914),(935,1026942224498704541),(936,8412688189493700214941),(938,80273610948662),(940,837749804301860922),(942,1026919683100868776),(944,8043298389475321307178),(946,981864992377716826),(947,8633913959253377761318),(949,108207494769468566795665455),(953,321),(954,120906233110587044828446770),(955,1053958323832209555),(957,1135006073687965820),(959,94015425626186),(961,14905419600110645796898),(962,986403780672577695),(963,102816485294234),(964,98967590600758),(965,1058449279075868826),(966,134697892724818),(967,96218677100678),(997,1288072927828500497),(1044,8634058125027780444298),(1046,1135028614817284268),(1048,1058459725644046478),(1049,3547457),(1050,131948911910951),(1063,11142297321521979711530),(1064,175929444204591),(1066,1288079525166702606),(1068,113812742217870),(1071,7490080713748104462364),(1072,810742502202212376),(1074,1139543212648317130),(1075,134155989352601),(1076,3514703),(1078,58639506901844915670564998),(1080,3416379),(1083,1134987379708313724),(1084,8412710713539755106498),(1085,1139536064882999490),(1086,1139531116141191322),(1088,711647911263723535),(1089,3481903),(1090,1026937277300465858),(1091,8389001245),(1093,878304192523108507),(1094,927828394320977935),(1095,1288061931101593622),(1096,14765744323),(1097,3383607),(1099,8634058074443668545626),(1101,16980418780),(1104,2066283061724846440470),(1110,3416445),(1111,932341340804694166),(1113,14315123807345938333762),(1115,986391133402873998),(1117,842269348257251467),(1118,8633913992795529773222),(1119,103366643630131),(1120,139102919475354),(1122,3416411),(1126,1139544862318485692),(1127,120410483581133),(1131,68723436568618),(1135,119854485782611),(1139,102265051201597),(1141,14698537165),(1142,8633787858466026315806),(1144,837756402579324955),(1145,8634062628074497917066),(1146,3481969),(1150,563012083009732650),(1152,119852807610407),(1153,68727060521007),(1154,1288079524898267165),(1156,102816753819802),(1158,8633918497494601515146),(1159,1085492868750647490),(1161,2170465435547780508135207559380998),(1162,11142315338119445266446),(1165,10201784459),(1167,936862532081139847),(1169,8633913992245169733770),(1171,990912328639144095),(1173,8892357580805304344770),(1174,13208332681418425950255),(1175,227),(1176,129207784136843),(1177,1058466322848465038),(1179,1139543212648317098),(1182,1058448728581857422),(1185,113260301443102),(1187,139100838338653),(1188,990912328639144083),(1189,3481963),(1191,1139531663749259406),(1193,96218677321870),(1195,8633913992245169840270),(1196,11585073225236054728730),(1197,7157994304219489812526),(1199,16443400338),(1200,1085481323139809415),(1204,14698438810),(1206,132505916866767),(1207,1139543211574493391),(1208,120411087610010),(1209,1058466323049865370),(1210,131953073455153),(1211,131951059410991),(1214,13577366650333239574576),(1215,129207314784410),(1217,936862535235526815),(1220,936862535503962271),(1221,8634062630277010899082),(1224,1026942225773822146),(1226,932356186829086879),(1231,1288061931101593625),(1232,22951780374),(1234,1139543212648267957),(1237,7600896314770914394139),(1238,1053941280395296874),(1239,8634058125027579117706),(1241,8855274911783164182555),(1242,1058466322915647686),(1243,139104597270716),(1244,10604445719),(1245,648548036309671951),(1250,70730204160225930347012234),(1253,175930249510941),(1254,986391685037965471),(1255,13356005721448725102666),(1257,132505849766095),(1259,1139539913509298381),(1263,157233854013454),(1265,87421309042822),(1270,132505044336775),(1272,846779546028318867),(1273,15906570445),(1275,936862535369900107),(1278,842260551895662646),(1281,1396146674501828639),(1283,9335151511563212128460),(1284,1288072926217846801),(1285,1441214006856900633),(1287,15089999657227509891106),(1289,8670987648019868237962),(1290,2028448958170856148560897942634506),(1291,104576695564619044209549341),(1292,981886983818403975),(1295,128104917229738),(1296,130306826453197),(1299,103366643761299),(1310,1139544860908806301),(1312,9298240006267967471818),(1320,113813011087375),(1322,626470204061682465020520759490),(1324,76171182131347190535807180),(1325,76472970792326687394119834),(1326,132506990485703),(1329,130305953980587),(1330,1378133375638200343),(1331,1085496717980950733),(1333,13318999609771288756258),(1337,102815746965650),(1338,1139543212648243401),(1342,247605539200129040543652315146),(1345,8634067138824843673804),(1348,1139544862318362829),(1349,1540294299177181203),(1350,1085496717980852429),(1351,13651108587333000847410),(1352,8670987639222433071242),(1354,175930249535536),(1355,1139539913106481325),(1356,139102986395829),(1357,103366643843242),(1358,986395533261389980),(1360,76473265980769211464089794),(1363,13651153627726985224245),(1364,62266173752289652630487174),(1369,1288079525166899231),(1370,9298244509318241714379),(1371,1630397080533745738),(1372,71637525718743957460500651),(1374,10552375365460568563734),(1377,936862535436583047),(1382,1135011021960085660),(1383,1135011021960126620),(1386,102816082509963),(1387,1288072926217814033),(1388,113812541137055),(1392,1058470171944542378),(1394,11031603344631304355874),(1397,11437499272096421175334),(1398,29922832695026112912244742),(1400,1288061931101593614),(1402,986404327542382734),(1404,14564253830),(1412,8412526042313250930856),(1415,810742502202261534),(1418,101716571013289),(1420,1139539913509134509),(1421,1139539913509036205),(1422,842269349196808334),(1430,9335151511563211866284),(1432,71032730812578761746538634),(1433,1058470170803527855),(1438,8892141388778314014750),(1441,139104060137653),(1442,990912328639144093),(1443,70729023428980979902242951),(1444,8892357585203820658882),(1445,1058466322915647630),(1446,113813010899089),(1450,1085482419764977679),(1451,1135039612953428137),(1452,58639839069350577686372486),(1453,927828388281180175),(1457,13208386729564038815782),(1458,71032804604059206437519502),(1460,96768767614991),(1461,9298244509314483322985),(1463,138552290541639),(1464,70730204160226477888061574),(1467,247606446115881703097323814922),(1468,76473450479738993033724076),(1469,1085481323139948679),(1470,936862533691826311),(1476,139104060399804),(1477,1062978719843836079),(1480,14564319434),(1481,120410617364555),(1483,66195846802871445708161179),(1484,8634058125023820988487),(1485,1058448728514478214),(1486,11437499272096421175318),(1487,1139513522210095258),(1488,1026919682631098536),(1490,113254932537383),(1494,121509928026254),(1496,810742502202146832),(1497,98967590600806),(1498,1085495067438088337),(1500,1396146674501730335),(1501,3367548648892260790728930442054176270729756678),(1503,1504317179809054790),(1508,1558308699096301594),(1509,1711436585126035516),(1511,747805852612901954708832616486),(1512,10847144907794660253719),(1515,117570471193471488694116358),(1521,792729753094307879),(1524,76473450416684750496833712),(1525,8412706208291061620930),(1526,1099010814726447257),(1527,132503030800430),(1529,108816532138533191453835302),(1531,16616688732437931716369072554770653190),(1532,132506722099376),(1534,13429788193594314154028),(1538,123323641973908741550309414),(1539,59485224696296469153607600217912557602),(1540,8412706203892478132377),(1542,9298001285247925452954),(1543,1049437680767467574),(1546,936862535503691847),(1549,13208332681419029930031),(1551,14955417426364607916704153666395979791),(1552,932341341542989959),(1553,157239759790111),(1554,1002758937318736161087940681743),(1555,83572547854352),(1556,86871619592215),(1558,564566551271195428713596698780),(1561,8855419025868774957083),(1565,119852807479319),(1566,981871590655615111),(1568,79168461479983),(1569,1612345298024783910),(1571,9298240005716868702286),(1572,1139540462795194525),(1573,1080962878159519856),(1574,9298244509318241558704),(1576,936862535504150543),(1578,981870487519322139),(1579,1026919682966642856),(1581,108203104088588605979025455),(1583,8855491099955487432747),(1584,86447494243346119557873678),(1585,6862891436128740794384),(1591,9298140900131283918875),(1599,11584825526706189361181),(1601,932352336927637648),(1602,981871590654828571),(1605,1360149213027319846),(1607,932356183070220359),(1608,7637740263871517638790),(1609,86321394401304),(1610,1080951331475030040),(1611,1139531116342124698),(1612,203417369329699),(1613,76473450479738993235148974),(1615,109412029908202684592807978),(1616,1085481319381712967),(1620,8670956116773820547210),(1622,76473229046745369064743067),(1629,13960339651),(1633,76171219020328988810018988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2578003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ce2c084070885 0x14b40d680950fd2 0x1e437342498fa6 0x1f4c296829f0836) (w 0x167c2cd856f0492 0x5742658687065a 0x70c49781dd0a5a 0x1fd446f813280f3)) (q (w 0x25411987e682bb 0x167c2cd848502ba 0x1edc40887cf065a 0x14b40d681dd00f2) (w 0x1a3a03cc92f0386 0x57662a8727061a 0x1fc449b889704dd 0xbc4090819103de))) (q (q (w 0x14ec18686c712b2 0xa5c497821f0b0a 0x1acc27485c31066 0x1e40ae85f70d46) (w 0x1ca2119c1c303ca 0x77403142498996 0x18e296859b0ace 0x13c49b824904dd)) (q (w 0x1c8c03183070462 0x1a8c0ae82330e26 0x1e414b85f70d66 0x87c2c2853b125e) (w 0x18e00c81c303ca 0xb2a03cc25f0579 0x244a0aec2cd17a2 0x165c4a441c38376)))) (q (q (q (w 0x7960c486d883bb 0x162097c12f05e9 0x7fc112423185b2 0x5040a2875883ff) (w 0x6144e587248467 0x136c2c182d30972 0x13a4419877b09be 0x9260d681a9035e)) (q (w 0xb4c12480670b35 0x137426d84df0b06 0x92607587f280cf 0x852149c4951135) (w 0x14041c98479097e 0x202440285150996 0x11443038a590842 0x35c32b86830fca))) (q (q (w 0xa4c3bd85f70196 0x119438280ed0492 0x2ecc3d1806708ae 0xd8426c81af0032) (w 0x19e1b281ad0352 0x2d120d4c5150e85 0x125c44841ad892e 0x39422841af9116)) (q (w 0x9261e687ba842b 0x3022149c9750bc1 0xd441f484730746 0x25dc2b4429f80ce) (w 0xa941928549181a 0x105c0d381df0d2a 0x29541f784fd08ee 0x614085858309da))))) (q (q (q (q (w 0x221420583ff087e 0xa7c1f8840510f2 0x3ec1a884650312 0x40401580331266) (w 0xa92015c067019a 0x29cc48682190356 0x4064d9810881f7 0xae01580cd0865)) (q (w 0x1bf42cc82a51819 0xc42e989230ada 0x5c407e891b16ca 0x102c206817f02f6) (w 0xd44442843d087e 0x334219802b013e 0x33407e403180ce 0x42c00180fa8217))) (q (q (w 0x2d9421940fb819a 0x5d40b880fb0217 0xac1a880cd02fe 0x42a07dc0670062) (w 0x5c40ba8351019a 0x1302085c0670056 0x5ec0858a070c46 0x10fc1ff840b081a)) (q (w 0xac1a88885087a 0xc603380fb0062 0x247a07dc0cd13c5 0xc401580fb0136) (w 0x2a3403380fe8057 0x13a42d286428063 0x19c1b440fb8c7e 0x42e033887a81ff)))) (q (q (q (w 0x243a0b8c0671109 0x19c231417580ce 0x77e033845e834f 0x1a008c0670021) (w 0x19c550400780ce 0xb0e0338a54853f 0x1472176c0670ea1 0x19c1c1435580ce)) (q (w 0xd86033875c86b3 0x2d221b2c06714b5 0x19c43c436980ce 0xe0e033892a86f7) (w 0x30b21c2c0671611 0x19c5d043a380ce 0xf1603389908777 0xde21edc0670e9d))) (q (q (w 0x19c20a437980ce 0x6c603381b087ff 0x126a026c0670099 0x19c054440580ce) (w 0x101e033847a8153 0x100a208c06718ad 0x19c19c440380ce 0x105603384ce8673)) (q (w 0x1a0220cc0670c81 0x19c221441b80ce 0x10fe033845c887b 0xdb2221c0670919) (w 0x19c5b2436d80ce 0x1176033861288a3 0x16a22fc06717d5 0x19c1c5405b80ce)))))) (q (q (q (q (q (w 0x19e03381a08717 0xa1c2d683110629 0x1c7c14b811d0232 0x178208ec1b50376) (w 0xb1c08d41a18c2e 0x171c2c38a948623 0x88c1cb4315861e 0x159416489a0872f)) (q (w 0x195c35986a309d6 0xd241a583450bee 0xda21a2c7cd0032 0xd261af849514ea) (w 0x31fa1a5c4990585 0x17c40b64463861a 0x11ae41984090682 0x15521a2c3450f31))) (q (q (w 0x3440a643ff87fe 0x13bc5d2414d88fe 0xade15b82a488ef 0x76c58e87870361) (w 0x2bc0b44479841e 0x1cec4ef879a88f7 0xdec04e8ac28903 0x1e8435e448d878a)) (q (w 0x21c126818f0622 0x182c44184e9097a 0x1fc2d6448f868a 0x5a203fc345010a) (w 0x2161a2816d184a 0x1b6a249c69b1349 0x84c49b44998302 0x126e13b852e8427)))) (q (q (q (w 0x63c0ca8c430ed1 0x1176249845c894f 0x155a249c3451429 0x132c3bf427b84f6) (w 0x92a254c019144e 0x12de19285cf12ea 0x12e611285e30d25 0x5043a484bf821e)) (q (w 0x325c41044cf8f52 0x964460882089b3 0x1cac0bf874900ee 0x61437487eb0f76) (w 0xc643954259899e 0xc663a4828b0306 0xc64410803d06c9 0x9640be874901ee))) (q (q (w 0x66c063828b099e 0x34c002800b0026 0xa8c15a87a90f76 0x1b1c24b872a807b) (w 0xb34449847d0c5a 0x133c3d483b505b2 0x1c2c3dd80d30516 0x7045fb403d807a)) (q (w 0x1ac168816f08c2 0x1e3c07b8a03054e 0x201c3b887a90546 0x7d40f784cb0516) (w 0x19d411285e30f76 0xc942fb85bd0c16 0xe4c409863918be 0xd144b988190906))))) (q (q (q (q (w 0xac40e085b6818f 0xd1407b8a0305a2 0x22bc063874882df 0x204c31c8c5f064a) (w 0x1400580130336 0xe4c00c89731032 0xf426780d30906 0x31e2548812807b)) (q (w 0x2a6c0b188c10669 0x96417c80c684b3 0xa8424183931292 0xf426789731032) (w 0x81422440c781a6 0xf406381a513e2 0x7441ba872a818f 0x1e0c2f6816302d6))) (q (q (w 0x2dc18382bd067e 0x1ae42c688070ee2 0xd1424284170c5a 0x37c11682bc834b) (w 0x914028850505aa 0xb44040807b048e 0x252c07b8a0313be 0xd142fb85bd0c16)) (q (w 0x93416a81c281bf 0x25dc02c868d0496 0x22dc035808f0dd2 0x201c3b880df0e92) (w 0x8942f182e708d2 0x182c44184170c5a 0x20640638325068a 0x66c14580b712e6)))) (q (q (q (w 0x1ea4002800b0026 0x34c01e84830726 0x186429a40c7899e 0x2b3c2ce40df8e92) (w 0x58e3c58163066a 0x13c3a482d91929 0x2a6c18381a50526 0x105c31683250f52)) (q (w 0x25240b182250bc6 0x31c410898b0542 0x133c00580d3007a 0x12dc0c080de82c7) (w 0x83c192860b1106 0x262c3d4816303de 0x133c069800b018e 0x133c06988c1007a))) (q (q (w 0x18640c085ce818f 0x1ea41a3806b08a2 0x4c2d083251026 0x133c063830503de) (w 0x18bc164845481bf 0x1d24611835882c7 0x15940b185e5115e 0xe4c2418421019a)) (q (w 0x78c2f1865b0d42 0x204c26582250196 0x37c40c890d0f52 0x7bc00c800b0026) (w 0x31e26780c7060a 0x159206fc47306b1 0x32c35080bb8176 0x4c22888190842))))))) (q (q (q (q (q (q (w 0x204a0b1c019099e 0x1eec18281ef0c72 0xe4c0b187a9052e 0x1ac228881901a6) (w 0x11fc00c84cf0026 0x133c009806b01be 0x1d243d480f703a2 0x37e06684cf115e)) (q (w 0x1405084510eed 0x37c267800b0026 0xc1c06f84c08143 0x28606980a1139a) (w 0x1ddc22884531369 0x22da0b1c4210026 0x58c3a4408f811e 0x133c0098403011e))) (q (q (w 0x1ea406f842f019a 0xa5c05d408f8142 0x206406586a10f52 0x6404787bb0842) (w 0x2c06f808f1952 0x26cc01084d8811f 0x1eec40387710e92 0x235c4104021868a)) (q (w 0x286267808f192e 0x1cac08e83f91229 0xa5c38f80210142 0x17dc44185bd0f52) (w 0x1dc41928c5f0c16 0x25cc40c8019100e 0xd143dd84cf011e 0x248c0d9851e8043)))) (q (q (q (w 0x2c457809f01c2 0x84267808f12e6 0x28600c87bb052e 0x74205dc8710195) (w 0x17dc2de82d1003a 0xb5c16a85b317ae 0x1eec3a488070ee2 0x208414b8343068a)) (q (w 0x25cc40c81f5192e 0x2ec17982f10f76 0x28400c829701c2 0x23c64b8821061e) (w 0xd0a05dc7bb099e 0x37438582d901ce 0x1eec00c80bb01aa 0x208401e80a10e92))) (q (q (w 0xf6267808f192e 0x178c0f784af15e1 0x1eec14b8225072a 0x1d2401e89b30e56) (w 0x8400c80050142 0x2062010c0c70f52 0x21c4231403d8996 0x1d24395888f0bba)) (q (w 0x23e06387bb030a 0x61c37480770889 0x4043d482970fd6 0xa5c07b808f0e16) (w 0x31c3dd80210f52 0x860bf87490032 0x1eec01083b50989 0x199a010c019018e))))) (q (q (q (q (w 0xb64363408f85b2 0x1c2c20b862d0143 0x1ea40bd872b02fe 0xc1c30087a88177) (w 0x4fc0bf870b05fe 0x176a05dc0bb0f76 0xa2c3d482d9076a 0x2ee0bf870b0176)) (q (w 0x176c45f83070c01 0xa5c45040d585b2 0x35206ec7bb03aa 0x1c2c16c80dd0276) (w 0x643d4818501ee 0x35601080bb0e92 0x1d2406a8c330211 0x1d2407b80210176))) (q (q (w 0x2ee3d480218176 0x16c206ac3451225 0xd1400040dd868a 0x37e1a285b68003) (w 0x22ca080c3450b71 0xd142d6411d868a 0x58e1a286d68277 0x2eea0cdc345036d)) (q (w 0xd142f641a5868a 0x70e1a28316836f 0x307a0eac34517ad 0xd140964259868a) (w 0xa4e1a286bc825b 0x36a151c3450abd 0xd141fa40db868a 0x2261a280888563)))) (q (q (q (w 0x1ad215ac3450dbd 0xd1414e42c9868a 0xfe1a2803e853b 0x842028c34500a1) (w 0x8463d48325106a 0x1952166c307067d 0x10d41a442f982ca 0xc665a388bc862f)) (q (w 0x11e21a1cb1b06b5 0x4541594197832e 0xc04b85ae868b 0x2c3184097875a) (w 0xc2d74349875a 0x1561a48055075a 0x4721a4c29905a1 0x47c5b1411d8276))) (q (q (w 0xd6e14984e8823f 0x18fc34a84e10a85 0x61c3684365882e 0x22e045858886eb) (w 0x7841b78a8b04b1 0x7f61ce81fc872b 0xbce178804705e5 0xe7631082c50211)) (q (w 0xc2c33a86a304dd 0x182c2fb811b0996 0x201c40c8327057a 0x10c10443ad8ee2) (w 0xed609d85b28413 0x1d0a1fac4270fad 0x60428d403f807e 0x1ac2be85d107f3)))))) (q (q (q (q (q (w 0x7bc3aa8325068e 0x1202201c1990c7a 0x15f403582250bc6 0x100c0cc87c315b2) (w 0x5ac0878968888b 0xdfc21181fe8893 0x15d41b780d70782 0x1ebc339866d05ee)) (q (w 0x6340f781670256 0x18f420181990c56 0x35e222807d0106 0x35c08480f70f35) (w 0x19aa06bc7650332 0x1d5417a812102f6 0x327c3e9820f0eb2 0x1cec00c860b1296))) (q (q (w 0x18f422281ef01ae 0x35e0cc84030eca 0xcfc08480b90275 0x1ae4087848502b2) (w 0x224419185d70c5a 0x19ac11284171316 0x63421a81ad10ee 0x100c33983510c56)) (q (w 0x35c31d808300fa 0x2e60cc844507aa 0x1284159830f10ed 0x25a44488a9d021e) (w 0x1d640f7819901ae 0x6cc31740b98172 0x5660d789688243 0x4e4335830d0565)))) (q (q (q (w 0x1d640f78969021e 0xd4405c818d8f0a 0x2e60cc80d7069e 0x6641a783510319) (w 0x636087816a81af 0x2e411285e30891 0x35e0cc80d70c76 0x6be1b786970449)) (q (w 0x2e4222863d0732 0x100c0cc86730cda 0x18ea159c0d70eca 0x1d6411285e310aa) (w 0x1d6410b866b02f6 0x2e406b87650566 0x123433440b983de 0x25e05d87d7012e))) (q (q (w 0xcf2051c0a30f51 0x6cc16840d78556 0xaae4918324842f 0x25da159c6230d1d) (w 0x1a3a17bc25f0aaa 0x84334433f990a 0xdfe04883248043 0xc0a1e0c27d0649)) (q (w 0x41c3a44403854a 0xb643008a0b0492 0xd6a222c4170c5a 0x494084435b84ce) (w 0x7400f862e824b 0x11c02481e2803f 0x114e14b82d08893 0xc92102c2050649))))) (q (q (q (q (w 0x76c1924473963a 0x1206187860083b7 0x6f460d846f05a1 0x123635b832488df) (w 0x42223cc4790649 0x125e01d879f0aa2 0x12d2250c44902d5 0x169c19240eb81d6)) (q (w 0x12be59983248953 0x7160e280df0be9 0x2e7425ac3370b0d 0x114e07b8452896f) (w 0x13063d287cb0dc9 0x131607b84b70561 0x4c1a780b90a21 0x9de13b8330899f))) (q (q (w 0xcc62b3828b04ad 0x32c35080a30cc5 0x136609d86788147 0x1ff437080390f65) (w 0x1d1c214853089b7 0x1376476873f0e9a 0x21c420b862d0629 0x63c12743158196)) (q (w 0xec38c44df8322 0x9f613e83fe89c3 0x9320aec4f502b9 0x108a1ffc24f0b7e) (w 0x62436d44ef8252 0xad428dc6fb09eb 0x32ec2078c828a3b 0x149e0e185b28a3f)))) (q (q (q (w 0x14b626984d50a85 0x80610080df0bf5 0x36a297c3150fdd 0x9b4138807d0106) (w 0x532298c2b103a2 0x125422f847f195a 0x53602a83ab02b2 0x1b1a0acc1f505e1)) (q (w 0x18b408a830d073a 0x3d40b6439d882e 0x63c64587708a93 0x10406180888aa3) (w 0x157e3b0874a8113 0xc921a2c30d0689 0x7542d9456397c6 0x7d428c85028ad3))) (q (q (w 0x140c5fe81e28afb 0x1a44357843705d2 0x1a8c184830b0b76 0x8a428145818bee) (w 0x73408f41f583ea 0x13c08d858103ae 0x108446042298996 0x13d613984f48a07)) (q (w 0x178c1a2820915e1 0x9cc38a4209844a 0xa6c10045878e56 0x90c11080430036) (w 0x223c57884630322 0x170c11285e3068a 0xe2c0a6429b89d2 0x2fc14882a2829b)))))))) (q (q (q (q (q (q (q (w 0xc92151c1090c42 0x3dc175425b84b6 0xe2e2ff86ec85d7 0xa321dbc3b70b3d) (w 0x13a4177806d0386 0x624372428d8212 0x3dc3d444638e0e 0x163664987268b13)) (q (w 0x1e94073828d08c5 0x5ac08487ff0ed2 0xc92146c2250bc6 0x23ac0a6427d84fa) (w 0x135c26a858a829b 0x43c035845089ab 0xa4a2c5c69313be 0xd022cec60909be))) (q (q (w 0x15222d2c2d704e2 0x1b7424d45498106 0x108a24dc5a71762 0x19a211c3f707e6) (w 0x326c49b8b79045e 0x2be057816a845f 0x132c11481f504dd 0x200c18a881c83eb)) (q (w 0x16b646b88168b4f 0x16620fac1f50759 0x159c2108a071442 0x132c2ccc5610aca) (w 0x1db447e87788b5f 0x15a22d8c191032a 0x1a3c16b82d50442 0xac418785c711ae)))) (q (q (q (w 0x18b43b888071042 0x8942f18549082e 0x63c0e245b7852e 0x2e7409182d1039e) (w 0xe4c31c4123852e 0x10c1118200838b 0x1a3c17a80ef0322 0x2e9416841cf8036)) (q (w 0x2442d54201897a 0x2da41684091881e 0x16ae2fb85bd03a2 0x804168805b1201) (w 0xa3c06a45b9864a 0x74416880810532 0x1a622ddc5f70b7a 0x19c4023822101be))) (q (q (w 0x3bc07a8167068e 0x2400784ce8b7f 0x1ecc0f087b0899f 0x39607285c98f6e) (w 0x4244d58ad718c5 0x59611285e302ca 0x2c0a283b10c61 0xec64c48324828b)) (q (w 0x156e377855b0e01 0x15942108b9303c5 0x17222e7c5f70d46 0x17622eac6fb01da) (w 0x274c20c84c709ee 0x83c19245d78816 0x27604e8324841f 0xc920e3c1c70649))))) (q (q (q (q (w 0x8fc05240998132 0x86611f8218814b 0xc92046c08d0649 0x94c192409f813e) (w 0xa1611f828484a7 0xc92128c2510649 0x265419245dd929e 0x179e4a983248bcb)) (q (w 0xc922f6c23f0eed 0x8fc54845ef8f1e 0x17d64e283248be3 0xc922fdcad50649) (w 0x9e419245fd95b2 0x17fe58a832484f3 0xc92303cb310649 0x2d341924385870a))) (q (q (w 0x189e5ac83248c27 0xc92315c8af0649 0x260c192415b82b6 0x2d605a83248c7b) (w 0xc92320cb7d0649 0xc6419245a38b46 0x190e4f883248633 0xc9232acb970649)) (q (w 0x143c19246579842 0x16e11f805a8a1f 0xc92117c23f045d 0x8fc48646639176) (w 0x19b650f83248cd7 0xc9233ccaa90649 0x1e2c19241b18362 0x16862d083248cf7)))) (q (q (q (w 0xc921a1c3430649 0x2e2c1924027804e 0xb601683248d03 0xc92259c4b30649) (w 0x95419246918dee 0x1a5e49e832484ab 0xc92221c4430649 0x9741924197832e)) (q (w 0x1326264832484bb 0xc9234cc7350649 0x11c419245d38ba6 0x96012832488e3) (w 0xc92339c6730649 0x9dc192420d841a 0x29e053832484ef 0xc92049c0930649))) (q (q (w 0x255c192469b9922 0x1abe45e83248d57 0xc92235c46b0649 0x9ec19246b59736) (w 0x84611f821084f7 0xc9204bc0970649 0x8fc28f408b8116 0x24604883248a3f)) (q (w 0x16e22d5c5ab0649 0x126c192423f847e 0xd4e1a984ce864b 0x96a24dc09f04b5) (w 0x2bac08d81b304be 0x37a267c4e90c36 0x9cc24c45b981f2 0x280c0e080888933)))))) (q (q (q (q (q (w 0x1eec177869313be 0x186c20487390f6e 0x185a044c18f09d2 0x280c3888c290306) (w 0x22414b86c7173a 0x105c316811b046a 0x2261ea84e90c36 0xb3c076817d0df5)) (q (w 0x9cc12d86db0366 0x13a430d811b04be 0x64407c81a4846b 0x6f442782d1052a) (w 0xe5a174c2e90d6f 0x1edc338884f0086 0x1da426643978eae 0xe5c14b830b0d6e))) (q (q (w 0x19bc2d283cd055e 0x182420b862d04ce 0x17dc35184e90c36 0x135c2688560899b) (w 0xa5407c813a89af 0xb440f886770d6f 0x22404f82348cef 0x1ce407b806e8d7b)) (q (w 0x1bec0bf8185029a 0x13a420486bd05b2 0x6cc24d406f86a6 0x46c575808904be) (w 0x1842044c4e90c36 0x1bbc390817f1566 0xc3420384ab092a 0xb6425a82bd060e)))) (q (q (q (w 0x102414b84d70112 0x17dc35184e90b86 0x1bc3dd4089834e 0xd4c27f89d70112) (w 0x43c281406f925e 0x3dc34980e503fe 0x1ec41b784e90812 0x23436d40898f6e)) (q (w 0x39608d823504e6 0x53616c817f0df5 0x22439c80e581ca 0x30a2037c06f0f76) (w 0x2e742a582358312 0xbae274861b05d6 0x1a4c00e818f0ad1 0x1bc2203c9df08a6))) (q (q (w 0xc342038711030a 0xb5425a82bd0616 0x186c20482eb05b2 0xa5c26b84e90b86) (w 0x1b3a24dc5f70d46 0x3b404686cd02f2 0x2e7436384cf04e6 0x186c20b862d0236)) (q (w 0x5fc0aa450389d2 0xb6425a82bd061a 0x13fc2d2849b0a06 0x13a42e184170c5a) (w 0x17dc351829709ae 0xbac16b849a82ab 0x26421884ce85d7 0x55417580930042))))) (q (q (q (q (w 0x1be00c84ff00de 0x1ed439c84450a39 0x13fc26641558eae 0x17dc35184d70b0a) (w 0x1d242c482d0888b 0x55414b8445106a 0x55603784e90c36 0x19bc2d282d5072d)) (q (w 0x1ed43dd824904ce 0x13a430484170c5a 0x1a8c26b84cc872f 0x10c457544458bee) (w 0xe5c14b8445106a 0x186c2c284ff02aa 0x1be00c806f09d2 0x133c139808d0dd9))) (q (q (w 0x240c266408d8236 0xa5c2fb86a309ae 0x1bec16c82ee82ab 0x10c60c381850db6) (w 0x127c3d980f7157a 0x1eec19985e3125e 0x1bea199c06f0f7e 0x188c30082bd09ea)) (q (w 0x1ce419987b10626 0x422189c06f0f76 0x1d346308c6f039e 0x102435184d7062a) (w 0x73e14b84e90bee 0x24bc03784ff093e 0x9cc25d43338626 0x1fbc1ce82b10e5e)))) (q (q (q (w 0xc543a687791042 0xccc2fb86a309ae 0x1bc27f8313052e 0xac407287ba8563) (w 0xb640bf870e81cb 0x135c18a8821011a 0x39414b85f70d46 0x23603784ff0562)) (q (w 0xa5407c82f30275 0xc3c2e381f105a2 0x5544108771106a 0x186c30484170c5a) (w 0xa5c26b84e90b86 0x13fc2fb86a3072e 0x1d32037c08d00de 0x23627484090b16))) (q (q (w 0xce2037c06f0031 0x11aa072c3d513ae 0x232158c2d901ce 0xf5453383530672) (w 0x3961a980e4811b 0x13fc0e783150119 0x135c037892f01ca 0x2362fb86a3052e)) (q (w 0x3e409d81f7025d 0x2bac16881f1052a 0x1de440b87fd037a 0x135c274861b0c12) (w 0x4be2fb86a3052e 0x213c15782d705d1 0x186c30482bd0236 0x143c2aa41cf89d2))))))) (q (q (q (q (q (q (w 0xba62918401074a 0xd5a048c3c10121 0x109c254841907a6 0xd5a189c40b07aa) (w 0x6141ed86fb02ae 0x3dc214865905f2 0x55e24287390f66 0xba40d3896d011a)) (q (w 0x24bc18983d5084e 0x286410e408d80de 0x18f4258864d0dc6 0x24bc189808d02f6) (w 0x69c4b683390816 0x1bc1ea842705d2 0x150437d408d8032 0x1b6c30d818901ee))) (q (q (w 0x1ce40de82b509d2 0xcce3ab87b50f6e 0xb4419f81c306e9 0x7dc12084d503e2) (w 0xc3c13281e90322 0x1ae4304861b0b86 0x105c274832711ae 0x3941998297025e)) (q (w 0x234497805b00de 0x1804132851a8667 0x188c3df871b110e 0x1994240855a867f) (w 0x13a411286b90b86 0xcfc097817f082e 0x39402d833302f6 0x64037808d125e)))) (q (q (q (w 0xc1c2b888cc80b7 0x17141788bef0822 0x148449b829f03de 0x187a046c35314ce) (w 0x219414f8393177e 0xcce1a98a670a42 0x17dc35184d70a5d 0x41c31a433f852e)) (q (w 0x18b43a6870f05b2 0x1adc1684107882e 0x19dc2e3437583e2 0x1d143a6873d037a) (w 0x182420b862d0e62 0x8fa1cbc4e90c36 0x186c234839701ee 0x1bc117805b09d2))) (q (q (w 0xa5403f81f0847f 0x205c0de81af15d6 0xb421cbc7ef0ef2 0x9043c182950b72) (w 0xc9c16a819103ee 0x135c1cb85c711ae 0x182420b862d052e 0x17dc35184e90c36)) (q (w 0x236046845c83ef 0x1bea199c33308b9 0x1b6c19181890c02 0x15245458ad700a2) (w 0x196c274840901ee 0xe5e2348757044a 0x1bec1d2c6230c01 0x1ce41e9c17f02f6))))) (q (q (q (q (w 0x192a1cbc7bf072e 0xe5c2e485d501ee 0x1edc3d8836f0666 0x21a4497805b00de) (w 0x1312199c2250cb6 0x135c27485c30c36 0xe5e2fb86a3052e 0x5fc0bd83a50e1d)) (q (w 0x1de41cb874d074b 0x135c0468315067e 0x170c3518333052e 0x16c27f84e90bee) (w 0x17c2046c06f125e 0x1a8c26b823f028a 0xa5c0fb83930bee 0xccc497806f045e))) (q (q (w 0xdd202dc05b011a 0x171c17981910482 0x4bc187832711ae 0xccc14b84d700b6) (w 0x182430d85c30d46 0x105c27485f70c5a 0x1bc497808d045e 0x1be0bf870680b7)) (q (w 0x57202dc05b0031 0xc2c18481cd031e 0x186c027811b15d6 0x17dc35184d709d2) (w 0x7a419d408d852e 0xc3c419861b0b86 0x5761338542825f 0x46a0a0c1410c55)))) (q (q (q (w 0xd2a0a6c14d0932 0x15f421b41cd86be 0xb5435480db0996 0x280c0ea81270246) (w 0x102407b89df0d26 0x32c34184e90c36 0x17dc351829709ae 0x11d42d7885e81b7)) (q (w 0x1a3c2f288e7061a 0x1a6c0878139006a 0xb4407081410c56 0x11a402a82ab0366) (w 0x17dc35184e90c36 0x27c1ea829700b6 0x18ac019805e8283 0x7bc21582f5021e))) (q (q (w 0x16c04f814104ba 0x9b418483b480bf 0x13c0c781c10182 0x186c5758b9d0236) (w 0x1a8c14b84d709d2 0x105c31685a50bee 0x1dc40fa88128283 0x135c06586830d66)) (q (w 0x7562fb86a3052e 0x4e608781390565 0x18ac15580e1042d 0x7a602d809f00aa) (w 0x21f4210878d140d 0xc620fac4951182 0x1aac0e385dd0512 0x1ce40c0809f0466)))))) (q (q (q (q (q (w 0x1a1c0fa810f0972 0x1ce20e3c49500b6 0x1eec0e3814d0112 0x71e18e8b768113) (w 0xaf416a826d14f9 0x273c02581c7009e 0x169404487bf0352 0x1edc34387b90f76)) (q (w 0x1a0c20b862d0f6a 0xbaa044c05b0196 0x61447841c780be 0xb643838813051a) (w 0x71c265808d0e8a 0x3dc29841f580be 0x85e3a387e903ef 0xa3447882d90d85))) (q (q (w 0x85c265808d0e8a 0x17dc351829709ae 0x204a117c05b032a 0x284394403d807a) (w 0xb6438340a18e12 0x5ec05084cb011a 0x7d401e822f02fe 0x105c31684950b32)) (q (w 0xa5c02d85f70d46 0xe7436040a18112 0x7d6046874505b2 0x15f42b584070de1) (w 0x186c20481070902 0x135c065868309d2 0xa5c2fb86a30ac2 0xb541368406820f)))) (q (q (q (w 0x188c02782bd0c8e 0x186c20481850312 0x1a8c14b84d709d2 0x105c31685a50bee) (w 0x105c31685a5020e 0x15a4347422f8996 0x15f42b581d3002e 0xeb4010830f0b8e)) (q (w 0x8bc3b888210e92 0x18b40fa84cb0ac2 0x135c0658683082e 0x1542fb86a3052e) (w 0x22402d80a10b4e 0x8409c81e88043 0x22414b84e90c36 0x7dc3f340218142))) (q (q (w 0x65401e84cb0e8a 0x17dc351829709ae 0x277c00f80da80ab 0x68209cc4e90812) (w 0x36a0cac74d061e 0x6544ef8453003a 0x16c42d281070312 0x186c20484170c5a)) (q (w 0x1562d3805509d2 0x1543a485b70fd5 0x84050808900b6 0x205c01c86e480ab) (w 0x7f416c81408073 0x32c34187ef0e1e 0x17dc35184cb0aca 0x79c19340db852e))))) (q (q (q (q (w 0xe40bf80db0902 0x8402a81810b4e 0x86044805b0142 0x844108481071d) (w 0x8604480a100aa 0x1eec25c843105f1 0x1540a6873880ab 0x71c02ac7bb0042)) (q (w 0x18b42d281388113 0x1d8c39f81d5082e 0x17c0fa8089151e 0x16c2fb86a30b0a) (w 0x17e02a82970042 0x136c1ce81870e41 0x7d4547873f0ff2 0xa5c2d385f70d46))) (q (q (w 0x15402d805f0042 0x97410383a48113 0x8402d805f0112 0x206202fc055052e) (w 0x14c2044c76d042e 0x127436580f7094e 0x1a8c14b84d70d66 0x2240ea80a18bee)) (q (w 0x17dc351829709ae 0x8402a805f0b0a 0x5fc384408980b6 0x20443fb81e101da) (w 0x16c112865b0fd2 0x1984276886681b7 0xdbc0a084e505a6 0x159c24e8a8f03fa)))) (q (q (q (w 0x1acc26585650ac2 0x32c34185f70d46 0xb640374107852e 0x17c06d8107011a) (w 0x22402d802100aa 0x1bc0ea881880df 0x1be02a805b0b0a 0x16c010805f0141)) (q (w 0x60401c408980aa 0x17c2d38089020e 0x15402d806f0042 0x8602d80210146) (w 0xf7c30183fb0d91 0x17ac14c87748073 0x88c00f805581aa 0x173416a83ff1916))) (q (q (w 0x1eec12481bd09e2 0x1edc343876b0f72 0x105c31687570f6a 0x1a8c35984e90c12) (w 0x17e010805b0bee 0xa5c26b84cd1031 0x17dc010805f0d46 0xcdc575406f80b6)) (q (w 0xa5c14381bd0c92 0x4b462489008113 0xe040cf81bb0a26 0x99c1e685a51916) (w 0xc2c044881311ce 0xa1c2a883070612 0x135c03781f90e3e 0x1a54316805f052e))))))))) (q (q (q (q (q (q (q (q (w 0x13a430d8609082e 0x161401085f70d46 0x1ac1f487b080bf 0xdac1c983d907e2) (w 0x24b44e784ad07fe 0x1ee43dd87bf037a 0x105c34a87b70d0e 0x17dc35984e90c12)) (q (w 0x8402d80cb0d06 0x55440c406f80be 0x286037802100b6 0xa5c0fc80890b59) (w 0x17c03780a10147 0x13a4304861b0042 0x49c00e81228043 0x114c07b89df0d26))) (q (q (w 0x17e0c88550803b 0x1be28a83210701 0x1aba010c0210031 0xca2050c1b304be) (w 0xb2c0e580db851e 0x1abc18c81b30392 0x13c08d825f044e 0x1d5c031858500b6)) (q (w 0x13a430d80210f6a 0x48e53584f2820f 0x1d9c5b181cb06fa 0x1abc18c81b30392) (w 0x46c18f831b04be 0x1d5c031853b009e 0x1acc3db87b90f6a 0x8402d80190bee)))) (q (q (q (w 0x89c13180da824f 0x186c027811b0596 0x98442740db89d2 0xc6c16e412d83e6) (w 0x9bc027811b01b6 0x1614010853b0d0e 0x1acc0de87b50eae 0x182409685f70d46)) (q (w 0x16c3dc87b709d2 0x5060ac826e8273 0x16c57580a10235 0x84274861b00c6) (w 0x132c2c081408143 0x1a0c35984e90b86 0x1a8c14b84d70196 0xb420a0c2d70bee))) (q (q (w 0x16cc0d9813b01f2 0x97c13581190d5e 0x239c01b895905e6 0x5f437281790e4e) (w 0x14ec02d81410e0e 0x170c30d80630b0a 0x1a8c14b84d709d2 0xb6416a80210bee)) (q (w 0xb4208cc0a105ae 0x32643b4862f089a 0xbca08cc119031e 0xa540e7813b066e) (w 0xb443b681f101f2 0x186c30481bd0112 0xa5c26b84e90b86 0x41a044c5f70d46))))) (q (q (q (q (w 0x1c6a07cc139024e 0x9ac0c282bd063e 0xb64137851b0df6 0x1ed434387b701f2) (w 0x8429d805b0eae 0x17dc35186b30b0a 0x239a050c0a101f3 0x6f402786e5030e)) (q (w 0x18b457580a10cce 0x3e4274861b082e 0xc2c25b82bc8143 0x74203818f0282) (w 0x186c204845301ee 0xa5c26b84e90b86 0xb5c16a85f70d46 0xaf40c2864e803b))) (q (q (w 0x13a42e184b50e12 0x17dc351829709ae 0x742e0811905b2 0x186c01080630a76) (w 0x2842fb86a309d2 0x16c2c280f9052e 0x1b041868286803b 0xb6400e80891022)) (q (w 0x16c07c82970142 0x10f4544401d8032 0x1b425040a186ba 0x176a036c4e90812) (w 0x70406f81c30532 0x67c2d9867f17e6 0xcf418e8321141e 0x17dc35984170c5a)))) (q (q (q (w 0x5bc135888681f3 0x277c216801f00a2 0x15842b28a8f01ee 0x1a8c274861b0812) (w 0x205a028c06d0bee 0xb2083c7790282 0x235c12f81ef16ae 0x8a2083c107064e)) (q (w 0x18b42e3808d0ef2 0x135c0658683082e 0x41c2fb86a3052e 0x46c18e82dc811b) (w 0x1acc20b862d067a 0xb5c60341078bee 0x4b408382d50233 0x1a1c3db87bf037a))) (q (q (w 0x14ec3ab87b50f72 0x1acc27486090042 0x49e02d801d0bee 0x20744088089025d) (w 0x3e2044c1270146 0x61c36d868d00da 0x8429d833d0c46 0x1ed43ab84170c5a)) (q (w 0x743df805b0f72 0x175c0ab896c8147 0x28c16c86fb08ca 0x743d786870f6e) (w 0x3e6010873900b6 0x1b6c0b282c500a1 0x1bec0c280f90312 0x1d5c39c80a305b2)))))) (q (q (q (q (q (w 0x1edc02d86870f72 0x741e9801d0f7e 0x8429d808c80a3 0x7402882970b4e) (w 0x1824044402180b6 0x16c00e84e90c36 0x9c00ec0190042 0x14623082a28043)) (q (w 0xaf202dc3630399 0x743cb830d0536 0x9c415482088113 0xaf4310804f0442) (w 0x23608a830d068a 0x1ea43d0879709fe 0x41400e803b0e32 0x14f427240a3803a))) (q (q (w 0x21641c9836b0a02 0x9cc36c861306fe 0x32c01b86b30d06 0x1c643d284cb0bee) (w 0x1ea43d380190076 0xde00e80a30f2e 0x4c2051cb71135d 0xc4c3cf84b113ee)) (q (w 0xf5419c87ad0f2e 0x69c2058719098e 0xec01b82e90f36 0x17a207cc92f003a) (w 0xbc428b83a10522 0x49e2be87430a0e 0x2d5c09381ef0059 0x16a40e9825f0256)))) (q (q (q (w 0x170c3418a95061e 0x1b431687ad0206 0x105c04a84e90196 0x1d4c3cb80610d12) (w 0x743d287a70f42 0xf5404886d90032 0x41407c801d006e 0xfc4209402d803a)) (q (w 0xec32f8718806f 0x13fc044801880db 0x22600e803b0e32 0x1ec07182db0769) (w 0x1a1413082630102 0x18dc39680af08f6 0x1b640c486f90112 0x1c6418681150b2a))) (q (q (w 0x1d4c3d087370076 0x226016801d0f2e 0x6dc14e86ad086d 0x1ba048c08100f6) (w 0xdb419c406f855e 0x2ad41f540af87aa 0x1e5c03687a881c7 0x604620406d803a)) (q (w 0x1e5c38c830d057a 0x5ec01680f9803a 0x132c028402d8112 0x454363830d0cea) (w 0x1c64305862d011a 0x1cdc01d87a5082e 0x743cb87530f42 0x64010801d0f52))))) (q (q (q (q (w 0x282413a405180da 0x102411081d30552 0xd1402782bd0c42 0x1c6408a830d09d2) (w 0x1e5c3a987a10f3a 0x14429d802d003a 0x16540f2402d830a 0x1e5c38c830d022a)) (q (w 0xb60168185003a 0xec38c899f0df1 0x13a4204801d0f2e 0x7439b402d805a) (w 0x86010801d805a 0x1bfc38081e10e0d 0x89432d80ea805b 0x1b60bd801c80a3))) (q (q (w 0x8403680f90039 0x20745b7862e803b 0x6040524021902e 0x226173801c80db) (w 0x12ba046c475056d 0x3ae00e83ab125e 0x23600e808d14e5 0x23451380d303b9)) (q (w 0xae4596408d803a 0x43c035835881f3 0xe4c3d6869313be 0x262a081c6390352) (w 0x1e1c18285fb0772 0xe4c1ac4105803a 0x277c28a806b0a0a 0x102408187a5102e)))) (q (q (q (w 0x40e305894b09d2 0x31c40981c50c61 0x6a43a640c7803a 0x31c0818745022b) (w 0x31e00e81ef027a 0x72093c2a10039 0x83c00e412b8656 0x4c60a5801c825f)) (q (w 0x7209cc1490039 0x51c00e413d827a 0x50e0a1801c8283 0x7209bc1370039) (w 0xbf400e413f827e 0x526180801c828f 0x720a5c3030039 0xcbc00e414d85fe))) (q (q (w 0x55e182801c82ab 0x720acc0890405 0xcb400e4165840a 0x5e617d801c82df) (w 0x720bec9090039 0x2a5c00e418f8bda 0x68654c801c832b 0x720e0c9fd0039)) (q (w 0x289c00e41c59292 0x7262fd801c838f 0x29920e6c6070039 0x11cc00e41cf8112) (w 0x7565a1801c83a7 0x29f20eec6270039 0x2245bb41e58112 0x7c60448bce83d3))))))) (q (q (q (q (q (q (w 0x720facb9f0039 0x195400e41f78c86 0x7f6044832883f3 0x72101c08904b1) (w 0x198c00e405d80ba 0x81e246801c840b 0x72104cc0d0039 0x19ac00e420f8752)) (q (w 0x8861d1801c842f 0x72113ca9b0039 0x168400e42298cf6 0x8ce493801c845f) (w 0x7211fc3430039 0x1a0400e4249880a 0x9ae259801c84b3 0x720edc1db0039))) (q (q (w 0x14cc00e4135826a 0x9d61e5801c84e3 0x72143c7850039 0x1a5c00e428d9632) (w 0x326064801c8523 0x7214aca730039 0xb8400e420b8416 0x65e0cb801c852f)) (q (w 0x7214dca3d0039 0x1a6400e429d8992 0xa8e238801c8543 0x72155c7870039) (w 0x83400e42b38ce6 0x9de13b801c841b 0x720d6c1ad0039 0x11e400e42b78d6a)))) (q (q (q (w 0x84e109801c8573 0xe5200ec4030039 0x2242df42c58112 0x36e04480da85b7) (w 0x6c2044c0890121 0x86c36c40918bce 0x1a242b2421b8f52 0x2fe07780bf0182)) (q (w 0xb7615581d30121 0x1a4c4ef810f00d6 0xb44035856285c3 0x186c20480f713be) (w 0x258446780fe85cf 0x712174c09d0706 0xa5415580d3105a 0x20cc2f041c58452))) (q (q (w 0x19b41f1827a85d7 0x110c00880910906 0x414155815701a6 0xfb2048c277052a) (w 0xba41c1825315f2 0x21f400689710836 0x3441e48a8284f7 0x2fbc27c8be90aa6)) (q (w 0x3460a681f50022 0x13dc13e836701fd 0x145ab826b0cf2 0x262c069842f01a2) (w 0x9f613b81c911e6 0x1d541b781210115 0x1a4c31987a70f3a 0x13a4204865d0212))))) (q (q (q (q (w 0x2742ac85d28117 0x1e940d487ac813b 0x1e7c64f879c8243 0x24c40e642e98f4a) (w 0x71c07c814685e3 0xbce11185e081f3 0x4243328bc91875 0x7240e642f5844a)) (q (w 0x1d2a0e6c92f05e2 0xa2c0a642f9988e 0x38c35383ec85f7 0x7da17ec4cb01c7) (w 0xeda008c01102de 0x27c41483b106ee 0x5bc2b685de82df 0x27c051809d1052))) (q (q (w 0x17d401980a282df 0x27c14e862b0572 0x1fda17fc1cd03ef 0x121428986c50abe) (w 0x3fa180c1a103aa 0x131a0b8c1711586 0xda2181c47f0d3a 0x2fe2182c1751986)) (q (w 0x4543a343098cda 0x6a43fb41158e8a 0x6a63fc87f50ffa 0x1d1c39e8c9f0e7d) (w 0x156432b430b8e8a 0x1eb419185e0861b 0x1382187c03b0e32 0x5ac4ef8c3b022e)))) (q (q (q (w 0x45e11285e303a2 0x1c643d68a170f39 0xc4e3cf803b0f4e 0x4863d381210f51) (w 0x12e408ac1150e91 0xba43d343158242 0x30f40c3828885d3 0xade15b85e70522)) (q (w 0xc3614e830d0bdd 0x53c06784ab0535 0x28a0a7c1c7028e 0x1a4c035803b187a) (w 0xee14e810f02d6 0x28e32e83c30211 0x33e0a380cf136d 0x62a0a3c773061d))) (q (q (w 0x11d42a684c703be 0xe9c09e851104b2 0x71e09781f90782 0xc3a0efc10f0145) (w 0x13a4084883301ee 0xc665cc845483f3 0x1cf2141c283102d 0xa8218fc74509ba)) (q (w 0x8bc2888259011a 0x125422f4323825e 0x7ac27e405b80b6 0x257c2208583021a) (w 0xd7c248847d0056 0x23ac0d3820d02e2 0x221a086c16506f2 0x40c394881d0e2e)))))) (q (q (q (q (q (w 0x277c035810d0176 0x8942f181ef0242 0xc8c47581a700b6 0x4360c48185125e) (w 0x52417083070435 0x62411285e3021a 0x4343228646821b 0x69c02d81850312)) (q (w 0x436497832311d6 0x2d439486a51039 0xf1404b83890206 0x61c42c84c700d2) (w 0x23ac0d3805b081a 0x74c1ac892f0646 0xd02034c2dd03de 0x206438b870905b2))) (q (q (w 0x484034818b018e 0x5b403582dd03de 0x13a441982250bc6 0xc8c47581a700b6) (w 0x1a608689b9125e 0x1bc40f782d9040d 0x4340348737022a 0x20cc47581a700b6)) (q (w 0x1a6497832309d2 0x204204bc457089d 0x2dbc1b782030c2a 0x23cc22a80b70176) (w 0x11a407b810902da 0x1a8464c85e3115a 0xbe409084850196 0xc0c08281ef092a)))) (q (q (q (w 0x196c4c58421012e 0x24bc19181c9044a 0xc0c24a811500d2 0x41421081ef012e) (w 0x89432d80691316 0x1a60e4892f0646 0x3ac2eb827b0121 0x8bc49b81c4816b)) (q (w 0x31e13b892f025e 0xda416084f70789 0x196c04b814d02fa 0x108421780d30776) (w 0x262c4798bef044a 0x2d4063809104fa 0x1a60e4806904ee 0x1a408781ef0629))) (q (q (w 0x3ac47581a700b6 0x7e432282ea812f 0x16c04b819d04be 0x3ac47584e9034e) (w 0x1a409c813d021e 0xa242ff858280b7 0x164c059841f071a 0x69c11c80cf098e)) (q (w 0x964150819d08ea 0x4e409785110ca2 0x298c1aa89f2812f 0x2e2418a40b384e2) (w 0x43c0f781790166 0x24bc034805b012e 0x1a402d81de8167 0x191c13c863a816b))))) (q (q (q (q (w 0xc1c09580b5161e 0x4c409c82a301f2 0x24bc034805b012e 0x12c0f240b38166) (w 0x221c4e782d504da 0x1c4447685a51396 0x1d1c08a87490e9a 0x77c3a087450e6e)) (q (w 0x13a434188330166 0x24bc02d80970196 0x25ba025c069027a 0x9aa02dc5d713a6) (w 0x221c272825f09da 0x1c444a1867511da 0x182c3a285c10e9a 0x9dc0e3805b0116))) (q (q (w 0x4f409c81310096 0x12e4978069021e 0x1a61f18597098d 0x53a045c2b90452) (w 0x14a404582b700d2 0x73415083af034e 0x4bc288865104b2 0xd8c22f4069925e)) (q (w 0x42c0a882c308ae 0x22e4d7882906d6 0x1b2c04bc30705f5 0x1ac1bf81170c8e) (w 0x196c06586a10116 0xa740258069044a 0x3dc03583188167 0x4540908429022e)))) (q (q (q (w 0xa74112865b0352 0x1ac08b86ca816b 0x7bc0ab82dd0516 0x32c35080b3016a) (w 0x2cb2059c04b00d2 0x1b82063c14d0662 0x161c1398189120a 0x180415e8c33005a)) (q (w 0x3dc063830702aa 0x7bc174830b0146 0x196c2f180cb0d06 0x2cc0258069044a) (w 0xb9c24b40c78546 0x28c08b825f02ce 0xa2c18386cb057a 0x13a406381570292))) (q (q (w 0x12c03480cb0d42 0xa0c40840c78166 0x33e0d482f903c2 0xa2c183807905cd) (w 0x7bc27481570292 0x231418980f7019e 0x2cc06382250cb6 0xc7c02580690196)) (q (w 0x12c03480b3018e 0x122c4a3853e80f3 0x185c476842908da 0xdfc01d87450e7e) (w 0x32c462829d0116 0x1a4112865b0bc6 0x22e03c810f0096 0x22c059c0a309f5)))))))) (q (q (q (q (q (q (w 0x12c03480cb118a 0x191a045c079021e 0xa3c1bf839f03d2 0x1b2c1868bc90b4a) (w 0x1cdc3a3873f0e92 0x1aec05a803b03de 0x178c06586a1118a 0x43c2748833044a)) (q (w 0x1e4087808b0166 0x12c03480cb118a 0x15ec2bc80a08077 0x2fb40c54069834e) (w 0x131c14d81b1083a 0x57c0c540798342 0x130c05384f7064a 0x1e4255810b0946))) (q (q (w 0x13408b806b00ee 0x12c2e08069012a 0x110a026c03b04ee 0x4bc11783090556) (w 0xddc05685d880f3 0x25b40588b908117 0x12c045c40b0116 0x882050c03b009a)) (q (w 0x111c2c1805d0576 0x584012896d094a 0x194412c843f00f2 0x12a4050812f0a22) (w 0x9dc025892f0816 0x112a012c04d0076 0xa2c219814d057e 0xe142d58577000a)))) (q (q (q (w 0x9dc1358b570cf2 0x2314189841d02ea 0x45c05181670196 0xec0268025039a) (w 0x57c016405d8096 0x9440d882b10ae6 0x8203ccbef0a9e 0x12140a6813b059a)) (q (w 0x64c14582990366 0x16ac12d805d002e 0xb7403c8b570cf2 0xc4c020816700d6) (w 0x231413b80a3022e 0x20cc112865b115a 0x1a8402686bb09d2 0x12c01281cd0196))) (q (q (w 0x8601d841d02ea 0x130425388870589 0x97c1e086050346 0x14dc30f855505da) (w 0x231413b8021098e 0x89432d85e30196 0x14422b860b0cea 0xc7c08b80a302ce)) (q (w 0x12c01d804d039a 0xc7c051810f004a 0x12c0268025039a 0x24bc15040218032) (w 0x2eb42058289032a 0x65c0ed82910c7a 0x960c0809f07aa 0x2b3201dc17f0041))))) (q (q (q (q (w 0x8bc114817b011a 0x144402982ff047e 0x1060978021125e 0x1040a0802505e1) (w 0x960108093125e 0x77419a817d0581 0xf1431e8641070e 0x74c11988c106f6)) (q (w 0x27c0fb862b0056 0x79a015c02102f6 0xc1c020c5e10c02 0x9c06980bb029a) (w 0x6040e4898b11e6 0x812025c4e91066 0xec025404d9236 0x12e01080250056))) (q (q (w 0x94c1e7857b0609 0x34c57a842f01a2 0x262c13b809111e6 0x94010803b009a) (w 0x163a01dc04b0056 0xb416c8601012e 0xba404c817701c2 0x196c14a81ef041a)) (q (w 0xec305894b044a 0x12e01080250056 0xc1c01686010435 0x196c0bb80c901c2) (w 0x104174404d844a 0x55c0a681ef060e 0x182c4a584e91066 0xa2c01c849c8083)))) (q (q (q (w 0x2ec026806b0082 0x89443481810096 0xec0bf85f70d46 0x64010802b004a) (w 0xc1c300802c8073 0x196c0bb80c901c2 0x49c0fa4041844a 0xf7c1f884a90022)) (q (w 0x8944348069012a 0xb1c08f4011804a 0x13b401687070e12 0xc1c6268601067a) (w 0x196c0ab814d04a6 0xb62748833044a 0x49c1b0844316ad 0x1040358011005a))) (q (q (w 0xec015804b004e 0x9dc012817f0032 0x1bfa008c0210072 0x1c1a015c6290c02) (w 0x36407683110c5e 0x6a421486c503fe 0x5e412f816f0116 0x9c1b5809d03de)) (q (w 0x168c12e801902fe 0x50c09b810f0bea 0x4401280210282 0x132c214853e804f) (w 0xb63f387e10fd2 0x1fe4370866105dd 0x116c22c811c8073 0x18941de839b0e12)))))) (q (q (q (q (q (w 0x10a43628bc908ce 0xa640c0802d0072 0x5c2b382570326 0x7bc0bc820d165a) (w 0x182c4a5865b027e 0x43c11286650a16 0x5042fb86a30d76 0x44012802702fe)) (q (w 0x95200bc2a30042 0x178443086f504be 0x3e4183812b0c02 0xa8c00b84e91066) (w 0x1994285813f0286 0x5fc0a0810f044a 0x840088025004e 0x2f241cc80d8802f))) (q (q (w 0x19844e5402d8d8a 0xb401cc7fd0e42 0x20cc11286650056 0x1984103402b89d2) (w 0xc0424281ef0d8a 0x256c34880070342 0xac151801702e6 0x4dc087850b02fe)) (q (w 0x894332813f0286 0x50401384e91066 0x6401080250022 0x5ac00d81088023) (w 0x178200bc2250bc6 0x213c23b401b860e 0x861338c8b0496 0x960e882db02d5)))) (q (q (q (w 0x44133884f08c5 0x7405b81a4804f 0xee0f78247005b 0x18b450585a5004e) (w 0x19bc1e682af060e 0x13a41498081056a 0x14b4305888300be 0x4420b869504ce)) (q (w 0x138c5458088804f 0x105c34a815d06ca 0x182c4418c8b04ce 0x66c07880848083) (w 0x322c020822d033e 0xf34157860b1106 0x13a4149807b0cde 0x105c34a82670a5a))) (q (q (w 0x1e7c3c481cb0076 0x1e943ce8451051a 0xa4c0358081004e 0x13a42c2892f091e) (w 0x1a84112865b0bc6 0x182c441805f0196 0x19bc1e682af060e 0x105c34a82670a5a)) (q (w 0x2b940f840418022 0x1694026c2230097 0x1d1439b81bd109e 0x17c31684ff0082) (w 0xf34157860b1106 0x1a54133852d0cde 0x173a020c011082e 0x4243cf81ef0186))))) (q (w 0x2dc05f8125003a 0x9c34487a70112 0x1a8427485850526 0x182c441805f0196) (w 0x19bc1e682af060e 0x105c34a82670a5a 0x13c0410022 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(6,139104395919567),(8,1589294),(10,657604719695413264),(11,2080587783),(12,114),(13,21476384816),(14,846775697401921682),(15,517972787932028935),(16,91281500151093738248462378),(18,708133742805734307919906988046),(19,5132043899582273390620067805143071),(21,5111746641952664435004130942443546),(22,226000403822190656400545088628475021239352612530438150),(23,1288055334031802385),(24,1085496717980836020),(27,932323193627697223),(28,96723363710053974465527863),(29,226000403822168869355982140759959138149283256116305926),(30,1080992561147805795),(31,20605366676720917908702815054700265506),(32,5132043911974279649585474155995249),(37,50180507023902286943013824543859195938),(38,411078713539829818766839114123467594973218),(39,491576),(40,981897976182669334),(42,276878198096094069708012885209620697684364234598924294),(44,3758481425),(45,1085496167755276482),(47,166042362306595),(48,14563565622),(49,139104395567159),(50,4949452702198146668784348896100498),(51,1139543212648005808),(52,139104395927746),(54,7600774709333430681647),(55,7464236253309738527827062205841442),(57,72846414689906435489808560),(63,14351922699557398528015),(66,122414291183444772698447894),(71,1441182120482643985),(74,139104395919438),(82,7600707155339020124207),(84,995414828620832910),(87,1139543212648161474),(92,94018043199622),(95,13651644520081872052243),(100,846764151456030862),(101,416),(106,264949393471234821048244518918),(107,175925618974771),(109,2515303547287054543458491374518300),(110,1787947744971800582),(111,1823976541990764550),(113,7261726632733512488302100442046562),(114,1139543212648317135),(125,927820691297132586),(127,116561924391106),(128,1841990940500246534),(131,20771459319060794355302235635292880930),(132,2080587798),(133,139103053611202),(136,50032745373715),(140,487302960712060675306537977972070140919842),(141,458800),(143,517972787999858726),(144,9298240005710761345066),(145,277330306792363168098576302114),(146,50029859618835),(149,16980091061),(150,11142315362309238022189),(153,481935743771099215),(154,129203287834763),(155,10671595675),(157,1751918947952836614),(159,10671579283),(160,14698143899),(161,10671579275),(162,129207314407563),(163,16911876144),(164,12617859226),(165,103366039781530),(171,11946770586),(172,1342130966025822218),(173,1085460978416599086),(174,1657386792527921199),(177,14942272545964605792262),(180,157232243359766),(181,157232243359758),(188,12684976283),(198,157240564899854),(199,128657021624367),(204,873792345753075846),(205,255045873156951779398740230154),(207,14905419600110310195234),(208,16980345013),(210,411077715827796721407849408258558233034758),(214,14698561693),(215,56630151036942),(219,14942074387581001416719),(220,16980476117),(224,87421577379894),(225,14351814606019314769930),(231,168229104672791),(232,2080555022),(234,16980476085),(241,58830449360938),(248,91284894117780385517895718),(250,139100369076378),(254,307039355139001662269479469084),(255,5503500310),(256,93699351326417599825436694),(260,1135006074090520730),(261,132506923581613),(263,1080951332146298992),(264,1080925486978555926),(265,1139543212648317067),(266,5906251798),(267,1053940179675463727),(268,1053936882281431087),(270,932332544376094855),(274,428),(275,12617941162),(280,30239724085265),(281,120960977617055),(282,86871149830167),(283,107212048482320),(286,43433863667738),(292,8670956116774760235165),(311,4126125166682962754164105734556009662746296354),(314,16980222125),(320,132505044066449),(322,131953274781743),(323,120410617757855),(326,139103993348269),(329,130869909538296972991258638),(330,11409768594),(331,9335110974765834608793),(335,9335115471219307643074),(338,12081062034),(341,12148097178),(342,104584702257691367454269459),(345,15772180526),(346,450385803542257681),(350,491568),(353,76473413581743948660539586),(356,15975330753636013957137),(366,93468824289326),(369,508963388043436046),(370,1085497266461343889),(375,7583760401),(377,175925082038315),(378,981847945651675162),(379,1062963870932803631),(382,59488064575352934304170806822050816103),(391,175938772320304),(392,30239791308823),(395,1139543212648259785),(412,9335137998013537468494),(419,463901001343385614),(420,11437499269896189689875),(425,1925315),(427,16174882992),(429,4169414546461900922894),(436,1085488470972596418),(447,113809185431598),(449,1085484072456282306),(453,76167639856504654887510058),(456,14315231909132372639788),(473,995415378242396298),(474,247603725516224686323537100806),(486,7583760431),(488,1441220607818981405),(494,1504246261309063182),(496,1504245711217672206),(498,8117540287063797440660),(506,13087146062),(508,62265546432370263026163727),(510,287),(516,3547423),(522,1058462474557309063),(523,413),(525,8892285520462151696560),(529,2292159900726620754545071538388998),(530,1612416773058781222),(537,14631461010),(538,16980336835),(539,112443752373284640605503538),(541,72846451538343741617324062),(543,129207180583106),(548,58830448975883),(552,8670956116774357254286),(554,188021991850006),(558,9335137998015014060238),(559,990910679506084034),(560,1612345298024603689),(567,886458763679755531976452726806),(579,1139542662825083061),(580,1085489020795371696),(583,43433930907679),(585,247613398214215838445227622410),(591,9298240006267967594703),(598,13577366650333239574575),(606,43433863667734),(607,10402324511),(620,1625818158386462726),(623,166029410197518),(628,432),(631,2028466290540331967985382945153030),(645,104580717454789895864631322),(655,1085481322737287215),(659,2028377149487147582856308617043978),(661,702640715096104976),(662,202317723639856),(666,3691241486),(668,9298240006267967348906),(673,1657386792527921200),(674,1657386792527724592),(675,1657386792259289136),(698,481941791085035599),(710,79721438347288),(712,113813212414094),(718,15975330754186642186254),(722,175929444196393),(729,14315123789751604543522),(730,130304208887976),(733,19109822904840388723010964683852341270),(734,3449143),(736,1139543208419901470),(738,1139543212648112304),(741,3514641),(742,175929444237359),(744,927848736225615887),(752,21475328048),(753,3514655),(761,3186987),(763,420),(766,113812541005870),(772,3547439),(773,424),(778,14020088508102268911645),(780,8855364983772758269967),(781,3547447),(791,517972787932479526),(799,26391433527334),(809,12322906976431257542670),(813,3514711),(818,3514715),(820,1080944184179867760),(823,7583793199),(824,463901001410535438),(826,3481959),(833,3416427),(836,128650578780214),(837,1837530227665338408),(847,114912857038895),(848,3416435),(849,3449203),(856,14315123789751940145186),(857,3449191),(863,79167991635984),(866,63228093358106),(874,111834272372443586052374544),(881,114363102060679),(885,17044175241230),(890,684627416971264024),(902,11807051246232075173935),(921,129207784521837),(929,517973337956999210),(938,80273610948662),(961,14905419600110645796898),(964,98967590600758),(1044,8634058125027780444298),(1048,1058459725644046478),(1049,3547457),(1050,131948911910951),(1063,11142297321521979711530),(1064,175929444204591),(1074,1139543212648317130),(1076,3514703),(1078,58639506901844915670564998),(1088,711647911263723535),(1089,3481903),(1091,8389001245),(1094,927828394320977935),(1096,14765744323),(1110,3416445),(1120,139102919475354),(1142,8633787858466026315806),(1146,3481969),(1174,13208332681418425950255),(1175,227),(1179,1139543212648317098),(1185,113260301443102),(1189,3481963),(1206,132505916866767),(1211,131951059410991),(1214,13577366650333239574576),(1215,129207314784410),(1238,1053941280395296874),(1245,648548036309671951),(1255,13356005721448725102666),(1263,157233854013454),(1270,132505044336775),(1285,1441214006856900633),(1289,8670987648019868237962),(1312,9298240006267967471818),(1320,113813011087375),(1326,132506990485703),(1331,1085496717980950733),(1363,13651153627726985224245),(1371,1630397080533745738),(1372,71637525718743957460500651),(1382,1135011021960085660),(1392,1058470171944542378),(1398,29922832695026112912244742),(1402,986404327542382734),(1415,810742502202261534),(1438,8892141388778314014750),(1445,1058466322915647630),(1450,1085482419764977679),(1451,1135039612953428137),(1453,927828388281180175),(1461,9298244509314483322985),(1469,1085481323139948679),(1497,98967590600806),(1498,1085495067438088337),(1500,1396146674501730335),(1508,1558308699096301594),(1509,1711436585126035516),(1529,108816532138533191453835302),(1532,132506722099376),(1538,123323641973908741550309414),(1539,59485224696296469153607600217912557602),(1543,1049437680767467574),(1546,936862535503691847),(1555,83572547854352),(1573,1080962878159519856),(1576,936862535504150543),(1581,108203104088588605979025455),(1605,1360149213027319846),(1607,932356183070220359),(1616,1085481319381712967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2578003 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16940f7801f0059 0x1d1c0de884f0ce2 0x10401387450e6e 0x17c18382af0a5a) (w 0x220c33783cd04ce 0x105c305862d0d2a 0x69415e40278022 0x49416a8783005b)) (q (w 0x72c07b8bb9010a 0x114414687f91896 0x9403586190102 0x17dc2f188830b7a) (w 0x1dc449782250c16 0x204c3d48749100e 0x13fc0138011106a 0x3d418d80d48083))) (q (q (w 0x8440278263017e 0x4b413780db0236 0x1a844418675007e 0x2064065860b0c5e) (w 0x204c41a8041007a 0x1dc440387490f52 0x9e0088585004e 0x1063fa8163033d)) (q (w 0x205c24f81090642 0x18fc42780210622 0xb5431685a50cde 0x14b41ad8081079a) (w 0x17c20b869504ce 0xec010c60b1106 0xc1c16a835b0102 0xf3402f85a50a5a)))) (q (q (q (w 0x18b449782670cde 0x182c44184170d2a 0x14e133830e8077 0xee20b862d0076) (w 0x10c02ec5f302b1 0x934190831d0b66 0x99c33785a51916 0x1d1439b874d037a)) (q (w 0x220c01d87310e82 0x13fc20b860b0c5a 0x204403788168077 0x7bc05b801c80df) (w 0x6f4427801d834a 0xc1c16a808100de 0x17c2d2852d0526 0x13a4133866f079a))) (q (q (w 0x220c20b86950c5a 0xdc5ad40798c16 0x273c123862f00d6 0x4843d3835b095a) (w 0x1e843d287ad0d12 0x32c34180790ea6 0x1cf201bc4170d2a 0x9341c9807998a2)) (q (w 0x273c1b583f107ae 0x23b431784ad04ce 0x1cdc3a3874d037a 0x1a5444180370e8a) (w 0x32c20b860b0d06 0xb5416540378076 0xc840f8403b851e 0x6dc2fc8783057a))))) (q (q (q (q (w 0x29041c9811101ba 0x1ec24f88310ff2 0x9403586190102 0xad4374882109fe) (w 0x220c40387490ee2 0x46408340858c16 0xf601e8819025a 0x19d42de803b010a)) (q (w 0x182c2fb85e31106 0x204c4108835044a 0xdc3b888070f52 0x9e008892f004e) (w 0x98c08f84d301a9 0x19c401280bf01ea 0x1a8c11285e303a2 0x6442fb85bd0076))) (q (q (w 0x91c120859c806f 0x123c12f85c48113 0x11742e08339053e 0x39410580310a42) (w 0xa043f440318022 0x1b4a045c6e7135a 0xfc289875f05ca 0x316c317874309a6)) (q (w 0x21c03a825f0116 0x2360de8347109e 0x316c09684d304dd 0x90c045811b0996) (w 0x64401b808700ea 0x220c29d81bd011a 0x17dc351860b0cea 0x1f9c07b84bc8117)))) (q (q (q (w 0x2ecc16486e50502 0x18c04587690ffe 0xe42045c4e90b0a 0x78c0df83bf0276) (w 0x182c441824f0e86 0x2fcc1b984d8811b 0x98404682410c5e 0x123c05e844904c6)) (q (w 0x25411e84bd010e 0x1e9403086890f4e 0x161429d808b0ea6 0x1702045c60b0cea) (w 0xc4045873700c6 0xc6013892f0022 0x8942f184df0049 0x562012c60b1106))) (q (q (w 0x3012023c24f008e 0x3d40eb81fb0202 0x7443388347017e 0x6f427385f70d46) (w 0xed2031c60b0cea 0x78c00f8519008a 0xb42022c3470e86 0x17dc2de81bd01ee)) (q (w 0x7645dc408b8022 0x2360de84e717e6 0x1ac0088b5507d9 0xb5c358802c8123) (w 0x4ec33e808d09a2 0x1ec040853b036e 0xa6427f80251106 0x3dc167808b051e)))))) (q (q (q (q (q (w 0x17dc2de860b0cea 0x22c0c98011037a 0x1f9c14086e4805b 0x14d4049c08700ea) (w 0x82c008802d1766 0x1cf2016c92f004e 0xfc41c983dd17f2 0x97c0f7843b0a22)) (q (w 0x13e43a28671068e 0x7204bc20b161e 0x9942f0863f060e 0x220c20b862d0076) (w 0x1b442fb85bd0c16 0x72c3a087310502 0x2cf45aa843a803b 0x1c43684099911a))) (q (q (w 0x25c04c8281003a 0x2c3c0de822510d2 0x44105802d0e8a 0x18a00ec027125e) (w 0x220c26f80250996 0x32840ff402d8c16 0x234265855d0dce 0x64c14c81b70cfa)) (q (w 0x19d429d80f70116 0x1ac2fb85bd0c16 0x112031c01100ea 0x30c154846101aa) (w 0x3dc08482cf05a2 0x1fbc3f1875f0996 0x20404380630fd2 0x19d429d81bd005a)))) (q (q (q (w 0x442fb85bd0c16 0x8ec2da8226808b 0x2ecc207827f0aaa 0x1d404987e70dca) (w 0x440228535010e 0x75c0f98122808b 0xbf2031c671068e 0x44305867516aa)) (q (w 0x250c03587450e8e 0xdf4553806300e3 0x1d344768c5b125a 0x1cc43a087450e8e) (w 0x17dc33a86a3008a 0x14ec008801d0c16 0x155a00ec0270062 0x13a42ce825f083a))) (q (q (w 0x1d4c3d082b50db2 0xad436c828116b6 0x14ec1058789181e 0x11639b87a10ea6) (w 0x15ac2b081cf01ad 0x18b43d0821f0336 0x18342fb86a3082e 0x63a981bf0002)) (q (w 0x1e245ab825f0525 0x1a2a049c7a10ea6 0x8c1be81d70202 0x8e317811f049a) (w 0x112401180010125 0x14ec0e8816b017e 0x178c27487ad0ea6 0x1a8c3058883044a))))) (q (q (q (q (w 0x1e9c34487a50bee 0x26ec20782fc8003 0x1e9c000806b16b6 0x1cdc3058675008a) (w 0x44018801d0f4a 0xaaa000c027125e 0xa2c0fa401d83de 0x13b414b40278116)) (q (w 0x204c505815d0e0e 0x40ea8513004e 0x4420b86950c5a 0x864978020804f) (w 0x8942f181bd0109 0xaac0f780211026 0x4153892f004e 0x1742d940218022))) (q (q (w 0xb5c0268c8a804f 0xc6133866f10a2 0x1d043a28749037a 0x415380210e62) (w 0x182c44184170c5a 0x150a010c4ff0022 0x15c4289858309da 0x66a022c2d303aa)) (q (w 0x7bc1c98c8b0222 0x1eb41558a410642 0x1144418879f008a 0x1ac03d8b5b1376) (w 0x99c337835b10a2 0x1e9439b80610f52 0x24bc01087530f42 0x1a543168001054e)))) (q (q (q (w 0x443058883082e 0x13609584868043 0x134c27880f70b75 0x6f4305867518b6) (w 0x17403d802680bb 0x322c01b852d0446 0x19bc428805f05ae 0x105c34a862d04ce)) (q (w 0x9e0de860b1106 0x1dc4403803d1041 0xa9c0de804d004e 0x9e30586751106) (w 0x2144183848700dd 0x1da440982670cde 0x105c34a862d004e 0xb440608564804f))) (q (q (w 0x19c400f80d50532 0x316c27882671916 0x1d243a388ed037a 0xa9c01387410e8a) (w 0x16f430586751106 0x18ba013c5f70d46 0x2241f88393182a 0x1eb409084ad139e)) (q (w 0xc1c0358b5b090e 0x1a243d3866f06b6 0x1e843d287370f52 0x252c01080270ea6) (w 0x105c30584e90d2a 0x18fa010c0010022 0x220c1254027837a 0x114402040378c16))))))) (q (q (q (q (q (q (w 0x1ac19087e702d2 0x178c0dd81b50622 0x18fc01b82bd091e 0x41538011044a) (w 0x205c3a287ff0ed2 0x178c12289de807b 0x70c1a44041844a 0x104127807b036e)) (q (w 0x182c2fb88830b7a 0x4401e87830d62 0x1ffc3b48001054e 0xf6000801d0e8a) (w 0xf4020c52103a9 0x52a01ec0210002 0x7bc045828b0036 0x4420b862d004e))) (q (q (w 0x2ed421280908037 0xa64576892c80bb 0xa9c048808b06d6 0x98c03d80810002) (w 0x19d427f802504c2 0x8401e801b0c16 0xa64100405f8022 0x1e0c35881b70386)) (q (w 0x6c02f875f0fc6 0x17dc2de8001054e 0xf4012807b010e 0xd2200dc01109fe) (w 0x74013402581de 0x14241f5401d8022 0xb4202fc2e5081e 0x1cf403f829901e6)))) (q (q (q (w 0x7bc1a3806b00be 0x99435886d10556 0x4153801d04be 0x17dc2de81bd0042) (w 0x1d043988011007a 0xd7c124401b8036 0x6bc3ce401d8836 0x1e7c38c8a67003a)) (q (w 0x66c0b181130092 0x1d4c4978011037e 0x2f402387a50f42 0x178c27f81d102d6) (w 0x443058883044a 0x2d6c122805c803b 0x98436c85f3003a 0x97c15a87830d62))) (q (q (w 0x8400082a7028e 0x19d439b87a10ea6 0x4400d87a50c16 0x6e01080010082) (w 0x7cc0fd81b50a4d 0x220c01b824d03a2 0xb642c6401d8c16 0x1d4372811b110e)) (q (w 0x1da41538011003a 0x1c9a01ec8170ffe 0x70c38381130306 0x178c0e8816b01ce) (w 0x6da020c769044a 0x1b940208245004a 0x10615a87830d62 0x16f400082a7007a))))) (q (q (q (q (w 0x1ffc3b480110bee 0xf600d88110e8a 0x103c0d080a90129 0x21c03a87e70dca) (w 0x1da4153801d00d6 0x204401e80410ffe 0xa9c3b487ff0e8a 0x17dc2de80210002)) (q (w 0x56200ec0110036 0x19fc04684cb05e6 0x20406e81010bf2 0x6440de853b004a) (w 0x1c4317403d8086 0x9c338803d0e8e 0x182c33a84170c5a 0x740de85f70b7a))) (q (q (w 0x106010801b0022 0x9845768b6b09cd 0xb4040807b04c6 0x14ec15381ab004a) (w 0x17dc2de860b0cea 0x301a012c25f037a 0x1d04476826304c2 0xa9c02080250e62)) (q (w 0x19d4010853b0002 0x740de801b0c16 0xf42e040258022 0x18b401386710356) (w 0x16f43058675082e 0x122404a403d8bee 0x17040d0802d010e 0x97c29d81ab0022)))) (q (q (q (w 0x400e8025007a 0x76008801b0042 0x7ec0f980bf0335 0x220c01b824d03a2) (w 0x962fb86a30c16 0xfac1c98ab70555 0x1ac5ad89bb081e 0x1e9c39b860b1296)) (q (w 0x8c130819a805b 0x1e843a9853b054e 0x5ac01280bf0892 0x178c153802d03a2) (w 0x1a8c3058883044a 0x1cdc3d287a10bee 0x6c00e87a70d12 0x600080110042))) (q (q (w 0x200dc539044d 0x2f2439f401d897e 0x43c2888ae10726 0x1b42010c92f0002) (w 0x97c132806b00be 0x840f78027068e 0x6ba010c7450022 0xd1c0f785110726)) (q (w 0x1994010873d125e 0x740088745044a 0x8d423784548047 0x220439e87451286) (w 0x16f4010873d0046 0x17dc32d86650cea 0x4400e82250c16 0xfac1c982f48043)))))) (q (q (q (q (q (w 0x103c0b5806b1696 0x8943ce86d90bc6 0x1e8439b823d056a 0x43c00880210ea6) (w 0xc8402540218002 0xec2e682670b4a 0x1d143a68749037a 0x13fc00e87310e82)) (q (w 0x182c44184170c5a 0x4401085f70b7a 0x8c02987a88047 0x4401084170c5a) (w 0x8e03580368043 0x3fc1c18a5d07da 0xf1c1d9844704be 0x167c2cd806708ea))) (q (q (w 0x84c43281ef02f2 0x24bc00889370a42 0x1d2410585c0804b 0x220c2de803b0062) (w 0x105c30585f70c5a 0x6f43a0873109fe 0x24bc008801d0e8a 0x187416f40278042)) (q (w 0x72c07880e901be 0x19bc15780450f12 0xa3403d8267079a 0x5c2f1869502d6) (w 0x24bc11284170212 0x18439b8753021e 0x8401287a90022 0x18a00bc0270002)))) (q (q (q (w 0x1a8c55387410e62 0x6f4317837d0bee 0x86305867518b6 0x1ac4a1840b07d9) (w 0x1d34476853b0042 0x6f43a3862f06d6 0xfc403c40218e8a 0x12b4338839307b2)) (q (w 0x843a48267139e 0x1d340de862f06d6 0x743a2874711da 0x182c4a584170d2a) (w 0x18ba00ec011002e 0x76402a4021807e 0x1a8c00f82430236 0x7cc2fb86b318b6))) (q (q (w 0x186c0de803b0042 0x99c031401f89d2 0x182401d801f049a 0x316c1be84e90c36) (w 0x6f431785f70d66 0x1d043a388ed003f 0x161425f87450e62 0x5c0088001003a)) (q (w 0x73c1578436803b 0x105c31688510cde 0x1ea2010c5f70d46 0x1843448021001a) (w 0x1ab4307823d0f3a 0x1a8c08480bf036e 0x4087816b0bee 0x5c00884e90812))))) (q (q (q (q (w 0x161400e87370ea6 0xe4c64784ea801b 0x273c12382430a8a 0x1a543d481210a2a) (w 0x1a0c2fb86b3082e 0x1e9c3d286890196 0x38a010c7ad00d6 0x1ac0068021081e)) (q (w 0x8f40b586d90f3a 0x1a2439b87a5005e 0x17dc20486b3003a 0x400b810f09d2) (w 0x66414a40018022 0x83c50586f4801b 0x5e09f81430382 0x7600880a510d9))) (q (q (w 0x52406481ef0045 0x7bc5094021860e 0xa940d582188047 0x85a012c217052a) (w 0xaf2013c011003a 0xf4437740218042 0x1c3416c870f0e16 0x409a800c805b)) (q (w 0xbe01c879e801b 0x8414582650da9 0xc62fb86a3042e 0x1c1c37984cb003d) (w 0xa5200fc7030e12 0x2bd201bc02500ae 0x604000403b80da 0xfe1c587ee807b)))) (q (q (q (w 0x130c28482f70041 0x8cc01e801d02ae 0x44006803b050e 0x25da01dc001028a) (w 0x10649780fb08ba 0xf941b440438022 0xecc3998bca808b 0x115c4bb8045090a)) (q (w 0x1ae4497805101f6 0x31406680e1082e 0x10c1048011007e 0x3240ab830703de) (w 0xf4052801d02ee 0x4008800d026a 0x76000817b0076 0x2b3201dc9770041))) (q (q (w 0x89c286801b0a4a 0xea00dc2ab02ae 0x40c08011015e 0xbdc1ab8ab88077) (w 0x4434f897704be 0xec497801b0042 0x3400081810022 0x36000817b003a)) (q (w 0x1bb200dc6bf059d 0x7602c804f0a56 0x864bb802d061d 0x407e803702ed) (w 0x9a016c011001a 0x4016800b007a 0x6040184027801a 0x440c788c10016)))))))) (q (q (q (q (q (q (w 0xde016800d0002 0x5ec010805b0061 0x401381810022 0x20cc01b802d0016) (w 0x3ea005c00d09d2 0x25fc14f400d92ee 0x9e22e83170a42 0x3ec00e8265184d)) (q (w 0x5ec0068027005b 0x7bc49781810022 0x40058005052a 0x20cc0dc8020801b) (w 0xfbc205850909d2 0x5ec20a80330dc6 0xa54006809b043a 0x2c0c080050022))) (q (q (w 0xc00880250002 0x40bf800b000a 0x24bc01180408007 0x284c0f7802c800b) (w 0x50c0088005125e 0x400181370282 0x3b400d4005807a 0x142c00f808f05b2)) (q (w 0x186c419803d0b0a 0x14112866509d2 0xc08780010282 0xac0a3400b8022) (w 0x2c00e8c2704ca 0x440028141021e 0x40018137007a 0x192002c00102fe)))) (q (q (q (w 0x1054251856f0342 0x10cc2748833002e 0x44057843f02e6 0xc0a0813f026e) (w 0x52005c001000a 0x50c37a87550462 0x15ec0f6400d827e 0x1c01480350afe)) (q (w 0xd8c13a859108be 0xa14414810b0586 0x340b98143009a 0x50400580050302) (w 0x1e00880010006 0x141ea80690129 0x20cc0104007800e 0x4dc00884e90302))) (q (q (w 0x2e00380010006 0x121431686c5005d 0x43c21f896d082e 0xc09b8141000e) (w 0x56002800b0002 0x20cc0a38bc90071 0x894274825f0cca 0x2dec4f680730726)) (q (w 0x6040878011001a 0xc09b8141000e 0x54002800b0002 0x600c800102fe) (w 0xd4400040038012 0x1e1a68000800b 0x2004c00f0001 0xd3c000400b8026))))) (q (q (q (q (w 0x3e3ad8000801b 0x2e2008c7c90001 0x4e00480030016 0x120c087823d0e75) (w 0x1f0c00680050002 0x441ad40158002 0x1cec33485d1001e 0x2400580010006)) (q (w 0x4cc21c8214802f 0xfcc1b8849309de 0x194c1f0812907ee 0x21a407b83990dd6) (w 0x199432d85e3055a 0x6e008800f044a 0x8da00ec3530001 0x121430a401f8302))) (q (q (w 0x10d4448871d0fbe 0x415987d3035a 0x108c0ff4021800a 0x20c07b836f0aea) (w 0xacc3e9801b00fa 0x32c45680210f8e 0x400780110e76 0x19a43e180170f36)) (q (w 0x2400580010f9e 0xb8c00f40178006 0x1f0c1fc80030002 0x2400b87cf0cd2) (w 0x6e000800b0006 0x1f4c2ba83fb003d 0xa1c3e3801b0566 0x1f0c33487cf002e)))) (q (q (q (w 0x2400580010006 0x8da00bc005001a 0x1f0c035807702b6 0x4c0018001002e) (w 0x340c68482802f 0x6bc3e7401b800a 0x5400fc7c70732 0x1f0c00e87d30ba2)) (q (w 0x6c00f40158002 0x5400b82250bc6 0x1f0c00e87d30e76 0xa1c00f40158002) (w 0x743e987c3002a 0x5e0068001000a 0xc004801507f2 0x2f2400c401b8016))) (q (q (w 0x5c03582dd021e 0xe6400d82250cca 0x1f4c00a82870f8e 0x400987c3003a) (w 0xf54002c005001a 0x41ad873a8027 0x200ac00f0022 0x19a200bc0050a3e)) (q (w 0x2c0048017002a 0x1c0028a510006 0x19c43cd4009801a 0x60411b82690f9e) (w 0x4c00083f50012 0x1c0028a510006 0x17f40024003801a 0x12004c0030002)))))) (q (q (q (w 0x2e006800707de 0x34002800707cd 0x2439d8000800f 0x743e980008013) (w 0x56035800a801b 0x2c002800306fd 0x161f880068007 0xe00186dd0001)) (q (w 0x600983f50001 0x182a003c5cb0449 0x9cc001400b91ea 0x5ac00440138002) (w 0x2aa004c01507fa 0x1c0018015000a 0x2c2a38000800f 0x25f40004015800a))) (q (w 0x16002800d0016 0x2e008800f03f9 0x600182ef0001 0xabc11581530015) (w 0x54002800703b2 0x240098001057a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h43 h55 h59 h60 h61 h80 h95 h96 h112 h123 h124 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2578003 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4142 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1046,Z2040,Z3538⟩,⟨Z317,Z1227,(R Z2327 u125 125),Z3801⟩,⟨(R (R Z564 u91 91) u107 107),(R (R Z1497 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),Z3930⟩,⟨(R u112 (R u80 Z812 80) 112),(R u34 Z1811 34),(R u124 Z3111 124),Z4020⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1077 18),Z2064,Z3591⟩,⟨Z347,Z1267,Z2365,Z3835⟩,⟨Z628,(R u32 Z1515 32),Z2781,Z3951⟩,⟨(R u82 Z901 82),Z1874,(R Z3229 u128 128),(R Z4042 u91 91)⟩⟩,⟨⟨(R u1 Z205 1),Z1130,(R u98 Z2152 98),Z3641⟩,⟨(R u1 Z421 1),(R u82 Z1332 82),(R u112 (R u80 Z2474 80) 112),Z3881⟩,⟨Z657,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R Z2880 u55 55),Z3973⟩,⟨Z937,(R u34 Z1917 34),Z3337,Z4079⟩⟩,⟨⟨Z249,(R u32 Z1184 32),(R u124 (R u112 Z2266 112) 124),Z3735⟩,⟨Z512,(R u124 Z1436 124),Z2598,Z3908⟩,⟨(R u80 Z701 80),(R u98 Z1737 98),(R (R Z2934 u59 59) u61 61),Z3994⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),Z3464,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1053,Z2044,Z3543⟩,⟨Z323,(R Z1234 u96 96),Z2336,Z3808⟩,⟨(R Z590 u16 16),(R u32 Z1501 32),Z2736,Z3935⟩,⟨(R u112 (R u80 Z821 80) 112),(R u98 Z1829 98),(R Z3198 u61 61),Z4026⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1089 18),(R u43 Z2076 43),Z3602⟩,⟨(R Z375 u16 16),(R u18 Z1290 18),(R u112 Z2370 112),Z3842⟩,⟨Z633,Z1525,Z2788,Z3956⟩,⟨(R u82 Z909 82),Z1887,(R u63 (R u32 Z3268 32) 63),(R Z4046 u91 91)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1151 u31 31) u55 55),(R u98 Z2161 98),Z3683⟩,⟨(R u65 Z443 65),Z1355,Z2488,Z3885⟩,⟨Z663,(R u34 (R u1 Z1668 1) 34),Z2897,Z3977⟩,⟨(R (R Z967 u91 91) u115 115),(R u98 Z1937 98),Z3392,Z4089⟩⟩,⟨⟨(R Z298 u66 66),Z1192,Z2276,Z3756⟩,⟨(R u43 Z519 43),Z1452,(R (R Z2619 u55 55) u59 59),Z3914⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 (R Z1745 u66 66) 98),Z2971,(R Z4005 u115 115)⟩,⟨(R u82 Z1011 82),(R Z2006 u111 111),Z3489,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4153 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,(R u112 Z2051 112),Z3572⟩,⟨Z336,Z1242,(R u112 Z2356 112),Z3817⟩,⟨Z619,Z1506,(R (R Z2752 u119 119) u125 125),Z3940⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,Z3220,Z4030⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),(R (R Z2114 u107 107) u121 121),Z3617⟩,⟨(R u80 Z393 80),(R u18 Z1303 18),Z2380,Z3854⟩,⟨Z643,Z1546,Z2799,Z3961⟩,⟨(R u82 (R Z916 u66 66) 82),Z1898,Z3321,Z4053⟩⟩,⟨⟨(R u65 Z226 65),Z1156,(R (R u43 Z2193 43) u59 59),Z3690⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),Z3897⟩,⟨Z669,(R u98 (R u65 Z1694 65) 98),(R (R Z2906 u119 119) u128 128),Z3982⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),Z3439,Z4093⟩⟩,⟨⟨Z306,(R u32 Z1200 32),(R Z2302 u61 61),Z3786⟩,⟨(R u43 Z525 43),(R (R Z1469 u31 31) u61 61),Z2654,Z3919⟩,⟨(R u80 Z751 80),(R u43 Z1764 43),(R u124 Z3004 124),Z4009⟩,⟨Z1025,Z2011,Z3496,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4158,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1072,(R u112 Z2055 112),Z3578⟩,⟨Z343,Z1251,Z2361,Z3829⟩,⟨Z624,Z1510,Z2762,(R Z3944 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,(R (R Z3224 u125 125) u128 128),(R Z4036 u91 91)⟩⟩,⟨⟨Z146,(R u82 Z1115 82),(R u34 Z2128 34),Z3632⟩,⟨(R u1 Z408 1),(R u82 Z1323 82),(R u63 (R u43 Z2399 43) 63),Z3873⟩,⟨Z648,(R u32 (R (R Z1627 u16 16) u31 31) 32),Z2805,Z3965⟩,⟨Z926,Z1905,Z3327,Z4060⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1179 u95 95) u119 119),(R u43 Z2227 43),Z3721⟩,⟨Z471,(R u32 Z1400 32),(R u98 (R u82 Z2577 82) 98),(R Z3901 u91 91)⟩,⟨(R Z694 u16 16),(R u98 Z1731 98),(R Z2911 u128 128),Z3986⟩,⟨(R u18 Z985 18),Z1971,Z3458,(R Z4097 u121 121)⟩⟩,⟨⟨Z310,Z1214,(R (R Z2323 u111 111) u125 125),Z3793⟩,⟨(R u43 Z532 43),Z1478,(R u124 Z2691 124),(R Z3923 u91 91)⟩,⟨(R u80 Z804 80),(R (R Z1798 u107 107) u115 115),(R u124 (R u123 Z3100 123) 124),Z4015⟩,⟨Z1038,Z2018,Z3521,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4143,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1048,Z2041,Z3539⟩,⟨Z318,(R Z1229 u96 96),(R (R Z2328 u111 111) u125 125),Z3803⟩,⟨Z568,(R Z1498 u125 125),(R (R Z2722 u55 55) u61 61),Z3932⟩,⟨(R u80 Z814 80),(R u98 Z1826 98),(R (R u124 Z3123 124) u128 128),Z4021⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4166 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1081 18),(R u43 Z2065 43),Z3593⟩,⟨Z348,(R (R Z1283 u91 91) u121 121),(R u112 Z2367 112),Z3837⟩,⟨Z630,(R u32 Z1516 32),Z2782,Z3953⟩,⟨(R u82 Z903 82),Z1880,(R u63 Z3235 63),(R Z4043 u91 91)⟩⟩,⟨⟨(R u1 Z206 1),Z1132,(R u98 Z2154 98),Z3665⟩,⟨(R u1 Z423 1),Z1343,(R u112 (R u80 Z2476 80) 112),Z3882⟩,⟨Z658,(R u32 (R Z1632 u16 16) 32),(R Z2881 u55 55),Z3974⟩,⟨Z938,(R u34 Z1922 34),Z3339,Z4080⟩⟩,⟨⟨Z261,(R u32 Z1187 32),(R u112 Z2267 112),Z3738⟩,⟨Z513,(R u124 Z1440 124),Z2604,Z3911⟩,⟨(R u80 Z713 80),(R u98 Z1739 98),(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨(R u82 Z1008 82),Z1988,Z3465,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4147 u121 121),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1058,(R u112 Z2045 112),Z3546⟩,⟨Z332,Z1235,Z2337,Z3809⟩,⟨(R u80 Z597 80),(R u32 Z1502 32),(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨(R (R u80 Z824 80) u96 96),(R u98 Z1836 98),(R Z3199 u61 61),Z4027⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1093 18),(R u43 Z2077 43),Z3613⟩,⟨(R Z377 u16 16),(R u18 Z1293 18),(R u112 Z2371 112),Z3847⟩,⟨Z634,Z1533,Z2793,Z3957⟩,⟨(R u82 Z910 82),Z1892,(R u63 (R u32 Z3273 32) 63),(R (R Z4047 u91 91) u121 121)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1153 u31 31) u55 55),Z2166,Z3684⟩,⟨(R u65 Z446 65),(R (R Z1363 u31 31) u59 59),Z2499,Z3886⟩,⟨Z664,(R u34 (R u1 Z1669 1) 34),Z2898,(R Z3978 u121 121)⟩,⟨Z970,(R u98 Z1938 98),Z3397,Z4090⟩⟩,⟨⟨Z300,(R u32 Z1196 32),(R Z2297 u61 61),Z3763⟩,⟨(R u43 Z521 43),Z1453,(R (R Z2620 u55 55) u59 59),(R Z3915 u121 121)⟩,⟨(R (R Z748 u16 16) u31 31),Z1746,Z2972,(R Z4006 u115 115)⟩,⟨(R u82 Z1012 82),(R (R Z2008 u111 111) u119 119),Z3491,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4154 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1069,(R u112 Z2052 112),Z3574⟩,⟨Z340,Z1245,(R u112 Z2357 112),Z3823⟩,⟨Z620,Z1507,Z2753,Z3941⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z3221,(R Z4031 u121 121)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),(R (R Z2116 u107 107) u121 121),Z3618⟩,⟨(R u80 Z399 80),(R u18 Z1305 18),(R u63 (R u43 Z2394 43) 63),Z3861⟩,⟨Z645,(R Z1547 u96 96),Z2800,Z3962⟩,⟨Z917,Z1900,Z3323,Z4055⟩⟩,⟨⟨(R u65 Z227 65),Z1158,(R (R u43 Z2195 43) u59 59),Z3716⟩,⟨(R u65 Z452 65),Z1394,(R u34 (R u18 Z2557 18) 34),Z3898⟩,⟨Z679,(R u98 (R u65 Z1695 65) 98),(R (R Z2907 u119 119) u128 128),(R Z3983 u91 91)⟩,⟨(R u18 Z981 18),Z1955,Z3445,Z4094⟩⟩,⟨⟨Z307,(R u32 Z1202 32),Z2307,Z3787⟩,⟨(R u43 Z528 43),(R (R Z1470 u31 31) u61 61),(R Z2671 u60 60),Z3920⟩,⟨(R u80 Z752 80),Z1765,(R u124 Z3007 124),Z4010⟩,⟨Z1027,Z2014,Z3498,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4159 u121 121),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,Z2056,Z3579⟩,⟨Z344,Z1254,Z2362,Z3830⟩,⟨Z625,(R u32 Z1512 32),Z2767,Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),Z1867,(R (R Z3225 u125 125) u128 128),(R Z4037 u91 91)⟩⟩,⟨⟨Z159,(R u82 Z1120 82),(R u98 Z2145 98),Z3633⟩,⟨(R u1 Z411 1),(R u82 Z1325 82),(R u63 (R u43 Z2401 43) 63),Z3874⟩,⟨Z650,(R u32 (R Z1628 u31 31) 32),Z2859,Z3968⟩,⟨Z934,(R u34 Z1906 34),Z3328,Z4061⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1180 u95 95) u119 119),(R u43 Z2232 43),Z3722⟩,⟨Z472,(R u32 Z1406 32),(R u98 (R u82 Z2583 82) 98),Z3902⟩,⟨(R Z695 u16 16),(R u98 Z1732 98),Z2922,Z3990⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),Z3460,(R Z4098 u121 121)⟩⟩,⟨⟨Z314,Z1215,(R Z2324 u111 111),Z3794⟩,⟨(R (R Z561 u91 91) u107 107),Z1481,(R u124 Z2693 124),Z3924⟩,⟨(R u112 (R u80 Z807 80) 112),Z1799,(R u124 (R u123 Z3105 123) 124),Z4016⟩,⟨Z1039,Z2021,Z3524,(R Z4130 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u112 Z2042 112),Z3540⟩,⟨Z319,(R Z1232 u96 96),Z2329,Z3805⟩,⟨Z573,(R (R Z1499 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),Z3933⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 Z1827 98),Z3177,Z4022⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1083 18),(R u43 Z2067 43),Z3595⟩,⟨Z349,(R (R Z1285 u91 91) u121 121),(R u112 Z2368 112),Z3839⟩,⟨Z631,Z1519,Z2783,Z3954⟩,⟨(R u82 Z906 82),Z1881,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z4044 u91 91) u115 115)⟩⟩,⟨⟨(R u1 Z207 1),Z1135,(R u98 Z2157 98),Z3670⟩,⟨(R u65 Z434 65),Z1344,(R u112 (R u80 Z2479 80) 112),Z3883⟩,⟨Z659,(R u34 (R u1 Z1663 1) 34),(R Z2883 u55 55),(R Z3975 u115 115)⟩,⟨Z940,(R u98 Z1932 98),Z3341,Z4083⟩⟩,⟨⟨(R Z294 u66 66),(R u32 Z1190 32),(R u124 (R u112 Z2268 112) 124),Z3739⟩,⟨(R u43 Z516 43),(R (R Z1441 u91 91) u96 96),(R (R Z2615 u55 55) u59 59),(R Z3912 u115 115)⟩,⟨Z724,(R u98 Z1740 98),(R (R Z2938 u59 59) u61 61),Z3998⟩,⟨(R u82 Z1009 82),Z1997,Z3467,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4148 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1063,(R u112 Z2046 112),Z3559⟩,⟨Z334,Z1236,Z2338,Z3810⟩,⟨Z615,(R u32 Z1503 32),(R (R Z2748 u119 119) u125 125),(R Z3937 u121 121)⟩,⟨Z830,(R u98 Z1837 98),(R Z3200 u61 61),(R Z4028 u115 115)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1094 18),(R u43 Z2080 43),Z3614⟩,⟨(R u80 Z387 80),(R u18 Z1297 18),Z2374,Z3848⟩,⟨Z637,Z1535,Z2794,(R Z3958 u121 121)⟩,⟨(R u82 Z912 82),Z1893,Z3317,(R Z4049 u91 91)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1154 u31 31) u55 55),(R u43 Z2185 43),Z3686⟩,⟨(R u65 Z447 65),(R (R Z1364 u31 31) u59 59),Z2511,Z3895⟩,⟨Z665,(R u98 (R u65 Z1689 65) 98),Z2901,Z3980⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),Z3399,(R Z4091 u115 115)⟩⟩,⟨⟨Z302,(R u32 Z1197 32),(R Z2299 u61 61),Z3765⟩,⟨(R u43 Z522 43),Z1464,Z2647,Z3917⟩,⟨(R (R Z749 u16 16) u31 31),(R u43 Z1751 43),(R Z2991 u60 60),Z4007⟩,⟨Z1021,(R (R Z2009 u111 111) u119 119),Z3493,(R Z4111 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4155 u115 115) u121 121),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1070,Z2053,Z3575⟩,⟨Z341,Z1247,(R u112 Z2358 112),Z3826⟩,⟨Z621,Z1508,Z2755,Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),Z1854,Z3222,Z4033⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),Z2117,Z3619⟩,⟨Z402,(R u82 Z1316 82),(R u63 Z2396 63),Z3866⟩,⟨Z646,(R Z1552 u96 96),Z2802,Z3963⟩,⟨Z922,Z1901,Z3324,Z4057⟩⟩,⟨⟨(R u65 Z231 65),(R Z1176 u95 95),(R (R u43 Z2196 43) u59 59),Z3718⟩,⟨Z455,(R u32 Z1395 32),(R u34 (R u18 Z2560 18) 34),Z3899⟩,⟨Z680,(R u34 (R Z1729 u2 2) 34),(R (R Z2909 u119 119) u128 128),(R Z3984 u91 91)⟩,⟨(R u18 Z982 18),Z1958,Z3451,Z4095⟩⟩,⟨⟨Z308,Z1205,Z2311,Z3789⟩,⟨Z529,(R (R Z1471 u31 31) u61 61),(R Z2673 u60 60),Z3921⟩,⟨(R u80 Z755 80),Z1779,(R Z3016 u121 121),(R Z4011 u121 121)⟩,⟨Z1032,Z2015,Z3505,(R Z4127 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4161,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1075,(R u112 Z2057 112),Z3586⟩,⟨Z345,Z1256,Z2363,Z3832⟩,⟨Z626,(R u32 Z1513 32),Z2768,Z3948⟩,⟨(R u82 (R u65 Z866 65) 82),Z1868,(R (R Z3226 u125 125) u128 128),(R Z4038 u91 91)⟩⟩,⟨⟨Z185,Z1126,(R u98 Z2148 98),Z3635⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),(R u63 Z2402 63),Z3875⟩,⟨Z654,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2872,Z3969⟩,⟨Z935,(R u34 Z1910 34),Z3333,(R Z4062 u121 121)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1181 u95 95) u119 119),(R u124 (R u112 Z2261 112) 124),Z3724⟩,⟨Z486,(R u32 Z1411 32),(R u98 (R u82 Z2586 82) 98),Z3905⟩,⟨(R u80 Z699 80),(R u98 Z1735 98),Z2932,Z3992⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),Z3462,Z4101⟩⟩,⟨⟨Z315,Z1218,(R (R Z2325 u111 111) u125 125),Z3799⟩,⟨(R (R Z562 u91 91) u107 107),(R (R Z1495 u95 95) u125 125),(R Z2696 u115 115),Z3927⟩,⟨(R u80 Z808 80),(R u34 Z1802 34),(R u124 (R u123 Z3106 123) 124),(R Z4017 u91 91)⟩,⟨Z1043,(R Z2032 u48 48),Z3525,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,Z2043,Z3542⟩,⟨Z320,(R Z1233 u96 96),Z2335,Z3806⟩,⟨(R Z588 u16 16),Z1500,(R (R Z2726 u55 55) u61 61),(R Z3934 u115 115)⟩,⟨(R u112 (R u80 Z818 80) 112),(R u98 Z1828 98),Z3194,Z4024⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1087 18),Z2074,Z3596⟩,⟨(R Z374 u16 16),Z1288,(R u112 Z2369 112),Z3840⟩,⟨Z632,Z1520,Z2787,(R Z3955 u115 115)⟩,⟨(R u82 Z907 82),Z1886,(R u63 Z3266 63),(R Z4045 u91 91)⟩⟩,⟨⟨(R u1 Z211 1),Z1141,(R u98 Z2160 98),Z3682⟩,⟨(R u65 Z440 65),Z1349,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3884⟩,⟨Z660,(R u34 (R u1 Z1666 1) 34),(R Z2884 u55 55),Z3976⟩,⟨Z949,(R u98 Z1936 98),Z3385,Z4084⟩⟩,⟨⟨(R Z295 u66 66),(R u32 Z1191 32),(R u124 Z2269 124),Z3741⟩,⟨Z518,Z1447,(R (R Z2616 u55 55) u59 59),Z3913⟩,⟨Z735,(R u98 Z1742 98),Z2965,Z4003⟩,⟨(R u82 Z1010 82),(R (R Z2005 u111 111) u119 119),Z3488,(R Z4108 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4152,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1064,Z2047,Z3560⟩,⟨Z335,Z1239,Z2339,Z3813⟩,⟨Z618,(R u32 Z1504 32),(R (R Z2750 u119 119) u125 125),Z3939⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R Z3201 u61 61),Z4029⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1103 82),Z2097,Z3615⟩,⟨(R u80 Z388 80),(R u18 Z1299 18),Z2375,Z3849⟩,⟨Z638,Z1536,Z2795,Z3960⟩,⟨(R u82 Z914 82),Z1894,Z3318,Z4052⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1155 u31 31) u55 55),(R (R u43 Z2191 43) u59 59),Z3688⟩,⟨(R u65 Z449 65),(R (R Z1366 u31 31) u59 59),(R (R Z2538 u115 115) u121 121),Z3896⟩,⟨Z666,(R u98 (R u65 Z1692 65) 98),Z2904,Z3981⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z3432,(R Z4092 u115 115)⟩⟩,⟨⟨Z304,(R u32 Z1199 32),(R Z2300 u61 61),Z3784⟩,⟨Z524,(R Z1468 u31 31),Z2653,Z3918⟩,⟨(R Z750 u31 31),(R u43 Z1763 43),(R u124 Z3003 124),Z4008⟩,⟨Z1023,(R (R Z2010 u111 111) u119 119),Z3495,Z4113⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4157 u115 115),Z88,Z88⟩,Z1071,(R u112 Z2054 112),Z3577⟩,⟨Z342,Z1248,(R u112 Z2359 112),Z3827⟩,⟨Z622,Z1509,Z2761,Z3943⟩,⟨(R u82 (R u65 Z859 65) 82),Z1855,Z3223,(R Z4034 u91 91)⟩⟩,⟨⟨Z139,(R u82 Z1114 82),(R u34 Z2125 34),Z3620⟩,⟨Z406,(R u82 Z1319 82),(R u63 Z2398 63),Z3868⟩,⟨Z647,(R u32 Z1617 32),Z2804,(R Z3964 u91 91)⟩,⟨Z924,Z1903,Z3325,(R Z4059 u115 115)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1177 u95 95) u119 119),Z2223,Z3719⟩,⟨Z460,(R u32 Z1399 32),(R u34 (R u18 Z2561 18) 34),Z3900⟩,⟨(R Z692 u16 16),(R u98 Z1730 98),(R (R Z2910 u119 119) u128 128),Z3985⟩,⟨(R u18 Z983 18),Z1959,Z3456,Z4096⟩⟩,⟨⟨Z309,Z1212,Z2320,Z3791⟩,⟨(R u43 Z531 43),(R (R Z1473 u31 31) u61 61),(R u124 Z2690 124),Z3922⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1796 u107 107) u115 115),(R u124 (R u123 Z3099 123) 124),(R Z4012 u121 121)⟩,⟨Z1037,Z2017,Z3517,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4162 u121 121),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,Z2060,Z3589⟩,⟨Z346,Z1260,Z2364,Z3833⟩,⟨Z627,(R u32 Z1514 32),Z2779,Z3949⟩,⟨(R u18 (R Z900 u2 2) 18),Z1872,(R (R Z3227 u125 125) u128 128),(R Z4040 u91 91)⟩⟩,⟨⟨(R Z188 u66 66),Z1129,(R u98 Z2151 98),Z3639⟩,⟨(R u1 Z420 1),(R u82 Z1331 82),(R u112 Z2472 112),Z3880⟩,⟨Z656,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2875,Z3971⟩,⟨Z936,(R u34 Z1911 34),Z3335,Z4064⟩⟩,⟨⟨(R u65 Z239 65),Z1182,(R u112 Z2262 112),Z3733⟩,⟨(R Z506 u66 66),(R Z1418 u60 60),(R u98 (R u82 Z2587 82) 98),Z3906⟩,⟨(R u80 Z700 80),(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z3993⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),Z3463,Z4102⟩⟩,⟨⟨Z316,Z1224,(R (R Z2326 u111 111) u125 125),Z3800⟩,⟨(R (R Z563 u91 91) u107 107),(R (R Z1496 u95 95) u125 125),Z2700,Z3928⟩,⟨(R u112 (R u80 Z810 80) 112),(R u34 Z1810 34),(R u124 (R u123 Z3107 123) 124),Z4018⟩,⟨Z1044,(R u112 Z2039 112),Z3536,(R Z4141 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
