import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2574642 : Store4 := (node (node (node (node (node (lf 548871) (lf 102815948431499) (lf 14832738445) (lf 3342661)) (node (lf 43433863553039) (lf 8855301943827363070096) (lf 68725718556701) (lf 12215148598)) (node (lf 12282159251) (lf 101717107974297) (lf 15772442827) (lf 12885639232)) (node (lf 10805813401) (lf 4722659250934311747616) (lf 8121147507) (lf 10805813401))) (node (node (lf 9597689991) (lf 11879686285) (lf 14027448525) (lf 95667175669776)) (node (lf 44532435656719) (lf 1482805) (lf 63229100089443) (lf 16241279011)) (node (lf 828750302635262088) (lf 9150449853405433594008) (lf 7584211023) (lf 16107724912)) (node (lf 1859747) (lf 1630403) (lf 1990891) (lf 1859747))) (node (node (lf 756688309946753158) (lf 792729753094504590) (lf 8855378520966094717072) (lf 10939990040)) (node (lf 3422773267) (lf 31339772796951) (lf 128108608413863) (lf 131953073193006)) (node (lf 1286173) (lf 1548349) (lf 132506722107568) (lf 15435874394)) (node (lf 100616656707719) (lf 127007486189767) (lf 974943) (lf 100616656707719))) (node (node (lf 13624369291) (lf 97318524526737) (lf 1720518) (lf 10940022812)) (node (lf 117108525703317) (lf 101167352135830) (lf 136904835915945) (lf 12214829110)) (node (lf 423372451980984334) (lf 106115557073053) (lf 16309313715) (lf 15436054630)) (node (lf 15637749927) (lf 58829979639883) (lf 3350935) (lf 15637749927)))) (node (node (node (lf 1204359) (lf 6862972516324592599178) (lf 4058707078566841466894) (lf 3318163)) (node (lf 96216999387275) (lf 92487031301390908245950482) (lf 121510263619740) (lf 12886237248)) (node (lf 48932092846103) (lf 136902151184567) (lf 1941613) (lf 133053792796736)) (node (lf 106113677861009) (lf 106115557171361) (lf 7986896951) (lf 106113677861009))) (node (node (lf 11208351879) (lf 15906218125) (lf 132505178595529) (lf 9664225296)) (node (lf 114908697059465) (lf 12416622771) (lf 1089997568896155810) (lf 1015843)) (node (lf 50031738724379) (lf 1531963) (lf 7449960495) (lf 16644595832)) (node (lf 1482915) (lf 11953940565911115726914) (lf 68727329366109) (lf 1482915))) (node (node (lf 2885804043) (lf 96218677297294) (lf 14295916691) (lf 105563317338136)) (node (lf 14161191059) (lf 65424633258007) (lf 1044962122311188646) (lf 102266795671606)) (node (lf 121506572230805) (lf 68723570860061) (lf 64329148424243) (lf 16643981402)) (node (lf 127005338427527) (lf 13893165191) (lf 778303) (lf 127005338427527))) (node (node (lf 86321394720907) (lf 132503030849705) (lf 1622166) (lf 105563585773596)) (node (lf 1237015) (lf 1515577) (lf 1080992019110232232) (lf 113262180548666)) (node (lf 2214830105) (lf 4362592311) (lf 2007157) (lf 15704490090)) (node (lf 12416524425) (lf 129206509461643) (lf 3309861) (lf 12416524425)))) (node (node (node (lf 1335435) (lf 8633913991695749628042) (lf 114912858267791) (lf 3211639)) (node (lf 113811198697611) (lf 102816485367955) (lf 14832771233) (lf 737315)) (node (lf 101715631349911) (lf 106115288703129) (lf 132507057873101) (lf 13826023502)) (node (lf 864779649611399312) (lf 106115490054320) (lf 4722911483303528562776) (lf 864779649611399312))) (node (node (lf 13356032135) (lf 4058562945784431853606) (lf 132505178595473) (lf 126453501706256)) (node (lf 114910844690577) (lf 12685090997) (lf 958565) (lf 105564793733166)) (node (lf 50031738707987) (lf 279255615845777434) (lf 1974385) (lf 13825253454)) (node (lf 98967590600866) (lf 1679561) (lf 576529479565541436) (lf 98967590600866))) (node (node (lf 9597722763) (lf 62126769446959) (lf 14832804051) (lf 10201284632)) (node (lf 14161240211) (lf 4353710855362368028694) (lf 66528037642343) (lf 113261912113206)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 531488535422320690) (lf 16107044965)) (node (lf 8486322021408760414342) (lf 14027399367) (lf 8658067521) (lf 8486322021408760414342))) (node (node (lf 112710479093899) (lf 106114751766673) (lf 51133398212635) (lf 126454307012636)) (node (lf 3691175955) (lf 35737953542169) (lf 59930564976683) (lf 128655343566906)) (node (lf 4362346521) (lf 4228341807) (lf 68727597867093) (lf 136355683172466)) (node (lf 58827831877675) (lf 7315497035) (lf 3162411) (lf 58827831877675)))) (node (node (node (lf 873787397950750854) (lf 11879686315) (lf 113813011087502) (lf 3219847)) (node (lf 927837190414786698) (lf 6863008549520194945170) (lf 14765654176) (lf 15704342563)) (node (lf 720660063086346376) (lf 136902151184553) (lf 130307833036972) (lf 15436636262)) (node (lf 811043) (lf 581699) (lf 16712106216) (lf 811043))) (node (node (lf 40133852274697) (lf 97318524510375) (lf 16174948553) (lf 136349106503696)) (node (lf 7674638256168252833928) (lf 16443220149) (lf 4353927054535982366758) (lf 11677679662)) (node (lf 85772310036618) (lf 12550824107) (lf 132506789224625) (lf 133054732320846)) (node (lf 88859811120682653817520134) (lf 1630279) (lf 1056879) (lf 88859811120682653817520134))) (node (node (lf 10403045515) (lf 35737416572945) (lf 14832803989) (lf 131951596797976)) (node (lf 86321931657363) (lf 101717107859607) (lf 136905372803303) (lf 128655075131446)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 16443662515) (lf 128658296356966)) (node (lf 3825606697) (lf 14027399305) (lf 3162371) (lf 3825606697))) (node (node (lf 918828892453732493) (lf 132504104607913) (lf 423388948615217178) (lf 136349911810076)) (node (lf 10268893331) (lf 66524816023593) (lf 495454789460115498) (lf 12483264570)) (node (lf 35736342732817) (lf 516143) (lf 134706483601589) (lf 35736342732817)) (node (lf 90068884532266470469812234) (lf 14832771277) (lf 3277107) (lf 90068884532266470469812234))))) (node (node (node (node (lf 548883) (lf 102816082649227) (lf 1695823) (lf 3211591)) (node (lf 3154239499) (lf 1466419) (lf 68725718491165) (lf 12482723875)) (node (lf 12282159239) (lf 136901614297269) (lf 15772442795) (lf 126456722931776)) (node (lf 106113677893777) (lf 4722659250934311682080) (lf 8121147495) (lf 106113677893777))) (node (node (lf 10134560903) (lf 15906250925) (lf 132505178595533) (lf 100065222246416)) (node (lf 2951695242168969052172) (lf 3825639475) (lf 106994141352965631956762658) (lf 16241680498)) (node (lf 1269787) (lf 9150418326558640242840) (lf 7584210991) (lf 16241279043)) (node (lf 10773348927599370633250) (lf 1663171) (lf 1990843) (lf 10773348927599370633250))) (node (node (lf 900812294115631238) (lf 96768768688294) (lf 1728595) (lf 95667712540696)) (node (lf 5570453523) (lf 65424767508519) (lf 127008828350631) (lf 133052584837166)) (node (lf 33537051025421) (lf 35738222026805) (lf 1085497268139327664) (lf 15704342618)) (node (lf 127005875314855) (lf 15503794375) (lf 974911) (lf 127005875314855))) (node (node (lf 13624500363) (lf 132503030849709) (lf 14094483606) (lf 95667980976156)) (node (lf 954848893111279762) (lf 828762948696850582) (lf 136905372803273) (lf 105565599039546)) (node (lf 423372451980951566) (lf 864795044787683500) (lf 16309182643) (lf 131957099724906)) (node (lf 12416589993) (lf 99740291179273090748661770) (lf 3277079) (lf 12416589993)))) (node (node (node (lf 1335431) (lf 8633913991695816810658) (lf 4058707078016750108686) (lf 3195235)) (node (lf 113809185431691) (lf 102816619602099) (lf 6376087631) (lf 1597603)) (node (lf 48932092846089) (lf 101717107875993) (lf 68727060930667) (lf 136352327729216)) (node (lf 10805780625) (lf 106115557105825) (lf 7986798647) (lf 10805780625))) (node (node (lf 13355835527) (lf 8707709976289488486540) (lf 114912858284177) (lf 13087408144)) (node (lf 97317584773263) (lf 12685058227) (lf 1089999767919411362) (lf 1335420)) (node (lf 6107127827) (lf 279256166205636650) (lf 7449927759) (lf 1015875)) (node (lf 1417385) (lf 1646787) (lf 68727329235005) (lf 1417385))) (node (node (lf 5033287691) (lf 1450033) (lf 133604958691475) (lf 10201096216)) (node (lf 10403111059) (lf 65424633159703) (lf 127558852591782) (lf 105565330604086)) (node (lf 121506572181645) (lf 68723839311925) (lf 65428660052019) (lf 1015898)) (node (lf 127005875298439) (lf 15503777927) (lf 576525630872207422) (lf 127005875298439))) (node (node (lf 95117487743115) (lf 106114751783057) (lf 14094483606) (lf 13087506460)) (node (lf 1677910035) (lf 35737953558553) (lf 1117020816129196200) (lf 12482986042)) (node (lf 2214830097) (lf 4362592303) (lf 68727597867123) (lf 133057014022256)) (node (lf 15637881001) (lf 927853687049044106) (lf 3326245) (lf 15637881001)))) (node (node (node (lf 1597579) (lf 1417261) (lf 114363102478534) (lf 3252619)) (node (lf 113811198697607) (lf 102816619585683) (lf 1802448) (lf 1335386)) (node (lf 101715094462601) (lf 136902151184565) (lf 132507057873069) (lf 737347)) (node (lf 319523) (lf 106115490054304) (lf 4722911483303528562744) (lf 319523))) (node (node (lf 7305658333200028598407) (lf 4058562945784431853582) (lf 16174948557) (lf 128652524994576)) (node (lf 6493974569610265067656) (lf 12416622741) (lf 1892455) (lf 11677491246)) (node (lf 50031738707979) (lf 103916399648939) (lf 132507057856721) (lf 126457662455886)) (node (lf 1368103) (lf 1745097) (lf 576529479028670524) (lf 1368103))) (node (node (lf 10403029131) (lf 62125695688721) (lf 16443416787) (lf 10201374744)) (node (lf 14161436819) (lf 4353710854812276670486) (lf 62129454243913) (lf 12214550582)) (node (lf 8117414157133615939732) (lf 68723570745373) (lf 531487984525656114) (lf 16241279077)) (node (lf 1384489) (lf 15638012103) (lf 8658034801) (lf 1384489))) (node (node (lf 918820095555379338) (lf 132504104607917) (lf 50033349713947) (lf 128653330300956)) (node (lf 3691175943) (lf 66524816023605) (lf 495455339820105802) (lf 131953878499386)) (node (lf 4362346513) (lf 516155) (lf 68727597867061) (lf 16241361010)) (node (lf 58827831894059) (lf 14027432139) (lf 3244331) (lf 58827831894059)))) (node (node (node (lf 1543626759) (lf 12684992683) (lf 1712209) (lf 83572547584016)) (node (lf 927837190414786694) (lf 8929061901273753084066) (lf 1704096) (lf 15704809578)) (node (lf 828750302635278484) (lf 136902151184537) (lf 131957301805228) (lf 15704342595)) (node (lf 1368227) (lf 614467) (lf 136905574121656) (lf 1368227))) (node (node (lf 84122371432583) (lf 97318524510351) (lf 14027399313) (lf 9664692240)) (node (lf 1812127763) (lf 16443154581) (lf 4353927053985891008550) (lf 11677769774)) (node (lf 102265051635858) (lf 12550824091) (lf 132506990739664) (lf 136353267253326)) (node (lf 100617059377319) (lf 56630151028807) (lf 1056863) (lf 100617059377319))) (node (node (lf 11476787339) (lf 62125695639569) (lf 16443416725) (lf 133051108442136)) (node (lf 99516071190675) (lf 100617327796375) (lf 132506789404873) (lf 131953610063926)) (node (lf 1812127759) (lf 103916399665309) (lf 134706483716307) (lf 131956831289446)) (node (lf 3837174995301750325256) (lf 15638012041) (lf 3260675) (lf 3837174995301750325256))) (node (node (lf 1171471) (lf 132504104607889) (lf 423388398255423514) (lf 10469998620)) (node (lf 100615582834823) (lf 66524816023577) (lf 130307900334251) (lf 12885450816)) (node (lf 35736342700049) (lf 1581121) (lf 136905641074869) (lf 35736342700049)) (node (lf 102816082665643) (lf 15906513101) (lf 3350935) (lf 102816082665643))))) (node (node (node (node (lf 9518817198302440800262) (lf 129205167055019) (lf 4058707078566841499718) (lf 3342663)) (node (lf 3154239495) (lf 63225878470707) (lf 14832803997) (lf 12483584058)) (node (lf 819738705199775878) (lf 106115288719529) (lf 15772246187) (lf 128655746220096)) (node (lf 10805813393) (lf 4722659250934043246624) (lf 8121147447) (lf 10805813393))) (node (node (lf 13355786375) (lf 12684992653) (lf 114912858316945) (lf 102264245534736)) (node (lf 2951695242168969052168) (lf 7852171315) (lf 133606435250403) (lf 16643981347)) (node (lf 3959660571) (lf 9150449853405433495704) (lf 7449960551) (lf 16241942642)) (node (lf 1384611) (lf 1728707) (lf 1925307) (lf 1384611))) (node (node (lf 900812294652502150) (lf 96768768688270) (lf 63228026200147) (lf 100065759117336)) (node (lf 10134659219) (lf 65424767508503) (lf 127558852821190) (lf 136351119769646)) (node (lf 51129237069837) (lf 35738222026781) (lf 1990771) (lf 16107044954)) (node (lf 100617059360903) (lf 13490512007) (lf 909407) (lf 100617059360903))) (node (node (lf 7453250302387237781643) (lf 106114751783081) (lf 1720470) (lf 100066027552796)) (node (lf 954862087250813074) (lf 101167352037526) (lf 136905372803241) (lf 12482797626)) (node (lf 423372451578298382) (lf 851282596235411612) (lf 133605898215603) (lf 133056611369066)) (node (lf 11879653513) (lf 129206509478091) (lf 3178789) (lf 11879653513)))) (node (node (node (lf 1597575) (lf 8633859947400709554314) (lf 114912858300615) (lf 3309923)) (node (lf 96216999387271) (lf 100617462112403) (lf 778331) (lf 13825064995)) (node (lf 88520954929301) (lf 136901614297257) (lf 68727060930637) (lf 12885917760)) (node (lf 12953329817) (lf 106115288670369) (lf 13798705064518622167094) (lf 12953329817))) (node (node (lf 11208417415) (lf 1433647) (lf 16174948559) (lf 113259361976336)) (node (lf 114909770817679) (lf 12148170901) (lf 827491) (lf 100067235512366)) (node (lf 6107127819) (lf 279256166205636634) (lf 7449927727) (lf 1597564)) (node (lf 1482921) (lf 1679555) (lf 576529479565672540) (lf 1482921))) (node (node (lf 2885902347) (lf 35737416622125) (lf 16309182611) (lf 13087473688)) (node (lf 12013723795) (lf 4353710855362368127014) (lf 127008761233574) (lf 12214362166)) (node (lf 121508719730837) (lf 68723839311917) (lf 531488535422451794) (lf 15435874405)) (node (lf 6715398561535624495238) (lf 8486430125394151096454) (lf 8658067577) (lf 6715398561535624495238))) (node (node (lf 112709673787531) (lf 132504104607919) (lf 66526426865689) (lf 113260167282716)) (node (lf 1677910023) (lf 66524816023607) (lf 1117024664621220008) (lf 12483076154)) (node (lf 4362346525) (lf 532543) (lf 68727329415253) (lf 136355548954736)) (node (lf 15637749897) (lf 1053954476615417994) (lf 3260711) (lf 15637749897)))) (node (node (node (lf 1335443) (lf 3288703019) (lf 114363102478478) (lf 3342711)) (node (lf 783705509597364358) (lf 133603213631667) (lf 14765654176) (lf 15435874339)) (node (lf 101715631349897) (lf 136901614280857) (lf 132507057627309) (lf 1597530)) (node (lf 352291) (lf 106115489988768) (lf 4722911483303528431672) (lf 352291))) (node (node (lf 13745036271623) (lf 4058562945784431820814) (lf 14027432081) (lf 131951059927056)) (node (lf 7674638247921714299016) (lf 16443187381) (lf 4353927054535982596166) (lf 13087653934)) (node (lf 102814874558611) (lf 12685107379) (lf 132507057856689) (lf 128656685744206)) (node (lf 56628540203047) (lf 1745101) (lf 563013732344234044) (lf 56628540203047))) (node (node (lf 11476770955) (lf 35737416605713) (lf 14295916693) (lf 126454038577176)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 62129454243881) (lf 12214640694)) (node (lf 8117414157133615939724) (lf 106115557187765) (lf 16443662563) (lf 16643981413)) (node (lf 3825541159) (lf 13490512009) (lf 8658034753) (lf 3825541159))) (node (node (lf 918828891648401546) (lf 132503030833297) (lf 423388948615282762) (lf 131951865233436)) (node (lf 10256632912558071889926) (lf 66524279119897) (lf 495455339820105770) (lf 133053390143546)) (node (lf 18143888220177) (lf 4228309039) (lf 136905641320661) (lf 16644014200)) (node (lf 90067113590792198824411146) (lf 14832738507) (lf 3309867) (lf 90067113590792198824411146)))) (node (node (node (lf 2617368583) (lf 15906218155) (lf 44535523123217) (lf 85771570872336)) (node (lf 927837190347636870) (lf 8929043885775664726162) (lf 14765654176) (lf 16107044899)) (node (lf 828746454143238280) (lf 136901614182553) (lf 7584211051) (lf 15705071722)) (node (lf 1400995) (lf 680003) (lf 16712106168) (lf 1400995))) (node (node (lf 92919001391241) (lf 97318524477583) (lf 132505178546321) (lf 85772107743256)) (node (lf 3422740499) (lf 9002857885867424759956) (lf 128108608643271) (lf 126455514972206)) (node (lf 102265051635850) (lf 12550758555) (lf 132506990739632) (lf 13825441870)) (node (lf 96218610196615) (lf 12027736542807803314182) (lf 1056831) (lf 96218610196615))) (node (node (lf 13624270987) (lf 62126769446929) (lf 1098999269653364884) (lf 136349643374616)) (node (lf 99516339626131) (lf 828762948696850582) (lf 132506789404841) (lf 133053121708086)) (node (lf 423355958903881742) (lf 103916399599773) (lf 134706483585203) (lf 133056342933606)) (node (lf 11879653543) (lf 1044949476249747592) (lf 3293443) (lf 11879653543))) (node (node (lf 3154255887) (lf 7084346957107568115856) (lf 1810525) (lf 11677319203)) (node (lf 10268893319) (lf 66524279021593) (lf 15906726091) (lf 13087801408)) (node (lf 88521223381137) (lf 2398355985748246003744) (lf 136355885498580) (lf 88521223381137)) (node (lf 96218878664843) (lf 14027432077) (lf 3195205) (lf 96218878664843))))) (node (node (node (node (lf 1138823) (lf 129204361715851) (lf 4058707078566841499662) (lf 3342667)) (node (lf 5301985295) (lf 92484965266054652776169490) (lf 14832738461) (lf 12885426211)) (node (lf 1253401) (lf 106115288719513) (lf 1062978719843958954) (lf 131954281152576)) (node (lf 12953329821) (lf 106115557171377) (lf 7986896999) (lf 12953329821))) (node (node (lf 10134610055) (lf 15906349229) (lf 14027448521) (lf 105562780467216)) (node (lf 88520417992841) (lf 4094107701) (lf 1053968771877191842) (lf 16644333688)) (node (lf 6107144219) (lf 9150449853405299277976) (lf 7449960527) (lf 16643981379)) (node (lf 1417379) (lf 1859779) (lf 16242262202) (lf 1417379))) (node (node (lf 1138699) (lf 96768768655502) (lf 16309199059) (lf 102264782405656)) (node (lf 12013707411) (lf 65424633258023) (lf 127558852821158) (lf 11677958190)) (node (lf 3394471143134332141588) (lf 68723839311931) (lf 65428794531891) (lf 16241279066)) (node (lf 127005875364007) (lf 15503843527) (lf 909375) (lf 127005875364007))) (node (node (lf 42333143965709) (lf 97318524493969) (lf 14094483606) (lf 102265050841116)) (node (lf 954862087519248530) (lf 100617260679318) (lf 136904835670185) (lf 13087752250)) (node (lf 1318945) (lf 4362592315) (lf 1099011914909499570) (lf 136355146301546)) (node (lf 15637815465) (lf 113813212455051) (lf 3227941) (lf 15637815465)))) (node (node (node (lf 1204363) (lf 8633913990596238000266) (lf 114912858300559) (lf 3285391)) (node (lf 113811198713999) (lf 133602945179827) (lf 778319) (lf 13825761358)) (node (lf 101715094462613) (lf 136901614297241) (lf 68727060930605) (lf 13825065027)) (node (lf 12953329809) (lf 869298094524989600) (lf 2039929) (lf 12953329809))) (node (node (lf 13355901063) (lf 26941189349391) (lf 14027448465) (lf 9664413712)) (node (lf 114910844559497) (lf 16443154611) (lf 893029) (lf 102266258800686)) (node (lf 6107389979) (lf 279256166205571098) (lf 7449731119) (lf 13825163342)) (node (lf 1482925) (lf 1745091) (lf 576529479565672508) (lf 1482925))) (node (node (lf 5033517067) (lf 35737416622097) (lf 1089987672217763986) (lf 113259898847256)) (node (lf 14161207443) (lf 4353710855362368126998) (lf 1908841) (lf 13087719478)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 531488535422451762) (lf 15704342629)) (node (lf 8486285992611741450374) (lf 5436416071) (lf 8658067569) (lf 8486285992611741450374))) (node (node (lf 95118293049483) (lf 132503030849681) (lf 66526426767385) (lf 10469720092)) (node (lf 3691192343) (lf 66524279136281) (lf 1925227) (lf 126456320278586)) (node (lf 2214797329) (lf 4228341815) (lf 68727329415221) (lf 16107143280)) (node (lf 1400875) (lf 1679437) (lf 3326247) (lf 1400875)))) (node (node (node (lf 1597587) (lf 4094009387) (lf 114363102445710) (lf 3187075)) (node (lf 927820697673220230) (lf 133602945163411) (lf 1802400) (lf 15436374118)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 131957302051020) (lf 15435874371)) (node (lf 417827) (lf 106115221553312) (lf 4722911483302723125304) (lf 417827))) (node (node (lf 22541666230281) (lf 4058562945234340462606) (lf 132505178579089) (lf 133050571571216)) (node (lf 7674638256168252850316) (lf 12685058197) (lf 4353927054535982596134) (lf 113261375242286)) (node (lf 102814874558603) (lf 12685107371) (lf 132507057660081) (lf 131955220676686)) (node (lf 88858040197222780681601030) (lf 116561924391106) (lf 1056887) (lf 88858040197222780681601030))) (node (node (lf 13624254603) (lf 62125695672337) (lf 16443482325) (lf 128653061865496)) (node (lf 1220629) (lf 101717107957911) (lf 66528037642281) (lf 126456051843126)) (node (lf 8117414155484147122316) (lf 106115557187757) (lf 16443662547) (lf 1015909)) (node (lf 7046766631) (lf 15638077641) (lf 8657969217) (lf 7046766631))) (node (node (lf 918828892453707914) (lf 106114751733905) (lf 423388948615282714) (lf 133051376877596)) (node (lf 100615582834835) (lf 35737953443865) (lf 495455339819909162) (lf 136351925076026)) (node (lf 35736342732825) (lf 516151) (lf 136905641320629) (lf 35736342732825)) (node (lf 90068884478223274941366282) (lf 15906480331) (lf 3162419) (lf 90068884478223274941366282)))) (node (node (node (lf 2617434119) (lf 12685025453) (lf 62127843434513) (lf 10939924496)) (node (lf 1187857) (lf 8929061900174174208146) (lf 1859683) (lf 16107462768)) (node (lf 828750302635278472) (lf 7084382990303170461848) (lf 7584211047) (lf 16107044931)) (node (lf 1466531) (lf 811075) (lf 16712007864) (lf 1466531))) (node (node (lf 110511187435657) (lf 96218744414351) (lf 16174948497) (lf 10200834072)) (node (lf 5570224147) (lf 1499191) (lf 128108608643239) (lf 128654538260526)) (node (lf 102264984453258) (lf 846779546229620890) (lf 132506990543024) (lf 827482)) (node (lf 127005338443943) (lf 13893181639) (lf 974959) (lf 127005338443943))) (node (node (lf 11476885643) (lf 106114751783085) (lf 14161600663) (lf 10201563160)) (node (lf 99516339658901) (lf 101167352135846) (lf 136904835915977) (lf 136351656640566)) (node (lf 423372451980984342) (lf 106115557138589) (lf 16309313747) (lf 136354877866086)) (node (lf 12416524455) (lf 1663051) (lf 3326211) (lf 12416524455))) (node (node (lf 5301739535) (lf 8855234388183685070992) (lf 68725718605853) (lf 11678277678)) (node (lf 12282175639) (lf 106115288719541) (lf 15906726059) (lf 113262583201856)) (node (lf 106113677893785) (lf 4722659250934311747632) (lf 134706416484532) (lf 106113677893785)) (node (lf 129204361732267) (lf 15906611405) (lf 3293509) (lf 129204361732267))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dde129825d0d61 0x1ddc31082510c4d 0x1de629084048eef 0x1dee28f85210e65) (w 0x1df61cc839f0969 0x1dfe20c83d10829 0x1af23c0c5830969 0x1b023c1c75b0a46)) (q (w 0x1e0e3c1851f0a5a 0xe123c2c07d0465 0x4bc0af4787849e 0x1e2e02d80948f13) (w 0xe123c6c4250829 0x1294262478f84ba 0xdac1b486ac8f23 0x1e5617d83848f27))) (q (q (w 0x1e5e3a0812f0ddd 0xb823ccc36d02c5 0x147c2e5479b83be 0x12da3cfc5830f3b) (w 0x13b23d0c2df0366 0x9c20b47a383c2 0x109421583b68f4b 0x10ae1028248884b)) (q (w 0xb823d3c2510709 0xddc36547a981d2 0xd9c1b486c88f57 0x1474292875a8f5b) (w 0x1ec609781608f5f 0x1ece2c185850dad 0x1ecc36f858b0ebd 0x1ed60f982328f67)))) (q (q (q (w 0x1ede1b583670d5d 0x105a3dcc3c70e81 0x185c2fb47bb885e 0x17de0d182890bca) (w 0x1ef61e984c109d5 0x8c21bfc34706fd 0xf4423447bf84a2 0x1f0e26884b88f83)) (q (w 0x58a3e2c5830a4a 0xaa414c47c781de 0x1f2e1a383808f93 0x13643e6c1c7098d) (w 0x1ac436587030f9f 0xe0a3e8c70b0e0e 0x10b424d47d386da 0x1f5e1b383828fab))) (q (q (w 0x126a3ecc279072d 0x1a4c00c47db8872 0x4d409b86938e2a 0x1cb400c47dd8dd6) (w 0x1a2400c47df8d56 0x1a1400c46898dfa 0x87c1b246858dce 0x18023f0c393072e)) (q (w 0x18062f583a90bc2 0xe523f1c3c70825 0x71c12147e58446 0x4f4007813a8fcf) (w 0x4f621083b68277 0x1fa636786810031 0xe523f5c1fd0489 0x71c17347ed84be))))) (q (q (q (q (w 0x1fc60f081b08fdf 0x1ab41aa82650361 0x1a0610f86c90d02 0x1b1c3f9c25f0361) (w 0x99436347f58d56 0x1aac0d847f58fea 0x1c1c29086fe8d57 0x68c2f085ea8fef)) (q (w 0x17ae13287f28bc3 0x16742cf85770fe1 0x67c17347f18336 0x81412147f38336) (w 0xe841d2846a8ff3 0x1ff61ba86b08ff7 0x1ffe38585810e11 0x200636585850e15))) (q (q (w 0x1c2a401c26d0721 0x105a402c5d10b9a 0xc6c0904807878e 0x1db413686c49013) (w 0x1b02405c5cf0b9a 0x472406c6bd09b2 0x79c0d8480f81f2 0x87c2ce859f0572)) (q (w 0x204e13983949023 0x205632f85cf0cb1 0x205e0cd819f05bd 0x6341c983971022) (w 0x5340734811860e 0x25240cc2b708b2 0x206e20b841300ba 0x104c1d183f5076d)))) (q (q (q (w 0xaac16f481d8932 0x1c6428f8720903f 0x2076210881c9043 0x192411c0c51031) (w 0x1aba412c3f50276 0x20a61bc882786e6 0x205c0e3881f0bd5 0x205e24786b68bd7)) (q (w 0x92240fc1c70995 0xd1433d482b838e 0xd14338482d868e 0xd1437a482f8dde) (w 0xd3c36348318cee 0xd3c3b448338cc6 0x14bc37f48358ce6 0xde435848378d62))) (q (q (w 0xe9c266483986da 0x874121483b8742 0x20f621682630a7e 0x6241fc48d0e91) (w 0x6233fc67f0d6a 0x623f9c7fb0fe6 0x39a347c7110d1e 0x80c12242ad855a)) (q (w 0x8d2421c0911083 0x1124232484586f2 0x73e0cd81ce908f 0x14fc29e83d709d5) (w 0x149428f87629093 0xabc2ac829e9097 0x6ec1328246909b 0x1bbc0928670909f)))))) (q (q (q (q (q (w 0x1d8c29486c090a3 0x148c28e86be90a7 0xfec28d485390a6 0x215e1a7838090ab) (w 0x21661a481f3065d 0xc8619281ad0641 0xc960d581af0645 0x146242dc2850659)) (q (w 0x21762a0853d07f6 0x142c2d6485f83d6 0x218e142854e90c3 0x16ca432c2b106c9) (w 0x185c2ec48678692 0x17660d180050bca 0x21a61c8824b0469 0x16ca435c3490b61))) (q (q (w 0x15a42d7486d8a16 0x9140f7832e90df 0x21ce10c820e90e3 0xe1243ac24b0705) (w 0xbb432e48778496 0xd941c8487985d6 0x6ac0d6887b84f2 0x1bdc0f986c490fb)) (q (w 0x1ab417686b090ff 0x220e21483b69103 0x19ba442c1b5046d 0x68425448878692) (w 0x22260da82348953 0x912445c2ed0709 0xa142a9488d840a 0x224607782ce911f)))) (q (q (q (w 0x87c122489385de 0x77412248958436 0x22661828390912f 0x18d244dc42d0925) (w 0x8b412886c1049e 0x227e14182e0913b 0x1c02450c2ef0e15 0xefc23448a3891a)) (q (w 0x124c2068468914b 0x229423283b708a2 0x1e6e3cd81ce914f 0x19a2454c3c70831) (w 0x13442c948ab8692 0x22be1df8412915b 0x22c6016803108d1 0x14ec29f81e709d5))) (q (q (w 0x22d6216853e9167 0xc9a45bc56b0a99 0x14242d648b98356 0x22f60f986e29177) (w 0x15fa45fc451076d 0x23062cc859f056a 0x8ca461c56b0b25 0x6d425b48c58102)) (q (w 0x232617482ce918f 0x16642ce81eb09d1 0x17142e084b89197 0x233e0f3859e919b) (w 0x1f9209ec4270279 0x104a3f2c855044e 0x1e6c17348d1885a 0x193432080188f37))))) (q (q (q (q (w 0xe5c15883948c83 0xa64155839291a7 0x114424b48d58f92 0x69400c48d788ca) (w 0x236621c83b6834b 0x125a46dc29505cd 0x68a46ec49b07f2 0x87c1c946018c02)) (q (w 0x11fc2d948df872e 0x238e1a287d691c3 0x23962cc81eb0b39 0x239e1fc84010169) (w 0xcb2474c4c30951 0x172a475c373068e 0xf4426548ed8b02 0x174442b48ef87ae))) (q (q (w 0x23c62ea838090af 0x124c24b81850881 0x1462479c3b50766 0x9e429e48f587fe) (w 0x147428584f291ef 0x941ea804491f3 0x150247dc1e907ab 0xdcc0af48fd89b2)) (q (w 0xe4a480c12f11ff 0x4bc23c490382fe 0x236621988d8920b 0xf84483c12708f1) (w 0x14ec11188f49213 0xf8427c490b8a82 0x243e2d0844e921b 0x57a488c07f02c1)))) (q (q (q (w 0x18f2489c373024a 0x11248ac61b02d6 0x245e05c80b70042 0x92248cc3c708d5) (w 0xa440d4897912e 0x16420a491b882e 0x7a4021491d80c2 0x24863bb8384923f)) (q (w 0xf8c2ef85fb0c0d 0x160c2e543e3800a 0x248e03f81628c0f 0x1b1a492c07f0f31) (w 0x137426349278b9a 0x9dc1cb49298386 0x24b641485ca9257 0x240a497c3410b5d))) (q (q (w 0xddc356493186b2 0x1e0626887809267 0x190a49ac6c10f06 0x24d435e493781fe) (w 0x22461bb8890926b 0xcb249cc5330b31 0x198c49dc3490252 0xbc232493d890a)) (q (w 0x4bc475493f88c2 0x105401584129283 0x251617485929287 0xe4a4a3c02f0831) (w 0xf342304949831a 0x15a42d6494b927e 0xb8401681ce929b 0xa54356494f85be))))))) (q (q (q (q (q (q (w 0x11da4a8c82906ee 0xfec2494953825e 0x12342e5495587fe 0x25660c5864292af) (w 0x1b1a4adc1e305c9 0xc1416f495d8b9e 0x258606782e092bf 0x138426381df0b3d)) (q (w 0x25960e184c692c7 0x1e8e26287a30999 0xb924b3c4d90b31 0x30c23b49698612) (w 0x25ae077815e8187 0x13a24b6c7830b95 0x25c62cf896f83c2 0xe022ffc5ff0751))) (q (q (w 0x16424b9c2fb02ee 0x25d626885830ba6 0x1ac24bbc07f080d 0x4a423c49798706) (w 0x25f60c6883892f7 0x1ac444082fb126d 0x25fe1a083909103 0x14ea4c0c3c708c1)) (q (w 0x63c41c498389b2 0x261e2e785ca930b 0x11da4c4c2fb11e1 0x262e331848b024e) (w 0x18824c6c1271221 0xc242ce498f80fe 0x12a61d384a89323 0x23a2156c0c70559)))) (q (q (q (w 0x68425348e98742 0xa7e0cf829e894f 0x12aa0e6c19b0399 0x67c14e44ab8342) (w 0x113e1d2844e853b 0x82a104c19d0411 0x674107420b833a 0x8360ce820c841f)) (q (w 0x7421f5c3a307d5 0xe841e641d18336 0xa6e0cf829a879b 0x84214cc19f0531) (w 0xe8c1f64211833a 0x1f260cf87c887db 0x2012426c19f1099 0x674439480b9016))) (q (q (w 0x243e1d2890e90e7 0x7da4c9c37b1071 0xe641de41f7832a 0x7e60ca81f8877b) (w 0xa1a144c1970511 0x64c0db4287832e 0x7d60ca81f4836f 0x128a0dcc1930371)) (q (w 0x3e442341998332 0x20260c688088947 0xdfa480c48d1201 0x67c46a437f86ce) (w 0x65e0cb85f691ab 0x23ca2f5c3870bd5 0xe6c1f145f7890a 0x2096243882487c7))))) (q (q (q (q (w 0xb3a449c3771125 0x123c48848f386ee 0x265e28f84b4932b 0x172a40ec3b11039) (w 0x1fec45349998ba2 0x266e40b8162914f 0x124cec16f1201 0x177c00245dd8bba)) (q (w 0x162ed80048bbf 0x68a2edc5e50345 0x17a40d145e58bce 0xea62fe83a88347) (w 0x16322f3c6110b19 0x185c2f8458d8c2a 0x17c630c860a8bd3 0x17921d4c6190751))) (q (q (w 0x183c2f645e58c26 0x1630780048bdb 0x17fa2eec6090bb9 0x17ec2f745fd8c12) (w 0x177e2fd85de8bdf 0x620cdc19b0031 0x68400c41a98352 0x6760ce80188343)) (q (w 0x620cfc19f0031 0x1a5c00c41a7834e 0x17fe35180188bf7 0x62304c69f0031) (w 0x1a9c00c460b8cc2 0x184634d80188c1f 0x6c200cc61f0031 0x440d8400b8016)))) (q (q (q (w 0x5600a81b08023 0x6620d8c68b0361 0x129a0ccc4ad073e 0x7843de44ad874e) (w 0x6861d381a08c27 0x17fa2fdc7190bf5 0x1c8430445ff8e4a 0x182e335860a8c13)) (q (w 0x1842307c7290c1d 0x18ac00c46118e3a 0xdfe2e8837e8033 0x241230ac37110b1) (w 0x10044124617891a 0x18661fa84928803 0x1afc30fc5250b95 0x13ac2a046618b42))) (q (q (w 0x1a2e28c82230356 0xc2435646979166 0x190a1b7c36f0d62 0x10bc0868621133a) (w 0x24f4249849708ba 0x1f22086c0e90506 0x2544086469b85ae 0x1ae41db84651296)) (q (w 0x168c35786c70ace 0x4362d086b5094e 0x20a2253c0cd08c9 0x17344ab869f8b46) (w 0x15d436386c50b06 0xedc35e8525021a 0x168435f86b90d6a 0x43635a83b7088e)))))) (q (q (q (q (q (w 0x1a8e008800b033d 0x1ae424685830cc1 0x1ae2330c6bd0d3e 0x198436246a7891a) (w 0x1ef61f084748cc3 0x92c1c6834912f1 0x1b1c2d1853f0d5e 0x124c1ff84870cc6)) (q (w 0x232c2ce81670866 0x1a7c330810d11ba 0x1a7e1ff853e8cc3 0x23742ce8493071a) (w 0x1b1c2e886b10866 0x198449386c51196 0x21ac3314661821a 0x252a412c47d090e))) (q (q (w 0x1ad441284930842 0x19843638569021a 0x1e6a412c5a30d5e 0x209242cc009019e) (w 0x1f5a412c6610aae 0x11f44844927868e 0x16d249ec4870cc6 0xd24197847909e2)) (q (w 0x11f424386630252 0x16f42dd85690d7e 0x168c24986af0d8e 0x1b1c2e786c10866) (w 0x11ea086c10d0b42 0x43441244f187c2 0x1b02086c6b90cc2 0x1ac22dac43312ba)))) (q (q (q (w 0xf8447c46619242 0x248629385ca904b 0xfb24abc8530b95 0x105c209897980ba) (w 0x26864c086b6933f 0x11844d1c3b90809 0x15041118518934b 0x20cc1c149a78a76)) (q (w 0x25ec33149a98eee 0xf84357847d090a 0x23861a488e092f7 0x259a4d5c47f0c2d) (w 0x111c4d249ad8aea 0xe524d2c4930836 0x25ec4d249af86c2 0x1afc35b852707c2))) (q (q (w 0x168c35a83b70b42 0x21b4360497b8d72 0x111c4c049a58692 0xedc086897b1363) (w 0x122c4d0497b8d6a 0x43435c897b088e 0x24224bdc6b5076e 0x26ce33189a188fe)) (q (w 0x106c21f898f080d 0xee424f87a2936b 0x26de20d840509e6 0x26e632187770f29) (w 0x26ee21083f50fc5 0x18844dec41f12ed 0x27063e586ae937f 0xe0a4e1c8770a7d))))) (q (q (q (q (w 0x271e35789c5868e 0x19fa4e0c5a31381 0x272600880150016 0x214c35b83e112ed) (w 0x10d421984210c42 0x25ec2d086bf0836 0xf844dd86b692ef 0x198c094847d08f2)) (q (w 0x1afc4bd810d090e 0x26ee2d186af0b42 0x1adc28583e1136d 0x10cc21086c110a6) (w 0x168435f897b021a 0x26de4dd84930d8e 0x198a4ddc4d91215 0x11f424389bb134a))) (q (q (w 0x25dc24986bf0d8e 0x16842d186af136e 0xb7a4bbc97b021a 0x25dc35c49a583ba) (w 0x26de1e5846a92ef 0x1b124bbc6a712ed 0x1b1c36085cd1376 0x16d408685a112ba)) (q (w 0x16d4249897712f6 0x15322dac97712f6 0xd041ca495d8942 0x5ac4ca49778496) (w 0x24d6250893492f7 0x1afa45dc8bb1165 0x127c2a649cb90c2 0xc4c18c89c8939b)))) (q (q (q (w 0x274643586ae939f 0x16b428586bf0b4a 0x24d649a86bc93a7 0x198c23e89d30d81) (w 0x1b0c362856b090a 0x1ad41db86c70b6a 0x252c21688ba93ab 0x1b142b5845108fa)) (q (w 0xedc36385b50d86 0x27424eac9d50d6a 0x268435f49d18ad6 0x260435b89d10b4a) (w 0x198c228847d13aa 0x1b0c36286b9090a 0x1ad41db86c70b6a 0xdba4eac6b9091a))) (q (q (w 0x11da1b7c6af0f6e 0x5dc0af47b78252 0xc3c18486430d62 0x4a42e585890d5a) (w 0x5de07486af06de 0x5dc2d289b30d7d 0x232c4c086b70a42 0x198c2da86c30d82)) (q (w 0x14fa0bbc4650b3a 0x275e4e7838d0a26 0xd244eb83810d61 0xba42d286af06de) (w 0x12d21b7c49b02ce 0xdbc35f84a10a4a 0x1af44a58587085a 0x11841dc817712ce)))))))) (q (q (q (q (q (q (q (w 0x121433186c708a2 0x16742da86c30d72 0x115c4ea8599099e 0x169a0bbc6b5076e) (w 0x12340bb436f867e 0xd3c2d841778d72 0x27662b589d588fe 0x27562b589d50d61)) (q (w 0x276e23280e902bd 0x61c0c089b90d61 0x277629085ca9373 0x198a4efc0e908d1) (w 0xa40cd49e1824e 0x1ea614187a893c7 0x198a4f2c17b0709 0x279e0b38187131a))) (q (q (w 0xe124f4c05d0cfd 0x16044ee49eb85d2 0x27be4ea866293db 0x27424f8c50b0b5d) (w 0x27462d286c708fe 0x1fc4f9c12702b9 0x63c0c386210cc6 0x266a4fac0e902ce)) (q (w 0x49c3318185131e 0x263e35b816702be 0x149c4cdc3e10809 0x1ac44c9898e93ef) (w 0x1adc23280e913ea 0x169449a86be931f 0x198c09389db1052 0xee44c08167030e)))) (q (q (q (w 0x264c2e5493588c2 0x26043c189350d62 0x125c2c0898f1136 0x1afc4d086c6926b) (w 0x5844c7c8290b4a 0x1884331807f024e 0x125c0b3818f030e 0x27ba4edc6b702ee)) (q (w 0x244431049ef8bee 0x1abc09789ef087e 0x1adc0b385a50d8e 0x278423d49119072) (w 0x149c1f089b50bee 0x276c35b89110d7e 0x24d42218493092e 0x1ad41db81770d8a))) (q (q (w 0x274a488c5b50d86 0x198c363856b08fe 0xf8a49ac6c1030e 0x271c36343e387e2) (w 0x20e435881670b4a 0x125c2c0883912ae 0x1b04249842f0eee 0x244444d89351136)) (q (w 0x125c2da86c30d8a 0x21aa1f8c6b902ee 0x1434300486b88fe 0x87c13f450d8a1e) (w 0xfc2287c3970726 0x12844cb43f18d4e 0x9cc1ab83949223 0x255e4ee86c0926b))))) (q (q (q (q (w 0x152e4c5854b1275 0xedc35b85f71365 0x27ac2ce498b8d6a 0x198a4dac4531367) (w 0x1ac24c7c187131e 0x263e35b898f1326 0x1694357854b0b95 0x148433186bf08fe)) (q (w 0x1b0c36085f71316 0x125c4c786b70b6a 0x152e0bb86b5076e 0x5dc24b898f0b95) (w 0xe34289853c9317 0x1f2c3584993939e 0x13642cf82e91326 0x14ac4c547cb82ce))) (q (q (w 0x1abc3e586bd0b0e 0x1adc2da86c30b4a 0x5dc2a58497131e 0x15a42ce47cb87e2) (w 0x131c16c84649317 0x1364229859f1327 0x161c35686bd12ce 0x12ac29385cb0b12)) (q (w 0x1b0c2a587cb0d7e 0x125c4c786b70b6a 0xfc40bb86b5076e 0x11fc4a6454b8d8e) (w 0x61c18486630b3a 0x1b1c28588390f97 0x20a449985a50d7e 0x21ac184898a931f)))) (q (q (q (w 0x172c2c4898b8d5a 0x27124e3c1870cc6 0x25aa4e2c6b10eee 0x198c4c589d3824e) (w 0x59c0c681870c86 0x262e3608167138a 0x190c33189d30d59 0x59c0c681870f96)) (q (w 0x167422989808f97 0xe142c382e90d7a 0x1f2c35887770b96 0x169435f88530a16) (w 0x10bc0b3898b0d5e 0x226c36386c1131e 0x125c2da86c30a96 0x1ad41db81770926))) (q (q (w 0x5de35386b907e2 0xfc6093847f08ed 0x21622a5c8dd02ed 0x252c22787cb81a6) (w 0x63c4c6862090b3 0x26e24c5c16713aa 0x107c4d1498f82ce 0x268e1f086c10f46)) (q (w 0x268c219893d0925 0x188435f84ab10b2 0x20a449989850b4a 0x5dc1da86b50b8e) (w 0x1ae42a585b50d6e 0x263e0c2898e90b3 0x1afa4c5c98b0cc6 0x121c33189a113a2)))))) (q (q (q (q (q (w 0x262c36084330926 0x5dc2a588590d8e 0x1b0c36286b90d6e 0xc1c481454b8b6a) (w 0x240e1dc846a90b3 0x1b023dec7bd0d7d 0x61c41c498b93da 0x26e62b585ac9347)) (q (w 0x11a423080cf089d 0x274626d84c4938b 0x9ec1ca49d38786 0x276e1e989c493ab) (w 0x14ea4eec3c30989 0x14f24f0c3d307a2 0x15024f5c53f07ae 0x40c4db49ed84f6))) (q (q (w 0x27be1e18460936f 0x4724fac56b10c1 0xf4c26349f9855a 0xf2c23449fb899a) (w 0x27fe155829c93fb 0x1ac22a1c5090a85 0x20cc4b949a99352 0x5e44d448338cc6)) (q (w 0x25ce31086630d62 0x1ac44b9883312b1 0x208c0904833931e 0x5da411c393023e) (w 0x256624984390866 0x25ce1d983d11389 0x1b0c2c0895912ad 0x1f6c2a5498f8d8a)))) (q (q (q (w 0xecc1e189c49353 0x92c26785429403 0xbec1c285930b5a 0xecc24481810c86) (w 0x59c248854b0762 0x15ac2c084031352 0x11f436286c70d86 0x1b14361898f1316)) (q (w 0x24dc35645438d62 0x172c1c2858502f6 0x1f0431087771102 0x22062da86b10876) (w 0x148444088330929 0x150c36289590d82 0x1484440849a9067 0x16d436287db0d82))) (q (q (w 0xbec4e048818a86 0xec426d89a6926f 0x60449b86429317 0x1ac436386c50912) (w 0x150c2da83b30762 0x150e419888102ce 0x152a2a8c4430aa1 0xa0c2a8454b8806)) (q (w 0x20ce0c384888aa3 0xec41d989590fb6 0x16044ab85430a96 0x181a2a5c6c50d86) (w 0x1e443de48818a42 0x110c35c88810d7a 0x1b041eb83d108c2 0x125c3ed849b08fa))))) (q (q (q (q (w 0x152e2a585b50d8a 0x58a3dec98d0d71 0x1ef4310488181d2 0x59c0c3818f0cc6) (w 0xb7a2a1c5430a96 0xf84203454b852a 0x24de1d988c08f7b 0xe5a4abc2e90701)) (q (w 0x17cc0fb495984f6 0xc241c841f78bca 0x131401881cc8bcb 0xaa414f45f3898e) (w 0xeda4c6c2e705ca 0x137c4ee498f89c6 0x270608189fc9353 0xe5a4eec2af0afd))) (q (q (w 0x115c4604a038636 0x281e26c8967140b 0x28261d984e31181 0x2302505c5110a75) (w 0x4941974a0d89be 0x28462bf859c941f 0x167a509c1e31391 0x13041724a158636)) (q (w 0xc3c07f859f08d2 0x286603b80b4942f 0x286e1d983d71181 0x7d62ed85e903e9) (w 0x16722edc29305cd 0xae42bf45e98606 0x287e186859e943b 0xed40bb4a2189c2)))) (q (q (q (w 0x14844064a238766 0x24487480d8a56 0x1ad426c894b079a 0x2652512c3d31446) (w 0xfcc30c4a27825e 0x239c02d809c8c33 0x10d40c5849307aa 0x1ac4493824b0eee)) (q (w 0x169428386af138e 0x1b0c27083cb097a 0x203446e81670d8e 0x18642018a250d82) (w 0x27141e9817712aa 0x150c51188c10d72 0x13a40d6857e813b 0x289404e83d59196))) (q (q (w 0x100c46089c507a6 0x1de204eca230a86 0x271424983b90836 0x5dc26c86c1127a) (w 0x1afc1f08a0d1182 0x288c2a186b9013a 0x1de61dc89c48d5f 0x1de425a84cf1181)) (q (w 0x1abc35e85870942 0x27435f85270d86 0x282a04eca230a86 0x15dc2f446af91b2) (w 0x1de6285894c8bd3 0x14ec2a085131425 0xf840c289be901b 0x126c24986bf0912))))))) (q (q (q (q (q (q (w 0x14842da83b10b42 0x27451185b507ae 0xd5c1c848e78d72 0x1b1c2d089ca927b) (w 0x27447385990ad2 0x12944d448e78a86 0x59c0c386609353 0x15dc40689a68cc3)) (q (w 0x236427185990b3e 0x1ad447386c1101b 0x2742da83b11446 0xf5c24948e78a86) (w 0x19824dfc09d0b6a 0xba424984970876 0x11f42a189bf0b3e 0x2742da847f0cc6))) (q (q (w 0x198647386c70d72 0xec451186b51019 0x1984360480d8b6a 0x2762a1809d101a) (w 0x141c10c805b0411 0x1e0c288853f0b4a 0xf943f184150952 0x214c26c86bc8a87)) (q (w 0x1312330c6bf0a4a 0x28741c9480d878e 0x26fe25084b491cf 0x104c3f183b90d7a) (w 0x26fe1dc89be938f 0x27244e5c57b0b39 0x11a2505c273139e 0xeda3d2c3c90f4a)))) (q (q (q (w 0x13640e74a0d88a6 0x27a420b4a1389ca 0x27a61e387e30f4a 0xf1c4f480cf08d1) (w 0xefc4e249e99302 0x16c20a4a258766 0x28ae08089189453 0x180a516c56b0b61)) (q (w 0xa8c0cb43a98752 0x180e1848392832f 0x1052517c3d30825 0x4042324a3187d2) (w 0xf943c64a33889a 0x28d61fb853a8f1b 0x159a441c4231105 0x138c4d34a3785ae))) (q (q (w 0x22ba51cc3b70852 0x113423248af8852 0x168c06687c89477 0x28f6232859d0ace) (w 0x105a51fc1e30a81 0x25e61e387e312f2 0x1a2a520c3bf133d 0xaac14c468b87ee)) (q (w 0x290e11383948533 0x269a522c2730a7e 0x1a2c4594a35946a 0x291e1ef84188d17) (w 0x22fa47bc4dd11ed 0x33c4c04a4987ea 0x2462525c3c708d2 0x167a526c0d10196))))) (q (q (q (q (w 0x732527c4e1063a 0xc342cd4a5183ba 0x4f424d4a5389c2 0x27435b8a2314ab) (w 0x118252bc1850d6a 0x124a52cc3bf089a 0x1adc5118a5b827a 0x206a52ec6b5013a)) (q (w 0x121c0bb83bf0f4a 0x1adc511813d14ba 0x295e52b86b5013a 0x1f8c35e858712d9) (w 0x124c52b848907ea 0x1adc35a8a23027a 0x150c2e54a5d813a 0x1f8c35e85870a8a))) (q (q (w 0x1adc35a8a23027a 0x19844e34543813a 0x22cc26785430d7e 0x1af42c38a5d0a76) (w 0xfd44aa83b10fc6 0x4f42498a570912 0x27435b86b51446 0x1ae423f85b08a87)) (q (w 0x271e24484928cc3 0x27435b8a23027a 0x16d41d88a570d6a 0xb7a04ec5430d86) (w 0x115c1db45438506 0x18844f3849a8b6b 0x1adc35c853f04f6 0x173c36085d10d62)))) (q (q (q (w 0x11444a54a57813a 0x124c4aa83b714bb 0x1ad426c84e314ae 0x173436285cf0d82) (w 0x273c2cf4a57813a 0x1b0452b854104e6 0x1ac42e686c50b9e 0x273e363809d0ba2)) (q (w 0x2742e889e70d61 0x114435a894a93cf 0x1ae426c89e7092e 0x1b1435a88d90d6e) (w 0x10e421f86210b9a 0x1b1c2e786c1139e 0x279c24b4a57813a 0x1734362859908ae))) (q (q (w 0x10fc3108a57013a 0x173c36089cf11b2 0x1adc35c86b50d8e 0x49c4ca49cf813a) (w 0x141c48e836e93cf 0x250c20a878b012a 0x27242ce83f5055e 0x282c139838d0912)) (q (w 0x267a1b7c53f0716 0x16744eb86bf137e 0xdbc4aa848908ae 0x1af408684a90d86) (w 0x133c26c84e309ca 0x173436285b90b6e 0x126c0c3818f1136 0x273c2e786c1085a)))))) (q (q (q (q (q (w 0x27436385d10d62 0x15041c6859e821b 0x1ac42e686c5021a 0x1b04216849b0ba2) (w 0x2744e786c70b9e 0x43618c859e813b 0xe4c1b7c4571439 0xd6441449438b3a)) (q (w 0x273e2de85ae937f 0x46a4ebc5bd1459 0xc1c49942b7856e 0xb4067819a9417) (w 0x297e1e4846894af 0x298636c85270da1 0x91a531c2fb0dbd 0x24420a4a6584d6))) (q (q (w 0x21d643a824494cf 0x4ae095812d0bb9 0x29a62438485076d 0xbc41c04a6b8926) (w 0x161c2e543438686 0x29be0b6838294db 0x29c600a80110fd1 0x2946014823d14a1)) (q (w 0x1b42538c00b14e1 0x2341234a738a56 0x29de137824494eb 0x91253cc9010d91) (w 0x24420c4a7b84c6 0x225c0e8824894fb 0x91c439824894ff 0x2a06107824290e7)))) (q (q (q (w 0x14fa541c26f048d 0xfcc1f64a8589fe 0x2a262178498950f 0x9dc545c317072d) (w 0xd7c1888392951b 0x26be13889ae951f 0xe4a548c13502a5 0xd7c5384a9386be)) (q (w 0x3745484a9586c2 0x7b41ed89169523 0x7840e840b98172 0x2a660df8242952f) (w 0x2a6e1ab835514e1 0x29c254ec3e108f1 0x58254fc311062e 0x1052550c127091a))) (q (q (w 0x7cc27a4aa3812a 0x2a9e0d98234954b 0x2302502ca050b31 0x7bc27c43d587aa) (w 0x118452b84689553 0x334013819e9557 0x2abe0f984f8955b 0x2ac60d582631091)) (q (w 0x105a559c0cd033d 0x85c2ec4a87950e 0x2ade12e8926956b 0xb9255cc4d9152d) (w 0x21e41c04abb838e 0xb4e0d982d2957b 0x2afe0ce819b0491 0x228a50cc1af1431))))) (q (q (q (q (w 0x18c53f4ac1870a 0x2b0e20b8415078e 0x131426681e10399 0x5e60bc88e2958b) (w 0x238e2e085c905a1 0x1332563c49f111d 0xee425d4ac9878e 0x2b360da88e29597)) (q (w 0x2b12567c3c3076d 0xa7c1704ad1878e 0x26340e781ad03be 0x2b56129862495a7) (w 0x105256bc3c708d1 0x9cc49e4ad987ce 0x2b7625084b695b7 0x249a56fc3d308d1))) (q (q (w 0xe2418f4ae18496 0x23962ce88e50562 0x2b8e56980291319 0x2b96014802b0999) (w 0x1192573c44d0955 0x2b9c2664ae981a6 0x2902573c3c71232 0x166a520c3b10f82)) (q (w 0x16ec3eb4aeb8afe 0xcac0d9854295db 0xf4c20b45438462 0x131a214c429134e) (w 0x121409e4aef89b2 0xfb2579c49b15e3 0x93c1c14af58a02 0x25762e0895c95ef)))) (q (q (q (w 0x167257cc22b0021 0x16ec3ca4afb88ae 0x12842a747958b92 0x21c03e862c95fb) (w 0x205e40b809c95ff 0x1e4e3c987fd0d95 0x1f4a3fec08702c5 0x4943364b0184a2)) (q (w 0x49433a4b038dd2 0x175c3b74b058de6 0x2c2604386fe960f 0x2c2e31b826b0e11) (w 0x2c36008800b0bfd 0x2c3e132825f0015 0x2c46132825f0d45 0x2c4e121821b041d))) (q (q (w 0x2c56008800b0d09 0x2c5e008800b0d25 0x21aa58cc5c908f1 0xf8458c4b1b8ad6) (w 0x6740cd82429633 0x2c760d880110016 0x278a58fc37714e1 0x278e122824300b2)) (q (w 0x2c861bb86cf03f6 0x2c84591c0d108c9 0x168c574829c9643 0x4445908b25867e) (w 0x2c7c1ab81fb072a 0x2c8618b8311060e 0x282e59083791415 0x2c861bb83730d91))))))))) (q (q (q (q (q (q (q (q (w 0x2c8258ac0151629 0x2c7a505c3071416 0xc5c188830704be 0xde44994a0b9416) (w 0xcfc2d1829c9267 0xc1c5058932964f 0x2c7600a8b1c9417 0x113a3d5c36d0f55)) (q (w 0x107c3de4b2988a2 0x2cb600a86889657 0x2cbe0fd82030016 0x2cc62e185bd1159) (w 0x2cb600580111659 0xb9a599c26313c5 0x16b259ac1c501f6 0x4dc3348b3788fe))) (q (q (w 0x16f419d8b350d12 0x168c384856b0e02 0x2cd62d287050a16 0x2ce62e485c71655) (w 0x1bfc04980910d11 0x98403d86271672 0xcfc16a82430492 0x2cbc187870b166a)) (q (w 0xc041858b2d1072 0x1694382870d0f56 0x282c1b986e30e02 0xb5419f4b3586da) (w 0x98c5998b3b8486 0x2cbc37e8b350e0e 0x2cb441c83730dc6 0x1eac180830b06da)))) (q (q (q (w 0x240c25d4b359416 0x1c0c25085c70b86 0x1c1438481b3038e 0x16942d180d105ce) (w 0x2cd407b8293067e 0x20e41b986e3165e 0x282c3d583010616 0x2cc43834b3586da)) (q (w 0x71c2b587031092 0x1c2c2d182430e12 0x1c3459a821f044e 0xdb43718b2f165a) (w 0x1eac180830f0616 0x282c17483731072 0x2cd619b82429417 0x180259ec3e10e01))) (q (q (w 0x11fc4eb435186a2 0x78c0ef82428c03 0x2cfe1dc84cc93af 0x2d0612481ff10e5) (w 0x9025a1c56b1661 0x21225a2c1e303be 0x2b7c2754b478a26 0x2d2e46c85409693)) (q (w 0x5625a6c1df03a1 0xff6243849907fa 0x2a5a7c1c505cd 0x2c9a5a8c3130632) (w 0xcfc154833f01a6 0x18ec2b5863696a7 0x2d5e2b5874696ab 0x16562e185bd0b29))))) (q (q (q (q (w 0x1b1c36286010d85 0x237424446018cc6 0x16941064b59892e 0xcfc0668b26841b) (w 0x171c20e840896b7 0xe4052441d8b92 0xd541c94039883e 0x2d7e19e824896bb)) (q (w 0x1a061c98681072d 0x1fa25b0c33713ad 0xecc2444b6386ee 0x2d9e24b8b658762) (w 0xe5a5b4c3770db5 0x11fc3694b6b8632 0x2dbe28589ce96db 0x1a0259bc50b166d))) (q (q (w 0x1eac499822d0652 0x11f424b4b7186ee 0x1b6436e89f516e7 0x1b7c2de85a50b46) (w 0x1eac1368b690626 0x2dc41bb86e11266 0x2dc63d58355072a 0x2dd6121820510b9)) (q (w 0x81436c8b6d10d9 0x19941a085bd13ae 0x7ac5ba8b6906b2 0xe541ab8a9b03be) (w 0x1a041bb89330f56 0x1eac499822d0652 0x1a061bb86e106ee 0x1a0412f8265163d)))) (q (q (q (w 0x1a063d5893316e2 0x2dc6232893f0209 0x2dde57281c9048d 0x131a5bcc1bd14e9) (w 0x2dee2d285a30956 0x2df621a843b076d 0x2dfe013802d048d 0xb9416f8b819566)) (q (w 0x141c2d084a89707 0x15fc1d98970970b 0x16c10749718b3a 0x77c0d589d7048e) (w 0x23644c54b8783c6 0x14f24c5c3b30756 0x12f42304b8989b2 0x2e3625f82429717))) (q (q (w 0x9123dec48b0f79 0x23642494b8f80f6 0xaa440189329723 0x10f41db4b938516) (w 0x2440498ab2972b 0x2e5e12382df05ca 0x2e6624b845716b1 0xf325cdc5870969)) (q (w 0x2e7622789c50012 0x172a5cfc4e1098d 0x23c20a4ba18a46 0xc2449e4ba3885e) (w 0x2e9e18482de974b 0x21225d4c3d709d9 0xc242cf4bab844e 0x2ebe1828396975b)))))) (q (q (q (q (q (w 0xabc2ae80d3053d 0xecc1da84408abb 0x1da25d9c4931763 0xabc16f4bb587c2) (w 0x15762ae82e0976f 0x2ee6184899108ca 0x252a5ddc47d10c1 0x90a5dec46107a6)) (q (w 0x33414f4bbf80b6 0x10a5e0c2e505be 0x2445614bc387b2 0x2efe5df82469587) (w 0x2f16216843f15fd 0x2f1e5e0833505bd 0x2f1c4998b351641 0x79c0f08246966b))) (q (q (w 0x10a61d884289793 0x22b25e5c4e510b9 0x5a44b54bcd8b9a 0x2f3e18d894892d7) (w 0x2d4400880150c21 0x167a5e8c3190626 0x2cea5e9c46107a6 0xc1417f8b1d03f6)) (q (w 0x17242784b3b8722 0xc6c1ac839297ab 0x2f66092816097af 0x2f6e1a481250659) (w 0xaf25eec0870da1 0x16c406b82830ad2 0x35e1a48147065a 0x12aa0a3c5290f69)))) (q (q (q (w 0xe9452b44ab874e 0x295e3408b208f6b 0x2a7a5efc0d11651 0x5fc5474a9f860e) (w 0x2a360c48a8c951f 0x2f5a524c3a51491 0x17444934bd782fe 0x2a461ad8a9097c3)) (q (w 0x28b2351c0150d45 0x173c4364a2d8b9a 0x2f8e0ff8a7a90db 0x24225a7c103169d) (w 0x12341f849098916 0x2f9624589a087e3 0xd0a3d8c48d0f61 0xed440e434386ce))) (q (q (w 0x20760038ac286cf 0x2d1a55bc5d7156d 0x6ac5e54ac38356 0x2f2e2e688ec968f) (w 0x27625f3c5cf0b59 0x123c4de49d98b9a 0x16c62e885b097d3 0x1432493c5cf124d)) (q (w 0xdac11944af895e 0x2b9e00b8ae68a1b 0x261a5f5c5270f79 0xeec20e4bed8a3a) (w 0x10761b587a68777 0x150a3d3c5d51385 0x1c04d437186e2 0x6c435140998132))))) (q (q (q (q (w 0x150e1b987b08137 0x27d2351c5291549 0xaac5c949c38ba6 0x2436293890c93eb) (w 0x2fa2490c48b1241 0x161c30f4aa58a42 0x10762eb841c8c3f 0x2e4e11183251279)) (q (w 0x2c845f4c1c51319 0x2fc61a785b097df 0x2a5a3c0c51f0f01 0x27225f9c0310982) (w 0x2fd629f8227163a 0x90c5df821d041d 0x2fe617f839097ef 0x2fee18282ff1639))) (q (q (w 0x14625fecb651721 0x5c3444bff8762 0xd245164c018026 0x301615582e09807) (w 0x301e5fd8b1d0722 0x87444a85e51091 0x91c0e3884f048a 0xc1417f89c89813)) (q (w 0xa7c00481ce9817 0x303e1558bc7181b 0x14fc25584110999 0xb9c0ff821d052e) (w 0x11a2608c1c70486 0x1f9c5584c13879a 0x21223f3c2270436 0xb9260ac1c70376)))) (q (q (q (w 0x2ffc2754c17804e 0x2cb40fe81a697ff 0x3006600828f052e 0x306600881b10335) (w 0x13b260dc5030955 0xb7a60ec4c713f6 0x13443ba4aad955a 0x8941ca4c1f8ec2)) (q (w 0x171c2e187c29843 0x114422084928f87 0xe4a611c3b3076a 0x13642cd4c259816) (w 0x30a614682de984f 0x30ae2cd82af05c1 0x30b63ae84d10ee1 0x44617c015157d))) (q (q (w 0x97c13281b1161e 0x4400a85fa9863 0x2c3e132825f161e 0x2c00880150c1d) (w 0x97c17f83091867 0x16842564c3583c6 0x159a61cc567186f 0x15a42b345798af2)) (q (w 0xc9455c82429877 0x2ccc5934ab983f6 0x3400481af03f6 0x30f606581389667) (w 0x91c5df8027012d 0x7842d2885c987f 0xccc16f4c418486 0xb7a621c1bb0486))))))) (q (q (q (q (q (q (w 0x7fc1214c458376 0x31261fb8518988f 0x24f454d83371881 0x1b7a620c26d1006) (w 0x1b7418986e11186 0x7ac55c85a3163e 0x15042678c4105d2 0xddc13685c30b7a)) (q (w 0x1b4a461c18d1642 0x10b4368807f13e6 0x17240c786231186 0x9b45bf80e906ee) (w 0xddc332810102ce 0x1f9a461c1870202 0xe5452b8bfb0612 0x1a1252bc26d072e))) (q (q (w 0xb641218bbf03f6 0x9b45bf837317f6 0x26442298bbc9573 0x4c04881c711b2) (w 0x2fd434282430a7a 0x30243f3821b044e 0xdcc0d781ab06ae 0x200c1368b7f045a)) (q (w 0x2c7e52b88c31572 0x118422183f10dd5 0xdcc21c842d079a 0x146448784609897) (w 0x184c27583b10766 0x312c2a0853f1322 0xd7c33382b9038e 0x2efc0dd8b150df2)))) (q (q (q (w 0x2c7c1368b7f0d0a 0x295c4618ab91006 0xf6c0224c4b86e6 0xd546218b1c989b) (w 0x2ae44018b1f1896 0x2ae652b88c304da 0x230c55c818d0209 0x230e52b826d16fe)) (q (w 0x2c6255cc18d14ad 0x1b4436c86d3024e 0x1b843328b6d06ee 0x90c1028359163f) (w 0x2db61bb826d1642 0x2db440181eb16e9 0x6ac0de82470126 0x11a20decb2104da))) (q (q (w 0x230c1238b6d8056 0x2ffc4244b7584da 0x9b442e8c4384da 0x7240148245040a) (w 0x9b45998b5116ea 0x2c840de8a9b1006 0x23c05a41bd86ee 0x91c30984169667)) (q (w 0x2dd411f8ae696eb 0x230c21685411886 0x2d8c13680150626 0x200c0fd81bd0406) (w 0x2b9e1bb8b211536 0x10b42a081eb1881 0x2c841bb826d15ce 0x1b845f286d295cf))))) (q (q (q (q (w 0x19941bb86d106ee 0x2b9c58f4b7586ee 0x2b9e52b818706ee 0x16459389f5067d) (w 0x246258fcb21001e 0x2d8c04b813516a6 0x200c4eb81d1163e 0x230c52b83590306)) (q (w 0x91412181bd1642 0x2e4c6244b1f84da 0x2fcc54b84d911a2 0x9b421685410a7e) (w 0x2e4e0f0885c96a7 0x90c58f8b5316e9 0xddc13686d915ce 0x16940de8ab91642))) (q (q (w 0xd545fa41bd9642 0x267a55cc26d045a 0x184c5fd83b10a26 0x2ae42f2880309d6) (w 0x71c0dd826d0a7e 0x2c7e5d28c0695cf 0x2b9c59d8059012d 0x6ec13685331572)) (q (w 0x10b404b4ab9838a 0x15040e28b3b00b2 0x6ec58f8c151572 0x6f412182451186) (w 0xd5458e4ab984da 0x2b7c34b4ae786ae 0x2b428985150a82 0x2b9c4018ab917f6)))) (q (q (q (w 0x6ec0e38b1f182a 0x295c1368243048a 0xb7255cc1bd1186 0x200c1998ae70376) (w 0x9b455c81fb17f6 0x301a16ec1bd1186 0x6f40dd88c304da 0x1674007884c9573)) (q (w 0x2b4170842d012e 0x6bc60487e717ea 0x9b411688031572 0x6ec16e88c314ae) (w 0x267a3f3c1bd038a 0x2ae621685410c26 0x2ae43748be50dd5 0xdcc37886f90cce))) (q (q (w 0x2ac42898515030e 0x71c3f38bfb0612 0xb740de8a5704da 0x304410e8ab08fcf) (w 0x1a14172826d17f6 0x91c12183730126 0xb9255cc26d177e 0x2c7e46181bd0fce)) (q (w 0x2fbc5a9c56115c9 0x212405680970012 0xc1410e82e70a7e 0x295c55c8b1f17f6) (w 0x90c16e81bd1186 0x9b43f38bbf048e 0x230c0de87e712d2 0xb761398ba4837b)))))) (q (q (q (q (q (w 0x26c3f3c4e51759 0x20a449982dd13ea 0xde44e448c3837a 0x32c106833e94af) (w 0x1694255420d801e 0xb45098bac9573 0xc2446182e105be 0x20a2461c1bd1266)) (q (w 0x288c2be4b1f8b4a 0x288c4d180e296eb 0x16f41bc8b75057a 0xb8441481af041a) (w 0xe4c46185a31266 0x27d41aa893305fe 0xb8407f81bd1052 0x24cc17f882913ea))) (q (q (w 0x9e444c40e3837a 0x230e07f82e09133 0x6f4139827914ad 0x6f458f49a381c6) (w 0x2c7e23f8a2c93eb 0x24d45bac3791815 0x6f44998829072e 0x2dd44994bef9346)) (q (w 0x14544e34b75837a 0x61c51188d90a7e 0x6f41bc86b50b7a 0x2dd65ba8bef1346) (w 0x20a45ba893d14ad 0x295e4d180e3037a 0x168c42e81e11669 0x295c18283910356)))) (q (q (q (w 0x6f4499882913ea 0x1af2071c9a301c6 0xde436341bd86f2 0x1afc59b86b89347) (w 0x20a42de89f58b4a 0x198c4d180e30d82 0x168c3614a57830e 0x1f0416c8b7a966b)) (q (w 0x1af424d88dd02ee 0x295c2c984cf09a2 0x1b0441485c30b7a 0x295e49986b501c6) (w 0x7742a586010d71 0x87c1aa83591392 0x18061cb83930682 0x2cde2c789331052))) (q (q (w 0x27a635a813d13d1 0xd41de80670751 0x1fc05284090146 0x1af44f486b7083e) (w 0x171c2e1859309a2 0x288c35986bb0b92 0x152c5e340358b7a 0x6f21d4c1c300cf)) (q (w 0xd544e483a9179a 0xd41258391127a 0x18842ca846f08da 0x2cdc0c3818f0cc6) (w 0x38c36088290b86 0xd652b89331346 0x163c505897d0c01 0xe541388c0a837b))))) (q (q (q (q (w 0x188433183590726 0xd40b3816f02d2 0x24cc41481bd0c86 0x61c4fa8662806b) (w 0x1b041ab81bd8726 0x2baa1d4c3090b7a 0x6b40ee81e70a96 0xd540c7839288db)) (q (w 0xea423689c904fe 0xea618485bd1446 0x16f4511857f1321 0x1fc42a5446d86aa) (w 0xea42f28ba508da 0x16f433043a98612 0x26fc33189a30682 0x1b1401a82e90722))) (q (q (w 0x20a449989a30752 0x774033446d81c6 0x20a410f83551392 0x20a42de81bd1266) (w 0xba423680e30d82 0x268c1d486c5006a 0xd607188291266 0x15a42b589910d89)) (q (w 0x24cc4d18035166a 0x15ac58640359052 0x4400a860f0fbe 0x1cc11540678016) (w 0x17f41f781bd8a2e 0x12dc26a84d30346 0x6cc0e3875f0942 0x170c2d282430ece)))) (q (q (q (w 0x1db40fd82130b8e 0x2cea1d4c7270d4a 0x278a236c35704be 0x76a269c013001e) (w 0x165a01bc25b006e 0xdc0d185fd08de 0x18dc32d85730ae2 0x1c8c3508771185a)) (q (w 0x12c42e185bd0ed6 0x15b42b783a8806f 0x6f41f780370ad6 0x90c0d981c70b4a) (w 0x12c450582e901c6 0xe540c781870426 0xd5c0fd846d09a6 0xc142d1806704be))) (q (q (w 0xde01a82ff0612 0x1d842d28add0ed1 0x90c0d981c7183e 0x1dbc3b985c70b86) (w 0x19c12f81fb006e 0xc1418482ff01c6 0x4e201bc0350b46 0x2c8c09c41bd8012)) (q (w 0x134c0c3824305b2 0xd5c0fd846d072a 0x18220edc03504be 0x5430785fb1662) (w 0xba4071800b0022 0xdc182830905fe 0x540d0403783b6 0x3072109c00b0022)))))))) (q (q (q (q (q (q (q (w 0x38c01b83a9838e 0x76c1098309006a 0x26a01ac2ff060a 0x540cd40378516) (w 0xfbe0d8801103b7 0x15fa236c25f1279 0x107c39c44b188a6 0x15ac3b544d38c6e)) (q (w 0x2f943b144d58ede 0x1dbc3a287370cea 0x19e423f87488a2f 0x15b657e86728a97) (w 0x1b622b7c2390721 0x170c57e457186ee 0x7d610b81f48ae7 0x1eac0c383770cc9))) (q (q (w 0x1b4a2cacb210d02 0x165423f859786ee 0x1b742b586de8c03 0x9941c8466186ee) (w 0x172448347f18632 0x19842d649078b2e 0x180448385948cc3 0xddc368490787be)) (q (w 0x18042de86609347 0x16942b8850b0b46 0x1eac0718b691642 0x22a45728b628cc3) (w 0x1eac07188cb1496 0x12ac48385bd129a 0x2c644d18a250a16 0x15c42cb8595024e)))) (q (q (q (w 0x38c5b486010b4a 0x2c842d186610f56 0x2444548a7e8cc3 0x24cc33080070406) (w 0x49c58c89a3120e 0x16942b885970b2a 0xf522b8c6011642 0xf5c517459588ae)) (q (w 0x11fc436459789d2 0x198601884168c03 0xcfa483c0ed0bbd 0xda499c35b0516) (w 0xe524a6c27104ee 0x4d419f49a38306 0xdc17049bf86b2 0x20e24f4c02d0382))) (q (q (w 0x305a4fac30513ae 0xf5c2cf4a2f8052 0xa54145857e94af 0x2c660e2824895d7) (w 0xb82499c1371265 0x2cc6149833f0196 0x270a59ac56b16dd 0x2ffc42e4b3788fe)) (q (w 0x2d8e08082e09677 0xda5b4c1c705bd 0x2dbe17082e50386 0x167a5bac2791169) (w 0x208a5e6c31909c2 0x6341cb849703ca 0x2fd60c6839697df 0xc341094bfb862e))))) (q (q (q (q (w 0x114c49f4bff8606 0x12343284c078afe 0x302e1a08a2c9813 0x19025f8c56b17e1) (w 0x30460058011002a 0x54008800b0c21 0x30b603f8542982f 0x310600a800b0339)) (q (w 0x54008800b0d1d 0x31261b9832e9887 0x312e29685290eb1 0x19ba413c8270139) (w 0x5842a18c4f824a 0x314e1b9814698a3 0x13da62ac4d90be5 0x313a62bc1f30a52))) (q (q (w 0xf8430b4c4f825e 0x3445f893e98b3 0x316e2c5875c917f 0x31760da858b0971) (w 0x317e1428589059d 0x318636481f30db1 0x5640a9805300e9 0xa4107824482b3)) (q (w 0x49c3334c63800e 0x319e2a1869298cb 0x62634c3730465 0x2c2fd4c6b8022) (w 0x209a636c011002a 0x545864c6f8d4e 0x199c03e8aa0961b 0x31ce03e8c6898e3)))) (q (q (q (w 0x31ca63ac0e30b95 0x1502639c52903e6 0x123c2054c778862 0x31e61b989868817) (w 0xe02196c3730659 0x67263dc2eb02e2 0x41263ec0f901fa 0x3c00383150606)) (q (w 0x14bc043884498ff 0x320e03e87989903 0x10a642c3730b95 0x2be2054c3d90152) (w 0x1c1a57cc05b00a2 0x1d6244ec89d0eee 0x8d40a386d9036a 0x14bc2948734990f))) (q (q (w 0x322e13583949913 0x22e2646c2710729 0x1f40b048b9835e 0x150a648c12f191f) (w 0x15145e04c9380f6 0x8cc00e81b8992b 0xf7c30b41b98462 0x325e10382448c2f)) (q (w 0x210264cc51d18f1 0x2441224c9b8112 0xef630283bc993b 0x2f82302c09310e5) (w 0x147c63c4c9f8496 0x2e7e0df8b9e9943 0xd1c2e883730701 0x329603f88809947)))))) (q (q (q (q (q (w 0x329e5c4821d10b9 0x1502654c43f0a7d 0x9741bf4cab887e 0x32b6217849a86ff) (w 0x126c24b848516f9 0x32c60b98ab6995f 0x912659c5d10701 0xbb46514cb58496)) (q (w 0x32e607482d2996f 0x91a65dc9ad11b1 0xdcc4384cbd80f6 0x32fe21688fc90e3) (w 0xe4a660c1b30481 0x7bc6244cc3830e 0x15dc189859c998b 0x33261a4832c998f))) (q (q (w 0x126a300c3490c01 0xb141c04ccb96fa 0x333e2e887d6999b 0x200a5edc37317b5) (w 0x1502668c2ab0552 0x2a5a669c3db07b2 0x175c1c24cd58052 0x33662718b4a99af)) (q (w 0x216a66dcb7d0939 0xc444a4485b86e6 0x4941b9896a9293 0x337e1288be099bb) (w 0xb1e11882c70655 0xd1c2e8837312ad 0xb1e1b982c699c3 0x315e28583e118ad)))) (q (q (q (w 0xb1a659c3471965 0xdcc50742c7868e 0x338e1b9832a941f 0x9ec63b4ce5850a) (w 0x339e189839298ef 0x1672674c42d0a81 0xd0442d4ceb8636 0x150428a898e99db)) (q (w 0x10dc5ca498f8a7e 0x3040cb4b95931e 0x3061b9832f0656 0x2e020cbc0e91201) (w 0x71c55d82df177e 0x29b61b98a6c8657 0x2e062ce82af12e1 0x6ec5c1cbbf1705))) (q (q (w 0x2a065df8a8099df 0x2592678c8770485 0x10f42a0496583d6 0x137c2cf443d89b6) (w 0xac416f44db861e 0xd1c6244cf38556 0x33de043854299eb 0x2f0267cc9570b3d)) (q (w 0x62c24b4cfb8376 0x1436040850c99fb 0x121467fc8d90935 0x1364136894e9a03) (w 0x15ac33d4d038612 0x212c3ac4d058cee 0x149c39c47af8f5e 0x2204170484b8eca))))) (q (q (q (q (w 0x341e27285409103 0x225a684c24f0fa5 0xd3c33648978122 0x34362b485b09a17) (w 0x343e113821f1711 0x344604e8b0902c5 0x29da689c0930491 0x2b9c4014d15815a)) (q (w 0x149c28e87369a2f 0x15c41bb86e09a33 0xb7427280368ae3 0x14bc29687329a37) (w 0x138627084ca9a3b 0x167268fc45715d5 0x78c123436f86de 0x1912691c1df1a43))) (q (q (w 0x1922531c87914c6 0x91a43cc8791142 0x91a450c2670376 0x3102692c1bb12b6) (w 0x472620c1b10022 0x14b44444d2781ce 0x1436127850c9113 0x34a629785230e6d)) (q (w 0x34ae31c82ed0c45 0x189a696c19b05bd 0x1f4a697c6ff0102 0x116c15647d3869e) (w 0x34ce55086689a63 0x34d633a834f0edd 0x34de33a81270e89 0x19e469ccaa10e91)))) (q (q (q (w 0x34f655382e49a77 0x19b269fc5430df1 0x3a469e4d419226 0x150c3a34d4382c6) (w 0x351e03e8d429a8b 0x150a6a4c1c31781 0x8bc2a14d4b80fa 0x4bc1a38be1065e)) (q (w 0x6cc17482e4845f 0x19e2197c235070a 0x1c026a6c6650b0a 0x1b8c5848d4f8a86) (w 0x354e26c859e9aa3 0x35561d383a10989 0x253a6abc07b1541 0x1c0de4d59806e))) (q (q (w 0x2c00a8c6a837b 0x356e698812098d7 0x2f026aec12f0d91 0x67c6964d5f83c2) (w 0x189463886ea9a5b 0x3586097874898e3 0x320243fc87f0ecd 0x160439c42c38586)) (q (w 0xc0414788c29ac7 0x8be1b6822e9acb 0xcb21b8c1f306e1 0x2bac2ce4d678f52) (w 0xf601e81169ad3 0x167208bc50b17cd 0x4626b5c3150aee 0xc540054d6d88b2))))))) (q (q (q (q (q (q (w 0x1cd428587369adf 0x35ce15c859c9ae3 0x35d636882ed0e75 0x4400580150c15) (w 0x2c00a86089aef 0x89c42e4d798022 0x15dc6134d7b8a7a 0x4c409985dc9afb)) (q (w 0x4ce40085ca8263 0x3102400c2270a79 0x16242ff4d7f8432 0x29c40058011002a) (w 0x16242c386d69b03 0x360c62d86dc9b07 0x3616043873498b7 0x18ca6c3c3e11549))) (q (q (w 0x18b26c4c6f11922 0x22b437b4c919922 0x1b4a456c6ef0de6 0x26526c5c7490b0a) (w 0x7cc3b14d8d824a 0x16143ba4d8f8de6 0x27e44614d918dc2 0x6bc13f49f981fe)) (q (w 0x21c3744d93835a 0x2b5656a86f29b2b 0x365e39b82530c59 0x36663338aa10dd5) (w 0x366e36485850ded 0x32326c4cd890e85 0x5ac5504c8d86ae 0x19526cfc07d1b3b)))) (q (q (q (w 0x30ca6d0c6450b16 0xe4c138827705fe 0x5458b4da3872a 0x3696581815e962f) (w 0x1d126a0cd410dd1 0x1f43124da799ee 0x2bfc0b14da982c6 0x36b60f38bac9b57)) (q (w 0x57c04381270cd9 0xc143ec4daf82c6 0x36c65e58b0c8fb3 0x3926d9ccf31781) (w 0x36d60a7815508b2 0x60c6dbc271071d 0x1ba4480872e9b73 0x1ff46d24dbb8ffa))) (q (q (w 0x94c0a34da586f2 0x36f669f874a828f 0x26426dcc3611b71 0x13045d64dbf8aae) (w 0x36fc5d384611b83 0x36fc2ac89909b7f 0x9cc40083909b7f 0xb6422f84cc9b87)) (q (w 0x36ee1bc8dba9b8b 0x371e37c812f0e95 0x14fa6e4c2271169 0x372e4bc87e307ee) (w 0x30626e6c43104f6 0x36e40c1839306be 0x26be0c189ae9833 0x29046dcc55f0f45))))) (q (q (q (q (w 0x29062d08919078e 0x1bda6c4c3791b11 0x2d26e7c6ef0b06 0x4bc3124dd180d6) (w 0x58c0af807d0c5e 0x40408181a09ba7 0x375e1af8bf89bab 0x22a26ecc4d91759)) (q (w 0x36c46194ddb8116 0x160c3ae4db18d56 0x26bc6d84ddd8b02 0x37862c387709bbf) (w 0x18e26f1c5871931 0x1cba6f2c6370b02 0x32461bc86e91922 0x1daa6f3c0d31231))) (q (q (w 0x19c26f4c76f1796 0x1da26f5cd0512ea 0x1e8a6f6c6f903e6 0x1db23d1c3c71402) (w 0x1dc43af87671bc6 0x1dca6f1c6f70eea 0x72c3f94def91da 0x19845694df1931a)) (q (w 0x3522330c98d15c6 0xb746ac4ae3835a 0x37843af4d498612 0x37a43b64d599bba) (w 0x13a41d98a109bbb 0xc244a7828b175a 0x37a66ac85ca9bc3 0xe440d681c3178d)))) (q (q (q (w 0x1db26f9c30504f2 0x1cea6fac76b0b02 0x161c3ad4d639ac6 0x1ce26fcc76b1bef) (w 0x27126fdc7330b0e 0x37f61e3898108a6 0x440d8800b03b5 0x37fe62585ca83b7)) (q (w 0xb7c4a781dd0721 0x137626e885c9c03 0x3522701c1ab04f2 0x66c5d34e058fce) (w 0x185430e4e07802a 0x382e2ac859a9c13 0x18e433c8d9f0e91 0x364c15c85e49c1b))) (q (q (w 0x46c22a82ac9c1f 0x384607f88c308ca 0x6ac0f383650bc9 0x38564b88bc09c27) (w 0x2f0270bc3790b95 0x2bf2606c94f181a 0x38663b5876309aa 0x19ba5d0c5811741)) (q (w 0xcc270dc9131202 0x7cc0ad80e9113e 0x131a44fcc511c36 0x387e0e18e1d83ce) (w 0x24aa710cd591c2d 0xd541c8492b8312 0x36de1ab8db69c47 0x34b243dc1ab10f5)))))) (q (q (q (q (q (w 0x387a712c3a307d2 0x21b43a24e278ac2 0x9cc40083949c53 0x2dc1ec80449003) (w 0xdcc5e540b78166 0x204e1b088129c57 0x2a2626c1ed1899 0xde44a840a98042)) (q (w 0x2276116889c92a3 0x24ea198c3730661 0x122c4fb493b86e6 0x30ae1818c2a93ef) (w 0x25aa106c0cd0419 0xc5c5f7496b86ee 0x31ee1b48c7a97df 0x1e1a681c4e51a05))) (q (q (w 0xde401a4e2d86d6 0x30161588c04806b 0x31420fac19503e9 0xecc66c4c5186e6) (w 0xb1e2df82c699b3 0x2222717c17d195d 0x14bc286488986ea 0x34260b98d088a1b)) (q (w 0x303a641c1731905 0xdcc6434e31866a 0x222e1b4888a990f 0x261a3fec48f0ff9) (w 0x160c70c4e338a4e 0x35e1b980d69c33 0x317a1d6c3ad0d5d 0x122c54e46af86e6)))) (q (q (q (w 0x2a761d58cd88917 0x222a62fcc4b190d 0x9d45ca488b8baa 0x321e1bc87fc972b) (w 0x33663b68e190eb5 0x314a70cc21d1881 0x9dc5d74e3584a6 0x6b41828d5e975f)) (q (w 0x14042664d5f9692 0x94c6a14e379236 0x38ee12988449c73 0x2d7271ac07d1c69) (w 0x2c7c3a24e3d85fe 0x38ac56a4e3f8cea 0x390664286f89c57 0x2c7a721cae30a1d))) (q (q (w 0x4a433d4e458692 0x1bac23f86669c8f 0x26fe14989be9c93 0x214a725c485092d) (w 0x5bc3284e4d8b4a 0x5bc30e4e4f8c5e 0x1d2c6cf867a9ca3 0x19da729c3790c76)) (q (w 0xde431b87471b3e 0x39560b4867a9b3f 0x30ca72bc1690ce9 0x2c3272cc35706aa) (w 0x244a72dc35706aa 0xd7c6194e5d82d2 0x3942730c9af1cbf 0x381a48ac91502d2))))) (q (q (q (q (w 0x6c404d800b0022 0x87c1aa8dad1c0f 0x2c00a8c189ca3 0x166a731c3651782) (w 0xc2415582b91a06 0x35e463c8b148b37 0x399e724886c9ccb 0x257e0ee8e2712bd)) (q (w 0x1b1435f8b350d8d 0x389e36186c1013a 0x67a3fcc1bb0ff1 0x29b437b4e698526) (w 0x1d6c29587369cd7 0x11bc257477b8ef6 0xd541ab89c888df 0x20ec19549c9904e))) (q (q (w 0x14943ae4e6d838e 0x14943b04e6f8eca 0x2cec4244e718ed2 0x39ce295873c9677) (w 0x1502669ccd30085 0xfb421688d10c26 0x145419f8059012e 0x169460a81c505aa)) (q (w 0x2c740fd8243048a 0x63c44c880317f2 0xecc5fe4c1584da 0x16bc23f8d0497fb) (w 0x2d5e2d78b570b66 0x39d603f852b0c61 0x17ac73bc2ff0725 0x97c13283a90426)))) (q (q (q (w 0x16944f88c169cf3 0xd541328d790682 0x2f0c09049f1843e 0x27246124e7b8936) (w 0x9b44698b1c984b 0x397a612c7d9184a 0xe5c1c9826504be 0x97c1af8d789cbf)) (q (w 0x39f61cb839304ca 0x2c4a3f6c3610fd9 0x39e40e38395177e 0x399673287f49627) (w 0x200c43e8bab1675 0x7845404e7f84da 0x1bba59dc85d1676 0x1d0a740c6f10a4a))) (q (q (w 0xb9a741c7410a4a 0x71c1238b7f16a6 0xd8459d4b5384da 0x209c13688031cfe) (w 0x1e8273fc5a10b46 0x15ac25085730506 0x1b0c35f87a189a2 0x27436286c70d7a)) (q (w 0x35641c68e210d82 0x395e72b86589d0b 0x385a743ce550cbd 0x7d270bcd591c9a) (w 0x164c0ea804f054e 0x12dc27984f50b5e 0x134428584a10ad6 0x1b1c35e86c30d7e)))))))))) (q (q (q (q (q (q (w 0x356436086bb0d8a 0x7d672683291c2e 0x164235ec97f1c4d 0x107c05285930216) (w 0x42e2408a2c814b 0x12bc2fe848317cd 0x1fc05244af8346 0x168c2d281f48b23)) (q (w 0x17f603f8b3883eb 0x1d743dc8b370ce1 0x1d623dcc3b90f8a 0x10641dc87b90f86) (w 0x18dc03f87388f73 0x13440ae84b70942 0x18c42fe8740896f 0x164225bc4b70e66))) (q (q (w 0x1cd4319856b09a2 0x12dc3b287590cae 0x307c56e44b78f72 0x12dc3b987690ec2) (w 0x268439b44b79ab2 0x128425d83b90832 0x1d8c3ad86750e8a 0x18425b876b0ede)) (q (w 0x8e419f81230272 0xb7c07481b3047a 0x356401b82e116c6 0x106209cc24b0f5e) (w 0x17f439d44b79596 0x8e419f8061096e 0xb7c30781b3047a 0x128401b8b4f16c6)))) (q (q (q (w 0x1d7c3b386390e92 0xe2c09c87710eda 0x11b43d78d5904ca 0x61c0c7816703ea) (w 0x184459a85fe8273 0x210c19a8b4f16c6 0x142c5ab45918682 0x15ac26880a48bfb)) (q (w 0x1d6432b87350c66 0x90403d85fd0eca 0x356401b83330376 0x2cd458647b98682) (w 0xb7c3e1c1bb182e 0x12bc17a85928f8b 0xeec085825704b6 0x19cc319856b09a2))) (q (q (w 0x1d3c3ac86570e6a 0x17f43b286990e36 0x1ee43e1824100f6 0x35642c887c50666) (w 0x6ec5e3410b8682 0x42e08586ab04af 0x6ec16f828319b1 0x3962085c10b1af2)) (q (w 0xe441aa810b04ae 0x59c0c781870272 0x27c2085c1f508da 0xd5413287f500ce) (w 0x11b40858393072e 0x172c01a81f5045a 0x277a033cd590f5e 0x168c033410b8772))))) (q (q (q (q (w 0x388435e40678b4a 0x3a1470841398f5e 0x230c14a89310272 0x4e63d78067060e) (w 0x7d623681bb006d 0x230c07f82e50272 0x19e2d28067060e 0x4e65e081dd1819)) (q (w 0x99411687af1cc9 0x1e84377425784be 0x1be437a86f30de2 0x1ebc2e587af06e6) (w 0x1d7a12dc0671ab2 0x1ebc12d87711cd6 0x240c25c425b80ce 0xa7c0d982db01a6))) (q (q (w 0x1bba17ac2ab1782 0x1be437a86f31686 0x19c3d785cb06e6 0x378c12d82e91ab2) (w 0x1b9c677425b80ce 0x12be72485b28777 0xeec58a859186c2 0x142c12b83910682)) (q (w 0x20a41b986f90de2 0x291c37443bb80ce 0x39240938be508f2 0x330a2fec6eb0cce) (w 0xee42fe869986be 0x6cc268823d0972 0xd041af84ae8973 0xa3c16f84b90722)))) (q (q (q (w 0x142c12d87af0776 0x20a41b986f90de2 0xeee3d785cb00ce 0xeec3b08c790ddd) (w 0x1d021ddc0670f5e 0x209a257c86708fe 0xd7c58784b986e2 0x19c40c383930682)) (q (w 0x142c2c186ef095e 0x17f62c187590496 0x1af625781870ce1 0x359c72e474f8a16) (w 0x17f43a783968f43 0x160c3b086ef0eb2 0xeee03387af0776 0x1d1432c80e91339))) (q (q (w 0xa3c6b2863505c2 0x160c379825704d6 0x61c33a45fd8eb6 0xdc41a083490726) (w 0x1dbc12585fd104e 0x17f63d786f30ec6 0x63432c8b050f41 0xd040c386f30cea)) (q (w 0xeec2fe83970722 0x24b21ddc25b00ce 0xbfc03387af04ae 0x30c19842578776) (w 0x1a542d587410262 0x2dcc2d640c38e2e 0x12c30685dd0186 0x7435184f70332)))))) (q (q (w 0x1a542a28c530462 0x7628581f30e2e 0x1d04624847109ed 0x160c2e1801d10da) (w 0x2c3c41381f30a16 0x160c3b086ef0eb2 0x1ebc125838d04ae 0xeec17f825b00ce)) (w 0x110c51b8464803b 0x164c2b486eb07e2 0x61c33384d105d2 0x97))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(14,337599989572097861241839980858579159490654),(26,869297544836341823),(27,842273747646120104),(28,279798327856874156190974746638),(30,55616823422429918951276689),(37,181854833573064028956253072709535454628917392337330234),(51,614090803521097065551543402590),(76,113261375783055),(77,98968060395688),(78,95663820357678),(82,1427412408980015592422018826467500640312631310),(84,114910240563337),(91,435805674616520401644369838214),(92,70427603630808318149271692),(96,2312442300960211771139970346336296),(107,31240590312485579380233181888745021466),(113,16174817343),(133,581655),(134,136904768495785),(139,563013732679901276),(149,14942272563556993163270),(153,614076294640081482612380008510),(156,599232499111769452597506089134),(157,12483526811),(158,116562259992770),(163,34156102286600663673741326),(172,544755279439118145865691332752),(187,918844286824349742),(188,4722659249284238778385),(203,83019235287072),(204,194621209362531),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,14905419600110310195234),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(216,107214464712872),(219,10846928735012546469894),(220,5963300801112129927959924936359976),(222,10470252679),(230,819750800968704134),(231,1035923583082487942),(232,1035927981128999046),(237,98967590600871),(250,58337570707452373815910567),(251,2150183021712667094620374800023562),(252,10994736881380184383498),(260,837765199746654346),(261,1053944579064430763),(262,6936818040514165268627),(263,1053944578930204810),(264,1053944579064422538),(265,124806650757288),(279,4612095881731566329888),(301,5030636817228811678230245496848478),(323,11289668611578937106450),(324,11289920813158069854226),(332,851282596369686674),(333,1089973376620331187),(334,1089971177462849682),(335,1089973376486105234),(342,116560246309013),(347,6973698021710187667606),(353,4390680905253208326191),(355,309520977762821076142776508458),(361,6161743979463571816470),(366,9187564022332975931565),(378,40212980708478107275228564998048252007),(400,1116998273120780440),(402,1116994424628682904),(405,8523269561548874842287),(406,32989308665882),(407,30409133081966396258690910418658131982),(417,4722659249284574347289),(424,170157800514327138535910292742315400511517),(435,113813212414112),(439,1121529362954821816),(440,455617246872032924813159170095),(447,4612194960923368554513),(468,74962256293718160435437736),(470,1085496718383546573),(477,41210936227062727202377551436563030110),(478,1837524727892598790),(486,1035941177416278150),(490,9187568551774012473544),(497,269902967976462551764787347462),(501,113263389532298),(502,128656552321162),(503,810742502202335366),(504,68725584314397),(510,923341288442667156),(512,8154384220769223819403),(517,495439394686681102),(526,508942495779250208),(530,954878033860771985),(532,1085496166949920910),(533,1058448728514674830),(542,1085494517279621265),(551,133055135768722),(566,869297544769167533),(567,170161290326087661627166781299685985632281),(581,481935743771074586),(593,14295441555),(595,14094327955),(596,16242229475),(597,16242262243),(598,15705358563),(599,69517957557333381085618205),(600,134706416476340),(603,512568232257444774751155011622),(604,30908283318505012662739570485237342256),(617,8929151952371149840465),(618,1090003059340124272),(621,1121523314298642585),(622,8892384612846214152361),(624,1121523314097201318),(632,3948026620172099510298),(646,355820107844632593),(647,72542670448848202592682128),(651,1080992567255072880),(673,50031738748942),(677,1116978477884440669),(680,950357935585656947),(686,9039854957905986379926),(694,579403090846477021371664056348),(695,7121289990348647784615),(696,1491007),(697,4280162597888548397106),(700,8966135550450710519986),(710,15053083661530871676982),(712,3914973051061056027624970524262458),(714,75264672265609850461593800),(715,8855486620551492485288),(717,75264524470952838343073969),(728,563013731270271036),(730,1103503418432487618),(748,2028404384168011861222355525255174),(749,842273746773524627),(750,14942159955973048975366),(751,15089733908562725388294),(752,15089887040847405711394),(754,1121502422705299632),(755,14462787851172166025270),(756,136905506611381),(757,8523265060698026549423),(758,3285287),(759,3350823),(760,3219811),(761,8560329705972183711912),(763,131955691208861),(765,1035908187906162790),(767,1089951383434608754),(768,4612194984015260246045),(769,1121502422705299616),(770,70729798237268071574225031),(771,4722911478904609554494),(772,1080944184179867760),(773,702641815480746012),(775,1116972981198831736),(776,1053922586415644778),(777,136355079839911),(778,4612167936026263920666),(779,111606604980283),(780,1679563),(783,4722884455657577889854),(800,684627416971264024),(816,4908912639373555927299068930474130),(831,783706608773414958),(832,102816552321087),(834,837749804301860922),(836,864771402066083904),(837,74962293200719307437859016),(839,927821796849270862),(841,80273610948698),(843,74962293200719307437867208),(844,106115221594269),(845,837771247530205330),(847,1085489020191482032),(851,11677720622),(853,98967590600828),(855,517946396499173398),(862,569510754682499453524781088827),(955,864786795631353905),(956,9039481125597044629596),(957,131956832059503),(958,531485236149411907),(959,113813011112078),(960,544997684231815238),(961,131956831797359),(962,4058562945784431853585),(963,38688024583651682209234961),(964,3468397747512306565142),(965,783720353071489158),(966,1058459725644046478),(967,38689795484596856347164689),(968,1094503917638443206),(969,105565331505215),(970,4464539943539661078553),(971,126456320278555),(972,423374101248393230),(973,8486326530506415587462),(974,4722897969754994884670),(975,4722911480553876996158),(977,9150675063626660593871),(978,13960339591),(979,596758433233301061579059953696),(980,101167351095319),(981,12886392895),(982,102266795728959),(983,131957100691567),(984,409861654910861326),(985,136354878374007),(986,116009685147786),(987,3468402267056396263453),(989,113812742217870),(990,4058765631409378418702),(991,34156212980577554080808998),(992,14027399318),(995,3468267139273010126862),(996,837771247731761298),(997,1035943925054292115),(998,1044962122311065775),(999,9187564043226314105007),(1000,559606930624056423382736355374),(1001,4722929468560415916061),(1002,16174932128),(1003,4722659249834732945440),(1004,1085473625350676640),(1005,16174882976),(1006,707150362641645626),(1007,80273610948732),(1008,7121280983149728497820),(1009,127007553347786),(1010,1080994216724144288),(1011,1121528811319910569),(1012,819735405792378934),(1013,792729753295634571),(1014,869290946961080477),(1015,1040432131183337622),(1016,1121502422705234089),(1017,824241204979908742),(1018,869293696008290350),(1019,1080977173152391232),(1020,8670811988390934077609),(1021,1597590),(1022,355818458577109014),(1023,1117025761380720704),(1024,1085495066498539680),(1025,1085473625686343855),(1026,136352327803005),(1027,127007553347726),(1028,1121502420356202632),(1029,1116990023025008686),(1030,127558852821199),(1031,828746454009012360),(1032,136902151168153),(1033,1085473624679514269),(1034,131951596937240),(1035,113261375111214),(1036,121508719665298),(1037,7674777888649368436870),(1038,936862534161784971),(1039,1044962120432017583),(1040,131956831969391),(1041,8154330176473512747144),(1042,4612194984015730270287),(1043,102266259095598),(1044,12483674175),(1045,1040432130981970062),(1046,85766269542459),(1047,8486340029205837258813),(1048,8929061886975671803965),(1049,995412079573213345),(1050,1053928081825734717),(1051,927847088032440384),(1052,12886327359),(1053,15503745190),(1054,1085481321395232934),(1055,16643981407),(1056,842269899086741643),(1057,932347939015483531),(1058,495422350444249102),(1059,14295416979),(1060,9150670557827942449320),(1061,1089999766509469807),(1062,134702658117778),(1063,869295345141883022),(1064,1035930179346415643),(1065,131957100232815),(1066,131957301846188),(1067,4611978786491785805853),(1068,869298094457725081),(1069,517946946456313882),(1070,1085496168627437740),(1071,8892384587557446713513),(1072,4722929496602325114972),(1073,4353954082180724908087),(1074,851282596570955932),(1075,4722929492202868924445),(1076,477901681466575922854413778958),(1077,4722929496600848326685),(1078,563012083009683516),(1079,1103452285839441980),(1080,6494042121949904592922),(1081,8633913992245169733770),(1082,433330398336668531378723717152),(1083,6530723898583773806624),(1084,1116998270905163831),(1085,72844901912764557504618652),(1086,8892199940523017183388),(1087,9150639005139001606187),(1088,55617340012296334611841038),(1089,1085484072456282306),(1090,33249260347934903093248014),(1091,702630267386830907),(1092,463901001410535438),(1093,544971292731113504),(1094,1058448728581857422),(1095,4353949569234174959671),(1096,531455546046693401),(1097,545000429789265945),(1098,103915594293390),(1099,932341341543014539),(1100,1085473625686335657),(1101,16175038671),(1102,1080969473349263407),(1103,3732416500278340798761672766775328),(1104,824254950418817166),(1105,12885680192),(1106,13893181590),(1107,113813145346198),(1108,127007486197902),(1109,7084252354570109820987),(1110,5030631862444568640833098671931448),(1111,132505044336841),(1112,1368199),(1113,9150670557827942711496),(1114,132506990534832),(1115,4612231018861204095058),(1116,1116998273120706712),(1117,5030634338325459192597563023720540),(1118,7084387452663326171179),(1119,121509726716039),(1120,136905439903956),(1121,101167352135833),(1122,33248374904215516744073233),(1123,35667370430758769427669039),(1124,6825826766117115674646),(1125,1121530463741853896),(1126,468430992471277606),(1127,136901547139241),(1128,132505044336838),(1129,106115020226720),(1130,7121280982050149761170),(1131,14295498902),(1132,132505379938498),(1133,1094477526070509718),(1134,1679520),(1135,106115221528736),(1136,4722929492202801815581),(1137,427872754617073686),(1138,9187577530932499062936),(1139,9039994583788690014368),(1140,133056142303399),(1141,562985691509047322),(1142,4722911481653858385982),(1143,127007620407462),(1144,4464404833902378024992),(1145,531455546046693398),(1146,130307833176236),(1147,1085497268072095913),(1148,563012083009732682),(1149,109413823348873),(1150,1121528813870252208),(1151,423370802713542678),(1152,50031738748950),(1154,423388948615217211),(1155,123615100178949695544115210),(1156,481935743771074589),(1157,1085496168627806416),(1158,481939042305957930),(1159,129206845071506),(1160,35667554938734102595821638),(1161,423370802713567254),(1162,85772108693537),(1163,515043509127709532471063355532),(1164,127007687565462),(1165,7674777888649368625296),(1166,114363102093451),(1167,900821639964467334),(1168,4722897966455654572094),(1169,3468343704314966097937),(1170,3468343705964233539601),(1171,4612194960923368488992),(1172,1085494518957400233),(1173,869295894494912657),(1175,851250706706759788),(1177,6899906541816393212043),(1178,1085473625619144864),(1179,136905439903945),(1180,1121530463809020113),(1181,562999985160208413),(1182,869297544769175725),(1183,1720455),(1184,562999985562935346),(1185,9187568541326168752288),(1186,6825871834553210798184),(1187,932356183674699911),(1188,106115490029721),(1189,1035943376842195138),(1190,7121285486199533084817),(1191,8486331036855090659496),(1192,133602676686911),(1193,423388948615282747),(1194,1941709),(1195,6825871803763126665248),(1196,1085473625417711761),(1197,824256049930616982),(1198,4280162597888548659282),(1199,8966158057451919122601),(1200,950360688727310483),(1201,136904701657257),(1202,1040455771153162409),(1203,136905574195431),(1204,1121502422369616022),(1205,423368603488960537),(1206,72544035462848368702373950),(1207,1080992019110232231),(1208,75264561576132708304060583),(1209,16242057417),(1210,544999334170386520),(1211,106113609998385),(1212,1053969320358043852),(1213,355818457369100305),(1214,95668317397055),(1216,15503868111),(1217,1121528814205984976),(1218,95668317331519),(1219,4612217505313207337022),(1220,4464404833902377828377),(1221,132506856513737),(1222,8929061901822569136274),(1223,75264524556531677361733805),(1224,136905573802167),(1225,8560329705974062850231),(1226,355818457570426897),(1227,4353940565334864707654),(1228,4612217503662865915966),(1229,33249408066022474269712454),(1230,409860003361636369),(1231,1053956675907190982),(1233,869298093987963025),(1234,828762948696940713),(1235,1085496168627699916),(1236,1121529913650503881),(1237,562999986166915101),(1238,1121529914053157077),(1239,106114483200145),(1240,133606166667471),(1241,75264634858615126979117088),(1242,616558522649116351499340218400),(1243,127007687368839),(1244,4722929499351238410332),(1245,9187564044875917402320),(1246,4169459608299718131729),(1247,7121285486198928941203),(1248,15503646855),(1249,4612231017211802509404),(1250,16242081990),(1251,116562192859292),(1252,7121294488450246623278),(1253,136903493353653),(1254,1022381994384711762),(1255,563013732343996476),(1256,1085494518957547718),(1257,132506655146185),(1258,1085473625686147217),(1259,101716571013289),(1260,4612231017210325770269),(1261,133056545063113),(1262,134706416484531),(1264,132506990485703),(1265,7158129430352400441490),(1266,38688024583651682276286481),(1267,3357663239872708845585),(1268,6899911046515666509959),(1269,132506990485680),(1270,1085495067505336465),(1271,15503868105),(1273,3468397731017618800654),(1274,833266547787374655),(1275,481935193277063238),(1276,7822248250200070234248),(1277,127008761258150),(1278,15503376519),(1279,1089975025887764626),(1280,16242237641),(1281,1121502421899804825),(1282,136905439903965),(1283,1121529364297343197),(1284,136905439977673),(1285,12416393279),(1286,1103497920874348738),(1287,32989308600349),(1288,1121529362350801076),(1289,9187564044322335940742),(1290,136904768495769),(1291,136904701304985),(1292,4219246331805963177450369021198472),(1293,136905439715529),(1294,134706416484541),(1295,136904768413865),(1296,136904701305001),(1297,117109666349102),(1298,16242041033),(1299,3357663239874520809489),(1300,936862535503929483),(1301,1040446976536535187),(1302,563016481593065532),(1303,101167351849095),(1304,1058460275534053515),(1305,16308953235),(1306,1085496168627699915),(1308,75264524655613069059784898),(1309,16308682899),(1310,9187577560622266204342),(1311,1085495067505270953),(1312,9150679567226287808662),(1313,1067459226371465376),(1314,1085481872359006368),(1316,121510196502728),(1317,15503843475),(1318,127007485812883),(1319,136904701190297),(1320,100067437764751),(1321,1121530463137489065),(1322,116562125668512),(1323,136903225057464),(1324,133604555956371),(1325,120960507830466),(1326,8486497686535857045698),(1327,13892763783),(1328,1053955574717079606),(1329,1116992773347090489),(1330,869290946491195534),(1331,936862535503962251),(1332,121509458231453),(1333,114362632650909),(1334,4722884457306845331515),(1335,4722659250934311682077),(1336,819754099772031030),(1337,927841586246377526),(1338,792729752825897095),(1339,1085463728873414798),(1340,6863008500583537836054),(1341,1085463729074946190),(1342,932356186829086859),(1343,8486322025257252274310),(1344,8633913992795529773222),(1345,1085463728604979342),(1346,1085496716772638891),(1347,8634008583232654786698),(1348,120960171901073),(1349,869291496448458905),(1350,106114214731921),(1351,106115020071065),(1352,8117409665079062012051),(1353,869295895300276381),(1354,7121294492848293650486),(1355,1049465169229701254),(1356,1040428282691272873),(1357,7121294495598012334134),(1358,136905372541104),(1359,869296444452053046),(1360,409861653098897422),(1361,62871780481830024744353926),(1362,62127709175825),(1363,6161707950666083065870),(1364,770176016601333834),(1365,108864671637642),(1366,58639691477378641496760458),(1367,4058765635257266298927),(1368,9150670557827942441133),(1369,873796744135131270),(1370,16616688737389691836617105506075492358),(1371,4612194960923368357905),(1372,16242204859),(1373,1040432681274695830),(1374,614064203389353223192916189216),(1375,7158124910807975280774),(1376,58033162135861123250257952),(1377,9150670557278186635437),(1378,8523413684433464967302),(1379,8375353297447588159543),(1380,127008761307302),(1382,3800457151938784780310),(1383,1040448075846967490),(1384,8523413689381267292294),(1385,599232499111764944048062873734),(1386,8855274904080005603375),(1387,15503843478),(1388,936862535705018507),(1389,1085473625619234989),(1391,15638012054),(1392,6530723931569323991072),(1393,8929264565456276480169),(1394,127008760782983),(1395,7121294495597609738408),(1396,12013715603),(1397,1103498469489172659),(1398,3505174140969902538784),(1399,1121528813870399654),(1400,995410430507106461),(1401,995409330122784925),(1402,124808261623946),(1403,38688024583653881232490513),(1404,71333560143779537324466315),(1405,136904030462136),(1406,4353954082181329248306),(1407,113259361722383),(1408,4722875425365692899360),(1409,927843788289327131),(1410,1080966175620202523),(1411,131950053392449),(1412,927847080649941007),(1413,8929021365024385925136),(1414,1089970077414260850),(1416,58640023505268317957251218),(1417,5030631863655154960185725377962144),(1418,837768498281513018),(1419,98967590600794),(1420,824254950485901447),(1421,38690238458685343916318749),(1422,810744701695393960),(1423,4612231017210325729309),(1424,12483739711),(1425,10403102867),(1426,56826413423925238221193366),(1427,56826413423925238221193362),(1428,133055739748498),(1429,279807698286561964601404170254),(1430,864790096045736000),(1431,58035339234529919429312576),(1432,6936818046012461760659),(1433,62871780364736984255660168),(1434,37783396492999086156800060),(1436,34156102417216049057505294),(1437,614091105900292554434501009580),(1438,864749957629435968),(1439,127008760971335),(1440,6862977020473640075402),(1442,833262149740863630),(1443,1121528814071316649),(1444,1117020816128934038),(1445,1085495067773780144),(1446,1035929631335964806),(1447,100617260753031),(1448,1121502422503882887),(1449,73451135912669879444299911),(1450,1089950282781990928),(1451,73145768047365542351044668),(1452,14228390044),(1453,56826413423925238221193367),(1454,869297544769216672),(1455,842269348727054478),(1456,851283146326794409),(1457,101167352135827),(1458,14832705692),(1459,13490192540),(1460,1040432681274720431),(1461,1121502421899878560),(1462,10067501191),(1463,8523238036351483216022),(1464,115460935975058),(1466,1085497266461483177),(1467,1040455770549117063),(1468,792729753027223687),(1469,1044962120163614886),(1470,116562259886225),(1471,96768768532615),(1472,75264561576132708304052391),(1473,7158165463547868733606),(1474,1062978720112394410),(1475,1053944579802652841),(1476,1121528814205984944),(1477,128108608643282),(1478,8597223194668955984042),(1479,96768768688143),(1480,132505916833986),(1481,8892384582609375928487),(1482,9187564032778806075537),(1483,62569069330520607659778214),(1484,16442982556),(1485,4243246590093725286470),(1486,8929260076152112398536),(1487,1121523315976298665),(1488,38690090857710057165406255),(1489,113813010899089),(1490,9187347846252058771629),(1491,1121502422369714342),(1492,1117024664621293736),(1493,74962293182682366792278184),(1494,136904768495799),(1495,869295344739156113),(1496,1080981022584717456),(1497,1080984871143850128),(1498,1053910488633172043),(1499,1103483076057931942),(1500,1121502422571081878),(1501,8154037410059187527787),(1502,1049465171109068994),(1503,96768768655499),(1504,8929061902373466046630),(1505,941344690761965702),(1506,132505177284623),(1507,8929075413172348158118),(1508,128104850071694),(1509,4612231017211601076286),(1510,136904701386921),(1511,136902151209113),(1512,9187532497135450030186),(1513,136903292166328),(1514,3948013104425213616154),(1515,1121502422637977753),(1516,3468267141472033415182),(1517,68723436568605),(1518,927841582420713487),(1519,133055739748507),(1520,562985691509030944),(1521,1085496714558021774),(1522,563008783400951837),(1523,563013732679909468),(1524,73146875099735434166681735),(1525,481935193277063182),(1526,4612217505313006010430),(1527,12953395353),(1528,4612231017210392879133),(1529,128106460790951),(1530,106115221553305),(1531,8744810635517526139046),(1532,869298094457921712),(1533,106114684625049),(1534,132504641618076),(1535,1121521114201645228),(1536,4929100957977402469016370397888576),(1537,4612231017210392829981),(1538,103916131229846),(1539,134706416222343),(1540,10201325592),(1541,851249057170874460),(1542,599232499111769452597506064552),(1543,4908912633630383511871285630451880),(1544,810742502202212376),(1545,1035941177415876742),(1546,614091104387470389756193792161),(1547,1053941280395296874),(1548,477900471950717255278740512902),(1549,16242204843),(1550,9150666051479267508390),(1552,869291496716894349),(1553,1080981022718935184),(1554,72844901899247160209948718),(1555,1121530463808970936),(1556,828762948898177171),(1557,1121523862846480534),(1558,409871000759697425),(1559,480375143361745342276480090246),(1560,869293696008708238),(1561,1116991675178483832),(1562,7121276479000144109688),(1563,16309338339),(1564,1099011915177935026),(1565,1094498968359288949),(1566,85772310077578),(1567,7600851288121161212048),(1568,98967590625448),(1569,927840490828922958),(1570,828762948696924329),(1571,1058442681200779430),(1572,32989308600346),(1573,128658296397871),(1574,128103306305670),(1575,10469466139),(1576,702613222875987982),(1577,481917598943272974),(1578,75264524642109965081100456),(1579,37783101309053013278023727),(1580,481935743771074619),(1581,133056343490679),(1582,4058752127206894788655),(1583,70730646769417284110114830),(1584,8633913996085943459883),(1585,70729023428980979902242951),(1586,837755298705260571),(1587,5387070839943004946446),(1588,4058549434985549742094),(1589,810742502202146832),(1590,1035926881885814886),(1591,12483674158),(1592,56220806644783689098453024),(1593,481917598943272977),(1594,8892199908632750309470),(1595,1085495067438227601),(1596,4612217505313207337019),(1597,576496490458308633),(1598,873792346222944394),(1599,1121498024188764299),(1600,43433930907686),(1601,423374102255026193),(1602,576525630872207419),(1603,43433863675926),(1604,128656685785135),(1605,869298093920878737),(1606,869297544030847121),(1607,3468267134874963623953),(1608,62266542547518851073302560),(1609,78621188775968),(1610,6863017558368784269427),(1611,1058442681200525451),(1612,4612217505313006010427),(1613,842269899086766219),(1614,932341891634380939),(1615,797205857883873312),(1616,4612217505312737574971),(1617,562985691509096480),(1618,5571340092060127723537),(1619,75264524655624065786445995),(1620,132506990280849),(1621,132506721845393),(1622,13892845713),(1623,106663366598801),(1624,563012080190840849),(1625,4611978786491987329056),(1626,96218677100593),(1627,4612230989720387510304),(1628,6161892629038070423602),(1629,9187573055923462742210),(1630,96768768655375),(1631,1121528813870244016),(1632,792729753094307879),(1634,94012271190042),(1635,136905506693301),(1636,562982392370012186),(1637,116561252974737),(1638,316948617998546871340302073879),(1639,4611978785392475635744),(1640,1085473625216540847),(1641,8892123369431062618246),(1642,1049465169229701263),(1643,4169256928722756698144),(1644,74962330121231253120090162),(1645,990908479274483857),(1646,423370804257071129),(1647,4612194960923368480800),(1648,833234654902837280),(1649,32989308665898),(1650,517946946456313898),(1651,1121502422705283232),(1652,132506722099376),(1653,136905573802137),(1654,851243555451494426),(1656,433330399222112246916782161952),(1657,103916131229862),(1658,562985691508981786),(1659,409871000759820320),(1660,75264192136757357949976608),(1661,73146875104243433854066857),(1662,14765203601),(1663,132505379815584),(1664,1085489019251589277),(1665,75264524651099022461124785),(1666,1089956879851757596),(1667,1121528812326486185),(1668,576496490458243089),(1669,7600761188634916823101),(1670,1103450634357055548),(1671,1121528813870096557),(1672,510089331044808486663254966294),(1673,932341341542989959),(1674,8892271992068801568913),(1675,72844901917268156863602856),(1676,131955220668523),(1677,75264524651099022729601203),(1678,126457662529583),(1679,1103503417291497651),(1680,833262149673730190),(1681,101716571005070),(1682,824254950418858126),(1683,524942193886234021699280584840),(1684,131955220668463),(1685,9150404794861318774800),(1686,7158165463545855164550),(1687,7600923328665922953231),(1688,134702188167317),(1689,58034195135515952389816334),(1690,1080949679992610877),(1691,131951865233435),(1692,9150125526602230243342),(1693,9150287688076666077198),(1694,455617248347785962607578832910),(1695,837737706519003150),(1696,62266542601562046601625622),(1697,3732416486375214113724635346632718),(1698,1089933785946128398),(1699,3732416486375214113724635346632721),(1700,616566985831122729758635704488),(1701,409860004838113297),(1702,1116992773615968284),(1703,864726316786909198),(1704,7600923351755667136544),(1705,136905372786872),(1706,15571148995),(1707,644064778654056477),(1708,136355684073591),(1709,74053495659447466765525128),(1710,837769592356388891),(1711,614091408094853973793337434262),(1712,136347495391259),(1713,1117025762320244814),(1714,133602945179801),(1715,6789226010846232264727),(1716,9187433414645045977267),(1717,136905506594969),(1718,8154420235271450837128),(1719,9187311809207695777927),(1720,8855491110951476633678),(1721,136901882740917),(1722,9150512902143969075257),(1723,810742502202245148),(1724,1080962878159519856),(1725,1085496168627544240),(1726,9187573055923462537397),(1727,98967926169768),(1728,8929043885775195013239),(1729,126456051982451),(1730,1053955569616281615),(1731,508965587872505873),(1732,70729023284827853439754272),(1733,136351656632410),(1734,2914864819260746866705),(1735,8855491099955487432747),(1736,136351656673399),(1737,1080963428250927248),(1738,927843781712404495),(1739,8855364976073895190575),(1740,6862891391050576035854),(1741,1116994974384054330),(1742,409861652897472526),(1743,1089956881395236911),(1744,1035927980054863896),(1745,74960522106096806716907640),(1746,62266542601562044521250838),(1747,8854941601973519376416),(1748,460557219411934729836047892502),(1749,62264992795819083835899926),(1750,1121502422369706153),(1751,510078447760939391307753979926),(1752,614091406139237879452741124158),(1753,8929075414271926919334),(1754,465519862336850895076083253388),(1755,7121285486748886106257),(1756,74962367014717749997404358),(1757,7600896279579227062294),(1758,102262903144462),(1759,1121529913381757111),(1760,9187518989635639763111),(1761,1085495066498629805),(1762,8523413691580491948183),(1763,12483264539),(1764,1085481322334781613),(1765,8892384612848361922736),(1766,8892384612848294699153),(1767,1117019163908300858),(1768,62870636653077122505597064),(1769,56220363697745937962369046),(1770,124806851911818),(1771,869295345544593565),(1772,1121528813870129335),(1773,1040445326933237899),(1774,74962330121164174857584702),(1775,41210976690355738789113212157307895870),(1776,5050919226832315608065118324506792),(1778,1117025758159495184),(1779,1040445325389774995),(1780,74962330076136974676901950),(1781,73148498291587041370767388),(1782,1053944575707963435),(1783,73144735011680816345104446),(1784,73148535320217264954949770),(1785,8929309626192165789865),(1786,1117025764601946224),(1787,1080990362393010288),(1788,1090003066655006832),(1789,1089997567486255182),(1790,134706416640207),(1791,70730646526255342912258095),(1792,69520355917831526730317998),(1793,1085496168560468137),(1794,75264524637588223847489710),(1795,9187347844052834156712),(1796,386280818198712708445080076304),(1797,1121529913448792243),(1798,9150287701274698170415),(1799,616568195125877223662843969680),(1800,828762947488809113),(1801,616564566614392911649163255964),(1802,616567288431679147526644490420),(1804,130304208887976),(1805,702613222875987990),(1806,1040455770616176806),(1807,1040455771018895529),(1809,869297544769216688),(1810,71032029768737871476441222),(1812,8855000164164052926524),(1813,39880612758298270108495582604114141231),(1814,4722659247634904252433),(1815,106663165239441),(1816,599232499222449917039696265384),(1817,37783285803524145237581886),(1818,508965585724760081),(1819,581901641604989365437186031760),(1820,30575955863818231139277624037903310862),(1821,4169459582458442948622),(1822,869297544702107808),(1823,72541305124045229455704124),(1824,6862765324349897293918),(1825,40214015222785217239901562143245598864),(1826,4612231017210325721117),(1827,702629717698109467),(1828,837755300987248698),(1829,14295498909),(1830,131953946116207),(1831,83572548124705),(1832,9187347847351838892209),(1833,85771571658799),(1834,85770228736025),(1835,1080949682677350433),(1836,9150454359204419666040),(1837,8929093430319905046642),(1838,423370802512207894),(1839,74960522088078010161012856),(1840,74960522110592159805743224),(1841,40213061845544766617443886385985814673),(1843,56220806559243337013362746),(1844,7158178974346951868550),(1845,614074479259067674660820541534),(1846,1040432681274704047),(1847,1089999768120082543),(1848,128658296504431),(1849,113258020069479),(1850,1035907086582145039),(1851,869298094457921696),(1852,614090803557990551499536982176),(1853,55616786528941771397922950),(1854,72542670448848751811600496),(1855,614091710621456782629848989742),(1856,1053968769125048378),(1857,128658296397914),(1859,85772108529697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574642,get4 s2574642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c1ca83410b21 0x142c00e825b095a 0xeec18282ff162a 0x12e3d78c7900ce) (w 0x1ebc0258c850de1 0x19c3d78e4100ce 0x12c64286ee8097 0x1af2025c0670f5e)) (q (w 0x12bc33840c38b06 0x160c06186ee8263 0xd8409840c38a16 0x142c061839518da) (w 0x160c3b086ef0eb2 0xbfc033801d0096 0x321200ec3bb060a 0x743ad86f30b06))) (q (q (w 0x219a00ec0670f5e 0x142c37b86790a96 0x12e3ba876d0ece 0x397c1a0824b0971) (w 0x1bdc0c38393072e 0x30d463988268187 0x18e40c383950496 0xc146198361135e)) (q (w 0x1d9c02580c305fe 0x19c3d7801d0dee 0x12e6058390803b 0x209c4148ad51a8d) (w 0x8ec20a40c38c4a 0xbf42374131970a 0xfc44568975088a 0x1bbc2b586830dca)))) (q (q (q (w 0xa842d686eb0de6 0x15ac12f8265162a 0x30c724804b04af 0x59c0c6818f0c8e) (w 0x147c37a86671ab2 0x12e03386ef0de6 0x253c3238e4904ad 0x7741b282ab1186)) (q (w 0xe4c1cb8db3043e 0x356437a86670096 0x3564642804b80ce 0x95e6c981388187) (w 0x253c0d681ab06c9 0x95e12b839105ea 0x18742c981091339 0x37ac682863d0cde))) (q (q (w 0x19c458d87408213 0x30c28f875d04b7 0x110424d40c38096 0x19d41a48e3e8543) (w 0x168402580c30ed6 0x147c6f7404b803a 0x1be41b9876f0ec2 0x74033804b0b42)) (q (w 0x1bd42b588ac8097 0x1bba061cd5905d2 0x1d1212dc75d04b6 0x1354379867510d6) (w 0x30a12dc25b0a3e 0x12c6ac8067190a 0x29b2025c06704b6 0x1d8437c87730a3e))))) (q (q (q (q (w 0x19c02580c38ede 0x24ea025c01d0b42 0x6b467d425b8506 0xd8412f839085eb) (w 0x2c546508c6c85fb 0xd841af813904ca 0x61c6ac8393072e 0x1e7a198c0670096)) (q (w 0x1bbc58a87ed1052 0x12c0c38d59190a 0xcc418282ff00ce 0x147c3f68c6c8777) (w 0xbfc18283bb0f06 0xcc602581870662 0xe5c73e835f0271 0x4e603381870726))) (q (q (w 0x35e40c387ed12d9 0xdcc09c82ff060a 0x356402583310de6 0x168403380c300ce) (w 0x147c6f4404b803a 0x1bdc1b9876d0ebe 0x742d0804b00ce 0x6cc19a8868803b)) (q (w 0x36ac07482e105ca 0x59c1bc818f15fe 0x742d284ab0f46 0xd4c1a8404b9c9a) (w 0x270c4e784810906 0xe62b5850b0072 0xe4125892f0721 0x19e2b5850b03a6)))) (q (q (q (w 0x92c05284d70071 0x1fc03389c90722 0x63c2b586430c42 0x1acc35b85c312fa) (w 0x198c36186bb0cfa 0x59c02586bf013a 0x742d284ab0f46 0x21c71c863a8073)) (q (w 0x1cf4363818f06f2 0x12ac3d181670072 0xe6726801d0b4a 0x358c3b28d870e8d) (w 0x12e2e585811bca 0x12ac3d18379031e 0xd601a809c80cf 0x742d2803900ce))) (q (q (w 0x34dc4ca40399c9a 0x1b040c783790c6a 0x1e8c0b380390e6e 0xe600e85a50956) (w 0x20ec1828e1f0655 0x12ac01c81c70752 0x367a01cc01d0b4a 0x148c033c5cb0b02)) (q (w 0x20a40c78827014b 0xc1457140c38072 0x1bd42b5854e8273 0xcc61b985c30df2) (w 0x160437a89130ced 0x14846a043518b96 0xa0c048833106a2 0xb7c51780e91566)))))) (q (q (q (q (q (w 0x20ac121838d1576 0xea424f84ab0a06 0x59c06181c71076 0x30e00e80390272) (w 0x63c5828c8f0c69 0x1bcc1b98167104e 0x4a406b8bc08663 0x1d142f5838d08fe)) (q (w 0xea425585030486 0x1bcc33a8331038e 0xe409c80c30ede 0x260201cc167003a) (w 0x40c40d84271b72 0x3142061c3c71482 0x31c406180d795fe 0x209c4148167031e))) (q (q (w 0x30e00e80390b46 0x3072198c2530f09 0xb7c195856104ca 0xb9a1a8c1c71076) (w 0xea45df85611baa 0x71c1a88305071a 0xe600e80390186 0x13241e188dd0541)) (q (w 0xe5c28781c303ce 0x2ebc4768b0c8187 0xe5c10f83790186 0xe41c983551c9a) (w 0x742d284ab0f46 0x272413b80c28543 0x1e8c15083970726 0xe400e85a50956)))) (q (q (q (w 0x36540b48d428543 0x8d21a9c6670c8e 0x19da1b8c3711b0a 0xd4a1ddc65b02d2) (w 0x12ac42987a306e2 0x376c6ea4353904e 0xeea222c7a31c4a 0x11146948da511da)) (q (w 0x230c5b180e906a6 0x6cc0e582ab180a 0x209c4148db306ca 0x92c10f82a11c86) (w 0x741c983970682 0x12c6ee41cb8072 0x72c01a83791c9a 0x742d284ab0f46))) (q (q (w 0x12c6468db08097 0xe4726803506f2 0x12e0e5830505fe 0x2c54150c08718a5) (w 0x9c41a9cc171886 0x235c5be44458496 0xb64234446f8ff6 0x3772238c3c70996)) (q (w 0x2d9c27640a5814a 0x2c5a240cd2908e2 0x35dc5868b151c8a 0x19dc72e86f48907) (w 0x125c23e8a2d0cb6 0xd0424d846f01d2 0xbfc2418271072a 0x3142257c305060e))))) (q (q (q (q (w 0x1cf432f8169010e 0x11c425786f90cf6 0x12040528b6709da 0xc1402588271052) (w 0xe400e81cb060e 0x29664086e88097 0x5a432b82a10c9d 0x199a052c0a51b4a)) (q (w 0x3a465680a506e2 0x33cc6c982e10366 0x87c1b2828f1aca 0xe5c41483410496) (w 0x209c2d088530726 0x132c16c8a40814b 0x314463841cb878e 0xdc648a8aff0543))) (q (q (w 0x191c375816913e5 0x313c0b244818cce 0x40c05b807b0902 0x89424d846f01d2) (w 0xbfc222839510ca 0x209c4148305060e 0x13b40e58371088b 0xc1c182882916ce)) (q (w 0x16842d18827014a 0x12e01c801d0096 0x90c19b821b10c9 0x71c73c8397072a) (w 0xe600e80390096 0x1824025c5811c65 0x26dc2ff868f0c22 0x26521b8ce4b089e)))) (q (q (q (w 0x1cf432f863b02de 0x36d4091813706e2 0x9fc1108219137e 0xe5418282ff10b2) (w 0x61c1c9803506f2 0xde46ef83590b4a 0xe4c17f8305006a 0xd6425587a3030e)) (q (w 0x742d285a31c9a 0x61c01c40358072 0x1bc402586e886e3 0x2e843b2404b8dea) (w 0x2bfc1bc804b18a6 0x38ac12986368097 0x209c429804b0903 0x1be40a3863a8097))) (q (q (w 0x2bfc6ee804b0ed2 0xde425588530f46 0x12e00e8035104e 0x14042098ba908e1) (w 0xeda0a3c3c70f46 0x11c672588dd1402 0x120411a44af9076 0x209c1bc84af0366)) (q (w 0x2bfc69483791bba 0x4e4721804b028e 0xe401a8371104e 0x5bc5134481803a) (w 0x1cf432f863b0e96 0x12c0a384810df2 0xde409c8e43060e 0xd4413801d06e2))))))) (q (q (q (q (q (q (w 0xe4c1af8e628097 0x35e20a3c9af0272 0x51c17f8b0d1742 0x4e41bc804b135e) (w 0xd44138039003a 0x37b4634404b86e2 0x257c28741478df2 0xec44bc4481872e)) (q (w 0x16840e584ed1752 0x1ba459586ea8397 0x305a257c6f10c4a 0xeda25cc36118a6) (w 0x3942af83fd13de 0xb640808c1d1076 0x11a446e8ace81cb 0x392c07284c98ff6))) (q (q (w 0xbfc42984af0972 0xc140e58aff060e 0x209c00e85a10902 0x18cc62b862e81cb) (w 0x39456a8d9704a6 0x168424083050396 0x51a072c827003a 0x214c072863b04a6)) (q (w 0x120418281cb15fe 0x396413801d0b42 0xd841ca824b18e5 0x1bcc3b18d790c6a) (w 0x120417f830501ca 0x39600e85a1104e 0xd7c60c809b05bd 0x29041c981030202)))) (q (q (q (w 0x51e4d78baf0396 0xe5c1af824b06a5 0x314a1a9c9af0726 0x315c58b448192ee) (w 0x35e43558c171886 0x51c1a982ff162a 0x16840728baf135e 0xd441383710096)) (q (w 0xcaa01ac039003a 0x39e2025c30504ca 0x12ac2818243030e 0x20ec02583a90072) (w 0xe601a801d038e 0x2c4c1c68bbf1ba9 0x15842d1835105ce 0xea401c80e5894a))) (q (q (w 0xd40e3883b0096 0x50c4364035803a 0x107c4ca80a3028a 0xde457f863904a6) (w 0x59c0c3818f0cf2 0x6cc60e40398e76 0x30c1298305046a 0x1d9c01c85230c72)) (q (w 0x1b14043876d0b4a 0x2ebc72c40a38e76 0xe41bc80a31b46 0x169425587670f46) (w 0x323a01cc6c50eda 0x63c33c8639024a 0x1bdc1b98167030e 0x743ba86c50072))))) (q (q (q (q (w 0x5bc0b040a3806a 0xc1c03e865d025e 0x1bdc1b98e430c72 0x28c3a487750072) (w 0x30e01a801d0d8a 0x50e097837302c1 0x19740a2c3071c21 0x1cec043814302d2)) (q (w 0x1d2437b8679195a 0x30c6d18e61006a 0x7401c81390146 0xe601a86c50eea) (w 0x2ebc05281cb0889 0x1bdc71a8639031e 0x1b143b685a10ece 0x7401c85a3006a))) (q (q (w 0x63c6d18baf1cc2 0x1d9c37b8e350c72 0x1b1401c85a10b46 0x150a01cc0350eda) (w 0x1d2403d8e7902ce 0x169441582430dee 0x71c60e84ab1836 0xe401a87290096)) (q (w 0x12c60e80e5003a 0xd43948039038e 0x37fc04e401d803a 0x740718d590b4a) (w 0xb842a88464806b 0x15ac57f816301d2 0x28e0748c868073 0x2960718dff104d)))) (q (q (q (w 0x3034216828d0cc1 0x367c43e894f0072 0x209c0b38dd301d2 0x2b0c241403981c6) (w 0xe417f8305071a 0x3564052818f030e 0x314201cc035003a 0xe437c863b00fa)) (q (w 0x209c0b38187031e 0xbfc5494039806a 0xe4c718894e814b 0x13ac400848305fe) (w 0xe400e87d916ce 0x31dc39e40c3806a 0x1f40438d5f0c76 0x397472a816101d2))) (q (q (w 0x1be433d865f024a 0x51400e80e30186 0x30e01c8035104e 0x3961c9835f1819) (w 0x39417f80e31b61 0x1f640618813006a 0x31b4296801d0072 0x30c40980e505fe)) (q (w 0xd441380390fb2 0x1f469c4035803a 0x63c33c80e30c72 0xe600e8167030e) (w 0x24d472c8e771865 0xe473580c38fb2 0x1d7c36287710a5a 0x2bfa01ac01d006a)))))) (q (q (q (q (q (w 0xe603d8bc5100e 0x2dba072c24b154d 0x4e656d816301d2 0x74071818f00cd) (w 0x2b24216891a80cf 0x32246e68143878e 0x1694255803500ce 0x38c04e8187003a)) (q (w 0x2f6437a4067803a 0x50c64441478cee 0x38dc46841438956 0x32440e5c3c7085a) (w 0x160463a852f0286 0x38c0c78039028e 0x209c0b3801d006a 0x34ea033c18700ce))) (q (q (w 0x61c0c780e30072 0xd40b380670d8a 0x2a8458b4067803a 0x38c09c82ff1aee) (w 0xd044ea80388273 0x30440b48a2d0272 0x1aac58b847f028a 0x24d471e8b0d1aee)) (q (w 0x23b40a341399be6 0x4e40a28039122a 0x8a4432414781c6 0x10fc1cb89170a7e) (w 0x8a64ea827b087a 0x72c581891502c1 0xe40a3852f0286 0x37cc09c81450452)))) (q (q (q (w 0x7401a806701c6 0x50e5e2849a8273 0x310a0a3c0e31795 0x1aac0a3852f0faa) (w 0x4e440980a5161a 0x7401a80671be6 0x5141148e0c8273 0x30ca061c01d0186)) (q (w 0x4e40618813014a 0x37cc03380e3013a 0x21ea01ac01d006a 0x1502033c1ad060a) (w 0x314444f8bc5071a 0x374c0748b4918e2 0x38c0c781671b12 0x209c2d0801d00ce))) (q (q (w 0x30e0c380350b46 0x314403e815b1c11 0x394c6c48dd318e2 0x21920a3c9150273) (w 0x10fc1cb853f044e 0x5140a389d504f6 0x168406180e3104e 0x51e01a801d0b46)) (q (w 0xe54125814318a5 0x740978c490682 0x2c5460b8b1703e6 0x1f640a38813014a) (w 0x16842d188270186 0xa82061c01d006a 0x59c413818f0072 0xa820a3c18701c6))))) (q (q (q (q (w 0x5141148039122a 0x51c41385a11c06 0x1204624414581c6 0x2c5c0a1812f03e6) (w 0x204c0528b15182e 0x380c4138147028a 0xd42d080c30b46 0x149c3994035803a)) (q (w 0x2b9c19a8c448187 0xd41368c150712 0x24d46124143803a 0xd4116801d0286) (w 0x51673987608287 0x334417f807b1101 0x2b0c27f8b1d048a 0x19c42480e30b4e))) (q (q (w 0x50c00e803504da 0xc1417a414782ce 0x144c6eb8b1c8397 0x72c42481470b4e) (w 0x7401a826d0286 0x51c5218c24828f 0x8b40a181cb1092 0x50e00e803504da)) (q (w 0xedc0a3c44708c9 0x1fec5a485410f82 0x2ac428a8bf705b2 0x168c73f8b3b060a) (w 0x9b411681430b42 0x25a0a1c01d006a 0x72e60d8ac915ca 0x67404b844d1455)))) (q (q (q (w 0xe5405681cb16a6 0x2c7470c821b0a7e 0x2efc025832b05fe 0x71c121883b048e) (w 0x7401a826d0286 0xe8c04a8418803b 0xd600683a10026 0x1bba025c9a5129d)) (q (w 0x18f20a1c6f30a3e 0xe5a0e5c61b1b1a 0x4a4245422984ca 0xd461498b628543) (w 0x31021a9c0e91c35 0x147c3af437183f6 0x6ec5df44458eda 0x120e0448c968903))) (q (q (w 0x1e6a257c35d067d 0x1b8a25cc2930202 0x215226ac37306da 0x9145c284150446) (w 0x135e10383e90122 0x13de304851f0bf5 0x26322a5c0db0239 0x1cba2a8c2e701a6)) (q (w 0x28c22c8c6e90f12 0x4042ed45ab8116 0x1c0427886fe8bd7 0x21fc62444f18e0a) (w 0x18362d18d588bfb 0x304a310c45b02ad 0x1e233ec44f0766 0x149438240798846)))))))) (q (q (q (q (q (q (q (w 0x18c51446a38e06 0x1af60448a768d77 0x1c0c384861f0e09 0x1b1e3c486e28d8b) (w 0x120233ec67d08c9 0xfdc459448184d2 0x1d3e4cf84130762 0x90a2d8c3470b61)) (q (w 0x1ba23cfc2690376 0x25823d0c6ef0a56 0x30c3ac47b981a6 0x1f0e44184128187) (w 0x30c292852b0e69 0x1f1620783ea8187 0x1cba2d5c4310b55 0xf24247c48d091e))) (q (q (w 0x2bb2403c10308d2 0x7143024855905a 0x9240f183708c0b 0x12343a04371848e) (w 0x21a6246874a90b3 0x2e1243dc10314bd 0x123434948818a36 0x2e9c5b2896e913f)) (q (w 0x1d12456c187175a 0x38d431748d7891a 0x12343a186b90dd6 0x240e09e841291db) (w 0x1baa496c05d082d 0x2156128848d10aa 0x240e223845f1205 0x240a476c18f11d9)))) (q (q (q (w 0x240e22f8013125a 0x215647688551145 0x4c223813d1205 0x22c47681909207) (w 0x1a9a497c48f0122 0x159c16d824910aa 0x24bc200848908ae 0x126c1df816714d6)) (q (w 0x3fc35d84610926 0x240c2d085a30026 0x123c4038101113e 0x30c43f5801090ab) (w 0x15e614785788fd7 0x24be476884f0fd5 0x3102498c5751195 0x2efc12281bb03fa))) (q (q (w 0x228c3ca824b0eee 0x1dda497c167125e 0x228c3ca824b177e 0x159c16d82d70fc2) (w 0x125c2428457122a 0x15e4498883f125e 0x109c09e84610822 0x12b44818855085e)) (q (w 0x235c60485a30b42 0x3fc247889f0026 0x4f22bcc8070202 0xf9c5334777828e) (w 0x111c2b183b70f36 0x28cc44f84650ff6 0x22943fd88070eee 0x1d1a2bcc48f0af2))))) (q (q (q (q (w 0x12343a14855891a 0x24be246862e9207 0x16b24afc4d11735 0xe8c20945ad8b76) (w 0xe8423049618742 0x5c44f496d874a 0x251460649758026 0x2e1428d81af0356)) (q (w 0xfa426b84190f16 0x201c2e085bb0b4e 0x1084217885909a2 0x15ac24788d70926) (w 0x146e2bc885510d2 0x135c28d845f15a5 0x227c4ae89030b4a 0x4f442c84430892))) (q (q (w 0x201c4ba848f0926 0x15e442a88690ad6 0x235c129892e8a37 0x61c4a28256925f) (w 0x1a9c49787951146 0x17142dd85a709ae 0x10bc42c84d10b82 0x125c0b3848f0926)) (q (w 0x227c42a88690ad6 0x3fc60488070202 0x15e446b851b08ca 0x1694488890284af) (w 0x146c23083b904ae 0x13442bc88550b82 0x2e1212bc85911ae 0x1f2c4aa8551047e)))) (q (q (q (w 0x243c20a83b70202 0x146e2d28a4908a2 0xfa45c285090b59 0x1194080889f0d76) (w 0x270c481856b0a36 0x25d412b886908fa 0x235c42a8a25100e 0x4222d6c579091e)) (q (w 0x1a9c6388a2d0692 0x3fc44f891509ae 0x114424284650202 0x16942d6842f027a) (w 0x11f443489c31206 0x17242dd84d104ae 0x215446b88590b82 0x201c4ba8579091e))) (q (q (w 0x95e20e88a28213 0x135c17483090d4e 0x15ec46b85a71c2a 0x227c22b849702ce) (w 0xf5422984650202 0x15e42478a251196 0x16b64038109107e 0x804037813700c9)) (q (w 0x287c5d680110322 0x240c2508997099e 0x104444f85ad0b4a 0x40407f83b9081a) (w 0x125c2328461085e 0x115c229857b0926 0x42441f88cb07aa 0x123c46b8855144a)))))) (q (q (q (q (q (w 0x15e440385c110b2 0x15e650d84408213 0xefc45983ff0d2d 0x2ac3c545ad8e9e) (w 0x55c0c846978a7e 0x1e5613a8dd08f17 0x227c3e5c08b0022 0x3fc47d83030322)) (q (w 0x11942ce89910202 0x267c244845108ae 0x138c53584e50faa 0x201c4ba889b1216) (w 0xc3c4fc490f885a 0x340c2ac89dc9223 0x10c48881911322 0x255420a853f0156))) (q (q (w 0x29ac48783b50c32 0x16b448584e509c6 0x1f544038975085a 0x20fa487c1091136) (w 0x122422b89911372 0x64428385090a22 0x227c2d586bb07d2 0x146c232810101fe)) (q (w 0x12a4512885514d6 0x226c23e890f0b42 0x16ec4ba88690faa 0x426084842d100e) (w 0x123a156c2ad05c5 0x238437441098212 0x2b22171c72f0cda 0xf1c5258aab0342)))) (q (q (q (w 0xe8c28dc05d0343 0x201c3f183c7082e 0x35c4171490f8212 0x244655b86ea85c7) (w 0x123a487c90f091d 0x2f824a2c90f085a 0x37142ce495d82ce 0x2b024bbc9810f46)) (q (w 0x20fc2ce899105d2 0x1a9c497854d0ad6 0x127c255850114fa 0x11a4221816712ee) (w 0x26046fe81a1092e 0xf1c4ba885510d2 0x201c2e085c90b76 0x123c2178109128a))) (q (q (w 0x110c4e6492f921e 0x292c5948980928b 0x24be497848f0212 0x201c4ba89b10279) (w 0x24bc487848f0212 0x201e4b28ae28213 0x1aba487c18d1145 0x123436946af81de)) (q (w 0x1e940d0448d8212 0x1e8c3f183a707d2 0x1e8c4a28980925f 0x251624788550b82) (w 0xbbc176890f1811 0x25de2c9890f891a 0x13442e085bb092e 0x21a42b5894510b2))))) (q (q (q (q (w 0x10b446b883f10aa 0x4124a2c48f0926 0x1674016897d8222 0x37f45258ac908d2) (w 0x25fe2478109078e 0x6cc0da83710d4d 0xba447185a7091a 0x10444cb84cf0b3e)) (q (w 0x119423080e90772 0x232c25084530af6 0x240c255897f10b2 0x286c24688550b82) (w 0x123c4b6813d11ae 0x9c28088a891c7 0x11a42ce8111020a 0xf1c6fe8a4b12fe))) (q (q (w 0x2332280c48f0212 0x2f2435388cd836a 0x123424784cf0b2e 0x2b34246497f90b2) (w 0x348c620499790b2 0x265c3538a7f03fe 0x4244bf859f05d2 0x3a41dc8411081a)) (q (w 0x15ec2328461127e 0x238c28088cb08a6 0x125c44d896d027a 0x123c4a284931436) (w 0x238e00689748a03 0x1f8c4bc83e70341 0x164c1418c3a928b 0x17042e485bb059e)))) (q (q (q (w 0x25d4487849692eb 0x12b4498883f09a2 0x111c074898110b2 0x109c09e877711ae) (w 0x12342478493085a 0x6824bac50111c6 0x25fe3d287e307d2 0x140628085a112e9)) (q (w 0x16b43f183f512f1 0x16b62478501085a 0x240c2d689c311ad 0x21a442a883f08fa) (w 0x25fc45d49758a02 0x15ac23e85bb085a 0x20fc28088e310d2 0x25dc24d48bb891e))) (q (q (w 0x21a42b585c10b76 0x24bc46b885909a2 0x28944ba88bb107e 0x39ea497c855091e) (w 0xbb460488a317de 0x228e24682e905de 0x260442c84d10b26 0x4f445f845108b2)) (q (w 0x24bc2108491085e 0x15ac4ba88bb11ae 0x17042dd8a2510d2 0x20fc471848f0a02) (w 0x16ec2c948bb90aa 0x23b412b492f8b82 0x95e48781670d4e 0x11342328ab30acd))))))) (q (q (q (q (q (q (w 0x168c12b881d113e 0x24bc2b484ad0212 0x251442c84d1121e 0x16b446b848f1176) (w 0x123c3d2883f11c6 0x228c16742578936 0x260425685670506 0x111c22c845701d2)) (q (w 0x109c09e8777117e 0x95c2108491085e 0x123c28085c10b92 0x22ec41f88e3091a) (w 0x17042e288c684af 0x168445d42cf891a 0xc542a5425784ae 0x9b4021819101f2))) (q (q (w 0x227c29f801504de 0x42441e881d11ea 0x238c53585010936 0x1a9c12b848f0f4a) (w 0x128427282cf09a3 0x133c481885910aa 0x25142808a05152e 0x123c47182570f4a)) (q (w 0x165446542cf8212 0x251428082cf0a97 0x123c47182570f4a 0xee446684d0859f) (w 0x216424683f511a2 0x242c54b84cf09ca 0x95c3d289450a02 0x1346084848f11c6)))) (q (q (q (w 0x42422384571479 0x232a2cac2570a02 0xedc26888d70ef2 0x251425682cf0b2a) (w 0x123c23e85bb0f4a 0x1404471886904ae 0x1aec10442cf9206 0xfd41ff85a50a0e)) (q (w 0x115c2bf83b7035e 0x105434b85068413 0x3172268c3f507fe 0xedc22884610772) (w 0x12342e286a709a2 0x12a442c87a50936 0x133c24782cf12fe 0x14044718257140a))) (q (q (w 0xffc098853e891b 0x2a1412143f587ea 0x9bc50c43ff84da 0xffc0c8831f011e) (w 0x4440828c4d001e 0x114422b84650b3a 0x139424683f5076e 0x126c0848a05152e)) (q (w 0x238c4bf8a6b0a02 0x95c24782cf0f4a 0xf521fac2cf0b42 0xfd446584570b42) (w 0x123c28082cf12fe 0x2d92167c25711c6 0x1e9408243f58302 0x289452c88a507ea))))) (q (q (q (q (w 0x1404084849b059e 0x26044654109891e 0x109c09e845108ae 0x4241fac42d059f) (w 0x140424788e304ae 0x188c55b86c88213 0x314a12bc6db0dc2 0xf1423143ff80f6)) (q (w 0xf740f28040878b 0x298c1c241e58a82 0x123e6868598891b 0x111c2ce87c90acd) (w 0x287447244d18aea 0x16564b08a388a03 0x131c2d6c1dd168d 0x252a2ddcc5509b2))) (q (q (w 0x167a2e0c9ad088e 0x258c26c857b063e 0x115c2b345c592ce 0x29a424b45c988a2) (w 0x1a9e1018a7e8d2f 0x11823bcc3ed0831 0xc9443247c987a2 0x1be240ec397072a)) (q (w 0xdf41c2882d1016 0x20fe6c78c489017 0x27412886f31a6a 0x4243d6824b048a) (w 0x21562c286d88f5b 0x1b2a2e5c1090b95 0x185433c485990f2 0x1992434c7670eea)))) (q (q (q (w 0x21e637086d90c2a 0x227e2e985cd0edd 0x1da439e848b0e95 0x16642ab84609147) (w 0x202a45dc3d707a2 0x255429f880b8496 0x2efa463c49102ce 0x114423086131016)) (q (w 0x168c11688c70912 0x12442d0890b02ce 0x231e723874a9017 0x19a438282a10dfd) (w 0x1d8a466c6e30e02 0xdf246bcd190a42 0x38a43a1437d905a 0x238e08488a308ee))) (q (q (w 0xd4a472cbf31555 0x255445948ed8212 0x11442af8489099a 0x23b2481cb6508c2) (w 0x9ec36348ed82ce 0x1bac37b8c711116 0x14fc12588ed0d92 0x12f42e4848912aa)) (q (w 0x3a40178ab3079a 0x2394481816716ca 0x2c8440b84911216 0x1b1e08485a10b46) (w 0x183c2c285cd1241 0x1a4c3f486110fbe 0x255445989fd0d1e 0x119422684510912)))))) (q (q (q (q (q (w 0x14fa487cb650b42 0x25c055892f97ee 0x243c01786c710e6 0x23942d18b211206) (w 0x1b1e24885a11216 0x2c8462f837d1611 0x1b2444486ee86fb 0x25a1bec37d1b2a)) (q (w 0x98c13781911ade 0xe341be882710e6 0x14fc2ce824b05d2 0x12244a589550aae) (w 0x1b1c2e089bb09ca 0x168c2d0890b11ca 0x424248816716ca 0x1134476846486fb))) (q (q (w 0x168443988b10336 0x1eb444546c78b46 0x1eb6627887910d2 0x1eb4466818f0271) (w 0x11f436388170422 0x168c59081670b42 0x199a09cc10906fa 0x1ba437886f917ca)) (q (w 0x168c62882118dd6 0x11a23d6c1090b42 0x1eb2434c02b004e 0x1684108813900f6) (w 0x20fa09cc1670b46 0x205c6278ccf04a2 0x59c24788e510e6 0x228a3d6c82d1642)))) (q (q (q (w 0x1eb63d6883f918e 0x1c0438286010e19 0x386a43cc7070cd2 0x35c40b48a38212) (w 0x168c59081670d8e 0x1eb443c818f0212 0x314206bc5a30b42 0x1eb603d86c78212)) (q (w 0x199a06bc16701ae 0x1bac37486f11212 0xdf409c80d711cb 0x35e2d185a108fa) (w 0x202c6ba89951a55 0x2c846288aff104e 0x4240b38c4f0b46 0x7bc20084888273))) (q (q (w 0x2dc41becc4908a2 0x20b462781390316 0x82a09cc00f0b46 0x100429f821904da) (w 0x2dc4228848912aa 0x82e0078491031a 0x11f410581391199 0x59c3d685a30b42)) (q (w 0x11a44be859c8273 0x26ec4a583cd0aae 0x4e4108420b8b42 0x12445b285a10416) (w 0x35c00780070b46 0x119422188e28273 0x20b46278e1b01d2 0x82e2d081670212))))) (q (q (q (q (w 0x4244718477110d 0x23340c68b710886 0x3c2d1847d0416 0x11f441f85a1189e) (w 0x31643a5420b8b42 0x84223bc7690e7a 0x168406b81390416 0x184c17340d78b46)) (q (w 0x4e623284690ac6 0x18443478c590d25 0x22c4173420b8206 0x82c23287f30ac6) (w 0x4e2105ca330b42 0x4e6084816706a6 0x2e544c880ff0321 0xf34008855708d2))) (q (q (w 0x26ec2f484e51296 0x168448580070b82 0x168448581390922 0x35c105849116ca) (w 0x173c3b6413988fa 0xdf423242118b9a 0x1b1c03d8e1b01d2 0x42462785a3105a)) (q (w 0x424108801c86fb 0x26442ac88ac8ac7 0xdf443c85631b7e 0x11f40b3820b0b42) (w 0x168423e8139107e 0x168423e88e501ae 0xd4c23240d78b46 0x42406b8b5908a2)))) (q (q (q (w 0x5cc0b6861c8273 0xc4440082128417 0x2fbc2e48e7b097a 0x3e410588cd11aa) (w 0x168423e8139122a 0x237445f84590b46 0x114423084651296 0x2d645b2849b087e)) (q (w 0x173c39b413981ae 0x235c4cd42e385c6 0x424336866f0ce6 0x194428588e086a7) (w 0xdf60b48e570cae 0x1ec0438a65104d 0x130c17181650212 0xdf407c88d50b92))) (q (q (w 0x8441a9816d10f2 0xee407488a31642 0x4242d08c4f0b46 0x134406685c885c7) (w 0x11842d18599097a 0x20fa1a9c45108ca 0x11f409c844105c6 0x126c20d88dd0b42)) (q (w 0x252c1a9846108ca 0x2d645cc8b6508a2 0x386c472413981ae 0x245408485a10b46) (w 0x122c33942e3887e 0x313c1be866d0cde 0x228c7438e570b9e 0x239409c80ff05c6))))))))) (q (q (q (q (q (q (q (q (w 0x2d64228846501d2 0x168423e80d70936 0x374c40b40d78b46 0x22c401388730273) (w 0xb8e2268105000e 0xf4c56f846101d2 0x6040c2890b14d2 0x35c2d081670922)) (q (w 0x33fc08485a31642 0xdfa1a9c0d7090a 0x1cdc31686ff1aea 0x58c03f862e86fb) (w 0xdf41bfc1090f12 0xc7c5c3813886fb 0xf4c2cf85990aee 0x4242d18b210b42))) (q (q (w 0x4e417184608273 0x2c840748a6906fa 0x61c0c281810b46 0x16841a9816701ae) (w 0x2af412b41398212 0x1c0212bc211068e 0x42412b84f1025e 0x16641e98a6884af)) (q (w 0x11a4221855704ae 0x6040c2813908ca 0x35c2d08167030e 0x4e61a985a31642) (w 0x95e084837f0b21 0x1d12171c10912a5 0x1ecc171874317da 0x1184221855f098a)))) (q (q (q (w 0x16841eb83d11176 0x29a408485a31642 0x35c23e81390936 0x1fc31d413986a6) (w 0x1d2c1f0890486a7 0x11f409c87690e7a 0x248209cc1090b42 0x61c271858b100a)) (q (w 0x262c3ed890b0dde 0x1bc4374848511b2 0x24921beca690df2 0x1b8c323862501de) (w 0x59c0c38181030a 0x1614490437f8212 0xdfc24d88bb0dee 0x29a41be86f30b9e))) (q (q (w 0x1bac37486f10df2 0x168459081390d92 0x95a09cc0d70b46 0x242c5348adf01d2) (w 0xdcc0b38491030a 0xdf624288d90936 0x1194261c44305c5 0x1c02268c90101d2)) (q (w 0x13443178745156e 0x59c0c3818509a3 0x168c06b837d08fa 0xb8c72744f18b42) (w 0x3fc2b1844309a2 0xf443e088bb08c2 0x13c424d8b7d0882 0x4e4243848508fa))))) (q (q (q (q (w 0x16842d180d706fa 0xdf62d0847d08ee 0x2b7c26a8ca50c49 0x242c0b38187030a) (w 0x29a424288d90fb6 0x26f431244778212 0x13460848527030a 0x135449084c51b9d)) (q (w 0x22ec23085630abe 0x134424d83d707a2 0xf8423b86f30b9e 0x1ba437886f914d2) (w 0x35c09c837d0dd6 0x4ca06bc5a30b42 0xd7c67341338212 0xdf60b6866e8273))) (q (q (w 0x11de33481690c91 0x31e2268c1710c79 0x21543b344d58212 0x157e0b886fc89e3) (w 0xfc206bc96d01ad 0x3bc48045918886 0x1eb62bb89668f13 0x2daa3f9cc9f0a7d)) (q (w 0x149c382480b84f2 0x149c39748178dfe 0x71c497483f8e86 0xfe434f485584de) (w 0x1bfc29587028d3f 0x1cbc2958740910f 0x22ee2c586d2915b 0x1c0a466c4e5143d)))) (q (q (q (w 0x1cd2471c70b0b06 0x126a46bcd1911ae 0x42464248e58876 0x24164ca86389207) (w 0x1d663ac858b0db1 0x18c234dc0cd0d35 0xc3c461490984ba 0x173c2e887069187)) (q (w 0x24860c3849a921f 0x1b6a4a2c0ef0cc9 0x2daa4a9c75b0b16 0x18ea467c319119e) (w 0x227c3ba4955985a 0x13460b684d092c7 0x1d02114c3170451 0x162c37048bb9176))) (q (q (w 0x1bfc0b9862c92eb 0xca467b882692ef 0x255c55d48278212 0x57e084815e92af) (w 0x25e606c80f90231 0x57a0cbc19708d1 0x42447f497d81d2 0x25fe0b5801891ff)) (q (w 0x18f2472c18f11c9 0x17543864945928a 0x11da2eac8050eea 0x342c39e447789a2) (w 0x19ec0b6870c89a3 0x265e17d8650900b 0x2512108c21112c5 0x174438049639542)))))) (q (q (q (q (q (w 0x361c313499b8e96 0x35c45f387369343 0x18c40da8622934b 0x129e2538b70936f) (w 0x27f226ec1ab09b9 0x72453a49b996fe 0x5860848160937b 0x33fa23ac10908e9)) (q (w 0x35c427a49bf830e 0x13d646b873d0e6a 0x13824e1c07b02c1 0x72426644e1837e) (w 0x4d434743cb8796 0x2c1c38649cd826e 0x80c0ce490f921e 0x275603f8624939f))) (q (q (w 0x5824b5c10912d5 0x42449249dd810e 0x1f1e08487c6924b 0x59c24d843f0415) (w 0x252c52e8b9c93bf 0x16243b849ef81ae 0x160436f49f18b0a 0x1d9a4fcc9f10dba)) (q (w 0x1da250cc73b0a4e 0x29a250fc73d0a4e 0x1ec6604a279402 0xe140b182d10496) (w 0x4040ce4a298212 0x58a515c2e7169e 0x4240ae41638212 0x596084816482bb)))) (q (q (q (w 0x11ea23cc10908f1 0x424203447b8212 0x10260848408880f 0x1e62202c1090809) (w 0x4244cc47998212 0x28c60848bca9333 0x29b2489c1091225 0x42404e4a378212)) (q (w 0x1ede08487b6813b 0x187a51ec10917d9 0x42466e461f8212 0x290e0848c989483) (w 0x34424c3c109130d 0x4246414a478212 0x248e084892294cb 0x1e72303c1090c0d))) (q (q (w 0x4246ee479d8212 0x29b60848c9094cf 0x374a4f9c10913e5 0x42472e4a758212) (w 0x2a4e0848c2494ef 0x36ea4e4c1091391 0x42400e4a978212 0x1b1608486c4803b)) (q (w 0x36ba55ec1091b51 0x9c58c41098212 0x2b0e29285ca9583 0x272565c3df08f1) (w 0x355c20a4acd907a 0x1f540b381271596 0x19dc23e842d0b7a 0x124c392874714d2))))) (q (q (q (q (w 0x17443b94acf885a 0x28245674ad38e12 0x282450389ee959f 0x2b5656787250926) (w 0x202c40981391619 0x61c569413995a6 0x91404e41398272 0x432569c07b0102)) (q (w 0xc4c4e5410d89ca 0x16f46ce874695bb 0x4e433b843f0c6e 0x4940b0413995aa) (w 0x18dc03f813895c7 0x2b3c39c8ad5087e 0xc6c4a184968273 0x17443654acf831a))) (q (q (w 0x17443814ad58dc2 0xa3c04d4aed8ec2 0x1cb42e886fc960f 0x2c4e1f089aa961f) (w 0x174439e80810c75 0x265400c4b199a5e 0x1b9c0b3818f025e 0x1c442d184970e2a)) (q (w 0x2e440068013002e 0x236258dc89b0b7a 0x1bfa58dcb1b161e 0x124a594c73d0ba2) (w 0x16f40af4b1b9636 0x2cde0b786269657 0xecc1d7889b0b81 0x1da258dc1391636)))) (q (q (q (w 0x4a46244b3b8ba2 0x168c37c8ded105a 0x266c09c81410b42 0xefc0f24b438ba2) (w 0x29a40c2818109c6 0x2344524846083cb 0x2dce0938aca96a7 0x1e940f2867b08fa)) (q (w 0x266c09c80d70936 0x2e562e88b1b161e 0x6443ef80f91475 0x2e5420a8ba30122) (w 0x174433d8b43013a 0x126c3d281e50b7a 0x2c6c587813901ae 0x59c2de8aa09687))) (q (q (w 0x126c20a807b0cd2 0x7945a1866916e6 0x4e406b849b0f4a 0x266c5878b1b08fa) (w 0x10b42e088d883cb 0x2c3c09c81e50872 0x1706074816283cb 0x271a5a1c5d10c75)) (q (w 0xecc1d883ab137e 0x16f40b149bf8872 0x2dce0c38812938f 0x2dc24dfc9bf03c9) (w 0xedc69688dd031a 0x2c00a80110362 0x79466389bf021a 0x4e42ce85570aea))))))) (q (q (q (q (q (q (w 0x1a7c41983968aaf 0x16742ba855704e6 0x155e09c8b1b03ca 0x114425684a70acd) (w 0x124424489bb0aea 0xc2418d85a1030e 0x794139869f0aae 0x35a248cb1b0272)) (q (w 0x4e458d84910faa 0x2d641c6869e8923 0x6c42e48a69076e 0x155c24882130136) (w 0x79466389bf021a 0x366209cc1391636 0x303c4a744918d8e 0xa40e844a79a92))) (q (q (w 0x253c1578c0c8aaf 0x20ce1848dd91322 0x25c4dfc00f16e1 0x114c12182450392) (w 0x2b744b38a151c32 0x35542a08b4b087e 0x13645e68b89197e 0x2e560fd85a69637)) (q (w 0x2e546318b511a2d 0x2c6c0e88029048a 0xc4c68b4b51968e 0x90c5ca8b1d041e) (w 0x2d465a38b51177e 0xe5c0c38d7306c9 0x15145a882051006 0xc4c58e4b958272)))) (q (q (q (w 0x4340e84b998632 0x2e5412182450052 0x912014cb1b1732 0x14f45cac24319aa) (w 0x2d44014851303fe 0xa609c85451636 0x3c56781050cf9 0x10b421983eb000e)) (q (w 0x144c29f8b89170a 0x2c9a1f5c1390a8a 0x8ac039800f00a6 0x10cc2d381af06ae) (w 0xfac5b9853f087e 0x252a029c1390a8a 0x24e44608453075e 0x4e42a2842d0a66))) (q (q (w 0x8ae1f086d880e7 0x124c4e2896d14b9 0xfb249cc545079a 0x2d6a4dfc415137e) (w 0x26fc232809500b2 0x226c2ca85a708a2 0x2f3c09c85451272 0x6f459385a68b2b)) (q (w 0x63c03985950012 0x14c28a8227072a 0x2dcc1f584ab18aa 0x4e42a281af0356) (w 0x124a029c029153a 0x11fc3db407386de 0x57c4808c64837b 0xc242ae899086df))))) (q (q (q (q (w 0x29244018aa287d7 0x1404004800f13de 0x114c22788d91722 0x6342cf859d09b2) (w 0x1406504896d031e 0x25b45c8869f0911 0x2bfc2a18c708abb 0x114444d8029013a)) (q (w 0xfac280838d0aba 0x61c0b385bd08ca 0xfae09c8545031e 0x274638812f1655) (w 0x26442cc85390052 0x113c22884530926 0x61c0b385bd019e 0x3a409c8545031e))) (q (q (w 0x140c029493987d6 0xad42558213071a 0x37644b38c550b3e 0x43450483cd09b2) (w 0x4e42a2893f08c2 0xf3423049bf845a 0xc242f28db3038e 0x9b45bf8a9d0052)) (q (w 0x15142de89bf013a 0x26fe49c83eb0272 0xa42ae84571321 0x14a551c89b04da) (w 0x167400a838d150a 0xfb41db820915ba 0x3c04a84150c32 0x4345518833020a)))) (q (q (q (w 0xfac0c7818d127e 0x61c5b289611272 0x10b444d8a070952 0x14e09c8545137e) (w 0xae455184b11295 0x37644c888331006 0x1514504810d0612 0x290436942098272)) (q (w 0x19bc32886eb0412 0x6340c380530e2a 0x6d4014809c80a7 0x1404174838d05a2) (w 0x16f42db87411296 0x4e42a28a0912da 0x63432886d301de 0x12ac5a885ba8413))) (q (q (w 0x13642cf85a5071a 0x1514029820907d7 0x1f40b142098272 0x824551809d07db) (w 0x194431786d301de 0x6340c381670b7a 0x8345b84209831e 0x140456d807308ca)) (q (w 0x38642ca4073831a 0xe341c488b50d3e 0x226c2d280730626 0x61c21687a51546) (w 0xfac504810d031e 0x1ce09c854500a6 0x27457f8963138d 0x252c280838d0052)))))) (q (q (q (q (q (w 0x16f41f5820900e6 0x63c0c6818702ce 0x1514504896d00a6 0x340c68b40298272) (w 0x37645d68d1b1c0a 0x14c08680290612 0x35e42e786aa8053 0x82618c831300e7)) (q (w 0x1cda1c4c5cf0ee5 0x49c3a343eb9246 0x22a404581a08953 0x196c5eb86f48a03) (w 0x5946cf816f025e 0x94c11a82cb02c6 0x73426584d90ed6 0x1d1c2df85c30d86))) (q (q (w 0x18dc454807b078e 0x27c415f8c5b0a02 0x29f40d041cd8e4a 0x27c45e68725039a) (w 0x21a415f8c5b078e 0x73615f8c5b1152 0x105c26683f315e9 0xf1c52f8027005a)) (q (w 0x140600382bf18b6 0x170c2db8cb51365 0x12ac562805d00c6 0x6841f489f11bfa) (w 0x316c1e385010e4a 0x54433b4595857e 0x1842ca816702da 0x140439281a100ae)))) (q (q (q (w 0x271422a8a251492 0xafc62d8981078e 0x20ce39281a08b2b 0x2b145cf8add0fd5) (w 0xf9c02e84ab076e 0x1c24512883307d2 0x27c439285010b2a 0x140615f8c5b078e)) (q (w 0x3a453241cd839a 0x18dc0e6870908d2 0xf1c53e808b0d86 0xafc62d85011152) (w 0x165643481a0839b 0x1c9428088a9039a 0x1c220e6c2bf18b6 0x140612582511406))) (q (q (w 0x19da3f5c2b91b01 0xb0c20e48339c5e 0xb2c3fe42c384a2 0x18dc12982cb846a) (w 0x1ce404385bf0b86 0x170c1654939839a 0x62428080870b7e 0x1dac0e687391272)) (q (w 0xafc62d831b1aa6 0x9c43f542cb93e2 0x316c5e68a030726 0x27c418d859d057e) (w 0x59c28782cb02ce 0x354c5e6822d0596 0xafc62d89f10636 0xe4c12f87ea8597))))) (q (q (q (q (w 0xafc62d8bcd1406 0x6344f8831b0b3a 0xb2e2e182cb013a 0x9741c282c51245) (w 0x1ce42e185b70c6e 0x59c1658709039a 0xafc62d8d530ed6 0x244a280c18b13e2)) (q (w 0x16dc33b8831199a 0x2c923f5c6f50b86 0x351437a835d03f6 0xafc2e189950246) (w 0x18dc0e6873900fe 0x1dca0bec16702fa 0x1c24418c5c310ae 0x36040be86770596))) (q (q (w 0x140417483150222 0xafc62d8a4f02ce 0x21dc5c4417d93e2 0xba42558d810a26) (w 0x259c6a98c55056a 0x5f436182c30ed6 0x316c2e185b7149e 0x27c40e68739057e)) (q (w 0x5f60b382cb0e12 0x1322085c10b0811 0xad425844c988a2 0x922280c9671aa6) (w 0x17fc1018bf30112 0x128c3f5809d08c2 0xedc53482c308a2 0x286c45f85790ed6)))) (q (q (q (w 0x126c46e8a05140e 0x316c2e18725092e 0x27c40e68739057e 0x5f60be82cb0e12) (w 0x5cc0b688330c6d 0x1c94165870902fa 0xb0e3928a2682fb 0x125c0c289230c6d)) (q (w 0xafc62d85c30586 0x5c407781cd0e72 0x31ea165c17d0cb6 0x19dc2db8773069e) (w 0xb2e0be865b0596 0x58a3f5c2b5063d 0x24e603f887782de 0x3bc0e687390b86))) (q (q (w 0x322a4b1c17d0cb6 0x144c2558c551a2a 0x2b746c08e191a1e 0x10f45c48437076e) (w 0x258c31b827b13da 0x27c439284d9021a 0x25aa086c2bf18b6 0x10f63a38437824e)) (q (w 0xedc2fb89638cee 0x5f432d81cd0e4a 0x10d41658709021a 0x4364f886371436) (w 0x2e648b80b9126d 0x2b742ce8a1d071d 0x2e46108d810626 0x316c4f88bcd02fa)))))))) (q (q (q (q (q (q (w 0x239c2ce40b9857e 0x9c46c0831315ba 0x316c4f88bcd0172 0x63c3848637057e) (w 0x18dc1658709021a 0x73439c85c31272 0x2e60be865b01de 0x13642d285ad16f5)) (q (w 0x9d44f28636821b 0x12ac2898b890496 0xc3c586865b1326 0x140438482e9056a) (w 0x37642cf8967119a 0x2e436e85c30b6e 0x16fc3de417d89b2 0x16943b241cd80fe))) (q (q (w 0x1fc2a186f5039a 0x297424b874702ce 0x10fc46c87390c6e 0x2824392841b085a) (w 0x25f4232417d82fa 0x19dc3a381270b22 0x5f424d8a6b02ce 0x170c39287731412)) (q (w 0x6b40f68d2682fb 0x16742cf84e908a6 0xc3c00788a508ca 0x21a40c8809501fe) (w 0x9d651283d4839b 0xb2e2ff8101108e 0x5f405c86dd0116 0x2f1c2f2438f90d2)))) (q (q (q (w 0x13a44b7843583ce 0x383c5128bad0612 0xb2a0e6c1cd1322 0x1b741c781cd0122) (w 0x736434817d0172 0x64409e84531321 0x17404580ff0fc6 0xf1c4c0859508d2)) (q (w 0x2e436e8725039a 0x37f44c88190839b 0x2b5c20b80ff085e 0x73405c86dd078e) (w 0x25c421a8596839b 0x10340c88309175a 0x114c232846101fe 0x109c09e88cb0af6))) (q (q (w 0x5f405c86dd0e4a 0x28942a542cb839a 0x10bc165438f8926 0x7360be81cd071e) (w 0x2c32165c12302bd 0x80c03288970442 0x1bd403e809d1086 0x1d1c165899d02c6)) (q (w 0x404208840d0bfe 0x301c232846101d2 0x4f4465857b08a6 0x1b742e18725084e) (w 0x60432d81670172 0xb2e0be81850c6e 0xe3e3928a2514d5 0x4f416589b51301))))) (q (q (q (q (w 0x1c2431b825d071e 0x59c0e68187030a 0x1dac2e185b70e4a 0xb3c24d41cd82fa) (w 0x5f439281cd092e 0xb2e195809c839b 0xb2a1c7c2e90496 0x1b0a165c24b04a6)) (q (w 0xcac72d8db3154e 0x16fc2e187250bca 0x103605c86dd0612 0x1dca21ac07b02c5) (w 0xe022c8c677069e 0xe3e1c18b01071e 0x20ac2cbc07b0f31 0x125c16186768b5b))) (q (q (w 0x19da434c16702da 0x125c3b982c30fa6 0x5f43b582510b6e 0x13c11947d390d2) (w 0x11a42ef83b90816 0x1e6407480ed01d6 0x239e04385bf0b86 0x239c32d818b1b3d)) (q (w 0x1ce435087230586 0x5f43b58251039a 0x12cc05c858f0b1a 0x47248bc7d310d2) (w 0x10c5d884c1055a 0xc3c0c5859f08d2 0x239c32d84db01fe 0x73439c86a10e46)))) (q (q (q (w 0x16340be876b04a2 0x28844e084b30b1e 0x1f4c43480b90dba 0xe0a156c9170926) (w 0xbdc2f081b9042e 0x17bc128838505e2 0x1f4c15681810cb6 0x1a843a9858d10d2)) (q (w 0x2e42df85c30b6e 0x12cc0be876b0b1e 0x85e07489228373 0x18dc1c282e91576) (w 0x1ce405c86dd0b6e 0x170c0dc809d039a 0x98401b884c855b 0xcac2ce82df0202))) (q (q (w 0x136e51081c71576 0x28ac2f0c10115d1 0x1c945df82430bfe 0x2c322f7c0b90dba) (w 0xab426d82610606 0x270451085ef0496 0x6e404e81c70e4a 0xab605c86dd0b86)) (q (w 0x136e1818bb70b39 0xcac26d82611619 0x196c31b830f149e 0x71c156817102e6) (w 0x170c39281b9013a 0x2c2a0dcc0b90dba 0x2aec19580e91272 0x1c2418485c30e4a)))))) (q (q (w 0x1032156c0b90dba 0x1c9404f82cb1b26 0x1b74184876b0b86 0x3202195c1ad0172) (w 0xe5c679824b0366 0xcac31b818f0c06 0xab436180870612 0x1b7438488110cb6)) (w 0x1ce40be81b90172 0x32b839a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(14,136352395354240),(20,1121528811319730305),(26,113812541128848),(27,842273747646120104),(28,1085494513453359119),(30,55616823422429918951276689),(37,8486331036855090684078),(41,9187564022332908642433),(51,8892199940522950074524),(57,1080962878159519873),(60,72845492303143909704466573),(76,113261375783055),(77,98968060395688),(78,11677450286),(81,83018429882400),(82,869295345544462493),(84,114910240563337),(91,435805674616520401644369838214),(92,133048893849655),(96,2312442300960211771139970346336296),(97,128658297176175),(107,16309264590),(113,16174817343),(114,6530899563708252807182),(132,62265435504166053983027222),(133,495439944777654286),(134,9187564043224166654121),(139,563013732679901276),(149,14942272563556993163270),(152,584378731421040985658298343599),(153,74960485185556821607710782),(156,136905371951218),(157,12483526811),(158,116562259992770),(161,1080990366889271354),(162,126457662636143),(163,16309198998),(172,544755279439118145865691332752),(174,17593931055118),(175,34087008157718),(176,34087008157710),(177,34087008124942),(178,34086605471758),(187,918844286824349742),(188,4722659249284238778385),(190,1121529364296425586),(203,108857758539808),(204,194621209362531),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,1040445326396309638),(209,14905419600110310195234),(210,873791246241448070),(211,873793445264703622),(212,873797843311214726),(216,107214464712872),(219,10846928735012546469894),(220,9187568546818760261697),(222,562999986703786013),(229,386283236751202113364898873368),(230,1121529362014724210),(231,1035923583082487942),(232,1035927981128999046),(237,98967590600871),(242,1121528811252359282),(250,58337570707452373815910567),(251,2150183021712667094620374800023562),(252,10994736881380184383498),(260,9187559518733214253185),(261,85771571175457),(262,6936818040514165268627),(263,1053944578930204810),(264,16644964481),(265,124806650757288),(267,680086978603253777),(276,869290946692645017),(277,8633895931661332865078),(279,4612095881731566329888),(299,62266542547501257612066838),(301,806213058883444765),(314,9187568551774012473551),(323,11289668611578937106450),(324,11289920813158069854226),(332,851282596369686674),(333,1089973376620331187),(334,1089971177462849682),(335,1089973376486105234),(336,3948017612972643278877),(342,5050919224110203038777583050686489),(347,6973698021710187667606),(353,1089998118249013362),(355,309520977762821076142776508458),(357,571986937841323036501860556817),(359,9187559534127987941570),(361,6161743979463571816470),(366,9187564022332975931565),(369,50583642456123),(378,8929061902373466005673),(382,869295894897729693),(400,1116998273120780440),(402,1116994424628682904),(405,9187568546822921052274),(406,32989308665882),(407,30409133081966396258690910418658131982),(408,4169459590705384341521),(417,4722659249284574347289),(424,102816686727315),(425,79173159346191),(435,113813212414112),(439,6862891406993763074070),(440,6899915548466227757198),(446,85767947296801),(447,6862913961276924706871),(452,133049564938353),(455,4685716994491857718273126477299744),(468,74962256293718160435437736),(470,1085496718383546573),(477,1089956881932107809),(478,1837524727892598790),(482,115462211027079),(485,127008761045127),(486,1035941177416278150),(490,9187568551774012473544),(497,269902967976462551764787347462),(501,72543149739873364091256849),(502,279249017567887377),(503,810742502202335366),(504,68725584314397),(506,1121517817277571266),(510,923341288442667156),(511,644073574545883183),(512,8154384220769223819403),(514,495439944778072134),(515,495439944778072078),(516,495439944778039310),(517,495439394686681102),(526,508942495779250208),(530,954878033860771985),(532,1085496166949920910),(533,1058448728514674830),(538,78619242397718),(539,50031470288921),(542,1089933785677668377),(546,1117024664419237999),(551,133055135768722),(566,869297544769167533),(567,114909703749777),(568,1089998116437098653),(570,50583642456138),(571,105563586494497),(572,50583642390554),(573,50033282596890),(576,1085468127255666827),(577,1058442681200550027),(581,481935743771074586),(582,614073271218727776875710906400),(583,9187523452546557943868),(584,837755296758890510),(593,14295441555),(595,41377130308686209539849217613772472488),(596,133048557608987),(597,16242262243),(598,15705358563),(599,6899884019420209848474),(600,134706416476340),(603,512568232257444774751155011622),(604,8486344547653704114310),(609,116004651491387),(612,1040453024118734998),(616,927827290380312637),(617,8929151952371149840465),(618,563014832191553595),(619,8855495627750747005067),(621,136901480063142),(622,1085496168560328873),(624,1121523314097250473),(632,1117021362663121002),(634,8855491110949664440362),(635,8855473063568490938479),(640,1121529364297343187),(646,355820107844632593),(647,72542670448848202592682128),(651,1080992567255072880),(653,8523328118790129049734),(673,50031738748942),(677,9187568551774012547272),(680,8929174493463661822102),(683,1035927981128999055),(686,132505379668124),(687,107215268880409),(689,1117024661936726141),(694,579403090846477021371664056348),(695,7121289990348647784615),(696,1491007),(697,4280162597888548397106),(700,75264561576121164908560528),(710,15053083661530871676982),(712,1089956879381569597),(714,1040445326396350602),(715,78619443724310),(717,75264524470952838343073969),(725,1085496716705276043),(726,69822218379299210175709206),(728,563013731270271035),(730,1103503418432487618),(733,75264524655623515695136942),(736,83017288908814),(738,616566985868164850988013240472),(740,1094498969097773234),(741,70376663924798),(746,16644571265),(748,2028404384168011861222355525255174),(749,842273746773524627),(750,14942159955973048975366),(751,15089733908562725388294),(752,12282388627),(754,1121502422705299632),(755,14462787851172166025270),(756,136905506611381),(757,102816619479187),(758,3285287),(759,73146506128820214080397426),(760,3219811),(761,8560329705972183711912),(763,131955691208861),(765,1035908187906162790),(766,614088988508968559886526275610),(767,1089951383434608754),(768,4612194984015260246045),(769,1121502422705299616),(770,70729798237272470224715911),(771,576527280139722814),(772,1080944184179867760),(773,702641815480746012),(774,136354878414967),(775,1116972981198831736),(776,1053922586415644778),(777,136355079839911),(778,4612167936026263920666),(779,111606604980283),(780,1679563),(783,576523981403512894),(784,74054823978158554413744268),(800,684627416971264024),(816,4908912639373555927299068930474130),(830,8929260072849483382918),(831,783706608773414958),(832,102816552321087),(834,837749804301860922),(836,864771402066083904),(837,74962293200719307437859016),(839,927821796849270862),(841,80273610948698),(843,109964183208093),(844,106115221594269),(845,102266997989527),(847,132505983885488),(849,1053968769527701568),(851,69520134529876093897367686),(853,98967590600828),(855,517946396499173401),(861,114363102224523),(862,1085463728873414795),(866,73148646198845037141819454),(867,85765866651662),(935,74962293200719307437891782),(940,1053968768856678506),(955,1094489622309257366),(956,8634008583782410600586),(957,131956832059503),(958,531485236149411907),(959,113813011112078),(960,544997684231815238),(961,131956831797359),(962,4058562945784431853585),(963,38688024583651682209234961),(964,409860005374984217),(965,4462605538603907146411177665495180),(966,1058459725644046478),(967,38689795484596856347164689),(968,1094503917638443206),(969,105565331505215),(970,72845455256518530608226440),(971,126456320278555),(972,35736275566606),(973,8486326530506415587462),(974,576525631073607742),(975,1085468127255675049),(976,1035941176476033082),(977,9150675063626660593871),(978,13960339591),(979,596758433233301061579059953696),(980,101167351095319),(981,12886392895),(982,1121529914053157045),(983,131957100691567),(984,409861654910861326),(985,136354878374007),(986,116009685147786),(987,414381199000559645),(988,116010826260627),(989,113812742217870),(990,4058765631409378418702),(991,34156212980577554080808998),(992,14027399318),(993,8892285520462017511618),(994,941364485930737802),(995,279253415614423054),(996,14094573769),(997,596749970715936040035852312712),(998,1044962122311065775),(999,9187564043226314105007),(1000,559606930624056423382736355374),(1002,16174932128),(1003,4722659249834732945440),(1004,1085473625350676640),(1005,16174882976),(1006,707150362641645626),(1007,80273610948732),(1008,7121280983149728497820),(1009,127007553347786),(1010,1080994216724144288),(1011,1121528811319910569),(1012,819735405792378934),(1013,9039769388963176186008),(1014,869290946961080477),(1015,1040432131183337622),(1016,1121502422705234089),(1017,72846488431801645016768544),(1018,869293696008290350),(1019,1080977173152391232),(1020,8670811988390934077609),(1021,1597590),(1022,355818458577109014),(1023,1117025761380720704),(1024,1085495066498539680),(1025,1085473625686343855),(1026,105563586265121),(1027,8929264587446643253417),(1028,1121502420356202632),(1029,1121528811319795872),(1030,127558852821199),(1031,828746454009012360),(1032,136902151168153),(1033,1085473624679514269),(1034,131951596937240),(1035,1053955575388168256),(1036,121508719665298),(1037,7674777888649368436870),(1038,614076597019353569527541760152),(1039,1044962120432017583),(1040,131956831969391),(1041,8154330176473512747144),(1042,4612194984015730270287),(1043,783676368243613728),(1044,12483674175),(1045,1040432130981970062),(1046,85766269542459),(1047,8486340029205837258813),(1048,73144402925220703349506077),(1049,8929097914125504102428),(1050,1053928081825734717),(1051,927847088032440384),(1052,12886327359),(1053,15503745190),(1054,1085481321395232934),(1055,128656685785178),(1056,842269899086741643),(1057,932347939015483531),(1058,495422350444249102),(1059,14295416979),(1060,9150670557827942449320),(1061,1089999766509469807),(1062,134702658117778),(1063,869295345141883022),(1064,1035930179346415643),(1065,131957100232815),(1066,596757829619333361351267836049),(1067,4611978786491785805853),(1068,9150449851754151936057),(1069,517946946456313882),(1070,1085496168627437740),(1071,8892384587557446713513),(1072,4722929496602325114972),(1073,4353954082180724908087),(1074,851282596570955932),(1075,4722929492202868924445),(1077,4722929496600848326685),(1078,563012083009683516),(1079,1103452285839441980),(1080,6494042121949904592922),(1081,8633913992245169733770),(1082,433330398336668531378723717152),(1083,279236922268852238),(1084,8855491103256975245371),(1085,13893034119),(1086,8892199940523017183388),(1087,9150639005139001606187),(1088,72544220182532472010277034),(1089,1085484072456282306),(1090,33249260347934903093248014),(1091,1035941176878686272),(1092,463901001410535438),(1093,544971292731113504),(1094,1058448728581857422),(1095,4353949569234174959671),(1096,531455546046693401),(1097,545000429789265945),(1098,103915594293390),(1099,932341341543014539),(1100,1085473625686335657),(1101,16175038671),(1102,1080969473349263407),(1103,16107184249),(1104,824254950418817166),(1105,85765866651670),(1106,13893181590),(1107,113813145346198),(1108,127007486197902),(1109,7084252354570109820987),(1110,126457662529626),(1111,132505044336841),(1112,1368199),(1113,9150670557827942711496),(1114,132506990534832),(1115,4612231018861204095058),(1116,1116998273120706712),(1117,126456051982426),(1118,7084387452663326171179),(1119,121509726716039),(1120,136905439903956),(1121,136901480038553),(1122,33248374904215516744073233),(1123,85770228949019),(1124,6825826766117115674646),(1125,1121530463741853896),(1126,136905372393641),(1127,136902151053472),(1128,132505044336838),(1129,106115020226720),(1130,7121280982050149761170),(1131,131957100494959),(1132,132505379938498),(1133,1094477526070509718),(1134,1679520),(1135,106115221528736),(1136,4722929492202801815581),(1137,1117019164310954048),(1138,13490462865),(1140,133056142303399),(1141,562985691509047322),(1142,88521156255803),(1143,127007620407462),(1144,4464404833902378024992),(1145,531455546046693398),(1146,130307833176236),(1147,1085497268072095913),(1148,563012083009732682),(1149,109413823348873),(1150,1121528813870252208),(1151,32437740716054),(1152,50031738748950),(1153,70376663924795),(1154,74958714018875627337416730),(1155,123615100178949695544115210),(1156,8486150854381987700785),(1157,1085496168627806416),(1158,481939042305957930),(1159,16107700353),(1160,56219662807054924290195473),(1161,32437740740630),(1162,85772108693537),(1164,127007687565462),(1165,7674777888649368625296),(1166,114363102093451),(1167,900821639964467334),(1168,13960224925),(1169,355818457570394129),(1170,355820106837835793),(1171,4612194960923368488992),(1172,1085494518957400233),(1173,869295894494912657),(1174,936862535571259531),(1175,72846414644858892733243558),(1176,9187573055373639852232),(1177,6899906541816393212043),(1178,1085473625619144864),(1180,355818457100632081),(1181,562999985160208413),(1182,869297544769175725),(1183,1720455),(1184,562999985562935346),(1185,9187568541326168752288),(1186,819740904289173527),(1187,932356183674699911),(1188,106115490029721),(1189,1035943376842195138),(1190,7121285486199533084817),(1191,8486331036855090659496),(1192,133602676686911),(1193,1080990366620901488),(1194,5313220789615225954336),(1195,4685689757393953524971057977983008),(1196,1085473625417711761),(1197,824256049930616982),(1198,725148263845945392),(1199,36574249303446723677143110),(1200,13960339651),(1201,1089956879381487641),(1202,1040455771153162409),(1203,136905574195431),(1204,1121502422369616022),(1206,195),(1207,1080992019110232231),(1208,75264561576132708304060583),(1209,16242057417),(1210,100063880601703),(1211,927847086018904097),(1212,720662262310920328),(1213,355818457369100305),(1214,83017288908826),(1215,5387097863744825597981),(1216,15503868111),(1217,1121528814205984976),(1218,95668317331519),(1219,563014832191553598),(1220,4464404833902377828377),(1221,132506856513737),(1222,8929061901822569136274),(1223,75264524556531677361733805),(1224,136905573802167),(1226,355818457570426897),(1227,684613669854126137),(1228,563014831989858366),(1229,12885958746),(1231,1053956675907190982),(1232,58033752512761016609267776),(1233,869298093987963025),(1234,72544183180914497052966990),(1235,1085496168627699916),(1236,1121529913650503881),(1237,562999986166915101),(1238,1121529914053157077),(1239,106114483200145),(1240,133606166667471),(1243,8486322008206566809616),(1244,127005405601927),(1245,9187564044875917402320),(1246,1040428282691068039),(1248,15503646855),(1249,78619242397722),(1250,16242081990),(1252,869298643609649198),(1253,136903493353653),(1254,7600900817820719300686),(1255,7158178969948368552070),(1256,1085494518957547718),(1257,132506655146185),(1258,837748700830187535),(1259,101716571013289),(1260,4612231017210325770269),(1261,133056545063113),(1262,355818458577109018),(1263,132501620662305),(1264,132506990485703),(1265,7158129430352400441490),(1267,3357663239872708845585),(1268,6899911046515666509959),(1269,132506990485680),(1270,1085495067505336465),(1271,1035949424156147906),(1273,409845160223096846),(1274,833266547787374655),(1275,481935193277063238),(1276,136355683680375),(1277,127008761258150),(1278,15503376519),(1279,1089975025887764626),(1280,16242237641),(1281,1121502421899804825),(1282,136905439903965),(1283,1121529364297343197),(1284,136905439977673),(1285,12416393279),(1286,1103497920874348738),(1287,32989308600349),(1288,1121529362350801076),(1289,9187564044322335940742),(1290,136904768495769),(1291,136904701304985),(1292,1117021364273741935),(1293,136905439715529),(1295,128656685891695),(1297,117109666349102),(1298,16242041033),(1299,1089998118249316509),(1300,29080310734375971270834815960336302102),(1301,58639654561377445085495434),(1302,563016481593065532),(1303,101167351849095),(1304,563016481593212990),(1305,16308953235),(1306,1085496168627699915),(1307,576523981604839483),(1308,75264524655613069059784898),(1309,16308682899),(1310,563014832191529022),(1311,1085495067505270953),(1312,32439284244505),(1313,563014832191529019),(1314,1085481872359006368),(1315,62266764043539230660755478),(1316,121510196502728),(1317,15503843475),(1318,127007485812883),(1319,136904701190297),(1320,100067437764751),(1321,1121530463137489065),(1322,116562125668512),(1323,136903225057464),(1324,133604555956371),(1325,120960507830466),(1326,8486497686535857045698),(1327,13892763783),(1328,1053955574717079606),(1329,1116992773347090489),(1330,35737282199569),(1331,9150675063618673688638),(1332,121509458231453),(1333,114362632650909),(1334,7600896307069098254368),(1335,4722659250934311682077),(1336,819754099772031030),(1337,927841586246377526),(1338,6862837347854309392406),(1339,32437539381270),(1340,6863008500583537836054),(1341,1085463729074946190),(1342,932356186829086859),(1343,8486322025257252274310),(1344,8633913992795529773222),(1345,1085463728604979342),(1347,8634008583232654786698),(1348,120960171901073),(1349,869291496448458905),(1350,106114214731921),(1351,106115020071065),(1352,8117409665079062012051),(1353,8892199938872944361518),(1354,7121294492848293650486),(1355,927843780974084118),(1356,1040428282691272873),(1357,7121294495598012334134),(1358,136905372541104),(1359,869296444452053046),(1360,409861653098897422),(1362,62127709175825),(1363,6161707950666083065870),(1364,770176016601333834),(1365,108864671637642),(1366,58639691477378641496760458),(1367,4058765635257266298927),(1368,9150670557827942441133),(1369,873796744135131270),(1370,16616688737389691836617105506075492358),(1371,4612194960923368357905),(1372,16242204859),(1373,1040432681274695830),(1374,56220363553628550863257622),(1375,7158124910807975280774),(1376,824254950485975175),(1377,576525630670954558),(1378,8523413684433464967302),(1379,8375353297447588159543),(1380,127008761307302),(1381,111606604980250),(1382,8892262983769765953582),(1384,8523413689381267292294),(1385,6494019569317285339151),(1386,105565331136566),(1387,15503843478),(1388,936862535705018507),(1389,1085473625619234989),(1390,136903493427381),(1391,15638012054),(1392,6530723931569323991072),(1393,279255614637711374),(1394,127008760782983),(1395,7121294495597609738408),(1396,12013715603),(1397,1103498469489172659),(1398,126456723152998),(1399,1121528813870399654),(1400,995410430507106461),(1401,995409330122784925),(1402,124808261623946),(1403,38688024583653881232490513),(1404,71333560143779537324466315),(1405,136904030462136),(1406,4353954082181329248306),(1407,113259361722383),(1408,4722875425365692899360),(1409,927843788289327131),(1410,1080966175620202523),(1411,1094475326778867880),(1412,927847080649941007),(1413,8929021365024385925136),(1414,1089970077414260850),(1415,13087801473),(1416,58640023505268317957251218),(1417,4612167953620597694493),(1418,837768498281513018),(1419,98967590600794),(1420,7600923328670285029391),(1422,810744701695393960),(1423,4612231017210325729309),(1424,12483739711),(1425,10403102867),(1427,56826413423925238221193362),(1428,113262583619662),(1430,864790096045736000),(1431,58035339234529919429312576),(1432,6936818046012461760659),(1433,62871780364736984255660168),(1434,37783396492999086156800060),(1435,864770297587572761),(1436,34156102417216049057505294),(1437,128651518361665),(1438,864749957629435968),(1439,127008760971335),(1440,6862977020473640075402),(1441,79173494775824),(1442,833262149740863630),(1443,1121528814071316649),(1444,1117020816128934038),(1445,1085495067773780144),(1446,1035929631335964806),(1447,100617260753031),(1449,1085489020124332230),(1450,1089950282781990928),(1451,73145768047365542351044668),(1452,14228390044),(1453,56826413423925238221193367),(1454,869297544769216672),(1455,842269348727054478),(1456,851283146326794409),(1457,101167352135827),(1458,14832705692),(1459,13490192540),(1460,1040432681274720431),(1461,1121502421899878560),(1462,10067501191),(1463,8523238036351483216022),(1464,115460935975058),(1466,1085497266461483177),(1467,1040455770549117063),(1468,792729753027223687),(1469,1044962120163614886),(1470,116562259886225),(1471,96768768532615),(1472,75264561576132708304052391),(1473,7158165463547868733606),(1474,1062978720112394410),(1475,1053944579802652841),(1476,1121528814205984944),(1477,128108608643282),(1478,8597223194668955984042),(1479,96768768688143),(1480,132505916833986),(1481,8892384582609375928487),(1482,8597218666330316988586),(1483,62569069330520607659778214),(1484,9187347845152077373612),(1486,8929260076152112398536),(1487,1121523315976298665),(1489,113813010899089),(1490,9187347846252058771629),(1491,1121502422369714342),(1492,1117024664621293736),(1493,74962293182682366792278184),(1494,136904768495799),(1495,869295344739156113),(1496,1080981022584717456),(1497,1080984871143850128),(1498,1053910488633172043),(1499,1103483076057931942),(1500,1121502422571081878),(1501,8154037410059187527787),(1502,1049465171109068994),(1503,96768768655499),(1504,8929061902373466046630),(1505,941344690761965702),(1506,132505177284623),(1507,8929075413172348158118),(1510,136904701386921),(1511,136902151209113),(1512,9187532497135450030186),(1513,136903292166328),(1514,3948013104425213616154),(1517,68723436568605),(1518,927841582420713487),(1519,133055739748507),(1520,562985691509030944),(1521,1085496714558021774),(1522,563008783400951837),(1524,73146875099735434166681735),(1525,481935193277063182),(1527,12953395353),(1528,4612231017210392879133),(1529,128106460790951),(1530,106115221553305),(1531,8744810635517526139046),(1532,869298094457921712),(1533,106114684625049),(1534,132504641618076),(1535,1121521114201645228),(1536,4929100957977402469016370397888576),(1537,4612231017210392829981),(1542,599232499111769452597506064552),(1544,810742502202212376),(1547,1053941280395296874),(1549,16242204843),(1550,9150666051479267508390),(1553,1080981022718935184),(1555,1121530463808970936),(1556,828762948898177171),(1557,1121523862846480534),(1558,409871000759697425),(1559,480375143361745342276480090246),(1560,869293696008708238),(1561,1116991675178483832),(1563,16309338339),(1564,1099011915177935026),(1566,85772310077578),(1567,7600851288121161212048),(1568,98967590625448),(1569,927840490828922958),(1571,1058442681200779430),(1572,32989308600346),(1573,128658296397871),(1575,10469466139),(1577,481917598943272974),(1578,75264524642109965081100456),(1582,4058752127206894788655),(1584,8633913996085943459883),(1587,5387070839943004946446),(1589,810742502202146832),(1590,1035926881885814886),(1591,12483674158),(1597,576496490458308633),(1598,873792346222944394),(1599,1121498024188764299),(1603,43433863675926),(1604,128656685785135),(1605,869298093920878737),(1606,869297544030847121),(1609,78621188775968),(1610,6863017558368784269427),(1613,842269899086766219),(1614,932341891634380939),(1615,797205857883873312),(1617,562985691509096480),(1619,75264524655624065786445995),(1620,132506990280849),(1621,132506721845393),(1622,13892845713),(1623,106663366598801),(1624,563012080190840849),(1625,4611978786491987329056),(1627,4612230989720387510304),(1628,6161892629038070423602),(1629,9187573055923462742210),(1630,96768768655375),(1631,1121528813870244016),(1634,94012271190042),(1635,136905506693301),(1636,562982392370012186),(1637,116561252974737),(1640,1085473625216540847),(1641,8892123369431062618246),(1643,4169256928722756698144),(1644,74962330121231253120090162),(1645,990908479274483857),(1647,4612194960923368480800),(1648,833234654902837280),(1649,32989308665898),(1650,517946946456313898),(1651,1121502422705283232),(1652,132506722099376),(1653,136905573802137),(1654,851243555451494426),(1656,433330399222112246916782161952),(1657,103916131229862),(1658,562985691508981786),(1659,409871000759820320),(1660,75264192136757357949976608),(1662,14765203601),(1664,1085489019251589277),(1667,1121528812326486185),(1668,576496490458243089),(1671,1121528813870096557),(1673,932341341542989959),(1678,126457662529583),(1679,1103503417291497651),(1680,833262149673730190),(1682,824254950418858126),(1684,131955220668463),(1686,7158165463545855164550),(1688,134702188167317),(1689,58034195135515952389816334),(1690,1080949679992610877),(1691,131951865233435),(1694,455617248347785962607578832910),(1695,837737706519003150),(1701,409860004838113297),(1702,1116992773615968284),(1703,864726316786909198),(1704,7600923351755667136544),(1705,136905372786872),(1706,15571148995),(1708,136355684073591),(1709,74053495659447466765525128),(1710,837769592356388891),(1712,136347495391259),(1713,1117025762320244814),(1715,6789226010846232264727),(1716,9187433414645045977267),(1717,136905506594969),(1718,8154420235271450837128),(1720,8855491110951476633678),(1721,136901882740917),(1723,810742502202245148),(1724,1080962878159519856),(1725,1085496168627544240),(1726,9187573055923462537397),(1727,98967926169768),(1728,8929043885775195013239),(1729,126456051982451),(1733,136351656632410),(1735,8855491099955487432747),(1736,136351656673399),(1737,1080963428250927248),(1738,927843781712404495),(1741,1116994974384054330),(1742,409861652897472526),(1743,1089956881395236911),(1744,1035927980054863896),(1747,8854941601973519376416),(1750,1121502422369706153),(1753,8929075414271926919334),(1755,7121285486748886106257),(1758,102262903144462),(1760,9187518989635639763111),(1761,1085495066498629805),(1763,12483264539),(1764,1085481322334781613),(1765,8892384612848361922736),(1767,1117019163908300858),(1770,124806851911818),(1772,1121528813870129335),(1776,5050919226832315608065118324506792),(1778,1117025758159495184),(1779,1040445325389774995),(1782,1053944575707963435),(1784,73148535320217264954949770),(1786,1117025764601946224),(1787,1080990362393010288),(1788,1090003066655006832),(1789,1089997567486255182),(1792,69520355917831526730317998),(1793,1085496168560468137),(1794,75264524637588223847489710),(1795,9187347844052834156712),(1797,1121529913448792243),(1799,616568195125877223662843969680),(1801,616564566614392911649163255964),(1802,616567288431679147526644490420),(1806,1040455770616176806),(1807,1040455771018895529),(1809,869297544769216688),(1814,4722659247634904252433),(1815,106663165239441),(1821,4169459582458442948622),(1826,4612231017210325721117),(1828,837755300987248698),(1831,83572548124705),(1832,9187347847351838892209),(1835,1080949682677350433),(1836,9150454359204419666040),(1837,8929093430319905046642),(1843,56220806559243337013362746),(1844,7158178974346951868550),(1846,1040432681274704047),(1847,1089999768120082543),(1848,128658296504431),(1850,1035907086582145039),(1851,869298094457921696),(1853,55616786528941771397922950),(1856,1053968769125048378),(1857,128658296397914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c1cb821f1619 0x1036184818f175e 0x8d40d9821705c9 0x1c94165816f010e) (w 0x1b0c195840d0c6e 0x73439c8309055a 0x170c2df817d0ed6 0x6e438488110cb6)) (q (w 0x113a0dcc0b90dba 0x264422983090f72 0x2eb45de80b90dba 0x1c940e680b90dba) (w 0x114c22742ad8372 0xcae52b83d48597 0xcac24989db0a95 0x16742cf8bbd08a6))) (q (q (w 0x6e40e6817d0e4a 0x152c1d989da8657 0x1036502817d0372 0x18dc350c0e91249) (w 0x18da21dc43b0f82 0x232c2298b7d0f1e 0x1034249843b1296 0xba4187865b02e2)) (q (w 0x6e415687090656 0x16dc39281cd0e72 0x1dac05c86dd0b86 0x5ec716417d82fa) (w 0x742c8870882f7 0x2e436e85b702fa 0x7360b987868373 0x78c4b287f90955)))) (q (q (q (w 0x2aec17388b9006e 0x80c2d642ad838e 0x3a408181010bfe 0xbec0e6809d055a) (w 0x35643b885c30cb6 0x5f400e870902e6 0x73605c86dd0b6e 0x2c3413184ed16f5)) (q (w 0x2aec2f783010616 0xf0c4fe8725038e 0x2e436e80ff08d2 0x1b0a195c17d1ab2) (w 0x6040dc832b15ee 0x37940b985c3039a 0x16dc0be801d0e12 0x1ce20dcc0b90dba))) (q (q (w 0x19dc1e38125132a 0x170c0c080ff08d2 0x7438481731ab2 0x2e436e85b702fa) (w 0x25c690432b8dea 0x240078919064e 0xb9c4c685510552 0x1b0a206c1c71576)) (q (w 0x5cc6ac840d1c5a 0x74384865b05f6 0x1dc405c86dd0b6e 0x1d1a206c17d1bca) (w 0x103421dc0e91202 0x5cc0dc86f50656 0x5f400e87091bca 0x6e605c86dd0b6e))))) (q (q (q (q (w 0x3fc24b84c908c9 0x103421d86f48657 0x1c246f28173039a 0x1b742db817d003a) (w 0x35640dc832b0172 0x6e605c86dd02fa 0x5f46ac818b0655 0x7360dc80b90dba)) (q (w 0x92c1288cab0ed5 0x6e42e18613070a 0x7438482fb02e2 0x71c36187710b6e) (w 0x2e436e817d1ab2 0x73432d84690657 0x21c3dd8738881b 0x22c20b443b80f6))) (q (q (w 0x3a421d81628993 0x71c361832b081a 0x5c40dc8d590b86 0x7438481cd0cb6) (w 0x5f405c86dd0b6e 0x5c441886768657 0x16dc00e870905f6 0x5f43b880b90dba)) (q (w 0x6141618494881b 0x10340be81b91ab2 0x58a161c1cd0cb6 0x1ce42df85c30216) (w 0xb0e161841b085e 0x196c0b881b900f6 0x16dc00e8709039a 0x10360be80b90dba)))) (q (q (q (w 0x196c0b882c30371 0x16dc00e8709039a 0x7360be80b90dba 0x21c21d83c70e71) (w 0x37c41468a2a8587 0x12ac21582071baa 0x9bc1308c1d161a 0x274450882b048e)) (q (w 0xcac20681cd0586 0x2e436e85c30e4a 0x5f60dc817d1ab2 0x211a0dcc28d16c5) (w 0x138c50641cd8202 0x12c2161c59f0b3a 0xcae1708465055e 0xb82206c0e90f31))) (q (q (w 0xb9455d843b9702 0x1546208898e892b 0x13a22c8c0631151 0x78c17a45ad95be) (w 0xc0c5db8c268bdf 0x7c0ea8ab48e47 0x8d411980bb009a 0xe0c153816302c2)) (q (w 0x1342ef41d5870a 0x8d411980bb003e 0x7e04387fd02c2 0x23f205dc4e30a81) (w 0x2e22111c9830446 0x148c2e542338a26 0x177e0be85ca854f 0x1ce43a9c52f0b95)))))) (q (q (q (q (q (w 0x1e3e13b8b0c8f0f 0x1f4e18b83111619 0x5923fcc12f02c9 0xf458647fd80f6) (w 0x1e3e3c78396807b 0x20c624b88e514d1 0x20c2423c12302c9 0x1e1a418c1670e4a)) (q (w 0x5bc31b478782fa 0xeee1dd865b1062 0x19da418c1670935 0x18dc24b8a6902d6) (w 0x1c943ed8831087e 0x4bc3a3486982ce 0x239e5f783ba9143 0x87c47382b71619))) (q (q (w 0xeec0b383970726 0x245e30b806491cf 0x354054803b0bfe 0x11443a3813b0232) (w 0x5ac31b8b7d08b2 0xd8437a829b0cee 0x1c941ab82250436 0x1b0a054c47d02ce)) (q (w 0x2a41ca825f054e 0x1dc42e984970936 0xc5c18d83110fa6 0x5f44738a0b060e) (w 0x21a43b583bb02ce 0x19dc423814e8153 0x1b0c31b816b00fa 0xe1c12f82710442)))) (q (q (q (w 0x43c3e98a0b01d2 0x4ee1dd81670152 0x5ac31b87fd0165 0xd8437a8677024a) (w 0x4ec1ca8357044a 0x59c50587d30226 0x2ce05480e90776 0x21c089ccad0e71)) (q (w 0xde437a812502ca 0x2c2c13b86c31cb6 0xdec33b816b0c6e 0xe5c1c980a901d2) (w 0x2c32054c1670166 0x87c0548a8f17de 0x59c05983970726 0x5cc38440a98776))) (q (q (w 0x20ca059c6370152 0x1c94054870902da 0x14842e540b38166 0x196a0a7c7390277) (w 0x2a438480b302e2 0x2ce043840a8153 0xcc2110c3f30f89 0x101213bc3790a46)) (q (w 0x15442d6429b8836 0x87c4608aab012e 0x344224833f112a 0xa4c0e38465089a) (w 0xd441818b2f165a 0x1b8c37e81c50336 0x1eac41c81bb06e6 0x49c5ea86fe860f))))) (q (q (q (q (w 0x1c14334808f0886 0xd7444a84650e02 0x2cb4149833f0b4a 0x66c1a88303165e) (w 0xdcc37186fd038a 0xc1c3d588390376 0x20e40e2819b1646 0x1c1a183c7ab0dfa)) (q (w 0x1c1442e84a112be 0x34419f82050472 0x2aac2328b490772 0xc9c15885a30e12) (w 0x171c183870b1172 0xa4c0e387030376 0x7140cd83511416 0x1b8c3d586fd1072))) (q (q (w 0x2440cf430786e6 0x5bc32443319a26 0xeee5438418870f 0x1b8a226c41f0811) (w 0x101a2a8c3730b4a 0x17fe20f85ad967a 0x1fc2ff47c58c4e 0x1bfc2e382670c4e)) (q (w 0x80c3cf8707112e 0x20e43d583730dc6 0x1ec04487c48ffb 0x154438287fd0482) (w 0x225c3cf86ff0e0e 0xb9408186890406 0x1b8c2e381bb06a2 0x1f163d5883906e6)))) (q (q (q (w 0x27ca3fecbe50e19 0x1ff4334483380fe 0x21a65f286688ffb 0x239e1b986e3026e) (w 0x225459689330ff9 0x1eac12482db067e 0x20e41b986e30406 0x98c59c87068ffb)) (q (w 0xcfc16d8243124b 0x19a44998b2d06ba 0x1ec044862717ca 0x1c3438088e70ffa) (w 0x1b8c10187c50f56 0x2cb23fec83906e6 0x1b8c4998137095e 0x169438244af86e6))) (q (q (w 0xdcc37187fd11cf 0x24de5f287008ffb 0x1eac3fe8abb0cf9 0x20e400780070806) (w 0x1ff61b986e30b46 0x1b8c0e283510d11 0x1ff43d5883906e6 0x25ae081868892bf)) (q (w 0x1eac1b986e306a2 0xb923fec7fd1327 0x1ff63d587fd12be 0x25c24afc23f0775) (w 0x2cd4385859d0572 0xd0438687090e0e 0x12dc030833e933b 0x1b8c2e385c3133a))))))) (q (q (q (q (q (q (w 0x1c2425081b306e6 0x10b448e499d8e06 0x169438285a3133a 0x9243d5882b05b6) (w 0xdcc37182030122 0x1ff437f89931072 0x105403c80649367 0x1af413189b31596)) (q (w 0x1c04093847f133a 0x19a42d287050b46 0x20ac16d84af0e1a 0x80c42180910492) (w 0x20e41b986e31326 0x1ff437f87c50f56 0x1c2c2b5857280f3 0x1694382870d1702))) (q (q (w 0xb84141803714f6 0x1c0c3e285a30e12 0x9243d580791576 0x1b8c10186ff0122) (w 0x15ce3fe883906e6 0xb840e282930335 0x2c7c33446bd85ca 0x15cc35e47c58e02)) (q (w 0xdcc37186fd00f2 0xb9a03cc7ab1072 0xdc2183c7ab060e 0x1e4183828b05aa) (w 0xdcc37188390f56 0xc1c149819f16da 0x1eac1b986e30dfa 0x1b8c156867c860f)))) (q (q (q (w 0x3c00387ab06e6 0x282c18388390122 0x71c33e42ad80f2 0x1c043828925177e) (w 0xc0c1868b2d0b4a 0x1bfc31385a3055a 0x1eac03d80910112 0xc1c007800700f2)) (q (w 0xab641c83730dc6 0x12845f284b70dfd 0x168c19f870900c2 0x1c0c2e385c3112a) (w 0x12bc33481b31056 0x1eac12482d50e1a 0x80c03c82ad168a 0x20e41b986e3060e))) (q (q (w 0x128425b867c8ae7 0x168c19f870900c2 0x1c042b980110562 0x3c00385c70b86) (w 0xb540d9882b0e06 0xab45a287ab0492 0x1b8c183820300f2 0x1b8c473883906e6)) (q (w 0x87c59642ad86e6 0x19a45f286fe860f 0x1c3441c84af0122 0x1e43d582ad05ae) (w 0xcfc1588306895f 0x1c0425786890196 0x2b044fa82490486 0xb6441c83730dc6))))) (q (q (q (q (w 0x1e43d582ad05ae 0x28aa183c5510e0a 0x1bf418384af8406 0xb6441c83730dc6) (w 0x1e43d582ad05ae 0xab624f890c80f3 0xeea183c1c70999 0x10b411144b78062)) (q (w 0x15461f0847a899b 0x15ce37185d10df1 0x189a33ecb3b0e09 0x2c61747ab9686) (w 0x1ff65f1800b8022 0x22c42d382030335 0x2c6404e824715a6 0x7942a285bd00f6))) (q (q (w 0x10b4594843f0f56 0x114c2cc85390892 0x243c2ea8b0f11b2 0x16e427783e1080e) (w 0x252c4cd8b290836 0x10b40f285451412 0x20e62ea8b0f121e 0x2ca421f807f0f55)) (q (w 0x15cc2a1890f085a 0x266c41c867d0b4a 0x16f4491457382ce 0x15cc280846501d2) (w 0x17540f2854502ce 0x10b4594843f0f56 0x281c52e4573921e 0x10b446c8573092e)))) (q (q (q (w 0x7942a28a09161e 0x1f7a2b9c90f0baa 0x27bc3d286890ba2 0x15145048493140e) (w 0x17544878b0f03ca 0xc0c3e5867d8ae6 0x23ec50284e5039a 0x64450389ef16a6)) (q (w 0x126c22884650222 0x29ac24984570b3a 0x7942a28a090ae6 0x1eae587890f0baa) (w 0x27403b826f1665 0xc7c62e81af18fe 0x23ec0c887ab15aa 0x115c232859d0222))) (q (q (w 0x16f42dc83b508a2 0x133c5768a6b0936 0x2d4c1dc8a0509ca 0x28245878a0713de) (w 0x243c2ea81e50a8a 0x64203bc5730926 0x25218fc0ab062a 0x2ac18f801504c6)) (q (w 0xaec4078190863f 0xc7c055859d0afe 0x105405580430cfa 0x1dc2ae83b70c32) (w 0x27bc3d2849b14d6 0x28142728b0f140e 0x151450485730926 0xc7e48785d503ca)))))) (q (q (q (q (q (w 0x11940d781111421 0x244227819104fa 0x1054055831f001e 0x1dc1db855d0c32) (w 0x281c50289ef09ca 0x15cc24d849314d6 0x2c3c0f285451412 0x310203bc90f0baa)) (q (w 0x28fa0f2c31d062a 0x355218ec59f09ca 0x298c42c431f89b2 0x15fe03f84068ae7) (w 0x5822eac36d00f1 0x1dc2e5467d80fa 0x228c1b786ea8f57 0x1e4e3c9809c86df))) (q (q (w 0x284c01880070ef1 0x1cdc2e7873c8ef3 0x203e0b6866c8f97 0x29241cc5d50f55) (w 0x25f417040a5830e 0x2166218853e9087 0x2b9a451c5391719 0x1f6c34b48b19516)) (q (w 0x2166137885891cf 0x167a073c45901cd 0xe423f5c5990fd6 0x387454c48fb8626) (w 0x155c121490f837e 0x34c14e4557848a 0x12ac0ef85f2924b 0x172a4bec5a516f6)))) (q (q (q (w 0x60447349938a3a 0x267617688f09337 0x2c724d9ca51082d 0x1b224dac35d06b6) (w 0xe02340c3730d02 0x7c42ec49bf8ae6 0x58462480490036 0x35fa0f8c37302be)) (q (w 0xe541c985d983c6 0x122e23f848a938f 0x172a3d5c37b0f55 0x237c03b49db8a56) (w 0x25f62d1897c91bf 0x1024f2c9ef0925 0x77c0538021022a 0x167c1ee84cb082e))) (q (q (w 0x8626f83c10936 0xb82020c61f0ec5 0x6ec01b8d790562 0xf063d78998822b) (w 0x16942ea8df90ede 0x4541ab87070b46 0x11b42ea4115838e 0x4540fd833f05aa)) (q (w 0xb8417f85d487bb 0x6ec1ee80371af2 0xb841818a6687bb 0x33624f8c0371af2) (w 0xcfc14182d51702 0x1ebc1ee89f103f6 0x71c0dd85a30b4a 0xc2410843dd822a))))) (q (q (q (q (w 0x4dc30449f180ee 0x27c402049f5826a 0x1d6c59885a50083 0x7ec2d181c70ed6) (w 0xf043834115822a 0x37e4122825f0b4a 0x1640e381fb0b46 0xf743b781150c12)) (q (w 0x1041704115838a 0x1d6c2d1876b0b4a 0x6ec0e38115006e 0x4562b78b308083) (w 0x721e0c3090ac5 0x17542d183c10876 0x71c3b780410b7a 0x35e21e0c2e50083))) (q (q (w 0xac412189d7043e 0x10ee184801c87bb 0x18d438381730709 0x90c044824b1622) (w 0xba400787210492 0x80c1e082e70516 0x15be1e089f10082 0x15bc2de843b0ba9)) (q (w 0xd5c6bc443b8782 0x1af42ea82b1060a 0x722b7c43b0e42 0xa4c1458b110bca) (w 0x16f42b785d505ce 0x722b7c0410e42 0x1044b486bd8422 0x1dc2b78cf092d3)))) (q (q (q (w 0x23431a817305d2 0xf04145804106e2 0x1c1c21d82930c12 0x235c2e549d792d2) (w 0xdc404989d7040a 0xa4c304828b0ade 0xf044b480770876 0x275e02088db1bea)) (q (w 0x172a4f8cae51055 0x12ac46b89f11bf2 0x25a403b856f11b6 0xc346bc81fb1a26) (w 0x182414583c113ae 0x1694020843b0526 0xc041858d788783 0x1041e082e68877))) (q (q (w 0x3a421a83708083 0x1c1c32c81710baa 0x35e402082d9060a 0x22414043c18876) (w 0x15be1018bbf0492 0xb643908a2b0491 0x18224b4c04105ae 0x15bc4b480270bd6)) (q (w 0xbfc0d6804105b2 0x5c40b143c18782 0x27d402c8c3c8adf 0xdc41ee8ac1067e) (w 0x6bc02082d705b2 0x57a1e0c3c103f6 0xf7638385d502da 0xcfc09189f50cea)))))))) (q (q (q (q (q (q (q (w 0x2b04074824905b6 0x5cc49149698082 0x22439b86350baa 0x2cc430489690122) (w 0x10456083c101d2 0x34dc1ee49698e0e 0x10407489b50cea 0xd6c58f867487bb)) (q (w 0x6ec1ee821f1af2 0x25a41a0833505be 0x84400e876b0e8a 0x1db41e085a30ede) (w 0x2da43d785ca87bb 0x1dc19982050782 0x2a199c3dd0baa 0x1c841998355109e))) (q (q (w 0xf742d18df503f6 0x8fc11d8b828667 0xf741e087210666 0xf0411f8aac8667) (w 0x213e02087210406 0x2c4470f87af1071 0xb7c149828b006e 0x37d439081fb048e)) (q (w 0x8141e085a30956 0x20e2427c3dd109e 0x7143d78609022a 0x80c199884f038e) (w 0x8141e085a31bea 0x40c304411587ba 0xf7602083338202 0x1c1c2ea817302c5)))) (q (q (q (w 0x1ec0448b110c6a 0x3c39082490486 0xf7402080e90406 0x18261e082df0516) (w 0x1cdc31a820b1245 0x244044833f136a 0x80c0748059047a 0x6ec02082db07ba)) (q (w 0x213e2ea87070c12 0x2106427884107b9 0x35e44998a6f0ce9 0xd04420824b043e) (w 0x18240dd83dd0406 0x25a42ea870700ee 0xf52420c3dd0406 0x57403f87370efe))) (q (q (w 0x48c03081670c6a 0xcfc301823d04d6 0xd542bd857717f2 0x2104236859d1af2) (w 0x182416d81c70376 0xf0408a83dd0406 0x158a020c04101d2 0x169a08ac2ff0b3a)) (q (w 0xdf4380415d8082 0x19cc0b6870486fb 0x1bdc17686e28783 0x1d1409786f287bb) (w 0x18262c489028ac7 0xc243018e51072d 0x21061348a988eff 0xe6c1cf84f30e35))))) (q (q (q (q (w 0x213e2c3817c89e7 0x2b5a0a7c17d029d 0x212c2e5493381d2 0x1dac09c877092d3) (w 0x101a4ebc5cf0b9a 0x63432d44078a42 0x9cc13c8b0c93eb 0x282e499875c93fb)) (q (w 0x29e08e80a70235 0x2c5a110c05d0441 0x58a185c30b0602 0xcd41c84a0d86f2) (w 0x28465d682d703ce 0x26425889811bc1 0x24f42368adb129a 0xa544c88a110136))) (q (q (w 0x35a249ec2d70516 0x25362cf84e90766 0x90c508c2630135 0x2baa50ec28b0f3e) (w 0x28742ce8d1f1766 0x24416d820305ae 0xebc5754a218112 0xb5c2ce8293033e)) (q (w 0x1e0c2e543af8206 0x29461018a1c947f 0x1274090843f19a5 0x1cba52bc16708ee) (w 0x3422084cc870212 0x1d843388631069e 0x124a52ec0770e06 0x2bf43a14a638a72)))) (q (q (q (w 0x15b433b4a678e8e 0x1d022b6ca67024e 0x57c2b68671024e 0x10c405a456d8baa) (w 0x2ef403580450116 0x15b44278a5d01fe 0x347c6988a6314ae 0xa0c2ce85690962)) (q (w 0x138c009800701d2 0x167c272809b0b4a 0x354c70285d5013a 0xb5c52882950516) (w 0x2baa035c2db075e 0x2d62ce8d1f0c42 0xcec5e3806b00de 0xa542cf84e50136))) (q (q (w 0xb6c1d782d70516 0x80c16d824880d7 0x15b61d78a21075e 0x2742de8a2315d5) (w 0x18862b682d70b3a 0x1c403485790939 0x4c09b8a6902aa 0x11dc6ad859c80d3)) (q (w 0x59c27381ed00d2 0x1a407f847680e3 0x167c038894d09be 0xe4c03583af052a) (w 0x2772034c2d702ce 0x34d41c1407186f2 0x3a408441558e0e 0x17dc034862106f2)))))) (q (q (q (q (q (w 0x1ac16b859d15d6 0x426165859c80d3 0x125a034c33500d1 0x59c16b859d1a3e) (w 0x22a41f484aa893b 0x79c4a684e79592 0xa542cf83350722 0xebc49e806900d6)) (q (w 0x2972310c2d705b6 0x172c4278ac9016a 0x164028808b066a 0xb5c03b83af05b6) (w 0x12ac31085d5013a 0x1a42d28853052a 0x1d0205ac06b0ada 0xd2c1a681a30256))) (q (q (w 0x7541c1815f010a 0x1c5c34a874d04a2 0x213c6fc87030ec2 0x74c2e585d500ee) (w 0x1dc24e80e9129a 0x18842ea809d05ae 0x15b42d28853052a 0xb6c05a84e700d6)) (q (w 0x1a614a8069075e 0x23341728b6f1701 0xa2c14a809b061a 0x2b8c33d406b80d2) (w 0x35642e540b58df2 0x68e21a82448257 0x2a920e9c9610e21 0x32ec111422b8456)))) (q (q (q (w 0xd360c28cac8697 0xe5a1d7c3031af9 0x1c8224ec18f04d6 0xddc0b2456d863e) (w 0x5dc09e8ad882cb 0x26920bbc6b51446 0x1cbc4e6866d08fe 0xd5408a833f0ad2)) (q (w 0x6ec2368c430b4a 0x38c1bc86b70e7a 0x71c13a41158baa 0x26146c94275803a) (w 0x23362bd82748c43 0xe4400e86210b3a 0x16f41aa85a30726 0x18862ea82d901c6))) (q (q (w 0x71c33f805902ed 0x745d6897109be 0x16f406586210b46 0x4542ea80e306f2) (w 0x45601682db05b2 0x25c40f081c71391 0xcfc1aa801d175a 0xde42de81150b46)) (q (w 0xb6416d85d501c6 0x1aea0bbc337022b 0x83413f8d2d0162 0x8e410c86b70d6a) (w 0x5dc1c9839103ba 0xde401682d9022a 0x72058c5d501c6 0x4562ea85bd174e))))) (q (q (q (q (w 0x17542de80690039 0x5dc058811482ef 0x5de26d8b108163 0x1b9c08a8b97019a) (w 0x2c441483730dd2 0x17542de801d0612 0x15ec2bb8274822b 0x7407183090b3a)) (q (w 0x78641485bd0baa 0x16843788e4910c1 0x2c5417e86f91c2a 0x6ec2ce856903c2) (w 0x741848115038e 0xdcc37480e30de6 0x16f42ea80b11052 0xc2424a40b18ae2))) (q (q (w 0xb8208ac5a3003a 0x4520f0c2e503ea 0x17542b880b101c6 0x16f400e41158b7a) (w 0x37820fac5d50ae2 0x1ac0d5891b1b82 0x25445118985027a 0xc243bf82e505c2)) (q (w 0x45435b86b503ea 0x15c405880e306f2 0x385208ac5bd0baa 0x2aec17082af0ab2) (w 0x20a400e83090b3a 0x38c0588571022a 0x2e02058c5bd0baa 0xb842ce8abb0ab2)))) (q (q (q (w 0x45600e830905ca 0x16846b8886f0b39 0xe4470a873d0682 0xc240d7825f1cda) (w 0x95c37441f5803a 0x180c13580b102ce 0x167462182b917f2 0x3a400e83090376)) (q (w 0x5da106c1f5022a 0x745d380cd0e22 0x9d60c3836482ef 0x5dc1cb839119e6) (w 0x7418481f5041a 0x6ec5404177822a 0x40434241f5963a 0xbf444a809111da))) (q (q (w 0x2dfc2d085e903ea 0x741848391072e 0x167415c8e14841b 0xc247368391041a) (w 0x233470a420d803a 0x7418481c70b3a 0x9fc26d8bc084ff 0x30c213fc01d0612)) (q (w 0x2e9c2ce823d0aee 0x99412f827f160e 0xc2408a8177041a 0xe8c20c4115803a) (w 0xfcc20b41778742 0x3a453a420d8832 0x7211ec09d02ce 0x8f4301427f9322))))))) (q (q (q (q (q (q (w 0x7741f7821f04e2 0x8f217ec02d003a 0xc2417e8397031e 0x383c13f423d803a) (w 0xae44c8427f803a 0x63c00e860305fb 0x2c1a11ec23d04fe 0x180c1cb8db3043e)) (q (w 0x63c5d38309175e 0xfb430e427f803a 0x59c55e81671226 0x16721f9c18701d2) (w 0x9fc1f94495909a 0x12521f9c09d047a 0x33400e85598612 0xfcc467850e8c43))) (q (q (w 0x74184823d04fe 0x9fe5dc801c847b 0xfce1cb81dd0a1d 0x2b8a11ec23d04fd) (w 0x19fe0c3866d15fe 0x45605881150479 0x4543e5818f1959 0xfcc13a8390847b)) (q (w 0x6ac0d681bb03ba 0x79c7054275860a 0x6ac0c383650bca 0x9d45d381ad1782) (w 0x8444678305047a 0x84408a4275822a 0x18d433e809c87e7 0xe444e188948d6b)))) (q (q (q (w 0x61c58286b504be 0x1ad618488df02ce 0xb840ae84d70665 0x16740e382af0aee) (w 0x3a4489415d8612 0x213618482e50d6f 0x21340ae8e0f1321 0x18d4052867502ea)) (q (w 0x1ad46bc88110cb2 0x45405887370de6 0x5761f98275047a 0x1d2c44a807b1a7d) (w 0x1fd446f839102ce 0x1ad611683090d56 0xc245c086b705c1 0x136c66380a50cf6))) (q (q (w 0x1ad4052867b02ea 0x1ad6408865f0df2 0x71c73684db0fe9 0x1ad6184822d0d6a) (w 0x61c35bc07d0169 0x1ad404e850f02ce 0xc240ae85cf0c76 0x45411e827507e6)) (q (w 0x14c30141158162 0xe420aec11519e6 0x57404d82731b92 0x57608a8309174e) (w 0x18e433c807d15c5 0x63c0b385cd0dee 0x1adc31d423d830e 0x59c0c78187047a))))) (q (q (q (q (w 0xbfc6798392847b 0xfce2e686aa84eb 0x8f43ea450f9866 0x57608a80b102ba) (w 0xc245d3862105c9 0x19820aec15d003a 0xabc6158c270a72 0xc2416d828d051e)) (q (w 0x105427e8a34847b 0x12e6ec804a8c43 0x253a11ec309047a 0x179415582b9184e) (w 0xfba11ec309047a 0xb844a7802d1a1e 0x168421187788cc3 0x284c253853f145e))) (q (q (w 0x26c6e18d0f044e 0x129e18485e50cc2 0x8f4253827303b5 0x8d403d8620847b) (w 0x9ec48d86130a76 0x16e40d9809d0496 0x8d611e801d085a 0x104c1fb84fd133d)) (q (w 0x8d4674853f0c26 0x2740ae823d085a 0x1dca0aec1150162 0x61c3ec423593ae) (w 0x57608a815d00ce 0x8f60b3818f0cfd 0x741fbc5cd0e75 0x166c1398c428827)))) (q (q (q (w 0xc243ec8603072e 0x1cf4209823d094f 0x1ba4058809d022a 0x359c0af415d82ba) (w 0x2c46688842847b 0x2c0c0ae830902ce 0x45400e84a7030e 0x2e142ba85a689fb)) (q (w 0x25c46c805d1322 0x89c10d88950a7e 0x21340e284fd163a 0x59c0c3866d00ce) (w 0x129c2f28e6d093a 0x574136801d0612 0x129e3748711022a 0x14c209c4130e79))) (q (q (w 0x4540ae826d072e 0xc242094053894e 0x144c3a7405380a6 0x20f429f8613038e) (w 0x2c74184842d19d2 0x129e13682ff060a 0x33a44c88bfd09d5 0x89c0338b1d0572)) (q (w 0x10b40c381d30a7e 0x129c40183971cda 0x4540ae826d00a6 0x38046d6894c80a7) (w 0xf52033c3090bca 0x8e4598810917a6 0xd545fc8cc70af6 0x16740e281c707de)))))) (q (q (q (q (q (w 0x78403482df0376 0x25ba08ac30908da 0x2f4c03482df0982 0x167c4c8832b08c2) (w 0x1af418483510212 0x1a4172415d80a6 0x7861848ba703a7 0x57602985a302b9)) (q (w 0xd545fc88030095 0x1ac4f487e707de 0x14c18481e105ba 0xfcc72c404b82ba) (w 0xe442241e186aa 0x92c16f8e010366 0x78428783910516 0xe600e8adb0b72))) (q (q (w 0x226413c8b93178d 0x2742d28039035a 0x2b6c0c7804b0162 0x1e7a01cc15d00a6) (w 0xe440181e1066e 0x740ae805315b6 0x372c27540398096 0x1454289899f07a6)) (q (w 0xe342168ce9116a 0x7418282ff0a1e 0x12c0ae80390826 0x143c0f08e768073) (w 0x7401c87d9126a 0x168c025815d00a6 0x2c42e5403980a6 0x14e1f686268097)))) (q (q (q (w 0xc340aec1d305bd 0x132440d41c18382 0xae62cb824883a7 0x82c334816b0c4d) (w 0x38e07185d48417 0xeb205cc5890171 0xa403b42df876a 0x8621380208053)) (q (w 0x2c02172c0090971 0x82403b42ff8bae 0x2ce29780b28413 0xd2a182c37315c5) (w 0x1484226432b863e 0xe364b68aaa8697 0x32b21d6c52d18b9 0xdac3df43ef8316))) (q (q (w 0x104e4b6894a87e7 0x29d2226cb390161 0x1e4362446d86f2 0x12e61d98930894f) (w 0xfb2264c52d1109 0x6c400544fd86f2 0x7de0ca81f68017 0x74a161c3a50585)) (q (w 0x174c30341d3800e 0x184e4b689ee8b37 0x5521c7c5d7071d 0x1e4523415580ee) (w 0x18862e68b568baf 0x34ca099c0770265 0x14bc00f466180f2 0x19fe44f85ca803f))))) (q (q (q (q (w 0x28a2355c37312ad 0xdb40ea436986d2 0xcbe1b5832e83ab 0x2e1429e84bf0a0d) (w 0x90c2898a7b00ba 0x8421b5c26303fe 0xc7c08642098412 0xdb629183f2821b)) (q (w 0x129a0f0c1e100ed 0xdd426443f380ee 0x129e0668ae886eb 0x4ca25fc5230b35) (w 0xde400f413380f2 0x1326043809c803f 0x271a29ec24b1979 0x11822cdca8f02fe))) (q (q (w 0x61c24b455b8ab6 0x8de04082368d6b 0x2d235bc07f0609 0x1d22362c167030e) (w 0x1dd433c876717ca 0x18e44f387488ef3 0x279c31d47bf8cf2 0x1efc2e6874b0cf6)) (q (w 0x63c0c381670072 0x1d2a3dfc01d0b7a 0x18e23f3c7490b9a 0x2723fac63b0b9a) (w 0x225454948119c76 0x2743fa8c8b0422 0x1efc01c808700fe 0x206e00e85bd00f6)))) (q (q (q (w 0x20f612f88950729 0xa8633d82a10ed1 0x173433c8b130ecd 0x173437c42a18542) (w 0x2e2c28348438dee 0x4a4422c47907be 0x231c422484d8cf2 0x1f9c10d884d0b9a)) (q (w 0x2004228847d1086 0x7421984891092 0x89c4098935148a 0x1efc3ec8273072a) (w 0x204c01c847d0542 0x24d400e88430fce 0x173433c42a18f7e 0x204e3f38129118e))) (q (q (w 0xa863df82a1092d 0x143c46980e504e9 0x1f6440d801d0b7a 0x1efc1508a930a5e) (w 0x381c00ec6bd0072 0x16e408a881081cb 0xc240ae81b30b7a 0x63c31d4275803a)) (q (w 0x16f436285cf04ea 0xbf43f042758b9e 0x74301877f0612 0xd4a13ac14104ea) (w 0xbf601c82a1831e 0x1af63018d730fc1 0x173c00e830905fa 0xbf4150877e85fb))))))))) (q (q (q (q (q (q (q (q (w 0x7401c85cf04ea 0x34dc0b042758282 0x63c31a807f02ce 0x9d40a085bd0072) (w 0x9d43bf86bc84eb 0x9d600e83090282 0xa8633d85cf0ce9 0x9d41508187119d)) (q (w 0x237c07242fd803a 0xa840c380a505fa 0x29600e830904ea 0x87c13acd7301c9) (w 0x743018309072e 0x384a10fc01d119e 0xf5c1ea84e9198e 0x167c01c84031762))) (q (q (w 0x9fa17ec01d0612 0x1fc0b386038b82 0xd2411e46bd8072 0x1874362c63b024a) (w 0x63c0c383090d7a 0x74052821f02ce 0x124c5b289e48d7b 0x59c05286028eff)) (q (w 0x1af4312807f043e 0x180e10f818f0072 0xdcc37382fd0efd 0x87c0c3818f0c06) (w 0x9fa17ec0390806 0x59c0528039042e 0x33424a40a5843e 0xc244148b691576)))) (q (q (q (w 0x1b143124217803a 0xbf410b80a50c3a 0x63c0b3801d0612 0x1694052c21f030e) (w 0x18cc5f2862e842f 0x187410b863b0072 0x9fe10f8187031e 0x27457f852f154d)) (q (w 0xc24052815d038e 0x100c10f818f003a 0xd5407242fd8072 0x39600e8ba50bca) (w 0x1afc03f844d0d71 0x92c17e83790d82 0x71c13f821701ca 0x2940ae80390386))) (q (q (w 0x19a072c01d0612 0x394052801d022a 0xd542d1897080cf 0x2940ae80e500ce) (w 0x95a033c01d0612 0x10cc16140a586e6 0x25c00989e51296 0x9b424e8a9d1cda)) (q (w 0x28bc03380390806 0x2562072c01d0612 0x28c01c4115831e 0x38c136809d02ce) (w 0x2bfc69e8067043e 0x92c136809d0a5e 0xc2408a80390806 0xe603380e3003a))))) (q (q (q (q (w 0x86c03380e514f5 0x28e00e80390bca 0x7403382dd00d5 0x38e309849280d7) (w 0x21f460682970ab1 0x1ac1b280a30612 0x742f282ab030e 0x343c033821f0072)) (q (w 0x19c155806b06ca 0xe42f2821f030e 0x2eb400e406b803a 0x394272827481cb) (w 0xc2401c85e500ce 0x28c4a74039803a 0x1ac6a980390356 0x7600e830900ce))) (q (q (w 0xe60818101034d 0x15c2033c6610e01 0x1b4a035c5d5003a 0x1ec2051c65101de) (w 0x1cf43a586f9010e 0x191c17d86f681cb 0x85e0bf87ec822b 0x155a10fc12f0aa1)) (q (w 0x7744ad425783fe 0x1d0467b86ee83bb 0x4fe02c813e84eb 0x9fe004800f012d) (w 0x321a155cbb50e95 0x25d43b042dd81de 0xc261ee86c885fb 0xde62ea801d1641)))) (q (q (q (w 0x1bba1eec0e906dd 0x1242226c6c90b16 0xd1c63d449186f2 0x15463c486f2892b) (w 0x3522acc0870e6d 0xc542ce40d581f2 0x199c1a786f88ae3 0x4fc0ab45e5905a)) (q (w 0x9a4508413f80a2 0x1cec295875e8c07 0xcc619882488c3b 0x259c01085b50925) (w 0x16d626c842d05be 0x1986383851f0e05 0x1ae63b7851f0ec1 0x7da35ec2691a0d))) (q (q (w 0xcb4671804d042a 0x220c49688ae8d7f 0x230c0c846c1877e 0x1dfe142893a8d8b) (w 0x1f8a3d8c0d70b4d 0x2604228813d125a 0x1f5430947bf878e 0x1f8628f89088fb3)) (q (w 0x5c408c97f0c15 0x188a40dc00d0026 0x1bc2115c6db0456 0x462414c6f30a3a) (w 0x3672416c11f0566 0x4bc333484580fe 0x212662786eb024e 0x19ca0d8ca8d0361)))))) (q (q (q (q (q (w 0x1bfa426c63302d6 0x1cd21a2c66d068a 0xba411e473583e6 0xde61bc836e847b) (w 0x218636581730c45 0x752437cd5d0da5 0x1dc44e863502e6 0x1c1c34e87510e3e)) (q (w 0x22160b6867490fb 0xa82203c3e1080d 0xdcc1b748998052 0x1f8c28d841686df) (w 0x28ec6ac451b8f4a 0x22762a28a088fc7 0x227e5c483fb11f9 0x2ee1db88830175))) (q (q (w 0x22be2e181730cf9 0xb1e0f982c70b95 0x19a20fcc5f503f1 0x5cc31a45f5860a) (w 0x266c1c348c78e0e 0x266a1c3c6fd0c4e 0x5c40b9861b0c56 0xfa453e4387870e)) (q (w 0x23b60d083c7119b 0x752484c12f08f5 0x18d248dc24f00fa 0x337c3b0492d80fa) (w 0x24f61748cd69263 0x251a4a5c00917d1 0x344c4a588730a0a 0x251e0038093038a)))) (q (q (q (w 0x1d3a4a6c22f0e81 0x1c302474f9106 0x1c04886a68c0b 0x253e237849a8d4f) (w 0x11dc07f820b02ce 0x5b43054951803a 0x1b435d806492af 0x1b6045891d07ce)) (q (w 0x2efa48ec9570d11 0x16044c34957993e 0x256e07f8aba92b3 0x25be26381eb1839) (w 0x7b61ed81ed09d9 0x19cc33888ed0cd9 0x19ac28e851f0a42 0x3ee07d894a87b7))) (q (q (w 0xf6a335c9590cf1 0x148c33185a5128e 0x1484336851d0ce6 0x1694431866687b7) (w 0x1e8c24f83db0cca 0x19b433c85810a8a 0x147c33885310a42 0x15ac335851d0ce6)) (q (w 0x1b340f843db8cf2 0x65405e82c10daa 0xcb40af82590546 0xdcc5f083811892) (w 0x125a0f8c5d1068e 0x106c249425981ae 0xf442ad89d28547 0xedc4d489a7076e))))) (q (q (q (q (w 0xc7c44f89ad12ce 0x84c57742c189b2 0x15542dd455b83b6 0x78c2d0855b04c6) (w 0xb046a989670f5a 0x78e2c4817d057e 0x26ca2e8c167092d 0xf1c4068ac90a72)) (q (w 0x4bc2e189048cc7 0x78c15f85851b16 0x1de40c18cae8cd7 0x5f42d085850e52) (w 0x328a339c1e30b12 0x19cc3858901058a 0x36442c28d8b0cd6 0x1cec2e881e3057e))) (q (q (w 0x297a162c58503c6 0x19ae5648ad1005a 0x324c1e3842d082d 0x78c2e882bf1b16) (w 0x1b5610683b68ce7 0x372a162c6730589 0xf1c28d4673885a 0x220a406c0d70a37)) (q (w 0x218e06b880d1362 0x16140f18729058a 0x30e20f1c58902fa 0x220c2ba859d0d36) (w 0xb1c38142c588ca 0x16dc1318273013a 0x78c2c585bf0b86 0x1a6c2b342c78496)))) (q (q (q (w 0xb1c34f489f8b3a 0x15d42bb83b718da 0x12b448584e5113e 0xefc3b085a10eb2) (w 0x35c162846108ca 0x78c3d9858b0e32 0xafc2c4817d0652 0x78c23e88bb0986)) (q (w 0x108c24942c5857e 0x227c23242c7858a 0x28e4261c4470aea 0x5f416385a1095a) (w 0x162c38c83290b12 0xb1e15f81e30f66 0x124a18ec4e50639 0x111c20942c5858a))) (q (q (w 0x104a21cc8d90872 0x10e416245778f92 0x78c163858b0e32 0x19c20f1c58902fa) (w 0x12546d041bd837a 0x6f435a81810e06 0x124c24b85770886 0x35c3b088bb0b6e)) (q (w 0x162c15f858902fa 0xefc1eb899e837b 0x168446585990762 0x1ecc0f1858902fa) (w 0x296a162c1bd057e 0x16dc2d087591776 0x6f438c81e312a6 0x15d42b4858b0ec2))))))) (q (q (q (q (q (q (w 0x5f415f87b3058a 0x97431d41bd8b12 0x16dc65183850ede 0xf1c36a42c58b86) (w 0x130a163c981088e 0x20aa1d8c4471716 0xe2c57344398406 0x130e4588394892b)) (q (w 0x16de56483c712bd 0x234c49a81eb1639 0x61465746d5872e 0x227e0b98cd68f93) (w 0x71408188db10e5 0xd0c14448b1800e 0x142f185f901ea 0xafc39386a5017a))) (q (q (w 0x11c00e870b00ee 0x6c2a2860f065a 0x1445885fc800b 0x5840af807b1466) (w 0x4ac194801d0baa 0x17543af852500ee 0x1dd2002c767003a 0x1400e870b068e)) (q (w 0x1ac2e540059ac2 0x11e3de87468037 0x175400e83770db9 0x282a07ac5df017b) (w 0x1b7405e81631112 0x4ae129807d003a 0x1b740c682dd0cb5 0x4ac39c8167003a)))) (q (q (q (w 0xa260b386370d86 0x367a1a1cc870e71 0x3bc32d817f82fe 0x59c00e86dd0686) (w 0x2b6c2728b0c8687 0x224417782e90ee2 0x5f40c68ce90cb6 0xd0c4fe801d0dba)) (q (w 0xa4414182890ed6 0x224432d42898d86 0x24d41cb82e90fa6 0x5f4095876b13fa) (w 0x4ae054801d0dba 0xb7600e82dd0db9 0x1dac3b284d3008d 0x46c3e989350b4a))) (q (q (w 0x14bc05482dd0cb6 0x1f4144812b0e72 0x33414186c30c6e 0x19fa023c0c70522) (w 0x24d42d2877110a6 0x2f40be87d30636 0x36dc01e412b8312 0x1e3a01ec1890256)) (q (w 0x2f40be88c91b6e 0x7436e865b01de 0x1b7421e865a8257 0x4ac0c18677003a) (w 0xa440638047007a 0x258a01ec283019a 0x58c03e86370306 0xe4c0b380ef017a))))) (q (q (q (q (w 0xaa44ff86dd0d86 0x11e00e803d053a 0x196c1c9818902fd 0xaa44ff86c3008e) (w 0xf600e803d053a 0x1f4c1c9892b1cb5 0x19f2023c189191a 0x2f402386370152)) (q (w 0x166c19f40478d86 0x12a433b40c786b2 0xf40238123018e 0x2f40be82a6807b) (w 0x271a023c6c30ed6 0xe2402340c799ce 0x8d407a40478ed6 0x19dc1ac89a2819b))) (q (q (w 0x1d1c00e86dd086e 0x1f1a095c65b04f6 0x2f40b3817f80fa 0x18dc32d801d0dba) (w 0x1b0c01e80470256 0x1e1a01ec0470faa 0x8d4361803d017a 0x1f40548542807b)) (q (w 0xf437a86370e8e 0x2f43a9403d8d86 0xf40c7811302fa 0x3d201ec2350d86) (w 0x3d601e804780ee 0x16943b9822f0de9 0x196c0b886c30e8e 0x11a089c03d0e12)))) (q (q (q (w 0x1b0c08987650a52 0x62c24d4047807a 0x93c3b58637087e 0xf438486c304a2) (w 0x169437a4113808e 0x1c2403b81790257 0x14a43b28113007a 0xfbc31b899b0cee)) (q (w 0x148c3b5852f0e72 0x3d439280470d86 0x11e3ce876a807b 0x147441586630ed5) (w 0x1d94255803d1cde 0x44e1c1870881eb 0x12ac42585b71cdd 0xb4013842a8307))) (q (q (w 0x327404880f4805b 0xf410185a51096 0x130451a40f5819a 0x10d412483bb082a) (w 0x39bc28e876b085a 0xf405e80cd1096 0x16943b280e90152 0x16940c1424f81ea)) (q (w 0x172c01e824f01ea 0x3d60be80bd046a 0x174c0a7c0bd029d 0x2f8438441838ee2) (w 0xd24438803c849f 0x1bd43b98677024a 0x1b7452089f48513 0x92c5f08709003a)))))) (q (q (q (q (q (w 0x9b4089429d82ce 0x1dcc14e82888227 0xc12144c6f50cee 0x19dc0b3828900f6) (w 0x92c08942898dea 0x2f40be89688227 0x63424b429d846a 0xbbe0c3828885bb)) (q (w 0x60c1fe8af302b1 0x1dac58683130566 0x19dc12f826d04ca 0xd241ca83931916) (w 0x1c941778c490682 0x1c220c1c329007a 0x44a0c1c18319ea 0x1dca089c03d017a))) (q (q (w 0xbec3b843438306 0xd0e1a186f48713 0x7bc10281830de9 0xaa43f74183807a) (w 0x106403183ba886f 0x169465186f4887b 0x136465344a98152 0x13960e385da89a7)) (q (w 0x16de1238bf3082d 0x7bc1a145db8a82 0xd0e01e8245111a 0xbec36e895b0cb5) (w 0x177e174803d05da 0xba42ef8d530ee1 0x9b403b8709070a 0x92c054803d017a)))) (q (q (q (w 0x92c054824e8bbf 0x28045348158849f 0xd7c1c982b307fa 0x97c0c38265161a) (w 0xf439287c9049e 0x1efc45f81a082b3 0xff624d84970882 0xff40a783c706cd)) (q (w 0x1dac01e872504d6 0xa245b3824f0bbe 0x1bd411a877302b2 0x8d40a7876a82b3) (w 0x56407a8ad70bbe 0x1bd46168746829f 0x226c39c80a90b4a 0x566249843f0c6e))) (q (q (w 0x5660ac889b0539 0x23a428385090c41 0x60c1a182430442 0x169c09483490936) (w 0x119407a86f50512 0x29a4228867708c2 0x1d1c50083b70ee2 0x1c940ac869f140e)) (q (w 0x3d63b9814f007a 0x147439c88ed0ec9 0x3d43b587250a42 0x33401e814f1372) (w 0x4a6110850681eb 0x53e1bd807718f5 0x126a0acc18d0935 0x33a45ca820505de))))) (q (q (q (q (w 0x39bc15f803d04da 0x1dac2958739085a 0x3d43ae80cd0a3e 0x39bc45081828443) (w 0x60e37a877301ea 0x16e405481130a7d 0x1dac2958739085a 0x3d43ae80cd0a3e)) (q (w 0x93e29a8b94846b 0xafc1278ae10a81 0x14ac39c842d007a 0x3d43ae851f0ed6) (w 0xd1c0c182350b72 0x33411087090ee6 0x39bc2d280a90dea 0x4aa01ec0f5019a))) (q (q (w 0x1b7400e8709068e 0x3347378773007a 0x2ec1c4412b81ea 0x1c944cd84850cb6) (w 0x39bc3b987090952 0x1dc09581130d3e 0x2a401e86dd003a 0x33429587391136)) (q (w 0xa22054c0f50eba 0x1f5473780a90b4a 0x1d74066852b0e72 0x3d43ae804701ea) (w 0xf436e801d00ee 0x1c0201ec0bd02fa 0x169437180790ff2 0x1fbc415807b01d2)))) (q (q (q (w 0x81c5154047803a 0x740e386fd008e 0x2ddc0f58c00808f 0x71c00e8e6d0486) (w 0x192443b86268153 0x3a455980ff0112 0xa34154898d145e 0x71c37e80790136)) (q (w 0x742d285a1008e 0x246404b40bb80f6 0x1a6c004800f01a6 0x6bc1308bc1053e) (w 0x11c0e3882b0176 0x2ee2d285a10bde 0x35fc146896b1319 0x742f780bb040e))) (q (q (w 0x168402385a5038e 0x26c28189648177 0x39b412182a903fe 0x1ac40e380470176) (w 0x104429f4047803a 0x39b40e3896f060e 0x2ec40b85ca8177 0x11c255807900ee)) (q (w 0x102a05dc01d0d62 0x11c38286ff167a 0x7435883070772 0x163c4c987d0817b) (w 0x1e403b82bf0176 0x11c25587050966 0x2b2405e40bb803a 0x8ec5fb80bb0b7e)))))))) (q (q (q (q (q (q (w 0x11c25581c700f6 0x136a05dc01d0d62 0x2f600e86b1038e 0x1bfc07f89390c91) (w 0x9bc29c8627082a 0x263407480bd183a 0x21cc6bf800f00c6 0x1e440380bb048e)) (q (w 0x11c25587cd038e 0x2ee19c801d0d62 0x2f600e86fd095d 0x83c0d380f71171) (w 0x24e437f40cd803a 0xc0431384150c92 0x35fc137853900b6 0x25bc0668bbf00c6))) (q (q (w 0x3a43e686fd00f2 0x2da40178965017a 0x12ac18380bb0fde 0x7435881c7008e) (w 0x35fc5df8a2a805f 0x25940e386fd0606 0x11c25580bb16d2 0xbe017801d0d62)) (q (w 0x1bfc491838712a1 0x3a441580790122 0x243c60e826f0c4e 0xbc12180470956) (w 0x16e00e86b1038e 0x2cb402d81010351 0x90c37e8c1d04c6 0x12ac4f8890f038e)))) (q (q (q (w 0x74358802f008e 0x1bfc1a5862680b7 0x40434480910112 0xafc02d858f0fa2) (w 0x27c418383b90966 0x20ac03d80470956 0x16e00e86b1005e 0x189c1a58ac90dfd)) (q (w 0x2cb430182610e0e 0x16c55d87ef0552 0x20ac121890f00f6 0x12ac18383b9005e) (w 0x7402386b1038e 0xa5c08087ee805f 0x1ac404980910d12 0x21a202dc02f003a))) (q (q (w 0x35c3868701027e 0x168c0088cf30566 0x9fc04b8bbf04c6 0x1e600e80270dfe) (w 0xaa430185610151 0x1c140f580790fde 0x71c017805b008e 0x19a03cc01d0d62)) (q (w 0x19240b780d7027e 0x4467982b30602 0x12045df82630b46 0x1e440f802b012e) (w 0x1ac40e3802f04fe 0x19e00e862700b6 0x2da4736828f0c05 0xbc358806700f3))))) (q (q (q (q (w 0x17fc3834067803a 0xee41a540a98c4e 0x205c05487048177 0x16c37f8067008e) (w 0xf1c37f405b803a 0xa040f3881f0176 0x20ac10c86270e0e 0x1ac40e3805b048e)) (q (w 0x1e2c24b4067803a 0x1542c8801d01ae 0xc041598cf300be 0x19c1348b2d00f2) (w 0x16c123882b0432 0x74358802f038e 0x9a4596828f1456 0x20ac123821900ce))) (q (q (w 0x1ac40e386fd00b6 0x1bfa02ac01d005e 0x207c1e3805b80fe 0x1ec123801d03ce) (w 0x164402d405f838e 0x17c596828f1456 0x1ec41582470432 0x71c37e862700aa)) (q (w 0x156017801d0d62 0x22a4380890d0dfd 0x22441581ef00c6 0x1fbc02387051baa) (w 0xc0c0e3896f093e 0x2cb4017828f16d2 0x1ac4137826104ce 0x28aa023c055003a)))) (q (q (q (w 0x2efc4de8689052e 0xbc02a80470486 0x7437e86b1038e 0x1560b783ec808f) (w 0x197a02dcd0f06c5 0x191a02fc65d0b9a 0x7432240678b4a 0x2ee3e4861a8153)) (q (w 0xddc322801d0ba9 0x3365618656817b 0x19742e686550b06 0x34e2d2806b0cbe) (w 0x18f40c385b10c91 0x1f5423e86511c8a 0x193a07ac65d1136 0x160c2e680f513b6))) (q (q (w 0x3d61b986550cba 0x3d407bc5a10079 0x33406986470cbe 0x19742c1865f0b9a) (w 0x34c32383730caa 0x2e442238576819b 0x18f207ac89b0926 0x22cc534850910ce)) (q (w 0x11f406986470b9a 0xf407a80d7085a 0x197432f80cd0ad6 0x1b0432040d38c9a) (w 0x34c1d9811394b2 0x3d406b842d0f4a 0x1934066856b007a 0x6a066c65d0cbe)))))) (q (q (q (q (w 0x125c07a8029109e 0x193c29580cd0c9a 0x59c49140d38caa 0x184c06b8a088257) (w 0x2822069c0cd01a6 0x44e32683b30226 0x190c0c888890151 0x252054c07b0122)) (q (w 0x2ac054819104da 0x157430c824b082a 0x1f5432a80a9876e 0x1e94089889b14d2) (w 0x334069864d085a 0x60e61b85c882fb 0x16740c185a30d35 0x5f4228845708ca))) (q (q (w 0x5f606680d31136 0x74460883ad1599 0x192400e8add0c8a 0x16741dc82e910ae) (w 0x1954228845708c2 0x226c20180b10f4a 0x10b418e87d502ce 0x5f450284cf0152)) (q (w 0x1e940898a690c7a 0x34c44d87d5085a 0x197c3268655019a 0x336216851a8153) (w 0x118422888631389 0x279c30d40d38926 0x59c4ec8649031e 0xf4503865d00d6)))) (q (q (w 0x29a431e8651101a 0x124c24d80d30786 0x2a4066864f0cbe 0x30b432340d38c9a) (w 0x1fc5f586570b4a 0x2a4066864f02ce 0x10fc30d841b0c9a 0xd24033411381a6)) (q (w 0xee44fb8657145a 0x1214228863d08c2 0x1974089849708fa 0x106c05480cd0c9e) (w 0xf4069864d11b2 0x678cbe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,74962034928262032564641824),(5,810744151738220686),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(13,8590901358),(14,1581239),(15,123615579938423446062776352),(16,136904701501641),(20,136905372213377),(22,1058448728514551943),(23,1089998115698114606),(26,113812541128848),(27,842273747646120104),(28,873798944634888330),(30,1982578),(32,1080966727188471920),(35,127005874454574),(37,70376663924814),(41,58033752292059892903313430),(42,279249017098125329),(45,75264524642091273853288628),(47,136349643448344),(51,9150675064171113701400),(52,1121499123834839191),(53,63),(54,936862535705043083),(56,43433863675930),(57,1080962878159519873),(59,1572993),(60,8966203114338980913327),(76,113261375783055),(77,98968060395688),(78,11677450286),(81,100065759412247),(82,7600896307067823063062),(83,6789090952341408063631),(84,132506587430936),(88,639039),(89,43435675926575),(90,6862891425135704932366),(91,435805674616520401644369838214),(92,16241319991),(93,873784649573400592),(94,10201063448),(96,2312442300960211771139970346336296),(97,128658297176175),(99,1121502422705201312),(102,132506654990530),(105,132505111035928),(106,7748434236364347834515),(107,16309264590),(113,126457797525704),(114,7600896296072908234784),(115,995394484165582994),(122,1094507216039018690),(123,1925234),(125,8929061901823173140615),(132,1121529362283692178),(133,495439944777654286),(134,1121528813870080169),(138,9150422813657874776121),(139,563013732679901276),(148,8707921672962181513359),(149,725122974876876817),(152,584378731421040985658298343599),(153,1116998272918863936),(156,136905371951218),(157,576525631073411134),(158,116562259992770),(159,544750443661985150461935739019),(161,1080990366889271354),(162,126457662636143),(163,16309198998),(167,35738154885145),(170,72542633429225173632286752),(172,13960224921),(174,1121499123901980838),(175,34087008157718),(176,34087008157710),(177,34087008124942),(178,30238314774542),(187,13893132430),(188,4722659249284238778385),(189,4722659247634904195089),(191,2287643988960160718865),(193,1094501168121028786),(203,108857758539808),(204,194621209362531),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,1040445326396309638),(209,6494042137343201378326),(210,873791246241448070),(211,873793445264703622),(216,7195099482442398113937),(219,10846928735012546469894),(220,101167352160403),(222,126451823632439),(224,1121499123834757255),(229,386283236751202113364898873368),(230,14295687315),(231,1035923583082487942),(233,936862535235518603),(234,21269879245223013181600171728495181838),(237,98967590600871),(238,100617193595030),(240,9150436343705391923329),(241,132499137585207),(242,1121498023584948377),(246,136355549880457),(248,450647957179637375412354629649),(250,70729023460508926341406892),(251,262473513392659557448776220682),(252,14905446625006609326090),(260,131953811882113),(261,105563586428961),(262,113813212414094),(264,16644964481),(265,124806650757288),(267,869290946961055897),(271,481935193411280955),(273,1121528813870252205),(276,869290946692645017),(277,72544183072838549678710838),(279,4612095881731566329888),(281,9187564045425672847533),(283,33248374904214966652682257),(286,55310643913882841787924506),(299,71032878224385271357874344),(300,16309141664),(301,806213058883444765),(314,8486339999517479657504),(315,62125561430033),(319,113259563843727),(323,11289668611578937106450),(332,851282596369686674),(333,941312800562167878),(336,131951865372700),(337,1802321),(339,576525631073271855),(341,128651182596171),(342,1022375945392742442),(347,6973698021710187667606),(348,6457126128998823493654),(352,1121529914053157040),(353,1121528812528042168),(354,72540862375135072578109472),(355,8966158065149641506958),(357,134706416476306),(359,9187559534127987941570),(361,6161743979463571816470),(366,14765531289),(367,132506923630797),(369,50583642456123),(370,1035930730914758803),(378,8929061902373466005673),(382,126456052023415),(383,508942496047685664),(386,32437740740622),(387,1040455772025577647),(388,9150449853955188408377),(389,833266547921461338),(398,136905372598441),(399,136905372786883),(400,1116998273120780440),(402,1116994424628682904),(405,1121529914053157037),(406,32989308665882),(407,3712052378169726105789533627088910),(408,62569069307998211073687698),(409,1080964526017429616),(418,7600923335263932358715),(422,13892821137),(424,102816686727315),(425,79173159346191),(436,3549842618942379305518529517977622),(437,1085496714558021771),(438,508942495175229478),(439,837755296557563926),(440,6899915548466227757198),(442,463901001343385614),(444,102265050628118),(446,105563585986593),(447,6862913961276924706871),(454,13288923274),(455,571986937804114269992246542368),(468,74962256293718160435437736),(471,9187573055923462529205),(472,9187573051525416263866),(477,1053956125546889354),(478,1837524727892598790),(480,1053947876390813729),(482,115462211027079),(485,127008761045127),(486,1035941177416278150),(490,9187568551774012473544),(493,74959156763271189135605788),(494,837755302731825184),(497,269902967976462551764787347462),(501,72543149739873364091256849),(502,279249017567887377),(503,13892788369),(504,68725584314397),(505,1089999768120721472),(506,1121517817277571266),(507,1117005965943611470),(510,72544072491484092462006416),(511,644073574545883183),(512,8154384220769223819403),(514,495439944778072134),(515,4169446095851635728398),(516,495439944778039310),(517,495439394686681102),(518,83017490235406),(521,126457931743432),(526,508942495779250208),(530,954878033860771985),(532,1085496166949920910),(533,1058448728514674830),(538,78619242397718),(539,8523229028602338467990),(540,8523238035801190285451),(541,8855270421928506237040),(542,1053956125547126926),(546,1117024664419237999),(550,1035930181091385402),(551,133055135768722),(566,837748698682490902),(567,114909703749777),(568,1089998116437098653),(570,50583642456138),(571,105563586494497),(572,50583642390554),(573,50033282596890),(576,1085468127255666827),(577,1058442681200550027),(581,4612167953620597448730),(582,614073271218727776875710906400),(583,9187523452546557943868),(584,102265050628110),(586,7121294495597542572193),(590,106115221545105),(593,14295441555),(595,1466515),(597,16242262243),(598,15705358563),(600,134706416476340),(603,8634008563437687357575),(604,1121529913986040021),(607,544997684231520303),(609,7121285482350973812889),(612,95662813724687),(614,1121528813870244013),(616,927827290380312637),(617,9187564044875917033643),(618,563014832191553595),(619,8855495627750747005067),(621,136901480063142),(622,1085496168560328873),(624,1121523314097250473),(626,8523238035801190350995),(627,8929264576999940276363),(632,1117021362663121002),(633,128650243309635),(634,8855491110949664440362),(635,8855473063568490938479),(638,25840670916625),(640,1121529364297343187),(646,355820107844632593),(647,1116991675178483841),(651,1080992567255072880),(653,127007553347778),(670,96218407903247),(673,50031738748942),(677,9187568551774012547272),(680,72542411870126360171380761),(683,8486322025807343861928),(684,1080977167783157775),(685,9187564043223227007144),(687,107215268880409),(689,131953878499355),(694,136904701403248),(695,292768062317445134),(696,136905573703833),(697,1116998272919207993),(699,126457931768014),(700,75264561576121164908560528),(703,495439944778072081),(710,15053083661530871676982),(714,1040445326396350602),(715,78619443724310),(717,869298093652418713),(725,1085496716705276043),(726,58032498107127562383130638),(730,9187564045425673101506),(731,70427603770432002836521102),(733,75264524655623515695136942),(736,83017288908814),(738,616566985868164850988013240472),(740,1094498969097773234),(741,70376663924798),(744,1802273),(746,1572927),(747,7600923345158597246998),(748,101716906614955),(749,72845455409661261185933454),(750,14942159955973048975366),(752,12282388627),(754,102265050898493),(755,14462787851172166025270),(756,136905506611381),(757,102816619479187),(758,3285287),(760,3219811),(761,8560329705972183711912),(762,7084252321034669391886),(763,131955691208861),(765,1035908187906162790),(768,4612194984015260246045),(769,1085466478256726191),(770,8634008573885799587975),(771,576527280139722814),(772,576523981604479031),(773,702641815480746012),(774,136354878414967),(775,1116972981198831736),(776,1053922586415644778),(777,126458669940936),(778,4612167936026263920666),(779,111606604980283),(780,1679563),(782,1117019165250486383),(783,576523981403512894),(800,684627416971264024),(816,1080990367291924544),(817,8892371099300633428145),(821,1040455772629549230),(825,1085496168560582832),(830,279249017567920145),(832,100066296062006),(834,837749804301860922),(836,864771402066083904),(837,74962293200719307437859016),(839,927821796849270862),(841,80273610948698),(843,109964183208093),(844,106115221594269),(847,132505983885488),(848,680086978804580369),(849,1053968769527701568),(851,8486434621845811880075),(853,4685689757393953524971057843757088),(855,517946396499173401),(858,14765531293),(859,355816808303009809),(860,131956831387759),(861,114363102224523),(862,1121528812326477993),(863,2150183024130998385228195511517224),(866,75262716644991569742758032),(867,85765866651662),(874,72846377683817300659396768),(913,9187564043223428407462),(922,8634004010904221769771),(935,614091105900292568730232733890),(940,1053968768856678506),(955,1094489622309257366),(956,1117021360918298703),(957,131956832059503),(958,531485236149411907),(959,4612203982416274448413),(960,544997684231815238),(961,131956831797359),(962,4058562945784431853585),(964,409860005374984217),(966,1058459725644046478),(968,1094503917638443206),(969,105565331505198),(970,72845455256518530608226440),(971,126456320278555),(972,35736275566606),(973,8486326530506415587462),(974,576525631073607742),(975,1085468127255675049),(976,1035941176476033082),(977,9150675063626660593871),(978,13960339591),(979,596758433233301061579059953696),(980,101167351095319),(981,64878568546366),(982,1121529914053157045),(983,131957100691567),(984,128657693196474),(985,136354878374007),(986,116009685147786),(987,414381199000559645),(988,116010826260627),(989,113812742217870),(992,14027399318),(993,8892285520462017511618),(994,58034195288669679358836796),(995,279253415614423054),(996,13020405905),(997,131955220815950),(998,1044962122311065775),(999,9187564043226314105007),(1002,16174932128),(1003,4722659249834732945440),(1004,1085493968866181280),(1005,16174882976),(1006,707150362641645626),(1007,80273610948732),(1008,8486150854382591680561),(1009,1117019161492611191),(1010,1080994216724144288),(1011,16644055130),(1012,819735405792378934),(1013,9187523489386238115992),(1014,869290946961080477),(1015,1040432131183337622),(1016,1121502422705234089),(1017,72846488431801645016768544),(1018,136349106577424),(1019,1080977173152391232),(1021,1597590),(1022,72846451475293346767110286),(1023,1117025761380720704),(1024,1085495066498539680),(1025,1085473625686343855),(1026,105563586265121),(1028,1121502420356202632),(1029,1121528811319795872),(1030,1094501717876801730),(1031,927827290380312609),(1032,5756041755717075517473),(1033,1116978478152376347),(1034,131951596937240),(1035,1053955575388168256),(1036,121508719665298),(1037,107212853870625),(1038,614076597019353569527541760152),(1039,1044962120432017583),(1040,131956831969391),(1041,8154330176473512747144),(1042,4612194984015730270287),(1043,783676368243613728),(1044,1080992565912526906),(1045,1040432130981970062),(1046,815239503753166984),(1047,8486340029205837258813),(1048,1703969),(1049,3357663223379833045009),(1050,1053928081825734717),(1051,927847088032440384),(1052,12885868654),(1053,15503745190),(1054,869290946961080462),(1055,128656685785178),(1056,1085494515534741673),(1057,136351925149754),(1058,409871000960999441),(1059,85216312082446),(1060,12483526683),(1062,1053928084376207393),(1063,16241320039),(1064,1035930179346415643),(1065,131957100232815),(1066,596757829619333361351267836049),(1067,4611978786491785805853),(1068,1085497266461335697),(1069,517946946456313882),(1070,1085496168627437740),(1071,8892384587557446713513),(1072,864791193677381665),(1074,851282596570955932),(1077,4722929496600848326685),(1078,563012083009683516),(1079,102266795638811),(1082,433330398336668531378723717152),(1084,8855491103256975245371),(1085,13893034119),(1086,72542633375181981325058062),(1087,9150639005139001606187),(1088,72544220182532472010277034),(1089,1085484072456282306),(1090,1080949679992610849),(1091,1035941176878686272),(1092,463901001410535438),(1093,544971292731113504),(1094,1058448728581857422),(1095,4353949569234174959671),(1097,545000429789265945),(1098,103915594293390),(1099,932341341543014539),(1100,1121484828371329052),(1101,16175038671),(1102,136905372541043),(1103,4169256928722756698129),(1105,72846377854976078946623658),(1106,13893181590),(1107,113813145346198),(1109,7084252354570109820987),(1110,126457662529626),(1111,535964092939321361),(1114,132506990534832),(1115,4612231018861204095058),(1117,126456051982426),(1118,7084387452663326171179),(1119,121509726716039),(1120,136905439903956),(1121,136901480038553),(1122,33248374904215516744073233),(1123,1080969473349779489),(1125,1121530463741853896),(1126,1058459725174530187),(1127,136902151053472),(1128,132505044336838),(1129,106115020226720),(1130,7121280982050149761170),(1131,131957100494959),(1132,132505379938498),(1134,1679520),(1135,101166680899713),(1136,4722929492202801815581),(1137,1117019164310954048),(1138,13490462865),(1139,132504171577501),(1141,562985691509047322),(1142,8671010159969885872262),(1143,127007620407462),(1144,4464404833902378024992),(1145,531455546046693398),(1146,130307833176236),(1147,1085497268072095913),(1148,563012083009732682),(1149,1121502422705283248),(1150,1121528813870252208),(1151,32437740716054),(1152,50031738748950),(1153,70376663924795),(1155,123615100178949695544115210),(1156,50033282596923),(1157,1085496168627806416),(1159,1040455770481967273),(1160,56219662807054924290195473),(1161,32437740740630),(1162,85772108693537),(1163,420946162240590353992505843771),(1165,2596420806301637351269001584705553),(1166,7084252366119948566561),(1167,900821639964467334),(1168,13960224925),(1169,355818457570394129),(1170,1089987120515678387),(1171,4612194960923368488992),(1172,1085494518957400233),(1174,1080943082922696719),(1175,72846414644858892733243558),(1176,69517404051404735983771680),(1177,15503843351),(1178,1085473625619144864),(1179,7084112733087063343133),(1180,355818457100632081),(1181,562999985160208413),(1182,6825804249768716009504),(1183,1720455),(1184,562999985562935346),(1185,9187568541326168752288),(1186,819740904289173527),(1188,106115490029721),(1189,8929061901823173116039),(1190,69517846773262505013010464),(1191,10738647185),(1192,12282200097),(1193,1080990366620901488),(1194,5313220789615225954336),(1195,52896629553241570008326176),(1197,1040432681274695833),(1198,725148263845945392),(1200,13960339651),(1203,136905574195431),(1206,195),(1207,9150666051479267647654),(1208,75264561576132708304060583),(1209,16242057417),(1211,927847086018904097),(1212,720662262310920328),(1213,355818457369100305),(1214,70126220807211690409509038),(1216,15503868111),(1217,1121528814205984976),(1220,4464404833902377828377),(1221,132506856513737),(1222,8929061901822569136274),(1223,75264524556531677361733805),(1226,355818457570426897),(1227,684613669854126137),(1228,563014831989858366),(1229,132504171552921),(1230,4464404833902378016800),(1231,1053956675907190982),(1232,58033752512761016609267776),(1237,562999986166915101),(1238,1121529914053157077),(1239,106114483200145),(1242,6973711529761297465501),(1243,8486322008206566809616),(1245,9187564044875917402320),(1247,5030513005692433030325005328023584),(1248,15503646855),(1250,16242081990),(1253,136903493353653),(1254,7600900817820719300686),(1255,7158178969948368552070),(1256,1085494518957547718),(1258,837748700830187535),(1260,4612231017210325770269),(1263,132501620662305),(1264,132506990485703),(1265,7158129430352400441490),(1268,6899911046515666509959),(1269,132506990485680),(1270,1085495067505336465),(1273,409845160223096846),(1275,481935193277063238),(1276,136355683680375),(1277,127008761258150),(1281,1121502421899804825),(1282,136905439903965),(1283,1121529364297343197),(1286,25840670916622),(1287,32989308600349),(1289,9187564044322335940742),(1290,136904768495769),(1291,136904701304985),(1292,1117021364273741935),(1293,136905439715529),(1294,72844680538322124993282214),(1295,128656685891695),(1298,16242041033),(1299,1089998118249316509),(1301,58639654561377445085495434),(1303,101167351849095),(1304,563016481593212990),(1305,16308953235),(1306,1085496168627699915),(1307,576523981604839483),(1308,75264524655613069059784898),(1310,563014832191529022),(1311,8855473078960982507582),(1312,32439284244505),(1313,563014832191529019),(1314,1085481872359006368),(1316,121510196502728),(1317,15503843475),(1318,127007485812883),(1319,136904701190297),(1320,72844680538322124993249419),(1321,1121530463137489065),(1322,116562125668512),(1325,120960507830466),(1327,13892763783),(1328,1053955574717079606),(1330,35737282199569),(1332,121509458231453),(1333,114362632650909),(1334,7600896307069098254368),(1336,819754099772031030),(1337,927841586246377526),(1339,32437539381270),(1340,6863008500583537836054),(1341,1085463729074946190),(1342,932356186829086859),(1343,8486322025257252274310),(1345,1085463728604979342),(1348,120960171901073),(1351,106115020071065),(1352,8117409665079062012051),(1354,7121294492848293650486),(1355,927843780974084118),(1357,7121294495598012334134),(1358,136905372541104),(1359,869296444452053046),(1360,409861653098897422),(1363,6161707950666083065870),(1364,770176016601333834),(1367,4058765635257266298927),(1368,9150670557827942441133),(1369,873796744135131270),(1371,4612194960923368357905),(1372,16242204859),(1373,1040432681274695830),(1375,7158124910807975280774),(1377,576525630670954558),(1378,8523413684433464967302),(1379,8375353297447588159543),(1380,127008761307302),(1387,15503843478),(1388,936862535705018507),(1390,136903493427381),(1394,127008760782983),(1395,7121294495597609738408),(1399,1121528813870399654),(1400,995410430507106461),(1401,995409330122784925),(1402,124808261623946),(1404,71333560143779537324466315),(1405,136904030462136),(1407,113259361722383),(1409,927843788289327131),(1410,1080966175620202523),(1412,927847080649941007),(1417,4612167953620597694493),(1418,837768498281513018),(1422,810744701695393960),(1427,56826413423925238221193362),(1435,864770297587572761),(1439,127008760971335),(1440,6862977020473640075402),(1443,1121528814071316649),(1445,1085495067773780144),(1446,1035929631335964806),(1447,100617260753031),(1450,1089950282781990928),(1452,14228390044),(1453,56826413423925238221193367),(1454,869297544769216672),(1455,842269348727054478),(1456,851283146326794409),(1458,14832705692),(1459,13490192540),(1460,1040432681274720431),(1461,1121502421899878560),(1464,115460935975058),(1466,1085497266461483177),(1467,1040455770549117063),(1468,792729753027223687),(1469,1044962120163614886),(1470,116562259886225),(1475,1053944579802652841),(1476,1121528814205984944),(1479,96768768688143),(1480,132505916833986),(1482,8597218666330316988586),(1484,9187347845152077373612),(1486,8929260076152112398536),(1487,1121523315976298665),(1489,113813010899089),(1492,1117024664621293736),(1493,74962293182682366792278184),(1496,1080981022584717456),(1503,96768768655499),(1505,941344690761965702),(1506,132505177284623),(1510,136904701386921),(1511,136902151209113),(1512,9187532497135450030186),(1517,68723436568605),(1518,927841582420713487),(1519,133055739748507),(1520,562985691509030944),(1522,563008783400951837),(1525,481935193277063182),(1527,12953395353),(1528,4612231017210392879133),(1529,128106460790951),(1530,106115221553305),(1533,106114684625049),(1535,1121521114201645228),(1537,4612231017210392829981),(1544,810742502202212376),(1547,1053941280395296874),(1549,16242204843),(1550,9150666051479267508390),(1553,1080981022718935184),(1556,828762948898177171),(1566,85772310077578),(1567,7600851288121161212048),(1568,98967590625448),(1569,927840490828922958),(1571,1058442681200779430),(1572,32989308600346),(1573,128658296397871),(1575,10469466139),(1577,481917598943272974),(1578,75264524642109965081100456),(1584,8633913996085943459883),(1587,5387070839943004946446),(1589,810742502202146832),(1590,1035926881885814886),(1591,12483674158),(1598,873792346222944394),(1603,43433863675926),(1604,128656685785135),(1605,869298093920878737),(1606,869297544030847121),(1609,78621188775968),(1610,6863017558368784269427),(1613,842269899086766219),(1614,932341891634380939),(1615,797205857883873312),(1617,562985691509096480),(1620,132506990280849),(1622,13892845713),(1623,106663366598801),(1624,563012080190840849),(1625,4611978786491987329056),(1627,4612230989720387510304),(1628,6161892629038070423602),(1631,1121528813870244016),(1634,94012271190042),(1635,136905506693301),(1636,562982392370012186),(1637,116561252974737),(1640,1085473625216540847),(1645,990908479274483857),(1647,4612194960923368480800),(1648,833234654902837280),(1650,517946946456313898),(1652,132506722099376),(1653,136905573802137),(1654,851243555451494426),(1657,103916131229862),(1660,75264192136757357949976608),(1662,14765203601),(1664,1085489019251589277),(1671,1121528813870096557),(1673,932341341542989959),(1678,126457662529583),(1682,824254950418858126),(1684,131955220668463),(1690,1080949679992610877),(1691,131951865233435),(1701,409860004838113297),(1702,1116992773615968284),(1703,864726316786909198),(1704,7600923351755667136544),(1705,136905372786872),(1708,136355684073591),(1713,1117025762320244814),(1717,136905506594969),(1718,8154420235271450837128),(1721,136901882740917),(1723,810742502202245148),(1724,1080962878159519856),(1725,1085496168627544240),(1727,98967926169768),(1728,8929043885775195013239),(1729,126456051982451),(1733,136351656632410),(1735,8855491099955487432747),(1736,136351656673399),(1738,927843781712404495),(1741,1116994974384054330),(1742,409861652897472526),(1744,1035927980054863896),(1747,8854941601973519376416),(1758,102262903144462),(1763,12483264539),(1767,1117019163908300858),(1779,1040445325389774995),(1782,1053944575707963435),(1787,1080990362393010288),(1789,1089997567486255182),(1793,1085496168560468137),(1807,1040455771018895529),(1809,869297544769216688),(1815,106663165239441),(1826,4612231017210325721117),(1828,837755300987248698),(1831,83572548124705),(1835,1080949682677350433),(1836,9150454359204419666040),(1843,56220806559243337013362746),(1844,7158178974346951868550),(1846,1040432681274704047),(1848,128658296504431),(1850,1035907086582145039),(1853,55616786528941771397922950),(1856,1053968769125048378),(1857,128658296397914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574642 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x334327806b0255 0x10fc30d864d0152 0x1194074849701a6 0x2a40338a070a02) (w 0x27dc32840678ca2 0xee42d0864f0cae 0x2364033844708c2 0x2a406680d30836)) (q (w 0x96401e40678c9a 0x274476864e8153 0x148c29086570caa 0x34e326851d0a3e) (w 0xf2c2218ac70c89 0x195404e893f1382 0x44e28f852301a6 0x19340b3847108ed))) (q (q (w 0x196408989028257 0xf403b80bd00ce 0x197c1a3838e8227 0x2f403386590c9a) (w 0x4ac2c486450c92 0xf408985870caa 0x5cc05d41138c8e 0x2ee324864d08ee)) (q (w 0x195404e84a50795 0x147c29180d30cae 0xfe4406412b8a3a 0x123c1d884df076e) (w 0x33e20bec34708fa 0xd1c05e80bb00ee 0x186a0d4c6490c8e 0x7464938b7d04ba)))) (q (q (q (w 0x5f424981a90762 0x191c324864d0cbe 0x19c32c81130176 0x192403b89be82fb) (w 0x193432f8347071e 0x2f405d86470c92 0x5f60be80670cb2 0x110c249847d05c5)) (q (w 0x186c074842f08ca 0x191c3288d4b1202 0x185c20a41a98176 0x28cc32080910ca2) (w 0x4f46d0847d0f4a 0x193425c85cb14b6 0x44c095864700ee 0x2740be80670cb2))) (q (q (w 0x197a0d4c0bd0352 0x6a406b849303a2 0x172c2c1865d0972 0x191c32480770c9a) (w 0x196405e812b0176 0x44c0be865500ce 0x195a089c5a30177 0x1964436817d8b4a)) (q (w 0x197c23e80bb00ce 0x74609386508353 0x193c0be84a11049 0xf45138a250caa) (w 0x18f453486510226 0x193432f81a9069e 0x2ec32480670cb2 0x193c0168a5e8353))))) (q (q (q (q (w 0x14840698657013a 0x5f2016c51d0a46 0x2f405d80d3947a 0x5f632f80670cb2) (w 0x27417481c702b9 0x7fe12e891b070a 0xe0c12884390139 0x18f40e6834f0c82)) (q (w 0x186c3e48b7d015a 0x191432e89c103fe 0x213c05c85810caa 0x59c0be8113007a) (w 0x192c31f8493092e 0x192403b864d0ca6 0x196405e80bb005a 0xb60d4865f00ce))) (q (q (w 0x2ee03f810b1245 0x7432280b901a5 0x19c32c865f017a 0x7444bd40b9805a) (w 0x168c05c40d38c9e 0x59c0c781ca8173 0x35c085c4970d6a 0x2e4323802d017a)) (q (w 0x2f408541138c9e 0x2e4323802d0c9e 0xfe44b984408217 0x19443bf865e82fb) (w 0x42c0be87c90c7a 0x19143268113007a 0x2e4323802d003a 0x1adc30d410b80ce)))) (q (q (q (w 0x24840b3818f0c7a 0xb4327810b0936 0x197a085c0b90c8e 0x44e01e82851992) (w 0x18f4092801d0c8a 0x2e4323802d1242 0x146c6d085ca8353 0x6a4095865f0b9e)) (q (w 0x2f403386590c9a 0x4ae085802d003a 0x7432284b90225 0x1ad431e8125027a) (w 0x19c085812b059e 0x2e4323802d0c9a 0x44c1ee8ad68227 0xb3c24b86b502ce))) (q (q (w 0x19c326810b0256 0x42e05c802d017a 0x3a40b389010ca1 0x10842178ad707fa) (w 0x2e4323864d084e 0x391432f411380ce 0x19c2fb863d0ca2 0x42c32e80b90c8e)) (q (w 0x1f0465c84ca8257 0x2ea0d4c3d107ae 0x6a422088dd02ce 0xa140958b7d0c36) (w 0x191c05e864d007a 0x42c32e85850172 0x106c016801d0c8a 0x1964089864f0a42)))))) (q (q (q (q (q (w 0x2ec30d412b80ce 0x35c24b8167031e 0x44c32785210256 0xb40338659017a) (w 0x3a43bb41138836 0x18f430d891301a6 0x19340b38187031e 0xb405e80b90c8e)) (q (w 0x197c12d863c81a7 0x4f43288a690306 0x34c24b80d7084e 0x44c05c86470c9a) (w 0x34c51b803c81a7 0x191c08986550a3e 0x19c32c85d30172 0x1eda033c10b0cba))) (q (q (w 0x3a423286510886 0x124c23e80bd02be 0x61c31e812502ce 0x191c01680670936) (w 0x216c01e402d8172 0x188c03f86d080cf 0x18e403f873a817b 0x34045b387d881a7)) (q (w 0x151425585bb092e 0x7411681390052 0x42e3b1871d00ee 0x42c43f85cd1bd9) (w 0x2f445ae4113845a 0xa44058935182e 0x44c3b485cd0ece 0x1da2089c0770ec6)))) (q (q (q (w 0x1ca2089c1130b9e 0x1cf2095c72d0b9a 0x35c50341a987ee 0x25f42bb41cb8c26) (w 0x78446983930a72 0x1dc49a801d0a1e 0x380c30941d18256 0x4ac46c845103a2)) (q (w 0x126c24b87db0396 0x72e11680770faa 0x15e44a18c8d0411 0x237424b82cf01ae) (w 0x84403b896d0936 0x18ec2e7863483a3 0x1b842e786da83ff 0x742107c077003a))) (q (q (w 0x15142d341cb8396 0x1bcc110c1390433 0x72c6f688430b9e 0x1c820e5c11303e6) (w 0x1f1a11ac72d0b9e 0x16f42e78659125a 0x9662d1803c849f 0x16f4127817f0cbd)) (q (w 0xfb20bfc1ff041e 0x3bc05c424f8b7a 0x6340b3817e84b7 0x5fe0e58077031e) (w 0xa2603b818d00bd 0x93a05cc18d0171 0x1fd2127c1cb02ce 0x1dc127818f0052))))) (q (q (q (q (w 0x1b82127c17f0396 0xa4146c6df0b9a 0x2e214ec077003a 0x5fc14e824f01de) (w 0x191a05cc0770396 0x93c07780b9031a 0x72c0bf829d00ee 0xa3205cc11303e6)) (q (w 0xa243fa84fd01de 0x1dc00e81670052 0x5fe077802c8227 0x72e2de85b90f09) (w 0x93e03b801d0519 0x280c4698bab0a1d 0x12cc03b818d17f6 0xc8c192885e8513))) (q (q (w 0x1b42146c077003a 0x19943698b13116a 0x29c43708a95044e 0x4e418c810b19ca) (w 0x14c405c801d051a 0x42e15880770682 0xa2408582211085 0x42e0898077072e)) (q (w 0x5d4110c25b09f9 0x2a6c6bb8c6b1822 0xd6400e831b0632 0x42c1cb835506ae) (w 0x6a20bac0770226 0x6d40f58ce9046e 0x5d412781e10fea 0x44c0858357072e)))) (q (q (q (w 0x2e403b85bd0b72 0x1d842e6875e8217 0xd5c0f08e0302eb 0x84c2dd423780ee) (w 0x8dc014880b18da 0x1dc00e835706aa 0x1bbc67286d6846f 0x4e42a284ab0b76)) (q (w 0xd0405c8077003a 0x96e116810b046e 0xa2603e816b0609 0xa3642188131891) (w 0xa341af83610a1d 0x8dc12d81751c06 0x2e411680770216 0x63c24d410b8682))) (q (q (w 0x42c0bac43f00ee 0xe540c781128217 0x1052085c10b00ee 0x92c0e54237885a) (w 0x16ec4db80b90216 0x7409c85450956 0x1dc085827b045a 0x92c2de85b90462)) (q (w 0x231209cc0b90216 0x2e412585bd0b72 0x1dc085827b0fea 0x1f540d441cb8272) (w 0x9ec08981390396 0x1c42085c0770216 0x44e1d083a311a2 0x13ac1d983d30e9d))))))) (q (q (q (q (q (q (w 0xe440c683228273 0x1dc00e83950397 0x188c14486648463 0xc142e786f284b7) (w 0x59c0c382a1016a 0x1d8a05ac0770b7a 0x1d12144c7690b9e 0x1f40ff428d8b9e)) (q (w 0x42c0c780b5053b 0x63c0ff822100ee 0x83c03b8167031a 0x185437940b58216) (w 0x1be2110c76f160a 0x8842e7865f1482 0x1cc1b083570542 0x234c5b58a03072a))) (q (q (w 0xa24107821100ee 0x1f2a110c0b50216 0x7fc6298087195a 0x2e42de85b90f0a) (w 0x92c05a810b0512 0x74437c40b98442 0x88605a810b0172 0x173c05c81d10de5)) (q (w 0x2d605a810b0442 0x2e637985cf0df1 0x42e1d283ab0825 0xe8c562823511a2) (w 0x741d3800d0742 0x125a0e8c22d00ee 0x88605a85a1140e 0x1f543ed8613092d)))) (q (q (q (w 0x4a405b42218442 0x118410d8225097a 0x22fc1388451072a 0x824274817d076e) (w 0x28143f282cf1436 0x237424d88cf1286 0x1d2a05bc077092e 0x88405b4129851a)) (q (w 0x2de0e880b50b42 0x59c2de829d0f8d 0x2dc0148077031e 0x2dc014820f005a) (w 0x143c19188de816f 0x1da0e8c077003a 0x9ec65442219c46 0x10fc24d422580ee))) (q (q (w 0xa26299849a84f7 0x93c2de80ef00a9 0x8440ba87f500be 0xb7403b4055816e) (w 0x252428740b780aa 0x1dc0c6893503c2 0x204c2d0806682eb 0x93c4a48a8f0682)) (q (w 0x84447b81751086 0x143c02a8077016a 0x19e108807711ee 0x204c01e8ced0461) (w 0x9cc4f58a690b42 0x4ac05b8067035e 0x5d442180b5049e 0x154108807711ee))))) (q (q (q (q (w 0x14dc469850e80cf 0x1dc0c6815917de 0x5d613c8bfa816f 0x2d40338513016d) (w 0x39ea033c21100aa 0xc4408d81210046 0x116403b818d0a1e 0x2dc16e83b7044a)) (q (w 0x1dc0c687db02ea 0x1f6c27582df1002 0x19c05a812b031a 0x1dc02a821102ea) (w 0x8c40c811a80cf 0x2bc1ec80430012 0x2fbc24b849b1046 0xc6c0c68bcf1406))) (q (q (w 0x8e03b805500ce 0x58a02aca790da5 0x2d603f806782fe 0x2de1ca86d51af5) (w 0xa2403d816700cd 0x10b46748b750b6e 0x9b45fd824f003a 0x16f4011809d0422)) (q (w 0x2d43fa406780ee 0x93c1cb849d02ce 0x274108826d17f6 0x6a403b85bd0046) (w 0x5fc49c40b580ce 0x7ac2a0843f0fea 0x17c03381a9016a 0x1dc136824f17f6)))) (q (q (q (w 0x16f4011809d0422 0x9b446981d080bf 0x16f4011809d0422 0x176a033c05f00ee) (w 0x1ec03f81a9085a 0x274108826d003a 0x2d603b85bd0046 0x9b428782270461)) (q (w 0x16f4011809d0422 0x58a0bac05f00ee 0x59c0c787f5016a 0x1dc127817f00ce) (w 0x172424b40678b7a 0xcb414c8285007a 0x228c21688d904fe 0x20f45228ca9025e))) (q (q (w 0x1f9c10d88011562 0x210c1a0850f02ea 0x634261839511a6 0x93c095801d00ce) (w 0x274108807704da 0x17e02f85bd0046 0x202c5cc8d0f0aad 0x9b40148397072a)) (q (w 0x16f4011809d003a 0x2e2033c05f00ee 0xd5c15080b59482 0x280c10488150fda) (w 0x8c04e8397072a 0x83c02f80770b7a 0x5fc0d1412b80ce 0x2740958167031a)))))) (q (q (q (q (q (w 0x83c03b85bd0046 0x29dc05c412b80ce 0x8242cf805e8173 0x1dc095806704be) (w 0x5d62de8023013a 0x2fcc6638add1389 0x97c039801d02ea 0x1dc095826500ce)) (q (w 0x17c2de8023013a 0x1cc104869882eb 0x4ac132806704be 0x16f4011809d00ee) (w 0x1ec6ce812880e7 0x1cc15081750492 0x1dc095826b03fe 0x19c2de8023013a))) (q (q (w 0x9946b98d7e80cf 0x16f4011809d072e 0x86c104805f00ee 0x88405a407380ce) (w 0x27cc09440b5841e 0xd92095c7cb00fe 0x226440a80b5066e 0x1cc1c5818d030e)) (q (w 0x19c10d820900be 0x20cc3e5407380ee 0x2d944e284e9078e 0x59c56e859f0252) (w 0x35fc663818f03fe 0x22640bf87f10722 0x31c1078bcf030e 0x274033805f00e6)))) (q (q (q (w 0x2d603b85bd0046 0x2d4249813d0255 0x8d41c88d7f15ba 0x61c44c81670fe2) (w 0x31c0bf818f03fe 0x17c0398bcf00ce 0x1dc2de8023013a 0x7ec05c40b5841e)) (q (w 0x22640bf80b50412 0x2f3c0638815030e 0x8c04e820f00e6 0x19c02f80770b7a) (w 0xe5410d8b9880e7 0x9b4033805f072e 0x16f4011809d00ee 0x8e02f80730052))) (q (q (w 0xf1c307806114f9 0x8c2e54029949a 0x19e2d2876680bf 0xf401180738c3e) (w 0x1d7c20180b10b46 0x2b0c3b340298052 0xa6004802880ef 0x2d620180b10869)) (q (w 0xd0420180b110e9 0x2d40118e590e16 0x1d7c29280668173 0x100c05885cb1056) (w 0xa4c19f40678046 0x244049860f0052 0x922033c0b900ce 0x100c05880b505a6))))) (q (q (q (q (w 0xcfc14180670dbe 0x12dc68940678172 0x2c40af40b58126 0x19e03381230806) (w 0x1d7a025c4030095 0x1db420180b10f3a 0x2dec011824304d2 0x2e6394824303ce)) (q (w 0x2e40df80730ebd 0x100c05885a3007a 0x169403b40738046 0x1de01184030162) (w 0xeea025c0230095 0x19a05cc5a5078e 0x23c31c81731266 0x1cc72c870b0172))) (q (q (w 0x19e03b875f001e 0x19c19f8ab31bcd 0x2439480770ebe 0x183a014c029001e) (w 0x187c3af4067816a 0x1de01184030162 0x131420b85391751 0x24464e8077078e)) (q (w 0xf43b384ab00ce 0x1cc01485a30b4a 0x168c4158d588053 0x1ce2d189f880cf) (w 0x1de014809100ce 0x183a05ac0730051 0x356404981c70bd6 0x1dc05a85a300ce)))) (q (q (q (w 0x16843bc40298052 0xa439d882b13f2 0x1de306813700b2 0x2d3c30781010fc5) (w 0x2d63d98d59052a 0x287431c889f0ed9 0x28bc5a7808d05d2 0x90c12585eb0c1e)) (q (w 0x8b441581c7008e 0x1cc03b80b50b86 0x183c55c83ca80ef 0x1cc2d181c70bd6) (w 0x2ae460e40b9816a 0x29442e081c703ba 0x18e40b9807b038e 0x31e11680470112))) (q (q (w 0x33cc5b080ff064d 0x31c19f8b690fde 0x168c03381c70486 0x2e403b85c3003a) (w 0x6a033c60d00e6 0x7436f401b8046 0x183a039c3770baa 0xf2a03bc08d0112)) (q (w 0x80c0ce80b5055a 0x1d24394806703de 0x9fc39d85a50ece 0x2864039805f013e) (w 0x17ac4fc40898b4a 0x19c046c23f0b46 0x172c044863900ee 0x8c2d28a1900e6)))))))) (q (q (q (q (q (q (q (w 0x183c046802880cf 0x1de03380910126 0x1d9c5648ac30ebd 0x19c014823f00e6) (w 0x16942d184ab00ee 0x254436540298046 0x1c341a4812510b6 0x35c67e40678cd2)) (q (w 0x1de01e8073995a 0x11dc105816700ce 0x88c3d6855a80cf 0x82c0b380728113) (w 0x7ac090407388ee 0x1bfa046c1ed09da 0x8bc374409f901e 0x280a05ac73d0e5e))) (q (q (w 0x19c37140b984d6 0x18bc488874480cf 0x31e380874b1c9e 0x186a092c06b0275) (w 0x1baa094c17302e2 0x18bc3a2812b9962 0xa14475413b8e96 0x68e035899482eb)) (q (w 0x311a092c0230249 0x8c30441a984c6 0x7460118902837f 0x63c56e896d1995) (w 0x786147803c83bb 0x15f20f3c5670079 0x151425541eb8a8a 0x7fe2b2803c83db)))) (q (q (q (w 0xe12104c5550079 0x1514227420f8046 0x88601185928423 0xf2112c4470079) (w 0x8c2d942278896 0x8d601185ae8463 0xf2127c5750079 0x8c1c04273852e)) (q (w 0xa2601187d684f3 0x2302146c5450ffd 0x15144e2428f8a8a 0xa5e4d6803c852b) (w 0x21aa14cc7910079 0x8c470429d8046 0xa862a28a06853f 0x25ca156c5451435))) (q (q (w 0x151451242b38a8a 0xb4e2a2898c859f 0x5e216fc54507a9 0x151450241798046) (w 0xbbe2a28bde85c7 0x2d52180c54512e1 0x151460d43198a8a 0xc962a28d808647)) (q (w 0x35621a1c0230c0d 0x15143d1434b8a8a 0xd562a28dfa869f 0xbd21abc5451ac5) (w 0x15141f942f58a8a 0xd9e25c803c86c7 0x1aaa1b9c7770079 0x15144fc43818046))))) (q (q (q (q (w 0x35e06b803c8707 0xda21c2c0230919 0x15142a543698046 0xe262a28500870f) (w 0xcba0eac02303a9 0x15145ce432f8046 0x5ee011817a8717 0xf21c8c5450961)) (q (w 0x151408443ab875e 0xcae195803c8213 0xb2a1d6c54509cd 0x17a401e42cb8a8a) (w 0xec6519803c875f 0xa9a1e1c0231235 0x8c51f42a78046 0xf562a2894a8047))) (q (q (w 0xf207dc54501f5 0x51c01e42c7858e 0xf762a28924828f 0x289a160c2c10079) (w 0x151401743ed8a8a 0x1e603c803c805f 0xf207ac0f50079 0x15140be41838306)) (q (w 0x226044803c82fb 0xf21f9cd6b0079 0x161c02f403d80e6 0xfde611821080e7) (w 0x17a05bc26d016d 0x162402f43fd8ef6 0x111e17582788873 0x112e37485270de1)))) (q (q (q (w 0x104a227c38300bd 0x3740ab44718716 0x2bbc11c84d2890b 0x171c294809c891b) (w 0x127e035809c891f 0x14641fd88f50925 0x1b6a10ec4ff043a 0x5fa1fdc6d90a3a)) (q (w 0x1ebc02f44a5831a 0x12ae28482348953 0x188a257cd8300bd 0x5a40b5864519fa) (w 0x2a7c09044b18cca 0x1b22057c271015e 0x2a7c36f8c8d1806 0x11640578bf50636))) (q (q (w 0x1b3c03b849b16fa 0x12c423e86e102ce 0x5a4322816b0c46 0x5b436540af8cca) (w 0x38ba057c665015e 0x336a138c0af0d9e 0xfe01f8a6901c2 0xa6218dc27110c1)) (q (w 0x101c36b86d91462 0x85c3568081097e 0x4844048a9f0dbe 0xf5c1e883d90da6) (w 0x1a0436d84410a42 0xc6c05786e102ce 0xfe420d82710c46 0x2bc4cd86d10ba2)))))) (q (q (q (q (q (w 0x2bc3678af10d9e 0x20618d81590ba2 0x2c9c04c89170d91 0x29c42cd86d3042e) (w 0x11f40a6814b0292 0x37c0b3849717de 0x2bc430808101b2 0x2a9c01940df84e2)) (q (w 0x85c356809904a6 0xf441ec8a9f021e 0x126c0a68a690726 0x2f40b38681092e) (w 0x266c36d852110c2 0x9c431186d10d9e 0x20406c80df0fd2 0x1b3c52a4033815e))) (q (q (w 0x2bc04080e102ce 0x1b3c3e440338066 0x188a04cc0af0103 0xcc322809902de) (w 0x26615686968067 0xcc36585731965 0x61c57986b4815f 0xefc2d2899e81bf)) (q (w 0x43c05786c8821f 0x29a424386e1084e 0x43e20180b10d9e 0x1b2c36d825d0709) (w 0x188c01986b51136 0x48620180b10102 0x29a408784271241 0x1752087c6cf0242)))) (q (q (q (w 0x35a090c681030e 0x2bcc24b41498706 0x1b6c28f805e8297 0x5366c186d70242) (w 0x1b4410bc52b00bd 0x327c36442539136 0x1b6408785a5153a 0x12bc29585250da2)) (q (w 0x1b2c370825314d2 0xcc36781870302 0x5346c186d70242 0x536367814d11ce) (w 0x43a129c12100bd 0x126c53581810042 0x24f2010c14d0d9e 0x114c36d859d04ba))) (q (q (w 0x1b3c4c080cd14b6 0x2ec36840cd8066 0x1ad420d86cb019a 0x2041f684930c46) (w 0xcc36782530706 0x1b82066c14d0242 0x94e6a982e91946 0x2bc370425d8066)) (q (w 0x1ad436486cb04ba 0x53409083ed0b4a 0x1b6c4cd85270db2 0x1b3c06686d10a42) (w 0x2bc2168020815f 0x57c2d2886e8043 0x53409080331266 0x33401083fb015e))))) (q (q (q (q (w 0x20465886228043 0x37c36586e10db6 0x1b4a057c6c90d9e 0xcc05780bd0a86) (w 0x3d2057c0810d92 0x1b3c06b8b91052e 0x1faa066c0af0042 0x266c535831d09c6)) (q (w 0x2bc06680df085a 0x6040a540af8d9e 0x2bc367810f019b 0x150c04080bc815f) (w 0x1b4c05786c90066 0x366a040c02104b2 0x27844e840af83c6 0x43e0fe8c9c817b))) (q (q (w 0x4860d581fb0aad 0x35b20a6cc4f10b5 0x78e22c811b123e 0x7f618883170021) (w 0x6fa12ec3770871 0x148437942718a46 0xab629086da8533 0x156a18bc0e9065d)) (q (w 0x98c6a98967056a 0x147402f431b84d2 0x7ae1da81ea865f 0x1c321c2c7c50e19) (w 0x23f21dac5e51156 0x3a442343d184da 0x15bc32043d780f6 0x106403d808b0d12)))) (q (q (q (w 0x33c07484030162 0xfe607f887b003a 0x69401c82810485 0xe9404887b5033a) (w 0xe643d801d019e 0x274506816714a9 0x100c05887c30072 0x1ec1fc83a501d2)) (q (w 0x59c0a8820a8073 0x164028816307f7 0x7407484030162 0x114422a807b07f2) (w 0x4a43cc40398072 0x3a403d80390d12 0x3fc43d801d019e 0x96201cc41907f2))) (q (q (w 0x18c4296846d00e6 0x14c53284030162 0xfe600e84030162 0x10e60948b370059) (w 0x10e420180b100a5 0x14e07480ff003a 0xb1e1d688ef058d 0xd0408489890c71)) (q (w 0x186c2368259067e 0xb1c16d8a6505b2 0x684031806100a6 0xe9420180b107f2) (w 0xe420b801d0872 0x3a4067887b01fe 0x55c22a813c80a7 0x11ec23a884908fa))))))) (q (q (q (q (q (q (w 0x31a0abc443074a 0x161c12c82251106 0x100c058874100be 0x31e00e80ff074a) (w 0x373c44a83af03b5 0x20e40ab86ef0b0e 0x55e00e84391202 0x2254228889b0501)) (q (w 0x55c12c833f052a 0x105c44b8057018e 0x20ac122824905b6 0xe9455f806300c2) (w 0x14c04e80cf10f6 0xf7c00e80ff0162 0x31e20180e90072 0x20ac063842d0f5d))) (q (q (w 0x27455f83e900c6 0x100c058841700a6 0x33c43d8039074a 0x1743cc868880a7) (w 0x3a421c805300f6 0x3fc43d801d019e 0x161c15340398072 0x274112833300a7)) (q (w 0x105c55f84250862 0x6842fd84030162 0x165c067887b074a 0x3a4344864102e2) (w 0x3fc43d801d019e 0x14c377405d8072 0x22c3dd40538de6 0xfea01cc05d0072)))) (q (q (q (w 0x542028c05900a2 0x15e0c0805700c2 0x1b8a01cc45f0071 0x1d0202cc3b50bca) (w 0x17648087450a3e 0x1861f484350831 0x240474187ab0e01 0xc241b486e2818f)) (q (w 0x113202ac055018e 0x37c30540c7837a 0x58c0b9816b0d12 0x1ec013808f0032) (w 0xe9407484030162 0x54622f83bb019e 0x9c08283ef0129 0xe406781510776))) (q (q (w 0x1694342409588be 0x1a4c24d81670a86 0x33c04a802700f6 0x1084207888082a3) (w 0x6740d38151085a 0x33c1d280270b2a 0x14141244151812a 0x2bd456441578832)) (q (w 0xb1c6c18022858f 0x4f4216822502ae 0x54420b8419041a 0x100c05887b5012a) (w 0x8e22f8039074a 0xb7424d84510279 0x12a04ac3a5031a 0x1841c1842d10a6))))) (q (q (q (q (w 0x894228849702ce 0x100c05883a5027a 0x8c22f80e903a6 0x117c0e9404b8072) (w 0x44424b40618046 0x4f411284510212 0x4141d2804b00c2 0x33c01c8023000e)) (q (w 0x82c02b84188097 0x1a9c02a405180a2 0x4442ce8383069e 0xb740f68051092e) (w 0x2924112845508a6 0x109c217813d085a 0x24453e841700c6 0x1c082804b119a))) (q (q (w 0x2c401c845f0046 0x33c1d280e90806 0x3dc25681e68047 0x12e57f81648073) (w 0x69a028c21101ad 0x57202ac0fd12da 0x15e0d7830313d2 0x1861ce839f116d)) (q (w 0x18e39582590b0a 0x106c65f89f70e1d 0x315438983d104da 0xafc1cc825903da) (w 0x18c39384ef1c06 0x31bc2478aae80c7 0x33e372839f0736 0x4164c0802315ad)))) (q (q (q (w 0x2b5c07489010e25 0x59c3ea41098dca 0x2e3c20541098212 0x149c0a8c4f903de) (w 0x33c13681090e1e 0xe7c1cd839900c6 0xe6c1cc815080c7 0x1c9a067c527073e)) (q (w 0x284284888b1306 0x102c20284f30836 0x1bec277839b0732 0x9bc314852700c6) (w 0x2ca050c0cf0496 0x1e4c067c39b0732 0x1c3c03180a1057e 0xd1c4ce4063820a))) (q (q (w 0x354c1198b988143 0xe7c447410984da 0x169438d4151873a 0x2424389406380c6) (w 0x1b920abc39d0736 0x1caa031c15700c6 0x544372406180c2 0x1c5c2c580f70b4a)) (q (w 0xddc10b415180c6 0x63603187170b16 0x1c6c292858b00bd 0x2c4031871702a2) (w 0xe6c47c4063831a 0x33c38740b1873e 0x55c37240cf8d66 0x1c6a0abc25902a3)))))) (q (q (q (q (q (w 0xe7c2a9418d865e 0x16940a841d3873a 0x18c38f818d03cf 0xa6c249406386ee) (w 0x16fc1cd839901ae 0x1c5c2c481050e1e 0x1c7a031c0630b16 0x2574395418d91f2)) (q (w 0xe6c1cc840a841b 0x74e0e98156842f 0x58a030c58100c1 0x85a14dc20f0a7a) (w 0x4143874217810e 0x1c6a10bc6b3042e 0x1acc10b852903ce 0x1b94106849a83cf))) (q (q (w 0x92c28484f30b4a 0x1bec2168ce90a76 0x83603186cd003a 0x1c7c3c085990e4d) (w 0x15a43be84cf041a 0xe741cf83990a9a 0x1c5c29681570b0e 0x33e06786b303ce)) (q (w 0x186393806102ad 0x1c6c0f68aef0319 0x71c0ab839f0736 0x63603186cd019e) (w 0x12ec3be81d7036d 0x18c000839f0732 0xdc2000c0cf045a 0x1c5c0e38b690606)))) (q (q (q (w 0x1ec2fc85ed0002 0xa0c152840b050e 0xe6c1cc81d30a9a 0x1b341ce8003073e) (w 0x184067815700c6 0x1caa000c1510652 0x161c38b85a5031a 0xe0a8806102ae)) (q (w 0x71c102831b0485 0x148438b871b0e3e 0x1b34067852b0a4e 0x1840a8800100c6) (w 0x2b22000c70f0006 0x1b342c38717038e 0xe067815700c6 0x169439580b10e35))) (q (q (w 0x16a427940b182a2 0xe7c1cd854d08ea 0xc3958713073a 0x55c0a885a503da) (w 0x1f3c38b40018002 0x2c438f80010a4a 0x5442d2871b03da 0x1b34067815700c2)) (q (w 0x704620400180c6 0x3ac483400380ae 0x16940f640578002 0x2df4249406184b2) (w 0x1a3c55f84c880c7 0x1f2409440b180f6 0x95a075c477019f 0x157c32641298356))))) (q (q (q (q (w 0x1ac0a1805e82a3 0x1db405086f280bf 0x2863b787070db6 0xa0c2398aa9067d) (w 0x55e091854f0a9a 0xa520c6c4cf0b31 0x12d41dc88cb0766 0x12842b5876d031a)) (q (w 0x37dc3d7875b0ec6 0x30c00d418d8ad2 0x6de11e82788357 0x62405c41c180d6) (w 0x6266148c948173 0x46a0e9c06b1541 0x3640c0897903d2 0x586035816083af))) (q (q (w 0xfc423c80bf07c5 0x57c23f823108fe 0x27404380850106 0x1ec0aa824b111a) (w 0x1a743b78d3502c2 0x1d1433a84ef06f6 0x764060408380d6 0x216035828904f2)) (q (w 0x119205fc2eb0d5d 0x1ac22340c181f2 0x76603583fc82ab 0x5560b8834102a9) (w 0x79e00b814b0151 0x235a0f4c06b1339 0xd1c0a7420d81ee 0x9642a842178de6)))) (q (q (q (w 0x60432c83b10db6 0x79e3a281e702ce 0x158c00e81b70e0d 0x1bcc1a3806b0de6) (w 0x54a0dbc01d0e0e 0x3640c0843b06ba 0x26424d40d9826a 0x26600b8a91064e)) (q (w 0x2640c2817b0c69 0xfb417480d90cb2 0x17ac3cd83510386 0xa4c020809d0666) (w 0x3c00b8009036e 0x1ac00e870703ce 0x5c71740998ede 0x5c432c88c701b3))) (q (q (w 0x26600e87070132 0x75c02183d90935 0x60406c80f912f2 0x52c1f540d98012) (w 0x26436d817f002e 0x36432c863502de 0x54e00b87c900d6 0x12840af815502ad)) (q (w 0x4143ad818d0f5e 0x16943b189230e6e 0x1b6c2c48745042e 0x61431a876f00d6) (w 0x59c32c81870e0e 0x1b6c06c817f02a6 0x57a04cc1e70132 0x36603580991a6e))))))))) (q (q (q (q (q (q (q (q (w 0x1bca0a9c55902c9 0x2e4261876d1c8a 0x32b40a9809d04d6 0x5ac38386350ede) (w 0x3640b388851cae 0x26469b86750e8a 0x62c4a7409d80d6 0x27604e817f01d2)) (q (w 0x1cdc04e88450c69 0x1ac04c86750e8a 0x1bcc2d284a8813b 0x16243a2876f0efe) (w 0x68404c867500d6 0x2400b800f013a 0xb945258516813b 0x221469b80410106))) (q (q (w 0x1192020c01d0e0e 0x221465182e90f72 0xccc3b7801d0e0e 0x26402086f3001e) (w 0x57a020c09d0db6 0x1ac107408380d6 0x27603581628133 0x9e205cc06b05a1)) (q (w 0x1ac16640d980d6 0x55e035899882ab 0x215a0afc06b11e1 0x1ac518416380d6) (w 0x63603587a682f7 0x28f20d0c0010bb9 0x1ac49141b780d6 0x79e03583428387)))) (q (q (q (w 0xe3a0eac00103a9 0x400f420f80d6 0x85e03587aa803f 0x39211ec06b0cf9) (w 0x41e140e580d6 0x95e03582a68003 0x2ea13cc06b07b5 0x1ac03940bb80d6)) (q (w 0xa1e03583d680e7 0xa6a029c06b00a5 0x1ac058429380d6 0xa6e035844e8163) (w 0x127a035c06b0141 0xafc06340a1990e 0x2be15f80ae818f 0x4fa152c01d11a9))) (q (q (w 0x149c00d400f801e 0xa9e00e881c827f 0x18ca052c3290149 0x312c00d423d847a) (w 0xb36181859e858f 0x82a168c34b0035 0xc260b382db995a 0x1c143788cb70ecd)) (q (w 0xca197c7690db2 0x3a404e433384ba 0xd46297801a8687 0x1be21b4c1c70e45) (w 0x1ec0b0437184b2 0xdee17480d886ef 0x1dba1b8c32906e1 0x39c400d438f8a42))))) (q (q (q (q (w 0x197c5348cfc8733 0x1cb40728171100a 0x262c1b8801d0e1a 0x10fc42a849f01ee) (w 0x582072c0f706e2 0x39431d835302e6 0xdc46e3801d0e1a 0x92c04c40e58e7a)) (q (w 0xdc6295801a86a7 0xf5417381e10015 0x6a005cb411a4a 0x16941ea41e19912) (w 0x2c0a013c0f7004e 0x2a1cdc8510a56 0x714013842b000e 0x22f438240078206))) (q (q (w 0x9e26782208017 0x8861b0835f18d5 0x1c820cec96d0339 0xd7e28e85270226) (w 0x1c521b0c0e90ff5 0x2d34123439d8a86 0xe7e00e826b093a 0x28ac5a780170339)) (q (w 0xe962c0801a833b 0xeb639785210e89 0x259a1c7c38f0e79 0x2aea1dacd53056a) (w 0x68c31a43c3886e 0x2d629780b487a3 0x57a1eac2851125 0x15c1de415f868e)))) (q (q (q (w 0x39b424f405781da 0x75612881d481db 0x127a1dec49f010e 0x4bc37143d7903e) (w 0x1c424f43db8e02 0xfa612b849e87c7 0x5ee37b817b0df1 0x166423084c10485)) (q (w 0x2394309845708a2 0x86c6658497195a 0xac41358365054e 0x86e3e4849d1916) (w 0x32340b48b611aed 0x322c158802d0436 0x25b43e4849d02ce 0xd960b7862a854f))) (q (q (w 0x7bc624812f0c5d 0xd6431283410486 0x884132839703be 0x18e42c2812483df) (w 0x9b463586350626 0x7bc1ca839304ca 0x74019816f0c5a 0xd9406f81670fda)) (q (w 0x5be1538915005a 0xfa20f7c96d0f91 0x5a400e8d4d02de 0x2122110c1ef005a) (w 0x21c6bb8165191a 0x32b4309866d179a 0x884472849703ba 0xcc077816f093e)))))) (q (q (q (q (q (w 0x7bc0b38169003a 0x9ec72b4169805a 0x5a60b381ef02d2 0x35c53482b30935) (w 0xb41b280df02ce 0x6a0b4c169122a 0x5a424b416f9a52 0xacc06b416982ce)) (q (w 0x126c06f81dd94d2 0x9964b68221892e 0x9e633d82790ce9 0x189408b85a51099) (w 0x18bc31d83191c8a 0x9e40b586350c72 0x23745b2844107ea 0x125c40d847d0936))) (q (q (w 0x20420b5c16704ca 0x22fc0608e7b03fa 0x1f6c46e893517de 0x206c46c845908a2) (w 0x5a424b849b04ca 0x12c24f427982ce 0x204407481fd06d6 0x22fc06084651cf6)) (q (w 0x11443ea88dd0f62 0x9e442488d908b2 0xcc132881b0936 0x125c0b587db003a) (w 0x12e0b48bef02ce 0x3e40c182590549 0x35c1b9813d020a 0x206c025849b092e)))) (q (q (q (w 0x12e0b3816904ca 0x17cc0cd826b1935 0x30600e806116f6 0x9ac432848300a9) (w 0x126c237849d1916 0x9c46ca816480ab 0x1543d8415382a6 0x3044248153093e)) (q (w 0x32b4309807717de 0x3a425188dd117e 0x115c675808d08de 0x10fc24b8b7d08b2) (w 0x25b402ac8e50936 0xcc0b381690096 0x26bc0d84077803a 0x12c03b8e2f151e))) (q (q (w 0x31c00d404b82d2 0x2366c1801a80ef 0x30623b87c90871 0x12c0b386970415) (w 0x54e41883d9001a 0x54c01d87c908ed 0x6a01dc00d0096 0x12c060415391ae)) (q (w 0x17641244165801a 0x1441e24169848e 0x38409e849714d2 0x464418800d0012) (w 0xec0b3816501fa 0x144073849680a3 0x59407e882d0232 0x2601d800902ce))))) (q (q (q (q (w 0xee0a581dd092d 0x27a028c16d0ccd 0x534028409f8a42 0x19c02c89510066) (w 0x32ba01ec04b007a 0xf2028c96d02ce 0x75c5e1403d83de 0x240b380f912f2)) (q (w 0x640b9868880cf 0x38646e84408033 0x14840b3825d0151 0x64009899b118e) (w 0x10e4105800900ce 0x2a6025803d12ee 0xcc07f87c101c1 0x64009899b0152))) (q (q (w 0xf421c820b00ce 0xce004804b02ce 0xe201ec241093d 0x2a61128039849e) (w 0x19c00c80130199 0xcc21784390416 0x1182019c0090096 0x8e45283bf0046)) (q (w 0x127a019c0331061 0x129c3cd40e1811e 0x3060a880c081cf 0x6a07cc57b0ae1) (w 0x9bc24f40fd851a 0x59c2518cca8233 0x1f2448e414b92da 0x24025896d0296)))) (q (q (q (w 0x64033849a8297 0x12c0b3814b0416 0x2602580c10012 0x49c24585a50781) (w 0x20c421786ff0e02 0x144334870d0066 0xec24d40338096 0x4c019820b00a3)) (q (w 0xce02581670012 0x59c07580cd05b5 0xcc00480130096 0x27c4a8833280cf) (w 0x125c06b89df110a 0x19c0b3804b0066 0x4c0b3849b0076 0xbac05c40098012))) (q (q (w 0xee131849e8067 0x127a025c1fb093d 0x275404e406789c2 0x2e60e38292813f) (w 0x2d624f80b5106d 0x1992060c347041d 0x29ec24f40eb97ca 0x156c2908d788297)) (q (w 0x97c09441519886 0x1af424f4165803a 0x3a410382b882d7 0x5ce53986d682db) (w 0x6c63af85250ecd 0x18ba090c2630241 0x1992095c74b0256 0x391442d81d78102))))))) (q (q (q (q (q (q (w 0x147c36b41dd868e 0x5a455d41ef8db6 0x7f665b874a83f7 0x1b6a103c6610035) (w 0x2120dbc6d9036e 0x91424f4085849a 0x127c07b8c888483 0x9362718a68848b)) (q (w 0x7ee0e383c303f5 0x34a12fc05901b1 0x7ea131c07b1506 0x20c0b080e900f6) (w 0xd1c1bd807884cb 0xe04131840c84e3 0x1dd41a38827038e 0x100c2c0828d0706))) (q (q (w 0x1b7c0ba877484c7 0x1cb44cd42798e16 0x98c0e842a582fe 0xf0a0bdc00902f6) (w 0x1f2419386250d42 0x2e1c37186e71336 0x98c0b1866684c7 0x58e371807905d2)) (q (w 0x199c3e480010c49 0x1be40b1849f17ca 0x1a0c37186f11b36 0x5ec07b86e70dda) (w 0x98e074838082c7 0x11c03c8ce101c9 0x26ac6a640e5845a 0x3644278808107c2)))) (q (q (q (w 0x209c07b840301ca 0x6c0bd80af02c6 0x265c65140af8012 0x5c44cd865081cb) (w 0x58e380871506fa 0xe946c5874b04e2 0x2bc38086eb0e92 0x5ee3e4862e82e3)) (q (w 0x21c0f986c70a1a 0x1bac38a8171093e 0x3dc3a181630e02 0x85c0578749074a) (w 0x26a057c0af0e02 0x67419182a91252 0x9bc2418e6d0486 0xb4a04dc1c70352))) (q (q (w 0x9fa0b8c1fb04fe 0x3a40fd82d30136 0x100c08a80b9038e 0x266c4ec86668173) (w 0x1bdc37886f90172 0x240205cc1c71076 0x25a0f9c34704c6 0x71c1238bbf0136)) (q (w 0x26c13789548137 0x2e410c800703e6 0x127c2938403005e 0x27a017c0af0a5e) (w 0x1b9c4cd817f0f92 0x199c7248bf08137 0x1b2437c809b013f 0x26e01786e30dee))))) (q (q (q (q (w 0x1b8205cc12f04f1 0x77609782ed03ba 0x216c47983470549 0x77412f8081050a) (w 0x77605c812f0b7e 0x3914324899b0cd1 0x1bf4365870d07aa 0xbc04d80b903ba)) (q (w 0xbe00480af0b7e 0x3dc22581f3143d 0xcba04dc49f008e 0x149c201809b01ee) (w 0x2401780af0a5e 0x6240b6819e805f 0xc2c07d8b691576 0x1d2c07281c70e2a))) (q (q (w 0x1d2437581c70352 0x26c0fe86d28137 0x58c07b87490dd6 0x127c0178701107e) (w 0xbe20180af0a5e 0x1cf204dc9331201 0x1ba439d86d1196e 0x7cc24f40af8dfe)) (q (w 0xd2072c22f0173 0x1cf201ac9610862 0x2bc37f80e581ca 0x2be082802f0dd2) (w 0x15ac1a384ab0fe5 0x1cba0b1c42d01f7 0x24057802f020a 0xf8c0978264805f)))) (q (q (q (w 0xd5c12b40af825e 0x1c4132849e82db 0x67e09286f28313 0x7ce1c181dd8dd2) (w 0x7ee36881750e79 0x67a0fec3ad0035 0xbc37486f70b02 0x34e0698542833f)) (q (w 0x3960cf80af01c9 0x4bc36d81750edd 0x49401780e503e6 0x4bc0fd80e50706) (w 0x39601780e503e6 0x3941d683a50e91 0x5fc47940e5805e 0x41407241758ae6))) (q (q (w 0x49437f40e58012 0x1b8c04d8700824b 0x1c1c00481250137 0x39601780e5051a) (w 0x1cdc2b1818900d5 0x256c08a406b805e 0x2840e3829305d2 0x25bc0ff84648143)) (q (w 0x4960e38abb0fde 0x49424f8d9503a9 0x1bb434180a101d2 0x394017820d00d6) (w 0xd1c39e40a1815e 0x28438886e9041e 0x255c34940a180d6 0x49408081030e96)))))) (q (q (q (q (q (w 0x1cbc1de86eb038e 0x1ac05086910e7e 0x286072802f041a 0x3a40c5814719b5) (w 0x34c3c489010cba 0x1b82057c7290dbe 0x161404086650c02 0x362c0a48d9b015e)) (q (w 0x1ac050801b09e2 0xbc072820d01ee 0x20a400d406b820a 0x4cc1ed81888143) (w 0x1ac38386ff0a42 0x1ac04d402f805e 0x5c2017c009005e 0xab4368406b838e))) (q (q (w 0x2be183849e8137 0x34e0c9836d0d39 0x363c5f083470109 0x21637987510ede) (w 0x10e2072ca430e0d 0x40e0b380cd1512 0x1b8c38280e50e19 0x496740801a81cb)) (q (w 0x4ce1a581b103a1 0x17a0a3c02f05a1 0x1ebc168405f8696 0x5c623e82308293) (w 0x4cc092c34b0249 0x19c44cd86548267 0x8dc1f288a68313 0x36f4480807b01d2)))) (q (q (q (w 0x6c0a286f90e96 0x6220c5c02f0696 0x62c1cc41898e32 0x51a0c5c02f0696) (w 0x62e017818b0d72 0x19e448987a917b5 0x1524027847a8327 0x1afc624823503ee)) (q (w 0x614284863904aa 0x2f8412587d50a7e 0xbdc0c98749025e 0x1d5427782e905e2) (w 0x2fc36f842d068e 0x1bdc0c58ca30cba 0xbc3af852d0c3a 0x5c444d404f828e))) (q (q (w 0x5e4125853f0a12 0x266c1f786790c72 0x18741a3842d009e 0x62c01787290dee) (w 0x9c674404f828e 0x15ac08a80990496 0x1b9c4cd809e804f 0xbc1a587a1004e)) (q (w 0x9e0c5804f028e 0x195429581630c9d 0x7da04fc15f05f6 0x39d402482150e62) (w 0x34741cd81611892 0x2f8407d842d087e 0x51c013834709de 0xbe4179802f0316))))) (q (q (q (q (w 0x14ac0894049809e 0x5044cd8189017f 0x1240af40fb820e 0x13c013809f01f6) (w 0x9e0c5802f028e 0x126013802f0265 0x4940a381630185 0x62c01780270092)) (q (w 0x1db422284d4804f 0x1f82024c34b0dee 0x147c32a8be107de 0x1c26b84f70082) (w 0x12417682fb03de 0x57c3d787830ef6 0x9c024805f028e 0x29a2013c02f0316))) (q (q (w 0x110c23240418046 0x1ec11b83df08f6 0xf6c041816101d2 0x51c0178661110e) (w 0x9e0138701004e 0x1260178dcf0035 0x12027c02701ed 0x1ecc00d400581ee)) (q (w 0x9c017800500bf 0x79c3b040058092 0x127a002c02f000a 0x1a2c11b409f8c0a) (w 0x158c01f812a81f7 0x266c0c0811b023e 0x194407f87151092 0x1d2406c82e905f6)))) (q (q (q (w 0xd1c0e08347025e 0x3ea002c0050092 0x17a01fc42d0852 0x3a02002c02f000a) (w 0x126002802f009e 0x19b202fc0f70185 0xbc02f40d98a56 0x253202fc005004e)) (q (w 0x324c01f40fb8a5a 0x12402f804f1d06 0x1eba024c02f000a 0x14017804901ee) (w 0x221c00d4005804e 0x13c351801a804f 0x24017800511c6 0x12618e8088800b))) (q (q (w 0x188c368886f0345 0x17e18181b8809f 0x1192044c21d0a7d 0xbd207fc9670722) (w 0x12941bc4107861a 0x122208ac4970d6a 0x125c46e805108a2 0x25b407484a508ca)) (q (w 0xde40c3822080a3 0x1f2208dc96d00a2 0x2963c480a50e2a 0x47e3328be50dc1) (w 0x1b4c36880810db2 0xa742a3893a824b 0x4ce36986e10257 0x1b2400d80210cca)))))))) (q (q (q (q (q (q (q (w 0x4920a0c11b003a 0x740a080f70236 0x19945ee8304824b 0x49608281248283) (w 0x1ad20a3c2990dd1 0x3914370415f87da 0x1b7c36980210cca 0x1fc0bd4021803a)) (q (w 0x144489809d0cde 0x23fa0b1c7150e5e 0x58c0b8c12f00a2 0xde2010c1050042) (w 0x1b9c364805102be 0x2982010c01d0042 0x3dc41f844b02e2 0x49400e81050042))) (q (q (w 0x7408d809a8043 0x193a08dc125020a 0x1b4454b80ef142a 0x862077c01d0a5e) (w 0x414077849f0212 0x84092811b09b2 0x91413682c081df 0x84077811b020a)) (q (w 0x742010c009024a 0x42600e80ef9b06 0x23e218808f0bb5 0x3be36b852d01dd) (w 0x13410a81a103f1 0x3cc0ad83751112 0x13624f807101e2 0x2d9c078c3c903c5)))) (q (q (q (w 0x1545ac809508ce 0x5fc25280cd05ba 0x7436486e701d2 0x33406f8378819b) (w 0xc4415b40f38dce 0x8a40b28b151292 0x5fc25280e90042 0x13bc026801d0d92)) (q (w 0x1b2401086ef0d06 0xac458e404d803a 0x9ac645816516f2 0x18941cf818f093a) (w 0x321c0e1807b093e 0x3cc374804d013a 0x3c423340f38042 0x2543fd8427027a))) (q (q (w 0x1294656849b092e 0x6a04ac0e902fe 0x746c1809503de 0x1c5406f40958042) (w 0x20c078c12f1092 0x25607b80f3012a 0x2543bd810901e5 0x212204ac0f70042)) (q (w 0x10b406680831242 0x33145ca40cd812a 0x1b84136834919d2 0x199400d852d093e) (w 0x5fc07880df0dae 0x334010801d1b06 0x100c089842d02b2 0x200c24f40f3812a))))) (q (q (q (q (w 0x3c407980828213 0x1892066c0f7019a 0x70c0c3899b0436 0x134643849f06f2) (w 0x13604a80cd0dd2 0x144026899b06dd 0x2941bc4095812a 0x3340288095005a)) (q (w 0xdc4368404d809a 0x746c1804d0dae 0x6fa026c0cd0042 0x1c6438886cf0a56) (w 0x8400e804d0dce 0x13600480f7019a 0x33a42ed823f1729 0x8400e826d125e))) (q (q (w 0x45a028c42d009a 0x199417e856908fe 0x1d6445d80231196 0x6c3d980c712a6) (w 0x13401087af003a 0x31c0ec409581be 0x254010801d0102 0x20c02a817e8043)) (q (w 0x1b8202ac0211092 0x1b44332801d0916 0x7402a86d90da6 0x844248095009a) (w 0x23745d8848880ab 0x8404a81150936 0x8ac36840a580aa 0x15405280cd8da6)))) (q (q (q (w 0x15604a804d003a 0x334052c4a50105 0x13400e8055031e 0x240108849012a) (w 0x840c388e68043 0x15613d8020809b 0x35b40f1802508c5 0x4543ed8b5908a2)) (q (w 0x212404180e902fe 0x13c02a8021009a 0x843ea801d00aa 0x96c36440258012) (w 0x74028849f014a 0x59c02688490042 0x13a010c025031e 0x59c0c78021014a))) (q (q (w 0x740268849004a 0x9609787148043 0x1b9c01283610105 0x6a010c0210012) (w 0x36433840258136 0x13e0dd849e809b 0x127a028c205093d 0x24c24f4055838a)) (q (w 0x2560e4849e8127 0x127a04dc243093d 0x9a424f40a5848e 0x366136849e819b) (w 0x127a06fc22d04f9 0x80c24f40f18492 0x4560e3849e81e7 0x127a08bc23f093d)))))) (q (q (q (q (q (w 0x8ec24f40918122 0x496133849e8237 0x127a097c261093d 0x8b40e741598472) (w 0x57e53f849e82b7 0x127a0b1cabf093d 0x278c24f416596be 0x5e65d1849e82e3)) (q (w 0x127a0bdc22d1425 0x2b9c24f41859056 0x6263e6849e830f 0x175a0c5ccd1093d) (w 0xea424f418f845a 0x4c6098849e8327 0x127a0cfc22d05c9 0x135c24f41a18f3e))) (q (q (w 0x6e6240849e8363 0x127a0ddcb9f093d 0x67424f41c38796 0x7163fe849e833b) (w 0x127a0e3cb95093d 0x26d424f41c99732 0x7562ab849e839f 0x127a0f1c841093d)) (q (w 0x2da424f41e783ea 0x7d650e849e83e7 0x127a0fbcc9b093d 0x180c24f41f98662) (w 0x7fe487849e83f7 0x127a101c22d0cd5 0x2ddc24f4205892a 0x856353849e841b)))) (q (q (q (w 0x127a10bc4e5093d 0x1e424f40298052 0x6a60d4849e80f3 0x127a10dc9cf093d) (w 0x48424f42218636 0x43e087849e8243 0x127a114c48d093d 0x4a424f40b7816e)) (q (w 0x8ae1b4849e8253 0x2d20b4c169093d 0x8b407340b5845a 0x1e003849e81cf) (w 0x127a01ac22d0069 0x1ac24f408f811e 0x41e083849e80d7 0x127a116cc3f093d))) (q (q (w 0x360c07b423190b2 0x84002423583a2 0x81e01082068473 0x9e0638021004d) (w 0x1da05dc41f0175 0x2ec31341438286 0x232c22982de8177 0x17407482cf08ca)) (q (w 0x1760a18239037e 0x50c02e877b037d 0x40e579810280bb 0x40c184414382ce) (w 0x59c010825d1042 0x17606381d900ba 0x40e66f822f0e89 0x14fa02ec05d01ed))))) (q (q (q (q (w 0x144421183e50262 0x4a601d81288263 0x6fa047c119011d 0x1b8a0ecc7610a5a) (w 0xba40a6802104be 0xedc02c84570b3a 0x59c44d889d14d6 0x100c08981310936)) (q (w 0x8411c805d085a 0x64412687ea8227 0x44e08980f6829b 0xfbc0bf80330c8d) (w 0x14b40da80010c4a 0x1a0c37686ef0dc6 0x1c0a019c0c70042 0x3ee00d852d01f6))) (q (q (w 0x31c010803303b2 0xce07b80090226 0xdec1614027804e 0x227407184130866) (w 0x1dc3d08145068e 0xcc02e8239004e 0x2fc38c402781ee 0xa1449d804d11ce)) (q (w 0x9743d08145115a 0x17401381670066 0x84017802781ee 0xce2c481fc805f) (w 0x354c52783150ab5 0x843fb801a809b 0x414013405d8b12 0x31e0a18308817f)))) (q (q (q (w 0x5c1d181790031 0x36063800d0026 0x772009c0bf00b9 0xe3a00cc0bf0b12) (w 0xa1401981bf1282 0x4e00980bf0032 0xac007827f0d09 0x19c0c884fb007a)) (q (w 0x156c02681bb03be 0x8411082331712 0x6637483511aa6 0xac007827f0349) (w 0x19c0c884fb007a 0x54402681bb03be 0x8840e882331712 0x10fc010805b0032))) (q (q (w 0xad4147845b0926 0xb8c24b89671aa6 0x2fc00984d9063e 0x3e013802f0b12) (w 0x162400780b50035 0x125a007c021017e 0x59c00984d905c6 0x3e013802f001e)) (q (w 0x4e08182570edd 0x864007c00f01ed 0x9e0ca80d28033 0x399a015c00f0141) (w 0x1bc4010837f00b2 0x35c24b86f9001e 0xac22681050dd2 0xae3798019057e))))))) (q (q (w 0xbe010800f01c9 0x21e437f87c91341 0xbc0de81050e02 0x8437e87070e0a) (w 0x1c72017c02b001e 0x41446b403386be 0xf6007801b0f5e 0x1cf431d82ab0afd)) (w 0x20c164832c809b 0x840c08059189e 0x6f408280d7092e 0x16e00c803d0056)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,33249149680976860799041553),(1,9187320822454533054599),(2,16644571322),(3,129204898291758),(4,33),(5,8633941019883402027051),(6,113812338753569),(7,15772106807),(8,98967590600843),(9,8854968615874702204960),(10,98967590600851),(12,12483190839),(13,966766),(14,1581239),(15,15089792463056408952864),(16,1581242),(17,1695945),(18,1080977172481359926),(19,131945757794339),(20,1116995521522630702),(21,131953878057015),(22,1245208),(23,131953878106167),(25,15705071727),(26,132505044279343),(27,842273747646120104),(28,9187514493733734596722),(29,132503030833198),(30,131953878548535),(31,9150670556728431075470),(32,121509927993501),(35,127005874454574),(36,1121528813870252146),(37,102815948431406),(38,8634004047192468078672),(39,100616656707630),(40,129205167022126),(41,8855473085557179367471),(42,100616522227758),(43,30830265051093925049327626),(44,105565599793213),(45,1080966175418408992),(47,136901480063123),(48,1859771),(49,120960507723921),(52,1121499123834839191),(53,571990564692568877030691463214),(54,936862535705043083),(56,43433863675930),(57,7718420583),(59,126456320344119),(60,8892371076209278074926),(64,12215099446),(65,2147696662),(66,4868357717034043433883951518048288),(68,132505111232683),(70,126456051949678),(71,1085481321864765486),(72,113809051181102),(73,113809051148334),(74,127004801294382),(76,35737886392352),(77,96768433111086),(78,2147663886),(79,8634008573885799260206),(81,100065759412247),(82,96768164479022),(83,6789090952341408063631),(84,1121522765348094066),(87,1040455772025577518),(88,7600932336969656090639),(89,43435675926575),(91,8892384591956231323694),(92,571983611118188938019704520736),(93,58033752512762665071280160),(94,1085497268072366281),(96,571986937804168339576255373344),(97,128658297176175),(102,132503030800430),(103,873784649573736481),(106,7748434236364347834515),(107,14832746610),(108,132504104607790),(111,7084346956007787855919),(112,113809185431598),(113,126457797525704),(115,8486326515111440728111),(117,55011880739625408230187062),(118,1040432681274703918),(119,8486321992264453636143),(120,93469629595694),(121,102815813951534),(122,1085493968799023218),(123,1925234),(124,136903493329049),(125,69520318740580310580584480),(126,1116998268422570048),(127,9187564043223226826867),(130,1892559),(131,9187316318854703898670),(132,1085473625686343726),(133,15436726467),(134,1121528813870080169),(135,932341891499909166),(138,127005875298350),(139,94019452526638),(140,132503030603822),(141,97318255845422),(143,6715317463202126225462),(144,8892366574258851520558),(146,97318121644078),(148,8892389115896488370222),(149,4612222010011070980125),(151,97318390079534),(152,8892389115898166353966),(153,6715150834411812339741),(156,614091105900306089424719462568),(157,1080966174814715969),(158,116562259992770),(159,7919722575),(160,62266395027590213861236768),(163,1080977172749738042),(164,1117024664688574579),(165,1085462629361762350),(166,41377109976748123947462028865603567760),(167,35738154885145),(169,131957100494966),(170,531455546046693414),(171,68727396483137),(172,97318256042030),(173,1035920284480225327),(174,1121499123901980838),(175,8486322022506594091054),(176,2147696654),(177,7157994304219489812526),(178,842264400186425390),(180,833264898251276334),(181,1121528812326428718),(182,9150512865312678461487),(183,131955220725807),(184,7158129427602614665262),(185,1035941176207597622),(186,74960485185570016284041266),(187,13893132430),(189,9187564044321865908271),(190,8855432565811024363635),(193,1035949424625729650),(194,1040432130646196270),(195,7121294495597609680942),(196,1044962122311065646),(197,1085473625216540718),(198,72846488431799445993488416),(199,7600923284684316868630),(201,74962256293718160435380270),(203,108857758539808),(204,194621209362531),(205,873790146729820294),(206,6752310065730753216558),(207,1035930730914537519),(208,1085468126920122414),(209,43432856993809),(211,873793445264703622),(212,1085496714423746606),(213,128658297176182),(216,8855495627750746710062),(219,8855491097757337174070),(220,1085468126852767790),(221,1121523315976249390),(222,126451823632439),(224,6751801097942783492122),(225,127008760717358),(226,72846451475293346297135150),(227,8597218666330316947502),(228,9187347845152077348910),(229,614076597093140548022477062305),(230,14295687315),(231,6973711529760827613230),(233,50029926785038),(234,8486322025807008301102),(235,12214255644),(237,98967590600871),(240,128656685842479),(241,1085494515199189038),(242,1121498023584948377),(243,70729023460508926341382190),(244,544971293066715168),(245,136355885195379),(246,15705333875),(247,1080990366620835894),(248,450647957179637375412354629649),(249,1040432681274720302),(250,72844680538322124657705006),(251,842269897073451054),(252,62569069307995462026018862),(253,1085466478256726062),(255,1040455770146414638),(257,1040455772629549103),(258,7121294495597072752686),(259,1080990366889328704),(260,16443531378),(261,105563586428961),(262,1040455770548789294),(263,69822624243666292723646496),(264,116562393710707),(265,124806650757288),(266,8486434621845811585070),(267,8523238035799512604718),(268,15704998003),(269,7158178967747667476526),(270,1941675),(271,481935193411280955),(272,1121528813869998126),(273,1121528813870252205),(274,14295916658),(275,117112149532786),(276,75264524655623515695046702),(277,9187564043223428407342),(278,7600851283172352196654),(280,1085497266461089838),(281,9187564045425672847533),(282,1058472368483975227),(283,132505044336782),(284,2031802),(286,8633724803119682158618),(288,96768432914478),(295,136905641074802),(297,616566985867966611231621955616),(300,1532018),(302,7718420535),(313,100617327632498),(314,8486339999517479657504),(315,62125561430033),(317,16174547089),(319,113259563843727),(323,10403111055),(324,292766965087731744),(330,14228701299),(331,1121528813870293106),(333,136351656599662),(335,563009333156601885),(336,1121528813870358643),(337,1802321),(345,14027399283),(354,72540862375135072578109472),(355,128658296455215),(357,134704335569011),(358,136904768413877),(359,13893181555),(360,136354877825134),(367,9187559539075991535731),(369,136904768725107),(375,121510196109427),(383,508942496047685664),(384,75264487744095128156168307),(395,453119302236781511120410304526),(399,136905372786883),(400,1116998273120780440),(402,6715425585332478730355),(405,1121528813869965426),(417,10133700622),(418,7600923335263932358715),(422,13892821137),(423,9150666051479267827827),(424,7919493167),(425,97311141593120),(426,1035941171979771982),(427,1117005965272440910),(433,1053968769527734336),(435,1121528264047370354),(443,9596829722),(449,136351656632435),(450,7084252352374509142076),(451,9187559539076595515507),(452,1121528813870276723),(453,8486457153039699083379),(454,13288923274),(462,107206343393294),(469,9187564043223428407410),(471,136901480063090),(472,12282126450),(474,136905372786869),(477,1053956125546889354),(486,1035941177416278150),(488,8855085735304879144986),(491,1044962120432017454),(494,950359589014364275),(502,1040453022977859699),(505,136901345615986),(507,8855387528161456685171),(511,644073574545883183),(512,8154384220769223819403),(515,4169446095851635728398),(516,495439944778039310),(517,495439394686681102),(521,126457931743432),(526,508942495779250208),(540,105563317993505),(542,1053956125547126926),(549,1053955574985515066),(568,1035944476353822835),(571,105563586494497),(578,66497856869814173953056908),(581,4612167953620597448730),(584,102265050628110),(595,1466515),(614,1121528813870244013),(616,927827290380312637),(621,136901480063142),(622,1085496168560328873),(634,8855491110949664440362),(673,50031738748942),(684,1080977167783157775),(685,9187564043223227007144),(689,131953878499355),(694,136904701403248),(699,126457931768014),(710,15053083661530871676982),(725,1085496716705276043),(726,58032498107127562383130638),(730,9187564045425673101506),(738,616566985868164850988013240472),(752,12282388627),(755,14462787851172166025270),(760,3219811),(762,7084252321034669391886),(763,131955691208861),(765,1035908187906162790),(776,1053922586415644778),(777,126458669940936),(780,1679563),(817,8892371099300633428145),(825,1085496168560582832),(834,837749804301860922),(841,80273610948698),(847,132505983885488),(849,1053968769527701568),(858,14765531293),(861,114363102224523),(866,75262716644991569742758032),(922,8634004010904221769771),(957,131956832059503),(966,1058459725644046478),(970,72845455256518530608226440),(971,126456320278555),(976,1035941176476033082),(983,131957100691567),(985,136354878374007),(996,13020405905),(1006,707150362641645626),(1007,80273610948732),(1013,9187523489386238115992),(1035,1053955575388168256),(1047,8486340029205837258813),(1050,1053928081825734717),(1060,12483526683),(1070,1085496168627437740),(1079,102266795638811),(1085,13893034119),(1086,72542633375181981325058062),(1089,1085484072456282306),(1093,544971292731113504),(1101,16175038671),(1102,136905372541043),(1107,113813145346198),(1110,126457662529626),(1111,535964092939321361),(1114,132506990534832),(1117,126456051982426),(1121,136901480038553),(1125,1121530463741853896),(1131,131957100494959),(1132,132505379938498),(1149,1121502422705283248),(1150,1121528813870252208),(1157,1085496168627806416),(1172,1085494518957400233),(1176,69517404051404735983771680),(1179,7084112733087063343133),(1184,562999985562935346),(1186,819740904289173527),(1198,725148263845945392),(1206,195),(1207,9150666051479267647654),(1223,75264524556531677361733805),(1229,132504171552921),(1245,9187564044875917402320),(1253,136903493353653),(1254,7600900817820719300686),(1270,1085495067505336465),(1277,127008761258150),(1287,32989308600349),(1291,136904701304985),(1292,1117021364273741935),(1295,128656685891695),(1306,1085496168627699915),(1308,75264524655613069059784898),(1316,121510196502728),(1321,1121530463137489065),(1325,120960507830466),(1330,35737282199569),(1332,121509458231453),(1333,114362632650909),(1334,7600896307069098254368),(1336,819754099772031030),(1358,136905372541104),(1371,4612194960923368357905),(1380,127008761307302),(1388,936862535705018507),(1394,127008760782983),(1399,1121528813870399654),(1404,71333560143779537324466315),(1405,136904030462136),(1407,113259361722383),(1412,927847080649941007),(1427,56826413423925238221193362),(1439,127008760971335),(1443,1121528814071316649),(1445,1085495067773780144),(1453,56826413423925238221193367),(1464,115460935975058),(1470,116562259886225),(1506,132505177284623),(1518,927841582420713487),(1522,563008783400951837),(1525,481935193277063182),(1535,1121521114201645228),(1547,1053941280395296874),(1566,85772310077578),(1568,98967590625448),(1572,32989308600346),(1573,128658296397871),(1575,10469466139),(1584,8633913996085943459883),(1587,5387070839943004946446),(1590,1035926881885814886),(1598,873792346222944394),(1603,43433863675926),(1604,128656685785135),(1610,6863017558368784269427),(1671,1121528813870096557),(1678,126457662529583),(1684,131955220668463),(1703,864726316786909198),(1704,7600923351755667136544),(1705,136905372786872),(1729,126456051982451),(1738,927843781712404495),(1747,8854941601973519376416),(1787,1080990362393010288),(1807,1040455771018895529),(1844,7158178974346951868550),(1848,128658296504431),(1856,1053968769125048378),(1857,128658296397914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574642 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x16c01682eb0589 0xb6017802b007a 0x117423280c516e1 0xb45be824f044a) (w 0x41406b849300b6 0x8e401e81bd12da 0x660158019057e 0x62015c0211aa1)) (q (w 0x250474140198012 0xa1401086a31ce2 0xb600780771d02 0x752017c03b131d) (w 0x263a01ec16b0112 0x16e249803b0306 0x5ac32b83f3182e 0xfcc02d8c6c80bb))) (q (q (w 0xa0c02e85250caa 0x5ac7418941029e 0x30c6258033085a 0x1a8c7408e71068e) (w 0x64010800f00ee 0x82a016c02d0472 0x44407f40339336 0x354c5a583b50b8a)) (q (w 0x16e26c85310ada 0xa5c46c89bb0925 0x14c42b6800f04ba 0x17600c802d0472) (w 0x16a033c1050059 0x7b415084970442 0x26ec4ae849880b7 0xa5c42e88d90496)))) (q (q (q (w 0x205c225805b0656 0x13640338c89143e 0xb402e82390ada 0xafc00780190a62) (w 0x150c09d400f8042 0x79a00cc07b01c2 0x7bc11a402d821e 0xb7a02ec00f0d92)) (q (w 0x58c033c2cf039a 0x8e40d8800702ee 0x19c342407780ba 0x8400c8d4e8143) (w 0x6c403b80a100f6 0x3dc02e8239000e 0x22ea00cc021001a 0x1b840db850b053e))) (q (q (w 0x1b6c36c80810cca 0x17600780190d92 0x100203bc0190431 0x296c09e83b70d76) (w 0xec41b3802302c6 0x17403b8019013e 0x1a12050c1770472 0xec405ac6930a86)) (q (w 0x284048807b013e 0x3402e80770032 0x1222006c1050042 0x5ac0948a7101f2) (w 0x10b424d81910926 0x84002808f0262 0x4140078081001a 0x1b8443781f08033))))) (q (q (q (q (w 0x1b2c006808f0c46 0x3c36c86c90042 0x272c1db40198032 0x714181805d913a) (w 0x1b9c083813100ef 0xeda04fc019001a 0x1a14050c89d039a 0x21ec373809f0122)) (q (w 0x6400682390262 0x4c40bb8076813f 0x21ec0508c6680ef 0x64006809100f6) (w 0x1dc03d8131073a 0x3400c8239020e 0xb203bc219013e 0x340dc80110076))) (q (q (w 0x5dc1d88162805b 0xe61138038813f 0x220c017816b0029 0xebc00b82730072) (w 0xb404f807b016a 0x8e443d80f7075e 0x5e00c800d00ee 0x156c0f6803b0465)) (q (w 0x8e4115810715de 0x6400b8115001a 0x5a42088222805b 0x8ac5778bff07ae) (w 0xb403c823909b2 0x3400c8017022a 0x84005400d8012 0x3dc08280ee8017)))) (q (q (q (w 0x5e00786c9001a 0x1b841a3886f1891 0x318436480210d96 0x5e0078017001a) (w 0x81a00cc0530019 0xb601087030b0e 0x24c2009c0130019 0x340098df70b0e)) (q (w 0x3dc009c019005a 0x19a200cc009020a 0x189c1a68059141e 0x84371800b04ee) (w 0x414009400b801a 0x8400587068027 0x16417f400b8032 0xd9c4b68a5b0082))) (q (q (w 0x4c00682390042 0x3c00580850016 0x41400c8013001a 0x404073400b8012) (w 0x2843ef401390f6 0x18ec03d85ab0f1a 0x1d8429680010a86 0x1c3435487570e96)) (q (w 0xd400b887b0042 0x6611c800b001a 0x2a411282d708c9 0xb651c824f0b3a) (w 0xbe308806d0479 0x1a1201cc0ab01bd 0x431285ab0026 0x1bb437186ef0a5a)))))) (q (q (q (q (q (w 0x5c005887b0d06 0x62009c021001a 0x84006801301f6 0x4ac53586708083) (w 0x161c3a08053913a 0xd400980190082 0x3411c800b085a 0x1be42c381568027)) (q (w 0x312c01086e30dde 0xb1a00cc00d0026 0x1d82009c00d0026 0x4c2c3874100a6) (w 0x2c21680350032 0x125a009c00d0472 0x7b470f82370072 0x16d447e8a351216))) (q (q (w 0x8400984d9099a 0x8e40068035002e 0xb1a009c00b085a 0x66006801301ee) (w 0x212403688af0c49 0xb40118a6b0d0a 0x8437180190762 0x3dc216801710f6)) (q (w 0x3401a80130472 0xffc01740198016 0x1a7c42482370496 0xb40118a6b0c32) (w 0x3dc00c83b10926 0x3401a801710f6 0x4c005842d0472 0x24a41048a52801b)))) (q (q (q (w 0x3426683ab0ab6 0x2c11c80170026 0x16b437f400b8012 0x1ba2006c0210016) (w 0xa22009c00b0e6a 0x2c01086e9068a 0x2c3bd8072802f 0x18c43e4882e8033)) (q (w 0x1c0c08581a30382 0x2c39986ef0042 0x1dec04680190f2e 0x35c03140198016) (w 0x1fc006402386ce 0x8437f86270e0a 0x1fc203400d8016 0x1ba437586250de2))) (q (q (w 0x2adc316402d8016 0x18bc10f8632805f 0x34016802f156e 0xa8c02685770886) (w 0x35c08580230926 0x6407b800b0ef6 0x8c1e8400d8472 0x342b187370e42)) (q (w 0x3600c800b0472 0x843718b090be9 0x9d41aa40198016 0x92011c00b0b0e) (w 0x162012c00b001e 0x1cf2017c0210f92 0x51c290872f0172 0x94023800b0036))))) (q (q (q (q (w 0x2e43a24035801a 0xd437980398ede 0x5bc0068025008e 0x1f2443e40258016) (w 0x1b240998024806b 0x10600780810cca 0x1b643698081023d 0x3c368804101ee)) (q (w 0xbc10740418016 0xbe020800d008e 0xbc03583530459 0x325417480470016) (w 0x10408a823909b6 0x3040164053801a 0x2c06b82a3009a 0x3dc02380250b7e))) (q (q (w 0xbc020800d00a6 0x1b240408140805b 0x62017c00b001e 0x365424840198f92) (w 0x313c03840418016 0x6412880170082 0x125a00bc02d0f92 0x29b200cc49b02fa)) (q (w 0x16fc14a83b90812 0x17dc151800b15fe 0x5c00c819107da 0x340058021142e) (w 0xb40178239004a 0x7c00984f4802f 0xac0cc8251004e 0x179c2c680f70be2)))) (q (q (q (w 0x34259800b001e 0xb411c858f004a 0xe40064013802e 0x84383800f0db6) (w 0x1cdc6d380130de6 0x4e00580130de6 0x2bc17f83470e59 0x1b3c37e86e70e42)) (q (w 0x3400983a70742 0x36004800f0042 0x4e005800f02e5 0x6a00bc0d701e9) (w 0x22b200cc00b1a3a 0x1c44e83cd032e 0x30c3d0801301ee 0x8e4006800b0036))) (q (q (w 0x1f240d18630800f 0x19c409587608027 0x1bbc3a087970026 0x1c00583550b0e) (w 0x1e006800b002e 0x8c00b40138032 0x2c003800d0026 0x4e0d48212800f)) (q (w 0x3c01080470d95 0x41c00981ec802f 0x4e0c4822b022a 0x3400782530d91) (w 0x3426c8013002e 0x2f141a18464801f 0x3c15084930712 0x3e0068239000e))))))) (q (q (q (q (q (q (w 0x3c14b88d90091 0x2400680070472 0x1c005810a800f 0x2c18f80048017) (w 0x16010800d000e 0x1ebc04640078652 0x3614580048017 0x12007c2910009)) (q (w 0x1694002401386b6 0x660288004802f 0x1200fc33b0009 0xcf40024021826e) (w 0x9609a80048047 0x12013c33f0009 0xcdc002402b84b2 0xbe0258004805b))) (q (q (w 0x1201cc0f30009 0xcd400240418672 0x12e10080048093 0x1f72026c35d0009) (w 0x5940024007800e 0x14e5ad800480a3 0x1202ccb270009 0x61c0024037806e)) (q (w 0x186030800480c7 0x12035c19f0009 0x434002406d939a 0x1de0e7800480e7) (w 0x1203cc15d0009 0x7d4002406980d2 0x2160fb800480ff 0x1204fc2050009)))) (q (q (q (w 0x85c00240a1842a 0xa601480048153 0x12055c21b0009 0x2dc00240af8242) (w 0x2de7348004816b 0xaa001c0030009 0x13c03c40058292 0x30c168404f861a)) (q (w 0x2bc0e3885c8173 0x7240318108817f 0x902031c0d9168e 0x4640708231043a) (w 0x1742118ad88183 0x3c40a581db0606 0x310202ec091009e 0x13c017811709b6))) (q (q (w 0xbc00180aa8123 0x2e00b800a8007 0x28e04e81d30145 0x4f452d8a490829) (w 0x46c04440c78892 0x5c005842d007e 0x27405189448113 0x1ecc04481aa813b)) (q (w 0x242c44d4089802e 0x6ac21680a38272 0x22400580bf019a 0x22601587b3002e) (w 0x24e04983c9082d 0x57c1dd803101e1 0xfdc23240318142 0x9ec0198438817f))))) (q (q (q (q (w 0x2bc031403382ce 0xac04480170016 0xacc1c5857681a7 0x35c22988ca81af) (w 0xa5206bc2b30aee 0x124c1d982e307a6 0x35206bc0d701c6 0x2ac02080db018e)) (q (w 0x472063c11b1882 0x5406480270562 0x11942288211094e 0x31c018807b0686) (w 0x30f42324031802e 0x10c01e803105de 0x126c049814d14d6 0x2bc06982cf0926))) (q (q (w 0x10b40b5808f0142 0x232005c00b0112 0xac00580170186 0x122c386400b8012) (w 0x1c1437f87010cd2 0x1600b80048063 0x5a201ec3e7114d 0x119423082d90822)) (q (w 0xb2c249859f0af6 0x232c1c384e905be 0x13c0158067059e 0x1dc02682808087) (w 0x2c021800480cf 0x67408b803e800b 0x2c43d8039016e 0xfc0d080a2807f)))) (q (q (q (w 0x310201fc42d0016 0x21ec01780ab00be 0x1b12021c00b009e 0x17424d8a6b016e) (w 0x10b443d801d059e 0x2c01580430182 0x1600b8005007e 0xfe01580170172)) (q (w 0x10e092812f006d 0x21404d8055016d 0x35c01540438086 0x236202ec005007e) (w 0x31429f82bd0af6 0xc0c03c82e102b2 0x310410e8041005a 0x2c027802f0006))) (q (q (w 0x166429c80768007 0x125c21f84530322 0x184c071841308e2 0x1400e889d1186) (w 0x9c005804f0056 0x1602e803f0006 0x14cc1db8afb0925 0x167c0d38af90a2a)) (q (w 0x15416a8a9d0482 0x1fc0fd80370092 0xc002800d0bc2 0x2c02e803f009e) (w 0xb9c1438050800b 0x52c18181da801b 0x584074807b05c2 0x13c091800d0106)))))) (q (q (q (q (q (w 0x1ec078400d803e 0xc006401f82c2 0x1401f805d0066 0xd3c001c00b003a) (w 0x235c14d400583da 0x13400981da8017 0xfe0938700801b 0x5c00580170009)) (q (w 0x22d2005c02b000b 0x13041c64041843a 0x10421f827f014a 0x87429f820d0156) (w 0x2c00180d910ba 0x640f68039005e 0x2b2408b843c8083 0x640f68019078e))) (q (q (w 0x33426e40498006 0x1560f4838480a3 0x1d202eca190035 0xc8424282bd03d6) (w 0x3743e4899b14d2 0xe4016821d017a 0x2ac01780511882 0xc00581ed0386)) (q (w 0xc202fc0190082 0xa6a01fc669007e 0x15441a84d10a4e 0x104024805f007e) (w 0x3ac36940418032 0x1d636c86e10da2 0x1cec3a48be50cf1 0x10403bc7750ece)))) (q (q (q (w 0x64024805f00ea 0x20d409f84d08083 0x3c0e180aa80bf 0xc02080511882) (w 0x640f6802f0016 0x198c33940418012 0x20e00181ed00a3 0x3c2042c09f0169)) (q (w 0x4c3e48011012e 0x1d2006c04d001a 0x70c1a0800d00aa 0x20c02e81ed0006) (w 0xc0f180850706 0x5c020800b004e 0x2140c581ca801b 0x2c0f180b501b2))) (q (q (w 0x4600b80410006 0x202028c0510005 0xa0c1c1899b02ea 0x176005800d0022) (w 0x92c0aa81b30135 0x1d403b82ed1116 0xe0c028805d007e 0x34008828303da)) (q (w 0x240058041002e 0x36011800b8056 0x4606580d108d5 0x902011c09702c5) (w 0x2c006812306ee 0x7b400180050cc6 0x2b44f64041802e 0x17c02a4051816a))))) (q (q (q (q (w 0x4426080510062 0x94120809b0246 0x9fc03a800302e2 0x9040b88029004a) (w 0x141c1800d0016 0x19e2008c041002e 0x1d9c3a4873b0916 0x1d4018888b0eea)) (q (w 0x8c04a801e8063 0x46401880250042 0x104008824b01b2 0x48c0018005002e) (w 0xac004800d0016 0x25bc70f80ec800b 0x1403081150326 0xdc0ce400b8006))) (q (q (w 0xbc01c81ed1252 0x1400581150032 0x14d40c6400d8006 0xba403084c70a72) (w 0x1fc01481f30066 0x7400681850136 0x140058115008e 0x167a002c02b0006)) (q (w 0x14234800b8982 0x15ec14a400d8006 0x640f681bb1882 0x2c002802f0006) (w 0x3c00680c5057a 0x7b40dd8c41005a 0x64002802f0006 0xe3426087ea8017)))) (q (q (q (w 0x23ec01c800b03ca 0x7b40dd8c41005a 0x1401780030032 0x362c480748017) (w 0x29c007c7c90139 0x6ec620859d0576 0x14017801903da 0x3a008c07b0006)) (q (w 0x1ec01c801118fa 0x440f2800e8023 0x2c052807b012e 0x1405580390092) (w 0x414001400b805e 0x29a435a8280801f 0x340a940118f92 0x27ec0078011001b))) (q (q (w 0x7b40dd800b02b2 0xbc00180050032 0x7b40e180028017 0x2400540118032) (w 0xc9400d400b8022 0x1192008c059009a 0x134013805307ba 0x235c0ff8011002a)) (q (w 0x2c001801703da 0x5c007800d001e 0xaa42ce80048023 0x440098027055e) (w 0x3c00b800d0016 0xf8459f840a8023 0x1b40cd86110162 0xc0128021000e)))))))) (q (q (q (q (q (w 0x5c0f688d7001a 0x2b92003c011001e 0x1c04a80f100c2 0x1e01580030016) (w 0x3fc02980cb02e1 0x1cc2ad8d0f0076 0x5c01581ed0452 0x18c02d400b8006)) (q (w 0xac00b800b035e 0x1e0018005000e 0xb9c02181f9017d 0x5a4048802b0152) (w 0x1408a80790606 0x19a005c0070006 0x2c03480270f92 0x5a4048804f003a))) (q (q (w 0x1408a80790606 0x262005c0070006 0x11c00e800b08ee 0x26c125830f05d2) (w 0x1e418181690122 0x1c0018115000a 0x11c06783768017 0x5a40058123061e)) (q (w 0x45400280790606 0x582006c003000e 0x2c091800d08ee 0x5a403d830f003a) (w 0x45400280790606 0x156a005c003000e 0x24404d800b0076 0x13c03c830302d2)))) (q (q (q (w 0xc0028007022a 0xc00b82c68007 0x78400140059b06 0x80a003c0170b12) (w 0x1c001801703da 0x74c0eb4007800a 0x1c0018bdd0da6 0x321a002c005020a)) (q (w 0x1e1288087062e 0x19a2005cd2902da 0x2ec38287c9126e 0x74001870d1a52) (w 0x34a40038005002e 0x1342003c003000a 0x4107862d0f92 0x1c398868d0dfe))) (q (q (w 0x140018d29003a 0x7407e400781ae 0x1400380031a52 0x1c00180050016) (w 0x2f9401a8674800f 0x34a400e876f0e8a 0x15643b187370006 0x5c0018005000e)) (q (w 0x167c16c80fe800f 0x7b426c8aef059a 0x2e0038005002e 0x782006c01d06c5) (w 0x18c2007c003002e 0x1d34071843f0002 0x3c2c3889d0d2a 0xc00b8c89001a))))) (q (q (q (q (w 0x2e00380050016 0x15a006c3510005 0x266c0598649079e 0x1c41f08beb025a) (w 0x1c14380803f031e 0x21c259801d0d0e 0x1c00280170006 0x1f240008638800f)) (q (w 0x1d9c3a48be50cf2 0x160435287550eea 0x14bc00b8007001a 0x3a000c00b0006) (w 0x6000800b06ae 0x2c0018d1d05a1 0x41438140018002 0x2003c587003a))) (q (q (w 0x6b40ad400b820a 0x107417480790602 0x161c00180070eb6 0x2c000800510f6) (w 0x10c43ca400d8036 0x1bc01e8064801f 0x3a409181270ce2 0x3c3188a6502c2)) (q (w 0x1ac2fd804b0e82 0x1044535401190f6 0x3a409384690ce2 0x22c3188a6502c2) (w 0xc3c63680450022 0x17ec3a0830d0606 0x4643d800300d6 0x4e03c817b0b3d)))) (q (q (w 0x1ec03e800f0c61 0xc3c0088c6d008a 0x34009830d0606 0x2c03585fb059e) (w 0xc00d8587000e 0x6002800110f6 0x1600580171895 0xb42000c0030002)) (w 0xc00280010016 0x4b6802b0012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h79 h95 h107 h108 h109 h112 h114 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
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
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u61 := (R u125 Z3124 125)
  have good : Claims4 f s2574642 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1057,(R u98 Z1949 98),Z3641⟩,⟨Z310,Z1234,Z2348,Z3984⟩,⟨(R u107 Z554 107),Z1423,(R u125 Z2743 125),(R Z4069 u109 109)⟩,⟨(R u112 Z816 112),(R Z1629 u160 160),(R u63 Z3019 63),(R u112 Z816 112)⟩⟩,⟨⟨(R u65 Z115 65),(R u82 Z1114 82),(R u112 Z2039 112),Z3900⟩,⟨Z362,Z1288,Z2499,Z4011⟩,⟨(R Z617 u108 108),Z1443,(R u63 Z2814 63),Z4096⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1689 65) 98),(R u127 (R u125 Z3161 125) 127),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1176 u95 95),Z2060,Z3921⟩,⟨(R u1 Z423 1),Z1344,Z2630,Z4030⟩,⟨Z671,Z1500,(R (R Z2910 u119 119) u128 128),(R Z4127 u109 109)⟩,⟨Z951,Z1778,(R u63 Z3242 63),Z951⟩⟩,⟨⟨(R u65 Z238 65),Z1211,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3942⟩,⟨Z498,(R (R Z1390 u95 95) u123 123),Z2682,(R Z4049 u126 126)⟩,⟨(R (R u15 Z748 15) u143 143),Z1540,(R u125 Z2956 125),(R Z4157 u126 126)⟩,⟨(R u82 Z1000 82),Z1866,Z3328,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1070,(R Z1983 u167 167),Z3756⟩,⟨Z329,Z1259,(R (R Z2380 u109 109) u126 126),Z3988⟩,⟨Z575,Z1427,Z2753,Z4076⟩,⟨Z820,Z1644,(R u63 Z3031 63),Z820⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1121 82),Z2043,Z3904⟩,⟨Z386,(R u82 Z1316 82),(R Z2538 u114 114),(R Z4015 u126 126)⟩,⟨Z628,Z1447,(R u63 Z2821 63),Z4100⟩,⟨(R u82 Z903 82),(R u34 (R Z1729 u2 2) 34),Z3194,(R u82 Z903 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1181 u95 95) u119 119),(R u107 Z2094 107),Z3925⟩,⟨(R u65 Z441 65),Z1357,(R Z2644 u123 123),Z4034⟩,⟨Z704,Z1510,Z2922,(R Z4131 u109 109)⟩,⟨Z962,(R u107 Z1790 107),(R u63 Z3246 63),Z962⟩⟩,⟨⟨Z275,Z1215,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3946⟩,⟨Z512,Z1394,(R Z2696 u114 114),Z4053⟩,⟨(R u15 Z778 15),(R u63 Z1560 63),Z2965,(R Z4161 u126 126)⟩,⟨(R u82 Z1010 82),Z1894,Z3495,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1075,Z1991,Z3852⟩,⟨Z342,Z1267,(R u112 Z2476 112),(R Z3997 u109 109)⟩,⟨Z597,Z1432,Z2782,Z4080⟩,⟨(R Z824 u79 79),(R (R Z1654 u95 95) u128 128),(R Z3092 u188 188),(R Z824 u79 79)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1151 u151 151),Z2047,Z3912⟩,⟨Z399,(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),Z4019⟩,⟨Z637,(R (R Z1473 u61 61) u157 157),Z2859,Z4106⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1735 98),(R (R Z3200 u61 61) u190 190),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u65 Z221 65),Z1191,(R u98 Z2148 98),(R Z3930 u109 109)⟩,⟨(R u65 Z450 65),(R Z1366 u155 155),Z2652,Z4038⟩,⟨Z719,Z1519,(R (R Z2935 u61 61) u185 185),Z4145⟩,⟨Z967,(R u98 Z1826 98),(R u63 Z3268 63),Z967⟩⟩,⟨⟨Z282,Z1222,Z2285,Z3955⟩,⟨(R u15 Z524 15),Z1406,Z2710,Z4060⟩,⟨(R u15 Z783 15),(R u63 Z1568 63),Z2977,Z4165⟩,⟨Z1032,(R u34 Z1911 34),Z3517,Z1032⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1103 82),(R (R Z2010 u111 111) u119 119),Z3868⟩,⟨(R Z350 u79 79),Z1282,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z4007⟩,⟨(R Z613 u108 108),Z1438,(R (R Z2804 u114 114) u126 126),Z4092⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z159,Z1156,(R u112 Z2054 112),Z3916⟩,⟨Z405,(R u82 Z1332 82),(R Z2619 u179 179),(R Z4024 u109 109)⟩,⟨(R (R Z666 u79 79) u109 109),(R u125 Z1491 125),Z2904,Z4111⟩,⟨Z941,Z1746,(R u63 Z3234 63),Z941⟩⟩,⟨⟨(R u65 Z231 65),Z1199,(R u98 Z2161 98),Z3936⟩,⟨Z486,Z1375,Z2678,Z4045⟩,⟨Z723,Z1529,(R u125 Z2945 125),Z4153⟩,⟨(R u18 Z981 18),(R u98 Z1838 98),Z3317,(R u18 Z981 18)⟩⟩,⟨⟨(R Z299 u66 66),Z1226,(R (R Z2300 u61 61) u173 173),Z3959⟩,⟨(R u107 Z542 107),Z1412,(R (R Z2726 u61 61) u181 181),(R Z4064 u126 126)⟩,⟨Z791,(R u63 (R u15 Z1573 15) 63),Z3001,Z791⟩,⟨Z1048,(R u98 Z1942 98),Z3559,Z1048⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1063,Z1958,Z3644⟩,⟨(R u15 Z314 15),Z1235,Z2349,Z3985⟩,⟨(R u107 Z558 107),Z1424,(R u125 Z2744 125),Z4073⟩,⟨Z817,(R Z1630 u160 160),(R u63 Z3023 63),Z817⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1115 82),Z2040,Z3901⟩,⟨(R Z377 u136 136),(R u18 Z1290 18),Z2512,Z4012⟩,⟨Z618,Z1444,(R u63 Z2815 63),Z4097⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1692 65) 98),(R u127 (R u125 Z3163 125) 127),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1177 u95 95) u119 119),Z2064,Z3922⟩,⟨(R u1 Z426 1),Z1350,Z2636,Z4031⟩,⟨Z679,Z1501,(R Z2911 u128 128),(R Z4128 u109 109)⟩,⟨Z952,(R u107 Z1780 107),(R u63 Z3243 63),Z952⟩⟩,⟨⟨(R u65 Z239 65),Z1212,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3943⟩,⟨(R Z507 u66 66),(R Z1391 u123 123),Z2690,Z4050⟩,⟨(R (R u15 Z749 15) u143 143),(R Z1548 u126 126),(R u125 Z2957 125),Z4158⟩,⟨(R u82 Z1007 82),Z1875,Z3427,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1071,(R Z1984 u167 167),Z3767⟩,⟨Z330,Z1262,(R u63 Z2396 63),Z3992⟩,⟨Z585,Z1428,Z2755,Z4077⟩,⟨(R u112 Z821 112),Z1646,(R u63 Z3036 63),(R u112 Z821 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1126,Z2044,Z3905⟩,⟨Z387,(R u82 Z1319 82),(R Z2539 u114 114),(R Z4016 u126 126)⟩,⟨(R u15 Z631 15),(R (R Z1469 u61 61) u157 157),(R u63 Z2823 63),(R Z4101 u126 126)⟩,⟨(R u82 Z906 82),(R u98 Z1730 98),Z3196,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1182,Z2100,Z3926⟩,⟨(R u65 Z443 65),Z1361,(R (R Z2645 u119 119) u123 123),Z4035⟩,⟨Z715,Z1513,Z2928,(R (R Z4132 u109 109) u126 126)⟩,⟨Z963,(R u107 Z1792 107),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z963⟩⟩,⟨⟨Z276,Z1216,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3948⟩,⟨(R u15 Z513 15),Z1400,(R Z2697 u114 114),(R Z4055 u109 109)⟩,⟨(R u15 Z779 15),(R u63 Z1562 63),Z2966,Z4162⟩,⟨(R u82 Z1011 82),(R Z1900 u109 109),Z3496,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1076,(R (R Z2005 u111 111) u119 119),Z3854⟩,⟨Z345,Z1273,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128),(R Z3998 u109 109)⟩,⟨Z599,Z1433,Z2783,(R Z4083 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1655 u95 95) u128 128),(R Z3093 u188 188),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨Z139,(R Z1153 u151 151),(R u112 Z2051 112),Z3913⟩,⟨Z400,(R u82 Z1328 82),Z2594,Z4020⟩,⟨Z638,Z1478,Z2897,Z4108⟩,⟨Z917,(R u98 Z1736 98),(R (R Z3201 u61 61) u190 190),Z917⟩⟩,⟨⟨(R u65 Z225 65),Z1192,(R u98 Z2151 98),Z3932⟩,⟨(R u65 Z452 65),(R Z1367 u155 155),Z2653,(R Z4040 u109 109)⟩,⟨Z720,Z1520,(R (R Z2938 u61 61) u185 185),Z4147⟩,⟨Z970,(R u98 Z1828 98),(R u63 Z3269 63),Z970⟩⟩,⟨⟨(R Z295 u66 66),Z1223,Z2294,Z3956⟩,⟨(R u15 Z529 15),Z1407,(R (R Z2721 u61 61) u181 181),Z4061⟩,⟨(R u15 Z785 15),(R u63 (R u15 Z1569 15) 63),Z2978,(R Z4166 u126 126)⟩,⟨Z1038,(R u98 Z1932 98),Z3521,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1107 82),Z2011,Z3895⟩,⟨(R Z351 u79 79),Z1283,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128),Z4008⟩,⟨(R Z614 u108 108),Z1439,(R (R Z2805 u114 114) u126 126),Z4093⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),(R (R Z3119 u123 123) u128 128),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z172,Z1158,(R u112 Z2055 112),(R Z3917 u126 126)⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),(R Z2620 u179 179),Z4026⟩,⟨(R (R Z667 u79 79) u109 109),(R u125 Z1492 125),(R (R Z2906 u119 119) u128 128),Z4112⟩,⟨Z948,Z1752,(R u63 Z3235 63),Z948⟩⟩,⟨⟨(R u65 Z232 65),Z1201,(R u98 Z2163 98),Z3937⟩,⟨Z488,Z1381,Z2679,Z4046⟩,⟨(R u15 Z735 15),Z1532,Z2946,Z4154⟩,⟨(R Z995 u148 148),(R u98 Z1841 98),Z3323,(R Z995 u148 148)⟩⟩,⟨⟨Z300,Z1228,(R (R Z2302 u61 61) u173 173),(R Z3960 u126 126)⟩,⟨Z546,Z1413,Z2733,Z4065⟩,⟨Z794,Z1606,Z3007,Z794⟩,⟨Z1051,(R u98 Z1943 98),Z3613,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1064,(R Z1979 u167 167),Z3651⟩,⟨(R u15 Z317 15),Z1248,(R u112 Z2368 112),Z3986⟩,⟨(R Z559 u79 79),Z1425,(R u125 Z2746 125),Z4074⟩,⟨(R u112 Z818 112),(R Z1631 u160 160),(R u63 Z3025 63),(R u112 Z818 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1119 82),Z2041,Z3902⟩,⟨(R Z378 u136 136),(R u18 Z1297 18),Z2525,Z4013⟩,⟨(R u15 Z621 15),Z1445,(R u63 Z2817 63),Z4098⟩,⟨(R u82 Z901 82),(R u98 (R u65 Z1694 65) 98),(R u127 (R u125 Z3165 125) 127),(R u82 Z901 82)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1179 u95 95) u119 119),Z2070,Z3923⟩,⟨(R u65 Z434 65),Z1351,(R (R Z2641 u119 119) u123 123),Z4032⟩,⟨Z680,Z1503,Z2912,(R Z4129 u109 109)⟩,⟨Z960,(R u107 Z1781 107),(R u63 Z3244 63),Z960⟩⟩,⟨⟨Z244,Z1213,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3944⟩,⟨(R Z509 u66 66),(R (R Z1392 u95 95) u123 123),Z2691,Z4051⟩,⟨(R (R u15 Z750 15) u143 143),(R Z1551 u126 126),Z2958,Z4159⟩,⟨(R u82 Z1008 82),Z1881,Z3488,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1072,Z1985,Z3773⟩,⟨Z332,Z1264,(R u63 (R u15 Z2398 15) 63),Z3993⟩,⟨Z592,Z1429,Z2767,(R Z4078 u126 126)⟩,⟨(R u112 Z822 112),Z1649,(R Z3042 u43 43),(R u112 Z822 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1129,(R u112 Z2045 112),Z3906⟩,⟨Z388,(R u82 Z1322 82),(R u34 (R u18 Z2551 18) 34),Z4017⟩,⟨(R u15 Z633 15),(R (R Z1470 u61 61) u157 157),(R u63 Z2824 63),(R Z4102 u126 126)⟩,⟨(R u82 Z907 82),(R u98 Z1731 98),(R (R Z3198 u61 61) u190 190),(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1184,(R u107 Z2106 107),Z3927⟩,⟨(R u65 Z446 65),(R Z1363 u155 155),(R (R Z2646 u119 119) u123 123),Z4036⟩,⟨Z716,Z1515,(R (R Z2933 u61 61) u185 185),Z4141⟩,⟨Z964,Z1795,(R u63 Z3265 63),Z964⟩⟩,⟨⟨Z277,Z1217,Z2239,Z3949⟩,⟨(R u15 Z517 15),Z1401,(R Z2699 u114 114),Z4057⟩,⟨(R u15 Z780 15),(R u63 (R u15 Z1563 15) 63),Z2971,Z4163⟩,⟨(R u82 Z1012 82),(R Z1903 u109 109),Z3503,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),Z3857⟩,⟨(R Z347 u79 79),Z1274,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z4005⟩,⟨Z608,Z1436,Z2795,(R Z4084 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1656 u95 95) u128 128),(R Z3094 u188 188),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z146,(R Z1154 u151 151),(R u112 Z2052 112),Z3914⟩,⟨Z402,(R u82 Z1329 82),(R Z2615 u179 179),Z4021⟩,⟨Z650,(R u125 Z1480 125),Z2898,Z4109⟩,⟨Z935,(R u98 Z1739 98),(R (R Z3202 u61 61) u190 190),Z935⟩⟩,⟨⟨(R u65 Z226 65),Z1196,(R u98 Z2152 98),Z3934⟩,⟨Z455,Z1369,Z2654,Z4042⟩,⟨Z721,Z1527,(R u125 Z2943 125),Z4149⟩,⟨(R u18 Z972 18),(R u98 Z1829 98),(R u63 Z3271 63),(R u18 Z972 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1224,(R (R Z2297 u61 61) u173 173),Z3957⟩,⟨(R Z536 u43 43),Z1410,(R (R Z2722 u61 61) u181 181),Z4062⟩,⟨Z788,(R u63 Z1571 63),Z2994,(R Z4167 u126 126)⟩,⟨Z1044,(R u98 Z1936 98),Z3524,Z1044⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1109 82),Z2018,Z3896⟩,⟨(R Z352 u79 79),Z1285,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z4009⟩,⟨(R Z615 u108 108),Z1440,(R u63 Z2808 63),Z4094⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z184,Z1161,Z2056,Z3918⟩,⟨(R u1 Z420 1),Z1337,Z2623,Z4028⟩,⟨(R (R Z668 u79 79) u109 109),(R u125 Z1493 125),(R (R Z2907 u119 119) u128 128),(R Z4113 u126 126)⟩,⟨Z949,(R Z1770 u43 43),(R u63 Z3236 63),Z949⟩⟩,⟨⟨(R u65 Z233 65),Z1202,(R Z2166 u108 108),Z3938⟩,⟨Z491,(R Z1388 u95 95),Z2680,Z4047⟩,⟨(R (R u15 Z746 15) u143 143),Z1534,Z2948,Z4155⟩,⟨(R u82 Z997 82),(R Z1850 u108 108),Z3325,(R u82 Z997 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1229,Z2329,Z3981⟩,⟨(R u107 Z547 107),Z1414,(R u125 Z2734 125),Z4066⟩,⟨Z814,(R Z1627 u160 160),(R (R Z3012 u114 114) u126 126),Z814⟩,⟨Z1052,(R u98 Z1944 98),Z3633,Z1052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1065,(R Z1982 u167 167),Z3670⟩,⟨(R u15 Z320 15),Z1256,(R u112 Z2370 112),Z3987⟩,⟨Z565,Z1426,(R Z2749 u119 119),Z4075⟩,⟨(R u112 Z819 112),Z1643,(R u63 Z3029 63),(R u112 Z819 112)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1120 82),(R u112 Z2042 112),Z3903⟩,⟨Z384,(R u18 Z1299 18),(R Z2537 u114 114),Z4014⟩,⟨(R u15 Z622 15),Z1446,(R u63 Z2820 63),Z4099⟩,⟨(R u82 Z902 82),(R u98 (R u65 Z1695 65) 98),(R (R u125 (R Z3175 u109 109) 125) u126 126),(R u82 Z902 82)⟩⟩,⟨⟨Z194,(R (R Z1180 u95 95) u119 119),(R u107 Z2093 107),Z3924⟩,⟨(R u65 Z440 65),Z1356,(R (R Z2642 u119 119) u123 123),(R Z4033 u126 126)⟩,⟨(R Z694 u142 142),Z1504,Z2916,(R Z4130 u109 109)⟩,⟨Z961,(R u107 Z1789 107),(R u63 Z3245 63),Z961⟩⟩,⟨⟨Z262,Z1214,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3945⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),Z2693,Z4052⟩,⟨Z777,(R u63 Z1557 63),(R Z2962 u123 123),Z4160⟩,⟨(R u82 Z1009 82),Z1882,Z3491,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1074,Z1988,Z3823⟩,⟨Z336,Z1265,(R u63 (R u15 Z2402 15) 63),Z3994⟩,⟨Z594,Z1430,Z2768,Z4079⟩,⟨(R u112 Z823 112),(R Z1653 u95 95),Z3071,(R u112 Z823 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1132,(R u112 Z2046 112),(R Z3908 u109 109)⟩,⟨Z398,(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),Z4018⟩,⟨(R u15 Z634 15),(R (R Z1471 u61 61) u157 157),(R u63 Z2826 63),(R Z4104 u109 109)⟩,⟨(R u82 Z910 82),(R u98 Z1732 98),(R (R Z3199 u61 61) u190 190),(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1190,(R Z2115 u109 109),Z3928⟩,⟨(R u65 Z447 65),(R Z1364 u155 155),Z2647,Z4037⟩,⟨Z718,Z1516,(R (R Z2934 u61 61) u185 185),Z4143⟩,⟨Z966,(R u34 Z1800 34),(R u63 Z3266 63),Z966⟩⟩,⟨⟨Z281,Z1218,Z2243,(R Z3951 u109 109)⟩,⟨(R u15 Z518 15),Z1404,Z2700,Z4059⟩,⟨(R u15 Z782 15),(R u63 Z1566 63),Z2972,(R Z4164 u126 126)⟩,⟨Z1023,Z1905,Z3506,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),Z3866⟩,⟨(R Z348 u79 79),Z1277,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128),Z4006⟩,⟨Z612,Z1437,(R (R Z2800 u114 114) u126 126),Z4091⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1657 u95 95) u128 128),(R Z3096 u188 188),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z158,(R Z1155 u151 151),Z2053,Z3915⟩,⟨Z403,(R u82 Z1331 82),(R Z2616 u179 179),Z4022⟩,⟨Z652,(R u125 Z1482 125),Z2901,Z4110⟩,⟨Z938,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3233 63),Z938⟩⟩,⟨⟨(R u65 Z227 65),Z1198,(R u98 Z2160 98),Z3935⟩,⟨Z459,Z1370,Z2665,Z4044⟩,⟨Z722,Z1528,(R u125 Z2944 125),(R Z4151 u126 126)⟩,⟨(R u18 Z974 18),(R u98 Z1837 98),(R u63 Z3273 63),(R u18 Z974 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1225,(R (R Z2299 u61 61) u173 173),Z3958⟩,⟨Z541,Z1411,(R (R Z2724 u61 61) u181 181),Z4063⟩,⟨Z789,(R u63 (R u15 Z1572 15) 63),Z2995,Z789⟩,⟨Z1046,(R u98 Z1937 98),Z3553,Z1046⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1113 82),Z2021,Z3899⟩,⟨Z353,Z1286,Z2488,Z4010⟩,⟨(R Z616 u108 108),Z1441,(R u63 Z2811 63),Z4095⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z185,Z1167,(R u112 Z2057 112),Z3920⟩,⟨(R u1 Z421 1),Z1341,Z2624,Z4029⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1494 u95 95),(R (R Z2909 u119 119) u128 128),(R Z4125 u109 109)⟩,⟨Z950,(R u107 Z1777 107),(R u63 Z3241 63),Z950⟩⟩,⟨⟨(R u65 Z237 65),Z1210,(R u107 Z2211 107),(R Z3939 u126 126)⟩,⟨Z497,(R (R Z1389 u95 95) u123 123),Z2681,Z4048⟩,⟨(R (R u15 Z747 15) u143 143),Z1538,(R u125 Z2955 125),Z4156⟩,⟨(R u82 Z998 82),Z1852,Z3327,(R u82 Z998 82)⟩⟩,⟨⟨(R u15 Z309 15),Z1231,Z2339,Z3982⟩,⟨(R u107 Z548 107),Z1421,(R u125 Z2735 125),Z4067⟩,⟨Z815,(R Z1628 u160 160),(R (R Z3016 u114 114) u126 126),Z815⟩,⟨Z1053,(R u98 Z1948 98),Z3639,Z1053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
