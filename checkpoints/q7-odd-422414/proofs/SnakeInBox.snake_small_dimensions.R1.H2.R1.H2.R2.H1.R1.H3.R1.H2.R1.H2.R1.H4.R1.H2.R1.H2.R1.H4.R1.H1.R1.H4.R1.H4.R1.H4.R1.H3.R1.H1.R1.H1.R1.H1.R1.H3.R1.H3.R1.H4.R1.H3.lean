import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7047094345) (lf 3490079) (lf 141838208024582)) (node (lf 10403111059) (lf 62128917192721) (lf 3424627) (lf 10403111059)) (node (lf 1482925) (lf 53332555816989) (lf 1482925) (lf 1482925)) (node (lf 7583703057) (lf 132507057873101) (lf 7583703057) (lf 7583703057))) (node (node (lf 11208417415) (lf 129206509478091) (lf 3162419) (lf 11208417415)) (node (lf 10671546503) (lf 6107586579) (lf 3539327) (lf 10671546503)) (node (lf 10994520702001000833034) (lf 139103322218709) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12685058197) (lf 1657386792259289136) (lf 12685058197) (lf 12685058197))) (node (node (lf 13624500363) (lf 14027432139) (lf 3293509) (lf 13624500363)) (node (lf 120409073885339) (lf 1777875) (lf 113260301500446) (lf 120409073885339)) (node (lf 3288702989) (lf 15101305049) (lf 3288702989) (lf 3288702989)) (node (lf 102816283967642) (lf 16913440948) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 113810124955787) (lf 113813078204559) (lf 3440993) (lf 113810124955787)) (node (lf 1288081172555055118) (lf 51133398278219) (lf 128655343566906) (lf 1288081172555055118)) (node (lf 1360113478899384334) (lf 1630361895557480490) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 178126521466952) (lf 3162371) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 9799024774) (lf 13490512009) (lf 3227941) (lf 9799024774)) (node (lf 14161436819) (lf 114912858316945) (lf 3449251) (lf 14161436819)) (node (lf 161631296610310) (lf 53332555767837) (lf 161631296610310) (lf 161631296610310)) (node (lf 132503030849705) (lf 139104396091597) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 11342585993) (lf 129207314768011) (lf 3359035) (lf 11342585993)) (node (lf 50029859676187) (lf 14698569875) (lf 123154966773776) (lf 50029859676187)) (node (lf 129204361732267) (lf 139103053652125) (lf 129204361732267) (lf 129204361732267)) (node (lf 33539064422427) (lf 132506990739632) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 43432789811215) (lf 14832771277) (lf 3244363) (lf 43432789811215)) (node (lf 120407194820747) (lf 1630359) (lf 138549069316126) (lf 120407194820747)) (node (lf 12684992683) (lf 6644359207) (lf 12684992683) (lf 12684992683)) (node (lf 8389107771) (lf 860249) (lf 8389107771) (lf 8389107771))) (node (node (lf 113811198697607) (lf 114363102445710) (lf 3457383) (lf 113811198697607)) (node (lf 15100797085) (lf 121510733439179) (lf 128656685744206) (lf 15100797085)) (node (lf 97318524477583) (lf 15772237994) (lf 97318524477583) (lf 97318524477583)) (node (lf 14228750536) (lf 3260675) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 2617434119) (lf 15638012041) (lf 3211559) (lf 2617434119)) (node (lf 1237015) (lf 132506252353743) (lf 3391869) (lf 1237015)) (node (lf 15637749927) (lf 123709890978005) (lf 15637749927) (lf 15637749927)) (node (lf 1466419) (lf 1135037413930401964) (lf 1466419) (lf 1466419))) (node (node (lf 5033287691) (lf 1679437) (lf 3350935) (lf 5033287691)) (node (lf 50029859659787) (lf 5973385237) (lf 102265050841116) (lf 50029859659787)) (node (lf 129205167022219) (lf 6510338079) (lf 129205167022219) (lf 129205167022219)) (node (lf 1414163272302936090) (lf 6644457523) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 43432789794823) (lf 44535523139599) (lf 3490127) (lf 43432789794823)) (node (lf 8043492070650799079562) (lf 6510288969) (lf 1785946) (lf 8043492070650799079562)) (node (lf 15906349229) (lf 1908841) (lf 15906349229) (lf 15906349229)) (node (lf 8389107741) (lf 1711436585663037500) (lf 8389107741) (lf 8389107741))) (node (node (lf 14027202705) (lf 53331750412361) (lf 3244397) (lf 14027202705)) (node (lf 1286289) (lf 120960977617098) (lf 138553095848026) (lf 1286289)) (node (lf 96768768655502) (lf 68726792478797) (lf 96768768655502) (lf 96768768655502)) (node (lf 1468216364308684806) (lf 3514795) (lf 1468216364308684806) (lf 1468216364308684806)))) (node (node (node (lf 13355786375) (lf 58829174300683) (lf 3326251) (lf 13355786375)) (node (lf 10671546503) (lf 132506252353737) (lf 3408255) (lf 10671546503)) (node (lf 58827831877675) (lf 121510733455517) (lf 58827831877675) (lf 58827831877675)) (node (lf 12081062034) (lf 62129722499121) (lf 12081062034) (lf 12081062034))) (node (node (lf 11476787339) (lf 6241787981) (lf 3178821) (lf 11476787339)) (node (lf 102815008792731) (lf 14832836821) (lf 128653330300956) (lf 102815008792731)) (node (lf 3288703019) (lf 1843297) (lf 3288703019) (lf 3288703019)) (node (lf 102816351084699) (lf 203416228479026) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 87420906365063) (lf 12322848423588720623630) (lf 3391835) (lf 87420906365063)) (node (lf 14832345243) (lf 1843417) (lf 2064508) (lf 14832345243)) (node (lf 26941189316623) (lf 15638003880) (lf 26941189316623) (lf 26941189316623)) (node (lf 139100906021021) (lf 139104597409980) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 5570224147) (lf 62128917192781) (lf 3375473) (lf 5570224147)) (node (lf 123155906789520) (lf 1810525) (lf 131957099724906) (lf 123155906789520)) (node (lf 3288719377) (lf 13429734148749316948012) (lf 3288719377) (lf 3288719377)) (node (lf 13893165191) (lf 3244303) (lf 13893165191) (lf 13893165191))))) (node (node (node (node (lf 1138823) (lf 14027399367) (lf 3522847) (lf 1138823)) (node (lf 12013723795) (lf 101553901283135817486237712) (lf 3252619) (lf 12013723795)) (node (lf 12081004712) (lf 68725718605901) (lf 12081004712) (lf 12081004712)) (node (lf 11216124826914795126800) (lf 132507057873069) (lf 11216124826914795126800) (lf 11216124826914795126800))) (node (node (lf 13356032135) (lf 129207314784459) (lf 3277107) (lf 13356032135)) (node (lf 118757323341960) (lf 1522266157712302098) (lf 85771570872336) (lf 118757323341960)) (node (lf 10994736874783114616842) (lf 139103322218701) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16443220149) (lf 132507057856689) (lf 16443220149) (lf 16443220149))) (node (node (lf 1171471) (lf 14832738507) (lf 3342661) (lf 1171471)) (node (lf 102815008776339) (lf 1777863) (lf 119857371365406) (lf 102815008776339)) (node (lf 7315267629) (lf 15101305041) (lf 7315267629) (lf 7315267629)) (node (lf 1548349) (lf 16443408564) (lf 1548349) (lf 1548349))) (node (node (lf 113811198697611) (lf 114363102478534) (lf 3490145) (lf 113811198697611)) (node (lf 1288081172555022350) (lf 51133398212635) (lf 131953878499386) (lf 1288081172555022350)) (node (lf 1360112928808026126) (lf 130307900137643) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1679561) (lf 3187075) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1543626759) (lf 14564335817) (lf 3309861) (lf 1543626759)) (node (lf 7748434236364146507923) (lf 123709085573321) (lf 3187075) (lf 7748434236364146507923)) (node (lf 96218610196615) (lf 68725987057741) (lf 96218610196615) (lf 96218610196615)) (node (lf 132503030849681) (lf 139104396091565) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 900812294115631238) (lf 981897982156300426) (lf 3391803) (lf 900812294115631238)) (node (lf 50031738724379) (lf 119860996235410) (lf 128652524994576) (lf 50031738724379)) (node (lf 102816082649227) (lf 8265136760400524181660) (lf 102816082649227) (lf 102816082649227)) (node (lf 32439015923739) (lf 132506990543024) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 25840603750411) (lf 15906513101) (lf 3342667) (lf 25840603750411)) (node (lf 120409073901723) (lf 118761350283414) (lf 1425454) (lf 120409073901723)) (node (lf 15906218155) (lf 196819561496646) (lf 15906218155) (lf 15906218155)) (node (lf 68723570860077) (lf 206715971502168) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 113811198828687) (lf 113813011087502) (lf 3391851) (lf 113811198828687)) (node (lf 1302673) (lf 121510733439131) (lf 138552290541646) (lf 1302673)) (node (lf 96768768688294) (lf 1941613) (lf 96768768688294) (lf 96768768688294)) (node (lf 1630279) (lf 3293443) (lf 1630279) (lf 1630279)))) (node (node (node (lf 4764917767) (lf 1663051) (lf 3162411) (lf 4764917767)) (node (lf 152833659912198) (lf 132505178595473) (lf 3416479) (lf 152833659912198)) (node (lf 15637815465) (lf 123709890977997) (lf 15637815465) (lf 15637815465)) (node (lf 3959840787) (lf 1135039063399170220) (lf 3959840787) (lf 3959840787))) (node (node (lf 2885902347) (lf 5436448843) (lf 3375425) (lf 2885902347)) (node (lf 50031738740763) (lf 14564368595) (lf 113260167282716) (lf 50031738740763)) (node (lf 837765199746654346) (lf 6376087631) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1414162721943142426) (lf 203417436569682) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 43433863667727) (lf 44535523106831) (lf 3260753) (lf 43433863667727)) (node (lf 8043618171440365453450) (lf 15101272277) (lf 1835104) (lf 8043618171440365453450)) (node (lf 1433647) (lf 925801) (lf 1433647) (lf 1433647)) (node (lf 103916399665309) (lf 1711436585662906428) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7674638247921714299016) (lf 62128917192783) (lf 3309933) (lf 7674638247921714299016)) (node (lf 1843357) (lf 120960977617050) (lf 128657893703776) (lf 1843357)) (node (lf 96218677297294) (lf 68726792478765) (lf 96218677297294) (lf 96218677297294)) (node (lf 13893181639) (lf 3547567) (lf 13893181639) (lf 13893181639)))) (node (node (node (lf 10134610055) (lf 12175256455500821782538) (lf 3457327) (lf 10134610055)) (node (lf 1302679) (lf 8855378520966094717072) (lf 3441023) (lf 1302679)) (node (lf 58827831894059) (lf 139103053766861) (lf 58827831894059) (lf 58827831894059)) (node (lf 12685058227) (lf 1657386792527921232) (lf 12685058227) (lf 12685058227))) (node (node (lf 13624270987) (lf 7315529805) (lf 3195205) (lf 13624270987)) (node (lf 120407194837147) (lf 16443482325) (lf 131951865233436) (lf 120407194837147)) (node (lf 4094009387) (lf 1585320401457348696) (lf 4094009387) (lf 4094009387)) (node (lf 103366643826858) (lf 2007157) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 96217938927759) (lf 12322848423038629232654) (lf 3490139) (lf 96217938927759)) (node (lf 14832607389) (lf 1777865) (lf 113262180548666) (lf 14832607389)) (node (lf 25841409253391) (lf 1925227) (lf 25841409253391) (lf 25841409253391)) (node (lf 1135011022027194524) (lf 139104597278908) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 3422773267) (lf 53331750395921) (lf 3457393) (lf 3422773267)) (node (lf 2392108) (lf 53332555817045) (lf 138554169589866) (lf 2392108)) (node (lf 7583703087) (lf 13429788191944845393964) (lf 7583703087) (lf 7583703087)) (node (lf 113263121064070) (lf 3211543) (lf 113263121064070) (lf 113263121064070))))) (node (node (node (node (lf 1204359) (lf 14564270279) (lf 3178789) (lf 1204359)) (node (lf 12013756563) (lf 123709085573325) (lf 3375481) (lf 12013756563)) (node (lf 1368103) (lf 68725718605853) (lf 1368103) (lf 1368103)) (node (lf 132503030849709) (lf 139104127639757) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 7305658333200028598407) (lf 129207314800843) (lf 3309875) (lf 7305658333200028598407)) (node (lf 1269787) (lf 14698586323) (lf 1179664) (lf 1269787)) (node (lf 10994736881380184383498) (lf 139103322218653) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16443154581) (lf 132507057660081) (lf 16443154581) (lf 16443154581))) (node (node (lf 17043571204107) (lf 15906480331) (lf 3211591) (lf 17043571204107)) (node (lf 120407194820755) (lf 1728711) (lf 123155906297886) (lf 120407194820755)) (node (lf 7315365933) (lf 123709823844560) (lf 7315365933) (lf 7315365933)) (node (lf 4094124077) (lf 7852597337) (lf 4094124077) (lf 4094124077))) (node (node (lf 96217938911367) (lf 936862535504150670) (lf 3514795) (lf 96217938911367)) (node (lf 87421510402190) (lf 12765570287955624935450) (lf 138550948364346) (lf 87421510402190)) (node (lf 97318524510375) (lf 15839617226) (lf 97318524510375) (lf 97318524510375)) (node (lf 1745097) (lf 3195139) (lf 1745097) (lf 1745097)))) (node (node (node (lf 2617368583) (lf 15638077641) (lf 3326245) (lf 2617368583)) (node (lf 14295408787) (lf 132505178595529) (lf 3219847) (lf 14295408787)) (node (lf 11275657350) (lf 53332555702301) (lf 11275657350) (lf 11275657350)) (node (lf 797232803100295312) (lf 1135039063399416012) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 1138699) (lf 1053955576194228362) (lf 3506491) (lf 1138699)) (node (lf 50029859659795) (lf 1744981) (lf 138548129792016) (lf 50029859659795)) (node (lf 129205167055019) (lf 6510338139) (lf 129205167055019) (lf 129205167055019)) (node (lf 1414163272303001642) (lf 132506722107568) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 43432789794827) (lf 15906611405) (lf 3359055) (lf 43432789794827)) (node (lf 120409073868947) (lf 1777753) (lf 1523770) (lf 120409073868947)) (node (lf 12685025453) (lf 196819561496614) (lf 12685025453) (lf 12685025453)) (node (lf 68723570860061) (lf 2072701) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 7600770206283894702214) (lf 1712209) (lf 3457387) (lf 7600770206283894702214)) (node (lf 1843359) (lf 121510733373595) (lf 123159932829786) (lf 1843359)) (node (lf 792729753094504590) (lf 68727060930667) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5302198343) (lf 3350935) (lf 5302198343) (lf 5302198343)))) (node (node (node (lf 4765048839) (lf 58829979623499) (lf 3244331) (lf 4765048839)) (node (lf 10671546515) (lf 132506252353741) (lf 3359103) (lf 10671546515)) (node (lf 1400875) (lf 139103322218715) (lf 1400875) (lf 1400875)) (node (lf 168229171781650) (lf 1974385) (lf 168229171781650) (lf 168229171781650))) (node (node (lf 5033385995) (lf 6241755211) (lf 3473729) (lf 5033385995)) (node (lf 87421711769747) (lf 14832804051) (lf 119857237147676) (lf 87421711769747)) (node (lf 1053937981860438154) (lf 6376087583) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 103916399648939) (lf 203417436569650) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 81605370723237347941498886) (lf 43435743043599) (lf 3277139) (lf 81605370723237347941498886)) (node (lf 10478164998020038606868) (lf 1777877) (lf 1917034) (lf 10478164998020038606868)) (node (lf 26941189349415) (lf 860233) (lf 26941189349415) (lf 26941189349415)) (node (lf 139100906021045) (lf 139104127525053) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1812127763) (lf 53331750412305) (lf 3342701) (lf 1812127763)) (node (lf 15100780689) (lf 120960977551514) (lf 131956428636256) (lf 15100780689)) (node (lf 1450033) (lf 68727060930637) (lf 1450033) (lf 1450033)) (node (lf 113812943986823) (lf 3383707) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 11208351879) (lf 12175328513094859710474) (lf 3522863) (lf 11208351879)) (node (lf 1237127) (lf 1728595) (lf 3473791) (lf 1237127)) (node (lf 58827026554891) (lf 121510733389981) (lf 58827026554891) (lf 58827026554891)) (node (lf 12148170901) (lf 1657386792527921200) (lf 12148170901) (lf 12148170901))) (node (node (lf 11476885643) (lf 5436448781) (lf 3227973) (lf 11476885643)) (node (lf 120407060603027) (lf 16443416725) (lf 138548935098396) (lf 120407060603027)) (node (lf 7315234859) (lf 1585320401457348688) (lf 7315234859) (lf 7315234859)) (node (lf 103366643826842) (lf 1024117) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 113810124972175) (lf 114912858300615) (lf 3318163) (lf 113810124972175)) (node (lf 1302559) (lf 15101272265) (lf 119859250413626) (lf 1302559)) (node (lf 1360113478899417126) (lf 1630362445917470794) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 499761) (lf 139104060407996) (lf 499761) (lf 499761))) (node (node (lf 5570453523) (lf 62128917192777) (lf 3482023) (lf 5570453523)) (node (lf 1417385) (lf 53332555817037) (lf 1417385) (lf 1417385)) (node (lf 3288702993) (lf 13429788193594314162220) (lf 3288702993) (lf 3288702993)) (node (lf 5973286983) (lf 3490077) (lf 5973286983) (lf 5973286983))))) (node (node (node (node (lf 1204363) (lf 15638012103) (lf 3195173) (lf 1204363)) (node (lf 14161240211) (lf 132505178595533) (lf 3424633) (lf 14161240211)) (node (lf 3154436103) (lf 68725987057749) (lf 3154436103) (lf 3154436103)) (node (lf 97318524493969) (lf 139104127639725) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 13490004103) (lf 120410416439435) (lf 3326259) (lf 13490004103)) (node (lf 32437673631771) (lf 14295916691) (lf 102264245534736) (lf 32437673631771)) (node (lf 102816082665643) (lf 139103053717661) (lf 102816082665643) (lf 102816082665643)) (node (lf 1531963) (lf 132506990739664) (lf 1531963) (lf 1531963))) (node (node (lf 25840603766799) (lf 13758980237) (lf 3195211) (lf 25840603766799)) (node (lf 102815008776331) (lf 1728663) (lf 128653464518686) (lf 102815008776331)) (node (lf 11879686315) (lf 876643) (lf 11879686315) (lf 11879686315)) (node (lf 4094124061) (lf 958553) (lf 4094124061) (lf 4094124061))) (node (node (lf 113810124955783) (lf 114363102478478) (lf 3424615) (lf 113810124955783)) (node (lf 1302685) (lf 12765570287405265141786) (lf 123159127523406) (lf 1302685)) (node (lf 97318524510351) (lf 15839617194) (lf 97318524510351) (lf 97318524510351)) (node (lf 1745101) (lf 3227907) (lf 1745101) (lf 1745101)))) (node (node (node (lf 4764852231) (lf 15638143177) (lf 3162407) (lf 4764852231)) (node (lf 954862087519248530) (lf 114912858284177) (lf 3375485) (lf 954862087519248530)) (node (lf 11879653543) (lf 68725987057693) (lf 11879653543) (lf 11879653543)) (node (lf 1080961228892078224) (lf 1080994218401956012) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 2885804043) (lf 1053962173263995018) (lf 3522875) (lf 2885804043)) (node (lf 32437673615371) (lf 6241820755) (lf 1277980) (lf 32437673615371)) (node (lf 129204361715851) (lf 6510338127) (lf 129204361715851) (lf 129204361715851)) (node (lf 1414163272303001626) (lf 7852417075) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 25840603750407) (lf 1695823) (lf 3457359) (lf 25840603750407)) (node (lf 120409073868939) (lf 6510288981) (lf 1687630) (lf 120409073868939)) (node (lf 15906250925) (lf 196819158614054) (lf 15906250925) (lf 15906250925)) (node (lf 8389107757) (lf 1711436585663037532) (lf 8389107757) (lf 8389107757))) (node (node (lf 7600842263877932630150) (lf 53331750412365) (lf 3178861) (lf 7600842263877932630150)) (node (lf 15100797073) (lf 120410684874907) (lf 131956025983066) (lf 15100797073)) (node (lf 96768768688270) (lf 62129722712109) (lf 96768768688270) (lf 96768768688270)) (node (lf 5302181895) (lf 3482023) (lf 5302181895) (lf 5302181895)))) (node (node (node (lf 11208302727) (lf 58829979639883) (lf 3309867) (lf 11208302727)) (node (lf 1237139) (lf 132505178579089) (lf 3383707) (lf 1237139)) (node (lf 58827026571307) (lf 139103053766869) (lf 58827026571307) (lf 58827026571307)) (node (lf 102816485367955) (lf 62129722695729) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 10403045515) (lf 7315497035) (lf 3522881) (lf 10403045515)) (node (lf 87421711769739) (lf 16443416787) (lf 123155772080156) (lf 87421711769739)) (node (lf 1053944578930204810) (lf 6375989279) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 103916399583387) (lf 203417436438578) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 113809185431691) (lf 12322848423588720623686) (lf 3359067) (lf 113809185431691)) (node (lf 10478164998020038606860) (lf 15101272265) (lf 1966192) (lf 10478164998020038606860)) (node (lf 26941189349391) (lf 132506789159081) (lf 26941189349391) (lf 26941189349391)) (node (lf 139100906021037) (lf 139104597410012) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 3422740499) (lf 62127843434513) (lf 3285391) (lf 3422740499)) (node (lf 1843345) (lf 120410617757850) (lf 138553498501216) (lf 1843345)) (node (lf 3288719405) (lf 68727060930605) (lf 3288719405) (lf 3288719405)) (node (lf 13490512007) (lf 3211535) (lf 13490512007) (lf 13490512007)))) (node (node (node (lf 13355835527) (lf 120410416455883) (lf 3211569) (lf 13355835527)) (node (lf 10671546515) (lf 6107603027) (lf 3506559) (lf 10671546515)) (node (lf 58827831861259) (lf 139103053766813) (lf 58827831861259) (lf 58827831861259)) (node (lf 16443154611) (lf 1657386792527724592) (lf 16443154611) (lf 16443154611))) (node (node (lf 13624369291) (lf 7315628109) (lf 3260741) (lf 13624369291)) (node (lf 120407060603019) (lf 14564352199) (lf 1294366) (lf 120407060603019)) (node (lf 4094042157) (lf 1585320401457315920) (lf 4094042157) (lf 4094042157)) (node (lf 103366643761306) (lf 139104664330421) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 113811198713999) (lf 114912858300559) (lf 3375457) (lf 113811198713999)) (node (lf 1288081172555055126) (lf 1794139) (lf 123157785346106) (lf 1288081172555055126)) (node (lf 1360113478899417102) (lf 1630362445917470762) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 21475328048) (lf 3129438) (lf 21475328048) (lf 21475328048))) (node (node (lf 10403094675) (lf 53331750363153) (lf 3391859) (lf 10403094675)) (node (lf 1482921) (lf 68725987057755) (lf 1482921) (lf 1482921)) (node (lf 7583703085) (lf 139104396091627) (lf 7583703085) (lf 7583703085)) (node (lf 5973352521) (lf 3473695) (lf 5973352521) (lf 5973352521))))))
set_option maxRecDepth 65536 in
private def p2521676 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99a27ec20b03d1 0x80c13344ff84da 0x7ac1a5450184d6 0x141604081bc8a07) (w 0x10da283c28904cd 0x1224243443787e6 0x142e05984de8a13 0x118216dc2db03d1)) (q (w 0xe82230c4870912 0xd4c1e544878302 0x127e24f83de8a1b 0x38c287c40107e2) (w 0xfd424a83de8a23 0x1252289c48507eb 0x14561ef845f092e 0x125c2144517867e))) (q (q (w 0x110422e840a8853 0x11a228cc1e101f6 0x146e1a7846987de 0xbc2286c5130a19) (w 0x125c23c4513844a 0xd4c1ef83a1092a 0xa2414781e8892b 0xa3e1f984028513)) (q (w 0x1024201c48308e1 0x10f228ec0fb06f6 0xdee0f0837b0806 0x12ea201c12d02e5) (w 0xffa277c4ef0602 0x12ea1ffc41b08fa 0x2cc070451f838e 0x148e1e483a08a43)))) (q (q (q (w 0x149622f8479067e 0x10ca210c48b0841 0xdfc1d344298852 0x14a61bf83648a4f) (w 0x133a295c1d90379 0x118a296c4cb00d6 0x11f4227446388ca 0x114623284508a5f)) (q (w 0x2f605e80bf0011 0x115e22f849708ad 0x10aa216c3f10859 0x10b422d45318926) (w 0xc4c14581e8885b 0x126e24d83de8a67 0xc86191832103d1 0x14d618d821f05e9))) (q (q (w 0x106a16ac2d505b5 0xa140f442db87de 0x77c1fa84328837 0x10761f9841c8a6f) (w 0x124229cc31b03d1 0xfc4200453b8926 0x100603580e487e3 0x103221cc43903c1)) (q (w 0xcf21f6c0fb07da 0xc54179440d8a2a 0x113624b844c8a7b 0x9a222cc49308b1) (w 0x89c178449783e6 0x7240e384bc8a7f 0x150e1a384c68a83 0xd622a2c34709e5))))) (q (q (q (q (w 0x151e1d583a9041a 0x1526105820f0759 0x13b22a5c3ef08f5 0x153625b84f7060a) (w 0x153e0e6811b0361 0x9a2240c4890901 0x36c0ed455183f2 0x154e16a82ca81b7)) (q (w 0x25c17b821f04c2 0x27c00445558552 0x7040a481348aaf 0x122c1f04559837a) (w 0x156e07d8001080a 0x11fa2aec117023a 0x46c0b1447f8926 0x15861de84c88abf))) (q (q (w 0x18400480c50aa9 0x12fc26884cf00ce 0x134c196832f0662 0xf8c1f080008aab) (w 0x5c40a3813687c3 0x10a40d843e382e6 0x87c17785528853 0x31400481f904d6)) (q (w 0x155404d80e50192 0x134c19784ce8193 0x155606582f28aa7 0x1342064c0c90aa5) (w 0x32606484d3065a 0x12fa2a9c21f04d5 0x32606484d30662 0x10ba2b1c28d03d1)))) (q (q (q (w 0xef41e943f387e6 0xf401f8368885f 0x159e112826a8acb 0x15a601c803b06d1) (w 0xd9a2b5c2c705ed 0xfbc21a456d86fe 0xf7415d832a87df 0x15be096816e886b)) (q (w 0xf621f7c3ef08f5 0xdfc1eb4435886a 0xf161e283b288f7 0xbc429cc3170a71) (w 0x15ce15482f68ae3 0x25c1654575819a 0x67c1ed457785aa 0x15ee06682f28af3))) (q (q (w 0xb140f985390a7d 0x11b22bec22704d6 0x68c1eb446d88fa 0x53c0b7457f87ba) (w 0x5340b745818296 0x16041ee85838292 0x1616087816e8b03 0xf741eb81a30785)) (q (w 0x11ae249846a8b0f 0x9a22b5c56b01c9 0xe941c74589851a 0x6b61f981ac8b17) (w 0x14ca2c6c2bb07b9 0xa441a245338622 0xbda2c8c3150b1f 0xdb41cf4593844a)))))) (q (q (q (q (q (w 0x119e24484668b2b 0x7a2244c03704cd 0x7cc13145978626 0x166e12182f28b33) (w 0xd622cec101031d 0x167e1d383ab0226 0x168616982d703d1 0x106a2cbc3110b2d)) (q (w 0xa640f4428b8516 0x168e02384a48837 0xcea2cdc59b05ed 0xfc11645158a2a) (w 0xe422d2c2f305e2 0x6ac1dc45a7849a 0xdb41ae45a986c2 0xa5614a841a8b57))) (q (q (w 0x106e10b80a905c9 0xeb41d3814f0b4d 0x16be05380de8b5b 0x5ca2d8c2ff05c9) (w 0xfc24445858b0a 0x37e28780de8913 0xcfa287c2730735 0x2cc06f45b384e2)) (q (w 0x16de24c83de8b6b 0x14522dcc30f0a29 0x124c24c45bb85fe 0xf3c248c3df0922) (w 0x110e22181e08933 0xf7a2dec06101c9 0x11f623e849d893a 0xf7c0d983f30941)))) (q (q (q (w 0x99c00f82628b7f 0x124e24985b6803f 0xd122e0c2730679 0xd2a2e1c24d0496) (w 0x10f40f045c586a6 0x6c4249842a887b 0x124e19685ba8857 0xb920d9c0b30365)) (q (w 0x11040f045bb8166 0xdee0a1837a8883 0x116a230c4610795 0x11f4227445b88ca) (w 0xd94020822a889f 0x124070447d86ce 0x16c619685b08b8f 0x21f5c3eb0001))) (q (q (w 0xf9c00043e587ca 0x61f4800087cf 0x3ea1f4c40501f5 0x102407d4405880e) (w 0x3ee20580fa880f 0x782204c43b03c1 0x12841ef41e1887e 0xff623283fc87bf)) (q (w 0x104a205c48b081d 0x1234223440f8916 0xf9624683e48827 0x1022202c48d0809) (w 0x120c1f34409891a 0x101e241840687cf 0x114a21dc4830879 0x11dc000443d88ee))))) (q (q (q (q (w 0x78623b81e08003 0x11021f5c45d07d5 0x10c420c443f88ba 0x109e21884268833) (w 0xeb2218c24b0b15 0xe440a780fd06b2 0xeaa223c59f0883 0x7fc28c4453849a)) (q (w 0x98c01d822e88bb 0x53c1c8446584d2 0xe3a23bc3a7075a 0xfb2241c3db02a2) (w 0xc1420d448b839e 0x113e2278258891b 0xf6a250c49107a5 0x52c1c9458b856e))) (q (q (w 0x172e1b283690b93 0x11ca2e6c01d0011 0x5141bc8473887e 0x122400f80088b9f) (w 0x27400445d185de 0xddc1ba85188ba7 0x120e24183d686ef 0x14da2eac2250b95)) (q (w 0x68c1ee45d78392 0x176612183648347 0x176e1ae813d06f9 0xc9e193832903d1) (w 0xde22eec3ed08e9 0x80c1d3437988e2 0x8341d445df840e 0x914116420d8756)))) (q (q (q (w 0x178e13985168bc3 0xed41d9807d0545 0xe0411183648547 0xe8411f837a8447) (w 0xd721bdc3530736 0x6f211ac23f046a 0x66c0cc45e58182 0x7042f4c1bf0bcf)) (q (w 0x82c10785268bd7 0x83e16e83448417 0x161a16ec3c707a5 0xdfc23e43c78712) (w 0x9de13b84868bdb 0xc6618e831903d1 0xd941b4824d0b91 0x101c20a8122863b))) (q (q (w 0x17261c08364890f 0x13f615c824909f9 0x77a2f7c381074d 0x2140cc45f18392) (w 0x4822f9c1bb037e 0xeca2fac3e9081e 0x17ba2fbc49b0902 0xdac1ec45ef852a)) (q (w 0x17ee12481e88bf3 0x4ca2fec38b07b1 0x101420f45ff8296 0xc6417a41838306) (w 0x7a41c28586883f 0x172611085c8870b 0x144c17a80870ba1 0x10242224513844a))))))) (q (q (q (q (q (q (w 0x11160bf83ec8813 0xe9a283c2210a0d 0xa1c2b145d1848a 0x158e1468598850f) (w 0x11da220c2450881 0x11042cf45998ba2 0x174621181948883 0xd2a300c11506c1)) (q (w 0x47c1b046038402 0x1186230833e8c0b 0xe3a1e3c1e7078d 0x9142cf460783ce) (w 0x10b621681b08c13 0x12ba1c2c3210709 0xbfc18084d903b2 0x8f415885188c17))) (q (q (w 0x35606b80d50282 0x14da06bc0b50011 0x4b40e04141838e 0xac60e381de847b) (w 0x5ba306c1d109b1 0x2dc06b460f822a 0x35e09881c0816f 0xfa21f7c3ef0b29)) (q (w 0x2c41f5459582ee 0x8ec1be4611815a 0x18560bb80fa8c27 0xcfe19c80c9067d) (w 0x185e0df819b0381 0x6fa30cc2750949 0x4340b9461b825a 0x21c178461d8b0a)))) (q (q (q (w 0x1ac134461f85ea 0x188e1a084d28c43 0x9ac312c241045d 0x30c00446278c42) (w 0x9141154629818e 0x432315c36906ce 0x2140dd462d8222 0x5341d54085837e)) (q (w 0x14b402d8618829b 0xcd4070452d8996 0x14e417946198152 0x67e0cf81988c5f) (w 0x151a224c4070891 0x57a318c0fd030a 0x20c0044633883a 0xbd415a85fa8c6b))) (q (q (w 0x9a22fdc20305ee 0xdcc1e846258c4a 0x18de09d855a86e7 0x17c231cc12b0bd5) (w 0x18721f7c18107de 0xe4a2f8c2670082 0x17fc1b2463b849a 0x17ec13345ff86d2)) (q (w 0x41c2ad45fb84d6 0x18fe1a383b28c7b 0xeda0f8c40903e1 0x10740ae43b788fe) (w 0x11fe0a883928813 0x9a22c4c1f50b11 0x11de1468477040e 0x79418b858b0c5d))))) (q (q (q (q (w 0xd9c1228368862f 0x162e0e884b6848b 0x136c26080a70965 0x190e1c183668c83) (w 0x9141b3847f037d 0x6b60d683de88ff 0x48420bc3eb082d 0x5ac01b85cc8c8b)) (q (w 0x6fc04285cd82de 0xbac15a82aa8c8f 0xf6415d83c28557 0x92c1c842b587ba) (w 0x392175c3a9075a 0xbda061c0950186 0x75c2f946498112 0x16362c683c28c97))) (q (q (w 0xe1e094838706cd 0x19360938583037d 0x12f21e0c58d0781 0xeb22c6c2ff0602) (w 0xdfc1d4464f852a 0x95e10b82568ca3 0x8b2329c21704b1 0x13c22cdc2f70b36)) (q (w 0x13c62c684b5061e 0x18aa2c6c24d071d 0x4b41b4462b825a 0x13c6278854c8cab) (w 0x15361ec858d07b5 0x163600d802102e1 0x195e0c481850205 0x92419085390655)))) (q (q (q (w 0x190a195c2bb064e 0x8e422e41298252 0xf441e7839b027e 0xd4c1ce413f873a) (w 0x11ea1cec17b0473 0xf720d1c37f0346 0x113a195c3d90656 0x1452227c333042e)) (q (w 0xb3419cc3390192 0xa541a2445d85f2 0x19661bf83d88c87 0xb9232dc2170985) (w 0x46c1af465d842e 0x198617f84c28cbf 0x1272331c22504cd 0x17c228dc3470a36))) (q (q (w 0x4440b845f180c6 0x78c23b46658226 0x78c117850088ef 0x135c13984ce8a03) (w 0x19a602984ce8ccf 0x10c2335c3bf03d1 0x21c1554431829e 0xaae011810c810f)) (q (w 0x106a2ddc3350b75 0xcdc2e3441b8666 0x1236199848c8b8f 0x127a290c3350a41) (w 0xc2f843318662 0x170619785c08be3 0x189a31cc0070c71 0x52c1c7462780d6)))))) (q (q (q (q (q (w 0xf9c1fc80548cdb 0xfe61a984d687cf 0x17ea337c3470699 0x8c3164671844a) (w 0x13ac13a84ac8ce7 0x128c13a84b2895b 0xd640f1839089d7 0x19de02f82688ceb)) (q (w 0xd9c1b280410265 0x19e620881088267 0xe4e1b382450725 0x7ea33dc21706c1) (w 0xacc051467d83ca 0x342046c08d0116 0x90422042b38102 0xe2c1e085fc8cff))) (q (q (w 0x17f609683668783 0x342340c13b0be9 0xfe04281bf007e 0x192606686490379) (w 0x5ba341c12d0c8d 0x111422146858316 0xad430383c28d0f 0x53c1b343c38a9a)) (q (w 0x101433c46078726 0x19d633a82ea8cf3 0x99a344c21305ed 0x10ba345c0390082) (w 0x3342e6442f8922 0x17360ea81bc8923 0x212346c1d103bd 0x29c25a468f824e)))) (q (q (q (w 0x13b225ac0e10a42 0x1352348c4e7042e 0x5ba349c4cd0236 0x1a56001801d026e) (w 0x194e26a8653099d 0x11c0af83ff0a41 0x102620483de87ff 0x77a1ffc11b07fd)) (q (w 0x25c2e9469782f6 0x1a6e02984e68d33 0x5c2216c42d05c9 0xc1c21f469d8216) (w 0x1a860a886468d3f 0x1a8e18583070885 0x16ca352c22906d1 0xc2c34f45b385a2))) (q (q (w 0x1a9e02f86628d3f 0x187a354c46d06bd 0xb441bb461f844a 0xb7428a46ab859e) (w 0x7a16ec3f5091e 0x101c1bc401f844a 0x101e021860e86f3 0x1a1a0b6c11502d9)) (q (w 0x83429c427984f2 0x183e00e862c8a2b 0x15e2316c28b0689 0xc04206419b8336) (w 0x152412681e88af3 0x46c0d6424d8756 0x13c02583ea835b 0x1ab61bf83aa8d0f))))) (q (q (q (q (w 0xeb2126c2b90499 0xf42fd42b98522 0xdf22b4c3690ad2 0x84c13245dd8bba) (w 0x8dc23a837c8d5f 0x11d632f836107da 0xd1c2db846b06c1 0xd2c0fe83ca8cbf)) (q (w 0x1ac61ab81e883fb 0x76a359c12705d5 0x1ad60de81c10292 0x99235bc06902e1) (w 0x1a40b9426583d6 0x128617f84a08d73 0x14da334c669097d 0x5e425246bb82f6))) (q (q (w 0x178235fc1df0d7b 0x23a2f0c04106c6 0x132203fc07f057a 0xf84237408f8cc2) (w 0xc34184844288df 0x19861f88618861b 0xf3c1e9823b0b9d 0x116411982e4879f)) (q (w 0x116617e85b7081a 0x346001800501a1 0xffa2e7c0b30999 0xfec04943ff82f2) (w 0x6ce08d81b28127 0x40a1fdc3010835 0x220a3c113028e 0x8942ff42298452)))) (q (q (q (w 0x4ce1bf81328837 0x137625880a909b9 0x13aa2ffc36d0931 0x12ea360c4ad061e) (w 0x1fa361c4a30502 0xccc12b407f834a 0x1416041850484af 0xf02197c32f0b65)) (q (w 0xccc32e43c18202 0xcb619684a08667 0x19aa12cc27504b1 0x128629c83db078e) (w 0x14e627b84f1085d 0x17420a8c1510725 0x19d42a340018002 0xd3400a81f08727))) (q (q (w 0x151e1a384fa869b 0x6ba09fc377027d 0xc841ee41af814e 0x16ce2fc823886ef) (w 0x5722e8c1eb0b89 0x9b4132415d82f6 0x7cc29a81e884cb 0x197609786a48bf3)) (q (w 0xf02335c31f05e5 0x4ce099856d0292 0x119413181e30c11 0x14561ea85148293) (w 0x81610282090145 0x1302104c25f0455 0x19ea304c4c70666 0xa4c1344675868e)))))))) (q (q (q (q (q (q (q (w 0x10a621482b08d4b 0x15ea1a0c3410191 0xcdc26746c58552 0x87c2d04337897e) (w 0x98a364c0c90d8f 0xcdc36482f1057e 0x32215fc0c9068a 0x2042e946c98b42)) (q (w 0xbcc178825d0596 0xafc14286c90a7e 0xa2a040c3370192 0x32415f8081054a) (w 0xcd42684081866e 0x2060408285897e 0x168215fc2210b41 0x163c16b859f0702))) (q (q (w 0x6c2bb800885e3 0x9a417482270596 0xc440f481f304c6 0x2041a080c90626) (w 0x2040648343066e 0xfc1b44081850a 0xa161698384807f 0x20604080ed0191)) (q (w 0x166a064c2c30291 0x153c26642d38552 0x135a174c4d5095e 0x9de26784a504ee) (w 0xf8c09b80fd0555 0xc4e095861c8557 0xd9219ac06701c9 0x734216424b8496)))) (q (q (q (w 0x175a0e6c0810156 0x20416e43378102 0x926124845285bb 0xfd21a0c0810819) (w 0xdfc10643438102 0xfd616b8320870b 0x14da19dc0810675 0x20435d440d8102)) (q (w 0x14de0c4869c88a7 0x126a29fc12b0011 0x196c263449b8102 0xdfc195859e8a9f) (w 0x38e04080e28ba7 0xb92070c08101c1 0x20419e42e58102 0xb9e04082e6867b))) (q (q (w 0x96a292c0810a49 0x204288425b8102 0x16be04085ae8a23 0x16da1efc08107bd) (w 0x20424f45b78102 0x1276040849c893f 0x37a2dfc0810b7d 0x20428b40df8102)) (q (w 0x146e040851a8a2f 0x11822ebc0810bed 0x2040a044618102 0x1436040850c8283) (w 0x12622fbc0810ca5 0x20425a44998102 0x10be040842e896b 0x6b2216c0810859))))) (q (q (q (q (w 0x2042bc41ad8102 0x194e040865e8af3 0x1162204c0810811 0x20421544598102) (w 0x17fe04085fe8857 0x96229cc0810a71 0x2042dc42598102 0x178e04085e28b73)) (q (w 0x16d224ac0810929 0x198424f40818102 0x196e22d849e8b6b 0x10b20e6c3050399) (w 0x7408643058156 0x183c0b7401d82de 0x4b401f442d82d6 0x9bc17e833c807f))) (q (q (w 0x183e05380e085fb 0x1d401980110c6d 0x38c070816102be 0x532008c28f083a) (w 0x440ef414d8716 0xa3c1ef4011886e 0x35e06380d68717 0x103229dc53b0b6d)) (q (w 0x904104463782ea 0x115e22b82e48413 0x197e35c80630011 0x1872312c62504d5) (w 0xe0c23f4661825a 0xe141bb438386ce 0x624265437786fe 0xdf6237837c88ff)))) (q (q (q (w 0x5aa115c2430455 0x5cc265401d803a 0x47c08c837c82d7 0xc8e19183c686fb) (w 0xd02237c04701c1 0xdfc195469d84da 0xd94120847c8d77 0x12742a585228d93)) (q (w 0x14ee29d83d08a47 0x14c24f83f101c1 0xede1db85b68d97 0xeaa297c52f0939) (w 0x11b424e46cd8526 0x14ee1b6853a8d9f 0xcf2368c0890331 0x4b42b646d38502))) (q (q (w 0xea435082ea8dab 0x85c17343a98d66 0x1ace0e186368d43 0x156a36bc24304c5) (w 0x6c4017800b0232 0x127c1f880df01c2 0x9a208cc5b70a62 0x7cc1c2828d02ce)) (q (w 0x14c62d0858e8363 0x28404f86390011 0x1b6631484010ab7 0x34a36dc0990801) (w 0x1400180d381ce 0x1b7603584030db6 0x12bc214c1c70851 0x5d426686dd0176)))))) (q (q (q (q (q (w 0x1ae40b88403022a 0x1ae603586db014a 0x134c18084570679 0x13441368213014a) (w 0x2e4257856704d6 0x1ae401186210db6 0x160c2f9445780d6 0x115c148818f0202)) (q (w 0x42c096856f00e2 0x1ac35c80230c42 0x1ae4011856701a6 0x1ac36d80050006) (w 0x115e187834081a7 0x40c34a84310afd 0xc1f1810b0b02 0x12941f784d68217))) (q (q (w 0x115c26980ef0522 0x2ec257810b09b2 0x188431282ed04da 0x13341f1802304d6) (w 0x135403586db0006 0x7e431340bb81a6 0x1b6c06980bb0196 0x1ac30e40bb8006)) (q (w 0xf416485bc81a7 0x1b6403580d30556 0x3f4086410b8176 0x9ac020813707c6) (w 0x2ec36c806b0216 0x42e05d806b0c3a 0x1342069c0bb01a5 0x2dc25780c50af2)))) (q (q (q (w 0x42c069812f0012 0x60421440c58176 0x3bc14884a509ae 0x2dc25780c509a6) (w 0x45436c84cd014a 0x2de13680bb01a6 0x2405b80950801 0x2ec08580d3025e)) (q (w 0x13640e18434816f 0x12bc18081cd060a 0x1002062c4d309a2 0x133406280b50aae) (w 0x4bc00481150db2 0x88410986630176 0x1ac05b826706c6 0x10aa05ac10b01a6))) (q (q (w 0x3a425780ab038e 0x2dc33184d1016a 0x133408580d3022a 0x1ae03580bb0db2) (w 0xc34158817d07d9 0x3ac2528275067a 0xd0c219845f065e 0x2d632d83328157)) (q (w 0x1344315830109aa 0x134c05584cd0196 0xc03584cf01da 0x19405080e5014a) (w 0x19407384ae80cb 0x1344154855480cb 0x17da05bc2f90602 0x84c2b984d10c56))))) (q (q (q (q (w 0xcf422f844d04b2 0x14b402d84a5016e 0x156c00480e50086 0x2ac26686290c72) (w 0x54c03280e7095e 0x3b4269806b099e 0x1961de849880b7 0xd82035c2d70509)) (q (w 0x8fc1bc40ab8d9e 0x35c09885e8816f 0x3161c585208177 0x15a205bc143016d) (w 0x9c05140d3844a 0x1ab40898526804f 0x5bc087840281af 0xec10440e9825a))) (q (q (w 0x3be029825a8077 0x1ab414b86cd08f9 0x13f4126410b86fe 0x43e31983de821b) (w 0x139425e860f0991 0x4de01186248227 0x5be135824104d1 0x192a0e6c1b70921)) (q (w 0x1ac432742098202 0x90618d83c68443 0xc54126c5a10c85 0x19b4104838e84b7) (w 0x1a40fc8552850b 0x794152862e852f 0x27604e80268557 0x1792158c50501c9)))) (q (q (q (w 0x79c2f742d783b2 0xbc614882f08717 0x2ea142c2850719 0x4b41c140bb800e) (w 0x72e0e583728707 0xce212dc2a504b5 0x40a1b9c5170d82 0x51c1d3438d8336)) (q (w 0x9141c086c90756 0x2ce05986a0828f 0xe0625a84dd01c1 0x17b213ac2750681) (w 0x1a6c2624147828e 0x25e04b808a871f 0x150425881d109c9 0xfbe32f8172874f))) (q (q (w 0x167a200c1f90c49 0x9c4351420f841e 0x121a138c33b067e 0x7fc06a433b8272) (w 0xcfe0e384b281ab 0x1342214c11b0855 0x1a5c26b44318b9e 0x11360bd839e886b)) (q (w 0xd2a1c5c38b0b41 0x8ec1ae434d869a 0xd1c27042338466 0x121e1a384d488fb) (w 0x35e35680d70319 0x6361bf85d90bd9 0x86a1a8c3510a05 0x86e11b81450892))))))) (q (q (q (q (q (q (w 0x11e0bc80470021 0xa1c0a4417987be 0xc03183128893 0x12c607f859c8627) (w 0x12d60bd85230a2d 0x4fa26ec0f70945 0xd9a09fc2d10792 0x2d4273415182a2)) (q (w 0x1aac23040b589e6 0x1a0a1b3c3970732 0x54609681510c0e 0xb9a1ccc0d30835) (w 0x116c05680df00f2 0x5341e040ad893e 0x84c2d840d781ae 0x3561fe80d4829b))) (q (q (w 0xc3c24f85b908ae 0x8ee11d851c861f 0x86010801b0805 0x1aea1e0c51508f5) (w 0x49c10443fd870a 0x9ac02086248807 0x10fc16783388837 0x9fc13d80fb0d3e)) (q (w 0x19cc134427f82fa 0xff4356443f82e2 0x10fe21f83ac87fb 0x167a1d1c3a30859) (w 0x16a20f1c1e30712 0xc7c14e82f50426 0xe5c2ee43898cd6 0x11a433784090286)))) (q (q (q (w 0xd1c0558237093a 0x10261de853a872f 0x95a22bc2910d91 0x7742d942578a5e) (w 0x12426744618386 0x6401544fd894a 0x6616580a3040a 0x1122015c29104cd)) (q (w 0x8161ac81e5040e 0x95a103c0c90b85 0x10540f7843b0c06 0x85c05581210c8a) (w 0xde212bc49b08ce 0xdd424c43598286 0x171427143038606 0xde628f84e286eb))) (q (q (w 0x105624e83470d51 0x9e2224c3530cdd 0x21c165427984fa 0xfd422e84d28933) (w 0x13642dc862287eb 0xfd625782cd07ea 0x16e422ec2d909a5 0x22281c4af059a)) (q (w 0x13442f882970d8a 0x145c18084cf04da 0x135c16683390bc6 0xb5416c83c709a6) (w 0x12bc28184d907ea 0x11e41dd846085b3 0x135c1a1850d08a6 0x140c26c82d5078e))))) (q (q (q (q (w 0xb341fa82d90996 0x9e412084d685b3 0x145c180830909a2 0x133416681410672) (w 0x136422e82d9095e 0x135a13cc2d50a06 0x3cc13c42d98bc6 0x132c02d84be8613)) (q (w 0x117617f834087eb 0x7607e81270039 0x133426880c5097d 0x3c6078827881fb) (w 0x129414083c709ad 0x134c166851701e2 0xb5413c83290612 0xd1c15140f189b2))) (q (q (w 0xf2c10081e108aa 0x120411885170a12 0xef419c83070936 0xb5416684d30926) (w 0x88c1fc41e18612 0x14241e581e109aa 0xef4249849b09a2 0xb5418484d3059a)) (q (w 0x199408140f181e2 0x133c16c84d283c3 0x16e02d84ca8403 0x1322111c36d0829) (w 0x5ca047c08f0bfe 0xa2c13441738836 0x82c3214231854a 0x6ba105c1e5062a)))) (q (q (q (w 0x2c407041af838e 0x92c00f404d809a 0x39200fc5d5044a 0x15c202cc0a100b2) (w 0x662058c1e9054a 0x185c081424b8336 0x9e609680e90c9a 0xa2e0a1817b0bb9)) (q (w 0xa8e1a184330869 0xb661ef80530021 0x9cc13b80f709a5 0x12742a5849506a6) (w 0x9de26b84cf02f6 0x68a0fec35503f9 0x4c42b6418d831a 0xc262f085868263))) (q (q (w 0x114413a82e304b1 0x6340a34259893e 0x6360c483ac828f 0x132a13ac1570c1d) (w 0x176c33d42e382f2 0xe1c1c14329842e 0x77c0d4815e8707 0xfc421b841d01c2)) (q (w 0x10aa0d4c49f07be 0x89c2fd41df814e 0xc01e861c870f 0x604252403d80c6) (w 0xf42fd43ad881a 0x129201ec063044e 0x15c01e84bf05c6 0x136202bc38700c2)))))) (q (q (q (q (q (w 0x2fc05282e90afa 0x33c1ef83f3006e 0xf426580d300ae 0xdc30f8008806f) (w 0x15e08c84fa807b 0xf7a030c2590b8d 0x73c1f440638022 0x86430240bf881a)) (q (w 0x10a403d863c81a7 0xbe434e407b835a 0x8661cb8414835b 0x89e0e8830f0819) (w 0xce41a080d50819 0x24a054c0a90662 0xf8c265409387ca 0x966144826681ab))) (q (q (w 0x132a171c05f0995 0x5ec031418b8316 0x34007851a80c7 0xcc01a80aa801b) (w 0x49e09384ca801f 0x132a074c0e90995 0x3c070427984f2 0xc3e32a84ca85d3)) (q (w 0x72198c50b09d9 0x9f428b401d830a 0x9f605584d4830b 0x9461a0825105c9) (w 0x10e410b80ad07c1 0x127c1f8804d09aa 0xbf412882fb065e 0xfc4070805108c6)))) (q (q (q (w 0x3dc2534051893e 0xe1e36b846484a3 0x14921cbc21d0159 0xcf21e3c1810502) (w 0x18ba137c26f0616 0xe140f483c1056e 0x48a1c2c24107fa 0x10c27f4123882e)) (q (w 0xf2e1bf85868783 0xd021f1c0f70759 0x136c26f84e304e6 0xe3e1c7806287cb) (w 0xcbc22182cf04e1 0x3741c7426f84de 0xe3e20484d884e3 0x10a205ac0b509d9))) (q (q (w 0x14219fc6cb067e 0x134426984cf0862 0x1460a3849f08b6 0x10aa0a3c1c703bd) (w 0xadc0e1866b014a 0xc7c1e5847b07ba 0x4542668147095e 0x77e028837f0ada)) (q (w 0x5dc2af81dd00f5 0x29c05781a90972 0xf7c20e86cb00a6 0x13a4320833e80a7) (w 0x60a029c05301ba 0x29c0a381390b8e 0xfc425780530282 0x462029c4cf093e))))) (q (q (q (q (w 0x70c1b584150356 0x64c1dd83db07ae 0x169414e83b90766 0x13542438053063e) (w 0x77c24d8481099a 0x1461ca80510482 0x14e18081c70609 0x62401d81e10ca1)) (q (w 0x68c0f281030b3e 0x14a4094837f0796 0x1ec0d8832680f7 0x12bc29482250ada) (w 0x4cc26984d100a6 0x894109856d022a 0x14e02884cd0a52 0xdf203dc5630161))) (q (q (w 0x2c055835d015a 0x8fc057c081018a 0x10e2058c35d0b76 0xffc1aa81090816) (w 0x12a4156851b0696 0x9ac149828703d6 0x2c4109821504ce 0x10c005846708d6)) (q (w 0x20424d85b708b6 0x13b4279849f018a 0xf12058c3950a8a 0xd0428b834b05c2) (w 0x99c135826d03d6 0x120423580af0426 0x126c2db845908ce 0x135424380fd0086)))) (q (q (q (w 0x37405884d10862 0x14c0288395079a 0xa742d440af899a 0x24407884870596) (w 0x17e4134804301c6 0xfc405282ab050e 0x2c624d8481093e 0x6bc049c1930125)) (q (w 0x40c29b80bc81c7 0xc7c2c3857f0556 0x132c31880e3095e 0xd7408d811f06d6) (w 0x2c02184870156 0xfc405880df01c2 0x13541ef83f3093e 0x2c4109807a8163))) (q (q (w 0x2bc2db846b0482 0x1460288053099a 0x2940538389096d 0xb3c139837a80a7) (w 0x80426b85c1065e 0x117c02883cd099e 0x1ee269834308f2 0xec41d781fd0699)) (q (w 0x16ec17385bf05f6 0xd0c2428031005e 0x126c233849f08b6 0xfdc209821c8063) (w 0x1561f38055015a 0xa8c1ce81c50a39 0xf1c005803100aa 0xd4c062808108b2))))))))) (q (q (q (q (q (q (q (q (w 0x11e4268843109ae 0x1ec269824f0686 0x13341ad8051079a 0xb3c168837a8063) (w 0xd0c1f285e308f2 0xf3427184db04e6 0x1a9a02ac05106b6 0xf1c1cd84a704da)) (q (w 0xd941b5834308f2 0xd4c02a8399044a 0x156028803109c6 0x170419782cf06f5) (w 0x133c057c2730bc6 0x1441ad83cd09ae 0x2c61a1847908be 0x144c02f831f0d85))) (q (q (w 0xd4c1cd826d0cc6 0xdac08a814709ae 0xe64112836506d2 0x1541a184790162) (w 0xc626980510062 0x19e202ac05109ad 0xd1c0bf834b03de 0x178c224852306a6)) (q (w 0x133c03d805504e6 0x14424d846704ee 0x84c05683e680ab 0x54c312826b005a) (w 0x24a016c043049e 0xb426581b30096 0x2042e2800d03d6 0x1354268848701fa)))) (q (q (q (w 0xfcc24d846701ba 0x133426b83c707be 0x144018834300aa 0xf8414f8438801b) (w 0x2cc0f68235015a 0x139c05a869101a6 0x13cc276849f08b6 0xdbc0c9863c80f7)) (q (w 0x2061ce81b30096 0x1ec04081730995 0x7ac00a8043020a 0x13d42e280c50892) (w 0x13b419884f309be 0xd0c23c800d0a8a 0xf7c1f9849b08ce 0x14401885b708d6))) (q (q (w 0xb4411a81f0801b 0xa2428b8341055a 0x86a03dc24f04da 0xe74040c0ab0096) (w 0x132c34982a300c6 0x7ac00a807b0cee 0x129424384490b8a 0x16dc235847909aa)) (q (w 0x119c1a183c7049e 0xc402a84d70936 0x15600682df00a2 0xe841b0817502d9) (w 0x9c412982550996 0x10c1a1847909ce 0x46c040845280f7 0x3541a18479073a))))) (q (q (q (q (w 0x10c03d824f006e 0x11241a980e1020a 0x137c27a80530b8a 0xb7c02a854509e6) (w 0x119c240846b001a 0x127c24d85b707e2 0xd62006c0510062 0xf42018c3d10616)) (q (w 0x72419b83d3016e 0xde26f84f7077a 0x124c16782d1079d 0xd0c24782ff08ba) (w 0xcdc01882dc80a3 0x123c26c83bd0392 0xdc1ad84cd0686 0xd6c0068343091e))) (q (q (w 0xbc19d4037872a 0x123c167813e80a7 0xef41a1850d08f2 0x143202ac4e309ca) (w 0x123c18384d7027e 0x7241a182dd08f2 0x3402a84d9077a 0xa0a01bc4d3006e)) (q (w 0x1941a0837104fe 0x10f434f826f017e 0x108c21284270842 0x7f41da807d032a) (w 0x118c24284670902 0x175c1a1849b072a 0x11f402a83bd093e 0x136202ac4e109ca)))) (q (q (q (w 0x123c0184065801a 0x7241a1833705ba 0x121c0fe85188063 0x119c18583070396) (w 0xb740188485091e 0xef40e483430936 0xdc02a839500ca 0xd9c27c4031801a)) (q (w 0x14641a381fc80cb 0xc2c183814300ca 0xcdc1de82dd07a2 0x123c23384d90392) (w 0xc41a1849b090a 0xc601b800d00aa 0x8d402ac2af0a31 0x11ac21781fd0396))) (q (q (w 0x175c242848f08ce 0xd0c24d85b70392 0x13cc26f84f7077a 0x3401b80310a8a) (w 0x177c134822a801b 0xf740b3820b0532 0x4bc1bf83770ba6 0x1ab41c284568063)) (q (w 0x10342158175014a 0x70c2b6811506fe 0x15b429484cd0062 0xe9a018c00d0266) (w 0x55c029403781e6 0x3cc25e8113028e 0x127c1f88037081a 0xd6c01884e501ba)))))) (q (q (q (q (q (w 0xc5c1264031801a 0xe040528241062a 0x14e07980490b8e 0x164419081f3070d) (w 0xa440f185a10b1e 0x1ee12d85a480cb 0x12ca040c241062a 0x3dc251805300ca)) (q (w 0x3424f83f101e6 0x11d2029c1c70386 0x19625c83470236 0x14e266803100a5) (w 0x12bc0a384070c1d 0x24e0ba849f07e2 0x5dc0328275028d 0xfc41ca80930996))) (q (q (w 0x14c079840d093e 0x342db846b099a 0x64c02b40538062 0x3cc25e80a7035e) (w 0x13941ef83f3006e 0xc6006803100a6 0x8e41d081450475 0x11e401bc35303ba)) (q (w 0xc427180538686 0x604128405786b6 0x5e433c4065881a 0x3dc11c84a706de) (w 0x1941a1847903ba 0x11f42248375002a 0x138c032805709c2 0x126c2338031001a)))) (q (q (q (w 0x3cc01b837880af 0x1961a1847906b6 0x24e25d818109b9 0xbc00581930245) (w 0x183c0d781570272 0x127c1f881470b5e 0x24a058c3df07e6 0x19420680b101e6)) (q (w 0x15c006803106b6 0x10440bc810880cb 0x10142e280150946 0x12e41a3844901ee) (w 0x3cc24d846706f2 0x462059c1c5038e 0x29c0d780b10326 0x10341ef83f30126))) (q (q (w 0x15c03280b301e6 0x12ba018c031001a 0x15e19b80b101e6 0xd1c2eb81fd00a9) (w 0xf4411f814300ae 0x10bc242848f08ce 0xef41a1849b066e 0xc400684cd0392)) (q (w 0x184c1678472801b 0xd0419c823303fe 0x15617d843a8063 0x9a202bc1710995) (w 0x125c0f44065850e 0xc8431640938512 0x11dc220802a814f 0x185405f402b8522))))) (q (q (q (q (w 0x2c6025868707c2 0x612059c5c70951 0x17c21f40b585a2 0xef4028405f8526) (w 0xa7434480aa80a3 0x2de24d84810772 0x132a05ec12d0995 0x54c037406980d2)) (q (w 0x2fe0a9813480df 0x132a062c12b0995 0x59c26540d382d2 0x3760c384ca81ab) (w 0x132a071c1650995 0x187426540f78b0a 0x42631c84ca81fb 0x132a089c6470995))) (q (q (w 0x18ac26541198cae 0x47e34284ca8237 0x132a091c58d0995 0x124426541298d1e) (w 0x4b632e84ca8257 0x132a097c1530ab1 0xfc2654133885a 0x4d630d84ca807f)) (q (w 0x132a09cc23d0995 0x17f4265413f8706 0x50e36a84ca8283 0x132a0a2c6830995) (w 0x14dc26541478752 0x59e0e684ca82cb 0x132a0b4c56f0995 0xfbc265416d852e)))) (q (q (q (w 0x35e0a980d682e3 0x132a0a9c3130995 0x1adc265415182a2 0x8601084ca82e7) (w 0x132a0bfc4030995 0x10fc26541818746 0x61629f84ca8307 0x132a00ec01d0995)) (q (w 0x63426541878cc2 0x17e02f84ca8313 0x132a016c02d0995 0x4140b5418d8cee) (w 0x7c18e803c820b 0x62c02f401f844a 0x13e405784e8807b 0xd0c23c845f09e6))) (q (q (w 0xa3c02282e880bf 0x341fa404587be 0x5ae02982a2815f 0x12fa029c05308a5) (w 0x3ac35f400d801a 0x133407384af038e 0x3405783430866 0x2be2cc8266801b)) (q (w 0x39e26c845d09a1 0x320c9c2730969 0xf242f141a3834e 0x135c26784d30a1e) (w 0xdac112834308f2 0x3405e814106d2 0x34112830e834f 0x6ae0cf854c8353))))))) (q (q (q (q (q (q (w 0xb5c18f819b0785 0x12aa0cdc00d03b2 0x98c0c682130ca6 0xbe41a086d304da) (w 0xaac14285f90b0e 0x341a1845f0a6a 0xa141768586835f 0x7e4034816d04d6)) (q (w 0x15341e18009077e 0x31409381b7019a 0x6bc269416d801a 0x69c08a816d09ae) (w 0xbe42e084ce835f 0x117c20a836b0b0e 0x9a0d8c2ab0686 0x15c418d869905aa))) (q (q (w 0xdac109829d0b0e 0xd1c20a80ab0766 0x1fc08a849b0902 0xf0c00483bb077e) (w 0x6c40db80cd0a9a 0x3408a819b09ae 0x6bc1e6805f09a6 0x340628127034e)) (q (w 0x1124171810480ff 0x135c1e384d5094a 0x1274234834309a6 0x66e1b78678820b) (w 0x540cd850f099d 0x11e41a984490b8a 0xd1c24e84690686 0xf3402f84d309ae)))) (q (q (q (w 0x1494222830c802b 0x5205ac343016a 0x560d3807f020a 0x135426b822309b1) (w 0x12ba0cdc11500ff 0x70c0df80c10c1a 0x3426a819b071e 0x560d3801509ae)) (q (w 0x70408486d10b35 0x320d3c00d0c2e 0x7540064197832e 0x6c60e9800c835f) (w 0x3205ec0bd0019 0x33400640cf819e 0x306060800c819b 0x32065c0cb0019))) (q (q (w 0x6e400640c7818e 0x2e605c800c8367 0x320dcc1bb0019 0x6f400641bb837e) (w 0x6fe0ec800c837b 0x4920e0c1c10019 0x68c0ca41258346 0x4860d18120832b)) (q (w 0x32093c1270019 0x6d400640c5818a 0x7160eb800c836b 0x320dbc1b70019) (w 0x182c00641c78c52 0x72e2bd800c8393 0x32042c0850019 0x68c32241098212))))) (q (q (q (q (w 0x44e089800c839b 0x32061c0c30019 0x1414006411b8236 0x7560d185f483a7) (w 0x320ebc1a30d01 0x173400641d98c92 0x4a6094800c83bf 0x32095c12b0019)) (q (w 0x4bc00641e18d6a 0x7b62f9800c825f 0x3201fc03f0019 0x4e40064135826a) (w 0x4fe09f800c8273 0x320a0c1410019 0x51400641438286 0x51e0a3800c828b))) (q (q (w 0x32074c0e90019 0xa1400640bb8176 0x7c6362800c83df 0x320b3c1670019) (w 0xac4006416982d2 0x7fe2f5800c83fb 0x32100c2090019 0x68c000415382a6)) (q (w 0x5460a8800c8003 0x32010c0210019 0x185c006417f82fe 0x68e0d182568413) (w 0x320c2c1850019 0x15d4006401d803a 0x61e0c3800c8417 0x3210ac2790019)))) (q (q (q (w 0x14ac00641318262 0x86e07b8102801b 0x1dc03c84870771 0x136411384ae80ef) (w 0x7c423f851480f3 0x87600e81af0206 0xc6414683570311 0x740d8810303e2)) (q (w 0xaa404b4223830a 0x87411181e10342 0x25e00a81bd030a 0xa9413481ad05e5) (w 0x17ec10f81e903f2 0x5404b80690b12 0x11fc28a82f4812f 0x6bc1208103045a))) (q (q (w 0x7a20d0c0c5017a 0x51c1ab841f0cfe 0xa940d8810308fe 0x68406280bd0b36) (w 0xeca0a3c01d037a 0x6b624384d9077a 0x2f40e186370725 0x6c407f81da8363)) (q (w 0x134c04b81a1028e 0x25e00a801d037a 0x5c1ed81a50145 0x48c2a480570932) (w 0x240db84a103ee 0x5e00a80c5019a 0x131a051c18b01f1 0xa7407083bb0c7e)))))) (q (q (q (q (q (w 0x1264165804307b6 0x28c0918549002e 0xf7c14784a103ee 0x334004849b0902) (w 0x2940db80c1018a 0x131a00bc015017a 0xdac02180e1082a 0x5c08182b502ca)) (q (w 0xa3c08a8015003a 0x314066800907be 0x1e405e80a5036e 0x25c26980a50182) (w 0x98412e8182802f 0x166c08c810d0596 0x2240cb81d90396 0x31400a81850c6a))) (q (q (w 0x2f400b81b50366 0x454243827c812f 0x1a42fd8213017a 0x28e00b81b3012e) (w 0x128416082c7004d 0x166c0cc819d036a 0x2f40d980c5000a 0x9c1de8546804f)) (q (w 0x126c1db84810772 0x25c051859b053a 0x64406280bd002a 0x59a00bc0170366) (w 0x6e40e081c30c6e 0x22406d81ca804f 0x25e09a81ff0412 0x661b982cd0031)))) (q (q (q (w 0xa3c26280b309cd 0x840ce83df0032 0x240cc818b08fe 0x304066812b05de) (w 0xda40138097014a 0x5400e8143025a 0x62200cc1a9002e 0x86c17b813304be)) (q (w 0x70404481190206 0x740ff81a70412 0x84359812a8043 0x9e00a80170032) (w 0xbe419c82cd0139 0x67400e838d0942 0x7b400484d300f2 0x4ac23f80270372))) (q (q (w 0x29406080cf019a 0x6400b80150042 0x20c07882ca802b 0x8240ff82610da2) (w 0x2f410a813906d2 0xa241238072802f 0xa404682590126 0x40c1d682e30d32)) (q (w 0x6f40ef81c309ae 0xf0a00cc1270212 0xa60da8027832e 0x61400b81270032) (w 0x1a409b817280e7 0x5400b810900e6 0x49c013818480e7 0x70c0de81f9004f))))) (q (q (q (q (w 0x3543128175081a 0x42400a801700e6 0x170200bc017020a 0x12bc2678273016a) (w 0x117c0df84d309ae 0x9c0de40738686 0x5c084811b00e6 0x140d54027802a)) (q (w 0x1cc0de8127004e 0x5400b81090236 0x9c03981ba804f 0xe3c26b4017802e) (w 0x1ce0a8819a804f 0x70c0dd4079802e 0x54426a8027011b 0x2a200bc01700f2))) (q (q (w 0x12fc26884af0392 0x39a03cc1c3037e 0x7ac01640938cce 0x38406f85c50016) (w 0xa3c25f84d1090e 0xf1c24e846907be 0x135c05e8343014a 0x1892016c017002a)) (q (w 0x38402183470ba2 0x127423483df051e 0x23e2b0808e812f 0x135c0478153012d) (w 0x1c40c6408f89aa 0x5c400484b10046 0x1e40a2808503da 0x4da011c15102a6)))) (q (q (q (w 0x44c0b8800901a6 0x23c0a98079010a 0x5c05280150046 0x19d42674023805a) (w 0xf3402f802d89a2 0x11b408a80bd00fe 0x17e0118015093a 0x6e2047c5650235)) (q (w 0x1e4042c0850356 0x8c047805f0402 0x540498015002e 0x46a00bc4d30046) (w 0x1342011c08f0212 0xe54028c4d900a2 0x5400b814306b6 0x7241a0405f89a6))) (q (q (w 0x158c2cf826d0656 0xd7c1b0836b0426 0x103203cc49d08da 0x1e40ea81d702fa) (w 0x134424384a5008a 0x5425f803d09aa 0x116269801700be 0x1e600e813305d5)) (q (w 0xb3c16e848b0885 0xbfc22e827b05a2 0x134426c84a50926 0x540228017007a) (w 0x6fc089403d89a6 0xb41fd8115095e 0x116c26884d5099e 0x5424e846d093e)))))))) (q (q (q (q (q (q (q (w 0x182022c05f007a 0x134426784a50092 0xa3c00b80450316 0x11601e801507be) (w 0x4f423880550061 0x85c17e835d0652 0x13042a18675065e 0x11b402284c70986)) (q (w 0x541a1849d08be 0x17c01e8017072a 0x10640904017879a 0x134137832d0276) (w 0x133c26c83bd005a 0xf7c14784d109aa 0x1274236834308be 0xf400a8017097e))) (q (q (w 0x9a200ac4d300be 0x4a200bc0af06a2 0x52018c103038a 0xc04199401580b6) (w 0x10bc28884c8807b 0x10c04881d30386 0x165c0f982690596 0x14f436382f90a66)) (q (w 0x54154820b03e2 0xb8c1d64045830a 0x7b407e84d70386 0x6a402280210412) (w 0x8c429982f28043 0x8403481f904d2 0xb4c0c24021802a 0x3741104045817a)))) (q (q (q (w 0x1b429e83110c76 0x4fc15481f10206 0x82410a82450282 0x42402281a703fe) (w 0xbd2022c021002a 0x2da024c3150612 0x70c0de8191068e 0x12408a84d5004e)) (q (w 0x2f42cd8015054a 0x14010810903fe 0x38c012404d808a 0x16b4106821101aa) (w 0xa5432185970b4e 0xb1c16082c5009a 0x166c1528049024e 0x140ff8109017a))) (q (q (w 0x8600a8021008a 0x961ea82bf0689 0x54408c81330571 0x504104803b004a) (w 0x8c10a813506d2 0x6d40454045817a 0x7bc24183dd057a 0xb24161862d03ce)) (q (w 0x140420d8321058a 0x35400c4049818a 0x8400a80450092 0x49c01080450052) (w 0x7cc1904019802a 0xa44191853108ca 0x1a40fc841a8093 0x1140248019030a))))) (q (q (q (q (w 0xf8a00cc0150042 0x1560de804d8386 0x15da014c4d70052 0x8840f282a703f6) (w 0xc8c0ef810308fe 0x11409381850052 0x19f4110405f802a 0x40c08c80618596)) (q (w 0x17c0cb80890c6a 0x61401483230b42 0x3140938015008a 0x15602a84d68053) (w 0x15602a85e70355 0x10c257861909a1 0x340818165097e 0x127c1f8812703be))) (q (q (w 0xdac20a84d4801b 0x342f3819f07b2 0x64014800500aa 0x45400a8021008a) (w 0x9c26a400d824e 0x66a013c1c30033 0x8400a8045001a 0xeac10383908053)) (q (w 0xa4148802b01aa 0x49c00a8021008a 0x44402b400d801a 0x1352014c2eb0726) (w 0x11b408a802d805a 0x1140068055893a 0x130a006c021002a 0x15e26384c10cea)))) (q (q (q (w 0x6ec026c04d09ad 0x18202fc015001a 0x20c01881190092 0x7042d080050112) (w 0x11419181ff0412 0x3c42c74031802a 0x18614882050b5a 0x3cc25784fd0b69)) (q (w 0x11fc03084bf09a2 0x17c01880790316 0x8400a8045001a 0x12bc34684d8801b) (w 0xc60ba802181e6 0x133a022c3e309ad 0x135425784d9091a 0x17e00a84d101e6))) (q (q (w 0x5b2026c04d0029 0x454006807f017a 0xb0c0534061817a 0x31405e86250a02) (w 0x10c07084be80db 0xf0c1df806d00f3 0x49c05280150a9a 0x127c1f8800d036e)) (q (w 0x1860398061017a 0x111a034c0690aa1 0x7cc2c780d50492 0x1240a480c90056) (w 0xa440348185019a 0x3405e801500c2 0x7bc07885c28057 0x12603f831507ba)))))) (q (q (q (q (q (w 0x38402180310051 0x127c1f883430866 0x1240408029897e 0x49c08a80a5002a) (w 0x2f4015800d036e 0xac24e846d005a 0xb2a015c115017a 0x80c07482290036)) (q (w 0xd14038829b031e 0x6a400a814300d6 0x5040a7824506d2 0xe941c583448037) (w 0xbbc00d81510302 0xda40a0812b05da 0x5200dc0cd002a 0x14c403d402d808a))) (q (q (w 0x6e40e1802d0646 0x33400a83150496 0xb6006802b0036 0xbc0e6813b0031) (w 0x1dc00580270092 0x29400a80e101be 0x126c240849f07e2 0x34016802b0036)) (q (w 0x74014400b897e 0x5400d802d0016 0x2e015800d014a 0x5a406880f5031d) (w 0xfa00cc18701ee 0xec0128345064a 0x5440bf82bf0032 0xb2a00cc14106d2)))) (q (q (q (w 0x21c06c82610566 0x1a41c582f101fa 0x50400c82910302 0x660a9801506d2) (w 0x1e40a9840101f9 0x29400c849f07e2 0x66005802b001a 0xac0bf804d0109)) (q (w 0x6e00580190046 0x8c24f845b00bd 0x12fc00d800b0032 0x10c08f84fc8037) (w 0x127c1f880a501c2 0x83c136844e803b 0xdac09e81a3005e 0xbe411f829f0542))) (q (q (w 0x18242a182e706ba 0x1304261854f00ae 0x11b400d801d098e 0x8c24f849d08b6) (w 0x54015800b0032 0x2e02d800d014a 0x3606680cf0011 0x5627b858b0a71)) (q (w 0x660e182a30015 0x4200dc2770015 0x5ec13b844d0782 0xf7c15a836b06c6) (w 0x2c25f834308f2 0xf0a00ec4d70032 0x7400c82b50296 0x6e00f801a8033))))) (q (q (q (q (w 0x112c3438303072d 0xfb407d804b077a 0x5ec0e7815f09a2 0x127416d82a302d6) (w 0x12fc13b824f09ae 0x454005835b0036 0x6600c811500fe 0x64005808d0545)) (q (w 0x1afc1c2810a8033 0xd0c206843302ea 0xdfc15a81c30016 0xa2c206401b8032) (w 0xdac11b82b50386 0x761e684150156 0x8e0ad81550021 0x144403b80130ab9))) (q (q (w 0x135424d848102ae 0x121c1ef8023069e 0x1a92012c49d08d2 0xb6400884cf0086) (w 0x8c1a781eb004a 0x135402384a5003a 0x127423483df090e 0x6c25f801d8016)) (q (w 0x164c267401b8032 0x184401a84d101de 0x96083863d0692 0x940b180330249) (w 0x6541db83b5053a 0x18542ca840f0842 0x384008807502ee 0xfc41ef835b0a22)))) (q (q (q (w 0x127416d849f08a2 0x2b2008c49b0902 0xa4c26882670426 0x13c33480b10ce2) (w 0x5e425280110086 0x12fc008c4d9077a 0x6600d80190016 0x146a012c07d0001)) (q (w 0x3c01281070026 0x127c1f8851101c2 0x9624d8481076a 0x94027804b0001) (w 0xef426a83b500fa 0x12fc0d684d9090e 0x2c00c849b0902 0xf3401b40018036))) (q (q (w 0x574056863c8033 0x172c0e781150426 0x134400c84d90412 0x19a42d186710a0e) (w 0x114c03180430096 0x41ad84bf09ae 0x127416d834308f2 0x1abc05540198016)) (q (w 0x12540ad81eb04da 0x127423484490b8a 0x5ec334801b8086 0x135c24384d500c6) (w 0x660058019097e 0x4600584bf0022 0x10c33485df00c9 0x5d41df815f0ba6))))))) (q (q (q (q (q (w 0xdfc1fe8659022a 0xb6c00881af0ada 0x64000800b093a 0x45c03b863c8023) (w 0x43c0b08511023a 0x126c240849d05b6 0x84c3008208804f 0x19a42d1829304ce)) (q (w 0x12fc24e846d0086 0xef4012402989aa 0x120426c8029035a 0x135424384bf0936) (w 0xd84011851a804b 0x99c134821303d6 0x10c33485a30526 0x127423683df004e))) (q (q (w 0x8e26a8487097e 0xfac31e8013069d 0x14440708077001e 0x1274234849f07e2) (w 0x862007c49b0902 0x1854007815902ae 0x941e6802302ee 0x4425f848709aa)) (q (w 0x6000800b0032 0x16c417c853109a5 0x99c268821305ca 0xa4c07080430cc6) (w 0x12941f8845b0b92 0x1b2c0bc849f099e 0x29400584bf09b2 0x5342e5400f8002)))) (q (q (q (w 0x7c28384d309a2 0x10c33485a30042 0x136426b806302f6 0xd0c22d8433097e) (w 0x294005800f093e 0x10c087400f8002 0xa1c2ef82690023 0x8ac15d817503d2)) (q (w 0xf641fe82ed0486 0x14a408a81b707ba 0x2c2b6837f0262 0xf341ad80528027) (w 0x3c00984d70016 0x5ec00d400f8002 0x12840fa800c8033 0x9a413381af045e))) (q (q (w 0xa4c00e848903c6 0x1354243801909ae 0x1b2c267846f094a 0x405280e10086) (w 0x3c00583df051e 0x9941a7400d897e 0x56c0ab839f0426 0x135c03f836d0b56)) (q (w 0x126c233834308f2 0x135424385b708d6 0x5a00cc4d90086 0x10c00680190526) (w 0x1b2c07084a5099e 0x119c24384bf08de 0x2941ef849b051e 0x60058001001e))))) (q (q (q (q (w 0x6ec0fe81150021 0x66408080be801b 0x14007c12f03fe 0x133c0c984d28023) (w 0x30a00bc00b09ae 0x1e00380eb00de 0x3200cc09b0b79 0x6400484d702f6)) (q (w 0x400582a30386 0x26419a4019802e 0x400b80190037 0x6625a84d2802f) (w 0x6427a84ef0679 0x129200cc49f08c6 0x135c26980eb0502 0x5c06580b90032))) (q (q (w 0x15aa00bc0010016 0x7fc00480410072 0x74427540198002 0x405d8008803b) (w 0x7c02a81fe803f 0x2c00080070032 0x10c35e810e800f 0x2c050805901ca)) (q (w 0x400281ff022a 0x10bc2564005800e 0xaa42c940078682 0xa340e186ba8033) (w 0x39402e80d70d7e 0x2c1ef8437012a 0x400b8005003e 0xe5402884d28043)))) (q (q (q (w 0x1400f801906b6 0x400d8021002e 0x1a2c0ff4019800a 0xa4c072809f0012) (w 0x2004c00100ba 0x774006401b8136 0x16f400786bf0386 0xf7c21b80090036)) (q (w 0x5c00280010016 0xc00840058032 0xe0058019000a 0x3ac003801d0959) (w 0x4c2788015067a 0x32c05c849f08c6 0x1600080170006 0x12bc268803d09a9))) (q (q (w 0x127c22d84d3099e 0x1405280cb0172 0xa002c0010006 0x52003c001038e) (w 0x118c00984f1067a 0x9a424f822f04da 0x19c0fc816f04d6 0x32c05c80c7000e)) (w 0x5c00280010006 0x101da 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2521676 : (runProg 5 (evenMask 217) (s2521676,get4 s2521676 0) p2521676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h28 h31 h32 h55 h59 h60 h61 h80 h95 h96 h107 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u60 (R u32 Z3271 32) 60) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u76 := (R (R (R Z3923 u12 12) u27 27) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u51 := (R (R (R Z4044 u27 27) u91 91) u115 115)
  have u57 := (R (R (R Z4047 u27 27) u91 91) u121 121)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u34 Z1811 34),Z3465,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),Z2031,Z3837,(R u65 Z443 65)⟩,⟨(R u82 Z910 82),Z2333,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u32 Z1202 32),Z2782,(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z128 65),Z1881,Z3553,(R u65 Z128 65)⟩,⟨(R u107 Z556 107),(R u57 Z2083 57),Z3886,(R u107 Z556 107)⟩,⟨(R Z1044 u17 17),Z2367,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u82 Z1331 82),(R (R Z2884 u55 55) u64 64),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1932 98),Z3639,(R u65 Z239 65)⟩,⟨Z654,(R u123 (R u107 Z2199 107) 123),Z3969,Z654⟩,⟨(R u18 Z1088 18),(R u80 Z2474 80),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R (R Z3013 u114 114) u121 121) u124 124),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z341,Z1997,Z3760,Z341⟩,⟨(R (R Z748 u16 16) u31 31),Z2281,Z4060,(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2726 u55 55) u61 61),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3317,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1829 98),Z3491,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z452 65),Z2041,Z3861,(R u65 Z452 65)⟩,⟨(R (R (R Z938 u17 17) u20 20) u27 27),Z2342,(R (R (R Z938 u17 17) u20 20) u27 27),(R (R (R Z938 u17 17) u20 20) u27 27)⟩,⟨Z1215,Z2793,Z1215,Z1215⟩⟩,⟨⟨(R u76 Z184 76),Z1898,Z3589,(R u76 Z184 76)⟩,⟨Z622,(R u107 Z2103 107),Z3909,Z622⟩,⟨Z1053,Z2375,Z1053,Z1053⟩,⟨Z1455,(R (R Z2907 u119 119) u128 128),Z1455,Z1455⟩⟩,⟨⟨Z309,(R u98 Z1942 98),Z3665,Z309⟩,⟨Z659,(R u123 (R u107 Z2216 107) 123),Z3980,Z659⟩,⟨(R u82 Z1107 82),(R u51 Z2610 51),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 Z1504 32),(R u60 (R u28 Z3091 28) 60),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z345,(R (R Z2009 u111 111) u119 119),Z3789,Z345⟩,⟨(R u80 Z807 80),Z2307,Z4109,(R u80 Z807 80)⟩,⟨Z1161,(R (R (R Z2752 u113 113) u119 119) u125 125),Z1161,Z1161⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3323,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u98 Z1841 98),Z3500,(R u1 Z102 1)⟩,⟨Z512,Z2045,Z3874,Z512⟩,⟨(R u82 Z1000 82),Z2356,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1235,(R Z2804 u114 114),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z207 1),Z1905,Z3613,(R u1 Z207 1)⟩,⟨Z633,(R u34 Z2132 34),Z3945,Z633⟩,⟨Z1069,(R u63 Z2392 63),Z1069,Z1069⟩,⟨(R (R Z1471 u31 31) u61 61),(R u57 Z2932 57),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z318,Z1962,Z3686,Z318⟩,⟨Z666,(R u60 Z2240 60),(R (R Z4040 u27 27) u91 91),Z666⟩,⟨(R u82 Z1120 82),Z2647,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 Z1516 32),(R (R Z3199 u61 61) u64 64),(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R u80 Z399 80),Z2016,Z3813,(R u80 Z399 80)⟩,⟨(R u80 (R u76 Z814 76) 80),(R (R Z2323 u111 111) u125 125),Z4132,(R u80 (R u76 Z814 76) 80)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2761,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1768 u33 33) u43 43),Z3337,(R (R Z1768 u33 33) u43 43),(R (R Z1768 u33 33) u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1868,Z3525,(R u65 Z118 65)⟩,⟨(R u76 Z543 76),Z2054,Z3882,(R u76 Z543 76)⟩,⟨Z1032,Z2362,Z1032,Z1032⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),Z2875,(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1916 34),Z3632,(R u65 Z232 65)⟩,⟨Z647,(R u98 Z2154 98),Z3956,Z647⟩,⟨(R u18 Z1077 18),Z2435,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1490,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1490,Z1490⟩⟩,⟨⟨Z331,(R Z1982 u55 55),Z3735,Z331⟩,⟨(R u80 Z701 80),(R u107 (R u76 Z2256 76) 107),(R (R Z4049 u27 27) u91 91),(R u80 Z701 80)⟩,⟨Z1135,(R (R (R Z2697 u114 114) u115 115) u124 124),Z1135,Z1135⟩,⟨Z1536,(R (R Z3225 u125 125) u128 128),Z1536,Z1536⟩⟩,⟨⟨(R u1 Z421 1),Z2025,Z3826,(R u1 Z421 1)⟩,⟨(R (R u80 Z827 80) u96 96),Z2329,Z4158,(R (R u80 Z827 80) u96 96)⟩,⟨(R u32 Z1190 32),(R Z2776 u50 50),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u107 Z1790 107),Z3385,(R u107 Z1790 107),(R u107 Z1790 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1826 98),Z3467,(R u65 Z24 65)⟩,⟨(R u65 Z446 65),Z2034,Z3854,(R u65 Z446 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2337,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1205 u20 20),Z2783,(R Z1205 u20 20),(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),Z1886,Z3559,(R u65 Z130 65)⟩,⟨(R (R u76 Z615 76) u92 92),(R (R Z2086 u33 33) u43 43),Z3896,(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1046 u17 17),Z2369,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u82 Z1332 82),Z2898,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z300,(R u98 Z1936 98),Z3641,Z300⟩,⟨Z656,(R u123 (R u107 Z2204 107) 123),Z3971,Z656⟩,⟨(R u18 Z1089 18),(R u80 Z2476 80),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1500,(R (R (R Z3015 u114 114) u121 121) u124 124),Z1500,Z1500⟩⟩,⟨⟨Z342,(R (R Z2005 u111 111) u119 119),Z3762,Z342⟩,⟨(R (R Z749 u16 16) u31 31),Z2285,Z4061,(R (R Z749 u16 16) u31 31)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2736,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u98 Z1735 98),Z3318,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1836 98),Z3495,(R u1 Z99 1)⟩,⟨Z455,Z2042,Z3866,Z455⟩,⟨Z949,Z2343,Z949,Z949⟩,⟨Z1218,Z2794,Z1218,Z1218⟩⟩,⟨⟨(R Z190 u66 66),(R Z1900 u97 97),Z3591,(R Z190 u66 66)⟩,⟨Z628,(R (R Z2115 u97 97) u121 121),Z3913,Z628⟩,⟨Z1063,Z2377,Z1063,Z1063⟩,⟨Z1464,(R (R Z2909 u119 119) u128 128),Z1464,Z1464⟩⟩,⟨⟨Z314,(R u98 Z1943 98),Z3670,Z314⟩,⟨Z660,(R (R u107 Z2218 107) u111 111),(R (R Z4017 u27 27) u91 91),Z660⟩,⟨(R u82 Z1109 82),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1509,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z1509,Z1509⟩⟩,⟨⟨Z346,(R (R Z2010 u111 111) u119 119),Z3803,Z346⟩,⟨(R u80 (R u76 Z808 76) 80),Z2309,Z4113,(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2753,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1746,Z3325,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1852,Z3517,(R u1 Z103 1)⟩,⟨(R (R (R Z536 u12 12) u27 27) u43 43),Z2047,Z3875,(R (R (R Z536 u12 12) u27 27) u43 43)⟩,⟨(R u82 Z1009 82),Z2357,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u57 Z1254 57),(R Z2805 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1906 34),Z3614,(R u1 Z211 1)⟩,⟨Z634,(R u98 Z2145 98),Z3949,Z634⟩,⟨(R Z1070 u81 81),(R u63 Z2396 63),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z320,Z1965,Z3692,Z320⟩,⟨Z669,(R u107 Z2250 107),(R (R Z4041 u27 27) u91 91),Z669⟩,⟨Z1129,(R u60 (R u51 Z2652 51) 60),Z1129,Z1129⟩,⟨Z1532,(R (R Z3200 u61 61) u64 64),Z1532,Z1532⟩⟩,⟨⟨Z402,Z2019,Z3816,Z402⟩,⟨(R u80 (R u76 Z816 76) 80),(R (R Z2325 u111 111) u125 125),Z4136,(R u80 (R u76 Z816 76) 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2762,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u107 Z1777 107),Z3339,(R u107 Z1777 107),(R u107 Z1777 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1874 u33 33),Z3540,(R u65 Z125 65)⟩,⟨(R u107 (R u76 Z545 76) 107),Z2060,Z3883,(R u107 (R u76 Z545 76) 107)⟩,⟨Z1038,Z2363,Z1038,Z1038⟩,⟨(R u82 Z1319 82),(R (R Z2880 u55 55) u64 64),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1917 34),Z3633,(R u65 Z233 65)⟩,⟨Z648,(R u98 Z2160 98),Z3957,Z648⟩,⟨(R u18 Z1081 18),(R (R Z2458 u16 16) u64 64),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2965,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z334,(R Z1984 u55 55),Z3739,Z334⟩,⟨(R u80 Z713 80),(R u107 (R u76 Z2258 76) 107),Z4053,(R u80 Z713 80)⟩,⟨Z1141,Z2700,Z1141,Z1141⟩,⟨(R Z1552 u96 96),(R (R Z3226 u125 125) u128 128),(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u1 Z423 1),Z2026,Z3829,(R u1 Z423 1)⟩,⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50),Z2330,Z4161,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u26 26) u50 50)⟩,⟨(R u32 Z1191 32),(R Z2778 u50 50),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z1795 u97 97) u115 115),Z3424,(R (R Z1795 u97 97) u115 115),(R (R Z1795 u97 97) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1827 98),Z3488,(R u65 Z25 65)⟩,⟨(R u65 Z449 65),Z2039,Z3858,(R u65 Z449 65)⟩,⟨Z917,Z2339,Z917,Z917⟩,⟨Z1212,Z2787,Z1212,Z1212⟩⟩,⟨⟨Z139,Z1892,Z3560,Z139⟩,⟨Z618,(R u107 Z2091 107),(R (R Z3901 u27 27) u91 91),Z618⟩,⟨(R Z1048 u17 17),Z2371,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u82 Z1334 82),Z2901,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z302,(R u98 Z1937 98),Z3644,Z302⟩,⟨Z657,(R u123 (R u107 Z2210 107) 123),Z3972,Z657⟩,⟨(R u18 Z1094 18),(R (R Z2482 u111 111) u128 128),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u32 Z1502 32),(R u60 Z3085 60),(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩,⟨⟨Z343,(R Z2006 u111 111),Z3763,Z343⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2300 u61 61),Z4064,(R (R Z776 u95 95) u111 111)⟩,⟨Z1156,(R (R (R Z2747 u113 113) u119 119) u125 125),Z1156,Z1156⟩,⟨(R u98 Z1736 98),Z3319,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z1837 98),Z3496,(R u1 Z100 1)⟩,⟨(R u76 Z489 76),Z2043,Z3868,(R u76 Z489 76)⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2344,(R (R (R Z967 u81 81) u91 91) u115 115),(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨(R Z1229 u96 96),(R Z2800 u114 114),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨Z194,(R Z1901 u97 97),Z3595,Z194⟩,⟨Z631,Z2117,Z3917,Z631⟩,⟨Z1064,(R u63 Z2385 63),Z1064,Z1064⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2910 u119 119) u128 128),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z315,(R u98 Z1948 98),Z3680,Z315⟩,⟨Z663,Z2223,(R (R Z4034 u27 27) u91 91),Z663⟩,⟨(R u82 Z1113 82),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1510,Z3177,Z1510,Z1510⟩⟩,⟨⟨Z348,Z2011,Z3806,Z348⟩,⟨(R u80 (R u76 Z810 76) 80),Z2311,Z4124,(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1178 u119 119),Z2755,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u51 Z1752 51),Z3328,(R u51 Z1752 51),(R u51 Z1752 51)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1860,Z3521,(R u1 Z104 1)⟩,⟨(R u76 Z539 76),Z2051,Z3880,(R u76 Z539 76)⟩,⟨Z1023,Z2358,Z1023,Z1023⟩,⟨(R (R (R Z1256 u17 17) u26 26) u27 27),Z2859,(R (R (R Z1256 u17 17) u26 26) u27 27),(R (R (R Z1256 u17 17) u26 26) u27 27)⟩⟩,⟨⟨(R u1 Z212 1),(R u34 Z1910 34),Z3617,(R u1 Z212 1)⟩,⟨Z645,(R u98 Z2148 98),Z3951,Z645⟩,⟨(R Z1072 u81 81),(R u63 Z2398 63),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1478,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1478,Z1478⟩⟩,⟨⟨Z323,Z1971,Z3703,Z323⟩,⟨(R Z694 u16 16),(R u107 (R u76 Z2253 76) 107),(R (R Z4045 u27 27) u91 91),(R Z694 u16 16)⟩,⟨Z1130,(R u60 (R u51 Z2655 51) 60),Z1130,Z1130⟩,⟨Z1533,Z3223,Z1533,Z1533⟩⟩,⟨⟨(R u1 Z417 1),Z2020,Z3817,(R u1 Z417 1)⟩,⟨(R u80 Z818 80),(R (R Z2326 u111 111) u125 125),Z4137,(R u80 Z818 80)⟩,⟨Z1182,Z2767,Z1182,Z1182⟩,⟨Z1779,Z3341,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1875 u33 33),Z3543,(R u65 Z126 65)⟩,⟨(R u107 (R u76 Z547 76) 107),Z2064,Z3884,(R u107 (R u76 Z547 76) 107)⟩,⟨Z1039,Z2364,Z1039,Z1039⟩,⟨(R u82 Z1322 82),(R (R Z2881 u55 55) u64 64),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1918 34),Z3635,(R u65 Z237 65)⟩,⟨Z651,(R u98 Z2163 98),Z3960,Z651⟩,⟨(R u18 Z1083 18),(R (R Z2459 u16 16) u64 64),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u60 (R u57 Z2966 57) 60),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z335,Z1985,Z3756,Z335⟩,⟨Z724,(R u76 Z2267 76),Z4055,Z724⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2721 u55 55) u61 61),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z3227 u125 125) u128 128),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩⟩,⟨⟨(R u1 Z426 1),Z2028,Z3830,(R u1 Z426 1)⟩,⟨(R u82 Z906 82),Z2331,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u32 Z1196 32),(R Z2779 u50 50),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u34 Z1801 34),Z3456,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1828 98),Z3489,(R u65 Z28 65)⟩,⟨(R u65 Z450 65),Z2040,Z3860,(R u65 Z450 65)⟩,⟨(R u51 Z936 51),Z2341,(R u51 Z936 51),(R u51 Z936 51)⟩,⟨Z1214,Z2788,Z1214,Z1214⟩⟩,⟨⟨(R u76 Z176 76),Z1893,Z3561,(R u76 Z176 76)⟩,⟨Z621,(R u107 Z2094 107),Z3902,Z621⟩,⟨Z1051,Z2374,Z1051,Z1051⟩,⟨Z1447,(R (R Z2906 u119 119) u128 128),Z1447,Z1447⟩⟩,⟨⟨Z308,(R u98 Z1938 98),Z3663,Z308⟩,⟨Z658,(R u123 (R u107 Z2212 107) 123),Z3976,Z658⟩,⟨(R u82 Z1103 82),(R u57 (R u51 Z2499 51) 57),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 Z1503 32),(R u60 (R u28 Z3087 28) 60),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨Z344,(R (R Z2008 u111 111) u119 119),Z3787,Z344⟩,⟨(R u80 (R u76 Z804 76) 80),(R Z2302 u61 61),Z4105,(R u80 (R u76 Z804 76) 80)⟩,⟨Z1158,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1158,Z1158⟩,⟨(R u98 Z1739 98),Z3321,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1839 98),Z3498,(R u1 Z101 1)⟩,⟨(R Z510 u66 66),Z2044,Z3873,(R Z510 u66 66)⟩,⟨(R u82 Z997 82),Z2345,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1234 u96 96),(R Z2802 u114 114),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨(R u1 Z206 1),(R Z1903 u97 97),Z3596,(R u1 Z206 1)⟩,⟨Z632,(R u34 Z2122 34),(R (R Z3944 u27 27) u91 91),Z632⟩,⟨Z1065,(R u63 Z2390 63),Z1065,Z1065⟩,⟨(R (R Z1470 u31 31) u61 61),(R u57 Z2922 57),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z317,Z1958,Z3684,Z317⟩,⟨Z664,(R u60 Z2235 60),(R (R Z4038 u27 27) u91 91),Z664⟩,⟨(R u82 Z1115 82),(R (R (R u51 Z2620 51) u55 55) u59 59),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u32 Z1515 32),(R (R Z3198 u61 61) u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z349,Z2013,Z3810,Z349⟩,⟨(R u80 Z812 80),Z2320,Z4129,(R u80 Z812 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2757,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u51 Z1765 51),Z3335,(R u51 Z1765 51),(R u51 Z1765 51)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1866,Z3524,(R u65 Z117 65)⟩,⟨(R u107 (R u76 Z542 76) 107),Z2053,Z3881,(R u107 (R u76 Z542 76) 107)⟩,⟨Z1027,Z2361,Z1027,Z1027⟩,⟨Z1267,Z2872,Z1267,Z1267⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1911 34),Z3619,(R u65 Z231 65)⟩,⟨Z646,(R u98 Z2151 98),Z3952,Z646⟩,⟨(R Z1074 u81 81),(R u63 Z2402 63),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1481,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1481,Z1481⟩⟩,⟨⟨Z330,(R Z1979 u55 55),Z3733,Z330⟩,⟨(R Z695 u16 16),(R u107 Z2254 107),(R (R Z4046 u27 27) u91 91),(R Z695 u16 16)⟩,⟨Z1132,Z2692,Z1132,Z1132⟩,⟨Z1535,(R (R Z3224 u125 125) u128 128),Z1535,Z1535⟩⟩,⟨⟨(R u1 Z420 1),Z2021,Z3823,(R u1 Z420 1)⟩,⟨(R u80 (R u76 Z821 76) 80),(R (R Z2328 u111 111) u125 125),Z4140,(R u80 (R u76 Z821 76) 80)⟩,⟨(R u32 Z1184 32),Z2768,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u107 Z1781 107),Z3384,(R u107 Z1781 107),(R u107 Z1781 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1880,Z3546,(R u65 Z127 65)⟩,⟨(R u107 Z551 107),(R u57 Z2070 57),Z3885,(R u107 Z551 107)⟩,⟨Z1043,Z2365,Z1043,Z1043⟩,⟨(R u82 Z1323 82),(R (R Z2883 u55 55) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1922 34),Z3637,(R u65 Z238 65)⟩,⟨Z653,(R u107 Z2198 107),(R (R Z3964 u27 27) u91 91),Z653⟩,⟨(R u18 Z1087 18),(R (R Z2460 u16 16) u64 64),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3010,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z336,Z1988,Z3758,Z336⟩,⟨(R (R Z747 u16 16) u31 31),Z2276,Z4056,(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2722 u55 55) u61 61),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z2029,Z3835,(R u65 Z437 65)⟩,⟨(R u82 Z907 82),Z2332,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u32 Z1197 32),Z2781,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u34 Z1810 34),Z3464,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2521676 ok2521676)
