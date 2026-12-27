import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1639685 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133605092925651) (lf 3342709) (lf 141838208024582)) (node (lf 120409073885339) (lf 139103322218715) (lf 1572928) (lf 120409073885339)) (node (lf 1450033) (lf 16175194343) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 1024097) (lf 1679561) (lf 1679561))) (node (node (lf 11476787339) (lf 1761367) (lf 133050571571216) (lf 11476787339)) (node (lf 123708011454621) (lf 15101321435) (lf 1753174) (lf 123708011454621)) (node (lf 32439150206995) (lf 1085498367919587504) (lf 32439150206995) (lf 32439150206995)) (node (lf 4899528713) (lf 3482023) (lf 4899528713) (lf 4899528713))) (node (node (lf 10035389090457605750792) (lf 66526426882073) (lf 113260167282716) (lf 10035389090457605750792)) (node (lf 127005875314855) (lf 1013431976714698912) (lf 138553498501216) (lf 127005875314855)) (node (lf 4094107701) (lf 2007157) (lf 4094107701) (lf 4094107701)) (node (lf 14832771277) (lf 3309861) (lf 14832771277) (lf 14832771277))) (node (node (lf 118209782145159) (lf 9150562459341049888920) (lf 123157516910646) (lf 118209782145159)) (node (lf 11879686315) (lf 1071983720075411622) (lf 11879686315) (lf 11879686315)) (node (lf 94300641436780481776877608) (lf 136905641238745) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 62127843434513) (lf 3342663) (lf 62127843434513) (lf 62127843434513)))) (node (node (node (lf 9799024774) (lf 981902380739747986) (lf 83572547584016) (lf 9799024774)) (node (lf 981870491076804746) (lf 139103322218709) (lf 117661569302606) (lf 981870491076804746)) (node (lf 106114751783081) (lf 16040911023) (lf 106114751783081) (lf 106114751783081)) (node (lf 1630279) (lf 991297) (lf 1630279) (lf 1630279))) (node (node (lf 13624500363) (lf 188022327492678) (lf 100065759117336) (lf 13624500363)) (node (lf 1008894837687255184) (lf 14967038159) (lf 138552827412566) (lf 1008894837687255184)) (node (lf 133602945179827) (lf 1990771) (lf 133602945179827) (lf 133602945179827)) (node (lf 14564335817) (lf 3457297) (lf 14564335817) (lf 14564335817))) (node (node (lf 10403111059) (lf 123709622509769) (lf 126454307012636) (lf 10403111059)) (node (lf 1035923583082487942) (lf 23757373539) (lf 138553901154406) (lf 1035923583082487942)) (node (lf 170428060852274) (lf 136905641320629) (lf 170428060852274) (lf 170428060852274)) (node (lf 1695823) (lf 3424567) (lf 1695823) (lf 1695823))) (node (node (lf 1261056277933662216) (lf 1558296054712647706) (lf 136351656640566) (lf 1261056277933662216)) (node (lf 1433647) (lf 136904835915977) (lf 1433647) (lf 1433647)) (node (lf 12550815914) (lf 16712007896) (lf 12550815914) (lf 12550815914)) (node (lf 123709085573265) (lf 3424599) (lf 123709085573265) (lf 123709085573265)))) (node (node (node (lf 11208417415) (lf 5704933397) (lf 102264245534736) (lf 11208417415)) (node (lf 990879889489084556) (lf 139103322218653) (lf 1687630) (lf 990879889489084556)) (node (lf 106114751766673) (lf 7584161873) (lf 106114751766673) (lf 106114751766673)) (node (lf 12027736546106405347334) (lf 3162371) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 774704907479523466) (lf 999917878962176198) (lf 119856968712216) (lf 774704907479523466)) (node (lf 1482925) (lf 123710025179345) (lf 131956025983066) (lf 1482925)) (node (lf 133602945163411) (lf 1666395641519685682) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033081294923) (lf 3408159) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 14161240211) (lf 136904298930389) (lf 138548935098396) (lf 14161240211)) (node (lf 15637815465) (lf 1612345848116297798) (lf 2064508) (lf 15637815465)) (node (lf 12282380454) (lf 139104933028021) (lf 12282380454) (lf 12282380454)) (node (lf 8781650092566125297862) (lf 3506491) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 3959660571) (lf 999920078253867162) (lf 126456320278586) (lf 3959660571)) (node (lf 1360112928808026126) (lf 136904835670185) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 68723570860061) (lf 16980541676) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709085524113) (lf 3318163) (lf 123709085524113) (lf 123709085524113)))) (node (node (node (lf 40133852274697) (lf 14832836821) (lf 123154966773776) (lf 40133852274697)) (node (lf 2342926) (lf 8265136760400524181660) (lf 138552290541646) (lf 2342926)) (node (lf 132504104607889) (lf 132507057856689) (lf 132504104607889) (lf 132504104607889)) (node (lf 127008023109831) (lf 3293443) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 5301985295) (lf 1777753) (lf 131951596797976) (lf 5301985295)) (node (lf 30239724199943) (lf 123709890896033) (lf 1835104) (lf 30239724199943)) (node (lf 1089973376486105234) (lf 134156727894226) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 119860593516682) (lf 3522847) (lf 119860593516682) (lf 119860593516682))) (node (node (lf 10182981059645553156114) (lf 123709622395033) (lf 131953073193006) (lf 10182981059645553156114)) (node (lf 102816082665643) (lf 131407143526599) (lf 136355683172466) (lf 102816082665643)) (node (lf 31339772813337) (lf 1135041812513849524) (lf 31339772813337) (lf 31339772813337)) (node (lf 8781650092566125265038) (lf 3178821) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 3959644171) (lf 1810525) (lf 138550948364346) (lf 3959644171)) (node (lf 131403519221927) (lf 132507057627309) (lf 131403519221927) (lf 131403519221927)) (node (lf 1581216) (lf 1958111) (lf 1581216) (lf 1581216)) (node (lf 50033618231379) (lf 3424615) (lf 50033618231379) (lf 50033618231379))))) (node (node (node (node (lf 1138823) (lf 133605361361107) (lf 3449251) (lf 1138823)) (node (lf 120409073868947) (lf 139103053766869) (lf 131954281152576) (lf 120409073868947)) (node (lf 62125695688721) (lf 16175194319) (lf 62125695688721) (lf 62125695688721)) (node (lf 1745097) (lf 1024065) (lf 1745097) (lf 1745097))) (node (node (lf 13624270987) (lf 1540279456911474758) (lf 136349106503696) (lf 13624270987)) (node (lf 106113677861009) (lf 15101321431) (lf 131955757547606) (lf 106113677861009)) (node (lf 32439284424723) (lf 1085498367919390896) (lf 32439284424723) (lf 32439284424723)) (node (lf 14027399367) (lf 3514795) (lf 14027399367) (lf 14027399367))) (node (node (lf 1204243) (lf 66526963769369) (lf 117658213859356) (lf 1204243)) (node (lf 100617059360903) (lf 1013431976446263456) (lf 1884262) (lf 100617059360903)) (node (lf 12148170901) (lf 13724936103172250435636) (lf 12148170901) (lf 12148170901)) (node (lf 15906513101) (lf 3326245) (lf 15906513101) (lf 15906513101))) (node (node (lf 819738705199775878) (lf 9150593986187708924056) (lf 126456051843126) (lf 819738705199775878)) (node (lf 15906218155) (lf 1908841) (lf 15906218155) (lf 15906218155)) (node (lf 1531963) (lf 136905574121688) (lf 1531963) (lf 1531963)) (node (lf 123709085573325) (lf 3457359) (lf 123709085573325) (lf 123709085573325)))) (node (node (node (lf 4764803079) (lf 1089988771796639890) (lf 85771570872336) (lf 4764803079)) (node (lf 1286173) (lf 123709890928797) (lf 119860592590926) (lf 1286173)) (node (lf 132503030849705) (lf 16040714415) (lf 132503030849705) (lf 132503030849705)) (node (lf 47834058006599) (lf 925793) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 15944059559947) (lf 119311441748119) (lf 102264782405656) (lf 15944059559947)) (node (lf 160532187676712) (lf 123710025212121) (lf 123159932829786) (lf 160532187676712)) (node (lf 133603213615283) (lf 63228563054643) (lf 133603213615283) (lf 133603213615283)) (node (lf 15638077641) (lf 3391763) (lf 15638077641) (lf 15638077641))) (node (node (lf 12013723795) (lf 136904298930391) (lf 1277980) (lf 12013723795)) (node (lf 3825606697) (lf 1884387) (lf 1966192) (lf 3825606697)) (node (lf 170428060852262) (lf 139104664576213) (lf 170428060852262) (lf 170428060852262)) (node (lf 1504246261309063182) (lf 3506487) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 119307817394327) (lf 121510733439131) (lf 138550679928886) (lf 119307817394327)) (node (lf 25841409253391) (lf 136904835915945) (lf 25841409253391) (lf 25841409253391)) (node (lf 12550815898) (lf 2072701) (lf 12550815898) (lf 12550815898)) (node (lf 132506252353741) (lf 3490135) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 13355901063) (lf 14564368595) (lf 113259361976336) (lf 13355901063)) (node (lf 990878240020267148) (lf 139103053717661) (lf 131955220676686) (lf 990878240020267148)) (node (lf 132504104607917) (lf 132507192107185) (lf 132504104607917) (lf 132504104607917)) (node (lf 12027736550504451858438) (lf 3187075) (lf 12027736550504451858438) (lf 12027736550504451858438))) (node (node (lf 1171471) (lf 999917878962176150) (lf 123155503644696) (lf 1171471)) (node (lf 12081004712) (lf 123710025179297) (lf 136354072559706) (lf 12081004712)) (node (lf 133603213598867) (lf 1666395090623021106) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033081278475) (lf 3440927) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 14161436819) (lf 123709622493337) (lf 100067235512366) (lf 14161436819)) (node (lf 1400875) (lf 1612345848116297766) (lf 133057014022256) (lf 1400875)) (node (lf 12282380438) (lf 139104664330421) (lf 12282380438) (lf 12282380438)) (node (lf 8191291231262545068174) (lf 3277117) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 6107144219) (lf 999920078253801626) (lf 1523770) (lf 6107144219)) (node (lf 97318524510375) (lf 1080992019110232232) (lf 97318524510375) (lf 97318524510375)) (node (lf 95509714830349899516968988) (lf 16980541660) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 132506252353681) (lf 3514795) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 80396297311661228071944203) (lf 16443449557) (lf 126453501706256) (lf 80396297311661228071944203)) (node (lf 106113677893785) (lf 9298167940976811344028) (lf 119861129461846) (lf 106113677893785)) (node (lf 8855234388183685070992) (lf 132507057660081) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 963883583378350214) (lf 3326211) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 783705509597364358) (lf 48934106603545) (lf 136349643374616) (lf 783705509597364358)) (node (lf 56628540203047) (lf 123709622460577) (lf 131956428636256) (lf 56628540203047)) (node (lf 1482805) (lf 134156727894194) (lf 1482805) (lf 1482805)) (node (lf 14027432139) (lf 3178789) (lf 14027432139) (lf 14027432139))) (node (node (lf 954862087250813074) (lf 136904298930329) (lf 113261912113206) (lf 954862087250813074)) (node (lf 102816082649227) (lf 1071984270166999238) (lf 138554706460786) (lf 102816082649227)) (node (lf 66524816023607) (lf 1135043461982617780) (lf 66524816023607) (lf 66524816023607)) (node (lf 8781650092016033906830) (lf 3293509) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 6107389979) (lf 68725718605853) (lf 117660629778496) (lf 6107389979)) (node (lf 1071953480082866342) (lf 139104127393965) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12953452704) (lf 1949918) (lf 12953452704) (lf 12953452704)) (node (lf 63228026216531) (lf 3539303) (lf 63228026216531) (lf 63228026216531))))) (node (node (node (node (lf 1204359) (lf 133605361377491) (lf 3187075) (lf 1204359)) (node (lf 120409073868939) (lf 139103053766861) (lf 136352327729216) (lf 120409073868939)) (node (lf 106114751783085) (lf 16175194287) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745101) (lf 991345) (lf 1745101) (lf 1745101))) (node (node (lf 11476885643) (lf 188022394642514) (lf 138548129792016) (lf 11476885643)) (node (lf 123708011454617) (lf 15101321423) (lf 133055269191766) (lf 123708011454617)) (node (lf 63225878470707) (lf 1085498367650955440) (lf 63225878470707) (lf 63225878470707)) (node (lf 14564270279) (lf 3547567) (lf 14564270279) (lf 14564270279))) (node (node (lf 5570453523) (lf 123709622509781) (lf 119857237147676) (lf 5570453523)) (node (lf 127005875364007) (lf 1013430876934635680) (lf 133056342933606) (lf 127005875364007)) (node (lf 16443154611) (lf 139104933028083) (lf 16443154611) (lf 16443154611)) (node (lf 15906611405) (lf 3457327) (lf 15906611405) (lf 15906611405))) (node (node (lf 963853893275631750) (lf 1794139) (lf 1490998) (lf 963853893275631750)) (node (lf 11879686285) (lf 136905372803303) (lf 11879686285) (lf 11879686285)) (node (lf 1414163272303001626) (lf 16712106216) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 123709085573321) (lf 3490127) (lf 123709085573321) (lf 123709085573321)))) (node (node (node (lf 10134610055) (lf 1089990970819895442) (lf 95667175669776) (lf 10134610055)) (node (lf 51131384569877) (lf 139103322218701) (lf 123159127523406) (lf 51131384569877)) (node (lf 106114751783057) (lf 1080995317645164718) (lf 106114751783057) (lf 106114751783057)) (node (lf 56630687948871) (lf 925761) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 24740957921293) (lf 122610110881943) (lf 113259898847256) (lf 24740957921293)) (node (lf 1417385) (lf 123710025212113) (lf 126458467762266) (lf 1417385)) (node (lf 102816619585683) (lf 1666395641519816786) (lf 102816619585683) (lf 102816619585683)) (node (lf 15638143177) (lf 3178773) (lf 15638143177) (lf 15638143177))) (node (node (lf 14161207443) (lf 136903762043081) (lf 131951865233436) (lf 14161207443)) (node (lf 11879653543) (lf 1982691) (lf 1982578) (lf 11879653543)) (node (lf 170427993702438) (lf 139104664576181) (lf 170427993702438) (lf 170427993702438)) (node (lf 1504246261309030414) (lf 3211577) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 119307817394325) (lf 121510733373595) (lf 117660227125306) (lf 119307817394325)) (node (lf 1360113478899417102) (lf 136905372803273) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 12550750362) (lf 8389566525) (lf 12550750362) (lf 12550750362)) (node (lf 123709085556881) (lf 3391835) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 13356032135) (lf 14832804051) (lf 117657408552976) (lf 13356032135)) (node (lf 2342938) (lf 139103053652125) (lf 133054732320846) (lf 2342938)) (node (lf 106114751733905) (lf 132507192074449) (lf 106114751733905) (lf 106114751733905)) (node (lf 118211393167559) (lf 3219847) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 3154255887) (lf 999917878962077846) (lf 126454038577176) (lf 3154255887)) (node (lf 1368103) (lf 123710025113761) (lf 138553095848026) (lf 1368103)) (node (lf 837769598330101906) (lf 134706483716275) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 113263389532298) (lf 3473695) (lf 113263389532298) (lf 113263389532298))) (node (node (lf 15944596496403) (lf 136903762026649) (lf 123156980039726) (lf 15944596496403)) (node (lf 32438747504683) (lf 1612345848116068390) (lf 136355548954736) (lf 32438747504683)) (node (lf 12282282134) (lf 1135043461982863540) (lf 12282282134) (lf 12282282134)) (node (lf 8781587041621250719886) (lf 3350935) (lf 8781587041621250719886) (lf 8781587041621250719886))) (node (node (lf 50031738724379) (lf 990912328639266970) (lf 131953878499386) (lf 50031738724379)) (node (lf 97318524510351) (lf 139104396091597) (lf 97318524510351) (lf 97318524510351)) (node (lf 1581121) (lf 16980476124) (lf 1581121) (lf 1581121)) (node (lf 8855378520966094717072) (lf 3162467) (lf 8855378520966094717072) (lf 8855378520966094717072)))) (node (node (node (lf 11476770955) (lf 14564368533) (lf 1179664) (lf 11476770955)) (node (lf 123705863938201) (lf 9298167940976811278492) (lf 123159664394326) (lf 123705863938201)) (node (lf 1466419) (lf 132506789224625) (lf 1466419) (lf 1466419)) (node (lf 1035941177416278150) (lf 3350935) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 1187857) (lf 66526963769431) (lf 138548666662936) (lf 1187857)) (node (lf 100617059377319) (lf 1013431976714764496) (lf 133055940280416) (lf 100617059377319)) (node (lf 3825639475) (lf 134156727763122) (lf 3825639475) (lf 3825639475)) (node (lf 14832738507) (lf 3195173) (lf 14832738507) (lf 14832738507))) (node (node (lf 100615582834823) (lf 136903761928345) (lf 117659958689846) (lf 100615582834823)) (node (lf 95669055742090) (lf 1071984270166999206) (lf 138555109113976) (lf 95669055742090)) (node (lf 31339772715033) (lf 2039929) (lf 31339772715033) (lf 31339772715033)) (node (lf 1712209) (lf 3342661) (lf 1712209) (lf 1712209))) (node (node (lf 102814874558611) (lf 123709890978005) (lf 123158187999296) (lf 102814874558611)) (node (lf 1071953480082866318) (lf 131957301805228) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12953452704) (lf 1024121) (lf 12953452704) (lf 12953452704)) (node (lf 50033618214931) (lf 3482023) (lf 50033618214931) (lf 50033618214931))))) (node (node (node (node (lf 1204363) (lf 133605092909203) (lf 3416479) (lf 1204363)) (node (lf 837755303000948874) (lf 139103053766813) (lf 138551351017536) (lf 837755303000948874)) (node (lf 132503030849709) (lf 16040911055) (lf 132503030849709) (lf 132503030849709)) (node (lf 14228750536) (lf 991329) (lf 14228750536) (lf 14228750536))) (node (node (lf 13624369291) (lf 188022394642502) (lf 85772107743256) (lf 13624369291)) (node (lf 123708011454609) (lf 14967070927) (lf 136353804124246) (lf 123708011454609)) (node (lf 102816619602099) (lf 1085497268139327664) (lf 102816619602099) (lf 102816619602099)) (node (lf 15638012103) (lf 3457291) (lf 15638012103) (lf 15638012103))) (node (node (lf 10109185075051814354963) (lf 136903762043093) (lf 123155772080156) (lf 10109185075051814354963)) (node (lf 819750800968704134) (lf 1859683) (lf 136354877866086) (lf 819750800968704134)) (node (lf 1499191) (lf 136905641320661) (lf 1499191) (lf 1499191)) (node (lf 8707854109071898132620) (lf 3506479) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 1261056277933662228) (lf 1558296054712647754) (lf 131953610063926) (lf 1261056277933662228)) (node (lf 15906250925) (lf 132506789404873) (lf 15906250925) (lf 15906250925)) (node (lf 102816283967642) (lf 16712106200) (lf 102816283967642) (lf 102816283967642)) (node (lf 132506252353743) (lf 3539279) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 11208351879) (lf 7852433491) (lf 100065222246416) (lf 11208351879)) (node (lf 121506840682651) (lf 123709890863261) (lf 126457662455886) (lf 121506840682651)) (node (lf 132504104607919) (lf 1974385) (lf 132504104607919) (lf 132504104607919)) (node (lf 47834057990151) (lf 794689) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 42333143965709) (lf 119311441649815) (lf 117657945423896) (lf 42333143965709)) (node (lf 1482921) (lf 123710025212065) (lf 1785946) (lf 1482921)) (node (lf 133603213631667) (lf 1666395641519816754) (lf 133603213631667) (lf 133603213631667)) (node (lf 1663051) (lf 3424537) (lf 1663051) (lf 1663051))) (node (node (lf 12013756563) (lf 136903762043033) (lf 136349911810076) (lf 12013756563)) (node (lf 15637749927) (lf 1892455) (lf 2031736) (lf 15637749927)) (node (lf 100617327796375) (lf 139104933028053) (lf 100617327796375) (lf 100617327796375)) (node (lf 1504245711217672206) (lf 3391803) (lf 1504245711217672206) (lf 1504245711217672206))) (node (node (lf 1269787) (lf 999920078253867210) (lf 119859250413626) (lf 1269787)) (node (lf 1360113478899384334) (lf 136905372803241) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 33539064504349) (lf 139104597410012) (lf 33539064504349) (lf 33539064504349)) (node (lf 132506252353737) (lf 3539291) (lf 132506252353737) (lf 132506252353737)))) (node (node (node (lf 22541666230281) (lf 16443416787) (lf 119856431841296) (lf 22541666230281)) (node (lf 19193348110) (lf 9298167940976811344076) (lf 136353267253326) (lf 19193348110)) (node (lf 132504104607913) (lf 132507192074417) (lf 132504104607913) (lf 132504104607913)) (node (lf 127008023060679) (lf 3285391) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 5301739535) (lf 999917328870719638) (lf 1245208) (lf 5301739535)) (node (lf 30239724216359) (lf 123709890961569) (lf 126458870415456) (lf 30239724216359)) (node (lf 1089971177462849682) (lf 134706483585203) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 119860459298954) (lf 3490079) (lf 119860459298954) (lf 119860459298954))) (node (node (lf 29139004497941) (lf 136904298930377) (lf 1425454) (lf 29139004497941)) (node (lf 32438747488267) (lf 131407277777063) (lf 138554572243056) (lf 32438747488267)) (node (lf 100617260679318) (lf 1117027414004367540) (lf 100617260679318) (lf 100617260679318)) (node (lf 8781650092566125297806) (lf 3547567) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 3959644179) (lf 999919527894007962) (lf 136351925076026) (lf 3959644179)) (node (lf 131403519221931) (lf 139104396091565) (lf 131403519221931) (lf 131403519221931)) (node (lf 1581232) (lf 139104597410012) (lf 1581232) (lf 1581232)) (node (lf 1728595) (lf 3342691) (lf 1728595) (lf 1728595)))) (node (node (node (lf 10403045515) (lf 16443482325) (lf 131951059927056) (lf 10403045515)) (node (lf 106113677893777) (lf 9298154428528259072156) (lf 126458199326806) (lf 106113677893777)) (node (lf 32439284441139) (lf 1085498367919587536) (lf 32439284441139) (lf 32439284441139)) (node (lf 1035945575462789254) (lf 3449251) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 10035389090457605750796) (lf 53332287348761) (lf 102265050841116) (lf 10035389090457605750796)) (node (lf 100616656707719) (lf 1013431976714764448) (lf 136354475212896) (lf 100616656707719)) (node (lf 3557187605) (lf 133605831098546) (lf 3557187605) (lf 3557187605)) (node (lf 15906480331) (lf 3260709) (lf 15906480331) (lf 15906480331))) (node (node (lf 118209782145171) (lf 8265118743802991411352) (lf 119858981978166) (lf 118209782145171)) (node (lf 102266125508746) (lf 1044962122311188646) (lf 102266125508746) (lf 102266125508746)) (node (lf 66524279136281) (lf 8120901689) (lf 66524279136281) (lf 66524279136281)) (node (lf 44535523155985) (lf 3162439) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 102814874558603) (lf 123709890977997) (lf 126456722931776) (lf 102814874558603)) (node (lf 1071953480082833550) (lf 138554371571884) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 178126521466952) (lf 1024113) (lf 178126521466952) (lf 178126521466952)) (node (lf 120410953392339) (lf 3391859) (lf 120410953392339) (lf 120410953392339))))))
set_option maxRecDepth 65536 in
private def p1639685 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137e20c810308a9 0x75a270c1a9030d 0x2520d1c1db0346 0x6ec27041db80f6) (w 0xe961d283b889c7 0xed2272c12f02d1 0x25a273c3c507fa 0x139c04b44e980f6)) (q (w 0xe5c1df80aa89d7 0xb0410984e2872f 0xa841398271057e 0x138e1768362877f) (w 0xb0a1f1c3fd07c5 0xfcc1f244ed83de 0xe7e1cf83c887cb 0x13021e4c407079d))) (q (q (w 0x7940c343cf8706 0xafc161828d0512 0xa340f182c089df 0x13bc12c8253030e) (w 0xa240c344f1854a 0xe841e24289851a 0x78e0f1818689e7 0xf2a278c0a509e1)) (q (w 0xedc0a584f58746 0xfa620183e889ef 0x13ee11384f98766 0x61a27ec39f0765) (w 0xe8c1db44ff850a 0xede06780b28747 0xf0a280c1050165 0xd9a1cec0ab073a)))) (q (q (q (w 0x42428043c3868a 0x5a2281c1770a03 0xeda282c17701c2 0xede1b383690692) (w 0xe561ca83bd0155 0xef60b5802502d1 0x5da283c1bd0369 0x4b40044509821e)) (q (w 0x1436152837a8a17 0x1212287c40707d9 0xaf2288c38306fa 0xbb4144818703d6) (w 0x144e1b38369069e 0x14561c2838d0909 0x73428bc3e30769 0xe041be84be8a33))) (q (q (w 0xe141c584be8a37 0x11f41c384848a3b 0xe3c1c484be890b 0x14040bd4485890a) (w 0x148605281788a3f 0xf141d083b50131 0xf1627d80988743 0x1122291c3a101dd)) (q (w 0x1352238c47100e2 0x147628e84bb070e 0x4da292c12702d1 0x149e0b4816d009e) (w 0xbfa294c0810151 0xc8619283210386 0x9de138850704ed 0x141e22f80bb0959))))) (q (q (q (q (w 0x14ae069811d02d1 0xeec296c4050721 0xffa297c0ab0002 0xe4400043ff880e) (w 0x3840bb43918726 0x14c608b81768727 0x13fa299c34106e5 0x5141b942838506)) (q (w 0x14d60df837489ff 0x82a29bc12502c9 0xc6c17e4539842e 0x14ee10f83748637) (w 0x67229ec1e70579 0x14fe11b8233034a 0x61a1fcc40307f1 0x5411b454184fe))) (q (q (w 0x9240c345438022 0x95c0c34545848a 0x152610a81868a8f 0x78a13ec27d0a81) (w 0x79c0e841e383ca 0x14b41ec41e58606 0xb2a1ecc17f0002 0x48c297452d8612)) (q (w 0x7bc0c3411f823e 0xb0c0e082be8247 0x152e18082ca8a83 0x15361c0838f090d) (w 0xa720cdc1a50335 0xce214dc29b030a 0xa041b9429d843e 0x114c01a840e8a9f)))) (q (q (q (w 0x114e097833e881f 0xb022a8c4070761 0x6d20f6c0a703da 0x154e138826f004e) (w 0x15560a484fd0131 0x155e0a2833706ad 0x7922acc1c505fd 0x26c0bc41e5854a)) (q (w 0xfb62a883ec8137 0x7e60fe81f907b1 0x96612c8253030d 0x48a1ecc2510a8d) (w 0x39c2ac412383d6 0x5a22a3c325063e 0x1c404a4551828a 0x25411f84fa8ab3))) (q (q (w 0x13d627a83ea8ab7 0x26227ec4fd0291 0x25227cc22509f2 0x33406444fb89f6) (w 0xf761ee817e8abb 0x8ca1f5c3f307d5 0x8c21f9c2310026 0xaf22afc3f3033a)) (q (w 0x4406445618496 0xaf22b1c15102a6 0x61c2b2c1c50386 0x15a608c817c8acf) (w 0xd8a2b5c04d02a5 0x85c1b1456d85ca 0x15c61a2836e8adf 0x5fa2b9c0cf05e5)))))) (q (q (q (q (q (w 0x5141ad417f87b6 0x157a1edc339067e 0xee404c45758496 0xacc0bc43b987ae) (w 0x15de122855e87af 0x25a29ec2a50a79 0x146404b4579806e 0xa8c2b0457b806e)) (q (w 0x13be15284ee8ac3 0x21ccc3990001 0xe9c00d40018736 0x11e1d580468037) (w 0x2aa1cdc3bb0155 0x101c02340ab8782 0xe9e20183ae808f 0x6a1d4c3fd0751))) (q (q (w 0x10141fa401b87fa 0xebe20283de8757 0x5fa1ccc3f10731 0xf54000417f87e2) (w 0xeee10b85568003 0xc8a18dc1c30635 0x9406e43c1838a 0xa7610a829c87ab)) (q (w 0xf7e19d8217067d 0xdea1f8c517012d 0x8c0db43f58602 0xbfa011c1d903a2) (w 0x74618f832501ce 0x82217fc3470ad9 0x14c10443fd809a 0x7841f881ca8807)))) (q (q (q (w 0xb942a343f1806e 0x101e097816a880b 0x2522a3c25105fd 0x3c00445578746) (w 0x15fe08b80b28afb 0xcb616383410659 0x15ba2c0c24109f1 0x9a218ac553062a)) (q (w 0x15aa13dc07304f6 0xa540c3405380a6 0x13410642938526 0xce22b5c2350462) (w 0xcea1a5c34b0402 0xb9c0e8456f869a 0x6d20e8c3010302 0x4a405942e7837e))) (q (q (w 0x16160cb82308b07 0x5b22c3c02901b9 0x144105458980fe 0x48c160458b84e6) (w 0x163e105826e8b1b 0xa8c2c68245057d 0x16460da8272848b 0x154c105800700a2)) (q (w 0x165609781508b27 0xb7416d8015018d 0x10161808404818f 0x61a2cbc2ed030d) (w 0x61a123c24d048e 0xda212ac25d04aa 0x704270425d85ca 0xbb41b444e18432))))) (q (q (q (q (w 0x166e1ac83668b33 0xd922c5c58b04dd 0xd441b9459d86a2 0x16861a880b28b3f) (w 0x6ee0dd81bd0ac1 0xdc22d1c34906cd 0xbd42b845a585ee 0x100c19d4571830e)) (q (w 0x4bc2b144038672 0x16a606882f28b4f 0xd9a2d5c2cd05c1 0x6542b545ad869e) (w 0x60c14c41958306 0x16c604f81788b5f 0x15222d9c2cb0539 0xd041984549837a))) (q (q (w 0x16de17a83748b6b 0x8922dcc18505f9 0x69401145bb83f6 0x7ec27c40238302) (w 0x8e181802289f3 0xa222dec35106cd 0x16fe16182c104ae 0x15fa2e0c34d06e5)) (q (w 0xd8418f45c38226 0xdc21b7c2f506de 0x4040bb45c581ce 0x86e10d83588b8f) (w 0x1d413445c986ca 0xa3c145818680eb 0x1736040816c8b97 0x173e139805104dd)))) (q (q (q (w 0x5aa1fec21307f9 0xd2419d41338266 0x13c0b445d18256 0x1cc04b45d382da) (w 0x175e01d81d68bab 0x4d22ecc04b0011 0x4d619f8339028a 0xb822edc0c502a9)) (q (w 0x71414c41998332 0xcc22eec37306e2 0xffc19845df824a 0x178e0a283708bc3) (w 0x115a2f2c11302ed 0x39c17e45e781de 0x17ae181837a8bd3 0x67a17dc2fb06e9))) (q (q (w 0xb429745ed834a 0xbb418f452f8056 0x15ee0f0857a863f 0x17be01c80350825) (w 0x17c623a80710899 0xaf4161808f053d 0x3ec00f857c8be7 0x7e0b685d301fa)) (q (w 0xdd41b8821f06ad 0x15f618280fa81fb 0xd5a2e9c18905c1 0x55a1aac3550a76) (w 0x150414f40c38186 0x3740b3453b857e 0x150607080b282cf 0x5b22fac34506e1))))))) (q (q (q (q (q (q (w 0x6c40fc45f781c2 0x71417e41b18366 0x3fa0d9c37306e2 0x60c14f45f98a02) (w 0xa8c10445fb8302 0xfcc03145fd8542 0x4407f45ff8466 0x17641bc8601801a)) (q (w 0x2ca301c15502a2 0xa0c14c4605820e 0x87c14981c10512 0xd9c0d685728507) (w 0x3cc0a8429986ca 0x60c09181d08c0f 0xdc4141837483a3 0x182601380868507))) (q (q (w 0x15d2305c1230579 0x140ce45758546 0xdea2b5c20d0ad6 0xde40ea460d860e) (w 0xc0c19241d383a6 0x13041c384dc83ab 0xf3c23e451b8a36 0xc1c17943cf8a9a)) (q (w 0x904215447d8606 0x904214442b88ee 0x904219442988d2 0x8fc25f423d847a) (w 0x10ba11ec23d0876 0x8f4253849d0486 0x90e02f8008847b 0x10ce25c823f086d)))) (q (q (q (w 0x3ea21dc10502ed 0x12c09c40218042 0xaf225fc15502a2 0x8407f454d83ba) (w 0x60412c84ec8043 0x79c0f985ee84b3 0xc86177832083e7 0x183e11881a706d1)) (q (w 0x184611c83690479 0x5ac0b680db0bb1 0xc6e073831a8bb3 0x662115c22b07f9) (w 0x1840614199860e 0x65615481948187 0x183a011c1a90045 0x2b419042a9849a))) (q (q (w 0x65612681948643 0x6da1fec0e305f9 0xcea136c02704da 0x37a19dc3df06b6) (w 0x37e07d802101c6 0x3221adc18d05a9 0x132209cc139000a 0x552307c499031a)) (q (w 0x31414c400d801a 0xaf2309c1550533 0x60c0c2821503ea 0x10640f0848c8c2b) (w 0x12ac2dd849c891b 0x37c1914617897a 0x9ce150827281bf 0x59a03ec07d0011))))) (q (q (q (q (w 0x5aa30cc0070092 0x2c429283d587aa 0x187614083748c37 0xd5617b83550b49) (w 0x16522d2c0a702f1 0x14322d3c5a7019a 0x49c059461f8616 0x188e10b83588c43)) (q (w 0x189621081e10929 0x189e29280f302ed 0x17fa314c10902ed 0x8ec1ee462b866e) (w 0x2cc310861a87bb 0x44408a86208c5b 0x165400881528c5f 0x18840a94595825e))) (q (q (w 0x22008c011017e 0x90a05fc04b0c02 0x9ac10440c38186 0x3f42dc83568487) (w 0x3c00646018366 0x6ac0d48368801b 0x92c12d8064801f 0x4bc09383588353)) (q (w 0x180407380fc8357 0xd6600380dc81fb 0x542318c05f02a5 0x17241b44633818a) (w 0x143231ac2ef0b93 0x2ec22d450d860e 0x1c4222448f891e 0x13a604b84e90c6f)))) (q (q (q (w 0x5dc1b8831906c9 0x31e17280c68c73 0x44c29885a10c71 0xd141b245a182ee) (w 0x18de03d86368c73 0x148a31dc073087d 0x2ec263463d8176 0xc0416e463f88d2)) (q (w 0x63401c81ce85bb 0x15be095856e839f 0x9ea320c0390a45 0x7ec2ef43ed87da) (w 0x190e0c684c28bbf 0x2ec2614645839a 0x192607784650c8f 0x192e1c6838909a9))) (q (q (w 0x2cc310862702a1 0x19360bb843b0212 0x732327c04b0465 0xd404b41cd831a) (w 0xf840c9465180f6 0x1e603c83908327 0xd9a1c8c2e506c9 0x1c4221425b84b6)) (q (w 0x194e182837a87c3 0x1c40b2855707a1 0x83c1a143d182e2 0xd0e1a28372841f) (w 0xf6203bc07700f1 0x2dc08f407984fe 0x9fe06a80d70172 0xb24197820f0665)))))) (q (q (q (q (q (w 0xe6c1ce83ab0802 0xcce14482be841f 0x165a1d5c4e701d9 0xc8e191832505f2) (w 0x176c0a88021017d 0xd420a40bf818a 0x860108602864b 0xf0c31c81ad0b51)) (q (w 0xd0c0d682928803 0xd9a2abc3c30c72 0x16741a882f3035a 0x3bc05a84be8b2f) (w 0x180e01b80988b53 0x3c232ac0390131 0x34c273c09909ce 0x38e071816c8caf))) (q (q (w 0xd9a153c2a70921 0x1cc20545b58b6a 0x196e1a480b28cb3 0x13422fbc5f702ed) (w 0x197e25c865d8702 0x17540fd85e10761 0x198610f81aa8bc3 0xd9410c81ad04bd)) (q (w 0xd6409b466386ce 0xd661de8008826f 0x9d21eac3d502d1 0xdd41dd80e30b0e) (w 0xa1c040837302d6 0xa417340818b9a 0x12e41c784808053 0x9d61d285d481c7)))) (q (q (q (w 0x158a143c6510839 0x1404442e78c42 0x3442e4438f8006 0x87e10f83668b0f) (w 0x16da328c2ef06d1 0xd340594285850a 0x199e0d583668ccb 0x11221adc0bb06b5)) (q (w 0x4740a64669831a 0x2d42e9466b82d2 0x19b603880968ba7 0x133a337c27507dd) (w 0x19c626884cb0b42 0xe2c339c3870702 0x11ca33ac4b901c6 0xe43364287850e))) (q (q (w 0x19de23984910896 0x19c233cc387099d 0x40c20e467b870e 0xe0426b467d8996) (w 0x170c0bb467f8716 0x2bc058811a8d03 0x170c09383d48d07 0x104a2e1c1770226)) (q (w 0x11b2209c4930206 0xa1c25743e187c2 0x19fc25c4287874a 0x2c41a681b28cff) (w 0x5ac1de80888d0b 0x1a1e3318372877b 0x3041758639097d 0x1a2e1ae86708d13))))) (q (q (q (q (w 0x11f22b4c09f0ad1 0x11f631c83c3035a 0xf12346c5e50165 0xd427c468f831a) (w 0xd5605883548d23 0x5da347c0390d1d 0x3340bb41118222 0x1a560e082968d27)) (q (w 0xdea34bc0d102ed 0x4640bb469985ae 0xb9e2f282e68d37 0x166a30dc1270c35) (w 0x17241798183035a 0x18d22cdc563024e 0x4540bb4635815e 0x66616681988d3b))) (q (q (w 0x69416c834b04c5 0x6ca0d2c233046e 0x8ac19c42378b8a 0x158a16cc3450786) (w 0x18822e2c1510d26 0x5dc0a98155019a 0x4c117819a8d3f 0x8be073811a8337)) (q (w 0x1a8621f807308dd 0x322341c68302ed 0x4e425f4015802a 0x13ac07640c98ac6) (w 0xda4035869e81db 0x8fc251413982f2 0x6f4136423f8872 0x9b62d08354837b)))) (q (q (q (w 0x2fa025c04b0c31 0xde401040bf8612 0x18662d086348043 0x31a30ac2130c29) (w 0x2bc34440c78602 0x15fe2bf81768c6b 0x82c10a81850b21 0xc4c2f1427784ee)) (q (w 0x178e12084368b23 0x1a2621182410811 0x1752215c42b08d9 0x94c2c646a3806a) (w 0x161e057858684a7 0x16ec2c6c18d0959 0x7840e646a5844e 0x178e2f184a08d4f))) (q (q (w 0x5a2354c2810581 0x2fc22b46078c0e 0xb2c30d833a8d57 0x29c212433b825e) (w 0x5c403881648d5b 0x16162c281868d5f 0x61a358c53105cd 0x1a8c20841d183a2)) (q (w 0x5da208c46f087e 0x4b431846a3821a 0x19402485d88c63 0x2fc09385008bb3) (w 0x2205fc0c502a2 0x2f407d46318c62 0x128207dc3050216 0x14419f410b83f6)))))))) (q (q (q (q (q (q (q (w 0x8e42a6404f809e 0x3e00781f48a9b 0x154a0fac15f086d 0x752101c1850406) (w 0x2d42f341d585c6 0x6de0dd81b68bcf 0xb9416e80cd0641 0x8042ba41bb818e)) (q (w 0x52a16ec24b05fe 0xdf426b432184fe 0xdfc26a46b3870a 0xdc21246b586fa) (w 0x1ae61c184808d6f 0xfba35dc37d099d 0x7dc143c269050e 0x14ec20280a70abe))) (q (q (w 0x1ec35d82dd0246 0x115c13c85fb02c6 0x12bc15186b90ca6 0x1ae426846bd89a2) (w 0x48c16180a10d73 0x1af635e828b0546 0x1afe0c08183052d 0xf02360c3490ad9)) (q (w 0xbfc34a43c18382 0xe0425c42ff880a 0x1af626886bd0d2b 0x1b0e2e582e906d1) (w 0x1b161bf83830905 0x132c363c38b0971 0x1b2e01c84568d93 0x1af4366c37f0995)))) (q (q (q (w 0x1acc26e46bd89a2 0x1af412586ba8d67 0xb0a35ec4d10d2a 0xe2426741f183e2) (w 0x120a367c4810587 0x252241c5150c96 0x6042d7451589ee 0x1af41e186ce8b5f)) (q (w 0x19ee33d84b88c97 0xb2c1a582890bb9 0xa1a1a5c6bd07ea 0x29c257816300f6) (w 0x7dc1a585af09da 0x115c1fa82cb0672 0x58e32582790ca6 0xa1e24b83850925))) (q (q (w 0xce626783850995 0xd2e25983850961 0x19ea0b1c1630671 0x192c148836b061e) (w 0x1472249c1630d7a 0x1af424981630522 0x58c1a6868082c7 0x58e19c864b0d7a)) (q (w 0x124e26783870971 0x7c2368c113064d 0xdac33d41f1814e 0x1af4325830f0546) (w 0x58c151851d02c6 0xa220b1c6bd0786 0x58c25c82498492 0xbdc368464b8d7a))))) (q (q (q (q (w 0x192e33c864a8cf7 0x1af41a282190bb9 0xa4c0b1864b0496 0x58c325824d0d7a) (w 0x13741c4848682c7 0xfd42af424d8a22 0xe3c01286308713 0x121e09784e502d6)) (q (w 0x15da26ec2a306f5 0x11ca288c2a3042a 0x9ec225457782c6 0x113c337827a8c63) (w 0x29c26885ef06fa 0xdf431f85228c97 0x40408c85ef09a2 0xf6c0fb864b02fa))) (q (q (w 0x152c22b833b0a22 0xdec2fd865307ea 0xa6c151824d0aee 0xf6e35a86b28677) (w 0x145219dc4af0676 0xfb4208451182be 0xfb62378479087e 0x10461b482ef05cd)) (q (w 0xfba21fc27b0881 0xee626886310772 0x40419382ef0d19 0x12b422f80bb0a46) (w 0xfb42e884110772 0x194c05384570bde 0x15d416581f70d72 0xa7c29d8405038a)))) (q (q (q (w 0x17ec0b182dd0246 0xcec14d824b0546 0xa6e36284d0838b 0x71416ec6cd09a1) (w 0xa2c14781d0838b 0x864202826283a3 0x193c2ff42638d7e 0x7140e883ce8517)) (q (w 0x101c012807c8677 0x704131402589ca 0xbfc10c824f052e 0x706151865280fb) (w 0x101c099862b02d5 0x13b42f98363013a 0x92c2e5812305da 0xf3c127c2a3051e))) (q (q (w 0xa740e2824d0aee 0x5e2126c33b0596 0x93428d82638142 0x74403e428f838a) (w 0x2ec32b816c80fb 0x5e425b8461011e 0x15a422b85ef0cba 0xb2c14e8473049e)) (q (w 0xa3c0b1850900fa 0x11cc358824d038a 0x58c284828f00fa 0x1b0a03ec24d038a) (w 0x1f41ed41d18496 0x5b42fb80dc849b 0x9340e886c8849f 0xa6a0e8c07d038a)))))) (q (q (q (q (q (w 0x1404186428f80fa 0xa3c050837b02f6 0x1f423985d10546 0xb2c1268163038a) (w 0x157a03ec65f03a2 0xfd20b1c2150432 0x1cc28a417b8546 0x115c26180bb0896)) (q (w 0x19520e2c15b0382 0x12b40e8c0bb09ee 0x70422b815b038a 0x5ec2488481099e) (w 0xcfa0adc48308ca 0x56c242417b8516 0x7160e884c282b7 0x1f40ad82910909))) (q (q (w 0x36c1c7800882b7 0x81c19b816902d6 0x14b42b7850283a3 0x1f42bb815b06f6) (w 0xa3e11b8176849b 0xb2c186856f0d01 0x147214bc07d06f6 0xa24126829707ea)) (q (w 0x93603e857702b6 0x18c19b838f02d5 0x8d41038521051e 0x60c0cb83f50b0a) (w 0x1442103c1810a8a 0x116c247842d00e6 0xa5e24584970882 0x133c23281f50389)))) (q (q (q (w 0x13b422b80a5052e 0x81c0c085450382 0xa3c0e8817a8383 0x714052851e838b) (w 0xb2c2b781c1061a 0x6042d78545040e 0x56c2bb837b049a 0x150c16f41c180fa)) (q (w 0x6941458063035a 0x4cc0b58335066e 0xdec1478179011e 0x26c1fa81970522) (w 0xc4c0bb41338526 0xb2c0bd833706e2 0x19ec2bf417b86f6 0xa4c0bd84e1035a))) (q (q (w 0x15bc0bc808f02d6 0x15dc0e081330596 0x5da0bdc07d02b6 0x5b40bd830d01ee) (w 0x4cc1bd8179011e 0x15dc03e815b0382 0x26e0ad81c10136 0x3de28486850a05)) (q (w 0x26e04d82a30ce9 0x87a099c24b0785 0x4cc1a285dd0432 0x26c2ab807d0136) (w 0x121c2bb407d80fa 0x1654012409b80fa 0x9603e85770136 0x942af81630ad5))))) (q (q (q (q (w 0x26e061815680fb 0xe0426985a109b5 0xdbc1ec40c38716 0x56e1c882ca82af) (w 0x11ea0b1c3eb044d 0xdea0bdc4a90706 0x56c20181978542 0xe0c23f415b8496)) (q (w 0xc5c0bb41a58992 0x56c35c83650383 0x115a0adc2570ae2 0xbe436841c5821e) (w 0x7441a4857e83a3 0x15c409183d90d72 0x56e0ad836104ae 0x100a0e8c1130645))) (q (q (w 0x1b0405941f58cb6 0xa840e881f50596 0x1944091860b0ac2 0xde430541d182b6) (w 0x15c20e8c15b03a2 0x73a103c34509c6 0x27424886770a2e 0x17f409a815500ca)) (q (w 0xc003816d0aba 0x71c0d781b9004e 0x38408380e508ae 0xb2c0fa82f90646) (w 0xda417782e5034a 0x81c0bd82c50a7a 0xde41508599030e 0x7440918561057a)))) (q (q (q (w 0x190c114402782b6 0xd1c1288366813b 0x1662013c4cd004e 0x396146828907b2) (w 0x9c26685470b65 0x2cc08983c1030e 0x1ae42d185990ca2 0x41e266802701ca)) (q (w 0x9f401285e503e9 0x41c181854b053a 0x39435c86510b32 0x1ae2083c4cd004e) (w 0x41c15b80e502f2 0x166413e4027804e 0x61418a407980f2 0xa84181860b057a))) (q (q (w 0x17141d0864881cb 0x4041b2821b028a 0x115c2f785a1064e 0x6fc0f581ed0382) (w 0x944125858b0b26 0xc04182807901ca 0xa8401383290606 0x123c2914079832e)) (q (w 0x73428b809881cb 0x158c0a280c8820f 0xd9a089c25d06ce 0x7ec21f41358566) (w 0x56e24484990916 0x117a0bdc6450941 0x65e256849b06b6 0x65c268810b0c61))))))) (q (q (q (q (q (q (w 0xca428481128217 0x122a0cbc531004e 0x1a94169810f03aa 0xcac1fa84ad0ac6) (w 0x8e415d82b3044a 0x14c40a880b5032e 0x1abc29b811d08be 0xecc1e483e907f2)) (q (w 0x12d42ac81710762 0x9c31b85a1088a 0x18ea0b8c0790142 0xb6a0cbc09503b6) (w 0x8e40c4856d065a 0xffc1f485bb0452 0xb940cb83b10766 0x9c0fd80a10602))) (q (q (w 0x63413d8448834b 0x7ec110815b0c1e 0x9e40d7826682b7 0x6240ad853d03ca) (w 0xfa42dd82290472 0x65c1d883b30a1e 0x1e42d081fb034a 0x11ba0adc0a1004e)) (q (w 0x56e0ad807902e2 0xc0c2eb41718942 0x1c03e85490a12 0x834091860b000a) (w 0xda41b382e5042e 0x92c2cc82a3014e 0x1f418183c08247 0x1f6151860b053e)))) (q (q (q (w 0xa8c12581230465 0x9c194807902e2 0x83410b836682e3 0xca403c822b009a) (w 0x31a026c171004e 0x9740ce40c7859a 0xa8c1f982310b32 0x12820cbc15b0942)) (q (w 0x56c0cb819d8496 0x87c03e4197809a 0x14f42fd825d021e 0x75a03ec0790b42) (w 0x18c003803b036e 0xfcc30c807d0226 0x1340b880a7014a 0x79c03c80a1054a))) (q (q (w 0x9c19481970606 0x56c0ce815b0942 0x18e125825c809b 0x1794119804b0bfd) (w 0x92c15180a50246 0x13412580a100fa 0x1f603c80270652 0x18c03e81230ae9)) (q (w 0x9c194859900f2 0x142420840638496 0x134125806304ba 0x194284804a80c7) (w 0x18840a981510022 0x42a025c5e50c32 0xec41d9850f07f2 0x17bc07284570132))))) (q (q (q (q (w 0xa940ec407d88ae 0xb8c18b831d00fa 0x2842cc8369033e 0x29402580790b42) (w 0xca40bb810100c6 0x1c01d804d004e 0x6e40e3407d814e 0x39618b831903b2)) (q (w 0x3941b280dd0aa1 0xacc15b83d90bda 0x18c03c807d0576 0xca430c80b302ee) (w 0x1342f28031004e 0x29c003803b0142 0x134031804b018e 0x9c1948619014a))) (q (q (w 0x59a018c04d06b2 0x2840188003071e 0xc602685e500f2 0xee22e863d093d) (w 0xecc1f485bb0a0d 0xee01d80990a46 0xd427d8659082d 0xc942f781d90312)) (q (w 0xaec18b803b0066 0x4d41b383650472 0xc405981450722 0x29c05081770202) (w 0x18c052804b00f2 0x186402685e508ae 0xc628480270652 0x189401dc037020d)))) (q (q (q (w 0x12942698495098a 0x2d4291404d8842 0x40408186aa80c7 0x1f61d5809880f3) (w 0x1c03240c7806a 0x14c29f40dd8006 0x15cc0aa4005800a 0x14e11a8369034e)) (q (w 0x16a072c27f01dd 0x24410e814300da 0x5b40b5801d0126 0x136200ec07f000e) (w 0x159202dc3870186 0x6f40e9406d84c2 0x174c114407f8572 0xde41cf83e9029a))) (q (q (w 0x24e27a82268123 0x194415582b102ad 0xe34265410786f2 0x16f2089c4810217) (w 0xa22091c0b307b2 0xde41ba82ad063e 0xbdc08381228287 0x38c161814305ea)) (q (w 0x12041c684cb0902 0x146430141078d72 0x7ec2584123806e 0xf6436741438946) (w 0xa342db415781c6 0x42c07186b902ae 0x6c40e5410b8902 0x62c1f483e3044a)))))) (q (q (q (q (q (w 0x48c1d983b5031e 0xcca0abc0370132 0xbd42a9415b89da 0x38c28986ce82cf) (w 0x41c35c810b0226 0x41e152849081c7 0x5f2010c0bd0041 0x904112410b814e)) (q (w 0x5c61bc85f88227 0x5da0cbc3d706d1 0x5e4157837501ce 0x102a0cfc0e3033b) (w 0x7a0d2c0a70c06 0x19d200fc0d9020a 0xd3c0f141a7814a 0x6ca0dbc2bd06e6))) (q (q (w 0x9720dcc0b106a2 0x5e20e0c3910436 0x13c12141c78062 0x822027c16b067e) (w 0x14610a826b00a2 0x38a0dac5350369 0xeec0b541cb82f2 0x73e140837304e2)) (q (w 0x746137860904e1 0x11620e9c5450579 0x40405a80f901de 0x76e2d380fc83ab) (w 0x78e204815f0845 0x192076c03501d9 0x199a0f2c24b04b6 0x17241798183035a)))) (q (q (q (w 0x15f20c1c127025e 0x3ee09380fb0c0a 0x38a0d6c61905cd 0x340a7812702e2) (w 0xe2c20f41718a16 0xcc20f5c0350832 0x185c061838b0286 0x34c1ff83e90b9a)) (q (w 0x26403e83b10766 0x2a422b85a103d6 0x3440cb40c382f2 0x50e05980e302ee) (w 0x12a20cbc127033e 0x7ae0f0837f0076 0x105c20a85e10815 0x7d40f584ca83eb))) (q (q (w 0x17bc02683410986 0x284053813508ae 0xa940258179020e 0xb3417080e30542) (w 0x53c097811d032e 0x142c009806100ba 0x14a2026c17106f2 0x5dc12781790c5e)) (q (w 0x1284219868e826b 0x1340b884570986 0xa9c285806100ba 0x1844068822e832f) (w 0xd0404780c306ea 0x40431782370112 0x19fc0bb824f02f2 0x4b408e80e30096))))) (q (q (q (q (w 0x5c4285806100ba 0x16ac0cb812f009a 0x4c0a7812f06f2 0x84c1b340138a16) (w 0x38a026c6230416 0x142c074805d026a 0x6342ad84b8811f 0x130c25084370922)) (q (w 0xc2c184827700de 0x174096812f06f6 0x23c22b801300c2 0xffc2da408f8a16) (w 0x26427c83b10472 0x12ac20c81fb006a 0x107a061c4bd093a 0x12c4251823f0d22))) (q (q (w 0x18bc061805b0716 0x23c08e845702ee 0x174030812f0096 0x49c28580e30a06) (w 0x9bc0df85e880b7 0xfc424c408f86ea 0x6bc36684d7084a 0xba4037827d04de)) (q (w 0x2cc0c185f70a1a 0x12c2e4804d0b0e 0x4b4093805d00c2 0x5dc317812f0a16) (w 0x23a026c05b0026 0x1342a782810a72 0x16c0258013025a 0x142c02e8061025e)))) (q (q (q (w 0x224127401382ee 0x140c0bc80a10026 0x38c02d8127025a 0x12e14682fa8027) (w 0x3ea026c5a101c5 0x954032405b81b6 0xc0c248405d848e 0x6b4071406186f6)) (q (w 0x4bc093804d0382 0x1360a7801300b6 0x115a02dc2170419 0x22607181270a06) (w 0x38a00ec2950039 0x86c0f2408f82ee 0x19400785608187 0x13429081770c5e))) (q (q (w 0xd9c0d581850cc2 0x4c00186750186 0x38c097812d024e 0x30e29080e2801f) (w 0xff40e1856100ca 0x3c1ba804d0006 0x36e09680130cea 0x92c15182a90acd)) (q (w 0x21402d80c300ca 0xdd41a780db02da 0xc096812f06e6 0x16e00786750026) (w 0xc34059819f06f5 0x95c1b482e905e2 0x19d4007805b0512 0x224074804d024e))))))))) (q (q (q (q (q (q (q (q (w 0x16e12885ac801f 0x66403285210cfd 0x17240bb80d10306 0x3c0268003025e) (w 0x4b4093814f0026 0x16240d380a8809b 0x2260bc81770a82 0x4e402e801d0151)) (q (w 0x22405680d106d2 0x760bc81770006 0x19414482810329 0xa940d48521036e) (w 0x1340bb862f003a 0xc093812d025e 0xe071800f0026 0x552007c1070ce9))) (q (q (w 0x42401040138006 0x184c33c401d8166 0x12e40a98509028a 0x136087867e8043) (w 0xd44116806b0d0d 0x84249804d0b7a 0x72010c17902ee 0x12fa00ec0210876)) (q (w 0x1b22010c0cd0802 0x17bc291404d8b42 0x187c00e837a80bb 0x5140d9401d8616) (w 0x75c18d828280cb 0x6fc1fe406b8346 0x5ac03581bd06ea 0x6cc07f8501028a)))) (q (q (q (w 0x1fa00fc30b003e 0x157400a8375001a 0x5e4306816d0b36 0x1242006c177015a) (w 0x137c2914015803a 0xf44225401d8976 0x1fe2d2851c80d7 0x2260bc80a70d91)) (q (w 0x18e202ec41300b9 0x2bc34984bf0d2e 0xdfc03584748187 0x54408e80a109a2) (w 0x5e4061867f0d26 0x30e1c284ce80d7 0x322035c06b0671 0x1a0c1bd830708fa))) (q (q (w 0xce403580890922 0x36e0dc80b28113 0xce403580890876 0x1ae265837f09a2) (w 0x1aa044c6bb09a1 0x1a24192406b8bd6 0x1c407640fb806a 0xb04011828881db)) (q (w 0x8e0f384ef0d52 0x9a207fc3a509d1 0x7ec07f807b07de 0x10ac27c40ff8942) (w 0x124207fc0ff08da 0x5da007c00f00d6 0x1fc341860d03b6 0x41c007828707b6))))) (q (q (q (q (w 0x542035c0150cea 0x3402e40138026 0x1a7c0bb80e701c2 0x5422b81070006) (w 0x2d433a8179014e 0x36007806b0026 0x54006850507a9 0x1240b5400d801e)) (q (w 0x14140a983b70352 0x4c006812f0b2a 0x36007867500d6 0x142400685c3001d) (w 0x9ac012400d801a 0xbdc1ba8407009e 0x3e09783df08a6 0x16dc2a982170b25))) (q (q (w 0x1260588526802b 0x13e14085450c15 0x73a018c03101c5 0xa94011405d8542) (w 0x1ae18280de8047 0x6ea027c2a3009d 0x17c002407f8602 0xdcc028833c800b)) (q (w 0xa84305405182d6 0x5600a837280bf 0x54027c1ff009d 0x340e482810aa6) (w 0xb2c0074015850a 0x3e00681c906aa 0x124c1be828109a1 0x15341e240df899e)))) (q (q (q (w 0x4b601b818d0076 0x59c02786650a71 0xfd4007853105ea 0xdcc150800d0392) (w 0x17404180df06ea 0x163a007c0890926 0x14941a680290136 0x1a0c093862706a6)) (q (w 0xdd41b9800d0392 0x5dc2ca80fc8053 0x20c00780290012 0xa84044805d010a) (w 0xdca004c0df0926 0x7240da400f86ae 0x37c2e78007001a 0x1e04484930542))) (q (q (w 0xe14227807108ed 0xe1420f40298be2 0x7540a8404f8846 0x814007817709fe) (w 0x135408984a309ba 0x22406f84930872 0x185405280c303ee 0xfa401b81c903a2)) (q (w 0x15e41da84f30766 0xa84014800d009e 0x284053800901be 0x154a003c0070926) (w 0x4b425340098b6e 0x22400a8006801f 0x131a00ac4930542 0x10d2007c423001e)))))) (q (q (q (q (q (w 0x12840898223031a 0x2641d983e9001e 0x17c22b82390072 0x5410182050ca6) (w 0x1c1fa800903ee 0x340e480a5014e 0x37c24982a10112 0x2840d2400782f2)) (q (w 0x31403540098baa 0x10941be8422801f 0x6342f184fa802b 0xdec18084c30942) (w 0x19a2014c073001a 0x9041bd83c50602 0x1760068443084e 0xdec1e283010b19))) (q (q (w 0xa424d84310482 0x12ba014c00d00ba 0x714007405d800e 0x139423980d708ae) (w 0x7e4015801b01a6 0x130c0d8815703be 0x6340c7841d099a 0x90408983c50316)) (q (w 0xecc1f483b5001a 0xad4250843700e6 0x29c014805d0012 0x124c00380a50142) (w 0x124c050844b001a 0xdd2004c3850996 0x7240448007004a 0x3e2668009001a)))) (q (q (q (w 0xbd4266802503a5 0x1c00681c9001e 0x2424982a30112 0x13341008388801f) (w 0x7bc15d82b90c16 0x2424982a3001e 0xe14265800d0392 0x54403184568013)) (q (w 0x5dc27f85090202 0x124c157826d0afe 0x3e00483290112 0x3242b1859102ed) (w 0xfd4329849309ba 0x18841de401b8112 0x340e480050036 0x9b424980a1000e))) (q (q (w 0x12ba002c3f50112 0x1a94250401b81fe 0x6c13c82bd0472 0xfa41f1817b03ba) (w 0x186c04c83b3076a 0x14c400280b30a12 0x1c006826d07ea 0x22424980a1014a)) (q (w 0x132c00780090652 0x40c2914005870a 0x14267400788ae 0x1034284804e800b) (w 0x29c0028039006e 0x160bc8493001a 0x105c25886a70959 0x2d400940098936))))) (q (q (q (q (w 0x40420080ef0192 0x1421d817708ae 0x1302007c0ad0162 0x55425f82d90d5a) (w 0xb5416380b50026 0x734353831105a2 0x99413a83e707f6 0x340c6837f0716)) (q (w 0x6e00281cb0162 0x29c21281e10075 0xdfc1c5800d0982 0xdd4140848c804b) (w 0xf1c1f281cd0012 0x10ec0078177045e 0x72c00d80250222 0xe2c00681c9015a))) (q (q (w 0x2ca004c2cf0442 0x8e42de83690d2e 0x46a007c005078a 0x1a7c00880cd0bb2) (w 0x46002801302ee 0x6e05780210009 0x3e006818d001d 0xdec06680f90235)) (q (w 0x86002801302ee 0x24007802502f1 0x58411d80668013 0x2ac02a83cd02fe) (w 0xb4017852f072a 0xa61bf84d0804b 0xbac0ab82730959 0x18e40438239056e)))) (q (q (q (w 0x2cc09880dd0786 0x340a88155097e 0x115a01dc221000a 0x2cc0778055817a) (w 0x784322405d816a 0x2cc31c82eb0836 0x13cc1f1805d097e 0x3404c8011076a)) (q (w 0x1202ec221000a 0x40c02a405f8c6a 0xfc40d7805d0076 0x17c20d847103c2) (w 0x88400880a9001a 0x15629086748077 0x2cc34e80b30076 0x97c2dc83768077))) (q (q (w 0x1405380a30cc6 0x66c09485aa80bb 0x184c14c83090c66 0x165c174805d0d06) (w 0x2bc1a8859d0b7a 0x1400681c90076 0x17c00d403b8442 0xa401d81788037)) (q (w 0x3ba014c0090116 0x5b405a806f09d6 0x12fa02ec0050026 0x3842fa805d00c6) (w 0x5dc22b822f0202 0x2b405881110876 0x19a014c0050052 0x48409e800107ba))))))) (q (q (q (q (q (q (w 0x15c038816f02ca 0x4c05f85e68003 0xac012800108f2 0x10401f8017005e) (w 0xf241d383a909e6 0xecc1da818f0316 0x1e404c81230762 0x29c21e842503c2)) (q (w 0xa426084c90a42 0x5d40a380090396 0xe2c002835d001a 0x1934003400186fe) (w 0x1e0028013016a 0xda4174838f0ab9 0xf640c3816d0502 0x16c07380e106ea))) (q (q (w 0x4421d81770096 0x2600280130952 0x141416b800300a5 0x92c010837b06d2) (w 0x4c05380090546 0x4343164003800a 0x10640bb8111022a 0xdfc1c580070006)) (q (w 0x1a64064400380aa 0x34425f80b30876 0x92c1b485bd0786 0x16a2003c0050546) (w 0x10ec07384570bea 0x2608080050162 0x165c1ce82cf0325 0x2400d80b30276)))) (q (q (q (w 0x2c0d08017005a 0xea42798041007e 0x19b40f0857b076a 0x11b4217841507c2) (w 0xc0068101000e 0x14290808b0002 0x13440bb86c7014e 0x1b2a000c17906fe)) (q (w 0x5da001c00d0876 0x29c35b40098036 0x66c2d540118982 0x18cc2ed83090b06) (w 0xd442de85970532 0x242f780b308ae 0x1400681c9014e 0x115435184188013))) (q (q (w 0x240068039006e 0x5e400680110006 0x186a008c37f0716 0x33431080b30c0e) (w 0x4400981770006 0x626580050002 0x98c228837f0899 0xd4414c86828007)) (q (w 0x92c2214011800a 0x33c2248369001e 0xdc00280b30182 0x1144008800d0816) (w 0x29c1bf80010142 0x404320400f82f2 0x3c21d817708ae 0x115a007c0b5001a))))) (q (q (q (q (w 0x334059843b003a 0x4420c8177006e 0x3c33f84470b62 0x2d4000800d0716) (w 0x10ec3208456801f 0x5dc08080cd0166 0x27c050867f0022 0x2d40bc800f089a)) (q (w 0x17d2007c001001a 0x44425f8177045e 0x4c05880ad0876 0x63401d4011800a) (w 0x5dc00381230886 0x102c0bc800903c2 0x98c00885a5089a 0x3c0098001001a))) (q (q (w 0x40018675000a 0xc3c34540018cea 0xe34a80050002 0xc0bc80310009) (w 0xe07180018002 0x1952002c4ff0165 0x6240b140078746 0xabc0e540098796)) (q (w 0x3e31b86a0801b 0x2cc04781170671 0xd1400685c1033a 0x46006837301c6) (w 0xecc1f480910139 0x12bc04a812503f6 0x1284150800f099a 0x4416681070546)))) (q (q (q (w 0x3e071800108ca 0x461ff85330bbd 0x1192007c00f08e5 0x98c07140038006) (w 0x167c0a1400f801e 0x12009c339001a 0xf52002c00d0a62 0x4c00780050a12)) (q (w 0xeb2002c19f01c6 0x6402c8191075e 0x19c0348211027e 0x16041d98045074e) (w 0x1a2006c2410132 0x341d9800b074e 0x57c12085550132 0x12f4348849c8017))) (q (q (w 0x38a006c4190956 0x57c27e400f8ce6 0x7b41ec4013812a 0x40c0634017857e) (w 0x13cc07280ec8033 0x1b200dc66d076a 0x6ca00ec2fd0302 0xd4428e4021821e)) (q (w 0x4240598021021e 0x128412084ce804b 0xa1c01b84f88053 0xa4266804f0696) (w 0x29400e84370c3a 0x128407b8025000a 0xd4c0878179021a 0x424059802106a2)))))) (q (q (q (q (q (w 0x7c002851c803b 0xd4407a80f3003a 0x42405980210aa2 0x12200ec177021e) (w 0x407b801d01b2 0x41c98048803b 0x119400984ce803f 0xa3c1a28021886e)) (q (w 0x5a408e806f0002 0x179400f839302da 0x17d428e40258a42 0x7c0bb85e501ce) (w 0xd140d9401f804a 0xf52012c5a1003e 0x41a88527026e 0x6cc012801f003a))) (q (q (w 0x1552012c5a1003e 0x13a014c07d0a56 0x57c21a402b806a 0x148c014863f0176) (w 0xa600085c70056 0xa4234838508cd 0x4012801d08ae 0x6342f5845a8053)) (q (w 0x10a42078463078a 0xa400280250942 0x19aa015c001003a 0x139c1d980d3073e) (w 0x52a016c0bb0132 0xc0c0f181d90012 0x3ec0f985ef006a 0x2605d802d0066)))) (q (q (q (w 0x57c2aa811d07a9 0x106c21a8035005f 0x12840158009098e 0xa40028025003e) (w 0x262d2801d08ae 0xa61a6812b00a1 0xae01280090a39 0x108c1c380090971)) (q (w 0xce01580250d36 0xf1201bc0350059 0xdc26380350016 0xcc01e80a90116) (w 0x9411e817908ae 0x2e00e84a10012 0x115c2638039005d 0x115c00f800b0d1e))) (q (q (w 0x12840048025047a 0x1a6c2044009803a 0x2421a802d006a 0x119400e802b08ae) (w 0x19430040098002 0x1a74059802907aa 0x1a6c00f801d004a 0x108c34884b28017)) (q (w 0x115c040800d070e 0x2c00e84a10152 0xa42668025047a 0xfd2006c01f0afe) (w 0x360068009000a 0x34c0bb810100f9 0x115c004850d0bde 0x82004c01d0016))))) (q (q (q (q (w 0x94004816d00de 0x741ea811d0002 0x3428e4009803e 0x1540bc8009004a) (w 0x2e02684928013 0x13341a183f50671 0x3600284a10022 0xd0c112835f099d)) (q (w 0xcbc0e884cd03ee 0x10c0b982c90116 0xd041cc83d307ee 0x153c0558397073a) (w 0xec41ff836b0282 0x4600283b307d2 0x1c41df80a10895 0x12bc008816500de))) (q (q (w 0xf242508175001a 0x119406a811f0762 0x2c22b80d70002 0x32c077400d8012) (w 0xecc1cf80b70296 0x32008c3b509e6 0x36261800b0502 0x11c0b9808d00e9)) (q (w 0xe5c1cc83d303fa 0x1ec0b281410156 0x52405d800d095e 0xdac0ba811f029a) (w 0x88422b80d701aa 0xe7c1d8850f0792 0x13c421b400d8766 0x52c01c815d0922)))) (q (q (q (w 0xe7c00680b70022 0x3600584570766 0x29c2df80230671 0xd4248841d03d2) (w 0x4a008c0050072 0x76038815f0642 0x3426681330941 0xd74268820f0016)) (q (w 0x25c1d883ff0176 0x2dc1cd807701d6 0x119413f80b901aa 0x2e071800108ae) (w 0x12e4265832f004d 0x2c1c0837f06da 0xec41e483ff02ca 0xfdc03b82c9012e))) (q (q (w 0x3ac06a839d0736 0x9fc05d80b9016e 0x38c000845708ca 0x361c5800e8017) (w 0x3425c80310395 0x91200fc4cb001f 0x86002815b0492 0x15641d9839f0039)) (q (w 0x423280a10896 0x7600684b901c6 0x2ec0c680930295 0x8e425083f50986) (w 0x8c0ad80210922 0x4232815f003a 0x3425c800501c6 0x56c1448252803b)))))))) (q (q (q (q (w 0x7421b80a504b2 0x133c1be84d1000a 0x12e40718473003e 0x10da00ec4cb001a) (w 0x47403780a50026 0x5a40b686710042 0x4232836b0012 0x38c265800d0972)) (q (w 0xdf40e384ce8027 0x132c00e801309a2 0x3425c80d301c6 0x92c1e185268027) (w 0x2600080090372 0x148c2aa81590015 0x107433e80110036 0x28405384370896))) (q (q (w 0x423280e9014a 0xdfc268800908e6 0x12e4009830f0672 0x5e407180d3001a) (w 0xdf4234400981c6 0x31c00a400b88d6 0x4005400d8062 0xd4273400b81c6)) (q (w 0xc400580150176 0x2c0be80e28017 0x130a005c0090cea 0x9c19482cd00fe) (w 0x19d400580e30002 0x626886bb01d2 0x19d4000810b01c5 0x40400681ca8003)))) (q (q (q (w 0x38c00081190cea 0x1403040018012 0xf1a005c6750002 0xdea003c0f1000e) (w 0x19d4000800d800a 0xc32380068003 0xe004800b0072 0x600183010001)) (q (w 0xf640f880190839 0x132c004828d0512 0x19d407180050002 0x107405380168007) (w 0x132c00280030032 0x400480e30cea 0x416e80010672 0xe00686748003))) (q (w 0x115c00183050671 0x18a406d40038002 0x16840008457020a 0x38c0bb800301c6) (w 0xb72001c0890003 0x1800f0002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1639685 : (runProg 5 (evenMask 217) (s1639685,get4 s1639685 0) p1639685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  intro h11 h16 h31 h53 h55 h59 h61 h64 h79 h92 h94 h95 h117 h123 h125 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s1639685 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2093,Z3849,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z654,Z2358,(R (R Z4074 u53 53) u117 117),Z654⟩,⟨Z1182,(R u127 Z2837 127),Z1182,Z1182⟩,⟨(R u98 Z1735 98),(R u64 (R u63 Z3267 63) 64),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z232 65),Z2170,Z3915,(R u65 Z232 65)⟩,⟨Z819,(R u127 Z2411 127),(R (R Z4119 u53 53) u117 117),Z819⟩,⟨Z1241,(R Z2907 u128 128),Z1241,Z1241⟩,⟨(R u34 Z1803 34),Z3335,(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨(R Z378 u16 16),Z2233,Z3949,(R Z378 u16 16)⟩,⟨Z952,(R Z2485 u128 128),Z4140,Z952⟩,⟨(R u18 Z1299 18),Z2965,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u98 Z1942 98),Z3495,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z558,Z2273,Z4041,Z558⟩,⟨(R u82 Z1103 82),(R Z2646 u123 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1416,Z3111,Z1416,Z1416⟩,⟨Z2021,Z3651,Z2021,Z2021⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z2112 u97 97),Z3895,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z666 u79 79),Z2367,Z4103,(R Z666 u79 79)⟩,⟨Z1213,(R u127 Z2850 127),Z1213,Z1213⟩,⟨Z1746,(R u64 (R u63 Z3271 63) 64),Z1746,Z1746⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2196 u11 11) u47 47) u59 59),Z3923,(R u65 Z239 65)⟩,⟨(R Z825 u79 79),(R u127 Z2425 127),Z4123,(R Z825 u79 79)⟩,⟨Z1265,Z2912,Z1265,Z1265⟩,⟨(R u98 Z1836 98),Z3395,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2254,Z3955,(R u65 Z443 65)⟩,⟨(R Z966 u81 81),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4157,(R Z966 u81 81)⟩,⟨(R (R (R Z1364 u11 11) u31 31) u59 59),Z2995,(R (R (R Z1364 u11 11) u31 31) u59 59),(R (R (R Z1364 u11 11) u31 31) u59 59)⟩,⟨Z1958,Z3575,Z1958,Z1958⟩⟩,⟨⟨(R (R Z590 u11 11) u16 16),(R (R Z2299 u47 47) u61 61),Z4048,(R (R Z590 u11 11) u16 16)⟩,⟨Z1129,Z2681,Z1129,Z1129⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2046,Z3719,Z2046,Z2046⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z2126 34),Z3902,(R u65 Z128 65)⟩,⟨(R Z721 u94 94),Z2371,(R (R Z4109 u53 53) u117 117),(R Z721 u94 94)⟩,⟨Z1222,(R u64 Z2876 64),Z1222,Z1222⟩,⟨(R Z1769 u33 33),Z3317,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩,⟨⟨(R Z294 u66 66),(R Z2217 u123 123),Z3930,(R Z294 u66 66)⟩,⟨(R u82 Z910 82),Z2466,Z4129,(R u82 Z910 82)⟩,⟨Z1277,(R (R Z2935 u59 59) u61 61),Z1277,Z1277⟩,⟨Z1854,Z3462,Z1854,Z1854⟩⟩,⟨⟨(R u65 Z450 65),Z2261,Z3960,(R u65 Z450 65)⟩,⟨(R u82 Z1009 82),(R (R Z2615 u55 55) u59 59),(R (R Z4161 u53 53) u117 117),(R u82 Z1009 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z3004,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨Z2005,Z3595,Z2005,Z2005⟩⟩,⟨⟨(R u15 Z621 15),(R Z2325 u125 125),Z4059,(R u15 Z621 15)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2693,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1510,(R (R (R Z3225 u94 94) u125 125) u128 128),Z1510,Z1510⟩,⟨Z2055,Z3756,Z2055,Z2055⟩⟩⟩,⟨⟨⟨Z159,(R u98 Z2154 98),Z3909,Z159⟩,⟨(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47),Z2377,Z4113,(R (R (R (R u15 (R Z749 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨Z1228,Z2898,Z1228,Z1228⟩,⟨Z1789,Z3325,Z1789,Z1789⟩⟩,⟨⟨(R u15 Z320 15),Z2223,Z3936,(R u15 Z320 15)⟩,⟨Z934,Z2476,(R (R Z4136 u53 53) u117 117),Z934⟩,⟨(R Z1286 u81 81),(R (R Z2959 u123 123) u125 125),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R Z1904 u97 97) u117 117),Z3467,(R (R Z1904 u97 97) u117 117),(R (R Z1904 u97 97) u117 117)⟩⟩,⟨⟨(R Z484 u2 2),Z2267,Z4030,(R Z484 u2 2)⟩,⟨Z1051,Z2632,Z4165,Z1051⟩,⟨Z1397,(R Z3016 u114 114),Z1397,Z1397⟩,⟨Z2009,Z3632,Z2009,Z2009⟩⟩,⟨⟨(R u15 Z632 15),Z2329,Z4064,(R u15 Z632 15)⟩,⟨Z1162,Z2795,Z1162,Z1162⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u127 Z3260 127),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2065,Z3787,Z2065,Z2065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2096,Z3861,(R u65 Z24 65)⟩,⟨Z663,Z2361,Z4075,Z663⟩,⟨Z1192,(R u127 Z2840 127),Z1192,Z1192⟩,⟨(R u98 Z1736 98),(R u64 (R u63 Z3268 63) 64),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2191 u47 47) u59 59),Z3916,(R u65 Z233 65)⟩,⟨Z820,(R u127 Z2414 127),Z4120,Z820⟩,⟨Z1247,(R Z2909 u128 128),Z1247,Z1247⟩,⟨(R u98 Z1826 98),Z3337,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z406,Z2242,Z3950,Z406⟩,⟨Z960,(R Z2486 u128 128),(R (R Z4153 u53 53) u117 117),Z960⟩,⟨(R u82 Z1322 82),(R Z2991 u50 50),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1943 98),Z3496,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R Z559 u79 79),Z2275,Z4044,(R Z559 u79 79)⟩,⟨(R u82 Z1109 82),Z2647,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1447,(R (R Z3118 u123 123) u128 128),Z1447,Z1447⟩,⟨Z2039,Z3684,Z2039,Z2039⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2114 u97 97),Z3896,(R u1 Z92 1)⟩,⟨Z671,Z2368,Z4104,Z671⟩,⟨Z1215,(R u127 Z2852 127),Z1215,Z1215⟩,⟨Z1751,(R u64 (R u63 Z3272 63) 64),Z1751,Z1751⟩⟩,⟨⟨Z249,Z2200,Z3924,Z249⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2462,Z4124,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1268,Z2932,Z1268,Z1268⟩,⟨(R u98 Z1837 98),Z3403,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u65 Z446 65),Z2255,(R (R Z3956 u53 53) u117 117),(R u65 Z446 65)⟩,⟨(R u18 Z981 18),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),(R (R Z4158 u53 53) u117 117),(R u18 Z981 18)⟩,⟨(R (R (R Z1366 u11 11) u31 31) u59 59),Z2997,(R (R (R Z1366 u11 11) u31 31) u59 59),(R (R (R Z1366 u11 11) u31 31) u59 59)⟩,⟨(R (R Z1982 u47 47) u55 55),Z3578,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨Z598,Z2309,Z4049,Z598⟩,⟨Z1141,Z2682,Z1141,Z1141⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3177,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2051,Z3722,Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2145 98),Z3906,(R u65 Z129 65)⟩,⟨(R Z722 u94 94),Z2374,Z4110,(R Z722 u94 94)⟩,⟨Z1223,Z2889,Z1223,Z1223⟩,⟨(R Z1770 u33 33),Z3318,(R Z1770 u33 33),(R Z1770 u33 33)⟩⟩,⟨⟨Z300,(R Z2219 u123 123),Z3931,Z300⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2468,Z4131,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1280,(R (R Z2938 u59 59) u61 61),Z1280,Z1280⟩,⟨Z1867,Z3463,Z1867,Z1867⟩⟩,⟨⟨(R u65 Z452 65),Z2262,Z4017,(R u65 Z452 65)⟩,⟨Z1023,(R (R Z2616 u55 55) u59 59),Z4162,Z1023⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3010,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z2006,Z3602,Z2006,Z2006⟩⟩,⟨⟨(R u15 Z622 15),(R Z2326 u125 125),(R (R Z4060 u53 53) u117 117),(R u15 Z622 15)⟩,⟨Z1156,(R Z2696 u114 114),Z1156,Z1156⟩,⟨Z1526,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1526,Z1526⟩,⟨Z2057,Z3763,Z2057,Z2057⟩⟩⟩,⟨⟨⟨Z218,(R u98 Z2157 98),Z3912,Z218⟩,⟨Z815,Z2378,Z4114,Z815⟩,⟨Z1231,Z2901,Z1231,Z1231⟩,⟨(R Z1794 u97 97),Z3327,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R Z347 u79 79),Z2227,Z3938,(R Z347 u79 79)⟩,⟨Z935,Z2479,Z4137,Z935⟩,⟨Z1288,(R (R Z2960 u123 123) u125 125),Z1288,Z1288⟩,⟨(R u98 Z1932 98),Z3488,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R Z509 u66 66),Z2268,Z4038,(R Z509 u66 66)⟩,⟨Z1063,(R Z2641 u123 123),Z4166,Z1063⟩,⟨Z1401,(R Z3017 u114 114),Z1401,Z1401⟩,⟨Z2010,Z3639,Z2010,Z2010⟩⟩,⟨⟨(R u15 Z634 15),Z2339,Z4068,(R u15 Z634 15)⟩,⟨(R Z1177 u95 95),Z2799,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2076,Z3792,Z2076,Z2076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2102,Z3866,(R u65 Z25 65)⟩,⟨Z664,Z2363,Z4077,Z664⟩,⟨Z1210,(R u127 Z2841 127),Z1210,Z1210⟩,⟨(R u98 Z1739 98),(R u64 (R u63 Z3269 63) 64),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z2193 u11 11) u47 47) u59 59),Z3917,(R u65 Z237 65)⟩,⟨Z822,(R u127 Z2416 127),Z4121,Z822⟩,⟨Z1248,(R Z2910 u128 128),Z1248,Z1248⟩,⟨(R u98 Z1827 98),Z3339,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u1 Z426 1),Z2250,Z3951,(R u1 Z426 1)⟩,⟨Z961,(R Z2487 u128 128),Z4155,Z961⟩,⟨(R u82 Z1323 82),Z2992,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1948 98),Z3540,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R Z560 u79 79),Z2276,(R (R Z4045 u53 53) u117 117),(R Z560 u79 79)⟩,⟨(R u82 Z1114 82),Z2678,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2042,Z3686,Z2042,Z2042⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2115 u97 97),Z3900,(R u65 Z125 65)⟩,⟨Z690,Z2369,Z4105,Z690⟩,⟨Z1216,(R Z2855 u117 117),Z1216,Z1216⟩,⟨Z1763,(R u64 (R u63 Z3273 63) 64),Z1763,Z1763⟩⟩,⟨⟨Z261,Z2203,Z3928,Z261⟩,⟨(R u82 Z906 82),Z2463,Z4127,(R u82 Z906 82)⟩,⟨Z1273,(R (R Z2933 u59 59) u61 61),Z1273,Z1273⟩,⟨(R u98 Z1839 98),Z3412,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2257,Z3957,(R u65 Z447 65)⟩,⟨(R u82 Z997 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R (R Z4159 u53 53) u117 117),(R u82 Z997 82)⟩,⟨(R (R (R Z1367 u11 11) u31 31) u59 59),Z2998,(R (R (R Z1367 u11 11) u31 31) u59 59),(R (R (R Z1367 u11 11) u31 31) u59 59)⟩,⟨(R (R Z1983 u47 47) u55 55),Z3582,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨Z604,Z2311,Z4054,Z604⟩,⟨(R (R Z1153 u31 31) u55 55),Z2690,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R u64 Z3190 64),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2052,Z3735,Z2052,Z2052⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2148 98),Z3907,(R u65 Z130 65)⟩,⟨(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47),Z2375,Z4111,(R (R (R (R u15 (R Z747 u11 11) 15) u16 16) u31 31) u47 47)⟩,⟨Z1225,Z2891,Z1225,Z1225⟩,⟨Z1777,Z3320,Z1777,Z1777⟩⟩,⟨⟨(R u15 Z308 15),(R Z2221 u123 123),Z3934,(R u15 Z308 15)⟩,⟨Z917,Z2470,Z4132,Z917⟩,⟨(R Z1282 u81 81),Z2947,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R Z1901 u97 97) u117 117),Z3464,(R (R Z1901 u97 97) u117 117),(R (R Z1901 u97 97) u117 117)⟩⟩,⟨⟨Z460,Z2265,Z4025,Z460⟩,⟨Z1025,(R (R Z2619 u55 55) u59 59),Z4163,Z1025⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z3013 u114 114),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨Z2007,Z3613,Z2007,Z2007⟩⟩,⟨⟨Z628,(R Z2327 u125 125),Z4061,Z628⟩,⟨Z1158,Z2793,Z1158,Z1158⟩,⟨Z1606,(R (R (R Z3227 u94 94) u125 125) u128 128),Z1606,Z1606⟩,⟨Z2060,Z3765,Z2060,Z2060⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R u98 Z2158 98),(R (R Z3913 u53 53) u117 117),(R u65 Z226 65)⟩,⟨Z816,Z2379,Z4115,Z816⟩,⟨Z1235,Z2904,Z1235,Z1235⟩,⟨(R Z1795 u97 97),Z3328,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩,⟨⟨Z353,Z2229,Z3939,Z353⟩,⟨Z948,(R Z2482 u128 128),Z4138,Z948⟩,⟨(R u18 Z1290 18),(R (R Z2961 u123 123) u125 125),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u98 Z1936 98),Z3489,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z546,Z2269,Z4039,Z546⟩,⟨(R (R Z1072 u81 81) u117 117),(R Z2642 u123 123),Z4167,(R (R Z1072 u81 81) u117 117)⟩,⟨Z1402,Z3071,Z1402,Z1402⟩,⟨Z2011,Z3641,Z2011,Z2011⟩⟩,⟨⟨Z650,Z2356,Z4070,Z650⟩,⟨(R Z1179 u95 95),(R (R Z2802 u114 114) u117 117),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R (R (R Z1657 u92 92) u95 95) u128 128),(R u64 (R u63 Z3265 63) 64),(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z1657 u92 92) u95 95) u128 128)⟩,⟨Z2077,Z3830,Z2077,Z2077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2106,Z3875,(R u65 Z28 65)⟩,⟨(R Z665 u79 79),Z2365,Z4078,(R Z665 u79 79)⟩,⟨Z1212,(R u127 Z2849 127),Z1212,Z1212⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u64 (R u63 Z3270 63) 64),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z2195 u11 11) u47 47) u59 59),Z3918,(R u65 Z238 65)⟩,⟨Z823,(R u127 Z2422 127),Z4122,Z823⟩,⟨Z1262,(R Z2911 u128 128),Z1262,Z1262⟩,⟨(R u98 Z1828 98),Z3366,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R Z429 u11 11),Z2252,Z3952,(R Z429 u11 11)⟩,⟨(R Z964 u81 81),Z2488,Z4156,(R Z964 u81 81)⟩,⟨Z1341,Z2994,Z1341,Z1341⟩,⟨Z1955,Z3542,Z1955,Z1955⟩⟩,⟨⟨(R (R Z588 u11 11) u16 16),(R (R Z2297 u47 47) u61 61),Z4046,(R (R Z588 u11 11) u16 16)⟩,⟨(R u82 Z1115 82),Z2679,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2045,Z3688,Z2045,Z2045⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z2125 34),Z3901,(R u65 Z126 65)⟩,⟨Z701,Z2370,Z4108,Z701⟩,⟨Z1217,Z2859,Z1217,Z1217⟩,⟨Z1764,(R u64 (R u63 Z3274 63) 64),Z1764,Z1764⟩⟩,⟨⟨Z262,Z2205,Z3929,Z262⟩,⟨(R u82 Z907 82),Z2465,(R (R Z4128 u53 53) u117 117),(R u82 Z907 82)⟩,⟨Z1274,(R (R Z2934 u59 59) u61 61),Z1274,Z1274⟩,⟨Z1852,Z3434,Z1852,Z1852⟩⟩,⟨⟨(R u65 Z449 65),Z2259,Z3959,(R u65 Z449 65)⟩,⟨(R u82 Z1000 82),Z2594,(R (R Z4160 u53 53) u117 117),(R u82 Z1000 82)⟩,⟨Z1381,Z3003,Z1381,Z1381⟩,⟨(R (R Z1984 u47 47) u55 55),Z3591,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩,⟨⟨Z618,(R Z2323 u125 125),Z4055,Z618⟩,⟨(R (R Z1154 u31 31) u55 55),Z2691,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1506,(R (R Z3224 u125 125) u128 128),Z1506,Z1506⟩,⟨Z2054,Z3741,Z2054,Z2054⟩⟩⟩,⟨⟨⟨Z158,(R u98 Z2151 98),Z3908,Z158⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2376,Z4112,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1226,Z2892,Z1226,Z1226⟩,⟨Z1780,Z3324,Z1780,Z1780⟩⟩,⟨⟨(R u15 Z309 15),(R Z2222 u123 123),(R (R Z3935 u53 53) u117 117),(R u15 Z309 15)⟩,⟨Z922,Z2474,Z4135,Z922⟩,⟨(R Z1285 u81 81),Z2948,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R Z1903 u97 97) u117 117),Z3465,(R (R Z1903 u97 97) u117 117),(R (R Z1903 u97 97) u117 117)⟩⟩,⟨⟨Z471,Z2266,(R (R Z4029 u53 53) u117 117),Z471⟩,⟨Z1037,Z2627,Z4164,Z1037⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3015 u114 114),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2008,Z3620,Z2008,Z2008⟩⟩,⟨⟨(R u15 Z630 15),(R Z2328 u125 125),Z4063,(R u15 Z630 15)⟩,⟨Z1159,Z2794,Z1159,Z1159⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z3229 u94 94) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2064,Z3774,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u98 Z2160 98),Z3914,(R u65 Z231 65)⟩,⟨Z817,Z2380,Z4118,Z817⟩,⟨Z1236,(R Z2906 u128 128),Z1236,Z1236⟩,⟨(R Z1796 u97 97),Z3333,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩,⟨⟨(R Z377 u16 16),Z2230,Z3945,(R Z377 u16 16)⟩,⟨Z951,(R Z2484 u128 128),Z4139,Z951⟩,⟨(R u18 Z1296 18),(R (R Z2964 u123 123) u125 125),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u98 Z1937 98),Z3493,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z554,Z2271,Z4040,Z554⟩,⟨(R (R Z1074 u81 81) u117 117),(R Z2644 u123 123),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,⟨Z1404,(R u64 Z3090 64),Z1404,Z1404⟩,⟨Z2015,Z3642,Z2015,Z2015⟩⟩,⟨⟨Z652,Z2357,Z4073,Z652⟩,⟨(R Z1180 u95 95),(R (R Z2804 u114 114) u117 117),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u64 (R u63 Z3266 63) 64),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨Z2091,Z3835,Z2091,Z2091⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1639685 ok1639685)
