import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2577756 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68726725247036) (lf 141838208024582) (lf 141838208024582)) (node (lf 15637881001) (lf 126456320278586) (lf 15637881001) (lf 15637881001)) (lf 4094124061) (lf 68725987057741)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 63225878470707) (lf 126458870415456) (lf 63225878470707) (lf 63225878470707)) (lf 58829174300683) (lf 57181517660230)) (node (node (lf 3959644179) (lf 3293509) (lf 3959644179) (lf 3959644179)) (lf 1499191) (lf 6510223439) (lf 1925290)) (node (node (lf 270365) (lf 113259898847256) (lf 270365) (lf 270365)) (lf 101717107875993) (lf 5503500310) (lf 68727597867061))) (node (node (node (lf 4764852231) (lf 1153060608667254972) (lf 4764852231) (lf 4764852231)) (node (lf 12550774955) (lf 1687630) (lf 12550774955) (lf 12550774955)) (lf 139100906021045) (lf 15101304989)) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (node (lf 133603213631667) (lf 128658296356966) (lf 133603213631667) (lf 133603213631667)) (lf 7315497035) (lf 1900775)) (node (node (lf 12483526811) (lf 3342667) (lf 12483526811) (lf 12483526811)) (lf 101717107957911) (lf 7718199315) (lf 15906717868)) (node (node (lf 123705863938201) (lf 113260167282716) (lf 123705863938201) (lf 123705863938201)) (lf 1531963) (lf 8120967257) (lf 139104933028021))) (node (node (node (lf 2885902347) (lf 17249050849) (lf 2885902347) (lf 2885902347)) (node (lf 15906218155) (lf 1982578) (lf 15906218155) (lf 15906218155)) (lf 4026990624) (lf 15101321423)) (node (node (lf 188435) (lf 3309863) (lf 188435) (lf 188435)) (lf 3825639445) (lf 44535523106831) (lf 8121032807)) (node (node (lf 8117414157133615939724) (lf 3318163) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101167352037526) (lf 7852433491) (lf 1990771)) (node (node (lf 1482925) (lf 1490998) (lf 1482925) (lf 1482925)) (lf 32989308600346) (lf 14967087259) (lf 66528238829624))) (node (node (node (lf 5301723147) (lf 3187075) (lf 5301723147) (lf 5301723147)) (node (lf 1360014) (lf 126457662455886) (lf 1360014) (lf 1360014)) (lf 6912794631) (lf 53332220182560)) (node (node (lf 3246879176145877778440) (lf 3309875) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 16443154611) (lf 14899863694) (lf 16644907176)) (node (node (lf 2147696654) (lf 3252619) (lf 2147696654) (lf 2147696654)) (lf 3825655833) (lf 5973270551) (lf 1999091)) (node (node (lf 12282306727) (lf 136351656640566) (lf 12282306727) (lf 12282306727)) (lf 103366643826858) (lf 1818778) (lf 1153058410180837560)))) (node (node (node (node (lf 1006706695) (lf 1153060609204256988) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 8389107771) (lf 53332555702301)) (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 63225610002451) (lf 128657893703776) (lf 63225610002451) (lf 63225610002451)) (lf 1486230763086635018) (lf 57181517660198)) (node (node (lf 3959644171) (lf 3342661) (lf 3959644171) (lf 3959644171)) (lf 30790016974870) (lf 6510223437) (lf 1941613)) (node (node (lf 270361) (lf 123155503644696) (lf 270361) (lf 270361)) (lf 136901614297241) (lf 1777753) (lf 13724918087124272185396))) (node (node (node (lf 145137145552902) (lf 2105567) (lf 145137145552902) (lf 145137145552902)) (node (lf 15772000427) (lf 1835104) (lf 15772000427) (lf 15772000427)) (lf 103916399599773) (lf 16980353181)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 102266796671155) (lf 136354877866086) (lf 102266796671155) (lf 102266796671155)) (lf 6241787981) (lf 15571148966)) (node (node (lf 1286173) (lf 3162451) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 1522279351851835410) (lf 16913375404)) (node (node (lf 2392116) (lf 123155772080156) (lf 2392116) (lf 2392116)) (lf 32439015923739) (lf 6510288921) (lf 138554908754100))) (node (node (node (lf 5033385995) (lf 17249018081) (lf 5033385995) (lf 5033385995)) (node (lf 15906349229) (lf 2031736) (lf 15906349229) (lf 15906349229)) (lf 178126521466952) (lf 1827023)) (node (node (lf 188423) (lf 3260715) (lf 188423) (lf 188423)) (lf 7852204085) (lf 43985767317574) (lf 7047274569)) (node (node (lf 2214813711) (lf 3285391) (lf 2214813711) (lf 2214813711)) (lf 100617260679318) (lf 6241853525) (lf 63779392733266)) (node (node (lf 12081004712) (lf 113261912113206) (lf 12081004712) (lf 12081004712)) (lf 32438948806682) (lf 1818844) (lf 66527433523256))) (node (node (node (lf 5301723143) (lf 3227907) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 128656685744206) (lf 1466419) (lf 1466419)) (lf 5436416071) (lf 9445746397716005191840)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (lf 12685090997) (lf 53331750412365) (lf 59380809351210)) (node (node (lf 2147663886) (lf 3187075) (lf 2147663886) (lf 2147663886)) (lf 8120639543) (lf 5906251846) (lf 16376553650)) (node (node (lf 127005875314855) (lf 1523770) (lf 127005875314855) (lf 127005875314855)) (lf 103366643826842) (lf 1810525) (lf 1153058409375531192)))) (node (node (node (node (lf 1543626759) (lf 1153060609204256956) (lf 1543626759) (lf 1543626759)) (node (lf 163831125205002) (lf 136351925076026) (lf 163831125205002) (lf 163831125205002)) (lf 8389107765) (lf 68725987057693)) (node (node (lf 5570224147) (lf 3244303) (lf 5570224147) (lf 5570224147)) (node (lf 11289920815357093109778) (lf 136354475212896) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 1486246156249423882) (lf 57181517430822)) (node (node (lf 10404224881745549475850) (lf 3244363) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 30790016876566) (lf 6510223433) (lf 8389501035)) (node (node (lf 794657) (lf 100066027552796) (lf 794657) (lf 794657)) (lf 136901614280857) (lf 6510288981) (lf 13724936101522781667380))) (node (node (node (lf 1812062219) (lf 2097374) (lf 1812062219) (lf 1812062219)) (node (lf 15772115115) (lf 1884262) (lf 15772115115) (lf 15772115115)) (lf 139100905906333) (lf 138553499295900)) (node (node (lf 1677910035) (lf 3309861) (lf 1677910035) (lf 1677910035)) (node (lf 133053390684339) (lf 138553901154406) (lf 133053390684339) (lf 133053390684339)) (lf 5436448781) (lf 1892518)) (node (node (lf 3394471143134332141588) (lf 3342675) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 101167352135846) (lf 5973385299) (lf 893009)) (node (node (lf 1417385) (lf 126454307012636) (lf 1417385) (lf 1417385)) (lf 32989308665898) (lf 66526963769417) (lf 2039929))) (node (node (node (lf 11611119757) (lf 141304157634784) (lf 11611119757) (lf 11611119757)) (node (lf 1392806) (lf 2064508) (lf 1392806) (lf 1392806)) (lf 6912811079) (lf 53332488683552)) (node (node (lf 450583) (lf 3309867) (lf 450583) (lf 450583)) (lf 4094074901) (lf 43985767284750) (lf 136904835915945)) (node (node (lf 1812127759) (lf 3309941) (lf 1812127759) (lf 1812127759)) (lf 1515577) (lf 5973385237) (lf 63779392733234)) (node (node (lf 1368103) (lf 123157516910646) (lf 1368103) (lf 1368103)) (lf 103916399583387) (lf 14899970202) (lf 1153058410180968664))) (node (node (node (lf 1216014781350232070) (lf 3293443) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 32439284441139) (lf 136353267253326) (lf 32439284441139) (lf 32439284441139)) (lf 5973352521) (lf 63229100089443)) (node (node (lf 1946378251) (lf 3178821) (lf 1946378251) (lf 1946378251)) (lf 16443187381) (lf 5436465229) (lf 58830449360938)) (node (node (lf 1745010702) (lf 100065759117336) (lf 1745010702) (lf 1745010702)) (lf 101717107974297) (lf 5906251798) (lf 1990834)) (node (node (lf 15503646887) (lf 113262180548666) (lf 15503646887) (lf 15503646887)) (lf 103366643761306) (lf 68725987057749) (lf 68727262249020)))) (node (node (node (node (lf 2617368583) (lf 1153060609204125884) (lf 2617368583) (lf 2617368583)) (node (lf 163834346430474) (lf 138550948364346) (lf 163834346430474) (lf 163834346430474)) (lf 8389107741) (lf 12839492372788570325020)) (node (node (lf 3422773267) (lf 3244315) (lf 3422773267) (lf 3422773267)) (node (lf 102816619602099) (lf 138553498501216) (lf 102816619602099) (lf 102816619602099)) (lf 6241755211) (lf 56631426072614)) (node (node (lf 12550643867) (lf 3260747) (lf 12550643867) (lf 12550643867)) (lf 30239925518358) (lf 7718215763) (lf 8389501005)) (node (node (lf 10805813401) (lf 1277980) (lf 10805813401) (lf 10805813401)) (lf 136901614182553) (lf 6510288969) (lf 139104933028083))) (node (node (node (lf 5033287691) (lf 17249050873) (lf 5033287691) (lf 5033287691)) (node (lf 12684992683) (lf 1917034) (lf 12684992683) (lf 12684992683)) (lf 4094107681) (lf 1843423)) (node (node (lf 204823) (lf 3326245) (lf 204823) (lf 204823)) (node (lf 3825639475) (lf 136355146301546) (lf 3825639475) (lf 3825639475)) (lf 44535523139599) (lf 1908841)) (node (node (lf 3394471143134332141580) (lf 3244381) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 101167352135830) (lf 6241820755) (lf 7248609360)) (node (node (lf 1482921) (lf 102266795671606) (lf 1482921) (lf 1482921)) (lf 32989308665882) (lf 136904298930329) (lf 66528238960728))) (node (node (node (lf 1171471) (lf 3162371) (lf 1171471) (lf 1171471)) (node (lf 1392782) (lf 123159127523406) (lf 1392782) (lf 1392782)) (lf 6912860231) (lf 53332488618016)) (node (node (lf 3246879176145877778452) (lf 3326251) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 12416622771) (lf 43435675926542) (lf 15638249640)) (node (node (lf 2147696662) (lf 3342709) (lf 2147696662) (lf 2147696662)) (lf 3825655861) (lf 7852499029) (lf 63228495937586)) (node (node (lf 161635054706694) (lf 126456051843126) (lf 161635054706694) (lf 161635054706694)) (lf 102816351084699) (lf 1802394) (lf 1153058410180968632))) (node (node (node (lf 1695887) (lf 3326211) (lf 1695887) (lf 1695887)) (node (lf 63225878454323) (lf 138552290541646) (lf 63225878454323) (lf 63225878454323)) (lf 3837319128084159971336) (lf 1892455)) (node (node (lf 3959660571) (lf 3227973) (lf 3959660571) (lf 3959660571)) (lf 16443220149) (lf 53331750412361) (lf 1933547)) (node (node (lf 1318945) (lf 1245208) (lf 1318945) (lf 1318945)) (lf 136901614297269) (lf 5906153494) (lf 2007157)) (node (node (lf 15637749927) (lf 123157785346106) (lf 15637749927) (lf 15637749927)) (lf 102816283967642) (lf 53332555767837) (lf 68727262117948)))))
set_option maxRecDepth 65536 in
private def p2577756 : Prog := (q (q (q (q (q (q (q (q (w 0x662158c1410265 0x6c40f742b380ca 0xade03f81b8856b 0x31a15cc02b019d) (w 0x11c13d40eb81d6 0x9d40b482788577 0xafe03f8072857b 0xb0613a80db0549)) (q (w 0x8ba161c23d0225 0x90c110c06b0442 0x7e2058c1130162 0x674151422f83ce) (w 0xb1e0e28200858b 0xb2605b80bb01f5 0x8ac165c25b042d 0x2166c06b0002))) (q (q (w 0xa7210bc219042e 0x6c40f940db81b6 0x23e04780968433 0x92a167c1c30411) (w 0x2f40f5424b84b6 0x7ea05ec1f503f6 0xb2c11e425b835e 0x7e211ec1130002)) (q (w 0x15a040c1f50102 0x2a40ee41f5805e 0x2e405f80f88597 0x8b6116806a81f3) (w 0x73a168c1b10341 0x4fc0cc42d38282 0xb5e0a0819885ab 0x65a16cc1850329)))) (q (q (q (w 0x90c08942db8282 0xb7601a815e8487 0x83210ac2150419 0x84c10642df841e) (w 0xb8e01a805685c3 0x6b211fc23f0225 0x3ea15bc1a9056e 0x79c10140bf817e)) (q (w 0x1fc0db4203841e 0x44e1208112836f 0xac2120c0350185 0x87400042b1822e) (w 0x87e10f8000843b 0x1aa000c21b0001 0x964000406b8456 0x86e12c823e8003))) (q (q (w 0x91a115c2530465 0x94410e423384a6 0x44e1288112843b 0x87a11bc23b046d) (w 0x87411c421f8476 0xcc018821e8473 0x87c126423b80b6 0x70404881ca847f)) (q (w 0x26c15c4091837e 0x72e0e281ce837f 0x7bc0f980b303c9 0x1ee03d80d083cb) (w 0x49e09581270265 0x4cc0078005043d 0x940a54005826a 0x61a012c15b02be))))) (q (q (q (q (w 0x4920c3c21b049e 0x3e09a8133001e 0x49609e81c7039d 0x582099c22104ad) (w 0x92209ec1490062 0x3c00c801b043e 0x3e08b813d026a 0x72a0e3c0e303f1)) (q (w 0xf411d41cb8282 0x2e405f403d80b2 0x73e01a805a817f 0x952099c13303c5) (w 0x39c0fd41ef8226 0x2c20dac1b503e7 0x13c026812d02aa 0x104021821e809f))) (q (q (w 0x44405981fe8163 0x7bc0f24105820a 0x55603a8098825b 0x7740ec80b90155) (w 0x76601a815c8157 0x9a20f2c18f0419 0x8d20f7c27d007e 0x8120ffc085043a)) (q (w 0x23c07e41c98392 0x2dc069408f8112 0x34e08b8272816f 0x7da102c08d0381) (w 0x8d60f581b7836e 0x69a11dc04702e9 0x2e406641a7833a 0x2b605680cc848f)))) (q (q (q (w 0x7203fc07f0131 0x68a00ec001044a 0x1f40db41a3833a 0x6e40d5422581a2) (w 0x7dc05c80ce8357 0x93e0538072849b 0x93a128c107058d 0x3f607f80fd0216)) (q (w 0x29e05480a703d5 0x342085c0a10185 0x9720f5c0e100f2 0x312129c035005e) (w 0x4404340c5806a 0x8b2043c0ed01de 0x45c09a42558166 0x9760be811284b3))) (q (q (w 0xae60c0817d0485 0xb52099c0b30265 0x60412e416d82da 0xb560e880ac84bb) (w 0x7e2172c043042d 0x5c04c42e782de 0x81e0f3820685d3 0x21a172c04105c9)) (q (w 0x21e11b8221013e 0x6f204fc0750349 0x1e40564237833a 0x29611c80a485d7) (w 0x89e00082270089 0x55211cc07d0359 0x9c0524155802e 0x6400d8226814b)))))) (q (q (q (q (q (w 0xbbe0b3815e85db 0x82c0f480e503f1 0xbc60a7818681cb 0x33c07080dd00e5) (w 0x8240b880fa85e7 0x5fc12140fb8416 0x93c17941718306 0x43400a805082ff)) (q (w 0x146070807a802b 0x9ca03dc1af0395 0x51c11e40db81b6 0x4b60ab812c8307) (w 0x4b20dbc1e7036d 0x65415a8143028a 0x2b2096c1b10332 0x86414940ad846a))) (q (q (w 0x83c1034143851a 0x81e107822e8363 0x932104c21305cd 0x83c0db422f81be) (w 0x8d60e282a2836f 0x9fa0d5c07d0355 0x22c04b424d82d2 0x93e03782ea8117)) (q (w 0xb9e14981690515 0x962126c24d0509 0x19c00a42858282 0x19e0c58174802b) (w 0xa5a0a4c1490305 0x18c131417580ca 0x194030826a8307 0x8d611a82a684d7)))) (q (q (q (w 0x60a175c0650549 0x1240bc418380ca 0x37c12381f885e7 0x7260f481c881bf) (w 0x3f20f4c03f00b1 0xa411e40fd808e 0x8c02b414f829e 0x3c2011c02d006e)) (q (w 0x554062402d8206 0x9a60308268848f 0x72217ac1c503f9 0x59c12141c980e2) (w 0x6140cb424382ca 0xbe608b815e85ef 0xdc00180b50599 0xe02d80390046))) (q (q (w 0x442011c1030401 0x96c0d040038006 0x45c0ce82f902c6 0x7f40ab81e2806f) (w 0x9f201cc1030046 0xac01b40b58282 0xa2c104825e806f 0xac02d806500c6)) (q (w 0x29a0f1c0170192 0x16a053c1e305be 0x5c0c8828b00ca 0x81401b828e8323) (w 0xa4401581910512 0x29c0d6828d0416 0xde06580c90152 0xde01b80cb0131))))) (q (q (q (q (w 0x1aa053c2c50541 0x6fc077406b820a 0xdc06840a980ae 0x3260bd82da806f) (w 0x332065c1690329 0x83c0e44037806e 0x89c00681ce81df 0x22e00b808a820b)) (q (w 0xa92052c0af0149 0x80a057c29d05ae 0x56a049c1b10126 0xd413b4191822e) (w 0x72600b8096837f 0x6fa04fc1af013d 0x5740ad81d901a6 0x13e08e804e81a7))) (q (q (w 0x47608b819d05a1 0x2a2040c1e70101 0x18413340a981aa 0x16c00b807e80c3) (w 0x76610881e482b7 0x65c159816702e1 0x5fe0f5817e82e3 0x81c04080bb00e5)) (q (w 0x662040c20f0362 0x24c04040bb82d2 0x65c0e680228103 0x24e13581968047) (w 0xe20d8c1690431 0x44201cc22104ae 0x61416c82f7009e 0x6160a082f6809f)))) (q (q (q (w 0x4d20e6c0e3019d 0x4d616b814102b2 0x98a082c10500ad 0x77414841e380ca) (w 0x39c03f81fa83bb 0x2a6054811080ff 0x5c03a80eb00b9 0x1760418097012a)) (q (w 0x2f204ac1db0521 0xb2c148409783a2 0x39e1038290817b 0xa42056c1d10159) (w 0x74412740eb836e 0x2ae0558290836f 0x66a040c0810521 0x6740dd419b831e))) (q (q (w 0x7460b782528377 0xa2a04ac09b0129 0x77c04a41db80ca 0x51c0ab81d2812b) (w 0x63c0c4823a828f 0x1240c4817283a7 0xa411f814a8093 0x45c17c8161029a)) (q (w 0x16c02b800d0036 0x4440ab81328297 0x16a088c2f5058e 0x8cc114413385d2) (w 0x4a400980450246 0x65a0a6c1bb037a 0x3405241578276 0xb8c0e780c7018a))))))) (q (q (q (q (q (q (w 0x18e031825e814b 0x9c401a814b0519 0x7960c980650512 0x2a205dc0bb0539) (w 0x7a20f3c101007e 0xfc07880830392 0x4c40cc403f8202 0x49c0cb40f182be)) (q (w 0x90c03b813b022e 0x3c410e821f0462 0x15c02d80430036 0x7c404a80c28203) (w 0x59c0b28186812b 0x4c60cb82b3024e 0x4060208101018d 0x90a03ec07d0265))) (q (q (w 0x61e0028133824e 0x53e08d812b029d 0x58c078c0f100b5 0x42c08780ec8393) (w 0xd406340ed8142 0x1d413d810b8142 0x8e4138410f835a 0x8e4055410f821e)) (q (w 0x3ba087c10f03d3 0x43c15b8109011a 0x6b404482be81df 0x43c07781098352) (w 0x1bc10981b881df 0x63408481a9041a 0x3bc0bc8173008e 0x1ec147406f821e)))) (q (q (q (w 0x2340d4828b0512 0x43c037818f0326 0x4e2037c0ef052a 0xa2403dc193003e) (w 0x3be0c98138811b 0x76c0ec802d0529 0x74c030402d84f6 0xb6029802d03b6)) (q (w 0x1ac02b8021042d 0x41c01d817b009a 0xa54133817902e6 0x860ec81d3031e) (w 0x6ea026c107009d 0x3dc07d81dd0386 0x20c0b9817701ea 0x99c02682950192))) (q (q (w 0x814010828b051e 0x6c00c8083005a 0x136037808d051a 0x5940b3813b0479) (w 0x5ec0ca81970062 0x15c02682bb02ee 0xb4010828b01d2 0x23400d80190106)) (q (w 0x52c0978236809b 0x1540bb817b032e 0x84145804d0076 0x23401680190036) (w 0xa34102828f0106 0x154079402180de 0x1360ee814b0136 0xa4c06a81690285))))) (q (q (q (q (w 0x26c12f81cd019e 0x3cc0fa82710056 0x9ec04182e300ae 0x55c121404f80de) (w 0x1540bb82f902f6 0x4f410f804f0076 0xb400c801b009a 0x45c010827b0106)) (q (w 0xb6037828d011a 0x1260c7804902f1 0x86010802d0516 0xb60b9818b05e5) (w 0x8414682850119 0x124145804d80de 0xec0308058809f 0xa2c0e9818f02f2))) (q (q (w 0x860278021009a 0x342026c117026d 0x554063404f816e 0x97411640538142) (w 0x1be03282a080d7 0x662035c1e100d5 0xae4121815f0236 0x240d3408d8302)) (q (w 0x8ac04240b7800e 0x12c0a680450452 0x1160ce81d70052 0x2dc019826900b5) (w 0x6740eb802903fe 0x4641774045808a 0x410d8033052e 0x48c0bc8245031e)))) (q (q (q (w 0x1140dd81bd0252 0xa40ea81510076 0x6f2014c19d03ae 0xf2008c0110026) (w 0x92400080b704d2 0x4a40258123048a 0x20c0dd81bd029a 0xa404d802701fe)) (q (w 0x9f401d819d0022 0x4610580968003 0xa601881590009 0xf6050810105c5) (w 0x116145816b04bd 0x23a025c05300b5 0x15c02d803b002e 0xb2405f81f880a7))) (q (q (w 0x63c02240838416 0x64c13082d7008b 0x662042c1e304c6 0x340048195029e) (w 0x260ae805700b6 0x8e4150409782be 0x63c04b829705f2 0x2fe01780450326)) (q (w 0x3413a80d90005 0xbc02b805b012e 0xe02280bf031e 0x11617c8097052d) (w 0x11414c80f10541 0x57c004828a808b 0xdc03c8072817f 0x32604f822e80f3)))))) (q (q (q (q (q (w 0x4fc012824b0585 0x6540cc812702fa 0xc0c78182804b 0x164009804c8007) (w 0x4fc0c881490032 0x6540cc8033024e 0x212009c11705f2 0x6aa001c18f0006)) (q (w 0xc03e802b00a2 0x1460b48292809b 0x1f60e782c1048d 0x13602682bd00a2) (w 0x25c028c03504e1 0x1f413a40858472 0x13411c808500fb 0x3940458072809b))) (q (q (w 0x49416140858006 0x412045c26f05ca 0x31c05080a3030a 0x6bc045809900ea) (w 0x6c00b80570022 0x16c042829500b6 0x46001820b036a 0x1c03b821d0461)) (q (w 0x9f40508041018e 0x340cf801104e6 0x52008c05700b6 0xfc16d826502f6) (w 0x15c01d800304de 0x35c05182cc802b 0x1d400a80c5018e 0xc07280730132)))) (q (q (q (w 0x6c02b800d002e 0x72c141401580b6 0x1d404580c70142 0xa540d48099035e) (w 0xc10581b5002a 0x6c008801700ae 0x12c13e401180b6 0x1ca008c01104e6)) (q (w 0x4400ac083011e 0x15c02d803b002e 0x46001820b036a 0x9cc0a0818705b5) (w 0x440ac80350062 0xa2c0b1816502ce 0x2fc0c9804d0472 0x3b2008c23900a2))) (q (q (w 0x42026c03500ba 0x884121401183b6 0x1de01081c080bb 0x50408b8127001d) (w 0x6fc025400f85b6 0x3840db408384ee 0x27c06f40858006 0xc071820b03f6)) (q (w 0xac064804e8117 0x82c0458163008a 0x1e401080f8809f 0x5a414980e3038e) (w 0x5fc015804502c6 0xa02010c0030416 0x68c14d40798106 0x12e01a804a8107))))) (q (q (q (q (w 0x16c01d80170029 0x4c139401580ae 0x49c0a4408b806a 0xb6c08b801b02c2) (w 0x340b38169053a 0x20a047c05b00ae 0x1d40d78083822e 0x23c06f81fb009e)) (q (w 0xc105807301ba 0x13c039409982c6 0xa3404c815905ce 0x13e042801100ee) (w 0xa22039c2d70531 0x4402780730026 0x43416782d2809f 0x5ec13680ad035e))) (q (q (w 0xb6c01f80e303f6 0x82c14c82810556 0xb6a042c0710006 0x56404cc0290266) (w 0x5a4047829d0282 0x1d404181a4811f 0x38c0fd82d5035e 0x58c0b48085011e)) (q (w 0x1dc00880030416 0x44c12a407180e2 0x5140d882b5028e 0x1cc009829b033a) (w 0x20e0ca81990256 0x75416b819d0535 0x8940e681df0136 0xac04180af01c6)))) (q (q (q (w 0x82c038804500e6 0x13c001801100ee 0x14c0148170809f 0xa64039826d0282) (w 0x7ec0ac809e8053 0x23c0718015006e 0x14e001820b02c6 0xa402982d70511)) (q (w 0x84036808901fa 0x860c98011009e 0x3340fb80b905a9 0xa9403a81af01c6) (w 0x45c08e81a70342 0xa5a014c0030416 0xa6014804f8326 0xa9403a80e3006d))) (q (q (w 0x13c08b811d034e 0xa8c15080a70052 0x1dc00880030042 0xa604580448043) (w 0x48412c801b0479 0x5040078127027a 0x3e16d81170562 0x3c139804b04f9)) (q (w 0x1e4014816502ce 0xa60c980210022 0xa413a804b04fd 0x56c0f940298042) (w 0x82c0df82ab002a 0x5940b3800f0006 0x84014816302d2 0x22c03940378022)))))))) (q (q (q (q (q (q (w 0x41714053808a 0xdc14c829b04e6 0x8403b801100a6 0x1fa000c02901d2) (w 0xd40e78015002e 0x200ac0030416 0x58c00a40018326 0x45c152801785ba)) (q (w 0x1dc1518029023a 0x413a80110542 0x194000804f0042 0x252000c18f0516) (w 0x40c0884011806a 0xa600081e88043 0x5a4155814b0539 0x5a40394037808a))) (q (q (w 0x11601481930556 0x50401081e70261 0x45c1268169055e 0xb5c03b8001008a) (w 0x514035812c809f 0x2ec0b480cb056a 0x64c022804f053a 0x1160ed828b0002)) (q (w 0x940b6813b05e1 0xfc0cc819501a6 0x9bc15e8279022e 0xdc01a81bf04e6) (w 0x11401481930002 0x77201bc04500fa 0xb0401a80c30136 0x1bc08b82dd02d2)))) (q (q (q (w 0xdc175827102ea 0xa40c98001008a 0x840738294806f 0xa04154807302c6) (w 0xa403b81ed0326 0xc01b80e30002 0x7ec0b18024807f 0x69407581af052a)) (q (w 0x52c01580d100ea 0x38c105803f022e 0xdc01480010006 0xe14581930512) (w 0xa4001800103c9 0x9d401a814a804b 0xc01282a1052e 0x76c01481930002))) (q (q (w 0x9600080bc8007 0x6c15e81550149 0x3a4000805b01e2 0x940288003004a) (w 0x5a400840298006 0xa414e827301b6 0xc01281930002 0x6001802500fa)) (q (w 0x9c2008c1c90029 0x40018011004a 0x46001802500a2 0x58c01a8009002d) (w 0x64c0088273002a 0x260018001004a 0xd400a8163017d 0x94000800904ea))))) (q (q (q (q (w 0x60c781db0006 0xe09d8181032d 0x852004c0010059 0x90a008c0090002) (w 0x15c00d80b10006 0x17200ac05b01e2 0x4106401781ae 0xa60048090804b)) (q (w 0x30c02d802705d9 0xae0008178804f 0xa52016c00102e5 0x12400840378012) (w 0x9610780248023 0x65c0a98167001d 0x154054400f8332 0x561568103002a))) (q (q (w 0x3a009c2430025 0x16a007c281016a 0x9400a403f826a 0x5c40984025807e) (w 0x4a022c1170282 0x6410f80450006 0x45c09e803f0036 0x8e4008800f004a)) (q (w 0x4e0008066801f 0x4540d98145023d 0x60415c800b0486 0x88c009829f0046) (w 0xec0f782e50162 0x16c02c8033005e 0x21a005c27d0532 0x15400e808d016e)))) (q (q (q (w 0x8c05480430082 0x2c004829f0206 0x8e4007827d0532 0xc400282428017) (w 0x26416b4005824e 0xa0405a81170296 0x45c002814a801f 0x58c0bd8081002a)) (q (w 0xfc0a082d705b6 0x440058239001e 0x15a002c28b0512 0xd401e400b804e) (w 0xc00b800a801f 0x3c01a8287030a 0x72001c035012e 0x9f40858041000e))) (q (q (w 0x73c171800d0006 0xe004800504e2 0x9ea000c00105c1 0x13413d40078096) (w 0x841474007800e 0x44014800703da 0x902005c27b006e 0xa9c01c80d7013a)) (q (w 0x7b40058065046a 0x1c01480090022 0x360ec800984f6 0x84c03481890335) (w 0x744061400f82de 0x5ec059809d0336 0x71410082f50072 0x84c14a828f0206)))))) (q (q (q (w 0x1c060801103da 0x2c02f800904f6 0x9d2003c029001a 0xe03d80070006) (w 0xc002c07b0009 0xc00280aa8007 0x42000c0110002 0x76c0308063001e)) (q (w 0xe02380018002 0x24a000c1d30001 0xac016800302f6 0xa2414581410516) (w 0xa540bd82508007 0x40ec802d04ce 0x60018077051e 0x7c000400381de))) (w 0x6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577756 : (runProg 5 (evenMask 217) (s2577756,get4 s2577756 0) p2577756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h24 h32 h43 h55 h56 h59 h61 h79 h95 h97 h107 h109 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u72 := (R u97 (R Z3905 u8 8) 97)
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u87 := (R u97 (R Z4021 u23 23) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577756 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z3201 u61 61) u64 64) u190 190),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u82 Z1011 82),Z4059,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u32 Z1503 32),Z2343⟩,⟨⟨(R u1 Z408 1),Z3328,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1248,Z4135,Z1248,Z1248⟩,Z1868,(R (R (R Z2615 u55 55) u59 59) u179 179)⟩,⟨⟨(R u15 Z630 15),Z3639,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1341,(R u56 Z2019 56),(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125)⟩,⟨⟨(R u32 (R u15 Z780 15) 32),Z3928,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,Z1428,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z2978⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3227 u125 125),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1051 87),(R u97 Z4080 97),(R u87 Z1051 87),(R u87 Z1051 87)⟩,Z1533,(R u109 Z2359 109)⟩,⟨⟨(R u1 Z424 1),Z3446,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1274,Z4153,Z1274,Z1274⟩,(R u34 Z1911 34),(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z3670,(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,Z1370,(R u43 Z2080 43),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩,⟨⟨Z816,Z3949,Z816,Z816⟩,Z1447,(R u43 Z2229 43),Z3004⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u127 Z3293 127),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u82 Z1109 82),(R u97 Z4098 97),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R u127 Z2416 127)⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z3505,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,(R u18 Z1302 18),Z1965,(R u56 Z2652 56)⟩,⟨⟨Z721,Z3756,Z721,Z721⟩,(R (R Z1392 u95 95) u123 123),(R u34 Z2125 34),Z2912⟩,⟨⟨(R u82 Z910 82),(R u97 Z4037 97),(R u82 Z910 82),(R u82 Z910 82)⟩,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u109 Z2306 109),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u15 Z315 15),Z3318,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z4108,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119)⟩,(R u43 Z1766 43),(R (R (R Z2460 u47 47) u64 64) u176 176)⟩,⟨⟨(R Z590 u140 140),Z3560,(R Z590 u140 140),(R Z590 u140 140)⟩,(R u82 Z1323 82),(R (R (R Z2010 u99 99) u101 101) u119 119),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z3854,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,(R u32 Z1400 32),(R u43 Z2179 43),(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125)⟩,⟨⟨(R u87 Z948 87),Z4048,(R u87 Z948 87),(R u87 Z948 87)⟩,(R (R Z1495 u95 95) u125 125),(R (R u109 (R (R Z2328 u101 101) u105 105) 109) u125 125),(R Z3120 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3224 u125 125),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,Z4060,Z1023,Z1023⟩,(R u32 Z1504 32),Z2344⟩,⟨⟨(R u1 Z411 1),Z3351,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1251,Z4136,Z1251,Z1251⟩,(R (R Z1874 u33 33) u45 45),(R (R (R Z2616 u55 55) u59 59) u179 179)⟩,⟨⟨(R u15 Z632 15),Z3641,(R u15 Z632 15),(R u15 Z632 15)⟩,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u56 Z2025 56),Z2753⟩,⟨⟨(R u32 (R u15 Z783 15) 32),Z3931,(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,Z1430,Z2223,(R Z2989 u50 50)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u20 20),(R u127 Z3251 127),(R (R (R Z162 u2 2) u8 8) u20 20),(R (R (R Z162 u2 2) u8 8) u20 20)⟩,⟨(R u87 Z1053 87),(R u97 Z4086 97),(R u87 Z1053 87),(R u87 Z1053 87)⟩,Z1534,(R u109 Z2365 109)⟩,⟨⟨Z512,Z3488,Z512,Z512⟩,⟨(R (R Z1282 u73 73) u81 81),Z4156,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,(R u34 Z1916 34),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z671,Z3697,Z671,Z671⟩,Z1381,(R (R Z2089 u33 33) u45 45),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩,⟨⟨(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),Z3952,(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50),(R (R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u22 22) u50 50)⟩,Z1464,(R u43 Z2230 43),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u127 Z3296 127),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u82 Z1120 82),(R u97 Z4100 97),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 (R u109 Z2422 109) 127)⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z3522,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,(R u18 Z1303 18),(R (R (R Z1979 u47 47) u55 55) u167 167),(R u56 Z2653 56)⟩,⟨⟨(R u15 Z726 15),Z3823,(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R Z1393 u95 95) u123 123),(R u34 Z2128 34),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z4038,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R u109 (R (R Z2323 u101 101) u105 105) 109) u125 125),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u15 Z318 15),Z3321,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,Z4109,Z1235,Z1235⟩,(R u34 Z1800 34),Z2484⟩,⟨⟨Z618,Z3613,Z618,Z618⟩,(R u82 Z1325 82),Z2013,(R (R (R Z2722 u55 55) u61 61) u181 181)⟩,⟨⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z3866,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,(R u32 Z1401 32),(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),(R (R (R Z2961 u105 105) u123 123) u125 125)⟩,⟨⟨Z952,(R u97 Z4052 97),Z952,Z952⟩,(R (R Z1496 u95 95) u125 125),Z2329,(R Z3122 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3225 u125 125),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1044 u17 17) u22 22) u23 23),Z4063,(R (R (R Z1044 u17 17) u22 22) u23 23),(R (R (R Z1044 u17 17) u22 22) u23 23)⟩,(R u32 Z1513 32),Z2345⟩,⟨⟨(R u1 Z421 1),Z3385,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1260 u17 17),Z4139,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R (R Z1877 u33 33) u45 45),(R (R (R Z2619 u55 55) u59 59) u179 179)⟩,⟨⟨(R Z643 u45 45),Z3665,(R Z643 u45 45),(R Z643 u45 45)⟩,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u56 Z2028 56),(R u56 Z2755 56)⟩,⟨⟨(R u32 (R u15 Z787 15) 32),Z3944,(R u32 (R u15 Z787 15) 32),(R u32 (R u15 Z787 15) 32)⟩,Z1436,(R u43 Z2224 43),(R Z2990 u50 50)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u87 Z1064 87),(R u97 Z4092 97),(R u87 Z1064 87),(R u87 Z1064 87)⟩,Z1546,(R (R Z2381 u102 102) u106 106)⟩,⟨⟨(R u15 Z513 15),Z3495,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1286 u73 73) u81 81),Z4157,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,(R u34 Z1918 34),(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123)⟩,⟨⟨(R Z694 u142 142),Z3706,(R Z694 u142 142),(R Z694 u142 142)⟩,(R (R Z1389 u95 95) u123 123),(R u34 Z2119 34),(R u56 (R u24 Z2875 24) 56)⟩,⟨⟨(R u82 Z906 82),Z3955,(R u82 Z906 82),(R u82 Z906 82)⟩,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2240,Z3071⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z3316 u96 96) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R u97 Z4102 97),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119)⟩,(R u43 Z1754 43),(R (R (R Z2458 u47 47) u64 64) u176 176)⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z3524,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,(R u18 Z1305 18),(R (R (R Z1983 u47 47) u55 55) u167 167),Z2682⟩,⟨⟨(R u15 Z735 15),Z3848,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1394,(R u34 Z2132 34),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨Z917,Z4041,Z917,Z917⟩,Z1481,(R (R u109 (R Z2325 u105 105) 109) u125 125),(R Z3118 u123 123)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),Z3325,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1236,Z4112,Z1236,Z1236⟩,(R u34 Z1810 34),Z2499⟩,⟨⟨(R u15 Z620 15),Z3632,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u82 Z1329 82),(R u56 Z2014 56),(R (R (R Z2726 u55 55) u61 61) u181 181)⟩,⟨⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z3923,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,Z1423,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125)⟩,⟨⟨(R u87 Z961 87),Z4053,(R u87 Z961 87),(R u87 Z961 87)⟩,(R (R Z1497 u95 95) u125 125),Z2341,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3226 u125 125),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1046 u17 17) u22 22) u23 23),Z4064,(R (R (R Z1046 u17 17) u22 22) u23 23),(R (R (R Z1046 u17 17) u22 22) u23 23)⟩,(R u32 Z1516 32),(R Z2354 u45 45)⟩,⟨⟨(R u1 Z423 1),Z3445,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1262,Z4140,Z1262,Z1262⟩,(R u34 Z1910 34),(R (R (R Z2620 u55 55) u59 59) u179 179)⟩,⟨⟨(R u109 Z654 109),Z3666,(R u109 Z654 109),(R u109 Z654 109)⟩,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u43 Z2067 43),(R u56 Z2767 56)⟩,⟨⟨(R u72 Z814 72),(R u97 Z3948 97),(R u72 Z814 72),(R u72 Z814 72)⟩,Z1440,(R u43 Z2228 43),Z2992⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u127 Z3291 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u82 Z1107 82),(R u97 Z4094 97),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R u32 Z1618 32),(R u127 (R u109 Z2411 109) 127)⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z3496,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u18 Z1290 18),Z4160,(R u18 Z1290 18),(R u18 Z1290 18)⟩,Z1962,Z2647⟩,⟨⟨(R Z695 u142 142),Z3745,(R Z695 u142 142),(R Z695 u142 142)⟩,(R (R Z1390 u95 95) u123 123),(R u34 Z2122 34),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184)⟩,⟨⟨(R u82 Z907 82),Z4034,(R u82 Z907 82),(R u82 Z907 82)⟩,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2268,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨Z300,Z3317,Z300,Z300⟩,⟨(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z4105,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119)⟩,(R u43 Z1763 43),(R (R (R Z2459 u47 47) u64 64) u176 176)⟩,⟨⟨(R Z588 u140 140),Z3525,(R Z588 u140 140),(R Z588 u140 140)⟩,(R u82 Z1316 82),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z3849,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,(R u32 Z1395 32),(R u34 Z2134 34),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨⟨(R (R (R Z940 u17 17) u20 20) u23 23),Z4044,(R (R (R Z940 u17 17) u20 20) u23 23),(R (R (R Z940 u17 17) u20 20) u23 23)⟩,Z1490,(R (R u109 (R (R Z2327 u101 101) u105 105) 109) u125 125),(R Z3119 u123 123)⟩⟩,⟨⟨⟨(R u87 (R u72 Z336 72) 87),Z3327,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1242,Z4113,Z1242,Z1242⟩,(R Z1824 u164 164),Z2594⟩,⟨⟨(R u15 Z621 15),Z3635,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u82 Z1332 82),Z2016,(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125)⟩,⟨⟨Z777,(R u97 Z3927 97),Z777,Z777⟩,Z1424,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z2965⟩,⟨⟨(R u82 Z1000 82),Z4056,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R (R Z1499 u95 95) u125 125),Z2342,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577756 ok2577756)
