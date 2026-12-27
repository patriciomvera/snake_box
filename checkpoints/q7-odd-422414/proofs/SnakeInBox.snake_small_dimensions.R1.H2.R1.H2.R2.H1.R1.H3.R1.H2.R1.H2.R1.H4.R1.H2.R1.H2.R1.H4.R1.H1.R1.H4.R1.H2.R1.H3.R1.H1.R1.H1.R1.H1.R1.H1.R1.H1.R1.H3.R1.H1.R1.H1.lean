import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2439738 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 131957099724906) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 136903762043093) (lf 3359031)) (node (lf 44533509398537) (lf 101717107875993) (lf 8265136760400524181660) (lf 3506553)) (node (lf 7969822190145161560200) (lf 1745097) (lf 132507057873101) (lf 1425438)) (node (lf 53330676293649) (lf 132505178579089) (lf 66528305946681) (lf 138550948364346))) (node (node (lf 9597689991) (lf 96218677297294) (lf 1794139) (lf 3547567)) (node (lf 12013707411) (lf 1414162721943142426) (lf 123710025179297) (lf 102264245534736)) (node (lf 120409073885339) (lf 5436416009) (lf 1974385) (lf 12214255651)) (node (lf 417827) (lf 133605361361107) (lf 1711436585662906428) (lf 16241279043))) (node (node (lf 1006739467) (lf 7852171315) (lf 999919527894007962) (lf 3539287)) (node (lf 17044108140563) (lf 68723839311901) (lf 1876195) (lf 102264782405656)) (node (lf 121508719763613) (lf 5436448843) (lf 135806129692899) (lf 16241279011)) (node (lf 96218610196615) (lf 14564368595) (lf 3285391) (lf 128657222615126))) (node (node (lf 95118293049483) (lf 1107986675685179542) (lf 123709890977997) (lf 3211625)) (node (lf 118209782145159) (lf 35738222010417) (lf 132506789159081) (lf 100066027552796)) (node (lf 53328528793629) (lf 5436465167) (lf 139104933028083) (lf 15369420854)) (node (lf 15637881001) (lf 9076798002144061571270) (lf 3391773) (lf 131956428636256)))) (node (node (node (node (lf 1204363) (lf 136355548954736) (lf 1204363) (lf 1204363)) (lf 7315365933) (lf 123709622509721) (lf 3522871)) (node (lf 936836693155233928) (lf 136902151184553) (lf 15101321435) (lf 3375485)) (node (lf 50029725442067) (lf 1876181) (lf 130307900154029) (lf 639006)) (node (lf 106113677893777) (lf 132506252353681) (lf 1693419987324829752) (lf 123158187999296))) (node (node (lf 11208351879) (lf 63225878454323) (lf 1558295504352788506) (lf 3342661)) (node (lf 14161207443) (lf 103366643826858) (lf 1013431976714764448) (lf 123154966773776)) (node (lf 981870491076804746) (lf 13490512009) (lf 132507057856721) (lf 12886237248)) (node (lf 1466531) (lf 133605361344659) (lf 139104127525053) (lf 827470))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 68725987057755) (lf 3490139)) (node (lf 30238650327059) (lf 103916399599773) (lf 7047274595) (lf 117657945423896)) (node (lf 8117414157133615939732) (lf 5436448781) (lf 135805995344083) (lf 12886327360)) (node (lf 819747502366670982) (lf 14832836821) (lf 3449251) (lf 123159932829786))) (node (node (lf 1171471) (lf 35737953558569) (lf 121510733455517) (lf 3285391)) (node (lf 963870385950048390) (lf 106115557171361) (lf 59930565173323) (lf 117658213859356)) (node (lf 35736342749201) (lf 12322785372643846045710) (lf 1135043461982863588) (lf 136351656640566)) (node (lf 102816082665643) (lf 9076798002144061472918) (lf 3440927) (lf 1876070)))) (node (node (node (lf 1105927) (lf 15906218155) (lf 123709622493337) (lf 3506491)) (node (lf 1812111379) (lf 1116998273120780456) (lf 1843297) (lf 3506557)) (node (lf 32437673615371) (lf 56630687899719) (lf 9298226494919463764140) (lf 1875998)) (node (lf 123705863905425) (lf 1728595) (lf 1121531563521933496) (lf 131954281152576))) (node (node (lf 7305658333200028598407) (lf 102816619585683) (lf 122610245066955) (lf 3342667)) (node (lf 7748434236364146507923) (lf 1548349) (lf 63229100089443) (lf 131951059927056)) (node (lf 1286173) (lf 15638143177) (lf 16175136976) (lf 14362632278)) (node (lf 1384611) (lf 1089990970954113170) (lf 139104060407996) (lf 16107044942))) (node (node (lf 11476770955) (lf 101717107957927) (lf 68725987057749) (lf 3375457)) (node (lf 47832447049751) (lf 139101174472877) (lf 6913024071) (lf 15369175064)) (node (lf 1288047087694594070) (lf 14832738507) (lf 1108019665061036210) (lf 1425510)) (node (lf 3825606697) (lf 16443416725) (lf 3260681) (lf 128657491050586))) (node (node (lf 9961593089371192508422) (lf 35737953542169) (lf 139103322218709) (lf 3506547)) (node (lf 84628054252200188107210760) (lf 12953518240) (lf 129758144512202) (lf 10469818396)) (node (lf 35736342732825) (lf 62128917192783) (lf 16712130803) (lf 119859250413626)) (node (lf 129205167055019) (lf 48934106603545) (lf 3227941) (lf 16242221170)))) (node (node (node (lf 1543626759) (lf 1062952877763674252) (lf 136904298930329) (lf 3408193)) (node (lf 5570224147) (lf 33539064487979) (lf 1585320401054597152) (lf 85771570872336)) (node (lf 102814874558611) (lf 13423403142) (lf 925775) (lf 16241279006)) (node (lf 1008894837687255184) (lf 63227757748243) (lf 2072701) (lf 639043))) (node (node (lf 110511187435657) (lf 837769598262853778) (lf 999920078253867210) (lf 3359063)) (node (lf 117108525703317) (lf 68723839311931) (lf 827491) (lf 10200793112)) (node (lf 85837127663781805736280076) (lf 129207314784459) (lf 1666395641519816786) (lf 835619)) (node (lf 1876141) (lf 6241853525) (lf 3162371) (lf 119861129461846))) (node (node (lf 11476885643) (lf 100617327796375) (lf 68725987057693) (lf 3514795)) (node (lf 100615582834823) (lf 1135012671898730668) (lf 66527500754985) (lf 136349643374616)) (node (lf 1318945) (lf 14027432077) (lf 68727597867123) (lf 12214452278)) (node (lf 12416524455) (lf 1540279456911474710) (lf 3490073) (lf 138553095848026))) (node (node (lf 95667176464522) (lf 66524816023577) (lf 139103322218653) (lf 3375481)) (node (lf 7969714099905612644488) (lf 811075) (lf 129207784521898) (lf 136349911810076)) (node (lf 53330676293661) (lf 53331750363153) (lf 16577880247) (lf 12483084346)) (node (lf 8633913990596238000266) (lf 66526426882073) (lf 3244331) (lf 16107044966))))) (node (node (node (node (node (lf 1138823) (lf 133056611369066) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 119311441764505) (lf 3408183)) (node (lf 114909770817679) (lf 136901614297257) (lf 9298167940976811344028) (lf 3539321)) (node (lf 1269787) (lf 1876169) (lf 132507057873069) (lf 12214255646)) (node (lf 88521223381137) (lf 132506252353737) (lf 1693419988130267224) (lf 12885540928))) (node (node (lf 11208302727) (lf 35737416605713) (lf 1558296054712647754) (lf 3178821)) (node (lf 14161191059) (lf 103916399648939) (lf 123710025113761) (lf 105562780467216)) (node (lf 120409073868947) (lf 7047159881) (lf 7584161873) (lf 12215148598)) (node (lf 811043) (lf 120410819158163) (lf 1711436585126035516) (lf 14362001486))) (node (node (lf 1812062219) (lf 4094107701) (lf 1810525) (lf 3359067)) (node (lf 30238650343447) (lf 106115557187757) (lf 1908965) (lf 105563317338136)) (node (lf 121508719730837) (lf 6241755211) (lf 135806129692883) (lf 16241680498)) (node (lf 100616656707719) (lf 14832804051) (lf 3293443) (lf 131955757547606))) (node (node (lf 95118293082253) (lf 1107986125593821334) (lf 139103322218715) (lf 3309929)) (node (lf 963853893275631750) (lf 1441187618913452064) (lf 1080992018976014504) (lf 102265050841116)) (node (lf 18144022437905) (lf 5302214727) (lf 136905641320661) (lf 12214648886)) (node (lf 15637749897) (lf 8191327264458147414166) (lf 3490077) (lf 136354475212896)))) (node (node (node (node (lf 1335435) (lf 138554572243056) (lf 1335435) (lf 1335435)) (lf 7315234829) (lf 136903762043081) (lf 3359035)) (node (lf 936836693155217544) (lf 136902151184537) (lf 15101321431) (lf 3391869)) (node (lf 50029725442059) (lf 125358554317000) (lf 139104396091597) (lf 14362001438)) (node (lf 123705863938193) (lf 1080987069898653896) (lf 136905641238745) (lf 15369502784))) (node (node (lf 13355835527) (lf 63225878470707) (lf 122610379350227) (lf 3162439)) (node (lf 12013756563) (lf 103366643826842) (lf 1013431976714698912) (lf 15369109520)) (node (lf 981886983818403986) (lf 14564335817) (lf 132506990739664) (lf 639011)) (node (lf 1859747) (lf 981902380739747986) (lf 139104597410012) (lf 1876046))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 53332555816989) (lf 3539291)) (node (lf 47830836371475) (lf 139100906021037) (lf 7047274567) (lf 119856968712216)) (node (lf 8117414157133615939724) (lf 7315628109) (lf 135805995344051) (lf 1425486)) (node (lf 1384489) (lf 16443449557) (lf 3514795) (lf 14630559834))) (node (node (lf 17043571204107) (lf 35737953558553) (lf 139103053766861) (lf 3359091)) (node (lf 1253401) (lf 12953551032) (lf 7181459499) (lf 119857237147676)) (node (lf 53328528793617) (lf 1712209) (lf 1117027414004498644) (lf 105565599039546)) (node (lf 129204361732267) (lf 9076798001593970114710) (lf 3490079) (lf 15704342629)))) (node (node (node (lf 1006706695) (lf 12684992653) (lf 136903762026649) (lf 3522875)) (node (lf 5570207763) (lf 1116994424628641944) (lf 53332555800657) (lf 3539325)) (node (lf 50029859659787) (lf 56630687948871) (lf 9298240007367613317292) (lf 835614)) (node (lf 123708011454617) (lf 63228026200147) (lf 1121531563521802424) (lf 133053792796736))) (node (node (lf 9740205152083120300038) (lf 133603213631667) (lf 122610245066907) (lf 3359055)) (node (lf 46731190542357) (lf 35738222026805) (lf 106993846205060452603936802) (lf 136349106503696)) (node (lf 51129237069845) (lf 14564270217) (lf 132506990739664) (lf 14630469667)) (node (lf 1417379) (lf 1744981) (lf 1139544861982818492) (lf 16241279054))) (node (node (lf 10403045515) (lf 101717107957911) (lf 53332555767837) (lf 3408225)) (node (lf 84022336846697872777953286) (lf 139101174472861) (lf 6912794663) (lf 10201382936)) (node (lf 1288047087694594062) (lf 15906480331) (lf 1108019665060905138) (lf 16107552880)) (node (lf 3288670217) (lf 9003002018649834406036) (lf 3244303) (lf 131956025983066))) (node (node (lf 96216999387275) (lf 66524816023605) (lf 123709890928797) (lf 3539315)) (node (lf 119309428007061) (lf 581699) (lf 129758144512170) (lf 128653330300956)) (node (lf 53328528777241) (lf 53331750412305) (lf 16712130775) (lf 123157785346106)) (node (lf 129204361715851) (lf 66526963769431) (lf 3260709) (lf 16644874360)))) (node (node (node (lf 4764852231) (lf 11745444006) (lf 136903761928345) (lf 3440961)) (node (lf 5570256915) (lf 1414163272303001642) (lf 123710025212121) (lf 9663922192)) (node (lf 120407060603027) (lf 1646665) (lf 876647) (lf 16643981342)) (node (lf 1008911880453062800) (lf 102158438020455122562727954) (lf 68727329235005) (lf 14362001475))) (node (node (lf 110512261243017) (lf 1089973376620322978) (lf 999920078253867162) (lf 3408215)) (node (lf 116558434312338) (lf 68723570860061) (lf 860261) (lf 10200834072)) (node (lf 103914654638235) (lf 129207314768011) (lf 1666395641519816754) (lf 1335398)) (node (lf 125355869667490) (lf 7852466261) (lf 3187075) (lf 123159664394326))) (node (node (lf 13624369291) (lf 828762948696850582) (lf 105180088500219139439820828) (lf 3539297)) (node (lf 118207768879239) (lf 1135011022429847708) (lf 108807456308923179341512744) (lf 138548666662936)) (node (lf 18144022470681) (lf 15906611405) (lf 68727597867093) (lf 117659958689846)) (node (lf 11342766217) (lf 1540279456911376406) (lf 3522841) (lf 15369764960))) (node (node (lf 95667176464518) (lf 106115288719529) (lf 139103053717661) (lf 3408249)) (node (lf 7969822190145161576596) (lf 630857) (lf 1941613) (lf 138548935098396)) (node (lf 35736342700049) (lf 62128917192721) (lf 16577650871) (lf 128655343566906)) (node (lf 1417261) (lf 66526963769417) (lf 3326251) (lf 16241279078))))) (node (node (node (node (node (lf 1204359) (lf 136355146301546) (lf 1204359) (lf 1204359)) (lf 3288702989) (lf 123709622509769) (lf 3424567)) (node (lf 720655664502898824) (lf 136901614297241) (lf 9298167940976811278492) (lf 3187075)) (node (lf 32437673631771) (lf 1745101) (lf 139104127639757) (lf 12482723870)) (node (lf 106113677893785) (lf 123709085524113) (lf 1693419988130267192) (lf 117660629778496))) (node (node (lf 13355786375) (lf 35737416572945) (lf 1558296054712647706) (lf 3227973)) (node (lf 10403111059) (lf 103916399648923) (lf 123709622460577) (lf 9664315408)) (node (lf 120409073868939) (lf 14027399367) (lf 7584161841) (lf 12482723875)) (node (lf 1368227) (lf 133605361377491) (lf 139104664527037) (lf 14630469710))) (node (node (lf 2885804043) (lf 4094074901) (lf 53332555817045) (lf 3391835)) (node (lf 47830836387863) (lf 106115557187741) (lf 1941733) (lf 10201096216)) (node (lf 6936696433977169445004) (lf 7315497035) (lf 134706483716307) (lf 16644333688)) (node (lf 100617059360903) (lf 16443416787) (lf 3326211) (lf 136353804124246))) (node (node (lf 112710479126669) (lf 1515577) (lf 123709890977949) (lf 3244397)) (node (lf 963870386017198226) (lf 1441187618913386528) (lf 1117020815994978472) (lf 105563585773596)) (node (lf 35736342749209) (lf 5302214671) (lf 139104664576213) (lf 128655075131446)) (node (lf 1400875) (lf 9076798002144061571222) (lf 3359007) (lf 138553498501216)))) (node (node (node (node (lf 1335443) (lf 138554706460786) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 119311441666201) (lf 3391803)) (node (lf 1204243) (lf 136901614182553) (lf 14967070935) (lf 3416479)) (node (lf 50031738724379) (lf 47834058006599) (lf 139104396091565) (lf 14630469662)) (node (lf 123708011454621) (lf 1008921229187940496) (lf 136905641238713) (lf 12885737536))) (node (node (lf 11208417415) (lf 92487031301390908245950482) (lf 121510733439179) (lf 3342663)) (node (lf 14161240211) (lf 103366643761306) (lf 1013431976446263456) (lf 9664512016)) (node (lf 981886983818403978) (lf 15638077641) (lf 16175169768) (lf 1335374)) (node (lf 434221) (lf 1089988771796639890) (lf 139104597409980) (lf 835662))) (node (node (lf 5033517067) (lf 1396146674501730326) (lf 68725718605901) (lf 3244381)) (node (lf 30238650327047) (lf 139100906021021) (lf 7047274535) (lf 123155503644696)) (node (lf 8117414157133615890572) (lf 7315496973) (lf 133605898215603) (lf 14631157850)) (node (lf 3288670247) (lf 16443482325) (lf 3547567) (lf 15369715802))) (node (node (lf 43432789811215) (lf 66524816023607) (lf 121510733389981) (lf 3391859)) (node (lf 48932092911641) (lf 106115490054304) (lf 130307900334251) (lf 123155772080156)) (node (lf 53330676293663) (lf 53331750412365) (lf 1135041812513980628) (lf 12482887738)) (node (lf 129205167038635) (lf 1777753) (lf 3522847) (lf 15705350250)))) (node (node (node (lf 2617319431) (lf 15906349229) (lf 136904298930377) (lf 3350935)) (node (lf 1812127763) (lf 1116998273120665752) (lf 1585320401323098144) (lf 3383707)) (node (lf 50031738740763) (lf 98531217785703672605851654) (lf 925803) (lf 15704342558)) (node (lf 123708011454609) (lf 63228026216531) (lf 1121531562716496056) (lf 136352327729216))) (node (node (lf 84122371432583) (lf 133602945163411) (lf 122610245001371) (lf 3162451)) (node (lf 10182981059645553156114) (lf 35738222026797) (lf 128658163130530) (lf 138548129792016)) (node (lf 85835946946058649289785356) (lf 1663051) (lf 1990771) (lf 14631067738)) (node (lf 1417385) (lf 6241820755) (lf 2023647) (lf 16643981390))) (node (node (lf 11476787339) (lf 135802102669491) (lf 68725987057741) (lf 3440993)) (node (lf 100615582834835) (lf 139100905906333) (lf 1908841) (lf 128653061865496)) (node (lf 1288047087694561294) (lf 14832771277) (lf 1108019114164240562) (lf 102266795671606)) (node (lf 7046832169) (lf 1761367) (lf 3277077) (lf 133055537627226))) (node (node (lf 96216999387271) (lf 35737953443865) (lf 139103322218701) (lf 3309941)) (node (lf 119309428007049) (lf 614467) (lf 129758144315562) (lf 131951865233436)) (node (lf 35736342732817) (lf 62127843434513) (lf 16712130743) (lf 12483076154)) (node (lf 129205167022219) (lf 53332287348761) (lf 3309861) (lf 16913309820)))) (node (node (node (lf 4764917767) (lf 11745443982) (lf 9150593986187843240136) (lf 3506497)) (node (lf 10134659219) (lf 1414163272303001626) (lf 123710025212113) (lf 10939924496)) (node (lf 102814874558603) (lf 5436416071) (lf 876623) (lf 16912449566)) (node (lf 319523) (lf 120410953392339) (lf 1711436585663037532) (lf 835651))) (node (node (lf 900812294115631238) (lf 1089971177395601554) (lf 999920078253801626) (lf 3424599)) (node (lf 116558702747794) (lf 68723839311925) (lf 893029) (lf 10939990040)) (node (lf 121506840682651) (lf 119860459298954) (lf 1666395641519685682) (lf 15704342563)) (node (lf 1368103) (lf 6241820693) (lf 3227907) (lf 14362124374))) (node (node (lf 13624500363) (lf 1107986675685277862) (lf 105181121531399715324264476) (lf 3195235)) (node (lf 118209782161559) (lf 1135012671898615964) (lf 136905372803273) (lf 10469228572)) (node (lf 18144022470673) (lf 5436465227) (lf 68727597867061) (lf 119858981978166)) (node (lf 15637749927) (lf 1540278906820018198) (lf 3244315) (lf 15033221216))) (node (node (lf 44533509398543) (lf 106115288719513) (lf 139103053652125) (lf 3424633)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 286750)) (node (lf 53328528744465) (lf 132506252353741) (lf 1117028513516011702) (lf 133053390143546)) (node (lf 3288703019) (lf 66526963769369) (lf 3162419) (lf 16643981414))))) (node (node (node (node (node (lf 1335431) (lf 138554169589866) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 136904298930391) (lf 3506487)) (node (lf 936836693155233932) (lf 106115288604825) (lf 9298154428528259072156) (lf 3219847)) (node (lf 50029859676187) (lf 1876173) (lf 139104127639725) (lf 12885426206)) (node (lf 123705863938201) (lf 132505178546321) (lf 1693419988130136120) (lf 119859653066816))) (node (node (lf 10134610055) (lf 1466419) (lf 1558296054712582170) (lf 3293509)) (node (lf 12013723795) (lf 103916399583387) (lf 1013431976714764496) (lf 119856431841296)) (node (lf 837755303000948874) (lf 14564270279) (lf 7583965233) (lf 12483584058)) (node (lf 1400995) (lf 120410953375891) (lf 139104664395965) (lf 15033172046))) (node (node (lf 5033287691) (lf 1499191) (lf 53332555817037) (lf 3440987)) (node (lf 47832447000599) (lf 139101174472891) (lf 2007269) (lf 10201186328)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 134706483716275) (lf 16912769148)) (node (lf 783718705347707014) (lf 14295916693) (lf 3350935) (lf 138552827412566))) (node (node (lf 918828891648401546) (lf 35737953558581) (lf 139103053766869) (lf 3309933)) (node (lf 963870386017198214) (lf 1441187618644951072) (lf 1925227) (lf 10469621788)) (node (lf 53328528793625) (lf 5302181903) (lf 139104933028053) (lf 131953610063926)) (node (lf 10994736873683535806474) (lf 9076770979996205891734) (lf 3408159) (lf 835685)))) (node (node (node (node (lf 89070240874630) (lf 138555109113976) (lf 89070240874630) (lf 89070240874630)) (lf 11611234445) (lf 136904298930389) (lf 3440955)) (node (lf 1543675923) (lf 864792845495894168) (lf 123160269373654) (lf 3441021)) (node (lf 32437673615379) (lf 43435608825863) (lf 132507057627309) (lf 15033171998)) (node (lf 106113677861009) (lf 1080978823225868432) (lf 1121531563521933528) (lf 128655746220096))) (node (node (lf 13355901063) (lf 92487031319405306755432466) (lf 121510733373595) (lf 3162443)) (node (lf 14161436819) (lf 102816283967642) (lf 1013430876934635680) (lf 128652524994576)) (node (lf 981886983751221386) (lf 14027399305) (lf 16175169744) (lf 14362001443)) (node (lf 10773348927599370633250) (lf 1089990970819895442) (lf 139104597278908) (lf 15704342606))) (node (node (lf 10403029131) (lf 1396146124410372118) (lf 68725718605853) (lf 3318163)) (node (lf 47830836371463) (lf 106115557073053) (lf 57731273252903) (lf 10201374744)) (node (lf 10551681742394114621454) (lf 14027432139) (lf 1108019665061036242) (lf 1876142)) (node (lf 3825541159) (lf 14832803989) (lf 3383707) (lf 14630568026))) (node (node (lf 43432789794823) (lf 66524279136281) (lf 139103053766813) (lf 3424627)) (node (lf 84628054252200188107210772) (lf 12953551008) (lf 130307900137643) (lf 15369207836)) (node (lf 18143888220177) (lf 53331750412361) (lf 1135043461982748884) (lf 117660227125306)) (node (lf 102816082649227) (lf 53332287348821) (lf 3178789) (lf 16108003440)))) (node (node (node (lf 4764803079) (lf 15906218125) (lf 123709622395033) (lf 3375425)) (node (lf 3422740499) (lf 1531963) (lf 1585320401323032608) (lf 83572547584016)) (node (lf 85232590957988797898440714) (lf 14362935495) (lf 925799) (lf 16107044894)) (node (lf 864779649611399312) (lf 50033618214931) (lf 1121530463204868280) (lf 138551351017536))) (node (node (lf 92919001391241) (lf 133603213598867) (lf 120410684874907) (lf 3342675)) (node (lf 86321931657363) (lf 35738222026781) (lf 133056209641634) (lf 85772107743256)) (node (lf 85837127663781805736280084) (lf 99740291179273090748661770) (lf 64329148424243) (lf 15033720928)) (node (lf 1876137) (lf 7852433491) (lf 2015454) (lf 16912449614))) (node (node (lf 13624270987) (lf 135802102669479) (lf 53332555702301) (lf 3490145)) (node (lf 118207768879251) (lf 864795044787617948) (lf 66527500755017) (lf 131951596797976)) (node (lf 1288046537603203086) (lf 15906513101) (lf 2007157) (lf 105565330604086)) (node (lf 7046897705) (lf 1540279456911474758) (lf 3277079) (lf 136354072559706))) (node (node (lf 79174434898054) (lf 66524816023593) (lf 123709890863261) (lf 3252619)) (node (lf 6789122479188201341064) (lf 680003) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 53328528777233) (lf 53331750395921) (lf 16577880279) (lf 15369453626)) (node (lf 6862972516324592599178) (lf 48934106505241) (lf 3326245) (lf 15704342630)))) (node (node (node (lf 4765048839) (lf 11745411214) (lf 8265118743802991411352) (lf 3522881)) (node (lf 10403094675) (lf 1414163272302936090) (lf 123710025179345) (lf 100065222246416)) (node (lf 120407060603019) (lf 5973352521) (lf 843855) (lf 1425571)) (node (lf 352291) (lf 133605092925651) (lf 1711436585663037500) (lf 15704342595))) (node (node (lf 1138699) (lf 1089973376418857106) (lf 990912328639266970) (lf 3490135)) (node (lf 1237015) (lf 68723839311917) (lf 958565) (lf 100065759117336)) (node (lf 103914386186389) (lf 128656552321162) (lf 1666395090623021106) (lf 15704809578)) (node (lf 100617059377319) (lf 7852433429) (lf 3260675) (lf 14362132566))) (node (node (lf 86321394720907) (lf 1107986675685277846) (lf 123709890978005) (lf 3309923)) (node (lf 118209782145171) (lf 1581121) (lf 136905372803241) (lf 10940022812)) (node (lf 35736342749213) (lf 5436465223) (lf 112434528969722038816768052) (lf 123157516910646)) (node (lf 12416524425) (lf 122610110882003) (lf 3375389) (lf 128657893703776))) (node (node (lf 44533509398541) (lf 136902151184567) (lf 9298167940976811344076) (lf 3449251)) (node (lf 7969822190145161576584) (lf 1679561) (lf 139104396091627) (lf 1335326)) (node (lf 53330676293657) (lf 123709085556881) (lf 2039929) (lf 136351925076026)) (node (lf 4094009387) (lf 123709622509781) (lf 3277107) (lf 16912449638))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x204628b85190f59 0x1d4a409c32b0615 0x17923a9c7510a2e 0x205e30b88158d2a) (w 0xff4369481982a2 0x207608a81509037 0x1f7230fc5cd0c3d 0x187240dc7fd1036)) (q (w 0x207e2f582e70b96 0x19f2410c1030555 0x209630d88238cfe 0x1952206c40d0615) (w 0x19f633e88278cfe 0x1262414c5870932 0x2054328482b82da 0x20be34a8678905b))) (q (q (w 0x17d2305c6950c15 0xbf40d786270c9e 0x20be41786009063 0x204a419c26504bd) (w 0x17342f64835869e 0x20de0f882208bdb 0x20e606c81c504c1 0xaa241dc54509e1)) (q (w 0x34440e483d8466 0x145428d87f8907f 0x210608a81528a2b 0x5a4354484382da) (w 0x8dc007484582da 0x1a142fe48478352 0x17f60d7822d0bde 0x13d2424c26d0491)))) (q (q (q (w 0x140c425c21d00ae 0xac4410484d83d6 0x59c06181549043 0x21463058616909f) (w 0x5b415c82e30536 0x215627f852a90a7 0x12a425583c11069 0x20d6244843d0876)) (q (w 0xbf432686770c49 0x15ec2db445b88b6 0x216627f84f090af 0x216e345868d0ca5) (w 0x3a42ec4dd0b1d 0x173c34447318e62 0x217e32c86568b9f 0x218e24b88618c3a))) (q (q (w 0x1fcc14584190b2d 0x12b2432c4c3098e 0x172430248678706 0x17962e785e48b93) (w 0x1862302c82d092d 0x190a434c68b0d1a 0x21ae32886438d2a 0x1832436c5cb0c21)) (q (w 0x21be2f3860d8d1a 0x3a436c86d0c91 0x190c34447358e6a 0x1d1e3a3800e90e3) (w 0x3a394c729001d 0x1c9c00747378e6e 0x11d4238830a8e4f 0x21d616882ee90e7))))) (q (q (q (q (w 0xf82201c4030819 0xb92206c3a50aee 0x24095487790c2 0x1a54300412b825a) (w 0x18064128586825b 0x97a43cc12d0c2d 0x89c14e487b8af6 0x21fe2e5860690fb)) (q (w 0x220626284c70b55 0x17a4441c67f0c79 0x18e2443c3db110b 0x222633c86398d2a) (w 0x3a445c5c90bd1 0x11ac18547238e46 0x223e31c8650911b 0x17aa345c68d0d15))) (q (q (w 0x7740dd45cb8b96 0x53e443814e8bd7 0x17cc11785c10bfd 0x170631182fc845f) (w 0x17ce26284c70b59 0x224638b85190e11 0x224e3c885190f05 0x171e0d785c70bed)) (q (w 0x164a2fbc5790b6d 0x122c2db48958ac2 0x226616182ea912f 0x164c2ca84c70bd5) (w 0x131c2a845eb834a 0x22761d383e49137 0x227e0d281a904c5 0x13d2450c1f10435)))) (q (q (q (w 0x183430148a383e2 0x229e2b08550914b 0x21ca319c6950c65 0x1a3432248a98706) (w 0x163a456c63b1157 0xbc2457c5710ac2 0x22ce13e88b18326 0x50e1e781430179)) (q (w 0x1c2245ac88702a9 0x1c5245bc7130a3e 0x1bea45cc7090a3a 0x1bc245dc2b9056e) (w 0x55245ec779056e 0x1c7c007481f903e 0x15ec44f800e8e3f 0x22fe28f878c913f))) (q (q (w 0x147c3df48c18f06 0x1cb400748c38f46 0x1304263854e8e5b 0x71e0d281c6918b) (w 0x14bc296832d09c9 0x146c28b8800918f 0x20060df821e8a2f 0x1de438981050de1)) (q (w 0x130c26385909193 0xcac19885309197 0x1f9422787c8919b 0x85427a48cf8dda) (w 0xd5c28948d1841a 0x6d414948d3898a 0x19be33f866e91ab 0x1a54335467f8c1e)))))) (q (q (q (q (q (w 0x235e0da82908d2b 0x10ec2208351067d 0x168443482e291b3 0x2376346860291b7) (w 0x173e2d085cf0cd5 0x19ea288c4c50a21 0x4b4344466b8d16 0x238634285b891bf)) (q (w 0x238e0d780010bde 0x19b2472c3fd0b0d 0x1a5433c466d8d1a 0x16ec2dc800091cf) (w 0x93441785888b73 0x23a615882e28b77 0xbaa428c851053d 0x184a475c1b505b6))) (q (q (w 0x15642d045cd8b9a 0x1e8c2b987b48c27 0x239613788e491db 0x23be0d584c1096d) (w 0x23c602c805b09f1 0x14b4297832d0719 0x15402b84f891e7 0x23de27f84f291eb)) (q (w 0x92247cc1f10439 0x13fc2d548fb914a 0x12de2b884b691fb 0xf8a446c4671119) (w 0x10ea47fc40301ae 0x83410e49018246 0x2416115829c9207 0x16c2483c27b05d5)))) (q (q (q (w 0x1a1431a4909879a 0x18be342862e8c6b 0x932485c5590f6d 0xc9c18c490d837a) (w 0x1102487c3eb07ca 0x11841854911874a 0x24561e4830a9227 0xc2a48bc4610871)) (q (w 0x101418549198796 0x1054185440587fe 0x237646e86449237 0x244a48ec56d0b1d) (w 0xfe42c3491388be 0x173e2e7853c923f 0x163c2c981e109c5 0x248e10a82ee9243))) (q (q (w 0x188a35ec6bd001d 0x188e17e800111c2 0xc2a0d8c1b1001d 0x131c48e48e18706) (w 0xd5425449258b1e 0x8cc1574927895a 0x12ac19584a89253 0x24b61e585aa9257)) (q (w 0x125225ac4c10969 0xc14242487790ee 0x15e413144838906 0x15dc2db44858466) (w 0x24c61e6854e925f 0x164a44ac5711129 0xf92499c58f03c2 0x6ba49ac3eb064e))))) (q (q (q (q (w 0x82c418422f845e 0x9cc13b83bf069a 0x4dc09c85a10b46 0x185c2ef868905c6) (w 0x24e64168494926f 0x24ee22083510875 0x155249ec0c502a1 0x1a342f3493f8466)) (q (w 0xa7443781529283 0x12aa4a1c2b902d2 0x92a4a2c19506fe 0xe54115842511ba) (w 0xb04083893691bb 0x21bc14f493782be 0x2526082893d128f 0x252e125888b02a9))) (q (q (w 0xb8a4a6c2c105c5 0x62c1c746018c02 0xc1418084a70952 0xf6c4478498929f) (w 0x254e0c282ec92a3 0xc2a322c9410c89 0x14c24a0c4170822 0x9e42c4895589aa)) (q (w 0x246e207891a92af 0x1262470c37d11c1 0x256e0a98959905a 0x5424aec06d06e6) (w 0xfd4443495f820a 0x1ada4b0c93d018a 0x12524b1c69702ba 0xf24b2c42510d6)))) (q (q (q (w 0x1854318496783be 0x25a600083370b8a 0x15424b5c50509e1 0x21fc31f496d8466) (w 0x25be445824a90ff 0x147c3a5497182a2 0x209c24a47518ea2 0x22140aa463d8c7a)) (q (w 0x25640a8482787b2 0x221e443815092b3 0x7d4494497381a2 0x25de18c83e692eb) (w 0xbf24a9c2c512a5 0x21a42d146298c52 0x25e62b885b690d3 0x18fa4bdc4df0b21))) (q (q (w 0x644256463f8cb2 0x25fe18c83e092fb 0x260632d861f1299 0xf92304c6210c11) (w 0x164a017c3e1005e 0xaec14e4983850a 0x261e0c982ec930b 0x195c32c86910b45)) (q (w 0x2626304824e8caf 0x54a4bfc02f12fd 0x129a4c5c497105a 0xfb4253498d880e) (w 0x97c01681c6931f 0x3440a841c784ba 0x264e44183d89323 0x189417e49958caa))))))) (q (q (q (q (q (q (w 0x265e2b085aa8c4b 0x138a48bc339122d 0x266e2ca899983ba 0xbf24cec115084d) (w 0x19f42c142fd8c4e 0x267e1c0852e8c4f 0x19224d0c40712fd 0x49422046498cb2)) (q (w 0x2696068824a9347 0x16aa4d3c0b907a5 0x260424a446788ce 0x13c402e833c9303) (w 0x209417149a989e6 0x16aa4d6c5891357 0xbaa4d7c56508e2 0xb1415549b18562))) (q (q (w 0x26d626a852c9367 0x54a4dbc4890b6d 0xb412e49b980da 0x16c19e49bb84be) (w 0x26fe13f8592937b 0x12d2050c0a10179 0x6a411f44b58356 0x15ae263856a847f)) (q (w 0x8f22b6c4c70ad9 0x69c0fb423d8352 0x7e60d381f883ef 0x15a20e4c1a50391) (w 0x6a411d4569898e 0x8e60d482388477 0x138a2b7c4c70add 0x131428944e38986)))) (q (q (q (w 0x139626184e48a27 0x12da488c48d1221 0x15e449f44b78356 0x2636245898c927f) (w 0x136a0f3c19f03cd 0xbd419b44db8976 0x157e25f855e866f 0x13f2116c1a10459)) (q (w 0xbdc1cd44fd897a 0xc5617983148737 0x17aa259c1a30965 0x6842fe45eb8ae2) (w 0x253e239894e8bfb 0x24b4c2f512d1 0x171400045c38b86 0x16f62de80008b8b))) (q (q (w 0x6ba000c5bf0001 0x17c40d745bf8bde 0x6be2fa81ae8bdf 0x17622f0c68d0bc1) (w 0x19642f145d98cb2 0x176e31085da8bc7 0x19722f8c6850c55 0x19dc2de45f58d0e)) (q (w 0x17be33b85ee8b7b 0x1742310c6770c49 0x19a400045d18cd2 0x170e32785c28003) (w 0x17ea17ec64f05f9 0x18542e245fb8c2a 0x6960d2800e8b8b 0x3a0d5c1ab001d))))) (q (q (q (q (w 0x6a400741a7834e 0x6ce0d9800e8353 0x3a30ac6ff001d 0x1d0c00746258e76) (w 0x193e36f800e8c57 0x3a32cc745001d 0x1a74007465d8e7e 0x1e00381ba801f)) (q (w 0x6ea005c00b0375 0xbe4259400d801a 0x56c4a441bb8972 0x12ce0b5895c85f3) (w 0x2612334c16712c1 0x1c0d44677821a 0xadc17146858016 0x1a361ad852e8d0f))) (q (q (w 0x1a761d580af0aa1 0x20c236fc50b0a5d 0x54a26bc4d709b2 0x22241ec44d98c8a) (w 0x208c2c446ff8b0e 0x41c4c8473b8bd2 0x1d0e1e189308e7f 0x1d162a883c50aa9)) (q (w 0x171a028c051028d 0xb3c17742bf857e 0x17962f285a29263 0x11dc1bf818b0955) (w 0xb9c41285889293 0x34003871e904b 0xe442a9471f8016 0x20ca4b0c22712bb)))) (q (q (q (w 0xfe44c94985844e 0x9944d849938bd2 0x270643884249363 0x31421288ad07b1) (w 0x1bfa4e1c39507f2 0xa2438f46ff818e 0x27042d049c58e9e 0x16724e0c2bb021a)) (q (w 0x1a2c211853909d2 0x264e062899289d3 0x1bfa4e3c0290349 0x58c41346ff84de) (w 0xf4a4e4c3f9018a 0x26a24e5c3b10ad2 0xbf433349cd89fe 0x1b40a749cf89fa))) (q (q (w 0x14dc2c3414f8626 0x208c4ab49d18496 0x113c4e049d38bd2 0x275616182ee9383) (w 0x164a4ebc5670b55 0x27662d082650aae 0x276e083844f0849 0x2ea4eec2270555)) (q (w 0x277e0a6814b013e 0x14ba4f0c02b07d5 0x15ac2d549e38a02 0x1c7e3a7871e93cb) (w 0x26a4278834f0a5d 0x75e0eb84da93cf 0xc2a4f4c36b0a5d 0x125a4f5c47b08fa)))))) (q (q (q (q (q (w 0xf2449649ed93d2 0x27be0bf82e2925b 0xfa41f080a9075d 0x199633284fc87c3) (w 0xbba4f8c4ff0a59 0xcb429649f385a6 0x2641cd49f58a5e 0x161a4fbc3d707b6)) (q (w 0xbba0ebc58303ae 0xce427849f98312 0x12342db49fb8a02 0x27fe0c482f093fb) (w 0x27f2500c9f51119 0x216c24a4a038aee 0x1252503c5a1140b 0x10fa504c2e310c2))) (q (q (w 0x1252505c1250676 0x15042794995932a 0x13fc41d88fc8a83 0x28361a889a89077) (w 0x2152507c23d055d 0xab2508c32b0662 0x23842554a13823a 0x24de2278936942b)) (q (w 0x13e427881ed0a25 0x28541ff84a8942f 0xc941f043ff8916 0x142c4f24a198602) (w 0x15e4119825c9437 0x40404e80bc943b 0x11a4185409d81fe 0x17e40f3446d88da)))) (q (q (q (w 0x9fc1754a1f8bde 0x288e32b84969443 0xf72512c23f04c5 0xc2a1ccc3990196) (w 0x10041854a2789ba 0x104c1854a298816 0xa2c17844138836 0xf241aa88129457)) (q (w 0xc0426e891c9027 0x28be15c82e2945b 0xb92518c11b0875 0xce44b54a338572) (w 0xab4055823c92d7 0x3144a84a358552 0x15cc4fe4a3782ce 0xc04196891c9473))) (q (q (w 0x141c16a85b0923b 0x13fc26f852c9477 0x21564708854947b 0x265a51fc2b910ed) (w 0x30c0a84a41911a 0x291611982aa9487 0x212523c3df0b6d 0xb342404a4980c6)) (q (w 0x292e2b089970b5a 0x153a526c50d0b59 0x1374298469d8d3a 0x14041854a4f91c2) (w 0x18b417d831494a3 0x12c04a85c512d2 0xf5c2118425003a 0xf14185404b87b2))))) (q (q (q (q (w 0x17043178336812b 0x18b628385ac85f7 0xc2a317c5030a5d 0x165a4ebc88d13ae) (w 0xe540254a538aae 0x2844496841c8097 0x1494173441d89fe 0x19f424a45258b12)) (q (w 0x295618084808cfb 0x55252bc2c70551 0x24b41854a5981a2 0xf2496c4ff1422) (w 0x248c29740238046 0x296e11b82ae9247 0x194431c86430095 0x1364212404b892a))) (q (q (w 0x29761f9849889b3 0x12621d4c3a91461 0x18fc33846278c4e 0x286e1828a1a9463) (w 0xf5a52fc39507b1 0x15643004a61872a 0x2996436829e94c7 0x12b4255841510e5)) (q (w 0x299e061894a882b 0x16aa46ec0c711b9 0x14ae285852b0b16 0x12522c5c2890b29) (w 0xf2c2b64a698cae 0x15d42db4a6b8b22 0x29be22c8a0694db 0x29c622c8177140d)))) (q (q (q (w 0x1092539ca050b39 0x15d42ca4a75821a 0x29e60af870294ef 0xab251fc449147d) (w 0x11644c04a7b83de 0xb0422c88769303 0x29fe0f882ae94fb 0x872540c2bb0b45)) (q (w 0x21a45194a8383ca 0xff413c8a0890d3 0x43c08885c49413 0x9cc15e82e2950b) (w 0x11dc239830a950f 0xacc13882e29513 0x1d8c28f875884e3 0x3400587229517))) (q (q (w 0x14ba391c0070ec2 0x25542c14a8d89fe 0x1d62347c68f1046 0xf042a7495580da) (w 0x14643ac4a8f8796 0x11240254a918ece 0x2a4e03a821e8097 0x1d8a54ac1150965)) (q (w 0x7cc10e4a978a3e 0x2a6e0f882ac9533 0x20aa54ec16b0e05 0x11c4b4488f911e) (w 0x10f40568438953f 0x2a8e0fc821a9543 0xbba45ac0c51169 0x21ac2114aa582b2)))))))) (q (q (q (q (q (q (q (w 0xd4c19e486b892a 0x1c8a553c4f909e6 0x5b438147238ec2 0x2aae14382f09553) (w 0x532556c1610e05 0x72204fc14b013e 0x2ac1544aaf83ba 0x84c03340ab855a)) (q (w 0x1c8a0a3c1470292 0x41c0a94ab1850e 0x150c1e2856a9567 0x2ad60bb86dc8a87) (w 0x248255bc88d0875 0x6d44634ab98ada 0x239e47385389577 0xb9255ec34f0719))) (q (q (w 0x29c0d4485190a2 0x2b0611c8554957f 0x283a561c3a7121d 0x6941104ac583de) (w 0xb6c1774ac7834e 0xadc0ba82e49593 0x23ee47d829c9597 0x14f2566c35b0a25)) (q (w 0x232c3f9453d8456 0x2b461158248959f 0x268c1d683c30879 0x19ae335859e875b) (w 0x8e2528c8cd14a1 0x16b41a884f70546 0x13da569c5050b56 0x16ac2d6842d0546)))) (q (q (q (w 0x2b5621885b6885b 0xa8c2db842b0b5d 0x1a7411c8ad509f2 0x153c0578ad31452) (w 0x15c454785610aa2 0x292c204828e95af 0x16b421682c70d3a 0x6dc2628acf0472)) (q (w 0x2b4c2bf8a8f15ae 0x15c42a8854f015e 0xb2c2d6442d8ac2 0x8e426186850a0e) (w 0x2bc21689330b1e 0x15c42b085510a9e 0x13cc1a984f8885b 0x292e0f8875086a7))) (q (q (w 0x15442a780af0472 0x3441ec4ad38ae2 0x1c1c0b586a295af 0x2b4c1a94ad98f12) (w 0x2a3c26183310616 0x15c44db4ad38ae2 0x14240f684f6936f 0xce420f828d0d0a)) (q (w 0x285a20fc2ff060e 0xe944db841f15aa 0x164411c8a8f085a 0x15442a780af15a6) (w 0x291c34e441f8ae2 0x15c4547854f083e 0x1c2408286e6883f 0x14643d3442d8eda))))) (q (q (q (q (w 0x142622c849489ef 0x13c426288cd0615 0xf7c34e89fb0862 0x153c547841f0b6e) (w 0x140c279441f8ae2 0x1a140f68921136f 0x154405782391266 0x153c20f858f0986)) (q (w 0x3444a54a178ae2 0x153c56a869c948f 0xe944de82ac95a7 0x85450b830115a6) (w 0x7b41a984f909e6 0x130c49986850472 0x153c057841f0b1e 0x18aa20fc5710aa2))) (q (q (w 0x26f63f8800b000e 0x86a50bc7110019 0x6940058007034e 0x1c9a569c00b000e) (w 0x2b563bb800b000e 0x1c4400580070c29 0xfcc4b24711942e 0x86c02989c6942f)) (q (w 0x2ac0f489c7843a 0x2b6e0f482ad03d2 0x69a56ac00d15a9 0x2ac4e34add83de) (w 0x2b4e0068ad295bf 0x15aa56fcadf0559 0x2b862d885ad079a 0x98a335c66b0b09)))) (q (q (q (w 0x15ba571c1c501b2 0x1442572c5510e8a 0x2b9e296853106ae 0x161a4e0c5591381) (w 0x944148467d8cfa 0x76410d429183b2 0x285e1ca8a1695d3 0x2aea2b5c9090ad5)) (q (w 0x240c15649098a1a 0x15ac2b44aeb83d2 0xdcc1bd87b08ad7 0x112422586fa86f7) (w 0x8860e2822095db 0x2bbe0dc8503118d 0x532578c8e10a61 0x2bce23b84ab06b2))) (q (q (w 0x2bd62bd81c504c5 0x1f6257bc44912c9 0x2bb657686eb08b2 0x1f5257cc90b0f65) (w 0x249c24347d58ab2 0x15842d64afb8952 0x2bfe189875895fb 0x244231ec63d14bd)) (q (w 0x7c45534b0180ae 0x2c160f884f89607 0x2b4a4aec55712b9 0x121a583c2c315d2) (w 0x233a584c2ff0602 0x7c457448cf95da 0x2c3614482f09617 0x2c3e10d81f115cd)))))) (q (q (q (q (q (w 0x2c46244848b0755 0xc2a589c1c11525 0x87a58ac37f070a 0x2afc58bc027005a) (w 0x2afe2da826104ba 0xd54439888d0901 0x26da58cc3cd13d6 0xcc44cc4b1b83d6)) (q (w 0x266a4ccc5910b26 0x26642b683cb0602 0x266e182838c9333 0x2ba410f805503f1) (w 0x16c258ec1d9036a 0x27d258cc5ad1632 0x137c2984b1f8a1a 0x2c8e47084a69643))) (q (q (w 0x16b2592c28314ed 0xe1c1854b2789fe 0x268624589a09653 0xebc1f080050631) (w 0x1bfe1fc86fe87c3 0x16ca595c27f1131 0x9722d9c9eb05aa 0xfe435f4b2d84fe)) (q (w 0x9fc53b4b2f8ed2 0xfcc1fc86cc9663 0x1b641fa87e29667 0xff43644b339666) (w 0x9ec17847bb8f76 0xc04182838e966b 0x2ccc3dd87c4966f 0x1b1c1fa87a28f77)))) (q (q (q (w 0x227e44f87309667 0x86a59cc2d105d5 0x29c11f405580aa 0x231a59dc26104ba) (w 0xf259ec1b5042a 0x7cc425432f865e 0x15602a821e9097 0x2cfe17f894110cd)) (q (w 0x2b9c2c883cb14a1 0x28c429f4a518b2a 0x87a518c39514be 0x56c5214b4183ba) (w 0x110c21d88ce9487 0x17ee2fd8630919f 0x211434d81810e1d 0x20d623288348c63))) (q (q (w 0x12da422c4050959 0x123420644b78982 0x2ac613e8ab0881b 0x2aaa318c63115b1) (w 0x15c44534ad9831e 0x119e2b28466914f 0x26fa342c00d0d09 0x6e448449bf8aea)) (q (w 0x2d0e0f5821c9213 0x286257ac0e115e9 0xc0c5164a198656 0x26862b989a0945b) (w 0xbea51bc3f5146d 0x5e453e42f585ea 0x29f60da8aee85f7 0x135a2d9c1b90b65))))) (q (q (q (q (w 0xc03d44d78976 0x14073407980f2 0x122448b407b81ca 0x39e0dc8aba81cb) (w 0x282248bc0091589 0x174c0384a0982fe 0x58437d40718b7a 0x1ddc56a45d38fca)) (q (w 0x278601389e08eef 0x49a55dc1c51449 0x10ea093c003000a 0xdcc35a4ac58886) (w 0xdcc3734ad58f6e 0x8440fc4aef8d32 0x2d16277805d03f3 0x7e610d805503f1))) (q (q (w 0x14425a3c27b15a5 0xd3c19e451185fe 0x2d2e26289a89693 0x2d3e2608b4d860e) (w 0x14b25a8c27b0e3d 0x1ffa5a9c4c3098a 0xfa25aac7b70626 0x126438743e98632)) (q (w 0x2d660df88c696af 0x98412d8579047d 0x2d76002802716b7 0x13925afc8f500ed) (w 0x1644e345118a22 0x29c62ac8a7096c3 0x7da12bc2570b6d 0x7de27984f100ba)))) (q (q (q (w 0x1e9a059c0b31061 0x144a1bac6a906ea 0x2b1a289c4f306a6 0x3432c4831801a) (w 0x2d8e3f980070016 0x86a5b2c1f115bd 0x21c42d04b6783d6 0xb0c569487193b6)) (q (w 0x21ee06e887a96d3 0x27f25b5c23315c9 0x15ac52649fd8af6 0x13045a34b6d8a1a) (w 0x1fc42ac87f496df 0x15644de47f38fe6 0x2c00686590e8e 0x13ca3f9c7f3000e))) (q (q (w 0x340d547f583e2 0x2dc626080070016 0x15b25b9c00d0349 0x113c3eb456d878a) (w 0xa241754b758df2 0x2cbe597875a96ef 0xbe2bb83a5005d 0x154a5bcc15905e1)) (q (w 0x2de43834b7b8af2 0xcec4d14b7d82f2 0x2874016825e9347 0xc9c48a402d8466) (w 0x297a1f5c3e507d6 0x9c1304a1d87f2 0xcac2ca4b7f8052 0x10640714b81865a))))))) (q (q (q (q (q (q (w 0x14c4814b83880e 0xaba029c2a9055e 0x14445734b85814a 0x2e1e1c88ac48a23) (w 0x2576212895d0b41 0x216e24a885b0c25 0x2e2626f8a6b1661 0x5cc5be82870d71)) (q (w 0xb0c38882c50dba 0x1c04450871496fb 0x1c060ee87130a36 0x14c427d836b1445) (w 0x2df444887010a5a 0x116416187110562 0x1b74163871d0e1e 0x48c4e34701858a))) (q (q (w 0x288e18987088e2b 0x16ea458c2871161 0x16ee13783f9018e 0x1da125c22b0495) (w 0x2ba45b84b7d8106 0x16402e89109717 0x2c00686bc9223 0x2e3636880070da2)) (q (w 0x3400580070cb9 0x6fc1304b8f8fda 0x2aa5c8c5b50502 0x1c0d34b9383d2) (w 0x2dc45724b95801a 0x2e6624687a4972f 0x3400580070e59 0x70410d4b9b8f56)))) (q (q (q (w 0x14c4285838c973b 0x414375450b8a5a 0x2e860a98841173f 0x6940d3821b0e3d) (w 0x2d4c0034ba385a2 0x2a5d2c2eb05a2 0xbac1688ba316a6 0x2d4c0064ba3974a)) (q (w 0x2e8e17582d11746 0x142a5d2c5a50a59 0x6645d285970836 0x137c1758b0d05a6) (w 0x2e94175450b9746 0x19a25d2cba309be 0x1fdc3e087af0626 0x4145d285910ae6))) (q (q (w 0x1f7c3bd86f30daa 0x63c4f882d3058e 0x137c586850b116e 0x1eb2285c2eb1746) (w 0x2e9e28d8ba58a3a 0x1de25cfc115173d 0x2e9c2854ba98a36 0x169425285968a17)) (q (w 0x2c34285852d0a62 0x142e1758ba309be 0x6940d3821b1389 0x1434005800d000e) (w 0x165e2858289098a 0x2b4a2d2c2c70b59 0xa242d6c71f16a6 0x79410d471f8a16))))) (q (q (q (q (w 0x163452649c5837a 0x1c7c168850b0a5a 0x30c364450b8b2e 0x1c39b459781a2) (w 0x19a364c00b001a 0x13e0a68149009e 0x1c7e08681150db9 0x1b0438280c50edd)) (q (w 0x1afc062875a8edf 0x59c35445978b2e 0x2c007475b82c6 0x1b263ed86c89747) (w 0x2c00680070c49 0x344de47db8fd2 0x24ec1f5843a937b 0x10321f5c48d074a))) (q (q (w 0x932192c3250656 0x414521440d81a2 0x9ac0b282e29277 0x14f61ca853c974f) (w 0x130e26384c30b1d 0x2eae36981650e25 0x2eb615482510435 0x21c6160844f10e1)) (q (w 0x1e8a5bdc23316f5 0x13f25d7c7c10a3a 0x114417e44fd8cce 0x27be13c89ee8ccf) (w 0x18a215fc2bd057d 0x13e25d8c45508a2 0x11543334bb38676 0x2ed629a8b3a8ccf)))) (q (q (q (w 0x1cc2029c1ef00a5 0x23d454c4bb78232 0x2eee08885b89773 0x19925dec4190b25) (w 0x11cc58a45ef8bde 0x25244a084ad0952 0x15543a283aa8ccb 0x1a2c455895c8757)) (q (w 0x2efe034821e92bb 0xa7c5e0c86f02ad 0x6418f86229787 0xd2402083bf011e) (w 0x54424a84970b42 0x1a2409c813702a6 0x182c2f185cb10be 0x41422c829d0c22))) (q (q (w 0x27d44f540418576 0x14ba047c50d0b62 0xa4557413791c2 0xd262258a74863f) (w 0x10ea1dfc9c50535 0x103c25445e38912 0x155c47e440f942a 0x12ac2088b14978b)) (q (w 0x15842d74bc78952 0x185c30589049793 0x7844f88b1c9797 0x2f3e58c852e979b) (w 0x14bc466835b0615 0x2eee0878bba97a3 0x246a5e9c91b10cd 0x11de25584ad08ee)))))) (q (q (q (q (q (w 0x8e221bc43709f1 0x165c3854bd5815e 0x2f461e48bd097af 0x25725ecc8730951) (w 0x45443e8449022a 0x2f760f584f497b7 0x14bc298850f144d 0xe061c08b288a1f)) (q (w 0x15455f450f8a1e 0x2a8a55fc1bf144f 0x23da551c1bf00aa 0x3543984b2991de) (w 0x2f86270830a97bf 0x210259dc1bf1675 0x6445e34be390de 0x2946528852c978f))) (q (q (w 0x1bde37b85590df5 0x2016402851d0f69 0x145628a85170fed 0x1eca28bc26d05c5) (w 0x161a401c8030a3a 0x166e33c82e30b36 0x2f963c1851d0f1d 0x197239dc4d50e75)) (q (w 0x289a32ec6250a36 0x7bc5094be7838a 0x20e62da88389427 0x98a206c88b0819) (w 0x34003800b034a 0x1ed2445c5b50d0a 0x125424b83f306e6 0x16f42ee811697d3)))) (q (q (q (w 0x85410882ac822f 0x6f410f87508bbb 0x271c3a84beb80d2 0x12641bc8bb097db) (w 0x2fc610d875097df 0x16825f9c22505cd 0x3443704bf58892 0x2fe638a875097ef)) (q (w 0x29425fdc2c10dcd 0xb741564bfd89be 0xd8424c4bff83e2 0x300e1f984949803) (w 0x2fa424a83f30d65 0x1be45778a5c97d3 0x203c56a8a5c980b 0x2fa65f48c0508b2))) (q (q (w 0xdec35283710d61 0xdee28c86f486e3 0x1eac602c51f0fd1 0x2ff62da8bfc980f) (w 0x30260a0813d0555 0x1ae2605c0730439 0x30361ea8597018e 0x2e524ddc5b51375)) (q (w 0x16d42614b958016 0x340058128981f 0x97c140888a8253 0x1fc44de488b8b6a) (w 0x26f61b58a8c8fe3 0x972608c33b09e9 0x1c0058c13834a 0xc242408880982b))))) (q (q (q (q (w 0x4a41574881860e 0x114c3144129972a 0x1a14445445788ae 0x12fc25d8582982f) (w 0x26264c486408977 0x13ca5dbc11d176d 0x4a20f6c5dd03da 0x83c0a241298d0a)) (q (w 0x2e8a2eec2c9055a 0x29625d1c007001a 0x140974c19902a 0xac410c4c1b8006) (w 0x307626f85948433 0x30562da86851829 0x982609c1a91825 0x8cc4454c1f83b6))) (q (q (w 0x16d41468c1c9117 0x267e280899e983b 0x30861e483cf01f1 0x308e3ac826d0f69) (w 0x193a612c0b90201 0x309e0058007001a 0x1f42614c1790dcd 0x1542615c8070892)) (q (w 0x16d42a8c54f17aa 0xa0460f80fe97ab 0x30b61c8843e983f 0xbd44b483110731) (w 0x10942148445088e 0x58437242f5872a 0x111610a852c8733 0x2dc2223c1610dc5)))) (q (q (q (w 0x1814559496985a2 0x5ac34c46058896 0x1a141d54c2f82c2 0x174e2e9871c9863) (w 0x2e5e2da8685172d 0x3052619c3ed07cd 0x63c1784c15801a 0x30bc55a869a986b)) (q (w 0x30be0b0895e956b 0x2dc45538b4d1729 0x144c2a382ae969b 0x30e60ae86ec986f) (w 0x9744dd80d50349 0x6c261dc5b504be 0x59c3614c3d8676 0x5fc35c4c3f82da))) (q (q (w 0x2dc46184c4182da 0x1c39a4c31801a 0x1ada621c00d0016 0x1b72622c16702c2) (w 0x311662286b902e6 0x311e36383fd0f69 0x1a5a621c7cd1885 0x311c1b986b307fa)) (q (w 0x295a624c495092e 0x295e2f98685172a 0x1e8a355c6ab1745 0x10b449e4b999732) (w 0x116437c4ba38d8e 0x1b9c22c87b69897 0x12542248ad4989b 0x312c4074c4f8932))))))))) (q (q (q (q (q (q (q (q (w 0x31460c48b0c9897 0x314e0b5817d0d71 0x314c34d81670d2d 0x31561fa86d298a7) (w 0x5140a583cf0175 0x112449c881c98af 0x310e1678c429273 0x24e63b689390f49)) (q (w 0x7da453c685114d 0x221440e41f789fe 0x9c2424c5994be 0x1e7402587fa890b) (w 0x12e3e787ff0e72 0x24e63db8c471271 0x316e3c081150fb1 0x24c262ec35508fd))) (q (q (w 0x9ec5c44c5f8312 0x31860fa84f89713 0x2dce005800716e5 0x141c2b582d10c59) (w 0x41c3b8456b85a2 0xf1c050462d8dc6 0x37443d83e501f6 0x257c40e86ea8143)) (q (w 0x309e3778c26878f 0x318e36b83f50f85 0xba222c44505dd 0x15d4596402f891a) (w 0x30361238c0c965b 0xfaa5aec02916b9 0x142c5c443eb8aee 0x231e5a988c69713)))) (q (q (q (w 0x273a48ec3031239 0x12f42f749cf897a 0x293e1808a4e8bdf 0x102332c1830cc9) (w 0x6e4287404182c2 0x2862bd80a08a1f 0x23a4ccc8cb1331 0x142c5fe408f8372)) (q (w 0x29465a98a5097fb 0x25b2016c5790059 0xc0c59f496d8af2 0x2e262ba8b88967f) (w 0x2daa195c32b1239 0x2d4c5e8491d8af2 0x26060bc898096d7 0x23a302c1610c09))) (q (q (w 0x6dc5fe408f85aa 0x1964538874685ab 0x29c6315864f001e 0x13cc15484c50d09) (w 0x266e180899a97a3 0xbcc3d08a610f35 0x2ff60d482ae85e7 0x14ba632c2111729)) (q (w 0x173414e4c678a1a 0x22ac33684e898d3 0x288e511871289d3 0xbe2635c0c512bd) (w 0x9541544c6d8576 0x1a9c0b186ca84ab 0x58c34c4c6f8e1a 0x258e4b186b898e3))))) (q (q (q (q (w 0x31ce38b815b0de9 0x31c64b1815b18e1 0x104625484111429 0x1cc432c83f314e1) (w 0x6fc45047378e6e 0x6a611881a8942b 0x1ec2538c1f117a1 0x2f4640887f90a3e)) (q (w 0x84412ac2550b6d 0xbac4638b5315a6 0x31d65e889070ea2 0x1ffa63bc27d05d5) (w 0x232263cc8070a36 0x54c5d18c7b8a3e 0x22e446186830bda 0x135440287bb0b12))) (q (q (w 0x5640cc80830a62 0x2a145f74c7d80d2 0x1a5c36786bb0d8a 0x1dbc06280cf0d9a) (w 0x217c0aa81530b3a 0x19ec34085ed0d16 0x2ebc2ac85870d06 0x201445c880318f2)) (q (w 0x8740348c7d0312 0x2b4c27d82110a06 0xbac13288c716a6 0x241c0ac8c750ea2) (w 0x19ee5e88c770f76 0x55446785e518f1 0x13ec05f80e30152 0xa8c153852f04b6)))) (q (q (q (w 0x1a404180750e02 0x28540df88010436 0x1d445a9819916d2 0xba41588bd102b2) (w 0x1cda0ccc67b058a 0xa8c12d8b1701aa 0x2da40df821b00aa 0xac40c7875116a6)) (q (w 0x2f440cc82c505d2 0x144446341998cf6 0x17963458a808a23 0x1aee3ee851f0f4d) (w 0x29a2362c51f0f6d 0x1b3e3f1880f1896 0x1a4c2f68155116d 0x167c22c86f68e6f))) (q (q (w 0x22d436948cf8b46 0x12641b0835f0a3e 0x1a442f6885f1746 0x22dc46188cf0d26) (w 0x29a627d81590d76 0x1e040828b550cd1 0x1f1c37d871d0db6 0x13ec3678a690fca)) (q (w 0x1eec1588159118e 0x19ec174819911d6 0x2d7403b466997a2 0x6fc40086cf80aa) (w 0x19a40c482cf15a6 0xba40cc875116a6 0xb6a0c4cbd10cf6 0x61447588c7042a)))))) (q (q (q (q (q (w 0x19ec17481990312 0x7a412a418997a2 0x2d4c48382eb15a6 0x96c58b80768333) (w 0x200410d80550546 0x6641748b69037e 0x39a0cccb53032a 0x2b4c12b821b0422)) (q (w 0x1d445a9890705d6 0x1b3c10f421197a2 0x167c22786f684ab 0x2e843b742578b46) (w 0x19a634987370bda 0x95e2cf82570fa9 0x1b433dc51f0d59 0x1b3c5d188c28d9f))) (q (q (w 0x95c34986690bda 0x1b143ff4257916e 0x18aa12bc2570cd3 0x167c22185591542) (w 0x23240a946c58b46 0x22dc5d1851f0d9e 0x1b1434985ed1186 0x1b445a425784ae)) (q (w 0x1ad436d87b716aa 0x1dfa362c7c70e3a 0x1be436c871b05f2 0xfe436242f98f8a) (w 0x95c3e386c58db6 0x7940f984ef05f2 0x87212bc4fb0ea2 0x9540e2825716be)))) (q (q (q (w 0x23bc46382150a22 0x84415882e911d6 0x64c0ca87510332 0x5645e88189031a) (w 0x1aa461c870e8313 0xcbc0804199956a 0x2cd42d64211895a 0x6e459e82ee84ab)) (q (w 0x17dc0c48bd104aa 0x1bc463587128313 0x95e3df87790da6 0xba63f283f30f8d) (w 0x1dea17ccc730dad 0x146c379432f9752 0x146c3e844ef8de2 0x5545ab45ad8f9e))) (q (q (w 0x1a0c34085ed10be 0x1b660ad86ec8d03 0x1f3a0c4c8570311 0x258453a46fb8892) (w 0x1cde3058643053a 0xe94072840512fd 0x1f1e082829c81cb 0x2db452b47d18576)) (q (w 0x1d4c2fb82c7120e 0x285453847538312 0x23bc28a82c70ad6 0x2b4a2b5c1890ea6) (w 0x15aa3eac9071212 0x17cc3a987d50bee 0x1a6a2b5c189058e 0x31c44b186dd02de))))) (q (q (q (q (w 0xac40f2829a82df 0x115c03585c48ea7 0x1f565d1870888af 0x1c3638f8b9f0e19) (w 0x1545ae8b7d1519 0x9ec0df88011546 0x24245a98ad304aa 0x6242b58bd10ea2)) (q (w 0x15ae0df80548313 0x244410e89c71601 0x24460398a9891d7 0x1c1a44ec0df1139) (w 0x2b924b1cc3f1882 0x8cc2bc8975096a 0x29c60b6871694d3 0x2472540c0dd113d))) (q (q (w 0x28145fa4a858356 0x215c4614a058892 0x169c21e4a9987e6 0x12d402e896d0756) (w 0x8cc4ba82ab055e 0x69a2d3c0090af2 0xaae15682ab0462 0x26524b6c0dd17bd)) (q (w 0x110421e83910886 0x2dc0c180f692eb 0xe661cc8706932b 0xfcc461857b07c9) (w 0x25b435e4aa187da 0x7cc5d9496d814a 0xe7e1cf85529547 0x512540ca810d79)))) (q (q (q (w 0x8c41574ab58306 0x208c2924b0183e2 0x149632d86550c3e 0x126429385231049) (w 0x3ac14a45238a4a 0x15ec5408c130362 0x5b436e452587aa 0x18520bcc39902f2)) (q (w 0x5b4384439982da 0x11bc21d45278f06 0x1e340b68712904b 0xe661cc87289503) (w 0x265259ac2cd0555 0x169c5344995806e 0x29a618987b28b4f 0xebc18083c107d1))) (q (q (w 0xab44db82dc875f 0x2eba1e0c1f511ee 0x13bc2258107142e 0x23bc0c483c11006) (w 0x146c3d643c18b4e 0x298421183630f5e 0x125432886390c86 0xb3450943e9872a)) (q (w 0xfcc1f4844918f2 0x169c3a88803175e 0x285e10e8750936f 0xf044db81f511ea) (w 0x169c47788b717a2 0x169e28f87a48783 0x215c1e089b78f9e 0x2c040f88bfc8783))))))) (q (q (q (q (q (q (w 0x14e426887f6967b 0x18e434a84e914c2 0xe5424a86510ca6 0x31e440184490ab2) (w 0xfcc5d744e9975e 0x2274c4e90a73 0x27bc06985d70dfa 0x42400e82ab0562)) (q (w 0xbcc530810b020e 0xe5430f863912ca 0x13bc32d86510c7a 0x91c24a8baf1006) (w 0x34e22584ee803b 0xf0459e8be5003a 0x13a459a81890ea2 0x14e43a883c1167a))) (q (q (w 0x215c1e08751167a 0x4263a6801d8bee 0xf040848b3d0b59 0x29a43fd401d803a) (w 0x243a084ca5f07b6 0x147c3d7410b875e 0x2e943fb42f38a36 0x9dc5f942f385e6)) (q (w 0x1cac08a82f4875f 0xbd628f876d0f66 0x1de40258a950d59 0x42445b80cf05ea) (w 0x18e432188230976 0xfcc62786510caa 0xfe273803f1186 0x24e42f686cf02a9)))) (q (q (q (w 0x12e62788b70cb6 0x12c40d851f188d 0x15ec08580bf01ba 0x7cc47b8c0b007e) (w 0x1244477875105e6 0xfe004801d17a2 0x1b52025c6df0615 0xfa084c81b0a36)) (q (w 0x8345b6403f8bee 0x2812085c1f711ee 0xbd62ac81f78572 0xbd43a343c18ffe) (w 0xbd639487270c56 0x298425dc4cb0b05 0x194432a86391046 0x1e042ac8449092a))) (q (q (w 0x13a61f987790efa 0x1edc57c81f70f05 0x13a41f981f78a3e 0x160e00e81891186) (w 0xfcc2c183c10f19 0x740c488c309d2 0x168c1a28a9e8783 0x20740678841133a)) (q (w 0x1c642f686430d16 0x125432d86510ca6 0x203428f84490572 0xf043c987fb0e82) (w 0xfcc17a808d09d2 0xfc46182f309ce 0x1db21e0c189003a 0xcf22c1c7790a3e))))) (q (q (q (q (w 0x175e27f84f11436 0xe54321899d0e31 0x110c24a886b0ca2 0x13c419a85830bae) (w 0xfcc17983c109fe 0x2f4401f801d1186 0x762fb885711de 0x26da01fc1bf0435)) (q (w 0x29ec155401d803a 0xf060c48be48557 0x2c0459e833b0759 0xf044fe87490c7b) (w 0x1a121e0c189003a 0x2bac15786d5980e 0xeb402b805d0ad6 0x6fc288405d8012))) (q (q (w 0xabc13281e904b6 0x200c11880a914c6 0x2f441e0843b0cba 0x96e00e82ab0562) (w 0x110c50385591005 0x31e415582b104b6 0x96e00e875100ba 0x7412d863d0ea1)) (q (w 0x2e3c28d87da84b7 0x96a1e0caeb075b 0x15642e7425b90ae 0x10f41c884431006) (w 0x89c1e080570882 0xf062b581ef055e 0x31e2220c57b1139 0x2ebc22085250782)))) (q (q (q (w 0x6243a882ab0562 0x96c1f983ed003a 0x2cf40f88bb284b7 0x74477825b0ea2) (w 0xf062d48a0084b7 0xcfe21e8a1b067d 0x17419f8b530781 0xaac2db857b0c7a)) (q (w 0x2f4400e825b0ea2 0x13ec2218a7280bb 0x1e0a12dc4f1087a 0x12ec1eb42ab8a3e) (w 0x185c30d86391046 0x1a940c180fa867f 0xcfc5198223119a 0xc2c18d8bb10b8e))) (q (q (w 0x2a41d180a31186 0x1cac363872d074e 0x1ea43cc8c4d0f56 0x75a051c3910a3e) (w 0x197c33181bb11ce 0xe8c185831b0cce 0x1e743f387e90c4a 0x156429083910146)) (q (w 0x2b142c182b910b6 0x994139827704f2 0x160c15c885b14c6 0x139c2ac825b0676) (w 0x147c3d940a393f6 0x23bc05181d78ff6 0x17433488c105e6 0x2a640c48bd1003a)))))) (q (q (q (q (q (w 0x96e2a188fc8147 0xc6e193832901f9 0x16dc21d825b05e5 0x96e00e8bd10146) (w 0x7e4193c1bf15a5 0x7e65a9888d13ea 0x10b437382b7053d 0x232414f43298f06)) (q (w 0xca428f878d117a 0x7e447b81e50b06 0x11bc24a865b0b9a 0x230c1f9825b0886) (w 0x1d4448485b70af6 0x624477805d0146 0x762fb801d17a2 0x200a02ec8570a71))) (q (q (w 0x26dc63c844907d2 0x28e54c88571186 0x19720fcc2f50e69 0x1b9212dc123024a) (w 0x2fb217ac79708b2 0x29ba194c00900b2 0x2f9427785591176 0x46c4018c79065e)) (q (w 0xca612d83290cba 0x236c0cd82650141 0x156415c84591816 0x2f9427781090ea2) (w 0x47c4018c79065e 0x230c1fe849100b2 0x19741f6818907e6 0xfb41f988c30882)))) (q (q (q (w 0x624051825b0652 0xe5457b40a1803a 0x18ac3a387310147 0x233c3ec41098e6a) (w 0xcd427d82b1084e 0x7c427c84f30156 0x194c321868b0ea2 0x46457684950ca2)) (q (w 0x23bc47881030212 0x20540348ab28213 0x1d4449b81f1043a 0x1e6c3de86e90e16) (w 0x1ee45db87850e5e 0x42417483f307f6 0x284248818910ae 0xfcc42d4109803a))) (q (q (w 0x1ca439882c108b2 0x193c292862b0e8e 0x23c408481210246 0x284477801d0312) (w 0x23bc478801c8213 0x28c3cb411f8142 0x7f42fe40a38f26 0xb8c14e829f04ee)) (q (w 0x157432d861f0b9a 0x281424a885b097e 0x66e51f82b90892 0x28c0cd81f70ffd) (w 0x230c046810309d2 0x47c0fc8247136e 0x28e00e81890212 0x294051857b121d))))) (q (q (q (q (w 0x42408f81f9015a 0x1492051c01d0312 0x230c4b68aa1015a 0x47c05183f307fa) (w 0x1cb2051c01d0312 0x216a08fc6250a3e 0x1e5c37282f50576 0x29ba0cdc76b0f26)) (q (w 0x147c37341f78582 0x7dc12dc6f103f3 0x17f40fe829e83ef 0x196c13b80410b9a) (w 0x1e843a087190efa 0xb0428482fb1302 0x12fc37b855d0ab2 0x46c0cd866903ee))) (q (q (w 0x23c4081811f011a 0x69c21b408d91de 0x230c4b684411542 0x2341f683f307fa) (w 0x28408480a311e2 0x23bc00e8189048e 0x15ec1f48bae811b 0x200c27785b70896)) (q (w 0x7432e811d0b5a 0x23dc47881a68143 0x745e880a10147 0x2eba050c08d11de) (w 0x112c2bd8965072a 0x16b440184ef0b6e 0x23dc1538ae08213 0x42408fc8ef09fe)))) (q (q (q (w 0x40c5e880a10232 0x47c02e808d003a 0x176046801d17a2 0x48c09280a30cb9) (w 0x234477801d00ba 0x28342eb405d97a2 0xbcc27f88f109e2 0x2f4404688ef003a)) (q (w 0x16c408d82d68143 0x13c4073842f034e 0xbcc27f88f711e2 0x23bc046805d0142) (w 0x17dc00e8bd10312 0x22dc0b688c0803b 0x741558a8080bb 0x5b445b408d8312))) (q (q (w 0x2f6a00ec01d011a 0x1ed2046c60d0572 0x261414e40a18a3e 0x28e30e861105c6) (w 0x1b1a050c0a10ff9 0x7bc157410982ca 0x66e2b2839e823f 0x37e2bd80df1585)) (q (w 0x1db20fbc3a71201 0xaae38486e70fa2 0x92a174c67f1209 0x292c27942f584ca) (w 0xca66068bd685f7 0x1b1a197c82f0495 0x235416d433b87f2 0xc2a19fc2f105de)))))))) (q (q (q (q (q (q (q (w 0x57c34c439f8fde 0x45421243a382d2 0x10be40e864507d3 0x1c3a21bc99b18b9) (w 0x110662986cd0eb6 0x1e3a25dc5270f4d 0x1a92274c7df02da 0x6063d387830302)) (q (w 0x1b94361815b0e0d 0x13ce0b286b689df 0x206228dc577112d 0x2d2a292cba70186) (w 0xc0423f45278982 0x21f42a9453985fe 0x1a4c1e183cd0b9a 0x13ec1ad85a308fe))) (q (q (w 0x289c3a845438886 0x173e1aa868c8abb 0x2342a1865313d9 0x5b408a84430572) (w 0x150e28f87ce811b 0x1aec460808d136d 0x23628d8577116e 0x175e08a8a6507d1)) (q (w 0x5043a18b6f05d5 0x29f42e7825508fe 0x1b2212ac4830ea2 0x25da2fecb0d1262) (w 0x952312c005014e 0x154c3128239137e 0x173c23f83c3079a 0x23429c857705e6)))) (q (q (q (w 0x236334851b052e 0x2f4212ac3850959 0x14643d2408d811a 0xa1443d45398fa6) (w 0x18f626189208c57 0x179c32ec60d17b5 0x1a3628c880a8cff 0x2f42279c15f09e5)) (q (w 0x2dac28a46df8a5e 0xf7c2bb88c51026 0x204c36f46e9925e 0xd6c2bb83df118a) (w 0xf24497849b08fe 0x204c5b5408d811a 0x1bde1c2897c8dbf 0x1e0c38481690d49))) (q (q (w 0x1bb40af870e8dfb 0x1f7a385c1790f12 0x3e238cc7a70a3a 0x27d2393c0b701ae) (w 0x122c35d472d89fe 0x2952398c92f0e5f 0x9cc2df42ff85fe 0x89c634865a8b7f)) (q (w 0x2c640cd84970562 0x173c297848106d6 0xbfc2bb844309fe 0x23438f8bd10922) (w 0x12440468881136e 0xc2c3968bd08e6b 0x11ee23e852708f6 0x23417987310e6a))))) (q (q (q (q (w 0x1cc6039839888fb 0x24bc245847b0e15 0x11f604682f308fa 0x952007c15d001d) (w 0x189411c4255832a 0x173c24083c30336 0xbfc04682970aee 0x66e5e8892f0916)) (q (w 0x2d4c0478bcd15a5 0x11f40cd82d305d6 0x14543a88297011a 0x1cd423d808c8e6b) (w 0x12d43a1419b8336 0x122c2bb85cf0902 0x1cd638f829c88f7 0x27c413d81dd0ab9))) (q (q (w 0x14bc4d48b1912d2 0x220423d85cf09fe 0x2f4424582ff011a 0x11ee0cd892f08fa) (w 0x241c5a9808f15a5 0x11f4046875105a6 0x66e5e8847b0336 0x2f4223dcc290f05)) (q (w 0x126c1e484810b9e 0x66a23ec92f0336 0x28445e8449b8dd2 0x23423e89eb0936) (w 0x66c49783df118a 0x2584212408d8aee 0x196c2e6871f0e6a 0x1cda0cdc6510c86)))) (q (q (q (w 0x5c436e410d821a 0x109627784f30d72 0x11f62bb88970905 0x1a12241cbfb0f6d) (w 0x50460482ad03d2 0x69c4e3413d827a 0x2e3a0a0c11d0232 0x4640d3449b8a3a)) (q (w 0x16641e8a4500b2 0x6aa277c4090959 0x160a279c11d0232 0xac456f455d811a) (w 0xd4445146e985c6 0x10dc298435b86b6 0x7040d28aaf00e6 0x29f4342821b043a))) (q (q (w 0x2dec2a9823717a2 0x11fc29383c3079a 0x15dc0f8851b06b6 0x25fa21bc55d05e6) (w 0x1d421e4c3c30792 0xc2423f4437886e 0x5a44dc4307860e 0x2dc44e385dc8a4f)) (q (w 0x154c4998237027a 0xf0c1e783cd0e86 0x7c41ad847f1452 0x11f43a883070aee) (w 0xbcc21b851b0b06 0x5d434d408d811a 0x244419e413d8dba 0x13fc29788a31336)))))) (q (q (q (q (q (w 0x1d441ad848117a2 0x146c179855d011a 0xc1e23d87a682eb 0x2d9221bcaa90ebd) (w 0x15741798751059a 0x2f3a046c08d02ea 0x229a0bac5f309fe 0xe8c09e447b96e2)) (q (w 0x25fc1e483e0827b 0x2be43da43a3811a 0xd941ae898a8793 0x54c1b0849686bb) (w 0x192c32185ed0ca2 0x8821aec35d084e 0x244c1d14221804e 0x29ac26f858a8747))) (q (q (w 0xf8628584df0512 0xca62cb83290e05 0x293a23ec4c111c1 0x1d4223fc5710986) (w 0x22141ee451b9096 0x21cc48d847e8abb 0x11d4231869d0982 0x11fe2b8856108e2)) (q (w 0x130c2c784dd10e5 0x15c42b0847f080e 0x1d64523870888ff 0xaec3bc458b8f46) (w 0x63449845978de2 0x87401481c88bbb 0x15403b821e8e3f 0x31b43b641c98392)))) (q (q (q (w 0x1edc37387090d8e 0xdf429489a88e6b 0x1d064368a748e6f 0x8723a3c28915a5) (w 0x55218fc21b063e 0x13b4574474980da 0x1df640b8a2e8e9b 0x2dac25647859082)) (q (w 0x164c26e80948f27 0x4140a940958b2a 0x37e24680de8f2f 0x26e1da809b0c45) (w 0xef61de80910c45 0x304077809102a1 0x3e4409808a8123 0x188e0048b608183))) (q (q (w 0xafa3cdc5ed02a9 0x73617382e3039a 0x2dea15fc27d130d 0x8c45c247a18722) (w 0x14e12880528463 0x28742ac8889123d 0x1e862ab87a084a3 0x123a3d7c559123d)) (q (w 0x15740ab47bd8246 0x14bc47787368fa7 0x307239bc4890a5a 0x2f8442a47df8826) (w 0x13862708af08fdf 0x22a3fdc3950851 0x138418548038426 0xba6174853c89c3))))) (q (q (q (q (w 0xcf2322c6450851 0x15d44c1435186a2 0x206647c8750901b 0x206e00580071061) (w 0x1543a8482f9686 0x215e18f87509063 0xa7a38fc71f0435 0x286a104c2090402)) (q (w 0x8ac47d486b88ea 0x11e40c584a890db 0x21f641b875090f7 0xcf2440c86717b1) (w 0x228c3a848858012 0x258c0b287889113 0x16cc2b3850e912f 0x1a1c376450f8a1a))) (q (q (w 0x2c622b3c7890ee6 0xd3c4d4489d89fe 0x1374446434f89e2 0x1d2a453c58f0b56) (w 0x125a3a5c2f31636 0xc1c3b6836b0336 0x1e943d382cb18ce 0x110c23f8b710b66)) (q (w 0x265c26e88a70562 0x28f4457856115fa 0x13fc3d584b711de 0x28f45cd419b85e6) (w 0x66e179819b0e96 0x2afa183c1650a49 0x7c437444b78506 0x3d454484ae8a4b)))) (q (q (q (w 0x22e031808b0072 0x1d6207ac05b06a1 0x31406886c71116 0x1e0a2d9c7ab017e) (w 0x3141ec488b9846 0x17ec0f348a787f2 0x7fc0268343066e 0xa8414e83e90852)) (q (w 0x19cc33885cd0c92 0x1d62026c1150a7e 0x20443d843378456 0x19c6227895c8bf7) (w 0xaac113829912b9 0x1c243b681150c1a 0x24f214cc6e7089e 0x17b4171882102ca))) (q (q (w 0x1b9a410c1650c3e 0x15403b48af82be 0x1d2202ac801037e 0xbc2400c6b7018a) (w 0x22f60f88adf160e 0x222462c5250ea1 0x2da2044c075006a 0x1042466c2ef1556)) (q (w 0x1252467cb3f1512 0xa1c4a948d58892 0x2f61e780bc91cf 0x2b7a156c2c50559) (w 0x2d9247dc1e90586 0x2bc11e490f842a 0x105e20b86f69243 0x228a37bcbc710e6))))))) (q (q (q (q (q (q (w 0x23da49bc5050672 0x61c467493983e2 0x233e090843e830f 0x254e10e862300ed) (w 0x2b5c12585810a79 0x220c325860901a2 0x14f61ca86470cde 0x255a2c0c9130951)) (q (w 0x91447146478cf2 0x3bc0e980130406 0x55407882e70122 0x9161c189128407) (w 0x16fa325c4ff1145 0xb941718223044a 0xddc1bc85c08b7f 0x101c2b983a28cdf))) (q (q (w 0x1c5a451c48b131a 0x2d1a471c6f502be 0x80c171495791f6 0x25760f4821a8407) (w 0x264a4b0ca6b14ed 0x9b43b54965872a 0x41c37949698efe 0x25de53f875092db)) (q (w 0x1f424bec27f05e1 0x8ac49d898390de 0xce0e980329277 0x22640f482c31759) (w 0x261628c86a483a7 0x21fe1ed887f0495 0x4145e04987818e 0x24b40cd47d18fa2)))) (q (q (q (w 0x92c43c8a2e9317 0x264e1b383da931b 0xe2a0d7c2b3035d 0x217c24b42b3929e) (w 0x9ac0b28a668717 0x3ec1998914929f 0x15c5a440f781ee 0xcce08c814480af)) (q (w 0x2456068855d14b1 0x6a24b0c57512c1 0xd3a0d4c25317ce 0x6a43a8425391a6) (w 0x1f740b386d28353 0x225c387499b8e26 0x1a5a44bc9630d9a 0x6a453649a987ea))) (q (q (w 0x1d440f7821a8353 0x1f820d4c2590352 0xdd43f0425998c6 0x214318437586e2) (w 0x137c4b0408582b2 0x266413049618506 0x15d4342828312c2 0x1d424b0c1a90466)) (q (w 0x241c34241d383a6 0x241e0e982c70be6 0x1d4401f8b5316d1 0xa8e1758bd10546) (w 0x14ec25887f50fd9 0x2d442c386790d2a 0x2e3426283fd0fd2 0x2dc43648b630fe6))))) (q (q (q (q (w 0x9f413d86850fe2 0x8cc11382a304ca 0x2582151c90703a6 0xa8c2bf827f159e) (w 0xa8e2da81d3120e 0x30521fec1bf1829 0x9fc2da857f159e 0x22641fe87508963)) (q (w 0x16d42bf8acf07fb 0x1fb613f82a3165a 0xa8c2da83fd04b9 0x2c04288851487fb) (w 0xaba052c1b7014a 0x2940d281ef0c46 0x26ec2da825f04ba 0x131c26285a51132))) (q (q (w 0x1fb415183fd0e9e 0x301c4ab8750814b 0x280c04640a5814a 0x153c215869c83df) (w 0x289a151c5b50e86 0x2e6a13dc1bf04f6 0x9ec1fecad3180a 0x29f45e8442b8ea2)) (q (w 0xbca288c2f3098f 0x14bc0418abd11a2 0xbc45e8821513ea 0x1444510890304fe) (w 0x2e52288c7510856 0x106453b45a583b2 0x6541784743850a 0x1fb606383da8e9f)))) (q (q (q (w 0x15d40c447f187ea 0x1a123f9c5b70b6a 0x98412f8899037e 0x255e4c1895e920f) (w 0x270c2f382990f65 0x9f436387351746 0x25f4178815d0f6a 0x16d41c484a30d4a)) (q (w 0x1db408a848b0f46 0x1b9c3db844f0e12 0x1fcc28884890f4a 0x2e8c2f285e684fb) (w 0x85417782bf02b2 0x113c13e852f09f6 0x1e943b687090f6e 0x1b9c24587a30912))) (q (q (w 0x9f63f985110bba 0x9f613e850b1211 0x9ee5cd827b0ea1 0x9f65e887f304fa) (w 0x241c0d4832704b9 0x15d413f88cb1132 0x6a60d482608533 0xafe13f8575165a)) (q (w 0x17ac2fb84a10149 0x2cac15f897d04fe 0x12c42db40a584fa 0x2cac0528b89057f) (w 0x6245e8827d0aea 0x9ec0e9827c814b 0x2c5c3a840a5814a 0x9ee014848483a7)))))) (q (q (q (q (q (w 0x226a084c1090e11 0x24a410685a516e2 0x29140ec82330af2 0x8cc2bc825f04c6) (w 0xc9e153871484fb 0x6a62ba81a904b9 0x1d420e1c1c30506 0x1314632448595b6)) (q (w 0x1c1c0ae86a28943 0x66a09ec13d0dca 0x12340fb419b8a16 0xa8e0f782a283ef) (w 0x286a181c303149d 0x1406f446b88d6 0x12c60db87de81bf 0x1fd2262c74b17a1))) (q (q (w 0x2d4c36f45a5921e 0x17ce2f98b188bcb 0x1fba144c28905a9 0x67c50f42d5836e) (w 0x189605786248dbf 0x262a372c48b1089 0xbdc04d47358a16 0xace18082b28137)) (q (w 0x73217bc4c31571 0x122c072419d833a 0x22e0dc808a81cb 0xa2200ec57f0039) (w 0x2447541cd836a 0xace18282b28513 0x3921d1c48b0745 0x60c04540e58aee)))) (q (q (q (w 0x60e14380068117 0x1d2e08b804314b1 0x47a3d9c3f30cf9 0x2184601411f824a) (w 0xc562678314824b 0x622267c18d0951 0x131c3fb41898856 0x29428e851f0312)) (q (w 0x62648182ee814b 0x1c34280e304c5 0x295a215c00d16e6 0x2d3c00547df858e) (w 0x15d415f47ef969a 0x25f405242bf814a 0x144628887f2908b 0x26fa14cc2990149))) (q (q (w 0x14bc25288e10ac6 0x2b3c11f82bf042a 0xbac28885750afe 0x9fc5e882f10532) (w 0xdf404a423f814a 0x2e0c07188a31342 0x1dc004823f04be 0x2b3c3a7830300aa)) (q (w 0x14444598bd10afe 0x29413f857516fe 0x294510820d043a 0x2b3c595896080ab) (w 0x142c2ba827f0afe 0x1d42071c0a517a2 0x63407182db00aa 0x14444228a210a16))))) (q (q (q (q (w 0x14c2071c0a517a2 0x21145e88b31094a 0xafa11fc0a50a22 0x2945e8823f09be) (w 0x6d402a81c6847f 0x15d413f80e3047e 0x1b643664055814a 0x14744b640a5988a)) (q (w 0xd72071c5ad06ba 0x23d447c41c7820e 0x29fc2a3823f9606 0x9fe24687510b06) (w 0x107c3428b8b12f5 0x29fc54d89290592 0x2f44378858303e2 0x15dc13f87510a3e))) (q (q (w 0x266a13fc48d169e 0x1f740ac8a811556 0x212443c85248533 0x1d8c46081bd04da) (w 0x8cc156821b044e 0x1bc42c181f114fe 0xd740e38103022a 0x1f743a888b70532)) (q (w 0x1ffc22487db0a3e 0x1f7447e8a7d055b 0x12343fe8bd10f9e 0xafe28f81ef0916) (w 0x189c0158b171865 0x13545a080770a8a 0x212c1b5834f0702 0x1fbc546829913e2)))) (q (q (q (w 0x2d3c2bb84ff0aca 0x122c3ee8557091a 0x1f3c3ee8a7d055a 0x122c24687fd17a2) (w 0xae15f87510a3e 0x2c6c1ef89330fdd 0xab624685770a9e 0x137c2c8874d0a59)) (q (w 0x14bc5a484f4857f 0xc0e28181eb109a 0x15dc15682bf0fdd 0xac5e8848d0606) (w 0x45413f42ad8ea2 0x11241ae81c70206 0x15843f787ff0532 0x1f3c3ee8303055a))) (q (q (w 0x122c246802b17a2 0xae3a8851f116e 0x13a40b089310de5 0xb2456d41c782b2) (w 0xd7407181150ef6 0x38e3a8851d0b5a 0x30ac225808f0de5 0x16b428a81c701c6)) (q (w 0xbca071c7190a3a 0x1a4302402b8056 0x14bc0ee84a0838f 0xdac10e821f0a62) (w 0x194c420849700d2 0x112c15d865d0bce 0x71c5a0427f82c2 0x1fbc54689f106d6)))))))))) (q (q (q (q (q (q (w 0xc0c3d2827f0f6e 0x6045f1829e838f 0xe0415882d303ca 0x13fc2b285b109ea) (w 0x60608a87ab11fa 0x9fe15c867f1085 0x19441588aa5092d 0x11242f388150cba)) (q (w 0x1b1c55587ee855b 0xafe420884f02b2 0x1e0c02a8759055a 0x15c0c087b704fe) (w 0xc0c3d387a506d6 0xafc3d2405780d2 0x1543ac83030f4e 0x154c0f086848303))) (q (q (w 0xac41c8855705d6 0x1a2c32e83e90b3a 0x13ec0c085e71156 0x9fc3c185310a5e) (w 0x1eac3d387a50892 0x2a343db41818606 0x15e03480570302 0x2b941808a8f0c49)) (q (w 0x2f5452881a50ade 0x13b40df81d90382 0x87c29689f103e6 0xc0c3f78b41043a) (w 0x1e9c0e386e700ae 0x22dc01582f30eda 0x15dc246848b03de 0x1a4425d838a80af)))) (q (q (q (w 0x112437385a3058a 0x13ec1b587b70c0a 0xac4296853113e2 0x23e45b2831f00d2) (w 0x15c0f887ef142a 0x12343d288b70606 0xbcc245802b0f4e 0x14044f3402b97a2)) (q (w 0xae015875080af 0x60636580c30eb9 0x1db20e3c1851261 0x7be38487a5022a) (w 0x1fbc0f5c1eb0e3d 0x2e84316815284ff 0x140048076855b 0x1d4406e8b90857f))) (q (q (w 0x5640a5870a8717 0x107e4b4875487bf 0x202202bc0571399 0x9fc3a844a58a32) (w 0xf2e1e5856e84ff 0x13a65e48215132d 0xc1a288c26d145d 0x1db43c186c70572)) (q (w 0xc7a2a2c75903de 0x151e297853109da 0x1eda2c8c4030e4d 0x1d24354459d8892) (w 0xb043c046058eb6 0x1e92312c8bb0dc6 0xae4434459d8b3a 0x17d62fa86608c4f))))) (q (q (q (q (w 0x13c627884a109f1 0x14b227cc53511dd 0x3443894653968a 0xec04e46618ec6) (w 0x141c4688afc8077 0x2b5c57f8660813b 0xf5c51183d907ae 0x1240fe86de87af)) (q (w 0x1c6a283c29d0536 0x230a33fc6b904f2 0xbe1f683f3005e 0x292222dc34b08b5) (w 0xaca01ac075006a 0x2462159cb150712 0x1b6623c887b1256 0x252437284050565))) (q (q (w 0x1bfe1ca86fe8567 0x2dc2393c51f0d8d 0x23bc16a847f14fa 0x11d423882f3139a) (w 0x193a16acbd108c6 0xec439400f801e 0x11e40db82871282 0x3a201dc47508e2)) (q (w 0x1fbc1d641b783a6 0xeb63c5887283a7 0x11fe23c86ef10e5 0x24ca316cb9f0c59) (w 0x13fc179464f8ac2 0x1b9c15b87828e9b 0x1dee59482f28eb7 0x2f4417988ef00ad)))) (q (q (q (w 0x57c5fb47818912 0x191a156c2ad02ae 0x26c4482478b87f2 0x17242f3860d0496) (w 0xd8c1ee47f38bd2 0x202647e8bd087bb 0x2f4402b847d1519 0xb5424488090aca)) (q (w 0x1a7a2b2c78105e6 0x126a3c0c75702d2 0x2a41d8449b8fde 0x202605c80f907a6) (w 0x2cfa420cabf0ea1 0xfb446a48458326 0x42608487829097 0x21a6109820f1079))) (q (q (w 0x220c1ed835f1055 0x20ae40a86510bd2 0xe5452f88ad14e9 0x21ee5c88c1690f3) (w 0x93244cc5351459 0x130c23d419d833a 0x15c42a8447b8c9e 0x193e38f87508aa3)) (q (w 0x24ba1dec3210779 0x15dc4f0489b8056 0x29fa456c48d074a 0x105c48948b3908e) (w 0x11ee274847a9177 0x1e4435881690e2d 0x1e063c087029197 0xfa61ca853d07d1)))))) (q (q (q (q (q (w 0xe3455e83550871 0x87a475c325074a 0x454214490396b2 0xb043784429872a) (w 0x29743ee49078ffe 0x2072487c7bf0ffa 0x2aea48cca2f102e 0x316c49e492b800a)) (q (w 0xb8a36dc6db0e3a 0x2a413e42198432 0x15e449f83ab015a 0x7144ae40a98466) (w 0x13be24584ee925f 0x160624484170b01 0x1b9a37bc5650ded 0x187c2cd437b86f6))) (q (q (w 0x24aa2cdc6410c72 0x1464373495d81b2 0x1136226862892bf 0x144e0f885a50a25) (w 0x1f722d2c861145d 0x15d432c486198aa 0x258649887768cb3 0xbc44ea81e115a5)) (q (w 0xb3441e496996a6 0xace0c582b2859b 0x30c521826f12dd 0x12a44a2891a92db) (w 0x251609089b29237 0x122459f89130821 0x11845e9891292df 0x12aa230c489081e)))) (q (q (q (w 0x9bc12647938f26 0x1fb61fc87ec92f7 0xf0447e497d86ce 0x262e106871e9307) (w 0x14ba44ec72d1139 0x15d412f45f38be6 0x614555425f850a 0x265e0e2801c8aeb)) (q (w 0x1e1244ec89d1519 0x219c544499980da 0x158c58a48678bca 0x26ce0b187489363) (w 0x1b4a3a5c74b02a1 0xf0c2a949bb8e4e 0xc9448943cd879a 0xae44ec8a2e864b))) (q (q (w 0xc96192808c9227 0x17341dfc3bf15a1 0x75a4dfc22b0c12 0x2d94179465d8cba) (w 0x255434f42c7858e 0x1acc03687b492ab 0xb1e16387508d67 0x11de23988e108ed)) (q (w 0x130e2b984c30745 0x3f418d80250079 0x30c4dd402587c6 0xc6e23185e2807b) (w 0x5422aac55503ad 0x64c20845e38fe6 0xf9c2da83e28823 0xf9e2a085aa87c7))))) (q (q (w 0x75a2a0c97903ad 0x2d2454645518aa2 0x2f1a3f9c2dd0c96 0x122c2048581011a) (w 0x57c4af88e28b03 0x22bc3c148939126 0x224e4498890915f 0x57c457851f0de1)) (q (w 0x2962471c8c1116e 0x19442f686391326 0x1c824bcc0d10cb6 0xd3446385ef157e) (w 0x744136820509f6 0x2a1c09c85a304ca 0x177c344894d05ca 0x102c2c10c2e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,125355869667463),(5,125355869667467),(6,125355869667475),(7,47153494062834282639138847),(14,999899731583770721),(17,900812295659192457),(18,36890458415883496521294012752573137040),(21,16309280983),(22,1094477526137757831),(23,8966103982366392066137),(25,9740205157030922625030),(26,52896887902251792209158279),(29,76472860120860096462061721),(30,83566574952471),(31,100617059385513),(32,2535548817783202240660741470543901),(37,9335137994165783757000),(38,2332739577330310856690096788619295),(39,544755279439118145865691332752),(40,66497229585940075653529739),(41,56524108186546137139044491),(42,1581239),(43,1139543212648317146),(44,8965964399369407144070),(46,12885696545),(56,193138594659002634868287946758),(60,11678122127),(61,117659959230615),(66,8265006114225056186401),(68,7674633752569162375303),(69,68009752032118603607384209),(70,133605495619799),(71,139104395567261),(72,708186330525489717430808944659),(74,616568497394383259598470086840),(77,2028471242300489109506482273075206),(78,9335174031210683383981),(79,8117414157133615882380),(80,2031736),(81,8681480432176133911903036615426074),(82,1008892088638775327),(84,8966135553199758074039),(85,103366643761299),(89,136125575894832257351907518491613175422997),(94,121506505072786),(96,4624936607492623158634518515122312),(105,1053928081221984347),(111,120410953146515),(113,8634085152670979055647),(114,73450914538247790649860296),(115,136355617013933),(122,121510666264731),(123,564567458592767445992035500180),(132,105563317452833),(133,626472622208528154501192302766),(134,8377244306560908820678865173569565),(139,1825580289944514897476308764278790),(143,986391134678147211),(146,11843354684208932642848),(147,102265051635847),(148,8412697185146203603100),(149,119859250954395),(150,3383607),(155,1085497267871031508),(158,105563586428961),(160,842269348123074694),(161,121508719665298),(163,544755278406032920444406988938),(167,2089306092920087586909012038434833),(183,85772108693537),(186,1139543212648104124),(188,105563586043937),(192,8043600154838469697559),(193,8412584594056007590023),(195,8892357587953001930905),(196,869290946961080462),(204,123155772473377),(205,1139547611097399374),(206,67963272423137599515183106184116961302),(210,91819019944070),(211,94018043199622),(212,1121499123901980838),(213,124804368777350),(215,1000285777286429109445917474850),(216,92918531571846),(217,95117554827398),(219,117659959222418),(221,194620672491619),(225,1121499123834757255),(227,106114483200153),(228,819751350724329606),(230,1121528813333258409),(233,14631141544),(235,1982578),(243,1342130966025822218),(245,1058445979735662760),(246,1058470169796780186),(247,119859250315291),(251,990912328974688403),(252,10469826588),(257,239478555724302879372056982676053456799775627191435274),(258,308317657348051971546421824742708609398181920956981274),(260,1414190210337841178),(264,37389040611228483354066910387989774470),(268,792352958149339777467081490464),(272,824254950485975175),(278,11289920813158069854226),(279,2312442300355490579888528234397714),(280,842273747041968275),(284,102266796662930),(285,133053390700723),(286,133053122240658),(287,1058470171877269679),(290,8892357587952935330001),(293,11437499272096421175318),(296,309521584070549423609117614102),(297,76171182131347190468714668),(298,8302034751047320739985),(299,86446092146664836478844960),(300,8855446079355061403737),(301,1277980),(303,1121496924475826326),(312,11806208973589042167833),(317,1094477526070321287),(318,1094477526070411414),(319,129207247487144),(324,1094495120404111499),(328,1116998273120755879),(332,123156644544545),(337,1099011914909606109),(341,11585393033590585540658),(342,47524322875173045015193450696895840270),(345,8412728729587934273681),(351,9866182799),(355,16980123835),(358,9335146978823103660189),(362,16980386013),(372,287236849089221411937397956634),(377,234),(378,11437814554856864014358),(379,623997044508990756546099708104),(380,1080949682677350433),(381,129758144512187),(382,14942313105852063088706),(383,1008927827197239452),(385,1085496717443719341),(387,2398346975798534291481),(394,98531328466168114862940166),(397,1139534415481421978),(399,128105319882922),(402,8966144564247773503697),(403,986392234793754779),(404,117659959230487),(405,9298280544713001541833),(407,13909362977973501091862),(409,56826413324833400558870668),(411,819718359335002163),(413,684613669787197518),(415,623996740321928747606865051800),(420,12765583798204147130397),(423,1062978719844090065),(424,121510666264714),(425,129207784546474),(429,1058467422225785007),(430,29319845736435318991872026),(440,131951059804241),(442,131956428898385),(445,16107405340),(448,1085492868750647441),(453,1004420926685913241),(460,7084207325725359611937),(461,12470512453668838203410),(463,1080980472493310064),(465,74357350635028732490473672),(468,8966117539901095518355),(469,74357904041852894002430098),(470,9335065932722649694272),(471,11806461178465904492561),(478,136128400686889749762659555718424179056646),(479,6369444191265729078415270944890930),(480,9335137994166387826877),(483,86446239585456102966550550),(484,1135043461780512846),(485,138555110105305),(486,1108019113828720818),(491,1540331134025130066),(494,12617964804670193491990),(495,67707963330606158870315041),(496,9187586567272771625129),(497,972895731106496662),(499,76473671876702175414157482),(500,299616249518986732075724759071),(501,8966144560948835467414),(510,11745460392),(511,8892357587952868188320),(513,1026940026482163865),(514,1026944424662982860),(518,10588822942266880737311),(519,75264524628598619127906464),(520,72846193360510996046160025),(521,1121521666105114777),(522,76473745596118427655340192),(523,1013431975439179921),(526,76473708761182573084483798),(527,9150449853955188408377),(530,105563586494497),(532,104576326557677776622018591),(533,74357350585468242915295384),(534,102265051004955),(535,27808651527885493341773846),(539,1008906376451637281),(544,123155504037921),(546,1085495066498539680),(547,6862891410292029530143),(550,1010196854678500961020067512386),(555,1115169304938632429110081844723050369817632774),(557,2211030263823540322784191168659484),(560,9187564041576979849376),(563,1139544312226996437),(565,9335169527061702992077),(566,1026942225773822109),(571,616566985757479887895876862109),(573,9335174032860487844056),(574,1085492319867273425),(575,1139534415615557660),(577,1134992873239355453),(578,12617998509),(589,119858311528527),(592,15906201768),(594,136355548954703),(600,9187564038826791084185),(601,3579064710499651502097),(602,1917155),(603,1121518915044106409),(605,123158187851809),(609,9187491980134047211720),(610,15168020558),(611,16644923565),(615,8302034753247350628509),(619,2454431560583041301546289728946210),(620,27808651527870649867649038),(621,13282160193960348811304),(624,8892357587952331227305),(625,131957033337000),(626,136355079848104),(628,1139547611231649965),(631,1013428127618302105),(632,129207784521896),(633,1022419930287661190),(635,15033311328),(636,1859699),(638,14905473674646081077292),(643,6368939089060312379133258705018920),(644,12987070831177165439005),(645,139104932995265),(647,76473745654651475627057297),(648,96718677800160054364004384),(649,9298240006267967332527),(650,1966314),(651,11806461178467179749408),(653,15839617163),(657,36574175444400737622622240),(658,96722736381154319414001696),(659,10551893430268634284049),(661,76473745654662473696542925),(668,16107913306),(670,859166961513258265664530341919),(672,16711925874),(673,14630469711),(674,539799892430775836179811647519),(675,8892389114248965832879),(680,9187577551273732784242),(682,1108009767241400434),(686,1292580927314640918),(687,13724918087124272185396),(690,16980386015),(691,792349332072929274772731658272),(692,138555110105330),(693,100617059377291),(694,138554908754131),(695,138555110105300),(698,106114214764697),(704,73450656270314458315956369),(705,1523770),(709,64684246315537051739750414),(712,564565645203929936007949082760),(715,837755300987322429),(717,849264650346164774728439889952),(718,1135026959375114318),(722,13023964301730452537376),(723,14630576218),(726,15705260122),(729,601706263606995279714734825495),(732,14351864145614343323654),(733,4464580488031405129753),(734,14647012050793696149510),(735,7870367244415686452791706793541649),(736,14315123807345938333762),(737,14942159955973048975366),(738,15089733908562725388294),(739,15089887040847405711394),(740,3449143),(741,3514655),(742,3547451),(743,16175046861),(744,3285257),(745,1135030261869674529),(747,27808651527886044909617183),(748,3514649),(749,3547417),(750,123708011552925),(752,3416349),(753,477879613958434222971333853206),(754,16175046873),(757,9187573042176412975271),(758,3547423),(759,277331515939561726010775109666),(760,3187015),(761,1139543212715212988),(762,2957667),(763,16309272759),(765,1966158),(766,9187487461137498480736),(768,36574286084320138514333728),(770,708169407630230618701450911766),(772,3547447),(773,3383611),(774,3416379),(777,14020088512500852293692),(778,80273610948638),(783,3547457),(784,14647165200672710262850),(785,11745321099),(786,1135009371148263485),(787,37782916774043986778521632),(788,15052993570294320398402),(789,1121514516997619865),(790,981886983817388059),(791,132506923434157),(792,123158188392481),(793,3383631),(794,3187027),(796,3383639),(798,9187586568372216332488),(799,3514711),(801,3383643),(802,1292583126337929242),(803,124528251687765581851271193),(804,3514715),(805,9335137998013403193519),(807,12215206056),(809,1085495067169734827),(811,1589839395187032124),(812,9113515811417938247800),(814,8458373909005213131386417303740447),(816,100062403944471),(818,8412728729584041926801),(819,122408351372412926619615298),(820,2064508),(821,37783396497499936803749944),(822,3416435),(823,117269494288329120636485649),(824,8458373944670886119360202346307610),(827,11585118278274758623261),(829,9664323600),(830,36574286124867380446691360),(831,1116976274834137118),(832,113949523036384571416559630),(834,125356339462312),(835,11806208973589243494429),(837,3416445),(838,138554572243023),(839,14057504466034205032536),(842,3383667),(846,74357941011906633402073300),(853,94569275457552),(857,1116971880478400527),(861,1835104),(862,684627416971264024),(866,623986462939639826141892239392),(868,123156846411872),(871,79170139054095),(874,12013895848),(876,5132056289260196206371665603698833),(877,708177872841491408119566884896),(879,32040223802813787805122570),(882,8412728725739174199456),(884,96720965439677298989531168),(891,1139536065151049873),(893,981853445089402973),(894,105562780581921),(895,36574286205931623916429337),(896,1008912432088178718),(901,123158188490785),(902,119857236893723),(904,11544100894),(906,986391134476779675),(908,15705309280),(911,100067303571624),(913,100067102228534),(915,10201391128),(916,864771402066083904),(918,139104396075209),(919,14967038048),(920,475421870977296535680889659425),(922,76473745654670720771915854),(923,8929309628943763775711),(925,1292661194280861752),(927,86441553801710807428620317),(928,11621863147636018077725),(929,1121523865665069209),(930,1108019114164265138),(931,9187505475537685831852),(932,10551893412126692392977),(933,26125345419253054536899987026500122338348176130054),(934,16980517101),(935,123708011643025),(936,174),(937,1414234198319259698),(941,864776895597092923),(951,963872585039691799),(955,102266125484090),(957,139104463233194),(958,10588994084000791724064),(960,864791193677381665),(962,309512515282083774287235506190),(965,124528251687765581784162329),(969,1085491220154286240),(971,10551803340134145040398),(973,1950076232918024206),(976,1094477526070108243),(983,113643639274792352479641625),(985,36574286124867380379582496),(989,1117015867252736089),(990,8265145765399077544083),(995,11584825526706189361181),(1000,37781108803954885181751310),(1001,26297162157915291007500302),(1002,86445058993886516537311264),(1005,11544100966),(1007,1139516821147582632),(1014,12618117929805699014681),(1015,129207247405224),(1016,12618009843414642122777),(1017,40047760279077341355255646562741878922),(1018,1062978719843836079),(1021,12765664862997775466522),(1024,5801155429879026014521381324292113),(1025,7674696810111240904840),(1026,16644915320),(1028,332155803724378353995795301093445775597704),(1030,1121530462130856089),(1032,113),(1033,125359158403281),(1034,3383583),(1035,2629919),(1036,15772115086),(1037,1026916933852004494),(1038,10551947470165694996502),(1039,19647110820264355939139598),(1040,1072112597870639041122626953241),(1041,3449209),(1042,9335052420824926757018),(1043,26599578134303431016497166),(1044,36574286124865180886564896),(1045,710606902247952746125117874198),(1046,2892063),(1047,1058471268503060622),(1048,1360011),(1049,1107986125593690169),(1050,8412728727934975844506),(1051,1058448728514674830),(1052,8228076619822955438215),(1053,76473524293741835720483018),(1054,1094478076094898346),(1055,86441553801713007995387935),(1056,122607896027305),(1057,86441775180659589822799886),(1058,8892344075503443386521),(1059,1094477525801844870),(1060,11437526296992653131814),(1061,12987485177736650776608),(1062,1085496714558021771),(1063,10551974489564368805902),(1064,19647258443765338347929626),(1065,309514328670813196232205615135),(1066,76473450479742294387597524),(1067,15637856426),(1068,1139543212648317130),(1069,309521584070576447957808676896),(1070,9187586568372283441353),(1071,3514721),(1072,1008889886260535383),(1073,1445708812874547232),(1074,1031448022679232632),(1075,72846193360510996112998557),(1076,1094477526070567053),(1077,9335169527061703041229),(1078,34758831188952601950732314),(1079,2580767),(1080,37783211917454912755327005),(1081,1139536065151606984),(1082,139101174341792),(1083,29319845722916825407553568),(1084,284754017687192385712879280150),(1085,68916999790145688038482070),(1086,129205166981262),(1087,284752808613717738307371589654),(1088,76473450448213248302579872),(1089,3449175),(1090,119860459298963),(1091,26599578080260235488083990),(1092,129758144315579),(1093,1116998272918601785),(1094,1139536064883155144),(1095,12654903332112488210463),(1096,1966110),(1097,131954281512993),(1098,1139547611231617208),(1099,123158188458017),(1100,76171514222288359344644211),(1101,1990871),(1102,1139543212648333500),(1103,6752183951195412414550),(1104,129205167055014),(1105,9187505493131885412552),(1106,2580791),(1107,12618117929806504124441),(1108,9335137994166656278737),(1109,3416411),(1110,1094495120403849351),(1111,864776895596863519),(1112,123708011520153),(1113,73450914353572713774268550),(1114,26599578080260235488075790),(1115,30),(1116,1916958),(1117,68917073752787660265693329),(1118,8670996641473952604320),(1119,12885549120),(1120,1572928),(1121,1753174),(1122,11806974655895244832800),(1123,136355617013928),(1124,102265051201563),(1125,1080969473349779489),(1126,8412584595155720601753),(1127,8117553796212875288733),(1128,129206173802669),(1129,1135039063399211180),(1130,12987070831177367224352),(1131,1116998273120780461),(1132,8634076146023963771018),(1133,37783211921949166198521888),(1134,2332704912893443004169322554933273),(1135,3121463),(1136,1085492869623087313),(1137,12886179873),(1138,13872496542762679066649),(1139,869297543762387097),(1140,1441255788969918496),(1141,73450508682853272472133776),(1142,135797739798606),(1143,1982691),(1144,129207784136843),(1145,1085497267602423952),(1146,129207784038539),(1147,1139543212648317098),(1148,129205167054990),(1149,106115422871725),(1150,1139544862318485724),(1151,564567761230167837053526679699),(1152,8191345281055680061587),(1153,74962293209725405503021198),(1154,11585073225236054728730),(1155,1134992874849968189),(1156,139104865886381),(1157,1134973634403524686),(1158,1396207697464320022),(1159,106394622720071898432667680),(1160,129204361502859),(1161,63144820787425168969048615455581233184),(1162,26297162157928485549760526),(1163,8929066404873044705419),(1164,309512515282083774287235506198),(1165,616563056637872164008528969873),(1166,9298276039463032807607),(1167,13872496542762007986201),(1168,133055068422323),(1169,1085481872359006368),(1170,76171514222288910174322900),(1171,1013431976446238880),(1172,1094477526070542490),(1173,74357866968201517417545863),(1174,9335137998015148269772),(1175,842273747377692807),(1176,106114483224733),(1177,1121531563521802409),(1178,9076798001593970139286),(1179,9335110967619747274927),(1180,9335137998015013806255),(1181,37783174879836731571675161),(1182,10551929440923711389721),(1183,1094498968359362743),(1184,1026944424662892697),(1185,309504657042854804172140847118),(1186,986394433817034909),(1187,1292566082363932698),(1188,1013431975707648145),(1189,16926990841650492131688462),(1191,2398324455051618361358),(1192,29319698144468883111936022),(1193,788223403681251462),(1194,819734300642762767),(1195,37781108803955435071840278),(1196,29319698112917294823981078),(1197,29319698112917294823981070),(1198,74357866968201517417570439),(1199,10469908508),(1200,7121280974352293273658),(1201,105563317608481),(1202,86744892187379471762055193),(1203,900821639964467334),(1204,8892380088356604076192),(1205,1139539913509396685),(1206,36572035410387666330664985),(1207,8892357587952800628889),(1208,16926990841650492131721238),(1209,26599578080272879938953242),(1210,4503237210804313755287719671758870),(1211,129205167079578),(1212,106690950599804599530684447),(1213,11437526291493953937430),(1214,103367622080973234130591759),(1215,9076798002144061571272),(1216,4612122915974116999197),(1217,76473561187229983676522685),(1218,9664602128),(1219,284752808613717738307371589657),(1220,1544764912113598486),(1221,851280396876619944),(1222,309519768837001462063827255318),(1223,1013431976714698841),(1224,10551929453568162258970),(1225,12617969311018599497743),(1226,55616823408919120069157009),(1227,8191178623677325320289),(1228,2535526529422292022065112981692433),(1229,123155503693857),(1230,12765561280205473407007),(1231,132506923409553),(1232,1121520016703504584),(1233,8670969634171383144587),(1234,11437373169657520209951),(1235,73752592536779443454320793),(1236,5608458770086332391440),(1237,1697892797673570336),(1238,36573843362462369485094944),(1239,1139544312227045589),(1240,75264672270106852683554961),(1241,10551893411576533925905),(1242,16175169641),(1243,1785946),(1244,10551893412126692425745),(1245,1245208),(1246,139104396075089),(1247,130872676851656352961331255),(1248,37783396492986989851140125),(1250,11744403495),(1251,96218677207186),(1252,36573216146123571549315086),(1253,41875712504036033588691230291850854546),(1255,277331515939597768003812868140),(1256,7626953570371634206016490371997718),(1257,86749319824808420141703193),(1258,106115422855328),(1259,76473745632148873740386504),(1261,12765709898993713274909),(1262,103366643630131),(1263,66498742345056558871937164),(1265,132506923434189),(1266,9335169527061367455956),(1268,16175169617),(1269,1139536064882999453),(1271,11806461196059701379097),(1272,139104396075240),(1273,139101174235293),(1274,16175169737),(1275,846853145309220565352855535686),(1276,106115489833105),(1277,1085496717980950733),(1279,106115221397649),(1281,16309248215),(1284,4464548965583463874585),(1285,8670960626972128403595),(1287,8929066404872709161106),(1288,1139543212648243401),(1289,846779546028187787),(1291,1392782),(1292,74357867130350348141207753),(1298,74357866968201516813566098),(1300,1121521666105204940),(1301,136902150979737),(1303,11806479192865622130720),(1304,34760233285634986286137366),(1305,11806479192865622065184),(1306,1089974476467519658),(1307,3579060207452397232153),(1308,16711901399),(1309,1139539913106366621),(1312,76473745663678469782593736),(1315,26296202859679909463449614),(1317,15772115115),(1318,1139544862318100653),(1320,76171514222288360418246828),(1321,1121523865061097589),(1324,10551929453568162258958),(1325,1094477525197996179),(1326,12987052816778589241376),(1327,12618090910408166268950),(1329,309521584070535900715876286496),(1334,16711925943),(1336,1080925489730166817),(1340,819690869933482013),(1342,136355617005741),(1343,1058448728716075162),(1344,105559962165281),(1345,11745214507),(1346,623996742166607659126263726214),(1347,11806479223652350337056),(1348,1026944424931295389),(1349,1490998),(1350,139104396075216),(1351,1108019114164297941),(1352,16107618358),(1353,96218408689799),(1355,12214460470),(1357,1058449279075868826),(1358,819708462119526417),(1361,1058470171944280203),(1362,12953550881),(1363,1058470171877130378),(1365,106114214789273),(1366,819708462119526429),(1368,869296444452053046),(1369,10551947455322220896270),(1370,56825306493165181198278796),(1371,76472970805842434749694106),(1374,1008921229120831632),(1375,1004403884255731881),(1376,74357904041848494076903570),(1379,788210208669253766),(1380,9298028310143821938844),(1381,11806208973588706598929),(1382,1135039063399309484),(1384,11437499272096421175334),(1385,125356071026856),(1386,1134986279256858705),(1387,12617969311018801094687),(1388,106114214731921),(1390,842269349062525062),(1391,103366643802282),(1393,9076622340865188372615),(1395,1135039612953886892),(1396,101716571013289),(1398,1135026963334570077),(1399,702640713217220636),(1400,1085495068847775956),(1401,68010268631032906560807060),(1402,968374537145409671),(1405,623989790068521253647527706780),(1406,1139547611231781052),(1408,8670811988390866796691),(1409,8670987648018593210506),(1410,1058470170803527855),(1412,1135028616763613340),(1413,1058448729185837225),(1414,136902151053472),(1415,76171219011303095642980518),(1416,1013432525933666450),(1417,96218610016391),(1418,1026944424327389329),(1421,1085496717980590253),(1422,1053944579802652841),(1423,139104395796653),(1424,136905372598441),(1425,72846193360510996046348500),(1426,1121523865061089449),(1427,1139544862318485692),(1431,9150548930945954291766),(1433,963853889651286094),(1435,131955691233424),(1436,139101174431917),(1437,74357866968202067710435497),(1438,71031291808897980798419078),(1439,8892344075503443116185),(1440,128104850071694),(1442,130305752514731),(1444,119860794843274),(1447,15772459226),(1453,6863017558367844614290),(1458,129205234262191),(1459,129204361732262),(1464,15235121320),(1466,9150566931049000927325),(1467,136902151209129),(1468,12953518113),(1469,1099011913835569335),(1471,1107986675684991111),(1472,1121531561172869304),(1475,999919524135018579),(1477,1022418831984132266),(1480,8228072111824878903446),(1481,846779546028318867),(1482,125355869692072),(1483,76171477315282266687373480),(1484,122601586999374),(1485,11544100942),(1486,96218677321863),(1491,11806208974138932191257),(1493,83569729347617),(1496,123315045737123898500644930),(1498,9076635854963142344819),(1500,129207784300683),(1501,117570471193471488694116358),(1502,9187586568371209437337),(1503,11745411087),(1505,18136064199188363872485390),(1506,1139543212648267893),(1507,8412728729588269785233),(1509,11843327642267988451354),(1510,9335137971074227364009),(1512,240),(1518,1062978718233125037),(1522,15705047104),(1524,871585959133831136440144814112),(1525,319503),(1526,11409776786),(1528,1392806),(1532,120409073991835),(1535,623992811276126011666770133146),(1536,12986944725439192760335),(1537,12987052816778924843040),(1539,229),(1541,96218677125259),(1543,136904567415000),(1544,1062978719373934731),(1546,8412719701495811244200),(1548,15237402448290388369422),(1549,119859250946183),(1550,9187564038827596390553),(1551,74356907723991188050747542),(1552,8154420235271450837128),(1554,65289853400915678606860424),(1555,94569275555868),(1558,990912328102002771),(1559,10551974491763392094230),(1560,74357904050860093257121960),(1562,106115221364881),(1563,5111773884190569820362239156502682),(1565,8228076619823156764810),(1566,8670956114573656211590),(1569,8043649714780571410522),(1570,85772108308513),(1571,1116976276981882958),(1572,106394622395774242019573792),(1574,1134992874514653262),(1576,1121502421430018193),(1579,56825417187140972361957516),(1580,284753715345052498618726211606),(1583,106114483200145),(1584,1058470170803527819),(1587,139104395853997),(1591,981868291314892833),(1596,16913350780),(1597,102265051013147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2439738,get4 s2439738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2439738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16cc541829f0ed9 0x544213806906ca 0x205430586431566 0x2843a88a7d040a) (w 0xb042738bd11022 0xac461844f020e 0x1f3c24485a6840b 0x122446088e3040a)) (q (w 0x81612d88b705e6 0x1d4418184b70fdd 0x814179848917a2 0xd365ff87508583) (w 0x10641b2cc1d0d09 0xc1c2f386d30ce2 0x1d8c18181070e7e 0x1d4437887cf120e))) (q (q (w 0x238c1028bd10a3e 0x2d3c2b288c10b6a 0x230c45b848905e6 0x169e2b286690056) (w 0x19c420c830306c9 0xc1c2f386c70ea2 0x1d6410281070e7e 0x1edc3d28bd10dce)) (q (w 0x238c46185a70906 0x1594460802b0b6a 0x22dc24482f3169e 0x15941608668840b) (w 0x26c431e4205840a 0xe141c48c0f0b6a 0xd9618187508583 0x122420cc2f30fde)))) (q (q (q (w 0x120e24f8b37183a 0x169e24f8c0f11c1 0xcb427184b70ea1 0x127c60788e10e86) (w 0x2dc0db45b38906 0x8140f1810101fe 0x28ac2b282f709c6 0x16542d38b810946)) (q (w 0x122c2d985b5093e 0x2c4456040ff8906 0x72438f800503d2 0x9fc2da84b50ea2) (w 0x12242da8c310912 0x406245849f181e 0xcac0dbc5a705ed 0x16cc07f828d0202))) (q (q (w 0x127c2b285b50906 0x4061c48bd081ff 0x127c16040ff81fe 0x7241b28b368393) (w 0x122c2da89331862 0x78e24f8c0f0912 0xcb40f188e109c5 0x303c2da858f1266)) (q (w 0xbbc10241e3893e 0x1840a5427f8946 0x13d202dcb4900b6 0x16c4ef820f042e) (w 0x128c24e848904fe 0x85428d8b4880b7 0x3fc244805b11a2 0x2405d405b8ac6))))) (q (q (q (q (w 0x277c1ac804f00ce 0x76415f887c80c3 0x13d423e88d280cf 0x51c15282a70756) (w 0x159424485b51692 0x51e251849d0916 0x7d408e8af1186d 0x2ec0a3420f8aca)) (q (w 0x18416c820f00ce 0x8142b2849d01fe 0x16d461884a3161a 0x72402d84890916) (w 0x303c0f185630b1a 0xd5c4444067893e 0xb641078b4900ce 0x30c4586820500c2))) (q (q (w 0x78c2b1858d00b6 0x159424584890b6a 0x127c60784a3093a 0x16e17981c901fe) (w 0x16d4195849f036d 0xbca030c05b0aca 0x140c1a740678e6e 0x16c24488ef05e6)) (q (w 0xa3a05dc061166e 0x51e24585b50856 0xab20d8c8310361 0x185c45b88150c5a) (w 0x1a4460862505c6 0x12242b283170062 0x2c40d8848b1186 0x8ec027816f0256)))) (q (q (q (w 0x2c942b683d100f6 0x7840ec81df1266 0xc1405d82d9028e 0x128c24e848b00c2) (w 0x99407f849f181e 0x16d402d832b0912 0x2c3c3a840318aca 0x7840ec8925166e)) (q (w 0x16d402d849f036a 0x1da02dc0310aca 0x24bc10e821b00a6 0xa3c0a3875103d2) (w 0x127c607803100b6 0x834177403181fe 0x1db449d86e680a7 0x1c243db86c70eb2))) (q (q (w 0x2c3405d81d280b7 0xc625184890062 0xc2030c4890935 0x158c03340318202) (w 0x165429485930b4e 0x2f4401885b5093e 0x1a6c0b286968063 0x5ec0b486b880cf)) (q (w 0x301c470406780ce 0x1f4a058cbd100f7 0x8ac4a140bb86c6 0x23043b186cf0d5a) (w 0xbca07fc51f05e2 0x3fc0eb412b8606 0x51e2ee88d681ff 0x198405082510da5)))))) (q (q (q (q (q (w 0x51c0e981df1012 0x12242b480ff04ca 0xc4251849f093a 0x147c45b81150162) (w 0x122c46181d70aca 0x1b405d87fa81ff 0x1b8434c853d01a2 0x2ee1ca81151382)) (q (w 0x1acc068822b0fa1 0x3fc05d87690df2 0x122c461803103ae 0x4ac16d40bb916e) (w 0x1594244820505de 0x3fe0588b370946 0x51e0b4826d1331 0x2f9440287650d5e))) (q (q (w 0x147424485dd0606 0x51c460417b8ea2 0x128c28f82f10ec6 0x8e43a24147916e) (w 0x14b410f84ed057e 0x2e5c0f081d915d2 0xc2401885650b6a 0x1ab20d8c0b1166e)) (q (w 0xbcc0d880a1028e 0x1d4405d80ff02f6 0x2c459b80310a3e 0xb6402740bb916e) (w 0xbc418285450172 0x159424487510362 0x22dc05884a3093a 0x1df40a8414785e6)))) (q (q (q (w 0x5ee37e888b0f06 0x1d420a3c5dd028d 0x3440bd814701fe 0x2ec24588c30eb2) (w 0x3fe01888b7022a 0xac42ee80b9009d 0x1bfc17486e70d8e 0x75c1e483951382)) (q (w 0x1d64068817b01fe 0x159408a80bb0f6a 0x230c01884a3093a 0x22dc05883050916) (w 0x15943348489136e 0x220c1ee87fa809f 0x2ee2f385e91156 0x26641328abf1829))) (q (q (w 0xc0c35688c102d2 0x2c459b83090912 0x160c0278055116e 0x1f3c17987510a3e) (w 0x1e1207fc4890a3e 0x6fc10f826500d2 0x12240954147957e 0x1e0c3a8814703a6)) (q (w 0x122407f87a50dfa 0x15445b80b1166e 0x15943348583009e 0x3e40118262809f) (w 0x2b9a011c5b5183e 0x2c64ea88bd12d2 0x309207cc67b0d49 0x86c36982dd03b6))))) (q (q (q (q (w 0xc0c0e98ae915be 0x159424488e10162 0x7c460384a3093e 0x272402787f901ff) (w 0x51e07c848b1186 0x185c211819d0899 0xd8c18688ab0b92 0x24542f385e9102a)) (q (w 0x1e3c0b4826d14b2 0x238405880d10766 0x31e43b287eb0f3e 0x13c25181470a2a) (w 0x301c07c806d1186 0x147428f85190916 0x8ba0a3c5650ea2 0x88c1128617150e))) (q (q (w 0x296440f8a47102a 0x3443c7816904da 0x1d9439e87eb0162 0xa5c2b2851518f2) (w 0x5a62458c071186 0x9ac40a86171189 0x3fc46081631366 0x2f4433087630162)) (q (w 0x51c1ca839702d2 0x1b4461804f0946 0x147c2458c0701f2 0x1ff42b287510a3a) (w 0x150a07cc0310a3e 0x3e607c81478912 0x147c07fc0ff0ea1 0x3e607c88b682d3)))) (q (q (q (w 0x23e430b80691831 0x222c3c186e902f7 0x15940f880b10dfa 0x230c02780310946) (w 0x2f443ac87090916 0x1d4417980f90f56 0x2e6c14088408163 0x1e8448f40f98162)) (q (w 0x20843208683114e 0x9440cec1d70466 0x21c20d8c0c504f2 0x1b9c0eb83c9072a) (w 0x15943db8709040a 0x122c3d184890f4a 0x21a44e541b78f06 0xb240a4814d0232))) (q (q (w 0x1b1c0db80f90172 0x1ed43c188e10362 0x1edc3d28bd10f46 0x159424487ab0e12) (w 0x128c24f849d0916 0x2c402a804f0062 0x52405683b081f3 0x2f420a4c0b9134e)) (q (w 0x1274164814911c2 0x122402784a3093e 0x159401885690916 0x1564438837a8293) (w 0xd94379414d894a 0x13620dbc48910e2 0x1acc37c8b75020e 0x5340db8559020f))))))) (q (q (q (q (q (q (w 0x2c402a8149027a 0xe5460380310912 0x52607c81d70a3a 0x53607c8169009d) (w 0x41c2ac88710de6 0x12240588055027a 0x75c28e83950062 0x3541d8410781f2)) (q (w 0x1842b483d3183e 0x159424485b50172 0x128c24f849d0916 0x238407c80b10062) (w 0x52460380eb020e 0x1454477825280c3 0x12242b2814900c2 0x14640a6880a80c3))) (q (q (w 0x1594030851d100e 0x24a2030c0eb01f2 0x3540d584f300a2 0x238405c802301b2) (w 0x128c24f849d0706 0x13041198055040a 0x122c02784890152 0x2c445bd40238162)) (q (w 0x9f406a80518ade 0x46402841078aca 0x8140118b37020e 0x15402780310aca) (w 0x1840a340238162 0x1f0a011c02301f2 0x122c28c851f01fe 0x14743e080f9009e)))) (q (q (q (w 0x122c07580f90046 0x8e05880551182 0x1b4a028c0551181 0x13c28f80a10362) (w 0x8c01880b100a2 0x1b14407404f81f2 0x2c40288067009e 0x8c2b2848b0062)) (q (w 0x1f3a027c48b1186 0xfe403688b50626 0x1ee43eb86a70d96 0x8c0288067009e) (w 0x2c4018848b0912 0xa72011c8b701f2 0x8a018c1150572 0xac45b240238202))) (q (q (w 0x1d8c330824e809f 0x29fc58088c3044e 0xcf40d2832703ee 0x86c01488f5037a) (w 0x168c2218b6511f2 0x2c141a9866909f6 0x181c477877b0fea 0x1fdc02781f10d22)) (q (w 0x147c3a88bd10a3a 0xcf419388b2809f 0x2d94582835311ea 0x7c410d88f90052) (w 0x50c07e86d280c3 0x76c4a780e90bca 0x2b4c3b182891416 0x24a445982270a9a))))) (q (q (q (q (w 0x2f441938a7f14b6 0xa40348b650fd2 0x1845c5821b11f2 0x147428f87f703e2) (w 0x294405040eb8ea2 0x1d8c18f884913e2 0x29fc49482270a96 0x2e2c10d81bd17a2)) (q (w 0x147c3fb81f100c2 0x1fca07cc7510a3a 0x3ac07c81410c46 0xa45b282df17a2) (w 0x1fdc0f8821b11f2 0x3ae3a8851d0a3e 0x211c2bc82311065 0x1c7c47182190356))) (q (q (w 0x8541648213109a 0xa403080eb036a 0x2f445b288f90436 0x7c416f86070c3a) (w 0x1d4428e851f0fee 0x2274334404f809e 0x1865e882b10572 0x74411582670a0d)) (q (w 0x2f4418187da81d7 0x1d440df851d0fee 0xd844a840f98a3e 0x3fe415815506ce) (w 0x97a080c0c507ea 0x140c07388ef046a 0x1b4c06a87db1636 0x122446186bb0202)))) (q (q (q (w 0x1fdc5e880f901be 0x6fc02a878d0a3a 0x147c3a881c5034a 0x7453680a081bf) (w 0x37e3a881c501be 0x2eec32d861f0b7d 0x1841b984b3121e 0x7c403a85830d5a)) (q (w 0xfcc008821b043e 0x1fa453687fd003a 0x230c3f3879d0e72 0x147c3fb86bb0ea2) (w 0xa0455f40118a3a 0x2d9c00887db00c3 0x1b4c28e87f701be 0x147c46186bb0202))) (q (q (w 0x15ac3ed40118ea2 0x2f443a88011109a 0x4628f851d0fee 0x37e1e4859d0cf9) (w 0x19f207cc8a50541 0x75a083c3c9189a 0x15e40eb4141874a 0x51e2bb81d68287)) (q (w 0x75a0a4c57103ad 0x154c0eb414d8a9e 0x6c642381d682d3 0x75a0dbc54d03ad) (w 0x152c0eb41c98a92 0x77e29a823c83a3 0x75a0f1c56103ad 0x14d42be420f8742)))))) (q (q (q (q (q (w 0x85611981d68427 0x75a10bc56303ad 0x8d40eb4219846e 0x8c62f581d6845f) (w 0x75a119c93f03ad 0x26bc0eb42358bee 0x8ee29a89e4846f 0x75a11ec46703ad)) (q (w 0x14d419542539076 0x9fe29a8a1884c7 0x75a144c69d03ad 0xea40eb428f951e) (w 0xa9e29a8a24854b 0x75a156c535122d 0xb40eb42c1923a 0xb6641e81d6805b))) (q (q (w 0x75a16fcafd03ad 0x280c0eb42f79482 0xc361f581d68613 0x75a189c89503ad) (w 0x14d451a43178756 0x39607281d68657 0x42a196c5351675 0x14d4235410b8a6a)) (q (w 0xd5e54281d6867b 0x75a046c08d03ad 0x4340eb405980b2 0xd6629a83c8821b) (w 0x21aa1b2c53507c1 0x24a40eb43838a6a 0xe8661881d6872f 0x75a151c2a303ad)))) (q (q (q (w 0x14d4507427d84fa 0x9ee13d81d6874b 0x75a1d4c4e903ad 0xac0eb409d813a) (w 0xbe01781d68057 0x75a1d5c89b03ad 0x14d449542cd859a 0xece29a895c8763)) (q (w 0x75a1e4c47b03ad 0x23ac0eb43d19166 0xf7629a892087a7 0x75a054c0a903ad) (w 0xf340eb43e1915a 0xc9619281d6879b 0x75a1f3c3e703ad 0x8140eb43eb8b02))) (q (q (w 0x37e29a80de83af 0x2f1a083c535020d 0x2c425742059176 0xe941e840b18952) (w 0x1d0433b43d183e2 0x10ae41187ae8847 0x27e04f812f0295 0x24f2097c1930079)) (q (w 0x13ec2cf414b92ca 0x119e37b869e889b 0x1564309845b0b3d 0x11ae16989f888b7) (w 0x5cc3ab869f0dc2 0x1c0a0b9c17f02fa 0x11e40bec6e102b6 0x5ce35f81730ebe))))) (q (q (q (q (w 0x5840ae84670ebd 0x5cc0bfc7030ec2 0x11e454e875e88cf 0x2ac223dc4670dc2) (w 0x1d5c16982ed18be 0x11e423d869f086e 0x5640b984670dc2 0x10dc235875682e7)) (q (w 0x1b8221bc7610dee 0x1afa0bfc43702fe 0x16ba0bec17f02fa 0x15944a482d30db2) (w 0x59c0b2875f0eae 0x5fc35f817d0e06 0x5f60b981590ec2 0x15944a080f315e5))) (q (q (w 0x1afc3af80b105da 0x1e040b1816b05a6 0x5cc0ac87610e06 0x1c0a058c17d0d3e) (w 0x1a7c05886e102ba 0x275409440b182fa 0x1b84556875e81e7 0x1a7c1c48a9082d7)) (q (w 0x2b64079417382ba 0x1d443178ad281e7 0x147428c87650ece 0x1d840b98ad90eb2) (w 0x56c35f815d0d3e 0x5ae38186e102d6 0x3de18283cf01ed 0x1b840b58a790ead)))) (q (q (q (w 0x24c4555872282d7 0x5320b5c16b02b2 0x1a2c2cf414d8722 0x34c2d641738c32) (w 0xea41e082de81a7 0x6e458f888c82fb 0x6e40be890882ff 0xe1c299417d8a1a)) (q (w 0xc160818c2c85db 0x83427c88f705e5 0x5fc0be850d0b62 0x103c454841482fb) (w 0x142c385417f82b2 0x137417643879212 0xe1c318850d0a1e 0x5fa176c9090a16))) (q (q (w 0x6e448482ed0aca 0x64c17f85f282ff 0x6d42d88b390526 0xb4443a850b0a1a) (w 0xb46047817d048e 0xbb634185891009 0x7a60da81e90e3d 0x13e43a88b1b05e5)) (q (w 0xe1e4d5858485ff 0xf0644587b50f06 0x66a1c3c26d070d 0x10de1d485e50a3e) (w 0xf3404e88850471 0xd542a88481096a 0x5241d481e318ce 0x23c0be82471212)))))))) (q (q (q (q (q (q (q (w 0xe1a04ec29705fe 0x121211cc77f136a 0x143411c83a98596 0x1daa11cc09d02fe) (w 0x27416882390752 0xb2c21b87788473 0x27411c82df0753 0x218a04ec2ff0a1a)) (q (w 0x107c29782e306d6 0x14343b587730752 0x99418942398596 0x319c30b88130ace) (w 0x6e43e486ed021a 0x14342d584430472 0xb2e52682cb0292 0x4341b58651092d))) (q (q (w 0x10dc37887cf18ce 0x8e448481490596 0x155c2d58a4d0886 0x5f42868247013a) (w 0xbfc168808f02fe 0x8dc0dc8136813b 0x27617f809d0a1a 0xac417f82df1211)) (q (w 0x308204ec50d013a 0x4361e780fb12ce 0x2a09bca810fb9 0xb4c552400b850e) (w 0x1b8c1f486f882fb 0x21e4365417f8dd6 0xfb40bf815b0d82 0x5641c28255082a)))) (q (q (q (w 0x2c401e856502de 0xb1c46180a500aa 0x118c2218873084a 0x56c377417f814a) (w 0x2c5437242398da2 0x11c423a823902fe 0x5fe0ac816f014a 0x5fc23c817d112d)) (q (w 0x3114387417d916e 0x8e616a819882ff 0x1eac1c48519073d 0xfa44618409095a) (w 0x21943e687df0eee 0x110c01d86f70372 0x564231847508e2 0x57c1d680550162))) (q (q (w 0x15940be841708fe 0x217201dc239116e 0x52417b81e31422 0x2d0440d40b189fe) (w 0x14e0298b9482fb 0x125a083c1070f69 0x1f9435a8ad502ee 0x6e611583be82ef)) (q (w 0x2a2c52f822b1311 0x2ccc3d341e387da 0xb2e4d486a88473 0x145a168c3730931) (w 0x3841d84125824a 0xbfe15c8a0885bf 0xe7e40e81150c89 0x16da1d4cadd0ea1))))) (q (q (q (q (w 0x5241e443ad8426 0xec644783d88293 0x99413c865904b9 0xace60382b284bb) (w 0xefe60381c715a5 0x21ca185cc070615 0x301c20143c9980e 0xfa660388fe879b)) (q (w 0x2502201cc070809 0x301c0064405980e 0x1e6038006801b 0x28a220acc0713ad) (w 0x301c4964417980e 0xffe60383fe883f 0x11b221bcc0710a9 0x301c2094467980e))) (q (q (w 0x11ae60389ea8827 0x2c8a236cc07156d 0x301c17b4471980e 0xc36603830c85ef) (w 0x2e5223ccc070cc9 0x301c072447b980e 0x12e603804a81cb 0x20ba23ecc071511)) (q (w 0x301c1c0447f980e 0x30660380c08703 0xe82240cc071035 0x301c3a343a1980e) (w 0xe8e60383a28907 0x252242cc071101 0x301c0c34095980e 0x4a66038128830f)))) (q (q (q (w 0x20d224dcc070dc9 0x301c45e449d980e 0x128e60388a2893f 0x1cd2122cc070489) (w 0x301c27044a5980e 0x60e60381828967 0x2332260cc0710f5 0x301c48144d9980e)) (q (w 0x1386603896e89bb 0x1182271cc071305 0x301c48d4461980e 0x103e603840e89d3) (w 0x812208cc070821 0x301c1f54205980e 0x13b6603886687d7 0x2272192cc070649))) (q (q (w 0x301c23b44f5980e 0x3ce60380f288ef 0x164207bcc0701ed 0x301c0054507980e) (w 0x2c660380b08017 0x14a0becc0702f9 0x31c4bd4053980e 0x2ddc3a9821c8a1b)) (q (w 0x146e2ab81688a1f 0xd1c07783bd01e1 0xef62ba83be868f 0x13d21dfc06908fd) (w 0xe1a28bc5170562 0x1354158846b178a 0x13fc29684f50e5a 0x1e7428f879888d7)))))) (q (q (q (q (q (w 0x118c50884708a53 0x2f72231c3010912 0x2e2c16045338a06 0xa2614782888583) (w 0x1f1a147c84b1225 0x2efc0aa4535856e 0x48c0d2453d8bda 0x48e0e28aa3167a)) (q (w 0x15163f282c70f11 0x14ba2a4c0551515 0x70c003454b8702 0x1536015848e8387) (w 0xb40e182c10ea1 0x54440b82e2805b 0x59412e80bf0387 0xf5435e81a5113e))) (q (q (w 0x1ca41ab83170c56 0x46408184f30c2a 0x85402a811d0242 0xac4164802d0286) (w 0x1ab2016c2d9059a 0x11ea08ec7ad0a4e 0xbbc12ec71f041a 0x7ae0da81ea8583)) (q (w 0x1c1a166c94702a1 0x19c36186a302c6 0x22fc28f8baa80cf 0xc5e5908bd085b3) (w 0x149e2a683578046 0xa2601585b50511 0x2c2c0f882310435 0x5c43434231836a)))) (q (q (q (w 0x8c611883fc82e3 0x16d402c82c90741 0x21843df402b8056 0xc2c10b816880b3) (w 0x231c4fa84f9045e 0xce421881c5034a 0x14cc58d8b670606 0x140c0da85b5109a)) (q (w 0x1c4c02086f082d3 0x1f743ff87e70e72 0x122435d41a58a52 0x23241f9895a842f) (w 0x230c036851f0ffa 0x147c45b86ad091a 0xb2610b84890332 0xb24281c3730cf5))) (q (q (w 0x115c60142c9842e 0x28c2e5885f0f2e 0x1d6402a87830eb6 0x2fc06880cf0196) (w 0x1ea424688c30b6a 0x1b9c3b687090e56 0xbca22bc529085a 0x19445f48533951a)) (q (w 0xde422b8151102a 0x2f44244819906d6 0x1ed4352842d0e12 0x123446182170592) (w 0x1e0c3ad80a288af 0x2fc068875900aa 0x115c24c895910be 0x1db421687b507e6))))) (q (q (q (q (w 0x230c2da82c90e12 0x85c2448199091a 0x89c29a87828593 0x2fc3ac825f00aa) (w 0x17b42e68c2f1322 0xfb40cd8c4c88af 0x157a2a7c499092e 0x155c120880d066e)) (q (w 0x19d415d85a10082 0x124c0cd82fd02ee 0x1ea42bf83ed07de 0x1a941bc83770e56) (w 0x14ac20941778a52 0x12543db84430336 0x153c1b581770a12 0x196c34985fb0dce))) (q (q (w 0x1db4373842d08ae 0x66424688c30e12 0x5de16482170912 0x147c33484590de1) (w 0x13e458d87f68337 0x1d4460e81490fb6 0xfb428184988293 0x66428e851f0292)) (q (w 0x5dc16482170912 0x5dc5e884430336 0x140c24b4149842e 0x85c24481990292) (w 0x89c29a414982ee 0x255402a825f0d46 0x30bc3cb8991017e 0x1a8434d8699020a)))) (q (q (q (w 0x22dc63d89b88337 0x17b42e6819b02ee 0x85c16481490cb6 0x123446184890332) (w 0x5de40086dc8293 0x1b43a487970edd 0x1f5428f82568337 0x5240cc848d1186)) (q (w 0xfd424c42178912 0x1c2435c83730483 0x9043ee42578e1e 0x4d212fc8c30a3e) (w 0x1fc11182250166 0x178415b8acb04e2 0x14a440a86170bce 0x97c1b986ba80ff))) (q (q (w 0x162059c8150ca2 0xdcc24c80598a3e 0x205432880b30d9a 0x12340cc8149042e) (w 0x142c3c140b38912 0xddc1bc87b700fe 0x10b412083710a12 0x1b1c3d4872b0eda)) (q (w 0x230c05987a71666 0x5242448199091a 0x2ce10b88150ca2 0x1bb457782410d6d) (w 0x85c40a86510166 0x12240cc848d1186 0x9e42b340b38292 0x146c48f41358f12))))))) (q (q (q (q (q (q (w 0x25b413782270456 0xe4409a80550ebe 0x205441386810c2e 0x18143f1806d020a) (w 0x9043d387730dda 0x31405987bb0b6a 0x12240cc814904ae 0x221a036c48d1186)) (q (w 0x1bb4082813586be 0x230c06287a70ee6 0xbb400f8314842f 0x1d64546850d04de) (w 0x1e0c2e485f100aa 0x17a42f688870b82 0x1f543da845300fe 0x1ea4395876d085a))) (q (q (w 0x2fa4577837706f2 0xdd410b83731892 0x95c062806d06d6 0x2cc3dd81991186) (w 0x14a424684890292 0x5dc0cd88b680db 0x230c32d85ed0faa 0x123424481490332)) (q (w 0x1b3416886c680ff 0x2cc3dd807f00da 0x5242448199091a 0x256409a88c280db) (w 0x1a6c34c8105018a 0x1a9416586970d42 0x6640a4806d0d52 0x1b624688c30912)))) (q (q (q (w 0x17a4441835f0fe1 0x12644bc889080ff 0x2c0c47882ac8167 0x2c940ee81a8820b) (w 0x4143a841358506 0x2a020bbc4f905e6 0x4541ae899b077a 0x19a422481a50e26)) (q (w 0x1d443bc822b00ae 0x1d8c1798bd102ee 0x66e24887cf09f2 0x69652c806911f1) (w 0x11c10585c309f9 0x168c04c8019068a 0x5444ed84270272 0x205432185e10d16))) (q (q (w 0x14a422786170c32 0x4e624482048133 0x5840ae87e10d62 0x6a637a871705f2) (w 0x25da0eec82d1805 0x40436b42058362 0x82e3f0816d0f86 0x9ac06181651319)) (q (w 0x1fc1b0884e842f 0x1e4402a87670166 0x1b5c105825902ce 0x1f843e187170f62) (w 0x2ce0d2875080ff 0x12aa105c48b0565 0x88e2b2849b08ea 0x2112c5290b79))))) (q (q (q (q (w 0x14a42e140018a52 0x96629485c484af 0x170212fc5290c41 0x14a431442b38a52) (w 0xb2629485b88577 0x273a165c52909ad 0x14a433342d18a52 0xbf62948bb085db)) (q (w 0x45a020c5290081 0x14a410141178a52 0xc56294866e8407 0x1d2a038c52900e1) (w 0x14a422d43378a52 0xd1e2948346868b 0x1e42016c02d072d 0x2940bf437194e2))) (q (q (w 0x5fe2b28484814b 0x4021b9c477081d 0x151c25a410182ce 0xdde24683d286eb) (w 0x264219fc055067d 0xd1a1bcc0d10aba 0xb2415943d384de 0xfbe03a87508567)) (q (w 0x315a207c26d13a1 0x109e031818b1006 0x2f42045c0230115 0x22c03cc07902d2) (w 0x6d40eb8b7f052a 0x9c01482a705e6 0x22e02a85b5000a 0x22c142842700f1)))) (q (q (q (w 0x122460d802305e6 0xa9c0eb8b7f0042 0x16d400280270052 0x14c45e8402180aa) (w 0xa9c01083a103c2 0x14014802716fe 0x122c24480230b6a 0x1e60e2821e8043)) (q (w 0x9ea010c0210ea2 0xbcc581883709f2 0x12240108751038a 0x147c21640218006) (w 0x160c428808b9192 0x155c0a641b59182 0xa6c024829c829b 0x7165e582e48093))) (q (q (w 0x217c1ec8b870929 0x9ee30b861d0c72 0x2441ed8017066d 0x17642e5863f01e2) (w 0xa5606189a50c0e 0x3c40488013022d 0x20401940138086 0x9bc36340338642)) (q (w 0x78414940438f6a 0x22da040c2f10a62 0xb3c355409182ce 0xa9e4df8750822f) (w 0xe62172c0750e61 0x564043808900be 0x18c4172817912c6 0x2dc427840878922)))))) (q (q (q (q (q (w 0x5e60f98c108113 0xc0c52884df03a5 0x16d41798bd10ea2 0x2f42172c599091a) (w 0xbcc27c866900ae 0x122c246854d05ca 0x14dc2eb89b685cb 0x160c15c88db10a6)) (q (w 0x2a9c58188c103ca 0x19a41818bb90906 0x13e45e880570ea2 0x25c2190c26505e6) (w 0xc8417243378186 0x22dc245848d0a9a 0xc8627c823e85cb 0x1674334851f0df5))) (q (q (w 0x137c17989f1084f 0xb942468bd103a6 0x38c047859c885b 0x34e3a8830301a6) (w 0x14e4224868d0b39 0x38c51d837a81c7 0x34c28a85390896 0x12341728443085a)) (q (w 0x122c35d88b70916 0x8ac137833681a7 0x210c1b589d281c7 0x1d3426e42e592b6) (w 0x37c3d882e500d2 0x1b1c62382790a46 0x37e02a87830f6a 0xb9626e84a10439)))) (q (q (q (w 0x1d6c3db808f03a5 0x210c2e580a30572 0xe2c5e882e500d2 0x2e643c180df01ba) (w 0x1cbc3a8854d0b6a 0x123424588b701a6 0xd72047c05507aa 0x2f443e78057084e)) (q (w 0xbcc051c51f09f2 0x22dc397854d011e 0x7ba047c48d0916 0x23c08a80dd8a86) (w 0x23e24688b7052e 0x7bc06fc51f0335 0x2714150419b852e 0xb9630386111092))) (q (q (w 0x1534397808f01bd 0x2b4206fc48d0916 0x8740de81e501f2 0x172c0a98069043e) (w 0x1ed4445878305ca 0xaca07cc7590456 0xd04023839307f6 0x26741a48495092e)) (q (w 0x172c324885f02a6 0x6f412442b38896 0x794175821b04ca 0x184448282a10562) (w 0x1202124c22b0c0e 0x1a40c281c71556 0x172c15981530dce 0x178c06680c90492))))) (q (q (q (q (w 0x1d6407186c701f2 0x2e643d4872b0f6a 0x1d44047819b01be 0x122c246854d07aa) (w 0x23e39780d3116e 0x12342a6832105e5 0x23c2c187510916 0x1e1c08a876a811f)) (q (w 0xccc03285068193 0x1c2c3188037016e 0x2ac5c982ef08f6 0x122c3a8808f02b2) (w 0x2c4c01a8006819b 0x56438586310732 0x56417780078ea2 0x334245872f011e))) (q (q (w 0x1c2c0798198806b 0x56424680351426 0xd62458751011e 0x3362e7851906e1) (w 0x1941fe80370a0d 0x18c4385815900c6 0x1cbc3a88aa5000e 0xf8a01bc48b011e)) (q (w 0x2b400283cd0632 0x35c0608039156a 0xdc04f8631016e 0x1c2468159006a) (w 0x23c3978aa50e16 0xdc04f80cd0916 0x1c2c25d8159091a 0xd4397848b154a)))) (q (q (q (w 0x2e41854007811e 0x5141ef83550072 0x1cc3118087010a 0x18c4003800900be) (w 0x23c0ac8aa50e16 0x1e24587510e5e 0x21b2004c4470e09 0x86c0de80090e1a)) (q (w 0xff413282cf041a 0x2aac15884d905e2 0x1d4402a816b02b2 0x12342a6800700ba) (w 0x1e397808f0916 0x1c39781671375 0x24435c4035811e 0x23c3978007006a))) (q (q (w 0xd604889ba800f 0xde2b982630985 0x15cc27482550745 0x82c003833f080e) (w 0x2c3c4af82f88073 0x56c61381e103b2 0x26ec01c88b713aa 0xe6105874f02b2)) (q (w 0xe1420183c90951 0x1c01c822306fe 0x1274353403982b2 0x1a45e18103022a) (w 0xac410d821f03ca 0xbc40ec82c50d42 0x58c06182ef022e 0x26ec0ac80551516))))))))) (q (q (q (q (q (q (q (q (w 0xffa02fc03902de 0x17c003889109da 0xe60ac803902de 0x136a02fc2c516c9) (w 0x13240dd83230bea 0x14ec2c2858709ee 0x180c096866d0cf2 0xeac2ac822b0496)) (q (w 0x1f8c4f9826f0fca 0x139c4dd81cb18a2 0x18e38c805f0ee6 0x1542fe829313fd) (w 0x29438780c300c6 0x2a2c0ac80390882 0x1d4401a89bb00aa 0x1c0c38bd0806b))) (q (q (w 0x249c584838e8073 0x1024254803b095a 0x56401a8039000e 0x22440ae898480c7) (w 0xe403181a906f6 0x2c1084063806a 0xfa400740038006 0x92005c0070632)) (q (w 0xc005818301b6 0x249c45884e5088a 0xec01b8b3f116e 0x18c03d83cf0786) (w 0x102425484ad0072 0xe0038159006a 0x102425683250951 0x56401a8003000e)))) (q (q (q (w 0x2e4ea81288007 0x1d44177898b05b5 0x4e456c800b00aa 0x1c254803b0017) (w 0xd4204800307d6 0x1c001847902b2 0x8042f74003806a 0x961de8750801f)) (q (w 0x5843644037806a 0x1d4201ccc270e22 0xa9c349403b8372 0x2422c83ab0c26) (w 0x1c6c43a89d50ba6 0x994143828b0072 0xd402a8a8b02b2 0xc3878aa50562))) (q (q (w 0x265bc80370dba 0x2435d816104b5 0x19a001c0370006 0x2644b84250416) (w 0x12a4046827f08f9 0x224a01ac0070806 0xde1c480030416 0x4f40c385191195)) (q (w 0xdc37e800700ce 0x147c09b40378006 0xc01b80398976 0x260018008806f) (w 0x2401b815909dd 0x1d42001c0030072 0xab43a840099816 0xd601a849a806f))))) (q (q (q (q (w 0xdac031c85f0481 0xd7c1b088b480cb 0x167a033c9790482 0x6c4485824f11be) (w 0x6f401480a101a2 0x228452887b70eb2 0x2f4449c803f063e 0x13ec15886d515d2)) (q (w 0x29fc3fa8a9b044e 0x7b42da81f111f2 0xa5409089dc807f 0x26344c0876d0dce) (w 0x59c210872b04d6 0x1e8c06284890f4e 0x8ac1274073800e 0x21e003848e810b))) (q (q (w 0x9d4517817108b9 0x97c13885c70c9a 0x20541a186170576 0x3141cf881d085e) (w 0x1c02c8238811f 0x27e1fc80a080b3 0x26ea052c0071185 0x2b605280a107f2)) (q (w 0x24f205bc1150b05 0xe5406280b70176 0x2c840fd81d28173 0x2f443b68783011e) (w 0xe5405c87a90e56 0x26dc24480230922 0xbca047c0550912 0x2e63a88bd102d2)))) (q (q (q (w 0x22dc047813503a6 0x2b402c848907da 0x23e05283f107ee 0x179c1b188ab0ff5) (w 0xe5405b893d06f2 0x2b628f87630f9e 0x1eb41bc84d10099 0x1db43ac83950456)) (q (w 0x139c05681ef0f4a 0x22dc0bb848905e6 0x164052808f0912 0x23742c1404d9376) (w 0x1baa047c443016e 0xb0c19540ad8bba 0x14c0e980ad011e 0x230402a8b0d1516))) (q (q (w 0x27c45b816502b6 0x1c461848901da 0x8c0268159095e 0x1364dd805907da) (w 0xbcc3a883030741 0x16d41fc80a106ae 0x1c24488c317a2 0x13602680591376)) (q (w 0x187c2f685db0405 0x9044ac865b0222 0x16615c8a6280a7 0x23e21382ff0cd1) (w 0x1c6a04fc9390ea1 0x2b63ca87b50202 0x27bc1588b2705e5 0x20a432d85570c3e)))))) (q (q (q (q (q (w 0x9e4299836b0482 0x175205bc055015a 0x2d400b80330ba2 0x3c41ec83db0126) (w 0x18e422882e701de 0x20a415e861f0bb6 0x260434186790cfa 0x19a43d7855914c6)) (q (w 0x1540568279016e 0xce06288b6802f 0x9e4291807f002e 0x13405280ad000e) (w 0x5e02886bb00aa 0x24e3c380c90295 0x1da438d80670f69 0x2d41378a8a816b))) (q (q (w 0x13400380171186 0x1d54033876c816f 0x9041a384948177 0x4442ec885f0036) (w 0x1ea439586071296 0x261c125822b01c6 0xca405d8a8b00ce 0x1c00b88c3016a)) (q (w 0x187205dc0b7009a 0x13fc28b852f00ca 0x1ca060c2f300cb 0x3043348a630562) (w 0x148c080807f0eb2 0x5c4618087016a 0x1ce05b804d000e 0x4c44a282270529)))) (q (q (q (w 0x1cac3c182c7020e 0xa5c0398a8b00ce 0x5c461804d0176 0x2dc0438421000e) (w 0xd7c031860680e7 0x186a031c9870496 0x19429286690856 0x1c1c3808b6480cb)) (q (w 0x1d44031870500ca 0x1c0c38488911172 0x13405a80b700e6 0x5c00383291186) (w 0x8ac1b3894a80c7 0x14942a24065930e 0x205441186170f5e 0x1943b981a50bd2))) (q (q (w 0x1c643d3826f0ea2 0x18c38787e30ebe 0x13400b88c30652 0x24435d4017800e) (w 0x169446a4017802e 0x19600b854c80c7 0x160a039c2790339 0x2b43e2407f811e)) (q (w 0xed41db87b2811f 0x6c12c86370736 0x44408788a707b6 0x1e2c49e81550c72) (w 0x1ec4029836b13a6 0x1cc3d4872b0eda 0x148c05280c50202 0x14445b808f04f2))))) (q (q (q (q (w 0x13400380650842 0x225c35d8055002e 0x134c2dd401780aa 0x541e9408f8996) (w 0x1944078824d092a 0x18e408885db0c12 0x1fc44b98a370c82 0x2b60bd8524802b)) (q (w 0x17a40de85c90a19 0x2de0f881a50436 0x125205dc08f0f59 0x194407780130266) (w 0x190431c85ed0bb6 0x1fc44b988b5002a 0x1ea439580bb04de 0x22dc05a8a8b00ce))) (q (q (w 0xca421088c3009a 0x1aec00b800700ca 0x1c1a009c6bb0122 0x9e446040178126) (w 0x297c3d787d880cb 0x1dc2048c6410d06 0xb8c36d82b904a2 0x14944604017802e)) (q (w 0x187c2f680170ea2 0x2842b280650122 0x1340098489014a 0x1494382401780aa) (w 0x1a0c15c87510c3e 0x1c1c33f87af14c6 0x15400b80c50e3a 0x2942b280a11516)))) (q (q (q (w 0x7ba00bc04d0026 0x24f40aa86391326 0x22dc4e9864700e6 0x2a2c02a88c117a2) (w 0xcc2448023009a 0x4c05280170142 0x6944be81ee802f 0x1d4449e81550c72)) (q (w 0x2f4445b89d30c8e 0x12240638023009a 0x14c439d83c68067 0x2dc0408583031a) (w 0x23045e888b70ea2 0x31c050826f0066 0x1340528017048e 0x5e00980230912))) (q (q (w 0x154019c2d90211 0x2045e84065802e 0x5c0ac80650066 0x4e17980130046) (w 0x26ea00bc32d0ea1 0x1c00840138026 0x25e460081548067 0x103c1ec40659056)) (q (w 0x1ce41185c91106 0x5e2da8283002d 0x2f42048c01303a6 0x1d4427c82f31636) (w 0x4ac3a840918122 0x149c049c3a117a2 0x1c2da8091016b 0x44c10140918026))))))) (q (q (q (q (q (q (w 0x17b42ed826b127a 0x1dac39287750c3e 0x297c62c86410eaa 0x185c10140b7818a) (w 0x4b408885d90b96 0x8ac12589710c0e 0x1e1c3ae877104d6 0x31405b87330f96)) (q (w 0x2ee486853c816f 0x230c04880b70169 0x4c02680070b6a 0x4c18b81d28123) (w 0x5dc04380b90046 0x1c2da80b50122 0x5c5cd40918026 0x13142c182170eb2))) (q (q (w 0x13e44fd84a50cd2 0x1aec08082f30026 0x230400388c30912 0x2c1200bc09117a2) (w 0x2a8c00b803f086a 0xbcc46081010ea2 0x1c46186bb09f2 0x2e6a00bc0910912)) (q (w 0x2f441798169096e 0xefc0aa403f8ea2 0x185c1b58815062e 0x1d641358ba700a6) (w 0x31402682b9007e 0x19a439587a90ea2 0x122435d81010162 0x2f4400980071186)))) (q (q (q (w 0x9ac056404d85e6 0x1343b6803f0eb2 0xbcc46081010ea2 0x122400b88c30d76) (w 0x22dc00980070122 0x22dc0b288c0802f 0x7ac1fe4017802e 0xbcc5e881cd0ea2)) (q (w 0x4e00b80550026 0x26ea00bc05503d5 0xb8407540138026 0x1c2029c24b009b) (w 0x4441738a5d00fa 0x186c32a801b021e 0x162c039887f12e2 0x19439587b51116))) (q (q (w 0x6e11588c301a2 0xf643738391119d 0x19a444186510a12 0xd6c19c85e9102a) (w 0xec2032c1a5126e 0x19a2038c959060a 0x1cc4c6861b0a2e 0x2ed4140877680e7)) (q (w 0x28ca03ec0130b6a 0x187c30485cd00a6 0x1ddc0df807c80a7 0x88403b883680fb) (w 0x1f40f881230982 0xe9203ecaa30026 0x2c1421a88f9057e 0x13e42c1809183e2))))) (q (q (q (q (w 0x2e4203ec4f900fa 0x4c563847f01aa 0x4c2da83b300ee 0x6c54540b19546) (w 0x2c446080a107e6 0x29f4052807d052e 0x1d4427c8007091e 0x265200dc6bb17a2)) (q (w 0xf4438f80a70522 0x1d40918a7f17fe 0x24e447c88a10e2a 0x29f4551801303e2) (w 0x4c03083fc80eb 0x216068808480fb 0x147c1f9866101fd 0x1ca053c8c10142))) (q (q (w 0x1d6444583f301a2 0x29405387830f6a 0x29f403a807d0b06 0x13e4003848f0036) (w 0x6e5e886bb0ea2 0x4c3a884b107f9 0x6c58d89fb00e7 0x13e4003848f0ea2)) (q (w 0xcb200dc8b717a2 0x1d600985b50502 0xbca053c0d118b1 0x6e35d805d0036) (w 0x1fba02ec489047d 0xc0c27c805d00ea 0x2f4424482f30ea2 0xc0c03e405d8036)))) (q (q (q (w 0x172417a8bbc80eb 0x155c2ac860f0142 0x45415c82e9120a 0x23043a881050b06) (w 0x16d427c82f30cd2 0x6c2b284890026 0x29402e8a8b01a2 0x22dc00d8489136e)) (q (w 0x8c49183fc8037 0x17600981931556 0x834463828b05d5 0x15432783fd0942) (w 0x4c56c80130ea2 0x1f4036808680fb 0x4c3a8801b077a 0x2aac16040a597a2))) (q (q (w 0x4c3a8805502b2 0x1f404882f28163 0x21c3a884f900aa 0x1f65e8801b014a) (w 0x1f400d805d17a1 0x184009401b8ea2 0x1f630480ba80c3 0x26a048c1dd107d)) (q (w 0x93424c831d003e 0x4b442f83db15ae 0x18742cd84550222 0x144409281c30c2e) (w 0x152a00fc26d0572 0x10c42aa409b847a 0x16d45b886d50112 0x195c60140898036)))))) (q (q (q (q (q (w 0x21c2638088814b 0x3ea030c75100c2 0x10fc013813b027e 0x2af40be825300ee) (w 0x1cb44f884f502f2 0x10745e684ff151a 0x2240098751000e 0x6c036846f1476)) (q (w 0x3445454027810e 0x9e0138bd0816b 0x21c00d84ff0135 0x2de0f587508137) (w 0x9e013809b17a1 0x1db43da83f3003d 0x3fa00fc7a90e56 0x1c46180a107e6))) (q (q (w 0x19a400388c3003e 0x230c05a8a8b1182 0x22dc0138061000e 0xbda00fc6bb0072) (w 0xc4c20d84130a0a 0xfa013c01b0026 0xce00f80510066 0x24440d9822f1875)) (q (w 0xfe00988390036 0x1d4401f84b70111 0xfe0098285010e 0xfc3188033116d) (w 0xa340444033803e 0x21c00980b7004e 0x14044f48070804f 0x2f4423383391182)))) (q (q (q (w 0x4c1f6841b0826 0x230c01980b5003e 0xfe043806d000e 0x1d4460e81eb0111) (w 0x1465e88013010e 0xfe00f8033007e 0x1d440f5899f00e5 0xcc00f803f17a2)) (q (w 0xbcc35d88b70072 0x8cc2198396803f 0xce00d81ab034e 0xcc06a87bd04f9) (w 0x16d410a811f15c6 0x4c3a8801b000e 0x7c54b8033810e 0x13e02788c0807f))) (q (q (w 0xfc3a881a50b96 0xbcc003801f1186 0xf640a68586807f 0x1f425a86410d06) (w 0x222c1f980d1015a 0xfc3c187b50eb2 0x230c3a8801b0b6a 0x22dc00f8033000e)) (q (w 0xfb402840618d76 0x146030801f0066 0x104c2e381fb0461 0x1254032831105fa) (w 0x220c328805107b6 0x17a440a826904ce 0x9c0d280ad0cd2 0x18400987510036))))) (q (q (q (q (w 0x1eb439587a90f06 0x21c01f875901a2 0x1c00f80331186 0xe435d88b705e6) (w 0x22dc2068a58803f 0x1a410d8549037a 0xff41328189041a 0x2b640c782ef05e2)) (q (w 0x21c00987510292 0x9e00f80071186 0x4c3a8818f09b1 0x940094033803e) (w 0x3f2012c027003e 0x282c05e8acd0bca 0x3a45518179036e 0x7040ed8a7f00ee))) (q (q (w 0x239c15f88a10e2a 0x7c404488f915d2 0xb1c02a80870036 0x1d4400f88fb000e) (w 0xbcc01280330026 0x2f4200fc01f0162 0x1d4400f848900ea 0x246406e402585e6)) (q (w 0x19a415c826d0386 0x34446085830142 0x12240128a8b116e 0x1c461801f0aca) (w 0x1c2da8092804f 0x122400d80270a4e 0x1743a84027803e 0x9c019c01f17a2)))) (q (q (q (w 0xac1408c3a804f 0x85401684b503ea 0x4c00380210152 0x1e00f84890036) (w 0x8600f802306e9 0x1c1798751047e 0x6c5e8803303ae 0x9e013801f0912)) (q (w 0x7c202802313c5 0x15bc15140138026 0x7c2b2801b08e6 0x12bc1e582888057) (w 0x155c335402b8056 0xdd426a84fb0546 0xae425785310a5e 0x160c334826d0026))) (q (q (w 0x8c3a888c105e6 0x2f442b2802702b2 0x6c05080251516 0x149c20c4013803e) (w 0x122400d8bd10026 0x6c0154013803e 0x7c2b280230912 0x1c010802702b2)) (q (w 0x74a010c75117a2 0x1d44010852703d2 0x7c244801b000e 0x6c00f81d70026) (w 0x4e11a80078066 0x1eda00dc3890f25 0x1db43da87590a22 0x1c2db401f8f06)))))))) (q (q (q (q (q (q (w 0xebc15a81ae8043 0x8e16482570b7e 0x14bc27d868f0b3d 0x22ba012c5590572) (w 0x1c08484bb030e 0xdb422a8496804f 0x138c1e2846c8057 0xcf427a872d0616)) (q (w 0xbb4331402d800e 0x218c28b403389b6 0x110c23786e115de 0x13fc15882b70b62) (w 0xfec0ea8032807f 0x156453188db070e 0xdbc18783688067 0x197c12b82ed00de))) (q (q (w 0xe4419a853f0376 0x139c221843b087a 0xdbc1684051800e 0x189c24b83bb0402) (w 0xac02888770b42 0x1a54345885f0536 0x444087860b0c66 0x185c30c861d0206)) (q (w 0x8ac2738a33038a 0x13fc11d402b8572 0x17618688c280a3 0x18627c805705e5) (w 0x28400e81270059 0x69a016c0070d76 0x20941c6811b1626 0xc041e2847b0a5e)))) (q (q (q (w 0xb4237805111fa 0x5e458d88f7067a 0x1c27c810b09fe 0xb617980611516) (w 0xb404e82d709e9 0x18423580a080c3 0xb7a016c2f3005a 0x186003801d0af6)) (q (w 0x7a016c02d17a1 0x187c4618061152e 0x216c349826d07e6 0x15643a8861311b6) (w 0x160c33482b90142 0x1b1c06c8b5a80cb 0xfcc531826504f2 0x18400288c30022))) (q (q (w 0x1d4435d801d132e 0x1c2c186690572 0xac136803280c3 0x147c3f387390ec6) (w 0x4b442440338572 0xf0430b822b099a 0xcc00f87ad0eb2 0xae4032842700c2)) (q (w 0x19a405086bb0ab2 0x2f44290802d0b06 0x61c369402d85e6 0xd42019c0070de2) (w 0x13fc0ba85b108c6 0x4ec412406183e6 0x129c16b83c5069e 0x18416a88fd00a2))))) (q (q (q (q (w 0xe0c58d841f02fe 0x13fc08588f710b2 0x19a4003802d09f2 0xb8a028cbd105e6) (w 0x9e44dd406182e6 0x82408a834480cb 0xc8c0cb82d10262 0x208c25385850712)) (q (w 0xd2c254860b0d16 0x186c22183b9097a 0x1841f686170c32 0x19402c8a2f11b6) (w 0x156427385210922 0x92032c0070572 0x3a036c007131e 0x16841a581b5033e))) (q (q (w 0x28cc30c868b0b3e 0x9cc15c85590a42 0x1ea436f400f84ee 0xa7c367804503fa) (w 0x17b42e6808b02a6 0x167c0c8869300df 0x14bc1f684fb095a 0xae42ac84e7004a)) (q (w 0x96003827704e6 0x17bc0d081a30a75 0x167c2d0834b040e 0xe2403786730d26) (w 0x139c290800f004a 0x160c03282b90ab2 0x9dc139802d00a2 0x1c0c3400f8142)))) (q (q (q (w 0x8a4165811c804b 0x16141c482090342 0x208c036808b053a 0x110c1a588150c16) (w 0x1841dc86170c36 0x3c02c8a2f11b6 0x160c15c8065004a 0x14401680a10ab2)) (q (w 0x3e4608bd105e6 0x1c0a1899704c1 0x1c070801c805b 0xb406c86c680a3) (w 0x17202cc26504f2 0x8a02ec0bf01a2 0xf8403c402380d6 0x1961bb8a8c80c3))) (q (q (w 0x1c16a823708e1 0xb6028802c80d7 0x16c416b846b1515 0x14617984ff011a) (w 0x1b61368a971115 0x155c30f88e9164d 0xdac52e88290cb6 0x230c1f9806d0a5e)) (q (w 0x1aec27f80e700a2 0x8c34f405185e6 0x32c067861f0e42 0x256c32d84bf01a2) (w 0xdac52e882912b2 0x142011c3f30a5e 0x12a028c00f0026 0x1ac03d84370662)))))) (q (q (q (q (w 0xbcc025c4ff046e 0x2845e8800f00a2 0x40c13d40518cd2 0x2d41f9802300d7) (w 0xfc17180651186 0x12c11e86bb0a96 0xbcc009806d09fe 0x3c02885830142)) (q (w 0x8e3348bd1000e 0x1b543c282810d95 0x2bd45b3826500d2 0x744cb802d00f2) (w 0x186400f402d800e 0xae40a3802d0cba 0x1fc00782f30ea2 0x26dc08a835d0142))) (q (q (w 0x8c2cc84270b06 0x18c02c801c803f 0x230c09283f30eb2 0x3c213835d003e) (w 0x16643a880a10572 0x160c4db81150046 0x940fc401f800e 0x8b4183803d0066)) (q (w 0x17e42ff81e7035a 0x11404c82250002 0xc414f81a1012e 0x246430b80190c16) (w 0x8d40368a2f0f0a 0x26dc08a801f0d76 0x3c17980a109ce 0x14842c180230572)))) (w 0xcbd1000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74961444461316533595144223),(1,1761313),(3,223),(4,11409694859),(5,76170628539837506787680401),(6,11544101011),(7,9150449853950691901471),(8,67707741929084948352073759),(9,1499250),(10,90552084902863351710459217417332447690902122260537366),(11,129205569708205),(13,1085491220153893009),(14,999899731583770721),(16,246),(17,74960485203569018073776159),(18,132506251927705),(19,1085473068547317791),(21,11802293822167368935827891598122790287963871852444646073696287),(23,8080281956762583310425),(24,94905288935630121780789279),(25,1085491212099747864),(26,74357239923035793500930205),(27,842273196212314227),(28,15033958433),(29,94912114339021036592758839),(30,83566574952471),(32,309515236545769524621889232925),(33,1116976275706552375),(36,1414163272303001611),(37,1139543212648308850),(38,6368961373795884011951493940174897),(39,1927646206180843551),(41,71947000857817277339220382600986361878),(42,1581239),(43,1139543212648317146),(44,3712114277287716608201823105851449),(45,76169189644257962249576526),(46,8080367521303252688919),(47,1058452027854938269),(48,8080642278821727363186),(51,240186967199484578607015387161),(53,6511203194341896603544967954259990),(54,9150449851752071569465),(61,132506252378321),(64,74962293083605374415929496),(66,93695994163116321102151711),(69,12483526683),(71,4464575984432851640345),(72,2454411750218125035474440857845791),(74,75264709154581202838585528),(79,1139543212648317115),(80,2031736),(81,581897709164485756042518716442),(82,309521583812322030925807845408),(83,284753715345052498620269723679),(85,103366643761299),(89,86446866914381592246091807),(90,100061396852759),(91,15772074157),(113,299616248301339463385859964953),(114,8670983144970600906866),(122,121510666264731),(123,8154420248466060157078),(134,4482947376886669760739649415938182),(145,71032730817071915745009831),(150,3383607),(151,8301904116411758010391),(160,120410953375858),(163,16577650802),(167,2089306092920087586909012038434833),(192,8043600154838469697559),(193,869296444452053127),(195,1085491220153868441),(225,19647258430245742634549270),(228,135804921471090),(232,135804921208946),(239,100067571810419),(241,537320987417808517285672173590),(244,102816552444077),(246,1058470169796780186),(251,990912328974688403),(258,8670811972445465002098),(263,120410819158130),(265,1117028511636701299),(267,37783174906860529969782809),(268,102816350888050),(282,14899667058),(287,1058470171877269679),(290,1085491220087267537),(292,129362183930170934248792090),(293,11437499272096421175318),(301,1277980),(302,103916064071848),(327,4237620758467613838740568924691081802153418784),(332,123156644544545),(338,8191345281052122964082),(341,11585393033590585540658),(351,9866182799),(358,18136064199188913963876374),(377,234),(381,129758144512187),(388,14698602610),(389,14228750536),(394,14315123814493300858897),(397,1139534415481421978),(399,128105319882922),(403,986392234793754779),(407,13909362977973501091862),(413,684613669787197518),(415,76171477090079191346675864),(422,76170997470230225832083610),(425,129207784546474),(428,1135043453391888462),(434,9187586566719794389107),(441,9187564039927510597789),(444,26297162157928485549760538),(448,132505379938449),(459,842273747041992818),(463,27506087995559712257204246),(466,6899902032168378056819),(468,102815814008966),(469,1761394),(470,1117014767741354099),(478,106114617417881),(491,1540331134025130066),(494,116010692010099),(499,76473671845176427259707506),(503,9731956871),(510,11745460392),(520,8892344075504718454937),(521,136903761952921),(522,9335174027361318961352),(523,136903762043084),(529,37782326473739374294351901),(531,138553095626845),(532,104576326557677776622018591),(535,27808651527885493341773846),(550,1711498158918238268),(560,1121528813467689120),(577,1121502422503907500),(590,1013430323420307610),(591,1058452027854938272),(593,1121520016703488200),(601,1085491219483164841),(615,8302034753247350628509),(624,1085491219952566425),(630,8892344075504785293469),(633,1022419930287661190),(634,139104396075196),(636,1859699),(646,11437526309087280939033),(647,777501607424721258607714721842),(649,9298240006267967332527),(650,1966314),(672,16711925874),(676,1581110),(705,1523770),(715,837755300987322429),(718,1135026959375114318),(740,3449143),(741,3514655),(742,3547451),(753,477879613958434222971333853206),(758,3547423),(768,36574286084320138514333728),(772,3547447),(773,3383611),(774,3416379),(790,981886983817388059),(792,123158188392481),(794,3187027),(796,3383639),(805,9335137998013403193519),(809,1085495067169734827),(820,2064508),(861,1835104),(871,79170139054095),(874,12013895848),(879,32040223802813787805122570),(901,123158188490785),(915,10201391128),(918,139104396075209),(936,174),(973,1950076232918024206),(1014,12618117929805699014681),(1034,3383583),(1036,15772115086),(1041,3449209),(1055,86441553801713007995387935),(1058,8892344075503443386521),(1067,15637856426),(1071,3514721),(1079,2580767),(1089,3449175),(1100,76171514222288359344644211),(1107,12618117929806504124441),(1109,3416411),(1112,123708011520153),(1115,30),(1120,1572928),(1121,1753174),(1132,8634076146023963771018),(1138,13872496542762679066649),(1142,135797739798606),(1144,129207784136843),(1145,1085497267602423952),(1147,1139543212648317098),(1152,8191345281055680061587),(1154,11585073225236054728730),(1171,1013431976446238880),(1178,9076798001593970139286),(1193,788223403681251462),(1195,37781108803955435071840278),(1197,29319698112917294823981070),(1200,7121280974352293273658),(1205,1139539913509396685),(1210,4503237210804313755287719671758870),(1211,129205167079578),(1215,9076798002144061571272),(1222,309519768837001462063827255318),(1224,10551929453568162258970),(1227,8191178623677325320289),(1232,1121520016703504584),(1233,8670969634171383144587),(1238,36573843362462369485094944),(1243,1785946),(1245,1245208),(1246,139104396075089),(1250,11744403495),(1251,96218677207186),(1275,846853145309220565352855535686),(1277,1085496717980950733),(1279,106115221397649),(1291,1392782),(1303,11806479192865622130720),(1304,34760233285634986286137366),(1308,16711901399),(1317,15772115115),(1321,1121523865061097589),(1324,10551929453568162258958),(1326,12987052816778589241376),(1327,12618090910408166268950),(1334,16711925943),(1342,136355617005741),(1349,1490998),(1353,96218408689799),(1361,1058470171944280203),(1365,106114214789273),(1380,9298028310143821938844),(1382,1135039063399309484),(1384,11437499272096421175334),(1396,101716571013289),(1398,1135026963334570077),(1399,702640713217220636),(1405,623989790068521253647527706780),(1409,8670987648018593210506),(1422,1053944579802652841),(1424,136905372598441),(1431,9150548930945954291766),(1442,130305752514731),(1458,129205234262191),(1468,12953518113),(1486,96218677321863),(1505,18136064199188363872485390),(1512,240),(1525,319503),(1526,11409776786),(1528,1392806),(1532,120409073991835),(1537,12987052816778924843040),(1562,106115221364881),(1566,8670956114573656211590),(1569,8043649714780571410522),(1584,1058470170803527819),(1591,981868291314892833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2439738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x27dc52e86350629 0x18742ad863910be 0x28bc30084cb0c2e 0x1ea402c86a5135a) (w 0x18446180110f5a 0x744cb802f1526 0x1c35d84210572 0xfcc03581c28023)) (q (w 0x28bc18488c3016a 0xae435d801100da 0x160c01180010142 0x463a88007001e) (w 0x1b3c1c888a70d8d 0x94232818b0876 0x554081808b093a 0x205431c80b50386))) (q (q (w 0x28bc18486171186 0xae4050823500da 0x3c00085830046 0x23045e880070022) (w 0x50449a80e48003 0x1aea007c007028e 0xca008c00102da 0x57c5e880270a3e)) (q (w 0x2304000801102ca 0x460038a6c8003 0x1c1ce840112fd 0x7620588988033) (w 0x7e27f896b11e5 0x121a011c0070a81 0x12a449380350786 0x1c05f812f07ca)))) (q (q (q (w 0xb60c6849c804f 0x1ed2017c19309c1 0xcbc47240358676 0x1f6401fc55904de) (w 0x18b2022c7d70d96 0x102401e4051877a 0x6043cd4027804e 0x256c24c81150cb6)) (q (w 0x1edc26782aa80b3 0x179c1b184430c1a 0xde41cf842f07da 0xe5406880a7107e) (w 0x186003822b022a 0x1b7a031c44f0845 0x73c12181ff09d6 0x24141508429008e))) (q (q (w 0x173445581570496 0x18ec25c85ed0c12 0x78c52f8a310c82 0xc46180d107da) (w 0x11e08a8a8b0456 0x1b043718aab12c1 0x1960ac816302ba 0x15402e80510301)) (q (w 0xef44dd40518206 0x1ae061805d8116 0x2d145ce80770439 0x230c1fa897507fa) (w 0x19a401f80a11472 0x5c479801f00ba 0x2a8c4fd806b0206 0x1b60038bd109f2))))) (q (q (q (q (w 0xd942418c4305d5 0xb4c27a406f8ae6 0x196c2e6850e80e3 0xdac02c849900d2) (w 0x230c62183f51642 0x114241806f05d6 0x18b41de86cb00e2 0x1ac115801700aa)) (q (w 0xfc0504045822a 0x27fc03884830cd2 0x114036808b00ba 0xbcc00b8bd100d6) (w 0x1cac0478014807f 0x9bc03387ad0f52 0x230c02e80a107ea 0x16dc0288541028e))) (q (q (w 0x560038115007e 0x23cc1ac844d0cd1 0x13e44fd86cf003e 0x7c61a89ba803f) (w 0x7e51c82eb0562 0x63c24b804115dd 0x1b1c2ce8669077a 0x28c02b87a90e56)) (q (w 0x994178801f09f2 0x182c2e4868915a2 0x7940de82a10c1e 0x54c034821d043e) (w 0x30c2e5885f1186 0x8ac2f1824901a2 0x7e00a8bd105e6 0x14c421c8b45063d)))) (q (q (q (w 0xdac22183910a5e 0xfcc52e8c0307ae 0x150400380550142 0x1c2db81471186) (w 0x29744de8426807f 0xfc4db80a10122 0x205432885e91106 0x16dc0a388c31322)) (q (w 0xbcc00a801f0a82 0xb3200ac00717a2 0x542a4401f83ca 0x97200ac6bb0ea2) (w 0x1545bc82ef163a 0xfe00a875102b2 0xff414c82870e4d 0xfc3a88b79002e))) (q (q (w 0x160c35d801502ce 0x2d400788c2802b 0x3e00a8055017e 0xbc02a803d1515) (w 0x40c016808a807f 0x178c5454041802a 0x1542c1803f0082 0x7a01fc01517a2)) (q (w 0xa9417789c70562 0x1c0c68465005a 0x162426587ec805b 0x1eb43638043006a) (w 0x271416640358142 0x147c36985970a1a 0x17244118751006a 0x2840a885e91106)))))) (q (q (q (q (q (w 0x1d64597814e806b 0x65401a869f0ec6 0x12c334802d067e 0x1d4418485411186) (w 0xfc00785830082 0x2f4400a8055005e 0x29f40c1400f800e 0x15cc57d80f7021a)) (q (w 0x61c20884090016 0xf4013812f108a 0x178a005c007017e 0x2c2c181870c5a) (w 0x2f4400784f900ae 0x38a013c007002a 0xdcc4db80a1022a 0x1bc2016c007031a))) (q (q (w 0x16c28f866912ae 0x2c01389bb005a 0x13e402b8055002a 0x160c1158bd1001e) (w 0x5403089b68017 0x13e402b800b1186 0x2a2c2c18bd1001e 0x7c574400b80aa)) (q (w 0xbc417783fd0562 0x64c0c68034803f 0x230c33480d1003e 0x5c2a081470096) (w 0x26dc3a881150b6e 0x3c5e880150b06 0x15454580070016 0x5423083ac8017)))) (q (q (q (w 0x154005800302b2 0x2b22007c00717a2 0x11c00b84a909da 0x15c2c189b70ea2) (w 0x5427c8bd1001e 0x1c02a800b02b2 0x83c3298438801f 0x1ec12281e115d2)) (q (w 0x5c04082f107fa 0x54230802f00aa 0x7e003800b02b2 0x1d4200dc0070035) (w 0x3e0078bd1003e 0x2f0a00fc0650d41 0x87c0f2811500d2 0x22c40ec8ae918de))) (q (q (w 0xbc417783fd0562 0x230c0688017003e 0x3c02a8a8b0006 0x2c0ac8bd10036) (w 0x22dc1798751002a 0x1ed42ce8c028017 0x560038900801f 0x268a00bc00711b1)) (q (w 0x1c1b9401b800e 0x7e0e08750800f 0x1d42013cb030ea1 0x127c3a8402d9546) (w 0xd64a98750805f 0x1d4201ecb650ea1 0xc9c3a8403f8c96 0x10e11f87508083))))) (q (q (q (q (w 0x1d42022c5130ea1 0x48c3a8404783d2 0x14602f87508097 0x22da001c0031185) (w 0x1b1a000c00b0002 0x294a012c6e7004a 0x156100859f10ae 0x16641f886f0061)) (q (w 0x217c30b8689051d 0x105202dc6110c16 0x1764fd84ff0e5a 0x105c44c80190615) (w 0x15436f40198ae6 0x139c024829b03ca 0x29645f580848093 0x184430785cb0b92))) (q (q (w 0x104c349804880ab 0x91c3d486c700a6 0x8ac27c89fb09ce 0x99c13482650572) (w 0x1340154049931a 0x67c024851f0fce 0x148427380550536 0x3444c682170572)) (q (w 0x19a44fd80191186 0x22dc27c822b00ba 0x2c2c186bb1182 0x2c01c8bd10002) (w 0xae00588c08033 0xc405188ed00b5 0x109c334811500b2 0xac35d88b7136e)))) (q (q (q (w 0x42bf85830456 0x2f4427c801900ae 0x2632005c00b0072 0x8a00cc26b018e) (w 0x15a005c0010016 0x182c01d403180ba 0x9941718617025a 0x128c4d0837d012a)) (q (w 0xc42b98407003a 0x147c012401d89f2 0x3444ab40258066 0x230c00c8025116e) (w 0xc433482b9003a 0x401585830456 0x8c27c800b17a2 0x1c12d40198002))) (q (q (w 0x26dc115839500c6 0x13e402b85830cd2 0x640ac84610006 0x8c0008bd10016) (w 0x4454582f30002 0x16a400a40018002 0x40ef80ab015e 0x1e10980208007)) (q (w 0xabc01b83dd002d 0x292c000400b8002 0x6608c80008023 0x200ec2a90001) (w 0x8640004025855e 0x5600a80008057 0x2018c0370001 0x6c0004027804e))))))) (q (q (q (q (q (w 0xce5fc80008037 0x201bc4f30001 0xe5c000403998c2 0x1264bb80008077) (w 0x2026c1ed0001 0xbec000402f805e 0x15604f800080a7 0x201ec03d0001)) (q (w 0x7dc000403f807e 0x106020800080af 0x202cc3a50001 0x81400040438086) (w 0x116022800080b7 0x202ec8190001 0xea4000405f869a 0x11e023800080c3))) (q (q (w 0x2025c04b0001 0x14400040638166 0x6027800080a3 0x92027c01105e5) (w 0x17a00ec01d0082 0xe040418469005e 0xafc05780150a62 0xcc00ac05d00b2)) (q (w 0x13e402a8857003a 0x1060278bd1008e 0xe402ac1c90041 0x7c02d8c3d0036) (w 0xac36a8bf117da 0x13c0238041003a 0x13e4025401d85e6 0xcc008803b17e2)))) (q (q (q (w 0x7600e82f30022 0x9a00fc8f1004d 0x12200fc01f0062 0x13e40e883e701ea) (w 0x8447b84ff007e 0x13e400f402b8022 0x13ec0528668803f 0xac42968aed1186)) (q (w 0x215c02881470142 0xac0088021007a 0x40074039803e 0x18c40a85cb0ca2) (w 0xac00f83ab1186 0x122000c0391516 0x10c04181d1006a 0xbc42b85310052))) (q (q (w 0x440108bf100ba 0x445b400f803e 0x8c35d801d17a2 0x16a000c01d003e) (w 0x285c01383ef006e 0x438586310012 0x74008801f001e 0x10a000c2f317a2)) (q (w 0x26009801d09f2 0x5a000c2f30002 0x4e0088061074e 0xc6c22f84b31599) (w 0x1341d38057001a 0x2c02c835300a6 0x13e400380310026 0x13c02c40018002))))) (q (q (q (w 0xb2000c001000a 0x2fc2002c01b00aa 0x174002805b0052 0x600082f30022) (w 0x4002c01f05e5 0x74402182f2800f 0x1c02780250042 0x6416e40018002)) (q (w 0x4405b803d17da 0x2e0088032800f 0x3600880330001 0x34015800f000d) (w 0x6179800117a2 0x12402980030089 0xe27c85150022 0x12447b88570029))) (w 0xbcc02384f90022 0x2c17940038006 0x401180050006 0x2f30012))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h79 h88 h90 h95 h97 h103 h115 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2439738 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4158,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),Z2252,Z3572⟩,⟨Z372,Z1428,Z2377,Z3863⟩,⟨Z617,(R u98 Z1736 98),Z2782,(R (R Z3963 u23 23) u79 79)⟩,⟨Z797,Z2053,Z3087,Z4064⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1181 u95 95) u119 119),Z2276,Z3620⟩,⟨(R u65 Z440 65),(R (R Z1473 u31 31) u61 61),Z2468,Z3902⟩,⟨Z654,(R u34 Z1812 34),Z2859,Z3983⟩,⟨(R u18 (R u1 Z838 1) 18),Z2096,(R (R Z3200 u61 61) u64 64),Z4097⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1297 18),(R Z2328 u125 125),Z3724⟩,⟨Z513,Z1516,(R u98 (R u82 Z2577 82) 98),Z3924⟩,⟨Z713,(R u34 Z1906 34),Z2940,Z4011⟩,⟨Z949,(R u98 Z2145 98),Z3324,Z4119⟩⟩,⟨⟨Z281,(R Z1392 u95 95),Z2357,Z3794⟩,⟨Z558,Z1617,Z2692,Z3944⟩,⟨Z781,(R u55 Z1968 55),Z2992,Z4043⟩,⟨(R u82 Z1011 82),Z2217,Z3452,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1094 18),Z2256,Z3579⟩,⟨(R Z404 u88 88),Z1438,(R u127 Z2411 127),Z3873⟩,⟨Z625,(R u98 Z1742 98),Z2789,(R (R Z3969 u79 79) u103 103)⟩,⟨Z817,Z2057,(R (R Z3096 u59 59) u64 64),Z4070⟩⟩,⟨⟨(R u65 Z126 65),Z1242,(R (R Z2302 u47 47) u61 61),Z3641⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),(R Z2484 u128 128),Z3909⟩,⟨(R Z666 u79 79),(R u98 Z1829 98),Z2897,Z3988⟩,⟨(R u82 (R u65 Z864 65) 82),Z2109,Z3223,(R Z4106 u103 103)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),Z2332,Z3739⟩,⟨Z524,Z1534,(R u55 Z2595 55),Z3929⟩,⟨Z720,(R u34 Z1918 34),Z2952,(R Z4019 u23 23)⟩,⟨(R Z967 u115 115),(R u98 Z2154 98),Z3333,Z4124⟩⟩,⟨⟨Z300,Z1399,Z2362,Z3823⟩,⟨(R Z564 u79 79),Z1644,Z2706,Z3950⟩,⟨Z785,(R Z1980 u47 47),(R Z3013 u90 90),Z4048⟩,⟨Z1051,Z2221,Z3463,(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1109 82),Z2262,Z3595⟩,⟨(R u1 Z411 1),(R Z1442 u90 90),Z2435,Z3878⟩,⟨Z632,Z1754,Z2804,(R Z3974 u79 79)⟩,⟨Z821,Z2064,(R Z3119 u128 128),Z4075⟩⟩,⟨⟨Z139,Z1273,Z2313,Z3670⟩,⟨Z455,Z1500,Z2499,Z3914⟩,⟨Z671,(R u98 Z1839 98),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3996⟩,⟨(R u82 Z901 82),(R Z2116 u97 97),(R (R Z3227 u125 125) u128 128),(R Z4110 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z1369,Z2341,Z3758⟩,⟨Z531,Z1541,(R u55 Z2606 55),Z3933⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1936 98),(R Z2960 u125 125),(R (R Z4028 u23 23) u115 115)⟩,⟨(R u18 Z981 18),(R u98 Z2163 98),Z3355,Z4128⟩⟩,⟨⟨(R Z323 u23 23),Z1406,Z2367,Z3840⟩,⟨Z590,(R (R (R Z1657 u88 88) u95 95) u128 128),(R (R Z2747 u119 119) u125 125),(R Z3955 u115 115)⟩,⟨Z789,Z2019,(R u127 Z3045 127),Z4055⟩,⟨Z1064,Z2227,Z3491,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1126 u88 88),Z2268,Z3615⟩,⟨(R u1 Z421 1),Z1452,(R (R Z2460 u47 47) u64 64),Z3896⟩,⟨Z650,(R (R (R Z1795 u97 97) u103 103) u115 115),(R u63 (R u55 Z2814 55) 63),(R Z3978 u79 79)⟩,⟨(R Z825 u79 79),Z2080,Z3177,(R Z4079 u103 103)⟩⟩,⟨⟨Z185,(R Z1282 u90 90),(R Z2323 u125 125),Z3716⟩,⟨Z498,Z1504,(R u34 (R u18 Z2551 18) 34),(R Z3919 u79 79)⟩,⟨Z695,Z1886,(R (R Z2933 u59 59) u61 61),(R Z4005 u115 115)⟩,⟨(R u82 Z912 82),(R u34 Z2128 34),Z3317,Z4114⟩⟩,⟨⟨(R u65 Z237 65),Z1381,Z2345,Z3763⟩,⟨Z546,(R Z1548 u90 90),Z2656,Z3938⟩,⟨Z777,(R u98 Z1944 98),Z2966,(R Z4038 u103 103)⟩,⟨(R u82 Z998 82),(R (R Z2193 u47 47) u59 59),Z3437,Z4132⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1413,Z2371,Z3858⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3959⟩,⟨Z793,Z2029,(R u127 Z3057 127),(R Z4059 u115 115)⟩,⟨Z1074,Z2233,Z3521,(R Z4154 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4159,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),Z2253,Z3574⟩,⟨Z388,Z1429,Z2378,Z3864⟩,⟨Z618,(R u98 Z1737 98),Z2783,(R Z3964 u79 79)⟩,⟨Z814,Z2054,(R (R Z3092 u59 59) u64 64),(R Z4067 u103 103)⟩⟩,⟨⟨(R u65 Z117 65),Z1196,(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨(R u65 Z441 65),Z1478,Z2470,Z3903⟩,⟨Z663,(R u34 Z1813 34),(R u55 Z2865 55),Z3984⟩,⟨(R u18 (R u1 Z840 1) 18),Z2097,(R (R Z3201 u61 61) u64 64),(R Z4103 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1299 18),Z2329,Z3733⟩,⟨Z518,Z1528,(R u98 (R u82 Z2583 82) 98),Z3925⟩,⟨Z716,(R u34 Z1910 34),Z2941,Z4012⟩,⟨Z951,(R u98 Z2148 98),Z3325,Z4120⟩⟩,⟨⟨Z287,(R Z1393 u95 95),Z2358,Z3799⟩,⟨(R Z560 u79 79),(R (R Z1629 u31 31) u64 64),(R Z2696 u115 115),Z3945⟩,⟨Z782,(R u55 Z1970 55),Z2994,(R Z4044 u115 115)⟩,⟨(R u82 Z1012 82),Z2218,Z3456,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4164,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1095 18),Z2257,Z3589⟩,⟨(R Z405 u88 88),Z1439,(R u127 Z2414 127),Z3874⟩,⟨Z627,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2793,(R Z3970 u79 79)⟩,⟨Z818,(R Z2058 u103 103),Z3111,Z4072⟩⟩,⟨⟨(R u65 Z127 65),Z1248,Z2303,Z3642⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),(R Z2485 u128 128),Z3911⟩,⟨(R Z667 u79 79),(R u98 Z1836 98),(R (R Z2906 u119 119) u128 128),(R Z3993 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128),(R Z4107 u103 103)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),Z2333,Z3741⟩,⟨Z525,Z1535,(R u55 Z2600 55),Z3930⟩,⟨Z721,(R u34 Z1922 34),Z2953,(R (R Z4022 u23 23) u103 103)⟩,⟨Z970,(R u98 Z2157 98),Z3337,Z4125⟩⟩,⟨⟨Z302,Z1400,Z2363,Z3833⟩,⟨Z565,(R (R (R Z1654 u88 88) u95 95) u128 128),(R u55 Z2713 55),Z3951⟩,⟨Z786,Z2011,(R Z3015 u90 90),Z4050⟩,⟨Z1053,Z2222,Z3465,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1119 82),Z2265,Z3596⟩,⟨(R u1 Z415 1),(R Z1444 u90 90),Z2446,Z3879⟩,⟨Z633,Z1763,Z2805,(R (R Z3975 u79 79) u115 115)⟩,⟨Z822,Z2070,(R Z3120 u128 128),Z4076⟩⟩,⟨⟨(R Z164 u2 2),Z1274,Z2315,Z3680⟩,⟨Z472,Z1501,Z2511,Z3916⟩,⟨Z678,(R u98 Z1840 98),(R (R Z2911 u88 88) u128 128),Z3997⟩,⟨(R u82 Z902 82),Z2117,(R Z3229 u128 128),(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1370,Z2342,Z3759⟩,⟨Z533,Z1542,(R u55 Z2613 55),(R Z3934 u115 115)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1937 98),(R Z2961 u125 125),(R Z4030 u23 23)⟩,⟨(R u18 Z982 18),Z2166,Z3385,Z4129⟩⟩,⟨⟨Z329,Z1407,Z2368,Z3841⟩,⟨Z607,(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨Z790,Z2020,(R u127 Z3050 127),Z4056⟩,⟨Z1065,Z2229,Z3493,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1177 u88 88) u95 95) u119 119),Z2269,Z3616⟩,⟨(R u1 Z424 1),(R (R Z1469 u31 31) u61 61),Z2462,(R Z3897 u79 79)⟩,⟨Z651,Z1799,(R u63 (R u55 Z2817 55) 63),(R Z3979 u79 79)⟩,⟨(R Z827 u79 79),Z2089,Z3196,Z4081⟩⟩,⟨⟨Z187,(R Z1283 u90 90),(R Z2325 u125 125),Z3718⟩,⟨(R (R Z509 u66 66) u90 90),Z1510,(R u34 (R u18 Z2557 18) 34),Z3920⟩,⟨Z700,Z1898,(R (R Z2934 u59 59) u61 61),(R Z4006 u115 115)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u34 Z2131 34),Z3318,Z4115⟩⟩,⟨⟨(R u65 Z238 65),(R Z1388 u95 95),Z2351,Z3764⟩,⟨Z547,(R Z1551 u90 90),Z2670,Z3939⟩,⟨Z778,(R u98 Z1948 98),Z2977,Z4039⟩,⟨(R u82 Z999 82),(R (R Z2195 u47 47) u59 59),Z3439,Z4134⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1425,Z2374,Z3859⟩,⟨Z614,(R u34 Z1719 34),Z2753,Z3960⟩,⟨Z794,Z2031,(R u127 Z3063 127),Z4060⟩,⟨Z1076,Z2240,Z3525,(R Z4155 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1088 18),Z2254,Z3575⟩,⟨(R Z400 u88 88),Z1430,Z2379,Z3866⟩,⟨Z621,(R u98 Z1739 98),Z2787,(R Z3965 u79 79)⟩,⟨Z815,Z2055,(R (R Z3093 u59 59) u64 64),Z4068⟩⟩,⟨⟨(R u65 Z118 65),Z1199,(R (R Z2299 u47 47) u61 61),Z3635⟩,⟨(R u65 Z443 65),Z1479,Z2479,(R Z3906 u103 103)⟩,⟨Z664,(R u98 Z1826 98),(R u55 Z2866 55),Z3985⟩,⟨(R u82 (R u65 Z859 65) 82),Z2102,Z3221,(R Z4104 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1305 18),Z2330,Z3735⟩,⟨Z519,Z1529,(R u98 (R u82 Z2586 82) 98),Z3926⟩,⟨Z718,(R u34 Z1911 34),Z2946,Z4014⟩,⟨Z960,(R u98 Z2151 98),Z3327,Z4122⟩⟩,⟨⟨Z288,Z1394,Z2359,Z3813⟩,⟨(R Z561 u79 79),(R (R Z1630 u31 31) u64 64),(R Z2697 u115 115),Z3946⟩,⟨Z783,(R u55 Z1974 55),Z2997,Z4045⟩,⟨Z1023,Z2219,Z3460,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),Z2258,Z3591⟩,⟨Z406,Z1440,(R u127 Z2420 127),Z3875⟩,⟨Z628,Z1751,Z2794,(R Z3971 u79 79)⟩,⟨Z819,(R Z2059 u103 103),Z3112,(R Z4073 u115 115)⟩⟩,⟨⟨(R u65 Z128 65),Z1259,Z2307,Z3651⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),(R Z2486 u128 128),(R Z3912 u115 115)⟩,⟨(R Z668 u79 79),(R u98 Z1837 98),(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z3994 u103 103)⟩,⟨(R u18 Z894 18),(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128),(R (R Z4108 u103 103) u115 115)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1366 u31 31) u59 59),Z2337,Z3745⟩,⟨Z529,Z1536,(R u55 Z2601 55),Z3931⟩,⟨Z723,(R u34 Z1924 34),Z2958,(R Z4024 u23 23)⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),Z3339,Z4126⟩⟩,⟨⟨Z309,Z1401,Z2364,Z3835⟩,⟨Z584,(R (R Z1655 u95 95) u128 128),Z2733,Z3952⟩,⟨Z787,Z2013,(R Z3016 u90 90),(R Z4053 u103 103)⟩,⟨Z1058,Z2223,Z3467,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1120 82),Z2266,Z3613⟩,⟨(R u1 Z417 1),(R Z1446 u90 90),(R (R Z2458 u47 47) u64 64),Z3881⟩,⟨Z634,Z1769,(R u63 (R u55 Z2808 55) 63),(R Z3976 u79 79)⟩,⟨Z823,Z2076,(R Z3122 u128 128),Z4077⟩⟩,⟨⟨Z172,Z1277,Z2317,Z3697⟩,⟨(R Z484 u2 2),Z1502,(R (R Z2537 u97 97) u115 115),Z3917⟩,⟨Z692,Z1852,Z2912,Z3998⟩,⟨(R u82 Z906 82),(R u34 Z2122 34),(R u127 Z3258 127),(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z1371,Z2343,Z3760⟩,⟨Z541,Z1546,Z2647,Z3935⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1942 98),(R Z2964 u125 125),Z4034⟩,⟨(R u18 Z983 18),Z2170,Z3417,Z4130⟩⟩,⟨⟨Z332,Z1411,Z2369,Z3848⟩,⟨Z611,(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z3957⟩,⟨Z791,Z2021,(R u127 Z3051 127),Z4057⟩,⟨Z1069,Z2230,Z3495,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2270,Z3618⟩,⟨(R u65 Z434 65),(R (R Z1470 u31 31) u61 61),Z2463,Z3899⟩,⟨Z652,(R u34 Z1800 34),(R u63 (R u55 Z2820 55) 63),(R Z3980 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2091,(R (R Z3198 u61 61) u64 64),(R Z4091 u115 115)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1285 u90 90),(R Z2326 u125 125),Z3719⟩,⟨(R (R Z510 u66 66) u90 90),Z1513,(R u34 (R u18 Z2560 18) 34),Z3921⟩,⟨Z701,(R (R Z1900 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),Z4007⟩,⟨Z917,(R u34 Z2135 34),Z3321,Z4116⟩⟩,⟨⟨(R u65 Z239 65),(R Z1389 u95 95),Z2355,Z3767⟩,⟨Z548,(R Z1552 u90 90),Z2690,(R Z3940 u79 79)⟩,⟨Z779,(R u55 Z1961 55),Z2978,Z4040⟩,⟨(R u82 Z1000 82),(R (R Z2196 u47 47) u59 59),Z3445,(R Z4135 u115 115)⟩⟩,⟨⟨Z363,Z1426,Z2375,Z3860⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),Z2776,(R Z3961 u79 79)⟩,⟨Z795,Z2051,(R Z3068 u115 115),Z4062⟩,⟨(R u18 Z1077 18),Z2242,Z3553,(R Z4156 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1089 18),Z2255,Z3578⟩,⟨(R Z403 u88 88),Z1437,Z2380,Z3868⟩,⟨Z622,(R u98 Z1740 98),Z2788,(R Z3966 u79 79)⟩,⟨Z816,Z2056,(R (R Z3094 u59 59) u64 64),Z4069⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R (R Z2300 u47 47) u61 61),Z3639⟩,⟨(R u65 Z446 65),Z1481,(R Z2482 u128 128),Z3908⟩,⟨(R Z665 u79 79),(R u98 Z1827 98),(R u55 Z2869 55),Z3986⟩,⟨(R u82 (R u65 Z862 65) 82),Z2103,Z3222,(R Z4105 u103 103)⟩⟩,⟨⟨(R u1 Z207 1),Z1341,Z2331,Z3737⟩,⟨Z522,Z1530,(R u98 (R u82 Z2587 82) 98),(R Z3928 u103 103)⟩,⟨Z719,(R u34 Z1916 34),Z2947,Z4016⟩,⟨(R Z966 u115 115),(R u98 Z2152 98),Z3328,Z4123⟩⟩,⟨⟨(R Z296 u66 66),Z1395,Z2361,Z3816⟩,⟨(R Z563 u79 79),(R (R Z1631 u31 31) u64 64),Z2700,(R Z3949 u103 103)⟩,⟨Z784,(R u55 Z1977 55),Z3003,Z4046⟩,⟨(R Z1046 u23 23),Z2220,Z3462,(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4167,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1108 82),Z2261,Z3593⟩,⟨(R u1 Z408 1),(R Z1441 u90 90),(R (R Z2430 u79 79) u103 103),Z3876⟩,⟨Z630,Z1753,Z2795,(R Z3972 u79 79)⟩,⟨Z820,(R Z2060 u103 103),(R Z3118 u128 128),Z4074⟩⟩,⟨⟨(R u65 Z129 65),Z1260,Z2311,Z3661⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R Z2487 u128 128),Z3913⟩,⟨(R Z670 u79 79),(R u98 Z1838 98),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3995⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128),(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1367 u31 31) u59 59),Z2339,Z3756⟩,⟨Z530,Z1540,Z2604,Z3932⟩,⟨(R Z746 u47 47),(R u98 Z1932 98),(R Z2959 u125 125),(R Z4027 u23 23)⟩,⟨(R u18 Z972 18),(R u98 Z2161 98),Z3341,(R Z4127 u115 115)⟩⟩,⟨⟨Z318,Z1404,Z2365,Z3837⟩,⟨Z588,(R (R (R Z1656 u88 88) u95 95) u128 128),Z2736,Z3954⟩,⟨Z788,Z2016,(R Z3017 u90 90),Z4054⟩,⟨Z1063,Z2224,Z3488,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1121 82),Z2267,Z3614⟩,⟨(R u1 Z420 1),Z1447,(R (R Z2459 u47 47) u64 64),Z3895⟩,⟨Z643,(R (R (R Z1793 u97 97) u103 103) u115 115),(R u63 (R u55 Z2811 55) 63),(R Z3977 u79 79)⟩,⟨(R Z824 u79 79),Z2077,(R Z3123 u128 128),Z4078⟩⟩,⟨⟨Z184,Z1280,Z2320,Z3706⟩,⟨Z486,Z1503,(R (R Z2538 u97 97) u115 115),Z3918⟩,⟨Z694,Z1875,Z2922,Z4000⟩,⟨(R u82 Z909 82),(R u34 Z2125 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z1376,Z2344,Z3762⟩,⟨Z542,(R Z1547 u90 90),Z2655,Z3936⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1943 98),Z2965,Z4035⟩,⟨(R u18 Z985 18),(R (R Z2191 u47 47) u59 59),Z3427,Z4131⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1412,Z2370,Z3854⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),(R Z2751 u125 125),Z3958⟩,⟨Z792,Z2026,(R u127 Z3056 127),Z4058⟩,⟨Z1070,Z2232,Z3496,(R Z4153 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2271,Z3619⟩,⟨(R u65 Z437 65),(R (R Z1471 u31 31) u61 61),Z2466,Z3901⟩,⟨Z653,(R u34 Z1810 34),(R u63 (R u55 Z2823 55) 63),(R Z3982 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2093,(R (R Z3199 u61 61) u64 64),Z4093⟩⟩,⟨⟨Z194,(R Z1286 u90 90),(R Z2327 u125 125),Z3722⟩,⟨Z512,Z1515,(R u34 (R u18 Z2561 18) 34),Z3923⟩,⟨Z703,(R (R Z1901 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z4008⟩,⟨Z948,(R u34 Z2137 34),Z3323,(R Z4118 u115 115)⟩⟩,⟨⟨Z275,(R Z1390 u95 95),Z2356,Z3773⟩,⟨Z554,Z1606,Z2691,Z3942⟩,⟨Z780,(R u55 Z1964 55),Z2989,Z4041⟩,⟨(R u82 Z1010 82),Z2197,Z3451,Z4136⟩⟩,⟨⟨Z369,Z1427,Z2376,Z3861⟩,⟨Z616,(R u98 Z1735 98),Z2781,(R Z3962 u79 79)⟩,⟨Z796,Z2052,Z3071,Z4063⟩,⟨(R u18 Z1081 18),Z2250,Z3559,(R Z4157 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
