import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1499191) (lf 138003542139091) (lf 1139544861982818492)) (node (lf 3422773267) (lf 68723570860061) (lf 15705358563) (lf 3490127)) (node (lf 1286173) (lf 7315529805) (lf 13429734148749316948012) (lf 3424633)) (node (lf 129205167022219) (lf 16443482325) (lf 136905641074869) (lf 133053390143546))) (node (node (lf 13355835527) (lf 1107986675685277862) (lf 68725987057749) (lf 3326211)) (node (lf 954862087519273109) (lf 1745101) (lf 135805189808295) (lf 3318163)) (node (lf 10335993998) (lf 5436416017) (lf 13577380161132188991568) (lf 83572547584016)) (node (lf 8707709976289488486540) (lf 1108004270019068102) (lf 9150697582724241866934) (lf 126458467762266))) (node (node (lf 11476787339) (lf 136901614297269) (lf 139103322218653) (lf 3309861)) (node (lf 118209782145171) (lf 7047028807) (lf 136904835915977) (lf 3260777)) (node (lf 12282306727) (lf 1728595) (lf 64329148424243) (lf 123155503644696)) (node (lf 11879653521) (lf 53332287332377) (lf 1121531563521933496) (lf 136355683172466))) (node (node (lf 9731956871) (lf 11584834534455803985946) (lf 70925010280529) (lf 3391803)) (node (lf 50031738707987) (lf 7181279307) (lf 138004616011947) (lf 3482023)) (node (lf 11879653513) (lf 1089990970954121427) (lf 2007157) (lf 1490998)) (node (lf 837769598330101906) (lf 136904298930377) (lf 68727329366109) (lf 837769598330101906)))) (node (node (node (lf 9799024774) (lf 11437260579666835849238) (lf 138003407855771) (lf 210015311609918)) (node (lf 12013707411) (lf 139100906021037) (lf 57731273482279) (lf 3408215)) (node (lf 85837127537679366701088780) (lf 15906480331) (lf 132507057873101) (lf 3187075)) (node (lf 4094042157) (lf 48934106587159) (lf 1135041812513849524) (lf 1785946))) (node (node (lf 13745036271623) (lf 1107986125593821334) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 47830433718279) (lf 6912811079) (lf 1108013067185733798) (lf 3490145)) (node (lf 53328528744465) (lf 62128917192781) (lf 132507057856721) (lf 1179664)) (node (lf 11476983951) (lf 1108004270018969750) (lf 13872528070710125199448) (lf 138553095848026))) (node (node (lf 13624500363) (lf 136901614280857) (lf 9298167940976811344028) (lf 3244331)) (node (lf 118209782145159) (lf 14564270279) (lf 136904835670185) (lf 3457387)) (node (lf 15503646887) (lf 63228026216531) (lf 1666395090623021106) (lf 136349643374616)) (node (lf 1080961228892078224) (lf 66526963769369) (lf 16980599027) (lf 1080961228892078224))) (node (node (lf 1187857) (lf 103916399583387) (lf 106390194929471083827036192) (lf 3547567)) (node (lf 10537361547) (lf 7181262859) (lf 1126029664987136202) (lf 3424627)) (node (lf 8560118009301034123400) (lf 1089990970954113170) (lf 68727329415221) (lf 126456051843126)) (node (lf 1482805) (lf 9150593986187843240136) (lf 14020102025498824769596) (lf 1482805)))) (node (node (node (lf 4764852231) (lf 135802102669491) (lf 1126020867820175514) (lf 8658067569)) (node (lf 14161207443) (lf 851282596235411612) (lf 1612345848116068390) (lf 3539287)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 139104396091597) (lf 3416479)) (node (lf 12684992683) (lf 12617996333166656798742) (lf 16712130775) (lf 1966192))) (node (node (lf 1138699) (lf 31339772715033) (lf 123709890977949) (lf 3375377)) (node (lf 10268893331) (lf 12027736550504451858438) (lf 62129454243913) (lf 3342691)) (node (lf 1482921) (lf 123709085556881) (lf 132506990739664) (lf 136349106503696)) (node (lf 11812520078) (lf 66526426882133) (lf 136905775554793) (lf 133055940280416))) (node (node (lf 918820095555379338) (lf 1116994424628740248) (lf 6510338135) (lf 3408183)) (node (lf 48932092846103) (lf 15638077641) (lf 1925227) (lf 3244397)) (node (lf 3825541159) (lf 12470512453668838203410) (lf 138005018599603) (lf 117658213859356)) (node (lf 102816619602099) (lf 123709622509769) (lf 16846315755) (lf 102816619602099))) (node (node (lf 114908697059469) (lf 138001260044443) (lf 15101296848) (lf 3293509)) (node (lf 120409073885339) (lf 129207314768011) (lf 1126029114627145898) (lf 3195253)) (node (lf 1342104577746755594) (lf 6241853525) (lf 13724936103172250435636) (lf 136351656640566)) (node (lf 12416622771) (lf 51133398278171) (lf 139105067180253) (lf 12416622771)))) (node (node (node (lf 9597689991) (lf 135801968418983) (lf 68725987057755) (lf 8657969249)) (node (lf 7748434236364146507923) (lf 4228341815) (lf 128108608643239) (lf 3473755)) (node (lf 10335993998) (lf 1504253957554880526) (lf 1080994218401956012) (lf 3441023)) (node (lf 11879686285) (lf 135804250415303) (lf 16577880247) (lf 123159664394326))) (node (node (lf 9597722763) (lf 66524279021593) (lf 139103322218709) (lf 3178789)) (node (lf 14429659287) (lf 117661167575174) (lf 13282196226605859799080) (lf 3457383)) (node (lf 56628540153895) (lf 132505178546321) (lf 132506722107568) (lf 102264782405656)) (node (lf 62125695639569) (lf 53332287348761) (lf 136905641238713) (lf 133056342933606))) (node (node (lf 1140973575) (lf 33539064422427) (lf 778327) (lf 3522871)) (node (lf 1269787) (lf 15638012041) (lf 1630362445917470762) (lf 3375473)) (node (lf 11879653543) (lf 133605361361107) (lf 9224480056519836713138) (lf 128653330300956)) (node (lf 102816619585683) (lf 136903762043033) (lf 16846250171) (lf 102816619585683))) (node (node (lf 936845489248256136) (lf 1126003273486385306) (lf 63229100089443) (lf 3359055)) (node (lf 14698111115) (lf 1679437) (lf 62129722712109) (lf 3342709)) (node (lf 15772000427) (lf 16443416787) (lf 139104664576213) (lf 119859250413626)) (node (lf 16443187381) (lf 12765570287955625000986) (lf 1139548161054703836) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 30239992635415) (lf 121510733439131) (lf 1056863)) (node (lf 5570256915) (lf 103916399665309) (lf 16242229475) (lf 3539279)) (node (lf 51129505521691) (lf 7315628109) (lf 13429788191944845393964) (lf 3449251)) (node (lf 1053944578930204810) (lf 14832803989) (lf 1135043461982863572) (lf 136351925076026))) (node (node (lf 11208417415) (lf 1107986675685277846) (lf 68725987057741) (lf 3350935)) (node (lf 1237015) (lf 14228750536) (lf 1108013067185963206) (lf 3375457)) (node (lf 18143888220177) (lf 7584096337) (lf 13577380161132188991536) (lf 85771570872336)) (node (lf 11879669927) (lf 972895731106496662) (lf 2039929) (lf 128657491050586))) (node (node (lf 13624270987) (lf 101717107875993) (lf 139103053717661) (lf 3326245)) (node (lf 12282159239) (lf 5973352521) (lf 136904835915945) (lf 3309929)) (node (lf 15503532199) (lf 50033618231379) (lf 1666395641519816786) (lf 126454038577176)) (node (lf 16174686377) (lf 66526426865689) (lf 1121531563521802424) (lf 138554706460786))) (node (node (lf 1187983) (lf 11584834533905444192282) (lf 106390194929471084095537232) (lf 3506491)) (node (lf 50031738707979) (lf 5167996939) (lf 130307900137643) (lf 3506545)) (node (lf 15637815465) (lf 981902380739747986) (lf 68727597867123) (lf 117659958689846)) (node (lf 1089973376620331187) (lf 123709622395033) (lf 68727329235005) (lf 1089973376620331187)))) (node (node (node (lf 1105927) (lf 11437260579116744491030) (lf 1126020867820241098) (lf 2056439)) (node (lf 14161191059) (lf 139100906021021) (lf 57731273252903) (lf 3424599)) (node (lf 990878240020267148) (lf 14832771277) (lf 132507057873069) (lf 3219847)) (node (lf 7315267629) (lf 48934106488855) (lf 1135043461982617780) (lf 1835104))) (node (node (lf 22541666230281) (lf 1515577) (lf 123709890978005) (lf 3547567)) (node (lf 47832447000599) (lf 6912925767) (lf 1108012517094375590) (lf 3514795)) (node (lf 1297054836503805968) (lf 62128917192777) (lf 132507057856689) (lf 119856431841296)) (node (lf 11812552870) (lf 1108003719927611542) (lf 13872528070710125199416) (lf 126458870415456))) (node (node (lf 95117487743115) (lf 136901614182553) (lf 9298167940976811278492) (lf 3309867)) (node (lf 7896026202252887867526) (lf 15638012103) (lf 1080992019110232232) (lf 3506539)) (node (lf 15503515783) (lf 50033618214931) (lf 138005152948435) (lf 138548666662936)) (node (lf 1466419) (lf 66526426767385) (lf 16980599019) (lf 1466419))) (node (node (lf 44531361898509) (lf 138001394393259) (lf 123709890961617) (lf 3178821)) (node (lf 12550643867) (lf 12175328519691929477130) (lf 1126029664987136170) (lf 3473779)) (node (lf 1400875) (lf 1744981) (lf 68727597867093) (lf 128655075131446)) (node (lf 7852171315) (lf 8265118743802991411352) (lf 14020102025498287898684) (lf 7852171315)))) (node (node (node (lf 2617434119) (lf 101717107859607) (lf 9224362949183415074970) (lf 8658067553)) (node (lf 12013756563) (lf 1135011022429913244) (lf 1612345298024710182) (lf 3359067)) (node (lf 990895282651824268) (lf 1504253957957566534) (lf 139104396091565) (lf 3359103)) (node (lf 11611234445) (lf 12617996332616565440534) (lf 16712130743) (lf 1982578))) (node (node (lf 5033287691) (lf 66524279136297) (lf 139103053766869) (lf 3162395)) (node (lf 100615582834835) (lf 127008023060679) (lf 62129454243881) (lf 3359079)) (node (lf 1482925) (lf 132505178579089) (lf 132506990739632) (lf 138548129792016)) (node (lf 11409866894) (lf 48934106603545) (lf 136905775554777) (lf 136354475212896))) (node (node (lf 918828891648401546) (lf 1116994424628641944) (lf 794719) (lf 3424567)) (node (lf 828746454143238280) (lf 14027399305) (lf 59930565173323) (lf 3309933)) (node (lf 7046766631) (lf 120410953392339) (lf 138005018468531) (lf 119857237147676)) (node (lf 100617462112403) (lf 136904298930391) (lf 16846315739) (lf 100617462112403))) (node (node (lf 792713258540826760) (lf 846779546229620890) (lf 15101264080) (lf 3342661)) (node (lf 12550627475) (lf 128657491853515) (lf 1941613) (lf 3228021)) (node (lf 1342130966025822218) (lf 7852499029) (lf 139104933028083) (lf 138550679928886)) (node (lf 12685058227) (lf 51133398212635) (lf 139104664527069) (lf 12685058227)))) (node (node (node (lf 11208302727) (lf 135801968418967) (lf 53332555816989) (lf 3162371)) (node (lf 86321931657363) (lf 178126521466952) (lf 135805324288167) (lf 3490139)) (node (lf 1261718) (lf 1712209) (lf 1135037413930401964) (lf 3473791)) (node (lf 15906250925) (lf 119311441649815) (lf 16577781975) (lf 136353804124246))) (node (node (lf 10403029131) (lf 11511025036863824265240) (lf 123709890928797) (lf 3195173)) (node (lf 118209782161559) (lf 126457260597382) (lf 136905372803303) (lf 3506535)) (node (lf 56628540137479) (lf 132506252353681) (lf 1085497268139327664) (lf 1245208)) (node (lf 1369155862660481064) (lf 48934106505241) (lf 136905641107641) (lf 136354877866086))) (node (node (lf 9731956875) (lf 32439015923739) (lf 1843297) (lf 3211577)) (node (lf 32437539397651) (lf 8560262142083443769480) (lf 1630362445917274154) (lf 3408241)) (node (lf 12416524455) (lf 133605361377491) (lf 9076897096180008894642) (lf 131951865233436)) (node (lf 133603213631667) (lf 136904298930389) (lf 16846119099) (lf 133603213631667))) (node (node (lf 936845489248239752) (lf 1126002723126591642) (lf 194620672491619) (lf 3408207)) (node (lf 14698373275) (lf 5436448843) (lf 68726792478765) (lf 3252619)) (node (lf 12550758539) (lf 14832836821) (lf 139104664576181) (lf 123157785346106)) (node (lf 12685058197) (lf 12765570287955624935450) (lf 1139548161054703804) (lf 12685058197))))) (node (node (node (node (lf 1204359) (lf 11437260579666835947558) (lf 121510733373595) (lf 1056831)) (node (lf 10134659219) (lf 139100906021045) (lf 16242262243) (lf 3162451)) (node (lf 51131384602653) (lf 14027432139) (lf 13429788193594314162220) (lf 3506553)) (node (lf 1417261) (lf 16443416725) (lf 1135043461982863540) (lf 138550948364346))) (node (node (lf 13355901063) (lf 9076626847213796245654) (lf 68725987057693) (lf 3449251)) (node (lf 30238247673875) (lf 1630279) (lf 1108013067185963174) (lf 3408225)) (node (lf 53328528777241) (lf 6510223377) (lf 13577380161132188794928) (lf 100065222246416)) (node (lf 11879669903) (lf 1108004270019068054) (lf 66528306077785) (lf 133055537627226))) (node (node (lf 11476885643) (lf 136901614297257) (lf 139103053652125) (lf 3309863)) (node (lf 14429642887) (lf 7047159881) (lf 136905372803273) (lf 3391851)) (node (lf 127005875314855) (lf 63227757764691) (lf 1666395641519816754) (lf 131951596797976)) (node (lf 16174686353) (lf 66526963769417) (lf 1121531562716496056) (lf 138555109113976))) (node (node (lf 1171595) (lf 103916399648939) (lf 106390194929471084095537184) (lf 3522875)) (node (lf 10404368996933625331722) (lf 7181393995) (lf 138004481728683) (lf 3359091)) (node (lf 15637881001) (lf 1089988771796639890) (lf 66528306159669) (lf 119858981978166)) (node (lf 1089971177462849682) (lf 136904298930329) (lf 14020102025498824900700) (lf 1089971177462849682)))) (node (node (node (lf 1543626759) (lf 101717107957927) (lf 990912328639266970) (lf 2048246)) (node (lf 10403111059) (lf 139100905971869) (lf 1612345848116297798) (lf 3473751)) (node (lf 990895282651873428) (lf 15906513101) (lf 139104127639757) (lf 3375485)) (node (lf 7315365933) (lf 12617996333166656897094) (lf 16712130803) (lf 1884262))) (node (node (lf 900812294115631238) (lf 31339772813337) (lf 123709890977997) (lf 3383707)) (node (lf 47832446984211) (lf 5839052807) (lf 1908841) (lf 3539297)) (node (lf 160532187676712) (lf 62128917192721) (lf 132507057660081) (lf 123154966773776)) (node (lf 96768433111182) (lf 1777753) (lf 13872528070710125068344) (lf 128657893703776))) (node (node (lf 112709673787531) (lf 833265998702641304) (lf 9298154428528259072156) (lf 3211569)) (node (lf 1253401) (lf 13490512009) (lf 1117020816129196200) (lf 3539307)) (node (lf 127005875298439) (lf 63227757748243) (lf 134706483716307) (lf 102265050841116)) (node (lf 63225878470707) (lf 123709622509781) (lf 16980599003) (lf 63225878470707))) (node (node (lf 26940249612303) (lf 102816351084699) (lf 123709823844560) (lf 3227973)) (node (lf 14698127515) (lf 129207314784459) (lf 1062978719843958954) (lf 3506547)) (node (lf 58827831877675) (lf 6241820755) (lf 68727597867061) (lf 131953610063926)) (node (lf 7852204085) (lf 9150562459341049888920) (lf 139105067245805) (lf 7852204085)))) (node (node (node (lf 4765048839) (lf 135802102669479) (lf 1126020317460381850) (lf 8658034801)) (node (lf 14161240211) (lf 1135011022429847708) (lf 135805324288227) (lf 3391835)) (node (lf 10403111055) (lf 1504253957957566478) (lf 132507057627309) (lf 3383707)) (node (lf 15906218155) (lf 119311441748167) (lf 16577880295) (lf 2031736))) (node (node (lf 2885902347) (lf 66524279136281) (lf 139103053766861) (lf 3522845)) (node (lf 10268893319) (lf 118210990497927) (lf 66527500755017) (lf 3408231)) (node (lf 12081004712) (lf 132506252353737) (lf 1085497268139327664) (lf 85772107743256)) (node (lf 1450033) (lf 53332287348809) (lf 136905775456473) (lf 138553498501216))) (node (node (lf 918828892453707914) (lf 1116994424494424216) (lf 6376087639) (lf 3473719)) (node (lf 972861642219094152) (lf 15638143177) (lf 59930564976683) (lf 3342701)) (node (lf 3825606697) (lf 133605092925651) (lf 9224480056519836844242) (lf 123155772080156)) (node (lf 133602945179827) (lf 123709622509721) (lf 16846315707) (lf 133602945179827))) (node (node (lf 936828446616682632) (lf 1126003273486450858) (lf 123709823844560) (lf 3162439)) (node (lf 14698111123) (lf 119860459298954) (lf 68727060930667) (lf 3277173)) (node (lf 12550774955) (lf 14564368595) (lf 136905641320661) (lf 1523770)) (node (lf 16443154611) (lf 50033349713947) (lf 139104664395965) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 135801968320663) (lf 51133398229021) (lf 3187075)) (node (lf 99516339626131) (lf 1679561) (lf 135805190037671) (lf 3539291)) (node (lf 1261710) (lf 5436448785) (lf 1135039063399170220) (lf 3506559)) (node (lf 12684992653) (lf 135804116164807) (lf 16577781943) (lf 138552827412566))) (node (node (lf 11476770955) (lf 11511308765289616048152) (lf 139103322218701) (lf 3227941)) (node (lf 12282159251) (lf 1646665) (lf 132506789404873) (lf 3539303)) (node (lf 1324087979945549830) (lf 1008921229187940496) (lf 1990771) (lf 117657945423896)) (node (lf 11879686289) (lf 66526426882073) (lf 136904835801273) (lf 138553901154406))) (node (node (lf 9731956875) (lf 11584834534455804051498) (lf 70925010313297) (lf 3277113)) (node (lf 32437539397643) (lf 1663051) (lf 1630361895557480490) (lf 3441009)) (node (lf 15637749927) (lf 120410953375891) (lf 9224471048769685307570) (lf 136349911810076)) (node (lf 133602945163411) (lf 123709622493337) (lf 9298289549712696230074) (lf 133602945163411))) (node (node (lf 1204243) (lf 1548349) (lf 194621209395299) (lf 3440975)) (node (lf 120409073868939) (lf 6241755211) (lf 68727060930637) (lf 3375481)) (node (lf 15772115115) (lf 16443449557) (lf 139104933028053) (lf 126456320278586)) (node (lf 16443220149) (lf 12765570287405265141786) (lf 1139548161054572732) (lf 16443220149))))) (node (node (node (node (lf 1204363) (lf 11437260579666835947542) (lf 120410684874907) (lf 778303)) (node (lf 10403094675) (lf 103916399599773) (lf 1892455) (lf 3359063)) (node (lf 51131384569869) (lf 14832738507) (lf 139104396091627) (lf 3539321)) (node (lf 7315234859) (lf 1761367) (lf 1117027414004367540) (lf 1753174))) (node (node (lf 13356032135) (lf 1107986675685179542) (lf 68725718491165) (lf 3482023)) (node (lf 47830433718291) (lf 5839069255) (lf 1044962122311188646) (lf 3440993)) (node (lf 53328528777233) (lf 7583965201) (lf 13577380161131920359472) (lf 102264245534736)) (node (lf 11879637135) (lf 9076770979996205891734) (lf 66528305946681) (lf 136354072559706))) (node (node (lf 13624369291) (lf 136901614297241) (lf 8265136760400524181660) (lf 3326247)) (node (lf 14429905047) (lf 14027399367) (lf 136905372803241) (lf 3441003)) (node (lf 12282290311) (lf 63228026200147) (lf 1666395641519685682) (lf 133051108442136)) (node (lf 132503030833297) (lf 53332287234073) (lf 1121530463204868280) (lf 132503030833297))) (node (node (lf 1171591) (lf 138001394393267) (lf 106390194929471084095471648) (lf 3350935)) (node (lf 10537361555) (lf 6107521035) (lf 129207851638955) (lf 3391859)) (node (lf 15637749897) (lf 1089990970819895442) (lf 68727329415253) (lf 123157516910646)) (node (lf 1089973376486105234) (lf 136903761928345) (lf 14020102025498824900668) (lf 1089973376486105234)))) (node (node (node (lf 2617368583) (lf 101717107957911) (lf 1126020867820241050) (lf 8658067577)) (node (lf 12013723795) (lf 139100905906333) (lf 1612345848116297766) (lf 3490135)) (node (lf 990895282651873420) (lf 14027432077) (lf 139104127639725) (lf 3391869)) (node (lf 11879686315) (lf 12617996333166656897046) (lf 16712130791) (lf 1917034))) (node (node (lf 900812294652502150) (lf 66524279136309) (lf 139103322218715) (lf 3522823)) (node (lf 47832446984199) (lf 6912794631) (lf 66528037642343) (lf 3309923)) (node (lf 1417385) (lf 132506252353741) (lf 132506789224625) (lf 131951059927056)) (node (lf 11812552846) (lf 53332287348821) (lf 13872528070709319761976) (lf 131956428636256))) (node (node (lf 112711552966797) (lf 1116994424628740264) (lf 6510338139) (lf 3359031)) (node (lf 48929945346069) (lf 14564335817) (lf 1117024664621220008) (lf 3178861)) (node (lf 1035927981128999046) (lf 63228026183699) (lf 134706483585203) (lf 1277980)) (node (lf 63225878437907) (lf 136903762043093) (lf 16980598971) (lf 63225878437907))) (node (node (lf 82208726765350394861289480) (lf 138001260109995) (lf 15101296856) (lf 3260741)) (node (lf 102814874558603) (lf 120410282221707) (lf 1126029664986939562) (lf 3178869)) (node (lf 58827831861259) (lf 7852433491) (lf 13724936101522781667380) (lf 133053121708086)) (node (lf 7852236853) (lf 1794139) (lf 139105067245789) (lf 7852236853)))) (node (node (node (lf 79187223900077411688054791) (lf 100617327796375) (lf 1810525) (lf 8658034785)) (node (lf 14161436819) (lf 1135011022027194524) (lf 128108608643271) (lf 3440987)) (node (lf 10335993998) (lf 1504253957957533710) (lf 1135039063399415980) (lf 3408255)) (node (lf 12685025453) (lf 119311441748119) (lf 16577880279) (lf 2064508))) (node (node (lf 5033385995) (lf 66524279119897) (lf 139103053766813) (lf 3244321)) (node (lf 12282175639) (lf 127008023044231) (lf 66527500754985) (lf 3424615)) (node (lf 1368103) (lf 123709085524113) (lf 132506990543024) (lf 100065759117336)) (node (lf 62125695672337) (lf 66526963769431) (lf 136905641238745) (lf 131956831289446))) (node (node (lf 1171471) (lf 1531963) (lf 778331) (lf 3506487)) (node (lf 972878684850667668) (lf 14564270217) (lf 1630362445917470794) (lf 3285391)) (node (lf 7046897705) (lf 118211795902611) (lf 9224480056519836844210) (lf 126454307012636)) (node (lf 102816485367955) (lf 136903762043081) (lf 16846250203) (lf 102816485367955))) (node (node (lf 936845489248256140) (lf 1126003273486450842) (lf 1859683) (lf 3162443)) (node (lf 12550627467) (lf 128656552321162) (lf 62129722712141) (lf 3309941)) (node (lf 11611234443) (lf 14832804051) (lf 136905641320629) (lf 117660227125306)) (node (lf 12685090997) (lf 12765570287955625001034) (lf 139104127525053) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 828762948696850582) (lf 68725718605853) (lf 3293443)) (node (lf 954862087250813074) (lf 1745097) (lf 127008828350631) (lf 3244381)) (node (lf 1228942) (lf 6510223433) (lf 1974385) (lf 3539327)) (node (lf 15906349229) (lf 135804116164759) (lf 16577650871) (lf 123159932829786))) (node (node (lf 10403045515) (lf 101717107974297) (lf 123709890863261) (lf 3260709)) (node (lf 14429642899) (lf 5973286983) (lf 132506789404841) (lf 3211625)) (node (lf 1324114368224616454) (lf 1080978823225868432) (lf 64329148555347) (lf 119856968712216)) (node (lf 16174686381) (lf 66526963769429) (lf 1121531563521933528) (lf 138554169589866))) (node (node (lf 9731956871) (lf 11584834534455804051482) (lf 53332555735073) (lf 3359035)) (node (lf 50031738724379) (lf 6107537483) (lf 130307900334251) (lf 3457393)) (node (lf 12416589993) (lf 133605092909203) (lf 9224480055968940048562) (lf 138548935098396)) (node (lf 133603213598867) (lf 136903762026649) (lf 2072701) (lf 133603213598867))) (node (node (lf 5570224147) (lf 33539064438813) (lf 133606435250403) (lf 3457359)) (node (lf 8043618171440365453450) (lf 6241787981) (lf 68727060930605) (lf 3408249)) (node (lf 15771984011) (lf 14564368533) (lf 139104933028021) (lf 128655343566906)) (node (lf 9002857885867424759956) (lf 121510733439179) (lf 1139548160517701820) (lf 9002857885867424759956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1e19184530625 0x1aca3e4c2cf0545 0x1c0c38046b38e2a 0x1c0438186dc8f97) (w 0x128a3e6c5270dbb 0x1c0c35347cf88fe 0x1f4623487018e02 0x12bc2d447d38b5a)) (q (w 0x18b438986088fab 0x1f6638a86fc8faf 0x1c4a3edc7150d45 0x182435187dd8e2a) (w 0x197a3f0c4690fbf 0x1a8432047e38e2a 0x1f9614d812d0ce2 0x124c35cc6270d71))) (q (q (w 0x1f763ee86fc8fcf 0x1fae3ea87e98c12 0x133a3ecc7d90c9d 0xc143e447ed82ba) (w 0x1fc638a86d88fdf 0x18a438247f38e26 0x19b437d86d08e0b 0x6ca3fac29b0a06)) (q (w 0x1f343ea47f782fa 0x1c7638e86088f9b 0x1fe6304862b0e3d 0x11a23fdc0b5023d) (w 0x4823fec32d0252 0x7e42c547ff818e 0x14e418685329003 0xb1c16783a89007)))) (q (q (q (w 0x201e16382ba900b 0x1e5a404c1f103c1 0x202e3c4878b085e 0x14ca406c5070a61) (w 0xdd43f7480f8976 0x1044207846f08e2 0x1a7c37d866c9023 0x1292214c4290536)) (q (w 0x167c306469f8292 0x205628384e89027 0x1a9240bc3e308e5 0x9da352c70f0e22) (w 0x183240cc28b0b9e 0x2e408f481b8b36 0x207e05c811a903b 0x20861ea80b901a9))) (q (q (w 0x1c32411c0650011 0x1aac35448258c5a 0x19fe370867e8d53 0x1a02413c33508e5) (w 0x189432946818d56 0x194e38a86928c4b 0x18a433146938d46 0x198638886609053)) (q (w 0x1c32414c8290d35 0x3a4004482b8ca6 0x1822417c0e7105b 0x1fe432c47198e32) (w 0x10f421c82a28ff3 0xd6c2cb83a09063 0x20d607c80089067 0x1c54327483781ea))))) (q (q (q (q (w 0x1c1638285ac8c9f 0x97a41cc59f0445 0x18a432b483b8396 0x1a2e381868a8c53) (w 0x1bf441ec7150d0d 0x1c16382868e907f 0x8a2420c68b0cf9 0x10d415148438292)) (q (w 0x211e41e86a2908b 0x170a424c7110e1d 0x3e43c4484b87b2 0xd0404a83f90012) (w 0x196c385863a909b 0x10ac151465b825a 0x2146335829a909f 0x188e09686230c85))) (q (q (w 0xe42321c03f0365 0x19408e46878d0e 0x215600480f710a7 0x2c408d48578eea) (w 0x215c42dc0f310b3 0x15cc2e148578eea 0x1dd442d800890bb 0x21862e7860c90bf)) (q (w 0x218e08e804104f5 0xe92432c0fb0241 0x3cc004486786ba 0x482435c0f710d3) (w 0x1734306486d80ca 0x21c6330865090df 0x155a439c20b04be 0x2fc41148758ae6)))) (q (q (q (w 0x13aa43bc11b023a 0x3d408d487988fe 0x21f607a800890f7 0x1a8c43fc7150cf1) (w 0x1a5638886949103 0x22161fc88838d12 0x16fa443c60f0f29 0x1e52444c58d0ae6)) (q (w 0x185c3ca488b8c2a 0x1ae4346488d8f16 0x22461c8888f8922 0x19f2449c30708e1) (w 0x52425448958e06 0x22660a481b2912f 0x1ee63dc83490f41 0x226e3c483490f25))) (q (q (w 0x226a44ec5db0baa 0x124244fc5d70ba2 0x201c29c48a1895e 0x11141478110900f) (w 0x228e1ab83a48223 0x14dc29982d10999 0xb3c16a8538914b 0x189e31386de914f)) (q (w 0x1d543da841f0f3d 0x6440cf84ee8dbf 0x1ed6186851c8eab 0x94236ec6dd0b5d) (w 0x1ba2128c2530262 0x1c5437242538e06 0x22ae186851a9153 0xbda456c5390a66)))))) (q (q (q (q (q (w 0x22be2078415060e 0x46a458c0410239 0x1c4432848b3817e 0x209437246518dce) (w 0x73414085450bd2 0x39c08d46e58c06 0x31405f8008904b 0x2340628834916b)) (q (w 0x9da45bc11f023a 0x21ea45cc1f103ee 0x28c08f487b817e 0x22f6384861a9177) (w 0x22fe09680010c72 0x81a460c7110dcd 0x194630385450ca2 0x1b9e37387110d69))) (q (q (w 0x2461c2d70059 0x47230dc61d0c36 0x212436d461d81da 0x231e2b18546918b) (w 0x232610487d90b5d 0x47a465c18f0305 0x232c0d848cd8046 0x3ec20748cb8366)) (q (w 0x18ae3158664919f 0x47a332c5630bd1 0x28c08d48d1818a 0x2356048811a91a7) (w 0x1c3246bc0a30241 0x11c27847e38fc6 0x236e30588d9808a 0xcf246ec0670011)))) (q (q (q (w 0x237e299853705a2 0x13aa470c8b50235 0x1fc433c48e38a0e 0x158413e85fc8cf3) (w 0x1b7636e85268fe3 0x17e2438c8710409 0x164c3d948e58a0e 0x11445847678ece)) (q (w 0x163c2c684829163 0x16642ce848291cf 0x2116219884491d3 0xe7415a88370829) (w 0xe7c09048eb8c16 0xdf42c348ed8806 0x23c637086c891df 0x23ce2ff81fd0bf1))) (q (q (w 0x23d60c88197035d 0x53c47bc159035d 0x564011814e91f3 0x6ca47dc1af0366) (w 0x161a47ec8cb008a 0x23fe2ff85f903fa 0x1b12480c1cd04bd 0x14b428c46c58e22)) (q (w 0x1ba438186c69207 0x5a2374c54309ae 0xe042ff490585ae 0x19ac3848684920f) (w 0x2426256848c8d0b 0x1e9a33bc7090ced 0x13d42f5490b90fa 0x104404a8834921b))))) (q (q (q (q (w 0x8d43ca490f8816 0x244e22c87869223 0xe9448ac2c90575 0x20dc08d49178756) (w 0x115c3c480c71233 0x247602381209237 0x247e2e9835b0829 0x244a490c4f50a49)) (q (w 0x1ada48dc1471236 0xe5423647038e06 0x248e21682a2872b 0x11ba492c2810e9d) (w 0x11408e4927879a 0x8c01383aa9253 0x24b61bd82a29257 0x24be1858805074a))) (q (q (w 0x1f9a498c01f116d 0x1e3432a893388f2 0x28c15282b30416 0x181c1e883a50742) (w 0x246c3b08913026e 0x1e3c3ba81cd109e 0x182c2eb85db085a 0x247c20a840d0f26)) (q (w 0x1e2c3c48931106e 0x1d84489845308ae 0x7c41146559236 0x11bc48983970242) (w 0x1954200840906ba 0x115c3c4484f9226 0x1832427c84f126b 0x243c004806511da)))) (q (q (q (w 0x115c3c4835d109e 0x1e2449889130caa 0x1e2a32ac91308ae 0x195632a884f88a6) (w 0x9c476c8370241 0x158c2df87949263 0x10ac23749378ac2 0xbbc47c82b30546)) (q (w 0x24c445a839b0092 0x114c22b878b0f12 0x9c32a891b1226 0x10bc28e84ea9263) (w 0x165c20788070906 0x4bc17b83a50bae 0xb2416581a9034e 0xd7415d814f053a))) (q (q (w 0x201e01380430012 0xf343f788930545 0x201c2cd82b3074a 0x1e2445a80f506ba) (w 0x2422984570f16 0x244c01389310086 0x21da403c6551236 0x2422b878901ea)) (q (w 0x21de32a89130086 0x22d449a80f50241 0x224e00488771226 0x11b2498c59b11f1) (w 0xffc47c84a305a2 0x24c41d0835b090a 0x201c48d88770092 0x244c229878b07a2))))))) (q (q (q (q (q (q (w 0x195422b878905e2 0xf341d048f99126 0x24c417782a306a6 0x246c48984570f12) (w 0x23e40248877100e 0x195444984530f16 0x115c45b87888cab 0x19564898655003e)) (q (w 0x14c429b81630999 0xf341e882a2900f 0x224e0cb829090ef 0x8ac11a82270ec1) (w 0x23e6238878a916f 0xe8a48dc3e10545 0x4bc12a493190ee 0x24ee1ae88dc9273))) (q (q (w 0x72c0e682290ec1 0x24fe1828470927b 0x1e2408f80211231 0xffc498491988ae) (w 0x24fc4984941860e 0x1e1c48c893b1282 0x115c22c878b0f12 0x246608f804308a6)) (q (w 0x243e48c8067121d 0x47c48784090235 0xeac305840a921f 0x24d44898919121e) (w 0x24c4201811a921f 0x115c3c58789085a 0x243e489890f08a6 0x16fc2e281f90b11)))) (q (q (q (w 0x197c49e825e9263 0xa042d686fd0c5a 0x22dc3c987970ac6 0x174c2e6873b0f2a) (w 0x102c1d683d507a6 0x19543038603074a 0x3641ca86039232 0x3b43a780fb0eea)) (q (w 0x11643c3890f0f12 0x18b62158922872b 0x1e1c41b82b5072a 0xad63c4890f08b2) (w 0x18321cac4010c19 0xad408d44018bb6 0x23ac31642b588ae 0x115c22c87890f0e))) (q (q (w 0x1dd232fc90f1232 0xef42d648b784ee 0x197e32f82b491d7 0x197c23683991225) (w 0x244a15ac90f056a 0x243c48c840b073a 0x18321ccc9350c16 0x1dd43a786030812)) (q (w 0xe6406c80fb01da 0x11643c384570f12 0xd7401088228733 0x1e1c1cc840d0242) (w 0x246422b84590f12 0x10ac49a4399921e 0xb1c1cc830b0546 0xad6427890f056a))))) (q (q (q (q (w 0x9ea1ccc0f90239 0x1b9432887750396 0x1e3a1cec2b50146 0x180e3c6840988f2) (w 0x12417884090739 0x11e4372439d882a 0x175c2ed878f0eea 0x1e5411a839c8813)) (q (w 0x1e4c49b84091262 0x116c1f7880b082e 0x10c43a7842f0856 0x4bc126439d81f2) (w 0x162c13c85c5052e 0x157c2aa81f503c2 0x247c02482f10902 0xacc3c6839d0ba6))) (q (q (w 0x1cec1ca83a10596 0x2fc05c876101f2 0xa8c43b80c7116a 0x10c4215842f085a) (w 0xad21cac84f056a 0x10c0d9439d916a 0xe5432a840d0092 0x1143214409873a)) (q (w 0xe7632a839d0812 0xe5c1ca846f109d 0x16fa1cac39d056a 0x132a1cec4ad0ac2) (w 0x10262df85c302ca 0x24d22c5c17f0365 0x105449a4395872a 0x19447d8049008a)))) (q (q (q (w 0xad41cf860b116a 0xad61ca859b0b3e 0x244a1cac8f109b5 0x176427442b5856a) (w 0x445e866a873f 0xcd415146438536 0x195602d811c8ca3 0x197e239830b08dd)) (q (w 0x11ba335c1db04f5 0x17e2372c471059e 0x7f414b484f86fa 0x184c3cb48bd8bea) (w 0x244e16482b8921f 0x112622482a10895 0x112e0ed85990451 0x24661ad85970749))) (q (q (w 0x1552491c5970c19 0x163442e49358702 0x16fc0b285c290bb 0x1054183840e9277) (w 0x17540ed855e927b 0x25060e98222927f 0x16b24a1c33108e1 0x158c3eec6090fba)) (q (w 0x251e3ef8464928b 0xfdc4a4c6950e2d 0x184c20c894b8c12 0xb9c321494d889e) (w 0xf4c1d2494f85be 0x102c02382f692a3 0xc4428d4953881e 0x255e07d827692ab)))))) (q (q (q (q (q (w 0x256626e825b0a91 0x14e24adc4f509ad 0x211c234495d8976 0xd0c32148478722) (w 0x163c2e043438696 0xf8c1ee82a28697 0x246e1ed891a92bf 0x2552328c32f0ca1)) (q (w 0x258629c85310336 0xfdc36486e10d31 0xa8a364c2e509ba 0x1b8645385330a2a) (w 0x12bc1e487d10b5d 0x258e2ea860c8fa3 0xba4b2c5c90bf1 0x6603d80770032))) (q (q (w 0x119203dc8f70365 0x1bb247bc3f90d26 0x259e34d85430d56 0x14824b4c1db0aad) (w 0x81a4b5c4b10656 0x16c08b47f98ff2 0x18a6314868e822f 0x1c6c304496d840e)) (q (w 0x25be19185208e37 0x251a4b8c7170c11 0x1c543434973884a 0x1c5620c89468d0f) (w 0x182438787110e2d 0x19ce339829a8e1f 0x165c388c5d10c19 0x25d62c687108e2f)))) (q (q (q (w 0x118a4bbc5290b7d 0x1a3a389c7130fb6 0x18ac38f468f8d56 0x25e630482630fb7) (w 0x46a4bdc29910ad 0x19a432c497d811e 0x2ac11a87f88cb3 0x2606418846e92ff)) (q (w 0x260e1d080250749 0x97a4c2c2470b85 0x2d408d49878502 0x262e2ca860c9313) (w 0x26364c182bb0741 0x11b24c7c3d30811 0x1a4c233499187a6 0xc44186846c8d27))) (q (q (w 0x1fce3f986089327 0x89a4cac4af0919 0x244111499782be 0x266e0a284a49333) (w 0xae2336c66d0535 0x128c4cec4a5004e 0x128c3f684aa933f 0x268625d85be8fdb)) (q (w 0x102a4d1c57312c9 0x132a4d2c2ed085a 0x19c414d49a782ba 0x1fd60c587f48ce3) (w 0x123424981530971 0x26ae1e9898c9353 0x119a389c7130c11 0xa6a440c3151102))))) (q (q (q (q (w 0x1aac34d46858d0a 0x1aae07e84148d37 0xbd23edc7db0c11 0x26b627584e90092) (w 0x1ada3edc7db04bd 0x10e44b246b7912a 0x119a4b2c579112b 0x25241fc49af8fbe)) (q (w 0xdec23949498c12 0xaac18949b188e2 0x26d615587c69367 0x47a4dbc4bb0a61) (w 0x26ee08d89b9807e 0xc5a4dec69507ed 0x167444b49bf854a 0x24fe2cc893e912f))) (q (q (w 0x268243cc5d110f1 0x18543ea49a18b1e 0x13e02781108fab 0x258a088c0650b15) (w 0x18643fe458b8b32 0x21ce14c88728ffb 0x1c52423c451108d 0x113c47b4715889e)) (q (w 0x213615a884c91ef 0x23e8c6170fa1 0x1884000461f8c3e 0x5e31780168003) (w 0x4b2310c6390259 0x18f4096462f8c76 0x18ee31f812c8c73 0xa6a096c6410259)))) (q (q (q (w 0x1c7c304429b8cde 0x18d633486348c13 0x19d200bc669002d 0x1c24319463d8e12) (w 0x18fe38586f08c67 0x1bca317c70b0c5d 0x1bec31c46418df6 0x19a637d866c8c73)) (q (w 0x18ea336c6d70d81 0x1b5c14d463b8dae 0x187e350861e8537 0x191a337c6a10ce1) (w 0x199c00046478cce 0x199e18689028003 0x2132338c6130e29 0x17444c5467581b2))) (q (q (w 0x1b0617289b28d43 0x14e236bc6950cf5 0x146c0cd812f099a 0x37c4c346f1900e) (w 0x1bee10788088de7 0x1832384c5c90c19 0x25408d470b8ba6 0x1c7e20b84708e2b)) (q (w 0x252a426c69512e1 0x1444403490385ca 0x12d425b87e49297 0x261e3f9852492c7) (w 0x26ce2d6883f071d 0x24d24e0c8410631 0xde42af493586ee 0x220c1fe49c38aae)))))))) (q (q (q (q (q (q (q (w 0x14e40cd851a938b 0x67c28c49c78a62 0x22544e5c5fd1393 0x273641583fa912b) (w 0xa0420f80df0bd6 0x27462ba89a0939f 0x30c4e9c0bd0011 0x1fce3f9852093ab)) (q (w 0xd8a4ebc09106c5 0x7ec04f49d9812e 0x46c085810f010a 0x1ac600086b0813f) (w 0xff24edc43f1285 0x4dc25449dd8dae 0x235e06c88d693bf 0x47a4f0c00501fd))) (q (q (w 0x2f411149e380ae 0x12ec4b049e583ba 0x27a636284d693cf 0x262a4c3c4f5130d) (w 0xf6c4e849eb8ba6 0x150c129867c93db 0x164157831693df 0x27c636b83f680b3)) (q (w 0xfe24f9c8490d69 0x220c1c7482b9056 0x2ac4d949f587f2 0x9d407981e49367) (w 0x163c30649f784f2 0x263e2c8898e93f3 0x12341fb869b0d75 0x18324fdc2e50556)))) (q (q (q (w 0x20ac2f449fd8b22 0xfe2415c28101be 0x27fe2f486f30a82 0x17f2500c50b0a6d) (w 0x2ac1c74a0386f2 0x281e00f8008940b 0x253a4d9c2351365 0xe32156c2ad054e)) (q (w 0x141c4d64a099082 0x28362ce860c9417 0x634280866f0da5 0x1ac6358847a8a03) (w 0xe3426b88f10d19 0xd2417282ab08f2 0x283e02f811e8da7 0x20aa508c0c3023d))) (q (q (w 0x13f43f2482b883e 0x3644694a1389fe 0x28562c9860c91a7 0x17e24e5c9cb0bf1) (w 0x12ec4cf4a178afa 0x286e1a083a49433 0x27fa50ec50b0a65 0x17fa4ffc41f01be)) (q (w 0x94c34b4a1f83fa 0x259e4b383f69443 0x14c2511c0210755 0xc1c2744a25895a) (w 0x28a618d8530944f 0x1c4a158c0110561 0x2e41d24a2b8646 0x110c22282a2945b))))) (q (q (q (q (w 0x36402b8118945f 0x213e1bd884e9463 0x2441b34a3391fe 0x128a51ac3a90742) (w 0xacc2cd8a37897a 0x28ee2ec860c9473 0x14c251ec2b30945 0x14ca51fc2cb058e)) (q (w 0xc4a520c53705a2 0x15ba158c3150562 0x15be2d485af03da 0x254a2bdc57b0aad) (w 0x290e2e685070a22 0x291617f82fd0625 0xc4c019800d0001 0x1fc1a8400d862e))) (q (q (w 0xbda1a8c38d0722 0x65c2994a478612 0x11ee357847a9493 0x292e28482ed09d1) (w 0xbaa526c5d70c19 0xbae18b83130066 0x148429383030fe9 0xa941d447f5895e)) (q (w 0xc0c17e84d6949f 0x294e2cb870a94a3 0x129252ac5f30a61 0x123252bc4ab0596) (w 0xadc1d44a25944a 0x7cc0f24a598b36 0x203252dc27b04f2 0x81a52ec2cf05aa)))) (q (q (q (w 0xd9252fc6590396 0x2694530c411012a 0xbb6150842d05da 0x11c24d2c0930445) (w 0x36441d4a638ca2 0x20ee2e9840f0ab2 0xe32532c2d508e5 0x16543e74a678556)) (q (w 0x13f627e85208f9f 0x28d2493c92714c5 0x271a534c29f058e 0x151a535c29d097a) (w 0xbdc2084a6d8682 0xd94003809514df 0x76c1104a7192a6 0x165c3844a738b32))) (q (q (w 0x18e4324817294eb 0x19262c88a4c82e7 0x214252cc0c514b1 0x472175c2eb0cee) (w 0x14442fc467780ae 0x89c0f881e694ef 0x30c0a68a798452 0x29f61d685c294f7)) (q (w 0x15c4df4a7f8456 0x292a4dfc1210752 0x13141514a4b8bae 0xf5c1e782a29503) (w 0x163c2608a3c9507 0x128c164899e947b 0xf9c1ef82a2950b 0x2a1e1c0893087cf)))))) (q (q (q (q (q (w 0x2a2625d858f1342 0x1f261bd830b0f91 0x2a2e14f84c51261 0x102a546c5090a61) (w 0x72c1124a6194c2 0xa142fe42258456 0xb444984a8f8afe 0x10bc2374a91853e)) (q (w 0xbb62eb82ec9527 0x1fbe53087ef08e1 0x8a254ac4ad0945 0x162254bc0c103b2) (w 0xa3c2ff4a9983fa 0x2a762e5850f1537 0x11ca54fc5cb13f1 0x164451a4aa194d2))) (q (q (w 0x2a962e5860c9547 0x235a553c31b0a71 0x2b44a748d780ae 0x299e1a48a669553) (w 0x46a546c6511519 0xc6c29b4aab81b2 0x2abe2c6860c955b 0x29aa558c1c70a75)) (q (w 0x67c2fe4ab3859e 0x2ade4c58480956b 0x2ae618883090815 0x2aba55dc1db04ed) (w 0x144c2fd4abd8ba6 0xa8c28889a2957f 0x2b0e1ac88451583 0x27662aa89d90aad)))) (q (q (q (w 0x11ca562c47f1479 0x105c2374ac7858e 0x2b2e2c687089593 0xa8a4ffc28113fd) (w 0x2fc4124acd8a12 0x2b461bc82a2959f 0x150c2a481eb0ae1 0x2b4e0e3853683d7)) (q (w 0xa8a502c3b91409 0x285e2e68845142e 0x239256ac08f04ed 0x1c042324ad78b96) (w 0x12dc09c848e8e03 0x2b662a08206896f 0xe9256dc4ad0951 0xe9256ec35f0182))) (q (q (w 0x213c1514adf86be 0xfa2570c50714ba 0x4721f4c29d0542 0x77c13d4ae3808e) (w 0x1fa63f485ae95cb 0x11a2573c66f0ded 0x2f408d4ae9876e 0x2bb60b784dc95d7)) (q (w 0x1fb2577c0e70131 0x23fa3f6c4a305aa 0x272247fc2a10a22 0x27262fe85f9061a) (w 0x1462578c4b30279 0x16543844af38542 0x2bde1a4838e95eb 0x26ca57cc3490719))))) (q (q (q (q (w 0xe4a4d9c5630692 0x98257dc3f71106 0x20c423848299052 0x10bc2384afd87c2) (w 0x2c062bf85c295ff 0x16fa581c3810545 0x11ca582c5f90f92 0x16cc3064afd95fa)) (q (w 0x27c43604b078bf2 0x18ac1304b0985ca 0xa8c18885309617 0xa8c1ba8952961b) (w 0x2c4625d84a2961f 0x17e4589c5b70a61 0x66c2fd4b158a22 0x2c661be8588962f))) (q (q (w 0x88411380bd03cd 0x2c7605b811e9637 0x284a3e6c4af0f99 0xfe2509c56d0ad6) (w 0x16643884b1f81be 0x2c862c985c48e23 0x472591c17b04f1 0x39c0044b2580c6)) (q (w 0x2ca60be827a964f 0x22595c87f062d 0xa042f54b2d808a 0x2cc60c0827a965f) (w 0x2cce21f843b0545 0x17544c54b3588da 0x9e40f9827a966f 0x2cee21c85fe9673)))) (q (q (q (w 0x183247bc41b11ed 0x126c0d545b58b6a 0xdd42aa449b8c1a 0x1840d84b3d86fa) (w 0x2cfe03181b080c3 0x9e25a0c1c5035d 0x6ba5a1c5d902fa 0x2c40904b45837e)) (q (w 0x53c0d94b4781ea 0x2d2e0bf8b4980f6 0x118a5a6c1f30bf9 0xd244424b4f8832) (w 0x60c0d5488595f2 0xf6c546891a96a3 0x2d4e0a184a4951b 0x14dc5aac4e10c19))) (q (q (w 0x2d66075811c96af 0x299a4ebc37513ad 0x299a4e0c2ab1382 0xe324e2c349138a) (w 0xbd25adc3fd1106 0x2d7627884eb0612 0x2b9c2b74b5f8c16 0x1286250814e8adf)) (q (w 0x2b9e08780870225 0x182c0cb819b0bfd 0x2d8e0ae814e96c3 0x2d9608f80210751) (w 0x9d25b3c1430355 0x14da5b4c2790126 0x6740294b6b832e 0xfb2029c10b021a))))))) (q (q (q (q (q (q (w 0x6761bd8ab313ce 0x18c3b683270e49 0x1da42398471033a 0xc543b182ab0636) (w 0x115c05f80b10632 0x15c00e882305ca 0x4dc0d9419d8ed6 0x1da635c8a248e4b)) (q (w 0x103a3b5c4ad0a69 0x123a3b6c5cd108a 0x16fa512c6c70e06 0x1b9c2a14a87950e) (w 0x14925b7c49316db 0x74004452589e6 0x6fc4524b71811e 0x176c3554b73825e))) (q (q (w 0x289609b8a248d57 0x103a5bac3050679 0xa8c17b837b0bae 0x65c0f9829696ef) (w 0x2dee047800896f3 0x157c2aa81f503c1 0x2dfe1ae891696fb 0x157a5c0c35b0abd)) (q (w 0x2e0e1ad855503ea 0xd6c5c181e10abd 0x2e160bd8a5a9707 0x2dde20a893d16ed) (w 0x97a5c3c149044d 0x174c5c1487190e2 0x124c4f985e89707 0x157c2ac84770ac2)))) (q (q (q (w 0x7342a349f38ba2 0xb7427984ee9713 0x2e3646085469717 0xea25c7c1cd0409) (w 0x2a625c8c2d50596 0x8448a4b938bea 0x293a5cac3ab074a 0x842554a4f875a)) (q (w 0xacc5bb4b97803e 0xe925bbc3ab074a 0x10425ccc35706f6 0x10de2e680ed086e) (w 0x1aac1b283770821 0xc00380ca8d57 0x8840618b7a8197 0xddc1b24b9b844e))) (q (q (w 0x10cc501876c973b 0x12ec2524433853e 0x2b364538acc9407 0x15125cfc1a10269) (w 0x15cc4b44ba188f2 0x131429849698b9e 0x13ac18484f09747 0x2e9e1558316974b)) (q (w 0x1e225d4c3270a4d 0x142c2754bab8ce2 0x25be30c896e975b 0x181420d869307f5) (w 0x187c32546938c0e 0x176c13d417182e2 0x19c08f464b81f6 0x21625d8c0b5175f))))) (q (q (q (q (w 0x1b5c18a4bb381ea 0x281a5dac60707f6 0x281e0d781ab007e 0x7925dbc06511b9) (w 0x2ee613c82730baa 0x9e25ddc17b0011 0x2da45034bbd81ee 0x2f060ba8bbf84f2)) (q (w 0x100e201837706cd 0x181417289cd1219 0x5d409a49cd8c0e 0x2f160df8a069787) (w 0x2f1e05880f30241 0x1a4a5e4c2e50f11 0x22349c2e5064a 0x1dd40d9817b0ff6))) (q (q (w 0x216c5db87610532 0x2f2e3b082990eea 0x46a5e6c1951149 0x2f465e58bcf816e) (w 0x1e4c1a485631055 0x167c2cc878717a7 0x1dd43a787890452 0x3cc07380f50126)) (q (w 0x2dc303860517a2 0x2f465e582470f2a 0x6ac0d8817711b9 0x63c0d84bd5837e) (w 0x4d45ebcbb70366 0x2f2c5e88243047e 0x47c04a8bb69797 0x8542ad8bd18236)))) (q (q (q (w 0x1e4c2b080b7041a 0x2f442ae4bd98ac6 0x2d40f887750baa 0x1d840a7824f0532) (w 0x15842b1879317b2 0x2f2c0ad84d10902 0x2ec40a74bd98b46 0x2f765e5815b17b7)) (q (w 0x2dbe155834916dd 0x23c4493895b0f21 0x105c20c86eb0f16 0x1bae30389670a86) (w 0x24ac48ac9151459 0x1e1c37583410756 0x4dc3c6847916de 0x24541d546eb85ca))) (q (q (w 0xdf401680d4922b 0x156c0438801053e 0x47c5e88bb700c6 0x1bac3c981470236) (w 0x85405b85a302b6 0x2f645e58bdd041a 0xb62ef84d10902 0x2206ac7010b59)) (q (w 0x48407c86eb828e 0x1e1a380c0b7168e 0x2ecc5db492b876e 0x2f7401687890e02) (w 0x91c5ed402d9796 0x2f2c0ad802d0f2a 0x7c40fb88b6805b 0x1c063b0824f0532)))))) (q (q (q (q (q (w 0x56c0f8820d049d 0x1d840a5897a916f 0xa64435877492f7 0x2dbe0a487610296) (w 0x22024bdc97b0059 0x181c302832505ca 0xb40a4897a9103 0x8a40ee848492f7)) (q (w 0x1d842ce8bb70956 0x16742554bcb8532 0x2f6e52b82b897b3 0x2baa42bc06710ad) (w 0x2edc5eec2290126 0x215c14c87610b3a 0x2eda016c02d12f6 0xb60168bdf8162))) (q (q (w 0x6cc14c817b0ee9 0x2d405887610012 0x25ec016811f016e 0x25ee5d98788805b) (w 0x2f863c682ab0f0d 0x2ee25f1c5950b2e 0x5e447a877516d2 0x92c3b081350532)) (q (w 0x12925f2c2470492 0x8fc3b04be788fe 0x2fa63ba81350532 0x6c40be817902be) (w 0x5e45f44beb8366 0x23a45af4be982fa 0x20ae1a4882a96bf 0x1e1c15589f317a5)))) (q (q (q (w 0x181c3028487172a 0x8a409b8281083e 0x1e324f9c2990ec2 0x2d7c11489f316de) (w 0x91c121879517d2 0x1d3c3c482990ec2 0x39c04a80f510be 0x19c0328bb70126)) (q (w 0xb43c7811b023e 0x2d7e5f2870093e7 0x1dd40ad85d910d6 0x1d845db829917d6) (w 0x27cc05b80b50162 0x2d7a016c02d0f1e 0x2dc05a814f16de 0x56c01687970b96))) (q (q (w 0x172c5af49f397d6 0x2fac0ad802d0f2e 0x17ec2b981e496bf 0x4d4144819b04ea) (w 0x7dc13a4bd38492 0x3cc5e988b7049e 0x1d8414c877516be 0x6bc01687970b96)) (q (w 0x22de5f5815b17d2 0x158400480950ab1 0x1bf409085ab008e 0x11dc241848f0d66) (w 0x1e4427584ef095e 0x1e543c681bf0336 0x83410a8149026a 0x22dc11f8247028e))))) (q (q (q (q (w 0x56c5f481af13e6 0x8ac3028beb026e 0x22de01687970b96 0x143c27588e90c19) (w 0x8fc121813517d2 0x27ce01687970b96 0x2d7e0af815b0355 0x2da40fb8289026a)) (q (w 0x1d8414c877502fa 0x172c45b8bb713e6 0x161a45bc02d0f2e 0x17fc2fd83810b16) (w 0xb43cb8289048e 0x27ce11f8243026a 0x9d4108c2110c19 0x1e5c14489f3032a))) (q (q (w 0x8fc1218135005a 0xc6406c89dc93e7 0x181c172834915d6 0x1e34155897b13bb) (w 0x16642ce87870f26 0x15c10882290b3e 0x1e3c5eb80071196 0x90c09a80b7116e)) (q (w 0x1832108c9f3047e 0x1a62108c211042a 0xaac4ee42158fce 0x2edc5e889150f0e) (w 0x51c3c6811f00ae 0x2dc45b878f0292 0x22dc5ee8bd6916f 0x17242e687930f12)))) (q (q (q (w 0x2dc09a82110c16 0xb43cb823f0486 0x6c40af8bc28423 0xa244fb48b78366) (w 0x56c09a8bc3122b 0x26f24bdc5cf116e 0x215a4dec67b0692 0x21aa42bc7610532)) (q (w 0x4c412487011762 0x1d8414c87750b9e 0x277601687970422 0x1e5c4ee885712f5) (w 0x1d8414c8775005a 0x2c5c0d7497b8422 0x93c5e182890ae6 0x173c45b815b026a))) (q (q (w 0x27761bb8362916f 0x92438087fb10d5 0x25ec42b88b70262 0x1d8414c87750b9e) (w 0xb601687970422 0x232a108c9070b0d 0xc5a380c1b302f2 0x144c5b947fb9412)) (q (w 0x5d447a827890af 0x241e2ed8410916f 0x1d7a108c2110b09 0x1de22c2c4190836) (w 0x1dfc393874d0d26 0x36407b80f90d27 0x3cc07a869292f7 0x1a4e4bd800901b2))))))))) (q (q (q (q (q (q (q (q (w 0x3fa4bdc0670361 0x31c08f49f386b6 0x28240a48b949413 0x2404980950452) (w 0x273a58bc59f018e 0x181447b49cf85ca 0x2f4e120813491ef 0x26e606389b9162d)) (q (w 0x46a58bc6510a71 0x8a24dcc0c71372 0xb412a814703e2 0x57c0ad897a97af) (w 0x167c4dc8bd712f7 0x1c0409a4be5818e 0x2f94120814700ce 0x25ee4dc800312f6))) (q (q (w 0x1dd44dcc2990ec1 0x1dec20d874c97cb 0x2fae283853297d3 0x6ac033815b029d) (w 0xb941894bed835e 0x2fc647e811c97df 0x2f925f9c35f122d 0x3cc459497b92f6)) (q (w 0x31403381209167 0x167c0a3822897eb 0x1e5c20c888097ef 0x3144354bf98f12) (w 0x22cc5db811f023a 0x2d762ec8b5c97f7 0x224bdcbfb12f5 0xc6202fc05b00be)))) (q (q (q (w 0x1ea24f8c60713e2 0x16162c28753084a 0x9ea3a9c0f71645 0x197c2264b2383ca) (w 0x18144d94bfd88de 0x27d24d9c3bd0c0e 0x2dc413b49f58c0e 0x15cc2fd4bff823a)) (q (w 0x9cc0478bb89803 0x1d4e3a98bfe9807 0xd0e17382df0685 0x2ffe30682710365) (w 0x1462602cbb10e75 0x3dc08e45198622 0x2eda603cbc70012 0x2202603cc0710b6))) (q (q (w 0x301c39d4881824e 0x3cc08e4c05980a 0x30265db811c980f 0x5f45ae4c0b81d6) (w 0xc6c360878c96bb 0x1e545ff84730b1e 0x301430383ad077a 0x1e4c5f1855e981b)) (q (w 0x27d41c88af70682 0x30343c549f58c0e 0x137423b89f50772 0x1a5c33f88f10d16) (w 0x301430383fb0d32 0x9b4138816b01b2 0x11c24fac2e50366 0x1e5c3c585ff0cce))))) (q (q (q (q (w 0x27d420b841f0836 0x6cc138817504d2 0x134408f80230362 0x3ec3c48c050156) (w 0x199e3b08bfb0f0e 0x199c3c788cd0fed 0x302c5db874f0012 0x13c2333cc0901ee)) (q (w 0x19c0d948cd82fa 0x165424284a693eb 0x303620c87889817 0x11c2603cc070ccd) (w 0x42c029878b061e 0x30360038417181a 0xb5416b825102d1 0x10fc151847307c2))) (q (q (w 0x303e06684710876 0x1e243c983491611 0x30463c686070f0e 0x5a4128858d0b1e) (w 0xa8c30682d305a2 0xc6c066843b087e 0x42c187805282d3 0x2fe20b4cc0f02d2)) (q (w 0x303e3c58bf98252 0x2144578c0d02d2 0x4d43c7811b0122 0xa0c0be81a50352) (w 0x301413b827b050e 0x199c45980f3000e 0x301c031872900ae 0x15c5fc41698bbe)))) (q (q (q (w 0xb944de819c97f3 0x6763b187650ede 0x130418d83ad1669 0x1a2c251831515ee) (w 0x1a6434b878d0cfe 0xfdc3ca82a50556 0x227417289b315f6 0x6743c387890f26)) (q (w 0x30143038bf90f16 0x18c39480571166 0x176c30585df180e 0x17642ea84850f1e) (w 0x199c079811b0146 0xc3c2388c0e8ecb 0x1d9420b810b00a6 0x176c08d878f010a))) (q (q (w 0x30142ef81690bb2 0x15c33380f3000e 0x5a660380630e52 0x3cc0b488190f2d) (w 0x16cc1f641698cce 0x13cc2d9c5f9109e 0xc5433d86c509b6 0x11bc372860d0636)) (q (w 0x106c172878b08e2 0x1d9620b874f0c0e 0x1dbe00388d5115d 0x16ce23786e50b65) (w 0xb1c16884a71821 0x16cc45e88310aba 0x136c26e84f308ee 0xc6c18a867b0d8a)))))) (q (q (q (q (q (w 0x18343c482e50c0e 0x20c416a89048b67 0x2bf4238847304a2 0x1e2c08d80910b66) (w 0x1dbc3c487651102 0x6940d481350f1e 0xa24142816b02fa 0x3342e7827704f6)) (q (w 0x199c45980f3180a 0x301c031872900ae 0x11322d9c1690e9e 0x1e4a226c29d053e) (w 0x11dc29f87658aba 0x21241fb84dd0bd2 0x181c30286950d8a 0x14dc4aa84709033))) (q (q (w 0xc5418d83270f22 0x22043c588190cf6 0x7f404882e5083e 0x1dbc14b811b0f12) (w 0x5f40ba81a50f1e 0x9dc13d827d02d6 0x15c33380f30c0e 0x1d3c60380630e52)) (q (w 0x20662d9879702d2 0x12ec45ec3270f21 0x1e3433f84a3062a 0x1e5415282ab0d32) (w 0x22744d98afb07ee 0x1e2c0ce87870f26 0x28c172841f1102 0x46c3c78789090a)))) (q (q (q (w 0x182c2ec85db0baa 0x1d3c2d987971032 0x3cc602860702d2 0x1ca402b86671166) (w 0x3cc4be8c0700c6 0x161436f41698cce 0x113622686e4833b 0x17ec28cc5190bf9)) (q (w 0x6ac0be88ac8b67 0x2e5c0a581b08ccf 0x175424284a48dbf 0xa8a40cc60b0bb2) (w 0x6c2440c331066e 0x2dec459c01d0046 0x20c44228446920b 0x111e1c08a2f0616))) (q (q (w 0x13bc27685d10905 0x26f60bc8bac9367 0x7740e981350906 0x170c16a89a6966b) (w 0xa8419e49a78b82 0x2fe61918466975b 0x2d7c0d880410305 0x30160af815b025e)) (q (w 0xc4a603c4af0a45 0x29aa606c38d1082 0x2392535c29f0ca2 0x17fa472c507143e) (w 0xc52223c5fb088e 0x115c172871d0d02 0x303e02b81ae943f 0x173c2bf82850bf5))))) (q (q (q (q (w 0x304e328846c9823 0x17ea590c2451641 0x7dc2e04c158a0e 0x15fc2fc86010c16) (w 0x306617283fa982f 0x2ff260dc3390545 0x123260ec46f0702 0x1415d4b6d96da)) (q (w 0x1fca60fc367146a 0x133a3f9c61109ea 0x16f40b28c2185aa 0x130e26184a49847) (w 0xa52612c4c10545 0x1e2a149c2930266 0xa3c3004295921e 0x172443a4c27945e))) (q (q (w 0x11e43f3871a90eb 0x30a601680d68fcf 0xaac18b86d707f1 0x105c3dd87c10692) (w 0x19418d80d91216 0x16742cc805700ce 0x47c239811b08de 0xee41de87b30ee2)) (q (w 0x1b5c58f47bb875a 0x1cfc39a83170692 0x39c155831b082e 0x24239846f01ea) (w 0x19c3a187470e82 0x16641db803f00ae 0x1d2408d811f0b3a 0xa641d687bb0e6e)))) (q (q (q (w 0x4440328bf08e87 0x1d842cf87868e8f 0x1dc41de87368f77 0x8743a380088e6f) (w 0x181c3a180bd0186 0xa6412b87bb0e6e 0x1d1e1a48b1e8e87 0xa643a185930ec1)) (q (w 0x1d0e16884ce8533 0x1dc61db83bd0e81 0x1dc43a483b90f65 0x1e641e4873c8e93) (w 0x132432f82a28e7b 0x1e2c2e18b210aea 0x1e1c1de83b90f2a 0x88405e80c703ce))) (q (q (w 0x132609883ad044e 0x9143c383bd0f29 0x13260a084c912f6 0x6ca3d9c0bd17b9) (w 0x47c061800902ee 0x5a3ddc7b3176e 0x253c34180a90052 0x1e241558bb5062e)) (q (w 0x36407a807d0e52 0x46c02b8bb700c6 0x524109878d023e 0xc6c20b87bb026e) (w 0x90409a847308de 0xee41dd87950f16 0x25ec3c383bd0766 0x2c0a00bc607075a))))))) (q (q (q (q (q (q (w 0x11cc32f846f05a2 0x31c5e883a48053 0x170c01485c48d07 0xee43ca878b0053) (w 0x5c3418787077a 0x95c1d6873b0992 0x79a00bc9b90532 0xa660fa854f012e)) (q (w 0x1522264c5ef0c19 0xcfa2a7c48d0dce 0x11b4341c29f0542 0x1b02373ca871262) (w 0x11e4303834913de 0x37c20f89cc8f77 0x174c2e887890f1e 0x18343c886e70502))) (q (q (w 0x15c59546e78f2e 0x179c0d782ab0e1a 0x14cc18d84f3032a 0xa0437381bf0a72) (w 0x1e1c30386050f2e 0x1eea373c5610f1a 0x11b43c787890636 0x17bc2e585cd0f26)) (q (w 0x15842dc86e70ae6 0x1eee306878d0f0e 0x1e6a3e0c5371179 0x1efa3cdc7490e7a) (w 0x7d411048bd85ca 0x10b4177840c9217 0xe84165898c85df 0x2c0e02081aa939b)))) (q (q (q (w 0x164c2cf892b0f29 0x46c0438bb69257 0x2f9405b811f1852 0x5e00b8257075a) (w 0x209a581cb030361 0x2b32590c29d12be 0x171445685c106fa 0x58c0ae81b0959b)) (q (w 0x2cae26388ac82bb 0x30025c0c5971701 0x3dc0904bb58b92 0x11e410a83fc97a3) (w 0x2dea10ac60705ca 0x2f7613b827902f6 0x11ca408c4311021 0x2d40044c0190ee))) (q (q (w 0x275a615c0b11853 0xe045c94397872e 0x100e04a840293af 0x1282547c5cf151d) (w 0x1dc439e4027804e 0x1cf62c688748943 0x2b723b8c5d31701 0x184449048758b3e)) (q (w 0x2b762ea8ae49243 0x19924b4c59912d1 0x184448646658c1e 0x2b9622a8af6921b) (w 0x2d1257bc0b5141d 0x172c4724b8182f2 0x2e4e0648bf691cb 0x29a2360c4570d81))))) (q (q (q (q (w 0x115c5334a69859e 0x2e0e2cb8b8294cf 0x26aa5fbc61917f1 0x172c57049ab8b22) (w 0x29ee0028a7a95c3 0x2caa3b7c0f50edd 0x18543f54b2b825e 0x251630789448fd7)) (q (w 0x28aa364c4570d91 0x115c4e24a2b8c32 0x2d6e22a8b5a938b 0x303257dc45515f5) (w 0x172444a4bf988b2 0x27ee22c89fa912b 0x25aa4f2c59913c9 0x1144502496b8c32))) (q (q (w 0x281622a8af888a3 0x29ea57cc45317ed 0x1c5c24a7b8b3a 0x10ce2e68432970b) (w 0x240a229c4531455 0x1154442490388ae 0x221622c89c088ab 0x1b4a4e0c4591611)) (q (w 0x18543fa46d388b2 0x288e00e8a228feb 0x1c12515c14714f1 0x23da382ca050ac6) (w 0x11fc4ce48f78692 0x123a3e7c7cf0b2a 0xc4f0499d88f2 0x1cca584c12113c3)))) (q (q (q (w 0xc943914bf7864a 0x30b60ca8182981b 0x30b2617c3410819 0x1332616c1ab1606) (w 0x2bf4618c473114e 0x30b40a081490a72 0x95c4dc831b0a6e 0x60c01e80769867)) (q (w 0x1ca403181af007b 0x144c619878b064a 0x30ce12b831b0a6e 0x18c0d781950079) (w 0x19449481ae807b 0x164c1208222986b 0x4d414e81d3099a 0x246c2394c378a36))) (q (q (w 0x26e40a08149099a 0x2f461b851514ca 0xc943c58c350012 0x5040a3803d0e52) (w 0x14e429b8c2d0292 0x30cc12b831b1372 0x29961928728807b 0x18c26682d900f1)) (q (w 0x5240a083250e52 0x18c53240798636 0x10a203cc0790362 0x179c2f283450502) (w 0x20f4424838d14ce 0xaac2d486fd0dfe 0x1e343c987870ac6 0x16642cf831d0642)))))) (q (q (q (q (q (w 0x13845ab8729141a 0x18140d881ab00c6 0x13cc4dc80170c0e 0xc6c29b85070f2e) (w 0xaac248431d807a 0x5240a08c308853 0x26e403c878b063a 0x1e63ca84ad0636)) (q (w 0x2218ec0bd1281 0x6c40d7814702fe 0x280409a44cd976e 0xc745cd81410dff) (w 0x142c5e94941800e 0x164c26385371282 0xf42668aa700f2 0x250201ec9b90636))) (q (q (w 0x14e42c984c717a6 0x1e3203cc5370a16 0x8a409b81490852 0x1e1c37e81d30d66) (w 0x25ec0b285af0dfe 0x5c30289410456 0x1e5429c84ad017a 0x6c237fc9b900f2)) (q (w 0x12444a0c057026e 0x1bf443f86b3062e 0x1e1c15585630b52 0x16642cf878d0f26) (w 0x1e43ca86ff0b3a 0x14dc25685070f2e 0x5c30386050a72 0x14ca03cc03d1372)))) (q (q (q (w 0x7c409a816516aa 0x6ac5cd822902f2 0x1bfe4dc80bd000e 0x124409a84ad1439) (w 0x1a343ca86b90482 0x181c302838d0e0a 0x1e340a08137002e 0x1e1c11589b90292)) (q (w 0x1e243c982ab12f6 0x1e5c2eb85d1113e 0x25ec3c38aa50c1a 0x28064dc81490f1a) (w 0x26cc50ec30505e9 0x2cd428581790bae 0x280418e8223026a 0x1c37f81490282))) (q (q (w 0x1e603c89b9017a 0x1e2204ec09d15dd 0x1d3c57580f51056 0x141c3cb8563013a) (w 0x50410c88a5026a 0x167405e86070c0a 0x1e4c30588e9137a 0x1e1c2c987950b32)) (q (w 0x2764dc80790b3e 0x1e2418ec0f515d5 0xc5c33e868b14ce 0x2740d880570556) (w 0x1e3401e80170c0e 0x1e1c2cc87930b3a 0x2764dc80790b3e 0x48402b82ab0ff5))))) (q (q (q (q (w 0x274285c341012a 0x16742cf878d0f0e 0xf400b860700f2 0x142a03cc9b9017a) (w 0x1e3405e80170c0e 0x26e42cf87870b3a 0x142e1728884813b 0x48402b88af0f12)) (q (w 0x15c28546ff8f1e 0x5045e681828a17 0x1e2428581b1035e 0x1e1c04e86ff01ea) (w 0x164c2cf878d0f26 0x5c305859d0b32 0x2f40038257007a 0x27603c878f1372))) (q (q (w 0x123c35d86810d81 0x1e243c6878f095a 0x4dc3c784790a66 0x482285c78d0362) (w 0x16e437fc55b012a 0x77401682550a66 0x142a3fdc0bd13ca 0x6543fd879311da)) (q (w 0x5040c184810266 0xf40d881af0292 0x2f4003800504ae 0x142e04e80791372) (w 0x4dc2568c2d0a65 0x1e3c23c8493091a 0xc5c33e870300f2 0x142c155803d00ae)))) (q (q (q (w 0x1e2a3fdc60704ae 0x15d42dc8b17169e 0x174c12a87970f12 0x30142af81f90b92) (w 0x27940ee855b005a 0xe341a087fb0f26 0x19f443f868b0d46 0x1e3424082ab062e)) (q (w 0x26e400b86070c0a 0x15c04e8079007a 0x295a3fdc2570a16 0x8a415c81dd090a) (w 0x142c3fd81491796 0x26e405e8005070e 0x245a03cc09d00f2 0x20e45cd80970292))) (q (q (w 0x27403c878712f6 0x26e40028007017a 0x12b443788ac80f3 0x1ae436084910f12) (w 0x28c1c8868d0cfe 0x5c30382ab0242 0x4dc266878f007a 0x1e1c0bb81490f1a)) (q (w 0x51c00480450ffe 0x2edc4dc81af0362 0x874090403d80f2 0x51c0048045007a) (w 0x1e45db81b1035e 0x84c08f403d9372 0x2404b891680f3 0x2764bd859f1072)))))))) (q (q (q (q (q (q (q (w 0x1c22285c341122d 0xaac3de47fb8b32 0x280615d83a89057 0x2a9e0a481411149) (w 0x269a577c0e715d5 0x4d24d3c5930292 0x269c004857702ee 0x6c40d78141028e)) (q (w 0x1e459ac9e5176e 0x1d3a03cc9b9007a 0x1ff43c586e7104a 0xc9c18b887f0d46) (w 0x18c5db87290556 0x84c3c6807900ae 0x164c00b86070292 0x1e1c016873b0f22))) (q (q (w 0x914120813512f6 0x2cd42dd85b90ae6 0x8a203cc9b9007a 0x16e65db80bd03ba) (w 0x11dc2ad46e78362 0x1c0c1c684930682 0xc9c18b867d0d16 0x15c03187290556)) (q (w 0x22412c0170c0e 0x5e40bb84810dfe 0x84c03c8825035e 0x9143c38135041a) (w 0x1e4459a897b0482 0x1e340a38137007a 0x26e42c986e70292 0x4d40bb800880f3)))) (q (q (q (w 0x2852373c1d503ba 0x124c23c878f113e 0x19f43458703071a 0x1e343c382ab062e) (w 0x88c09b814912f6 0x164c00b86070452 0x26e45db80bd00ae 0x1bfe0318729064e)) (q (w 0x1bfc0498aeb1371 0xf43c880790f26 0x24a400446ff976e 0x4d2412c9b9017a) (w 0x1e3c1208b3582f2 0x24c1a482150446 0x11441b80090f12 0x4dc2c9812101b2))) (q (q (w 0x1e3415581470282 0x1e3a5a7c9b90292 0xe44266868d1266 0xaac5a780a3017a) (w 0x1e43c980170c0e 0x5243c68137035e 0x1e64dc86ff0362 0x31c3ff80450139)) (q (w 0x5240d780790f0e 0x26e437f81b1028e 0x164c4d3822680f3 0x1bfe5968a06899b) (w 0x20e41138093028e 0x2cb2499c97b0b3e 0x2edc0d881af028e 0x1acc2144b4f8126))))) (q (q (q (q (w 0x1e3425785af0dfa 0x88c09b8b6f0456 0x1e5400b86050452 0x1e444998787169e) (w 0x10a64dc8079007a 0x1e24155888f14cd 0x5c09b8147106e 0x16643c989330f0e)) (q (w 0x10a42ce878d095e 0x1e5401e87911372 0x20fc533488f80f2 0x8ac07a85af0f12) (w 0x223c0d8821f176e 0x16643c68793095e 0x5c30284290b3a 0x24cc3c38b4f0f2a))) (q (q (w 0x26e403c803d0f22 0x223e092874e8853 0x1bfa499c045140d 0x26e421480c3017a) (w 0xaac30388908853 0x4dc0a4878d095e 0x2f43c38bb70362 0x26e400b80a3018e)) (q (w 0x1e401e87910f2a 0x121201ec4290236 0x295c267407989ca 0xa9444b4429894a) (w 0x269457544cf895a 0x3a408e46ff817a 0x224d2c0651123 0x18c08f4a57807e)))) (q (q (q (w 0x2f4003809c969f 0xb8e171850296ab 0x1941b388370ffd 0x245c1d4809d06ea) (w 0x5240a3859f018e 0xddc19f846c8a07 0x2e6a5e5c29f0542 0x84c0d946eb8dd6)) (q (w 0x26e40618bd6979b 0xbc16b847297a7 0xc9c39481c100ea 0x47408f803b016e) (w 0x1e2c03280030636 0x2f5e191803d1372 0x2d6a618c3270e59 0x28440044c338692))) (q (q (w 0xc9c3944a11976e 0x2f5c50880bd169e 0x16745c34bd79372 0x30d61408664970f) (w 0x30de2758ba50a39 0x2fc608f821d17e1 0x2261cc76f176d 0x2fc405e80c311b6)) (q (w 0x23a6474811f023a 0x1d1e20b87471015 0x2f45758093043d 0x95c4748bb7034e) (w 0x1f325f8c03d1372 0xf40da80170c0a 0x181436e47cd97ae 0x2f5c01e81b5002e)))))) (q (q (q (q (q (w 0x1e3411584af0dbb 0x1e544dc859d17e2 0x1c025f8c9b90b26 0x26e412b8009028e) (w 0x227c2774c3b976e 0x107c58f890d0f1e 0x11c3a787890502 0x1b6432980e901f2)) (q (w 0x482023c6db1092 0x1eea36dc9b9179a 0x1e4c3a386010b76 0x11c3a78797176a) (w 0x1ff43c586db01d2 0x1b6437186530d52 0x1cec5f880170c0e 0x1ca40cd8197005a))) (q (q (w 0x2edc44c8c3b037a 0x26e41208135031e 0x25ec3c3803d02be 0xd241558214808f) (w 0x3e42e587890f1e 0x30ec36d8a1501b2 0x25ec3c388990f1a 0x2edc0c781b3026e)) (q (w 0x66c0cb8bb50f26 0x57c4dc8241026a 0x24744d94215807a 0x8543cb89210f1e) (w 0x30ec0cd8bd7036a 0x4d40c78bb71132 0xf40af89b90482 0x63c5db8bcd008e)))) (q (q (q (w 0x57c4dc8241026a 0x2f6c2554047807a 0x11c5f887b2842b 0x69c08f46539372) (w 0x11c05e86530db7 0x11e01e89b90f2a 0x28c3cb85730999 0x1b643c983911242)) (q (w 0x19f443f83490d16 0x181c15586c117f2 0xf40da89b9002e 0x13361728bd70a3e) (w 0x51c48b8299134d 0x95c0638839044e 0x194e5f8851f1372 0x1b8e0d1817f1735))) (q (q (w 0x1a3427686270a49 0x120c5fc838d05ba 0x1b8c50a85d1113e 0x1e1c15584cd0f1e) (w 0x181c30284870ca6 0xf40da89b9002e 0x13363c48bf117ae 0x13b603289291131)) (q (w 0x13343c681491736 0x482266cbf11372 0x240d38837017a 0x1437545259736) (w 0x1941cc45258a4a 0x1e5426685250ca7 0x11c5f8803d1372 0x1e7c5728798808f))))) (q (q (q (q (w 0xb941fe44cd8f62 0x26e436d82268a4b 0x1e3236dcbf1007a 0x7c425782290292) (w 0xb40af82550dba 0xf44dc86db0456 0x1b6e02385a317e2 0x6cc0e480450ca9)) (q (w 0x57c12a82130266 0x11c2d1851f007a 0x30c0048bb7016e 0x1b764dc86db017a) (w 0x1b8e37384850851 0x12942a8c5510c19 0x1b8c098816303ce 0x88428f803d04ae))) (q (q (w 0x168c0d98bf10dba 0x240888bb7008e 0x26e436d80bd0186 0xaac34386d88dbb) (w 0x1b743c684af0a4e 0x6d400b86070c0a 0x11c0518bd7007a 0x26e436d80c70f0e)) (q (w 0x1b762ad87928d0f 0x123c1a0853f08ee 0x1b6441e86b3071e 0x1f3425785610a4e) (w 0x4dc0a482170f1a 0x181c30287870d0e 0x2f5c01e81b5002e 0x31c051804717e2)))) (q (q (q (w 0x274a023c9b90db6 0x7c4120822917a6 0x6fc09a89b91736 0xf402387910386) (w 0x6cc00188248a7f 0x16740a4853f00ca 0xb9426e46879372 0x75434382288d67)) (q (w 0x1143ff8215090a 0xc03281110366 0x6fc0e181350a7e 0x26e42ce81490f22) (w 0x15ea343c047007a 0xc6c378457b8b92 0x1b8e4bd88388db7 0x7e42e884810ab5))) (q (q (w 0x74c2cc89e50c1a 0x1e3c47287968de3 0x11541728417083e 0x6fc09a80171866) (w 0xf402387910386 0x1e4c04a86f08f33 0x1e243a782ab0f32 0x27407a80e70f0e)) (q (w 0x1a1c3c689b90012 0x1e440e181bf026a 0x47406c803d008e 0x156c1a08b5a813b) (w 0x17443c7848105ca 0x7e43c382ab0c1a 0x16640ea82230dc6 0x1a1c3c689b9002e))))))) (q (q (q (q (q (q (w 0x1e440e181bf026a 0xaea378c03d008e 0xda41b38503053e 0xaac3cc43699372) (w 0x1e1c2cf89168a07 0x1bc43c983690a06 0x3a40d987890e9e 0x274003804501f2)) (q (w 0x364343878d1372 0x15842ad409d823a 0xa0420f85e90cea 0x124c23b857b0f2e) (w 0x1e4c35c86951092 0x1a343448137042e 0x6cc3c4874f0f32 0x3a447482ab0722))) (q (q (w 0x27543c3804501f2 0x36404e80a3018e 0x95c3038605023a 0x1a1c3c689b9002e) (w 0x1e440e181bf026a 0x1d3a00bc03d008e 0x3d407387890a06 0x16643c98aeb01b2)) (q (w 0x74c5aa82290f0e 0x5c5db81a7017a 0x4d4343878d1372 0x11c3c881c3037e) (w 0x10643cb4017807a 0x51c474853e807b 0x95c00b800300ce 0x5f45df40179372)))) (q (q (q (w 0xde41d240478bb2 0x95e0bc81aa813b 0x1f9216cc2d9005d 0x2ec41c42398472) (w 0x140e28985fe86d3 0x14fe2898211157d 0x13aa303c43f10ed 0x4d233ac5d902fa)) (q (w 0xde42c4468783a2 0x1bc639b87628b13 0x248239bc4af0b55 0x1a1a3b1c90d118a) (w 0x1e6613d8279050e 0x1ec614181d104e5 0x76c53980230445 0x1f362e785fa8f77))) (q (q (w 0xb2449642118422 0x2b923fec3a50756 0x14643e64825877a 0x2bcc2c345198b9e) (w 0x21fe28c85cf0422 0x7600f801d044d 0x8423d8c0ef0f61 0x13aa43fc87f0336)) (q (w 0x20e244fcc370336 0x52411048398182 0x51410a48c58b3a 0x183c387866491d3) (w 0x119435286648e1f 0x247658c85c48d4b 0x8d41de80ab1191 0x24a63058b109193))))) (q (q (q (q (w 0x9da4d3c1cd040d 0x11ca4dcc5cf050a 0x17342fe4a7387a6 0x2bce0e98220957f) (w 0x1e82471c5cb11c5 0x185c4d747a188f2 0x49c09287209623 0x2d5630b87e09633)) (q (w 0x103a5adc017171d 0x1ff61ad893d0ffa 0x20ce16382cf1065 0x24f600b86110e35) (w 0x20023edc0170fb5 0x15fc4464b8f86fa 0xd245c44bbf852a 0xa61f280289713))) (q (q (w 0x158453e4bcd8c16 0x10401c8b9e94fb 0x11bc2f78c1c8073 0x2f4e0318b40973f) (w 0x261a49cc1331271 0xfea4c3c611064e 0x1d4c08d48299052 0x13f619484fc8ea7)) (q (w 0x108e21184210ce5 0x4fa5ebc53d1635 0x8bc311413f8026 0x2fc627f8bdb8466) (w 0x85242cc0e710b1 0x3a432a4c1d972e 0x30ee25d834a9867 0x22b2261c1430985)))) (q (q (q (w 0x182261ec80f032a 0x6fc09a4b0b9616 0xd8a620c1c3187f 0xfea4e1c55f1386) (w 0x1942621c5eb09aa 0x22042394c4593da 0x312625f8bea988f 0x144c2ff8a41145d)) (q (w 0x313600b87d69897 0x2112627c6510a6d 0x7c5b14c519482 0x314e186895e96c7) (w 0x15c262ac41b163d 0x15845364c5786de 0x31662628b1694db 0x316e53183db08dd))) (q (q (w 0x2202480c0171201 0x3176237847107ba 0x317e2e485730bf9 0x209a630c1cd0fb5) (w 0x1cda631c83107c2 0x106c4d747378c2a 0xeb44d04c65802e 0xb0425c4c678ac2)) (q (w 0xa8a160c48f0926 0x14dc45384b98622 0x21c600b887098d3 0x246a635c91b104d) (w 0x10fe2388473087e 0x315e2a28c570a91 0x14da636c09703c1 0xdec6344c6f8a0e)))))) (q (q (q (q (q (w 0x11bc6298a3298d3 0x314e2e6842f08e2 0x14dc29c85151501 0x2a061998c1a8a2b) (w 0x2c0c4824c1b8a2a 0x24160a48b870442 0x31c60fc81f70bf5 0x2d42639c4790a91)) (q (w 0x29042234b519606 0x9f43004c758a6e 0x164c5524c77882e 0x16740b2899a98f3) (w 0x16640ea857a9337 0x12f419c85388af7 0x7cc0fb822098f7 0x31fe2cc870a98fb))) (q (q (w 0x11ba640c1411635 0x11c41988c839236 0x321e19b8816990b 0x1e5a566cacd0a65) (w 0xd242a34bab9756 0x322e19284669913 0x9dc13d8191052d 0x32360da8940852f)) (q (w 0x203a29cc4c70a71 0x211a647c19f032e 0xa9e15383b5063e 0x322c23283b70e61) (w 0x1d746068ae89917 0xc94191872e95d3 0x32460de81ae8e5f 0x244439d4c9382ea)))) (q (q (q (w 0x32562b989d89223 0x2ba2281c2890a05 0x291a574cc8b0836 0x1caa271c04909c6) (w 0x1b3a523c7330832 0x29045ba46cf8c36 0x322e25d85c496eb 0x17942f483010a01)) (q (w 0x17962568a288a03 0x325e11f81d506d1 0x4d2085c7c90215 0x3a408b42838506) (w 0x7341a48548822f 0x155c04b88089933 0x38c30f4c9b8aaa 0x2a544b74c9d81c2))) (q (q (w 0x196c11e4a95854a 0x196e0e58870847b 0x190a209c3410825 0x106c3a74643868a) (w 0x32860c78134993f 0x9045804ca382c6 0x1cd409487229603 0xf243e247239632)) (q (w 0x10645fb4b198e96 0x1e72652c46908ca 0x1d2a653c74b0772 0x291c094873f0832) (w 0x116c3cd872f0e26 0x1d14092875a8e27 0x1d6e59e89d88e8b 0x28ea2b7c3730add))))) (q (q (q (q (w 0xc8c3f04ca98b3a 0x32b625787e89957 0x161a5f4cbe90ef1 0x15ba04ec8ef013a) (w 0x1fac37e83290656 0x12bc3eb8b55128e 0x941cd89128653 0xda42a983a48737)) (q (w 0x13fc4b545538176 0x8ec32e863b0536 0x1f543f4856b0ada 0x1b6425784fd0dfa) (w 0x58c252423b8fae 0x5162ce814509ff 0x15b65fb84251819 0x1f822b7c9470fc2))) (q (q (w 0x1d4232ec72f0e26 0xe62389c7350772 0x5345cd475180b6 0x16c571414d8012) (w 0x244e0618a0e8fab 0x28224b5c5630fd5 0x114c3a2405f80be 0xb4c0174453928e)) (q (w 0xb62039c07300ee 0x31c371416782ce 0x97e00b825e85a7 0x98a130c01704c1) (w 0x5c12e4263802e 0xb6600b86f284bb 0x2fba22cc459174d 0x113c62a46e388ae)))) (q (q (q (w 0x1bce2cb87fc889f 0x301a27ec61109f9 0x10e444a47458c2a 0x14fe099853e8ffb) (w 0x84244ac3751795 0x5c41442118b9e 0x23a62ce88e89053 0x25e2507c29f18b1)) (q (w 0x166c5bb4979802e 0x1f4e30b87d295c7 0x27fa585c0171615 0x5c34949ff802e) (w 0x1d1e15a87468d27 0x20ea43fc5cf10fd 0x16643dd483b802e 0x1a7e2ce869e8f77))) (q (q (w 0x1bca4d3c017134d 0x167448246f38ba6 0x115e22b8c18920b 0x2a422bcc5790ff9) (w 0x183c38247fd859e 0x2a460e38c1a8e0b 0x1aaa5bbc28f1895 0xa7c5d64ba78086)) (q (w 0xddc1508a6e975b 0x4d2537c8af06ca 0x16745524bcb832a 0x2fde289853697df) (w 0x2c265ca8b09122d 0x167c37f801d0011 0x31c08d811f007e 0x2e9e0038ba6803b)))))))))) (q (q (q (q (w 0x1d12603cc330011 0xf7453147458c4e 0x116260cc46f07bb 0x7640044c1b864e) (w 0x1ddc1db877a9897 0x1ef441587e68eef 0x1f0e3e1879d0f7e 0x291a169c1d505a5)) (q (w 0x154c306432d865a 0x20ae0988c808aa7 0x291e1ad85d30815 0xfc00289f31445) (w 0x127c5c7855a93e7 0x1ecc43a81dd0756 0xfc4f9800906be 0x167c063811b023e))) (q (q (w 0x127e1d68a1a8757 0x22823d9c41f1869 0x26724f9c2a5026e 0x1674430499d826e) (w 0x25ee4bd801c9437 0x2c0a511c8370239 0x3044334c358282 0x64e0c9807290cf)) (q (w 0x1e4a62ac32308b1 0x1ca24b5c79712d6 0x3cc5754c598252 0x1e344b587909903) (w 0x32be143827292d7 0x2152658c86b0239 0x5c3ba48559902 0x25ac659c8551903)))) (q (q (w 0x25aa65ac45b0f36 0x32d24b5c775002e 0x30cc0ce4cb78b16 0x22619c45b128e) (w 0x31fc1968c3315d6 0x32dc6408b55128e 0x32e622d879b196a 0x6741968c33164d)) (w 0x251c3c88cb918fe 0x1e6c65b8c8116aa 0x1972196ccb508b6 0x197622d879b00b6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,123624987904019421229932562),(11,516155),(12,62871522110316104501043340),(14,14429913271),(19,1112498521582665895),(20,1121531562246471833),(22,12416393279),(28,71333560143779537324466315),(30,138544975421531),(35,129205234262192),(39,9334975834338937225364),(41,66498447057536491931697290),(44,12322888963682014994439),(47,118209782104209),(48,96768164503687),(57,53198934853679317580349574),(60,138004951490731),(61,11409891470),(78,74962477717706237973790870),(79,8117522241875204046988),(101,963870386017198219),(106,2596448045819348736855267885908000),(133,8006828266634064593036),(136,15771943051),(139,86321730297995),(150,222104838832168),(159,1324114368224616471),(162,1040455771018895529),(166,9076838516946373853322),(174,15637749902),(179,128103306305670),(180,12550848575),(184,2140020494574620327942),(185,3910943954999190028298),(201,435807186179695350994978324614),(206,1135030266030686301),(245,921139219441970303187357958226),(264,76473708765686720051503284),(266,9076838540038198575238),(274,9076622334266440097843),(284,299606879753503323454850826265),(285,1427417853996285953867050885479426946419195928),(286,4427475311459307946008),(296,136351858475160),(297,3449203),(299,129204428841126),(302,1414163272303001642),(303,1414163272303001626),(304,1414163272302936090),(305,1414162721943142426),(321,851283145454321821),(329,138551150198940),(330,16913268865),(331,76171550850030591093735578),(332,134704335896755),(333,220457719136328),(339,4722803379867155169302),(342,3357699280767241740306),(344,827042477460491792596444201032),(346,95),(352,891425031574052344718489354278),(361,1094492919233421375),(364,11585118278274758623261),(369,110016824868412173400244235),(373,6774587279321063975440068133847110),(374,8929282601297611768013),(375,8302021236950171861131),(398,14698340499),(404,174245177351909006016041866308099236151328),(406,23021416407075630648846114980494242744155142602784),(417,3357699280217485934598),(421,1121530463204991160),(424,6937420966373282454330931436748870),(436,968375087236792473),(458,1914089222441615402),(459,119861331779735),(460,14698004619),(461,14564253847),(462,1121531561641943145),(463,1062978719843958971),(469,5111781311830473401178020348616860),(494,1085491220020142233),(499,136903761952921),(500,1117015867454570701),(512,16510574779),(513,133055739748507),(516,75264709168105197135397064),(521,9224362949182877810771),(529,1837537373954220104),(532,74962477695182193261084838),(537,1139531116543705242),(539,139102919409821),(543,136904298856605),(547,9335178530960275210428),(548,1135030266232520860),(549,1094477526070509718),(550,1135030815786868892),(551,12765583798204147130397),(552,12618009843415447429145),(553,4868164588112561889132734195630142),(554,34760011924706101771681818),(555,1558304301117038618),(556,1504258906229702670),(573,222108463186019),(589,1126028015450849450),(591,1108003715900186707),(592,1008923974476701785),(603,13208413748962376736809),(604,130306960687304),(609,1121531562649469097),(612,139104731701469),(614,846824135148410040490903928854),(615,127005874790471),(625,15906463915),(630,15503646859),(638,13577366650333038387277),(639,9076838540035715571878),(640,63140926257732844179407098236942032968),(641,9335178533709792370861),(645,9076834030386962022483),(650,9187564032779745624237),(652,76473561182725831608721580),(658,12765628835850292445210),(668,1121528812326486185),(671,76473782579687914745594029),(679,34760454700612563551961138),(680,135256239530163),(681,74357903996815246448058521),(694,9297861653862831333457),(695,5111553500938530294990842593001504),(700,76473524289237686672859340),(701,1139544311555612853),(706,1135026963334570077),(708,1135041812513841332),(709,16308986039),(729,76473782561672416254722220),(730,137455665488089),(732,1108019111278198927),(754,132506989699153),(769,128658296430691),(771,1013431426757615773),(772,237503102304318),(781,213856219643910),(782,14698127502),(783,222652312666118),(784,213308745809960),(785,224853617901608),(786,3449143),(787,3481969),(788,2810167),(789,3547451),(790,123709890977992),(791,216057524879400),(793,3186971),(794,3547421),(796,218256548134952),(797,220455571390504),(798,3187015),(799,3219829),(800,3252597),(801,284752506234715910802440798214),(803,3350823),(804,136904970035415),(805,120409074057386),(807,3383607),(808,132506252378321),(809,1794187),(810,10335953035),(812,3547447),(813,54101644302786668746031130),(814,2810231495004106055514609692913887542864756798),(815,15101264077),(816,3416379),(818,14020088512500852293692),(819,76171219011303095710089382),(820,218258695880776),(821,9224466514380846350490),(822,3285353),(823,222656742391880),(824,4612122917624927993888),(825,224306009833544),(826,129758144512187),(827,1261583),(828,3023183),(831,3481935),(832,3514703),(833,131955691233424),(834,186372858675272),(835,842273747646120104),(837,3449175),(839,3514711),(841,579403092211662194060695167008),(842,3416411),(845,3514715),(847,127558852821175),(848,16309379303),(850,21270183533375360128731592733323919392),(852,3514721),(853,5071201630088516470234298402881675),(856,3911169165215450349574),(857,1630361895557619754),(859,2941263),(860,3481959),(864,12322906983029065572432),(866,3416427),(868,3948044635120968810538),(871,200662080110598),(873,34760602292582301121052759),(875,2842959),(877,623996742093032377856328007761),(878,9076897086833086054514),(879,1108012517094195335),(880,8892375597952793968813),(881,1504261105521393734),(882,15101296841),(883,8965941876972418564230),(884,35063092006408789468790858),(885,1107986675685015690),(888,9150548930945954291766),(889,1094495120403939478),(893,837771247530205330),(895,135252279746707),(896,837764649587949706),(897,3449191),(898,309521584070549424160954171448),(900,16980558067),(901,16510771419),(903,37783396492988639789695036),(904,16309379255),(905,7895909108658951888924),(906,14161199251),(907,16309379287),(908,230906032537662),(909,233105055793214),(910,235304079048766),(911,15101198429),(913,702645114417979425),(914,11409670183),(919,131951059804241),(923,13872496542763753201720),(926,1139547611231699122),(929,1117024664621293736),(930,15680277460337686274096),(931,856721304912327355511609974813),(932,1117015863091470423),(936,14698029195),(937,137451571470490),(938,1126029113016426669),(941,619044377583702044082964209878),(945,37783101309053563100954672),(946,9224471039422762467442),(947,1112512261316673590),(948,128457260727661745998151750),(949,1085497266528452713),(950,1139531116342476954),(951,137454658740371),(952,1094498968963571890),(955,8265105217604838694970),(972,75564763632450092364177562),(973,1117015867252736089),(976,8486484121854260568154),(984,6899906541816393212043),(985,114852565094406981922807837),(986,1135039063399211180),(988,8929260079443331440723),(989,1094477526137757831),(992,1062963873080549393),(993,41875590789774393216681319939998990374),(995,1504264404458881094),(996,14832836817),(997,3449209),(998,1139544861982556347),(999,8966176093294126874824),(1000,2454451367624149564049094705676313),(1001,299616551934922587820161171488),(1002,13624287371),(1003,227057741840446),(1004,3088695),(1005,4722789854223926706202),(1006,38690090862203211029659704),(1007,194072393007166),(1008,38689205319405182097276960),(1009,3121467),(1010,3099395317540793450536),(1011,316947410622438425180156444710),(1012,38690090808160015501213752),(1013,36574286196931022201487422),(1014,74962477695182193261486278),(1015,619043167956802568013039190228),(1016,1139548159443116093),(1017,37783101309060161110409278),(1018,61147003124512628533347499552801423432),(1019,129205166981262),(1020,38689094494807957900247062),(1021,16980533431),(1022,9298280544713001541833),(1023,118209782169742),(1024,1135043461982617785),(1025,132506722082992),(1026,1108003719860527254),(1027,9150670557827942711496),(1028,837771247731761298),(1029,121504357154906),(1030,1139543212648366288),(1031,1121528814205984944),(1032,1126023616598876314),(1033,16778977463),(1034,9335178533710799323338),(1035,123709018415257),(1036,1130531065322496166),(1037,16779108567),(1038,14429659278),(1039,14429667481),(1040,1013428123927216264),(1041,9799065734),(1042,103367622207080622914215958),(1043,132506252411081),(1044,232760536037143348928926007322),(1045,9076888057641853968553),(1046,86322065850502),(1047,10537361542),(1048,139103322218696),(1049,1094495120404390089),(1050,120406926311558),(1051,14698111110),(1052,968375087236792467),(1053,6369285755799394025239218410192955),(1054,3383639),(1055,3088727),(1056,2810191),(1057,1108012514208530582),(1058,139103053766856),(1059,316941969755201819257287737366),(1060,3416445),(1061,9187586568370538348697),(1062,190773858123838),(1063,1139548160517677269),(1064,213310893555784),(1065,1261707),(1066,12550856838),(1067,1139547061341700269),(1068,10537345171),(1069,12550611091),(1070,1139547611231617208),(1071,84121901645882),(1072,16980558011),(1073,1126002723126460555),(1074,120409073827982),(1075,9076784491345179238547),(1076,102814740201606),(1077,12550627462),(1078,10335993995),(1079,16980558043),(1080,18136064262251954405949466),(1081,18136064257745605194104854),(1082,1094493471136735379),(1083,123709622509772),(1084,1094504467595583658),(1085,14698602643),(1086,120406926246022),(1087,5132063721132225743661129644015793),(1088,123709286916241),(1089,2842967),(1090,34760417753075723381850126),(1091,16644055165),(1092,1139547611231748312),(1093,16644055153),(1094,16644833409),(1095,85768416796697),(1096,10537255051),(1097,851282596235452572),(1098,1080987619922960528),(1099,127558852591799),(1100,127005875323022),(1101,133055537406035),(1102,138001259356243),(1103,76171551088751611135533226),(1104,13208413754460270542886),(1105,9076770979996406825107),(1106,9150670557827942449320),(1107,132505715417264),(1108,3383667),(1109,1135037413930442924),(1110,9298244509318241452204),(1111,9224425999578197868682),(1112,1400971),(1113,11812397191),(1114,14429642890),(1115,1126002722790916238),(1116,1126002723596443802),(1117,1163287),(1118,1135035757280059467),(1119,1918659564040838266886),(1120,3416435),(1121,977373487780929670),(1122,127005942538418),(1123,13651153631026661179442),(1124,316949223900415307494430392345),(1125,1053944578527314058),(1126,1126029114627145915),(1127,1126020867820241083),(1128,14429569159),(1129,221207),(1130,14161232019),(1131,1812127759),(1132,1126029114626760843),(1133,1112518315744649355),(1134,9799065738),(1135,8892393616199057277072),(1136,14429667466),(1137,1139543212648317098),(1138,1139543212648267957),(1139,16712130787),(1140,8523413693229625057414),(1141,113643749955257344492765209),(1142,120406590734470),(1143,1117027414004408500),(1144,3481963),(1145,1139548160517701813),(1146,12684992654),(1147,2332717292293872877564855278870554),(1148,14765654112),(1149,1035927981263085710),(1150,1053944578527420558),(1151,76473782579687914745856205),(1152,11585073225236054728730),(1153,4722848418613416312894),(1154,127005942538416),(1155,990912328102273178),(1156,1612416766616289350),(1157,9076901567341157327014),(1158,14020088508102268911676),(1159,16912490593),(1160,136349642858551),(1161,12282110087),(1162,626473226671194738295756398762),(1163,9076834030390988685446),(1164,1094495120471548054),(1165,136904298930380),(1166,623997044509004268445566959796),(1167,1094495120404332698),(1168,13577366650333239574576),(1169,16779206871),(1170,85770296074299),(1171,132506252443863),(1172,9261387053816065310918),(1173,135801967747161),(1174,121510599164104),(1175,9076793497994342834326),(1176,76171514222288910174322900),(1177,96767426314379),(1178,9224480055968940138709),(1179,9076843038134294716531),(1180,136351858401432),(1181,1121531563521802409),(1182,1909594969065898043),(1183,1094498968359362743),(1184,11811479567),(1185,123709823754385),(1186,37783396492988639521259576),(1187,38689205319407381657403424),(1188,38689094629935189986885658),(1189,76473708761179823231574216),(1190,4612122917624525439038),(1191,3357685765020355543046),(1192,9187586557925178097814),(1193,9224426000128558121164),(1194,1135037413930541228),(1195,1126020315983863986),(1196,7505387856700126030729720984199195),(1197,13356005721448725102666),(1198,1121528813870252208),(1199,123709622419609),(1200,9298244509318241820880),(1201,36573880323514957748928556),(1202,1139544312227045589),(1203,287236849347507371761057022026),(1204,9335174031210079281335),(1205,623994928667391429171810648152),(1206,12654745688531666354198),(1207,1657386792527921249),(1208,228707009282110),(1209,316950432568012044583183843357),(1210,16712098027),(1211,75264709168105747360973009),(1212,4722789853673566847002),(1213,14429904959),(1214,12013748371),(1215,316949223531480426020239458329),(1216,139103322177736),(1217,1108004270019068039),(1218,9187586568370605449369),(1219,37783101309054661404524561),(1220,10336018567),(1221,16779206887),(1222,9076834030941080535240),(1223,75264635363109005894017224),(1224,1121520017039089872),(1225,130307229155533),(1226,13208413754460270772294),(1227,9076622340315030012054),(1228,9076748444953826705555),(1229,1040455771153162409),(1230,13208620921142909927527),(1231,9076843046387410714824),(1232,1121530463808970968),(1233,1139547611231781084),(1234,1286283),(1235,11437499272096421175318),(1236,891425031574052344718489616454),(1237,9187514500331140169928),(1238,9224435015574619898060),(1239,38689205319407381120532512),(1240,15101239504),(1241,1062978720112394410),(1242,12322934004627232448586),(1243,1121528814205984976),(1244,1139513522210095258),(1245,1228939),(1246,1126032413766205613),(1247,827018303150502121761732804688),(1248,32342566118351713927315536),(1249,619044377546731990343564542098),(1250,34760417753075723381850138),(1251,9298244509318241714380),(1252,76473782561672416254984401),(1253,76473782561672416254984396),(1254,9076847549436611190994),(1255,316950432973898964300431056925),(1256,9187573055923462799573),(1257,100615448510598),(1258,12282159242),(1259,134706416558269),(1260,619044377583702044082964185300),(1261,123708816728209),(1262,995415378779332754),(1263,1108013067185733671),(1264,981886983818403975),(1265,1228815),(1266,133603012305043),(1267,76171514199766513923891408),(1268,1878060425422848074),(1269,16309346523),(1270,9187573055923462873301),(1271,1508769654561849426),(1272,27808651527893742229381134),(1273,13208765064919227703399),(1274,11409866887),(1275,75566792796825545340256426),(1276,16779256039),(1277,264950604278852041718247383122),(1278,16779256023),(1279,63145348290971402350547985950191345693),(1280,74357424381469331073187974),(1281,9187586566722344992934),(1282,12618090910408166268998),(1283,96768433021074),(1284,14429905038),(1285,76473782548158868056916172),(1286,16779108535),(1287,1121528813467541680),(1288,12282118282),(1289,37783396502006285545832488),(1290,16779255991),(1291,9335174027361318961352),(1292,75264709154589450182508744),(1293,139103724593335),(1294,119860794843274),(1295,4722848418062922137614),(1296,3039579),(1297,14698004614),(1298,1634898480936575074),(1299,9224435015574619922637),(1300,132506990739537),(1301,74357866968201515739791495),(1302,1108004270019068057),(1303,139103053611165),(1304,10066550799),(1305,76473782579687914410311897),(1306,74357867112334850120122566),(1307,9076883578784056942790),(1308,1085494518957662409),(1309,16510705851),(1310,1121523315976626377),(1311,132506990485703),(1312,132506990485680),(1313,9335137999114123043026),(1314,1504253958830006342),(1315,1094495670428688586),(1316,1085497268139172013),(1317,1085496717980950733),(1318,16510705883),(1319,1108003715900186695),(1320,1630361895557636173),(1321,16309248215),(1322,9335156015712461103312),(1323,85221950218374),(1324,127008090284167),(1325,75566792792319196128297106),(1326,1139543212648243401),(1327,15975686546254390026262),(1328,75566792940958327749902538),(1329,132506252443860),(1330,9664471121),(1331,12618090917005437370455),(1332,9076888075236120600777),(1333,9298244509318174744777),(1334,1666466566462398514),(1335,619043168288839454987176263818),(1336,619043168288843961339609776332),(1337,136904298914000),(1338,16980533463),(1339,9335178535360469369037),(1340,74357866968201516813566098),(1341,1089998115900416135),(1342,1121531559494459481),(1343,1121531563520761913),(1344,132505379938449),(1345,136903762043084),(1346,9076843046387410739414),(1347,76171514222288910174363864),(1348,76171514204273961841959128),(1349,76171514222288910778302665),(1350,9187564045425740357849),(1351,1139547609687875765),(1352,1121528812594897041),(1353,139103322202328),(1354,911198226375359819719253958727),(1355,9076766461001603530899),(1356,1135041812513849533),(1357,9335178530961013186717),(1358,1139539913106366621),(1359,139104932946151),(1360,74357867143861147090477257),(1361,75264561477045822001152198),(1362,16980558059),(1363,9150670557824788332711),(1364,225331384385906642157557702662),(1365,1228827),(1366,132506990280785),(1367,16779256051),(1368,8892393620597372199057),(1369,9298244509318174679241),(1370,9335178535360200933549),(1371,137455262843107),(1372,1126030213669077197),(1373,9224466514930870706330),(1374,16712098011),(1375,1139544860909068476),(1376,76473745663681218024734920),(1377,76473745663681217957617864),(1378,9187573052624927908041),(1379,123709555286215),(1380,15101263965),(1381,16980582643),(1382,623997044508986248546278047916),(1383,14429692051),(1384,134704336044232),(1385,1085497266528428177),(1386,9224218816399394660499),(1387,1139544862318485724),(1388,767558189680284468151704805398),(1389,1108012515215065193),(1390,1094477525197996179),(1391,9076892577736235860115),(1392,1139543212648243404),(1393,619039843189415175948126568586),(1394,12618090910408166268950),(1395,990895282651816076),(1396,58491062238398822331380805706124550176),(1397,12282183827),(1398,13355924648406880313355),(1399,12282208403),(1400,88860217178770492046499846),(1401,9076626847213997572243),(1402,16980533479),(1403,10268844167),(1404,1585329197751697440),(1405,27808651550416138681237526),(1406,139104932864208),(1407,139103322202320),(1408,9335174032858675601589),(1409,11812520075),(1410,626473226929714901794324021457),(1411,9335178538108912894169),(1412,609136020606783741946368327830),(1413,4722789854223926640666),(1414,8892375600151817486536),(1415,75566497793053148598337736),(1416,36573585135081780064796704),(1417,9187582063123053093072),(1418,626473226929692370600772370637),(1419,1085495068646342832),(1420,9298275989428407902297),(1421,74357866968202067710476454),(1422,12282175630),(1423,104575551798932480008347677),(1424,132506252288153),(1425,619043166554678860181641838738),(1426,1261713),(1428,1126029112009703578),(1429,9298280541963685331113),(1430,94018647244934),(1431,114852675792881974466011165),(1432,9224430485583491711115),(1433,123709890822301),(1434,129204697260200),(1435,16309346491),(1436,1126002723327918234),(1437,9335178530961349058748),(1438,9224480055968940105941),(1439,11812520081),(1440,132502560841870),(1441,129205234262170),(1442,132502762373262),(1443,120406792102030),(1444,1035927981263011974),(1445,8671005642622873198726),(1446,9335178535359059763379),(1447,1228945),(1448,1053944579198648486),(1449,1108013067185963177),(1451,9076883580981872033963),(1452,12550643854),(1453,11437499272096421175334),(1454,1058470171877269642),(1455,12416532649),(1456,1139546510176166061),(1457,1049465169229701263),(1458,1108004270018576519),(1459,127005405561001),(1460,1126003273486385299),(1461,1085497266528559277),(1462,35063091988392191936053318),(1463,127004801458239),(1464,98416425296010),(1465,1117025214578606253),(1466,72846488503905427805044880),(1467,9335178533706839466141),(1468,1135011021960126620),(1469,98416425255046),(1470,619044377546731985943639015570),(1471,74357424394980126599831686),(1472,132506923147406),(1473,73450582456316567458594962),(1474,9224462010781151740043),(1475,127005942538390),(1476,111829918476942290041921591),(1477,1126029110868287563),(1478,1878064824006098994),(1479,1135043461982658745),(1480,1108013615867830422),(1481,118209782366343),(1482,9076834030390988685455),(1483,1108012517093924999),(1484,9076793497994543677587),(1485,1107986675685179530),(1486,1089992620221554834),(1487,9261369030620590309532),(1488,13651113095330943262770),(1489,1121528814205796553),(1490,1126029114627170474),(1491,619043167735414599934345863307),(1492,13577380161131920097297),(1493,9298140851200600817696),(1494,123159598211216),(1495,1228935),(1496,1253511),(1497,14698094739),(1498,1139547611231781052),(1499,1196175),(1500,56826413423925238221193362),(1501,102815814008966),(1502,1126003273486385291),(1503,134705208270977),(1504,1126003273486434477),(1505,102816418193576),(1506,1085462629361868946),(1507,102814606057614),(1508,14630608971),(1509,130304208887976),(1510,1130540410768654489),(1511,12282183833),(1512,102814404690059),(1513,16174629009),(1514,132502762340498),(1515,74355800923858063028699251),(1516,1040455772025577638),(1517,1842038771873669164),(1518,9224218816399394660486),(1519,10268893327),(1520,15436791879),(1521,16577880135),(1522,12483739711),(1523,9076892588182737838246),(1524,8265123232005697019962),(1525,1139543212648366256),(1526,1035929631336038570),(1527,139103993389239),(1528,123617277286611945135743031),(1529,74357904059865638949249158),(1530,14429667463),(1531,1139543210835968173),(1532,3247018815225808371782),(1533,1761467),(1534,9298172442927037055132),(1535,1107988323811680398),(1536,123709488234700),(1537,56826413423925238221193367),(1538,128655344214185),(1539,86321461862534),(1540,1261714),(1541,9113745542284175786150),(1542,702640713217220636),(1543,11812552719),(1544,1139547610761617589),(1545,1085491220020134100),(1546,9335178535360469491900),(1547,9335174027362191507637),(1548,132506252443801),(1549,12322934004626560786446),(1550,9076838540038198575247),(1551,4990071994998603429497121143414984),(1552,1117024664621359272),(1553,131957033476281),(1554,1121524415823773900),(1555,9335151509361906786461),(1556,84122774159498),(1557,10268893322),(1558,1067481767030948006),(1559,990912328102002771),(1560,1008885488952279121),(1562,100617126486155),(1563,76171551088751611135492266),(1564,137454658740367),(1565,1121530463808970936),(1566,623997044324487282614945054891),(1567,132503232192680),(1568,16174710961),(1569,517286689427102108695301729244003095109658),(1570,9187573055923462873297),(1571,123709555376273),(1572,9335137998015349260457),(1573,842273747645841542),(1574,227057741840443),(1575,1085497267669598384),(1576,9335137998564434337968),(1577,9335169527060629250201),(1578,12322934004627232448526),(1579,921139219441970303187357696050),(1580,79171347030041),(1581,136905372737756),(1582,123709823328401),(1583,1139547611231649980),(1584,38689869402176441069002778),(1585,1139547611097473245),(1586,316941969976580762539573641245),(1587,1121528813869506649),(1588,1085489020795486384),(1589,1121528813467566281),(1590,950361788171845811),(1591,1139543212648169648),(1592,1139548160517415093),(1593,13651108587333000773682),(1594,9335178533710866120880),(1595,1139544861981777981),(1596,139104932946103),(1597,1085494517279621265),(1598,1107989424464371878),(1599,16309248183),(1600,1523775),(1601,136904298954956),(1602,136904298954897),(1603,123708548259985),(1604,13651113095329869389874),(1605,9187586566722344911032),(1606,3288653839),(1607,1121528813870096557),(1608,95119165497486),(1609,102815948218510),(1610,5132068675008224470990004258783444),(1611,1094492919233421465),(1612,111829881506892948957519927),(1613,619044377583702044080816464054),(1614,1824007880823758854),(1615,85768417288283),(1616,98967926169768),(1617,128105185681579),(1618,7140032145791240130398348554993696),(1619,9298122867041077305433),(1620,129208119943351),(1621,38689795628729638756794400),(1622,316949224232528776009641082936),(1623,6899884019420209848474),(1624,12550520966),(1625,12282019903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1974448858508a5 0x1941cc845b0f36 0x47c031872288a7 0x114c00480bd15de) (w 0xcb442a8775002e 0x2edc04a8b94865b 0x167c063811f0236 0x2edc08f432d865a)) (q (w 0xcb442d80b708a7 0x16ac09b82248cbb 0x12bc45085630a8e 0x8963c687970f26) (w 0x29e2448c65d12d5 0x8924b5c229012e 0x1c6437e88c10e06 0xa941a087d712e2))) (q (q (w 0x2ec1d683a50752 0x32041db87870b3e 0x1e4432e8891065a 0x13d40aa8744844b) (w 0x1e3c11d8cad127a 0x1c443c687970eea 0x89464080cd0402 0x5563c8832d0cba)) (q (w 0x8ee2cc802d0aa5 0x1e243c784191205 0xd6c1a087110f2e 0x8ec05d8599074a) (w 0x5541d683b70f0e 0x2f0a0aac32d044a 0x8962e7827b1372 0x195411dcc590e75)))) (q (q (q (w 0x49439d432d979e 0x3a408f874f016e 0x167c1d24125807e 0x154e1d683b70f0e) (w 0x32aa32ec08d0011 0x4843ff80b70f36 0x1d16659845b00ca 0x32ac1db8a090f0d)) (q (w 0x1d163a28cb3007e 0xedc4958a970f0d 0x76411281411956 0x27cc4b541d98012) (w 0x30443a85530752 0xeb41db892b0f0e 0x1c6438180091956 0x5540ec82258f1a))) (q (q (w 0x1e220aac7451966 0x1d1443441d9993e 0x1d14659822502aa 0x2bac429800882ab) (w 0x1e3c2928788844b 0x35c46180d28a4b 0x47c0a080630e46 0x2340438aef043e)) (q (w 0x32b411580090126 0x5541128125076e 0x2bbc584421f9966 0x167c004887d012a) (w 0x1d163c3872393aa 0x21543a2821f0f19 0x1e440aa8225024a 0x87e2ea866a82ab))))) (q (q (q (q (w 0xfe2335c0650ffd 0x1c7434d8947093e 0x1d1636b86e2893f 0x157c2ad85c9171d) (w 0x5560aa87949123 0xd9c14f83751401 0x240e02e8b409187 0x1e3a4f9c34918e5)) (q (w 0x28063c687930fce 0xa8a461c8c3122d 0x70c61a494b9296 0x13a447f82f49413) (w 0xbd254bc5cb0a0e 0x13a454b82f5860e 0x70c0a081aa952f 0x219e2cf88669613))) (q (q (w 0x2662593c5f718a1 0x7d45a64999812e 0x320433887c29683 0x6cc09b88550f12) (w 0x204c1128045007e 0x230a3e1c8550bba 0x204c3c34b4d818e 0x21542ee87c3076e)) (q (w 0x39c2c289468f87 0x1f0c2c2c0091902 0x154a409c22510aa 0x2d56004865d012a) (w 0x1f0e11287c31026 0x204e3cb84250e9d 0x1f0e11288370f85 0x1f0c2ec88d910d1)))) (q (q (q (w 0x3292434c2250906 0x1e243efc9030fbe 0x32041128155008a 0x2d343c34b8f90d2) (w 0x1c46d8b8f076e 0x236e3e18483044a 0x2d5411288690b0a 0x21f22c2c22511b6)) (q (w 0x161424185d711b2 0x1a4a2c2c2250f86 0x2ba2349c0451206 0x5543c387891206) (w 0x89442a80ff008a 0x1f0c2cf8b4c8f87 0x3fc34987d70d46 0x20b442a8155044a))) (q (q (w 0x23dc3a647c3844a 0x1e0600b87810ef2 0x2ba4395c3250e55 0x1a8c42b818317a6) (w 0x1e1c3c087d70fc2 0x1e0400387228f03 0x161406c815501ce 0x23404a8553000e)) (q (w 0x154e42a82250f86 0x172c28388d9152d 0x161424182250aa6 0x20d4112455382aa) (w 0x89407a85530b0b 0x7dc14845538aa6 0x2407486928e47 0x2402287de8d27)))))) (q (q (q (q (q (w 0xa8436d46938d26 0x8ac40087d3053e 0x2542ad82230ac2 0x1fec3498093011a) (w 0x5543c48787076e 0x12042a98599044a 0xb4e16981348d27 0x2c622b7c0e90add)) (q (w 0x127a36dc135192e 0x1b6c06387890832 0x240c5e282d30ade 0x36400480451412) (w 0x1fec3498599044a 0x20e2169c1550aa6 0x24c04a88751122 0x1664112869305a6))) (q (q (w 0x157a112c4810aa6 0x154a169c093012a 0x154c388822518fe 0x2bac1968008844b) (w 0x49c394432d844a 0x47c03181278e9e 0x494004808d01ce 0x190a092c225065a)) (q (w 0xeb41d24225869a 0x127e0618bae865b 0x263a2a9c5cd11fd 0xd7c2af456f8aea) (w 0x1aaa0eec59903ba 0x221afc00701fa 0xc742c243998732 0x1ff419f431d893e)))) (q (q (q (w 0x86e10d827a8b0b 0x190e2cf80c116fd 0x28ca349cc23170d 0x1aae1e98877061a) (w 0x269a36dc59b1549 0x18b423847818fb2 0x1f4e5d880088f87 0x46a3ecc0bf15bd)) (q (w 0x1940d947df96f6 0x170c404855a9003 0x20b62c6857506aa 0xb2c42ac4c90b7d) (w 0x12ec54242cb946a 0x21d60ac8b2a90d3 0x2d6a43ec58f1475 0x3140044891826e))) (q (q (w 0x27441aa89aa91b7 0xe042ad435587a6 0x3145b2455b86ee 0x3fc05f8b98818b) (w 0x236c08f48f797fa 0x45440282a291b7 0x23dc21d80e711b6 0xa0432d41158616)) (q (w 0x9443b0829303fe 0x4dc3ba874f0f2e 0x2f1403d81b3026a 0x114074800701b2) (w 0x1d1422b465b807e 0x1d823a2c7790efe 0x196e32d88059222 0x1e5c3c882810ec5))))) (q (q (q (q (w 0x281c0da874f0f1e 0xe8415287450cb6 0x20741bb8383018e 0xfc5fe8b9f023e) (w 0x45400380e9008a 0x17442e48597082e 0x11cc18d80d90baa 0x16fc2a583a0822b)) (q (w 0x152e2cb82d1058e 0xe8424b80c71059 0x15bc2df8007125e 0x2e7c47b837706aa) (w 0x4542a58b330546 0x17242cb84730616 0xd5647081158baa 0x115a179c30705e5))) (q (q (w 0x1e5c30780df109a 0x1dd43c4874f0f1e 0x125e15a8be50f2a 0x45608a885306a9) (w 0x1e5c27a8611139d 0x1e443a787890f1e 0x165c3ec4355856a 0x15be4d280088a97)) (q (w 0x11242cb854b018a 0x72062c1150b92 0x14ac40384970756 0xf444b08c691666) (w 0x172420b846b07a6 0x1e2c06285d50ba2 0x4560e28728803b 0xd521d5c0d908ad)))) (q (q (q (w 0x3142e483d11666 0x7600e878b0ba2 0x20a2062c2b51099 0xb9415a80df0502) (w 0x115c12c890c8893 0x23c434d870d09b6 0x5c49e871d0fae 0xb9415a84f50c22)) (q (w 0x46c0738bb684b3 0x2fc5db4497823e 0x1e3a26dc11b023a 0x136c06c878908ae) (w 0x5c20b871d0d36 0x742e882b5121e 0x248c2ea87750b92 0x136e19b8472803b))) (q (q (w 0xda232dc08f0df5 0x18443c84369848e 0x1d1615a8c4c8df7 0x1e423b1c2b5135d) (w 0x1fe43b047d99116 0x157a414c2b5100a 0x165c1d28b7d011e 0x21360e28c7a905b)) (q (w 0x1e42445c5071481 0x8ec3c548db8c32 0x23861e888308477 0x182443c8870f2d) (w 0xf5423940618296 0x1bee37d879691ef 0x240e1bb837b1319 0x25223ebc2b50fad))))))) (q (q (q (q (q (q (w 0x111c403490d856a 0x131c29848078a0e 0x26344818c1e921f 0x1f8c16c4923803a) (w 0xad406a47e38f66 0x2e4c060800881ab 0xe32497c59f0452 0xad4234438d856a)) (q (w 0x119615a846488d3 0xfe21fdc2b507f5 0xad41fb43f9856a 0x119e15a846687ef) (w 0xe42231c2b508c5 0xad41c94391856a 0xe3e15a838e8727 0xc521fec2b507f9))) (q (q (w 0xad418b4315856a 0xc4e15a8312862f 0x251a18cc2b50631 0xad44a24947856a) (w 0x1f4615a87d0928b 0x25fa3fcc2b50ff1 0xad43ee4949856a 0x182615a86088fbb)) (q (w 0x25c238cc2b50e31 0xad438e4971856a 0x1c6e15a871a8e3b 0xac24b3c2b512cd) (w 0xad400642b1856a 0x25e615a8978801b 0x27fa1a8c2b506a1 0xad402c497f856a)))) (q (q (q (w 0x263e15a8a4480b3 0xbaa4d5c2b5137d 0xad43f042eb856a 0x26be15a8b1e8fc3) (w 0x1f9a3f9c2b50fe5 0xad43f547e7856a 0x1c3e15a870e8fd7 0x261a3edc2b50fb5)) (q (w 0xad45884987856a 0x24f615a893c937f 0x31924e7c2b51885 0xad458549ff856a) (w 0x2a5e15a8c60948b 0x32b2194c2b50651 0xad43f44adf856a 0x25ce15a89728fd3))) (q (q (w 0x492352c2b50d49 0xad45004125856a 0x149615a85249403 0x32aa0aac2b502a9) (w 0x144c48e42b5856a 0x24764078c3b0976 0xe42491c62d1245 0x25b41c74ae98d1e)) (q (w 0xa04439496d8c0a 0x15dc0af813490e7 0x13140cd85bf0b8a 0x2bae2c68a0f1746) (w 0x16fc29885750971 0x2abc3c944b98b1a 0x124402b8724955f 0x1a6433f86b90632))))) (q (q (q (q (w 0x5ac5f082e508ae 0x1d3c3ba80df0892 0x11263c687970f1e 0x175425c89e7095a) (w 0x1e4c5998aaf0ba2 0x2bac3c48c5b082e 0x175422444b98f26 0x1e242c6860d0ba2)) (q (w 0x105c5998531095a 0xc444db83e10f26 0x29cc25c8c5b1236 0xe404980fe8623) (w 0xa4c32d811f0236 0x24d42ad85d503e2 0x25dc29789750902 0x27b42df893b0b86))) (q (q (w 0x11ac3288b330aea 0x1e4c2c68311066a 0x66c09a429398b6 0xcd45078ba302be) (w 0x13142df85c50aee 0x1634149862d07c2 0x2baa149cc5b0f26 0x10f432888311236)) (q (w 0x316c14983118872 0x2ac4b644498f26 0x156e29784728973 0x196e0d7801f029d) (w 0x1c9619785291359 0x24d60d58b63035d 0x29a248ac5cf1229 0xf1c339496d885e)))) (q (q (q (w 0x7e412643c18782 0x283e1528316878f 0x12ec2ec88751031 0x20e60e988389033) (w 0x2b42060c0c11145 0x21d62e285c3098a 0x1e62451cb910995 0x57c41540f181e2)) (q (w 0x9044858c3a8f33 0x29ce2898b6a9217 0x2572568c57d1341 0x118a575c9b70336) (w 0x185c1db871d0d52 0x2c2e0328b4488c7 0x2c4607b85d91661 0x24ca58cc7d70e19))) (q (q (w 0x5f403d4933800e 0xe8c2cd82ba963f 0x19dc18c42bb945a 0x364172868d0cfe) (w 0xe4c34486950a4a 0x2cae26883ef0556 0x19ec34a8aab0a49 0x28c45d80570632)) (q (w 0xaac26882e507de 0x1ac18948bb9656 0x33c4a7810913e2 0x19fc3458393014e) (w 0x1a7434c86970c6a 0x1ae1dd83b307f2 0x442053c0fb120d 0x30c0048b11042e)))))) (q (q (q (q (q (w 0x2f8422a40cf817a 0x167449585990f26 0x106c51d859f0f0e 0x1e24075874f01b2) (w 0x1ac22a410981f6 0x2b943c4406b8692 0x3bc65781348767 0x3be00b87750f62)) (q (w 0xeee2a48a2107f9 0x2222ac3491175 0x20fc47546358192 0x1e2445d878e8d3b) (w 0x1dd42ed85d9113a 0x2d743c747b1802e 0x1dd41f783491176 0x158c3cb483f802e))) (q (q (w 0x20942b1869c9177 0x20962ec8b288d3b 0x5c3ba80bd02d1 0x22de45b8134920f) (w 0x1dd24f8c17b00f6 0x1e22510c01702d2 0xe1c3d8845506be 0x1e3c48380c30012)) (q (w 0x5c3ba8a21019e 0x176c1af44558f26 0xfdc20f874e86bf 0x1a2410b869501de) (w 0xb943cb88e9042a 0x173c44e878d15ca 0x1e4c24284550f12 0x100430680430082)))) (q (q (q (w 0x28c1c3811d0b16 0x241c061800910d6 0x1dd451080cf0f1e 0x182c10d47b1802e) (w 0x3bc5cf85c28437 0x84c10b87950f16 0x8541d683bd0772 0x1e343d8860d11d2)) (q (w 0x12141af84550436 0x4742c580430082 0x1dd443580cf070e 0x241c0618009002e) (w 0x33e51080b70e76 0x1dd407d80ef8236 0xff210dc789002e 0xc5433d86951556))) (q (q (w 0xd7e10d8349019e 0x115618d832511f1 0x2104533435f86be 0x11bc3c683ad08b2) (w 0x1d3c20f879717de 0x46c06c80eb07f2 0x33c00b877502d2 0x86c172878f0692)) (q (w 0x1ec634a835f08aa 0x1dd40b481090235 0x33c3d8878b002e 0xd7c10d82e50f1e) (w 0x2f846548a208213 0x1154084867b062e 0x1dd41af82e50f1e 0x42610d8387002e))))) (q (q (q (q (w 0x1dd408d891310d5 0x5245ec435f802e 0x5a4067835e870f 0x47a22ac0170eea) (w 0x2f4441f47b1819e 0x5c3ba878d0906 0x210629e821b019e 0x1ec2474cbff0241)) (q (w 0x1154394810900ae 0x2104032883e8213 0x14f410d878d0906 0xd84050809888ab) (w 0x112c00f886a8143 0x1dd40b4811f0236 0x1e4c00fc0cf002e 0x158c47541098212))) (q (q (w 0x1ac1528bd88897 0x1cec2a4812308ee 0x534114802d0396 0x3cc067859d16de) (w 0x1a5c129800b01ee 0x3643c9834907f2 0x42420b886b02d2 0x86c07780eb0e9e)) (q (w 0x1ca400b8775003e 0xd7c00f879308aa 0x5c3ba80cf02d2 0x1e1c4bd81688017) (w 0x2e00b87750016 0xc4a00fc3491219 0x11e44fd402d8636 0x33e367850480d7)))) (q (q (q (w 0xd24197871f07ed 0xeb453386890d2a 0x1e2454684bb0f1a 0x1bec149853d05da) (w 0x221c1e987871236 0x10fc3a740ef852a 0xe7c3ba871f135e 0x1a2434a80ef05ba)) (q (w 0xd243c6848314ce 0x2a3428487890976 0xeb4149853d05da 0x246c19783d30f0e) (w 0x3be14a86fb110e 0x1d842c9886917c1 0xeb41c68ae50156 0x3bc24283e50e76))) (q (q (w 0xf4c3c383490a7a 0xa5444386fb0526 0x1a5417283f68213 0xcbc38f81090d12) (w 0xd24077878f1236 0x1bec14983d30f0e 0x2a12077c295110e 0x1e22084c4bb0b1e)) (q (w 0xf8419780ef0f86 0xa5444386fb1236 0x5362c9898481df 0x53c00d802705b5) (w 0x3bc23982948037 0xfe44698392804f 0x19ec33e86950d16 0x1e2415584590692)))))))) (q (q (q (q (q (q (q (w 0x105c544862d0f1a 0x3bc44382930a7a 0xa5419a831b0f0e 0x3bc14a846f0df6) (w 0x11ba10dc057004e 0xb6e19a80ef0c5a 0x53c4f088b30241 0x6c409a8241029f)) (q (w 0x24ec2e1852f1702 0x86c30585d9150e 0x2a2432883811666 0xcd431680ef0a7a) (w 0x221c37d8293004e 0x56c0a7435f852a 0x164c0d781b102fa 0x1c944bb852d0b8e))) (q (q (w 0xe04241835f135a 0x14f45448b330c5a 0xcbc07788870526 0x1bec0138651066a) (w 0x3bc237821b052a 0x24a43c6414f852a 0x1bec15282ab0437 0x11ba1afc787110e)) (q (w 0x14f430580ef150e 0x1bec44382950526 0x51c10988ec873f 0x1dd409b8b5b0ec2) (w 0x1e2402b85db0362 0x196434086e3062e 0x14bc24686bd0d76 0xc6c115839f095a)))) (q (q (q (w 0x28643c6847906be 0xcd429e84850c16 0xa4c0a7878f004e 0x84e14a88870df6) (w 0x5dc07a86eb0ec1 0x1dd409a840d039a 0x15142ed8c0f05ba 0x23043c483170626)) (q (w 0x1aec35a83490d02 0xe042c0848d16da 0x12b4263852f0ac2 0x84c2e288750b86) (w 0xd7c50c878d08f2 0xc6c3c380ef0c16 0x9c3288335065e 0x1bec149853d090a))) (q (q (w 0x53c3c78295110e 0x15240e687608427 0x29c1a08a150eea 0x1e2416e862d12a6) (w 0x1a0446086e30626 0x11e424686bb0d6a 0x12b425d878d0556 0xc6c3c388870526)) (q (w 0x1bec0138335065e 0x84c0a7878f052a 0x1bec16d80268427 0x2b241fb42db852a) (w 0xb94371867b0d2a 0xa4c16d87890692 0x3bc14a88870df6 0x1e3c013831b0f0e))))) (q (q (q (q (w 0x163c4cf42db829e 0x84c16d82ab0f1a 0x9c19a814f090a 0x221c37d82930a7a) (w 0x5c2013c787052a 0xd40c38081055e 0x135c2a4848d12b2 0x230438183fd0d66)) (q (w 0x19ec33e86950d8a 0x240a040c2e508f2 0x2a2c32889271512 0xa4c29e80270b22) (w 0x1bec44380ef052a 0x9e077829508e6 0x4d2077c8db0f15 0x9c60887cd0512))) (q (q (w 0xd041a48764829f 0x18342d88a7682e3 0xa4e263814e8427 0x64430042958a66) (w 0x2a9401342db8a26 0x92c124813486bf 0xe0632d81aa8497 0x21c21cfc59317d9)) (q (w 0x7dc09a445581be 0x196e0138a730b03 0x17fc4798a730269 0xf84077467b804e) (w 0x2bd4013467d8fb2 0x16342e485548d7b 0x1bee57a87928d9f 0x1a3238fc69b08ad)))) (q (q (q (w 0x1b4c53384f30ed2 0x1cb2392c4790556 0xdb422e86690642 0x315c12d845707fa) (w 0x6fc320813503d2 0x5b428286d1038a 0x1b1446086e30d66 0x1aec35a86810d36)) (q (w 0x168c01385df091a 0xb94077851f111a 0x73c1dd425b88f2 0x5b40674321869e) (w 0x31dc22b40cf82de 0x18ac34d834f84c2 0x33c35986cd0d96 0xdb617285df0642))) (q (q (w 0x1b2412983730a85 0x214435983470d8e 0x38c070861b019e 0x96c15482af06da) (w 0x3bc28f80270bbe 0xdcc37440cf88f2 0x1b1c12983f103d6 0x5bc1a741eb89ae)) (q (w 0x38419040e381c6 0xff40f583f68643 0x437c8673068e 0x5415480e30642) (w 0x1c0c34d848f091a 0x1b3436386cb0c56 0x16dc26380cf09ae 0x144429b8531095a)))))) (q (q (q (q (q (w 0x1c943c38a8305f2 0xeb401385df08f2 0xb9444685a301de 0x2a0c00e8a768003) (w 0x16342e48b3d13b2 0x1e2400087930ae6 0x6077888d004e 0x2c3a00ac58d10dd)) (q (w 0x33e2e68845162a 0x47a071c1c301dd 0x18ba17cc0a31872 0x13640a986bf02da) (w 0x23c424684931352 0xbe41c8868d0d72 0x168c071813503d2 0x1e4c23c80ef0a3e))) (q (q (w 0x17343c682ab0f1e 0x22341eb8787004e 0x13cc28983ad057a 0x5406788a71746) (w 0x9c3c784810002 0x63c680ef111a 0x42e585b51019 0x6077888d004e)) (q (w 0x203448785b7029d 0x3bc44680270a0e 0x14c42db8292802b 0x1d6a071c0ef111a) (w 0x1b4c3c985730b1a 0x22341d680270f12 0x2184013414f8f0e 0x9d40e58c568527)))) (q (q (q (w 0x136435f816b0c7e 0x1ae447888c11352 0xbe41c8868d0d12 0x168c1d685df03d2) (w 0xaac2e780ef0a3e 0x11e401382bd0f0e 0x1e3c446858d0f26 0xbe60e18134857b)) (q (w 0x163453885f7057a 0x2a0c28984f30b9e 0x223401380ef0a22 0x17cc53842bd853e) (w 0xaf414943218ae6 0x2a0c0a780cf114e 0x120407184f30a22 0x1dd42e780150f1e))) (q (q (w 0x2234013878d0002 0x2bd4242400181de 0x20342888a83150a 0x42c784bb136e) (w 0x6077888d004e 0x25c09a82451011 0x9c39e86cf03e2 0x4243c64015911a)) (q (w 0x38e2e68952819f 0x42630085b71005 0xeb427986d3019d 0x1e243c783cf0f0e) (w 0x1f241998ae101c6 0xdd41be86cf0f26 0x223407780011502 0x86c42740cf804e))))) (q (q (q (q (w 0x2fe415280cf0556 0xeb436787930692 0xf3c3c3837d0636 0x38c3c482e5111a) (w 0x1e3c3e48a8106ea 0x9c000833315c2 0x1af424040cf81de 0xccc0678ae1090a)) (q (w 0x33e0778001004e 0x53e4738aa50909 0x203c2618c17187d 0x2234013858f0976) (w 0x305c09a421b81de 0x9c29781bf0386 0x123a149c0ef111a 0x15c09b83150d6e))) (q (q (w 0xb6c47a82bd8356 0xaf615e81ae868f 0x60c3598a251605 0xb941a382bd02d6) (w 0x1e3c2e684790f12 0x16dc56b8a77052a 0xa4c0848533095a 0x1e4c0a7821b0f1a)) (q (w 0x2eb419e8ac1061a 0xc6c3e482cf019e 0x9c44680ef0002 0x123c4a083148003) (w 0x1b1c36587030d02 0x33e17284790d66 0x11e4067816b0579 0x1e4c3c480cf85ca)))) (q (q (q (w 0x172c2e685c90f1e 0x298a084c31b004e 0x42358027109e 0x20140e684b8852b) (w 0x12ac55387610e76 0x1e1c1a48bf9054a 0x1dd4172887712be 0x1e4c3c684bb0f12)) (q (w 0x172408484850f1e 0x182c2e785cb0b9a 0x9c29984ad052a 0x4197831b075a) (w 0x2fe4155878c8213 0x12141a482e5150a 0x17243c387890f26 0x21dc3c7860b0b9a))) (q (q (w 0x9c09a88e511e6 0xcbc235831b075a 0x14bc0df81c30002 0xcbc48d41098212) (w 0x73422a42958002 0x1dd43b088050e9e 0x50c09a8285051a 0x2fe415284a7026e)) (q (w 0x9f434f80270692 0x2a1430585fd0f0e 0xeb4013853d090a 0xaf6000846b0636) (w 0x24c148800700a5 0xaf437d409383c2 0x257c43b85290a26 0x38c3c482e506fa))))))) (q (q (q (q (q (q (w 0xa542358a6306ea 0x42401385070f1e 0x6ba14ac001065e 0x24c0ef8265176e) (w 0x2cf42fe8b410b32 0x144c19d85c90aba 0xdd41bf837d0a5a 0x4197846b14c6)) (q (w 0x42428382950902 0x1b4c3c34093804e 0xa543c680930f26 0x21dc1ba80e30f12) (w 0x13cc283878f14c6 0x11ac1d680270212 0x9a049c001065e 0x2ac3b041098e12))) (q (q (w 0x24c4d841df8e76 0x61c13042958002 0xb54542418d831a 0x11c215ec2a310ee) (w 0xa5400082bd087a 0xcf601380930c16 0xf443c687250f0d 0x12143c4833d1296)) (q (w 0x9c2e585cd0f1e 0x1e4c14a8093075a 0x10bc538433d8002 0x28cc20b83f6868f) (w 0xd2434484f30d2a 0x1e241728a670da6 0x21dc3c68787068e 0x1e3c00083ad004e)))) (q (q (q (w 0xdb621e88fe869f 0x1a4432c82090ec1 0x4dc40281df15ca 0xaf425387890b3a) (w 0xb541648787068e 0xa8c43b895f090a 0xcf41b68ae1069e 0xa541d680270c0a)) (q (w 0x9c57e80010f26 0x11c215ec0930002 0xaf2164c0010126 0x297c0b8433d8d7a) (w 0x77c1c88afb0d22 0x27642cc8761100a 0x1e2401385c90c0a 0x1e341558a550f0e))) (q (q (w 0x1e1c172833d0902 0x297416a87890f1e 0x20c421788e107c6 0x14f422482c9082e) (w 0x9c0498295057a 0x3252049c001075a 0xf4c2e4858d156e 0x404987d907b6)) (q (w 0x5c61f784d1004e 0x11c418d86770629 0x1f641ed82a3087a 0x9c00080930cfa) (w 0x19fc34a83fd01b2 0xeb41c7868d0d12 0xb940b887930692 0x43ec83d30f0e))))) (q (q (q (q (w 0x28c44e242958126 0x1a4c54242bd910a 0xaf43c6858f03be 0x1e4c24282950146) (w 0xf4c3c383ad02e2 0x24c00087d907ca 0x32520b8c2e509a2 0x2c1a14ac5c90b1a)) (q (w 0x5c43c485cd0612 0xf6c33e82a3087a 0x24c01387d90002 0xaf455e8a60857b) (w 0xf6c151843d07a6 0x1734000867d0fb2 0x9c04981710f12 0x172c2868b0682e3))) (q (q (w 0xf6c1518027087a 0x5c43c7867d0fb2 0x11ba000c0010126 0x2a4c01340938882) (w 0xb2a0b8c0ef0002 0x9c4188439003a 0x16440b880ef0002 0x3bc000846f0fb2)) (q (w 0x1b0423c89ee857b 0xe7404042c98692 0xd7c3c786c10592 0xc9c3ec80010f1a) (w 0x1e4c1a487910e52 0x5c43c482bd0f0e 0x20c426088548597 0x3bc3ec8001004e)))) (q (q (q (w 0x3bc00082cb08de 0x423780ee8597 0xcf62f6860c8613 0x2602165c1090595) (w 0xb243c7434789b6 0x264c2fc84e90ac2 0x1e24418846d067e 0x1e44394832702e2)) (q (w 0x239c30582bd0f0e 0x16343c9858f0f1a 0x407783470596 0x1dd21a7c7d9004e) (w 0x1a240be86950e8e 0x1d3c46d85df0726 0xd7e01380ef0882 0x205c12582d10b8d))) (q (q (w 0x143c2f9835f03be 0x27043c784e909e2 0xd241a78309082e 0x16343c68be10f26) (w 0x182c2c9858f11ce 0x1f6415e87870596 0x1ca419381710f12 0x9c00080ef068e)) (q (w 0x1b5c1fb424b8f22 0xaf615583490626 0x1f6415e89fd0f0d 0xd1c39483270f12) (w 0x105c16e87910002 0x9c17985cb01de 0x42215ec24b02e2 0xaf4084c7930b1a)))))) (q (q (q (q (q (w 0x2a7c3c642bd8fb2 0x5c43ec82f3057a 0x4237824b004e 0x27342df40ef81de) (w 0x2632125c9a102e3 0x17bc51f8c130436 0x9c125857d0bda 0x86e30580010742)) (q (w 0x223415ec8271301 0x3bc165c001004e 0x92c264802685e7 0x86a184c0010b22) (w 0x27f401385cb090a 0x14f41a482f30f0e 0x1e4a10dc34101de 0x42416542f39596))) (q (q (w 0x229210dc0ef0436 0x2d844718beb092a 0x2cec1488191025e 0x254c2838aa511ca) (w 0x233c609846d060a 0x24c2e6842f0816 0x4013888d0f12 0x9c00082bc8597)) (q (w 0x2a445ba434f81de 0x15f41488a73032e 0x9c2fc88f30bfe 0x103c46780ed1486) (w 0xd7e01385cd0816 0x9c5df8c710b8d 0x70c07743738002 0xdcc520839d987e)))) (q (q (q (w 0xd7c42284c50777 0x9c3c483cf8b9a 0xd0410d82cb069e 0x12459143e381de) (w 0x23ec09043f1800e 0x101417b80490086 0x10162c98027086a 0x2edc296801b0365)) (q (w 0x3e46028183073e 0x101420a80f501f6 0x26842df85c70b26 0xf8c28985070be6) (w 0x17341af8845098a 0x86c165834f0f12 0x3bc00080270682 0x6c5db88ca8437))) (q (q (w 0xe7c2c98c050a5a 0x60c4d085bf0b8e 0x426285130be6 0x17341dd8027111a) (w 0x3bc1af8845098a 0x3e407a8027111a 0x53c274401b81f6 0x173420a801b0a0e)) (q (w 0xd7c42284c51112 0x9c446800101de 0x222c1b9839c8037 0x211426285cd0a0e) (w 0x9c44680ef06be 0x3bc1e7888c829f 0x10142df42cb804e 0x53c16585f31342))))) (q (q (q (q (w 0xd7c42284c50036 0x22340778001004e 0x158423c86e88037 0x164451c85bf0f1a) (w 0x1e3c279829f06ca 0x444484850f26 0xbdc00382dd111a 0x53e01385070a22)) (q (w 0x164c09a83f11809 0x10cc2df85c703ee 0xbdc0a782a30afa 0x144428985cd080e) (w 0x223400088890a0e 0x1c8c2e3414f804e 0x21142be80a7157e 0x10dc44680010546))) (q (q (w 0x100c46a40a7804e 0x16fc2c88a7106ca 0x444485070b9a 0x1444053829f111a) (w 0xc82165c0270a26 0x29c14f82cb13fa 0x144c2e6888d029e 0x29e01385070a22)) (q (w 0x1dd415581cd0a9d 0x2a3c23c87610f0e 0x1e3450a83530f26 0xa8c4228ac3026a) (w 0x12b426284c70976 0x1444283878f014e 0x223410d80ef0a26 0x6e00d80270b9a)))) (q (q (q (w 0x131450b88450425 0x29e01385cd111a 0x173421a8a490bfd 0x6fc520414f804e) (w 0x22340a78a170427 0x70c520414f804e 0xdcc0a78135108a 0x53e44680270b9a)) (q (w 0x14c4149c2930a65 0x6c053814f0597 0x28fc223401b81de 0x28d42f785f50a62) (w 0xddc1b085910b7e 0x9c44680011112 0x29e00d80ef0596 0x33a0a7cc1f06c1))) (q (q (w 0x180432d831b0a5e 0x53c150857d10ea 0x430585cb0f1e 0x1314256801b0f12) (w 0x29c25d878d098e 0x22344d1879301de 0x16c40a740cf804e 0x33c2fc42cb8afa)) (q (w 0x401389a30596 0x29c25d84c50036 0x53a067c88d01de 0x2ed20a7c3610b22) (w 0xc2c0a7885d0cb6 0x12ec06783770546 0x9c05384c5098e 0x6c44680ef0002))))))))) (q (q (q (q (q (q (q (q (w 0x9c00a885c814f 0x327200ac88d0002 0x1bdc24683fd055e 0x1b2c2b887030d36) (w 0x11e426b86e90d8e 0x2a3c3ba80150f26 0xdac2be837703d2 0xa8c09a878d0902)) (q (w 0x12b426284c70976 0x168c07780270bbe 0x563c782e5111a 0x1b0433682c31351) (w 0x1e1c37a86d30556 0xff41fb859103d6 0x1c0c340869b0b7e 0x1ba436386cb0ac2))) (q (q (w 0x147c2ef847909ae 0x1e4c17285a301de 0x9c44680011112 0xa8c1598360819f) (w 0x1e34568858f0946 0x544448485019e 0x144c28885070f1e 0x401380a709e6)) (q (w 0x1e24446821b01de 0xcf44d040158036 0x57c61f40a78b1e 0x15fc25d858f0b8a) (w 0x2234053880f1342 0x29e0778001004e 0xc14183890f0cf5 0x9c2e584e91416)))) (q (q (q (w 0x1dac5b641eb911a 0x158409a82ab032e 0x17fc2fc88f30f0e 0x11e410d802713fa) (w 0x14f424181eb0f1e 0x223408480a70f1a 0x1ad2157c0ef0036 0xbfc246825b13d2)) (q (w 0x1e1c36082ab13f6 0x1dd425689cd0102 0x182c2e785310a6e 0x86c0008027055e) (w 0x1e3c23c878905ca 0x1e3429e848303d6 0x223400a8109014e 0x1e1a12dc0ef0036))) (q (q (w 0x12b44e680810d82 0x182c149878d0002 0xb22040c31b01de 0x27f42fc87870ac2) (w 0x96c18d80810527 0x1e343c4821b004e 0x29c24181eb0f1e 0x223400a81090a7a)) (q (w 0x9a040c0ef0036 0x1e3c3c687890526 0x14f4053848303d6 0x3bc00d888d0212) (w 0x173c60285c484b7 0x223400080270c16 0xa4c514825a8527 0x120c0f58081098e))))) (q (q (q (q (w 0x2234084853d014e 0x1d9a040c0ef0036 0x152423085bf0406 0x94c50284ad0926) (w 0x1ac57d86b90d16 0x1a5c2b082ab1382 0xfdc4b387870d32 0x11e404084170612)) (q (w 0x40f5878f05ca 0x1e343c485a30436 0x42429e80a70906 0x3bc00d888d002a) (w 0x1e1c2c8824a80d7 0x1b1c381848d0556 0x1ba426b84ad0ac2 0x1e3c1728479019e))) (q (q (w 0x1e3403584f30a0e 0x1e2400a8109014e 0x4013888d0036 0x3bc15e821b01de) (w 0x2862000c0270002 0x144c54d40158b1e 0x309c2be8a908037 0x6fc29b40278a26)) (q (w 0x2061a483f880d7 0x111a053c3490725 0x30c53c40cf8a0e 0xc144d640ef800a) (w 0x164c580410989d2 0x80e0df8bc083d7 0x86e2a282530e31 0x92e4cf82c70945)))) (q (q (q (w 0x96e29387d70db1 0xe4a149c1791921 0x2c642f342af8d1e 0xb0e5c689708567) (w 0x1c6a164c5d51575 0x2ccc60c42cb872a 0x106423242f79642 0xa0e143828285ff)) (q (w 0x1712038c0710215 0x1c6a085c5bf078e 0x1844159430791e2 0x283c25442b389ea) (w 0x67c0cd80468613 0x50c27f8b66808f 0x25e04b81e48643 0x79662e8c871061))) (q (q (w 0x1f5a19ec32308d1 0x28c5a7434f8002 0x4cc2bf85b286bf 0x10e425e8b1686d7) (w 0x1a0438e43739062 0xb2e17282ca872b 0x1d8a101c2890405 0x226c292439d8832)) (q (w 0xeee4ca878c873f 0x19ca1e3c16d117d 0x1b021e7c3af076a 0x44a343e3872a) (w 0x14bc0ae874287e3 0xfde30589f9094e 0xfe630984250ec5 0xaac1fecae90e39)))))) (q (q (q (q (q (w 0x1016000871c8807 0x2dc408d44078d1e 0x10de00087188867 0xe62223c0010fc1) (w 0xe665d98bb11046 0x46a224c82f0235 0x234222ac8531856 0x4201445d80ce)) (q (w 0x118600b87e08807 0x248a19ac3350c59 0x11ae4c883d30b22 0x9ea24ac59d1085) (w 0x2262254c60b0432 0x21ac43144b9972e 0x1740e444bd8012 0x137202ecb030366))) (q (q (w 0x163c6454307860e 0x4bc28988a48983 0x13260e68978898f 0x2f9a26ec6110e39) (w 0x23456a44e98b2a 0x35c16b892c89e3 0x10c50e40d381a6 0x6060c08bbc8087)) (q (w 0x31a216bc3230fa1 0x11e410d44ff8f92 0x14161dc87208437 0x143659989db1905) (w 0x312a053c2ab014d 0xecc3c3450f8186 0x1e945d087a28a23 0x85c0bd88008a53)))) (q (q (q (w 0xd24294450f8a1e 0x30c43d745298a8e 0x12c039452d8e5e 0x185c06a404b8006) (w 0x30ec1ef824c81ab 0x4cc548857513a2 0x311457543df825e 0x153e19383168a87)) (q (w 0x56e0ad88b90269 0x6ee317864d0375 0xee42aec0ab0721 0x16ce28782268b63) (w 0x175410f819102b5 0x166411182290592 0x27cc3c4415b83b6 0x1e3c3c687870f26))) (q (q (w 0x1e3410d87928593 0x245210dc0010f1e 0x21dc60945b58266 0xedc23245c7885e) (w 0x164c2d982208bdb 0x130e2c784c28443 0x30a22d9c5911095 0x17f609085f7978e)) (q (w 0x181603380c30241 0x1aac3f7461181f6 0xdf62378aff06fa 0x1b3a31fc4f10241) (w 0x172c60a46418ae6 0x6062ec81808c9b 0x255a32dc5d91199 0xa842bc46698bb6))))) (q (q (q (q (w 0x154e21a85528af3 0x2c2a321c0050c85 0x167c060417782ee 0x12e62ce84b88183) (w 0xcf217fc61305fd 0x185c092433d8c32 0x112e307844a824b 0x242a336c5cf1031)) (q (w 0x176c07846778b26 0x11e023867481e3 0x2802025c12f0095 0x172c50546758016) (w 0x19f62c7891c8cf7 0x25ca344c60f0d39 0x183c352468d8c26 0xaee05c82ba8c1f))) (q (q (w 0x86a348c0f713e1 0x4414421b8016 0x4962d181248d27 0x19d230ac61515bd) (w 0x4cc33e46758002 0x3f607e8ba68cfb 0x201a15ac6190569 0x172c06746198b96)) (q (w 0x1a460328690819f 0x22aa349c00b0d25 0xf7e407895d07be 0x35234bc0ed0235) (w 0xa1409a40d5876e 0x296415b87ec8d33 0x15362a683a08d3b 0xb22e3c3530b8d)))) (q (q (q (w 0x2b844a946a585ba 0x1734531832f06ea 0xfe4389432f95fe 0x306a355c7e1194e) (w 0x15b44a346b5872a 0x14a43dc456d8fc2 0x14c2294c2c31182 0x142408485371946)) (q (w 0x8c1d34109974a 0x17e215bc2b70956 0x5644cb43a7956a 0x142645e87a882b3) (w 0x1e42084c1090cf5 0x1e343ca873b05ae 0x67c4d142d78f16 0x52c465419f98be))) (q (q (w 0xf601e87888d6f 0x105235dc2ab0719 0x8e2208c411173a 0x8e61e183cb046e) (w 0xf0e27381a307ed 0xf2e1bd87c91619 0x1e42093c1270f15 0x70c29c43f78646)) (q (w 0xe9432e840e89cf 0x291c1ad898305e2 0xc4c17e82ea8a73 0x1760bf805c85fb) (w 0x8cc05780ad117d 0xe36152838c8cbb 0xcde21f83370a19 0x1802286c0a30ff1))))))) (q (q (q (q (q (q (w 0x17c44b046bd9626 0x7343f145318a62 0x281406883928be3 0x14bc26540d18692) (w 0x10e461242d185a2 0x11ca265c46f087a 0xb4609784cb05a2 0x66c265cbb50f25)) (q (w 0x44b846c7832e 0x1a543a3874e8d93 0x11042ef845b12e2 0x16fa00bc001002e) (w 0x11ba34ac5fb0c16 0x17bc50a4017802e 0x65c0cd846f0d2a 0x5e00b86c68bdf))) (q (q (w 0x16d2168c2d10bdd 0x65c0cd8bb5031e 0x1e1c00b82d10eea 0x2a8c5638830802f) (w 0x65c0cd8bb5002e 0x5e237842f0872 0x182c2cb85870bf5 0x20c42178aa085a3)) (q (w 0x11bc21c801705a2 0x74099819b032e 0xc6200bc46f085e 0xc52168c71b0cfe) (w 0x15cc49d443985ca 0x1a561f284c08bdf 0x31600080c5073d 0x198448087f11711)))) (q (q (q (w 0x70c624439f9182 0x1c6c47884d68d8f 0x43c4878f05ca 0x4cc50a82108d97) (w 0x6aa366c2890b9e 0x65413a860d0432 0x173c14486cd0336 0x1d0c23942198b16)) (q (w 0x1e45ec42759842 0x2b9444189ae8d9b 0x145f946cf8692 0x303420d872a8da3) (w 0x2a2a369c9470fc2 0x2b641c746d78a7a 0x135a1c7c83d0c9e 0x123a17dc2fb0602))) (q (q (w 0x25720a8c15702a2 0x16020abc80f061a 0xc0662f885d0bde 0xc3623f85d105a5) (w 0x123e2c68c9b0b85 0x135e39d888f0f15 0x67c62f89690521 0xedc3f0457b8af6)) (q (w 0x17be59984708b03 0x2f4c5d880b11659 0x1952327cb4f164a 0x1ba63ba885f10d6) (w 0x2c0008be105a1 0x1bde11f813485a3 0xb42180c19f0601 0xb463c4878f05ca))))) (q (q (q (q (w 0x172c2838a270cf5 0x1be630e81268cf7 0xf62e985c90079 0x4a619281290fc1) (w 0x1a1a294c52912e1 0x1c26113822902ca 0x56a389c0051455 0x24fc4e180950122)) (q (w 0x10a238cc1db0b32 0x352390c4a502ca 0x11c61b47238ac2 0x153451c404782fa) (w 0x2b144e382a3058e 0x27444d088890546 0x153625d81571506 0x9453c826f0451))) (q (q (w 0x1e43668215000a 0x23a453d40798c16 0xe1c10a8021004a 0x42a010c59d0292) (w 0x2842085c4a30736 0x21aa1cdcc0901d2 0x3fa114c229028e 0x17442ca830d11b2)) (q (w 0x69c18444a388fe 0x165c36841a780ae 0x19e633c8ba88613 0x1b360c88c8f1269) (w 0x30021cec6130739 0x11a19ac927066a 0x52c4fa40478bb2 0x1b464ea811a8c27)))) (q (q (q (w 0x1c96590862d1831 0x316c2168c6b0c59 0xaac1db8390885b 0x1cbe0d188ac8e57) (w 0x82224ec49d0c19 0x17644fb4235846a 0x1d1e24e89bc8e87 0x2b5a2aec3bd0ab9)) (q (w 0x222c067475b964e 0x91c2c98222819f 0x1d9605b8b868447 0x4923b3c4bb1879) (w 0x31ba3b4c1470292 0x14ac25340cf819e 0x1e8e06384948ed7 0x22620d3c4ad034d))) (q (q (w 0x1e9624a80bd176e 0x12543d2817f13a9 0x1e441ca854e8f4b 0xae439482c70a6a) (w 0x225c02b8063054a 0x5945af84df0362 0x7c412a899b02b2 0x29ec0888b7b1736)) (q (w 0x167400580010b46 0x33465487a50292 0x19fc0d3852682b3 0xc9c3a2871b0db2) (w 0x1e440d3c729036a 0x6ac6208255837a 0x91409a81790e02 0x400381d31636)))))) (q (q (q (q (q (w 0x1dd40a4859d0016 0x5643ca8ca90f4a 0x19dc02e86ea8573 0x79c09881330482) (w 0x16740ac87950572 0x17665487a50292 0x1e4444c81bd034d 0x74c6208ca1026a)) (q (w 0x1e943ba800b0002 0x5662ce8ca90f32 0x5240ac80b714f1 0x1674654805d0e76) (w 0x7c41218b3482b3 0x1cec0ac89050356 0x1763d2814900ba 0x6ac36f81650dcd))) (q (q (w 0x5660a4859d120a 0x328409a819b10f1 0x11fc0ea815902c6 0x5663d2814909d2) (w 0x1e9409a81d3176d 0x58c0df825482c7 0x1dd400580011132 0x167465481590f32)) (q (w 0x74c31a8a7882c7 0x1e640b1817f1942 0x1e9465481490b3a 0x1394506416382b2) (w 0x7c40bc81351336 0x1740b189050356 0x1760a487a502b2 0xc5a0acc7050f11)))) (q (q (q (w 0x1c8438d867f155a 0xa940a4800b0002 0x12142ce8057070e 0x2f220b1c90500ba) (w 0x167410a831910ce 0xa9402e878f0292 0x16f438d867f070e 0x1a7c005800102c6)) (q (w 0x12142ce8b9700ae 0x30b4004890500ba 0x16740d28041172e 0x58e02e84850292) (w 0x1140b2c7ff0429 0x16740b188cb0006 0x58e02e84850292 0x1c245ee81451165))) (q (q (w 0x9bc132826d0d0e 0x5242ce816302ea 0x58e02e84850d3e 0x176c1de81590f2d) (w 0x2f743ca873b1372 0x90411f8787011a 0x2f0c497800918fa 0x24e20acc22b02f6)) (q (w 0x2ce0c180090166 0x564059804102c9 0x125446280251336 0x12141c382a502c6) (w 0x16740a4879300ba 0x328458189d482cb 0x266c24a81490482 0x1742428163118a))))) (q (q (q (q (w 0x2cc022816482f3 0x944cd815902f2 0x16740b18495118a 0xe1c15287930292) (w 0x2262059c05d090a 0x12e44e980b300ca 0x566059805d090a 0x1e4439486790a9d)) (q (w 0x7c409a8c41037a 0x6d40ac8b87092a 0x22640d5832100ae 0xe1c25682a50166) (w 0x167400084850d3e 0xe4202ec05d0292 0x16e402e40b3899e 0x58e2ce814902b3))) (q (q (w 0x5140af85511189 0x63c02e859d0392 0x5240b181b11132 0x125427689d4828b) (w 0x5140e1813503aa 0x58c44c81b1031e 0x1bda0a2c05d0292 0x7543d1415f82be)) (q (w 0x6f40e0813500ba 0x1a3c0594163828a 0x1e1c1de871d0fd2 0x90439d879502c6) (w 0x2314051822b02be 0x70409a81d5092a 0x1740058001037a 0x5640d8405d828a)))) (q (q (q (w 0x1762ce805d0292 0x1faa059c0df0e9d 0xd6c41d41458016 0xa0438741598f26) (w 0x58e2b182b282bf 0x18b20b2c3950dc5 0x25b419f41799066 0x63e18585910b0a)) (q (w 0x141c52e884f07d9 0x173c3a9419b8b96 0x1e4a075c0eb0516 0x163c25241a78ee2) (w 0xaac192884683a7 0x7c630b846883ab 0xd2439f83bd0f4d 0x133211fc3910726))) (q (q (w 0x10fa121c7410156 0x249a12ac43b0ca2 0xaf2132c2bd11c2 0xf72136c42f065e) (w 0xa2e59082bd1062 0x1e4a15cc5d50f25 0xa641d2430b966e 0xc66217840e8533)) (q (w 0xe7a190c55f0f25 0x2b943c3432f882e 0x1e4a19fc3ad07a6 0x2c7c45b435b92ea) (w 0xe1e0be85d91672 0x29ba1c9c85b1009 0x1e4a07ec5db01fa 0xc243c9439595ba)))))))) (q (q (q (q (q (q (q (w 0x1e3c0b187908613 0xd543ba41638f2e 0x96e000825a873f 0xc521ddc3bb0f21) (w 0x6fc12b42ad855a 0xf76000850c84af 0x1e4a0f3c53d03cd 0x174c3c943ed8b32)) (q (w 0x10ee2cb8792881f 0x1e4a23fc58d0f25 0x155c3c944958aee 0x13362aa87928973) (w 0x1e4a267c5590f25 0x14f42c144df8ba2 0x13a629e858689cb 0xd9a242c53d0909))) (q (q (w 0x423443678a7a 0x1196000846488d3 0x1e4a276c5c90f25 0x42d6450d8ae6) (w 0x153e00085ae8a6b 0x16aa2a8c0010b51 0xd643c945558002 0xd8629e836086b3)) (q (w 0x14821b2c53d06c9 0x42f545218002 0x148e00085228aaf 0x119a2acc0010bcd) (w 0x42f444678002 0x15ce29e85dc8abf 0x16822bbc5950f25 0x76c3c945838a7a)))) (q (q (q (w 0x78e29e81e283b7 0x149a2bac5750f25 0x247c3c945278002 0x120e29e84828b0b) (w 0x24c22c3c53d11dd 0x162c3c9458d8a7a 0x165600087f88b17 0x1e4a2cbc0011291)) (q (w 0x15e43c9459992ca 0x168629e8a348af3 0x1f722d4c9ed0f25 0x430445ab8002) (w 0x16be000871a8b5b 0x25fa2dcc9e50f25 0x262c3c945bd8002 0x174641d87928b93))) (q (q (w 0x29a22e9c53d0ff9 0x14f417645d58a7a 0x1776000874485db 0x1e4a2f3c6a10f25) (w 0x14f453c45e99706 0x182629e8b848bd7 0x2a1a30bc53d1531 0x14f44eb46358a7a)) (q (w 0x19e60008a1e8cef 0x2ea234fc0010fcd 0x2f8c3c946a18002 0x1b9e53a87928dc7) (w 0x1e4a37bc73d0f25 0x1c2c3c947018f9e 0x1c2600087628e0b 0x1e4a29fc53d0a7d))))) (q (q (q (q (w 0x1c443c9470b8f76 0x1c6e00088c88e23 0x21fa108c53d0421 0x4475471d8a7a) (w 0x1cf600087da8e43 0x1e4a3a2ca530f25 0x14f462946f38de6 0x1dc600089ce8ec7)) (q (w 0x27fa3ccc7fb0f25 0x428047a38002 0x1e960008a448a03 0x2a5a153c001054d) (w 0x419447af8002 0x27629e809c8653 0x1fa23d8c9eb0f25 0x459747b98002))) (q (q (w 0x1f0e29e882a8f77 0x55233ac53d0ce9 0x7743c941558002 0x154e29e855283bb) (w 0x230a3e6c53d12d5 0xb4c3c947cf8a7a 0x7600e879285a7 0x1e4a3e8c82d0f25)) (q (w 0x14f4077454b8a96 0x19f629e867c81df 0x7a1b6c53d06d9 0x87c3c9401f8002) (w 0x53e29e814e843f 0x1e4a14ac2950f25 0xc443c946418c82 0x28629e80a08623)))) (q (q (q (w 0x13222c4c53d0b11 0x418344c98002 0xb2e00082ca860f 0xf8a230c00108c1) (w 0x42f643e38002 0xff600083fc8bdb 0xb221efc3df0f25 0x14f410d42c98a7a)) (q (w 0x150e2a187928437 0x1e4a355c0010d55 0x14f452d415b82b6 0xdf629e837c8faf) (w 0xb0a2b6c0010ad9 0x435a42c38002 0x16d629e85b48d6b 0x1e4a208c53d0821))) (q (q (w 0x4369419f833e 0x31629e80c48da7 0x2a8a29cc5390f25 0xc343c947d98a7a) (w 0x128e2518792861b 0x1e4a3a1c53d0e85 0x1c5c3c9403d807a 0x14f400085288e2f)) (q (w 0x1c4e29e87128a53 0x1e4a010c53d0041 0x24643c943018602 0x25e29e80968fb7) (w 0x1e4a2a6c54d0f25 0x15ec3c9448f891e 0x4a600081288af7 0x1e238cc7190f25)))))) (q (q (q (q (q (w 0x42c040798a7a 0x59600081648b03 0x63a0bcc1790f25 0x40ea418f8a7a) (w 0x75629e82428003 0x35a07ec53d01f9 0x226106808f0112 0xda405d83d90531)) (q (w 0x2ee12385930b66 0x2260f5808903cd 0x1aca0f3c625086d 0x7ae3c6878908f2) (w 0x2c20f871f0809 0x90e22e8008841b 0x107c140877104c1 0x26943a7426181be))) (q (q (w 0x1a6c33082610533 0xd3c20286c90e1a 0x1e245fd877517ca 0xf663c7879706d3) (w 0x121434984bb0215 0x1dd438280a3039a 0x42e5fd80b90b36 0x20dc0858b250391)) (q (w 0xc098813307b2 0x7040de813487b3 0x1e440e1810a837b 0x1e3c5fd8be5130e) (w 0x6f43948369036a 0x42e3c7879707b2 0x1e243c884f50595 0x73440285850a9a)))) (q (q (q (w 0x10dc312820b0412 0x6c40b58049026e 0x2e40858933035e 0x1dd43cb8be50146) (w 0x1943c7859b17f6 0x1e24106874e8093 0x21b406c80f901d2 0x1263c787970092)) (q (w 0x42e0048bb70d6d 0x1d3a0d7c3250e11 0xd3c3868261159e 0x1b2433084050d36) (w 0x1e221b4cbfb0eea 0x124085836910f6 0x2fec3cb8be50f1e 0x175c1ae8ae28093))) (q (q (w 0xbfc3c5410b81ea 0x198c3ca86a912a2 0xe9416c85f1075a 0xc3404a874f039a) (w 0x42c3c4811b01ce 0x166c5fd87750f2e 0x42e45a8453116a 0x269406c88730e9d)) (q (w 0x7344dd80a310a6 0x4dc5fd87750f2e 0x1242f3810b0222 0xc0328b4a8093) (w 0x42c45a811e8217 0x16f43a742d98092 0x21ec17fcacf0f12 0x1b24386869b0cc2))))) (q (q (q (q (w 0x2edc38b834f080a 0x1dd43cb8be505b2 0x4ec1e342d997f6 0x9742b4815101b6) (w 0x11e44d387af0416 0x1e242f481cd0436 0x1e3c3c6828104c2 0x1a6c1a7870d0902)) (q (w 0x19842d786b9080a 0x2f9421b86250d92 0x2fc01882990eea 0x2fec06dc0a3116a) (w 0x22bc3058b948533 0x484436800906ba 0x1ebc2f4430d97ea 0x1e2418680d901ea))) (q (q (w 0x125c3a7828104c2 0x1c3434d86610532 0x12041a784050d92 0x2f9402482d90f1e) (w 0xa665fd87750f2e 0x2edc41b82ff0611 0x1dd408d811f00ce 0x198406d82d997f6)) (q (w 0x1014364870d0d36 0x36e5fd8be5069e 0x1c3434d866105b1 0x22d41a784050d92) (w 0x2fec5f280db0216 0x48c1ea873a81b7 0x2543a78127074a 0x18c5db8729159e)))) (q (q (q (w 0x128a16cc11b023e 0x1ca40e283550f5e 0x1d3c06c81230502 0x214c49980f90e76) (w 0xb6445a80b9134a 0x1dd414c80db0b36 0x2d6a06dcbfb0f2e 0x21b400441e783ce)) (q (w 0x1e216ccbf50533 0x1e8426c40798292 0xbfe2d788f10596 0xbfa186c8b10305) (w 0xbfe0b584f30016 0x1e321b4c66b17c9 0x16bc47884d908f2 0x1034150836506d2))) (q (q (w 0x255428d8007008a 0xbfc2ed85cd0306 0x654270816b09e6 0x53c4c6404589c6) (w 0x1143c742ff8c16 0x24bc03c404589c2 0x68c3b340798292 0x12920d1c60b1406)) (q (w 0x153a1b2c60b0e5e 0x6a43ca8215065a 0x22c04281210c16 0x9bc128880503fe) (w 0x9c4135860b0dbe 0x2f1c0d48214810b 0x10dc3e5808517f6 0x1e40d182a109ca))))))) (q (q (q (q (w 0x1b7c00484ad04de 0x12fc5e5860b0a56 0x145c022848506ca 0x22c40c185cf0a36) (w 0x1e40b4819509c2 0x114458818304de 0xc32022c19509c2 0x138402282b9032a)) (q (w 0x1e62e68788808b 0x2163b081cd0435 0xfa2045cc2b0891 0x37c00f4169887a) (w 0x7fe212815e832b 0x27e151830f013d 0xdfc065807100a5 0x46c04f82a1079a))) (q (q (w 0x10c43728471023a 0x101c572405381da 0x50c0e08b3e80e3 0x7061c284e88197) (w 0x946076840f1021 0x1c22135c67f0b5d 0x84a137c77b17d2 0x9c642282138a26)) (q (w 0x14ea150c6fb10ad 0x65c50b84c5160a 0x67c28684cb086a 0x173428982a108fe) (w 0x144c0df853a861b 0xce4558430f898a 0x151c06c8412865b 0xc143ba81cd0f5e)))) (q (q (w 0x10dc129856114e6 0x9f42628a170016 0xc3428185130bfe 0x14cc2e68271074e) (w 0x144c13885ff032e 0xc1642b82718b9a 0xce629981910935 0x14fc18281970a26)) (q (w 0x9c618685cd04e2 0x7343c187770b55 0x2c06b80a30b2a 0x4bc1008133049e) (w 0x195c34783b281af 0x1dd43cd81df134e 0x35e100878701ae 0x127c5cf0a05)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31133418919791599013773329),(5,63),(6,15090940898555117887506),(10,9187564043226314358984),(11,9335065929974877135021),(12,62871522110316104501043340),(13,9335178533709792256157),(14,121510666362994),(15,4243165518152533000218),(16,1040455773099319411),(19,76473745654651475627057297),(20,1121531562246471833),(22,183632468197446),(28,71333560143779537324466315),(30,137996360491101),(33,119860794843279),(34,16846266539),(35,1135039063265132731),(36,9298199462873250848800),(37,6494033120253912924299),(39,9334975834338937225364),(41,8302021240796919079064),(44,1504258905759424519),(46,1892535),(47,118209782104209),(48,127005405356167),(53,132506990543021),(56,4243161012903638188054),(57,53198934853679317580349574),(60,16980598874),(61,11409891470),(64,12765664863547799822362),(66,8634112154473709068347),(68,5132066189152294008878099034480755),(69,86321931567238),(73,139103322177693),(75,950359589014364275),(78,74962477717691392217759859),(79,66498742439654141279289496),(80,296761785104262134830914751935056557793395),(83,12618090917005437362198),(89,85768014356507),(93,1121514517198987417),(96,972895731307700371),(98,8634058074442594500634),(101,15503532177),(103,1139543212648005808),(104,103367400738063147178860569),(105,8154379716068944035988),(106,36574286124867380379582496),(107,2765597333844402845921596794891854631173292087),(109,138552894996535),(113,9335106464570815430860),(117,16980074653),(119,9076635854412245426291),(120,8080516178031825715357),(126,579422134970230590950306078835),(132,76473782548158868056916148),(133,129208052793483),(136,15771943051),(138,16174686224),(139,86321730297995),(146,1035928528602734689),(147,123155772473377),(148,436897546527514641),(150,222104838832168),(159,1324114368224616471),(162,544999334170386520),(166,1121530462130856089),(167,616563660842500528296580153459),(168,1612345298024603689),(170,9150666050926625734753),(171,1121528813870227632),(172,6369285755798545470506022677741627),(173,842273745968218226),(174,15637749902),(175,37783396492987538264776733),(177,76171182126785859567468604),(178,481935193276989502),(179,128103306305670),(180,9335169515515220246733),(184,75264709168099698637725906),(185,3910943954999190028298),(187,16174653579),(188,8302030249097900466290),(192,129205234262155),(198,1414190210337841178),(199,616566683415326501548720259187),(201,435807186179695350994978324614),(202,34760011924705550338056221),(205,76473708761182572614697112),(206,1135030266030686301),(207,1139547609687761010),(209,623997649082576521405788864683),(211,1017933926738837618),(215,436899745550827537),(221,504431748856512552),(222,12081045649),(224,1117027409843101811),(233,1121523866068074662),(234,56829040619362911808916063675453464631),(236,119857237205085),(237,102816619585650),(238,9224389968580343652466),(239,100065759387671),(241,837769598330101875),(242,139103321661585),(243,4243030392569445408806),(245,13356478657134496407594),(248,12987052816778656350240),(255,37783396492990287043846173),(257,1139548160852975789),(262,563008783400542234),(264,76473708738638733941047411),(265,139104395796653),(266,9076838540038198575238),(268,139100771770541),(269,1053968764427460658),(271,842273747041992818),(272,1121499123901980838),(273,1121496924475826326),(274,34759827421229969580310534),(276,9076640358012678267030),(282,93696215411453014768295958),(284,4464512927989814886425),(285,123155504037921),(286,4427475311459307946008),(287,846825948315481241548315213846),(289,14429601930),(293,9076843046387410714833),(295,1139543211641364653),(296,123709756252274),(297,3449203),(298,1121528813467705501),(299,132506923147430),(300,4612194984015327617083),(301,508963937866727472),(302,1414163272303001642),(303,1414163272303001626),(304,940939013525403961419945697309),(305,1414162721943142426),(306,139104395993303),(309,2744382),(310,139104395993307),(311,554663030919910761391278473248),(312,1139543211574140983),(314,1117024664621424808),(321,103916399558813),(325,139104395993241),(329,129204227285134),(330,76473745587107379573063794),(331,76171550850030591093735578),(332,84672462864518),(333,220457719136328),(336,1139547061341233266),(339,436896997509955606),(342,826971452515142071625730637838),(343,1932092074401251350),(344,100957333674372041076719688),(345,4612208498113751007292),(346,508960090112901152),(347,74357461319994025528934535),(348,16845856882),(349,7969961829224554897542),(350,139104395993304),(352,891425031574052344718489354278),(353,522480784197009458),(356,111834272426527470155358258),(357,486447589735514154),(360,1053968771273375758),(361,9224480046618325966962),(363,74962256289213459215089696),(364,118207835979922),(365,9335151512112028033195),(369,110016824868412173400244235),(373,826975986097646090927729082438),(374,8670983144970533838963),(375,8302021236950171861131),(377,16980582514),(378,121510666264714),(379,132506251927705),(380,132503232192684),(381,1630361895557537869),(382,826975986208353579167042306118),(383,5091501374177411776940705987494003),(384,9335174032858944307314),(387,481939041164967978),(388,1035946121862733938),(389,15503679602),(391,9335174030109359808685),(392,9335174030110500823154),(393,183623811153990),(394,183623811153934),(395,183623811121166),(396,9335178524913632428186),(398,1794231),(400,9224480046622017208434),(404,2515318406800869481697668424515616),(406,8892393620596902437009),(407,69291141348923243439236532818806235162),(410,1085491219953017036),(411,136904298438801),(412,75566756119534369760477357),(414,1585329197751664672),(415,103372345069028722682322966),(417,3357699280217485934598),(419,139103322177681),(421,1121530463204991160),(423,3383358),(424,846853145309220565352855535686),(426,9298240005717674393659),(428,120410819158130),(429,16712032370),(431,1187863),(432,981902380739747955),(435,981901281160478835),(437,76473782584190414391574709),(438,76473782579687363916177523),(441,9335137995815923720368),(446,76473782566167768605614195),(448,1035927981665894568),(451,129205166882958),(454,1540340479873966162),(455,8376924879037196996799359030321174),(456,1540279456911376406),(457,1116995524140097593),(458,842266599142613106),(459,119861331779735),(460,1794201),(461,12282208402),(462,4612122917624391122976),(463,9298240005717674639516),(469,1558330690402746459),(477,13208949747138566045766),(480,1837521980254421017),(481,5010337073743604459551406974918798),(485,1085495068377948360),(487,1837521980254511180),(494,680077632351952946),(495,5111783787106199814651092227203186),(497,3948067152569081397310),(499,136903761952921),(502,16577388658),(504,436899747295903776),(507,16106922065),(508,4612122911575868964893),(509,1558296054712582170),(510,396364600662540310),(512,16510574779),(513,463919145969762326),(514,3506238),(516,75264709168105197135397064),(519,16846119026),(520,75565944363699989470396531),(529,1837537373954220104),(532,74962477695182193261084838),(534,136905372737755),(537,98416626622602),(539,3440702),(540,1504261105521393678),(541,16577650802),(543,136904298856605),(547,436897547735777312),(549,113643639274792352479641625),(550,1135030815786868892),(551,12765583798204147130397),(552,12618009843415447429145),(553,1228946),(554,1261721),(555,1558304301117038618),(556,1504258906229702670),(558,1761415),(560,436897547735752736),(561,4464548965584940433470),(562,1585320401323098144),(563,1585320401323032608),(564,1585320401054597152),(565,9187514500331140153544),(573,222108463186019),(575,16712130674),(577,15436898419),(578,15705333875),(583,619045284277990188361474031730),(586,136905640812658),(590,137454457479335),(591,1499271),(592,1008923974476701785),(596,9113533846159560597658),(603,13208413748962376736809),(604,9224480056518695600242),(606,1126002723126395014),(608,1121528813870317752),(609,136904701657257),(611,9335169526511208628397),(612,517946396431958042),(613,1139547610761625714),(614,9224480056518695862386),(615,9224480056517621858418),(619,123155772538913),(621,123709555286161),(622,235303877877822),(623,16846250098),(627,136905372598441),(628,1117027411990839411),(630,16980598898),(632,1126003273486229651),(638,13577366650333038387277),(639,132505983983792),(640,7707625169460437423097580949741640),(642,5608458770086332391440),(644,1135035763588563019),(645,9076834030386962022483),(646,139104933027954),(647,102816619585687),(648,12618554848791562485782),(650,9187564032779745624237),(652,76473561182725831608721580),(656,1657386792527921232),(657,1657386792527921200),(658,1558374128561045530),(659,1657386792259289136),(660,579425459663488706752232800306),(662,131956428898385),(664,9261351021170822717648),(666,1693419988130136120),(668,619044377251557064116337827954),(671,76473782579687361432887411),(673,9187564043226246914162),(677,118761685409906),(679,1693419987324829752),(680,1693419988130267224),(681,9335169526510470668403),(682,1693419988130267192),(683,1711436585126035516),(684,1711436585663037500),(685,1085495618402189489),(686,12618117929805699014681),(687,1711436585662906428),(694,76168082668444313947979808),(695,10537287814),(697,9298289545313575714931),(698,136905641074802),(699,16577781874),(700,9335133493865563725938),(701,76473745587108477003858034),(704,4464548962835691454496),(705,9150697576126098096243),(707,1117027412326383731),(708,1135041810433212531),(709,12550856818),(710,76171514222283411542409331),(714,279253966913945622),(715,4464503913093844582425),(716,1139540463198052466),(720,74356981659611562849648755),(724,9187564043226247241842),(726,3539006),(727,3473470),(728,12618009843414642122777),(730,9334894774494520754291),(732,101167351881842),(734,940939013525403965817992208413),(739,76473450434699150415782092),(740,16779108466),(744,6369285755798545470503273898672187),(745,9298280544710786883699),(746,9076779987195393548403),(750,3383355),(754,132506989699153),(755,15772475506),(756,68312389450507019835555954),(757,74355800919345115539062899),(758,12987052816778924843040),(759,123709018407069),(760,37783396492986988307603485),(763,842257253092409482),(766,842257802982441098),(769,128658296430691),(770,12282183815),(771,1013431426757615773),(772,9224214310050988122227),(775,309521584070576447957808676896),(776,120409074098311),(777,15503540359),(778,4464621029226359275576),(779,1135041810500395123),(780,76473708761182573486997692),(781,213856219643910),(782,14698127502),(783,222652312666118),(784,213308745809960),(785,224853617901608),(786,3449143),(787,3481969),(788,2810167),(789,3547451),(790,123709890977992),(791,216057524879400),(793,3186971),(794,76171514222283411877986419),(796,218256548134952),(797,220455571390504),(798,3187015),(799,9224218816399394627726),(800,1139547610090717298),(801,1035948325248360595),(803,3350823),(804,136904970035415),(805,120409074057386),(806,1139544862318485692),(807,16174489745),(808,132506252378321),(809,1794187),(810,10335953035),(812,3547447),(813,129207784521915),(814,299607785746815195682787483658),(815,15101264077),(816,3416379),(818,14020088512500852293692),(819,76171219011303095710089382),(820,120409141239986),(822,9261387053816064991401),(823,222656742391880),(824,4612122917624927993888),(825,224306009833544),(826,1053968764359983142),(827,134705007009907),(828,481935193276923918),(829,9335137998015014084826),(830,75264524642086874934255731),(831,3481935),(832,3514703),(833,131955691233424),(834,186372858675272),(835,842273747646120104),(836,309521584070549423609117614102),(837,3449175),(838,4612122915973915475997),(839,3514711),(840,137451504304267),(841,1116992773346967574),(842,9187564043226247004313),(843,14698127510),(844,1139514622124327080),(845,3514715),(846,74962477695182193261469831),(847,4243233078742872473638),(848,1657386792259026961),(850,183632469254214),(852,3514721),(853,623986463087249792682428973088),(856,3911169165215450349574),(858,4169428079252894523406),(860,3481959),(861,1540287703315832914),(862,626472924403067043765989015740),(864,12322906983029065572432),(866,3416427),(867,1139543212648358057),(868,3407934),(869,1053962166820683838),(870,75264524651096823370743981),(871,284754017687192385712879280150),(872,12282183818),(873,65892213201719965962977312),(875,76171514222288359344644211),(877,139103993389271),(878,9076897086833086054514),(880,8892375597952793968813),(881,16576823367),(882,15101296841),(883,16980303986),(884,84122371407930),(885,1107986675685015690),(888,9150548930945954291766),(889,986406526230118514),(891,1139547610090455154),(892,1008926722719072289),(893,16980435058),(895,135252279746707),(896,8671014676764995158130),(897,3449191),(898,16510574706),(900,436899746759032864),(901,842274297670066290),(903,4612231017210392854588),(904,15772082290),(905,9076635854411171684467),(906,14161199251),(908,75566202636138019198263410),(909,36573843357957120254591001),(910,5132063720527541265758797457399923),(912,13872496542762007986201),(913,74051171000361621890990112),(914,132506252435609),(917,12618117938603604238358),(923,13872496542763753201720),(926,32989308665882),(929,71031328720404376762794099),(930,14698602610),(931,9224457533573091926183),(932,1117015863091470423),(936,14698029195),(937,137451571470490),(938,1126029113016426669),(941,76473561187229983072297136),(945,9335169517714377220211),(946,127005942538393),(948,100616522113121),(949,72846525428928118129041574),(950,1139531116342476954),(951,137454658740371),(960,13909362977973501091862),(972,16980041842),(973,1117015867252736089),(977,3579078221850168524829),(978,32989308600346),(983,517946946456313882),(984,15503941746),(985,114852565094406981922807837),(986,1135039063399211180),(988,544992735422562360),(989,14020088505352482938909),(992,1062963873080549393),(993,9076635854963142369395),(995,1504264404458881094),(996,14832836817),(997,3449209),(998,74356723270068946821365875),(999,609136020606783708958334959731),(1000,619038331921460193221548621938),(1001,10268852362),(1002,13624287371),(1003,75564763627946491797192819),(1004,75263676024322534730678387),(1005,986407080079573106),(1007,98416626581638),(1010,3099395317540793450536),(1014,74962477695182193261486278),(1017,4612194984016132833342),(1018,61147003124512628533347499552801423432),(1019,129205166981262),(1023,118209782169742),(1026,136351656902713),(1029,121504357154906),(1030,1139543212648366288),(1031,1121528814205984944),(1032,1126023616598876314),(1033,138548934877277),(1034,9335178533710799323338),(1037,16779108567),(1038,14429659278),(1039,14429667481),(1040,1013428123927216264),(1042,129205167079578),(1043,132506252411081),(1047,10537361542),(1050,120406926311558),(1051,14698111110),(1052,968375087236817043),(1058,139103053766856),(1060,3416445),(1062,132506654941329),(1064,213310893555784),(1065,1261707),(1067,1139547061341700269),(1068,10537345171),(1069,12550611091),(1072,16980558011),(1074,120409073827982),(1077,12550627462),(1078,10335993995),(1079,16980558043),(1083,123709622509772),(1085,14698602643),(1086,136904970133691),(1088,123709286916241),(1093,1139543212648112304),(1096,11437733490063571353655),(1097,851282596235452572),(1098,1080987619922960528),(1100,127005875323022),(1102,138001259356243),(1103,76171551088751611135533226),(1104,13208413754460270542886),(1105,74357793392920246273507478),(1108,3383667),(1110,9298244509318241452204),(1111,9224425999578197868682),(1112,1400971),(1113,11812397191),(1114,14429642890),(1116,1126002723596443802),(1117,138546586230899),(1119,1918659564040838266886),(1123,13651153631026661179442),(1125,1053944578527314058),(1131,1812127759),(1132,1126029114626760843),(1134,9799065738),(1135,8892393616199057277072),(1136,1139534415615697111),(1137,1139543212648317098),(1138,1139543212648267957),(1139,16712130787),(1144,3481963),(1146,12684992654),(1147,123709488234649),(1150,1053944578527420558),(1156,1612416766616289350),(1160,136349642858551),(1161,12282110087),(1163,9076834030390988685446),(1168,13577366650333239574576),(1169,74357424422005027328680136),(1170,85770296074299),(1171,132506252443863),(1173,135801967747161),(1179,9076843038134294716531),(1182,233104854622267),(1185,123709823754385),(1186,4612231017210124419128),(1190,4612122917624525439038),(1191,3357685765020355543046),(1192,9187586557925178097814),(1193,9224426000128558121164),(1197,13356005721448725102666),(1198,1121528813870252208),(1201,36573880323514957748928556),(1207,1657386792527921249),(1214,12013748371),(1216,139103322177736),(1217,1108004270019068039),(1219,4612194984013313998865),(1220,10336018567),(1222,9076834030941080535240),(1223,183624683593798),(1224,1121520017039089872),(1226,13208413754460270772294),(1228,1108001519159402643),(1230,13208620921142909927527),(1231,9076843046387410714824),(1232,1121530463808970968),(1234,1286283),(1235,11437499272096421175318),(1236,891425031574052344718489616454),(1237,100954382708801528535367760),(1241,1062978720112394410),(1242,12322934004627232448586),(1245,1228939),(1247,4464548965584470523936),(1252,76473782561672416254984401),(1253,76473782561672416254984396),(1254,9076847549436611190994),(1258,12282159242),(1262,995415378779332754),(1263,1108013067185733671),(1265,1228815),(1267,76171514199766513923891408),(1276,16779256039),(1281,9187586566722344992934),(1283,96768433021074),(1284,132503433453707),(1288,12282118282),(1289,37783396502006285545832488),(1290,16779255991),(1291,9335174027361318961352),(1293,139103724593335),(1297,14698004614),(1302,1108004270019068057),(1303,139103053611165),(1307,9076883578784056942790),(1309,16510705851),(1310,1121523315976626377),(1311,132506990485703),(1312,132506990485680),(1317,1085496717980950733),(1318,16510705883),(1319,1108003715900186695),(1320,1630361895557636173),(1323,85221950218374),(1326,1139543212648243401),(1330,9664471121),(1333,9298244509318174744777),(1334,1666466566462398514),(1337,1139543210836074669),(1342,1121531559494459481),(1343,1121531563520761913),(1345,136903762043084),(1346,9076843046387410739414),(1354,911198226375359819719253958727),(1358,1139539913106366621),(1359,139104932946151),(1362,16980558059),(1364,225331384385906642157557702662),(1367,16779255922),(1369,9298244509318174679241),(1372,1126030213669077197),(1382,623997044508986248546278047916),(1383,14429692051),(1385,1085497266528428177),(1389,1108012515215065193),(1392,1139543212648243404),(1395,990895282651816076),(1397,1121528813870252205),(1398,13355924648406880313355),(1399,12282208403),(1400,88860217178770492046499846),(1401,9076626847213997572243),(1403,10268844167),(1404,1585329197751697440),(1407,139103322202320),(1412,132503433461929),(1422,12282175630),(1423,129205167005838),(1426,1261713),(1433,123709890822301),(1436,1126002723327918234),(1440,1139548159443640499),(1441,129205234262170),(1443,120406792102030),(1444,1035927981263011974),(1447,1228945),(1448,1053944579198648486),(1449,1108013067185963177),(1451,9076883580981872033963),(1452,12550643854),(1453,11437499272096421175334),(1454,1058470171877269642),(1460,1126003273486385299),(1465,1117025214578606253),(1467,9335178533706839466141),(1468,1135011021960126620),(1476,111829918476942290041921591),(1477,1126029110868287563),(1480,1108013615867830422),(1482,9076834030390988685455),(1489,1121528814205796553),(1493,9298140851200600817696),(1494,123159598211216),(1495,1228935),(1496,1253511),(1497,14698094739),(1499,1196175),(1500,56826413423925238221193362),(1501,102815814008966),(1510,1130540410768654489),(1511,12282183833),(1513,16174629009),(1514,132502762340498),(1515,74355800923858063028699251),(1517,1842038771873669164),(1519,10268893327),(1520,15436791879),(1525,1139543212648366256),(1528,123617277286611945135743031),(1530,14429667463),(1531,1139543210835968173),(1533,1761467),(1537,56826413423925238221193367),(1539,86321461862534),(1541,9113745542284175786150),(1545,1085491220020134100),(1550,9076838540038198575247),(1555,9335151509361906786461),(1557,10268893322),(1559,990912328102002771),(1564,137454658740367),(1565,1121530463808970936),(1571,123709555376273),(1573,842273747645841542),(1575,1085497267669598384),(1578,12322934004627232448526),(1579,921139219441970303187357696050),(1580,79171347030041),(1581,136905372737756),(1585,1139547611097473245),(1587,1121528813869506649),(1590,950361788171845811),(1591,1139543212648169648),(1594,9335178533710866120880),(1596,139104932946103),(1602,136904298954897),(1604,13651113095329869389874),(1606,3288653839),(1607,1121528813870096557),(1609,102815948218510),(1612,111829881506892948957519927),(1614,1824007880823758854),(1616,98967926169768),(1619,9298122867041077305433),(1624,12550520966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35e15e827101ad 0x309c093833315a5 0x144c09984e90546 0xc365e98126860b) (w 0xe0c1c282db184e 0x144c06b8213060a 0x18c0c940d7857a 0x2dcc3278bd300c2)) (q (w 0x4bc6138127038e 0x35c2b082bd0a26 0x14c430040618426 0xa3c16a82cf0a7e) (w 0x4cc2c38513184e 0x14ec0cb853e81af 0x5a415182d50a62 0x5a628987c906f6))) (q (q (w 0x65c29984ad0f71 0x161c3ca81690c02 0x144c0998061075a 0xa2410840618016) (w 0x12640d641698266 0x2fac26384eb0086 0x65c0c8875514e6 0x9c403085cb0a7e)) (q (w 0xc32021c51302d2 0xa82030c28f0322 0x144c63a40438086 0x994030419189da) (w 0x64e132804280c3 0x110c5178a3f0b41 0x18040e08112835b 0x49c55280d7035a)))) (q (q (q (w 0x1b9c09981c70332 0xe402541138a26 0x4cc15d80bf0012 0xadc5d68039825e) (w 0x18042c38379013a 0xe41d2404b8266 0x13fc1bb8127056e 0x1214182804b0886)) (q (w 0x2fdc2e58a41098e 0x144c373853f0226 0x182c29f843a8073 0x1840c980390097) (w 0xe2021c2710086 0x1b3a01cc04b04ca 0x1ba4095819103b2 0x33403481c7022e))) (q (q (w 0x186074811a8097 0x1843c4804b024d 0xedc31c865d0c6e 0xc43ca8233045e) (w 0x1e1c48881850012 0x10c3c582710072 0x10c32789108063 0x13c069810c8073)) (q (w 0xe4093809b01ce 0xe602189110456 0xc40218bb11221 0x5dc00440318072) (w 0x244401880b50162 0x10c488828b0086 0xe632781268063 0x10c488828f0516))))) (q (q (q (q (w 0x1b3429940318062 0x316a021c1970a26 0x804021404b98c6 0x193c26b40438062) (w 0x1314196404f824e 0x1f4a013c513004e 0x1a6573810f01d2 0x9c22281bf11bd)) (q (w 0x26e0188513009e 0x2140348199101d 0x26c3008a9d0ac2 0x80462c87750e76) (w 0x9c07585130996 0x1e2c0188043009e 0x304a013c0310096 0x18042be86510d7a))) (q (q (w 0xc614785130882 0x15f42db81bf0dc1 0xbfa021c5130c02 0x1df2025c60b0baa) (w 0x7343bf877907c6 0xc6c02587870a52 0x1a60df880e8097 0x10c034804b00d5)) (q (w 0x6c54e85610afa 0x132c005824f0c02 0x6e138828f0a26 0x10e00d830f145d) (w 0x1b0415287d90f0d 0x1e7c3d687ab02ca 0x19ec2d787090cfe 0xa3c28984cb0906)))) (q (q (q (w 0xc6c0348443082e 0x144c01382710086 0x10e00d80310016 0x10dc1f8868b03a9) (w 0xeb454183e70f0e 0x6c20b84450086 0x144c265800b0062 0x6e147802704e2)) (q (w 0xa3c29f85cb01ad 0x28fc51b40318036 0x172c2428a2f0087 0x6c147853f0c16) (w 0x28b4488404b8a26 0x28c0e6800b0b2a 0x1542035c3a50eea 0x1aa41db81f10bca))) (q (q (w 0x26e45486fd0dda 0x2e2404d80930f15 0xc40b480270eea 0x12c300801b0ac2) (w 0x9c43c48513051e 0x26c03587868137 0xc429f860b02d2 0x6c09984e906f2)) (q (w 0x144c147804b0c02 0x165415d891080d7 0x2c1d289830146 0x2761a482c28137) (w 0x1e0c0e6809b0f0e 0x13a41bc806b0f4e 0x10c02586010ac2 0x144c0b482710266)))))) (q (q (q (q (q (w 0x2c2e584850c16 0xc400d828f0a7e 0x2dda00dc01b10ae 0x6e00d84ed037e) (w 0x12ac15281650f11 0xf7408d4031826e 0x4dc0f340438016 0x98c0b581bf0356)) (q (w 0x734005804301b2 0x1984364404389da 0x804402800b0086 0x1c6c13287868087) (w 0xc6c256826f0062 0x6fc26385370a66 0x1214305800b0a26 0x6c27685cb0f1e))) (q (q (w 0x1ce43c18271004e 0x1dd2018c5cf0086 0x1e8c3c540438b9e 0x9c43c4874f0516) (w 0x10c018801b004e 0x144c0df85370636 0x10e2e5878e8063 0x2c2d788f103d5)) (q (w 0x9c4097838102d6 0x804276803100d2 0xc60df85130086 0x10e01882030ee9) (w 0x238c2fd85610109 0x13243d7816b04fa 0x144c100878901be 0x10c24182710062)))) (q (q (q (w 0x1e22021c01b0e9e 0x144c034404b8166 0x14fc0cb833880d3 0xc4289804300d2) (w 0x1a61d6848e8087 0x9c400581d90e11 0x14dc18d801b004e 0x6e0df878b0a26)) (q (w 0x215a013c311033d 0x10c00d802706e6 0x65c6274027837e 0x166401880270bfe) (w 0x6e021801b0a26 0x9e103813f0409 0x1bca018c3b70c29 0x17a40d382d3011e))) (q (q (w 0x1202021c43b081e 0x7bc2b8406b8b92 0x73c07085470e7a 0x26945678008811f) (w 0x57409a409b88ba 0x34e1ba83608167 0x65206bc1f303c5 0x1d0439f87390836)) (q (w 0x3dc30440e18e6a 0x4d40a58bd481cf 0x1fdc24240eb800a 0x43e282872c821b) (w 0x13044d081f90269 0x1e2a089c1c3037e 0x45e3c4834908a2 0x18fa095c6130011))))) (q (q (q (q (w 0x4fe0798b690352 0x173c07380090d32 0x5a650d81430296 0x39c07987df1049) (w 0x5f430980090b9e 0x61650d85cf01ce 0x237407987df04f5 0x19c2e780e7034a)) (q (w 0x13cc18d87c08323 0x1ca43c782cb0cf2 0x75c00441938f12 0xa142e782770333) (w 0x69e0338bba833f 0x6440d5816b0325 0x286c005806300ae 0x6443b780fc8323))) (q (q (w 0x3f62e7806710d6 0xef439085410719 0x201439d86931816 0x1f2c34585fd0166) (w 0x9a409084370146 0x163c2e780e7050a 0x6cc0c28a1b0016 0xbe438e40b382d2)) (q (w 0x17ec012876a8323 0x48413b81f5033e 0x3120c9c4850b9e 0x2c0c980d901f6) (w 0x19a406c80c48327 0x64c28c81f504ee 0x173c07380b30322 0x61407e81b10016)))) (q (q (q (w 0x286c3c381690b1e 0x2ce430858f0f2a 0x854305886b0ea5 0x19c0d5817d090a) (w 0x182c435827881cf 0x3cc5a140fd80ce 0x3f410a84850012 0x19403380e7034a)) (q (w 0x85451d848481cf 0x25f43eb40fd80ce 0x182c2ce886b04f6 0x155207ec06701fa) (w 0x199c3e584ad0726 0x1e5c0b184370ac6 0x1e5400581a704fa 0x121401082150b1e))) (q (q (w 0x39c07e817d034a 0x4d2073c0670166 0x19c305886b1672 0x9ca07ec1a90286) (w 0x194033886b0332 0x1c43c441698352 0x34c00480990146 0x1e1c43585c3075a)) (q (w 0x7cc325800b03f6 0x1c3a069c1f703fa 0x1e5c3c4874f083e 0x2c0698795030b) (w 0x9f414181f30c96 0x6a407e813502d2 0x19c03280e70286 0x9a409540b38166))))))) (q (q (q (q (q (q (w 0x474069c0f301ee 0x3f60b1879481cf 0x4aa019c0330cb9 0x5f43fb8181027e) (w 0x52c658413f8bb2 0x1e9c0e5866882c7 0x12b43b087b90b2a 0x1c41fe82a5094e)) (q (w 0x17dc402879b02d3 0x4fc242800b0f0e 0x9d20c0c1b302f6 0x8fc15284a70ab6) (w 0x1bc42ca81cb0cd2 0x1a2c4028169075a 0x32c20b4c787086e 0x2c0c08169016a))) (q (q (w 0x6c4098813f090a 0x4c60b1811f0146 0x47c27880250011 0x129c5a9817b0c16) (w 0x4d40a1815d00f6 0x39c09f84850262 0x945a7407b8166 0x280c10a84ab0392)) (q (w 0x1214261858f0362 0x34c59c402582c6 0x5f458f813f026a 0x2cc03d80250bb2) (w 0x5240868020804b 0x1e5a010c0b3004a 0x107c0404025924a 0x7c2f182c28103)))) (q (q (q (w 0x2ce0e683490f5e 0x1012069c0c90e25 0x16043ca40e7855e 0x943ba410d8f16) (w 0x4c623f8300804b 0xd8c14f83790811 0x782048c091072e 0x120436e413f9682)) (q (w 0xd9c00e414389be 0x58e055823482bb 0x4c20b4c2ad062d 0x2aba098c3ad082e) (w 0x50c267417b8572 0x10bc52e8c128287 0x17cc236417d853e 0x1c42b08a7e8303))) (q (q (w 0xc1a038c2c30b2a 0x646268800b0c06 0x64e5778913180d 0xe8a0ccc0c50f0d) (w 0x12342a482a50682 0x69e4a18876833f 0x6b62eb80ed1021 0x92c542863508e9)) (q (w 0x71e33d88e48383 0x76c1f689d50451 0x4c554813c8393 0x123424989a90966) (w 0x191c35786c308fa 0xb9415586730cde 0x2c135413d85be 0x15b4192810e839f))))) (q (q (q (q (w 0x7c2087c00b0d56 0x2c20241d5876e 0x78600585ac83af 0x183a0f1c3b908d1) (w 0x4220f3c4250502 0x2bcc5eb4109838e 0xaec16683a2838f 0x7a0f7c3d51042)) (q (w 0x2c104401f8016 0x7d6005820483e3 0xfc20fbc00b0415 0x2c4a641f98016) (w 0x80e005894483fb 0x165a102c00b0ce1 0x2c1a742078016 0x82e00584368413))) (q (q (w 0x16ba108c00b0d91 0x2c22342138016 0x8d600587f28453 0x1c2211fc00b0d3d) (w 0x2c387424f8016 0x9a6005898684c7 0xca2135c00b137d 0x2c30a426f8016)) (q (w 0x9d600587b884e3 0xad213bc00b0d19 0x2c5d542858016 0xa3e00584628513) (w 0xaca14fc00b0805 0x2c18342a18016 0xabe00584dc855b 0xf8a159c00b07f1)))) (q (q (q (w 0x2c35542b58016 0xaee005856c856f 0x1ad2161c00b0585 0x2c36942cb8016) (w 0x31600580c4859b 0x1b2a167c00b071d 0x2c09442d38016 0x96e005825a8253)) (q (w 0x16020b2c00b02c9 0x2c0c242d58016 0x436005810c830b 0xc20ffc00b03fd) (w 0x2c0d740318016 0x57e005815e835f 0xe72073c00b01cd 0x2c0ca42db8016))) (q (q (w 0x38600580e0832b 0x9a07ec00b01f9 0x2c05940278016 0x58e00581628167) (w 0x662038c00b00e1 0x2c04e41998016 0x2762c889508017 0xc6217cc58f1405)) (q (w 0xae438c42ff8b9a 0xc162e588148603 0x316a0aec15d13b9 0x166c34e425584aa) (w 0xc3626f8538860f 0x95a084c5cb0211 0x80402442578e8e 0x1ee5fd807a8093)))))) (q (q (q (q (q (w 0x1d82187c5cd06f9 0x2672188c7750f5e 0x164c2e281c7095a 0x9c452788a0838f) (w 0x16e438584bc862f 0xa5a18cc1db0572 0x22e44ea804116b2 0x76c15c827b02b6)) (q (w 0x3dc0e440418632 0x329c00040418082 0x1d2c05581c98f3a 0x3e428441db8f3a) (w 0x47405880090216 0x8042438bb1023e 0x73c22c831300ae 0x76c3ce82ab064a))) (q (q (w 0x219432d850883b7 0x1164189805705ba 0xc940208483039e 0x1dcc3ce82ab090e) (w 0x3e4375404183b6 0x4842c98247168e 0xb5411487c5194e 0x1e9214bc79d0a12)) (q (w 0x51c0d9831982d6 0x3e40768009004a 0x1e1409080d901ea 0x4f437a808e81eb) (w 0xebc1c4800d0536 0xf3c35c8253076a 0x84c10582d50452 0x15c07a87a905be)))) (q (q (q (w 0x1e140e784590626 0xaac19280a30082 0x1060ed87730f3a 0x15c17584d1052d) (w 0x164189898f0686 0x73c12780e708b2 0xa9c00080b7075e 0x76c3b980410392)) (q (w 0x6192879d0556 0xe2c006898f079d 0x2f4184400d815a 0x23e44f81aa8083) (w 0x2bb207ac42f11c9 0xd412f413d85d2 0x2c45a741c984ba 0x76e05180a6839f))) (q (q (w 0x151214bc3af129d 0x2a0c4d0429b8912 0x19f456642a782ae 0x106413142df8976) (w 0xd1c47081a685d3 0x1ccc091875e834f 0x1d74091873085d7 0xcb62f8874e8653)) (q (w 0x2d3a199c13703ed 0x48c3a743398172 0x14c23743438e52 0x98c19440538862) (w 0x5e4440818f05d6 0x11cc20b842b066a 0x5e639d846f0cbe 0x5e443b82ef0011))))) (q (q (q (q (w 0x14c17f887b08ba 0x9408d80b9018e 0x46c05c80c700a6 0x14e22e883705fe) (w 0x1ca20bcc45d106d 0x207c39d81230ea2 0x21ec22e874f0012 0x1b9404f85ee8247)) (q (w 0x5e4091881f0862 0x90a029c05306a6 0x2204fc9a510f6 0x49c05c811900b6) (w 0x21ec22e809f09ae 0x14e22e883700a6 0x49a04fc0250f5d 0xba08cc4d70672))) (q (q (w 0xbe03a807702c2 0x1cea03bc09b0231 0x21c0f741198686 0x46c01f80ff012a) (w 0x26c08c80b9103a 0xfe03b805308ba 0x14e01f88b5169d 0x21dc1a380db0ec1)) (q (w 0x14c003805f0662 0xba02fc077007e 0x11cc1e88877009a 0x17c02d845d11ee) (w 0x2fec03b803f00a6 0x117c0c48556807f 0x19bc2908523025a 0x1362b584fd1426)))) (q (q (q (w 0xcac14785e10a41 0x8cc1178551009a 0x9d442486d90dfa 0x1361db82110412) (w 0x15842fa855f0f7d 0x3fa029c27d082e 0x158c06a405f8162 0xd7405f83a480ef)) (q (w 0x3c008823e810f 0xd401b82ac801f 0xd60df85148023 0x1e3201bc4771211) (w 0x4dc0f840bf853e 0xc7c342835081b7 0x1a2c33f898f0842 0x82c10981f90452))) (q (q (w 0x58630f86448247 0x8a20bcc68b0a21 0xedc13741898656 0x136257804c831f) (w 0xaf20f7c2470ec9 0x90e2e5836d15c2 0x1db2131c55d0e75 0x222c151875b06f2)) (q (w 0x1992147c553019e 0x10c4217880b004a 0xa8e22d83ef082e 0xab61818a95131d) (w 0x9b418789c915fd 0x67a136c5cd085e 0x167c069419f8b4a 0x4dc115831681a7)))))))) (q (q (q (q (q (q (q (w 0x245c3e787cd1332 0x55215ec59f01a6 0xf143fa42eb81a6 0x1402177c6d9077e) (w 0xb6c10283bf078a 0xbfe104870d0832 0xc0e0b684fb09b1 0x186444984c70521)) (q (w 0x89a07ac17d01ea 0x4920bec3ed0ed2 0xdc40640c98192 0x105c18640378212) (w 0x10ec19e8af9075a 0x1cac19e87b68523 0x3240be430d876e 0xa14177826a8193))) (q (q (w 0x2e2c2ab417d8412 0x180c1dd42ef87f6 0x1254124834a861f 0x1de416d87848493) (w 0xca61208838862f 0xe92022c0450a6d 0x55c1538a830b12 0xa9e1eb86d682af)) (q (w 0xcae2c982450f85 0xcc63208c790901 0xd044e58ab90bf1 0xcd62a285490ac2) (w 0x714426870107bd 0x136c31643398976 0x2b6c13a434b88de 0xf84316434f826e)))) (q (q (q (w 0x6221a5c34b190a 0x1343c34189878a 0x29c3bc404d807e 0x1ac464c43518efa) (w 0x158c17f4353815e 0x326464e847a85ff 0xaac17e435d8166 0xed41d7832315f2)) (q (w 0xc8e1db828485fb 0x7f405780ad052d 0x1e141a8831f040a 0xd240eb868f062e) (w 0x3e4178841083fb 0x79a07cc5d7000e 0x16440b841e7876e 0xc341af852c82e3))) (q (q (w 0x75c354868f05aa 0xa14098824e852f 0x48e10281228263 0x81627a84250f75) (w 0x5c216ac5911549 0x29f42af42f18682 0x1c34212828104ee 0x31b432042778412)) (q (w 0x10c3c342818dee 0xc94159430d83c6 0xace3c287270e9a 0x155218fc48b04e9) (w 0x7342b18b5b0536 0x7e197801e8537 0x249c30388271665 0xd463f683a0865f))))) (q (q (q (q (w 0x1d221afc03f0f0d 0x234004829f016a 0x15c08e811f0146 0x1c205ac35f08b2) (w 0x21642b740718692 0x40c39e43619762 0xa941a74103820a 0xc41af817c820b)) (q (w 0x1cac0198c548063 0xd7c117818b136a 0x1b64340868f12de 0x12bc0be825b0062) (w 0x1e441fb85dd03ae 0xc63ba878d0f16 0xce5d78bb30011 0x1e542ef84d10061))) (q (q (w 0xa3c0d281208063 0x1dd445a84c901b2 0x160c471816b0216 0x42410085cb0c1a) (w 0xc6018818b8906 0x1e2c3c883f702f9 0x5f62ef84d10f1a 0x2d60eb86810169)) (q (w 0x5f43c6878b07ee 0x5f63ca82010216 0xc6c192811518dd 0x1dd43c583b708c2) (w 0x5f4306843b0f0e 0xda08ac0310b96 0x28c0ef831b0066 0x82c14f80b50e06)))) (q (q (q (w 0x1e2c5f083b70402 0x10ec3c3810b0f1a 0x45401885cb0c1a 0xc63ca820102fa) (w 0x14841488bf10535 0x1bf432c82530846 0x9ac31387870d46 0x8240f0820b0312)) (q (w 0xb6c49e8789052e 0x1e441fb8797095e 0xc43ba878d0f16 0x1e4402687968067) (w 0xc4019878d0f16 0x30ac34b40338f2a 0xa6c3a78789100a 0x147c26881ff05fe))) (q (q (w 0x1bf43c5878d0066 0x94c0f086590412 0x1dd401887970416 0x114a026c2010216) (w 0x45608588b50612 0x1e1c5f083b70245 0x80402681150247 0xc601887970f16)) (q (w 0x28c1928b4f0e51 0x804085829f016a 0xd7c1db878d06be 0x2164093404d8062) (w 0x2ec43278009016b 0x77c250829e822b 0xfc100810b022a 0xc402687ab06be)))))) (q (q (q (q (q (w 0x13ba018c7950066 0xbd413e80df0632 0x17e42fd880b085e 0x1ca4193852109e6) (w 0x158404983470e9e 0x116c1388737075a 0x1bf436c85cb0bbe 0xc52019c4af0412)) (q (w 0x15c36a861f05c6 0x6dc08f8bdb025a 0x1f4058852100b2 0x1ca400483270d42) (w 0x8cc11781e51762 0x1e442578033100a 0x42c2ef84d10f1a 0x1a0410486d90402))) (q (q (w 0xce3ba803103ae 0x24c19782f70335 0x16643288036809b 0x13407a818b0dc6) (w 0x1c0c01985070f1a 0xce0188aa50416 0x2201bcbb10115 0xef43c3845d0a96)) (q (w 0x22e1d680370e76 0x12c20f831905dd 0x1a6c104870d0f12 0x1f6a0bec74f03ae) (w 0x1cec1de8787116a 0x22c012817d0732 0x9c414d83ad09be 0x78432c82090dfa)))) (q (q (q (w 0x1e5c3ba820b04a6 0xcb426f817c8313 0xe6401b8789004a 0x1e343cb8189100a) (w 0x1e44100810b0eea 0x2f8413141898066 0x62e19782f70f0e 0x1e1c2ae87250e75)) (q (w 0x5f430687450dc6 0x5f60eb868f09be 0x8cc117818702e5 0xa6c0e4825d0ab2) (w 0x940be81cd0ac6 0x1dd43c687970316 0x82438686fd09a2 0x1a3c0f0862b0cb2))) (q (q (w 0x624105825303ae 0x1e1a018c0330062 0xce19782f703be 0xb2a0b9c48b0ab9) (w 0xc43ca417d93c6 0x170c53689cc8063 0x7a0c3c5910b8a 0x2be44da82fd07e6)) (q (w 0x1e343c58791050a 0x82435182110eea 0x11fc26881d70d02 0x172c30685910f0e) (w 0x2d3c093401f8062 0x2ec400480b1006e 0x18c30e81168313 0x62439d823b09ae))))) (q (q (q (q (w 0x11fc08581d70d1e 0x172c30685910f0e 0x7e00f82010062 0x105c40581950e9d) (w 0xf942378093022f 0x177c10089a703be 0xdc08b409388b6 0x45e22d83e508de)) (q (w 0xd0423686a50815 0x39c3c4880b075a 0x1cec0ef80d1053e 0x2f84049810b022e) (w 0x1dd43c682d50f0e 0x7c22d85df0402 0x1a040f086590b96 0x2abc01881d70d1e))) (q (q (w 0x61a00fc0310b96 0x21c00440d187a6 0x3b43c38bf50b22 0xeb4409878905fa) (w 0xfdc1428af905b6 0x1e343c587910f2e 0x75c34082090d46 0x42c00f803109a2)) (q (w 0xe6402f41178402 0x1cec08f811d006e 0x1a3c62a85b100ae 0x1e5c5f082af0d02) (w 0x7c3c6878b0f22 0xd7c01f82010216 0x2e442c6405f822e 0x2d3c04e8895029e)))) (q (q (q (w 0x16441e988b5149a 0x3644088024813b 0x23c0b584c904ba 0xe640ef81f7026e) (w 0x19643ba81cd0bae 0x784315809d0f0e 0x7c02f810b0906 0x77a047c2010062)) (q (w 0x29c3a78037806e 0x1e1c04787890b7a 0x17c100810b013a 0xabc34d868f0eea) (w 0x7c3cb878d0f22 0x78431582090e1a 0x12c43f2401f8062 0xc400f835a80bf))) (q (q (w 0xfdc16d8788803f 0x15fc326408f8f2e 0x9740e18ca104fa 0x238c50b816b1116) (w 0x2e8a04eca4b0a0e 0xc1450b82dd005a 0xaca016ca4b0a0e 0x30ac08bc697169e)) (q (w 0x1a3c2d88739005a 0x1df415581d70d02 0x1e1c08584830ef6 0x80400f80310c92) (w 0x61e0d78728805b 0x62634b8b4f1026 0x2f842d8873b1856 0x1a3c04e87870f16))))))) (q (q (q (q (q (q (w 0x120c0f081d70c56 0x73410086490216 0xb600f8031005a 0x16440e28b5717a5) (w 0xc6c19287870e4e 0x1dec3bc831703fa 0x120c01681090062 0x22cc417418b803e)) (q (w 0x2c940e28063023e 0x16f40d7874f0e52 0x1e2c3c487970832 0x78431582090e1a) (w 0x4240c581d70d36 0xb600f8483005a 0x2f842d881150e75 0x1a3c1af803f0f16))) (q (q (w 0x804085802d03ae 0xb6018835b003e 0x24dc5db852f0361 0x304c161813706ae) (w 0x248c235834116b6 0xa9c4c687970456 0x16441e982d501a2 0x1dd40e6802d003e)) (q (w 0x82c12981e10cb2 0x27408440d18062 0x7c216802c813b 0xcc3a741158062) (w 0x4543c485bd014e 0x3443c3809d0f2e 0x1c34315868f0d36 0x73410481e103ae)))) (q (q (q (w 0xc410087750f1a 0xd6c241802d003e 0xd8439d401f8062 0xf24018c74f005b) (w 0xfdc3c482850f46 0x2763ca878b0f22 0x1e543c583230f21 0x7c36d804881a3)) (q (w 0x1e241738352822b 0x15c41b8327062a 0x2d3c08f811b0e52 0x62e5d880a3015a) (w 0xc9c02b83b102d1 0x1ca408f878902f2 0x1f40e780b11766 0x7dc09b81110012))) (q (q (w 0x94c39d8bb10316 0x82c10386590d02 0x121c26881e103ae 0x1e443ca81cd0f0e) (w 0x45400f877500fb 0xfc03e801e822b 0x193203ec775022a 0x239414684170e46)) (q (w 0x1b1c36d81350f0e 0xdc4d341158036 0x1c1c3c4865901f2 0xedc06a85350832) (w 0x1243cb87870ac6 0x201201bc201022a 0x1e54100803706c2 0x7240b08026806f))))) (q (q (q (q (w 0x2d6c2a7827d02a6 0x1f2c32680af015a 0x158416786590c56 0x35435686a30d4e) (w 0x23941db841708ca 0x1b1c36d81350f0e 0x9e0e684870036 0x1e5c40980770f0d)) (q (w 0x262013c0270092 0x13bc00483ff0162 0x12c0b5898901f2 0x7ec12f825d01b2) (w 0xf0a03bc27d01ae 0x238c4068a3f034a 0x11dc2568845060a 0x32242a285510f12))) (q (q (w 0x1dc32680cf0ac2 0x1a9c31588a90f96 0x105c23286ad0d46 0x4d43c388e5076e) (w 0x141c3638aa50db6 0x7c10085cb0036 0x79c3c34077839a 0x201403b80490f2e)) (q (w 0x1e2c01b874f004e 0x1f400f82010f2a 0x77c34940278eea 0x13c1af820106c2) (w 0x1f40138775039a 0x1cec3448788804f 0x20143ca80330f2e 0xcbc0d68787006f)))) (q (q (q (w 0x13e100804d05ee 0x1cec0ef87810895 0x1e1c3c48725100a 0x1d3c3cb80490be2) (w 0x7c12180778402 0x1f40138775009e 0x6b401b404f8f2a 0x6201bc04d05ee)) (q (w 0xcec06581c5109a 0x95c39d80550686 0x175c392865305da 0x1d3c3cb85f10f12) (w 0xfc1008795006e 0x13c3ba824306be 0x6603e801f004e 0x64013c5e7003d))) (q (q (w 0x6454f801e8033 0x3641a08414806f 0x94c0e684c90a92 0x23c3c5404d8416) (w 0x12c228802c809f 0x1e5c3c480b30692 0xd743c440558f16 0x2bc038407d8f2e)) (q (w 0x1e1c03ec78900fa 0x121c2688049149a 0x82c12981cd0b1e 0x6401b801f0eea) (w 0x2661e98786811f 0x82c12981cd00f9 0x163c24384d1149a 0xdc047877506be)))))) (q (q (q (q (q (w 0x66013801f0032 0x180c12784170669 0x82c129878b07ee 0x1dd400c81cd0b9a) (w 0x15841d682f0803f 0x214164833d0a92 0x1e2c04e87910c06 0x82c12982090d46)) (q (w 0x73400c8201003e 0x3b404f401f8eea 0x28c199402781b2 0xb7420b8c2e806f) (w 0x180c4ad8af90a92 0x1e2c3cb87910f1e 0x82c12982090d46 0x6401382110d8a))) (q (q (w 0x13c00f8775039a 0x2bdc004401f803e 0x2edc37c861d09ae 0x1f62e686530ede) (w 0xfc10582530591 0x2f7c11d408f839a 0x9c592811d0236 0x7c3ba808f00fa)) (q (w 0x64136401f8032 0x6e402f408f803e 0xc9c13482e1046a 0xc0c4ad85690ace) (w 0x1e3c30180850e52 0x1b143c687970f22 0x23c0138b250422 0x17e00c82010eea)))) (q (q (q (w 0x1f92047c3d302e1 0x265425b85650552 0xd041b7808f0f2a 0x15242b084f909ee) (w 0x180c04282d30592 0x8043c687910f1e 0x82c12981cd0e06 0x1dd402f801f0032)) (q (w 0x54c09d88be803f 0x15a411f848d069a 0x2f84181813d0a92 0x1e5c3c78603010a) (w 0x1b1438182010f1a 0x82c12981cd0422 0x20dc05c829880bf 0x166c183873b010e))) (q (q (w 0xcf43c383ad0792 0x1e443c580d1013a 0x21e3ca82090d46 0x1494152834106a1) (w 0xb9406f83270626 0x1d3c03c85cd0e52 0x166c04d881b034e 0x66204dc7910f1e)) (q (w 0xd843b1809d8096 0x26c3c382070e76 0x7c2428795010e 0x1a6c3408775039a) (w 0x132043c01903ae 0x1354269878900f2 0x25bc3e3816505ba 0x82436c82c5057e))))) (q (q (q (q (w 0x1363c881d70d02 0xac417280791035 0x1e204dc4870f0e 0x26c4fc800d00e2) (w 0xab402688510c7a 0xfdc19e8af906e2 0x1b6435181cd0f16 0x1e440eb86810412)) (q (w 0x77c038400d8b1e 0x28f41e98980809b 0x2f34026409b801a 0x8ac4fc8079009b) (w 0x3404d87870126 0x121410080870b1e 0x19643ba81cd003e 0x3600c878f03c2))) (q (q (w 0x6543c4826d00f9 0x1cec1b0874f0206 0x73400c8795040e 0x10e203cc35f0eea) (w 0x1e240cc807111ae 0x7343c583f700fa 0xfc3c781d70d02 0x1832038c58f06be)) (q (w 0x24c3c4822b009a 0x1e42c7807104da 0x78432c800d06be 0x641008775039a) (w 0x2d411d400d803e 0x1cea026c063176e 0x1d3c1fb836103c6 0x1e3c3c58787040a)))) (q (q (q (w 0x7c3cb87910092 0x82438686a3001a 0x92038c7750032 0x1e5407e8207005a) (w 0x702016c00d0032 0x1ca41938235095a 0x27e42b98027164a 0x1e3c3c3802d0b1e)) (q (w 0x12143cb87910092 0x734006801f0032 0x8d2038c0710eea 0x10fc18d824b095a) (w 0x474013805480f3 0x1a3c1af8775009a 0xdc60e405583ae 0x15cc013811d0236))) (q (q (w 0x734016858f13f2 0xfc00f84850eea 0x640f0865906be 0xdaa006c00d00e2) (w 0x80437b828103e6 0x7e00684ed0032 0x36c47e402780d6 0x113c3a7402d8146)) (q (w 0x1cec3c4834106c2 0xeb41e480430fa2 0x1e540c7826f0f0e 0x13b42ef878d0f16) (w 0x120400687750402 0x1e4400c81d70d36 0x47c051872a806f 0x1e343c58795009a))))))))) (q (q (q (q (q (q (q (q (w 0x75c347806b86be 0x13b42e4803700e3 0x13b44fc4037801a 0x6400f8481001a) (w 0xb408e401f806e 0x1742016c04d023e 0x64016403786b2 0x13c1fb830c805b)) (q (w 0x8143a783610e76 0x120410486a30e1a 0x1e443ba800d0402 0x7c3cb80190f1e) (w 0xfdc0f1407d8f16 0xd84024873b0f0e 0x1a8c38682050e9e 0x1e3c3c887750412))) (q (q (w 0x1e2c00f87970032 0xee405f407d80fa 0xd7c1b0873b03be 0x82438682050e9e) (w 0x1e3c3ba820100fa 0x7c3cb878b0032 0x52c00440878f22 0x47408f88cb011a)) (q (w 0x1d3c043804d134a 0x1f4104870d040a 0x643c787910eea 0x7e3c5801f0f2e) (w 0x2f841dd84d30625 0x1ca419385210dce 0x17243c684af03ca 0x1f63ca879109da)))) (q (q (q (w 0x152c25c801d027d 0xef43c3843b0086 0x1cdc1388561075a 0x1e3403e873b100a) (w 0x8043ca85c90902 0x34276878f0f22 0x82437e86d9003e 0x82c38181d70d02)) (q (w 0x13b400c80270032 0x1dbc004401d801a 0xd54013c40f0ca6 0x3400c83611762) (w 0x269404540878eea 0x10c3c482610e9e 0x201413883bd0f0e 0x12043c680870e76))) (q (q (w 0x1e3c3c88775001a 0x82438687950f2e 0x75c34d81e10c56 0x1e22049c0190402) (w 0x2ec43a78261004e 0x1572013c78f06c2 0x20140b183bd020a 0x1e1c04dc0270e76)) (q (w 0x1a6c04985770092 0x1c3432c862b0d1e 0x1e5410481e103ae 0x643ba800d0402) (w 0x21a04fc01d0f2e 0x9843a74087803a 0x158403440ad8f12 0x2f8415081df0722))))) (q (q (q (q (w 0x94402180250f0e 0x1e1a034c797081e 0x11bc18d83d3056a 0xd5412c8417087e) (w 0x1e3404380690f12 0x1e443ba82010902 0x3400e87970f1e 0x75c347801f013e)) (q (w 0x11dc03c40878032 0x124382835505a6 0x1e5c27a8775010e 0x643c78791003a) (w 0x7c04f800d08fe 0x1964315809a80f3 0x15dc347869b0e1a 0x1e540eb820903c2))) (q (q (w 0x3410087970126 0x7403c835f0eea 0x120403440878032 0x1a3c3c882010f62) (w 0x1a6c01380870f1e 0x1c340f0862b03ae 0x7c00e87970412 0x3600c800d0eea)) (q (w 0x1ca4490806d0871 0xd5421f83370636 0x1b64340800d0f12 0x1e3c3cb820903ae) (w 0x1e400f87750f22 0x360438019003a 0x193c5a888051121 0x1dd400c8201038a)))) (q (q (q (w 0x9fc12e401d801a 0x6ec3a7801f82da 0x2014119822f06c2 0x6d45a8813716b6) (w 0x643c7851f0402 0x1dd40e6800d0f2a 0x67a034c62b0cb2 0x206c10d878d0c06)) (q (w 0x1e1c0ec83ad0b9a 0xc940ea824f0452 0x1a8c0e689a70146 0x78432c87750bba) (w 0x6410582530e06 0x173440d808480db 0x8a43c381d90b4e 0x1b419281d5049e))) (q (q (w 0x177435187950402 0x196400e87290eea 0x3400d801903c2 0x1cec1e4812880db) (w 0x74394806d06c2 0x1e5400d81e10cb2 0x18a4288406d801a 0x4dc0118a2303ee)) (q (w 0x4741db80a311fa 0xfc1af804d023e 0x1dd400c81cd00da 0x2992011c78b0f2a) (w 0x5cc0f8406d8c9e 0x201439d81df04ea 0x1a3c035810d00da 0xedc0f081d70cb2)))))) (q (q (q (q (q (w 0x13b42e487870f1a 0x8043c580230dce 0x662011c00d0f2a 0x1c9417b804b04ca) (w 0x154c2e3895280d7 0x1ba036c5cd085e 0x186c02b86210056 0x41c0b5816f0366)) (q (w 0x1ebc264845704fe 0x7a403687890096 0x1d3c5a881c3026a 0x29409b835f0f0e) (w 0x2d6c10380330026 0x1a6c00e87290d26 0x75c318865900d2 0x1e3c00d85dd03c2))) (q (q (w 0x80440281cd0f2a 0x1dd4011806b0e76 0x1572009c019001a 0x77c0f883bd063e) (w 0x1a3c14588050e76 0x1e340f081d70cb2 0x1b9c27685c90f0e 0x3410080230026)) (q (w 0x16445ca40138f2a 0x77c03087871196 0x2d6c4d381370146 0x761b080190402) (w 0xfd4008808301c9 0x18ec0b681910992 0x315c37786f50c66 0x1cec00e822d0462)))) (q (q (q (w 0x168c2ef810106c2 0xd043c781e10cb2 0x73400c86030a92 0x46009820b04a6) (w 0x7a430d86ef18ad 0x2d440e18135027a 0x269c09b813b00fe 0x168c00d85df16b6)) (q (w 0x84436281e10cb2 0x7342a480190f1e 0x4c006820b04a6 0x1bd400f863a803b) (w 0x740f6815118ae 0x1e3430180110e9e 0x177c00c878f0436 0x1c0c0f0862b0b46))) (q (q (w 0x4c1058253039a 0x4600982f30eea 0x15fc5ad822b1875 0x130c0e98135026e) (w 0x1bec25d801b090a 0x78432c80190022 0x46009800d0eea 0x4e3ca88bb0435)) (q (w 0x640088775039a 0x1fc09e88be8037 0x2d6c4d3813b0272 0x443c787970606) (w 0x20c30f401d8032 0x73410083110392 0x119c17d83c0803f 0x4ec00f85e303f2))))) (q (q (q (q (w 0x18bc31186bf0582 0x740a8823d025a 0x1e5c2b483030a92 0x1e2c10d878d0c06) (w 0x824351851f0f1e 0x1c0c0f0862b0cb2 0x7342d182110d8a 0x6c3ba820b04a6)) (q (w 0x15400c800d0022 0x17c3c3401b8022 0x8040428561011e 0x7342a480130682) (w 0x94c00d87750c06 0x4e00c80110416 0x6e27380450701 0x1e241e482610061))) (q (q (w 0x48a00ec7970512 0x1204100801d0086 0x18ac104870d0026 0x1dd40eb869b03c2) (w 0x443cb80190f1e 0x6c0e28186803f 0x183401e824f0636 0x1e2c00f879508fe)) (q (w 0x6e00680130402 0x1e1c05583bd053d 0x6424082010086 0xa7a00fc78d0026) (w 0xcbc4d287870116 0x1e24130874f0066 0x1e3c0068201003e 0x18ac013873b0f1a)))) (q (q (q (w 0x1e5c104870d03c2 0x4c00881d70d36 0x1c14056401f8032 0x7c3ca847f04aa) (w 0x1c34009878f0f2e 0x1a6c0f0862b0412 0x3400c801103ae 0x6e3ba801b003f)) (q (w 0xeac3c4402380e2 0x1834382811d007a 0x1e3c0eb869b009a 0x11fc3c5801b0032) (w 0x1dd2009c0130046 0x1ca2009c013003e 0x204c0768325164a 0x1e2c086801d0bda))) (q (q (w 0x18ac104870d0d46 0x1e540eb869b03c2 0xcc1b086928037 0x1e541008077039a) (w 0x7e2bb809a803b 0x1243c3801b003a 0x4c3ba87970f2a 0x78431586590e1a)) (q (w 0x1e3c0eb869b0d1e 0x64008800d0412 0xd8401c401b8402 0x34100802d100a) (w 0x1cec3928788803b 0x7342b182070016 0x1e5c3ca801d003e 0x1c3400982010eea))))))) (q (q (q (q (q (q (w 0x78431586590412 0x340eb869b0d1e 0x6c1af80190022 0x71453282288017) (w 0x8ac26082df075a 0x121417c813716b6 0x6e0f086590b1e 0x13cc1148c670ab1)) (q (w 0x1c344ae880f0636 0xdc1f5401d8412 0x92414483cb02b2 0x4d41d68ab3092a) (w 0x740df81c30226 0x18ac3cb84bb0b1e 0x4a00ec78b03c2 0xa2200fc0110092))) (q (q (w 0xd84382873b0772 0x74012801f0f0e 0x4c005858f0036 0x64008800d0eea) (w 0x4402a401b8f16 0xd8411d401d8036 0xfc00e8339024e 0x4400682010036)) (q (w 0x26200dc00b0026 0x8ac34a84c103be 0xbe409b8b5b03ee 0x761008485039a) (w 0x8ac15289df03e1 0x12540ef8c3b0722 0x4d41d683e50f0e 0x70c08989e71322)))) (q (q (q (w 0x150c2d488ad0ca2 0x163c100801b003a 0x1964009800b0976 0x1dd40eb868f03c2) (w 0x2e00c8011001a 0x91c014400d8ec2 0x43417587868023 0x2c3b0805d07ee)) (q (w 0x31e4526804e8027 0x6600587611256 0xd0406c88370a49 0x34c06389171356) (w 0x1740eb869b0d02 0x2bc200dc00b0ec2 0x19d42468647001e 0x1e1c5f083cf18aa))) (q (q (w 0x1e3c3018a510036 0xeb449580130032 0x93c34087030d8a 0x75c1058211050a) (w 0x1d841fb805d0f1a 0x1cca007c00b0f22 0x1d2c00080b7169e 0x20dc16c40018f7a)) (q (w 0x2d3a009c0c70c86 0x4c3e74019816e 0x34c06385eb0292 0x3e007878a8027) (w 0x3241158bb105ad 0x174007879502aa 0x204a00dc00b0ec2 0x4c4127804f01da))))) (q (q (q (q (w 0x1ffc00d83f7001e 0x1d8402e8041176e 0x13a00dc00f0016 0x1cec09880b70312) (w 0x11841db83b90f2a 0x1d841fb801b0f0e 0x1e44007800b0eea 0x167c009400f8f16)) (q (w 0x124200dc6430027 0x1b6435c8527191a 0x84c25783270596 0x1e543948be10bba) (w 0x763c387750f1a 0x20d200fc00d0036 0x2d3c59280c3017a 0x7e006801f0047))) (q (q (w 0x31c3c682bd0f29 0x7c10986b9001a 0x1e240ed8b4e804f 0x75c347878d003a) (w 0x7c01380298f0e 0x6c3b0401f8f22 0x28c07340278016 0x15c1708121044a)) (q (w 0xc9c16580590626 0x12c441b8b250e52 0x4dc09e848d01de 0x2f843c786750c06) (w 0x23c435c867f0f0e 0x342c98a4d0426 0x1e3400f80270eea 0xae0538788804f)))) (q (q (q (w 0x2d3c05180c70f0e 0x682016c1d70d1e 0x8fc0d4805100a6 0x1ffc14e89910302) (w 0xb1c63c8017026e 0x2540a785bf054a 0x228c1d4858d0f9a 0xca409a80c112a2)) (q (w 0x4c063800715de 0x164c104870d07a6 0x28c0be40078656 0x1c4a00bc02b0e52) (w 0x2bbc2b740318186 0x1c00b87868067 0x75c347800d005a 0x1e34013800f003e))) (q (q (w 0x15e414a40078f22 0xc4c2698994802f 0x189c33f86b90a42 0xc9c388878f0426) (w 0x2f8425780230e52 0x343a2878d0f2a 0x103c5578791000e 0x2bbc1cd401f800e)) (q (w 0x1cdc13f8238804f 0x72c2b0873d028a 0xd0420e8321099a 0x13b429284570e76) (w 0xe7c3a7804b00fa 0x1e543c4878f004e 0xfb43ba87910f1a 0x1ae433f86270902)))))) (q (q (q (q (q (w 0x1a6c10486fd0426 0x34388802d83ae 0xde0078007003e 0x15ec00b81dd02b9) (w 0x120427683310af2 0x1c44013839f0e22 0x3400f8007001e 0x1e006805d006e)) (q (w 0x1e2a007c05d0019 0x2c7200bc91302aa 0x1c3b0823b009a 0x2c3b080170016) (w 0x1ed414e802e802f 0x8744d98aa50a3a 0x4443ea817f0076 0x2d3c489829313aa))) (q (q (w 0x660318019164a 0x1d8401f80230051 0x8c01680070016 0x2c3b080170032) (w 0x5c01f801c802f 0x44447e4017800e 0x2c940a4806313aa 0x17400b401d969e)) (q (w 0x5e3c8800b0ec2 0x2f3c58e86ff14ad 0x135a00fc593048e 0x8e489801f0326) (w 0x2f3c07482470dd5 0x8c093823b15de 0x8e00587610b26 0x31400580190ec1)))) (q (q (q (w 0x1bfc004865501b2 0x8c1a5859306be 0x2c3b080171226 0x6f40394019800e) (w 0x18c05e80ff0076 0x9141208b4f164a 0x8c19b834b0032 0x1d8400b8913003e)) (q (w 0x1d200cc0070016 0x170c0b383db1102 0x113401740298b82 0xa42ba850d1102) (w 0x2402d86550076 0xcdc1a585930dfe 0x311a00fc913003e 0x50a014c5750b76))) (q (q (w 0x2d3c2c98091041e 0xfc00c801f0052 0x8c00587610696 0x1d8400e8007002e) (w 0x164c00840198016 0x2c01387608023 0x640088119003b 0x1c3b080170046)) (q (w 0xc7400640078016 0x19c0c181b28023 0x38a001c003028e 0x5e00380f50aa6) (w 0x258c11280dd0319 0x15642138237096a 0x158c0af82030aa2 0xd1400b8797004a))))) (q (q (q (q (w 0xa7c35d80a90682 0x6c3c68787077a 0x1c392873b001e 0x1a3c0f0862b0dfa) (w 0xa8c013874f03ae 0x1e543ba85dd0e1a 0x167c063850a802f 0x42400181990a4a)) (q (w 0x12c3d9879710ae 0x1c3ba87890e9e 0x1c3434d80170906 0x49410481d70f16) (w 0x1d8424f8795001e 0xca001c01d0016 0xc00685930062 0x1d5c0e387588017))) (q (q (w 0x21b413b83ad0012 0x20dc08b80010576 0x334018886f149a 0x8c05b85930c9e) (w 0x84c35c8247179a 0x7bc0038a150176 0x5e001800b001a 0x674012855f0001)) (q (w 0xeb40a680890ac2 0x8243868017059a 0x164c113864f019a 0x2ec01180b70446) (w 0x1c50a8bcd03de 0xc005800d048e 0x28541238bcd0f16 0x245a000c003001a)))) (q (q (q (w 0xc406380130e2a 0x2f4c0e28044802f 0x78c16680198636 0x116c00380e10772) (w 0x43a00dc2090d46 0x6c43782b70032 0x1c0068a150b26 0x8c00b878708b6)) (q (w 0x2c006859308b6 0x63c580010006 0x30409a86510069 0x1c00983d30652) (w 0x4e001800d0656 0x4001842d000d 0x12c0408796800f 0x2c3ba874f0f12))) (q (q (w 0x4c0eb869b0f0e 0x1dd200bc0070002 0x3400b8c79013a 0x4c00180070016) (w 0x1e5a000c00f0002 0x12c3c7820d0f32 0x1c443ba87890e9e 0x40068011003a)) (q (w 0x5dc50481348003 0x182404b88ae8007 0x42ed8b3904f6 0x2e0e88000800f) (w 0x2006c5d90001 0x3dc000400f81f6 0x4e07980008023 0x200bc2790001)))))))) (q (q (q (q (q (w 0x9ec00040198b9e 0x7613980008037 0x200fc5db0001 0x5d400040238572) (w 0xa61338000804b 0x2016c2870001 0x21ac000402f90b6 0xce44e80008063)) (q (w 0x201ac58b0001 0xc2c000403790ca 0xee1ca80008073 0x201ecc030001) (w 0x1a1c000403f96ba 0x10e64980008083 0x2022ca3b0001 0x20940004049843e))) (q (q (w 0x13620080008097 0x2028c66d0001 0x3c400040538d22 0x166141800080ab) (w 0x202dc4a90001 0x1844000405d90fa 0x186110800080bf 0x2034c50f0001)) (q (w 0x16d4000406b82b6 0x1be10c800080db 0x2038c7430001 0xc040004047808e) (w 0x1d6325800080e7 0x203bcbfb0001 0x84000407980f6 0x1ee0bd80008043)))) (q (q (q (w 0x203ecc4b0001 0x2ee4000407f870e 0x9140a080608003 0x16e02d81aa8103) (w 0xfe00688d9007d 0x6a409a824100c1 0x472030c081004a 0x2ec401840819872)) (q (w 0x440098a108063 0x19c032807c8107 0xda033c07f0096 0xde458806113aa) (w 0x1d403489bb00f9 0x1e3a01bc05f006e 0x2f84187405f83d6 0x1a606c819880c3))) (q (q (w 0x157203ac00f0101 0x1e1c39d879517c2 0x1154040c1d70d1e 0x202042c76100ee) (w 0x214018876100ee 0x1fc219804a8063 0x3c01f404b8216 0x3430688e70096)) (q (w 0x7c03a803f8062 0x17e0b5805e8097 0x1e3202bc05705a1 0x1e1c09080a30056) (w 0x1dc02581d70d1e 0xae5db803100f6 0x84c478805f1691 0x1ec015800500ae))))) (q (q (q (q (w 0xfc01880770096 0x140078068800b 0xc2002c077007e 0x6a002c00500f6) (w 0x3e00c806f0082 0x5c00d8b7900b5 0x7e00f804d00aa 0x275403580610f29)) (q (w 0x19c10986b91162 0x3f2015c077000a 0x7400c803184fa 0x1402480670036) (w 0x85c0d9401b8056 0x6c03e89bb00ca 0x20c00286050056 0x22c4368401b800a))) (q (q (w 0x9c0c2402b800a 0x1e5401a801d04fa 0xac584800f003e 0x1f2007c0050036) (w 0x1814007800b0006 0x14041801b000a 0x214c36880048007 0x114240807300d2)) (q (w 0x1dc0018593006e 0x12740d54003800a 0xc400b4005832e 0x1e2c17487888017) (w 0xcc463400f8f2e 0x644fc401b8f2e 0xf40468a068033 0x6fc2e9801502ae)))) (q (q (q (w 0x14409a8aeb191e 0x6403d84850346 0xc02e858f0c1a 0x7e03c8038802b) (w 0x46a013c003004a 0x1c2015c059007a 0x1b40068047000a 0xc01380770042)) (q (w 0x20140fa8760800b 0x7400081cb005e 0x10a409b80fd04fa 0x82c312800b0c16) (w 0x1b40978005090a 0xc01380770042 0xec0298008800b 0x9c30980050046))) (q (q (w 0x4cc00f40058006 0x4aa002c003000a 0x4c0088003004a 0xc002801f0017) (w 0x460318042800b 0x11b2009c007009d 0x1a0c1ed85c30cee 0x28c19f8788803f)) (q (w 0x7c30b80a10b86 0x194004802f049a 0x163c003802911ea 0xac4fc81d70d1e) (w 0x64309805d0026 0x940058011000a 0x1dc0108133025e 0x138006))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936795525814429106322),(1,230),(2,16644964534),(3,8634062614881432191091),(5,1417371),(6,2056427),(7,9298167939321033547836),(8,1417361),(9,1080967826632499232),(10,136905372385460),(11,137451571331226),(13,111834936603836382916042802),(14,103366039781530),(16,127007955714163),(18,1417387),(22,12684992669),(23,1253523),(28,1892466),(30,6936795525814429106327),(46,16712032487),(51,15772082330),(54,1139510772894089331),(59,215),(117,1085494515870269575),(140,85772108693537),(187,16174653579),(194,9298140883638408863804),(239,100065759387671),(240,432),(250,1396146674501828646),(251,1396146124410372118),(261,420),(266,9076838540038198575238),(297,3449203),(299,1126032413766246573),(314,66527433523256),(578,15705333875),(777,15503540359),(786,3449143),(812,3547447),(888,9150548930945954291766),(1026,136351656902713),(1065,1261707),(1100,127005875323022),(1231,9076843046387410714824),(1333,9298244509318174744777),(1550,9076838540038198575247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0xbc3b081df03ed 0x4c00e80010396 0x85410581370c4a 0x142c7805d090a) (w 0x9400586130f0e 0xc03b80210266 0xb401781188003 0x46c429803d0012)) (q (w 0x2c30980110002 0xc0108133004a 0x6001803900ee 0x1dc010800d04ad) (w 0x3613e800e800b 0x5c00e81cb0035 0x82c129806d001a 0xb40c2400d8f0e))) (q (q (w 0x1bc413a400f84fa 0x72c4cf81f5095a 0x3c00b801d0c16 0x34535802f100a) (w 0x121403681e10cb2 0x4dc3ca8005000e 0x8401281bf0356 0x54075800900ee)) (q (w 0x4cc09781770016 0x403b80030042 0x3072000c0030072 0x2c44c8067090a) (w 0x167403b8021004a 0xe400180010292 0x6 0x0)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h55 h59 h61 h79 h80 h95 h96 h97 h103 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u87 := (R (R (R Z4019 u23 23) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1341,Z2308,(R Z3229 u128 128)⟩,⟨(R u1 Z423 1),Z1510,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3686⟩,⟨Z671,(R u34 Z1917 34),(R Z2776 u50 50),Z3860⟩,⟨Z1069,(R u98 Z2160 98),Z3007,Z4062⟩⟩,⟨⟨(R u65 Z127 65),(R Z1389 u95 95),Z2341,Z3327⟩,⟨(R Z511 u66 66),(R u98 Z1739 98),Z2640,Z3756⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u39 Z2018 39),(R Z2880 u55 55),Z3895⟩,⟨Z1126,(R Z2217 u111 111),Z3068,Z4127⟩⟩,⟨⟨(R u65 Z232 65),Z1424,Z2371,Z3495⟩,⟨Z554,(R u34 Z1802 34),Z2681,Z3797⟩,⟨(R u87 Z948 87),Z2064,Z2922,Z3931⟩,⟨(R u87 Z1214 87),Z2236,(R Z3119 u128 128),Z4165⟩⟩,⟨⟨(R u87 Z332 87),(R Z1471 u61 61),Z2452,Z3591⟩,⟨Z637,(R u39 Z1855 39),Z2735,Z3830⟩,⟨(R u82 Z1008 82),(R Z2111 u97 97),Z2965,(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z1282 u81 81),Z2266,Z3194,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1366 u59 59),Z2321,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z440 65),Z1535,Z2598,Z3718⟩,⟨Z693,(R u98 Z1937 98),Z2782,Z3866⟩,⟨(R u18 Z1087 18),Z2174,(R Z3016 u114 114),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z146,(R Z1393 u95 95),Z2351,Z3337⟩,⟨Z521,(R u39 Z1752 39),(R Z2645 u119 119),Z3762⟩,⟨Z795,Z2025,Z2897,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u87 Z1167 87),(R Z2221 u111 111),(R Z3092 u59 59),Z4132⟩⟩,⟨⟨(R u65 Z239 65),Z1436,Z2378,Z3521⟩,⟨Z558,(R u98 Z1827 98),Z2693,Z3806⟩,⟨(R u87 Z961 87),Z2076,(R (R Z2938 u59 59) u61 61),Z3938⟩,⟨(R Z1234 u96 96),Z2242,(R u127 Z3151 127),(R Z1234 u96 96)⟩⟩,⟨⟨Z353,Z1481,Z2460,Z3620⟩,⟨(R u79 Z646 79),(R u39 Z1868 39),(R Z2747 u119 119),Z3837⟩,⟨Z1021,(R Z2116 u97 97),Z2972,Z4044⟩,⟨Z1288,Z2270,(R Z3200 u61 61),Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1371,(R Z2326 u111 111),(R u63 Z3266 63)⟩,⟨(R u65 Z447 65),(R Z1547 u96 96),(R (R Z2619 u55 55) u59 59),Z3724⟩,⟨Z722,(R u98 Z1948 98),Z2793,Z3875⟩,⟨(R u82 Z1107 82),(R Z2195 u59 59),(R u127 Z3050 127),(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z194,Z1402,Z2359,Z3392⟩,⟨(R u79 Z539 79),(R Z1770 u33 33),Z2653,Z3774⟩,⟨(R u82 Z907 82),Z2052,(R (R Z2906 u119 119) u128 128),Z3916⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2226,Z3099,Z4138⟩⟩,⟨⟨(R Z295 u66 66),(R Z1443 u96 96),(R u63 Z2388 63),Z3574⟩,⟨Z575,(R u98 Z1837 98),Z2700,Z3813⟩,⟨(R u18 Z972 18),(R Z2089 u33 33),Z2956,Z3950⟩,⟨Z1262,Z2254,(R u127 Z3161 127),Z1262⟩⟩,⟨⟨Z383,Z1493,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3639⟩,⟨Z654,Z1898,(R Z2752 u119 119),Z3843⟩,⟨(R (R Z1044 u17 17) u23 23),(R u34 Z2128 34),(R Z2991 u50 50),Z4048⟩,⟨(R u82 Z1316 82),Z2283,Z3211,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1382,Z2332,(R u63 Z3272 63)⟩,⟨Z455,(R u63 Z1566 63),Z2624,Z3738⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R u39 Z1984 39) u55 55),(R Z2802 u114 114),Z3883⟩,⟨(R u82 Z1114 82),Z2204,(R u127 Z3057 127),Z4115⟩⟩,⟨⟨(R u65 Z221 65),Z1414,Z2367,Z3488⟩,⟨(R u79 Z545 79),(R (R Z1794 u97 97) u103 103),(R Z2673 u50 50),Z3789⟩,⟨Z926,Z2056,(R (R Z2910 u119 119) u128 128),Z3924⟩,⟨Z1201,Z2230,Z3112,Z4155⟩⟩,⟨⟨(R u39 Z307 39),Z1455,(R u63 (R u39 Z2399 39) 63),Z3579⟩,⟨Z618,(R u98 Z1841 98),(R (R Z2722 u55 55) u61 61),Z3826⟩,⟨(R u82 Z997 82),Z2096,Z2961,Z3956⟩,⟨Z1273,Z2259,(R u127 Z3165 127),Z1273⟩⟩,⟨⟨(R Z404 u80 80),(R Z1497 u95 95),Z2499,Z3680⟩,⟨(R u79 Z659 79),Z1905,Z2757,Z3849⟩,⟨(R u87 Z1053 87),(R u98 Z2151 98),Z2997,Z4055⟩,⟨(R u82 Z1329 82),(R Z2299 u61 61),(R Z3224 u128 128),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1355,Z2309,(R u63 Z3235 63)⟩,⟨(R u1 Z424 1),Z1532,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3688⟩,⟨Z675,(R u34 Z1922 34),(R Z2778 u50 50),Z3861⟩,⟨(R Z1074 u81 81),(R u98 Z2161 98),(R Z3012 u114 114),Z4063⟩⟩,⟨⟨(R u65 Z128 65),(R Z1390 u95 95),Z2343,Z3328⟩,⟨Z512,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2641 u119 119),Z3758⟩,⟨Z788,(R u39 Z2019 39),(R Z2881 u55 55),Z3896⟩,⟨(R u87 Z1156 87),(R Z2218 u111 111),Z3071,Z4128⟩⟩,⟨⟨(R u65 Z233 65),Z1428,Z2374,Z3496⟩,⟨(R u79 Z555 79),(R u34 Z1810 34),Z2682,Z3799⟩,⟨(R u87 Z950 87),Z2065,(R (R Z2933 u59 59) u61 61),Z3934⟩,⟨(R u87 Z1215 87),Z2239,(R Z3120 u128 128),Z4166⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z1473 u61 61),Z2456,Z3595⟩,⟨Z638,(R u39 Z1856 39),Z2736,Z3831⟩,⟨(R u82 Z1009 82),(R Z2112 u97 97),Z2966,Z4039⟩,⟨(R Z1283 u81 81),Z2267,Z3196,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨Z88,(R Z1367 u59 59),(R Z2323 u111 111),(R u127 Z3253 127)⟩,⟨(R u65 Z441 65),Z1536,Z2604,Z3719⟩,⟨(R Z719 u80 80),(R u98 Z1942 98),Z2783,Z3868⟩,⟨(R u18 Z1089 18),Z2179,(R Z3017 u114 114),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z158,Z1394,Z2356,Z3339⟩,⟨Z522,(R u39 Z1763 39),(R Z2646 u119 119),Z3763⟩,⟨(R (R Z798 u15 15) u32 32),Z2028,Z2898,Z3908⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R Z2222 u111 111),(R Z3093 u59 59),Z4135⟩⟩,⟨⟨Z276,Z1440,Z2379,Z3524⟩,⟨Z562,(R u98 Z1828 98),(R Z2696 u114 114),Z3808⟩,⟨(R u87 Z962 87),Z2077,Z2944,Z3939⟩,⟨Z1235,Z2243,(R u127 Z3152 127),Z1235⟩⟩,⟨⟨Z357,Z1482,Z2472,Z3632⟩,⟨(R u79 Z647 79),(R Z1877 u33 33),(R Z2748 u119 119),Z3839⟩,⟨Z1023,Z2117,Z2977,Z4045⟩,⟨(R u18 Z1297 18),Z2271,(R Z3201 u61 61),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1375,Z2327,(R u63 Z3267 63)⟩,⟨(R u65 Z449 65),(R Z1549 u96 96),(R (R Z2620 u55 55) u59 59),Z3733⟩,⟨(R Z723 u80 80),(R (R u39 Z1979 39) u55 55),Z2794,Z3880⟩,⟨(R u82 Z1108 82),(R Z2196 u59 59),(R u127 Z3051 127),(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1403,Z2361,Z3441⟩,⟨Z541,Z1780,Z2654,Z3784⟩,⟨(R u82 Z910 82),Z2053,(R (R Z2907 u119 119) u128 128),Z3917⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2227,Z3100,Z4139⟩⟩,⟨⟨(R Z296 u66 66),(R Z1445 u96 96),(R u63 (R u39 Z2390 39) 63),Z3575⟩,⟨(R Z612 u80 80),(R u98 Z1838 98),Z2706,Z3816⟩,⟨(R u18 Z974 18),Z2091,Z2957,Z3951⟩,⟨Z1264,Z2255,(R u127 Z3162 127),Z1264⟩⟩,⟨⟨(R Z400 u80 80),(R Z1494 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3641⟩,⟨(R u79 Z656 79),(R (R Z1899 u97 97) u103 103),Z2753,Z3845⟩,⟨(R (R Z1046 u17 17) u23 23),(R u34 Z2134 34),Z2992,Z4049⟩,⟨(R u82 Z1319 82),Z2285,Z3220,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1383,Z2333,Z3317⟩,⟨Z486,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2629,Z3739⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2011,(R Z2804 u114 114),Z3884⟩,⟨(R u82 Z1115 82),Z2205,(R u127 Z3061 127),Z4122⟩⟩,⟨⟨(R u65 Z225 65),(R Z1415 u32 32),Z2368,Z3489⟩,⟨Z548,(R (R Z1795 u97 97) u103 103),Z2678,Z3791⟩,⟨Z937,Z2057,(R Z2911 u128 128),(R (R Z3925 u32 32) u96 96)⟩,⟨(R (R Z1204 u23 23) u32 32),Z2232,Z3113,Z4156⟩⟩,⟨⟨(R u79 Z328 79),Z1464,Z2435,Z3582⟩,⟨Z624,Z1850,(R (R Z2724 u55 55) u61 61),Z3827⟩,⟨(R u82 Z998 82),Z2102,Z2962,Z3957⟩,⟨Z1274,Z2261,(R u127 Z3166 127),Z1274⟩⟩,⟨⟨(R Z405 u80 80),(R Z1499 u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3682⟩,⟨(R u79 Z660 79),(R u34 Z1906 34),Z2762,Z3854⟩,⟨(R u87 Z1063 87),(R u98 Z2154 98),Z2998,Z4056⟩,⟨(R u82 Z1331 82),(R Z2300 u61 61),(R Z3225 u128 128),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1363 u59 59),Z2311,(R u63 Z3236 63)⟩,⟨(R u65 Z434 65),Z1533,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3697⟩,⟨Z687,(R u98 Z1932 98),(R Z2779 u50 50),Z3863⟩,⟨Z1076,(R u98 Z2163 98),(R Z3013 u114 114),Z4064⟩⟩,⟨⟨(R u65 Z129 65),Z1391,Z2345,Z3333⟩,⟨Z515,Z1746,(R Z2642 u119 119),Z3759⟩,⟨Z790,(R u39 Z2020 39),(R Z2883 u55 55),Z3901⟩,⟨(R u87 Z1158 87),(R Z2219 u111 111),Z3085,Z4130⟩⟩,⟨⟨(R u65 Z237 65),Z1429,Z2375,Z3505⟩,⟨(R u79 Z556 79),(R u34 Z1813 34),Z2690,Z3803⟩,⟨Z952,Z2067,(R (R Z2934 u59 59) u61 61),Z3936⟩,⟨(R u87 Z1218 87),Z2240,(R Z3122 u128 128),Z4167⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1478,Z2458,Z3596⟩,⟨(R Z640 u15 15),(R u39 Z1866 39),Z2744,Z3833⟩,⟨(R u82 Z1011 82),(R Z2114 u97 97),Z2969,Z4040⟩,⟨(R Z1285 u81 81),Z2268,(R Z3198 u61 61),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1369,(R Z2324 u111 111),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨(R u65 Z443 65),Z1545,(R (R Z2615 u55 55) u59 59),Z3721⟩,⟨(R Z720 u80 80),(R u98 Z1943 98),Z2787,Z3873⟩,⟨(R u18 Z1094 18),(R Z2191 u59 59),(R u127 Z3045 127),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨(R Z190 u66 66),Z1397,Z2357,Z3341⟩,⟨Z528,(R u39 Z1764 39),Z2647,Z3764⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2031,Z2901,Z3909⟩,⟨(R (R u87 Z1178 87) u119 119),Z2223,(R Z3094 u59 59),Z4136⟩⟩,⟨⟨Z277,(R Z1441 u96 96),Z2380,Z3546⟩,⟨Z565,(R u98 Z1829 98),(R Z2697 u114 114),Z3809⟩,⟨Z963,Z2080,Z2946,Z3945⟩,⟨Z1248,Z2250,(R u127 Z3153 127),Z1248⟩⟩,⟨⟨Z361,Z1490,(R (R Z2482 u111 111) u128 128),Z3635⟩,⟨(R u79 Z648 79),Z1886,(R Z2749 u119 119),Z3840⟩,⟨Z1032,(R u34 Z2122 34),Z2978,Z4046⟩,⟨(R u18 Z1303 18),Z2273,Z3208,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1376,(R Z2328 u111 111),(R u63 Z3269 63)⟩,⟨(R u65 Z450 65),(R Z1550 u96 96),Z2622,Z3735⟩,⟨(R u79 Z761 79),(R (R u39 Z1982 39) u55 55),Z2795,Z3881⟩,⟨(R u82 Z1109 82),Z2198,(R u127 Z3055 127),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z211 1),Z1404,Z2363,Z3458⟩,⟨(R u79 Z543 79),Z1781,Z2655,Z3786⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2054,(R Z2908 u119 119),Z3918⟩,⟨Z1182,Z2228,Z3105,Z4140⟩⟩,⟨⟨(R Z298 u66 66),(R Z1446 u96 96),(R u63 Z2394 63),Z3577⟩,⟨(R Z613 u80 80),(R u98 Z1839 98),Z2710,Z3817⟩,⟨(R u18 Z981 18),Z2093,Z2959,Z3952⟩,⟨Z1265,Z2256,(R u127 Z3163 127),Z1265⟩⟩,⟨⟨(R Z401 u80 80),(R Z1495 u95 95),(R (R Z2487 u80 80) u128 128),Z3642⟩,⟨(R u79 Z657 79),(R (R Z1900 u97 97) u103 103),Z2755,Z3847⟩,⟨(R u87 Z1051 87),(R u98 Z2145 98),Z2994,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u82 Z1323 82),Z2294,Z3222,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1387,Z2338,Z3318⟩,⟨Z491,(R u98 Z1735 98),Z2635,Z3741⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u39 Z2015 39),(R Z2805 u114 114),Z3885⟩,⟨(R u82 Z1119 82),Z2210,(R u127 Z3062 127),Z4123⟩⟩,⟨⟨(R u65 Z226 65),(R Z1420 u32 32),Z2369,Z3491⟩,⟨(R u79 Z550 79),Z1799,Z2679,Z3792⟩,⟨(R (R Z938 u17 17) u23 23),(R Z2059 u103 103),Z2912,Z3929⟩,⟨(R u87 Z1211 87),Z2233,Z3117,Z4157⟩⟩,⟨⟨(R u87 Z329 87),(R Z1469 u61 61),Z2449,Z3585⟩,⟨Z626,Z1852,(R (R Z2726 u55 55) u61 61),Z3828⟩,⟨(R u82 Z1000 82),Z2103,Z2963,Z3959⟩,⟨Z1277,Z2262,Z3175,Z1277⟩⟩,⟨⟨Z406,Z1500,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3683⟩,⟨Z664,(R u34 Z1910 34),Z2767,Z3858⟩,⟨(R u87 Z1064 87),(R u98 Z2157 98),Z3003,Z4059⟩,⟨(R u82 Z1332 82),(R Z2302 u61 61),(R Z3226 u128 128),(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1364 u59 59),Z2320,(R u63 Z3246 63)⟩,⟨(R u65 Z437 65),Z1534,Z2594,Z3716⟩,⟨Z691,(R u98 Z1936 98),Z2781,Z3864⟩,⟨(R u18 Z1083 18),Z2170,(R Z3015 u114 114),(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1392 u95 95),Z2349,Z3335⟩,⟨Z516,(R u39 Z1751 39),(R Z2643 u119 119),Z3760⟩,⟨Z792,(R u39 Z2021 39),(R Z2884 u55 55),Z3902⟩,⟨(R u87 Z1161 87),Z2220,Z3087,Z4131⟩⟩,⟨⟨(R u65 Z238 65),Z1430,Z2377,Z3506⟩,⟨(R u79 Z557 79),(R u98 Z1826 98),Z2691,Z3805⟩,⟨(R u87 Z960 87),Z2070,(R (R Z2935 u59 59) u61 61),Z3937⟩,⟨Z1224,Z2241,(R Z3123 u128 128),Z1224⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1480,Z2459,Z3613⟩,⟨(R u79 Z645 79),(R u39 Z1867 39),Z2745,Z3835⟩,⟨(R u82 Z1012 82),(R Z2115 u97 97),Z2971,Z4041⟩,⟨(R Z1286 u81 81),Z2269,(R Z3199 u61 61),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1370,(R Z2325 u111 111),(R u63 Z3265 63)⟩,⟨(R u65 Z446 65),Z1546,(R (R Z2616 u55 55) u59 59),Z3722⟩,⟨(R Z721 u80 80),(R u98 Z1944 98),Z2788,Z3874⟩,⟨(R u82 Z1103 82),(R Z2193 u59 59),(R u127 Z3049 127),(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨(R Z191 u66 66),Z1398,Z2358,Z3349⟩,⟨Z532,(R u39 Z1765 39),Z2652,Z3773⟩,⟨(R u82 Z906 82),Z2051,Z2904,Z3914⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2224,(R Z3096 u59 59),Z4137⟩⟩,⟨⟨Z293,(R Z1442 u96 96),(R u63 Z2385 63),Z3572⟩,⟨Z569,(R u98 Z1836 98),(R Z2699 u114 114),Z3810⟩,⟨(R Z967 u81 81),Z2083,Z2948,(R (R Z3946 u32 32) u96 96)⟩,⟨Z1254,Z2252,(R u127 Z3154 127),Z1254⟩⟩,⟨⟨Z374,Z1491,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3637⟩,⟨Z652,Z1887,(R Z2750 u119 119),Z3842⟩,⟨Z1043,(R u34 Z2125 34),(R Z2990 u50 50),Z4047⟩,⟨(R u18 Z1306 18),Z2276,Z3209,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨Z113,Z1381,Z2329,(R u63 Z3270 63)⟩,⟨(R u65 Z452 65),(R Z1552 u96 96),Z2623,Z3737⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R u39 Z1983 39) u55 55),(R Z2801 u114 114),Z3882⟩,⟨(R u82 Z1113 82),Z2200,(R u127 Z3056 127),(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z212 1),Z1410,Z2365,Z3471⟩,⟨(R u79 Z544 79),Z1792,Z2656,Z3787⟩,⟨Z917,Z2055,(R (R Z2909 u119 119) u128 128),Z3923⟩,⟨Z1198,Z2229,Z3111,Z4154⟩⟩,⟨⟨Z300,Z1447,(R u63 (R u39 Z2396 39) 63),Z3578⟩,⟨(R Z614 u80 80),(R u98 Z1840 98),(R (R Z2721 u55 55) u61 61),Z3823⟩,⟨(R u18 Z985 18),Z2094,Z2960,Z3955⟩,⟨Z1267,Z2257,(R u127 Z3164 127),Z1267⟩⟩,⟨⟨(R Z403 u80 80),(R Z1496 u95 95),Z2488,Z3661⟩,⟨(R u79 Z658 79),(R (R Z1901 u97 97) u103 103),Z2756,Z3848⟩,⟨(R u87 Z1052 87),(R u98 Z2148 98),Z2995,Z4054⟩,⟨(R u82 Z1325 82),(R Z2297 u61 61),Z3223,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1388 u95 95),Z2339,Z3325⟩,⟨(R Z509 u66 66),(R u98 Z1736 98),Z2636,Z3745⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u39 Z2016 39),Z2859,Z3886⟩,⟨(R u82 Z1120 82),Z2212,(R u127 Z3063 127),Z4124⟩⟩,⟨⟨(R u65 Z231 65),Z1423,Z2370,Z3493⟩,⟨(R u79 Z551 79),(R u34 Z1801 34),Z2680,Z3794⟩,⟨(R (R Z940 u17 17) u23 23),(R Z2060 u103 103),Z2920,Z3930⟩,⟨(R u87 Z1212 87),Z2235,(R Z3118 u128 128),Z4161⟩⟩,⟨⟨(R u79 Z331 79),(R Z1470 u61 61),Z2450,Z3589⟩,⟨Z628,(R u39 Z1854 39),Z2733,Z3829⟩,⟨(R u82 Z1007 82),Z2106,Z2964,Z3960⟩,⟨Z1280,Z2265,Z3177,Z1280⟩⟩,⟨⟨(R u1 Z421 1),Z1508,Z2525,Z3684⟩,⟨Z669,(R u34 Z1916 34),Z2768,Z3859⟩,⟨(R u87 Z1065 87),(R u98 Z2158 98),Z3004,Z4060⟩,⟨Z1337,Z2307,(R Z3227 u128 128),Z1337⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
