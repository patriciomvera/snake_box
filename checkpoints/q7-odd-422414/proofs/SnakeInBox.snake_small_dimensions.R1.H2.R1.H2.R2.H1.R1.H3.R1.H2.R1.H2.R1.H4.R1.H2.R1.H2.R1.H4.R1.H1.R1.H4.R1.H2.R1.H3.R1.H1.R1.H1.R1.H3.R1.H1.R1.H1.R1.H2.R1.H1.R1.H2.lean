import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2451797 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126458199326806) (lf 90119) (lf 90119)) (lf 32439284424723) (lf 14564368533) (lf 3350935)) (node (lf 5570256915) (lf 33539064487979) (lf 14832853197) (lf 3359083)) (node (lf 8117414157133615890572) (lf 98531217821732469624815622) (lf 1925227) (lf 128653061865496)) (node (lf 11879653543) (lf 1695823) (lf 1941725) (lf 1335416))) (node (node (node (lf 1812062219) (lf 15704342624) (lf 1812062219) (lf 1812062219)) (lf 7852171315) (lf 118761685926086) (lf 3342663)) (node (lf 30238650327047) (lf 4094124085) (lf 53332555800657) (lf 3178869)) (node (lf 6509830175) (lf 14564270279) (lf 13429720636300764741676) (lf 15369207836)) (node (lf 129204361732267) (lf 62127843434573) (lf 3449251) (lf 12214362166))) (node (node (node (lf 86321394720907) (lf 15436021862) (lf 86321394720907) (lf 86321394720907)) (lf 31339772796951) (lf 66526963769369) (lf 3424599)) (node (lf 119307280507017) (lf 4228341815) (lf 1876069) (lf 3441023)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 63228563054643) (lf 827422)) (node (lf 3288702989) (lf 114912656949392) (lf 3440927) (lf 12483035194))) (node (node (lf 113259362508938) (lf 3825655849) (lf 121510733373595) (lf 3375457)) (node (lf 102814874558603) (lf 630857) (lf 127008828350631) (lf 126453501706256)) (node (lf 10847144904496058220550) (lf 1679437) (lf 66528305913909) (lf 14362001443)) (node (lf 96218677297294) (lf 133055538430163) (lf 3309867) (lf 16241279043)))) (node (node (node (node (lf 1327242) (lf 14362280022) (lf 1327242) (lf 1327242)) (lf 92487031301390908245950482) (lf 48934106587207) (lf 3506497)) (node (lf 117108525703317) (lf 94902964506261946789871642) (lf 14832738461) (lf 3244397)) (node (lf 86441664369572614550798358) (lf 127008023109831) (lf 1630362445917470762) (lf 10469228572)) (node (lf 12416589993) (lf 12322848423588720623686) (lf 134156258083004) (lf 13825851470))) (node (node (node (lf 5033385995) (lf 15435874405) (lf 5033385995) (lf 5033385995)) (lf 4094074901) (lf 118211594469526) (lf 3342667)) (node (lf 84023517546404981246148614) (lf 4094009373) (lf 12986944728738600517664) (lf 3342709)) (node (lf 6509830169) (lf 15638077641) (lf 1067481769849749676) (lf 133051376877596)) (node (lf 102816082649227) (lf 53331750412305) (lf 3383707) (lf 12214599734))) (node (node (node (lf 1171471) (lf 16241279088) (lf 1171471) (lf 1171471)) (lf 11437260579666835849238) (lf 119311441666201) (lf 3342681)) (node (lf 7969822190145161576596) (lf 4094107681) (lf 958565) (lf 83572547584016)) (node (lf 1482915) (lf 113813212455051) (lf 1666395090623021106) (lf 917534)) (node (lf 12684992683) (lf 63228026200147) (lf 3178789) (lf 128655343566906))) (node (node (lf 114910844559497) (lf 66524279136281) (lf 120960977551514) (lf 3514795)) (node (lf 102265051635850) (lf 1745101) (lf 127008761233574) (lf 9664659472)) (node (lf 127005875364007) (lf 7315529805) (lf 16443662517) (lf 786467)) (node (lf 3288670225) (lf 6241820755) (lf 3309875) (lf 13825212494)))) (node (node (node (node (lf 4764852231) (lf 126458467762266) (lf 4764852231) (lf 4764852231)) (lf 133603213615283) (lf 12617996333166656897094) (lf 3195205)) (node (lf 17044108140563) (lf 11584834533905444192282) (lf 6510338127) (lf 3457393)) (node (lf 1318945) (lf 1646665) (lf 129207851638955) (lf 100066027552796)) (node (lf 15637749897) (lf 113813078204559) (lf 3187075) (lf 1425509))) (node (node (node (lf 10403045515) (lf 1876080) (lf 10403045515) (lf 10403045515)) (lf 12685058227) (lf 53332287348809) (lf 3457359)) (node (lf 14362787991) (lf 103916399599773) (lf 63229100089443) (lf 3449251)) (node (lf 10805772432) (lf 1663051) (lf 62129454063665) (lf 1425438)) (node (lf 6862972516324592599178) (lf 53331750363153) (lf 3326223) (lf 128655075131446))) (node (node (lf 43432789794827) (lf 100617327796375) (lf 51133398278171) (lf 3490139)) (node (lf 32437673631771) (lf 1441185969646010400) (lf 2007269) (lf 11678122000)) (node (lf 1482925) (lf 129207314800843) (lf 133605898215603) (lf 1425571)) (node (lf 15906250925) (lf 102157552558725185994768402) (lf 3309861) (lf 13825065027))) (node (node (lf 7674638247921714299016) (lf 8120639529) (lf 53332555817037) (lf 3309923)) (node (lf 1286173) (lf 47834058006599) (lf 62129454243881) (lf 11678187544)) (node (lf 1035927981531652258) (lf 14832738507) (lf 66527500640313) (lf 15436374118)) (node (lf 97318524526737) (lf 5973385237) (lf 3424567) (lf 128656685744206)))) (node (node (node (node (lf 92919001391241) (lf 14630715482) (lf 92919001391241) (lf 92919001391241)) (lf 1089973376486105250) (lf 119311441748167) (lf 3342661)) (node (lf 47832447000599) (lf 103366643826842) (lf 6376087583) (lf 3391859)) (node (lf 2214846489) (lf 5973352521) (lf 129207784521898) (lf 117658213859356)) (node (lf 10994520700901422022666) (lf 114363102445710) (lf 3293443) (lf 1425520))) (node (node (node (lf 13624369291) (lf 1876088) (lf 13624369291) (lf 13624369291)) (lf 12416622741) (lf 66526426882073) (lf 3162451)) (node (lf 84628054252200188107210772) (lf 12684992669) (lf 133606435250403) (lf 3416479)) (node (lf 811043) (lf 58829979639883) (lf 1657386792259289136) (lf 13825064990)) (node (lf 3288703019) (lf 114912858284177) (lf 3522841) (lf 12482797626))) (node (node (lf 113809185431691) (lf 101167352037526) (lf 12765570287955625000986) (lf 3277149)) (node (lf 50029859659795) (lf 581699) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 1368103) (lf 981897982156300426) (lf 133605831098546) (lf 12483584058)) (node (lf 96768768688294) (lf 133605092925651) (lf 3309863) (lf 1876035))) (node (node (lf 1812127763) (lf 101717107875993) (lf 12839352759550854397980) (lf 3457383)) (node (lf 8117288054694580748428) (lf 47834057990151) (lf 66528037642281) (lf 117657945423896)) (node (lf 3825606697) (lf 15906513101) (lf 1693419987324829752) (lf 1335408)) (node (lf 32439284441139) (lf 16443416787) (lf 3359035) (lf 119861129461846))))) (node (node (node (node (node (lf 155655) (lf 128657222615126) (lf 155655) (lf 155655)) (lf 63225878470707) (lf 16443482325) (lf 3375425)) (node (lf 5570453523) (lf 33539064487963) (lf 121510733389981) (lf 3391851)) (node (lf 18144022454295) (lf 118211393167559) (lf 59930565173323) (lf 10201464856)) (node (lf 12416524455) (lf 44535523139599) (lf 1941693) (lf 12215238710))) (node (node (node (lf 2885804043) (lf 917600) (lf 2885804043) (lf 2885804043)) (lf 4094107701) (lf 118761685926038) (lf 3162443)) (node (lf 47830836371463) (lf 4094124077) (lf 53332555800609) (lf 3228021)) (node (lf 2214830097) (lf 15638012103) (lf 13429734148748914294828) (lf 126454307012636)) (node (lf 102815948431499) (lf 53331750412361) (lf 3482023) (lf 113261912113206))) (node (node (node (lf 112709673787531) (lf 15704391786) (lf 112709673787531) (lf 112709673787531)) (lf 30239992635415) (lf 103971162662587912732344344) (lf 3473751)) (node (lf 119307280490633) (lf 4228341791) (lf 827491) (lf 3473791)) (node (lf 10773348927599370633250) (lf 99740291233316286277107722) (lf 1666395641519816786) (lf 1875998)) (node (lf 7315267629) (lf 1728595) (lf 3473695) (lf 12483076154))) (node (node (lf 1187857) (lf 3825655833) (lf 120960977617098) (lf 3440993)) (node (lf 120407060603019) (lf 11953940565911115726914) (lf 127558852821190) (lf 128652524994576)) (node (lf 100617059377319) (lf 5436448843) (lf 13724904574675183108148) (lf 14362632278)) (node (lf 1450033) (lf 133055538446547) (lf 3211569) (lf 983107)))) (node (node (node (node (lf 1006706695) (lf 14630518874) (lf 1006706695) (lf 1006706695)) (lf 92487031319405306755432466) (lf 48934106587159) (lf 3522881)) (node (lf 116560313385109) (lf 11584834534455804051498) (lf 995415378645057692) (lf 3285391)) (node (lf 86441664369572614550798350) (lf 117661570236615) (lf 1630362445917274154) (lf 10469269532)) (node (lf 11879653513) (lf 12322848423588720623630) (lf 778303) (lf 14362722390))) (node (node (node (lf 10403029131) (lf 15436914790) (lf 10403029131) (lf 10403029131)) (lf 7852236853) (lf 1777753) (lf 3359055)) (node (lf 118209782161559) (lf 11658617006051033448476) (lf 12986944728738600452128) (lf 3252619)) (node (lf 6509830161) (lf 15638143177) (lf 62129722695761) (lf 10469965852)) (node (lf 129205167055019) (lf 62127843434513) (lf 3162383) (lf 12214640694))) (node (node (node (lf 17043571204107) (lf 983152) (lf 17043571204107) (lf 17043571204107)) (lf 11437260579116744491030) (lf 119311240331416) (lf 3359067)) (node (lf 7969822186296669536392) (lf 4094042145) (lf 1876195) (lf 85771570872336)) (node (lf 1417385) (lf 129207314784459) (lf 134706483716307) (lf 16241279006)) (node (lf 15906218155) (lf 63228026216531) (lf 3195173) (lf 12483166266))) (node (node (lf 114910844690577) (lf 3825639449) (lf 120410617757850) (lf 3539297)) (node (lf 119857237680266) (lf 1876181) (lf 1908841) (lf 85772107743256)) (node (lf 819750800968704162) (lf 5436448781) (lf 1103514964915290292) (lf 1335392)) (node (lf 7583703081) (lf 7852433491) (lf 3391797) (lf 13825253454)))) (node (node (node (node (lf 2617434119) (lf 128657491050586) (lf 2617434119) (lf 2617434119)) (lf 133603213631667) (lf 12617996333166656897046) (lf 3227973)) (node (lf 17044108140551) (lf 103916399583387) (lf 6510338079) (lf 3482023)) (node (lf 18144022470673) (lf 5436416071) (lf 129758144512202) (lf 102265050841116)) (node (lf 1400875) (lf 114363102478534) (lf 3195139) (lf 1876142))) (node (node (node (lf 11476787339) (lf 16241279077) (lf 11476787339) (lf 11476787339)) (lf 12148170901) (lf 66526963769431) (lf 3490127)) (node (lf 1253401) (lf 12685107373) (lf 106993846205060452603936802) (lf 3473785)) (node (lf 319523) (lf 50033081294923) (lf 1657386792527921232) (lf 12214255646)) (node (lf 8633859947400709554314) (lf 62128917192721) (lf 3457297) (lf 12214730806))) (node (node (lf 43432789794823) (lf 828762948696850582) (lf 51133398212635) (lf 3539291)) (node (lf 50029859676187) (lf 1441185969645944864) (lf 1892455) (lf 100065222246416)) (node (lf 1876141) (lf 120410416439435) (lf 134156727894226) (lf 12214255651)) (node (lf 15906349229) (lf 102158438002440724053245970) (lf 3326245) (lf 14362001475))) (node (node (lf 7674638256168252850316) (lf 8120639513) (lf 53332555816989) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 56630151028807) (lf 66527500755017) (lf 100065759117336)) (node (lf 1384489) (lf 15906480331) (lf 1693419988130267224) (lf 15704342563)) (node (lf 97318524493969) (lf 7852499029) (lf 3506487) (lf 13825343566)))) (node (node (node (node (lf 110511187435657) (lf 827488) (lf 110511187435657) (lf 110511187435657)) (lf 1482805) (lf 119311441748119) (lf 3162439)) (node (lf 30238650327059) (lf 103366643761306) (lf 6376054863) (lf 3424627)) (node (lf 53328528793625) (lf 7047094345) (lf 1941613) (lf 119857237147676)) (node (lf 10994736873683535806474) (lf 113813011087502) (lf 3318163) (lf 16241770610))) (node (node (node (lf 13624500363) (lf 128658296356966) (lf 13624500363) (lf 13624500363)) (lf 16443220149) (lf 66526963769429) (lf 3293523)) (node (lf 84628054252200188107210760) (lf 516155) (lf 1053968771944571042) (lf 3359103)) (node (lf 1368227) (lf 50033081278475) (lf 1990771) (lf 14362001438)) (node (lf 4094009387) (lf 114912791199944) (lf 3490077) (lf 113262180548666))) (node (node (lf 113811198713999) (lf 100617260679318) (lf 12765570287955624935450) (lf 3293533)) (node (lf 32437673615371) (lf 614467) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 56628540153895) (lf 1053955576194228362) (lf 2007157) (lf 1335363)) (node (lf 792729753094504590) (lf 133605361361107) (lf 3326247) (lf 15435874371))) (node (node (lf 3422740499) (lf 101717040857256) (lf 12839366271999003951132) (lf 3539303)) (node (lf 8117414157133615939732) (lf 56630151012359) (lf 108807751456828358694338600) (lf 119856968712216)) (node (lf 3288670217) (lf 14027432077) (lf 2007277) (lf 16241279011)) (node (lf 63225610018867) (lf 14295916693) (lf 3391803) (lf 14362083414))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362214486) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225610002451) (lf 9003002018649834406036) (lf 3440961)) (node (lf 46732801122323) (lf 33539064422427) (lf 14832853149) (lf 3457387)) (node (lf 18144022421519) (lf 127007486189767) (lf 58830516477995) (lf 133051108442136)) (node (lf 11342766217) (lf 44535523106831) (lf 1810621) (lf 12483674170))) (node (node (node (lf 5033287691) (lf 16241279072) (lf 5033287691) (lf 5033287691)) (lf 3825639445) (lf 972895731106496662) (lf 3195211)) (node (lf 47832447049751) (lf 4094124061) (lf 53332287299617) (lf 3277173)) (node (lf 6509830173) (lf 13490512009) (lf 15906726093) (lf 128653330300956)) (node (lf 129205167038635) (lf 62127843434569) (lf 3514795) (lf 117659958689846))) (node (node (node (lf 95118293082253) (lf 133056611369066) (lf 95118293082253) (lf 95118293082253)) (lf 11437260579666835947558) (lf 103972048106303450790821912) (lf 3490135)) (node (lf 6789122479188201341064) (lf 4228309023) (lf 860261) (lf 3506559)) (node (lf 1384611) (lf 120410416455883) (lf 1666395641519816754) (lf 15435874334)) (node (lf 7315365933) (lf 50033618231379) (lf 3490079) (lf 15369453626))) (node (node (lf 44533509398543) (lf 8120639543) (lf 990912328639266970) (lf 3473761)) (node (lf 120409073885339) (lf 1679561) (lf 127558852821158) (lf 9664593936)) (node (lf 127005338443943) (lf 6241755211) (lf 13724918087123332661300) (lf 14630469667)) (node (lf 3288702993) (lf 1744981) (lf 3162419) (lf 117661569302606)))) (node (node (node (node (lf 1543626759) (lf 14630559834) (lf 1543626759) (lf 1543626759)) (lf 102816619602099) (lf 48934106488855) (lf 3547567)) (node (lf 116560313417877) (lf 11584834534455804051482) (lf 6510338139) (lf 3375473)) (node (lf 86441664369572614550765582) (lf 126457663258823) (lf 1630361895557480490) (lf 10940022812)) (node (lf 15637815465) (lf 12322848423588720590862) (lf 25636356158) (lf 14631157850))) (node (node (node (lf 11476770955) (lf 15704342629) (lf 11476770955) (lf 11476770955)) (lf 93091568025198314593337364) (lf 53332287348821) (lf 3408207)) (node (lf 12215058583) (lf 103916399665309) (lf 12986944728738332016672) (lf 3375481)) (node (lf 88521223381137) (lf 14564270217) (lf 62129722695729) (lf 286750)) (node (lf 129204361715851) (lf 62128917192781) (lf 3211535) (lf 15369420854))) (node (node (node (lf 17043571204103) (lf 16241328242) (lf 17043571204103) (lf 17043571204103)) (lf 101717107957927) (lf 1794139) (lf 3391835)) (node (lf 7969822190145161576584) (lf 3825606689) (lf 1908965) (lf 9663922192)) (node (lf 1482921) (lf 120410282221707) (lf 134706483716275) (lf 983070)) (node (lf 12685025453) (lf 50033618214931) (lf 3227941) (lf 133053390143546))) (node (node (lf 6493974569610265067656) (lf 8120639541) (lf 1810525) (lf 3162467)) (node (lf 119859250954395) (lf 125358554317000) (lf 66528037642343) (lf 10200793112)) (node (lf 1035923583082487970) (lf 7315628109) (lf 66528306077785) (lf 1876003)) (node (lf 7583703057) (lf 6241853525) (lf 3359031) (lf 15369617486)))) (node (node (node (node (lf 4764917767) (lf 14630649946) (lf 4764917767) (lf 4764917767)) (lf 837769598330101922) (lf 12617996333166656798742) (lf 3260741)) (node (lf 30238650343447) (lf 846779546229620890) (lf 6376087639) (lf 3506545)) (node (lf 2214846493) (lf 5973286983) (lf 129758144512170) (lf 10469531676)) (node (lf 58827831877675) (lf 936862535504150670) (lf 3227907) (lf 15436464230))) (node (node (node (lf 13624270987) (lf 16242221170) (lf 13624270987) (lf 13624270987)) (lf 16443154611) (lf 53332287348761) (lf 3539279)) (node (lf 31338296188951) (lf 12685107357) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 352291) (lf 58829174317131) (lf 1657386792527921200) (lf 12482723870)) (node (lf 8633913990596238000266) (lf 101553310987325458780586000) (lf 3211543) (lf 133053121708086))) (node (node (lf 9961593089371192508422) (lf 101167352135846) (lf 50033349713947) (lf 3178845)) (node (lf 50031738724379) (lf 1441185969377509408) (lf 57731273482311) (lf 102264245534736)) (node (lf 1876149) (lf 129206509461643) (lf 134156727894194) (lf 12215148598)) (node (lf 97318524477583) (lf 102158438020455122562727954) (lf 3162407) (lf 14630469699))) (node (node (lf 7674638256168252833928) (lf 94300641405253634983526424) (lf 53332555767837) (lf 3359079)) (node (lf 85837127663781805736280076) (lf 56630687899719) (lf 66527500754985) (lf 102264782405656)) (node (lf 3288670247) (lf 13758980237) (lf 1693419988130267192) (lf 15704809578)) (node (lf 97318323159184) (lf 14564368595) (lf 3522871) (lf 133054732320846)))) (node (node (node (node (lf 109962438246537) (lf 1876064) (lf 109962438246537) (lf 109962438246537)) (lf 3825639475) (lf 119311441649815) (lf 3211591)) (node (lf 47830836371475) (lf 102816283967642) (lf 6376054815) (lf 3473779)) (node (lf 2214846481) (lf 7047159881) (lf 62129722712141) (lf 10469769244)) (node (lf 102816082665643) (lf 1712209) (lf 3326211) (lf 1425528))) (node (node (node (lf 7453250302387237781643) (lf 15435956326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1499191) (lf 66526963769417) (lf 3342675)) (node (lf 84122774184073) (lf 516151) (lf 1089997568963535010) (lf 3383707)) (node (lf 1400995) (lf 58829174300683) (lf 64329148555315) (lf 14630469662)) (node (lf 7315234859) (lf 114912791199888) (lf 3359007) (lf 117660227125306))) (node (node (lf 113811198697611) (lf 1515577) (lf 12765570287405265141786) (lf 3342685)) (node (lf 50029859659787) (lf 680003) (lf 1612345848116068390) (lf 9664462864)) (node (lf 56628540137479) (lf 1053962173263995018) (lf 66528306159701) (lf 13825064995)) (node (lf 96768768688270) (lf 133605361377491) (lf 3195179) (lf 15704342595))) (node (node (lf 5570224147) (lf 101716906541208) (lf 14832853205) (lf 3309929)) (node (lf 8117414157133615939724) (lf 98530627489893313900199942) (lf 108807751488355205353373736) (lf 10201333784)) (node (lf 7046832169) (lf 15906611405) (lf 2007261) (lf 16241680498)) (node (lf 32439150206995) (lf 14832836821) (lf 3522875) (lf 14362124374))))) (node (node (node (node (node (lf 1335435) (lf 133055269191766) (lf 1335435) (lf 1335435)) (lf 63225878437907) (lf 1761367) (lf 3473729)) (node (lf 99516339658901) (lf 32439015923739) (lf 14832803997) (lf 3178861)) (node (lf 17044242358287) (lf 127008023060679) (lf 1630362445917470794) (lf 10201530392)) (node (lf 15637749927) (lf 43435743043599) (lf 16443482301) (lf 1425475))) (node (node (node (lf 2885902347) (lf 983136) (lf 2885902347) (lf 2885902347)) (lf 7852204085) (lf 118761685827734) (lf 3244363)) (node (lf 47832446984199) (lf 4094074909) (lf 12986944728738600517712) (lf 3309941)) (node (lf 2214797329) (lf 14564335817) (lf 15906726061) (lf 10469900316)) (node (lf 129204227498123) (lf 62128917192783) (lf 3547567) (lf 119858981978166))) (node (node (node (lf 112710479126669) (lf 15704457322) (lf 112710479126669) (lf 112710479126669)) (lf 11437260579666835947542) (lf 119311441764505) (lf 3211609)) (node (lf 7969714099905612644488) (lf 4094107697) (lf 893029) (lf 3539327)) (node (lf 1417379) (lf 129206509478091) (lf 1666395641519685682) (lf 15704342558)) (node (lf 11879686315) (lf 63227757764691) (lf 3522847) (lf 126456320278586))) (node (node (lf 82209907429036952849072140) (lf 66524279136297) (lf 120960977617050) (lf 3490145)) (node (lf 120409073868939) (lf 1745097) (lf 127558852591782) (lf 133050571571216)) (node (lf 127005875314855) (lf 6241787981) (lf 16443662549) (lf 14631067738)) (node (lf 7583703085) (lf 5973385299) (lf 3277107) (lf 119860592590926)))) (node (node (node (node (lf 2617368583) (lf 15369715802) (lf 2617368583) (lf 2617368583)) (lf 133602945179827) (lf 47834326425623) (lf 3178821)) (node (lf 1237015) (lf 11584834534455803985946) (lf 6510338135) (lf 3441009)) (node (lf 86441664369572064459407374) (lf 126458200129735) (lf 130307900334283) (lf 11678220316)) (node (lf 15637881001) (lf 12322848423038629232654) (lf 3162371) (lf 1425504))) (node (node (node (lf 13624254603) (lf 917605) (lf 13624254603) (lf 13624254603)) (lf 12416622771) (lf 66526426882133) (lf 3440975)) (node (lf 14362542231) (lf 12685107381) (lf 1859683) (lf 3424633)) (node (lf 10805805200) (lf 15638012041) (lf 62129722499121) (lf 1335326)) (node (lf 129205167022219) (lf 62128917192777) (lf 3244303) (lf 126456051843126))) (node (node (lf 43432789811215) (lf 101717107859607) (lf 51133398278219) (lf 3440987)) (node (lf 1269787) (lf 1441185969646010416) (lf 1941733) (lf 10939924496)) (node (lf 1876137) (lf 129206375243915) (lf 134706483585203) (lf 1425443)) (node (lf 11879686285) (lf 63228026183699) (lf 3260709) (lf 12483231802))) (node (node (lf 7674566190327676371080) (lf 3825541145) (lf 53332555817045) (lf 3260771)) (node (lf 119859250946186) (lf 1630279) (lf 62129454243913) (lf 10939990040)) (node (lf 1035927981128999074) (lf 14027432139) (lf 66528305946681) (lf 15435874339)) (node (lf 11216124826914660876304) (lf 7852466261) (lf 3408183) (lf 126457662455886)))) (node (node (node (node (lf 4765048839) (lf 133055537627226) (lf 4765048839) (lf 4765048839)) (lf 1089971177462849698) (lf 12617996332616565440534) (lf 3293509)) (node (lf 47830836387863) (lf 103366643826858) (lf 6376087631) (lf 3539313)) (node (lf 53328528793629) (lf 7047028807) (lf 129758144315562) (lf 113260167282716)) (node (lf 58827831861259) (lf 114363102478478) (lf 3285391) (lf 15704899690))) (node (node (node (lf 11476885643) (lf 983141) (lf 11476885643) (lf 11476885643)) (lf 12685090997) (lf 66526426882121) (lf 3244369)) (node (lf 48932092846103) (lf 12685058205) (lf 106994141370980030466244642) (lf 3219847)) (node (lf 417827) (lf 58829979623499) (lf 1657386792527724592) (lf 548894)) (node (lf 1417261) (lf 114912858316945) (lf 3490073) (lf 12214796342))) (node (node (lf 96216999387275) (lf 101167352135830) (lf 12765570287955625001034) (lf 3244381)) (node (lf 32437673615379) (lf 1441184869865881632) (lf 57731273482279) (lf 113259361976336)) (node (lf 1026919682631073954) (lf 129207314768011) (lf 134156727763122) (lf 12482723875)) (node (lf 792729753094504590) (lf 120410953392339) (lf 3211559) (lf 786499))) (node (node (lf 1812111379) (lf 101717107974297) (lf 53332555702301) (lf 3424615)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 66528037642313) (lf 113259898847256)) (node (lf 3825541159) (lf 14832771277) (lf 1693419988130136120) (lf 917539)) (node (lf 1466419) (lf 14832804051) (lf 3211577) (lf 13825409102)))) (node (node (node (node (lf 1138699) (lf 15435874400) (lf 1138699) (lf 1138699)) (lf 4094074931) (lf 118211661586583) (lf 3293511)) (node (lf 47832446984211) (lf 1548349) (lf 6375989279) (lf 3506547)) (node (lf 53328528793617) (lf 14027399367) (lf 62129722712109) (lf 10469810204)) (node (lf 96218878664843) (lf 53331750412365) (lf 3350935) (lf 102266795671606))) (node (node (node (lf 1155085) (lf 133056342933606) (lf 1155085) (lf 1155085)) (lf 31339772796967) (lf 53332287234073) (lf 3359063)) (node (lf 119307280507029) (lf 516127) (lf 1089999767986790562) (lf 3408255)) (node (lf 1466531) (lf 58829979607051) (lf 64329148424243) (lf 786462)) (node (lf 4094042157) (lf 114912791167120) (lf 3408159) (lf 119859250413626))) (node (node (lf 95667176464522) (lf 3825655861) (lf 121510733439179) (lf 3318163)) (node (lf 50031738740763) (lf 811075) (lf 1612345298024710182) (lf 15369109520)) (node (lf 10846928731713944436742) (lf 1053962173398212746) (lf 66528306159669) (lf 13825761358)) (node (lf 96768768655502) (lf 119861130461395) (lf 3244331) (lf 917571))) (node (node (lf 3422773267) (lf 1531963) (lf 121510733455517) (lf 3342697)) (node (lf 8117414155484147122316) (lf 98531217785703672605851654) (lf 128108407095464) (lf 126454038577176)) (node (lf 7046897705) (lf 8707854109071898132620) (lf 2007229) (lf 983075)) (node (lf 63225878454323) (lf 16443449557) (lf 3277117) (lf 15369683030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1482427c3dd0841 0x7b43684851898e 0x14e40e1852090a7 0x12441c448558a66) (w 0x131c42a4857874e 0xb7c26c48558a66 0x153c211485985b2 0x2014055885b84ae)) (q (w 0x10ac21987030f66 0x15cc12e827304ca 0x21762ad884b0aea 0x217e099813909b5) (w 0xd1c430c32705d9 0xe5a431c39b0732 0x22432c39b063e 0x214c29c486786aa))) (q (q (w 0x1a4433c84d9107a 0x19d426c879490d3 0x214c29c868d0b52 0x21ac42e882290d7) (w 0x217643485a30d66 0x16f2434c6bd0ce9 0x21be301886d8d7a 0x48406f82d50212)) (q (w 0x1d143e3848d057a 0x15c427688110f5e 0x214c3ce84ed103e 0xe741db885d0f32) (w 0xcc0d681af072e 0xc2417780ab0012 0x15f423184af0a2e 0x144c2a58423011e)))) (q (q (q (w 0x159c18182ed068e 0x2176215857b09a2 0x21c640f84ed104d 0x13b4439c4410dfd) (w 0x21de35e860290eb 0xa94084886f05a5 0x123409082bf01be 0x20643a687cf0e56)) (q (w 0x21d6429887110ea 0x212c41184410e05 0x3fc1db887490f3 0xdc0d7802d072e) (w 0x145c04580090066 0x22e43c808f068e 0x3fe15f80df0211 0x1d343e7848d0242))) (q (q (w 0xcc02f48759032 0xe5c1ce886a90f7 0x22435c87910f6 0xedc1cb887d8066) (w 0x144c257808b10d6 0xe5a045c3470a2e 0x169c305486b876e 0x207a43fc2d50c17)) (q (w 0x1822439c84110e6 0x22062e282d50b4a 0x22c441c1ad0011 0x152c211846310ba) (w 0xbb41a385170a26 0x134417783090606 0x159c2bf857d0af6 0x1aba045c42b0ad2))))) (q (q (q (q (w 0x219c289485d8d62 0x1084443c54b110b 0x22e2bd842b0116 0x1f02444c1ed05a9) (w 0xc9c225488b81be 0x144c1c9854b0842 0x138a446c5670af6 0x219c446488f8972)) (q (w 0xd1c0198516911b 0x112443182ed0012 0x112417648638842 0x134444388629123) (w 0x1e0a431c5670af6 0x1ac43314887857a 0x225625688938d5e 0x225e09084930959))) (q (q (w 0x1b3427681ed0a71 0x198c34788970e8a 0x226e27685729133 0x1982431c8631119) (w 0x225c086888d90da 0x225c02d8730913b 0x1abc2d086631132 0x1b142c648999136)) (q (w 0x1714450c5a5113f 0x1632452c10d1147 0x1ab4453c5a90d76 0x22ae35e86609153) (w 0x1d3443a888d112d 0x198435e86ba915b 0x22c625688af8b1a 0x1364459c8690d59)))) (q (q (q (w 0x17e245ac4ed1136 0xecc36645f98d7a 0x220c3ce48b78e92 0x197c2e84883916a) (w 0xb8c45cc1430c2e 0x22f645485769177 0x22fe24682bd04ca 0x220c42588150f66)) (q (w 0x22fc3d748838ab6 0x156c44188411022 0x12bc28b830905de 0x15f4231857b0a26) (w 0x134418182ed068e 0x22fe2d186789107 0x6bc00448c189be 0x55c0d0816c9187))) (q (q (w 0x231612d82570306 0x22b43cc88b50f29 0xcc0d68397073a 0x230c462808f0012) (w 0xc24177855b1106 0x15ec28984af0a2e 0xbb41a3857d08c6 0x207a441c4d10606)) (q (w 0x220c4118827116a 0x144c257854b0a9a 0xc2418182ed068e 0x1344045886305de) (w 0x15a42b3857b0ab6 0x4f40a085148117 0x220e454889a90c7 0x22162bd88631109)))))) (q (q (q (q (q (w 0x6bc08480df0f79 0xd542d085170b82 0x2433b8121057e 0x56404784db0e76) (w 0x15d412e825504ae 0xe6a456c4ed10c6 0x163243ec51110fa 0x21f414b87bd0576)) (q (w 0x19d435d84d905de 0x218c45686ad0b52 0x118a43ec4ed095e 0x22a42ba48ad86a2) (w 0x1e92461c2bd04ca 0x1fe424688c310fa 0x153440084ed115a 0x201444284b90a96))) (q (q (w 0x156c04588090ff6 0x15ec431857f0afa 0xe7422088968117 0x2ac1c987010e8e) (w 0x10ac44c487d883e 0xe4c2138885873a 0x56426e82ef0736 0x226627684d304b6)) (q (w 0x12409482bf0219 0x2ac1cd87010e8e 0x19d444c808f083e 0x97412b45bd8b7a) (w 0x1ab443e85751133 0x13b42de85a90cc2 0x59c19484fe8b7b 0xc2427484e30726)))) (q (q (q (w 0x156c26885bd1076 0x16f641088471086 0xca443ec18709fd 0xc2427484e30726) (w 0x16f446187b0918b 0x211c276855b0ab2 0x134440188c51076 0x22c410848d1086)) (q (w 0xe6c44283928b7b 0x2ac3d848858842 0x110413284230e02 0x13b444d85750856) (w 0x1d1c09084a89187 0xebc171843b08de 0x1644307868710aa 0x1a3c26c84b70cda))) (q (q (w 0x16a42d086750cc6 0xd8446186ad0d5e 0x2214177830305da 0x156c24685bd0a9e) (w 0x1f743b985670a76 0x211c2768821105a 0x134440188c51076 0x118a2dec08b1086)) (q (w 0x16f4409868f87ba 0x16f604588030afa 0x2242ac3530011 0xdbc4304885806a) (w 0x2214462c3991187 0xd2400448858842 0xc0c464c2ed118f 0x159c26888851197))))) (q (q (q (q (w 0x16f404588030eea 0x231e3ba88c6919b 0x1aec467c6bd0d19 0x20ec276858d0a72) (w 0x1b8c27182bb03da 0xe741dc83290f92 0xd401c83990532 0x232c463835d05da)) (q (w 0xf742a78813091a 0x15fc26885bd119a 0x211c42187750ace 0x16f604588031042) (w 0x2272463c2e506b9 0x1ec43a3812b057a 0x112c1db80ab0dc6 0xe74193848d05da))) (q (q (w 0xe6c1c988130092 0x10ac047888508c6 0x152c18484210852 0x208440185bd0976) (w 0x15f4268808b0eea 0x5a43cb408b8ace 0x13ac2dec7b109ce 0x15dc2b9883b04ca)) (q (w 0x198c2d086af1136 0xbb2442c12b095a 0x1b8c44ec3b70772 0x13441c9839d110a) (w 0x6dc0a148858ab6 0x166c0b385d102ae 0xb8c3d8861704b2 0x974132826d09ee)))) (q (q (q (w 0xf14047883b02fe 0x105444d85770ae6 0x168431f86af0822 0x12b433086630b52) (w 0xd841db86e30256 0x13441ce831f05da 0x1f743ba87730ab6 0xbbc2478433105a)) (q (w 0xc141bf82ec836f 0x226c033883b007e 0x16842d186af0b66 0x7b425686630cca) (w 0xfe2ad84d10256 0x19e371805b0f2d 0x1242478433007e 0xfc1d98066807f))) (q (q (w 0x204c44281b7072e 0x159c2be857b08c6 0x211c21988430ad2 0xfe0458821091e) (w 0x19e41d83051191 0x134435681b79136 0x19a2cdc7750ab6 0x164433684b7116a)) (q (w 0xebc1d682e30c1e 0x1dcc29d855b09a2 0xbbc41687dd0eea 0x168435781b680cf) (w 0xf1403384ad0cc6 0x166c2d4863f0822 0x1dd42b3855b09a2 0x123c42384331086))))))) (q (q (q (q (q (q (w 0xbbc01f808b1042 0x6de090874680cf 0x1dd442a881300ce 0x16f2033c03f1042) (w 0x226c2bb883b04ca 0x12b433185a10d5e 0xee419486e30256 0xd241cc82ed073a)) (q (w 0x242ad84d1006a 0x1dd42b3803f00ce 0x123c42384331086 0x12b201fc08b1042) (w 0x4841ce85a90cc2 0x10443a383970c7e 0x221423482ef0062 0xf0c1ef800906a6))) (q (q (w 0x2084219848f007e 0x15f43ba8843108e 0xfe04584070ace 0x19e1cd8865061d) (w 0x145c28980330972 0x166e203800906aa 0x1a222d4c5a70b8d 0x14842e685b38d56)) (q (w 0x16cc30945bd8286 0x782290c2e30a42 0xe7445845b38356 0x1abe10982968b8f) (w 0x15ec431859b0115 0x11cc393403f807e 0xbbc1cd408b902a 0x1b8e15287268b37)))) (q (q (q (w 0x215616882a50e35 0x218e15d82bd0f3d 0x484442c0df0215 0x2316462839a916b) (w 0xd4c1cd803108d1 0x139c0c782549193 0x124c39e48cb82ce 0x126439f48cd891a)) (q (w 0x1b72466c8cd1016 0x1e12468c121023a 0x10cc45848d38576 0x23563de87c10f9e) (w 0x12b446bc5710a71 0x180c330868d05aa 0x236e09f800891b3 0x17242f2c6b50bc9))) (q (q (w 0x912104c1430412 0xc9c21348dd84ca 0x233c33a48df863e 0x180a470c5330ceb) (w 0xfd446148e38bf2 0x239e355861291cb 0x432474c16909c9 0x23ae15f82d310de)) (q (w 0xb4a476c7630011 0x19a433348ef8576 0x18c6349863091e3 0x17c2319c6690c65) (w 0x223425545a18b42 0xb0616087348be3 0x192a479c0e30011 0x23d6330864b8d7a))))) (q (q (q (q (w 0x1efa47bc6b90bf5 0x22479c75911e6 0x39407087678ece 0x1dac00448f391e6) (w 0x1d663ac800891f3 0x163247dc3090725 0xd1423446c18d82 0x111c44848fd8902)) (q (w 0x17b635e85ec9123 0x17ca477c60b11dd 0x171412488ff8b4a 0x190635886409203) (w 0x18fa481c4150b82 0x16842e049058d7a 0x171447f824a920f 0x1d563aa800891ff))) (q (q (w 0x18ba484c6930d85 0x994404490b8c82 0x5a412d490d8f4a 0x244624082ec921f) (w 0x1ea43d284330f6d 0x16962d285c49227 0x17163d48265104d 0x50c2fb86b70b95)) (q (w 0x82c2cb85e68bef 0x1d8c0ab45978b9e 0x183c17145e78ffe 0x50c2cf85d28ec7) (w 0xb8c11288b88b3f 0x6a402e81e0844b 0x2401881e08ba7 0x67414d8297049a)))) (q (q (q (w 0x22e615e87328fff 0x245624e848f0e7d 0xa5a48bc4d10aa9 0x1ef248cc299006e) (w 0x96a247c7c1091e 0x76248dc13b027e 0x6ac28b491d8356 0x248601b8008923f)) (q (w 0x18aa491c4b90a29 0x249e33089258d7a 0xe62494c6b90c99 0xd402f492b8606) (w 0x1cc2496c3990726 0x118a497c789093e 0x5a4273493186a6 0x24d60b481e09267))) (q (q (w 0xe641cb830f0076 0x21dc35d493780ba 0x1c8a43bc58d05a6 0x2249cc7c7054a) (w 0x1cc22e9c7350ba6 0x13b426e493b857e 0x24fe3a28749127b 0x250615f88810219)) (q (w 0x13b449f86750a71 0x9d249fc7450e92 0x2213ac8370bee 0x246c00445f78ea2) (w 0x1d7e3af80089237 0x24543fd84930e75 0x207c2498744922b 0x251625887469287)))))) (q (q (q (q (q (w 0x12c441049478e96 0x251c24988251293 0x2536119808c9297 0x253e3a184931039) (w 0x1dae3b584930e5d 0x154a49fc93f0e99 0x7724a8c4cb09a2 0x255602e89538352)) (q (w 0x1b120b6c13b02d9 0x168c34846c58cd2 0x1e2c219879c92af 0xb9c17483c092b3) (w 0x1a0635e86808783 0xd7234dc6b10d35 0xcc036495b86de 0x1ae42f7495d805a))) (q (q (w 0x1ab42bc495f8d32 0x258e1ce839892c3 0x259611782370531 0x17244b3c6b50b1d) (w 0x1a624b4c143000a 0x56426f46998d72 0x236200808c92d7 0x211a200c32d0039)) (q (w 0x163c002496d84ca 0x71c0da458f8b22 0x98c13287068b23 0x25be132878284c7) (w 0x12f22d3c5a70bf9 0x146225ec1410996 0x14622fec0370072 0xb524b8c033006a)))) (q (q (q (w 0x233c315497384ca 0x168e2d186068c57 0x233e24884930e71 0x233c3f4849f0e7d) (w 0x25d64668351119f 0x1a424bbc1ab03b9 0xecc29c45a38b46 0x1bb424986fc92f3)) (q (w 0x1ea4249873292f7 0x25fe101854892fb 0x118c488c47d1221 0x1dae3b580089303) (w 0x260e3c784930e61 0xc0c488498580ba 0x1a163498684930f 0x26260e481cd03b9))) (q (q (w 0xa324c5c18103b9 0x1ae4341498d8406 0x18e635a86388d07 0x1ad4311498f8c1e) (w 0x22262c588888c47 0xc324c8c9050d19 0x264e21484230642 0x19da4cac3dd08d5)) (q (w 0xc241cd46778d62 0x265e01883968d63 0x108c4ccc3fd05d9 0x108a4cdc37711be) (w 0xdc4233499d8642 0x26860a881f4933f 0x96a472c8e5084d 0x52c13e49a383ee))))) (q (q (q (q (w 0x14e433a84dc934b 0x269e2ad85748ceb 0x5b24d4c6850a15 0x1bbc004416d8306) (w 0x144b3860e8ddf 0x8044b4460f85c6 0x514004496783f2 0x26ae109825a828b)) (q (w 0x1e324d6c2130539 0x12ea4d7c78b092a 0xc8418544bb8996 0x26ce1d984ac9363) (w 0x1a524dac0390735 0xf7421146958cd2 0x26764ce8428936f 0x11aa2cbc5970285))) (q (q (w 0x25c084499f933e 0x84c2ac49b9893a 0x26f627084bc9377 0x12a22dfc6b90b7d) (w 0x24a435f49bf915e 0x270e2c684571383 0x2716199833b0c1d 0x271e194831f09cd)) (q (w 0x119c231803906b5 0x8d42a7856a9393 0x143414385488a9f 0x16fe2df864c8ad7) (w 0xed417188e70c6d 0xf341e2860e876b 0xce4069845a8c6f 0x239e44684ac8c9b)))) (q (q (q (w 0x272e16180d10211 0x13b422088950af1 0xdc1bb8468912b 0xd4c02e81dd072e) (w 0x25c21a8902939b 0xf5c1ac49cf9372 0xc2421449d185da 0x262e4c581e093a7)) (q (w 0x12a24cbc039132d 0x194247ac45911ea 0x180431448a19142 0x18a600283410b3a) (w 0x144a4eac2130f09 0x27661a389d78a4a 0x21aa333c6950ccd 0x84c2aa4695868a))) (q (q (w 0x2776090873093b7 0x277e2ad81f70aad 0x91a4f0c2990f09 0xb1445749e3920e) (w 0x239e473810893cb 0x4224f3c3a70a65 0xb1405289039206 0x27ae08d873093d3)) (q (w 0x26b24f6c0410079 0xe8c25649ef835e 0x19841d884ac93e3 0x1aec23886bd05c6) (w 0x180430c858d137e 0x28c04e80050b3a 0x27ce3c8874f0f0e 0x198425683a70f31)))))))) (q (q (q (q (q (q (q (w 0x27d62c686bb0d7a 0x1b162c686c50c89 0x228c07f49f7882a 0x1afe35f858c9147) (w 0x1cc43c288d31145 0x27ee15a870e93f3 0xb8a4fec6670a65 0x32437846198c32)) (q (w 0x27e205ac0b50222 0x27fe39884990236 0x11c431488a108b9 0x180431e83d311ea) (w 0x24c04880050b3a 0x111c37889ff0236 0x14043a787870846 0x234c246840707ca))) (q (q (w 0x23d63c2873101be 0x23c05589ff0de1 0x23d600f838111ea 0x13642c689090cf1) (w 0x1bc233cc79909da 0x110421189098156 0x243c788f50856 0x1e742b385570426)) (q (w 0x15e247ac53b0ea2 0x1e6427684d91166 0x9a421482ef0f2a 0x10ac22386f1015a) (w 0x159c2a984af0f06 0x1b0e361858c9167 0x123433cc6790f29 0xbbc3988783058a)))) (q (q (q (w 0x154c25788b30842 0x1e3447a879d0ace 0x238647084d89167 0x12b2459c8b30f1d) (w 0x164368811f13ca 0x1e0c1ce87310bee 0x27cc4fc48f592b2 0x1cc446986d1023e)) (q (w 0x84c004801f00b2 0xf943a8855711ea 0xe6c4ac85670f16 0x26bc3c7830f0726) (w 0x27d2459c78d1166 0x1bc424b88870252 0x23d410989fe91eb 0x111c3c785570de2))) (q (q (w 0x1084047842b07fe 0x22ac25348f58852 0xe9c47048ab8d76 0x19a432248e189da) (w 0x29416289f68c8b 0x12bc4708798935f 0x146c17b85670aa6 0x27960d788da91c3)) (q (w 0x1e3c3ce88e10f15 0x22cc3c4830d11ea 0x1b1a459c7950f1a 0x23862c682910b4e) (w 0x22ce459847d08c5 0x219a47ac8670f11 0x159c2a949f38ea2 0x22ce459850f13eb))))) (q (q (q (q (w 0x1b1c2fac60d0be9 0x26fa4fbc58d048e 0x199c25349f98252 0x12e44fa49ff8a66) (w 0x219c18548b39166 0x10824fac51909c6 0xc3c1c94a01861a 0x12ac446810a9407)) (q (w 0x1b4406f83b3023e 0x2402c873111a6 0x12343a883970092 0x1494176488d8f0a) (w 0x22ce3c988b3140b 0x281e01989e50361 0x13940b389e50429 0x282e4ee84aa9413))) (q (q (w 0xbdc29989910821 0x23c05a4991874e 0x15e420984ad04ba 0x1a4c35986430cca) (w 0x280c1ce85330d22 0x1e2c4ac89910f12 0xbb41ec83fb07ea 0x1e643ce84ed0a4a)) (q (w 0x22cc1e1851b0f26 0x2d63c7848d0f2a 0x2564276899111e9 0x146c3a887990f3a) (w 0xf643c5848d0786 0x22cc3c9837305da 0x2d63c780b50f2a 0x2812359c0a50211)))) (q (q (q (w 0x22cc05a878d07b6 0xc3421340b58f26 0x185c32f86a691eb 0x13624c8c2e30ac6) (w 0x62412c4a0389da 0x198c3208412941b 0x28460b384e4941f 0xb8a490c92108d1)) (q (w 0x248428c46138c26 0xf6c176837306fa 0x28163c98a049243 0x52c0e584ff13e9) (w 0x1394107816a93eb 0x2822509c4ff02ae 0x129a504c14d0972 0x223435e839d0cc2))) (q (q (w 0xbbc20889e50c7e 0x284c504818709d2 0x12343cc87930ea2 0x138a446c4b90a32) (w 0x27fc27589e58616 0x223250ac789074e 0xf0c28d8a1510ce 0x25643c5848d0f32)) (q (w 0xf644fa83f90aaa 0x2d425c88b3140a 0x12b2446c7510f26 0xe7407c86610222) (w 0xe5c01b802d0d7a 0x104450380090c7e 0x28240c384e905de 0x284c43384b90a32)))))) (q (q (q (q (q (w 0x190c208402d8972 0x13a434882ef0d26 0x13ac27f81870a66 0xb43c483a713ca) (w 0x27d444684730e1e 0xfdc3c589590aaa 0x28141ec83fb07f2 0xf0c28d87930ea2)) (q (w 0x1e6405a84b91166 0x21f4274402d891a 0x12e4490463f89c6 0x22cc3a8802d0f1a) (w 0x1afa016c793016a 0xa3c05ac5fb0d72 0x8ee11d82988bf7 0x22016c02d0f1d))) (q (q (w 0x1362321c751132e 0x37c22d4691895e 0x10a4055844a8d27 0x185c17147518842) (w 0x219e0e185208c2f 0x163243ec8930ae5 0x27744df488d9156 0xe2c49384aa9157)) (q (w 0x27ec3c248b3809e 0xb8a490c0df01a6 0x19a4328498f931e 0x1af43308a0a8ca3) (w 0x11aa35dc58d0d76 0x29412346bd81ce 0x1e54441879893cb 0x1016044840493eb)))) (q (q (q (w 0x1454289803b06b1 0x2d605a828c93f7 0x24264b782731211 0x27062c689c108b1) (w 0x215a502c2f70711 0x13ac2b94a0785ee 0x284e18484209413 0x12ea50ac04f0215)) (q (w 0x4fc10c44bb8282 0x5ae09d816a8433 0x12fa0b8c13b02e1 0x4fc10b44bf8282) (w 0x6c609e81b0842f 0x6ca0dac13d0369 0x4ec0b741b3827a 0x4fe09f821482df))) (q (q (w 0x164210ac4cd09fd 0x13442a744ff827a 0x66e09a819a8a9f 0xc022b1c4c90ac5) (w 0xb6c1a1430185b2 0xd0616d83408687 0x13f227dc4c509f5 0x13242b244fd898a)) (q (w 0x82e09b820a8acb 0x148a0afc13302bd 0xb741ea4523898e 0xf4616e83d087ab) (w 0x6621e9c2dd07a5 0x4cc0b04199826a 0xbfe16c82fe82c3 0x12d217ec2d905f9))))) (q (q (q (q (w 0x4e425944b58272 0x12de09c84b68967 0x3fa294c4cf0a51 0xaf446e40ff8932) (w 0x1ace16286b28b23 0x82245ac4931169 0x1dfc13a4209826e 0x18a616d862884eb)) (q (w 0x27122e9c72f0ba5 0x124c4e748dd85b6 0x18de16e8636938b 0x1ffa473c49311cd) (w 0x166400247ff828e 0x16762ce80048b33 0x122c9c5930009 0x17240a140058b2a))) (q (q (w 0x17262e581428b2b 0x50a2e5c5cd0285 0x17440a145cd8b9e 0x8b62f5822c8287) (w 0xb8a2e7c61105c5 0x1b1c2c642e38c2a 0x8b635c822c8b1b 0x16ea2dbc6690b6d)) (q (w 0x18342dc45bb8cd2 0x174635a866c8b73 0x16aa2f5c6b50c35 0x1ad42ea45ab8d6a) (w 0x177635b85dc8bab 0x164a306c6b70c49 0x1adc2e445938d6e 0x173e35b85ce8b93)))) (q (q (q (w 0x12308c6ab0d45 0x1aac2e540058d56 0x184e35586128b97 0x173230ac68b0cdd) (w 0x1a2c17145cd8d16 0x186e32f861e85c7 0x196a30fc65f0c75 0x197c2cc46258cbe)) (q (w 0x185e32f86168b33 0x176a2d8c6010b61 0x18042ce45db8c02 0x4ee09d80088b3b) (w 0x220a4c1490011 0x4f400441418282 0x51e0a38008827b 0x22300c75b0011))) (q (q (w 0x1dc4004463b8e5e 0x197e3be80088cb7 0x22334c7790011 0x1e04004466d8e1a) (w 0x1a2e3ba80088cdf 0x55a004c6cf0011 0xb7c25a4007800e 0x12ce16f84b282af)) (q (w 0x55a25ac2df096d 0x130c25941578986 0x12d626184b48967 0x153a25bc4cb097d) (w 0xde429444bf87f2 0x153e24e86b28a53 0x2712351c2c31169 0x12744d7411b8236))))))) (q (q (q (q (q (q (w 0x123e24788d48d57 0x1ace21b842f0c2d 0x18b235ac3391409 0x1c46d46b79252) (w 0x1b1e15282d08d73 0x1b3e27984f51175 0x180a0d9c0370365 0x168c29b470d914e)) (q (w 0x17a62cc85e88e5f 0xfe62aa83f90ab1 0xd723adc10b0e61 0xe641c98771806a) (w 0x1de649885f68eeb 0x1df617c82f10c1d 0x4ea3c0c70d05a9 0x1cbc16948b58062))) (q (q (w 0x23562ce863c8e5f 0x22624d7c0070bed 0xf0c233489983ee 0x169408449c5819e) (w 0xbbc1c449cf913e 0x285e30582d0940b 0x1cc2386c70d05a1 0x28142104a198212)) (q (w 0x19f2502c3c3089e 0x27446e467d8c2e 0x287601a85f69437 0x17da50fc9cf0e61) (w 0x86412a4a2181c6 0x119c01c85f69447 0x289e1eb8a2588c6 0xbfa514c3530bed)))) (q (q (q (w 0x11a2515c59d0c42 0x28be1988a2d819e 0x14e2518c3c30845 0x13622d1c2d50b46) (w 0x6f42914a3385ee 0x1e4c4d745238a0e 0xf4e4c783d2935f 0x270a4c7c33908ad)) (q (w 0x4418049c38672 0xe9c1c58857146b 0x28e61d3888c946f 0x28ee243848905d9) (w 0x14ca51ec4af0a91 0x141c51b885709aa 0x229c34186330d1a 0x1e5c19c86bf113e))) (q (q (w 0x10cc21e851b005a 0x159c1ec8404946f 0xe2430e8a34947f 0x10f425085cf0716) (w 0x290e09482d09483 0x17da522c3a71415 0x225c3984a478062 0x151c10f82d0912f)) (q (w 0x7ac0a1855f04da 0x281430b88d903ce 0x10ac4ac843d0946 0x2914238846f112e) (w 0x23c431988a7074e 0x1a6c2c6860b113e 0x1e1c3a7879d0d82 0xf0c21048978f22))))) (q (q (q (q (w 0x215c22b82ef140b 0x29260ba8142948b 0x1e62525c3e10841 0xe9c35d4897912e) (w 0x9dc12b4a4d8f32 0xe2c51a8388949f 0xce44478796946b 0x13b43ca8a41060e)) (q (w 0x18cc4ab853309d6 0x10cc51b889f0d86 0x10f42e7861d0942 0x11bc23887870f22) (w 0x1f450f4a378a36 0x364398445188a2 0x28de51b8798943f 0x1e5c528c4b90a25))) (q (q (w 0x1e5452083310672 0x11bc23887870f22 0x11441e94a538866 0x1672228c7870f22) (w 0x114422e8021143e 0xce442b838b05f6 0x14cc29c81c310a2 0x18cc4ab8a5309da)) (q (w 0x1afc44f86c31252 0x128425184330e9e 0x10f430986890c32 0x11bc23887870f22) (w 0x25643cc879b146e 0x70e526879d112e 0x158a228c307084d 0x12b2113c579044e)))) (q (q (q (w 0xe9c44f88f113ba 0x70e0e188978f32 0x287e2b383d90aa5 0x109a113c2270ae5) (w 0xc1c2734a378156 0x83c2b48554949b 0x24240b3825894a7 0xadc16889af04ba)) (q (w 0x1d4252ac29f0572 0xd941c44a578a96 0x342ce4a5986ce 0x296e1c68389004a) (w 0x2976071835708d1 0x11e252fc3570bed 0x225a530c6130cae 0x20c1e84a6392b2))) (q (q (w 0x11a2532c5450a86 0x941a14a219442 0x2892533c38d0712 0x41804a2587ba) (w 0x1874313834314ce 0x10f42e786131482 0x1c3a000c4a10876 0x297c00084771442)) (q (w 0x101c3c387910a02 0x2862000c46d0f1a 0x14144704343811e 0x273c52d82070a92) (w 0x17dc07387310f0a 0x33c1a1842705de 0xcc423184690786 0x1e1c3c886191482)))))) (q (q (q (q (q (w 0x10ac203846d0e9e 0x1284251843b087a 0x1b0434d858d0b52 0x662251c89f0c66) (w 0x151c2ee814303fe 0x187430d80230372 0x142c1e1856d09f2 0x14cc29b838b146a)) (q (w 0xd841b683651392 0x1e6400087970946 0x101c1c0874f0f22 0x1b0434d84a1087a) (w 0x227c31986bf0d06 0x1e7444b86c312ae 0x70c3c6846d14c6 0x14e41b688668003))) (q (q (w 0x1e640ffc4ed0a66 0x1e743c387910a02 0x177617784268947 0x189e1b683650a0d) (w 0x14cc29c851f1491 0x157c2b684db0f32 0x185c3b1863914ca 0x128c3cb84b10c4e)) (q (w 0x1a6c34189570002 0x1b0435f86c30cee 0x101c3a787870f22 0x10ec21e81c314c6) (w 0x1e6c3ce88970942 0x1e342368a63144a 0x167c33f40018386 0x18e618384208387)))) (q (q (q (w 0x1e641d380010d75 0x1e1607189948003 0x219e274832309c9 0xa6244bca0f0951) (w 0xdc44fd4a0f81ca 0x85a50cc4b914a2 0x288614e829b0462 0xa72520c5f10211)) (q (w 0x8442aa4a4991b6 0x38414d4a5b8ad2 0x298e17b841094bf 0x29a617383071495) (w 0x28c2535c2131231 0xcc42344a6d811e 0x29c6109825494df 0xbb2000c0010f1d))) (q (q (w 0x66a23fc48308fe 0x12aa241c5cb0bbe 0x29ce1d385df915e 0x188e53386230ec5) (w 0x13ea533c2070a8d 0x18ac29b467d8cfa 0x96411782188c57 0x97416a4a7584b6)) (q (w 0xff41bb886094ef 0x275e1a589d690c3 0x150a53cc217052d 0x138a53dc6c10d36) (w 0x640664a7d89d6 0xadc15c89ae94ff 0x1b141e58a62935f 0x298e142850c8d8b))))) (q (q (q (q (w 0x2912540c6670955 0xbb2492c9250c96 0x11b45164a4586ee 0x2a0e1098298945b) (w 0x1cc2542c3df0aa5 0x194420984590206 0xc2427141038c8a 0x227c08189be950f)) (q (w 0x1d6e024875a8207 0x6c2081c3cb0205 0x17242f141b18396 0x1641cd41ef83de) (w 0x2a2602c85f68bc7 0x1592545c9f30735 0x2a362a185490442 0x1e0c00f82050b39))) (q (q (w 0x2ac2fb86210a92 0x108421382fd0786 0x136c1778315002e 0x1e2c3a7878709b2) (w 0x23ec50e8398840b 0xe7435d4a1d8612 0x2a46067875a951f 0xbfa549c47f08d1)) (q (w 0x562098411002a 0x146454ac033072d 0x28743c44a9786aa 0x2a241e04a998002) (w 0x223254dc3091496 0x43c48a9b0856 0x2a663c78a99073a 0x1e2454c89f30d61)))) (q (q (q (w 0x2a5c2fb4a998002 0x12f40008789153b 0x2a7c1ce8a0a953f 0x1e3c54c889f11e2) (w 0xd4454884689417 0xee443d85169523 0x16a454889110b02 0x1e4c4ee84ab0cd6)) (q (w 0xd4447d839d0d62 0x282c3c780010f12 0x14cc4ee8a8090f7 0x146c3ca879909da) (w 0x12f42898a9d073a 0x1e3c505835110f6 0x21ee00087890f3a 0x282e1a8864308d1))) (q (q (w 0xd441c983051222 0x1e6c3c981030f1a 0x2a063c580010f12 0x33c208875b0b35) (w 0xd4445684690786 0x2a041ce888c8eb7 0x1e6427689fe911b 0x144c28d8a9d073a)) (q (w 0x12f4081878d06a2 0x1e2c4ac888d0f2a 0x1e3c000878910f6 0x18fa081c79d0f36) (w 0xc245438a1d0652 0x224c254487b8f26 0x21ec4ac88aa911b 0x12dc3c780010f12))))))))) (q (q (q (q (q (q (q (q (w 0x187417e487b8206 0x157426d85cf002e 0x27d427683af075a 0x1e1c3c887990cf2) (w 0x1b0433b87950002 0x14d40dc85089127 0x185c0bb81430a3e 0x15742af857909b6)) (q (w 0x27d427683af075a 0x1d3c3c387910f32 0x229c356868d0962 0x1afc34186c10cee) (w 0x224c25341778f2a 0x1872449c8a70cc2 0x13b410249f58b9e 0x19dc3ca80010f32))) (q (q (w 0x1bc421586c10d36 0x81620388930882 0x8144ac8177094d 0x1e5425888a70cc2) (w 0x1e3c081879710f6 0x122a081c79b0f3a 0x7ac2cf420585ce 0x56c26d487b83ce)) (q (w 0x29408644f589ea 0x2a2419883969127 0x27ce4f9839693ff 0x2a72455c8ab0f1d) (w 0x12e4447863f0652 0x155a540c3090f26 0x159c4f580ff13aa 0x2ac3a886f10e62)))) (q (q (q (w 0x284c4e98327011e 0xe5a4eac3090f1e 0x2a244f949eb86aa 0x25645478a1c93e7) (w 0x21aa547c0010f12 0x57402a486b868e 0x1e0c00f84dd021a 0x2ac2fb82ef0e62)) (q (w 0x2a462118421011e 0x2a441e189ff08ad 0xeb436886190b62 0x1aec1ce84a50766) (w 0x1e5427687870f22 0x16943cc843d0876 0x1b0433b889f0ca2 0x10ac4ac84410de2))) (q (q (w 0x16c654780010f12 0x1e4c42789871449 0x1aec2d8878c8d77 0x22ac215879d12b2) (w 0x40c3c780010f12 0x284c2a58a868207 0x1aee43f866a8b63 0xc2447d87710731)) (q (w 0x21fe05280fe8ee3 0x4fa455c3030ee9 0x185c35349878462 0x248406f89e093ff) (w 0x199c2564921819e 0x24143ad49e18a66 0x12b433586610b52 0x11b4505839d0f1e))))) (q (q (q (q (w 0x1d6e00087890206 0x1432482c3c30ef1 0xee44294a25832e 0x12b41ce8a1c951f) (w 0x1e243c788a70cc2 0x1e72548c78b0002 0x1e5a54cc78f02ee 0xe743688a9913e6)) (q (w 0x229c33084ad1366 0x43c4878f0f32 0x2a2a4f9c79b1522 0x10ac1848a1d1536) (w 0x128421e81fe9517 0x1e64453868d0f3a 0x1e442808a8b0f2a 0x1e3c3c6846f0f0e))) (q (q (w 0x2a2e00087890206 0x1e4c1848a690c7d 0x19e43ce4a918856 0x2a3254cc7950962) (w 0x5c26d84ed140a 0x185c2f586a705fa 0x2a6417783150ec6 0x11c43c387910f32)) (q (w 0x1e2c3c7810308de 0x1a64258842b0002 0x1e5436086770d7e 0x2a2c3cb84b71522) (w 0x43c4878b13e6 0x18fa4f9c78d0f36 0x12b2502c4e30656 0x17ac00a487d90fa)))) (q (q (q (w 0x2a241cc4a8b8ec6 0x10441ce86d105de 0x198432284ad1366 0x1e243cc88a7113e) (w 0x27cc1e5878f0002 0x2a2a546c78d0f36 0x198432284ad075e 0x1e443cc88a7113e)) (q (w 0x2a32545c0010f0e 0x1e3c4f9840712b2 0x291e523839a93e7 0x40c236835108d2) (w 0x2a3600087890612 0xbb41a28a4711f9 0x2a1c50e8329144e 0x1e4c1848a8d096e))) (q (q (w 0x1e244f9810308da 0x25643ad4a1d8002 0x28743c589f30f1e 0x40c23689048eb7) (w 0x2416000878913e6 0x2a2c271855d1411 0x12b4208836705de 0x227c33086ad0c8a)) (q (w 0x1e3c482879d114e 0x28743c584d30206 0x25643cd875b096e 0x27f23adc78f143a) (w 0xe7428984ad0a36 0x22c2482ca0b06a2 0x13b4482879702ee 0x43c4879d0f32)))))) (q (q (q (q (q (w 0x27cc081846d0f1e 0x1e6c3ad8795097a 0x24161bc82ec82ef 0x33c46f85a90685) (w 0x128c23482ed0d2e 0x1e4c505835113ae 0xd0e000878908da 0x19e417788c90bed)) (q (w 0x289c1a187970962 0x11b43ce8959087a 0x27cc00087890f36 0x12843ad84bd0f2a) (w 0x40c0bb83ed0f1e 0xd0e136859e82ef 0x16241bc837311f5 0x1d442a888cb135e))) (q (q (w 0x1e4c17282e90c7e 0x2a3c29b44a38612 0x16241ec851b05da 0x16a44ab8a5513aa) (w 0x12b433586650c16 0x1e4c2518771073a 0x1e34239870f08da 0x1e643ce878f0206)) (q (w 0x43c481771502 0x19e652b863e8947 0x1dc419383290b61 0x128c2b3867905ca) (w 0x5dc54083090f26 0xb52193c0010f12 0x180c25685790a62 0x1b0445388f110ba)))) (q (q (q (w 0xc9c4b784a3913e 0xc9e3cc879d0f1e 0x273c4fb81f71241 0x242405587310f06) (w 0x110421386f1011e 0x1e2418483270856 0x1e743c6878f0002 0xb41aa8a50864f)) (q (w 0xfc54282e70bee 0x141a016c5010972 0x1a9c0ab82270a56 0xebc3b186170ba2) (w 0x23c442e8683095a 0x227c36086bf089e 0x256401687971516 0x1e4426983270f16))) (q (q (w 0x14ec00087890f0e 0x1e34237847102ee 0x1e643ce878f0206 0x1a9c4548226805b) (w 0x22bc25683af0c2e 0x16c61158574864f 0x7ac2cf826d05a2 0x217430188d903ce)) (q (w 0x10f430c86c1114e 0x13b423784710942 0xb43ca84ed064e 0x11c4237879d0f32) (w 0x1d3c3c387910f1a 0x5dc29d81030f1e 0x11b41ee8778805b 0x1e2401681770206))))) (q (q (q (q (w 0x190c47e43278002 0x26cc54486d08c87 0xbb41828399115e 0xb43c787930c86) (w 0x1de2321c0010f12 0x40c236864307b6 0x1e2401681770f32 0x25643c785c70002)) (q (w 0x14e22e3c3270f1e 0xecc4d986438cce 0x2192333c6d110a6 0x2a2434a82ed1452) (w 0x199c3bc879307b6 0x1e3c3ce879909da 0xb40bb810308da 0x171c3ca80010f12))) (q (q (w 0x63c7832712b2 0x1042016c3cb0825 0x277400041038796 0xc0c42740018f1e) (w 0xc9e2f2820a82ef 0xf6e0ac84af09b5 0x11622e3c1930a11 0x17142ba45e581aa)) (q (w 0x11cc15a87108ccf 0xdac1f882248cf3 0x3d407981790382 0x3d613987b681e7) (w 0x4f20e0c1ab0539 0x12e428c4225806e 0x35c06d859c86d7 0xa8413582d087e3)))) (q (q (q (w 0xa6c118829c84d7 0x1eb400387548d2b 0x1b46072829a8d4f 0x12e41ff83f50aa5) (w 0x1d3e02e839a8de3 0x7823a8c3f507bd 0x18a23adc98b02de 0x14ec4de4629804a)) (q (w 0x77c27f81e08ef3 0x1e0e0b284e489ff 0x146428a837306b1 0x1e3e4ff82268f13) (w 0x77a3c8c2bf113d 0x5940ec479380b6 0x1e5e4cb87548f2b 0x214e06984990215))) (q (q (w 0x1daa454c30505d9 0xd4c3b548af930a 0x242646688cf1193 0x233417683d71301) (w 0x233c464894f122a 0x233c1db83b9119a 0x233c02c83969243 0x119a490c76b1242)) (q (w 0x232449049599222 0x136a490c8cd119e 0xc4232496f8cee 0xd4c1c9839b10c2) (w 0x233c4a7876b130b 0x26be48a8421119a 0x2a5a4dec8af072d 0xc0c3b582ed06f2))))))) (q (q (q (q (q (q (w 0x233c2898915129e 0x22bc1cd497592ea 0x24fa4eac8cf115f 0x27340f081e302b2) (w 0xc44c18997073a 0x24441768469006e 0x275417783030ed6 0xf5c26988cf129e)) (q (w 0x233c46488cd122a 0xbbc33a493f919a 0x2ac12c842902b2 0x9cc132897b12fa) (w 0x1a5c305888904ba 0x13b409581ed0a72 0x24543a4874d0766 0x24fc49086cd0e7e))) (q (q (w 0xc2448488ae8ceb 0x233c33a8745122a 0x22261fe84668ceb 0x253c3b583531301) (w 0x233c4d78303119a 0x23bc33d4909922a 0x21c426c82a503da 0x38c3e0871d0226)) (q (w 0x25d44a5846901ce 0xc244a184bd0ed6 0x208c36e89d505de 0xbb41ee88cf076e) (w 0x233448a890907ae 0x26f433a8493129e 0xc0c4574675919e 0x245446786750cf7)))) (q (q (q (w 0x19d646688cf1192 0x19d422f89bd119d 0xbb23b5c8cd1212 0x117c3b583770cf6) (w 0x233448483d70cea 0xdde4a78915119e 0xc844cf888905d9 0x236a33ac4290846)) (q (w 0x19ee14d82990352 0x11ac23483f71489 0x52c0da476b863e 0x154c11a813e9113) (w 0x256c1cc48af8ab2 0x233647283989193 0x1562467c3dd0ab1 0x23961ee8553046a))) (q (q (w 0xf74472813f0ab1 0x23960d48a20827f 0x782477c16904b1 0x1d6a484c13d0276) (w 0xe641cb83090076 0x13a40c3816a922b 0x4a437d416b89c6 0x14640d885129243)) (q (w 0x24fe19584e68363 0xe5a4a1c30909d1 0xbb23b5c39b0ed6 0xc240b5494b860e) (w 0x256e1e18548929f 0xbf24bac2030a8d 0x151a4bdc2d913ea 0x80c122497d8d32))))) (q (q (q (q (w 0x1334543882a9307 0x23344e9499f8996 0x2312466c3090d62 0x25a24d7c3f50832) (w 0x109a4dec2df0986 0x1772191c32b0646 0x237c45545dd8856 0x87c45d48ab85ca)) (q (w 0x275646d8254939b 0x205a4d1c1591345 0x12c42a249d78962 0x14541b9851893bb) (w 0x24be497800093e7 0x14e24fac2f70719 0x24ec49749fd8756 0x27861d389e0925f))) (q (q (w 0x1c5a4ffc0a50825 0x28263dd873901a2 0x1f2c3a480d10e4d 0x28761d3838a9417) (w 0x6660cc85990bc1 0x20d641a80070cbd 0x762160c2c10e65 0x289e003813d0276)) (q (w 0x22d60ee88b503b1 0xa6a514c1a90279 0x291e0ce8a45916a 0x22e2513c743144e) (w 0x7343ff48b9857e 0x1d0c003863a8fff 0x295e433830a94ab 0xa5a540c4b909c9)))) (q (q (q (w 0x60c0ec4a8b846e 0xacc53c4a8d8312 0x2a461fb83de951f 0x68454cc5270a29) (w 0x6744c4829a9537 0x2a2e1178a8a953b 0x2a7e0c4818303ad 0x2a861d483b30fe5)) (q (w 0x1bae39584410dd5 0x2a8e40c84410df5 0xe22552c67302ad 0x12c43d74aa78672) (w 0x2aae01a89949553 0x236066808d0189 0x1e22556c2af052d 0xaf438847898356))) (q (q (w 0x2ac60d58518955f 0x7740ec80570275 0x15c31d4ab39452 0x2ade0718468956b) (w 0x2ae628a803b0a25 0xef61de82e5077d 0x14d21dfc3a70955 0x242c1c44abb89da)) (q (w 0xad4368490b8822 0x2af62f585948da3 0xce444f86330715 0xe40744abf892e) (w 0x2b0e34d85489583 0x116a562c3390e79 0xc844474ac78672 0x5943984ac98656)))))) (q (q (q (q (q (w 0x6b43984acb94aa 0x18ec1aa8acd8a32 0xec31d4acf8972 0x2b4e1ab863a95a3) (w 0x149c5654ad587be 0x2b542a98559046a 0x1454173830710ce 0xc2a11ac4b915a2)) (q (w 0x27cc11a82ed143e 0x2b3c25c874315a2 0x8d631d84b9159a 0x69c0b58a5314a9) (w 0x12e42748187035a 0x5ae31d8235111e 0x1b320d3c6a90ac5 0x14cc0f183ab00e2))) (q (q (w 0x125c453868d0a6a 0xd54017873d0e72 0xb0431d8ad312e2 0x15a42aa820f0422) (w 0x85452a8329065e 0x61c27585270e92 0x146411a888f09d2 0x12e40b585150a36)) (q (w 0x8d601c80ee82d7 0x1b0a160c351072d 0x852293c4b11182 0x4ec4ea48c18652) (w 0x10cc21c86fc9597 0x1c1c21a88268873 0x110437644358872 0x2b3601981d88873)))) (q (q (q (w 0x2b3e0c9804903ad 0x2452568c0ab0e75 0x2b340ef491580ba 0x5ae0b5874a959b) (w 0x131416c82f10cf9 0x1b34095873e85e3 0x744294467d91a2 0x234602d8a888a53)) (q (w 0x27fa349c4990d25 0x125401649ff893a 0x193624b864c805b 0x1ad251fc447147d) (w 0x127c50a46b5892e 0x221624c8884893f 0x224a135c2bb04d5 0x124c3c84893893a))) (q (q (w 0x278624889e08f23 0xf4a4dec1391379 0x125c36243d385ba 0x66609a81988d8b) (w 0x1b3a178c2f705e1 0x126c48546cf898a 0x28562438a3e9217 0x40a161c2c31109)) (q (w 0xb144494103892a 0x22162488a1c892b 0x28e21dfc491077d 0x125c4e148938922) (w 0x287615288769387 0x28e600285af00a9 0x22ea51fc46d08cd 0x12c426d4a89838a))))) (q (q (q (q (w 0x2b5628e88ba95a7 0x22d256bc01702bd 0x219c10a4ad9806e 0x23c1294adb89ca) (w 0x70e0e184fa84a7 0x13ee36e83ab0fd1 0x40256ec05d0c75 0x13b44264adf810e)) (q (w 0x1c3374ae1907e 0x295c2744ae39072 0x2b961aa806694af 0x1fea573c3530ed5) (w 0x2ba6412880b005a 0x2912575c3390a19 0x22342bc4aed8356 0x1860188060911b))) (q (q (w 0x1bb2577c0ab04ad 0xf2c2a14ad195a2 0x132c00381408a87 0x2bce10686b895e3) (w 0x17fa57ac0070275 0xe407545ff8b9a 0x251c5194af78536 0x15d2519c73b0e8a)) (q (w 0xf742a94af989da 0x1864049859c95f7 0x2acc0f88a548127 0x95c12c820d02c6) (w 0x2bfe4cb829c95fb 0x18ea580c3570d79 0x1cc415d87350352 0x2c1643d86189607)))) (q (q (q (w 0x2c1e0ce8add03c1 0x2c1c0f080610535 0xc431d4b07833a 0x10a419089989613) (w 0x2c2414e49998846 0x24ec0ce82bb0e6a 0x76412682bb0e6a 0x29540ce81cd1312)) (q (w 0x24ec15d8735046e 0x7c41268b069617 0x5440ce8a27052e 0x2c2c49d82bb0e6a) (w 0x1cd45818296849b 0x2c2c1268af30576 0x93615d87350e86 0x762513c2b314a9))) (q (q (w 0x24ec0c481831606 0x2622126c8b9049a 0x2c1e14b829d0062 0x14d2513c2af144d) (w 0x58c5134b0b8a36 0xaec39a82550e62 0x1b32513c8b9049a 0x78c0f681d700ae)) (q (w 0x2c3e4b885b2961b 0x9cc588c0ab0dd9 0x182c43482d71466 0x48c4fe86970d1a) (w 0x2c3c0f080570d9a 0x1c242e98739161a 0x22e40b182bb0e6a 0x1d343a284ed097a)))))))) (q (q (q (q (q (q (q (w 0x58c12682590c76 0x146c31541239172 0xbbc1d5891f071a 0x24cc3668035096e) (w 0x7cc39c863b11d2 0x12456e81e3031a 0x162c09189350f2a 0x1d2445c82bb0e6a)) (q (w 0x1d0c15a82b315e6 0x289c45c8213053e 0x48e39882bb0e6a 0xa6c28c80390c75) (w 0xb5e09182bb0e6a 0x162e45c8b091269 0x25e22e9c18d15b5 0x2bf443486cd0d1a))) (q (q (w 0x7840ac825109b6 0x22d40f18b090e7e 0x12f427682d7128e 0x93449d858b0e8a) (w 0x1abc14b829b0e9a 0xaec39a88b90246 0x952091cb030e92 0x4ec538424d82d2)) (q (w 0x162e1e18a3e85af 0x2bc2315c203048d 0x275234bca8b151a 0x1cc60b384e5031e) (w 0x276a4a3c2af0531 0x18cc1c7423b8476 0xec4ca4979913e 0x1c3af4a27806e)))) (q (q (q (w 0x234c0004a338fda 0x28fe068871a91a7 0x202a545c4b11021 0x28fa57ec7e90672) (w 0x25437c4a3f81be 0x23c21146f9814a 0x1c1422089be9607 0x23e2584c377104a)) (q (w 0xaec4c14b0d800e 0x35406f87089307 0x1bcc04b87a49627 0x24a432646f98df2) (w 0x2c5e0038008962b 0x196a586c81d1619 0x142a58cc82b000e 0xf7433a4b1b8662))) (q (q (w 0x2c7605282488ceb 0x2c2a05ac2bb0169 0x6ac522851503c6 0x6960d28a989617) (w 0x25d254cc64515d1 0xafc09149758796 0x1e06132878095d3 0x275258fc2130aad)) (q (w 0x5444d249d5959a 0x2c8623680fc934b 0x146c28185131005 0x1642591c331095e) (w 0x48439d4b258bea 0x290e1398a42964f 0x16343058b2705a5 0x2cae3fd83771653))))) (q (q (q (q (w 0x11bc22b83c90969 0x1a243fc85d10c26 0x144c42883510d0e 0x146c59181c50fca) (w 0x14d41d783ad074e 0x227c4ab86510a72 0x12bc3fe87d30d86 0x1a263fd83771006)) (q (w 0x14e429a83ad1511 0x13b43448b2a90a3 0x285a344c809100a 0xddc3fd858d164e) (w 0xeb40ff84aa9513 0x2c8e21d843d0c32 0x15741d783ad0c31 0x2174591889b1162))) (q (q (w 0x227c360895711e2 0x12d41bb87fb0d86 0x9b4166887b0ce6 0x1d843fe87d31512) (w 0x2a2640286891012 0x15d4591822b0b3d 0x255c478885d0af2 0x1fec361889f0d82)) (q (w 0x2a2416582c706ee 0x13b43b087fd0fa6 0x1a240f581e71012 0x10f430b4689900a) (w 0x2ba43444a898876 0x2c8e56688da8d13 0x7741cb81931635 0xfcc4df4b1b80b6)))) (q (q (q (w 0x9c4428843b1136 0x2c9c59482d50446 0x182c3b087fd0fa6 0xebc360885d0b1a) (w 0x255c40484ed0a72 0x21461bb87fb0d86 0x158c594c87b0d51 0x15e42ba843b0456)) (q (w 0x14745444b2b85a2 0x1b0c4ab85331162 0xe9c58d87e49513 0x50c544839d0a5e) (w 0x1b645938b2b04da 0x7b40f381eb0f16 0x182c42e885103c6 0x1b0c2c686c10d0a))) (q (q (w 0x12c43b087fd0fa6 0xddc40484ed0d12 0x2c9c16a46898ff6 0x2cbe59382d0965b) (w 0x1a2657486891009 0x2c6e3f2839d1635 0x27c2598c3570a31 0x5a44ea49f1887a)) (q (w 0x2cce12e890d13ab 0x23b259ac53b1445 0x229a59bc169159a 0x2b344444b3986ee) (w 0x1cc2444cadb03b2 0x1cc60b48adb159a 0x2c6e1df8b1b0955 0x1cc447481690ba5)))))) (q (q (q (q (q (w 0x2b6c0c68b368ba7 0x200425788e902d2 0x2ce430147318d12 0x1cc44868b3785aa) (w 0x58259dc7fb164e 0x16441238b3d8026 0x7e416886030bda 0x2cec0f5887b0542)) (q (w 0x1ff425986730bb6 0x202440286890ec2 0x24343d287fb164e 0x260c55245db8e62) (w 0x2224150815910f6 0x168430181e305a2 0x140436088a70f02 0x1cc43d2890d0bb6))) (q (q (w 0x12bc3b087fd164e 0x1fec1bb86891002 0x1e2c3de8809100a 0xa6c01c88ec8bb7) (w 0x6ac28c85150b06 0x200c2ed878b095e 0x222659d878a8e63 0x164412385d51679)) (q (w 0x15d4115853d0b2a 0x14f60f581e71656 0xd9421d89cd0b21 0x2c6c28588b102b2) (w 0x13dc296853109ca 0x17d4342853d09d6 0x1ff43e9858d0d86 0x1cc459383770ec2)))) (q (q (q (w 0x19843d281eb03ce 0xa7c52281930d5a 0x202459c8603165e 0x1a2440085d3121a) (w 0x1fec0f686d9095e 0x22243c585db03c6 0x10ec30b453d900a 0x14f6574853c8bb7)) (q (w 0x2b2a344c1a9160d 0x2144400473184ba 0x246447648518ba6 0xddc3c0488983ee) (w 0x1e9440487fb164e 0x10407b485190a2 0x2146428878a91db 0x16c49a8511072d))) (q (q (w 0x27361ce83b30db2 0xecc1cc805b0db1 0x16c1604aa5873a 0xe9c4e687e48583) (w 0xa7c48c8140939b 0xe62583c21305a6 0x24dc27f4b3b8092 0x5a4552805b060a)) (q (w 0x1b641d387e5073a 0x2432182c78b0766 0x1644f54937960e 0xecc3f286d90282) (w 0x2c9c46c839d074e 0x21441bb87fb1012 0x24324f5c8031672 0x2c9c46c82d5060a))))) (q (q (q (q (w 0x140425d8b390c06 0xddc4f5880910a2 0x24dc59643058ff6 0x180c3fd8305164e) (w 0x27ac28084b71672 0x2b5c26d430590a2 0x14ca428c4ed1406 0x1e4c3f2493786ce)) (q (w 0x280c26d82f302b2 0x5823c9c4ed0a7a 0x4c4f5c5950baa 0x17d416889830542) (w 0x80c2c689f70c16 0x155401f87e4954b 0x164430c81f714b2 0x177c17781590876))) (q (q (w 0x21ec27184e51162 0xa84275853109ee 0x18c442e82d11656 0x1b0c360860b0bea) (w 0x201c40487d30b1a 0x174c3d2890d154a 0x1e2c3fd8b2709a6 0xc140f381eb06ee)) (q (w 0x148256bc7fd0ec2 0x6b40ee452186da 0x2cb621d8520960f 0xe9c4f383bf1162) (w 0x5640ef805b0fca 0x1a3445f84db0f26 0x1f4c45386c30cc2 0x79c0f1853d0ffa)))) (q (q (q (w 0x2c9c1bb81ed0db2 0x13b4182878b0ff6 0x2cb42554b3f9012 0x23c43c985790a66) (w 0x1824434885d12ae 0x1f4c30186050c0e 0x2002302c4ed0ffa 0x2b5e56b8869967e)) (q (w 0x1f9430c83651109 0x12402d843b087a 0x21ec0ef88b10bbe 0x1e941508169139a) (w 0x1ff43e98aa505a2 0x7ac0f381e30ec2 0x1e2c59381ed0db2 0x163430584d3060a))) (q (q (w 0x12e440386c30c62 0xc143c581e31666 0xe9c17e49cd9012 0x2b5c4e68868965b) (w 0x21a640183770ff6 0x20044868605165d 0x1f940b28163074e 0xacc157805b0bce)) (q (w 0x29140ec81dd053e 0x2c9c43487bd0356 0x78c40483770ff6 0x7b436c878b03ce) (w 0xc2a302c803060a 0x77c43384e900b6 0x186c5968a888617 0x214426d80170bb2))))))) (q (q (q (q (q (q (w 0x2c9c45f8a030f26 0x1f4c1bb87fb0d86 0x7ac0f1853d0ffa 0x8f430281ed0db2) (w 0x1e2c2e9880109da 0x142230dc809060a 0x164459582810a5a 0x1a1442e8aa505a2)) (q (w 0x1b04593860b0bea 0xddc3fd858d0d86 0x1ff4400830b02b2 0x79c0f1853d0ec2) (w 0x7b436c878b03d6 0x24343d28809060a 0x2a22428c6050c36 0x21ec0a18619075a))) (q (q (w 0x15d415088678aba 0x217416887931656 0x1b04593860b117e 0xddc3fd858d0d86) (w 0x1ff43e9885109da 0x7ac0f381e30ec2 0xc140f686d90f16 0x186c48688090c0a)) (q (w 0x21a623985de90a3 0x2cbc2c8829f1111 0x20242c6860b0bea 0x1ef430d890d0f4a) (w 0x1b64185815910a2 0x1fec1bb81e303da 0x219a185c3050f16 0x1e4c59585750abe)))) (q (q (q (w 0x1b0430588bf10ba 0x1ff43e9858d0d86 0x7ac0f381e30ec2 0x243430281ed0db2) (w 0xc2c40084ed0c36 0x1fec59383771012 0x176a185c3050f16 0x50c58d88b10c4e)) (q (w 0xa84296853109ee 0x1ff43e982d11656 0x79c0f1853d0ec2 0x20240f686d903d6) (w 0x140418584b70a76 0xc143c587fb164e 0x1b0c342858d0c16 0x227c47886c110ba))) (q (q (w 0x78c599860506ee 0xc2c25d83050f16 0x29122edc6050a02 0x2cac14f852d0b8e) (w 0x14f43b087fd165e 0x12dc29d880903c6 0x176c3de85010616 0xc143c587fb164e)) (q (w 0x1b0c342858d0c16 0xddc30286c110ba 0x24340b48a70860b 0x15c4a9453d84ba) (w 0x1ef429e83048b8f 0xc2c25b84bb0bb6 0xc1630285010f16 0x772185c6850a11))))) (q (q (q (q (w 0xd4c09d453d80ba 0x2ba418288048bb7 0x181606d858e860b 0x186e24981210e19) (w 0xf7e2ac83f907bd 0x75a1fcc04903bd 0x2842c746d982b2 0x76e0c981da8f17)) (q (w 0x35c06d80530b1d 0x1e961e984588f27 0x229a400c3ad1609 0x11cc2f248518576) (w 0x15961f5856490cf 0x2632444c5d50b29 0xaec434490d8576 0x137c18b84fc90d3))) (q (q (w 0x35c30244fd89b6 0x1e2a4a9c5950c0b 0x10f4253478b8136 0xf4630f83d0931b) (w 0x15224e6c603059d 0x12cc2b2c5450aca 0x16542cf85d10d52 0x12cc2af85449513)) (q (w 0x1cea552c6710286 0xfbc0d34ad78df2 0x12e452b41a78b3e 0x25c401b876a9637) (w 0x191c2224b278a32 0x74428b44458b9e 0x12c42a44b2b838e 0x63e0c78a10965b)))) (q (q (q (w 0x158a508c4b914a5 0x2cbe2ba857907de 0x956118823704a9 0x29ba599c1631445) (w 0x9943884b3f88da 0x82e2f4820a9683 0x105a2f4c1a914bd 0x252fc2d905ba)) (q (w 0x78c024815903be 0x4dc03f820a9687 0x2d160f482d48417 0x278c2a74b4784c2) (w 0x17fc15549e3814a 0x262a2ffc21f0557 0x97c2ca4b4980ba 0x1b5c1d386e49697))) (q (q (w 0x7c40ee4aa19542 0x1bca5a7c19d169b 0x1bb207ac26301ea 0x26620386f90132) (w 0x98e0f9816303bd 0x11625a8c0070279 0x3aa5a9c6510816 0x2d4c4e74b55800e)) (q (w 0x183a5a9c9bf113e 0x24ec0004b57875a 0xe9c32183be9277 0x3ae01880ea8c87) (w 0x2d6635c8b510539 0x18625adc80d14c1 0xb425aec47708ea 0x270c3ee4b5f854e)))))) (q (q (q (q (q (w 0x167a5b0c2dd0faa 0x2d8e1688619054e 0x288a5b2c0df16a5 0x13142b94a2382ce) (w 0xa8c0a14b678992 0x2da630b826d04e2 0x1d3439982650e19 0x1fe405287a68e1b)) (q (w 0x2db62d2885296d7 0x2d4c2ef80d916ad 0x116a5a9c42d0862 0x1afc2ef892906c6) (w 0x11407e436388e2 0x1c5798946808b 0x2d5e06f879e928f 0xdfa022c2b90089))) (q (q (w 0x38c3af4235846a 0x29fe13c8a7e96df 0x2bba054c5b50151 0x9d22dac277041e) (w 0x38447c4b71843a 0x3141968a3a96e7 0x104037432d8192 0x8d611a80fc96eb)) (q (w 0x1eca5bbc2030169 0x4ac3654b79877e 0xe8c4c64b7b824a 0x9942198578931b) (w 0xac41568a5496fb 0x2d065a0872a855b 0x2dfe3d182650fed 0x1a9e353826515c5)))) (q (q (q (w 0x22c25c0c0890191 0x19a25c1c4310746 0x49438b4b85800e 0x2e260928a1c970f) (w 0x29f61778a7d13cd 0x89a5a9cb53137d 0x11cc3264b8b89e6 0x37419f845c971b)) (q (w 0x71e0e38b50971f 0x2e463e48b8d0e25 0xf7a22ac4550a91 0x2be43e74b938d72) (w 0x214a5cac7c70f96 0x272a2f8c4730be2 0x44c38e4853822e 0x2e5e09487028227))) (q (q (w 0x2e6609081290dd9 0x2e125c9caf11725 0x11043fb4b859062 0x11043e74b9b8dee) (w 0x1b7e36f8b16973b 0x2c5e1b581cb14a1 0x21e25cecb9d0de9 0x12a42558b9b074e)) (q (w 0x2e7e1a881b090f3 0x22c25d0c3f30f1d 0x214c3754ba3874e 0xd542f146eb973a) (w 0x29a42ed88fa8bc7 0x2a1c502863f1182 0x2b6c2698309133e 0x18fe0a68a228bb7))))) (w 0x109a271c4cd09c5 0x8c18612 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712446),(2,14647012050793696149510),(3,1026919682631073931),(4,9664806928),(10,6937391252185562137352696987500616),(22,12618090910408166268950),(31,134706483552362),(34,8117346603139205382289),(48,113260100714639),(51,1035945575932575886),(69,981870488190722141),(70,55617229250801190030196872),(73,136126905203972540193729921790144319471626),(76,819738700904062999),(84,118477903405421912725274630),(90,423371354281492506),(117,119857237680271),(121,212523165492200682788326650029407069528578917757329434),(122,12215058489),(127,10551947470165694996502),(129,12618090910408166268998),(137,702614320642777105),(141,29319661174409643805589529),(145,516126),(157,1368202),(158,1400970),(159,8966135553749580988598),(160,1859722),(161,14905419600110310195234),(162,1384586),(163,1417354),(164,1482890),(171,194621209362531),(175,1324087979945549830),(176,1324114368224616454),(181,129208119345182),(182,126456253759655),(183,126456052383911),(184,126456052433063),(187,8966104026902922125513),(199,1040455771153162409),(204,19949416044135956002979846),(205,1342130966025822218),(210,129207784399021),(211,289712427268387664956875931682),(216,8670987639222433071242),(217,1053937981860438171),(218,1053944578930204810),(219,128649974784033),(224,1058448728716075162),(225,2434149150677748454006948261855266),(227,1026919682966642856),(237,792729752825872427),(247,277328793864097631546246447120),(255,500915750973232424705161973518060919259202),(258,995415378108162204),(260,282280554095039643588122443794),(261,282270278373146871828672757766),(266,15638003880),(267,133053122248883),(268,133053390684339),(274,1400987),(275,113652751966364216383438932),(278,126034796609696959604080660),(282,39216688545572550453213186462837874828),(285,73450582312183786861117594),(294,1040432681274720431),(297,828762948696850455),(298,103916131229862),(305,824254950418817166),(309,1441184319908610073),(314,36269877760486248263516184),(341,247606446115881701997610811420),(342,851283145185796126),(352,8670956117324985655441),(353,10551947470165694996494),(363,1094477526137757834),(369,14794739153262386675778),(376,297137346941367964621597106216),(382,12027664488512367419398),(383,12027736546106405347334),(384,12027736550504451858438),(386,1753174),(389,1914089222441812010),(401,128107534688406),(403,14352080331592878678034),(406,564567457854789595003329101972),(416,12175328513094859710474),(417,123617129618052972596756514),(433,29319919523410516331724826),(437,1094503917571096746),(443,95),(474,2028478670243140771177216585777168),(478,14027440272),(479,12987016787981905813536),(480,14295900304),(488,14942268070955837972498),(489,282280555275775397087943393298),(490,12470512453668838203410),(493,1612413472376422503),(495,1094498968896454834),(504,123615100291544634567647238),(508,96768768655375),(512,119308287082633),(514,73752592536779443454320793),(538,10201276503),(540,684613670324084766),(546,2434136767347830231678982132613144),(552,1040450275608436886),(554,111829881506892948152139803),(575,1026942225773822109),(577,262473513392650549699564290058),(583,7896044177063005339680),(586,10551929453568162258958),(591,86441110967250403264249873),(593,299615645240557876847072182304),(601,194620672491619),(602,194621209395299),(603,16242262243),(605,15705358563),(606,16242229475),(607,16443400371),(625,127008962789574),(634,13208413748962376736809),(637,927820695659610193),(638,891425031574052344718489354278),(639,8633913992245169733770),(656,269902968788200383292715319340),(657,901329760518984575619112189995),(659,34760565381074805980643366),(660,130307833077937),(670,932341891634380939),(673,13651113095330339184727),(679,10551929453568162258970),(689,1675403390463148084),(690,112443752355270242096021554),(693,7505387856700126030729720984199195),(709,120406858768467),(710,28991799358),(711,14351864145614343323654),(712,1396182408629731366),(713,14499438098204019736582),(714,14315123789751604543522),(715,2312442300355490579888528234397714),(716,14942159955973048975366),(717,113813010628679),(718,15089733908562725388294),(719,15089887040847405711394),(720,3449143),(721,34155991687202664580775968),(722,3514655),(723,3547451),(724,3547423),(725,3186959),(728,13872496536163193389109),(729,1058448728514674830),(730,1094492919233421465),(731,3514649),(732,3547417),(733,3514653),(734,269902968788123804504984715298),(735,2842911),(738,12214599737),(739,842269899086766219),(740,14499591230488700059682),(741,14647165183078376472610),(742,14794739135668052885538),(743,14499591248083033849922),(744,3187043),(745,127008761110703),(746,3186983),(749,8929264587448589607080),(750,118207567044679),(751,3579091739247529934880),(753,1058459725174284427),(754,104575551798932480008347677),(755,963869287847886934),(756,846779546028187787),(757,3187015),(758,3383607),(760,1967626491787611837139942826549262),(762,3547447),(763,1425546),(764,3383611),(765,3468267142023601274906),(766,129207784136843),(767,247606446115877198397983440924),(768,1130563),(770,117570471193471488694116358),(773,3547457),(774,3219787),(775,2028448957264014187361744988487686),(776,3252597),(777,14647165200672710262850),(778,3285347),(779,14942313105852063088706),(780,15052993570294320398402),(781,436883252742389791),(783,3318099),(785,3724368744495445259213762556098501381221564482),(786,3318109),(787,1630361895557636173),(788,262466865186225991416331493382),(789,93695994050526330485137430),(792,3481935),(793,3514703),(795,2028466291749516060052333485178886),(796,1040450275608510665),(797,1130526),(799,8929264565456276480169),(800,3449175),(801,34155991763780352463994912),(802,3514711),(805,3383643),(806,104576031414278396255133725),(808,3514715),(813,15436169318),(815,16241475698),(819,13872771265090003206240),(820,1130608),(822,10470113308),(823,1130616),(826,8966144560948835467414),(827,3449191),(828,57128644878783260614418486),(829,103366643802266),(830,1179681),(832,3383659),(833,3416427),(834,3481963),(836,842270998598623371),(837,15704604778),(839,1094495670428688586),(840,1612413468148555846),(841,12765561280205473407007),(842,102816485294234),(843,8375664084311025746090),(844,3416435),(845,3449203),(849,10551974509357457203214),(851,819754099772031033),(853,396364600662482975),(855,1094478076094898346),(856,1040449725315760270),(857,122408203798455938494070850),(858,100949254004974105169363023),(859,2842959),(860,1026919683100868776),(861,1589804757080735776),(862,986403780672577675),(863,27918057534),(864,28186492990),(865,28454928446),(866,34760417753075723381891134),(867,11806195462790361382941),(871,2454431560583041301546289728946210),(872,120409073991837),(876,792729753094307879),(879,810742502202146832),(881,85769423659067),(885,5801229707492707114780968733630486),(887,10201677848),(888,1094503917571219669),(892,963870386016215063),(902,6715038215284136869918),(919,34156139261155254525624352),(920,12282052665),(935,932356186829086859),(936,119861331804371),(938,12214943798),(940,12483379258),(941,1035927981598785678),(943,13825556558),(945,14315123807345938333762),(947,14630862938),(949,8412701699742960402574),(952,70730683825120790760251596),(954,8634058125577939419334),(956,124807925784691),(958,16617114724944771795730637837180223498),(960,4464535438291236159520),(961,1044962122311000233),(962,8966104026352293486731),(964,71032730812578761746538634),(965,117570471175457090184601610),(967,62476170255734852596722090179832643650),(968,28723388447),(969,963141229284199191599173033999),(970,1040428282691272873),(971,936862534161621046),(978,3858184104722370473047683692431122950143557650),(1023,6899915550115629490349),(1024,18777373921608059924081185396179214370),(1050,1089970077414260850),(1063,1094495120471548102),(1064,27716730939),(1065,86441775194167088290963478),(1066,792347517355601882278124781600),(1067,12322934001327489499206),(1068,196819561537603),(1069,74055672541911589154381974),(1070,3449209),(1071,196819561537571),(1072,125359158403281),(1073,12483739711),(1074,113813011112078),(1075,104575662488404121520398365),(1076,29319919523412165397839901),(1077,1058459725644046478),(1078,3383583),(1079,2629919),(1080,126451421356128),(1081,126454038577241),(1082,10552519497143265533974),(1083,423372453860212768),(1084,106393072869246211692658720),(1085,15089945614031377539106),(1086,299616552193190518950048956448),(1087,86441553801713007995387935),(1088,1292567181674283040),(1089,36574286196931022201487422),(1090,12322934001327489499150),(1091,12215238719),(1092,10884029392041627942946),(1093,837722313356206107),(1094,299612925157463746132197179424),(1095,1094503917638443206),(1096,1026940026482163865),(1097,4169401060405654708286),(1098,2454451367624149564049094705676313),(1099,240188780772721991280060792854),(1100,100615380738099),(1101,13872496542763753201752),(1102,1026937277300465809),(1103,28723363902),(1104,23287545918),(1105,28413114347620815381717014),(1106,3468267126628559273998),(1107,27716730942),(1108,8523422699330979070151),(1109,8634058129426230091926),(1110,1058466873409683663),(1111,1094498968359354550),(1112,3579091737048506679328),(1113,1967626492089843368627883596832785),(1114,96768768688283),(1115,79171347423262),(1116,1491007),(1117,2028448957264014187371642338213922),(1118,4464634535077439062072),(1119,3481959),(1120,1040450275608486038),(1121,1026940026280878283),(1122,8412692695292820635790),(1123,1053962173196869770),(1124,70730204160228680669446282),(1125,1040440377856114857),(1126,8523422700980246069390),(1127,1094498968963571890),(1128,13892722831),(1129,12483674206),(1130,12507189738243388162054),(1131,111225640025567413313937456),(1132,8356652372349728772538716555444256),(1133,1466506),(1134,2028466290842674116885172300431366),(1135,118211527385238),(1136,3468267141473241481242),(1137,2629947),(1138,8929066404873044705419),(1139,240186966941153587736965496854),(1140,1044962122311065775),(1141,28411970586423007132172302),(1142,56825417187140972093513867),(1143,1040432681274695830),(1144,3514721),(1145,86322065391674),(1146,8486475169637231820950),(1147,3416379),(1148,1130592),(1149,1040449725382910154),(1150,120410416455834),(1151,10588710351726105116694),(1152,10588710352276196474902),(1153,1906764406486890646808698917437462),(1154,1067478470241165512),(1155,2547999),(1156,11745214602),(1157,26599578134329822517215302),(1158,11585073225236054728730),(1159,1040432131183337622),(1160,125359158419656),(1161,117659958714422),(1162,7933036814229268979851),(1163,133606032556210),(1164,103366643826827),(1165,12282151050),(1166,1058448728581857446),(1167,1062978718233223343),(1168,981868288160776225),(1169,1094504467595583658),(1170,68625776815219043325679982822327705674),(1171,2892111),(1172,3416411),(1173,968388282987126926),(1174,936862535235518608),(1175,1687726),(1176,990912328639307915),(1177,1044962120432017583),(1178,1040432130981970062),(1179,13577312604388730839117),(1180,1035930179346415677),(1181,1425502),(1182,13208413754460270542886),(1183,1040450824424702118),(1184,28411823012470417455759374),(1185,1040455773166624934),(1186,1053905541636317214),(1187,68915671624570731414896779),(1188,1053905541636317280),(1189,8523422700980582056135),(1190,116560246309013),(1191,8523413693780991590574),(1192,16309330130),(1193,16616688732437931716369072554770653190),(1194,932347939015483531),(1195,3481969),(1196,1026941125658214554),(1197,1666447868322136114),(1198,6494024117452704669832),(1199,3039543),(1200,1855549573910167608),(1201,113812742193233),(1202,102816753819802),(1203,16616688732438838669006218255830958086),(1204,2028404384168011861222355525255174),(1205,1612380482732572742),(1206,128649974456375),(1207,1896072624640639014),(1208,129207784038539),(1209,11806461176817576706080),(1210,111829918476942290041921591),(1211,1058448728581857422),(1212,3468343710914586329102),(1213,247614002861602096447494873094),(1214,1878064824006098994),(1215,13651108582383788974135),(1216,1026941125658230984),(1217,11437499272096421175334),(1218,68916852369334729495330955),(1219,103916332564659),(1220,103915594293390),(1221,96218677321870),(1222,106389936675054052161740873),(1223,104576031423286146071412815),(1224,289712427268365160154757873716),(1225,1035946125889749142),(1226,1094495120404332698),(1227,114363102093451),(1228,8412710711340798935190),(1229,8412710711340798976150),(1230,118211594494102),(1231,125908511481958),(1232,99517681959056),(1233,100615380688935),(1234,12416557208),(1235,1693488158186733624),(1236,1914089222441615402),(1237,1094477526070509718),(1238,1094477526070542490),(1239,8412692696942356586638),(1240,119311374598343),(1241,106389641527148872540094481),(1242,932353984919879819),(1243,1094495120471548054),(1244,86441406115155582617075737),(1245,1094498968359362743),(1246,29922832695026112912244742),(1247,3579091739248066805792),(1248,3468402267056396288026),(1249,3948017612972844769342),(1250,120960976576539),(1251,127007620407462),(1252,8634067138824709456076),(1253,86441664356061815668711446),(1254,1855517135364096048),(1255,3468267126628559306774),(1256,564565645462391544464620978314),(1257,1040449725517127830),(1258,1040432681274704047),(1259,8929205975224974860378),(1260,129207784562893),(1261,1099011914909311159),(1262,13651113095330943262770),(1263,133604756594739),(1264,34156139369260888915304480),(1265,215420307252143256309569151002),(1266,93694961032856553415655455),(1267,13577312604388730871887),(1268,232759326963731764560974307354),(1269,252569993078367505851036745734),(1270,61057026490673648194666635),(1271,8966176068551893532811),(1272,106389936675054051289276448),(1273,129207784546474),(1274,100949106390486919353589774),(1275,3468267139824309649430),(1276,3579091739248066805785),(1277,8707921672962785788108),(1278,13577312602188029493265),(1279,12617969311018801094687),(1280,8486475169637500305608),(1281,13208413754460270772294),(1282,1040456873416532166),(1283,100949475365906288218857546),(1284,927843788289327131),(1285,102265051283483),(1286,824256049930616982),(1287,986391685037965469),(1288,1094503917570941109),(1289,1040450275608510671),(1290,1094492921246490777),(1291,1950092727538876448),(1292,73450951463264434129682638),(1293,136128068501605072126751667825461470355462),(1294,3468267141473107181597),(1295,133605831139541),(1296,1089973926376063130),(1298,13355924648406880313355),(1299,1094495120404078731),(1300,12550791339),(1301,2068998919981883390543564107759622),(1302,120410079993883),(1303,120960976511003),(1304,118761685434451),(1305,927840490828922958),(1306,6775131975356348764950071230414920),(1307,972895730301067417),(1308,193138594659002634868287946758),(1309,125359158263965),(1310,1666456664415027250),(1311,981870484633411611),(1312,1967626492089843292043600120201238),(1313,11806461196059500052505),(1314,846779546095444138),(1315,846779546095444141),(1316,102815746965642),(1317,8929206035155875692742),(1318,1044962121573015718),(1319,824258249557745814),(1320,1094504467595583690),(1321,133605830877365),(1322,98967590600734),(1323,1040455773099507878),(1324,12322848430735546228806),(1325,133605830910133),(1326,1058466873409249419),(1327,1540282755446235158),(1328,247616118703174372530829410332),(1329,109411734719749163661615131),(1330,916177787583101432530488442964),(1331,13651113095329265180691),(1332,8929264583050610270409),(1333,1094478076094898315),(1334,118761684885527),(1335,120960977158219),(1336,1094477526137757862),(1337,34155733495852521648275488),(1338,1089973376687325334),(1339,1441253589745270816),(1340,8929070911221921120426),(1341,4280162592940142247998),(1342,911193692718559914615343013959),(1343,65288746528717261354746001),(1344,1094503917638443174),(1345,1094478076094898330),(1346,9003105606939157643476),(1347,1044962122311327951),(1348,503637843795665278203456558679590902759458),(1349,8486484121854260568154),(1350,101716571013289),(1351,8929066404873380405418),(1352,121510666354899),(1353,8412701696994047139994),(1354,936862535503929483),(1355,1058470171206344843),(1356,129666223359703027364331542),(1357,129207784300717),(1358,842269349196808334),(1359,833262149740863630),(1360,113259362132049),(1361,981868288160776281),(1362,549957784193497929607120731413282958934050),(1363,100949253964441708053258310),(1364,8486321992267675230262),(1365,8966104026349072146571),(1366,102816485359786),(1367,100066027626524),(1368,1058470170803527855),(1369,102816149790865),(1370,96216999387166),(1371,990912328102027403),(1372,129758144512139),(1373,13577348635934797389872),(1374,12064621012759039246370),(1375,3948013103325701980174),(1376,111612913746075),(1377,1896078671618916402),(1378,981843547941068830),(1379,104576031423286146071388186),(1380,1094503917571219657),(1381,12349530250),(1382,96768768655499),(1383,792729752825061391),(1384,824241750708305944),(1385,13208386729564038815782),(1386,153825742750172195952898288667683769876514),(1387,963870386016665623),(1388,96768768565387),(1389,127008760987814),(1390,113811198697502),(1391,66497856869815823421874316),(1392,1089997561312190569),(1393,98967590600824),(1394,8671005660219421343883),(1395,8412701699739739078795),(1396,63),(1397,13355924648408021327914),(1398,1058449279075877039),(1399,968375087236792473),(1400,124806650757288),(1401,8412557571359201657000),(1402,1026919682631073959),(1403,8043694750228364476572),(1404,13872496542763753201720),(1405,1099011914909573335),(1406,981897975645864011),(1407,7674777882602323132555),(1408,1058466323049701515),(1409,118761685925911),(1410,2292159898610742275262896285294626),(1411,1058442681200525451),(1412,73145620441881706022551584),(1413,911194901644717342652514574440),(1414,98967590600800),(1415,8670987630975357599883),(1416,968374535332282392),(1417,85768014356507),(1418,126034464712438064106168349),(1419,1094503917571096749),(1420,1035926881885814886),(1421,8966176092743230144678),(1422,93694961032856553415557151),(1423,1099011913835569335),(1424,6936696433977169379421),(1425,98418103279782),(1426,1950125162796302374),(1427,71032804635591001771688075),(1428,13761780040724289822754),(1429,129206173704365),(1430,13651108587333000773682),(1431,113652751966364216383176756),(1432,1058470171944239243),(1433,73146875104243433854066857),(1434,6863017558368784269427),(1435,34088618950688),(1436,3383358),(1437,114363102445583),(1438,1324114368224616471),(1439,120406858768459),(1440,100066027577372),(1441,423372453121941519),(1442,11806195461140087308305),(1443,11806195460590331494417),(1444,932341341543014539),(1445,117269494108169190139822114),(1446,788225053955334286),(1447,842269349196734606),(1448,1026919682631098536),(1449,84565774196364140965496524160563551861501089175126022),(1450,68916815309192502525001883),(1451,6863008500583537827867),(1452,8412557569709464420506),(1453,539769967974524117407022727196),(1454,123314123386407213708361757),(1455,11806195461140892614685),(1456,8634058061797673951294),(1457,29231147898225489307122972153248125339213305741341),(1458,1967626492090249233019706968113183),(1459,206716307021912),(1460,20106601885204116591857458377887522850),(1461,8043744286519219970071),(1462,129660651740331165289259022),(1463,986401578629161038),(1464,36269877760485698507702296),(1465,102814874558560),(1466,62870046285209169762017416),(1467,4243174508307478405146),(1468,106392187177829944342790176),(1469,85771571437601),(1470,13872496536165609562167),(1471,113261912113209),(1472,65289853400915678606860438),(1473,29319919505397218072313888),(1474,98967590600816),(1475,927827291655487521),(1476,3579091722753446117405),(1477,931043344108455660063375917129),(1478,104576031436796394391986205),(1479,104576031423285595711201291),(1480,7018293135022669957784852675117087),(1481,73450656238788712510881960),(1482,13872987473606244515896),(1483,83570400698401),(1484,10201341985),(1485,927825092632322126),(1486,837753100084912186),(1487,71032730817082911062605962),(1488,511804786795851901293456663641920941654082),(1489,34155733495850322625019936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451797,get4 s2451797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112a4b0c8a712c1 0x288e21184290642 0x2e825d2c4ed12c1 0x220c35683ad075e) (w 0x13b445388b1137e 0x2e9e322802c9743 0x2ea64e580ff0e35 0x32a5d5c13d0a31)) (q (w 0x8f404c40cb87f6 0xa3615d828c8133 0xa42147c2bb051d 0xaec14442918576) (w 0xa2e15d828a8513 0x2a9a24dc49b13e9 0x123443349f5892e 0x214e249885290cf))) (q (q (w 0x8ea24cc499171d 0x12444f8423b841a 0x2a9e15e8b4693e3 0x14820e1c4c50385) (w 0xb144f14521898e 0x127624e89e893c7 0x23824f4c7d516b5 0x124c52048e18576)) (q (w 0x1e0615e87808927 0x17ea4b3c13712cd 0x12342f845fb8576 0x17c615d8a1c891b) (w 0x1c324bcc49712f1 0x2d9c3c7470d8246 0x287625c85528f1f 0x18aa520c2c51639)))) (q (q (q (w 0x12444c6462b8576 0x263616289e48923 0x186a24bc497158d 0x45c246461b857e) (w 0x12361d4838a822f 0x118a0e5c1cb16a1 0x227a4f2c4671582 0x297c3e94ac7974e)) (q (w 0x24760b1891c94bf 0x1f0258ec16915b5 0x1cfa3dec7bd0866 0x44e5bd86dd0226) (w 0x22363e7888d0f81 0x2d1e26d801712f5 0x22ee27884ef1175 0x176a599c14d1665))) (q (q (w 0x61e5438943030e 0xbb22edc0d10519 0x10ac51846398c72 0x2b8c2198b0c96b7) (w 0x10cc4114b0d8bce 0x1f3a5bdc84b100a 0x56449e47bd8f7a 0x15244d184de971f)) (q (w 0x108c21383c305de 0x2e9e06a84969347 0x268a0cec19d16a1 0x23441cc4bad8962) (w 0x2ec601d81dc975f 0x289c0ee88b51555 0x2c1e02b8b069557 0x246a094c1290de9))))) (q (q (q (q (w 0x1054182491b8156 0x2b925d9c08f0156 0xacc4a34ae580b2 0x2a7c5384bb58536) (w 0x39c0188b5502c6 0x1abc14e82af0566 0x251a54fc2130352 0x1fba0d1cbb50346)) (q (w 0x23f4176494786a6 0x2b1c39e48fd8606 0x1c22563c74b0e76 0x228c4084bb581c2) (w 0x225a5dbc7c70e8a 0x11ac23483c308da 0x2ee651d8044912f 0x1284299850303fd))) (q (q (w 0x10ec276845d08b2 0x108c1824bbb887a 0xf0c5dec42b0866 0x1c9c0458867137e) (w 0x15c45286cc977f 0x23c12881d70092 0x1c6423983be9783 0x2d723fcc7e50ff2)) (q (w 0x1c5c1d78bc390f6 0x26fc5b3875d0fa2 0x229c3568ba31162 0x1ff45e183be978b) (w 0x1f9438c87610fa6 0x58c49e8b188ec3 0x109c12c82ef02b2 0x10ac219843d0ec2)))) (q (q (q (w 0xb4412e826d178a 0x198433b89551782 0x1b040f181ed0c06 0x1d860d48877114e) (w 0x1d823f2c1e31599 0xa7c15a82af0566 0x1d860d4829b053a 0xebc23785ab0ec5)) (q (w 0x22c44df89b300aa 0x16ae45386611746 0x167c43b81c51575 0x9b41f9861910f6) (w 0x217c5d2888304e2 0x19dc34684ed10b2 0x229c3568b670d82 0x16ac0068bb69783))) (q (q (w 0x1f1c3a288110586 0xeb41d78bc10fb6 0x1ab445889bf16ce 0x16ae44f85a5114e) (w 0x23c05586eb0dd9 0x2e7407f8aa28dd7 0x2f0e04780ab0dda 0x8ac594cb29165d)) (q (w 0x9742ba82d105aa 0x130c53a82590a76 0x217c49e8a0302b2 0xa841464bc589da) (w 0x163c46c807b10f6 0x11643b186190942 0xb0c06f800d06c6 0x1f1c3a28811176e)))))) (q (q (q (q (q (w 0x2f143b787db1052 0x2ef421383c305de 0x10ec21e83051786 0x16ac21584330882) (w 0x229c3568603003e 0x169c44f86510b4a 0x16ae36086770b1a 0x11b45e0894708d1)) (q (w 0x22c44df83ad075e 0x12c42b549479746 0xf0c1ee87010e0a 0x11a4233833106ae) (w 0x1bb45ce8485139e 0x169404780ab0dd6 0x1afc34c8683113e 0x109c1778bc48dd7))) (q (q (w 0x229c35686030dd6 0x110421586c10cee 0x215a380c433060a 0x23f43f783bf167e) (w 0x2ef421383d705de 0x1c0441588730156 0x251c2158433060a 0x227c33086330b56)) (q (w 0x2cc5114701914e 0x1c063b087009057 0x1c023b0c1ad1661 0x2f12380c93b15d2) (w 0x1b0430186ad0cee 0xebc5e04873914e 0x251e45889bf075a 0x288e04789cf15a1)))) (q (q (q (w 0x204a3fcc0670ff1 0x2eec58789ab13ae 0x280c0ac84af0986 0x109c1e182ef127a) (w 0x110451187f90846 0x21644a3842b0866 0x198434686510cee 0x13b4453889f0d82)) (q (w 0xe9c4cb87ee8ff3 0x11cc2ef89d7873a 0x39c3fc87231022 0xc401c80cf01c2) (w 0x109c17788728ff3 0x10cc22083051446 0x22d2439c9470856 0xd0c30d4a2383c6))) (q (q (w 0x79c391893916ba 0x177c46c80e303d6 0x1f6c3b788a70b56 0x33c43987451052) (w 0x21cc4eb88b1087a 0x33c49d8ae90ff2 0x246c37743438e02 0x251c2198441060a)) (q (w 0x1bbe13988bc8b57 0x196a380c12d01ed 0xd0e1a18ae90b56 0x16ae09281210e11) (w 0x17a43fcc1210c75 0x16aa439c5ab056a 0x8c4119811111da 0x48456348ed8432))))) (q (q (q (q (w 0x48439c491b8866 0x251e24284669273 0x23c209891b0786 0x16ac33e88ed04ae) (w 0x7fa4ebc3050866 0xeb425784a70c4e 0xf0c1f5878f0aa6 0x23c5d9841305ea)) (q (w 0x156c2198b6709da 0x1d445c04ac78a76 0x28ca3a8c553150a 0x1214234804506a6) (w 0xbdc257875114a6 0x5640b184dd09b6 0x2e644eb8ac704b2 0x198408885ab0cfa))) (q (q (w 0x191445386ad0d1a 0x216435f8683113e 0x97427686c10cee 0x10cc441855b174a) (w 0x17745d249d7860a 0x95c0ac825d09ba 0x19dc27688ed14ea 0x2ee452a45dd8d82)) (q (w 0x109c22481210e86 0x5640b184dd05de 0x2ac2d5867d0222 0x1f9429c48ed9732) (w 0x96412e8ba5094a 0x2ac2ee85b511da 0x1b04346867713ae 0x2e6443984ed114e)))) (q (q (q (w 0x4843a245dd8cfa 0x2ba43fc85dd10e7 0x16aa2eec3431276 0x2b1c48d48ed81c2) (w 0x1a343308b99011e 0x227c32288a70d5a 0x19dc42c86bf0d06 0x10cc44184ed0d82)) (q (w 0xcb40804859860a 0x8640aa82310466 0x16ac5cc811104ae 0x9641ed87508433) (w 0x9742ad88590432 0xc142198ba51106 0x13b42d58b990222 0x1cd210cc6c10cee))) (q (q (w 0x7dc09082c9016a 0x8c65cc825d15de 0xbbc0f186d909b9 0x10ac25284270a72) (w 0x8640558231174a 0x229c360868d0cee 0x38c4398b9909da 0xc401b88ed0b56)) (q (w 0x31210cc0cf0056 0x1fe2062c0c90802 0x24ec57485dd0432 0x2dec4df42198686) (w 0x58c3f288768463 0x6a414d81a3053e 0xfcc37787028467 0xd9c1c28a611766))))))) (q (q (q (q (q (q (w 0x20bc3ef89bf1162 0x19844f8889f0c8a 0x1bac5bd432d914e 0xd4c3f9832d0882) (w 0x282c40a848508d2 0x4244e5810d01fe 0x227c2d28749011e 0x19445df432d8f96)) (q (w 0xf6e40a87cb113e 0x9ac4b082a30d9d 0x229c30182731486 0x21dc5b482d48803) (w 0x229c30180650762 0x21c0f98b8480cb 0x4b407c804500e6 0x1c0c03286e50082))) (q (q (w 0x11b4237839d0802 0x1f7c3bb89bf1162 0x13621d8c049105e 0xa840cd86cf0a0a) (w 0xbbc05a82910546 0x1674213845d00f6 0x185c30c83c30bc2 0x10ec21e8b7b177a)) (q (w 0xf6c1d882918856 0x37c3518363001a 0x1f7c3bb88151146 0x19442d2801f105e) (w 0x19dc2c685a7113e 0x20c411987cb0d82 0x3403d858e8763 0x11d408580b50ec6)))) (q (q (q (w 0x1c9c50582a510a6 0x1d2441787df0eee 0xf6e3e5889f0b4a 0x4b4282c01b00dd) (w 0xbb445e82730e06 0x3c453083e507e6 0x1fcc55089f107b6 0xd41a9802f069a)) (q (w 0x11b41ce836708d2 0x20bc3ef89bf1162 0x229c330801f1062 0x1d8442143db889a) (w 0x12f442489a30962 0xf6c2158b7b0cea 0x19dc119832d0762 0x20c435f86c10d32))) (q (q (w 0x2ba43348749107a 0x2eb2119c2191276 0x1a6433b808f0856 0x1b044e789bf1086) (w 0x212411885190d7e 0x39c54f808b097a 0x20c449d8ae901c2 0x33c10c8749107a)) (q (w 0x8c611980370072 0x21dc003829f15bd 0x1cc00c81e303e2 0x1c0c372812d00de) (w 0x11bc1ce840100ca 0x1ddc4df88b108da 0xa44418882f0fbe 0x19dc04786a3001a))))) (q (q (q (q (w 0xd8c2d286510b4e 0x227c2c686c1139e 0x7c41787df0eee 0x1d2440a80ed0f96) (w 0x196018802b019e 0x9c403d81b912d1 0x186c05a85fb04da 0x38c39382a51712)) (q (w 0x1694085800d00ca 0x8c43e5889f139e 0x1ddc49d8ae9003e 0x1d2441e882f0fbe) (w 0x19a411980cf0432 0x4843a440658432 0x19610c80650463 0xafc3a642198f3a))) (q (q (w 0x75c0b181a28467 0x78c0f686e900ae 0xa6c14f823310ee 0x6a4032884b1072) (w 0x8ce032866f0432 0xebc1f3821d1609 0xb444df8363016a 0x2e2406a886910ce)) (q (w 0x229c30182a508e6 0xa4615d889f0ca2 0x14e405b84f104e9 0x1a3433083b31366) (w 0xcc403e845c816f 0x1042d7803d000a 0x64c05b86e900aa 0x3412b81f711c2)))) (q (q (q (w 0x21d406f82c3011e 0x8f41c0805d0e9a 0x19442d2801f0432 0x2064148872b113e) (w 0xa8c3bf87e3106e 0xb5412e88770542 0x212c42088a70c06 0x19411987cf0576)) (q (w 0x11c423788ba800b 0x1fdc1d383bf0a72 0x21dc15182a1000a 0x198441b87e30efe) (w 0x212c42088a70d1a 0x206411987cf0576 0x86c571400580ca 0x7742d7819f0b96))) (q (q (w 0x1dfc1c0805504c6 0x1ba402b801f106e 0x2e0c50d8a06816f 0xefc237889f0c66) (w 0x1c20cfc8a70cc2 0x109c18688df064a 0x2e8c215819f060a 0x23c00680b70fee)) (q (w 0x1043a688750586 0x79c0f586e900ae 0x1cac00281e303da 0x1f8c3bf88190522) (w 0x227c2d28219106e 0x210411987cf0576 0x2b9a002c0651096 0x19410c883900ba)))))) (q (q (q (q (q (w 0x23c4e54071800a 0xc1417784270e9a 0x11a41988a070712 0x11b41d387cf0e56) (w 0xdb42778a60816f 0x11a20cfc5370a72 0x7b437480571762 0x2dc078819f03c6)) (q (w 0xefc215846d07da 0x1c43fb83a71746 0x16943198005089a 0x229c44f86610d1a) (w 0x212c42088370fc6 0x8cc3e782bb0432 0x1f41e9400580ca 0xa8c15088ba80e3))) (q (q (w 0x255c05bc2d30a72 0x12b433586650c16 0xa8c2cf419f8576 0x255c15d80b68437) (w 0x2de43686030b86 0x8ce21f826b1609 0x109c039831f0619 0x8cc38380ab025a)) (q (w 0x78c0f686e90082 0x1dfc4368603016e 0xe9c42088370fc6 0x1caa119c42b0fee) (w 0x2d6c22c4275890a 0xcb644f8651137e 0x1603280050cdd 0x20244e780a316a5)))) (q (q (q (w 0xec641b87e30efe 0xcb64e7808f0659 0x206415f84730762 0x384073874d0e56) (w 0x7c06780651096 0x10c445842bf800a 0x11bc30743b1875e 0x21d45b280a3013a)) (q (w 0x1dfc40c83630e9a 0x7c06788370fc6 0xaec1d8889f0b4a 0x7ac5b843b18f9e) (w 0x2e2405a861b03ce 0x1d3439589b9054a 0x227c2d283b101c6 0x1f3c15d80cf1012))) (q (q (w 0x33c196874c8763 0xafc1d887cf0576 0x206411e884b000a 0xc4c4bd43db80ca) (w 0x10ac26f8ba31162 0x12c453a89a302b2 0x21342038837108e 0x1b0433b86bf0d32)) (q (w 0x1694161800d011e 0x1f3c15d88a3113e 0xe442084bd0a32 0x212c15f83b1006e) (w 0x1d34238846f047a 0x194002881907b6 0x2cc27784448803 0x216c12e89a50b46))))) (q (q (q (q (w 0x67c43a842b011e 0xe7415c8589016e 0x265c57181e30a52 0x1f8c3bf8b4903ba) (w 0xaec01b8031106e 0x27d226fc4070f9e 0xf0c177845d0d6e 0x10ac0478423084e)) (q (w 0x1dfc05b819f10ea 0xe9c3e788370fc6 0x239a294c8190672 0x1f3c15d88750466) (w 0x8ce3fb83a70e9a 0x137c3fb8a230a51 0x12ec4238a530432 0xec401b80cf1082))) (q (q (w 0x11b411e884b057e 0x11cc395847108de 0x20641ed8401000a 0x10ac581421980ca) (w 0x2dc0cf83d910ea 0x2194292839d05da 0x1f8c3bf8517132e 0xc401c8839106e)) (q (w 0x24a05bc7cf006e 0x1c1c0cf843f0122 0x1fdc11985b5074e 0x2cac0b180b715e2) (w 0x14640ee81e103c6 0x1d3420082190f3a 0x11bc23984710e56 0x1f8c3bf881907b6)))) (q (q (q (w 0x7c0678841106e 0x1f3c01b80310072 0x212c00282bf0762 0x2262049c23d00ca) (w 0x273c30d80b5011e 0x1cac152874d0576 0xafc04980e30f9e 0x19bc00280cf00ca)) (q (w 0x4843a6400580ca 0x1603280050127 0xf8417383f511e9 0x4e42a440659326) (w 0xec54a40b7826e 0x67e1e58b2c826f 0x2d1210cc1ab1491 0x270c3a3423384e2))) (q (q (w 0xc403342bf8e72 0x3843fc43b18072 0x12c457543db8b56 0x10fe09087428803) (w 0x77c0f081890339 0x137e0d4829c833b 0x2812294c34d08c5 0x5044a144e389c6)) (q (w 0xe6401a85a38276 0x14a629489c88b5f 0x2b5a2dac18f0c7d 0x28a414e40998132) (w 0x4ec0a28ada8b97 0x252c42745dd8282 0x19960d4875a8c7f 0x2351c1af0279)))))))) (q (q (q (q (q (q (q (w 0x1ade1bb81e303ba 0x1cf2367c3770e19 0x37c22c42bf857e 0x37c196445986ee) (w 0x1b6649c87e8865b 0x1cf2375c1211041 0x1bac3a346ef8242 0x1cf408a871a8dd7)) (q (w 0x1d0e377880a8e1b 0xafa31cc9510c71 0xddc49242bf88b2 0x1f9645085e48ea3) (w 0x205242cc98f0e8d 0x1c9242dc7e7074e 0xddc15d89c30bca 0xddc15d86bf1252))) (q (q (w 0x108c0478ba88bcb 0x179424b83c30e8e 0x169435f89291626 0x17961bb82bb113e) (w 0xddc4058aa3137d 0x21a64fc86f690cf 0x205244ccba70e39 0x23b640588bb94e6)) (q (w 0x1cfa433c92110cd 0x24a4410871d0c9a 0xaec2f286bf0b56 0xa443f945e586ee) (w 0x1f443ae87170db2 0xa461bb87e90fd6 0x16ac38e81150e7d 0xa462f282908b57)))) (q (q (q (w 0x16ac14888ed0fcd 0xa461bb82bb08da 0x208457e86930e7d 0x108c05588ae8bcb) (w 0xaec15f48ed8786 0x2ac25d88ae857f 0xafc1e184230c72 0x24a447885e510f2)) (q (w 0x9fc15d86bf113e 0x116442c487986ee 0x11b443c485986ee 0x216243cc4870912) (w 0x11b431c83c31142 0xddc24384890576 0xafc4768b988c73 0xaec35f89290bca))) (q (q (w 0x18e425d837704fe 0xa4423688790db2 0x20543778a728523 0x11b414887e71016) (w 0x422148c3770576 0x179215fc3771202 0x17961bb82bb1142 0x286231cc93311a5)) (q (w 0x28c422c46ef8b02 0x1afc4e78929011e 0xaec236873f01be 0x287c245485986ee) (w 0x21e650c84b906fa 0x81242cc8591015 0xaec196420585ca 0xe9c3a442e586ee))))) (q (q (q (q (w 0x177c172832d8e72 0x22ea172c3770576 0x22861bb82bb08da 0x1f9a45dc26d0b29) (w 0x216423682e51142 0xaec3f2871c85cb 0x1a4445747e586ee 0x108c21080ab05de)) (q (w 0x116408c83c30dfa 0x19dc41188710e7e 0x207c44f86c10ca2 0x9fc15d846d0dde) (w 0x202c1bb82e50522 0x234c58387f888b3 0x13b4346853903c6 0x1d343a4832d114e))) (q (q (w 0xaec33e88730242 0xb9422c827f0dde 0x1fa2148c3770522 0x1afc49488211132) (w 0xb961bb82bb08da 0x2e1c44981250e4d 0xaec22cc377137e 0xa4423682e50856)) (q (w 0x220c4ef80b485cb 0x207c06a82a50786 0x209c38e88230fca 0x21e422c83770576) (w 0x10ac15d846d05ca 0x23bc1a140d58522 0x97413287a70156 0x19ac469860b05a2)))) (q (q (q (w 0x205409282a50952 0x35440c880b0e36 0xaec23682050896 0xa441fe842b04fe) (w 0x11b42f240d586ee 0x2b245d2881e85cb 0x224437e827305ca 0x207441388231476)) (q (w 0x1224148842b0576 0x21a2172c37701aa 0x10ac4df8b971126 0x224c418444b86ee) (w 0x10ac22588910fda 0xa4415d846d05ca 0x219a172c0d50912 0xb94407880b1122))) (q (q (w 0xaec23680d50912 0x2c5435f40d58522 0xb961bb88d28523 0x112e1bb83a91165) (w 0x24ea22cc1210e69 0x10ec1e945e586ee 0x1abc1128a828d23 0x1f9657489c2844b)) (q (w 0xa5a22cc4590f81 0x203e2f488db027a 0x242cc0e10ebd 0x47c225486786ee) (w 0x21a61bb80048897 0x2912441c4af0361 0x226616881e3053e 0xdf61be8371123d)))))) (q (q (q (q (q (w 0xff61fb83fd1401 0x100e1fb8403163d 0x502450c37d0001 0x193439a48b3835a) (w 0x1a42469c89f0ca2 0x48425584a9073e 0x124424b80810e6a 0x229c44f86610ca2)) (q (w 0x11b420387cf1386 0x1eec3e487c10f86 0x1efc29d837710c6 0x182c5b1449181aa) (w 0x79c0f5843b087a 0xefc321888d0cd6 0x11b41b087cb09da 0x1ee43e187bb0eae))) (q (q (w 0x1f0438981250f9e 0xddc06a88790f8e 0x22361fe848a8d23 0x124410288790d22) (w 0x1f3c3cf826510c6 0x8ac155469181aa 0x182c42e82d1172a 0x19ac33181e703d6)) (q (w 0x1f2c27683bf0c86 0x11b437787c708b2 0x12443e187bb0eae 0x1e7c13288630f82) (w 0x1a4407880d50f9e 0x211c148874c8923 0x1e92321c3770e56 0xc6421d89290136)))) (q (q (q (w 0x26fc35f89cf06c6 0x1ce406983770bbe 0x1fac3f387f70e2e 0xa4439f46638fd2) (w 0xa461bb871d1042 0xe9c196864d0e4d 0xddc35f85df1252 0x7ac15385948d23)) (q (w 0x1e2c16a82d103ce 0x45c33580510c16 0x34c1d383bf0926 0x20b439287471086) (w 0x99414886910ee6 0x45e5b085ab0c86 0x78c14f8a291489 0x19ac30582d505a2))) (q (q (w 0x202c13283bf0f1a 0x45c2d58819102a 0x11b420385ab0cc6 0x1cca08bc4910a76) (w 0xefc330864b0c9a 0x1ea43d881250f66 0x45c3d387a30e22 0xb5208bc8b908da)) (q (w 0x228424542919132 0x45c43c849107fa 0x22321fec377040a 0x8141fe888706fa) (w 0x45e248811710f2 0x209a000c80f0001 0x48439940938126 0xad400042058f52))))) (q (q (q (q (w 0x608b849106ee 0x17a42c08359123d 0x221a1acc2b50912 0x45c15a8001101e) (w 0xddc4e040018922 0xff65628746822f 0x1eec3e48ae911a5 0x1efc23683770e26)) (q (w 0x28dc094448981aa 0x198400284ab060e 0x4a61bb83a70ea2 0x9cc44a86390f8d) (w 0x112419583210dea 0x11643e583a70252 0xce42448a3b0f82 0x1efc3dd87cf0f92))) (q (q (w 0x406a846d0f8a 0x5044ed412986ee 0x84c2c2857d1232 0x12094c0010252) (w 0x4a400087c10dde 0x24ba002c37701aa 0x4a4201848b06fa 0x24ba000c001000a)) (q (w 0x4a4002800106b2 0x161bb81088003 0x104206ac3770219 0xddc256410986ee) (w 0x4a61bb84a8821b 0x43a085c3770215 0xddc22d410f86ee 0xd661bb84568657)))) (q (q (q (w 0x129a1bec3770955 0xddc20a440386ee 0x10561bb84168823 0x1172209c3770825) (w 0xddc46c441786ee 0xe2e1bb838a88af 0xe221c6c3770719 0xddc1c7438986ee)) (q (w 0x116e1bb88ea871f 0x250222ec3771149 0xddc4df448986ee 0x12461bb89ca8917) (w 0x22f2253c37713ed 0xddc2c644a986ee 0x12b61bb86c08957 0x227a2bec3770d7d))) (q (q (w 0xddc361458186ee 0x16361bb8a348b0b 0x273a31cc37711c1 0xddc52c464386ee) (w 0x188e1bb86228c97 0x52326c37710a1 0xddc458401586ee 0x149e1bb85268cc7)) (q (w 0x21f2348c37714f5 0xddc2f846bf86ee 0x177e1bb85de8be3 0x1e0205ac3770169) (w 0xddc43b46c186ee 0x1bbe1bb8b648d87 0xd8a3a8c3771685 0xddc2fd436386ee))))))) (q (q (q (q (q (q (w 0x1e061bb8b888bf7 0x2e823c6c37716ed 0xddc5d247a586ee 0x12361bb848c90a3) (w 0x297a431c37712c1 0xddc1a1487786ee 0x21e61bb8ba28687 0x240a251c3770945)) (q (w 0xddc451487d86ee 0xdde1bb8896910f 0x1602446cb6d0b01 0x191420848958ca2) (w 0x1be404c8732912f 0x22660ef88668133 0x35244fcb5516b1 0x2bdc28c48a1809e))) (q (q (w 0x10407c48a38356 0x229e177838c914b 0x9740f189d510cd 0x12da458c2d305a2) (w 0x7c40ec8a570342 0x24d402484889173 0xdb429b48bd83c6 0xeb4330868d06fa)) (q (w 0xe7c238837c91a7 0x2386068810a91b3 0x23ae43686610219 0x70a476c92706f9) (w 0x1dc002417f82fe 0x1d2a03bc0910172 0x23c420140918242 0x16020e1c4330b02)))) (q (q (q (w 0x23d608784038b4a 0x2092480c3790a2d 0x1645ba40918122 0x246e56c865e9207) (w 0x11c07c80c300e9 0x249659c89cc9243 0x262a41ac2771069 0x78c36149278356)) (q (w 0x24ce02e88da925f 0x962464c8c90735 0x6ac3ad49398276 0x13a60b484e89277) (w 0x105a4a0c3cb022d 0x12c4423494b8796 0x16fe2df841692a3 0x18d631a85a90215))) (q (q (w 0x1f2a4b0c0071211 0x24d4433498f8406 0x4dc02e803c9347 0x219a4d9c353132e) (w 0x17443349b983c2 0x7140de828e937f 0x18d631a838a838b 0x17da4e0c3cb0829)) (q (w 0x1b1c38e45f79212 0xdbc4fd49c38f82 0x1a6c25649c98a26 0x2736236837c9397) (w 0x16124e7c1ab0521 0x255c46b49d792ae 0x2d3246bc585166e 0x103c1c741a18342))))) (q (q (q (q (w 0x15f24edc633021e 0xe1c20a497d92fa 0x12aa4efc417021e 0x273c43349f7942e) (w 0x28061a8846a93f3 0x124d4c9a90b09 0x22040854a0590de 0x285e34285849103)) (q (w 0x22a2453c8a709cd 0x22741cb8399068a 0x22a61d9837c868b 0x92410f807b0b2d) (w 0x182c2fa82d1048a 0x2cdc25581eb03ce 0x4361d3810c9433 0x160211fc23f09f9))) (q (q (w 0xce44d444fd8c66 0xa640d982969353 0xa6619c84168367 0x1e9c3d187b10796) (w 0x18ac2b789749437 0x194c2fa80a513fe 0xf2c327869b0c82 0x340ca89688adf)) (q (w 0x190c085828f0046 0x15f447b85810b4a 0x10c430c428f8576 0x13f435a464f885a) (w 0xe941d086188ca7 0x225e44b85808d6b 0xaec331497585ee 0x6fc114896893ff)))) (q (q (q (w 0x1dc05c817b0016 0x2e06a80bb05aa 0xb440f281e91175 0x18dc084407785a6) (w 0x2ba408a86c68173 0x5ee43488228177 0x38433441e982d2 0x1b1e0f482588453)) (q (w 0x76454681cd1709 0x1b1c0d481e9046e 0x784018867a8d8f 0x19a40f481a90d8e) (w 0x2e00582d083d3 0x7d2363c1891599 0x7d656681e100ae 0x2ba408a8a0505a5))) (q (q (w 0x1d2414f88b503c6 0xa741148727019e 0x116a45dc1e9011e 0x78c3728749023a) (w 0x76446d804900ae 0xa7c45d825103c2 0x236a22dc1e9011e 0xa6c12881e10062)) (q (w 0x7a60f4845b052e 0x19a216bc1a905ad 0x15f20f4c1e90352 0x19142c0445b95d2) (w 0x22ee50b850c8afb 0x2cda4b4c2650f9d 0x285e12e8a0595d2 0x2ba43df870d10a9)))))) (q (q (q (q (q (w 0x215608a872a8e1b 0x28c640a80df0f95 0x21ea51ac2030c71 0xf9c1ea4a438542) (w 0x50a524c411082a 0x254c0854a578542 0x28412f82610546 0x117459b86c30b52)) (q (w 0xa842ca4a598956 0x297e083878b051a 0x190c25386051695 0x12ac2d3896714be) (w 0xd540d6851894bf 0x1440298a5e94e7 0xb5452c82a304c2 0x296659c860305a6))) (q (q (w 0x5e4122828105a1 0xb14091428182ea 0x29ee1a88b268247 0x4320cdc5e10335) (w 0xcc451645e1973a 0x22660f18898945b 0x2a0e26884cf0b11 0x1b0a4b7c96f0959)) (q (w 0x46439f4a85853e 0x207a54acb990dfa 0x162c20949499292 0x162e25686410916) (w 0x1e624e0c2f71381 0xdbc48041e983d2 0x204e4ee88128f33 0x208a21fc43f1039)))) (q (q (q (w 0x19f227dcaa109f6 0x12da480c11100da 0x27764a186b106aa 0xb0a550c1ab0a29) (w 0x25945a842c38806 0xb5c43344038306 0x2596487886685af 0x1e4e22e87930c85)) (q (w 0xec247ac12311e9 0x265a1d8c037126a 0xe62035cad900d6 0x3e21b7c39b06de) (w 0xf0c0844ac5819e 0x2b4609b8afe958f 0x15fc4d2819d0365 0x67610985550ad2))) (q (q (w 0x93c4b288690fd1 0x219a0d9c21315d2 0x21b430182d31446 0x1c5c39c8115000a) (w 0x2ba414e80cf10b2 0xb5c2b4c08f0426 0x6cc12b8ae9053e 0x24643af41b38426)) (q (w 0x6ce10981b305af 0x28cc3af86c710cd 0xa7c11b85690392 0x6cc4d58a7105ae) (w 0x2ba0d9c21315d2 0x53c0ce84bb0d62 0x29c4535825504fa 0x854272830e833b))))) (q (q (q (q (w 0x67413c80ab15e2 0xcc01d839b10ca 0x95453881c9035e 0xc44dc419d94d6) (w 0x676109819d053a 0xb4c0f18ad910cd 0xdf216bc60304fb 0x1824478873f08e6)) (q (w 0x145da873d04fa 0xa7c2d582d710da 0x384067839d14d6 0x23c1098ad101ce) (w 0x12ec20f89ba84fb 0x2bd216bc39b00ce 0x13842aa823b09a2 0xec1cd82d702ce))) (q (q (w 0x26b44f781c90066 0x29ac109819d04fa 0x100c5788916833b 0x60c10989ad0392) (w 0x15fc2aa41c9846e 0x1a240b6423b8426 0xe6c11d84e115e2 0x8dc0e480390062)) (q (w 0x67412d82570306 0x1aba0b6c21314d6 0x50411d4183827a 0x2ba40d9816d0306) (w 0x60e14988b482db 0x4a20cec151151d 0xf5c4ac41b38866 0x133c0e541c985ce)))) (q (q (q (w 0x8ee4a385aa8397 0x238212bc2b5141d 0x24c4294427d8576 0x72617581c885af) (w 0x221a173c2bb0f01 0xb1415f42eb8576 0xb1609a8482857f 0x1bba1d8c0310761)) (q (w 0x4b449044038576 0x13962a783048907 0x2bc2294c2ef0829 0x137a2b4c2b3055e) (w 0x99439944df81ce 0x84007820a8d8f 0x153c520898d054e 0x16a42fa82d1092a))) (q (q (w 0x1d44520420b8c16 0xfe60f183f88ddf 0x1d7e4328905072d 0x105c1ac80cf1641) (w 0x21660b482e48f03 0x207c412894912dd 0x3b40158100910f 0x9cc3e740ed81de)) (q (w 0xad440748e18dea 0x1e0c0c68794901f 0x1f9c06f87ba8f07 0x37c14c49058e72) (w 0x24660c08a0c922f 0xd7a077c03101dd 0xea42ef4921806a 0x2ba43614931823e))))))))) (q (q (q (q (q (q (q (q (w 0x44407e85aa92cb 0x26960f688d692df 0x208c41388710ccd 0x26ae363874c8ccf) (w 0x212a4b4c9690f3d 0x1d324ddc7b304ca 0x212a4f7c74515f2 0x7b43664a0d90f2)) (q (w 0x23ac0854a0f8e92 0x288e0f686c291d7 0x58c48e818914e1 0x236097808c923b) (w 0x422076c0ed01f5 0x24cc0f040fb85ee 0x5a446d81ad1267 0x72c28c4a33849a))) (q (q (w 0x7dc48741cb8a26 0x14ec25784bd0a92 0x1ebc052874494d7 0x2a3e0ac89b894e3) (w 0x15623c2c3570f09 0xf741ab88db0282 0xb6c3114ad18d1e 0x124256bc38906ca)) (q (w 0x6b40fa4adf814a 0x9c0dc82c483eb 0x1d32573c28d0516 0x3ca57fc6ed04e6) (w 0x7cc52a40f38632 0x2ace5598b0383e2 0x2aca582c5e90c75 0xab45824ab3829a)))) (q (q (q (w 0x219a156c5ab1566 0x25cc4234ab395ba 0x2b5442349738f62 0x13c4277877f0fc6) (w 0x14e429b84c509da 0x13c644a849689df 0x280a44ac3390715 0x31a56ac2f70962)) (q (w 0xa6a11cc0cd0472 0x2c4c38940eb81d6 0x28fe51f87bf01a6 0x276a582c2a50e2d) (w 0x2d5c3d349db8b4a 0xbe617c8a489627 0x13622d7c5af11f5 0x283441348fb968e))) (q (q (w 0x26540004a0d8fee 0x2c5618a86189493 0x14cc1f78a030a3a 0x21442768af90962) (w 0x21ec2ca85d502c2 0x260c31582a10026 0x19dc42e84ab0bea 0xaf459c868d095a)) (q (w 0x108a58fc1eb03ce 0x1f1a590c3d9088e 0x1ec2593c7c90962 0x10cc3314aa99552) (w 0xe3e319838e9657 0x1d3a596c57d0829 0x168c1848b3186aa 0x1bc456482ec967f))))) (q (q (q (q (w 0x2d0e06f84169593 0x166c20a4b458796 0xfd61fa80c68b37 0x203441985430ff9) (w 0x4222a1c4c90986 0x198c54c47fd8866 0xfec1fa4a998b02 0x2d1e1d8886687eb)) (q (w 0x26fa5a6c74f10cd 0x29cc43349bf95d2 0x1743324b5395d2 0x10c09b803c8ccb) (w 0xf602c89970692 0xe9c021cae90bbd 0x2d5e024845c826f 0x164412480a112cd))) (q (q (w 0x2b34389870902b2 0x79c43386cb0b8e 0xb3c0f181ed03d6 0x2d04255860b0bea) (w 0x1cac38a871f0e22 0x5344d042cf803e 0x78c2d586c2829b 0xb3c4348169159a)) (q (w 0x2ba44338ae90e3a 0x1cac2d586c0859f 0x11c438d49a18e22 0x11b430c83050d1e) (w 0x1ca421d8433087a 0x2c7c33185df10f6 0x1c4c392803b0542 0x15c2e38b070d6e)))) (q (q (q (w 0x78c0f682cb0d96 0x2d0438e83a71342 0x1c2c38f8711155e 0x1c3c167872b0e2a) (w 0x78c59c8456859f 0xe9c4348169159a 0x1cac574871d0b56 0x219a167c2cf0e1e)) (q (w 0x26fc38b46cb8cca 0x2e3c44c470f859e 0x16ac2c28b37117e 0x1cac39188691682) (w 0xe6c177871d15d2 0x198a392c2cf0e2e 0x1ac438c84330b56 0x1cac1cb839d0e4a))) (q (q (w 0x1c74167871715d2 0x1adc29c470f8e1e 0xbbc547893c8e4b 0x22fc392839d0732) (w 0x13b459c85850d1a 0x1c22392c72b0e46 0x10cc20880b90146 0x1c2c38f83ad075e)) (q (w 0x190438d801f0e56 0x1c641cc82ef095a 0x1c941a9839d0ee2 0x2ba401d803506aa) (w 0xb3c38b870f0692 0x16ac22b40b98e3a 0x2ce405c86b70e3a 0xd401d8ae90e56)))))) (q (q (q (q (q (w 0x2e633687270e1e 0x64619781910429 0x17d416a86ef0929 0x218a10ac60b0b52) (w 0xa6a167c4ed0866 0x119c4578afb0b0e 0xdbc176432f87ba 0xf641b7c309133e)) (q (w 0x75445345879426 0x2bac3b941d58092 0x1fa2336c1350272 0x1aba278c82109e2) (w 0x4e428446ef856a 0x9ac4a94139826a 0x1c2e53d8b9e84d7 0x364321807d082d))) (q (q (w 0xe2a387c5810ca2 0x119c198846d11da 0x2734231471988d6 0x18d443683310cc2) (w 0x18d638c80cf0216 0x213238cc43d1099 0xecc5748663134a 0x1dc622084a28e4b)) (q (w 0x10cc453cb3f100d 0xd441bb49538f36 0x2ba44738a99019e 0xdde41284070122) (w 0x16c1cc82ef0d55 0xddc1ce83b30dce 0x1e6c426882512a6 0x10cc43c4377814a)))) (q (q (q (w 0x1fd4412895395d2 0xdde426809106ee 0x128a4a9c09112a5 0x254c3fa8a3304ba) (w 0xddc3da88250866 0x1d2c048884915d2 0x1e6c453879b109a 0x78c583865e86ef)) (q (w 0x1c9443c86e711ae 0x20941bb87f5074e 0x1e6c426809115d2 0x2ca436043779092) (w 0x20cc3bd84ed04ca 0x229e5748b390d5a 0x20cc3bd82c71651 0x9c41b485bc92a7))) (q (q (w 0x254c16a85350a72 0x20cc3bd82a30542 0x2c2c3e645bd95d2 0x14043cd84ed0b7a) (w 0x1a34356884d053e 0x2445748b390c06 0xddc25e883f1092 0x267e57486428b7b)) (q (w 0x1d2c067808f0122 0x1fd4450874a9343 0x2ba42e3853d0dce 0x1ed24e6c79b0352) (w 0x2ba40fb82510496 0xa52547c159011e 0x1240f08a8f150a 0x27340f1874b08ba))))) (q (q (q (q (w 0x160425585a50bea 0x1e6c0d4808f15d2 0x268632f80911342 0xa842ca817d165d) (w 0x1b044fb885d037e 0x2ba4419877b095a 0x2b8429c46a18d42 0x8241388b36939b)) (q (w 0x213457088a712a6 0x16943a5800500f6 0x160415182a110ba 0x20cc2fd84ad0c72) (w 0x826424883f15d2 0xf361e6809d13bd 0x243a13cc2791069 0x1104426422f845e))) (q (q (w 0x20d60488ae90cc6 0x144029870f0b39 0x16143188339112a 0x161431889f5162a) (w 0xe6c01d88c8914f 0x24f418e844493bf 0x20d4184883f09ba 0x1fd42568677100e)) (q (w 0x177c1f68471114e 0x20cc57480910cc6 0x1376177877b0fc2 0x277c26e84331099) (w 0x1fd422681df02b2 0x11c43a58845114e 0x24433185df07da 0x1dec3f0883315d2)))) (q (q (q (w 0x1fd402d81dd0f36 0x1f843bd8845114e 0x11c41f6879b1066 0x2ba433185df0e96) (w 0xddc10444dd8122 0x25dc0c987cd01be 0x1e6c048805b03ba 0x37c2de85fa8413)) (q (w 0x1e6c0c981ab0f9a 0x42c22988848b7b 0x1fd42de81dd0092 0x1e6c3a584dd0412) (w 0x16042d285850c62 0x8260488ae90bbe 0x82437380910e49 0x189c26a89e68413))) (q (q (w 0x197a26ac51d0c96 0x140c26d8159159a 0x1e4c3a544dd8f36 0x109c04789a10f9a) (w 0x1d8c26e885705de 0x20fc57084d513ce 0x19dc41987e10ef6 0x18c459c868d095a)) (q (w 0xfb421585850d0a 0x10cc403843d0bbe 0x2445748663109a 0x1d443508a1889ab) (w 0x1dec2c688850bd6 0x10cc2c286311066 0x24422b8663087a 0x13761328ae91672))))))) (q (q (q (q (q (q (w 0x1374198891b08d1 0x135426985d30f6a 0x12dc2ef846d0f36 0x21341048817108a) (w 0x2d7a26ac09115d2 0x185c530814304da 0x14cc0f381eb0a3a 0x1fd40c389cd15c2)) (q (w 0x10cc21e880709aa 0x20cc3f0877b109a 0xfb459c868d0c06 0x24457486630bbe) (w 0x82642284b70412 0x21340ff8377107d 0x2ce434688330fc2 0x82438c850115d2))) (q (q (w 0x2ba433185df07da 0x275443442098122 0x826104884886ef 0x2ac26ac8ef10d1) (w 0x1b0459b87b504ba 0x201c10481e30f36 0x198c22087050866 0x826426809115d2)) (q (w 0x213436089390f69 0x1b0c14f879b0bd2 0x2445748b3704ba 0x2e2c41f44dd9342) (w 0x167c47786170d52 0x1b0413887b50286 0x1e6c41987e10ef6 0x1b0c11184ad10ba)))) (q (q (q (w 0x2445748b3704ba 0x1ca423a82a9109a 0xd9c36189a109ba 0x82457480910916) (w 0x11e41f4841289bb 0x23c05582eb100e 0x18943a5886911de 0x9c43da87050286)) (q (w 0xa8c42686c104e6 0xd9c26e87cd054a 0x1e6c419877b0916 0x88c10484ad0c82) (w 0x2ba459b825d0d86 0x2ac40344dd8122 0x2445748b090866 0x2134281c2090942))) (q (q (w 0x9743cd84d509ba 0x13760488ae9166e 0x13743da86c11099 0xacc52344dd8122) (w 0x16f625188488567 0xacc13c87050882 0x1e6c574837704ba 0x213426e81e30122)) (q (w 0x21a40b48a7484f3 0xacc28185bc8567 0xace57480910f36 0x9e4159825d06ed) (w 0x213426e81e30f36 0x16c4298895284f3 0x99416888490a62 0x217404882790f6a))))) (q (q (q (q (w 0x2ba459c8603095a 0x24642684dd0412 0x139a104c16910d1 0x209213cc18d0302) (w 0x2ba44fb40918122 0xdde0e686968567 0x190c4fb8283094d 0x9341bb829689bb)) (q (w 0x7521bbc16903b2 0x15aa0eac9fd09d6 0x12141e184690662 0x13f44fa44e7928e) (w 0x15d4166853889fb 0x15ae5748b388a07 0x16c623784710ec5 0x25f22dec8cf0121))) (q (q (w 0x18961018a35138a 0x197e374804f0fed 0x1d3a2acc5590121 0x1a5e184866f0072) (w 0xf2c04182a90b2d 0x1054169826104be 0x168432086030496 0x153c15f85c110da)) (q (w 0x1edc0ac82ef014a 0x206439581e10736 0xe41d8880910aa 0x1d3407380e100ba) (w 0x1dfc41b866f0d2e 0x78c574827f019e 0x2ac44234083916a 0xbbc04884bd0a4e)))) (q (q (q (w 0x7843a7816d02b2 0x2ba402e80390cca 0x20c33788410702 0xec65a4866e8107) (w 0x2b8c0e6853d028d 0x20c1d886950536 0x23bc3ff8ae28107 0x18c40ea43b19232)) (q (w 0x23c06a85c312ae 0x83442583ab0762 0x1ba408e81e30092 0x1b0a0eac74d00ae) (w 0x15c0f186e9023a 0xa6c14f81e103b2 0x26b43db81230e9a 0x27dc0f28b4a841b))) (q (q (w 0x20dc3f1878b0d86 0x4740b9801f0efe 0x5cc47f88a082e7 0xa740fb87f7023a) (w 0x48c3a6829b053e 0x171c37481590f6e 0x8344d6816f0302 0x2afc40c41238106)) (q (w 0x48c46d4173908e 0x14c4464123853a 0xf3c0cc874d10aa 0x2bac2a48507037a) (w 0x2c3c42384b10672 0xad40d1872b02c6 0x12b42c2869b0d0a 0x9fc41c87e31032)))))) (q (q (q (q (q (w 0xa6c00f84bd0fee 0x2440fb8ae911ca 0x19bc09188410106 0x4944978acc8303) (w 0x68c3958163104e 0xa6c14f88390da2 0x19bc57488e50302 0x85a091c29d0246)) (q (w 0x2a74571416382d2 0x6060d58695124e 0x74c0ec892302c5 0xa6c0918ae3039a) (w 0x58e0d5829d0d2a 0x8644728ae903a9 0x1e540b2818d1502 0x48c14e818102c6))) (q (q (w 0x58e0d580830fee 0x58e0b180310cdd 0x5ce0b983ab1095 0x1d320c0c0570cdd) (w 0x127a0c6c6e9023a 0x18c42d2848d145e 0x177c2c2858108da 0x63402488270752)) (q (w 0x604374874d0fee 0x1240b9418d95d2 0x6340b187f715d2 0x58c0c086e882c7) (w 0x58c02e866e82c7 0x5ce5078a0482c7 0xc17c41819356 0x27541078b028007)))) (q (q (q (w 0x275c29c418d849a 0x1b3408c86c883a7 0x49c08e86ec8233 0xcec20b41198232) (w 0x3641e6412781ba 0x1f2c50187c683ab 0x80c12f8ae683cb 0x15c4f6417982f2)) (q (w 0x85e21c874c841b 0x24210cc3dd0121 0x844048420f841e 0xbe62aa80908423) (w 0x24219dc5530121 0x12e404843a98aae 0xec629d84b68757 0x2421e6c54d0121))) (q (q (w 0x152c04843cf8aa2 0xf8629d83e087bb 0x24221cc5670121 0xf64048403f807e) (w 0xf8e29d83e287b3 0x242109c2130121 0x14ec25e44b7932a 0x12f629d8a4a8973)) (q (w 0x24229eca1f0121 0x2854048454b911e 0x154652880908a9b 0x2422a9c53b14d1) (w 0x5dc0484555909e 0x155e378809082ef 0x29d209fc13f0121 0x14ec47245678a76))))) (q (q (q (q (w 0x170e57d80908b2f 0x242332c6af0121 0x289c0484697915e 0x1abe4db80908d43) (w 0x24233ac6750121 0x284404846c394b6 0x1b9e52980908d93 0x2421efc3df0121)) (q (w 0x2c5c048436b86d6 0x61e29d81868ddb 0x2cca378ca1d0121 0x14ec03247058a76) (w 0x1c6654f809080cb 0x16d2392caab0121 0x404845b58a76 0x1a3e34780908003))) (q (q (w 0x242112c2250121 0x26b4048463f8c7e 0x1d2e5c980908e53 0x22e23bdc53b14f1) (w 0x2a0404847938a76 0x5b60b680908f37 0x221a3dac53b1441 0x14ec4ee47cd8a76)) (q (w 0x67629d819c8fc3 0x2423facad10121 0x1e1404847ff9492 0x201e48e80908f0b) (w 0x242377c6ef0121 0x14ec2a148179592 0x150e2c380908a77 0x2422c3cb210121)))) (q (q (q (w 0x2c6c048432f865e 0x2460c68090904b 0xa8c14481b905a5 0x98412f82410b2a) (w 0x1f2a0c6c5a70c16 0x15fc17c42898dc6 0x7c4003457f8ad2 0x80c253483383e6)) (q (w 0x1614258830a906b 0xc2e57487ef0fe2 0x1a144d48a8b0a11 0x149c3e3483f8b0a) (w 0x13b456948458f92 0x20061d788009093 0x1f2c3e088790f75 0x213e029810e909b))) (q (q (w 0xb242ac8790f65 0x944a5402d8afa 0x30e061806e8afb 0xea211bc23704f5) (w 0xf0c19d43a983ee 0x223607a800a910f 0x1694447cae90b01 0x29044c18734914f)) (q (w 0x19fc11f8564915f 0x9842e6859f0d4a 0x17144e1423f84be 0x91c59e82448acb) (w 0x1e9c16187328cff 0x47c00448b98f3e 0xc8449f400991f2 0x4fc0738754823f)))))))) (q (q (q (q (q (q (q (w 0x1d54350832e8643 0xe43aa43218642 0xcbe10c868f08ce 0x26621d4c55b0751) (w 0x1ccc002808f0902 0x19ac2d48219019e 0x8143d687a90252 0xaec197846d0856)) (q (w 0x121438848cf8f3e 0x23c39982050922 0x16a43cf88cf0cea 0x1eb43d481290cd6) (w 0xcbc236842b040a 0x354010888c919f 0x224404786f3000a 0x1eac23083710cea))) (q (q (w 0x16a430587a10ea6 0x1ea4094866b0b72 0x11b421582050f5a 0x11865748733065e) (w 0x233c23086bd0281 0x1cca230c3210432 0x33c3cb839d0926 0x2ba425d87a91402)) (q (w 0xc8410c82051426 0x1abc047832f08da 0x2de43d445b988c2 0x1c44248886d0cc2) (w 0x2c043c2879f0e66 0xcbc23682050eaa 0x16e43d186af011e 0x24422dcc21908c2)))) (q (q (q (w 0x155419084bb060e 0x16e419787ad08c2 0x18cc32586228643 0x10b421885810bbe) (w 0x8143d087ab13fe 0xaec1908305089a 0x1ecc28083a70f3e 0x261c2c4432f8f52)) (q (w 0x154437882f908be 0x278435f851b0ab6 0x1ecc3db87a9074e 0x13ac1d5840d040a) (w 0xc1417b87af0a96 0xcbe19782ef0642 0x117e1e383f30d21 0x1ea2230c3cb0029))) (q (q (w 0x152e10287a310aa 0xb422dcca7711dd 0x7dc17c42d184ca 0x1a4657484aa8c47) (w 0x133447488691039 0x10cc25146bf8996 0x20042ef46f384ca 0x162423686c10bbf)) (q (w 0xacc21d829f0542 0x133c26084d10946 0x207457487d90eda 0x55435388391062) (w 0x13060a9823d029e 0x10fc26086bf0f59 0x130657488670f8a 0x5bc3d688990d81))))) (q (q (q (q (w 0x1b7c543805b0686 0x13341df88a90fda 0x1e44478883915d2 0x54c0aa814f14aa) (w 0x10fc40e88310996 0x1b7e47483428d7f 0x2a0c14f89f70d4e 0x10fc26686bf08da)) (q (w 0x20740a98155029e 0x20e457488310996 0x219a353cae910ce 0x49437987ad0dbe) (w 0x162415a87211072 0x133c26684d10996 0x1304418881d15d2 0x5540a986a70bce))) (q (q (w 0x2c32260c46d029e 0x1a9c0a9814f02aa 0x130440e8ae90916 0x1fe447c414f887e) (w 0x55633e805902a7 0x14a221fc8690e7d 0xec256839b0c82 0x17945748add126a)) (q (w 0xf0c39d843f0c76 0x1d3c2f244c1811e 0x1d3457f87708997 0x1cfc5888ae90e92) (w 0x130626080ab152a 0xe5602c889d0729 0x1222266c8d10735 0x2b2c0ec825d03c6)))) (q (q (q (w 0x4f402f81190913 0x23c02484cb0276 0xe6c26084cd0156 0x133606f85be8997) (w 0x134c3f089c70a85 0x133626680fe899f 0x259414f82950daa 0x24a422d44d18db6)) (q (w 0x28fc09887808a53 0x4c629483c3082e 0x14137804d04d5 0x182c2d482d501aa) (w 0x1bec3df82a30956 0x4c43ea8765101a 0x464574829f052a 0x13408c8964809b))) (q (q (w 0x78412884d1005e 0xec01c81dd03c6 0x2ba4433890906a6 0x132c19880ab0232) (w 0x13604783c30982 0x4ec09e848900bd 0x4640268049006a 0x132c05584c1011e)) (q (w 0x17e4848866809b 0x4c602688d10bed 0x93c135cae91371 0xec098804d00b2) (w 0x1f32098c4cb0262 0x209c411881f09da 0x9ac4d1815910d2 0xe6444e83d915d2)))))) (q (q (q (q (q (w 0xec1aa804d00b2 0x4c4565814f0996 0x2ba45ab8908809b 0x13040478ae910ce) (w 0x93e09088f88263 0x3e2098c4c10262 0xf7a137c02f0072 0x24d40f084bb04a2)) (q (w 0xec1aa804d07c6 0x2ba44338131006a 0x1360988ae9169a 0x2d32128c14f0729) (w 0x2ba4098804d06a6 0x4c609688a4809b 0x2cb214acae9168d 0xc141e1839595d2))) (q (q (w 0x13420f82ef011e 0xbe21efc0b1009b 0x50446d85150af6 0x2ba4433805d027a) (w 0x236c01f82f887c7 0xf8c1cd83550282 0xfe1ef8501083e 0x2b721f1cb3110cd)) (q (w 0xe64496804908ba 0x23c574867d0782 0x106c20f803f097a 0x258c299403f87be) (w 0x146c276868d0092 0x14543378b3908ba 0x2c640a08ae90cd2 0x5140a381490b46)))) (q (q (q (w 0x107c047813d0c76 0xfc2f1815307be 0xf8a01fc3df083e 0x50428c414795d2) (w 0xd440a383e3827a 0xfe1ef841f007e 0x18ec47c87f901a9 0xe6c0a3c08f0092)) (q (w 0x107c57485810b4a 0x107c5748b4d07be 0x4f40f0448987be 0x16042d2814710ce) (w 0x12241a9813b15d2 0x1d3436389ee828f 0x2ba43a48b390d5a 0x13064ef81e08913))) (q (q (w 0x7dc125815910ce 0x122602684888997 0x23c57484cb05f1 0x107c244855b0e66) (w 0x13425585f50976 0xf7c574803f028e 0x80c36587348913 0x26fc24489450a92)) (q (w 0x12b434d83c30c76 0xfc02687330e8a 0xa1c193448995d2 0x92c03f85b1043a) (w 0x17d420b83590492 0x160425588bb0ca2 0xc441948a87095e 0x1ac41b781590662))))) (q (q (q (q (w 0x1d041e18ae9099e 0x134c39e873f0e6e 0x2ba42d18ab307b2 0x1343998147011e) (w 0x106c2d7803f0e8e 0x1fe1ef8489083e 0x122403f83b1030d 0x1e7a03fc03f07be)) (q (w 0x1d6a10ec7a7099a 0x28fc321431193be 0x165c4a78170864f 0x5c42d5832682e3) (w 0x1641cd80390262 0x4ec05687750782 0x1fc026808f15d2 0xfec174803f0762))) (q (q (w 0x106c20f84bd07ee 0x16aa0b8c14707be 0x1302137c11104de 0x107c574886700ba) (w 0xfc1ef8171028e 0x12b41018ac2864f 0x1a2c32d87590962 0xf0c57483270eaa)) (q (w 0xec41ef81711286 0xe6a193c04d007e 0x23c574845d0092 0x12f4174835d00fe) (w 0x51c1ef841b083e 0xc9c3658153007e 0x2ba41d881711286 0x5c601f83df009a)))) (q (q (q (w 0xa72193cae90d95 0xca4543835d879e 0x134c1cd85430076 0xd744a7403b8b5e) (w 0xce01d805d0066 0xc9c01980311369 0xf7c20f81710836 0x2cec22e4033809a)) (q (w 0x219a01dc08f15d2 0x2ba422e80490622 0x25b414388ba8623 0x17d4125824912d2) (w 0x2a1c25786430956 0xcc41948159043a 0x1743a7836f099e 0xc4426983c315d2))) (q (q (w 0xcc01d886707b2 0x51c20d808f15d2 0x107c0b8807f007e 0x19f2019c04d07be) (w 0xf7c0b883d9113a 0xbb201dc14f0066 0x9441a4802f0a0a 0xf6401d867d00b2)) (q (w 0x2b41ef841f02e2 0x53c02680330222 0x117402488c8805f 0x107c047800915d2) (w 0xbc03f803f028e 0x16c464400987be 0x51c01780090bca 0x261ef841f007e))))))) (q (q (q (w 0x53c20e84471189 0xce1f08000805f 0x230a01dc14f05d9 0x53c448403f829e) (w 0x1660a7899a809b 0x274203fc14f1221 0x53c0034147829e 0x5c60a78860800f)) (q (w 0x28ea10ec14f08fd 0x53c4c24251829e 0xbb60a788cc850f 0x1ae2188c14f0ed5) (w 0x53c4c04329829e 0xd760a789588693 0x2bca1b7c14f135d 0x53c33a43df829e))) (q (w 0x10760a78b548837 0x2a4a20fc14f16a1 0x53c0d1447f829e 0x12260a788fc8347) (w 0x258225ec14f0c7d 0x53c3a544cb829e 0x99b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,995415378846400626),(1,846853145309220564802562342919),(2,10551816850933027127318),(3,98967590600843),(4,14161666199),(5,239478555724302879372056975248413221087493977796689930),(10,846849518089030855946956030024),(22,4243161012903638188054),(23,8006855315719552426126),(25,8154442783510117376206),(29,14228750536),(30,936862535705043083),(31,119311240405195),(33,53332488618016),(34,8117346603139205382289),(38,119311441690777),(44,995413729243439254),(47,9530589246),(48,113260100714639),(50,8486484176836486152307),(51,1035945575932575886),(53,7637740264971633303691),(56,282280555275775397087943393303),(59,7870367244415686439280907911430161),(63,14832853192),(65,932347938948333688),(69,981870488190722141),(70,55617229232785142051897480),(72,69822255308818908762226718),(73,983073),(76,117659959230487),(84,118477903405421912725274630),(90,32989308665882),(91,203417369329699),(92,1277980),(93,1441184320109928477),(97,537328847096122236276697055372),(98,55616786528941771532173456),(101,65289853522526062416937096),(106,10551816850933027094542),(117,8043627195683057139855),(118,66498963705999737239085204),(119,119859250946191),(121,25942769225122153660669548427196984680334556897306),(122,12215058489),(125,12618036865563303231567),(127,10551947470165694996502),(129,12618090910408166268998),(132,1540279456911474758),(133,10551816850933027127310),(134,12987016787981637378080),(135,10551816850382935736334),(137,10470162465),(139,414381199000584218),(140,10201727009),(141,29319661174409643805589529),(143,127008157278374),(145,8486344543255389225080),(147,12765556771658379026443),(148,1585320401323098144),(152,66496713050082214595928203),(155,508960090381475872),(156,199018853261347),(157,1368202),(158,1400970),(159,8338914727845095194738),(160,1859722),(161,14905419600110310195234),(162,1384586),(163,64987548258139110620332170),(164,1482890),(166,12148154512),(167,229),(169,1130529),(170,13892706337),(171,194621209362531),(175,1324087979945549830),(176,1324114368224616454),(177,102816082419832),(181,129208119345182),(182,102816619053134),(183,126456052383911),(184,14832836817),(185,79168595558430),(187,8080646800015688802418),(188,6368961373795883989433495803322417),(189,15436537968),(191,297137347494716231541116469282),(192,100065222066206),(193,851283145722814619),(195,1040455773166624883),(198,589433529093255469902198100119915325505559),(199,1040455771153162409),(200,1908873),(204,19949416044135956002979846),(205,1819512526527094794),(206,842273197487636595),(207,111829881547431942942285874),(208,1058442131310518414),(209,842273746907775115),(210,129207784399021),(211,289712427268387664956875931682),(216,8670987639222433071242),(217,12987052816778924843040),(218,1053944578930204810),(219,128649974784033),(224,1058448728716075162),(225,4464548965584940433470),(226,1414190210337841178),(227,1026919682966642856),(228,120410953392282),(229,1058470170803470504),(233,508963937866727472),(234,7018560560291902968517783527350291),(237,792729752825872427),(242,108207347195519275251580986),(244,12550856816),(247,277328793864097631546246447120),(250,8670757939147554734219),(255,500915750973232424705161973518060919259202),(258,12214255649),(260,100617059360865),(261,589388002770738416113124974973249449615389),(262,61057211016662830317445259),(263,100617462112370),(264,102816485367922),(265,102816619585650),(266,130869429986006400537722911),(267,83569393999902),(268,120410953375858),(269,123616354679162591376637986),(270,121510733349021),(274,103366643867762),(275,113652751966364216383438932),(276,102814874558576),(278,126034796609696959604080660),(279,8523229028602338467990),(280,7516987425),(281,11806461176816637050897),(282,39216688545572550453213186462837874828),(283,103916265455784),(284,7969808679346279465096),(285,120410617364513),(287,4126125166018348756271647798104106132606124066),(294,1040432681274720431),(295,9261293599),(296,14832697501),(297,828762948696850455),(298,103916131229862),(299,120409074057373),(305,824254950418817166),(309,11409866894),(311,990903528384978977),(314,121510732693532),(316,127006882013353),(318,10551803340134145040398),(320,6491138614733418638985928229855264),(323,8080651300866537078923),(324,102265051283517),(325,1414163272303001642),(326,1414163272303001626),(327,1193225992035504769351963476334033625973735442),(328,96720965439677298788204576),(330,963884131992952971),(332,12765628834200420999194),(341,247606446115881701997610811420),(342,842269347316768798),(345,4026990624),(351,16926990787607296603275286),(352,8670956117324985655441),(353,3357586677029776121870),(354,32040223802813787805122570),(359,36574175471427284665614392),(360,11806461176817912307744),(363,1053963273782313099),(369,14794739153262386675778),(370,1523886),(371,53330273763357),(373,409860003831472150),(374,1040449725315334286),(376,297137346941367964621597106216),(380,134155586650226),(382,12027664488512367419398),(383,12027736546106405347334),(384,12027736550504451858438),(386,1753174),(389,70730646877534465519370282),(392,986402131404865678),(400,986406528108871734),(401,128107534688406),(403,1035941726299537547),(404,98968060395688),(405,1558296054712582170),(406,113256207884318),(407,581898014015761143379503005719),(413,134155586912370),(416,12175328513094859710474),(417,8486326499166240120864),(418,69823878784447326914224270),(420,120410617757896),(428,1558296054712647754),(430,120410617741466),(433,3579078220201102409754),(437,1058472919582457970),(439,977399330801049742),(443,69823841746828046554751146),(446,1585320401323032608),(452,1504246261309063238),(453,1504246261309063182),(454,1504246261309030414),(455,1932087675817869326),(458,47834259308566),(468,115456573587507),(469,129208120270962),(472,15705333875),(474,2028478670243140771177216585777168),(478,14027440272),(479,12987016787981905813536),(480,14295900304),(486,134705409581170),(487,124808731189362),(488,14942268070955837972498),(489,282280555275775397087943393298),(490,12470512453668838203410),(492,118211795902578),(493,102814739865633),(494,134705409843314),(495,842273747646120104),(496,119860996235379),(497,15772237962),(504,123615100291544634567647238),(506,7859263322892843270280),(508,96218407903247),(510,1053962164874338334),(512,109412029908202684592807978),(513,29319845736439718850330655),(514,73752592536779443454320793),(520,1540279456911376406),(521,1540279456911474710),(522,1540278906820018198),(523,1558295504352788506),(525,986406526230118514),(526,8043591158639566749851),(527,98967590625448),(538,10201276503),(540,16443416690),(543,15436537886),(546,2434136767347830231678982132613144),(549,3579082724901046706193),(552,1040450275608436886),(554,111829881506892948152139803),(555,1020099166546597742856253079584),(556,12482723873),(557,416),(558,279240771163570190),(559,4243192540849809039422),(560,6937391256114866212516770131591240),(575,986399382491603098),(577,4462667441652123926058495919726737),(580,8080642294766793973914),(581,436899747295903776),(582,12322861933837510909966),(583,7896044177063005339680),(584,10551803340134145040406),(585,240188175866973202366140203030),(586,10551929453568162258958),(587,12765628834750780792858),(588,12765628834200420605963),(589,12322888959833724805134),(590,26599578080272879938953242),(591,86441110967250403264249873),(593,36574175444400737421295648),(595,279253966913945622),(596,544999332492329016),(597,3539006),(598,3440702),(601,194620672491619),(602,194621209395299),(603,986406529451376754),(604,15436898419),(605,15705358563),(606,69823546729544850863652978),(607,16443400371),(608,70730204160225930347069582),(613,810744151738220686),(614,8043744285425212391538),(618,828762948495392865),(622,18740527172059267785285654),(623,986391134678147211),(625,127008761389254),(626,10552501410720838311962),(627,61484137579594074254026127533993844763),(628,1040455772025577647),(631,7464506124238155085720052270759980),(632,70729760938410322925436954),(634,13208413748962376736809),(637,13825605713),(638,3948013103325702045758),(639,8633913992245169733770),(641,931042135182645058132087799841),(656,32947139713123221101887532),(657,901329760518984575619112189995),(659,4243233078742872473638),(669,1666451723256750181),(670,124259244089458),(677,927841584702537782),(678,968391028410359922),(679,10551929453568162258970),(680,1062978720179503218),(681,8523377665534265466995),(682,986407080079966322),(683,1058472920589443186),(684,124258908258418),(689,1675403390463148084),(690,96720928577706654461050912),(691,837770147146154099),(692,124807254859944),(693,413),(695,859166961513258265664530341919),(702,104576326557677773400432651),(703,851283145856974962),(704,3506238),(706,3473470),(707,968391028141899890),(709,542264284430116438528821035030),(710,827042477460455760500823244872),(711,14351864145614343323654),(712,1396182408629731366),(713,14499438098204019736582),(714,14315123789751604543522),(716,14942159955973048975366),(717,103370795438902506085302294),(718,15089733908562725388294),(719,15089887040847405711394),(720,3449143),(722,3514655),(723,3547451),(724,3547423),(725,1277985),(728,117269494288334069109948482),(729,1058448728514674830),(730,8523413677836462268531),(731,3514649),(732,792351447361022664150297739296),(733,3514653),(734,1017933926738837618),(737,1099002568590942322),(738,12214599737),(739,842269899086766219),(740,14499591230488700059682),(741,102816284008602),(742,14794739135668052885538),(743,14499591248083033849922),(744,3187043),(745,127008761110703),(746,3186983),(749,11584825526706189361181),(750,1892490),(751,153824247165833034845174622617587367034912),(752,871566008315838952282819870752),(754,174),(756,846779546028187787),(757,3187015),(758,3383607),(760,32438814507037),(762,3547447),(764,3383611),(765,32989308600346),(766,129207784136843),(767,247606446115877198397983440924),(768,1130563),(770,117570471193471488694116358),(773,3547457),(774,3219787),(775,2028448957264014187361744988487686),(776,3252597),(777,14647165200672710262850),(778,3285347),(779,14942313105852063088706),(780,15052993570294320398402),(781,53330340937759),(783,3318099),(785,134155586125875),(786,544759810254353795049513738282),(787,1630361895557636173),(788,262466865186225991416331493382),(789,11437499272096421175318),(792,3481935),(793,3514703),(794,4442367667335618643084914249162766),(795,2028466291749516060052333485178886),(796,32438948806682),(797,1130526),(800,3449175),(801,279240771163602966),(802,3514711),(805,1504253408134668358),(806,3383355),(807,123314123386405015691821122),(808,3514715),(809,32342566113845914806902846),(815,927820696128839695),(817,436897547735777312),(818,846779546565165170),(819,1693479915943264352),(820,1130608),(822,1630431714076123171),(823,1130616),(827,3449191),(828,57128644878783260614418486),(829,103366643802266),(830,1179681),(831,767611684168092490685460398120),(832,3383659),(833,3416427),(834,3481963),(836,842270998598623371),(839,990912328974811250),(840,432),(841,12765561280205473407007),(842,102816485294234),(843,1017928976990388338),(844,3416435),(845,3449203),(848,986406527370879090),(849,15772115115),(853,396364600662482975),(855,986407080079573106),(856,1040449725315760270),(857,122408203798455938494070850),(858,123314603015258981840576578),(859,93468018327601),(861,1589804757080735776),(862,986403780672577675),(864,66524144861216),(865,124257364779122),(866,34760417753075723381891134),(867,100063678767134),(868,1058472918307479666),(871,100059584921630),(872,120409073991837),(876,13825064993),(881,85769423659067),(883,124257096343666),(885,15704342561),(886,1058472919582482546),(887,842273747042017394),(888,1099007517198532722),(889,36574175444400187665473568),(892,963870386016215063),(896,56825306493165181198278796),(898,6863017558368448749683),(901,71032804635591001771557038),(902,11806898094157930905656),(903,3357640721874572009491),(908,68915671624572379876909170),(914,8080642274973436698738),(916,842273747041992818),(919,34156139261155254525624352),(920,12282052665),(929,14630469665),(935,932356186829086859),(936,34088149114895),(938,12214943798),(941,1035927981598785678),(943,8744783628215493673102),(944,1058470171944280203),(945,14315123807345938333762),(947,14630862938),(956,124807925784691),(957,6936818044912748806259),(958,16617114724944771795730637837180223498),(960,856711332602670283501880361034),(961,1040455770481967273),(964,71032730812578761746538634),(965,117570471175457090184601610),(966,517946946456313882),(967,7626485626920758319577906935300162),(968,28723388447),(969,571992983282041853086264336499),(970,1040428282691272873),(972,129206643695786),(973,1058473471284396146),(978,20106885910747251276235142890544152608),(986,842273197286178931),(990,117660227149882),(1010,481935743771099215),(1018,1058466873409724530),(1022,12618117935304398225478),(1023,8154429267762761384050),(1024,2292159902540046377448017102250018),(1027,8670811988390866919538),(1031,12550791325),(1033,916146359274931756155043266610),(1035,8671010171516301705330),(1042,8671010163818981802098),(1045,968390482211291161),(1049,8412526042863006523531),(1050,4243030392569445408790),(1055,569518308771681508285745709098),(1058,579425458482892557694504747046),(1060,108203325485551235583762470),(1062,7600896276281699024928),(1063,86441110967249853172858887),(1064,4464621029226359275576),(1065,10551974491763392094230),(1067,12322934001327489499206),(1068,127006076756135),(1069,981897974974726225),(1070,3449209),(1071,196819561537571),(1073,544992735422562360),(1074,113813011112078),(1076,15436537953),(1077,1058459725644046478),(1078,3383583),(1079,2629919),(1080,126451421356128),(1081,126450683093025),(1082,10552519497143265533974),(1083,188030850195478),(1084,4169401058206027333664),(1085,15089945614031377539106),(1086,217903743633626957657296551958),(1087,86441553801713007995387935),(1088,18740416455553384058142734),(1089,8670879544034477555811),(1090,12322934001327489499150),(1091,134155586125907),(1092,10884029392041627942946),(1093,837722313356206107),(1095,428),(1097,4169401060405654708286),(1098,12322906976431257542670),(1099,396364600662540310),(1100,91268995072049),(1101,13872496542763753201752),(1102,1026937277300465809),(1103,68916815340722098231640220),(1104,86441110967250403264217105),(1105,71032730812568866141888668),(1107,287),(1108,12987016787981905428497),(1109,8634058129426230091926),(1110,1058466873409683663),(1111,93698613726890970654892070),(1112,11806956639297510801440),(1113,129207851409579),(1114,96768768688283),(1115,79171347423262),(1116,65893320177481930640719886),(1117,481939041164967978),(1118,4685689757999338961128292576649238),(1119,3481959),(1120,1040450275608486038),(1123,1053962173196869770),(1124,8634058125027579117706),(1125,1040440377856114857),(1128,13892722831),(1129,15200626076826045120544),(1130,12507189738243388162054),(1131,36574175408367542355755040),(1132,12986944727088460570656),(1133,1466506),(1134,2028466290842674116885172300431366),(1135,118211527385238),(1136,102264782405689),(1137,2629947),(1139,240186966941153587736965496854),(1141,240186966941153587736965496846),(1142,1508759207657734176),(1143,1040432681274695830),(1144,3514721),(1145,86322065391674),(1146,247715023680618510),(1147,3416379),(1148,1130592),(1149,59485062437019639940397353020015870024),(1152,792711609139134497),(1153,62871780292669494613074056),(1154,981897980947316763),(1155,2547999),(1157,26599578134329822517215302),(1158,11585073225236054728730),(1159,1040432131183337622),(1161,117659958714422),(1162,7933036814229268979851),(1163,104576031409769848825667615),(1164,100617193595030),(1167,1062978718233223343),(1168,1053962173398212751),(1170,34088887451696),(1171,1058448728514699406),(1172,3416411),(1173,968388282987126926),(1176,3579082724900241399825),(1177,932343540901822630),(1178,1040432130981970062),(1179,13577312604388730839117),(1181,8671005645374336917646),(1182,13208413754460270542886),(1184,4243165518152533000218),(1185,1040455773166624934),(1186,1053905541636317214),(1187,120410617389210),(1188,1053968764360220768),(1189,12765664862997775466522),(1190,116560246309013),(1192,1053908291220725859),(1194,932347939015483531),(1195,3481969),(1197,1666447868322136114),(1198,6494024117452704669832),(1199,3039543),(1202,4026925088),(1203,2028404386284037923462673126735878),(1204,102266795671609),(1205,1612380482732572742),(1207,990895282450432033),(1208,129207784038539),(1209,96722699465110240505495584),(1210,3800425643785434152982),(1212,3357663246472329019406),(1213,247614002861602096447494873094),(1215,13651108582383788974135),(1217,11437499272096421175334),(1220,103915594293390),(1221,96218677321870),(1222,11437373169657520209951),(1223,837732760126152755),(1224,289712427268365160154757873716),(1225,1035946125889749142),(1227,114363102093451),(1230,118211594494102),(1231,17594266632214),(1234,36574175408367542355623953),(1235,1693488158186733624),(1236,3984978655114472964138),(1237,12214280222),(1240,119311374598343),(1241,8080610766818475344011),(1245,12214730809),(1246,29922832695026112912244742),(1247,13892706443),(1248,103367400792108542871592982),(1252,8707921672962785812686),(1253,3039294),(1255,96722736381154319212675104),(1257,1040449725517127830),(1260,129207784562893),(1261,8701369146621527943908864100089870),(1263,8634058125027579355278),(1265,26296202859679909463449626),(1266,990912328639135900),(1267,13577312604388730871887),(1268,65889888668765151050661916),(1269,252569993078367505851036745734),(1272,12987052816778052313120),(1273,129207784546474),(1274,12322906976431257542726),(1275,34088887451680),(1276,11806974655895043506208),(1277,8707921672962785788108),(1280,1058466323049865370),(1281,13208413754460270772294),(1282,3758489632),(1283,100949475365906288218857546),(1284,927843788289327131),(1285,102265051283483),(1286,927807499842076704),(1289,1040450275608510671),(1291,12415533088),(1292,18943791099827012174991782748983935008),(1293,7018293144695921571928420030791706),(1297,508940846780121105),(1298,13355924648406880313355),(1300,12550791339),(1301,2068998919981883390543564107759622),(1302,120402764980251),(1304,981886980864598043),(1305,8671010159969214849199),(1306,517946396431958042),(1307,972895730301067417),(1308,193138594659002634868287946758),(1310,1666456664415027250),(1311,981886983817388059),(1312,11437373169657520111647),(1313,123616834470149993273892898),(1314,846779546095444138),(1318,1044962121573015718),(1319,824258249557745814),(1323,122105197404644304371384354),(1324,16616952421096962606098828193041743903),(1326,1058466873409249419),(1327,9135121242309525917839832591471040145752812765190),(1328,247616118703174372530829410332),(1329,109411734719749163661615131),(1330,916177787583101432530488442964),(1331,13651113095329265180691),(1333,111834013960417611940257874),(1334,118761684885527),(1335,120960977158219),(1336,1035927976699158551),(1337,1058470171138973835),(1341,8670996659618042208395),(1342,911193692718559914615343013959),(1343,65288746528717261354746001),(1348,503637843795665278203456558679590902759458),(1350,101716571013289),(1352,121510666354899),(1354,1245217),(1355,1058470171206344843),(1357,129207784300717),(1358,842269349196808334),(1360,1062978719843836079),(1361,981868288160776281),(1362,549957784193497929607120731413282958934050),(1363,1441182120080048145),(1364,8634112154473641828406),(1366,102816485359786),(1370,96216999387166),(1371,990912328102027403),(1372,129758144512139),(1373,13577348635934797389872),(1374,12064621012759039246370),(1376,111612913746075),(1378,8117288054694178029595),(1379,1540347076943732806),(1381,12349530250),(1382,96768768655499),(1383,792729752825061391),(1386,886401642377635721902182555727),(1387,55497419007054343473973257905663180870),(1388,96768768565387),(1389,127008760987814),(1391,86441406101657428185833501),(1394,8671005660219421368459),(1396,63),(1397,13355924648408021327914),(1398,1058449279075877039),(1399,968375087236792473),(1400,124806650757288),(1402,1026919682631073959),(1403,8043694750228364476572),(1404,13872496542763753201720),(1406,981897975645864011),(1410,927827290380279867),(1411,1058442681200550027),(1416,968374535332282392),(1417,8043618185727237677083),(1422,1040455771018879144),(1425,98418103279782),(1426,1950125162796302374),(1427,8634112156672665083962),(1429,4464548962835691454496),(1430,391858252256100374),(1431,113652751966364216383176756),(1432,1058459725174530187),(1434,6863017558368784269427),(1435,34088618950688),(1436,3383358),(1440,100066027577372),(1441,12765556771658043711519),(1442,104576326557677776622018591),(1444,932341341543014539),(1447,842269349196734606),(1449,129207784562827),(1451,644048833722179606),(1454,123314123386407213708361757),(1459,206716307021912),(1461,8043744286519219970071),(1463,986401578629161038),(1465,102814874558560),(1469,14362214489),(1470,13872496536165609562167),(1471,113261912113209),(1478,104576031436796394391986205),(1480,7018293135022669957784852675117087),(1482,13872987473606244515896),(1485,927825092632322126),(1486,837753100084912186),(1493,129207784521866),(1495,114363102445713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71a267c14f113d 0x53c44e41c7829e 0x14160a78a7a89a3 0x1d7a28ac14f15e9) (w 0x53c1a24529829e 0x150e0a78816868b 0x1c622bdc14f0e15 0x53c4194597829e)) (q (w 0x3de04380f6829f 0xf5219dc55b0675 0x2cb41f3808111aa 0x8402982f712ea) (w 0x21da040c45d0c86 0x23021eac7d3014a 0x25fa1f3ca130012 0x2d0a2d1c2dd05be))) (q (q (w 0x124a2d7c2dd05b6 0x1cda02cc059011e 0x13ac4d344938b5e 0x168e4e585a289d7) (w 0xb6408484330fad 0x1ff22d7c7d305ba 0x124a2dfc2dd05b2 0x178e57485810ca2)) (q (w 0x12b433b8a030fc5 0x2ba43ef82df05b2 0xaec2d145e78fb6 0xe9c09288ec8b47) (w 0x12143eb871510ae 0x17de16d82d908da 0x6943c1851515b5 0x6961d581ab0d86)))) (q (q (q (w 0xa4231fc3530621 0x1f8c13287d7024a 0x182c0c986d10e2a 0xb6c15e84ab1176) (w 0x1802092c78705be 0x1f441f38309050e 0xb6c16c87d710ae 0x16bc10c85e70fbe)) (q (w 0x160431986450fc6 0x1f7409287b90576 0xa1e15e8580824b 0x180420b80e70fa9) (w 0xb7416d81c1019e 0x67455680068383 0x22ec0c986011692 0xb7c16d81c10fba))) (q (q (w 0xa1c32882bd047a 0x272c2a441c18f0e 0xb7c0e081f70957 0x1ee20e0c2bd05ba) (w 0x1f5a0e0c1c10b46 0x1f44143863310ae 0xb6c16c87df0382 0x4fc1ea87368383)) (q (w 0x194432284930faa 0x6943dc83ab050e 0x8f43c385e70382 0x203c24987b8857b) (w 0xd643eb84730e2a 0x70415e81250faa 0xb7416d82870ca2 0x69409f41258f0e))))) (q (q (q (q (w 0xb5c30041a58756 0x242c21987e28383 0xb7416d82d9074e 0x4943d0816d0fa6) (w 0x16fc3f142878fae 0x1f5c2568641057b 0x1f4c14387b90576 0x17dc0e042878fbe)) (q (w 0x70614382190fbe 0x1804350835706d5 0x1f8c50187db0382 0xb6442b862f0cee) (w 0x1f7c3eb82df05b6 0xe7402c41c1850e 0x265c300405988da 0x33c39b812100b2))) (q (q (w 0x8643eb88ad1402 0x7043e88ae9050e 0x1644d987868577 0xac07187370b56) (w 0xd4c16b84b7019e 0x2ba43e882bb0c02 0x1f5c14382190382 0xad42cb87868057)) (q (w 0x4943d082250c02 0x7061d585d280b3 0x1f5402c85e30f71 0xb7c255402b8056) (w 0x1f4a02cc02b05ba 0xa942ed4225857a 0xd2c0a38466850f 0x24d40478b56828f)))) (q (q (q (w 0x22ec0fb8193121e 0x2ba416f82db00b2 0x4943d087370242 0x1663c385e70fae) (w 0x250c1848b310281 0xb6442b87de8577 0x1f4215ec7d705b6 0x191411282bd0576)) (q (w 0x152434e869f0c62 0xac16e82df03ee 0x179c3c381690fae 0x1643ee81250f42) (w 0xb541fc80d48057 0x2b3206ac60b0b52 0x97430081ad117a 0xac487824d011e))) (q (q (w 0x5a43eb87370242 0x179c3c381250f42 0x4ea015c0590fba 0xd1c01d40598ec2) (w 0x14406e810a824b 0xffc2438588844b 0x7b408e8b368577 0xbbc1e18424857b)) (q (w 0x16e216cc4d90a92 0x124047860b1132 0x43447588e70cd6 0xdf216dc3a702d2) (w 0xf5c01d42dd873e 0x3a6074846885bf 0x132a02fc04900bd 0x6ac4938a9d0d2a)))))) (q (q (q (q (q (w 0xd1e29e803a8357 0x4ae09586bb1151 0xdae01582cb0bbd 0x79c0f582ab08e6) (w 0x11c4237899086fb 0x13ac17c43d58056 0xec2a1845087af 0x198c239885a87f3)) (q (w 0xf6421143ff8916 0xb921fcc54307f2 0x6be09e81ad035e 0xb961d583f913e6) (w 0x28aa1fcc08f05d9 0x10c401080d90022 0xb422e8643165a 0x15ca016c02b0796))) (q (q (w 0x109627984d9062a 0x105c010864b0c1d 0x10bc46e897906b2 0x2ba401583cb086e) (w 0xd6657486628043 0xe8c112878b0b61 0x1604331848b0b4a 0x13f21d1cae90056)) (q (w 0x2ba425085b1062a 0xac3be44518056 0x12406781aa890f 0x12249c4950a9e) (w 0x12ae5748247120e 0x293225bcae913f1 0xc2427143238646 0x13ce073866889d7)))) (q (q (q (w 0x150e574828913ed 0x190c2a182410169 0xa2657482890f96 0x27e2288c51103b1) (w 0x150e5748b390c06 0x13a40b4839109fd 0x122e574848a8723 0x12a22b9cae91281)) (q (w 0x80c25544a995d2 0x2baa2c0c7cb1462 0xf52291c3390a46 0x19842bb81290442) (w 0x1704436831310ba 0x153c24e88e713c6 0x26ec0908ae9014a 0x2dec42587b3105e))) (q (q (w 0x88418d83d4893b 0x19842bb85790252 0x12ac2e0886d10ba 0xc6e574800511ce) (w 0xb521eacae9091d 0x2ba416942d595d2 0x16574800485a7 0x43a085cae90215)) (q (w 0x2ba4123410f95d2 0x9265748248848f 0x91222bcae908ad 0x2ba4125424595d2) (w 0x1176574845c8497 0x129a08dcae90235 0x2ba4473448f95d2 0x15e65748892894f))))) (q (q (q (q (w 0x1612256cae90959 0xac359458595d2 0x166601585988b47 0x7fa2cec02b0b39) (w 0xac53041ff8056 0x16e601586128b5f 0x185a171c02b05c5 0xac3b145bf8056)) (q (w 0x177e01586188bb7 0x163a2e7c02b0b9d 0xac2c9458f8056 0x127e574849e8b27) (w 0xfc22f1cae90d89 0xac0cc43f18056 0x179e015878e8333 0x25e2293cae90a4d))) (q (q (w 0xac3c545f795d2 0x183e01589668c03 0x1482302c02b0c09 0xac5ae45218056) (w 0x185e57487508c27 0x1e921b1cae906c5 0x214230cc02b15d2 0x2ba4431462f95d2)) (q (w 0x196e57488788c87 0x21f2251cae90945 0x2ba4148466395d2 0x45e57481168523) (w 0x22c233acae91141 0x2ba40e1468b95d2 0xa3e015828e8387 0x297a34ecae91431)))) (q (q (q (w 0x2a34fcae90056 0x235a005cae90056 0x2ba411946a795d2 0x1de57480768467) (w 0x2962359cae912e9 0xed235cc02b15d2 0xac22243b58056 0xa065748280888b)) (q (w 0x1ad2327c02b0c9d 0x2ba445d46b58056 0x1afe57489a88d77 0x194a361cae9139d) (w 0x2ba42c5465395d2 0x1b1657488968b17 0x82a365c02b1471 0x2832105c02b15d2))) (q (q (w 0x2ba451146df95d2 0x1c2e57489a48df7 0x3ca38ac02b1001 0x2ba439740f38056) (w 0xb0e57482c28e33 0x25ca390cae913b5 0x2ba4278472f95d2 0x1cde574893089e3)) (q (w 0x85235bcae90d6d 0x2ba444c421595d2 0x18d657486348e77 0x74a387cae90e1d) (w 0x2ba40c641d395d2 0x16c601585b0831b 0x189226ecae909b9 0x2ba427e462595d2))))))) (q (q (q (q (q (q (w 0x1d2e5748b2a89fb 0x1bca0eacae903a9 0x2ba416846f395d2 0xb3e57482ce85a3) (w 0x20d23a8cae91171 0x2ba4426475995d2 0x1d8e574884e8ebf 0x21123b5cae9107d)) (q (w 0x2ba4492476d95d2 0x19fe574867e8ee3 0x117a2a5cae90a95 0x2ba4040445f95d2) (w 0x2ba406a402b8056 0x35657482248103 0x2202112cae90579 0x2ba416d42bd95d2))) (q (q (w 0x17e574805e85b7 0x4aa2b2cae90ac9 0x2ba41b5412b95d2 0xdf6574837c86d7) (w 0xb21ffcae907fd 0x28a42f2402d95d2 0x19ee33d85e48eeb 0x179434a814f0e49)) (q (w 0x1fcc3a4844b0dca 0x1a84198835308da 0x13cc334846b08ce 0x208a225c2191046) (w 0xc9c334446b8462 0xe041f3816d09e7 0x1c9640785e48dcb 0xb9442187e50116)))) (q (q (q (w 0x208c2258815061a 0x109c1e186e50fe6 0x22c3f2477d8846 0x179414f88430bd2) (w 0x26ec30582d10a86 0x212c43486910f66 0x1df418387f3102a 0x1b9423588230cd2)) (q (w 0x112c21384230786 0x150e2d985e48117 0xffc2f2880f0e4d 0x208c225808b0856) (w 0x26fc334408b88d6 0x5b4279844b85da 0x123a045c08b0702 0x172a1d4c4a90752))) (q (q (w 0x23c04085ab0452 0x9240ac87490116 0x1a4424785a103ee 0x22c04789bb095a) (w 0x22e0f485e50f66 0xa52019c0331521 0x26fc31f42298432 0xc41a98864852b)) (q (w 0xd4c1a444f3852a 0x8a614a822909e6 0x179214ac1e312c9 0x68c004891912aa) (w 0x68e1a980e70d7a 0x14143b685f10171 0x7840f184b902b2 0x38c56c85ab126a))))) (q (q (q (q (w 0x1d3c18882ef006e 0x8a40d185e500ba 0x52c0b741a386a6 0x1ac401b875a8297) (w 0xc440d1805d06a6 0x198a0b7c05d06a6 0x60404686f9086a 0x44c00e814d04f6)) (q (w 0xe5c177886509a2 0x2c407180cf060a 0xdc56c898b0346 0xd4c02e816f0e9e) (w 0x26421a86c4803b 0x1a4182834907ea 0x219400e83c100d6 0x68c058839705de))) (q (q (w 0x1740b7874f15b2 0xd4c02e831106a6 0x5045d5801d8bca 0xe142084069803a) (w 0x23610c846680d7 0x6620b7c9890bc9 0xce45758507037a 0x6f627f85e48347)) (q (w 0x91a0d4c1a90bc9 0x8a613285770a7e 0x6b4257896b03c1 0xc46024805f0ec2) (w 0x226c07d855b110d 0xfd619e8a2486a7 0x158404281fd0459 0x173c2e482a104da)))) (q (q (q (w 0x2160af85d70b26 0xa842ca86010e91 0x7f63bb882f0f96 0x8b614580270519) (w 0x90605a8241133d 0xa360a780870e01 0xa8c45f869b047d 0x16142568a050962)) (q (w 0x20bc42186c112ca 0xbb4182423f8eee 0x16044f1808f0823 0x10d651887cb0406) (w 0x1a7a279c0230589 0x180c2fa81970502 0x19343488a350586 0x20bc41e823f0503))) (q (q (w 0x1ae211fc8430eee 0x8fc0c387f30502 0xec44218777105e 0x8fc15182b2847f) (w 0xc142c080a1102a 0x1f2c1018a3113c6 0x1a61a88068847f 0x13fa0e5caf10395)) (q (w 0x3320a5c1b50296 0xe3c44741b58162 0x263c3d9428185ee 0x88c18e817e871f) (w 0x198416982d5021a 0x254255417f8c06 0x8bc477422384d2 0x88e1018222845f)))))) (q (q (q (q (q (w 0x9a648688e305a1 0x3ca282c6010b61 0x10c30d89650b76 0x10a079c7910916) (w 0x18cc1cf838b06ca 0x163c2d8439f911e 0xe241c58011062a 0x36606a80d908a6)) (q (w 0x176a054c5930151 0x35430083a30876 0x7ba1c5c88f0b4a 0x164415082a302ea) (w 0x107a0f7c2d10d82 0x77407c8019010e 0x15c0888ad91202 0x107e2d5867d0082))) (q (q (w 0x1792229c0570bc9 0x1fc4f2456183ae 0x15de10c8555060e 0xbe176802f07cd) (w 0x17922d9c34d08fd 0x21cc40f45bb83b2 0x7840c481c68b97 0x7cc2f241c783be)) (q (w 0x16ac55b815283c3 0xa2c14f828c83e7 0x1794106819312ba 0x44410186910b4e) (w 0x16ac0a9804108b2 0x83633e8a950036 0x2ac46f845300dd 0x104088820d040a)))) (q (q (q (w 0x19f454a821d0036 0x38c0f9801d0ffe 0x17920f9c5ab02a6 0x6c036820d829e) (w 0xd3404380890076 0x1214020826f006a 0x16ac54a811102a6 0x54a0f9c1f30cfa)) (q (w 0x13441cb421d81c6 0xa2e21583e684df 0x8da146c99d0075 0x31e06480c70032) (w 0x3263c682c90eb1 0xeea11bc2e907c1 0xba617283e105d2 0xae615c82b7000d))) (q (q (w 0xce431689290f02 0x10417486eb13ea 0xf0c20c8a7f02a6 0x19f42d5839d0222) (w 0xbbc36c81f30e86 0x2a54055831f061a 0x1d0c1ce84fc85d3 0xd3617786d903e6)) (q (w 0xb944e484e10acd 0x1341bc834d0dd6 0x2a5405582e90846 0xba618f830d03e6) (w 0x1d6404782370845 0x11644e483ab0776 0xbbc10284fd0dd6 0xc343a186d9073a))))) (q (q (q (q (w 0xeea1a6c1f3063e 0x99404943bb86f2 0xba410283bb069a 0x11541c4434d863e) (w 0x12b451a86330d36 0x1343cc8193111e 0x12bc1d58203069a 0x13f437583bb1392)) (q (w 0xc7c18682e9040a 0x116454a839d05de 0xba636c81f30e86 0x8bc0b4814f1599) (w 0x145c44a86ea863f 0x78c036895d0092 0xa7c15c87710032 0x223c2ad86330b12))) (q (q (w 0x2a5408882650952 0x16221a6c67d0b56 0xf3c1ee88cb0572 0xb340e9438989c6) (w 0x21a40bd862f10e2 0xe24049842b0b96 0x8dc0a9834d040a 0x1d0c2d5839d0852)) (q (w 0x5c4049803f0856 0x1341bc837b088e 0x78c480403f952a 0x99414f80ef0ee2) (w 0x2fc10280ed01f2 0x44401f80c10156 0xba436c85ab03e6 0x1341bd81710126)))) (q (q (q (w 0xf64210403f952a 0xfdc56280c8817f 0x4442138421011e 0x158205fc089017e) (w 0x3bc01b877103c6 0x30607680f9053e 0x2f4106845300d9 0x2a5408880c1010e)) (q (w 0x56433e85ab0082 0x23c04982650492 0x28dc34885f5040a 0xcc2138153152a) (w 0x7cc174803f0842 0x1b60f585948067 0x54c02080bf0065 0x81422c867d0b56))) (q (q (w 0x2a54174803f146e 0x101400480c68067 0x146c2ad82510b12 0x1a34356853315f2) (w 0x21a44d584ed0ad6 0x22433e81110126 0x8c409085ab152a 0x2fe1f3803f8b96)) (q (w 0x56422183151279 0x64c43d81d70c92 0x2d42fd86430442 0x16c0f182cb059a) (w 0x21c42f285390a06 0x1a3435686770126 0x208c06f856b095a 0x2fc3b4881b0e7e)))))))) (q (q (q (q (q (q (q (w 0x1341f283e70b96 0x2cc1db83b909a2 0x2a5433e84590e86 0xcc1ce81f3080e) (w 0xcc40aa83968067 0x2fe44786510d26 0x30612e8aef0b89 0x3043b888d10d6d)) (q (w 0x2d42fd81f70326 0xc641f683b48183 0x14e429a862f06d2 0x21c406082cb0592) (w 0x15ac34680630702 0x37c05f88231036 0x172c049867d0242 0xe5c092814a80c7))) (q (q (w 0x245402d875b007e 0x8c431785e5094a 0x18c39f88691356 0x1d0c22c80330cfa) (w 0xfe2e5809303e6 0xfc00d890302a5 0xcc33e81110b56 0xec01e8152807f)) (q (w 0xcc33e8449088e 0x177a01eca95007e 0x15142af855d0b3e 0x28dc102820309ea) (w 0x147c50182ef05e6 0x13b442f84b10a3a 0xfe26384ad0cee 0x144c4fd834f02a5)))) (q (q (q (w 0xce401f850680c7 0x173c323403f8962 0x18bc2ba83ef0886 0x206c16683a1074a) (w 0x146c4f38abb0a66 0x13b401f86eb00c6 0x1d0c25c80b3080e 0x15ac356868d0126)) (q (w 0x172c22d86990d06 0xf454a84590db2 0x1ca01fc46b03e6 0xadc490835f029e) (w 0x146c2f2823506fe 0x1bac25883390a0e 0x11c36c87430222 0x54a023c5ab0cfa))) (q (q (w 0x94402385251572 0x1a0c01f8449009a 0x12e42d585cb08b6 0x2a5401e803303e6) (w 0xd3c292837e807f 0x26ac0f18770808f 0xa7c06788690906 0x245c3c084170e7e)) (q (w 0x13402386eb0672 0x10444786510222 0x11400340478cfa 0x1bc11c818901de) (w 0xc3419280cd00ea 0x264c1e18047084e 0x116400080330222 0x10436c81f30e86))))) (q (q (q (q (w 0x16ac01e8a9502a6 0x1d2022c67d007e 0x21c023c0bd041a 0x6415c404d8082) (w 0x404077806380de 0x11402680bd81f2 0x44433e81530082 0x7cc00085ab0066)) (q (w 0xf601e8a95007e 0xf9c000855304a1 0xf62d5803d03e6 0x7cc01981110179) (w 0x19f42d581530082 0x444023403f807a 0x19f40a980410066 0x1162d5803f010e))) (q (q (w 0x6403a81890199 0xcc08880450572 0x16ac33e81530082 0xec0e88234808b) (w 0x1cc00c801b000e 0x1144b780ef00de 0xf401f80870112 0x16ac33e81530082)) (q (w 0x1e01981f30222 0x25bc08080ef0185 0x6633e85ab0222 0x642d5844904a1) (w 0x54c02081f30066 0x1e003867d0b56 0x18c33e845302a5 0x19f40a98041000e)))) (q (q (q (w 0x2a5401981110b56 0x6649385e4800f 0x1a00dc29b000d 0x38400d85ab056a) (w 0x1c0d480070b56 0x2d242f2400782a6 0xce15685e48037 0xf6213836f0851)) (q (w 0xe2a01fc5990335 0x15ac33082eb11b2 0x3641c5899e808b 0x10c2d2863308e2) (w 0x196c1d3888f087a 0x6dc41687730fe2 0x33c2c540479086 0x18e02983f0809b))) (q (q (w 0x15b429085331085 0x10ec21e856b0d1a 0x135c259406f8942 0x11c41558a651306) (w 0x187c2df86730c26 0x151a039c1430b3e 0x1cc0fd824714da 0x1dcc037857502fa)) (q (w 0x1a642b586ad105a 0x10ac34885f508b6 0x10cc401843b087a 0x14c4421406f837e) (w 0xdac42140758aea 0x1bc02180750abe 0x1dcc21d872f0566 0x1ab4301823d105a)))))) (q (q (q (q (q (w 0x44293406f8ad6 0xa435d4075801e 0x80c1254027804e 0x2f654e85e48113) (w 0x1c7205fc1690bc9 0x21745b340c1890a 0x3fc06f85c10636 0x31e24985e48187)) (q (w 0x124a066c2910bc9 0x3be2f286c310de 0x223c22e864500d5 0x6ac2f2406b86b2) (w 0x1904114841281f3 0x179207fc85d0b42 0x15c0a0410183ba 0x4960b285e480af))) (q (q (w 0x16c20a5c8070bc9 0x40c18984610bd6 0x223c24583590c8a 0x556445880a8207) (w 0xd8c4a586290215 0x59644786510b4a 0x23d20b8c2c702f1 0x175c2c9805101b6)) (q (w 0x18ac125826702c2 0x5e634885f50406 0x2220bdc5b51639 0x128c3a44089814a) (w 0x16720c4c74d1356 0xd8c327809d0146 0xd620cdc103005a 0x15f416141ab875e)))) (q (q (q (w 0x1ea43cf8b130336 0x1a6405b888f0ca2 0x5520cdc3cb08b6 0x66c052854f005a) (w 0x169434c853b016e 0xc141e5888f08b6 0x6de489854a8337 0x23ba0ebc54f1435)) (q (w 0x10cc30c41dd838e 0x1eac30c87b683e7 0x22dc3a5420d8f5e 0x8a61d386528443) (w 0x1ba211bc0a5133d 0x16943a687f70cea 0xe3211cc88f0e96 0x10343a687f70cbe))) (q (q (w 0x8e41ac874b0c66 0xcbc3d14239911e 0xac3fb4249814a 0x19fa015c77f1082) (w 0x1674339424b9112 0x2d9c41b4267896a 0x5a411781dc8523 0x10c1c1832a83bb)) (q (w 0x23c02481dc845f 0x223c2d2899f0216 0xab605585668557 0x1f3c3cf89f10715) (w 0x223c47888d90f86 0xae63008450856f 0x20dc3db88470746 0xb1e44785a501aa))))) (q (q (q (q (w 0x1a1c26185231059 0xade15b87c08593 0x176c19c870f0b1d 0x169406a87ab0f62) (w 0x180416442cb911e 0x11bc4f882cb008a 0x23c446c822f058e 0x14c4cf80d50cda)) (q (w 0x8be44785a50216 0xc12164c1750495 0xba604780a505ca 0x5a4566813d03b1) (w 0x76602483f8827b 0x2414186c2ab0bc9 0x5d40cb869e862b 0x28d44c180a10546))) (q (q (w 0xbac16182690d82 0x1fdc3f887a316fe 0x1fac3ae87bb120a 0xc1218cc6910bea) (w 0x764161428b8516 0xab45cd41d985d6 0x8cc1518a56855b 0x1de2c7859900ee)) (q (w 0x24d2119c13b1285 0x243a18dc05d13be 0xb5404781e31646 0x2060b4860b0102) (w 0xc6e274831b0281 0xc6a192c3090bca 0x36415543098612 0x10c2d286330bca)))) (q (q (q (w 0xcbe1d3865b111e 0x1d5c3dd87c10f96 0xaaa1a6c7bf0f86 0x243a1a7c5e501be) (w 0x22cc49a435f811e 0xdbe2e9805706d3 0xc1405581690acd 0x196c3a58aa30bca)) (q (w 0x206440a880b074e 0xd361a6834f0fce 0xacc24781fb06f9 0x1f2c21d86c1056e) (w 0x1f3c3cf89690f82 0x1f0c3ab875f0f76 0x7ac300859483f7 0xbac15182a10046))) (q (q (w 0x2d431c86b90586 0x1dfc3db884b0406 0xe8a05ac0df106e 0x3b2022c045087a) (w 0x4b421183e107f6 0x26ec022858081db 0x2d43d98777105e 0x15b453388dc86f3)) (q (w 0x2dc29089e7098a 0xbbc1e184fd10ae 0xc140f384270846 0x1a3434c8053011e) (w 0x10f421d86a70c66 0xbac021874b0856 0x223c2b5845b0586 0x2d41bc83a70cb6))))))) (q (q (q (q (q (q (w 0x4ac025850486f3 0x3b436b81ed057a 0x10f4047855304a2 0xa7c58283050856) (w 0x1bcc25184ab0dee 0x2dfc101822304d2 0x1fac3ae87f70f46 0x7ec06f83790fe6)) (q (w 0x7ac34f412b869a 0x28416186c100a2 0x80c13484ab0546 0x1da440d88271046) (w 0x4ac3f487a90b8a 0x4ae1a681fb01be 0x11b4047829f01d9 0xacc38683050db6))) (q (q (w 0x10c2158aa3091e 0x994379860b03da 0x1b041d3865b0406 0x205440587a70d22) (w 0x4ac3f387bf1032 0xecc22b412b869a 0x2e7400541fb83da 0xc1401786f511c2)) (q (w 0x134c22e802d0092 0x16dc3ab87c30702 0x1a44305888f0b4a 0x179402d81dc8017) (w 0x1b5406e800b011e 0xc343e7856b03f6 0x10ac1f387bc8017 0x1f2c00587c0805b)))) (q (q (q (w 0xc12005c12b0f7e 0x376215843307ce 0xd3c00542238946 0x16c1b483b08017) (w 0x7ec36d85e502f6 0x205440c812b0ad6 0xb0a005c00b1016 0x1f2c4dd84350092)) (q (w 0xaf6005812b0f66 0x1f3c4b484a30f81 0xf9c21581d9069b 0x4ac1c084d30336) (w 0xd320cdc2bd0016 0xa2c25141d9805a 0x202c3d386f304ca 0x4ac0cd8819102a))) (q (q (w 0x121c1ca400b8016 0x12bc535845f011e 0x1794003830502f6 0x4ae090881b0ed2) (w 0x4ac10280a50191 0x75420b81270666 0x16a432286510d32 0x1a44447845b0ae6)) (q (w 0x11643a181550796 0x1c09083050db2 0x942c740c98016 0xe5408786550022) (w 0x1524047847b040e 0x5ec2578a6b08be 0xd9405b86910b52 0xf2c4478651082e))))) (q (q (q (q (w 0x1a642f280df0ae6 0xc1408a812108b6 0x166a093c459000e 0x1794198864500b6) (w 0x15bc31584170be6 0x49c10285c5014a 0x1d0c33e81550796 0x48418284590126)) (q (w 0x2e064800b000e 0x3261618049005d 0x1ecc093c04505d5 0x1f2c3f98823061a) (w 0x212c40a882f0eee 0x5fc29c412b9462 0x290c2ef417f874e 0xa2e0e085e48337))) (q (q (w 0x1f0c3ab832f0f81 0x1d9a15ec315069e 0x179405586db063e 0x1d2c551870b060a) (w 0x216c40c87e70cb6 0xdf2055c2bd1016 0xacc247843b043e 0x1f0c32d82b70d82)) (q (w 0x1f043cf87cf0eae 0xba416342bd92d2 0x11a163c77f0f6e 0x19b41e182cb122e) (w 0x1d2c18282e50846 0x10ac1f682c713e2 0xe9c32d8363077e 0x23c161805301be)))) (q (q (q (w 0x19442b5866105d6 0xa840364047911e 0xacc50286010546 0x1da440d85c50f52) (w 0x116c0288683008e 0x2ac15e82c305d6 0x1b2a023c00b0256 0xf4c32887f10932)) (q (w 0x89400682e90136 0xb0c1758363111e 0x10ec3dd875d0fd6 0x2dfc37984a3087a) (w 0x24143fb87e90f46 0x2c09580ab008e 0x27a4177864a808f 0xc1404782a5084e))) (q (q (w 0x18cc215843d0876 0x1bcc02184dd0566 0x9943df888f0cb6 0x202c3d3885b00db) (w 0x2ac02387e71032 0x23c0ee40478256 0x4ae005828a8157 0x1e7215ec4eb07cd)) (q (w 0xb1e024808f03ba 0x64404780cb0e05 0x1e6c253811b0de2 0x2dec17785570872) (w 0x14a40b3818f060a 0x72c1ce86b10736 0x2a5c4b886ed0aa2 0xeac364866906aa)))))) (q (q (q (q (q (w 0x2ac33140cb9046 0xc145bd82ef00ba 0x28c4184831b0cd2 0x17651880cb0bca) (w 0x14ac0ab81bb0a11 0x179c34585d10b3e 0x1ab434185db0bbe 0xeb41d7846f0c16)) (q (w 0x15ac22d826d04e2 0x128c1ac848b0d22 0x1f3c3e0802d0f92 0xd3c26987c30eae) (w 0x11c005805d0516 0x53c107824c805b 0x2040ef84ff04ba 0x216436d85e500b6))) (q (q (w 0xa2c348856b03f6 0x205440c80470016 0xb6016880b005a 0x16c176802f0159) (w 0x1760ec87ca805f 0x2dea040c02d008e 0xba400480c305ca 0x208c3d989bb0d2e)) (q (w 0xeac01680471096 0x19ba004c0810016 0xeac02385e514e6 0x9943aa40ab8016) (w 0x11c53980ab005a 0x128a065c00b0756 0xf5a08dc7a91226 0x17040fb879b10ba)))) (q (q (q (w 0xafc43f89e302b2 0x37c1d5811b05d2 0x32c2f24167860a 0x2405582bd02ce) (w 0x11c00583ab0102 0x23c2254009805a 0x212c1f3842b0186 0xc12055c7b31046)) (q (w 0x208c4dd80ab093a 0x37c01680470016 0x29420840ab8102 0xb0c1758049011e) (w 0x32407a40c38f6e 0xbc11286dc8193 0x10ac06484a30bca 0x86c147402f87ce))) (q (q (w 0x11bc1d7809d0bbe 0x100c3a582eb06c6 0x9c43d587530f62 0x37c13285c504da) (w 0x46c05282ea8193 0x30c01783050192 0x2401680470156 0x1bcc18240098102)) (q (w 0x1b6c02d82ec805f 0x8942f2808f16d6 0x20543d3826509ba 0xb400487bf1032) (w 0x174c2f24009808e 0x11e22c8008805b 0x53c01b80870261 0x1240ef84ff126a))))) (q (q (q (q (w 0x11b42f2872102d2 0x1bac2788339122e 0xc1436c8a950cfa 0x223c32880df000e) (w 0x2bc12a80f68103 0x7740a780370082 0x5a40ef84ff126a 0xa2c0908080810f)) (q (w 0x2400585ab008e 0x21c02b85d2808f 0x11c3a140578bca 0x56441240478012) (w 0x171434885f51482 0x1c18282050016 0x55c31340818012 0xfa4338865d08f6))) (q (q (w 0x245c02885990b3a 0x13c40ea88f50ec6 0x11640aa87690dd6 0x2942d580f10db2) (w 0x1a442d48305040a 0x1a0c44786510c8a 0x76a055c00708b6 0x134c05540af83c6)) (q (w 0x48402380810016 0x11e00487430012 0x19f42f2805b010d 0x2062d580070222) (w 0x2ae09580470012 0xeac2f28a7302a5 0x2e00480470016 0x124365801f09fd)))) (q (q (q (w 0x29040ac800f0bca 0x1a4424785f50402 0x5543b485c511ea 0x29408e812108b2) (w 0x2c0038305040a 0x2402383810156 0x1cdc516848c8013 0x1f0436a830d009e)) (q (w 0x2e44786330f76 0x1764552895f0cfd 0x29740a3847e808f 0x30e1b785e48157) (w 0x1f41e8400b8016 0x87c2a38247008e 0x14844f3856d00e6 0x17d434c81e703d6))) (q (q (w 0xacc21e843b0d1a 0x116c021874b0d82 0x1f0c1a6856b0d22 0x1f041d387cf0eae) (w 0x134c00589690f3e 0x1eec2808009089a 0x1a340bf400b8f96 0x1dfc26982a30c9a)) (q (w 0x3440e240479096 0xfb41b685210b5e 0x14e41df810d063a 0x18242fc895711e2) (w 0x1a2c38c86030c0e 0x20dc280844d008e 0x19ba023c84b074e 0x7b42f286e9160e))))))))) (q (q (q (q (q (q (q (q (w 0x11e425804703c6 0x1ce2428a5d0cd1 0x32e00480c99416 0x9742428a5d1595) (w 0x180c16982d50dc6 0x159c047800510da 0x2c06585e502d2 0x4f42f240cb8012)) (q (w 0x11a2065c0cb03c6 0x78c0bd81690a22 0x1a9c2f2846d019e 0xe9c32d8043061a) (w 0x2c00480470196 0x2a2415082b2808f 0x7ac2d3869902e2 0x1ae4348845b03ce))) (q (q (w 0x1dfc3db884b0406 0x1cc37140cb906e 0x243d980c904d2 0x1ce26985010196) (w 0x187431287530b91 0x1440298301058a 0xa842d7839f0c96 0x15c42b682b30176)) (q (w 0x7ac29089e7098a 0x180c346863303ce 0x10f421d86a708da 0x10c326888f0e96) (w 0x32c03983a70cb6 0x140422684d3008e 0xc12023c00b0012 0x1ce3fb8433055a)))) (q (q (q (w 0x2cd4382815103e9 0x1cc251825d0e62 0x1ce3fb87f302d2 0xc8c2428b6f0155) (w 0xa1c0ac808f0e2e 0x17b42fc89830c56 0x2dbc23340ab8406 0x17bc34c85490786)) (q (w 0x17442ea84b30cfe 0xa845828595090a 0xb5416881e703d6 0x1bcc18280ab0c06) (w 0x1cc3d18b7f0406 0x1fac3ae87f70bca 0x140426980470fe6 0x1792023c00b0012))) (q (q (w 0x1524257807382f6 0xa0c38e89470786 0x1a2c18682a5019e 0x92a055c64d0c06) (w 0x32615182a103d6 0x171410182d10d72 0x17d434c80ab0f52 0x1934348845b0c06)) (q (w 0x1da440d88270fd2 0x134c00580471046 0x1ef41ac400b8012 0xe9c2f281c1034a) (w 0x2c00487c10f96 0x1ae219806a808f 0x1a7a055c00b0515 0x79c0f5805100a6))))) (q (q (q (q (w 0x212c065c6b908ba 0x1ac41b877f0f6e 0x2ac09f83050492 0x11c00583ab0012) (w 0x3de2e282b280d7 0xa2c3d482e90195 0x1ac3b4881b1046 0xba023c00b008e)) (q (w 0x1fcc05587a3027e 0xeac02387f70fd2 0x23e2005c0090016 0x1a4004402f803a) (w 0x5040bd400b8016 0x1ae00e866e808f 0x1792055c0a501fd 0x99426e4047808e))) (q (q (w 0x35c029817881ff 0x47624285aa81af 0x2408e8a5d008d 0x1d62023c00b0b56) (w 0x4ae10285c5014a 0x1c22c8305008e 0x54a023c00b0242 0x241d585e50ec2)) (q (w 0x1f2a005c0470016 0x11e3dd87c1026e 0x34450583bf0e39 0x2c140794131861a) (w 0x1d743f487171412 0x193433081310fd6 0x1caa098c46d008e 0x122c0d9891315be)))) (q (q (q (w 0x180c33085a50aca 0x4de182864d111e 0x1cac38b80d70e21 0x214c4cf845d016e) (w 0x109c210808f0786 0x12b434d888f0b4a 0x2dc183807e816f 0x19842b281290856)) (q (w 0x11c32681370c06 0x11b400484d30262 0x2408e8009090a 0x119c2d982de81af) (w 0x80c14340e381c6 0x4763e787b70e56 0x21b413e82c70921 0x1f3c152868b0c06))) (q (q (w 0x2c1d880728253 0xc1c071866e8263 0x23c0528305084e 0x1b7c08e80cb0856) (w 0x1fdc3e787b71096 0x1a442d388370efe 0x184c153887a81c7 0x11a4020835a826f)) (q (w 0x4b4479836101fa 0xa7c09b87130b5e 0x1b0416883ed0daa 0x11c4f885e103f6) (w 0x1f043e5879f0ebe 0x11343e187570f76 0x1062b586610c06 0x260c15182a10591)))))) (q (q (q (q (q (w 0x26ec1c786c105a2 0x180c3bb882f0f66 0x3f625685a10ad6 0x3a423480370d6d) (w 0x215c1c683310092 0x18cc26980b705de 0x196c21583a7111e 0xdb453e864a806f)) (q (w 0x131426389e6816f 0xdc07885ae81d3 0x19841df83ed089a 0x15ac34680e90cb6) (w 0x10cc22b8305016e 0x27c41df865b074e 0x1a3433083b10012 0x3f444786330ad6))) (q (q (w 0x32201bc4d30016 0x1e8c30d82d50406 0xdc3f5875d16fe 0x12b42d0856b0c06) (w 0xb4201bc4d301fa 0x1b0410180b78192 0x1da440d87a90b8a 0x38c02080fd006e)) (q (w 0x15ac25686030b42 0x2c00484d30262 0x4ac182403781ae 0x1cc020c00708b2) (w 0x2c1d880370242 0x12440288600806f 0x3262d785db04fa 0x8ca06bc06b0011)))) (q (q (q (w 0x2b1c23240e3803a 0xaac1c882ef019e 0x223c322801d09d2 0x10cc0d9846d0bca) (w 0xc1406b856b0cc2 0x2c1d8803701c6 0x2400e88f90012 0xf1c08440d7806e)) (q (w 0xa441cc85af05de 0x10cc469839d075e 0x1ab4330874b0366 0x3f644786450ad6) (w 0xf0c21882ff0829 0xfc44a3858b0c42 0x153c24a800f019e 0x1edc08e80a50112))) (q (q (w 0x19142d2877f104e 0x169c25685a1111e 0xb9c07e40898d22 0x11341a283e50e2a) (w 0x15ac35684330522 0x9b436988d10e96 0x1d4c3d9811b03f6 0x15ac25684330156)) (q (w 0x1714101898c8157 0x17404480ab0f52 0xc1425685a101ae 0xec400484d3030e) (w 0x17601b83810016 0x2c01b80810081 0x19ba01bc05d0242 0x298a020c21905ae))))) (q (q (q (q (w 0x1a04234868b0662 0x19ac33080cf0c16 0x16ba02ec10d05b6 0x116c02186830c4e) (w 0xc1402e8431085a 0x174c24284af0082 0x179409483a70e56 0x2422687f71096)) (q (w 0x1f3c0498837006e 0x1060058847104e 0x17600e814101c5 0x106004806b0081) (w 0x34415282410175 0xc12044c56b0c06 0x10ac04780a50d5e 0x1fdc42586df0196))) (q (q (w 0x1dfc41b80370012 0x1043db87cf0126 0x13fa020c00900d6 0x17940b489350d42) (w 0x1eec10c86350092 0x1f043e583a707aa 0x2401b800b0f76 0x11f408f84bc8157)) (q (w 0x50416b848100fe 0xf3c1af40bb8432 0x11b406784670b16 0xc14219848b0556) (w 0x2ee0b485d30176 0xb5c46d81410b79 0x179206bc219090a 0xdc00580090176)))) (q (q (q (w 0x29bc35d40bb8082 0x1a2c38e8285090a 0xaac30180cf01a2 0x20842e984af0ad6) (w 0x2ac05d80e38bca 0x19f2055c00b0012 0x44400385ab00ae 0x3fa02bc00b0156)) (q (w 0x35c2bb40ab814a 0xe9c1ea834d0856 0x2c00487bb0f96 0xa2207ec057006e) (w 0x10ac06784a301ae 0x137404786af0836 0x6da07fc32104ca 0x3f407f83050156))) (q (q (w 0x15c02080370012 0x12bc1fa40fd8016 0xa840a1813f0b32 0x28404d83050d06) (w 0x116c15981e703d6 0x208c35c80cb0156 0x206c3f487a90b8a 0x3f441087c10ed2)) (q (w 0x10401b800b0012 0x13e459740fd80ae 0x1442ce860f0d52 0xa8c14188f50ec6) (w 0x223c2d2856b0d5a 0x3fe24781f90402 0x18f42ea800302c1 0x79c0f5887b0b2a))))))) (q (q (q (q (q (q (w 0x3fc44786450ee2 0x16840fc8a411046 0x206c2e284ad091e 0x48410280a50ed2) (w 0x1c18284590db2 0x1134269805701fa 0xe02080370012 0x1f02026c04d133d)) (q (w 0x2400580bb01c6 0x24001801d02a6 0x274c04783a880af 0xc8410c842b04ca) (w 0x2ac18240bb87ce 0x50409f40ab8176 0x743aa40bb803a 0x38e004800300ae))) (q (q (w 0x294026c4330099 0xc05d830501c6 0x2401b804100ae 0x1f0405587a88177) (w 0x10402b80030176 0x741278009006e 0x267a001c0090006 0x1672004c45d00c6)) (q (w 0xde00480a10136 0x1efc3dd8b910f81 0x15e278880a8083 0x49a031c76b0615) (w 0x2c1409a871b0e3e 0x4744868a350112 0x8f451f80410aca 0x223c328856b0c06)))) (q (q (q (w 0x17fa020c6910b4e 0x100427a848f0372 0x2c9c15b86c105a2 0x1f3c3e489690f8e) (w 0x1efc3e187570f76 0x19dc2b58603047a 0xc22d8683095a 0x8ba020c04101e2)) (q (w 0x2ae447865101be 0x13c39b839f0191 0x204c0f789f10aba 0x1d9440688191022) (w 0x1984301823d0156 0x168444785a50ad6 0x13e10184ad0d36 0x7ba055c3190fcd))) (q (q (w 0x1da440d8827093e 0x80c055804f02aa 0x15ac301823d0082 0x12b42d0888f0b4a) (w 0x13e001845b0d06 0x167c2df861305b9 0x179205dc2a70286 0x32651a804903b6)) (q (w 0x33c068827508d1 0x344273871c81c7 0x157c1be40f1819e 0x1b041688b950876) (w 0x3f63cf8969069a 0x15ac30186ad0686 0x1f3c3e087cb0f7e 0x3fe00187c30eae))))) (q (q (q (q (w 0x7fa086c8690f6d 0xefc4f8843b074e 0x1e8c3d5854b0f66 0x198408688690f5e) (w 0x46e001856b0d1a 0x2d640c80b50fed 0x28c430280e90b29 0x2b3c51a411d920a)) (q (w 0x4c0ba811d0216 0xa8415181590266 0xb442c881e309ba 0x179405a86c104ca) (w 0x180c08d823d0406 0x223c2d2856b0d1a 0x8208dc4ad0b42 0x2741e580fb05ee))) (q (q (w 0x4740328304823b 0xb0c1758053011e 0x206c413881f0fd2 0x18cc08d880b0ed2) (w 0xc44786510c8a 0x47604e81648237 0x26c01182a3007d 0x21a43db8a350f1a)) (q (w 0x21d406f82c3001a 0x223c2d2877f1032 0x14fc21288fa807f 0x105c31c846f0a82) (w 0x1ab401280230d26 0x19dc44786510ad6 0x18341a0411f895a 0x1b2c02a870f0b5a)))) (q (q (q (w 0x7ec006811d023e 0x13b416182eb06c6 0x1d4c3d38b130f66 0xc2b587af0f56) (w 0x18144068594823b 0x324085411f81be 0x4cc0098175023e 0x137415082a302b2)) (q (w 0x994168859103c6 0x21a408e82030d82 0x16942b58603007e 0xc25685a1111e) (w 0x285c12c40138702 0xbbc49e81590c2e 0x1242568677007a 0x2741b28628807f))) (q (q (w 0x3260068573168a 0x157c0f381eb09e5 0x1ea433386c1146a 0x23c0648305007e) (w 0x207c41182c305d6 0x5543b4881b104e 0x46c1c080131016 0x15ac44786ad0ca2)) (q (w 0x4e07f85010006 0x180430280510215 0x28415982a10b2a 0x32c0b881e703d6) (w 0x1fdc43487b70d72 0x212c3e7877f106e 0x1a442d3888f0b4a 0x64c51a810c8193)))))) (q (q (q (q (q (w 0x3241a8851901c6 0x140425c87cf104e 0x10ec21e81fe8193 0x15ac023865b0d1a) (w 0x1f2c3dd83a70f86 0x1f1c00980c90a02 0xe7416040ff8006 0x1a340fd85330daa)) (q (w 0xd44289851b0ad6 0x1f1c27680ff0af6 0x4c06484b90f96 0x36c0fe40ff8006) (w 0x7bc151815b093e 0xe3c16884dd1306 0x20f443487b31376 0x180c3f98777105e))) (q (q (w 0x168444785a50c9a 0x27aa06dc003095a 0x79c0f580a10542 0x1b0406582d10b22) (w 0x20a43b787af0406 0x168432686030fde 0x10ec0ff40cb895a 0xe9c32d83bf13e2)) (q (w 0x1c540ff410d81d2 0xa8421d843d06d6 0x2dfc36082d10946 0x217c08687eb0f46) (w 0x36c43480cb09da 0x180c00980c90a02 0x19dc326868d0cc2 0x32600180ff095a)))) (q (q (q (w 0x32206dc01d0cd1 0xa02064c01300d2 0xf0c1988395020e 0x1c74242894708d2) (w 0x3fe17b80cf01a2 0x179425c876111f1 0x4e00180c90026 0x1f3a064c00310d1)) (q (w 0x1043cf40b5816a 0x13c3d940418026 0x1804004404f8026 0xbec2ed85df010a) (w 0x7ac1fa84d90c4e 0x13b4258813303ce 0x32c42486a70876 0x3a41d3865b077e))) (q (q (w 0x27c4020811b009e 0x198406480ab016a 0x12b433b856b0d1a 0xc009845b0d06) (w 0x1f2c07e87be8013 0x180c3e187570f9e 0x1a7a020c56b0d5a 0x6540cb86cb154e)) (q (w 0xb0c050809b146a 0x211c43a87b701be 0x180c41b877f1032 0x13e44785a50ad6) (w 0x2ae4dd823f0f65 0x7c198870f0d95 0x1241c088c90736 0x280c03a82ef016b))))) (q (q (q (q (w 0x1d4c3d38aa90ea2 0x12b433b87b10f5e 0x10402780ab03f6 0x15ac00483810192) (w 0x1b2a07ec0030026 0x47c51a810b032e 0x4cc050809b00de 0x79c0f584a30542)) (q (w 0x9941688591048e 0x7ec07e82030d82 0x324020804f0156 0x15ac30180090702) (w 0x12b42d0888f0b4a 0x176a004c0030026 0x189c387858f0792 0x2bf41fa891705e6))) (q (q (w 0x223c32887e900ae 0x206c3b488211016 0x13e26085e48083 0x5c02481590082) (w 0x280c161884905de 0x1f04413881f1046 0x252440581551042 0x1a0c25686770012)) (q (w 0x26001801308b6 0x10ec0f380bb0b5d 0x189c36082d109ea 0x11c3cf875f13e2) (w 0x1f2c3e38b270f76 0x1f0c3ab87cf0f92 0x19dc2b586610c06 0xdc32e4041895a)))) (q (q (q (w 0x2241fa862708f2 0x1edc25883bf07da 0x211c42587f70dbe 0x15ac330877f1082) (w 0xfd415181fc806f 0x12c426e82b309ea 0x20f442189bb0f66 0x1a0c25686770fe6)) (q (w 0x212023c00308b6 0x189c0f381eb002e 0xefc0e98a0307ea 0x2aa442489f1074e) (w 0x19843d887a30f56 0x13b442f86830ad6 0xb6202bc4ad0cee 0x23c215806f0962))) (q (q (w 0x91c037c4a3060a 0x15c10182650de6 0xdc02380cb09da 0x19dc2d080c90082) (w 0x116c34184ad0d36 0x2422680030026 0x8ac55e82fc806f 0x2e5421e801703ce)) (q (w 0x13d436082d10de6 0x25a41a681e51092 0x1f2c3e38b270f3e 0x1f0c3ab87cf0f92) (w 0x19dc2b586ad0c06 0x99405b4041895a 0x1dbc3d782030d82 0x15ac301883d1052)))))))) (q (q (q (q (q (w 0x25ea023c4ad0b42 0x10c1f2843d0c4e 0xe7426883590e96 0xbbc00b8baf0702) (w 0x1b4c55488491406 0x116c34187b10f56 0x19dc023856b03f6 0x137202bc003095a)) (q (w 0x80c13286f300de 0x11c06d84ed00ae 0xe04064804100d6 0x12b434d8677006e) (w 0xde00480030026 0x179429c80af0a19 0x1a343f48385070e 0x6f2020c0490ad6))) (q (q (w 0x5640248041003a 0x280c42488710216 0x209c40f882301e2 0xdc4a488210f82) (w 0x19dc34d86830012 0x223c256845b0b4a 0x1fda004c0030026 0x3641df401380d6)) (q (w 0x8ac1be4037874e 0x25a436082d1172a 0x186421d88690f3e 0x1f3c3ab87c31462) (w 0x1ab430187bf0f8e 0x1f0400180090ad6 0x47c0ad8590808f 0x6fc15082830142)))) (q (q (q (w 0x1b0413282d109ba 0x15ac30180df0eca 0x2c4a02bc4ad0b42 0x2064408805710d2) (w 0xc023815501be 0x12241df87ba808f 0x2342aa81c908da 0x1f0c30c842b0f7a)) (q (w 0x19843e587c10f9e 0x2400187c70ad6 0xcc4503801280af 0x212c413888f0c66) (w 0x1cac242808d060a 0x344067884101c6 0x1ae4a3871c8027 0x17143d480a509b9))) (q (q (w 0x10ac0bb871680df 0x11b4393848b077e 0x864046894706ba 0x26ea042c56b0cc2) (w 0x9742f284d5041a 0xc4c2d783f30952 0x29423383c30212 0x162c2368367011e)) (q (w 0x10cc3a581b30522 0x3442268085060a 0x19142b586ad0cc2 0x33c02b8013111e) (w 0x4e0018009008e 0x207c07f802f0fd1 0x2410c83050006 0x4c06780d100d6))))) (q (q (q (q (w 0x4e02380cf00ae 0x69a017c8690f81 0x2e540f581e70456 0x25a436082b30c5e) (w 0x1ab43e5802f0f3e 0x1d5c3e180090ad6 0xbe00187c70f9e 0x11e268892b0075)) (q (w 0x15e2cf86a9165d 0x1a7a035c869104d 0x1ae402881eb03ce 0x12c300818c810b) (w 0x2ae4cf8691044a 0x1dfc365801f0cdd 0x28442580850156 0x1edc4cf82c30136))) (q (q (w 0x20dc3bf881900d6 0x1ae01780130006 0x1e9c3d882990f45 0x12e0258076815f) (w 0x105c35b838303a5 0x1fa443883c3035a 0x264c02f880b1046 0x19442f2804910d2)) (q (w 0x14085808f111e 0x8240e34005914e 0x20ac054405f89aa 0x245c06a870f0786) (w 0x1fa440587690672 0x101c11e805f1042 0x23c44786510b4a 0x12ec29e86e7001a)))) (q (q (q (w 0x223c2d2810b0092 0xc00485e5133e 0x4c0178003000a 0x17c107825a800b) (w 0x99c501405f8412 0x1fa43b482f700a2 0x179402f8823103e 0x23c25686770a02)) (q (w 0x1244cf809d0146 0x1de44785a50216 0x202c48b840b06a5 0x2084411881f0fd2) (w 0x1dc2f2805f0976 0x1944047810b0092 0x267c35685a50c8a 0x14182856b111e))) (w 0xbc03580090006 0x1143d940058026 0x1163bb882f102a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,15503671327),(2,8043708259927465394207),(3,1761313),(4,102262299164703),(5,129208119935007),(9,102256729120795),(10,846849518089030855946956030024),(12,129205167005838),(13,113810863366283),(14,14698537099),(16,31608697296444705490859237808514012121835503763462),(19,58830448975883),(21,4665464276408050625640604620808214),(22,15503999159),(23,102258473959455),(25,102814068252702),(27,32156760635029823946020915162649754534525299580955),(29,14228750536),(30,968387732626915470),(31,4361230627275264104171549103489039),(32,60151745396676044638226627169748574223),(33,53332488618016),(34,36225154583302165149681304042809319447),(35,7933054828629254611086),(37,435581536260624527652550082828163866550278),(38,66193153172863779785138198),(39,8634058125027579314318),(43,62476170255734852596577957397422997538),(44,1058470171944280231),(46,127008291610831),(47,6752296543385388204129),(48,113260100714639),(49,579425459663894030720105799722),(50,8486484176836486152307),(51,1035945575932575886),(52,15772377295),(53,981886981401477151),(54,296757130960411705244610188353827802185759),(55,6715047236227219849247),(56,282280555275775397087943393303),(57,1040455771220271219),(58,517972787932028935),(59,39050737840477352657196406832848166938),(63,14832853192),(64,8634116671821929963553),(65,932347938948333688),(66,18777373877034661764033056755624828934),(67,38884604643221791435355675125649383566),(68,265742616732360733),(69,118210050277488),(70,990912328974418034),(72,69822255308818908762226718),(73,983073),(76,117659959230487),(84,212942008510136900825406062598),(85,18777373827515850492025972285337903119),(87,856725237389638863758578597914),(90,318540521099832580475024968606526308737030),(92,1277980),(94,102815948292238),(95,15503646887),(96,121510732496924),(97,129208119910545),(98,55616786528941771532173456),(99,86446866914381592246091807),(100,102266863099935),(102,1441254696504721440),(106,10551947481160811274251),(107,1053962723757629554),(110,1040445321497026649),(116,1657386792058101839),(117,8043627195683057139855),(118,299484708734843832237336226205416935268467),(119,71031291376486988984352799),(121,2028481148540296019733353320390682),(122,12215058489),(123,100062001070112),(124,129205166882958),(125,12618036865563303231567),(128,11812552846),(129,2332729674414680884921992781348896),(132,1540279456911474758),(133,1288047087694594062),(134,7464798280505647108667500210544672),(135,1288046537603203086),(137,10470162465),(139,50583642456090),(140,10201727009),(145,8486344543255389225080),(146,15503532199),(147,20106601917395091343323788918999220255),(156,199018853261347),(157,1368202),(159,8338914727845095194738),(160,1859722),(161,14905419600110310195234),(162,1384586),(164,1482890),(165,1058448729051570290),(166,12148154512),(169,1130529),(170,981886979790856219),(175,1324087979945549830),(176,1324114368224616454),(177,102816082419832),(181,129208119345182),(182,102816619053134),(183,12684992654),(185,79168595558430),(192,100065222066206),(193,851283145722814619),(195,1040455773166624883),(196,819708464401219614),(204,2140020494574620327942),(205,2292159898610742275260147975987234),(206,842273197487636595),(207,111829881547431942942285874),(208,1058442131310518414),(209,7342497225312352008643820904333318),(212,12550758539),(213,508960090112991264),(215,1925291),(216,8670987639222433071242),(218,65289890294415920855195784),(219,117661570089014),(222,1053944578527314058),(225,544988887400505424),(233,62129386946608),(234,856757880895007686586643243027),(235,470998320466051795553780915749505871372314),(240,11879653521),(244,12550856816),(249,299615948062349129859136675872),(250,8670757939147554734219),(253,15200662114420499152913),(255,61146942257474661218891842470466420808),(258,12214255649),(261,8782565635006407011434389515264029),(262,569507428402434000976936878112),(263,100617462112370),(264,102816485367922),(265,102816619585650),(266,15975272211790069760031),(267,83569393999902),(268,120410953375858),(270,120407060602913),(272,5313207282115415375902),(273,69823103579789034422468640),(274,62126165319697),(275,113652751966364216383438932),(276,34156102471269142070222927),(278,1414163272303001611),(280,7516987425),(282,39216688545572550453213186462837874828),(283,391843406298734618),(284,7600707130046829690912),(285,120410617364513),(290,1396146674501828646),(293,51509653890049997393332488773183012898),(296,14832697501),(297,828762948696850455),(299,120409074057373),(305,824254950418817166),(309,11409866894),(311,954876934013198478),(316,127006882013353),(320,463918595677175822),(326,968390482211733654),(330,11878760480),(345,4026990624),(348,1193225997186932651774779505996663598293901322),(349,1062968823366779037),(359,4464621029226963460152),(360,1441218405239021600),(362,175925618933792),(363,1053963273782313099),(364,61484056442545548688442607980019204146),(369,1805998431794724936),(376,297137346941367964621597106216),(380,134155586650226),(386,1753174),(392,108207531811608487199817743),(400,986406528108871734),(402,8634116677871190270135),(403,1035941726299537547),(404,98968060395688),(405,1558296054712582170),(406,113256207884318),(413,124258907758706),(419,1017931726977564786),(420,120410617757896),(425,62480652945560966867165760774480781391),(433,436899196801646618),(437,2292159902540341538861246558117922),(443,69823841746828046554751146),(472,15705333875),(478,14027440272),(479,12987016787981905813536),(480,14295900304),(486,134705409581170),(493,102814739865633),(495,842273747646120104),(497,15772237962),(499,127008090284239),(510,1053962164874338334),(511,8043708210992822616093),(512,109412029908202684592807978),(514,73752592536779443454320793),(522,1540278906820018198),(523,1558295504352788506),(525,986406526230118514),(526,8043591158639566749851),(527,66497414120943053429628961),(540,16443416690),(543,15436537886),(546,297135835857889432578000748568),(552,960673812940915499691307376719),(553,9731956875),(555,124523824041332732282142752),(556,12482723873),(557,416),(558,17594266599438),(559,517967839459205205),(583,30790016974870),(586,10551929453568162258958),(587,12765628834750780792858),(588,12765628834200420605963),(589,12322888959833724805134),(593,4464621025927824343072),(595,29319698112917294823981078),(596,66528238829624),(598,420),(602,194621209395299),(603,1441281085924638752),(604,15436898419),(605,15705358563),(607,16443400371),(613,810744151738220686),(614,8043744285425212391538),(615,8043622688235273388188),(616,116562259992721),(623,986391134678147211),(626,10552501410720838311962),(631,7464506124238155085720052270759980),(637,13825605713),(650,98967590600871),(670,124259244089458),(673,129205166981262),(677,113261912195126),(678,968391028410359922),(679,10551929453568162258970),(684,124258908258418),(689,1675403390463148084),(692,124807254859944),(693,413),(697,517964540790104090),(700,508960090381549647),(703,851283145856974962),(706,424),(707,968391028141899890),(710,827042477460455760500823244872),(711,1751918947952836614),(713,1769933346462318598),(715,6899906538516918657138),(718,1841990940500246534),(721,14942407690241203429452),(722,3514655),(724,3547423),(725,1277985),(732,1787984033285242952),(733,11812552870),(734,1017933926738837618),(735,1824012830304206920),(737,1099002568590942322),(738,12214599737),(739,842269899086766219),(740,14499591230488700059682),(741,15435874337),(742,14794739135668052885538),(743,1769969634775760968),(749,1747451636638908488),(750,1892490),(753,4243215057748501389391),(754,174),(757,3187015),(762,3547447),(763,409871001766641678),(766,129207784136843),(768,14351814606019314769930),(773,3547457),(776,3252597),(777,15052993577442286829597),(778,3285347),(779,3288653839),(780,299615948062349129859136684064),(785,134155586125875),(789,11437499272096421175318),(791,544997684231733304),(792,3481935),(793,3514703),(795,2028466291749516060052333485178886),(796,32438948806682),(797,1130526),(801,66527433523256),(802,3514711),(805,1504253408134668358),(806,3383355),(807,15052993577442018517068),(808,3514715),(813,508960090113040416),(818,846779546565165170),(819,1693479915943264352),(820,1130608),(827,3449191),(828,57128644878783260614418486),(829,12617998490),(830,1179681),(833,3416427),(834,3481963),(836,842270998598623371),(839,990912328974811250),(840,432),(842,102816485294234),(843,1017928976990388338),(844,3416435),(845,3449203),(846,2312474499490454489182211777249312),(847,136122750940485778154724214206602305159174),(849,15772115115),(851,4464621021529240895520),(853,396364600662482975),(855,986407080079573106),(856,1040449725315760270),(857,463919145969901590),(858,15053052125886106181711),(859,11409670193),(861,58830449360938),(863,486447589735653418),(864,66524144861216),(867,100063678767134),(869,23575307942155871548686342),(871,100059584921630),(872,120409073991837),(876,13825064993),(879,113257751445536),(885,15704342561),(887,842273747042017394),(893,62126433763345),(901,4464621021529240764433),(903,409868250168680467),(914,1532061),(916,842273747041992818),(919,11806970149549589790752),(925,11141234737),(929,14630469665),(933,544988887064903712),(947,14630862938),(952,4026990640),(954,1532075),(956,124807925784691),(957,6936818044912748806259),(961,1040455770481967273),(964,71032730812578761746538634),(969,571992983282041853086264336499),(970,1040428282691272873),(986,842273197286178931),(1018,1058466873409724530),(1060,108203325485551235583762470),(1067,12322934001327489499206),(1069,981897974974726225),(1071,196819561537571),(1076,15436537953),(1077,1058459725644046478),(1080,126451421356128),(1085,15089945614031377539106),(1089,8670879544034477555811),(1090,12322934001327489499150),(1095,428),(1101,13872496542763753201752),(1105,71032730812568866141888668),(1109,8634058129426230091926),(1111,93698613726890970654892070),(1114,96768768688283),(1115,79171347423262),(1119,3481959),(1123,1053962173196869770),(1124,8634058125027579117706),(1128,13892722831),(1133,1466506),(1147,3416379),(1148,1130592),(1161,117659958714422),(1163,104576031409769848825667615),(1167,1062978718233223343),(1177,932343540901822630),(1179,13577312604388730839117),(1181,8671005645374336917646),(1182,13208413754460270542886),(1186,1053905541636317214),(1188,1053968764360220768),(1189,12765664862997775466522),(1190,116560246309013),(1192,1053908291220725859),(1197,1666447868322136114),(1202,4026925088),(1204,102266795671609),(1208,129207784038539),(1217,11437499272096421175334),(1221,96218677321870),(1225,1035946125889749142),(1227,114363102093451),(1230,118211594494102),(1231,17594266632214),(1237,12214280222),(1240,119311374598343),(1245,12214730809),(1246,29922832695026112912244742),(1247,13892706443),(1248,103367400792108542871592982),(1260,129207784562893),(1266,990912328639135900),(1267,13577312604388730871887),(1274,12322906976431257542726),(1281,13208413754460270772294),(1282,3758489632),(1283,100949475365906288218857546),(1305,8671010159969214849199),(1307,972895730301067417),(1310,1666456664415027250),(1314,846779546095444138),(1319,824258249557745814),(1326,1058466873409249419),(1336,1035927976699158551),(1350,101716571013289),(1354,1245217),(1357,129207784300717),(1360,1062978719843836079),(1364,8634112154473641828406),(1370,96216999387166),(1376,111612913746075),(1386,886401642377635721902182555727),(1387,55497419007054343473973257905663180870),(1394,8671005660219421368459),(1398,1058449279075877039),(1403,8043694750228364476572),(1404,13872496542763753201720),(1406,981897975645864011),(1416,968374535332282392),(1426,1950125162796302374),(1440,100066027577372),(1447,842269349196734606),(1449,129207784562827),(1465,102814874558560),(1470,13872496536165609562167),(1471,113261912113209),(1478,104576031436796394391986205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1dbc3d781271021 0x1984022810d01d2 0x66a05bc56b0d1a 0xacc502843b087a) (w 0x1fac3ae861906c6 0x1fcc3f787e716fe 0x21205bc99f016e 0x207c276885f1036)) (q (w 0x3425686771046 0x267c44785a50216 0x1b2042c7a90fd2 0x19440228917074e) (w 0x126434f4045911e 0x1f9c3f5875d03d6 0xb440df80450fe6 0x1a5c1e180af0d82))) (q (q (w 0x34328856b0c06 0x267c44785a50216 0x21405b85010976 0x1ac0048003000a) (w 0x207a002c013005e 0xfe411808f007e 0x1332022c20f149d 0x1142f281a104c6)) (q (w 0x206c37e804b0dba 0x1242b586030ed2 0x27404b800d011e 0x1694085803f060a) (w 0x231a022c99f111e 0x1b2c033830f003e 0x12c0248381016a 0x180c40587691036)))) (q (q (q (w 0x1694085800d0ad6 0x267c182809d111e 0x42c064803f008a 0xc447899f0b4a) (w 0x4c017806b0012 0x12c365403f800a 0x1ecc334809b003e 0x341c08777105e)) (q (w 0x1bfc2c38046808b 0x1ebc370809510d6 0x27641a34047811e 0x7ec0238a03095e) (w 0xf41778303008a 0x12b433b856b0c06 0x223c2d2810b0092 0x8d2023c99f011e))) (q (q (w 0xdcc1ba8371025a 0x9bc39186ff053e 0x22404a82d109a2 0x15ac30187af0dc2) (w 0x7c24c87668097 0x19c42d684b500aa 0x108c2df85cf0786 0x1864215843b087a)) (q (w 0xd840258a030986 0x22ac01e803b05de 0x19dc44786510702 0x23c0068049095a) (w 0x14f4022856b03f6 0x1ac00480470976 0x180c4cf8005005e 0x223c2d2810b0ad6))))) (q (q (q (q (w 0x7e0098003007e 0x11e219820d0f65 0x2400f83050a9e 0x223c2d2801300d6) (w 0x18e200fc003007e 0x2ac12186cb0046 0x280c26187a90136 0xe0401e82ef127a)) (q (w 0x217c0068049011e 0x1694085804509da 0x267c2b58603111e 0xf640f84ad0cee) (w 0x7c01e806f0609 0x4c0018005007e 0x264a002c06b005e 0x236c2de401f8432))) (q (q (w 0x23c00f402f803a 0x504017401f933e 0x26741a48039003e 0x267c04782190836) (w 0x179417b8310803f 0x19dc03b88410fee 0x223c2d2810b095a 0x193c19a8a06807b)) (q (w 0x1442ce88270dbe 0x21043fb88471096 0x236a01fc8370efe 0x1792022c55905ae) (w 0x74a025c04900be 0x175c0af86b503d6 0x16742c9893d085e 0x1da402882f706a6)))) (q (q (q (w 0x1fa4411881f10e2 0xfc025823d1036 0x15ac356803d0976 0x12b433b86450c66) (w 0x1694085800d011e 0x7c182809d111e 0x21a447c401f933e 0x7c01fc01d007b)) (q (w 0x1400980090006 0x12e215862e803f 0x29418286af0f96 0x1f3c3e3879f12d2) (w 0x15604780090006 0x1a3c146834b0975 0x12142a68219027e 0x25439583050e0e))) (q (q (w 0x23c3db8089014a 0x143c15d828c80bf 0xd2414f89e50696 0x267416884bb00fe) (w 0x864190813f0d5e 0x1ecc0f987a880d7 0xc142a78a710f56 0x1402a805f00d6)) (q (w 0x23c2b586030012 0x7c4cf888f0b4a 0x1fd2002c0130006 0x82004c3bf08da) (w 0xbdc0ea89c10146 0x191431985a50bc6 0x6c2009c88f0ca2 0x1c572806700b6)))))) (q (q (q (q (q (w 0x28c087401f8cfa 0x11ec32a858f00ea 0x67c24c845f040e 0x1b6400f88211292) (w 0x252c19883650026 0x15cc2d286510d36 0x12e408a888f095a 0x24c3e080030b96)) (q (w 0xf2c090881b0ed2 0x5540028007060a 0x7e00281210e86 0x14435984370c6d) (w 0x105c140810500a6 0x89a010c007060a 0xcac1e283330b46 0x19442b586ad022e))) (q (q (w 0x18543528671111e 0x168c22780fa80ab 0x19c402a864b0042 0x223c32886450c66) (w 0x156003830505ee 0x125c19c864b0041 0x86003830505ee 0x280c01080550969)) (q (w 0x1fa417b882309da 0x1da43a18007060a 0x194431981211036 0x862568677111e) (w 0x103c1cc8049021d 0xd9c0ff405585de 0x10dc113405f85c2 0x11ec32b86110b72)))) (q (q (q (w 0xcac1f4805f00cf 0x220a035c4ed082e 0xe5c02dca0300b6 0x12c202405580aa) (w 0x14e41288439059a 0x1541ce83b909a2 0x13b400383050786 0xe5c177805a80ab)) (q (w 0x10dc317405b8726 0x14e41f282cd03fe 0x45c02d839d09a2 0x2b94035833100aa) (w 0x45400383050a02 0x15ac356868d0242 0x19dc44786510b4a 0x196202ac4ed095a))) (q (q (w 0x24da02dc47b05c6 0xcac1f480670a3a 0x15ac356868d082e 0x24f2033c88f0ca2) (w 0x10240878637001e 0x226a007c40b086e 0x1da41e1800f0676 0x10bc02d400f9036)) (q (w 0xbd402d406b886e 0x1ac44d810907e6 0xcdc19f800f022e 0x15425d882100ce) (w 0x2a542d58115060a 0x1ab4090881b0cfa 0x223c32285a50ad6 0x13b400384ad0cee))))) (q (q (q (q (w 0x1400185cb0126 0x1d0c00f80211046 0x55404980030b96 0x54a007c0050242) (w 0x29740a9401f803a 0x45406085ab1292 0x12b433b8a030242 0x1c18285cb05ee)) (q (w 0xf0c10e823a8043 0xbdc4478645082a 0x1562d58007060a 0x19c42ce833d0969) (w 0xd4c21785a30d6a 0x27424d82810742 0x8402a81050146 0xbdc4118a03095e))) (q (q (w 0x15ac35683050fd2 0x19dc44786450c66 0x24c2e58007095a 0x484001881b0ed2) (w 0x3c00f800f000a 0x7ac16a4005800a 0x98c265400f84c2 0x12ec022401f8342)) (q (w 0x8641df800908da 0x1174008893c8043 0x12b433b80a102ba 0xeb402f80428023) (w 0x15621e81aa808b 0x1162b5868d0089 0x14408580291109 0x14628d85888053)))) (q (q (q (w 0xefc17b80e915ad 0x16e218842d074e 0x11a41e18a3d0bf9 0x17e31d835708c6) (w 0xff422885eb0b19 0x1d0444786330e7a 0x1a3c06b8ac080cf 0x1d2c2368305011a)) (q (w 0x17a035c74d0086 0x10c23684ad0d36 0x23c16c405f865a 0x17d44a282030c56) (w 0x12b434d86770d22 0x1be0f885e480db 0x179203ac98b0bc9 0x1e542f24077923e))) (q (q (w 0x21652285e480ff 0x1792044c8b50bc9 0x1e242f2408d951a 0x25e34485e4812b) (w 0x179204ec5c70bc9 0x132c2f240a3969e 0x2d645185e48157 0x179205bc7930bc9)) (q (w 0x2a6c2f240bb9542 0x32657685e48183 0x1792065c4df0bc9 0x28cc2f240d18306) (w 0x36649985e481af 0x179206dcab50bc9 0x1e0c2f240df83ea 0x3c61bb85e481c7))))))) (q (q (q (q (q (q (w 0x179207dc1230bc9 0x165c2f240fd82c6 0x20e04185e481ff 0x1792048c0910bc9) (w 0x24ec2f2405980b2 0x41e20f85e4820b 0x179200fc01f0bc9 0x1c1824087810e)) (q (w 0x79c11581428213 0x15d416880450b7e 0x10ec21e82d5001e 0x18bc30186ad0212) (w 0x1cb439a864d059e 0x26ac3a484ed0e82 0x1cfc3a68745047a 0x15a022c501000a))) (q (q (w 0x1ab40f581e70542 0x9942b586c10566 0x158c1f5801480af 0x17342e486a50c3a) (w 0x9aa00ac2a30542 0x130c2a2410f82b2 0x10cc0c441158992 0x1cfa08bc74d0e7e)) (q (w 0xf9c215811b8312 0x2c08b8304823b 0x47408fc23d008a 0x476022800b047a) (w 0x3b2090c00b0e69 0x23c384846d00be 0xa94021842b042e 0x46c0b9848f053e)))) (q (q (q (w 0x1b1c39f86cf065a 0x114005823d0e9a 0x11408e81210406 0x4cc125405f823e) (w 0x260c15182a102ea 0x1a442fa82b3140a 0x80c256869b022a 0x1724151822c81db)) (q (w 0x22bc0b085d70b26 0x29c04f84f90abe 0x190c25488f70bea 0x80c22d8691091e) (w 0x134c39f809f8866 0x1d34363805f0212 0x1cb439a8749047a 0x17e022800b0e82))) (q (q (w 0x17c022800b02d5 0x156c31182448017 0x11634884a90bea 0xc1421584ed00d9) (w 0x26ac08b811b0e92 0x143a687450e6a 0x1d2202fc00b047a 0x24c4d5873f059e)) (q (w 0x17c08485cb000a 0x43441d405f847a 0x208442188470fe2 0x1b62b5868d0cc2) (w 0x29e02f80030e69 0x3b411e80031355 0x29e02f80a709a6 0x1cfc396809f0e91))))) (q (q (q (q (w 0x8f400180931356 0x454084805f09a6 0x1a6c05384590406 0x1439a4003895a) (w 0x1d04276805680bf 0x17c3a2874d0e5a 0x1d2202bc0050006 0x15e02b809f800a)) (q (w 0x1d1404989ab059d 0x1411e81090e7e 0x15e002874900ae 0xcb41b5806b00cd) (w 0x10ec1508a050e72 0x1cb43a0805501ba 0x46c36789ab0e9a 0x2c39f81170e8e))) (q (q (w 0x15c269800500be 0x19e04f8003047a 0x56428484af0089 0x14b435b873b0326) (w 0x1dc2022c45b0d06 0xe044688045002a 0x13dc447864509a6 0x14200ac4a909f2)) (q (w 0x1143b88537053e 0xcb42bc846d01b6 0x12a42ad80150db2 0x1cb43a08b7d0866) (w 0x19f439f80931356 0x1ab43468109047a 0x15c02f86eb0ad6 0x1400580670006)))) (q (q (q (w 0x1cca001c0050e92 0x2e0028003087e 0x1cfc111825d01ad 0xc39987490e9a) (w 0x1cca00ac00b000a 0xc00a83b100e6 0x88200ac00b000a 0x1740de830511a2)) (q (w 0xc39980bf003a 0x22dc12e8090803b 0xc94182874b0446 0x1d243a6873f003a) (w 0x2c00a816b0e66 0x35a00ac003000a 0x2a54468801f04ee 0xc10280810cfa))) (q (q (w 0xbe200ac0150016 0x1b3200ec14111b6 0xe9c38588690186 0x1ce43a4873f0cb6) (w 0xc002874d0e66 0x14399401f802a 0x1cc43440458006 0xec402280050e7e)) (q (w 0x27d439e4051803e 0x2c4451b86af05de 0x18cc2158441042e 0x1d341d3888f0cb6) (w 0xe9c3a6874b060a 0x1ce43a4873f0e8e 0x5400f8051008a 0x78406f401f800a)))))) (q (q (q (q (q (w 0x2fc05b863b020e 0xc1028007002a 0x11b40b5801f152a 0x1cfc00a832d0386) (w 0x21a00ac01f0212 0xc102811101b6 0x5400f8005000e 0x1400f874d0b56)) (q (w 0x19f400f40038016 0x1613f80038006 0x5f42b882f10889 0x11dc23a8537062e) (w 0x196c1df80b301d2 0x2d041d389e710ae 0x26ec5bf80f50b8a 0x19843468631096e))) (q (q (w 0xc2b585850c06 0x1b4419883510b56 0x12e405d85190a36 0x2022005c0030d46) (w 0x196c004810d00b6 0x26ec2e2806916fe 0x113436885ab096e 0x198430186a30a02)) (q (w 0x1614318856b0d1a 0x16ac4b240098006 0xa7c06880e503c6 0xc3518297053a) (w 0x210413284b6802b 0x1b4400485ab0f5e 0x15ac301800b0d46 0x3bc40240098006)))) (q (q (q (w 0x1ecc04587491376 0x78427d400b8006 0x5434683df0a6e 0xc0f181e90ad6) (w 0x30428d85bb06a2 0x12e405d80590a32 0x5600180090d46 0x19940a582130afd)) (q (w 0xc3518009002a 0x563ba80028013 0x1b4c42488d1021d 0x9940fd87af0f62) (w 0x20c06689bb0b8a 0x161445f856b0c06 0x21ea00fc0030b56 0x9b422b86130ea6))) (q (q (w 0x1162b5805504ca 0x259415484ef1081 0x3f43db86b704be 0x3a41d383ed008a) (w 0x17145bf865b077e 0x7c05c80cd1376 0x180c00a86d10b56 0x242b5868d0cc2)) (q (w 0x1ed4001401f8006 0x1461088002808b 0xa02bc2af0005 0x384001405981ce) (w 0x17614b800280b7 0xa02fc29b0005 0xa740014067856a 0x1ae109800280d3))))) (q (q (q (q (w 0xa039c1a90005 0xa4c00140818562 0x1de03b8002810f 0x662048c6790005) (w 0x214001409f800a 0x25604a8002810b 0xa053c5430005 0x1b4400140b3817a)) (q (w 0x2ee1ef8002816f 0xa05ecaf70005 0x25c00140c18cca 0x27604e8002812f) (w 0xa051c0a30005 0x19ec00140c396e6 0x35e1ed800281a3 0xa066c0cd0005))) (q (q (w 0x133c00140db8e52 0x37e3bd800281bb 0x1a7205ac0b50005 0x7a400140e1800a) (w 0x326064800281cb 0xa00cc0190005 0x5b400140e7896e 0x32e065800281db)) (q (w 0xa077c2570005 0x1410540f58ad2 0x43e0ce8002820f 0xa019c0330005) (w 0x52c00140eb81d6 0x46e1938002822b 0xa078c0f10005 0x1a5400140fb81f6)))) (q (q (q (w 0x3f607e8002823b 0xa07fc0ff0005 0x1c9400140838106 0x4863778002823f) (w 0xa082c1050005 0x31c00140f981f2 0xe0458002818f 0x2aa002c0050345)) (q (w 0x1bec369407580ea 0x2aa42a4408b8f66 0x1ee04d807b00fa 0x1f608e80b300e9) (w 0x153c24a80cf0092 0x8e011809e8157 0x27e0ac88d10e75 0x156c08385c30609))) (q (q (w 0x1ea42e286670e3a 0x2cc026802a8167 0x6dc08b86ad014a 0xc14226856b0d22) (w 0x2cc05580468057 0x1ab42d48083022e 0xbc182856b0d22 0x7c00484bb016e)) (q (w 0x2dfc57c402f802a 0x199a023c7ef0fee 0x198435680470042 0xc2e1855b0ad6) (w 0x2425d802b0976 0x5405b802f003e 0x5405b85aa803f 0x9cc025401f803e)))))))) (q (q (q (q (q (q (w 0x9c04780a9084e 0x104085845d00f2 0x56400b87fb05de 0x25244248ad51406) (w 0x1da43f4882110e2 0x21a439f8827103e 0x16142d488bf0d0a 0x5e072823d0d22)) (q (w 0x5c03580cb0079 0x5e004801f007e 0x1b62010c0ef0b55 0x840358ad5007e) (w 0x22fc37580e50126 0x5c2e581090b0a 0x2102004c009003e 0xa7c14a401792a2))) (q (q (w 0x7e00a80450112 0x7c010c8db00b9 0xa7c4b2401f80b2 0xae00a8044804f) (w 0x244017c0d301e5 0x1d4c3d587a70e22 0xa7c03382d10d9e 0x34401fc6910c16)) (q (w 0x1cac239802e8083 0x1dfc41b829f00ce 0x1043a6881901a2 0x11608f85aa805f) (w 0x384502809f0db9 0x206c3b485c5044a 0xbc3d488230e7e 0xbe01580450012)))) (q (q (q (w 0x267a020c0090081 0xa401b83bf0572 0x1edc36f87f71032 0x20dc3bf884b0e9a) (w 0x16a433086330082 0x1a442b5888f00da 0xde0d7802f0012 0x172c3a182290461)) (q (w 0xdc08486eb0db2 0xde0d7802f0012 0x1c3c007822b1379 0x1ea407b801101aa) (w 0x16a4305881f104e 0x199c022800f8d22 0x1aec2b5851f0d5a 0x20844058afd0d7e))) (q (q (w 0xdc411873f0fd2 0xbc0048193035e 0x16ac01f80fa805f 0xbc02f800900ce) (w 0xa7c03385ab01ee 0x1faa017c02f00be 0xc272403781d2 0x82001c7490f66)) (q (w 0x24041811b007e 0x8601780d7002a 0x1ebc3d384010f45 0x156c23685888083) (w 0x14b429785750086 0x10e28d856b0d5a 0x20f440a84010fe5 0x1b041328042808b))))) (q (q (q (q (w 0x1fdc20088188087 0x10402280431082 0x6bc043806d00c6 0x1614342802f0326) (w 0x252020c0210012 0x23c03240458bfa 0x16a40eb899f060a 0x11e44786510d22)) (q (w 0x11c025c6c10e65 0x11e01f808503c6 0x284014807b0009 0x1fdc00b8819133e) (w 0x11c425874d0f6e 0x1a442d480cf00da 0x1614342888f0c66 0x11402084ad0d36))) (q (q (w 0x2401780210972 0x99408687ae802f 0x182c28080e716fe 0x15ac34686610d22) (w 0x11e07e81048083 0x8402380410015 0xcd42ed400b802e 0x9421d86010d96)) (q (w 0x26c09c850b0946 0x1614342804304ca 0x342b581fb00aa 0x940f38022804b) (w 0x3600686c10136 0x7cc21d836300e1 0x1ebc2a587a7015e 0x16a44cf810b001a)))) (q (q (q (w 0xdc44786510d22 0x3602a856b0d1a 0xcb402184ed0a65 0xfc00687330e8a) (w 0xc2b5868d00da 0xae2006c6910b52 0x20644cf83bf0052 0x1d343db86df0fee)) (q (w 0xc01b800d0efe 0x16a4330868d0c66 0x1a442b5888f00da 0x33c00580170042) (w 0xca001c009005e 0x19f421982f70d56 0x42404985cb0db2 0xe0108003040a))) (q (q (w 0xbbc50286171279 0x12408288c90b8a 0x16142d488bf0216 0x1cfc06780090d22) (w 0xbc08d881f104e 0x16aa005c0031046 0xbc005800d8186 0x3c002400b8006)) (q (w 0xb5406a866703ce 0x182c2d486ad0d0a 0x161400885c50e1e 0x208457e86910ad6) (w 0x207c41388230f52 0x29a007c7e91016 0x42c26d804902b2 0x1a442c285a9117e)))))) (q (q (q (q (q (w 0x33c0078045095e 0x344118871103e 0xbc001873f0016 0x2d4c01e40038012) (w 0x3e2005c4b90006 0x2c04a804512e2 0x112005c0090972 0x454060838101ea)) (q (w 0x6bc00580ed01b6 0x94a005c0030012 0x236c112845d04ba 0x23444df86dd0cfa) (w 0xbbc0ac804f0092 0x161445f8a031092 0x252407288210e7e 0x2c434881f104e))) (q (q (w 0xa006c0030012 0xbec2fb400f90d2 0x1c3c06a800500a6 0x2bf43f480130212) (w 0x202c41088271292 0x1cfc40f881b0ed2 0x16142d48685001e 0x24005800d0d22)) (q (w 0x5409080fe800b 0xe0018005007a 0x1d32002c8d10145 0x6142dd40098096) (w 0x54034400b8316 0x78c0898964801b 0x3e03e85bb08a6 0x460f0806f0175)))) (q (q (q (w 0x6dc11c85c50429 0x13ec18281810d22 0x3403988da8027 0x208c2e28224802f) (w 0x2c9404540218dba 0xa7c00681f70d22 0x1f404e815901fa 0x17c0e685bb0276)) (q (w 0x47c0074023802e 0x74092805f053e 0x8c19480e3079a 0xc015800d00a2) (w 0x26c40da400f802e 0x3640f082790232 0x49403f808d0016 0x1c2d580810652))) (q (q (w 0x14402f800f0222 0xc00680170056 0x1ea44898102800f 0xc1411b87ab0f4e) (w 0x2e18284d3022e 0x361a8805907c5 0x16c0a4806701bd 0x3740188144801f)) (q (w 0x3c006805700ea 0x5e00a8007021e 0x2f406c87790735 0x5c05a805d01d6) (w 0x54003800d001e 0x1642ee8002801b 0x6200ec007002f 0x6603f81e100c2))))) (q (q (q (q (w 0x23c34c895b0851 0x6da011c99f08b6 0x240118305018e 0x29c3bc888f0b4a) (w 0x17407581e303ee 0x12bc06780f50192 0x64007801d008a 0xc0038015001a)) (q (w 0x5400f80068013 0x61c1c0800a801b 0x33c004800d0762 0x2062005c003000e) (w 0x2e341ff885b0d4e 0x19445bf89bb0b8a 0x16c05c80cd111e 0x15c397805d11b6))) (q (q (w 0x404071851503c6 0x33c085804904d6 0x182c44785a50762 0x3e08780030d22) (w 0x1c00789ab0199 0x1a44305800d002a 0x1772004c0090016 0x222005c00300b6)) (q (w 0x16aa006c007002a 0x24003800f8016 0x14402b805c8013 0x1600288d100ea) (w 0x3142198099094d 0x2c404b894d0042 0x9ec1ce83c1060a 0x6c4cb86b100ea)))) (q (q (q (w 0x20c06780390062 0x5342ee812f0302 0x54002800b0112 0x1600380030012) (w 0x1074028802700b9 0x78c00581e100de 0x1c00b8015001a 0x112421040198012)) (q (w 0xa3401d80ad060e 0xdfc2c484bf0872 0x73c00983bd0002 0x5bc05e805d03a2) (w 0x53413581250a2a 0x1400c8061001a 0x1c00180170016 0x1c00780150012))) (q (q (w 0xd42c180768003 0x6bc078805f11b6 0x2fc01683b1014e 0x36403080030002) (w 0x29c2dd80f10022 0xb405f83b1035e 0x3c2002c0030002 0xb4002806b002a)) (w 0x30002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h62 h67 h73 h79 h95 h96 h97 h126 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2451797 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4118,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1247,(R u98 Z2158 98),Z3613⟩,⟨(R u1 Z424 1),Z1452,(R u126 Z2363 126),Z3801⟩,⟨Z723,Z1770,Z2700,Z3935⟩,⟨(R u82 Z997 82),Z1958,(R u128 (R u126 Z3217 126) 128),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4136 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨Z529,(R u32 Z1501 32),Z2446,Z3842⟩,⟨(R u32 Z787 32),(R u98 Z1827 98),(R Z2778 u62 62),Z3954⟩,⟨Z1053,Z2014,Z3333,Z4036⟩⟩,⟨⟨⟨Z275,(R Z4156 u124 124),Z275,Z275⟩,Z1344,Z2242,Z3719⟩,⟨Z600,(R u63 Z1566 63),Z2541,Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,Z2932,(R Z3973 u79 79)⟩,⟨(R u18 Z1088 18),(R (R Z2063 u112 112) u120 120),Z3463,(R Z4056 u112 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),(R u32 Z1399 32),Z2311,Z3758⟩,⟨Z652,(R u34 Z1719 34),Z2636,Z3912⟩,⟨(R Z940 u23 23),Z1905,Z2981,Z3995⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2115 u73 73) u97 97),Z3524,Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R Z4122 u124 124),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,Z1259,Z2172,Z3618⟩,⟨Z498,Z1468,(R u126 Z2375 126),Z3813⟩,⟨Z747,Z1789,(R (R Z2722 u55 55) u61 61),(R Z3940 u79 79)⟩,⟨(R u82 Z1007 82),(R Z1979 u55 55),(R u126 (R Z3228 u125 125) 126),(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4141,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1305 18),(R (R Z2222 u111 111) u123 123),Z3670⟩,⟨Z536,(R u32 Z1514 32),(R Z2458 u64 64),Z3849⟩,⟨(R u32 Z796 32),(R u98 Z1837 98),(R Z2802 u120 120),Z3958⟩,⟨Z1063,Z2020,Z3341,(R Z4041 u112 112)⟩⟩,⟨⟨⟨Z300,(R Z4162 u120 120),Z300,Z300⟩,(R Z1366 u59 59),Z2258,Z3732⟩,⟨Z614,(R u32 Z1618 32),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R u82 Z903 82),Z1882,(R (R Z2938 u59 59) u61 61),(R (R Z3977 u79 79) u120 120)⟩,⟨(R u82 Z1107 82),Z2070,Z3488,Z4060⟩⟩,⟨⟨Z398,Z1404,(R (R Z2326 u111 111) u125 125),Z3763⟩,⟨(R (R Z665 u73 73) u79 79),(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),(R Z3916 u124 124)⟩,⟨Z961,(R u34 Z1917 34),(R u126 Z2998 126),(R Z3999 u112 112)⟩,⟨(R u32 Z1199 32),(R u34 Z2122 34),Z3560,(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4127,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1268,(R Z2191 u59 59),Z3633⟩,⟨Z513,(R Z1473 u61 61),(R u63 Z2390 63),Z3829⟩,⟨Z777,Z1799,Z2745,Z3944⟩,⟨(R u82 Z1012 82),Z1997,Z3318,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4146 u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1319 82),Z2228,Z3684⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z1534,Z2499,Z3861⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1852,Z2878,(R (R Z3963 u23 23) u79 79)⟩,⟨Z1070,Z2029,Z3390,Z4045⟩⟩,⟨⟨Z315,Z1381,Z2283,Z3739⟩,⟨Z621,(R (R u32 Z1629 32) u64 64),(R u98 (R u82 Z2587 82) 98),(R Z3900 u23 23)⟩,⟨(R u82 Z910 82),Z1892,Z2958,(R Z3982 u23 23)⟩,⟨(R u82 Z1115 82),Z2086,Z3495,Z4079⟩⟩,⟨⟨Z402,(R u32 Z1412 32),Z2331,Z3773⟩,⟨Z671,Z1751,Z2654,(R Z3922 u23 23)⟩,⟨(R Z969 u67 67),(R u98 Z1936 98),Z3091,Z4006⟩,⟨Z1211,(R u34 Z2132 34),Z3575,Z4109⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4131 u124 124),Z184,Z184⟩,(R Z1286 u73 73),Z2198,Z3641⟩,⟨Z522,(R (R Z1496 u95 95) u125 125),(R u63 Z2398 63),Z3835⟩,⟨(R u32 Z783 32),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3950⟩,⟨(R Z1044 u23 23),(R (R Z2009 u111 111) u119 119),Z3325,(R (R Z4030 u23 23) u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4150 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1328 82),Z2233,Z3697⟩,⟨Z588,(R u126 Z1546 126),Z2525,Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,(R (R Z2884 u55 55) u64 64),(R Z3969 u79 79)⟩,⟨(R u18 Z1077 18),Z2044,Z3439,Z4051⟩⟩,⟨⟨Z330,(R (R Z1392 u95 95) u123 123),(R Z2299 u61 61),Z3746⟩,⟨Z631,(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨Z917,(R Z1900 u97 97),(R (R Z2964 u123 123) u125 125),Z3986⟩,⟨(R (R Z1177 u95 95) u119 119),Z2093,Z3505,Z4088⟩⟩,⟨⟨(R u1 Z417 1),Z1428,(R Z2354 u62 62),Z3789⟩,⟨Z719,Z1764,Z2665,Z3929⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R (R Z3096 u59 59) u64 64),(R Z4010 u120 120)⟩,⟨Z1236,(R u98 Z2151 98),Z3589,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4119,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1248,(R u98 Z2160 98),Z3614⟩,⟨(R u1 Z426 1),Z1453,Z2364,Z3803⟩,⟨Z725,Z1777,Z2706,(R Z3936 u120 120)⟩,⟨(R u82 Z998 82),Z1962,(R u128 (R u126 Z3218 126) 128),(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4137 u112 112) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3661⟩,⟨Z530,(R u32 Z1502 32),Z2448,Z3845⟩,⟨(R u32 Z791 32),(R u98 Z1828 98),(R Z2779 u62 62),Z3955⟩,⟨Z1057,Z2016,Z3335,Z4038⟩⟩,⟨⟨⟨Z277,(R Z4158 u120 120),Z277,Z277⟩,Z1355,Z2245,Z3721⟩,⟨Z606,(R u63 Z1569 63),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨(R u18 (R Z900 u2 2) 18),Z1877,(R (R Z2933 u59 59) u61 61),(R Z3974 u79 79)⟩,⟨(R u18 Z1089 18),Z2064,Z3464,Z4057⟩⟩,⟨⟨Z353,(R u32 Z1400 32),(R (R Z2323 u111 111) u125 125),Z3760⟩,⟨Z653,(R u34 (R Z1729 u2 2) 34),(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨Z948,(R u34 Z1906 34),(R Z2990 u62 62),Z3996⟩,⟨Z1182,(R (R Z2116 u73 73) u97 97),Z3546,(R Z4099 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4124 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1260,Z2174,Z3619⟩,⟨(R (R Z509 u66 66) u73 73),(R Z1469 u61 61),(R Z2377 u112 112),Z3823⟩,⟨Z748,(R (R Z1794 u67 67) u97 97),(R (R Z2724 u55 55) u61 61),Z3941⟩,⟨(R u82 Z1008 82),(R Z1982 u55 55),(R u63 Z3246 63),(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4142,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1306 18),Z2223,Z3680⟩,⟨Z548,(R Z1525 u62 62),(R Z2459 u64 64),Z3854⟩,⟨(R u32 Z797 32),(R u98 Z1839 98),Z2871,(R Z3959 u124 124)⟩,⟨Z1064,Z2021,Z3382,Z4042⟩⟩,⟨⟨⟨Z302,(R (R Z4163 u120 120) u124 124),Z302,Z302⟩,(R Z1367 u59 59),(R (R Z2275 u112 112) u124 124),Z3733⟩,⟨Z615,(R u32 Z1620 32),(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨(R u82 Z906 82),Z1886,Z2946,(R Z3978 u79 79)⟩,⟨(R u82 Z1109 82),Z2076,Z3489,(R Z4061 u120 120)⟩⟩,⟨⟨Z399,(R u32 Z1406 32),(R (R Z2328 u111 111) u125 125),Z3764⟩,⟨(R (R Z666 u73 73) u79 79),(R u98 Z1742 98),Z2647,Z3918⟩,⟨(R Z964 u67 67),(R u34 Z1918 34),(R Z3015 u124 124),(R Z4000 u112 112)⟩,⟨(R u32 Z1200 32),(R u34 Z2125 34),Z3564,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1274,(R Z2193 u59 59),Z3635⟩,⟨Z517,Z1481,(R u63 Z2392 63),Z3830⟩,⟨Z779,(R u34 Z1800 34),(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),Z3319,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4147,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1322 82),Z2229,Z3686⟩,⟨Z565,(R u126 Z1535 126),Z2511,Z3862⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,(R (R Z2880 u55 55) u64 64),(R Z3964 u79 79)⟩,⟨Z1072,Z2031,Z3395,(R Z4046 u120 120)⟩⟩,⟨⟨Z318,(R Z1388 u95 95),Z2285,Z3741⟩,⟨Z622,(R (R u32 Z1630 32) u64 64),Z2594,Z3901⟩,⟨(R u82 Z912 82),Z1893,(R (R Z2959 u123 123) u125 125),Z3983⟩,⟨(R u82 Z1120 82),Z2088,Z3496,Z4081⟩⟩,⟨⟨Z403,(R u32 Z1413 32),Z2333,Z3774⟩,⟨Z694,Z1752,Z2655,Z3923⟩,⟨Z970,(R u98 Z1937 98),(R (R Z3092 u59 59) u64 64),Z4007⟩,⟨Z1214,(R u34 Z2134 34),Z3578,(R Z4110 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4133 u112 112),Z185,Z185⟩,Z1288,Z2200,Z3642⟩,⟨Z524,(R (R Z1497 u95 95) u125 125),(R u63 Z2399 63),Z3837⟩,⟨Z784,(R u34 Z1811 34),Z2753,Z3951⟩,⟨(R Z1046 u23 23),(R (R Z2010 u111 111) u119 119),Z3326,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4153,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1332 82),Z2235,Z3704⟩,⟨Z590,(R u63 (R u32 Z1557 32) 63),(R Z2537 u97 97),Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),Z1867,Z2912,(R Z3970 u79 79)⟩,⟨(R u18 Z1081 18),(R (R Z2058 u112 112) u120 120),Z3456,Z4053⟩⟩,⟨⟨Z336,(R (R Z1393 u95 95) u123 123),(R Z2300 u61 61),Z3747⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨Z926,(R Z1901 u97 97),Z2965,Z3991⟩,⟨(R Z1178 u119 119),Z2096,Z3506,Z4091⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1442 u96 96) u124 124),(R Z2355 u62 62),Z3792⟩,⟨Z720,Z1765,Z2671,Z3930⟩,⟨(R u18 Z982 18),(R u98 Z1944 98),(R u128 (R u126 Z3214 126) 128),Z4011⟩,⟨Z1239,(R u98 Z2152 98),Z3591,(R Z4115 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4120 u120 120),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1251,Z2166,Z3616⟩,⟨Z469,Z1455,(R u126 Z2365 126),Z3806⟩,⟨Z729,Z1778,Z2719,Z3937⟩,⟨(R u82 Z999 82),Z1965,(R u128 (R u126 Z3219 126) 128),(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4138 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1302 18),(R Z2220 u123 123),Z3663⟩,⟨Z531,(R u32 Z1503 32),Z2453,Z3847⟩,⟨(R u32 Z793 32),(R u98 Z1829 98),(R u126 Z2787 126),Z3956⟩,⟨Z1058,Z2017,Z3337,Z4039⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,(R Z1363 u59 59),Z2247,Z3722⟩,⟨Z612,(R u63 Z1572 63),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨(R u82 Z901 82),Z1880,(R (R Z2934 u59 59) u61 61),(R Z3975 u79 79)⟩,⟨(R u18 Z1094 18),Z2065,Z3465,Z4058⟩⟩,⟨⟨Z363,(R u32 Z1401 32),(R Z2324 u111 111),Z3761⟩,⟨Z654,(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),(R Z3914 u120 120)⟩,⟨Z950,(R u34 Z1910 34),(R Z2991 u62 62),Z3997⟩,⟨(R u32 Z1196 32),Z2117,Z3553,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4125,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1262,Z2179,Z3620⟩,⟨(R (R Z510 u66 66) u73 73),(R Z1470 u61 61),(R u63 Z2385 63),Z3826⟩,⟨Z749,(R (R Z1795 u67 67) u97 97),(R (R Z2726 u55 55) u61 61),Z3942⟩,⟨(R u82 Z1009 82),(R Z1983 u55 55),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4143,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1311,Z2224,Z3682⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1532,(R Z2460 u64 64),Z3858⟩,⟨Z814,(R u98 Z1840 98),Z2872,(R Z3961 u79 79)⟩,⟨Z1065,Z2025,Z3384,Z4043⟩⟩,⟨⟨⟨Z305,(R Z4165 u124 124),Z305,Z305⟩,Z1369,Z2276,Z3735⟩,⟨Z616,(R u32 Z1623 32),(R u98 (R u82 Z2583 82) 98),(R Z3897 u79 79)⟩,⟨(R u82 Z907 82),Z1887,Z2947,(R (R Z3979 u79 79) u124 124)⟩,⟨(R u82 Z1113 82),Z2077,Z3491,Z4062⟩⟩,⟨⟨Z400,(R u32 Z1407 32),Z2329,Z3765⟩,⟨(R (R Z667 u73 73) u79 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2652,(R Z3919 u79 79)⟩,⟨(R Z966 u67 67),(R u34 Z1922 34),Z3085,Z4002⟩,⟨(R u32 Z1202 32),(R u34 Z2128 34),Z3572,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4129 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1282 u73 73),(R Z2195 u59 59),Z3637⟩,⟨Z518,(R Z1494 u95 95),(R u63 Z2394 63),Z3831⟩,⟨(R u32 Z780 32),(R u34 Z1801 34),(R (R Z2748 u119 119) u125 125),Z3947⟩,⟨Z1032,(R Z2006 u111 111),Z3321,(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4148,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1323 82),Z2230,Z3688⟩,⟨Z571,(R u126 Z1536 126),Z2512,Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),Z1855,(R (R Z2881 u55 55) u64 64),(R Z3965 u79 79)⟩,⟨Z1074,Z2033,Z3424,Z4047⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z1389 u95 95) u123 123),Z2294,Z3742⟩,⟨Z628,(R (R u32 Z1631 32) u64 64),Z2597,Z3902⟩,⟨(R u82 Z914 82),Z1894,(R (R Z2960 u123 123) u125 125),Z3984⟩,⟨Z1161,Z2089,Z3498,Z4083⟩⟩,⟨⟨Z405,Z1418,Z2342,Z3784⟩,⟨Z695,Z1754,Z2656,Z3924⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),(R (R Z3093 u59 59) u64 64),Z4008⟩,⟨(R (R Z1234 u96 96) u120 120),(R u98 Z2145 98),Z3579,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4134 u112 112),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u18 Z1290 18),Z2205,Z3644⟩,⟨Z525,(R (R Z1499 u95 95) u125 125),(R u63 Z2401 63),Z3839⟩,⟨(R u32 Z785 32),(R u34 Z1813 34),Z2756,(R Z3952 u112 112)⟩,⟨Z1051,Z2011,Z3327,(R (R Z4032 u23 23) u124 124)⟩⟩,⟨⟨⟨Z244,(R Z4154 u120 120),Z244,Z244⟩,Z1341,Z2240,Z3706⟩,⟨Z593,(R u63 (R u32 Z1560 32) 63),(R Z2538 u97 97),Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),Z1868,Z2921,(R Z3971 u79 79)⟩,⟨(R u18 Z1083 18),(R (R Z2061 u112 112) u120 120),Z3460,Z4054⟩⟩,⟨⟨Z342,Z1394,(R Z2302 u61 61),Z3749⟩,⟨Z633,(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),(R Z3909 u112 112)⟩,⟨Z937,(R Z1903 u97 97),Z2968,Z3993⟩,⟨(R (R Z1179 u95 95) u119 119),Z2102,Z3519,Z4093⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1446 u96 96) u124 124),(R u126 Z2361 126),Z3799⟩,⟨Z721,Z1768,Z2673,(R Z3931 u112 112)⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R u128 (R u126 Z3215 126) 128),Z4012⟩,⟨Z1241,(R u98 Z2154 98),Z3596,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4121,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1254,Z2170,Z3617⟩,⟨Z497,Z1464,(R u126 Z2374 126),Z3810⟩,⟨Z735,Z1780,(R (R Z2721 u55 55) u61 61),(R Z3938 u124 124)⟩,⟨(R u82 Z1000 82),Z1971,(R u126 Z3222 126),(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4139 u112 112) u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3665⟩,⟨Z532,(R u32 Z1512 32),(R Z2456 u64 64),Z3848⟩,⟨(R u32 Z794 32),(R u98 Z1836 98),(R u126 Z2788 126),(R Z3957 u120 120)⟩,⟨Z1059,Z2019,Z3339,Z4040⟩⟩,⟨⟨⟨Z288,(R Z4160 u124 124),Z288,Z288⟩,(R Z1364 u59 59),Z2253,Z3726⟩,⟨Z613,(R u32 Z1617 32),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨(R u82 Z902 82),Z1881,(R (R Z2935 u59 59) u61 61),(R Z3976 u79 79)⟩,⟨(R u82 Z1103 82),Z2067,Z3467,Z4059⟩⟩,⟨⟨Z377,Z1403,(R (R Z2325 u111 111) u125 125),Z3762⟩,⟨Z664,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3915⟩,⟨Z952,(R u34 Z1916 34),(R u126 Z2997 126),Z3998⟩,⟨(R u32 Z1197 32),(R u34 Z2119 34),Z3559,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4126,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1265,Z2185,Z3632⟩,⟨Z512,(R Z1471 u61 61),(R u63 Z2388 63),Z3828⟩,⟨Z750,(R (R Z1796 u67 67) u97 97),Z2732,(R Z3943 u23 23)⟩,⟨(R u82 Z1011 82),(R Z1984 u55 55),Z3317,(R (R Z4025 u23 23) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4145 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1316 82),Z2226,Z3683⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u126 Z1533 126),Z2488,Z3860⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1841 98),Z2875,(R Z3962 u79 79)⟩,⟨Z1069,Z2028,Z3385,Z4044⟩⟩,⟨⟨Z309,Z1375,Z2281,Z3737⟩,⟨Z618,(R (R u32 Z1628 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3899⟩,⟨(R u82 Z909 82),Z1888,Z2948,(R Z3981 u23 23)⟩,⟨(R u82 Z1114 82),Z2083,Z3493,(R Z4063 u124 124)⟩⟩,⟨⟨Z401,(R u32 Z1411 32),Z2330,Z3771⟩,⟨(R (R Z670 u73 73) u79 79),Z1746,Z2653,Z3921⟩,⟨(R Z967 u67 67),(R u98 Z1932 98),Z3087,Z4005⟩,⟨(R Z1205 u23 23),(R u34 Z2131 34),Z3574,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1285 u73 73),(R Z2196 u59 59),Z3639⟩,⟨Z519,(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3832⟩,⟨Z781,(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨Z1043,(R (R Z2008 u111 111) u119 119),Z3324,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4149 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1325 82),Z2231,Z3691⟩,⟨Z575,(R u126 Z1545 126),Z2513,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1860,(R (R Z2883 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨Z1076,Z2041,Z3437,(R Z4048 u124 124)⟩⟩,⟨⟨Z329,(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3745⟩,⟨Z630,(R (R u32 Z1632 32) u64 64),Z2598,Z3906⟩,⟨(R u82 (R Z916 u66 66) 82),Z1898,(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R Z1176 u95 95),Z2091,Z3500,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z411 1),Z1423,Z2344,Z3787⟩,⟨Z718,Z1763,Z2664,Z3928⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),(R (R Z3094 u59 59) u64 64),(R Z4009 u120 120)⟩,⟨Z1235,(R u98 Z2148 98),Z3582,(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z194,(R Z4135 u112 112),Z194,Z194⟩,(R u18 Z1293 18),Z2211,Z3649⟩,⟨Z528,Z1500,(R u63 Z2402 63),Z3840⟩,⟨Z786,(R u98 Z1826 98),Z2757,Z3953⟩,⟨Z1052,Z2013,Z3328,Z4034⟩⟩,⟨⟨⟨Z247,Z4155,Z247,Z247⟩,Z1343,Z2241,Z3716⟩,⟨Z595,(R u63 (R u32 Z1563 32) 63),(R Z2539 u97 97),Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,Z2922,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u18 Z1087 18),(R (R Z2062 u112 112) u120 120),Z3462,Z4055⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),(R u32 Z1395 32),Z2307,Z3756⟩,⟨Z634,(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3911⟩,⟨(R Z938 u23 23),(R Z1904 u97 97),Z2969,Z3994⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2112 u73 73) u97 97),Z3521,(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z423 1),Z1447,Z2362,Z3800⟩,⟨Z722,Z1769,(R (R Z2699 u120 120) u124 124),Z3934⟩,⟨(R u18 Z985 18),Z1955,(R u128 (R u126 Z3216 126) 128),(R Z4013 u124 124)⟩,⟨Z1242,(R u98 Z2157 98),Z3602,Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
