import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2567623 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 58829979639883) (lf 3449251) (lf 141838208024582)) (node (lf 972878685320454294) (lf 136903762043093) (lf 3424627) (lf 972878685320454294)) (node (lf 129205167055019) (lf 15504007335) (lf 128657222615126) (lf 129205167055019)) (node (lf 136901614297269) (lf 1666395641519816786) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 13624254603) (lf 15906480331) (lf 3424567) (lf 13624254603)) (node (lf 103914654638235) (lf 12765570287405265141786) (lf 3441023) (lf 103914654638235)) (node (lf 166030416928810) (lf 1117024664621220008) (lf 166030416928810) (lf 166030416928810)) (node (lf 103916399583387) (lf 139104933028083) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 927837190347636870) (lf 133605361377491) (lf 3539279) (lf 927837190347636870)) (node (lf 160532187676712) (lf 14832853149) (lf 126455514972206) (lf 160532187676712)) (node (lf 102816619602099) (lf 62129722712141) (lf 102816619602099) (lf 102816619602099)) (node (lf 1135011022027194524) (lf 13872528070709319761976) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 10268893331) (lf 12617996333166656897094) (lf 3424615) (lf 10268893331)) (node (lf 1035927981128999046) (lf 1859683) (lf 1753174) (lf 1035927981128999046)) (node (lf 1499191) (lf 1974479) (lf 1499191) (lf 1499191)) (node (lf 118210990497927) (lf 139104664395965) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 9799024774) (lf 129207314784459) (lf 3383707) (lf 9799024774)) (node (lf 10537361555) (lf 136903762043081) (lf 3375481) (lf 10537361555)) (node (lf 1053944579064422538) (lf 1908841) (lf 131956025983066) (lf 1053944579064422538)) (node (lf 136901614182553) (lf 134706483585203) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 11476885643) (lf 52232104534087) (lf 3359035) (lf 11476885643)) (node (lf 10805797015) (lf 120410684874907) (lf 1245208) (lf 10805797015)) (node (lf 11879702671) (lf 1630362445917470794) (lf 11879702671) (lf 11879702671)) (node (lf 103366643761306) (lf 139104664576181) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14161191059) (lf 981902380739747986) (lf 3490135) (lf 14161191059)) (node (lf 12081004712) (lf 14832803997) (lf 1490998) (lf 12081004712)) (node (lf 133602945163411) (lf 13429788193594314162220) (lf 133602945163411) (lf 133602945163411)) (node (lf 21743960140) (lf 136904835801273) (lf 21743960140) (lf 21743960140))) (node (node (lf 100615582834823) (lf 119311441748167) (lf 3359083) (lf 100615582834823)) (node (lf 12416524455) (lf 16242229475) (lf 1966192) (lf 12416524455)) (node (lf 11437260579116744491030) (lf 1925295) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 127007486173319) (lf 139104597278908) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 11208417415) (lf 129206509461643) (lf 3359023) (lf 11208417415)) (node (lf 12550627475) (lf 14564270233) (lf 3506553) (lf 12550627475)) (node (lf 12685025453) (lf 136905372803303) (lf 133056611369066) (lf 12685025453)) (node (lf 1531963) (lf 134156727763122) (lf 1531963) (lf 1531963))) (node (node (lf 112711552835723) (lf 13893165199) (lf 3522875) (lf 112711552835723)) (node (lf 10738679958) (lf 120960977551514) (lf 100066027552796) (lf 10738679958)) (node (lf 11745419407) (lf 15906726115) (lf 11745419407) (lf 11745419407)) (node (lf 68723570860077) (lf 1117027414004367540) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 12013756563) (lf 14564368595) (lf 3440987) (lf 12013756563)) (node (lf 100616656707719) (lf 9298154428528259072156) (lf 126456051843126) (lf 100616656707719)) (node (lf 1089973376486105234) (lf 139104396091565) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14228750536) (lf 136904768684216) (lf 14228750536) (lf 14228750536))) (node (node (lf 12282159239) (lf 118761685926086) (lf 3342701) (lf 12282159239)) (node (lf 1400875) (lf 56631493189671) (lf 117661569302606) (lf 1400875)) (node (lf 100617327796375) (lf 1080992568866095278) (lf 100617327796375) (lf 100617327796375)) (node (lf 1035945575462789254) (lf 778303) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 1138699) (lf 1053962173263995018) (lf 3522863) (lf 1138699)) (node (lf 14698373275) (lf 51133398212635) (lf 3416479) (lf 14698373275)) (node (lf 8707709976289488486540) (lf 136905372803241) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 11584834534455803985946) (lf 68727597867123) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 13892706443) (lf 1728595) (lf 3408207) (lf 13892706443)) (node (lf 10805813401) (lf 68725718605853) (lf 128653330300956) (lf 10805813401)) (node (lf 1466419) (lf 15772442795) (lf 1466419) (lf 1466419)) (node (lf 139100906021037) (lf 13872528070710125199448) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 15944596496403) (lf 16443449557) (lf 3514795) (lf 15944596496403)) (node (lf 127005338427527) (lf 14832836769) (lf 126456320278586) (lf 127005338427527)) (node (lf 16443154611) (lf 1135037413930401964) (lf 16443154611) (lf 16443154611)) (node (lf 118211393167559) (lf 14020102025498824769596) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 7896026202252887867526) (lf 1777753) (lf 3457393) (lf 7896026202252887867526)) (node (lf 102816082665643) (lf 1612345298024710182) (lf 133054732320846) (lf 102816082665643)) (node (lf 100617260679318) (lf 132506990739632) (lf 100617260679318) (lf 100617260679318)) (node (lf 15638143177) (lf 8658034801) (lf 15638143177) (lf 15638143177))))) (node (node (node (node (lf 1138823) (lf 120410416455883) (lf 3482023) (lf 1138823)) (node (lf 1269787) (lf 14564384969) (lf 3473779) (lf 1269787)) (node (lf 129205167022219) (lf 127008828350631) (lf 131955757547606) (lf 129205167022219)) (node (lf 101717107875993) (lf 1666395641519816754) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10403045515) (lf 15906611405) (lf 3473719) (lf 10403045515)) (node (lf 121506840682651) (lf 121510733439179) (lf 3473791) (lf 121506840682651)) (node (lf 166030416928806) (lf 1925227) (lf 166030416928806) (lf 166030416928806)) (node (lf 102816351084699) (lf 136905641320661) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1204243) (lf 120410953375891) (lf 3408215) (lf 1204243)) (node (lf 1417385) (lf 139103053766869) (lf 128654538260526) (lf 1417385)) (node (lf 133603213615283) (lf 62129722712109) (lf 133603213615283) (lf 133603213615283)) (node (lf 4228341815) (lf 136905641238745) (lf 4228341815) (lf 4228341815))) (node (node (lf 10268893319) (lf 12617996333166656897046) (lf 3457383) (lf 10268893319)) (node (lf 1035927981531652230) (lf 63229100089443) (lf 1785946) (lf 1035927981531652230)) (node (lf 11437260579666835947558) (lf 1974447) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 127007083520135) (lf 139104127525053) (lf 127007083520135) (lf 127007083520135)))) (node (node (node (lf 10134610055) (lf 120410282221707) (lf 3522835) (lf 10134610055)) (node (lf 10537361547) (lf 16711885013) (lf 3408249) (lf 10537361547)) (node (lf 11879686315) (lf 66528037642343) (lf 131956831289446) (lf 11879686315)) (node (lf 833265998702641304) (lf 133605898215603) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 13624369291) (lf 1504253957890457670) (lf 3391803) (lf 13624369291)) (node (lf 10805797007) (lf 120960977617098) (lf 113259898847256) (lf 10805797007)) (node (lf 96218744414351) (lf 1630362445917470762) (lf 96218744414351) (lf 96218744414351)) (node (lf 102816283967642) (lf 139104933028053) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 10403111059) (lf 1089988771796639890) (lf 3539287) (lf 10403111059)) (node (lf 1368103) (lf 16980353229) (lf 113261912113206) (lf 1368103)) (node (lf 133603213598867) (lf 139104127639757) (lf 133603213598867) (lf 133603213598867)) (node (lf 1679561) (lf 136905574121688) (lf 1679561) (lf 1679561))) (node (node (lf 12282159251) (lf 119311441748119) (lf 3391851) (lf 12282159251)) (node (lf 15637749927) (lf 16242262243) (lf 1982578) (lf 15637749927)) (node (lf 101717107957927) (lf 1892559) (lf 101717107957927) (lf 101717107957927)) (node (lf 127008023044231) (lf 139104060407996) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 13355901063) (lf 129207314768011) (lf 3408175) (lf 13355901063)) (node (lf 14698111123) (lf 16711884953) (lf 3187075) (lf 14698111123)) (node (lf 15906250925) (lf 136904835915977) (lf 133057014022256) (lf 15906250925)) (node (lf 33539064422427) (lf 1099011914909499570) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 112160656171146) (lf 113813011087502) (lf 3547567) (lf 112160656171146)) (node (lf 10738679950) (lf 120410617757850) (lf 1277980) (lf 10738679950)) (node (lf 792729753094504590) (lf 15906726091) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 68723570860061) (lf 1135041812513849524) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 14161240211) (lf 14832804051) (lf 3473755) (lf 14161240211)) (node (lf 127005875314855) (lf 6376087639) (lf 133053121708086) (lf 127005875314855)) (node (lf 7852171315) (lf 132507057627309) (lf 7852171315) (lf 7852171315)) (node (lf 1630279) (lf 2072701) (lf 1630279) (lf 1630279))) (node (node (lf 14429642887) (lf 118761685926038) (lf 3375473) (lf 14429642887)) (node (lf 58827026571307) (lf 1612345848116297798) (lf 119860592590926) (lf 58827026571307)) (node (lf 101167352135846) (lf 1974385) (lf 101167352135846) (lf 101167352135846)) (node (lf 1035945575865442438) (lf 210015311609918) (lf 1035945575865442438) (lf 1035945575865442438)))) (node (node (node (lf 9597722763) (lf 1053962173398212746) (lf 3162419) (lf 9597722763)) (node (lf 120409073868947) (lf 12765570287955625001034) (lf 3359103) (lf 120409073868947)) (node (lf 1433647) (lf 136904835670185) (lf 1433647) (lf 1433647)) (node (lf 11584834533905444192282) (lf 68727329415221) (lf 11584834533905444192282) (lf 11584834533905444192282))) (node (node (lf 11745222791) (lf 63228026216531) (lf 3440975) (lf 11745222791)) (node (lf 1319069) (lf 14832853205) (lf 1425454) (lf 1319069)) (node (lf 63225475784723) (lf 1062978719843958954) (lf 63225475784723) (lf 63225475784723)) (node (lf 139100906021021) (lf 13872528070710125199416) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 954862087519248530) (lf 16443482325) (lf 3162467) (lf 954862087519248530)) (node (lf 127005875298439) (lf 1802456) (lf 128655343566906) (lf 127005875298439)) (node (lf 12685090997) (lf 1135039063399170220) (lf 12685090997) (lf 12685090997)) (node (lf 127007486189767) (lf 14020102025498287898684) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 101715631349911) (lf 48934106603545) (lf 3482023) (lf 101715631349911)) (node (lf 102815948431499) (lf 15638257891) (lf 138552290541646) (lf 102815948431499)) (node (lf 1515577) (lf 1990771) (lf 1515577) (lf 1515577)) (node (lf 127557845983430) (lf 3162371) (lf 127557845983430) (lf 127557845983430))))) (node (node (node (node (lf 1204359) (lf 129206509478091) (lf 3514795) (lf 1204359)) (node (lf 50029725442067) (lf 16711885015) (lf 3506547) (lf 50029725442067)) (node (lf 1053937981860438154) (lf 15503777959) (lf 126458467762266) (lf 1053937981860438154)) (node (lf 136901614297257) (lf 1666395641519685682) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 11476787339) (lf 1062970472097464460) (lf 3506487) (lf 11476787339)) (node (lf 121506572230805) (lf 121510733439131) (lf 3506559) (lf 121506572230805)) (node (lf 1360121175480811558) (lf 59930565173323) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 103366643826858) (lf 136905641320629) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 82814444134824463330082835) (lf 133605092909203) (lf 3424599) (lf 82814444134824463330082835)) (node (lf 1482921) (lf 139103053766861) (lf 133052584837166) (lf 1482921)) (node (lf 102816619585683) (lf 68727060930637) (lf 102816619585683) (lf 102816619585683)) (node (lf 4228341807) (lf 136905641238713) (lf 4228341807) (lf 4228341807))) (node (node (lf 12282175639) (lf 12617996333166656798742) (lf 3506535) (lf 12282175639)) (node (lf 1384489) (lf 194621209395299) (lf 1884262) (lf 1384489)) (node (lf 11437260579666835947542) (lf 1925351) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 127008023109831) (lf 139104597410012) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 11208351879) (lf 129207314800843) (lf 3178789) (lf 11208351879)) (node (lf 12550643867) (lf 14564368537) (lf 3424633) (lf 12550643867)) (node (lf 12684992683) (lf 62129454243881) (lf 133056342933606) (lf 12684992683)) (node (lf 1116994424628740264) (lf 134156727894226) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 13624500363) (lf 13893198023) (lf 3473723) (lf 13624500363)) (node (lf 10805764239) (lf 990912328639266970) (lf 119856968712216) (lf 10805764239)) (node (lf 11745452199) (lf 1630362445917274154) (lf 11745452199) (lf 11745452199)) (node (lf 1548349) (lf 139104933028021) (lf 1548349) (lf 1548349))) (node (node (lf 12013723795) (lf 1089990970819895442) (lf 3359067) (lf 12013723795)) (node (lf 56628540153895) (lf 14832738461) (lf 117659958689846) (lf 56628540153895)) (node (lf 837769598330101906) (lf 139104127639725) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1745097) (lf 136905574121656) (lf 1745097) (lf 1745097))) (node (node (lf 14429642899) (lf 119311441649815) (lf 3441003) (lf 14429642899)) (node (lf 12416589993) (lf 1892455) (lf 2031736) (lf 12416589993)) (node (lf 101717107957911) (lf 1892527) (lf 101717107957911) (lf 101717107957911)) (node (lf 963883583378350214) (lf 1056863) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 13356032135) (lf 981897982156300426) (lf 3440943) (lf 13356032135)) (node (lf 12550627467) (lf 9150562459341049888920) (lf 3375485) (lf 12550627467)) (node (lf 12684992653) (lf 136904835915945) (lf 136355548954736) (lf 12684992653)) (node (lf 11584834534455804051498) (lf 133605831098546) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 112161730035853) (lf 7583948877) (lf 3178821) (lf 112161730035853)) (node (lf 10738647182) (lf 1810525) (lf 113260167282716) (lf 10738647182)) (node (lf 131953275027628) (lf 15906726059) (lf 131953275027628) (lf 131953275027628)) (node (lf 139100906021045) (lf 1135043461982617780) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 14161436819) (lf 16443416787) (lf 3490139) (lf 14161436819)) (node (lf 100617059360903) (lf 6376087631) (lf 1523770) (lf 100617059360903)) (node (lf 12416622771) (lf 139104127393965) (lf 12416622771) (lf 12416622771)) (node (lf 56630687948871) (lf 14020102025498824900700) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 14429905047) (lf 118761685827734) (lf 3408241) (lf 14429905047)) (node (lf 58827831894059) (lf 1612345848116297766) (lf 126457662455886) (lf 58827831894059)) (node (lf 101167352135830) (lf 70926084186217) (lf 101167352135830) (lf 101167352135830)) (node (lf 14564270279) (lf 8658067577) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 10403029131) (lf 893005) (lf 3359031) (lf 10403029131)) (node (lf 120409073868939) (lf 12765570287955625000986) (lf 3383707) (lf 120409073868939)) (node (lf 34637770743847) (lf 1080992019110232232) (lf 34637770743847) (lf 34637770743847)) (node (lf 103916399648939) (lf 68727597867093) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 13892706439) (lf 120410953392339) (lf 3457359) (lf 13892706439)) (node (lf 1319065) (lf 14832853197) (lf 117659421818926) (lf 1319065)) (node (lf 63225878470707) (lf 1941613) (lf 63225878470707) (lf 63225878470707)) (node (lf 851282596235411612) (lf 13872528070710125068344) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 1237015) (lf 14832803989) (lf 3359079) (lf 1237015)) (node (lf 819750800968704134) (lf 1802400) (lf 131953878499386) (lf 819750800968704134)) (node (lf 16443187381) (lf 1974507) (lf 16443187381) (lf 16443187381)) (node (lf 113812943986823) (lf 139104664527069) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 119309428072601) (lf 66526426882073) (lf 3359091) (lf 119309428072601)) (node (lf 129205167038635) (lf 128108608643271) (lf 119861129461846) (lf 129205167038635)) (node (lf 66524279136281) (lf 64329148424243) (lf 66524279136281) (lf 66524279136281)) (node (lf 1663051) (lf 3350935) (lf 1663051) (lf 1663051))))) (node (node (node (node (lf 1204363) (lf 113813212455051) (lf 3547567) (lf 1204363)) (node (lf 50031738724379) (lf 14564384921) (lf 3539315) (lf 50031738724379)) (node (lf 1053944578930204810) (lf 1044962122311188646) (lf 128657491050586) (lf 1053944578930204810)) (node (lf 136901614297241) (lf 1666395090623021106) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 13624270987) (lf 1695823) (lf 3522871) (lf 13624270987)) (node (lf 121508719763613) (lf 121510733373595) (lf 3539327) (lf 121508719763613)) (node (lf 11879702695) (lf 59930565173291) (lf 11879702695) (lf 11879702695)) (node (lf 103366643826842) (lf 139104664576213) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 10403094675) (lf 133605361344659) (lf 3473751) (lf 10403094675)) (node (lf 1482925) (lf 16980353237) (lf 102266795671606) (lf 1482925)) (node (lf 133603213631667) (lf 68727060930605) (lf 133603213631667) (lf 133603213631667)) (node (lf 4228309039) (lf 136905641107641) (lf 4228309039) (lf 4228309039))) (node (node (lf 14429659287) (lf 12617996332616565440534) (lf 3539303) (lf 14429659287)) (node (lf 11879653543) (lf 15705358563) (lf 1917034) (lf 11879653543)) (node (lf 11437260579666835849238) (lf 1925327) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 118211393151111) (lf 139104597409980) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 13355835527) (lf 120410416439435) (lf 3326245) (lf 13355835527)) (node (lf 14698127515) (lf 16711885001) (lf 3449251) (lf 14698127515)) (node (lf 15906218155) (lf 66527500754985) (lf 131957099724906) (lf 15906218155)) (node (lf 1116994424494424216) (lf 134156727894194) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 7453250302387237781643) (lf 13893197967) (lf 3506491) (lf 7453250302387237781643)) (node (lf 10403111055) (lf 120960977617050) (lf 126454038577176) (lf 10403111055)) (node (lf 11745452175) (lf 1630361895557480490) (lf 11745452175) (lf 11745452175)) (node (lf 68723570860085) (lf 1135043461982863540) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 14161207443) (lf 7852466261) (lf 3391835) (lf 14161207443)) (node (lf 56628540203047) (lf 16980353181) (lf 119858981978166) (lf 56628540203047)) (node (lf 1089971177462849682) (lf 139104396091597) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1745101) (lf 136905573990584) (lf 1745101) (lf 1745101))) (node (node (lf 118209782145171) (lf 118211661586583) (lf 3457387) (lf 118209782145171)) (node (lf 15637881001) (lf 57731273482279) (lf 2064508) (lf 15637881001)) (node (lf 101717107859607) (lf 1695919) (lf 101717107859607) (lf 101717107859607)) (node (lf 1035941177416278150) (lf 1056831) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 891803995751956615) (lf 1053955576194228362) (lf 3457327) (lf 891803995751956615)) (node (lf 14698111115) (lf 1794139) (lf 3391869) (lf 14698111115)) (node (lf 15906349229) (lf 136905372803273) (lf 138554572243056) (lf 15906349229)) (node (lf 11584834534455804051482) (lf 2007157) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 11745222795) (lf 925775) (lf 3342661) (lf 11745222795)) (node (lf 10335993998) (lf 51133398294557) (lf 126454307012636) (lf 10335993998)) (node (lf 131953275027624) (lf 130307900137643) (lf 131953275027624) (lf 131953275027624)) (node (lf 103916399599773) (lf 2039929) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 7748434236364146507923) (lf 14832836821) (lf 3539291) (lf 7748434236364146507923)) (node (lf 127005875364007) (lf 6376054863) (lf 113262180548666) (lf 127005875364007)) (node (lf 12685058227) (lf 1080994218401956012) (lf 12685058227) (lf 12685058227)) (node (lf 56630687883271) (lf 14020102025498824900668) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 118209782145159) (lf 118211594469526) (lf 3441009) (lf 118209782145159)) (node (lf 58827026554891) (lf 1612345848116068390) (lf 128656685744206) (lf 58827026554891)) (node (lf 101167352037526) (lf 1657395039200706664) (lf 101167352037526) (lf 101167352037526)) (node (lf 15638012103) (lf 8658067569) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 11476770955) (lf 14832738507) (lf 3408183) (lf 11476770955)) (node (lf 8043618171440365453450) (lf 12765570287955624935450) (lf 3408255) (lf 8043618171440365453450)) (node (lf 1360121175480811558) (lf 1117020816129196200) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 103916399648923) (lf 68727597867061) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 13892968591) (lf 120410819158163) (lf 3490127) (lf 13892968591)) (node (lf 10805813401) (lf 16980353243) (lf 119858445107246) (lf 10805813401)) (node (lf 11289668611578937106450) (lf 68727060930667) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1135011022429913244) (lf 13872496542763149099064) (lf 1135011022429913244) (lf 1135011022429913244))) (node (node (lf 47832447000599) (lf 1761367) (lf 3408231) (lf 47832447000599)) (node (lf 1035923583082487942) (lf 1769632) (lf 1687630) (lf 1035923583082487942)) (node (lf 16443220149) (lf 1974503) (lf 16443220149) (lf 16443220149)) (node (lf 127008023060679) (lf 139104664527037) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 972865490711134356) (lf 14564384981) (lf 3391859) (lf 972865490711134356)) (node (lf 102816082649227) (lf 15638257863) (lf 126458199326806) (lf 102816082649227)) (node (lf 101717107974297) (lf 63228563054643) (lf 101717107974297) (lf 101717107974297)) (node (lf 58829979623499) (lf 3416479) (lf 58829979623499) (lf 58829979623499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c228cc24104e1 0x127422e451b83a6 0x118424784148a3b 0x1486247848c8a3f) (w 0x148e246848f08ed 0xfca292c30b0771 0x1222293c4090936 0x127424d4529893a)) (q (w 0x14ae28e84888937 0x5d2296c40308c5 0x126c244452f81d2 0x14a6294841c8937) (w 0x14c604180f10351 0xfca299c1470349 0x32c0bc44a5894a 0x14de0e284ba8a6b))) (q (q (w 0x106a29cc0f50241 0x1d405b441b8926 0x14f60ae83b48a77 0x14fe00a81df01bd) (w 0xc2c1e0852306ed 0x9d22a0c3f5067e 0x5540a64543860a 0x43408783e68a8b)) (q (w 0x138c15f84ee8a8f 0x152e14882de8a93 0x153627781bb09a9 0x10f22a7c4090929) (w 0x116421f455188f6 0x154e2008420887f 0x10aa202c405085d 0x101422a45558932)))) (q (q (q (w 0x7241fe8436880b 0x12841f94557881e 0x74416582dc8943 0x156616f8291051a) (w 0x156e16582c703a1 0x12ea2aec403082d 0x222afc4df06de 0x158e0498561812e)) (q (w 0x159616a82d709fa 0x11122b3c49d0839 0x11ec2514569891e 0x48c20bc3f3082e) (w 0x106620384188ad7 0x15be225856d8246 0x125a2b8c2c503a1 0xe405945738932))) (q (q (w 0x10d40e44575812a 0x3041fe840e8aef 0x12ec01b80b287fb 0x132400481c7012a) (w 0x184058440f89aa 0x103c2bdc0910af3 0xe841e7440f89aa 0x15fe01281aa8afb)) (q (w 0x222c0c099016d 0x24400445838072 0x1ec0594585812a 0xdc05b4587816e) (w 0x160e2c184de8b13 0xfc2c5c1c70975 0x2da2c6c4df0992 0x155420f458f807e))))) (q (q (q (q (w 0x16461d0838e8aab 0x110c227c499089d 0x13b22cac29d0b27 0x156c16d459787ea) (w 0x166e1d083ca8b33 0x111a2cec3f909d9 0x168617b859f8a5a 0x14122d1c20f0555)) (q (w 0x13aa2d2c50d0476 0xbda2d3c4e30476 0xb4c27145a98616 0x15942c184e10126) (w 0x974052805a8acb 0x100c23c4047808e 0x29624e846880b7 0x9760d980f50331))) (q (q (w 0x11f223cc48f0901 0x56c0e0449d893a 0x30c063818c8b57 0x16be0a281a68b5b) (w 0x107a2d8c1e7002d 0x11f22d9c47f0932 0xe0c2a7c3d90a9e 0x16d61f6813d0366)) (q (w 0x222dbc4890781 0x69a2dcc07300da 0x122a2ddc15502b6 0x16f61ea848b8ae6) (w 0x43408245bf8776 0x16142e0c1a70356 0xfea2e1c039007a 0x420683fb8926)))) (q (q (q (w 0x3de07980f70182 0x11fa2e2c1ad034d 0x16cc0b245c78932 0x170a2e4c3f10706) (w 0x126422f45c3828a 0x1ac004445f88fe 0x14a41e045cb80e2 0x1264209452982ce)) (q (w 0xaba2e7c42b0b9b 0x33c0b345d18132 0x101e20384308ba7 0xbe2218c39907b1) (w 0xf405a45d5819e 0x16de18585b68baf 0xf922ecc30b0781 0xb0c2b845db872e))) (q (q (w 0x15c62b182b28587 0xfa22eec2590761 0xa940d445df82b2 0x178e23d846e8bc3) (w 0x17961f5815f07c9 0xfac1f2815f0761 0x17a624c846a8bcf 0x92a2f5c39707cd)) (q (w 0x18400445ed84aa 0x123c23645ef80c6 0xe0419484818902 0xe04240832e8be3) (w 0x17362e6846a8903 0xfaa2f9c0cf02c5 0x104c09045f584b6 0x11fe23f85f787fe)))))) (q (q (q (q (q (w 0x12ea2fcc1210975 0xfb42ec45fb807e 0x17f619f83da8bb3 0xfb415a85490366) (w 0xac402985608bff 0xd9c26f45618556 0x180e27082d70c03 0x37c02a804f0a5d)) (q (w 0x160c1b582b301c6 0x137c119803f0aca 0x138416984e305ae 0x159401e82328acb) (w 0x159627082d709be 0x1592302c25105b5 0x138416b84df0462 0x18261da838e8c0f))) (q (q (w 0x5bc062824b07a2 0x38c06f804f02e2 0xacc303836f016e 0xb9c0fa81f7057e) (w 0xaec15e81d103b6 0x138c00a85630562 0x138416b84df05a6 0x13b20b7c6030aca)) (q (w 0xfac277456582fa 0xcb40d681b3067a 0x10ac23586078332 0x3d408f841307fe) (w 0x26425984d50abe 0x2dc041808f054e 0x138c16b80cb07e2 0x180c27384e105a6)))) (q (q (q (w 0x180e008816f03fa 0x182e1b7836b01c5 0x158c00480b700d6 0x137c0b7820f0c06) (w 0x138416984e305ae 0x138416b84df045e 0x4405b416f82de 0x9fc0e84603807a)) (q (w 0x183613b827303b2 0x24029822d04ed 0x1d411780b70056 0x7d40f7460f82de) (w 0x184e13b82730c23 0x24020824301ae 0x1d42b180b7004e 0x5bc26f82d509c6))) (q (q (w 0x76413a460f8c1e 0x94c16d46158506 0x18340e8861784a2 0x5740c7460d8c2a) (w 0x27c0a38175071e 0x93417386030176 0xc101820505ba 0xa1c06880db000a)) (q (w 0xa0c0e8821f050a 0x5413a827704a2 0x1866307801102de 0x138c30dc2a9016d) (w 0x186426f461d85aa 0x4400a82770c3a 0x183e0b7860f001a 0x186600a800d0466))))) (q (q (q (q (w 0x1184197822905f1 0x10541ff840108d6 0xb8c07a81250826 0x8dc274422987e2) (w 0x139c30fc35d0c3b 0x13ac26a82290c43 0x138c05b82410132 0x12ec30c84df05aa)) (q (w 0x36c06a827709ca 0x32c0068011002a 0xd6c19d461982de 0xd7429f80250186) (w 0x150c00482e90262 0x90c12081d104ea 0xafc12982bd05b2 0x2c405b85610566))) (q (q (w 0x904159435b8ac6 0x158416c85428a7f 0x1394311c5630162 0x139c06584bb0452) (w 0x14fc275807506b6 0xb5427186190ac6 0x9ca114c16f0c1e 0x7021adc2ad05b2)) (q (w 0x50415f80df0186 0x6ac0d485610c46 0x9401b822909aa 0x2ec1ad82430012) (w 0x1d42b180b70162 0x183c0b782d509c6 0x123c23042298c32 0x9dc11880b686b7)))) (q (q (q (w 0x5bc03a822909be 0x14be29780de8c1f 0x3d408f851f05ed 0x157c27484e70616) (w 0x161426a836106ce 0xa1427284ed0c1e 0x9dc13981d303ca 0x137c30c80cb07e2)) (q (w 0x147e0b780750452 0x3d408f85cf0335 0x5d409c836709ce 0xfc425d80df01d2) (w 0x135404184df0196 0x1d411486190b0a 0x8a426f836f02de 0x66e11484df06d6))) (q (q (w 0x5d4074836b01bd 0x2dc2c1803f00aa 0x5bc03a851f0336 0x66e11484df0c32) (w 0x742114c26905b5 0x6cc259451f857a 0x4400a82768c1f 0x188e12b81d08c33)) (q (w 0xaaa312c2e305f1 0xdbc0714627857a 0x18ae1b5819b0c53 0x18b600680150465) (w 0x18642b8462b8c56 0x18ac26f82d509c6 0xf42c1457182de 0x5413a458389be))))))) (q (q (q (q (q (q (w 0x137c30580110c57 0x8f413f84e305aa 0x18be2b8819b02de 0x137c1b5862d0c51) (w 0x30c01a46298336 0x4b41b6802f01c2 0xb0415e8563006e 0x77c07581fa825b)) (q (w 0xa0c09680e301ba 0x158400482bd03a2 0x138c121862f0336 0x5bc2b8862905aa) (w 0x6b41f484ee81bb 0xef40cb83970732 0x10241ff84890856 0x4f40b1841d083e))) (q (q (w 0xac4041809909aa 0x13b40e8817d057a 0xa1c14282830952 0x32c1f883ed04f2) (w 0x13ac317819b0992 0x18a416a84e30482 0x5413a816f0ae2 0x3760b780dd0022)) (q (w 0xe5c1cc83cb09d9 0x107e1b1861c825b 0xc1411680e309be 0x38e00a80dd0336) (w 0x5bc121806d04ed 0x182c26f457181c6 0x15c427182d50c17 0x2da2b8c0090336)))) (q (q (q (w 0xa8c16d46298126 0xa0c07182710c5f 0x37416a84e302de 0x9c2318c19b0c16) (w 0x82c0e8823d04fe 0x38c0b782d509c6 0x182c06e85710c62 0xc9c1bb45718336)) (q (w 0x11dc193c11f05ea 0x1024200841108ba 0xc2c2ec8489091a 0xa1425484ed02fa) (w 0x13a42738279050e 0xd841b3827509ca 0xfb4113836b0abe 0x13240b780cb07e2))) (q (q (w 0x15c400880e30336 0x5bc30d861881c7 0x15c4008800d01ba 0x38c26f82d509c6) (w 0x10a4234860681bb 0x5c2b140e387e2 0x85c10c822d02df 0x66e01580dd0442)) (q (w 0xac06e816f0431 0x15c613b84e082df 0x138c04f82d300a6 0x137c101816e8c0f) (w 0xaa413b84e105ae 0x85a0b7c02b0c0e 0x13a2305c02b045a 0x1494184811106f2))))) (q (q (q (q (w 0x12241dc81bd09ca 0x57c0f5827909da 0xb6c1428409072e 0x38c1f283eb0ac6) (w 0x137c10d82d709c2 0x5bc305821f045a 0x7f41f684e70336 0x12cc26a802b0106)) (q (w 0x137c16a84e282df 0x7420cdc2050412 0x9cc102c27f0506 0x85416b82a909c2) (w 0x13821dcc02b09be 0x83427182d30c1a 0x85a1dcc19b0772 0x182e1dc802b06de))) (q (q (w 0x57c09981110379 0x87c11083e507d6 0x3c407a84bb0c16 0xee427380dd02de) (w 0x5dc264416f89aa 0xcba306c17b02fa 0x11bc1e0812505de 0xffc20184890826)) (q (w 0x38c215842d0812 0xd8c25d80f50332 0x1394306823709d2 0x7ac13c84a909da) (w 0xb6c13b8287050a 0xb5c15484e10ac6 0xfc41f684df0436 0xac04181fd01ba)))) (q (q (q (w 0x87c0d983b909ce 0x80c11686068783 0x12cc26a802b0782 0x13a2116c16f09de) (w 0x11bc196833f06c2 0x3d40cc842d0806 0x8b410b860b0976 0x12cc0b784ef0366)) (q (w 0xac04181fd07e2 0x5be26a83b909ce 0xb72116c1e704ed 0x86410f83c18176) (w 0x181e1dc802b011e 0x86e01580990435 0xb4c27085b10b09 0x5bc10d809909c6))) (q (q (w 0x2dc06e83b90c0e 0x86e14781d082df 0x8bc0b743b984a2 0x17de2fb842a8b63) (w 0x63a303c35f0c39 0x5dc0e0860b8186 0x55c2ee814f07ca 0x3d426a81ab0352)) (q (w 0xf94277461b81e2 0x186c24083970732 0x2ec30384e505c6 0xec27384bb05ba) (w 0x24110819b09da 0x814143828509d6 0x90415482430546 0x37413b82750472)))))) (q (q (q (q (q (w 0x138c0b7802703fa 0x137c16b84e105aa 0x87c157419b8b62 0x90c13982050903) (w 0x66c00785630012 0xb54271816f004e 0x16c426f82d709c2 0x37400b856082df)) (q (w 0x2ac158419b82de 0x3d426a45b182de 0x66c2d882dc8c37 0x16c62c182328337) (w 0xbd2318c20504e9 0x33c18585d90a56 0xb8c25484ed02fa 0x9e414382850992))) (q (q (w 0xb6c0bc84e909ce 0xdac272836106ce 0x37402a824509d6 0x8cc01f84bb0b06) (w 0x137c0b782d309c2 0x9dc0cd84e305aa 0x66c27182d309c2 0x13bc30685408337)) (q (w 0xa1416584a909da 0x139c13c8205050e 0xd841b3827509d2 0x37426f836b09ca) (w 0xaf431842878336 0x66c14382d509c6 0xe6c0eb80f6850f 0xf5419582f9061a)))) (q (q (q (w 0x1254235846106ee 0x10241ff840108e6 0x48c2088413082a 0x13ac26482e3019e) (w 0xcfc02a824702f2 0x139427484e70566 0xd841b380430126 0x8cc2fd858306d6)) (q (w 0xb4c26f84e30a92 0xad414384e105ae 0x3741f883ed0336 0x5741d9404382de) (w 0x2207bc3cb07a2 0x6a40078055004a 0x26415980b7034e 0x66e0d681b309aa))) (q (q (w 0x2dc27082d70b05 0xa1e1528241048e 0x13840ee82d709bd 0x5bc15982730ac6) (w 0x22186c04303ea 0x4f412184d50afe 0x4e40bc84c909c2 0x1254204847d070a)) (q (w 0x4b426f83d905ae 0x2dc275800f0462 0xc3411c82a5050e 0x7440fa81f70336) (w 0xb0415d82bd0966 0x3741f682b50a92 0x66e271804302de 0xddc08f82ef0655))))) (q (q (q (q (w 0x11cc209846f050f 0x10b420483ff0806 0xcfc0cc84290856 0x3d41f883ed0366) (w 0xd540ab81bc85df 0xe841f283e9071e 0x139c17382ef09de 0xd841b384e509d2)) (q (w 0xa540f484d50966 0x26404784df0abe 0x92c16b80bd0ac2 0x94413481d109c2) (w 0xaac041805303ea 0x66c15882dd05b6 0x23e271804302de 0x10a0b7c2bb0a3d))) (q (q (w 0x66e16a84df0462 0x11dc179832506ed 0x1024200845d01c6 0x176407a8489091a) (w 0x13a427384d50616 0xd841b380830b0a 0x13b4306819b016e 0x9e414284b30952)) (q (w 0xb7416d80bb017a 0x79c0e980dd07da 0x13941b784bb0086 0x138416a84df06d6) (w 0x137a071c08f05a6 0x10c04782d50462 0x135417784b28337 0x161405184e909ce)))) (q (q (q (w 0x2d41b083670106 0x156c277819b016e 0x79c25d84e501c6 0x13841b7836b0c2a) (w 0x23c16a82d309be 0x69c26a40438086 0x28e13e83bc811f 0x38e09b80c30269)) (q (w 0x9c402782a30b61 0x744021822703b2 0x4d615e82050576 0x4de26a81390355) (w 0x10c02e85b50b92 0x7a617184e68337 0x2b416f426989ca 0x153c1c242ef8086))) (q (q (w 0xc361f6813d0366 0xcfc272835f09d1 0x6a408184e705c6 0xfb41ec83d5035a) (w 0x3c407f85f8864b 0x11f41c281390356 0xc9424a84090822 0xc961f8830d09aa)) (q (w 0x4b427683170c39 0x592192c3250732 0x4f40d981950aaa 0x69c01784d501e2) (w 0x31c0ad8155006a 0xf3c18d817b0316 0xe5c1cc812d09da 0x12cc021805d07e2)))))))) (q (q (q (q (q (q (q (w 0xf3c27640358992 0x17240ac815502fa 0x6b40d38139029e 0x11f4204849507b2) (w 0xd4186838109aa 0x10c02e83ed064a 0x13ac25484c90966 0x8e4151824105de)) (q (w 0xb0414b8549056a 0xaf410282bb03a2 0x16e404b807500da 0x10c09a84df00ce) (w 0x84c0f4819a806b 0x13b40be82b3005a 0xad4275812d01ee 0xafc15d82970a92))) (q (q (w 0x4b604b82c10966 0xf440e080c30315 0x5640a683b50352 0x84c1738395071a) (w 0x1394096853f005a 0xd413881f703be 0x19c26480970952 0x81403a85b900da)) (q (w 0xaec15f82bd03a2 0xb6a01ac0430582 0x16e4021412d840a 0xab4105812c826b) (w 0xaaa096c135006a 0xd409a812d0056 0x9ac01a82da825b 0x62a01ac12d0086)))) (q (q (q (w 0x159c239412d81da 0xf2a09ac37702ce 0xddc1ea8309072e 0x66e1f68473092a) (w 0xbdc0bd830907a1 0x102420e845d02ce 0x4d20f4c3f10336 0x7a4276817d0616)) (q (w 0x33c27484e7067e 0x13bc2af836106ce 0x7940ec84e50ab6 0x1741f883ed03a6) (w 0x19c25480750992 0x137c02182db056a 0x4d601a84e305aa 0x11cc20a8463064d))) (q (q (w 0x108c20484010806 0xc2c0b3841d0842 0x33c1f883ed02fa 0xbbe0aa818a83d3) (w 0xf2c1e7838f0636 0x13a40f484ed0742 0x74427382e709ca 0xdac1b0824d05a2)) (q (w 0x94c10f82110abe 0x2ec09a82710466 0x137c02e82db05be 0x1b416a85830b72) (w 0x19c25480750992 0x4d6021803509c6 0x9b410282070465 0x160c2dc84df026a))))) (q (q (q (q (w 0xd4271806d05aa 0x3bc18e40358086 0xb7209ac3cb079e 0x138c02182a70152) (w 0x81e01a84e105a6 0x5a407880f5026d 0x1024208841d023e 0xcfc0f484ed0336)) (q (w 0x139427482d9019e 0x157c1b583610166 0x139c02e83f1045e 0x13242f784a9041a) (w 0xb5c26f820f0b96 0xad4103804309c6 0xd427082d30a92 0xb4c2718207055e))) (q (q (w 0x13b209bc03509c2 0x139427483b903d2 0x157c1b5836105b6 0x834273820300ba) (w 0x172c26485ef0952 0x10c16b84df041e 0xb4c27181370546 0x8ca09bc03509c2)) (q (w 0x66e2b080130016 0x7a627184df0a92 0x4dc271819b09bd 0xd427082d705a6) (w 0x11d4143419b8086 0x10241ff841108d2 0x17fc07a8495092e 0xb0425983f107da)))) (q (q (q (w 0xb4c271836f0976 0xd427082d709be 0x5cc07d85aa840f 0x13540a381ab034e) (w 0x2f419f8079040e 0x139416f84e909ce 0x7d41b083670012 0x160c119801303b6)) (q (w 0x37402782a50496 0xb0402181e907a6 0x66c15d82bd03a2 0xb5c26f82d309c6) (w 0x37609b803509c2 0x158c05780130465 0x66c06e82b28337 0x138c16b84df0086))) (q (q (w 0x4dc01a84e105a6 0x10e07480de806b 0xf6a06ec52f02f1 0x10d209bc409092a) (w 0x60e4800107f6 0x66e1b6836905cd 0x7a61f0815f0769 0x5e2103c2370a11)) (q (w 0x51c0d5420d828e 0x8be2ab80c08423 0xa1e07a85f70331 0xf2a15dc25907c9) (w 0x57c0e0430d8636 0x7d40f6432587c2 0xc9e12d838c83db 0xf3a1cdc0bd0af5)))))) (q (q (q (q (q (w 0xaca1dcc3cb01de 0x51c1ca43ed8902 0xfcc24d83bc87f7 0x127a200c39907ff) (w 0xfcc14d8403889e 0xaac01582168813 0xe241d84411855e 0x88c1ac441d82b2)) (q (w 0xa6c09b844c86b3 0x108619f8328826f 0xa36148828d03a1 0x114a10dc28b0435) (w 0xa6c214c46f08f6 0x10b6100842b865e 0x121221ac1e504ed 0x113622a838108b2))) (q (q (w 0x8aa22ec147071d 0x1116222848f0876 0x722230c1030421 0x39c06f41c9886e) (w 0x118e24f83f2886f 0xfcc24b8499093d 0x2da1eac3d508d3 0x1164224446b8072)) (q (w 0x11be20384a68893 0x10f623d843d0455 0x10cc21344758946 0xfcc0b284a7084f) (w 0x9c4009827288ef 0x11f605e80b088f7 0xfca240c27905b5 0x7bc138447588ea)))) (q (q (q (w 0xa1409a448d88f6 0x125e14282da891f 0x5d424cc01101bd 0x31424c449b82e6) (w 0xb6a24cc17302ea 0x57c0d3449f8446 0x14ae18883ca8a3f 0x5d22a0c3a107c9)) (q (w 0x824313454f878e 0x155e075831c8aab 0xe341ca81590769 0x128e25183f28ac3) (w 0x11522b1c2850919 0x274159445588b2 0x11be23783f288b3 0x65a2bdc27f0919))) (q (q (w 0xb1c1f2419788de 0x16ae13c82de88df 0x100e1f984030539 0x9c22dac55b07c9) (w 0x8c05a45c983ca 0x3440bc45d98162 0x7a612d81e88bdf 0x112292c3f90a49)) (q (w 0x103406040458816 0xfce25383f28183 0x116a022c4330089 0x95420e440b8926) (w 0x9760e2825c881b 0xb6a20ec03f0b85 0x113c21c4433843e 0x124e00781ee88b7))))) (q (q (q (q (w 0x5e2253c055071d 0x129c12445c3801a 0xad416e44a7871a 0x17ee22784628bef) (w 0x10da204c2010811 0x10de0ba817300e2 0x3722ffc0290209 0x702306c005009e)) (q (w 0x14c2e04627821a 0x94c1934631800e 0xe3c12a8394864f 0x10f621e84528c67) (w 0x18d61f4811706ad 0x13c124446f88de 0x18e601281048c6f 0x170231dc2390721))) (q (q (w 0xaf424b463d828e 0x19060f582768c7f 0xa7222dc45b0535 0x1192321c48508aa) (w 0x754179829b08aa 0x178c22342f38402 0x75417182610652 0x2d2322c23b0402)) (q (w 0xd14117464780e2 0xa2c16d4347868e 0x18d631a83e48c93 0x8e4139464b8756) (w 0x183602a860c8c9b 0x193e0418139034d 0xa6a328c47908a1 0x3c13b444d889a)))) (q (q (q (w 0x195603382728ca7 0xaea238c3fd08e1 0x9c215dc5e704ae 0x195e14d81d30472) (w 0x9d4138804f0499 0xea61d4838e8cb3 0x196e0138221042d 0x9d2320c0770c81)) (q (w 0x77c138465d83a6 0x6ac0dc81048cbf 0xed429e84988cc3 0x198e0f582748933) (w 0x19960d48157029d 0x14c12546678356 0x1440ba46698562 0x19b60ea82608cd7))) (q (q (w 0x18c2337c0bb05bd 0x19c6125863180aa 0x19ce0e681df0cb1 0xac233ac34f0bcd) (w 0x1c0298677842e 0x5ca33cc4110496 0x78413a467b828e 0x19fe1a783e48cfb)) (q (w 0x5e40bb815502a1 0xa2414081d08d03 0x1a0e12d80f68503 0x1a160e6831701ed) (w 0xfaa334c6690555 0x53a343c34d0372 0x1a260d281a900a2 0xe02174c36505d1))))))) (q (q (q (q (q (q (w 0xb6a345c4a108f2 0x5140bc468d857e 0x1a460af83b28d1f 0xc54349c18507a1) (w 0x1a5e15a82da8d2b 0xc7618e80c50765 0x2c2336c23b0cd9 0x153c1c746998106)) (q (w 0x91e12383948a9f 0xfa2161c2c30a81 0x884155469b822e 0xb142a0469d8446) (w 0x90434e8280858b 0x1a860a381a68d3f 0xb12351c2010455 0x6a2162c2810d3e))) (q (q (w 0xd441f3469f8132 0x1a9e0a3849a8d4b 0xf2c0fb807504e9 0x1aae10186688d53) (w 0xeae0e683ab0269 0x179a325c64b03a1 0x1962356c1d10696 0xbd2357c1cd03b2)) (q (w 0x188a066c30f019a 0x115414f430f843e 0x1bc13946b1894a 0x91413946b3848a) (w 0x1ade0a581aa8d6b 0x93211fc23f055d 0x13c2e446b984a2 0x12120f2c1e504ea)))) (q (q (q (w 0x73c33a45c98892 0x1aee0e783568ceb 0x98235ec23b04c5 0x1ac05846bf8476) (w 0x16de29385b68d83 0x164e14d859304cd 0x1aaa0ccc4050331 0xaf43344405857a)) (q (w 0x1ab2355c21b050a 0xeb41e746ad8ab6 0xb74147855a8d87 0x109c0b346c585be) (w 0x1b2612c83b28d8f 0xd1e1cf839d068d 0xa72040c0670101 0x13c004439f810e))) (q (q (w 0x79c13a46cb8022 0x1b3e01480088d9b 0x742368c1030355 0xe32164c2cd0592) (w 0x2da369c25904a2 0x92236ac09300c2 0x8ec2ca46d784a2 0x2ec05945958d7e)) (q (w 0x94431b46d9811a 0x754222866c8c6f 0x44408983ea888b 0x50c1d2838e8db7) (w 0x6a402881a48dbb 0x1b8620c81208dbf 0x4d2341c6830795 0xe0218ec0f7063a))))) (q (q (q (q (w 0x59a22fc2f908be 0xe5c0bd83810b66 0x9d22d9c3cb07a2 0x119a365c2710d96) (w 0x1b431444678ada 0x18a60ab81c08adb 0x5c40d546e38222 0x1b9e35c82748dcb)) (q (w 0x532374c04d0011 0x1bae1ca838d02b2 0xe52376c2410729 0x566120838d02b2) (w 0x9040ac814d0729 0x8b412882748ddf 0xf432346f183ce 0x17362e6832c8c8f))) (q (q (w 0x742379c06d0161 0x4f41c246f583be 0x1bde1548232827b 0x9d237cc5c70709) (w 0xb9a37dc1f903ee 0x1a4237ec35f06ba 0x3c308469187c2 0x197237fc27704e6)) (q (w 0xe841c6465d84f2 0x198633081a68e03 0x1c0e12582530561 0x1c4374445988b2) (w 0xf5a382c17702e6 0x32c08f43d78916 0x1c1e1aa83ea8917 0x1c2607a82e30655)))) (q (q (q (w 0x7c2385c1f703e1 0x6740a641f183ea 0xf9c10f81570676 0xcea0a6c34b07ca) (w 0xf941f382a3033a 0x17861f185e08e1b 0x17841f4819f0561 0x15143868333066a)) (q (w 0xa040fc84a7079a 0xe3402a814d03a2 0x53636983a1071e 0x3241a681b907cd) (w 0xf3c1dc854502aa 0xe3c1c68055029a 0x105c08f414d8742 0xcce15e82b0823f))) (q (q (w 0x15aa19ac58b0991 0x8241994417819e 0xcce2f984ba8413 0x2d22b5c08d0161) (w 0x15e22c5c0630076 0xdb407045798126 0x8dc26e40e18266 0x178604a81a889bb)) (q (w 0xa9615282530499 0x17ce1f3825b0761 0x102c172470d87d6 0xfbc1eb83ba85cb) (w 0x102e07c80c887af 0xf5a387c23709bd 0x14f21ebc33f0616 0x13ac388c38f0c66)))))) (q (q (q (q (q (w 0x1c5601d80088e27 0x2e425d81330bb2 0x13540df8149038a 0x6fe032820d02f2) (w 0x1940bc819f08f9 0xd8c25d81c509aa 0x13ac1cc83d709d2 0x6b427283d3037e)) (q (w 0x324088810d09da 0x176605e80b4837f 0x13a41b180df001a 0x1c44275839907ae) (w 0x60c03281bf02d6 0xb9c27283d302f6 0x13b40ad81ad0646 0x2e42c5840e837f))) (q (q (w 0x13242d681c30382 0x56c1e981bf066a 0x6fe05e858a8173 0x6fc070841f0b19) (w 0xcd4064810d0222 0x56c05c81870312 0xd8c30e855e8173 0xcd41ebc11b01c3)) (q (w 0x18404880b68b1b 0xe6415c85be8b5b 0xcfc18584e30966 0x13a404c808d09d6) (w 0xfbc1b181a70e22 0xb9c27283d302f6 0x16fe27680b90646 0xeec185836309d1)))) (q (q (q (w 0xb8c1c1849d0912 0x4e40a484eb0732 0x13b4272817b07de 0x12ec0bc858d030e) (w 0x2e42d784d5038a 0x5e205cc58d00ca 0x19405c85af80a2 0xdc38a40b98b1a)) (q (w 0x1c5e03281788e2b 0x190a38cc06508f9 0x138c25983850572 0x83404c808d09d6) (w 0xa7a321c08307e2 0x80415c83830ca2 0x138c259839905c6 0x83404c808d09d6))) (q (q (w 0x1c5425d81c509aa 0x1c6e04183f10b06 0x176238ec07d0169 0x1c5c09c87190e36) (w 0x61c03284ed0172 0x1c4205cc4e50b1a 0x13ac1db83d302d6 0x55438847178732)) (q (w 0xe642758717031a 0x3a419182e707a6 0x135238bc3b70172 0x6340e181550b7e) (w 0x2e407483350992 0x8ec22f45bf876e 0x2f416e445f83aa 0x1c6e1f8844d056a))))) (q (q (q (q (w 0x9dc30c86110ca9 0x117c270871b0472 0x89c06584e505c6 0x1941db87130402) (w 0x1c5c05c85bf02d6 0xede1e9832305ce 0x175c22fc03f01bd 0x3422f4611816a)) (q (w 0x137c05e861088bf 0x16fc0748065076e 0x35425d43b78172 0x25c26a8009038a) (w 0x19436a80b70132 0x1c5405e85788c23 0x138c308800d01be 0x2e407485bf076e))) (q (q (w 0x13b40c3858c8173 0x25400440b98172 0x5540ad808e876f 0x23e264818d0386) (w 0x13540d5810d034d 0x35c06484bb038a 0x3a4047817f02d6 0x3640e1840e811f)) (q (w 0x13520c6c3350992 0x36c25d8585038a 0x161426a440f81ae 0xcd426480d90386) (w 0x2f40c640d9881e 0x61c047418d8172 0x23e05c80d9031a 0x12ea0c6c53709a9)))) (q (q (q (w 0x1382207c1c506da 0x190c37d84e30476 0xd7c05883210132 0xe640bc8139060e) (w 0x14de276820d09d6 0x14dc00785850161 0x61c0c1820d05d6 0x2e404780bd0646)) (q (w 0xcd41cd8714811f 0x1b02047c4d5011e 0x23a29bc17900a2 0xcd2047c0b9081e) (w 0x194030840f8e2a 0xdb419a4061811e 0x2f403080b500ca 0x16140d540618172))) (q (q (w 0x15c2047c16b001a 0x138c00782390476 0x13ac04c85850c86 0x11f40bc8139041a) (w 0x13b410684eb0732 0x3f42ec808f030e 0x5fc064806109ce 0x71426a83350306)) (q (w 0x754270408f8976 0xda427340b989ca 0x23e047806108fb 0x23c03283690669) (w 0x692030c06109ce 0x17cc343408f82b6 0x6940a381b9069a 0x135406480fd0372))))))))) (q (q (q (q (q (q (q (q (w 0x7140bf81870306 0x13bc1b484bb066a 0x94c124417f80c2 0xfb401f82168ae3) (w 0x4bc19a45798566 0xec22dfc1450b5a 0x151c08785f38bea 0x53c0c381830192)) (q (w 0x13bc0d481a70b7e 0xdac27245bf80c2 0xeec100830b09be 0x127422a84890542) (w 0xd441c284e9090a 0x96c27083eb0476 0x10341d885dd0caa 0x13ac1f883ef072e))) (q (q (w 0x1fa1c2c4ed0272 0x11c1aa80bd051a 0x3241c283e907ce 0x5ec0a781870306) (w 0x5fc273806109de 0x11e03184e30106 0x414111836306ad 0x1fe2a383e907ce)) (q (w 0x43c1ab83630209 0x1fc0e7825b07d6 0x6242058334870b 0x1fc1c283b1030e) (w 0x2640488047034a 0x13bc2df8585012a 0x1fa023c17f00c2 0x5740d381a5012a)))) (q (q (q (w 0x184277804702aa 0x60c2c6404782fe 0x18427781b90192 0x22023c04702b6) (w 0x3fc2d680b700c6 0x9405b4061825e 0xcd4032863d00ff 0x1c542c3406180c2)) (q (w 0x18435b8211066a 0x922030c04702fe 0xfec319807d04ea 0x5400682e7016a) (w 0xcd40a3820d01b2 0x2640488063037e 0x5fc02380610b0a 0x18634d83e4808f))) (q (q (w 0x714070c0e10975 0x11e02384d502ff 0x60e0d580fd0c61 0x2da0c3c2370a29) (w 0x55404741bf8076 0x3b40748132811f 0xebe2f983ae870b 0x1b2a205c6410dfd)) (q (w 0x5e400a800d0e3a 0xa404881a30012 0x90404f440d80ca 0x161e142818e893b) (w 0x5e406b836f03dd 0x9dc13981f500a2 0x16b603a800900a6 0x5e42d6830501b9))))) (q (q (q (q (w 0x24029827700a2 0x35c020430580ea 0x10d422f45ad8dfe 0x37222fc0e90b5a) (w 0xe3a2d6c07501b2 0x17ce0ae85bf8336 0x166c16845f58b0e 0x17cc0c74611892e)) (q (w 0x73437d824d0c22 0x11c13a81ef0396 0x184c074808b000e 0x1d40b585ad01ae) (w 0x9322f9c305012e 0x184c2f982510bea 0xc1404b8007008e 0x16b406b80e900ea))) (q (q (w 0x5ac2d6836f02d6 0x123c37d83ca81af 0x184c1c4818f0b0e 0xe141b6836306de) (w 0x5e43408155031a 0x1c011802901ae 0x35e03a8047060a 0x1bfc02a813102f1)) (q (w 0x1d401b8009007e 0x6341b680d70a76 0x3540aa8178807f 0x35e023818d031e) (w 0xec0998369020d 0x30c07680e9031a 0x1d406b41078006 0xe3206bc03f020e)))) (q (q (q (w 0x27a083c273078e 0x66c08382410176 0xec34080b7016a 0x1406b818d01aa) (w 0xfe03a803f0006 0xfc26a81c30991 0x35e04886f2807f 0x41e30c80150dcd)) (q (w 0x70e15983ed042d 0x15b20dfc073037d 0x6fc00482430af2 0x6fe08080ff0132) (w 0xc1614d81d30879 0x2d405980730b09 0x6a206bc0d70e2a 0x1540d543858156))) (q (q (w 0x541428274887b 0x63c04a80910012 0x3a40b5808f0356 0xcd403a8047007e) (w 0x185c126408f87ae 0x1d401f868f041a 0x179a2b6c3d7066a 0xdac1b282b10cb6)) (q (w 0x63c06181c1057e 0x6e417f80f68af3 0x61414280c904ea 0x67c0aa820d0af2) (w 0xbfe19a804702f2 0x3dc11881f70925 0xa1406482750372 0x5e40aa820d030a)))))) (q (q (q (q (q (w 0x8841024231866a 0xac42f382db0927 0x63c06181c1057e 0x83405d82ff0462) (w 0x11c0bc819f02aa 0x2c42b6823d066a 0x1d40bc819f016e 0x8c61eb8335007e)) (q (w 0xd7c17fc61d0b05 0x3c004803903de 0x8c4139827703ea 0xfc347819f016e) (w 0xf5c19a807502f2 0x3c373840a8463 0xe12205c009007a 0xe1601f808f0462))) (q (q (w 0x2c404a80990815 0x23c347820d070a 0xfc1eb833500ea 0x1a3c1528228870b) (w 0x8a619a8075041a 0xe6415c85bd0779 0x12cc27584ed09de 0x1872152c3ef09c6)) (q (w 0xa9419e839986f2 0xfa407680ef09be 0x9e416c85870bba 0x7ac11482730ac6) (w 0x2400b81e703c2 0x14ec36c80950132 0x8340bd8385016a 0x5e40aa803f0d1e)))) (q (q (q (w 0xf5c19a8075008e 0x2200bc08f0462 0x5e2047c025001e 0x2540d180090c32) (w 0x1d413b808f0a76 0x1a3c22f80b683cf 0x79c00280070122 0x16ec06441e780ea)) (q (w 0xcd40a281830453 0x1d4048868f01d2 0xf5c19a801703ce 0x11c2c34183807e) (w 0x41410482048463 0x9340aa82310186 0x34128820d02f2 0x94047800904ea))) (q (q (w 0x5c0f38075016e 0x60c01f83d7066a 0x41419c838e811f 0x11c0c780c702ba) (w 0x32407e82e68413 0x93410481810a9e 0x3a400a827504a2 0x68c004817901b6)) (q (w 0x60c04780950132 0xcd403a801703ce 0x2da00bc3d7007e 0x10405b403f8dd2) (w 0xfc422d822a811f 0x68e1d083e68307 0x79e19a858b0951 0x692104c22306ad))))) (q (q (q (q (w 0x2540594231836a 0x4bc0d542a58012 0x2c21c2c09106af 0x2404883850dd2) (w 0xef60f38335006e 0xa921ebc0910165 0xef41eb83bd03ce 0xcd438a80b283cf)) (q (w 0x15a42d58264854b 0x8041dec29f08a2 0xdbc27284cb03aa 0x139c02e83f106da) (w 0x26426780b506d2 0xcd404180d7099a 0x17dc1de440b8bee 0x157c272820103aa))) (q (q (w 0x17c08d83f106da 0x138404c84e303ce 0xcd4041840b01ae 0xa9419a871508fa) (w 0x79e1cb863a81af 0x1424152c23709e5 0xf5e1eb80d6877b 0xfc60e581cd05a1)) (q (w 0xcd41eb838501ad 0xe1402680b0870b 0xfa206bc0d70122 0x155a104c3e70412) (w 0xe161e683cf03f2 0xde21ebc30b06ed 0xd7c18f440b862e 0x80414f445b86f2)))) (q (q (q (w 0x196400281ee88bf 0x7e4190454f849a 0x302190c3c901de 0x21c35840c18836) (w 0x1ac29b41c5838a 0x14de34182da8837 0xab615e820b0559 0xaf613881f70919)) (q (w 0x5dc0b9804d02a1 0x1af42e483868aaf 0x161429d456d8476 0x162e08d855e8af3) (w 0x1a422d5c26b0c6d 0xfd421845ad84b6 0x16f61fb85fc8863 0x19b22e4c2d30d79))) (q (q (w 0xfe41eb45f385aa 0x10061fa840087af 0x164a216c2d50859 0x1f42c3459385a6) (w 0x161e14586aa80fb 0x1afa179c2d705e5 0xa2435745f585a6 0x102616a84088bef)) (q (w 0x11122cac2d30b29 0xb5c322444585ae 0xac153821885af 0x17f63198608854f) (w 0xbd2304c00b0ca5 0x75417b461185c6 0x18660ab81748c2f 0x37a31bc0550c25))))))) (q (q (q (q (q (q (w 0x9d20a8c151000a 0x2c0bb463b83de 0x22604486c08c83 0x190e035866b0d81) (w 0x22322c301071d 0x2da329c70501aa 0x1ac09481270b5e 0x16be03580b68253)) (q (w 0xcba32ac2010541 0x5c0ba465b8402 0x19b602581a68cd7 0x1c422ffc5ff034d) (w 0xebc3524681828e 0xb3410243af86a2 0x1a9c073867a8d07 0x1a4601981188d0f))) (q (q (w 0x1a6e099816b0349 0xeca352c1410191 0x86c16d425584aa 0xc7612d831c8d4f) (w 0xe32355c0530729 0x90423d46af8482 0x6a40db86a48d63 0xba419d46bd8356)) (q (w 0x19ec008817485d3 0x1a940ba46bf828e 0x188a008c01101a2 0x7d6139827703ea) (w 0xec2311c27d0b91 0xec6104870d0d76 0xeca320c00d0c81 0x6aa1d9c1470282)))) (q (q (q (w 0x171c1c1404b8096 0xbce11d82f28d77 0x1a92360c06f02e9 0x1b2e0ba817701a6) (w 0x10c61fa84690861 0x125414e81e707b1 0x79e252852708aa 0xf42234c07702ed)) (q (w 0x14a236ac3cd0d92 0x14a60be827d00be 0x6060c081850191 0x117236cc1b5034d) (w 0x18c41c8451f8a3e 0x3d42e685388dd3 0xf7c1bc453982fe 0x5fc0e384c68b9b))) (q (q (w 0x42608486908de7 0xaba348c0cf023d 0x1bfe12083ed03ea 0x1c460fb81f90a31) (w 0x134004820f0579 0x1ac428c839105fa 0x744187825b064e 0xfb437f853f0e22)) (q (w 0xb6a187c241055e 0xfdc251453f859e 0x5fc0cb46b182fe 0x1c4607e8532832f) (w 0x4f212cc2590a79 0x51c1c8413d8476 0x66c19c81048723 0x14f605e854a8673))))) (q (q (q (q (w 0xa7a305c0c70c15 0x30409f41998332 0x4fe18883cc8183 0x1c5e1ca86330491) (w 0x101238dc3630a05 0x8dc2784405839e 0x1c7e1a7821a8e3b 0xfa22efc1570bbd)) (q (w 0x5fc09047218742 0x86c16f472381ea 0x2ec166c2dd059a 0xd9417583068e4b) (w 0x65607a81948e4f 0x1ca60ae815b07cd 0xd22395c2e3070d 0x7f4119434988e2))) (q (q (w 0x55c0ad817288e3 0x91e0a4824682af 0x19e22acc0bd0ab1 0x177416d46058c0a) (w 0x32c02e81768bbb 0x1c761b7871c8e5b 0x189e0d386270355 0x17521c8c2390721)) (q (w 0xc6c1e845d583aa 0x6a408b86288637 0x96e12d83b28e5f 0x12a21d9c5ad079d) (w 0xe8425345658aca 0x17fe2ff81a48e63 0xbda399c61d09bd 0xbde0ea80cf08ce)))) (q (q (q (w 0x17120cbc139032d 0xc441e844678272 0x32435286d88623 0xb9c06d80088b8b) (w 0x185e06786168db3 0x184239ac10b0191 0x57c1c74611819e 0x13ec11b85168e6f)) (q (w 0x145e0ab855689f7 0x158239cc00b0419 0x16ac1c6473b8da6 0x7b239ec3a10afa) (w 0x37a39fc01304da 0x1d0e0bb8741802a 0x54624d81510aad 0x27a1eac33f07a9))) (q (q (w 0x36c38245578006 0x25c37f47458012 0xe2e1c583068e8f 0x2c405a8023013d) (w 0xa9e10f82a6813f 0xcd2335c0750cd5 0x134336458b8b16 0x147e0a0851e8cdb)) (q (w 0x11ba143c17f050d 0x56c30c446f858e 0xebe06383ae8c33 0x1ba20ccc17f0331) (w 0x71c20b46e98296 0x11d616a8474882f 0x65216ac2d508bd 0xe9c237419582fe)))))) (q (q (q (q (q (w 0xb4e169856c874f 0xdc222fc02708b1 0x73c33b446f8466 0x15b60e1824b04a6) (w 0x2ac04c81070af1 0x3c373410780ea 0x190400446778c12 0x2c405a80230c86)) (q (w 0x1c22f464380ea 0x1d262ae87228dcf 0xb8c195811d05e9 0x1d360d982868e97) (w 0x1474052874b0a4d 0x147619f83d708e6 0x14723a5c2e305a5 0xd9c10a451d8616))) (q (q (w 0x754282421585d2 0x14123a7c2650b92 0x149225bc4b7010e 0x221ebc3d70a46) (w 0xdc2bc4523828a 0x5140bb865301aa 0x149603a866b002e 0x8c002849d0c11)) (q (w 0xc0c12c8392893b 0x106c359814904ee 0x8c24e8009048a 0x8e03a80b1016a) (w 0x7ac190838b02f1 0x24304866301b6 0x224058808b016a 0x742044c0750c86)))) (q (q (q (w 0x22401142598cbe 0x1d40bb40238c86 0xc601882248113 0xe5c1f5833d07ad) (w 0xc860a286c08607 0x8321c5c0170c85 0xdc21c9c1470a5e 0x3721ebc213041e)) (q (w 0xac220dc14500de 0xb422e871707c2 0x11840d381ab05ce 0x6a40dc85c487c3) (w 0xf860a383e088c3 0x171224ec2e909cd 0xf82230c46101f6 0x148c0d343e1800e))) (q (q (w 0x494178822a8a5f 0x1bc3474125865e 0xbc60a281aa80df 0x139c271865509bd) (w 0x18260ea84f88b8b 0x9340e682510c75 0x190e11d872a8c77 0x172413286090a19)) (q (w 0x184e31d86128c13 0xe5231dc5830a75 0x139a32ac1490c1a 0x1c22c465f86ba) (w 0x198e34f852f005a 0x84e003821308b1 0x85a360c0250a75 0x137a10bc5890b1e))))) (q (q (q (q (w 0x1c2427545898172 0x1c2627384e509aa 0x15a028c0510d55 0x1a7a02bc1450c62) (w 0xfa2355c6630d82 0x1a0435f43038606 0x1b0606880c88d03 0x14378824d0459)) (q (w 0x19de0028676845b 0x72e0e5834b0b69 0x15821a5c09708d5 0x16ae142827f0b56) (w 0x5260a482450729 0x19822dac36705cd 0x17b431a4661828a 0x1c04e84588c6b))) (q (q (w 0x1bc638182b288b3 0x8fa155c20b0555 0x9c00440938126 0xc943228156847f) (w 0x8440d380fb0382 0xd941b681470c7a 0xaac208463d8132 0x51c04a857e8557)) (q (w 0x83c22c45798af2 0x1c0e0ec855a8aff 0xfc209ac31d0269 0x1ee05f807b0afa) (w 0x1ab410282410aa9 0x1b435a40bf84fe 0xc7603185d680db 0x14622aac36b05cd)))) (q (q (q (w 0xbbc1c745198dea 0xb72356c3cf0772 0x159426446b582de 0x3c00582748deb) (w 0xfd41fb85148e57 0x9d439581ee87eb 0x17ea28ac0750a76 0x6cc0cc45fb806a)) (q (w 0x8040ccc035010e 0xb540c985bc8ea3 0x178c22a8495065a 0x5fc35884a50a4e) (w 0x64e01a833f07ee 0xd40bf819703cd 0x12cc07a8750832f 0x137c15a84e309ce))) (q (q (w 0x19bc27783630976 0xd434841e786ba 0x1a4618c8692865b 0x13a427382010325) (w 0x64e15a81e709be 0xfc428a855703dd 0x220f7c07504ea 0x2d4058872b0116)) (q (w 0x22e03a81ef0176 0x65a0c9c19309c5 0x13a20cbc1b3010e 0x65c259451583ce) (w 0x79c1fa82b50aaf 0x33617280cc8d27 0x132427283470aee 0xf641a2839d06ca)))))))) (q (q (q (q (q (q (q (w 0xc8c1bd82b507b6 0x12841ad84630ae6 0x1bd2172c03502fe 0xff2040c17b0102) (w 0x93c0e48577019a 0x8d404085b70776 0x13241b284e50616 0xdec17281af0362)) (q (w 0x12240c984df0646 0xfd4250835b0a4e 0x2ec28a817f03ce 0x22a040c0350d26) (w 0x1b405d80810046 0x61c34981e70322 0x8e27181e709be 0xad40cb87250965))) (q (q (w 0xfdc27440238046 0x8e0f380230103 0x22e1e582fd0719 0x13ec01181e70779) (w 0x165c2ab402383ce 0x8c15a84e3050a 0x8e27780230d06 0x5fc204839f0971)) (q (w 0x1d437540cd806a 0x332036c06d04e6 0xd40bf8463089e 0x61e11c84e3019b) (w 0xad41af82e700da 0x8c167819109be 0x61e0c382588327 0x1b411c80cd040d)))) (q (q (q (w 0x64426f818705ce 0xb1c16582b50326 0x492066c023059e 0x15442f180f50402) (w 0x115c22984e70832 0x5fc27284b3073e 0x1b2092c0350976 0xd7c17381250472)) (q (w 0x64416782b506c6 0x61e2ce84e880db 0x33426f84e300da 0x146c2d4406d8046) (w 0x13241cf80cf0472 0x139427684b309d2 0xd6c231844f006a 0x33601a817f0942))) (q (q (w 0x9cc11c839f0965 0x113c1ae80cd00ea 0xad41b484bb08c6 0xd4036836502fe) (w 0x3341ae8186819b 0xb3c01140cd80da 0xd7410340cd819a 0x1b603680cd09e6)) (q (w 0x1ab2066c0770cf9 0x1b1403d838f02da 0x156c18986fb05ce 0x6461d083cb0afa) (w 0x1ca20c9c02300da 0x1d40a6818b0662 0x1ee37d86c500f6 0xe841dc83cb0ab6))))) (q (q (q (q (w 0x8c03681930afa 0x536141855a80db 0x139a011c06d0046 0x1b619a84df0812) (w 0x10220c9c59709dd 0x63611c8363031a 0x135c26d835f091a 0x12620cbc193056a)) (q (w 0x1b40d7c45d028e 0x1234173823906c6 0x65c0c982b506be 0xc9a036c02307e2) (w 0x1582036c06d0dfa 0x136c1af82e7031a 0x6360c982b509ae 0x118c22786990539))) (q (q (w 0xd8c11c81af066a 0xd7c17385610b56 0x1b412b82d9031a 0xd40c98023056a) (w 0x6362bc800880db 0x1352036c06d0e65 0x94c2bd41978046 0x8343158392835f)) (q (w 0xd7439941b180ea 0x1b6271806d0393 0xd426f86a309cd 0x74c11ac55103cf) (w 0x2a414e827508a6 0x1ab41c486270106 0x1b7411c8285017a 0xd8c27181b1006a)))) (q (q (q (w 0xb7c01182b509aa 0xa141af856305ce 0x93e399806d07e2 0x105c264425986ba) (w 0xb96040803509ca 0x13ba0d8c1b103dd 0xda425d81b105ca 0xd942b1824504b2)) (q (w 0xfc40368285049e 0x9d411c830480db 0x19ba0d8c03504e6 0x13ba036c06d0d06) (w 0xd7426e40818102 0x195c0f341ef89ae 0x108c212855108aa 0x33c0d8805d02ce))) (q (q (w 0xd427384e50402 0x137c271853d0aca 0xd7c0a6855b0976 0x1b415a8363066a) (w 0x72426f861d0992 0x96601a8402849f 0x1b412782850321 0xf2c1dc807a85cb)) (q (w 0xe84142855b0afa 0x1ee036824f05ca 0x1a8429980cd0d9d 0x11740f4855b029a) (w 0xbec0fd41498292 0xb9c2ad814d03be 0x65c03d806d0292 0x1a8401485328293)))))) (q (q (q (q (q (w 0x8c0f78148832f 0x1acc066818c8047 0x8c036855b029a 0x1aa42ad402380f6) (w 0x8c03d83a1029a 0x6bc2a7402380da 0x98203dc023091a 0xd414f40cd806a)) (q (w 0x63601a829c8293 0x9920d7c0350535 0xd413341ef806a 0x98601a8262849f) (w 0x8aa131c0350541 0xd409b422b806a 0x99601a8400826f 0x149a133c03508ed))) (q (q (w 0xd41ff429b806a 0xa7e01a83f2853b 0x118a150c0350941 0xd425242e5806a) (w 0xbf601a84a285f7 0x10aa182c0350899 0xd40e24323806a 0xcc601a839e838b)) (q (w 0x10c21a2c0350d15 0xd408f4347806a 0xe2601a8416823f 0x16da1cec0350a39) (w 0xd41ea439f806a 0xef601a874e8777 0x18221eac0350b89 0x8041154035806a)))) (q (q (q (w 0x5bc03d43d983aa 0xa1e043828680f7 0xfce16d871f06f1 0xfd62a0834f03a1) (w 0xe321fec44903dd 0x26415843ff8dfa 0x3b41bc82210803 0x5542a2821b0316)) (q (w 0x3321e4c2930792 0x139406785890b42 0xf3418484e10992 0xd8414282790792) (w 0x100e05d84b28793 0x112c20381950366 0x139c26a82dd019a 0x117427084ef0b12))) (q (q (w 0xd741b184bb0792 0x4e402a835f06c2 0x8e437e838f094e 0xfd4142827907fe) (w 0xae40cc43c9851e 0xffe2a8822a8333 0x14e2204c1ef088e 0x15bc0f744178402)) (q (w 0x10961f7805f019e 0x20c04c825d09a9 0x15440f384e30562 0x139c2258447080e) (w 0x80407a819884bb 0x1a741fd84e309aa 0x33402f82390992 0x139c110825d03de))))) (q (q (q (q (w 0x173c0ca419989be 0x135409c81b30e46 0x10942648687086e 0x1624259819906f2) (w 0x139427082e709ce 0xb7405d827909de 0xd8c25d821b0952 0xa4c142835f06c2)) (q (w 0xf1c1e1828f07ea 0x192416d835d0792 0x10fc0f3419989d6 0x75430b846504bb) (w 0xf4409683788793 0x137c26483c90612 0x97612e84e2825b 0x12cc26a81b30329))) (q (q (w 0x10bc0cac4ef09ce 0x1c5c1fd813904ba 0x2f409686550492 0x75425d82df09c6) (w 0xe9427084e509be 0x13ac0cc8327094e 0xd8c19381d1093e 0xd841ae86fd06be)) (q (w 0x4b60cc82c909d6 0x664096866f07e1 0x1a1c09c8194825b 0x11042648407086e) (w 0xf1c1bc81e7084a 0x129c25d81d50786 0xd7437e836309be 0x9e427084e306c2)))) (q (q (q (w 0xa4c254835f09ca 0x13ac145828f0592 0x664096821b0446 0x4b41b0806c825b) (w 0xde2036c4eb0332 0x4b606180ed06b2 0x1c40cac1f303f5 0x3c0fd41b380ea)) (q (w 0x139c3a684d483e7 0x2642a482238966 0xa5c0f980b70106 0x243a3819483e7) (w 0x62c12381b303e6 0xd8c25d812d0a7a 0xd841ae86fd06be 0xc5c1e583d1074a))) (q (q (w 0x1b4160816f051e 0x129a036c19909d6 0xe8416382bf0dfa 0xf2c18b855a825b) (w 0x4b61d0812d050a 0x1b20cac6c70895 0x6662758199025a 0xb6a0f9c1d50849)) (q (w 0x2c33b42478766 0x62e0ae818a8017 0xc1a12ec2370a25 0x7b618a869503da) (w 0xc2160c0770d99 0x1b94099403186a6 0x1b4207fc0ff013a 0x8d422942c9812a))))))) (q (q (q (q (q (w 0x15a424080cc846b 0xc1e15a822b0876 0xc1a1a9c0bb0ad5 0x8040c181d50402) (w 0x804310418383aa 0xd6609c82d2860f 0x3721d2c3670391 0x1afc08340dd8b86)) (q (w 0xece2e484e2820f 0x70a025c1450095 0x60a1e4c09b009e 0xdb427243f58476) (w 0x10ae0cd8394880f 0x137c11d818308f9 0xcd4272836f085f 0xae4201443189c6))) (q (q (w 0xcd41b68430887f 0xdbc1e4443189d6 0x10ac21881ab0202 0x13c0268091000e) (w 0x5fc26a806b066a 0x70405382b08203 0x51c17383e10e2e 0x116427143c98d42)) (q (w 0x1c4004825f07ea 0x16341d284e70202 0xf86275817f09aa 0xf84215c60709c9) (w 0x24013858307c3 0x1c42c282110202 0x10c60bf84d50b1a 0x11061af836b0e65)))) (q (q (q (w 0x9e413e824709d9 0x110427282e305a6 0x17412f845909c6 0x19425481010012) (w 0x13ac0d483a509ce 0x6ac0b681390422 0x13542c680710b0a 0x9e4123444d82fe)) (q (w 0x97c2bf84e305a6 0x6a4080800900ba 0x5b409c821109d6 0x135403885850356) (w 0x104222bc58d02fe 0x9e41dc85ed0b5a 0x138c105840904be 0x115c26f858907ea))) (q (q (w 0x404004805d04be 0xb8c22681fd0352 0x161410884eb09ca 0x16341d284e700e2) (w 0xaaa204c17f09aa 0x83c10582bf0c0a 0xb4c05d84e30382 0xb8c20484ed04fa)) (q (w 0x2402e825f09ca 0x139c03284a90202 0x84427581a9074a 0x2cc0d581410272) (w 0x163403885850862 0x1134061817f09aa 0xafc31a82aa85a7 0xb4a204c0bb0382))))) (q (q (q (q (w 0xd7c39942d38882 0xcbc08e82f8889b 0x10e421d85e906b6 0x13942c482e30456) (w 0x139c12f84df089a 0x12ec10884eb074a 0x1af423086e30266 0x45401781fd02e2)) (q (w 0x6a40d582d30d4a 0x5fc26a85850862 0x4042c680710012 0x8ec21f8136823b) (w 0x15fc27484e3067e 0xbc0fe811d06c2 0x118435284ef022a 0x6b421880b305a6))) (q (q (w 0x8440d581a909d6 0x242c2825f07de 0xe94273810100e2 0xbe0bf84d50b1a) (w 0x456173851f0791 0x12541c3846707b5 0x10fc23680a508f2 0x13541f7833f0656)) (q (w 0xe5c1dc40a582fe 0x17241c084ed04f2 0x1742b484790c46 0x13bc23080650952) (w 0x1164271823b014a 0x45427584e505c6 0x97c01680fb06d6 0x94059836109d2)))) (q (q (q (w 0xe94273802f01e2 0x1c42c281010012 0x4760bf84d50b1a 0xe1c1c081530181) (w 0x75c00040c182fe 0x11242e4824f04f6 0x611d80c1090a 0x63400080850805)) (q (w 0x58402e832303fe 0x39400c80650952 0x8ec05284ef08c2 0xd0c228845909c6) (w 0xb8c08e846d0656 0x94059811509d6 0x1614004802d01f6 0x139412f810100e2))) (w 0x13a401780f106d6 0x16341d284e706c2 0x42c17f09aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,86062625915694273477824727995000935783625340320104458),(5,1089990971020664967),(8,6899911046515666509959),(11,14429921343),(17,1094496220117393614),(23,93468622512191),(24,8892321548159524642955),(26,846824135369716858559388114966),(31,806229005225246854),(33,1035929630799093894),(34,130869245464505973024653331),(35,12416393279),(37,842273747041968275),(40,133605830647955),(43,579412462419916994552028889235),(45,3481969),(48,139104597278893),(54,1135044011469316210),(55,968376736504135827),(61,8486497688185728516296),(62,8006855303626736599201),(63,94018580168843),(64,16913399937),(66,932328142168318015),(68,118209849516198),(69,75264635376620353927921863),(71,7600842269375960531078),(73,120960977641619),(79,8043618173639455850642),(81,113643749955257344492765209),(82,219167434471589190922563534676447128444970),(92,126458199138375),(95,76473708734152178757460168),(102,1540279456911474758),(107,102816552321087),(108,127004801458239),(110,8486326530506415587471),(112,46),(113,16107577518),(123,9298280542513307254996),(127,542274261241364605049249054859),(128,83022993612863),(131,4361181109977141836165049891307655),(132,39216972464638635146480076288618102922),(138,2709859084136554524754204197858163360646971531),(142,1896129252710604863),(143,576494840318345254),(146,4746653352266591105898675878617147),(148,100617193644179),(150,1139547611231822045),(154,623997044361407791259945992392),(158,111829918476942290041921591),(159,1121530463808970936),(164,1558296054712582170),(166,139103053750487),(168,599232499111769452597506064552),(171,103916131229862),(172,1094498968963571893),(183,14832853192),(191,516155),(192,136901614297260),(193,32342566113845914941120575),(195,16644964481),(197,1103483625746530456),(198,1558296054712647706),(200,626472924476845013411395469527),(201,16913465473),(202,12654745688531666255894),(203,1094478076094898315),(204,136905371951218),(205,1859759),(209,1139547611231781052),(215,1558296054712647754),(216,65289927034732198289334346),(217,70126184012813181226770583),(223,986406528444915883),(225,8634062630277010899082),(226,38689020838445948128845853),(228,1925326),(229,139104597401805),(242,1040450275608486035),(243,1504330932227366982),(244,136355885326525),(246,5050891987919620723782104919621766),(247,1540279456911376406),(248,1035947225669755014),(249,319419663222502001200085721113),(250,995413729243398294),(258,14564384972),(259,131956025802831),(260,9335151511563211866284),(262,1094477526070509718),(264,1094477526070542490),(265,73148683042805687247913099),(266,73148720008353628869181578),(267,8633995072432229269654),(269,16711885004),(273,8633913981797057028122),(276,842274846687953050),(277,183623744045126),(278,8929206034605582499975),(279,378344153630998568),(280,1139513522210095274),(282,1562877727383183430),(287,111610229284998),(291,1121529362619277496),(295,1540278906820018198),(298,1135041812513841332),(300,4722780864068645797914),(301,9298262516566905512115),(302,133057014022223),(304,1540279456911474710),(305,1558295504352788506),(306,4612231017210124419128),(307,4722645736836559159318),(308,128658296430691),(320,136903762043084),(323,3948013092329243402269),(326,14564294809),(333,27717009470),(334,4722911482202137542712),(335,28992077886),(336,28186771518),(338,119860592779354),(339,128657693171867),(341,8634067138824709456011),(342,986403780873633931),(349,9335169527061367455961),(350,8597218685024632193230),(352,972895730905047175),(353,9335174031210750632136),(354,9335174031209609765079),(356,129205167079563),(358,16711418013),(362,12765628834750780792858),(363,284758853980834210783664201807),(370,27918336062),(372,1090000867967975594),(375,833265998635532440),(376,842273747041992851),(377,2332742055024220950795652145274959),(379,31435871731116145161723951),(381,28723642430),(382,28455206974),(383,16107323535),(385,76472675504760985486155864),(386,35063091961364546388115530),(387,6107553867),(390,1121530462131003561),(391,1094502817254269082),(392,1121528813870317752),(397,1121515067961442473),(398,113810192146567),(400,968376736571383955),(402,1103503417425625244),(403,133605831188693),(406,4722830387719816208426),(408,12765561280206010277917),(409,93698170950976262201860146),(410,12215238719),(412,124806113878154),(418,4722888963654916128830),(419,4612231017210392854588),(420,37480832969660159670714408),(421,120410416005259),(425,12550643862),(427,842270998598467727),(428,54103673620294405932638230),(429,3449191),(450,9187577558973266985127),(452,70375656841263),(453,118209782218815),(456,1099011912292032595),(457,73450729886136376067539078),(460,129757942775887),(461,12550611091),(462,316950433453550349460332929071),(463,38690090848697359949873208),(466,235),(467,9335147007963584700620),(468,1139544311555596466),(469,9335174029561080512725),(471,9335169527061702738093),(472,626472622208523650349258932396),(473,12618554794363924963350),(475,102814740267142),(476,136905573990569),(477,38690238436166247341850686),(478,846820508149126327687409426454),(480,1802397),(484,22199165617246654666786440789149271699044072308875),(490,12766200861180406939674),(491,8855473103705027756171),(492,12322906983029065572431),(496,8929133941819118837823),(502,120410617782426),(504,1135028616763613340),(505,9335174030110970577072),(506,34760565381073157854191679),(509,1094498968359362743),(510,1932092624492609558),(511,233651523108934),(512,120960977551547),(513,1318940),(514,1089991520709894349),(515,1433702),(516,22107888672594417707936479394599400496508985032843),(517,1121528814205739184),(518,64986662719836433367130265),(519,100065357193279),(520,8634067138824709456076),(523,3984978655114472939567),(524,3547439),(525,69521167570066619963170950),(526,8634008574435555172495),(527,1433679),(528,13356005721448725102666),(530,319419663222501996252283396121),(531,3547447),(532,2974043),(533,835663),(534,32342381650910976496230442),(535,62266136588549788944490559),(537,14497194187),(538,1040449725517127830),(539,8486331036855090684078),(542,950362337122140307),(543,88519075405915),(544,231),(546,34760417753075723381891146),(548,3514711),(551,3416411),(554,3514715),(556,8929210537655118815371),(557,9150670557825929183400),(559,599229175598796675348692066443),(560,9334894775043940892811),(564,968375087236694151),(565,113809789468811),(567,72544183289043224811126926),(568,113812742193227),(570,4722776353871411855422),(572,3449203),(573,118761685926023),(575,203963568087082),(581,1360178900847943722),(583,9187577558973267239112),(585,130306692276427),(587,16711909591),(589,8486331036855090659496),(590,1090000865753120874),(595,9003105606939157643476),(603,8486484144393913065499),(651,8929075414271926919334),(652,73450766923757856256327884),(656,3449209),(657,842273747645841542),(658,968376736504209471),(660,316949223900415307494430392345),(661,1121530463808970968),(662,3481959),(663,6936818045460759527558),(664,103366642720795),(665,1094478076094898346),(666,100617260548135),(667,1135044011537268952),(669,118209782169742),(670,1646745),(671,16980312221),(672,1139547611231781084),(673,1040450275608158358),(675,139104596893867),(676,14832074842),(677,13490192537),(678,103914385932346),(680,3481935),(681,3449143),(682,15705333967),(684,2072729),(685,16980353224),(686,3481903),(687,639022),(691,3383607),(692,3449175),(694,599233709255209296722970951818),(696,995415378779332754),(697,3416445),(698,113812004143243),(700,8966085996559346000006),(702,1139547611231617208),(703,8929210537655454359691),(704,120409073827982),(705,9799065678),(706,12550627462),(707,1121529362820833482),(708,126458200178759),(709,12214452287),(710,1491007),(711,113811198787734),(712,1139547611231699122),(713,27808651550416138681237526),(714,34760011924706101771681818),(716,16980312264),(717,1139547611231748312),(719,2941271),(721,990912328639307915),(722,8929260079443331440723),(723,133055537406035),(724,13208413754460270542886),(727,100615649910926),(728,932356186828849230),(729,41376927422658410936198717563786805270),(730,15436898511),(732,14429642890),(733,102816753819802),(734,14020088508102268911676),(735,134156727500975),(736,8633918497494601515146),(739,3416435),(740,12618090910408166268950),(741,12282159242),(742,9335156015712460841136),(744,120960977617083),(745,93695551328666912121282582),(746,108202661326189092844003375),(747,113810192121991),(748,10268885134),(749,139104060407925),(750,1117027414004433076),(751,139102986346675),(752,103366643761291),(753,3481963),(754,139104060407989),(755,9335169527061367455956),(757,139104060145781),(758,1103514963975757970),(759,824256599686299783),(760,35063092006408789468790858),(761,103367400792108542938767439),(762,12618090910408166268998),(763,9187568539678377894089),(764,166037933244458),(765,23287824446),(766,9298276039463032750258),(767,8633923006042299809964),(768,1925198),(769,113810661916807),(771,1892431),(773,136351858401432),(774,1035943925054292115),(775,85770296074299),(776,108203104088588605979025455),(777,599232500292500697545736077446),(778,118211393167510),(780,103916131229846),(781,102261762416683),(782,1966159),(783,1925199),(784,868431),(785,103367622207080622914215958),(786,13208386729563971436582),(787,9298001285247925452954),(788,1135011021960085660),(790,113813010833543),(791,120411020484811),(792,1053958323832209555),(793,133605831123122),(795,69521167655632812249342086),(796,1053937981860438159),(797,968374535534559310),(798,623995230566764425252057833628),(799,136903896260813),(800,101167351849095),(801,111829881547431942942285874),(802,1099011915244781735),(803,113811735707783),(805,76473745650166570851860680),(806,118761685434451),(807,103366642786331),(808,3039579),(809,828762948495360138),(810,8966153571994233585811),(812,8929206035155875692742),(813,13355924648408021327914),(814,118207567044679),(815,1974378),(816,626468388938756412872705859722),(817,599229175598801197092744413318),(818,73146911988722182323912850),(819,8929066404872709161106),(820,8929215044004330766538),(821,118209782366271),(822,103366643605651),(824,73148646126798443791212718),(825,8929264583050610270409),(826,9335169527061703000269),(828,599233709292125307270466224332),(829,1094477526137757862),(831,1139544862318362829),(832,76171477315281164759916679),(834,9298280542513911234761),(835,73450729886136926427553966),(836,8929070911221921120426),(838,16980336856),(839,842273746773524627),(840,1121528812863414441),(843,1769565),(845,465521978879489530049099808910),(847,120409141239978),(848,1094478076094898330),(850,842273747646120104),(851,16711909580),(853,599229174639565999459250823302),(855,1099011914909573335),(858,14698479776),(859,1094477525197996179),(860,1089990971155439762),(861,1878064824006230066),(862,6899906535768945041562),(863,1094477526137757831),(864,824257699399393415),(865,1139547609419415733),(866,16980582560),(868,1135041812513890484),(869,8523238036351483216022),(873,133605831155925),(874,9298280542513306992820),(875,981904030141407378),(876,8634098644228005576842),(877,139102986313901),(879,103366643761299),(880,238048428548138),(883,73148092724462484783751307),(884,9003105611335123452051),(886,1094498968963571890),(887,73450582456316567458594962),(888,8929210537655118545042),(889,102266795712559),(890,136351656902713),(891,8080624277618901082254),(892,1878064824006098994),(893,128107534688406),(894,1974499),(895,1094495120403939478),(896,1139547611231699154),(897,1139532216189706439),(898,101167352037514),(899,1139531665762648237),(900,109416715953224384858914863),(901,1049465171377447046),(902,9335169527061367193780),(903,1687665),(904,8966176069101918019757),(905,9298276030114432434290),(906,11745247375),(907,8966135553199758000274),(908,12282183833),(909,117659489140822),(910,117659489149014),(912,1139547611231649980),(913,166033436925999),(914,2039965),(915,1089998668676251814),(917,118761685377159),(918,101167350997015),(919,76171071234684124352708762),(920,76473745663672971553325268),(921,1966286),(922,98967926169768),(923,1094498966950027442),(924,8965959893569615552647),(925,9298276039463033053394),(926,76473745663672971553079447),(927,119310837670039),(928,1035937327380496551),(929,69520577260745462375579798),(930,1040432681274458250),(932,233653402034223),(933,284758551601751309691830812694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2567623,get4 s2567623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2567623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xadc022813b045d 0xe04259848700b2 0xf941f583970a9a 0xd0415a82990002) (w 0xcf41a18085065e 0x39408e846d0656 0x8ec05284ef08c2 0x13ac22c82e309c6)) (q (w 0xdac27484e5022a 0x58402e825f06c2 0xe9427380650952 0x3ec01680f10032) (w 0x2401780250166 0x163403885850202 0xf82000c17f09aa 0x24017802d06f6))) (q (q (w 0x137c080858d00e2 0xe5c1c840198002 0x13b413e80a304c2 0x5ec0c085210ad2) (w 0xc0432d867b08da 0xfbc14b871705c2 0x139c03284a900ba 0x51c00084df01e2)) (q (w 0x2cc00c84eb022a 0xbc01680fb004a 0xe9403885850012 0x135412f81010b1a) (w 0xafc31e400182fe 0x427182b1014e 0x6427586a1022a 0x9401680fb0166)))) (q (q (q (w 0xe942c28009005e 0x1354080858d00e2 0x322000c25f02fe 0x1a840698619021a) (w 0x15b200cc20d0422 0x117c113802f86ca 0x324069868f0b06 0x6412f86cb0b76)) (q (w 0x13540008099016e 0xf4017404582fe 0xbe04c8003000a 0x51402cc45f0011) (w 0x196331810d0356 0x97c00c8045005e 0x5fc26a8099016e 0x264032402f8002))) (q (q (w 0x160c30f856c808b 0xc0028065807a 0x405b825f008a 0x1160bf84d50132) (w 0xc0008065016d 0x140bf84d50132 0x6140ba406584be 0x88410b8056810b)) (q (w 0x24c02485e7066e 0x70415f84010ba2 0x186406480850176 0x198c02c81450356) (w 0x2dc12f804500ca 0x135404c80010162 0x4ac06e404582fe 0x1140a3820d0422))))) (q (q (q (q (w 0x135404c80b7005e 0xcd2017c00102fe 0x26405b802f06ae 0x116000817f09aa) (w 0x11402a83690385 0x163c05b8037081e 0x264000802f066a 0xbe271817f09aa)) (q (w 0x1114022c35f09c9 0x8dc27482db04f2 0xc1c0174049805e 0x10bc27240498092) (w 0x15e1138055805e 0x6d40cf85ef0191 0xe7427783030372 0x160c2ec84a904fa))) (q (q (w 0x41f780910b0a 0x13541b384e70976 0xcd41b584e502fe 0x137c1b084e906de) (w 0x51406e40598092 0xdac02c80b70b06 0xcd4000817f09aa 0x12602484df06de)) (q (w 0x46c1b680570abd 0xe042ed84ee80af 0x11442f184790842 0x7f4110826308a6) (w 0xfa421f84ee80b3 0x74c1e3819f0b2a 0x18b4119817702f2 0x8ec16d827900b2)))) (q (q (q (w 0x161404180b5005e 0xd9c2738001016e 0x15c19a817f09aa 0xd84274804909da) (w 0xd9c27382e30d4e 0x12602484ed09ca 0x137c02cc1830c41 0x1394017823b0092)) (q (w 0x2ec39782e88093 0x240588027004a 0x1960bf84d50b0a 0x3740a280590b05) (w 0x5fc26a84e50092 0xcd4017823b0002 0x62024c44100ae 0x8340a380dd01b2))) (q (q (w 0x660bf84d5066a 0x3641d282e70e2d 0x83400c80b70122 0x412f8335028e) (w 0x5fc26a802f052e 0x15e02484eb083e 0x111c02cc55107b1 0x24e02b858a810b)) (q (w 0x83438b80d90b69 0x97c0488093028e 0x5fc26a802f052e 0x124275805709be) (w 0x6405b40938002 0x15c26f80930b1e 0x66000804909d6 0x4340ad80e90191)))))) (q (q (q (q (q (w 0x844350804982ea 0x135402bc147041a 0x1240d3409382fe 0x1260bf84d50356) (w 0x139430183f509bd 0x3ec27387450012 0xbc0bf84d501fa 0x28e000809309d6)) (q (w 0x28c008807f0a5d 0x5fc26a8145033a 0x46000804902d6 0x7040c183e30939) (w 0x2dc0538583004e 0x34427280090162 0x8ec00c80c301a6 0xbc000809309d6))) (q (q (w 0x28e0bf84d50352 0x160c123845b0c39 0xfc405880b705b2 0x1af408b81b90222) (w 0x440d480a30d4a 0x1240a0814502d6 0xbc14b817f09aa 0x4600080930032)) (q (w 0xbc27383f50855 0xd7409a404989d6 0xfc416c804906ca 0x1354352818f0372) (w 0x11c017829702fe 0x28e00c80a702aa 0x3bc0e083e30731 0x29c05180c301da)))) (q (q (q (w 0x18e2051c1550032 0x122052c0c30c3e 0x6a405280c901fa 0x2dc38a85830146) (w 0x135434780930162 0x5dc0bc815502fe 0x152008c0010022 0x42c784eb06da)) (q (w 0x1ada024c011066a 0x4419a840f025e 0x2dc0bf84d50092 0x36417340118002) (w 0x97c0a3820d0e2e 0x24401782970002 0xe940bf84d50022 0xb5402c84528093))) (q (q (w 0x20c00c82b5005e 0x1561d284e70022 0x101a02cc0490b15 0x12419a805900aa) (w 0x2e4183822a8093 0x114c2a8825f0c0e 0x124275823b031a 0x6415a80110106)) (q (w 0xd9c1534055805e 0xd8409a40598466 0x17d42ad827d09da 0x12a402c81d303ba) (w 0x175c16c80bd06d6 0x15a402a84df0b06 0x13ac11d818d08a2 0x20c04885850092))))) (q (q (q (q (w 0xbc00c82b50022 0x60bf84d50002 0xcd4008c10702ed 0x1cc048801706de) (w 0x5fc26a858509be 0x4200cc00109c2 0x62008c0730122 0x5c0088335083e)) (q (w 0x13840bf84d50b0a 0xe2c06b40118002 0xb6401882048033 0x9c10087330362) (w 0x1184277843f0d96 0x5dc049861301a6 0x1494320804100ea 0x5c190863b044e))) (q (q (w 0x6427180110a76 0x5fc26a800109c2 0xbc03284e6805f 0x19ac30980d308c2) (w 0x10403a809302ee 0x18ec11385250c82 0x4429d80170642 0x135400084e10032)) (q (w 0x30c3a0402f82fe 0xafc13a85430c52 0xbc35582b105b2 0x89c3208041004e) (w 0x18ec29d81770126 0x149403a866b0642 0x6400880bb002e 0x5fc26a800109c2)))) (q (q (q (w 0xb142be40018b1a 0x8ec12c40118e7a 0x661b08080802f 0xb72017c6710ba1) (w 0x202018c2b5087e 0xd8426f404986ba 0xd7c2c440558402 0x8ec13c80cd06c2)) (q (w 0x204036828509c2 0x1540d740658326 0xc40328443089e 0x8ec02484ef09ce) (w 0x204036828509c2 0x20c11140318326 0x8e415785d10976 0x10ec2b480cd06c6))) (q (q (w 0x16242c381fd0456 0x138413c806d06f6 0x2ec2778049050a 0xc4271816f05ba) (w 0x137c0408193051e 0x138c202808106be 0xdec142821b0062 0xc60c9808100da)) (q (w 0x1b4018837b0a6d 0x138a024c1930102 0xb6c15a816f05e6 0x139c17180490612) (w 0xd7c1ae868509ca 0xdec270801909be 0xc40c9808100da 0xd7c03d82da8033))))))) (q (q (q (q (q (q (w 0x64342804986c2 0x64c018806d06f6 0x64432c40198102 0x61c16d82bf06ce) (w 0xd8416d87030032 0xdac1d540318032 0xc41b081870032 0xd840c34031850a)) (q (w 0x38a018c03100ab 0x1522032c36f06c2 0x641e984e10476 0x1ee1f7847e80db) (w 0xf3c040c15b0191 0xe5c18685470412 0x156c171807b0702 0x3c400c84e709ca))) (q (q (w 0x1b41b784bb05b6 0x1cc4275409385b6 0xb6c16382e70126 0x64018805506c2) (w 0x8ca049c36706d6 0xc00d80210e16 0xf7408c810906d6 0xb2c1e7824707a2)) (q (w 0x6e2be82db059e 0xf7408c801d0065 0x6c0dc81a9079e 0xb2c049803101c6) (w 0x1541b082db059e 0x6e1b3836f0032 0x8609e86510661 0x6c064831b0ab5)))) (q (q (q (w 0x1b0c16d801900aa 0x174a00dc01900aa 0xdbc22584bb084e 0x13ac272806d049e) (w 0x166c02f81d303b6 0x62407784a903f6 0x6c0bd805507de 0x642ad803109c2)) (q (w 0xd9c10440a385b6 0x28c06483ad02b6 0x6400d80550992 0x6c02a818106c2) (w 0x1c2421483308037 0x160c02c40a389aa 0x1b405186df0352 0xf9c253833d09d6))) (q (q (w 0x7dc173836f0976 0xad411383cb0626 0xb3c25984e3058e 0x28e00c836705b6) (w 0x7403d81a90c35 0x46417180330702 0x1b4032855f09ca 0xe841ee84eb06d6)) (q (w 0xc411380a3072e 0x6c2ad82cb0126 0xb6c167836709ce 0x157a02ac0550032) (w 0x6b40dc84d5050e 0x89c1b384e700aa 0x6416784b309c6 0x6200dc2db0036))))) (q (q (q (q (w 0x61a00dc01b0d1a 0x15600d8361051e 0x80c1b0821b030d 0x177c1c740658036) (w 0xd542008555037a 0xe8439081cb0142 0x19a40e882dd0586 0x61c15f828b0562)) (q (w 0x6402a801b0062 0x982032c36100ca 0x1324067805f032a 0x5ec0ad80c9030a) (w 0x982036c18707de 0x33c02f82f50b3e 0x5cc02e83588127 0xc2404984c902ee))) (q (q (w 0xd540368385079a 0xb2c0c383e907ca 0x1b611d84e50032 0x2ac2c180390cc1) (w 0x17c0e984c90466 0x3d42e485f509aa 0xe04242807b0892 0x8ec171806d072e)) (q (w 0x139c173873109d6 0xd9c272836f0abe 0x643628279044e 0x138402a828b03a2) (w 0x12a403284e30062 0xd840c3801b0526 0x1cb42e4406d86d6 0x14b422484c905ea)))) (q (q (q (w 0xdd424184850126 0x8ec17185f10702 0x138c25484e509ce 0xe5c1e384e109d2) (w 0x13ac110821f07ca 0xa2c149873103a2 0xd9c25d818705ce 0xc400c836f06c2)) (q (w 0x19402a801b04f2 0x100a00dc06d03fa 0xdac00d4031810e 0x15622a82d48037) (w 0x137a032c21d0691 0x1bf4369406d8036 0x12a402f84c880f7 0xcf416b80448127))) (q (q (w 0x139c03682790576 0x9fc270807b09d6 0x9441ae841109c6 0x6400d8257039e) (w 0xafc33c407b8516 0xaec15a81ae8147 0x8ec221833d089e 0x138c10085f305ae)) (q (w 0x81427284e10146 0x6c26f82790032 0xb2c33a40a389ce 0xd741af80a2814b) (w 0x13ac03d8019014a 0x197a05ac21b0147 0x171c1c084e505c6 0x5dc26540c18886)))))) (q (q (q (q (q (w 0x32425580e700be 0x5dc26840d780ba 0x32425780e700be 0xd402e80d70be6) (w 0x138400d823b0182 0xb8c35d8442806b 0x13cc27e8507077a 0x19c40cf805d07da)) (q (w 0x324073851702ee 0x30608884370272 0x35e2568425099d 0xbc06cc3c10379) (w 0x30425d80d7005f 0xfcc1498111006a 0x19fc1cb83c70786 0xb2c2f283eb06c6))) (q (q (w 0x2d400c835f069e 0x1ec27580a3050a 0x1b40ea801b04f2 0x306051828509c2) (w 0xd4060802f0a09 0xf0c1e383f30222 0x17941f58363072e 0xd7c165834f0cfe)) (q (w 0x1ec13c8019016a 0x28c149828509d6 0xefc276402f86ba 0xccc2b38489006b) (w 0x641f2839704f2 0x66426486f507de 0x892051c02f06f6 0x17040d5801f005a)))) (q (q (q (w 0xe5411c82630106 0xc2422a80a30272 0x137c10082e703a2 0x3ac077867b0036) (w 0x30c03d836301b2 0x17940fc82ed063e 0xfac1bd819909ce 0xd200fc019005e)) (q (w 0x19ec37a801f0922 0xe5c2f2827901b2 0x30c18483eb07ca 0xbb418f80eb01de) (w 0xbc1bd819903f2 0x2840de401f8032 0x138c376830f033e 0xb7403d8295003e))) (q (q (w 0xb9c00c83eb0bca 0x664176831f0186 0x2f40fc802f06f6 0x6aa00fc04505ba) (w 0x36404185c100fe 0xe54376823907aa 0xccc0b3813900ba 0x104c20a844f0aa6)) (q (w 0x1bd426480cf0246 0x2f400d84e50dfa 0x642f283eb0222 0xde41f783630976) (w 0x66416e801f06be 0x39c044802f06f6 0xfac08880c901da 0x7c1bc80190bca))))) (q (q (q (q (w 0xf0434381bc806b 0x13842c484250992 0x6c05e84a9006a 0xd7c27282dd04f2) (w 0x32407683630976 0xbc2f283eb0222 0x7e00f83790032 0x137c13c81f30089)) (q (w 0x81427084c90036 0x80420084e2806b 0x1c8c11584d503fa 0x112c22384190aa2) (w 0x138a022c01b09be 0xfec20884d5082e 0x162402280cd0472 0x137c13c835f0dfa))) (q (q (w 0x138419e84e70036 0xa342548035040a 0x6400f834f0976 0x7e1ae8363005e) (w 0xd600d808509bd 0x24c32a83fb013d 0x3340f7823900ba 0x13940ea8363006a)) (q (w 0x139c270835f05ce 0xb64148835d09c6 0x156c15f82cf029a 0x6401784df003e) (w 0x1b200fc2790036 0x4f200fc01f0c3a 0x7c16d402f8ca2 0xd6c0678624806b)))) (q (q (q (w 0x79c1af843b09ca 0x12ec00d835d0cbe 0x74c03a84c906c6 0x7c270827104e6) (w 0x11611d82390c3a 0x1ee29582bd0795 0x6c01882350291 0x139c100801f05be)) (q (w 0x5941ff84228063 0xfec26486f50126 0x80409c803109aa 0xd7417384e7072a) (w 0xad416f80bd07de 0x13841af84e503aa 0x187400f82db0046 0x664275801b052e))) (q (q (w 0xc630e8239008a 0x7c00c868d09c5 0xc12018c031008b 0x394032407f8402) (w 0xf9c0dc81b50192 0xe1c079833d02a6 0x13541c0842d0652 0x139409284bb05c6)) (q (w 0xdcc1e9835f06c6 0x6430e801f0a7e 0x114423c84530bc6 0xc42738201035e) (w 0x138c30e835d056a 0x1fa032c01f05b6 0x139427382e30d2e 0x1941cb835f06ba)))))))) (q (q (q (q (q (q (q (w 0xc430e801f09c6 0x19414b804480cb 0xafc09284e2808b 0x14fc01882db056a) (w 0xd8c3038019003e 0x922032c61d09aa 0x24c1fd83630c62 0x80427081d50b26)) (q (w 0xafc16384e30046 0xb9c0328035056a 0x2f4018801b09ce 0x6400f861d05be) (w 0x181c272804509d6 0x66036861d06ba 0x63200dc09508c1 0x11e4150401f8476))) (q (q (w 0x112412740318706 0x1160dc8706806b 0x8ec032c6f905c9 0xf2c0c583d080db) (w 0x8dc1b584f080ff 0x22600c8388810b 0x13fa04fc4bd099a 0xa7a042c09f010a)) (q (w 0x1c74042409f8dc2 0xa72050c71b010b 0x1b2418840a382fa 0xe2427f40b5827e) (w 0x140c26684bd06be 0x21600c80a1010a 0x17fa050c019053d 0x31c1ae86fd0e6e)))) (q (q (q (w 0x169c1ea40c18286 0x3660a682ba81af 0x3760ea83fd05f5 0x3da05fc283017d) (w 0x1992072c6fb0dfe 0xbf2073c2c90206 0x6417240f38e92 0x3de1c484ba81eb)) (q (w 0x1c04d86310385 0x6ec04681a88137 0x1a2401587048203 0x40c2f0402b8352) (w 0x1cac1218008820f 0xb8c018410984e6 0x13d432184f08063 0x45627984f909ee))) (q (q (w 0x9541258251079d 0x13ac1d984e0823b 0x156c022864a824b 0x1c9c18a83130192) (w 0x1161658044826b 0x12fa09bc0710a45 0x12f426184c10e96 0x1694130413b898a)) (q (w 0x11e408a84e101ba 0x37600082a10ad2 0x640e882ad06c2 0x17409c828b04f2) (w 0xc5c0a2811d012a 0x1b5409b835d00ea 0x51c0b68141016a 0xf3c12d82da816b))))) (q (q (q (q (w 0x37205ac16d016a 0x1c9c1ae85d10032 0x40419283610e7e 0x9e403a805d0352) (w 0x4ec000809e81bb 0x674081835f0cc6 0x9e42f680dd01e2 0xc643488019079a)) (q (w 0x25405a801b0186 0x51c09c836300ea 0x5c40b6805d028a 0x49204fc1370006) (w 0x6400082a10ad2 0x1d40a3805d04f2 0xb4123802a816b 0x1c2c01c81410466))) (q (q (w 0x51c0b880b507a2 0x1d409b800302da 0x6400082fa8057 0x1ccc1b5802a8073) (w 0x5bc2e8402b813e 0x6c36a811d0626 0x5040a283d703da 0x27c001817102da)) (q (w 0x116404a821305d6 0xac0a380750afe 0x44420440b5826e 0x15fc10580b501fe) (w 0x198c22f84590166 0x1d404a802b0426 0xc0a08145028e 0x462015c09f026e)))) (q (q (q (w 0x3a4114409f81f6 0x37602f81ee816b 0xb601683c90165 0xec098868f0011) (w 0x3ee13681f08077 0x182a07fc02b02ed 0x1cd41bc83c5017a 0x126c1c78533021e)) (q (w 0x17f2080c1470186 0x6e40888379078a 0x30c24d8101022e 0x17f2080c147071e) (w 0x3b40c280ef0b9a 0x2ec0e040ed871e 0x10dc075837907be 0x17fc06480ed0cf6))) (q (q (w 0xd7c060835d0202 0x51c37e838f06c6 0xc9416681e881d7 0x11414640ed8bfe) (w 0x126c1e3860b0bfa 0xb7416f80ed0186 0x1bf4060838f01d6 0x51c1ae836306be)) (q (w 0x54009820c81d7 0x3b60068738802b 0x3be025810d0cd9 0xfea080c66d0011) (w 0x12c02780ef0672 0xc041c9404b800e 0x5e402b80510336 0x12e0a380050096)))))) (q (q (q (q (q (w 0x5e4180860105cd 0xcec23740ef828e 0xf1c13a87170552 0x6840dc81170d02) (w 0x541fd80570096 0x57406480db01da 0x5e40ba80e9071e 0x1bdc38b4103828e)) (q (w 0x3b400a814707f6 0xf1c206818e802b 0x1c441b880150582 0x36c06481030a66) (w 0x5e407480570096 0x51c0ba838f02ba 0x15c02580eb076e 0x3541db401581de))) (q (q (w 0x51c0bc8057002a 0x1c400440158096 0x6e40db8627012a 0x3560258147018e) (w 0x55c2df864501bd 0xb2062c0c502be 0x8440a382c9004a 0x36e1b584de805b)) (q (w 0x36c1db802d0011 0x51c0388075018a 0xb600a80d50096 0xb40cb80710201) (w 0x122c0bc4015802a 0xa7c20c80f10b96 0x69c01480010032 0x138a014c4bb034a)))) (q (q (q (w 0x139427084eb0c86 0xc4275402d89ce 0xc600c84e709ca 0x2da062c0ff02e5) (w 0xd8c06040d5807a 0x36e0e783a68183 0xaaa074c0050835 0xc2bc40eb8b46)) (q (w 0x3fe003866081df 0x1aaa080c3f70775 0x1c0734103812a 0xc6000803081cf) (w 0x3ea072c28901c9 0xfe41cf40fb8026 0x4560e3832c821b 0x2fa04ec09d0dcd))) (q (q (w 0xdc01d40bf850a 0x943958008806f 0x36424982b08077 0xe8c04540d9857e) (w 0x9140a583948117 0x1c8408b8540823b 0x3360ea80cc824b 0x132437a805d0ba5)) (q (w 0x4c6000853b016e 0x4de189855b0db5 0x411d85eb0689 0x4ee08881130032) (w 0x20c25b81a909b1 0x4ec1718019002e 0xad408581110002 0x4dc36d82bf059e))))) (q (q (q (q (w 0xdbc152413789ce 0x156c18b850901c6 0x4de36d82bf026e 0x97427c836f01c5) (w 0x4dc08881130346 0x38e36d855b062e 0x7dc071865909c1 0x44c0d182c70ab6)) (q (w 0x38e36d82bf0222 0x12d4265823b0041 0x712010c4f309ae 0x12c426784c70032) (w 0x136401781ae826f 0x4dc17b85050b4a 0x134a010c6f30042 0x8428684f905ee))) (q (q (w 0x54427084bb0de6 0x8541b38659020e 0x156c18981f706d2 0xf9c0fe8397078a) (w 0x31c18480e305d2 0xb3c15a810b0186 0x44c0d182cb058e 0x8636d82bf0222)) (q (w 0x44408981a309d5 0x1b6c16784b2805f 0xad4043801681c7 0x6407184e302fe) (w 0x21e36d82bf005e 0x1b6c071c2bf09c5 0x20c0d484d4826f 0x8ec00c800104b2)))) (q (q (q (w 0x1b6c15a810b026e 0x138401780870222 0x184c094860c805f 0x14f403f81b303ea) (w 0x156c0ef81d903c2 0x68c010802f0cb2 0xb1c08881130186 0x8636d82bf0596)) (q (w 0xee2017c3ff05f9 0x17ec06b407f8742 0x1b427c40878032 0x1a9a036c4f109e6) (w 0x190c28540d7808a 0x140c28985090a1e 0x31c06b85dc8217 0x1d0c02c406180c2))) (q (q (w 0x2ac05483cb0c16 0x16606182d9017a 0x6c02c86470011 0x1841b5836f0186) (w 0x16c08583770612 0x6415082fd08f2 0x6a40d2813907ba 0xcf408781b90dbe)) (q (w 0x403082bf06d6 0x16403a81f480b3 0x1b7c163824d008a 0x18415f810f0372) (w 0xa409c803080b3 0x1641f3836f072e 0xa61b3836b0372 0xd3407e81070429))))))) (q (q (q (q (q (q (w 0x18415f81b9008a 0x86c010809e8063 0x760dc8045003a 0x8409383c70189) (w 0x6a400e80330232 0x1c341f3837101f2 0xb3c0dc8045018e 0x76014803100c2)) (q (w 0xce32980370d35 0xcc0b880af0265 0x6a40d286df06e2 0x74089810f0036) (w 0xa401881b90186 0xce1028672803b 0x151c09c839700d9 0x5c04181a9034e))) (q (q (w 0x13e42ad803309e2 0x6e4022800109e6 0x19201bc2bf056a 0x411d80170c9e) (w 0xe5c00c82b50372 0x17ea02cc4e100c2 0x6428082d50002 0x78c09a860a80b7)) (q (w 0x1d14004816b008e 0x20c02d80170036 0x151c0d286df0352 0x6e406180c700b2) (w 0xc400e8037056a 0x1842ad80190052 0x48429882d4802f 0xe417e84550aba)))) (q (q (q (w 0x5c26285110002 0xdc1b682b50372 0x1840148031003a 0xdc15f82070032) (w 0x640308029003a 0x5c019855a802f 0x18415f8045003a 0x84205855a802f)) (q (w 0x5c1d783510436 0x5e0dc804500c2 0x3b430580690bb1 0x43c00481a30d7e) (w 0x5c29981970096 0x1fc04040178372 0xb6a00ec7210afa 0xa5c2778549017e))) (q (q (w 0x132400c80f68043 0x1c333402989ca 0x23c21e84348063 0x2c01480310012) (w 0xa605b829706f6 0x1c540d5836d0c6d 0xdec00580290b1e 0x23a014c0b7052e)) (q (w 0x454272803186d6 0x3c4012812f0976 0x64264800b0052 0xa605b829706f6) (w 0x10a019c0fd0169 0xc84037812b0062 0xa400580250012 0xa605b829706f6))))) (q (q (q (q (w 0x1ae413b81d308e9 0x138c100843f0362 0xc627380010032 0x34061860701bd) (w 0x14ec17887150b06 0x29c0718628806f 0xa5c20081030356 0x3403a80b100ae)) (q (w 0x13ba021c53b004e 0x184c01880d308c2 0x160c23580370086 0x15c00682f10012) (w 0xc629d80750162 0x1d400586070c25 0xb6a01bc583044e 0x1a940c282bf01b2))) (q (q (w 0x18a2023c4ef0372 0x1661e980c30176 0xd1c27680e502dd 0x240138401056a) (w 0x1f4139872b047a 0x6b402383d300b2 0x5dc0a080370d3e 0x4018868f02f2)) (q (w 0x15c27580b10a76 0x1cac11f403180ea 0x6a408b807d05d2 0xde0a086a501fa) (w 0x41c13282790211 0x40bd817900b2 0x1d40bb818509da 0x13ac05880370042)))) (q (q (q (w 0x1a3c0bb817900ae 0x184a010c53b00ea 0x89c010800b06ca 0x15c29d868f0b06) (w 0x45c365400b80ea 0x89c013861305d2 0x5140b585830012 0x138c01481ab0352)) (q (w 0x3403a805709d6 0xba2010c53b0016 0x9c0218107022e 0x1d402b853b004a) (w 0x6aa010c0210016 0x2419081450066 0x14ec005800d0042 0xec03e86408017))) (q (q (w 0x5140a080c30012 0x138c0df85c10c72 0x2c01880250052 0x14ec02b80b109d6) (w 0x2e4017400b80ea 0x137c010c0010032 0x76092801c804f 0x138c27382010041)) (q (w 0xa604484c88043 0x1352017c30b0c21 0x139c000801901e6 0xce113855f0063) (w 0xca01bc07101a9 0x26401b403386ce 0x48a01bc0330012 0x4e400080710a6a)))))) (q (q (q (q (q (w 0x171c1b58037005a 0x5414f82e50832 0x6411380010976 0xdbc1b380330012) (w 0xde0018005005b 0x15a01dc44904c1 0xfec38b8053009e 0x1cec23d4043828e)) (q (w 0x7440458270808f 0x152c35a40538502 0x1660be816680af 0x2a02dc27d01b9) (w 0x794074400b8b0a 0x18639580090082 0x11c2032c6ed09d5 0xafc157406983a6))) (q (q (w 0xdfc1ca84ea80db 0x212037c23905c2 0x1f613c82850b92 0x13aa040c5fd09d5) (w 0x904275408b871e 0x27e1c684ea811f 0x932053c37b029d 0xe8427540ab86f6)) (q (w 0x2d61bd824a815f 0x13aa05cc01906ed 0xfec27540bf828e 0x34e00c82668187) (w 0x13aa06bc20d09d5 0x6414d40db81b6 0x37e00c829c81bb 0xbea071c0190541)))) (q (q (q (w 0x6417e40e58032 0x3ce19384ea81db 0x13aa07bc63309d5 0x129c27540f9858a) (w 0x40e1bd85f681fb 0x13aa083c6ef09d5 0x1644275410982b2 0x43e35784ea8217)) (q (w 0x14a2088c3a909d5 0xdec1d841138032 0x45e37f84ea822b 0x47a08cc6e909d5) (w 0xdec04e411f8032 0x4861c984ea813b 0x13aa092c37b0459 0x14427540ef81de))) (q (q (w 0x8e01184ea80a3 0x292093c51909d5 0xdec2b640a586f6 0x4ae38084ea8253) (w 0x13aa008c01109d5 0x304275412d825a 0x39e1bd80e68183 0x36200ac01509d5)) (q (w 0xdec33340d986f6 0x4ce1bd86b8825f 0x1bc2025c04b09d5 0xdec043413586f6) (w 0x6600c80a2810f 0x13aa03fc07f09d5 0x14c27540a3823a 0x7600e84ea80a7))))) (q (q (q (q (w 0x13aa023c04709d5 0x154c07140438086 0xae402a80e4823b 0x184426440558002) (w 0x38a09bc4e509ce 0x8426f413b8ad2 0x14402681168043 0x13ba026c10700ca)) (q (w 0xae400f40518c1e 0x16f42b980f4803f 0x1de03b812481eb 0x392083c13b04c1) (w 0x14426a4035806a 0x396317823280a3 0x4ee11984330431 0xb7c16e816f0dad))) (q (q (w 0x13c03c80bd0a7a 0x109c09884e480f3 0x425d836b0142 0x1fc17780108263) (w 0x87c16881310216 0x8cc07282e70156 0xdac1b780a904a6 0xb7c16d80bb015a)) (q (w 0x13c033826b04de 0xb6c151813a8023 0x9e408340678466 0xc01e801300ce) (w 0x4008808500f2 0x461b3823900ba 0x139c27480f50a91 0xafc00a836100a2)))) (q (q (q (w 0x15c405a829706ce 0xb6c05d82b504a6 0x13c113800105be 0x22009c01100ea) (w 0xdac07d85b1041e 0x13c11380130dae 0x46008807500e2 0x162009c0ab0045)) (q (w 0x8c24b403d80be 0x7433f8280809f 0x1382028c023015e 0xe5c0454059810e) (w 0x408e40678272 0x324352823080f3 0x21e00085f880ff 0x21a045c00101b9))) (q (q (w 0x21e00080ed0aba 0x2a60858111031d 0xf600080cf0079 0x59a055c0010245) (w 0x40b140ad8002 0x3260008168816b 0x37a069c00101a5 0x405040dd8002)) (q (w 0x37e00080e28143 0x16ca071c00101d9 0x408940e58002 0x3d6000811e81db) (w 0x40207dc0010219 0x400c41018002 0xd600080348033 0x15c2000c00100b1))))))))) (q (q (q (q (q (q (q (w 0x4415940138026 0x16610780970696 0x16a2026c0a30099 0xea04bc0fb0cba) (w 0x64069803906fa 0x15a00cc17d00be 0x1574055403b817a 0x3c407a405781c6)) (q (w 0x32c02b405f8196 0x28e02e80c880af 0x202043c0f1010d 0x17405640818dfa) (w 0x9da04bc0cf012e 0x49a055c2750266 0x14e1408053039a 0x1754064813900dd))) (q (q (w 0xd8c25d406f819e 0x2bc07c807a815b 0x18fc029407b811e 0x109c01e4053811e) (w 0xd6c04b403d8896 0x25e05080df084e 0x3b200cc27d0031 0x8c16e40cb8616)) (q (w 0x10608d804081a7 0xdc2071c11b0209 0x46c08c40ed8236 0x3d608d812081e3) (w 0x1702074c11b01d1 0x46c07f40f98236 0x26e08d809a81f7 0x21a030c11b00c1)))) (q (q (q (w 0x19c05a40878236 0x33c05080dd084e 0x142033c2e709ca 0x40c2cc405180f6) (w 0x1854247407b850a 0xb9c09580fd0022 0x1c3a05ac0af01b6 0x13a019c4e90066)) (q (w 0x2b4019404f80a6 0x138c31184a880a7 0xcc1ae8030815b 0xce0a0803180a6) (w 0xc2029c0990061 0x67c0184095812a 0x23604680308133 0xc2048c0910061))) (q (q (w 0x6ac01840db8352 0x2fe05f803081bb 0xc207ec5850061 0x30c01840ff883a) (w 0x40e1cd80308187 0xc206bc0d70061 0x3c401841058d1e 0x27604e803081e3)) (q (w 0xc207ac0f50061 0x189c01840e981d2 0x3e607c8030820f 0xc207dc0fb0061) (w 0x26c018401b8036 0x30606080308137 0xc2073c0e70061 0x540184045808a))))) (q (q (q (q (w 0x3160628030802b 0xc2015c02b0061 0x12c018410b825e 0x5e00b80308097) (w 0xc2021c0430061 0x2c01840ef81de 0x18603080308017 0xc2086c5750061)) (q (w 0x148c018411186a6 0x4662c080308227 0x22018c07f0061 0x11e047804d008e) (w 0x11c1da80f301d5 0x11e084810f011e 0x16a026c0ad09d9 0x16e25484ed0b12))) (q (q (w 0x138c259805509dd 0x45202ac4e709be 0x138a019c0330132 0x32200fc4ef003e) (w 0x139203fc4c90126 0xbc27340298052 0xbe27284ed0992 0x38402c811301f1)) (q (w 0x2b60f580aa8133 0xfa043c0870215 0x38a01fc0e10082 0x3e408580a7018e) (w 0x38401f80f8814f 0x31e0398124807f 0x11ac004836b01d1 0xba064c0e100ea)))) (q (q (q (w 0x1dc01b402f86d6 0x33c18480e4806f 0x13242728269026e 0x21e04380e080ef) (w 0x22020c041016d 0x1404340e581ce 0x36e07180da81cf 0x1cc04880530159)) (q (w 0x26c04e812880e7 0x29c012810a8137 0x1c0358040804b 0x6600c84ec8083) (w 0xe940438007007d 0x840fe8134800f 0x1ccc013c35f004e 0x1041d280070016))) (q (q (w 0xa2003c0e1000e 0xa600380e106d6 0x6626480190951 0xac062805f01b9) (w 0x2400d846b030a 0x6ba00dc0e101f6 0x17422a803500d2 0x11ac01c823b0572)) (q (w 0x138417f84e30966 0xae1b0802d09de 0xac03580570209 0x1c9404c80e10036) (w 0x17402684e08037 0x38407d800908d6 0x6c01c84490132 0xe9400380290192)))))) (q (q (q (q (q (w 0x43405d802a8037 0x32400d80990012 0x6e1d280070052 0xa400d80ff0b5d) (w 0x1caa003c3a5000e 0x39c003401b850a 0xae1ae82fe8053 0xd7c010403f816e)) (q (w 0x6c01f809b0e66 0x1c405b80d5000a 0x1c4002803e8037 0x36a01fc0070052) (w 0x5e406c860b0c52 0xc03080ab08d2 0x340078111000a 0xbfa001c071016e))) (q (q (w 0x6c01f8003004e 0xa403880d5016e 0xe0708007000a 0x2c403180e50049) (w 0x1c6405e80b30206 0x3f4001c00301c2 0x21403984e4800f 0x38426480190112)) (q (w 0x7c259400d800e 0x4142847a801f 0x115400483d50472 0x24404a80830072) (w 0x6600181c900a6 0x234029808300a9 0x16e4102864c8037 0x254041800107aa)))) (q (q (q (w 0x32000c00300a6 0x5e2006c0030032 0x200fc0170066 0x7c052803908aa) (w 0x1c038803101a2 0x254006801701c6 0xc00c80e10392 0x14c04181c900aa)) (q (w 0x1382000c003011a 0xac2ec400d801e 0xc048800700c6 0x1564000400f8002) (w 0x6001800f0036 0x1f403b400f86ce 0x21427180930476 0xd6c01c844900f6))) (q (q (w 0x384000836b01be 0x5e007800300a6 0x5a00cc3610001 0x24404a807b005a) (w 0x5e000800300a6 0x37c1ad802f09d1 0x5c007800101c2 0x3c01b8006801f)) (q (w 0x400180530032 0x1154063800c801f 0x23404180fd0072 0x3c000800300a6) (w 0x2f418e80068007 0x16a000c0010006 0xe25484e5007a 0x11406b86c101e9))))) (q (q (q (q (w 0x125c102826b0102 0x19407b801305b6 0xd7c37e80c10186 0x405f80e10096) (w 0x3602780ec800f 0x19408b81390145 0x34070400f80a6 0x1e4007400d8002)) (q (w 0xb6c27283f1019e 0x1441af86fd0092 0x384142800d0e4a 0x86c00e40138002) (w 0x4057812d0cfe 0x109c1ad806e802f 0x162405080df006a 0x24c399835f09ca))) (q (q (w 0x137c0e48013010a 0x212009c4c901c2 0x23c03640038006 0x9e4033401980a6) (w 0x6400dc02305b6 0x66000835f01c2 0x38400c80470035 0xd7c17384ed0992)) (q (w 0x1ccc1af80030002 0x4c37a84ed0392 0x1c4a001c0e10992 0x1406886d90152) (w 0x1d400580d702ea 0x32002c0bf01de 0x41a003c1c9000e 0x1bf4060804300a6)))) (q (q (q (w 0x1c3998725002e 0x30a003c001017e 0x139417380cd0472 0xe4224873306be) (w 0x72400284e104fa 0x12a4001800709da 0xd9c001c00109be 0x13b406780ca800b)) (q (w 0x12a426484e909ca 0x2e1b58002800f 0x442c181190169 0x2bc095836101e2) (w 0xb9c000822701c2 0x21409c807e801b 0x14c02c800f01f2 0x89c00a84c901c2))) (q (q (w 0x1b5a007c0010006 0xf2c078809f050a 0x2e40808309072e 0xcfc39284b30572) (w 0x22c23982e709d2 0x4273800d09de 0x3a006c4e301c2 0x139400680cf00f2)) (q (w 0x38411380150992 0xd84005800505ce 0x212002c0010006 0x1bd400384e9012e) (w 0xc11380150992 0x139400284ed0002 0xc1b080e10016 0xec06980208007))))))) (q (w 0x2f400083a50882 0x43400440018006 0x2f40818001063a 0x6) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h32 h55 h59 h61 h79 h95 h96 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2567623 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1866,Z3333,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z616 u68 68),Z2252,Z3837,(R Z616 u68 68)⟩,⟨Z1064,(R u119 Z2633 119),Z4119,Z1064⟩,⟨Z1424,(R (R Z2933 u59 59) u61 61),Z1424,Z1424⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1937 98),Z3575,(R u65 Z227 65)⟩,⟨Z700,(R Z2302 u61 61),Z3883,Z700⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),(R Z2699 u114 114),(R (R (R Z1153 u7 7) u24 24) u55 55),(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,⟨Z1481,Z2992,Z1481,Z1481⟩⟩,⟨⟨(R Z349 u72 72),Z2102,Z3688,(R Z349 u72 72)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u112 Z2359 112),Z4028,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1262,Z2756,Z1262,Z1262⟩,⟨(R Z1552 u96 96),(R Z3096 u59 59),(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u79 Z539 79),(R Z2191 u59 59),Z3787,(R u79 Z539 79)⟩,⟨(R Z967 u81 81),Z2488,(R (R Z4068 u32 32) u96 96),(R Z967 u81 81)⟩,⟨Z1341,(R u127 (R u119 Z2840 119) 127),Z1341,Z1341⟩,⟨Z1781,Z3222,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1886,Z3341,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z645 79),Z2257,Z3858,(R u79 Z645 79)⟩,⟨(R Z1075 u81 81),Z2647,Z4129,(R Z1075 u81 81)⟩,⟨Z1440,Z2948,Z1440,Z1440⟩⟩,⟨⟨(R u65 Z237 65),Z1969,Z3589,(R u65 Z237 65)⟩,⟨(R u79 Z751 79),Z2320,(R (R Z3925 u32 32) u96 96),(R u79 Z751 79)⟩,⟨(R u119 Z1165 119),(R (R Z2721 u55 55) u61 61),(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2998,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z441 65),(R Z2112 u97 97),Z3722,(R u65 Z441 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u112 Z2368 112),(R (R Z4035 u32 32) u96 96),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1277,(R Z2779 u50 50),Z1277,Z1277⟩,⟨(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),Z3117,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50)⟩⟩,⟨⟨Z546,Z2198,Z3801,Z546⟩,⟨(R u82 Z998 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4075 u32 32) u96 96),(R u82 Z998 82)⟩,⟨(R Z1367 u59 59),(R u127 (R u119 Z2847 119) 127),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z1791,(R (R Z3226 u125 125) u128 128),Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1894,Z3536,(R u65 Z128 65)⟩,⟨(R u79 Z656 79),(R u112 Z2267 112),Z3863,(R u79 Z656 79)⟩,⟨(R u82 Z1113 82),Z2678,Z4159,(R u82 Z1113 82)⟩,⟨Z1447,(R (R Z2961 u123 123) u125 125),Z1447,Z1447⟩⟩,⟨⟨Z283,(R u119 Z2003 119),Z3596,Z283⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R (R Z2326 u111 111) u125 125),Z3944,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u119 Z1174 119),(R u119 Z2727 119),(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1509,(R Z3015 u114 114),Z1509,Z1509⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2145 98),Z3737,(R u65 Z449 65)⟩,⟨Z951,Z2380,Z4044,Z951⟩,⟨(R Z1286 u81 81),Z2794,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3122 u123 123) u128 128),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z2217 u111 111) u123 123),Z3817,(R u79 Z555 79)⟩,⟨Z1023,Z2610,Z4103,Z1023⟩,⟨Z1381,(R u119 Z2855 119),Z1381,Z1381⟩,⟨(R Z1796 u97 97),(R u63 Z3246 63),(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨Z194,(R Z1903 u97 97),Z3543,Z194⟩,⟨(R u79 Z660 79),Z2285,Z3875,(R u79 Z660 79)⟩,⟨Z1126,Z2691,Z1126,Z1126⟩,⟨(R Z1471 u61 61),Z2966,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u79 Z341 79),Z2064,Z3682,(R u79 Z341 79)⟩,⟨(R u79 Z804 79),Z2339,Z3956,(R u79 Z804 79)⟩,⟨Z1235,(R u119 Z2739 119),Z1235,Z1235⟩,⟨Z1535,(R Z3092 u59 59),Z1535,Z1535⟩⟩,⟨⟨Z460,(R u98 Z2157 98),Z3763,Z460⟩,⟨Z962,(R u112 Z2474 112),Z4059,Z962⟩,⟨(R u82 Z1323 82),(R Z2804 u114 114),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1777,(R Z3200 u61 61),Z1777,Z1777⟩⟩,⟨⟨Z562,Z2223,Z3829,Z562⟩,⟨Z1051,(R (R Z2620 u55 55) u59 59),Z4111,Z1051⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2911 u104 104) u128 128),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),(R u63 Z3269 63),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1880,Z3335,(R u65 Z24 65)⟩,⟨Z618,(R u112 Z2254 112),Z3839,Z618⟩,⟨Z1069,Z2636,Z4120,Z1069⟩,⟨Z1428,(R (R Z2934 u59 59) u61 61),Z1428,Z1428⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1948 98),Z3577,(R u65 Z231 65)⟩,⟨Z701,Z2307,Z3884,Z701⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),Z2700,(R (R (R Z1154 u7 7) u24 24) u55 55),(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,⟨Z1490,Z2994,Z1490,Z1490⟩⟩,⟨⟨Z406,Z2103,Z3718,Z406⟩,⟨(R u82 Z906 82),Z2361,Z4029,(R u82 Z906 82)⟩,⟨Z1268,Z2757,Z1268,Z1268⟩,⟨(R u63 Z1566 63),Z3111,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z2193 u59 59),Z3789,(R u79 Z543 79)⟩,⟨(R Z969 u81 81),Z2499,(R (R Z4069 u32 32) u96 96),(R Z969 u81 81)⟩,⟨(R Z1363 u59 59),(R u127 (R u119 Z2841 119) 127),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z1782,Z3223,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1887,Z3410,(R u65 Z125 65)⟩,⟨(R u79 Z646 79),(R u112 Z2261 112),Z3859,(R u79 Z646 79)⟩,⟨(R u82 Z1103 82),Z2652,Z4154,(R u82 Z1103 82)⟩,⟨(R Z1441 u96 96),Z2958,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1984 u7 7) u55 55),Z3591,(R u65 Z238 65)⟩,⟨(R u79 Z752 79),(R (R Z2323 u111 111) u125 125),Z3928,(R u79 Z752 79)⟩,⟨Z1167,(R (R Z2722 u55 55) u61 61),Z1167,Z1167⟩,⟨(R (R Z1499 u95 95) u125 125),Z3003,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2114 u97 97),Z3724,(R u65 Z443 65)⟩,⟨Z917,(R u112 Z2369 112),Z4038,Z917⟩,⟨Z1280,Z2787,Z1280,Z1280⟩,⟨(R u98 Z1735 98),(R (R Z3118 u123 123) u128 128),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z550 79),Z2200,Z3803,(R u79 Z550 79)⟩,⟨(R u82 Z1000 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4076 u32 32) u96 96),(R u82 Z1000 82)⟩,⟨Z1369,(R u127 (R u119 Z2849 119) 127),Z1369,Z1369⟩,⟨Z1792,(R (R Z3227 u125 125) u128 128),Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1898,Z3538,(R u65 Z129 65)⟩,⟨(R u79 Z657 79),(R u112 Z2268 112),Z3866,(R u79 Z657 79)⟩,⟨(R u82 Z1115 82),Z2681,Z4162,(R u82 Z1115 82)⟩,⟨Z1455,(R Z2962 u123 123),Z1455,Z1455⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R (R Z2006 u104 104) u111 111),Z3620,(R (R Z295 u66 66) u72 72)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R Z2328 u111 111) u125 125),(R (R Z3946 u32 32) u96 96),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R Z1176 u95 95),(R u119 Z2729 119),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1510,(R Z3016 u114 114),Z1510,Z1510⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2148 98),Z3738,(R u65 Z450 65)⟩,⟨Z952,(R u63 Z2394 63),Z4047,Z952⟩,⟨(R u18 Z1297 18),Z2795,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1746,Z3177,Z1746,Z1746⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z2219 u111 111) u123 123),Z3826,(R u79 Z556 79)⟩,⟨Z1027,(R (R Z2615 u55 55) u59 59),Z4104,Z1027⟩,⟨(R (R Z1389 u95 95) u123 123),Z2859,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z1798 u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z1798 u97 97),(R Z1798 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z1904 u97 97),Z3553,(R u65 Z221 65)⟩,⟨Z663,(R Z2297 u61 61),Z3880,Z663⟩,⟨Z1129,Z2693,Z1129,Z1129⟩,⟨(R Z1473 u61 61),Z2972,(R Z1473 u61 61),(R Z1473 u61 61)⟩⟩,⟨⟨(R u79 Z343 79),Z2076,Z3683,(R u79 Z343 79)⟩,⟨(R u112 (R u79 Z807 79) 112),(R u112 Z2356 112),(R (R Z4019 u32 32) u96 96),(R u112 (R u79 Z807 79) 112)⟩,⟨Z1245,(R Z2751 u125 125),Z1245,Z1245⟩,⟨Z1536,(R Z3093 u59 59),Z1536,Z1536⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z2160 98),Z3765,(R Z510 u66 66)⟩,⟨Z963,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z4060,Z963⟩,⟨(R u82 Z1325 82),(R Z2805 u114 114),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1778,(R Z3201 u61 61),Z1778,Z1778⟩⟩,⟨⟨Z597,Z2227,Z3830,Z597⟩,⟨Z1057,(R u119 Z2621 119),Z4113,Z1057⟩,⟨Z1394,Z2912,Z1394,Z1394⟩,⟨(R (R Z1850 u68 68) u104 104),Z3317,(R (R Z1850 u68 68) u104 104),(R (R Z1850 u68 68) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1881,Z3337,(R u65 Z25 65)⟩,⟨Z625,(R u112 Z2255 112),Z3840,Z625⟩,⟨(R Z1072 u81 81),(R u119 Z2639 119),Z4127,(R Z1072 u81 81)⟩,⟨Z1429,(R (R Z2935 u59 59) u61 61),Z1429,Z1429⟩⟩,⟨⟨(R u65 Z232 65),(R Z1955 u104 104),Z3578,(R u65 Z232 65)⟩,⟨Z704,Z2309,Z3885,Z704⟩,⟨(R (R Z1155 u7 7) u55 55),Z2706,(R (R Z1155 u7 7) u55 55),(R (R Z1155 u7 7) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2995,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z429,Z2106,Z3719,Z429⟩,⟨(R u82 Z907 82),Z2363,Z4031,(R u82 Z907 82)⟩,⟨Z1273,Z2767,Z1273,Z1273⟩,⟨(R u63 Z1568 63),Z3112,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z2195 u59 59),Z3791,(R u79 Z544 79)⟩,⟨Z970,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4073 u32 32) u96 96),Z970⟩,⟨(R Z1364 u59 59),(R u127 (R u119 Z2843 119) 127),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z1789,(R (R Z3224 u125 125) u128 128),Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1892,Z3488,(R u65 Z126 65)⟩,⟨(R u79 Z647 79),(R u112 Z2262 112),Z3860,(R u79 Z647 79)⟩,⟨(R u82 Z1107 82),Z2654,Z4155,(R u82 Z1107 82)⟩,⟨(R Z1442 u96 96),(R (R Z2959 u123 123) u125 125),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u119 Z1996 119),Z3594,(R u65 Z239 65)⟩,⟨(R u79 Z755 79),(R Z2324 u111 111),Z3930,(R u79 Z755 79)⟩,⟨(R u119 Z1168 119),(R (R Z2724 u55 55) u61 61),(R u119 Z1168 119),(R u119 Z1168 119)⟩,⟨Z1500,Z3004,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z446 65),(R Z2115 u97 97),Z3733,(R u65 Z446 65)⟩,⟨Z926,(R u112 Z2370 112),Z4039,Z926⟩,⟨(R Z1282 u81 81),Z2788,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u98 Z1736 98),(R (R Z3119 u123 123) u128 128),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z551 79),Z2205,Z3805,(R u79 Z551 79)⟩,⟨(R u82 Z1007 82),Z2594,(R (R Z4077 u32 32) u96 96),(R u82 Z1007 82)⟩,⟨Z1370,(R u127 (R u119 Z2850 119) 127),Z1370,Z1370⟩,⟨(R Z1794 u97 97),(R u63 Z3235 63),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1900 u97 97),Z3539,(R u65 Z130 65)⟩,⟨(R u79 Z658 79),Z2273,Z3873,(R u79 Z658 79)⟩,⟨(R u82 Z1119 82),Z2682,Z4163,(R u82 Z1119 82)⟩,⟨(R Z1469 u61 61),(R (R Z2964 u123 123) u125 125),(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),(R u40 Z2014 40),Z3632,(R (R Z299 u66 66) u72 72)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2329,Z3949,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R (R Z1232 u72 72) u96 96),(R u119 Z2730 119),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨Z1533,(R Z3017 u114 114),Z1533,Z1533⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2151 98),Z3739,(R u65 Z452 65)⟩,⟨Z960,(R u63 Z2396 63),(R (R Z4050 u32 32) u96 96),Z960⟩,⟨(R u82 Z1316 82),Z2799,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1763,(R Z3198 u61 61),Z1763,Z1763⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z2221 u111 111) u123 123),Z3827,(R u79 Z557 79)⟩,⟨Z1038,(R (R Z2616 u55 55) u59 59),Z4108,Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),Z2870,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1827 98),(R u63 Z3265 63),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R u40 (R u34 Z1917 34) 40),Z3572,(R u65 Z225 65)⟩,⟨Z664,(R Z2299 u61 61),Z3881,Z664⟩,⟨Z1140,(R Z2696 u114 114),Z1140,Z1140⟩,⟨Z1478,Z2977,Z1478,Z1478⟩⟩,⟨⟨(R u79 Z344 79),Z2091,Z3684,(R u79 Z344 79)⟩,⟨(R u112 (R u79 Z810 79) 112),(R u112 Z2357 112),Z4023,(R u112 (R u79 Z810 79) 112)⟩,⟨Z1248,Z2753,Z1248,Z1248⟩,⟨(R Z1547 u96 96),(R Z3094 u59 59),(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩,⟨⟨Z512,(R u98 Z2161 98),Z3784,Z512⟩,⟨(R Z964 u81 81),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z4061,(R Z964 u81 81)⟩,⟨(R u82 Z1329 82),(R u127 (R u119 Z2834 119) 127),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1779,Z3220,Z1779,Z1779⟩⟩,⟨⟨Z610,Z2233,Z3833,Z610⟩,⟨Z1058,Z2623,Z4114,Z1058⟩,⟨Z1404,Z2922,Z1404,Z1404⟩,⟨Z1852,Z3328,Z1852,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1882,Z3339,(R u65 Z28 65)⟩,⟨Z628,(R u112 Z2256 112),Z3841,Z628⟩,⟨(R Z1074 u81 81),(R Z2644 u123 123),Z4128,(R Z1074 u81 81)⟩,⟨Z1430,(R (R Z2938 u59 59) u61 61),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z233 65),Z1958,Z3579,(R u65 Z233 65)⟩,⟨Z713,Z2311,Z3886,Z713⟩,⟨(R u119 Z1162 119),Z2707,(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2997,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z437 65),Z2109,Z3721,(R u65 Z437 65)⟩,⟨(R u82 Z910 82),(R u112 Z2367 112),Z4034,(R u82 Z910 82)⟩,⟨Z1274,Z2768,Z1274,Z1274⟩,⟨(R u63 Z1571 63),Z3113,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z2196 u59 59),Z3792,(R u79 Z545 79)⟩,⟨(R u82 Z997 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4074 u32 32) u96 96),(R u82 Z997 82)⟩,⟨(R Z1366 u59 59),(R u127 (R u119 Z2846 119) 127),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z1790,(R (R Z3225 u125 125) u128 128),Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1893,Z3496,(R u65 Z127 65)⟩,⟨(R u79 Z648 79),(R u112 Z2266 112),Z3861,(R u79 Z648 79)⟩,⟨(R u82 Z1109 82),Z2656,Z4158,(R u82 Z1109 82)⟩,⟨(R Z1446 u96 96),(R (R Z2960 u123 123) u125 125),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨Z244,(R u119 Z2000 119),Z3595,Z244⟩,⟨(R u79 Z761 79),(R (R Z2325 u111 111) u125 125),Z3934,(R u79 Z761 79)⟩,⟨(R u119 Z1171 119),(R (R Z2726 u55 55) u61 61),(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨Z1507,(R Z3013 u114 114),Z1507,Z1507⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z2131 34),Z3735,(R u65 Z447 65)⟩,⟨Z935,(R u112 Z2371 112),Z4040,Z935⟩,⟨(R Z1285 u81 81),Z2793,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u98 Z1739 98),(R (R Z3120 u123 123) u128 128),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z554,Z2211,Z3806,Z554⟩,⟨(R u82 Z1011 82),Z2598,(R (R Z4078 u32 32) u96 96),(R u82 Z1011 82)⟩,⟨Z1375,(R u127 (R u119 Z2852 119) 127),Z1375,Z1375⟩,⟨(R Z1795 u97 97),(R u63 Z3236 63),(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z1901 u97 97),Z3540,(R Z139 u68 68)⟩,⟨(R u79 Z659 79),Z2276,Z3874,(R u79 Z659 79)⟩,⟨(R u82 Z1120 82),Z2690,Z4164,(R u82 Z1120 82)⟩,⟨(R Z1470 u61 61),Z2965,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u79 Z340 79),(R u40 (R u8 Z2021 8) 40),Z3641,(R u79 Z340 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2336,Z3955,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1233 u72 72) u96 96),Z2736,(R (R Z1233 u72 72) u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨Z1534,Z3071,Z1534,Z1534⟩⟩,⟨⟨Z455,(R u98 Z2154 98),Z3741,Z455⟩,⟨Z961,(R u63 Z2399 63),Z4053,Z961⟩,⟨(R u82 Z1319 82),(R Z2802 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1766,(R Z3199 u61 61),Z1766,Z1766⟩⟩,⟨⟨Z558,(R (R Z2222 u111 111) u123 123),Z3828,Z558⟩,⟨Z1039,(R (R Z2619 u55 55) u59 59),Z4109,Z1039⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2881 u24 24) u55 55),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1828 98),(R u63 Z3266 63),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R u98 Z1936 98),Z3574,(R u65 Z226 65)⟩,⟨Z669,(R Z2300 u61 61),Z3882,Z669⟩,⟨(R (R Z1151 u24 24) u55 55),(R Z2697 u114 114),(R (R Z1151 u24 24) u55 55),(R (R Z1151 u24 24) u55 55)⟩,⟨Z1479,Z2978,Z1479,Z1479⟩⟩,⟨⟨(R u79 Z346 79),Z2097,Z3686,(R u79 Z346 79)⟩,⟨(R u112 Z816 112),(R u112 Z2358 112),Z4024,(R u112 Z816 112)⟩,⟨(R Z1256 u17 17),Z2755,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z1549 u96 96),(R Z3095 u59 59),(R Z1549 u96 96),(R Z1549 u96 96)⟩⟩,⟨⟨Z522,Z2170,Z3786,Z522⟩,⟨(R Z966 u81 81),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),(R (R Z4067 u32 32) u96 96),(R Z966 u81 81)⟩,⟨(R u82 Z1332 82),(R u127 (R u119 Z2837 119) 127),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1780,Z3221,Z1780,Z1780⟩⟩,⟨⟨(R Z613 u68 68),(R u112 Z2250 112),Z3835,(R Z613 u68 68)⟩,⟨Z1063,(R u119 Z2626 119),Z4118,Z1063⟩,⟨Z1423,Z2932,Z1423,Z1423⟩,⟨Z1860,Z3331,Z1860,Z1860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
