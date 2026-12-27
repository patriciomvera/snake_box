import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (lf 88521357582479) (lf 56630151012359) (lf 127008761233574)) (node (node (lf 25840603766799) (lf 131951865233436) (lf 25840603766799) (lf 25840603766799)) (lf 12416524455) (lf 15906611405) (lf 13577380161131920359472)) (node (lf 14161191059) (lf 62125695688749) (lf 6241853525) (lf 8657969249)) (node (lf 32437673631771) (lf 12282388647) (lf 6241869853) (lf 3473719))) (node (node (node (lf 13355786375) (lf 3424627) (lf 13355786375) (lf 13355786375)) (lf 53328528744465) (lf 1035945575462789254) (lf 128108608430249)) (node (node (lf 96216999387271) (lf 113261912113206) (lf 96216999387271) (lf 96216999387271)) (lf 58827026554891) (lf 13893189774) (lf 133605898215603)) (node (lf 17044108140551) (lf 63225610018867) (lf 47834326425623) (lf 3326221)) (node (lf 87421711769739) (lf 136901614297241) (lf 995415378645057692) (lf 3227973))) (node (node (node (lf 900812294652502150) (lf 3441023) (lf 900812294652502150) (lf 900812294652502150)) (lf 160532187676712) (lf 58829174317131) (lf 130307900137643)) (node (node (lf 7600842271574581174406) (lf 136351925076026) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 4094009387) (lf 53331750363153) (lf 134706483601589)) (node (lf 100615582834823) (lf 837769598330101906) (lf 53332287348761) (lf 3522847)) (node (lf 8043618172539944263818) (lf 846779546229620890) (lf 106390194929471084095537232) (lf 3293523))) (node (node (node (lf 11476885643) (lf 100065759117336) (lf 11476885643) (lf 11476885643)) (lf 127005875314855) (lf 129206509461643) (lf 7315497005)) (node (node (lf 6493974569610265067656) (lf 119861129461846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 25841409253391) (lf 133605361361107) (lf 136905574121656)) (node (lf 48932092846103) (lf 16443187381) (lf 12765570287405265141786) (lf 3162411)) (node (lf 6936696433977169445004) (lf 1433759) (lf 16242229475) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (lf 10671546511) (lf 12027736550504451858438) (lf 62129454243881)) (node (node (lf 43432789794827) (lf 1294366) (lf 43432789794827) (lf 43432789794827)) (lf 11879653513) (lf 1695823) (lf 16175136944)) (node (lf 12013756563) (lf 11216124826914660876304) (lf 7852433429) (lf 3227907)) (node (lf 50031738724379) (lf 828762948696850582) (lf 6241820701) (lf 3277113))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 88521357631641) (lf 7047028807) (lf 136904835670185)) (node (node (lf 113811198713999) (lf 126456051843126) (lf 113811198713999) (lf 113811198713999)) (lf 129204361732267) (lf 62127843434573) (lf 133605831098546)) (node (lf 30238650327059) (lf 63225610002451) (lf 12617996332616565440534) (lf 3522833)) (node (lf 102814874558603) (lf 1116994424628740264) (lf 6510338127) (lf 3162439))) (node (node (node (lf 1812062219) (lf 85771570872336) (lf 1812062219) (lf 1812062219)) (lf 12081004712) (lf 58829174300683) (lf 1062978719843958954)) (node (node (lf 26940249612303) (lf 1835104) (lf 26940249612303) (lf 26940249612303)) (lf 11879686315) (lf 63227757764691) (lf 2039929)) (node (lf 118209782145171) (lf 1482805) (lf 53332287332377) (lf 3277089)) (node (lf 51129237069837) (lf 33539064438813) (lf 1843420) (lf 3424599))) (node (node (node (lf 9887797121271134789642) (lf 117657945423896) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 819750800968704134) (lf 1053955576194228362) (lf 130307900154029)) (node (node (lf 792721505079378056) (lf 131956025983066) (lf 792721505079378056) (lf 792721505079378056)) (lf 1360112928808026126) (lf 120410953375891) (lf 7315628093)) (node (lf 84122774184073) (lf 1499191) (lf 120960977617098) (lf 3440943)) (node (lf 8117414155484147122316) (lf 696397) (lf 57731273482279) (lf 3514795)))) (node (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (lf 18144022470673) (lf 127008023060679) (lf 13282160193960348811304)) (node (node (lf 43433863536647) (lf 123155906297886) (lf 43433863536647) (lf 43433863536647)) (lf 15637749897) (lf 43435743043599) (lf 63228563054643)) (node (lf 86321931657363) (lf 132503030849705) (lf 16443482325) (lf 3326211)) (node (lf 50029859659787) (lf 66524279136281) (lf 123709890977949) (lf 3440955))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (lf 123705863954585) (lf 7047159881) (lf 1925227)) (node (node (lf 96217938911367) (lf 1523770) (lf 96217938911367) (lf 96217938911367)) (lf 129205167055019) (lf 44535523123217) (lf 66528306159669)) (node (lf 47830836371463) (lf 11289920815357093109778) (lf 14430126230) (lf 3277083)) (node (lf 120407194820755) (lf 33539064422427) (lf 6376087583) (lf 3342667))) (node (node (node (lf 5033385995) (lf 1179664) (lf 5033385995) (lf 5033385995)) (lf 56628540153895) (lf 120410416455883) (lf 1941613)) (node (node (lf 82209907429036952849072140) (lf 1982578) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906250925) (lf 63227757748243) (lf 13872528070710125199416)) (node (lf 6715326495144419672198) (lf 7852204085) (lf 66526963769369) (lf 3227941)) (node (lf 86322065875085) (lf 103916399665309) (lf 1843360) (lf 3359067))) (node (node (node (lf 112710479093899) (lf 136349643374616) (lf 112710479093899) (lf 112710479093899)) (lf 3288670247) (lf 5436448843) (lf 131957301805228)) (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 981902380739747986) (lf 1711438234393477180)) (node (lf 101715631349897) (lf 1396146674501828646) (lf 120410617757850) (lf 3211569)) (node (lf 18144022454287) (lf 1745101) (lf 1612345848116068390) (lf 3309923)))) (node (node (node (node (lf 4764917767) (lf 3506545) (lf 4764917767) (lf 4764917767)) (lf 53328528793617) (lf 127007486173319) (lf 132506789404873)) (node (node (lf 87420906365067) (lf 136350046027806) (lf 87420906365067) (lf 87420906365067)) (lf 58827026571307) (lf 12322848423038629232654) (lf 1666395090623021106)) (node (lf 954862087250813074) (lf 797232803100295312) (lf 1761367) (lf 3514795)) (node (lf 85231410240267290920763402) (lf 11511308765289616048152) (lf 123709890863261) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (lf 123705863938193) (lf 15638012041) (lf 1630362445917274154)) (node (node (lf 6420178585566483398790) (lf 123157785346106) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1053937981860438154) (lf 62128917192781) (lf 8121131061)) (node (lf 100615582834835) (lf 133602810945683) (lf 53332287348821) (lf 3408159)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 1843297) (lf 3457359))) (node (node (node (lf 13624254603) (lf 126453501706256) (lf 13624254603) (lf 13624254603)) (lf 56628540137479) (lf 120410282221707) (lf 7315742797)) (node (node (lf 88520417992841) (lf 126457662455886) (lf 88520417992841) (lf 88520417992841)) (lf 8707709976289488486540) (lf 12470512453668838203410) (lf 136905574121656)) (node (lf 1253401) (lf 12148170901) (lf 51133398212635) (lf 3162407)) (node (lf 121508719763613) (lf 1532079) (lf 194621209362531) (lf 3490139))) (node (node (node (lf 918828892453707914) (lf 113260167282716) (lf 918828892453707914) (lf 918828892453707914)) (lf 3825606697) (lf 5436448781) (lf 62129454063665)) (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 11745419407) (lf 1744981) (lf 1056881)) (node (lf 828746454143238280) (lf 12416639155) (lf 6510321755) (lf 3309875)) (node (lf 10551960966121102983182) (lf 56630151028807) (lf 127008828350631) (lf 3457383))))) (node (node (node (node (node (lf 141838208024582) (lf 3309929) (lf 141838208024582) (lf 141838208024582)) (lf 10805829783) (lf 56630687883271) (lf 1908841)) (node (node (lf 43432789811215) (lf 136349911810076) (lf 43432789811215) (lf 43432789811215)) (lf 11342766217) (lf 14832738445) (lf 16175169768)) (node (lf 10403111059) (lf 62125695688745) (lf 7852466261) (lf 3162371)) (node (lf 50029859676187) (lf 12282388631) (lf 6510321749) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3506547) (lf 10134610055) (lf 10134610055)) (lf 10625473221738958618640) (lf 1646665) (lf 136905372803273)) (node (node (lf 113809185431687) (lf 117659958689846) (lf 113809185431687) (lf 113809185431687)) (lf 58827831861259) (lf 13893157006) (lf 134156727894226)) (node (lf 30238650343447) (lf 63225878454323) (lf 12617996333166656897094) (lf 3211535)) (node (lf 120407194837147) (lf 136901614280857) (lf 1008927826794610844) (lf 3260741))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (lf 1417385) (lf 58829979623499) (lf 129207851638955)) (node (node (lf 7600842271574514024582) (lf 1687630) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 7315234859) (lf 62128917192721) (lf 136905641074869)) (node (lf 118207768879239) (lf 1089973376620331187) (lf 66526426882121) (lf 3178785)) (node (lf 8043618172539877081226) (lf 1548349) (lf 106390194929471084095537184) (lf 3342675))) (node (node (node (lf 13624369291) (lf 102264782405656) (lf 13624369291) (lf 13624369291)) (lf 127005875364007) (lf 129207314768011) (lf 13429734148749316948012)) (node (node (lf 720655664502898824) (lf 123159664394326) (lf 720655664502898824) (lf 720655664502898824)) (lf 1360113478899417126) (lf 120410819158163) (lf 7852630109)) (node (lf 48932092911641) (lf 12685058197) (lf 121510733439179) (lf 3244331)) (node (lf 8117288054694580748428) (lf 102266796621982) (lf 16242262243) (lf 3375457)))) (node (node (node (node (lf 9799024774) (lf 3457387) (lf 9799024774) (lf 9799024774)) (lf 720663361889681550) (lf 118211393167559) (lf 66527500755017)) (node (node (lf 43433863536651) (lf 113260301500446) (lf 43433863536651) (lf 43433863536651)) (lf 15637815465) (lf 44535523139655) (lf 1990771)) (node (lf 14161240211) (lf 97318524526737) (lf 14832804051) (lf 3260675)) (node (lf 32437673615379) (lf 1515577) (lf 105180088500219139439820828) (lf 3309881))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (lf 88521357631633) (lf 5973352521) (lf 1080992019110232232)) (node (node (lf 96217938911371) (lf 128655075131446) (lf 96217938911371) (lf 96217938911371)) (lf 102815948431499) (lf 44535523155985) (lf 2007157)) (node (lf 47830836371475) (lf 63225878437907) (lf 118211661586583) (lf 3375385)) (node (lf 120407060603019) (lf 1531963) (lf 6510338079) (lf 3342663))) (node (node (node (lf 2885804043) (lf 86871082516496) (lf 2885804043) (lf 2885804043)) (lf 1368103) (lf 58829979607051) (lf 129758144315562)) (node (node (lf 44532435656719) (lf 1884262) (lf 44532435656719) (lf 44532435656719)) (lf 12684992683) (lf 63228026200147) (lf 66528306077785)) (node (lf 118208171532423) (lf 3825639475) (lf 66526426865689) (lf 3293473)) (node (lf 85837127663781805736280084) (lf 4094124077) (lf 15101296800) (lf 3473751))) (node (node (node (lf 86321394720907) (lf 119856968712216) (lf 86321394720907) (lf 86321394720907)) (lf 1035923583082487942) (lf 1053962173263995018) (lf 132507057627309)) (node (node (lf 792721505079361672) (lf 136354072559706) (lf 792721505079361672) (lf 792721505079361672)) (lf 97318524510375) (lf 133605092909203) (lf 1711438234930479196)) (node (lf 101715094462613) (lf 31339772796951) (lf 990912328639266970) (lf 3457327)) (node (lf 8117414157133615890572) (lf 178126521466952) (lf 57731273252903) (lf 3539297)))) (node (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (lf 53328528793629) (lf 118210990497927) (lf 13282196222757367775272)) (node (node (lf 43433863667727) (lf 126454441230366) (lf 43433863667727) (lf 43433863667727)) (lf 8560118009301034123400) (lf 12322848423588720623686) (lf 1666395641519816786)) (node (lf 117108257235091) (lf 132503030849681) (lf 14832803989) (lf 3350935)) (node (lf 50031738740763) (lf 66524279119897) (lf 121510733455517) (lf 3473723))) (node (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (lf 123705863954577) (lf 5973286921) (lf 59930564976683)) (node (node (lf 113810124955783) (lf 113262180548666) (lf 113810124955783) (lf 113810124955783)) (lf 129204361715851) (lf 62128917192783) (lf 7852679253)) (node (lf 47832447049751) (lf 133602945179827) (lf 118211594469526) (lf 3490077)) (node (lf 102815008776331) (lf 32439015923739) (lf 6376054863) (lf 3359055))) (node (node (node (lf 5033517067) (lf 113259361976336) (lf 5033517067) (lf 5033517067)) (lf 30239724199943) (lf 129206509478091) (lf 7584194667)) (node (node (lf 82209907429036952849072136) (lf 2031736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 63228026183699) (lf 13872528070710125068344)) (node (lf 7895918115861830975622) (lf 7852236853) (lf 66526426767385) (lf 3260709)) (node (lf 121506572230805) (lf 103916399599773) (lf 1859683) (lf 3391835))) (node (node (node (lf 95118293082253) (lf 86871887822876) (lf 95118293082253) (lf 95118293082253)) (lf 3825541159) (lf 6241755211) (lf 1974385)) (node (node (lf 1812127763) (lf 133055940280416) (lf 1812127763) (lf 1812127763)) (lf 97318524477583) (lf 1089988771796639890) (lf 1056863)) (node (lf 6789122479188201341064) (lf 1396146674501828630) (lf 1810525) (lf 3244337)) (node (lf 18144022421519) (lf 14228750536) (lf 1612345298024710182) (lf 3342691)))) (node (node (node (node (lf 9597689991) (lf 3539313) (lf 9597689991) (lf 9597689991)) (lf 18143888220177) (lf 127008023044231) (lf 132506789404841)) (node (node (lf 96216999387275) (lf 1425454) (lf 96216999387275) (lf 96216999387275)) (lf 58827831877675) (lf 113813078204559) (lf 134706483716307)) (node (lf 954862087519248530) (lf 1080961229026328744) (lf 48934106587207) (lf 3547567)) (node (lf 85232590831888008332066826) (lf 101717107974297) (lf 1008927827197329612) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (lf 123705863905425) (lf 127556839325832) (lf 1630361895557480490)) (node (node (lf 7600770206283894702214) (lf 126456320278586) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1053944578930204810) (lf 53331750395921) (lf 13724918087124272185396)) (node (lf 118207768879251) (lf 133603213631667) (lf 66526426882133) (lf 3440927)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 53332555800609) (lf 3490127))) (node (node (node (lf 10403045515) (lf 131951059927056) (lf 10403045515) (lf 10403045515)) (lf 10847144907794660253702) (lf 129206375243915) (lf 7315742765)) (node (node (lf 97316511015049) (lf 128656685744206) (lf 97316511015049) (lf 97316511015049)) (lf 1433647) (lf 120410953392339) (lf 16712106168)) (node (lf 48929945346069) (lf 16443154611) (lf 12765570287955625001034) (lf 3211559)) (node (lf 121506572181645) (lf 1532063) (lf 194621209395299) (lf 3539291))) (node (node (node (lf 1171471) (lf 119857237147676) (lf 1171471) (lf 1171471)) (lf 7046832169) (lf 7315628109) (lf 13577380161132188991568)) (node (node (lf 5570256915) (lf 136354877866086) (lf 5570256915) (lf 5570256915)) (lf 792729753094504590) (lf 5973385299) (lf 1056865)) (node (lf 828750302635278472) (lf 101717107957927) (lf 53332555816989) (lf 3359031)) (node (lf 10551960966121102950414) (lf 56630687899719) (lf 127558852821190) (lf 3506535))))) (node (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (lf 10805829775) (lf 12027664488512367419398) (lf 66528037642343)) (node (node (lf 43433863553039) (lf 100066161770526) (lf 43433863553039) (lf 43433863553039)) (lf 15637749927) (lf 15906480269) (lf 132506990739632)) (node (lf 12013723795) (lf 62125695688721) (lf 7852499029) (lf 3187075)) (node (lf 32437539397651) (lf 100617327796375) (lf 6510321741) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (lf 10625756950164884619280) (lf 5436416071) (lf 136905372803241)) (node (node (lf 96217938927759) (lf 119858981978166) (lf 96217938927759) (lf 96217938927759)) (lf 10994736874783114616842) (lf 113813011087502) (lf 134156727894194)) (node (lf 47830836387863) (lf 32439284424723) (lf 12617996333166656897046) (lf 3244303)) (node (lf 102814874558611) (lf 136901614182553) (lf 6510338139) (lf 3293509))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (lf 1482921) (lf 58829979639883) (lf 129758144512202)) (node (node (lf 1187857) (lf 1753174) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 1728595) (lf 134706416484532)) (node (lf 118209782161559) (lf 1089971177462849682) (lf 66526426882073) (lf 3211553)) (node (lf 1286173) (lf 33539064504349) (lf 106390194929471084095471648) (lf 3359063))) (node (node (node (lf 13624500363) (lf 1245208) (lf 13624500363) (lf 13624500363)) (lf 127005338427527) (lf 1053962173398221003) (lf 132507057873101)) (node (node (lf 792713258540826760) (lf 136353804124246) (lf 792713258540826760) (lf 792713258540826760)) (lf 1360113478899417102) (lf 133604958691475) (lf 7852630077)) (node (lf 84628054252200188107210772) (lf 16443220149) (lf 121510733373595) (lf 3309867)) (node (lf 8117414157133615939732) (lf 630857) (lf 1892455) (lf 3440993)))) (node (node (node (node (lf 1105927) (lf 3539307) (lf 1105927) (lf 1105927)) (lf 1318945) (lf 127007486189767) (lf 66527500754985)) (node (node (lf 25840603750407) (lf 117658348077086) (lf 25840603750407) (lf 25840603750407)) (lf 12416524425) (lf 44535523139599) (lf 64329148555315)) (node (lf 14161436819) (lf 132503030849709) (lf 16443416787) (lf 3285391)) (node (lf 50029859659795) (lf 66524279136309) (lf 123709890978005) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (lf 123705863954589) (lf 7047094345) (lf 1117020816129196200)) (node (node (lf 113810124955787) (lf 131953610063926) (lf 113810124955787) (lf 113810124955787)) (lf 129205167038635) (lf 53331750412361) (lf 8121131123)) (node (lf 47832446984211) (lf 11289668611578937106450) (lf 14430126278) (lf 3522841)) (node (lf 120409073885339) (lf 33539064487979) (lf 6376087639) (lf 3162443))) (node (node (node (lf 5033287691) (lf 100065222246416) (lf 5033287691) (lf 5033287691)) (lf 30239724216359) (lf 12175328513094859710474) (lf 1062978719843958954)) (node (node (lf 44533509398543) (lf 1917034) (lf 44533509398543) (lf 44533509398543)) (lf 15906218155) (lf 63228026216531) (lf 66528306077753)) (node (lf 118209782210711) (lf 4094074931) (lf 66526963769417) (lf 3178789)) (node (lf 85837127663781805736280076) (lf 4094124061) (lf 15101296800) (lf 3490135))) (node (node (node (lf 95117487743115) (lf 123155503644696) (lf 95117487743115) (lf 95117487743115)) (lf 1035927981128999046) (lf 1053962173398212746) (lf 131957302050988)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 133605361344659) (lf 1711438234930479164)) (node (lf 101715631349911) (lf 31339772698647) (lf 120960977617050) (lf 3506479)) (node (lf 1302559) (lf 1679561) (lf 1612345848116297798) (lf 3162467)))) (node (node (node (node (lf 4764852231) (lf 3457393) (lf 4764852231) (lf 4764852231)) (lf 18144022437905) (lf 127008023109831) (lf 13282196226605859799080)) (node (node (lf 81605370651179753903570950) (lf 128653464518686) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1400875) (lf 12322848423588720623630) (lf 1666395641519816754)) (node (lf 99516339658901) (lf 132503030833297) (lf 16443416725) (lf 3449251)) (node (lf 50031738707987) (lf 66524279021593) (lf 121510733389981) (lf 3506491))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (lf 88521223381137) (lf 15638012103) (lf 1630362445917470794)) (node (node (lf 113811198697607) (lf 117660227125306) (lf 113811198697607) (lf 113811198697607)) (lf 129205167022219) (lf 53331750412305) (lf 7852679221)) (node (lf 47832446984199) (lf 102816485367955) (lf 14430027926) (lf 3522845)) (node (lf 120407194820747) (lf 1414163272303001642) (lf 6376054815) (lf 3408207))) (node (node (node (lf 10403029131) (lf 119856431841296) (lf 10403029131) (lf 10403029131)) (lf 56628540203047) (lf 113813212455051) (lf 62129722712141)) (node (node (lf 79724190736521) (lf 119860592590926) (lf 79724190736521) (lf 79724190736521)) (lf 15906349229) (lf 12470404365078758055954) (lf 13872528070709319761976)) (node (lf 7896026202252887867526) (lf 12416622771) (lf 1794139) (lf 3309861)) (node (lf 121506572230797) (lf 103916332548268) (lf 63229100089443) (lf 3440987))) (node (node (node (lf 112710479126669) (lf 102265050841116) (lf 112710479126669) (lf 112710479126669)) (lf 2751782921) (lf 6241787981) (lf 62129722695761)) (node (node (lf 3422740499) (lf 136354475212896) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 1089990970819895442) (lf 25636634718)) (node (lf 720660063086346376) (lf 1396146674501730326) (lf 53332555817045) (lf 3162419)) (node (lf 17044242358287) (lf 1630279) (lf 128108608643271) (lf 3359079)))) (node (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (lf 53328528777241) (lf 963883583378350214) (lf 136904835915977)) (node (node (lf 113809185431691) (lf 102266795671606) (lf 113809185431691) (lf 113809185431691)) (lf 32438747488267) (lf 13893189830) (lf 134706483716275)) (node (lf 1237015) (lf 1466419) (lf 48934106587159) (lf 3383707)) (node (lf 85232590957988797898440714) (lf 136901614297269) (lf 1008927827197329564) (lf 3178821))) (node (node (node (lf 756688309946753158) (lf 3383707) (lf 756688309946753158) (lf 756688309946753158)) (lf 725166411895472272) (lf 1663051) (lf 130307900334283)) (node (node (lf 7600842263877932630150) (lf 128655343566906) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1417261) (lf 62127843418129) (lf 136905641320661)) (node (lf 87421443301511) (lf 133602945163411) (lf 53332287348809) (lf 3473695)) (node (lf 6862900449933387776138) (lf 12550824107) (lf 53332555735073) (lf 3539279))) (node (node (node (lf 11476787339) (lf 85772107743256) (lf 11476787339) (lf 11476787339)) (lf 10847144912192706764806) (lf 129207314800843) (lf 7584194637)) (node (node (lf 97317584773263) (lf 131955220676686) (lf 97317584773263) (lf 97317584773263)) (lf 26941189349391) (lf 133605092925651) (lf 136905574121656)) (node (lf 31338296188951) (lf 12685090997) (lf 12765570287955625000986) (lf 3309863)) (node (lf 121508719730837) (lf 1499311) (lf 133606435250403) (lf 3244381))) (node (node (node (lf 25839664226311) (lf 123155772080156) (lf 25839664226311) (lf 25839664226311)) (lf 7046897705) (lf 14832738507) (lf 13577380161132188991536)) (node (node (lf 5570453523) (lf 131957099724906) (lf 5570453523) (lf 5570453523)) (lf 1450033) (lf 6241820755) (lf 8658034801)) (node (lf 828750302635262088) (lf 101717107957911) (lf 6241869909) (lf 3408183)) (node (lf 10551960965571011592206) (lf 56630687948871) (lf 127558852821158) (lf 3539303))))) (node (node (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (lf 10671579279) (lf 12027736546106405347334) (lf 62129454243913)) (node (node (lf 25840603750411) (lf 102265185058846) (lf 25840603750411) (lf 25840603750411)) (lf 12416589993) (lf 1062970472097464460) (lf 16175169712)) (node (lf 14161207443) (lf 11215841098488869093392) (lf 6241820693) (lf 3195139)) (node (lf 32437539397643) (lf 12282290327) (lf 6510321693) (lf 3211577))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (lf 10625756950164750401552) (lf 5973286983) (lf 132506789159081)) (node (node (lf 113810124972175) (lf 123157516910646) (lf 113810124972175) (lf 113810124972175)) (lf 10994736881380184383498) (lf 53331750412365) (lf 134156727763122)) (node (lf 47832447000599) (lf 63225878470707) (lf 12617996333166656798742) (lf 3490065)) (node (lf 120407060603027) (lf 833265998702641304) (lf 6510338135) (lf 3342661))) (node (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (lf 1482925) (lf 50033081278475) (lf 129758144512170)) (node (node (lf 26939175854089) (lf 1785946) (lf 26939175854089) (lf 26939175854089)) (lf 7315365933) (lf 50033618231379) (lf 136355885252788)) (node (lf 118208171532435) (lf 1089973376486105234) (lf 66526963769429) (lf 3244321)) (node (lf 33537319477275) (lf 4094124085) (lf 106390194929471083827036192) (lf 3408215))) (node (node (node (lf 7453250302387237781643) (lf 113259898847256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 127005875298439) (lf 981897982156300426) (lf 132507057873069)) (node (node (lf 792721505079378060) (lf 123159932829786) (lf 792721505079378060) (lf 792721505079378060)) (lf 1360113478899384334) (lf 133605361377491) (lf 7852499005)) (node (lf 84628054252200188107210760) (lf 16443154581) (lf 120410684874907) (lf 3359023)) (node (lf 8117414157133615939724) (lf 696393) (lf 57731273482311) (lf 3490145)))) (node (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (lf 18144022470681) (lf 113812943986823) (lf 66528037642281)) (node (node (lf 43432789794823) (lf 119857371365406) (lf 43432789794823) (lf 43432789794823)) (lf 15637881001) (lf 44535523106831) (lf 64329148424243)) (node (lf 7748434236364146507923) (lf 97318524493969) (lf 14295916693) (lf 3293443)) (node (lf 32437673615371) (lf 66524279136297) (lf 123709890977997) (lf 3391803))) (node (node (node (lf 9740205152083657170950) (lf 3539321) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 88521357598865) (lf 5436416009) (lf 1117024664621220008)) (node (node (lf 113811198697611) (lf 136351656640566) (lf 113811198697611) (lf 113811198697611)) (lf 129204227498123) (lf 62127843434569) (lf 66528306159701)) (node (lf 30238650327047) (lf 11289920813158069854226) (lf 118211594469526) (lf 3244315)) (node (lf 102815008776339) (lf 33539064487963) (lf 6376087631) (lf 3244363))) (node (node (node (lf 2885902347) (lf 102264245534736) (lf 2885902347) (lf 2885902347)) (lf 56628003282983) (lf 12175328519691929477130) (lf 129207784521898)) (node (node (lf 44533509529617) (lf 1966192) (lf 44533509529617) (lf 44533509529617)) (lf 12685025453) (lf 50033618214931) (lf 13872528070710125199448)) (node (lf 118209782145159) (lf 4094107701) (lf 53332287234073) (lf 3195173)) (node (lf 121506840682651) (lf 4094074909) (lf 15101296800) (lf 3539287))) (node (node (node (lf 112709673787531) (lf 126454038577176) (lf 112709673787531) (lf 112709673787531)) (lf 1384489) (lf 1679437) (lf 130307833036972)) (node (node (lf 1543675923) (lf 128657893703776) (lf 1543675923) (lf 1543675923)) (lf 97318524510351) (lf 1089990970954121427) (lf 1711438234930348092)) (node (lf 101715094462601) (lf 30239992635415) (lf 120960977551514) (lf 3522863)) (node (lf 18144022454295) (lf 1745097) (lf 1612345848116297766) (lf 3260771)))) (node (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (lf 53328528793625) (lf 118211393151111) (lf 136905372803303)) (node (node (lf 81605370723237347941498886) (lf 131951999451166) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 32438747504683) (lf 12322848423588720590862) (lf 1666395641519685682)) (node (lf 117108525703317) (lf 132503030800529) (lf 1098999269653364884) (lf 3482023)) (node (lf 50031738707979) (lf 11511025036863824265240) (lf 123709890928797) (lf 3522875))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (lf 123705863938201) (lf 13490512009) (lf 1630362445917470762)) (node (node (lf 113811198828687) (lf 119859250413626) (lf 113811198828687) (lf 113811198828687)) (lf 837765199746654346) (lf 62127843434513) (lf 8121131093)) (node (lf 87421443301523) (lf 133603213615283) (lf 118211594469526) (lf 3359007)) (node (lf 120409073901723) (lf 1414163272303001626) (lf 6375989279) (lf 3440975))) (node (node (node (lf 11476770955) (lf 123154966773776) (lf 11476770955) (lf 11476770955)) (lf 56628003266567) (lf 129207314784459) (lf 62129722712109)) (node (node (lf 97316511015053) (lf 123159127523406) (lf 97316511015053) (lf 97316511015053)) (lf 15906218125) (lf 12470512451469814947858) (lf 16712106216)) (node (lf 7896026205551422750854) (lf 12685058227) (lf 51133398278171) (lf 3326245)) (node (lf 121506840682637) (lf 1532087) (lf 194620672491619) (lf 3473755))) (node (node (node (lf 918828891648401546) (lf 1277980) (lf 918828891648401546) (lf 918828891648401546)) (lf 7046766631) (lf 7315529805) (lf 62129722695729)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 11745452175) (lf 1089990970954113170) (lf 1056889)) (node (lf 828750302635278484) (lf 1396146124410372118) (lf 53332555817037) (lf 3277107)) (node (lf 10551960966121102983190) (lf 47834058006599) (lf 128108608413863) (lf 3424615)))) (node (node (node (node (lf 11208302727) (lf 3391859) (lf 11208302727) (lf 11208302727)) (lf 53328528777233) (lf 1035941177416278150) (lf 136904835915945)) (node (node (lf 87420906365063) (lf 1490998) (lf 87420906365063) (lf 87420906365063)) (lf 58827831894059) (lf 113813011087502) (lf 134706483585203)) (node (lf 17044108140563) (lf 32439284441139) (lf 48934106488855) (lf 3211529)) (node (lf 87421711769747) (lf 101717107875993) (lf 1008927827197264028) (lf 3195205))) (node (node (node (lf 900812294115631238) (lf 3408255) (lf 900812294115631238) (lf 900812294115631238)) (lf 1008894837821505688) (lf 50033081294923) (lf 130307900334251)) (node (node (lf 7600842271574581174410) (lf 131953878499386) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3288703019) (lf 62128917192777) (lf 136905641320629)) (node (lf 118208171548823) (lf 133603213598867) (lf 66526963769431) (lf 3490079)) (node (lf 8043618172539944263826) (lf 12550824091) (lf 53332287299617) (lf 3162451))) (node (node (node (lf 13624270987) (lf 86871619387416) (lf 13624270987) (lf 13624270987)) (lf 127005338443943) (lf 120410416439435) (lf 7584194605)) (node (node (lf 97316510998665) (lf 136353267253326) (lf 97316510998665) (lf 97316510998665)) (lf 26941189316623) (lf 118211795902611) (lf 16712007864)) (node (lf 48929945346057) (lf 12416622741) (lf 12765570287955624935450) (lf 3326247)) (node (lf 121508719730829) (lf 1499295) (lf 15705358563) (lf 3342685))) (node (node (node (lf 43431850270727) (lf 128653330300956) (lf 43431850270727) (lf 43431850270727)) (lf 11879653543) (lf 15906480331) (lf 13577380161132188794928)) (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 26941189365777) (lf 7852433491) (lf 8658034785)) (node (lf 1269787) (lf 12416639143) (lf 6241869901) (lf 3424567)) (node (lf 10805829787) (lf 47834057990151) (lf 127558852591782) (lf 3178857))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226a480c4e70a59 0x124a481c851060a 0x17b2482c4b30b52 0xfd4296490787ea) (w 0x242e04082e49213 0x1da239bc83d0e6d 0x181447a490d905a 0x64c0fb490f91da)) (q (w 0x244e02e80b89223 0x17ea48ac0a90941 0x20f43b349178bba 0x246641687e48ecf) (w 0x1f8a48dc6050d9d 0x247e0fd891d8e6e 0x1c64490c8450de9 0x7ec492c73f1247))) (q (q (w 0x1c7441d86f4924f 0x20ea495c82b1253 0x20ee37a87e3107a 0x20f43c6492d8b8e) (w 0x225c261884a8f1b 0x1e943f08754925f 0x1b4a498c3eb0482 0x1c5c3fc49339256)) (q (w 0x246a49bc5f3126b 0x11742b449399256 0x24f6142862e9277 0x2a49fc0230945) (w 0x102c20b83f308aa 0x250e41e88129283 0x1d024a2c48707e5 0x64c0fc87418e36)))) (q (q (q (w 0x1c9a4a3c6f5108e 0x206640c87278fd2 0x19124a4c25505c5 0x1d9c409494b8d36) (w 0x1bd438d88468ecf 0x1dac40b873c929b 0x25461fa84a2929f 0x7e24a9c1430a69)) (q (w 0xa7c17249558326 0x256619f800a92af 0x1d343bac8310ee9 0x1b1a4adc241065e) (w 0xf1c376495d86c2 0x19f24afc6f70d72 0x1fd24b0c3030c1e 0x253c0fc47f59286))) (q (q (w 0x85c09181fa92c7 0x259e1aa834092cb 0x1e824b4c2371191 0x162c1f587dd1052) (w 0x25ae1cf81728fbb 0x1ee23f3c7e90fcd 0x1fa43dd496d902e 0x1dfa4b7c76d0f77)) (q (w 0x24742e249718e2a 0x25d60d5800a92e7 0x20f43e84977834e 0x25e638c87948fa3) (w 0x1ce44bdc8390f1d 0x25e64bc87d892fb 0x1bd24bfc4150939 0x25343c248419082))))) (q (q (q (q (w 0x260622f88c2929b 0x23124c1c7170ed5 0x6fa4c2c8c90b4e 0x23120dfc1c10012) (w 0x2a0e0c8890b6a 0x1dea4c3c1b1036a 0xc741db4989907a 0x1e0e38c87829317)) (q (w 0x1cec4c6c82d0f91 0x1f124c8c527131f 0x25c439d47c5907a 0x1cfc3c183769327) (w 0x1dac40b88428f07 0x2656173876b8dea 0x1eda3b7c71b0edd 0x14fc4574997931a))) (q (q (w 0x1f8a4ccc8a71146 0x20e441b499b8f8a 0x1c6638c873e933b 0x9043c388330e9d) (w 0xcc438687768e7f 0x1e741f5470d8ea6 0x9043898756933f 0x1d5e22f856e8e27)) (q (w 0x12924d0c1070ad9 0x13a429849a38a56 0x230c056800a934b 0x26a6158864a934f) (w 0x1eca4d5c5dd0c8d 0x26be3f189ad907a 0x1f1c4d8c8390fa5 0x234a4dac55d1367)))) (q (q (q (w 0x25b439e49b78dee 0x23d24ddc4971373 0x5e24dec6fb0dee 0x24343bf49bf8276) (w 0x144c0ee811a921b 0x17c05c41dd86c6 0xfca4e0c4a3093a 0x270e2e7849d08fa)) (q (w 0x23424e2c45f0ad1 0x17c24e3c8c7099a 0x175444a49c98c0a 0xb9c4a781fa9397) (w 0xaa43348648939b 0x137c29849cf88a6 0x9fc142868893a3 0x21163f4884493a7))) (q (q (w 0x192a4eac7171029 0x201a4ebc2cb05aa 0x10642514807907a 0xf3414f83b8907b) (w 0x276e262857093b3 0x1e44410c82d1041 0x277632886848f23 0xea24efc28f0d11)) (q (w 0xc621d4c243048e 0x201c41a49e1850e 0x2796147843a93c7 0x2a4f3c82b0da9) (w 0x20d24f4c14b028e 0x20c438149899312 0x904001874d13d7 0x27be14c82a113db)))))) (q (q (q (q (q (w 0x207a4f8c5510da5 0xbf4343481f9072 0x27d614f82e893e7 0x1c0e38287030005) (w 0x1a5a382c02b0945 0x31c17449f78d5a 0x1c54395876902ce 0xdd43bd877f0e3a)) (q (w 0x31e09383910a8a 0x1e5a38ac1030015 0x1ab4377471b8e36 0x1dee2e986448e57) (w 0x17ca3bfc39113e1 0x15cc375479784aa 0x27e63c6883493e3 0x193a38bc7170f01))) (q (q (w 0x12924fdc06100c6 0x17c32749fd88ba 0x18144f349ff80ba 0x130c182868093cf) (w 0x1ece4a187b29403 0x15b24a1c6030875 0x205c4054a038372 0x1fe23c9c7931017)) (q (w 0xc9c1db47178e2e 0x281614f86388ff3 0xa7c31c87930771 0x202641c88088f27) (w 0xb92503c71b0769 0x20c43df47678ece 0x17b2504c79d0f7f 0x20c43d64a0b8c06)))) (q (q (q (w 0x283622e85708f5b 0x1b5a507c6530de1 0x8142e84a118c06 0x28561c888d29427) (w 0x222250bc9a50015 0x102c29a4a1987be 0xfcc28585c89437 0x15c250eca1b0a62)) (q (w 0x194c33f4a1f89ce 0x1fde41687f69443 0x1282416c4150949 0x102c1f94a2380b6) (w 0x289e2c783f2944b 0x14c2514c58d0ad1 0xf3443b4a2b8292 0x28be50d88c2945b))) (q (q (w 0x230c518c40b0939 0x230c05989a69467 0x1ab436b88d2934f 0x11f42b64a358d56) (w 0x28e626f852e946f 0x231a51dc4a31185 0x26062d285a91302 0x1a0c343828b0c59)) (q (w 0x173c0ff81c0947b 0x14c44c24a3f8a62 0x7fc2e64a3f947e 0x159c2b28a3e9483) (w 0x23222b2c06308d6 0x231c0df85a51482 0x232251fc47d08a2 0x28fc46185a90b92))))) (q (q (q (q (w 0x231a2b2c56508fa 0x114c22b88c30b5e 0x290629888c4947f 0x230c23385b30ace) (w 0x28744644a4380c6 0x231c2d685a5118a 0x28fe51f8a4308ba 0x105c29b45658aca)) (q (w 0x68c4bb81c11487 0x8b42e74a458ace 0x11f44648889148f 0x231c23585a50b62) (w 0x22242db88c29493 0x18c52481a3148a 0x6dc4444a45947e 0x18c461846d0b6e))) (q (q (w 0x2926521800a88db 0x159c0db81b90382 0xf6c44441b780c6 0x11b40db88c70b62) (w 0x6de51f8a450aca 0x231429885630b91 0x16bc2d988c9118e 0x250429a446d8b52)) (q (w 0x230c29884db09d2 0x2434171456588da 0x49c1c880c706ea 0xdd44c486ee818f) (w 0x1b7c36b838b0d56 0x232c12a80c711a6 0xf34251840d086a 0x1bcc2b9858d07e6)))) (q (q (q (w 0xa7c2e48127041a 0x227c43b885110ca 0x8cc11888b11136 0xf6c1f083df045a) (w 0x23144c281c10416 0x117422888cd0aca 0x31e23688c3036e 0x28740dbc47d0b91)) (q (w 0x16b42d288c51192 0x11b446180c7118e 0xfc410289c2818f 0x16c4444849b07da) (w 0x16b44628a1d018e 0x284c0e04565918e 0x126c2b285630a5e 0x269a297c5c9018e))) (q (q (w 0x16ac463888909d2 0x232429b85658b4a 0x122424d852f130a 0x14d446240c7818e) (w 0x31c23688c28a5f 0x11b614f88b0818f 0x230a486c64b1199 0x23142d98941893a)) (q (w 0xfca4c4c0c70a6a 0xd8436249c38a16 0x28ba51fc6d70dbe 0x28be44481c10b6e) (w 0x704522c10b0a61 0x9c02d89870016 0x231c4c480c70942 0x289e2c68a269497))))))) (q (q (q (q (q (q (w 0x261c2098a4d8b92 0x16dc2d98889118a 0x231c4c48a4b1186 0x293e1ef889e9497) (w 0x1c7440e8697064e 0x1bcc1e686ef106a 0x1c761ed88b08de7 0x23442628a350de6)) (q (w 0x15cc0638a1f0a62 0x262421a859110ee 0x16342c783f3145e 0x207650984a08de7) (w 0x1bcc46285b31186 0x16342c783f3145e 0x15bc52588c7018e 0x1bce06388c71496))) (q (q (w 0x230c2d8881d1111 0x1bce06386f30b5e 0x261c25085650ae1 0x31c2d58889082e) (w 0x16a446185a5118e 0x1bcc4c289891192 0x260405689a2818f 0x230c2d5888913d2)) (q (w 0x15c406388c90b52 0x22244f48981036a 0x159606388c90b56 0x102c29685631465) (w 0x163c2c683f30912 0x175446646f38aca 0x80c2e8481d9196 0x16dc44485651303)))) (q (q (q (w 0x1bce06386f31186 0x26264448981018d 0x40c005802b0a59 0x268e37980c70ada) (w 0x15a2509c6f30ad9 0x1bcc4d18a1300c6 0x16dc24f88c29347 0x18c0da805b1112)) (q (w 0x222410185cc9427 0x15bc22f88c30b6e 0x14ac37985651426 0x28ea2b2c9a3018e) (w 0x2c44480230b6e 0x14ac083856513d2 0xdd22b2c0c71346 0x2622379c5f10e2e))) (q (q (w 0x231c2d288c90b62 0xd541d345658aca 0x1b6c147862a8e2f 0xf8444d49898dae) (w 0x70410180c69347 0x202c31c40c78aca 0x261406385d08383 0x1d9c33f40c78aca)) (q (w 0xc4f5879c8acb 0xc944f6476787d6 0xd943634985863e 0xee01d83f293d7) (w 0x16762ce83f10b3d 0x12922cfc4c30b8d 0x139c2984a1380c6 0x28ce28886a2945f))))) (q (q (q (q (w 0x1272525c4e10ada 0xa3c36d4a5188ba 0x1c341204a538dae 0x5240a7800a8e1b) (w 0x28de51b857094ab 0x295e2da812503ed 0x24ca52cc8390e71 0x20ec2e14a5b8d5a)) (q (w 0x297e4d8883e94bb 0x15e4530c6f50ab6 0x1d9a531c5a50df6 0x1a8a532c43f088e) (w 0x25f41dc4a678bba 0x15a4031846894d3 0x264c0fd44698ada 0x12043374a6b86e6))) (q (q (w 0x29be295851694db 0x102538c6530c69 0xa34539c021086e 0x29de30b868894eb) (w 0x24443e9ca590fa5 0x1d9a52cc1930abe 0x1bd253cc4cf098e 0x205e40b88439086)) (q (w 0x29ee22281830abd 0x1a2434182d114d9 0x248e49187d894db 0x264253ec18103ed) (w 0x29fe52b81250a82 0x2a061f984db08cd 0x157a541c4150a6d 0x18c5114a858af2)))) (q (q (q (w 0x20fe41f86f49447 0x113438887990f61 0x12fc33d4a878006 0x25341b94a898c0e) (w 0x1ee640b87b8929b 0x24940fb4a8b8932 0x2a3e0418926951b 0x1f263e489190b85)) (q (w 0x7da48cc4b30cf5 0x19a4c8c1331322 0x186c2fe4a9180d6 0x12b42e34a9384c2) (w 0x2a5e2b98a5c952b 0x17b254cc27f04d5 0x21143e64a9b8bb6 0x2a7629388458dea))) (q (q (w 0x2972492c9251221 0x20e441f4a9f8b0e 0x1bac41bc8371073 0x2a8e2bc8a5c9543) (w 0x193a3d3c7a707d5 0x259c36d4aa58ba6 0x205640b8814954f 0x1fa43e648178cf6)) (q (w 0x2a760998a9c8f9b 0xd04554c009056d 0xeec38d88469557 0x11840054aad8dea) (w 0x1e163cd8784955f 0x2ac609383911299 0x2ace296802b0a61 0x127255ac3f50939)))))) (q (q (q (q (q (w 0x170255bc4a1004e 0xe8436d4ab99076 0x2af61e683b69577 0x12cc48287b30cf5) (w 0x2afe3c283768f67 0x2b06559841f0a59 0x2b0e24e8ab70841 0x7da562c1931559)) (q (w 0x12042e44ac78266 0x1e72565c3f31593 0x1e761f587ed1062 0x174c566c6050bd9) (w 0x1f944c68524959f 0x2b4621e864e8fcb 0x187c2fe82810dbd 0x187c13085fc95a7))) (q (q (w 0x1afc19986a495ab 0x1e863d083ea95af 0x107255cc4b31571 0x17ec56cc5fd005a) (w 0x2b7620c860095b7 0x24f62fd893d0c01 0xee43c7c8390f1d 0x2b7e30b86d69073)) (q (w 0x14ca570c1930775 0xc4071453387ea 0xfcc2298ac295c7 0x2b9e0c9855e95cb) (w 0x1a8a3d2c7a507d5 0xd6c3634ae98ba6 0x1852575c6a30d52 0x2bb62f685f304ee)))) (q (q (q (w 0x20c24a89af0b89 0x133c2638a6495df 0x2bce164868695e3 0x1f62504ca0907d5) (w 0x6ec2b847d98fd2 0x2bde099837295eb 0x145a57cc19114f1 0x1e3c1db4517822e)) (q (w 0x191403284668f1f 0x20ec2e24afb8c8e 0x1bd452f855c95fb 0x2bfe1fe890494bf) (w 0x1a0a580c4150a59 0x20c0fc4b038c2e 0x20c4dd81f8960b 0x246e37e891a9377))) (q (q (w 0x27424b2c5ab12c9 0x1bfc3bf4b078276 0x24462d889108eff 0x2582542c5a51509) (w 0x1c042cf49618dfa 0x1ece38087b28b3f 0x29fa551c5a51545 0x16dc4dd4a7f8b56)) (q (w 0x1c3e38780029377 0xa388c7110005 0x1c2400147078e0e 0xe38580028e13) (w 0x902385c74d0481 0x1d44120474d8e9e 0x1d463a982408e9f 0xfaa120c7550481))))) (q (q (q (q (w 0x1e8c1f547538f3e 0x1bd642386f487d7 0x1ca2399c7e90e65 0x1e6c39647298f36) (w 0x1cd63cd87348e5b 0x1ea23aac8310fd9 0x20c43ac479b9062 0x1d8641887608eb3)) (q (w 0x1d32383c8330e0d 0x20cc3a9474d9066 0x1c2641487088ea7 0x1e823a7c8290e9d) (w 0x20443f7479f9052 0xe40880028f43 0xfaa3a8c8110ea1 0x1f843a543eb9022))) (q (q (w 0x1e8e3f087c08e97 0x1e92387c7e10e1d 0x1e6439047a58fc2 0x1d7e3cc875e8e43) (w 0x28a2388c7990e21 0x16d4563479989b6 0x1f062d88a588f53 0x29fa3f0c6fb1545)) (q (w 0x16d454e47e9842e 0x14a40fa84988fdb 0x26c44c6896d0ac2 0x1fbe41f88411086) (w 0x1a223dac9b10f69 0x19bc16882430c5a 0x2af2414ca3d1023 0xdf44b348318312)))) (q (q (q (w 0x13c408686a49067 0x28a62408686908f 0x2966305860d1261 0x1de240ac8150cfd) (w 0x6041db4a7f8e1e 0x2a8e2288ac2953b 0x1ea255ec78506e5 0x142c5194ac78306)) (q (w 0x1a9428686a89467 0x12644dc81f89613 0x127402f846a9373 0xb443374b0b8946) (w 0x1c42586c6830d12 0x2c460988b0f8256 0x1af456f4b1383f6 0xffc1fb8766962b))) (q (q (w 0x2c662c08a7a962f 0x19fa574c4c515d1 0x248c53d4b1b93aa 0x2c7e38887f2963b) (w 0x1f0a590c2390b9d 0x13143534b238e22 0x27e64fc83b8964b 0x29b2593c9230abd)) (q (w 0x194c40a4b298c2e 0x2cae262856c902b 0x14da596c52502fe 0x134c5324b2f8836) (w 0x2cc641b86ee89a7 0x4942ae89b30a49 0x1fea599c4cd0a8a 0xff42f6855b0fb2)))))))) (q (q (q (q (q (q (q (w 0x25b424c4b35888a 0x1421084a2966f 0x1a3c2ae4b3980be 0x19c259dc6ef1062) (w 0x2cfe3278b3d859a 0x47429a4b418c8a 0x2d1609385249687 0x2d1e1ff83f714c9)) (q (w 0x2d262e986ab0d25 0x203a5a5c7a51005 0x198e16386630f4a 0x27f2407c05f0015) (w 0x2adc0054b4d87ea 0x24c22b3c5671446 0x19ea5a7c65f0cba 0x1eac2034b518ca6))) (q (q (w 0x5fc2b74b538e22 0x2d5e22e8b4096ab 0x14c256dc61715b5 0x62459d4b59898a) (w 0x16042ae4b3b8b02 0x20843ea4b5b8306 0x2d7e013853696bb 0x1912530c44514c1)) (q (w 0x282426b4b6188fa 0x2d9613e861096c7 0x14c25b3c7110f55 0x13142ad4b69827e) (w 0xc5c18a824896d7 0x1a0413c86d096db 0x194c3754b6f8c1e 0x14b408384f496e3)))) (q (q (q (w 0x2dd62088b738a6a 0x2dde20886190bf5 0x2bea5bcc4110bf5 0x17745bb4b7b87da) (w 0x2dfe21a868296fb 0x254a5c0c13f0a69 0x17745754b838836 0x2e1e2ee8644970b)) (q (w 0x17fa5c4c1450a69 0x11cc2494b8b8822 0x443884b8d88ea 0x2e3e24b8493009a) (w 0x148c29380f709b1 0x13645c787c29723 0x2e3e291852701ee 0x2d963678b650da5))) (q (q (w 0x175a5c9c1a70015 0x115c3224b958fe2 0x13a44ba4b978cca 0x113a4bac5690ade) (w 0x2e6624b8493009a 0x2a597c14f165d 0xfd429a4b9b89d2 0x2e7e3898804973b)) (q (w 0x2dc25d0c4110a59 0x6ac50f4b718d5a 0x2e96231856e9747 0x17f2149c0370525) (w 0x170a5d3c601086a 0x11f457d47e58fca 0x14d25d4c5dd170e 0x25cc0fb4bab8836))))) (q (q (q (q (w 0x2eb609d800a92e7 0x4440874baf8286 0x15bc08584f29763 0x1a9c0bf898a9767) (w 0x10f45b54bb58ada 0x2ede1fe852296d7 0x19ea5dcc4c50a45 0x2ef62548bbb8cba)) (q (w 0x27725bac3ef16e9 0x18645864bbf8c06 0x4745ac4bc187da 0x2f1626286969787) (w 0xfca5e3c43d0add 0x2cf25e4c5950b26 0x2cf6322864f0902 0x1d8e3a787630549))) (q (q (w 0x14d25e5c14b1755 0x1eb44cf4bcd8296 0x2d2c3094bcf9732 0x17ec01682689697) (w 0x104429a4bd18bfa 0x2f561c586da97a7 0x185c56f850d147d 0x1b7c1bf8bd097af)) (q (w 0xfca1bfc5fd15a6 0x19943414bd988ae 0x1344095852897b7 0x2f7e332864497bb) (w 0xada5f0c62307e5 0x1914327866900c2 0x2f9630e85fa97c7 0x17025bcc61d16f1)))) (q (q (q (w 0x28fa5f3c5830a72 0x185c56f8be98a22 0xfbc3118a3e97d7 0x2fbe4e18ac097db) (w 0x9225f8c6c50db5 0x2ecc2b44bf3850e 0x34c0af81fa9767 0x2fd60d3856c82bf)) (q (w 0xe225fbc61706fd 0x1d725fcc38b063a 0x2084349475d8e1e 0x180c2f84bfb9082) (w 0x1b125ffc6d717fb 0xa1c36f4c0186ca 0x5ea342c6250d0a 0xb2418c4c03806e))) (q (q (w 0x18ac12286c4980b 0x301e2e986468c57 0x134a604c43d0ac1 0x13345db44cb8996) (w 0x2b4c5e844d3908a 0x2ede27686a8908b 0x15a2605c12303ed 0x2d42606c48108fe)) (q (w 0xcdc3534b518966 0x13145604c0f8d7e 0x38603980e09823 0x1932423c8470d45) (w 0x17745bc464d8ba6 0xdfe2ee837e9827 0x2cea60ac43d1569 0x30542ad4b3b879a)))))) (q (q (q (q (q (w 0x1f163e287d10a46 0x2d5c59e83f11765 0x305e20a85fa982b 0xada60cc45307e5) (w 0x1d343b84c1b859a 0x105c49f85348ee3 0x307604e84a4927f 0x113260fc09d0015)) (q (w 0x24ea3d6c99f0f5a 0x2d12610c5110a1a 0x203c2514b458a82 0x203e20a897f127e) (w 0x5e260ac45d1829 0xae210802b0042 0x1a52611cbc90add 0x101a612c6b50642))) (q (q (w 0x101e29285230032 0x105440781070a69 0x102c5b9480f9602 0x1742504c2787de) (w 0x1184615c64f1853 0x30be206849c985b 0x2a5efc45317bd 0x42c2b34c31927e)) (q (w 0x159e22e893b0ade 0x17ba089c113021d 0x7ea619c60d04a2 0x13343e24c358266) (w 0x30de21e84a08f8b 0x1aea61cc02504d1 0x17fa413c7a5104e 0x12e44134c3b8c06)))) (q (q (q (w 0x30fe5ac855c987b 0x31061a98503104d 0x28aa621c4610941 0x1af43514a2b89d6) (w 0x1baa623c4dd188b 0x1282620c6f11882 0x11fc3414c4988a6 0x3136229849c9897)) (q (w 0xfcc627c6231619 0x314e275853098a3 0x1a2262ac61706fd 0x4cc4884c57850e) (w 0x204623f881098b3 0x2c3262dc3570681 0x204451e4c4b9896 0x317621e84a49023))) (q (q (w 0x270a62fc6ab0d4d 0x24ac36a49c388fa 0xcb63bb832c8dab 0x2c323bbc31d0d31) (w 0xfd422885ed0c06 0x1292495c4a30942 0xa8c31d4c618832 0x31961338adc98c7)) (q (w 0x208a633c4ed17e9 0xe9436f48238f9a 0x2f92635c61f18d3 0x9fc1344be5881a) (w 0x103e20784a298db 0x82a637c4cd0a49 0x13342914c71833e 0x31d622f800a98e7))))) (q (q (q (q (w 0x14a24f3c92913cd 0x27024d9c55b1366 0xee263bc40b127e 0x177c575497992f2) (w 0x1ae435b8b4e98f3 0x31f60c4855c98f7 0x2a63fc5dd1279 0x14d2640c029020e)) (q (w 0x2a5c2b64c83882e 0x32162ee864e952f 0x2972643c3cd0de1 0x63c3884c898aa2) (w 0x6443874c8b8316 0x165c1f94c8d831a 0x32462e48c8f8b32 0x31b2649c4531229))) (q (q (w 0x3172179c02505e6 0x2bc2524c6d80f6 0x31cc26689b4992b 0x15bc0858568936b) (w 0x191c23f8466992f 0xa245394c998c9e 0x7aa539c0e301ce 0x9b264dc1e701fe)) (q (w 0x177459f426d850a 0x1afc3524b3f970e 0x1b2c3754c9d866e 0x2ba65748a708d97) (w 0x78c0f282d300ed 0x327e0c489d880ef 0x32860c185b103f1 0x2622651c40d07e5)))) (q (q (q (w 0x92c3004ca58a22 0x32a63fb85ee994f 0x26225f4cbe90dad 0x2a315ca3f0c56) (w 0x1b72655c0af016a 0x1d3c3d74cad8d56 0x14b46408534995f 0x32ce011800a9963)) (q (w 0x2a65ac30d0d0d 0xd6c1a04cb7820a 0x32ee35486a31973 0x1aa265ec65b0dd9) (w 0xd6c3544cbf89ce 0x27b2660c4e70d46 0xd043544cc38582 0x9a2662c4e71982))) (q (q (w 0x331e2fd8601050a 0x18ea664c11102ed 0x2cc41e4ccb8ba6 0x333e2408670999b) (w 0x306e3278c1b0c89 0x5d2668c4150c01 0xfd42f94cd3886e 0x335e20883f299ab)) (q (w 0x1a6266cc415198d 0x93c4f64cdb898a 0x1e4434b4cdd84ae 0x337e19386968f23) (w 0x10f4670c6510c95 0x1d863b0870a99c7 0xb8a672c81f0d2d 0xc9c1b84ce78ede))))))) (q (q (q (q (q (q (w 0x33ae20a853499d3 0x14d2676ca1b07e5 0x9c3004cef886a 0xa546704cf1804a) (w 0x33ce28584f299c3 0x33d658684350945 0xed267bc6170bf9 0x1b5a67cc31f078e)) (q (w 0x10d42104cfb9416 0x1c1c3ad825c99fb 0x3406311868299ff 0x340e323847f0c9d) (w 0x341604280931095 0x3414445808110a5 0x341e1fe84969a0b 0x1a0426184b310a5))) (q (q (w 0x12dc3404d098df6 0x1dae3b582e89a17 0x231a686c093124d 0x2a7c4404d0f8fc2) (w 0x2a7e09985249103 0x2324444821910a1 0x222c0c088789a23 0x161c2e14d139166)) (q (w 0x345e33386469a2b 0x119c002841d198d 0x106467884a29a33 0xf6468c84610016) (w 0x26241f98c4709c2 0xab43278d031a2e 0x1b6c1aa824912ce 0x1a94351810d14a6)))) (q (q (q (w 0x1ece1fe87b29a33 0x346e10680eb1a21 0x2322535c13314d5 0x232c46188c50f66) (w 0x2d5c2b185c9119e 0x194421e86a3108e 0x23244818d088f67 0x7ec39e89d5119e)) (q (w 0x22425abc0c71a36 0x34145ab888f14c6 0x17440758c771136 0x33bc1d3811d02da) (w 0x10e430183db07b2 0xfbc30e87b309ce 0x10f416b82d11a32 0x1314681864f0c8e))) (q (q (w 0x259c1568d170c06 0x294c36d83550492 0x1a94351810d0dae 0x17440e785a086ab) (w 0x12cc24a47b38b92 0x19ec25988c296af 0x2466380891898ef 0x2222503ca070de9)) (q (w 0x1d92684c8c30126 0x1d542ed4d198e1e 0x2ac058800a9a3b 0x6bc0d9800a9a3f) (w 0x6ce5d3841c835f 0x2312690c5dd0c01 0x17f2691c8cb07fa 0xfd43004d258bba))))) (q (q (q (q (w 0x34a628584f09a4f 0x237201ac03502e9 0x2172695c4b50986 0x21aa42ec8830aa2) (w 0x18b2435c8eb0aa2 0x26b424a4d2d99de 0x34c63f985d89a5f 0x11142494d338e26)) (q (w 0xfd459b87d69a6b 0x137c1f94b378ab6 0x1f263e48c6e9a6f 0x287a69cc5d51151) (w 0xac464c4d3b80be 0x2c963558b248563 0x32661f683ef0b41 0x34f62988ab302a1))) (q (q (w 0x34fe050809b0015 0x9226a0c2cd0491 0x345a6a1c311061a 0x6ac2b742a98552) (w 0x8342e84d4588c6 0x10cc007802e9a8f 0xbe25985c4801f 0x19f26a4ca330b91)) (q (w 0x274c2fe4d4b8c0a 0xc5c1244d4d8c4e 0x354601c81749a9f 0x1a626a9c5f50a59) (w 0x189462b4d559042 0x355e222855e98af 0x107a6acc1ad0ad9 0x356e27a8b73000e)))) (q (q (q (w 0x205e37c8653102d 0x223a6aec29f0c6d 0x187c2fe4d5f8af2 0x358e275800a9ac3) (w 0xb9a6b2c4630015 0xccc1aa496f92de 0xf644224d678d4a 0x199430c83f2908b)) (q (w 0x1dd63ba870a9ad3 0x70a6b5c61d07e5 0xe1c29a4d6d80c6 0x35be22e84a0870f) (w 0x210a6b8c6fb1191 0x26ca49bc5d5126e 0x62459349b3899a 0x14fc2a2886c964f))) (q (q (w 0x21c42a088f490db 0x1544434486d90da 0x4341a3487191c6 0x23926b9c35b0d3e) (w 0x2b02436c86d10e2 0x1132438c52d086a 0xe0c65c444d995e 0x137429886a3020a)) (q (w 0xfb467a48e59612 0x32e63128688995f 0x1b7a605c20f1815 0x2d2a67ac52d086a) (w 0x12cc4504b4b87ee 0x16442e64d75915a 0x35e608a817c9aef 0x30026bdc0931141)))))) (q (q (q (q (q (w 0x9d40074c018a22 0x9d62d88ae6801f 0x1caa510c6f91441 0x1be4507472b8dee) (w 0x2a7e2da8a9e941f 0x29ea573c5ad18dd 0x16c45ad4a7b8b5e 0x2c162db8b0496b7)) (q (w 0x2f9a58cc5af1631 0x16c44aa4be78b4e 0x2f762da8bdc92ab 0xba61ac5b51869) (w 0x16b4599402f8e02 0x2d463808b509667 0x346a269c5af09a5 0xff45a54c6f83da))) (q (q (w 0x24e637e89389697 0x2a8a52dc6f714b5 0x1c0455c4aa387da 0x2dbe37e8b6e9573) (w 0x2c4a63bc70118ed 0x16cc59a4b138b6a 0x1fbe2db87ee966b 0x2fe05f80050181)) (q (w 0x2f9a060c7011511 0x1be45de4a898df6 0x2d162d38b44977b 0x2d5a5f3c5ad18e5) (w 0x16a40174b578b52 0x2dc637e8b70805f 0x298255cc5a91571 0x16b44da4a618b5e)))) (q (q (q (w 0x26ce2d689b2936b 0x125a3e2c5ad0f89 0x169c1fe84b5010a 0x2c2436386a48b4f) (w 0x2d7e0118b5e98e7 0x346e00280070379 0x2b626bec5730ad9 0x17ba56cc9170bba)) (q (w 0x17dc1364d7f8baa 0xfb4337426d805a 0x36061fe85f08cdf 0x14d26c1c7f30bb5) (w 0x19bc3164d85883e 0x19be32986368c5b 0x18ba10ec21d10ed 0xe5a6c3c5fd174e))) (q (q (w 0xada6c4c74d0f0e 0x362e323864500ca 0x29e2309cb9f0c25 0x12dc46b4d8d87f6) (w 0x340c338485790ae 0x6cc3004d8f8c8e 0x239c57388e28367 0x11142b048e391e6)) (q (w 0x3646222863a91e7 0x1e26c9c4390081 0x2a40724485890a 0xe561ca89309b2b) (w 0x34a685c6051a15 0x143436248199032 0x366635688ae9b2f 0x1b42315c5110c55))))) (q (q (q (q (w 0x2d46304d9b8c0a 0x1dc63b8830698c3 0x2aca6cec4e70d45 0x118c57a4d9f89ce) (w 0x368625b8a2095eb 0x1a5a6d1c54515cd 0xc1442548239046 0x18b631686889b4b)) (q (w 0x1caa6bec4c51af9 0x1bba41bc6f7106e 0x20d4592c55d164a 0x369e49089290fb2) (w 0xdca5c7c3fd171d 0x27411e4da9864e 0x13143c883ba9b57 0x1e462b7856902fe))) (q (q (w 0x21ea4a3c083128d 0x7e44aa8dad8302 0x36c630b8bd09b5f 0x21a26d6c1931b59) (w 0x1bca434c1330246 0x47429846f384aa 0x36d637f8afc9b67 0x22e443186ff1911)) (q (w 0x1bfc4964c89818e 0x6240c988729b6f 0x36e60c1887490e7 0x218c44381251169) (w 0x218409288a29b77 0x25c43db486190d2 0x228e12a89cc90d3 0x1bd24e6c43d0c71)))) (q (q (q (w 0x36f612a8ce799ce 0x21c26dfc4351201 0x17d4082800b08be 0x28cc6cf89010d4e) (w 0x287c6df83f30a22 0x139c2b68a37145e 0xbc049891e9b3f 0x26e62db89b8923f)) (q (w 0x12626dfc6f91085 0xdd26e0c3fd0126 0x12c6614dc38266 0x302a661c2e705c6) (w 0x32dc2984c0b8302 0x371e14a82e29b8b 0x9026e4c32506ed 0x5426e5c27306a2))) (q (q (w 0x2400283a3073a 0x78403a859a9b9b 0x1f344714dcf83ca 0x337e2668cde91c7) (w 0x23da6e8c903119d 0xb9c4ab88ab04aa 0x374e143831a91ef 0xc6a6eac6531ab9)) (q (w 0xc6e07380e30512 0x17426ebc1050a61 0x25e42af4dd98462 0xb5c16880e692f3) (w 0x64c04081f89bb7 0x377e2c187a49bbb 0x363a5ddc4b91775 0x160c3d34de1857a))))))))) (q (q (q (q (q (q (q (q (w 0x118c3274de38b0a 0x2a562a68a949bcb 0x17626efc5851bbd 0x99456e4de78fe2) (w 0x37a600b825a95bb 0x17026f5c2970e25 0xe3438946cb8d96 0x37be32f8ded871e)) (q (w 0x17ba6f8c06b03c1 0x1ec2514df384aa 0x280e2768a029beb 0x2a6fbc0a31079) (w 0x202c31b4df98352 0x37f62bc85c49bf7 0x6ca6ffc45d192d 0x117c6404e0199e2))) (q (q (w 0x381622e8ab69c07 0x274703c45f0941 0x382e0c787029c13 0x358236cc6170db1) (w 0x36fa12fc5dd04be 0x192a6b0c6531bf6 0x192a706c66508a6 0x1742707c66508ae)) (q (w 0x2c242784e118476 0x18cc2af4e138d52 0x26c459246338de2 0x130c6fe4b25933a) (w 0x4bc3814dfd8df2 0x4421587669c2b 0x11e4022850901de 0x7dc2e185c50dde)))) (q (q (q (w 0x20d40e681cb03f2 0x1e3439987190fce 0x6042c383b70f2a 0x11637d85ab079a) (w 0x16ac0c9857912e5 0x15ec63e40ef8df6 0x11e63ac870a839b 0x1a22284c6ab1789)) (q (w 0xc9c3c747338c46 0x1e361e4870a8eb3 0x2ff24b9c6fd1b35 0x10a430a4bc587ea) (w 0x1b7a6cdc5ef0be6 0x12041f94e178c3a 0xe3c12683709c33 0xba40fa83769c37))) (q (q (w 0x382e0c58e0a9c3b 0x94c1268e1f8e16 0xed467c8e1d0796 0x1c6c3c2876f155a) (w 0xe3c4f64e218dea 0x38560948e149c47 0x281a712c54d0b81 0x1d542eb4a07853e)) (q (w 0x21c3874e278e16 0x21844464e29811a 0x15e40c98b24911b 0x192a4c5c1931316) (w 0x2f82715c2c905a2 0x19ae34386890cd6 0x124a716c29f0769 0x1e9c22783f9095a))))) (q (q (q (q (w 0x1cc0734e2f8f62 0x38ce2ea86989c63 0x385a71ac03902f1 0x202431d4e178742) (w 0x366a71bc5d5107e 0x16445904e39900a 0x38f604989549c77 0x281271fc2390ba1)) (q (w 0x8ec2e64a05888a 0x35e61cd8d789c83 0x1a2253fca7f0661 0x1cbc0ce4e438c36) (w 0x131454f419d8e12 0x29fe07c8a7e9c8b 0x192a723c05703d1 0xff43cb46698cd2))) (q (q (w 0x1a7c35083549c93 0x392e15686688d3f 0x222444d8d09124d 0x393e21c803e9c9b) (w 0x34ac42984b310b5 0x216e2bc8b3090a7 0x2cc631283170d11 0x2192695cd7b1109)) (q (w 0x49c42f4a15942a 0x7ea6bdc51910c2 0x394e0928e518126 0x157272ac3a30db5) (w 0x265272bc7d90a3a 0x395c546499584aa 0x149272bca5d1242 0x297454687cd0aae)))) (q (q (q (w 0x12cc4964e599242 0x2c6e58d873c9cb7 0x214272ec6030d11 0x328272fc8c3010a) (w 0x64c72b4e618e82 0x9544b78d069caf 0x34346898a8c92df 0x399618e878e9cc7)) (q (w 0x1b7a733c29f1071 0x4cc4524e698c2e 0x6343b348e191c2 0x39b638c8ca09cd7) (w 0x1bac37784770cc5 0x39be1d182488cc7 0x157a718c3151c61 0x2bf44d88e7188e2))) (q (q (w 0x922739c577107e 0x1c0e14e7586b6 0x1d40f14e77800a 0x121c64d8d6c9cf3) (w 0x164c08b81e29cf7 0x39fe08a81729cfb 0x390a601c39f1805 0x6940054e81862e)) (q (w 0x1ac0714e838352 0xab433382d89d0b 0x39ec0f342d980e6 0x1c2439781989cf7) (w 0x12b4712419981f6 0x157c265855c8e5f 0xe8c35f86da8997 0x360612a8d809c4b)))))) (q (q (q (q (q (w 0x2372743c6ab1ca9 0x5da46ec8db0ca6 0x133434c4e89822e 0x1aac66f4e8b864e) (w 0xf5416981e299bf 0x1a94086896685a7 0x65c387410d8d46 0x1cfc1cc4967832a)) (q (w 0x3a3626487668e7f 0xcec458829f1589 0x3634293433b863a 0x7cc3f04ac58a4a) (w 0x14fc0468087158a 0x39c2562c841131a 0x15dc52e85c103e2 0x20fc3f189b1158a))) (q (q (w 0x21da562c53f1252 0xa7c5704d8d8426 0x39c62208b4a95c3 0x39a22bdc57b10ed) (w 0x7bc2ae4e8f8742 0x1582748c4cd15ce 0x5ea749c1910896 0x9546bf4e95886e)) (q (w 0x398673087da9aff 0x225a74bc2691b0d 0x37c2434da59b4a 0x2c667308b189d33) (w 0x221a4ddc4b51375 0x29f2443c8b30126 0x19442b24e618426 0x6044244565852a)))) (q (q (q (w 0x85c4324849909e 0x15040928e589d37 0x225c2598db69cb3 0x230274ec8991116) (w 0x1ca40af4e9f8aa2 0xb345c3415f8e82 0x3a7c4314ea1990a 0x21e62c388789d3f)) (q (w 0x2104546898d1659 0x117460d4b2d824a 0x29742b98b2c9d47 0x2572596c541042e) (w 0x3084363495d9842 0x3a9623e80669843 0x217674f8e6110b9 0x213a036c06d01c9))) (q (q (w 0x7dc04088550326 0x12cc43c4ea783f6 0x25fa754c5c30b8e 0x24f45808b751c06) (w 0x34ba49ecd87082a 0x193a580c7e3096a 0xc041204b75856a 0x21d40c188b69a5f)) (q (w 0x3aae13e8d889c07 0x9aa500c6051401 0x197c0604ead805a 0xe5c3c4875107d6) (w 0x246c36a86b70d72 0x204c3028bbb1056 0xf347334eaf9252 0x29f4488887a9ccf))))) (q (q (q (q (w 0x1f8c754888090f7 0x194c55048819252 0x98414585fc9d63 0x258e4b182e49d67) (w 0xfc422b8b3d1765 0x3ade1a6895a9d6b 0x22d643185411169 0x24e26edcddb0cd9)) (q (w 0x32244604eb98d5a 0x364e1488d929913 0x3742242c2d70909 0xda46bd4dd185b6) (w 0x341e2d98d069af7 0x73269ac5af1a69 0x16ac73041cd8b4a 0x39862d88e928b57))) (q (q (w 0x2eea6e0c5b31b81 0x16a454a4bbb8df2 0x352e37e8d4a952b 0x1cba6fec5a51bf9) (w 0xc5416c472f8dfe 0x1bf637e8a0085b3 0x1742500c5b514d5 0x16cc7294a6b846a)) (q (w 0x16d62da89909ca7 0x11248fc5a9123d 0x1bec42d40458426 0x16de2db8d0c90b7) (w 0x2a2a3e4c5a50f91 0x1bec52e49918b5e 0x57e10a815e9517 0x1b2a2d6c5ad1d21)))) (q (q (q (w 0x35bc49546cb8dfe 0x262e2d2898a9257 0x1cba54ac6ff1529 0xf4c16c472f8b52) (w 0x34362d78d5685b3 0x20526abc5b11bb9 0xc5433548158df2 0x16962d2885a9bbb)) (q (w 0x132a42dcb971d69 0x16bc4a344cb8b5e 0x251e37d898a8b5f 0xcea2d4c5a91c5d) (w 0x16cc5c7433b8b62 0x16ce0928a7c8b63 0x34ca4c5c96d1a0d 0x194c6ea896112be))) (q (q (w 0x34ce25b8d06971f 0xcb2717c2d51b1d 0x18b4343432d8006 0x2d0e1fa8b428c5b) (w 0x3a4635b85890dd5 0x3a4e32582ef0941 0x334467582851279 0x139c2b4493d982e)) (q (w 0x2a761e68a9c982f 0x9725d0cba107e5 0x1d344ad875b0002 0xb141a682710003) (w 0x255c57083b905d2 0x25ec4c1895b853e 0x3ad60c987390e7a 0x3aee4398dad111d))))))) (q (q (q (q (q (q (w 0x341a75ec1491349 0x3a6c4444ebf8966 0x3b0e141826a9d83 0x214275cceb911a1) (w 0x342417442218442 0x3b1e1ef8ec09d8b 0x3ae64658eb9119d 0x2142764c5b910da)) (q (w 0x127a765cdb70986 0x6ac11f888114e6 0x21b47658d0f036a 0x18c02a805b0b72) (w 0x3a745968866847f 0x396c2b9856f08be 0xf7c2dc886d14ba 0x21b44678d0f118a))) (q (q (w 0x8fe467823f0b72 0x9aa433c4ed152d 0x25746108389048a 0x220441d8ea89103) (w 0x177c4338103034e 0xcf427686a70d52 0x233c687823f0016 0xf742dc886d1d92)) (q (w 0x1544432423f9d8e 0x1692433ceb91077 0x18c005486d8d5a 0x139c515856d0ad2) (w 0x219c52e8d0f0ae6 0x1444353423f847e 0xf7c760823e90cf 0x92c5fc423f9076)))) (q (q (q (w 0x272435686970da2 0x20ac46588d10c0a 0x1fdc41f881f1252 0xfd426288cf1082) (w 0x23140a285350a62 0x1a5e11f8eb90a7e 0x17bc4668295180d 0xc0c328865305c6)) (q (w 0x260c49a8961049e 0x18146df8eaf13aa 0x226c1b481591196 0x257604e8c429103) (w 0x22061ee8881047d 0x233a4b0c1ab1845 0x65438148819102 0x27242ae899f04ae))) (q (q (w 0x275449a87d91776 0x36fc02185791242 0x22c400588c70c0a 0x15342a3889b1196) (w 0x14d41fa84c51456 0x23140a2853109ce 0xf5c34b88810a7e 0x65646783dd047e)) (q (w 0x22241098e8310ed 0x249446a41af835e 0x15cc3f2423f9166 0x1a5e2b8856f098a) (w 0x2692110c22110c9 0x15444628865028a 0x8d40b947e58a7e 0x14fc52048818222))))) (q (q (q (q (w 0x2cb66c68888952f 0x2a6654c8ec301c9 0x4740a2885d10bd 0x3a7c488886a90bb) (w 0x217e08e814510be 0x782435c2b31bc9 0x15ec4634bf9846a 0xf7c6f88b2c8af7)) (q (w 0xd1c1ab8359041a 0x231c47988c2980f 0xe407148f3919a 0x1eb602687ac9843) (w 0x2d8a0f4c35903d1 0xcf45db435981ee 0x24843ec8c3e976f 0x1ed63da8d349b1b))) (q (q (w 0x36120cac19511a5 0x30a26c2c4f507de 0x13347194c2980ca 0x234449b88cc9be3) (w 0x24944444e339196 0x53442f4e9d9162 0x3a7e29f87e090bf 0x36142984ea9918a)) (q (w 0x233419d88889b0b 0x36340c98a189d5f 0x154442f88b10af2 0x3aa449087190fc2) (w 0x30a43254a1987ae 0xf7444d4ea988c2 0x286650c88c69d73 0x3b1e3678bbf0dd9)))) (q (q (q (w 0x148c2318b9b1189 0x2fec2ea85e7119a 0x15cc2b6856f098a 0x20ac3568a5d0d9e) (w 0x179e49087cd1252 0x19142b7865113e1 0x2fec2ea88cd08c6 0x2c0a28a97098a)) (q (w 0x15443f288c510ca 0x1ab42f085e70a7e 0x232c4688929106a 0x3af46b285708bcf) (w 0x28624f8c53f118a 0x274c13545e78bce 0x5e621b81789acb 0x148c6918c751185))) (q (q (w 0x231429f89210f9a 0x3b2e69188c29d93 0x131427684e71d91 0x28642f3856d0ade) (w 0x177c2c98aea9d93 0x14c44f8814d10ba 0x154438c88c509ce 0xf5c52e89210a7e)) (q (w 0x3b242b98a190bce 0x189c01d843a829b 0x2a5c42f88c48077 0x20a22f3c53f0aa2) (w 0x42c27a83ef07e2 0x248438c8d0f0bce 0x179e0a6819507ae 0x189e0dc81bb0015)))))) (q (q (q (q (q (w 0x2974414c58710ed 0x21724f8c1ab10bb 0x27c442ec00b034e 0x2334733887693e3) (w 0x6ac0bf8eb91162 0x14fc4628ebd0016 0x5342f3862713e2 0x17844fd814c8bcf)) (q (w 0xf7c0e146278bce 0x343c38a8a970216 0x189e1eb814d0c4e 0x21762f089fb10b9) (w 0x14fc4628ebd0015 0x179c31389fb10ba 0x148a2f3c5e1029a 0x288c2b484c51d96))) (q (q (w 0xe22313c00b00c6 0x108242ec38b1aca 0x3a7c46349f182f2 0x42c3544d65918a) (w 0x15e46c64e678212 0x5fc37a874110be 0xf5c4638d65029a 0x189a42fcd0f0aa2)) (q (w 0x210452e898d0ae6 0x53442f88c50a7e 0x51441d8a5c8c4f 0x18c2b485730a62) (w 0x399c31384e70016 0x5342f385df10be 0x20ee42e89328c4f 0x21e42b48d231771)))) (q (q (q (w 0x210452e898d0ae6 0x217662188c50a7e 0x14c428883830d4d 0x217427385690b46) (w 0x1840d5864b0cca 0x16e4005806300b6 0x179c3138195029a 0x1aac41d45a39432)) (q (w 0x40c08586a7152e 0x5340ca85a30212 0x16b20a6c3dd0bce 0x222446888c70af2) (w 0x210441f898d1362 0xf7c2d1c8c50a7e 0x2db468845ad829a 0x301c1c445e78b72))) (q (q (w 0x2a642f383d70736 0x3614035809d01ce 0x16e4688820d0016 0xf7c7608145165a) (w 0x234443688c68c4f 0x34441068dcf0786 0x4445838b2d0b72 0x3b0459685ad0c4e)) (q (w 0x16b60a6819507be 0x5140058a231b09 0x168c0a28a451d82 0x5342d683df1d82) (w 0x177c7578e128b47 0x182c57845ad918e 0x230c2f685231b82 0x18c44ae85db1d96))))) (q (q (q (q (w 0x4c438787f10b5a 0x2b140c981fd0256 0x1a2c45888c71112 0x1d0442087f7131a) (w 0x10c421896d0dea 0x16e468888c50a7e 0x15e461f45ad9196 0x231c44481930c4f)) (q (w 0x51441f89b11162 0xf7c760800b0b5a 0x302424e483b829a 0x231c4448ecb0326) (w 0x14fc29183f51162 0x43c26284eb118a 0x20ec19e81390222 0x210441f898d1362))) (q (q (w 0x226c7608b2d07ae 0x20ee2d1814d07be 0x16b40a28627118d 0x26c4760817f0016) (w 0x16b60a681af107e 0x189e1c58c5f0da5 0x189c1c48ec302e5 0x40c07f810b152e)) (q (w 0x24a441585ad0212 0x20ec1ef8ec11136 0x4260a6820d0b46 0x12720b9c4591845) (w 0xfd476585a388be 0x378c1e388368b5b 0x1b3c13e860b072e 0x24a441586ad14b6)))) (q (q (q (w 0x4c438387110f0e 0x14fc2d6852717ba 0x21044c68043118a 0x179a1cbc8b111a2) (w 0x34b41c486890736 0xe5c0a28c0304d6 0x5640ca83691112 0x301c1068ec11196)) (q (w 0xf7c688800b07ae 0x9ae0a685b90212 0x78c1e180df1d8d 0x220401c8bc903ca) (w 0x20d43568a5b0716 0x23443f289291056 0x4e42dc8d11041a 0xf7c5968ec10222))) (q (q (w 0x6540a6810904d6 0x15c42318c7881bf 0x26342d6852284d7 0x231429f88c51082) (w 0x39f413584c509ce 0x3444760820d00d6 0x2ec2135cb2d0b72 0x2c276833d0272)) (q (w 0x2cb476080df04d6 0x25dc0a6810907be 0x53408483df165a 0x4262ea8d9081bf) (w 0x21420a6ca330b35 0x37a10fc877043e 0x134474640df87ba 0xe5e06f88d284d7)))))))) (q (q (q (q (q (q (q (w 0x27f460d84190bc1 0x14c22d6c00508ba 0x13ac35445e789ba 0x34dc2984627867a) (w 0x11642b447879436 0x20ee28781748fcb 0x274124831500d9 0x217621a841e80db)) (q (w 0x310a42fcc970015 0x1f94234486d815a 0x11a423185688fcb 0x106c014860088d3) (w 0xa5432548799756 0x286608e837293fb 0x9a2446cd7b1119 0x10ec4e982f1003e))) (q (q (w 0x274e30c86890bfe 0x2622522c3d91135 0x8dc64c462b8c56 0x2b16056820a9533) (w 0x14c25dcc14718a5 0x6d45d24bdd8406 0x10ec144803c974b 0x8146b74c078d12)) (q (w 0x30fe66b89009813 0x185c2fe827f1971 0x8c42e64c439b62 0x2c5426e8ac098bf) (w 0x2b042ee8cba98f3 0x2cae59589f69a5b 0x5d40bd835f0235 0x34de06389288237)))) (q (q (q (w 0x227a3dac7b51a19 0x11f42324d65942a 0x35ee4918d0c88cb 0x233446186f70312) (w 0x234c45888c710ee 0x228c44f4d8d818e 0x31c4448d091196 0x9c01185349147)) (q (w 0x1bdc37c88fe9b23 0x249c04188549b63 0x2252746c0c7124a 0x3abe447888b14c2) (w 0x8fe0638e8d047d 0x3a3606381930ab9 0x3a326bdc1931af5 0x3aba75ec9110fa6))) (q (q (w 0x4744db84c5047e 0x10d467786230a5a 0x83411c8a6d191e 0x1ed211fc5d10ae6) (w 0xc4c42847b58326 0x222464f8b051136 0x248a761c87310ee 0x83c4444923818e)) (q (w 0x25e2763c87710ca 0x11140638189079a 0x34341d88a0e92f3 0x202c3ec88350c72) (w 0x1be46df89211252 0x2972764c0c70ca6 0x8b42e84a5d818e 0x31c7328da69d9b))))) (q (q (q (q (w 0x120451985a09b4f 0x32ea732cba90bba 0x20fc26288091996 0x3b3e0c48da69997) (w 0x233443b829f12f1 0x226c4618573118e 0x3012768cecd07c2 0x28f432586870c4a)) (q (w 0x8cc564847d17b6 0x2b0428585d10b42 0x3b4e1f08c991cca 0x1a1a768ced11d9a) (w 0x16841068ac91d86 0x1c6c6c68c790ba2 0x233468687db0e82 0x326446183ab10e6))) (q (q (w 0x31e646385731da2 0x1b6c124839d07c5 0x189434d82c905da 0x28f4322864b0d0e) (w 0x1684564847d17b6 0x31e47328ac10a16 0x31e676883ab1932 0xe9a11fc3ab047d)) (q (w 0x1ccc36b82870d7e 0x13144db887119ea 0x48c0418ebd124e 0x22244328851113e) (w 0x8dc1068b7d0ae6 0xf7464785d10472 0x19a67ac8c7018e 0x2dfc00586a90c7e)))) (q (q (q (w 0x14c42968ab30706 0x9d4746843d098a 0x222471e87391362 0xf8c05f88c71456) (w 0xeac2b98cf51136 0x17440eb8239041a 0x165c3d988c3191e 0x31e42cc8ed1047e)) (q (w 0xfb41f7859a83af 0x21458085c4847f 0x2b7a1c1c0c7096a 0x332c531463f8d7e) (w 0xa7c1ef80c70756 0x231c46688c9088a 0x35c45dc83e11136 0x34b2580c8c303ae))) (q (q (w 0xbf46de4c799772 0x192c34388cb052a 0x270c2cd84811752 0xf7c44f8c790a16) (w 0x8fc1d583e11136 0x2c0406381d71ae2 0x31c12a876a9603 0x22246bd88cc8ed7)) (q (w 0x2c042b988c71186 0x31e606381d71ae2 0x2ea42ee84810299 0x26c46088e8c829b) (w 0x53411f8573107e 0x2c0444480c703ae 0x231c0eb8c791ae2 0x2c062408a3c83af)))))) (q (q (q (q (q (w 0x2334608c4451d91 0x15cc0eb88c3119e 0x3b3a665c8c718f3 0x75c4674cf5879a) (w 0x15cc67a88769a5b 0x30ca6bdc1d71b62 0x31ec4cf8d1d9a3a 0x227c4658c8f0846)) (q (w 0x194432e86b71752 0x1a2c2b986f10dde 0x1fdc41f899d0c62 0x2cfa6c6c0c71082) (w 0x2dae0638b8516d6 0x359409f8e951701 0x34743894dbd8716 0x1b4428187a7133e))) (q (q (w 0x18145de8dbd13ce 0x323c2118b6b1196 0x36341e383cb113e 0x230c318868b0ae6) (w 0x204c41f89b11996 0x21043fb89291056 0x165c69681d71b62 0x31c6bd822d0b32)) (q (w 0x64c44449e787be 0x2bac1fa8ace977b 0x3a3446584c50a5a 0x16644f3888916d6) (w 0x15cc6968d7b0b2e 0x1fdc41f89b11996 0x31c0eb8db11082 0x1cbc63d49e791a6)))) (q (q (q (w 0x27225b5c8ed159f 0xfe44b388a704b2 0x2dac63d82410e5e 0x2b04262855b089a) (w 0x197c35c819707be 0x22420cbc0c70cba 0x64c0cb888b159e 0xf84181889a832f)) (q (w 0x232444484b30d02 0x233c0cb860f1186 0x369c37886ef0326 0x1f9c41f899d1362) (w 0x1fdc49488131242 0x2dba0cbc0c71082 0x24642a38b4f0dca 0x18142598ab90e5e))) (q (q (w 0x230c46788cb1192 0x204c4158197078e 0x31c49089290fce 0x8fc0a688d31b62) (w 0x18c40eb857313ce 0x1b5a0cbc8c71996 0x11362cb85991ad6 0x532307c0990015)) (q (w 0x31e46098e65191e 0x351c74e49e7832e 0x3a342628531023a 0x33d443b8ecd1112) (w 0xeac41f89b10ae6 0x1a6c59e4acf818e 0x13142ad843d1312 0x20fc4d885731582))))) (q (q (q (q (w 0x279c567823f18f2 0x65e06381d7032e 0x233a419c1051065 0x75c0cb89e78df2) (w 0x75e4bd8946832f 0x251e36b85f50d45 0x65c4634acf8a5a 0x2b8e6c88ae2832f)) (q (w 0x192a5a7c9571199 0x2ae44674b6b856e 0x28163298a0496df 0x254a63cc44514e1) (w 0x253444f4ccb8826 0x233268ec0c71aca 0x2cb44644d2d94c2 0x32ec08286a89af7))) (q (q (w 0x4ec0ba4d8d8a62 0x12cc44b4da78222 0x88446448979116 0x14d40148cc68443) (w 0x36c62ee8411174e 0x233a5b7cb6f1185 0x39326dec8c30966 0x31c444889f0246)) (q (w 0x2c744444e9590ca 0x31c46188cd10ee 0x22c41ed89b70ae6 0x1aac5744b1d832e) (w 0x20fc7588a611012 0x2c045f74ae9888a 0x3a760cb88b097df 0x232a761c50b1581)))) (q (q (q (w 0x234c46788511a16 0x31c49488131186 0x3a52494c2331ba2 0x27f41724d0b936e) (w 0x342c11d8d051ba2 0x8344db86f50ede 0x31c240847d1352 0x226c4db892907ae)) (q (w 0x1684240847d1352 0x3b0c74e8bef0b3a 0x174464c8b1d1cca 0x2ba2494c8c70b3a) (w 0x21424c49fd818e 0x230c4668851088a 0xf644584ae9818e 0x22246848b18963b))) (q (q (w 0x1c744618877119a 0x8340cb8b1d1136 0x1c762ce85d1118e 0x2224684818312c5) (w 0x231c58cc0c710ee 0xa5417e82ed1136 0x270c769864b1452 0x8342d084811582)) (q (w 0x1c747328ec30ba2 0x227a2cec59d1932 0x34244658bef8ed6 0x16744a589889a17) (w 0x3b0c4e185a10902 0x24a438e8e651582 0x2f041f9459d9932 0xe0a38ec5970b32))))))) (q (q (q (q (q (q (w 0x12d45774383888a 0x252e6eb8d3c9253 0x662433c50b10cd 0x156c686804900fe) (w 0x1f8c4d687d1092a 0x31c22284b50b8a 0x666063892880ff 0x1fe44a807f1095)) (q (w 0x21423e8c3d91d39 0xe0e46188cd0706 0x2cda299c4c50a65 0x31c2988535098a) (w 0x2bbe1e18dce9253 0x25b426289090931 0x3424222884314c2 0x15cc44d83db119a))) (q (q (w 0x1c7445888c31ae2 0x31c2ce87d1032e 0x34b4461471d918e 0x177c57584c5136e) (w 0x1c742ef8a330ae6 0x16646278c8e9213 0x2b042628d2c966f 0x8fc2b988c3189f)) (q (w 0x16744848b371ae2 0x233a38ec8c70e3a 0x230c4db88cd13fa 0x23f2484c71d0ae6) (w 0x2de464748fd8966 0x16642268ba10d36 0x278c507444d8b2e 0x278e47788f118f2)))) (q (q (q (w 0x2cde3548ab312b1 0x2de620d82650c01 0x240d282b90781 0x2e861248c6b1a7a) (w 0x5ac09d8df903c1 0x2e8412183a702da 0x144434e859b0906 0x17d41ed8acf0dbe)) (q (w 0x14c4559852d07ae 0x11343e888b1181e 0x5ae48481970b3a 0x126424b844511f9) (w 0x373429a469d818e 0x294c36d85f50492 0xf041ed82ab0dae 0x224247ece830016))) (q (q (w 0x34143a081f900fe 0x157407187db1a22 0x7142b9817f039e 0x91c1d3407f818e) (w 0xf0415c8a530db6 0x50c00e88c300fe 0x35c45e58bab1b22 0x23f41eb889b000a)) (q (w 0x1a8434d859b0906 0x5ac26284eb0a16 0x242422687d11162 0xe0a00ec1970b3a) (w 0x1b7c6e9828d01d6 0x174c4f18d711d82 0xf6c635889b0ae6 0x65c45888c30c3e))))) (q (q (q (q (w 0x9240ec81df0786 0x22c400e83d307a2 0x65c38e859d089a 0x2cda00ec7d11212) (w 0x1ee434e407f9ac6 0x924155806700f6 0x2b4c1fa8e8300fe 0x120c6b888c9198e)) (q (w 0x113445888c3193a 0x22c41eb8879018e 0x1f4400e8a330b36 0x16740cb8909089a) (w 0x76463871d08ca 0x231a03fc2190331 0x1be44fe416b9212 0x22fc45988bd0ae6))) (q (q (w 0xe2c50c8cee8333 0x1a9436d86d7063a 0x2a8442086ab12e2 0x279c1eb80c71142) (w 0x39420efc5df11ba 0x24a43a0811d1a8e 0x3abc2ad80930fb6 0x8dc2e842b9818e)) (q (w 0x1314354894b0707 0xf6c46684450572 0x77c2ef83d91136 0x5ac0cb8199191e) (w 0x15cc2ce871d003a 0x65c0cc83d713ce 0x279c627416b8e3a 0x5ac11f85731186)))) (q (q (q (w 0x76463871d003a 0x166a0b5c5d31835 0x11f44d441979602 0x2b442ad41998902) (w 0xf044a584c50d42 0xa5468541df818e 0x20fc4d881df0573 0x26dc0ec8237018e)) (q (w 0x36c42e887b31136 0x15cc1eb8c8f07b6 0x165c3e88e9d003a 0x65a0efc59d0b32) (w 0x77c0a6823f1d86 0x19342f74197803a 0x342c3028255052a 0x233c46588d3113e))) (q (q (w 0x226c4de88410fee 0x120423e80c707b6 0x8fc74e8ec30b36 0x77c0cb801d029a) (w 0x65e74e83d70fa2 0x1b7c11c866713c1 0x188c2e88d010e66 0x73c15c83c083bf)) (q (w 0x11342e889e703b2 0x323c0ef83db1136 0x167400e8e9d07b2 0x252c54c85d0839f) (w 0x323c1ed81cf0d3e 0x167400e81971d3a 0x73e1eb8e9c832f 0xbf46e34197832e)))))) (q (q (q (q (q (w 0x11f42408a290c96 0xa546b88d0a83b3 0x11f4240864b07b6 0x166c74e81991136) (w 0x65c11f814d1d86 0x231c00ec1cf003a 0x174c3018ca8829b 0x76432286830ed2)) (q (w 0x21020cbc47d0902 0x8cc2e84199818e 0x7665b48864839f 0x356a0efc0c714bd) (w 0xae60a68ac11d86 0x7ea0fbc0c703ed 0x31c29141fb818e 0x119606385c6889b))) (q (q (w 0x7e2241c0c70b85 0x31c0fe41f9818e 0x148e063855e83fb 0x156a2aec0c70ab9) (w 0x31c2e2455b818e 0x166606385c08abf 0x14a2293c0c70a4d 0x31c2924529818e)) (q (w 0x158606385608a4b 0x125a24ac0c70929 0x31c2494497818e 0x126606384988927) (w 0x167a2cec0c7124d 0x31c52d459f818e 0x170e0638a7c8b83 0x2ac22e2c0c71299)))) (q (q (q (w 0x31c49945c7818e 0x1a7606386f48c9b 0x248234fc0c7107d 0x31c42146f5818e) (w 0x1da60638b988e3b 0x2e423d9c0c71559 0x31c54647b9818e 0x20fe0638b3a8fa3)) (q (w 0x2f3a420c0c71719 0x31c2034843818e 0x21e6063892c880f 0x31f2450c0c7164d) (w 0x31c40b48dd818e 0x23f60638936902f 0x2bf2484c0c717f5 0x31c49c4921818e))) (q (q (w 0x24a60638aa0924f 0x20da496c0c71b5d 0x31c3c74837818e 0x24ce0638c0a8f1f) (w 0x36d249bc0c71b6d 0x31c6df4939818e 0x25360638d609297 0x281a319c0c70c65)) (q (w 0x31c40a49a9818e 0x26f60638b24902b 0x1b2a4f1c0c71c41 0x31c71b46cb818e) (w 0x281e0638a8a93fb 0x395a50cc0c719cd 0x31c4ca4a5b818e 0x25be063896e932b))))) (q (q (q (q (w 0x39ca52fc0c71c99 0x31c41c4a7d818e 0x2a2e0638a8e9073 0x39620afc0c702bd) (w 0x31c3ac4a8d818e 0x258e06389628eb3 0x21ea547c0c71d61 0x31c753487b818e)) (q (w 0x16ce06385b29533 0x1b52550c0c71a29 0x31c73146d5818e 0x37e06380de955b) (w 0x23ca558c0c71c65 0x31c0ca48f3818e 0x2b3e0638e5a832b 0x3942492c0c71249))) (q (q (w 0x31c34b4ad1818e 0x31e06383968d2f 0x7da1cbce6d0de9 0x148c08e87db0e82) (w 0x2bf621e81b7143a 0x149a580ca270571 0x22344424b258f9a 0x1afc124486190c2)) (q (w 0x1afc5f9488d908e 0x188c16886d70dbe 0x1a1a593c7331a02 0x219259bc6671c56) (w 0x4cc092889f0742 0x2da610a88509677 0x230c4668a7b10ed 0x2ba444d4a7b9112)))) (q (q (q (w 0x1f5c6ee830d12da 0x231c2ef8a7b111a 0x231446188cb07fa 0x1a0c35e8e188faf) (w 0x2af444f4a7b8dae 0x2cec18e83790ffa 0x1b6c35385ed0716 0x28cc35e850b0ba6)) (q (w 0xbb458c889a8ffb 0xbf43eb864b052a 0xfcc564847d1452 0x15cc46183fd0ffa) (w 0x323c10688c5118e 0x222446588d10b92 0x227c03d8a008faf 0xe2c18e83790946))) (q (q (w 0x1ff436d86a707ea 0x11f44e185a10d7a 0x231444487d71586 0x180c64785d1041a) (w 0x29ec30b88cb0c4a 0x1a9a3ebc8d10b92 0x1af428586db0e2e 0x1fec3dd8ae88e2f)) (q (w 0x2b0c46183fd1b02 0x1c5c1f9847d032e 0xf8444f889b04aa 0x1f5c119823107be) (w 0x180c31286171196 0x231c2e488d114f6 0x38b20cbc5d1118a 0x233443b88b1079a)))))))))) (q (q (q (q (q (q (w 0x234459381968e2f 0x188c2058c06832f 0x1f5e6478239046e 0x1fee24e89c30a59) (w 0x1ff6444818315f9 0x24540578bad0479 0x5146d5800a922b 0x226c12a889f1456)) (q (w 0x17c42628531122a 0x1cec4d887f70aba 0x22240c18ca10e72 0x245603d8877041a) (w 0x128448a8bb9134d 0x245649f84890ba2 0x6dc50e82030ff9 0xfd44658877122a))) (q (q (w 0x29ec30186170ff6 0x24fc10687d71932 0x23440cb801d0ba2 0x7646385c90ae6) (w 0x289a0cbc98f0a51 0x1724468801d164e 0x7dc4888db8803b 0x172451485a08faf)) (q (w 0x245604181fa8ffb 0x78a4c7cb43092d 0x153c3d34a0180d6 0xd841d345498a92) (w 0x28ae04e84a28a9f 0x320a53dc14913a1 0x24c24b4abd829e 0xe241eb8d7295d3)))) (q (q (q (w 0x15dc2af4afd8db6 0x6040fc4b19894e 0x2e3608f8710964f 0x54e002800902a5) (w 0x12cc39b87e308c9 0x3ec3b34b9195a2 0x9cc1714b9989fa 0x141c07887669743)) (q (w 0x2eb62748a828a0f 0xa4a5dcc2d503cd 0xa4e130861b073e 0x29da1cfc9af0abd) (w 0x7da4d7cb0305a2 0x3c608f816501e2 0x16645e7cd370fc5 0x2fee3018d8097e7))) (q (q (w 0x2fce37f853f17e5 0x7f4603c7410d39 0x303e04e8e849817 0x78a627c99d0d3d) (w 0x18ba63ec06b0342 0xa7c3d94ca9848a 0x1cec4b88dc299cf 0x2a363808a8c9a2b)) (q (w 0x231a485c3051215 0x8544324d2d95ce 0x265e4cb84989ac3 0x7f26b1c4cd03bd) (w 0x20c24a4d73832e 0x36be26685609b57 0x15826d8c3a1113d 0x175459a4db58fa6))))) (q (q (q (q (w 0x36de0938a4e966b 0x193c06e82ef1809 0x1722177c45d1ade 0x746dcc68b17d2) (w 0x36fe6b889b713ce 0x21941fa81251365 0x37411d88890946 0x15cc2e8801d0466)) (q (w 0x36fc3118a27118e 0x279c6b885c9136e 0x8f459d802a9b8f 0x144c64885d11112) (w 0xfd44d9847d07e6 0x10f42b98a27118e 0x23146df86231586 0x7434585c917d6))) (q (q (w 0x2cee4f389b71ae2 0x2cec6ec8db710c9 0x231c2b983f51366 0x2fac5618a27087a) (w 0x35c400e868b0b92 0x26dc4628dbf0c46 0x301468b4b3b93ce 0x2fac2f080b70632)) (q (w 0x279c00e868b0b92 0x21d2602cd71136e 0x24b4650889f07ae 0x30144448db7986a) (w 0x371c59d84a300f6 0x324431285d1041a 0x1d0423e8b3908d6 0x2b0c21e855b0fb6)))) (q (q (q (w 0x13342b9868b17d6 0x188c51388c7003a 0x17244db88c51b7e 0x231a602c9e71ae2) (w 0x8144444db79b6e 0x1744106807b1b6e 0x36fc3118a271922 0x279c6b885c9136e)) (q (w 0x2cec01080e49b6f 0x12146db84a319fa 0x1f6c3a08c050d0e 0x10f459c84cd0ab6) (w 0x32445138ac3118e 0x15cc5f58dbf0c46 0x279c00e868b0b92 0x12164628d71136e))) (q (q (w 0x222259cc47d08cd 0x49c09988650462 0x2b2432242319ae2 0x1a2c2e48beb0bc2) (w 0x35c44db89e7003a 0x227c55d88649677 0x72c3fc852902b6 0x1f5439a871b131a)) (q (w 0x23741e689b50fb6 0x7426688770312 0x231c6b889b713ce 0x1dbc72f82e882b7) (w 0x14a444487cf0466 0x83412a8231158e 0x2fac46583fd0ba2 0x1214461868b0b92)))))) (q (q (q (q (w 0x279c00e88c5099a 0x1d0443b8d71136e 0x227c11885290f9e 0x193c44d829507ae) (w 0x14440ad88b10562 0x83459c8b3b07e6 0xff42f085730ba2 0x230c3458beb1196)) (q (w 0x13342e48c99090a 0x279c00e88c5118e 0x56a0e5cd71136e 0x207c5ba88b119be) (w 0x26cc294843d0f8e 0x231c266820d0462 0x35c44db89e7003a 0xfcc5648b608463))) (q (q (w 0xf5c458815b0a22 0x32640e58231113e 0x17842b985d1041a 0x17245f588cb07fa) (w 0x279c6b8801d0d16 0x231424288c3136e 0x56c5f68a2682b7 0x35c400e868b0b92)) (q (w 0x323a0adc9b713ce 0x1a2c2e4815b17da 0x26dc4f38d71003a 0x133459a88cc82b7) (w 0x180c3118a27118e 0x121446188c514da 0x17245f588cb0ae6 0x279c6b8801d0d16)))) (q (q (w 0x226a0adc15b136e 0x1d040fc41cb85ce 0x142c5ee42318f7a 0x56c6b885c90ba2) (w 0x2fac6188b008467 0x743458bed0b92 0x56c4db8d7113ce 0x29ec1ce806d0563)) (q (w 0x1fec53a8be90c4a 0x8cc11e8beb1602 0x1744285853102da 0x32442e485110db6) (w 0x74345815b17da 0x1b66b889e7136e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,1188999232510689289),(14,136905372737650),(21,69521130735134064464044180),(23,12987016787981905813536),(26,7416311777694326096007),(29,72845602970113498817044625),(34,436881602803654685),(54,14295687297),(59,544755278406032920444406988938),(63,38689205310393034637303825),(95,927837191354318991),(96,13577312604388663763017),(99,9150620989088540393569),(111,74961887142613322904313953),(112,53199119357155448965939336),(119,29319808793396580555415574),(120,708186330525489717430808944659),(132,109412029908202684592807978),(134,9003105606937009922230),(137,64383048328715367900954771),(141,64078972100324597892792456),(166,1094496220117393614),(169,963857191877664907),(173,1753217),(175,1072082975572320985181528924174),(181,8670879544034477555811),(185,8080597252170094690443),(188,7416487435122425118868),(202,74962256289190918019350625),(203,1292580927314640918),(204,3440768),(206,27202970889757340920266758),(215,842258351462817825),(217,8523413693231168536710),(219,15101173963),(223,981886983952629915),(224,1914089222441615402),(229,1360182748199043086),(230,12765583798204147130397),(231,15100797073),(235,126039482249344109966221343),(236,118211594149912),(238,121508719665298),(239,576511335945879578),(244,66497856869826268782346380),(251,1288047087694594070),(252,1288047087694594062),(253,1288047087694561294),(254,1288046537603203086),(270,85768416796697),(271,85771571437601),(272,123155504037921),(280,1508723469435748366),(281,14295490689),(287,123160135155913),(288,222104838832168),(303,9187573052624927580329),(309,34759827421229969580310534),(310,128106460790951),(314,12765561280205473407007),(329,72846303851798961763590289),(340,1085496717980590253),(344,9799024769),(348,8486497689285240144072),(361,544750745893543643508466991252),(364,8892389092256384262289),(375,71032730817082910458577057),(377,100067437764751),(397,72541969418522507976229004),(406,17531416866987303042629638),(413,601694174053453080856019460127),(426,9187577560622870315190),(428,34457559077345613054541847),(447,9187573052624995147950),(449,15100780697),(451,118210789040295),(458,299606879753503323454850826265),(459,4722776328030002585614),(463,12359895043470191624224),(468,136351858475181),(501,220457719136328),(515,846849518089030855946956030024),(519,113812943519879),(550,1540279456911474758),(562,12987084341976047943712),(564,8117553796213143863435),(566,102261762416683),(572,162181455118376),(577,12987084341976316444704),(585,1504246261309063238),(586,1504246261309063182),(587,1504246261309030414),(588,1504245711217672206),(613,856689267197407851383156326406),(617,38689869442725882091987023),(643,28110329535413350150782982),(644,1666466566462398514),(651,9003002017000365203609),(657,1558296054712582170),(658,1540279456911474710),(659,1540279456911376406),(660,1540278906820018198),(663,13288783958),(665,118207566995527),(676,1837521980254421017),(679,1103483625746530456),(685,1558296054712647754),(686,1558296054712647706),(687,12987084341976316379168),(688,1558295504352788506),(690,586835264922934209310628372494),(691,129207382008015),(701,119857237205085),(716,12987084341976316444752),(718,576478346570022926),(719,12987016787981636993041),(721,120410416398475),(722,63778184716348),(723,100949106403997718168330257),(724,67797402372312750923445173886997069834),(725,10551974491763392094230),(726,599234011486632664189098901639),(727,38688983890906357032017937),(728,56831271426894235342291427456484769871),(729,86441406101644783734988825),(730,26599578080272879938953242),(731,4722722293080878473238),(736,66528171720760),(737,10551803340134145040406),(738,576491542320398358),(739,4722911466257004249113),(755,133605092925590),(775,716152614832693382),(777,36271648864101102147436584),(787,1094498968694874259),(789,9187568551774012547272),(790,74962293200719305290121384),(793,7708172342584394489531290641326106),(799,1121529914053157045),(806,576527280542253112),(817,7707632597100673135379230344486984),(820,1058458625931321514),(821,1121528812594921645),(823,1630365194696540202),(834,136905372827817),(843,4442347877523953975019148354519062),(846,3539072),(847,3408000),(869,940940819793613608619046830160),(874,576527279736946744),(876,1121530463808970936),(889,31435871654542306642878486),(890,3506304),(894,111225640025575111036100625),(897,213856219643910),(898,113809588076679),(899,216055242899462),(900,218254266155014),(901,213308745809960),(902,34456525915544702910005266),(903,222652312666118),(904,224851335921670),(905,224853617901608),(906,85222285721734),(907,11585609222867453886511),(908,3514655),(909,3547451),(910,3473536),(912,3350797),(915,3514641),(916,3547409),(917,1711434386572542012),(918,3547417),(919,12987052816778924777545),(921,136905372541104),(923,3383583),(927,4427475311459307946008),(928,3547423),(933,3318049),(934,216057524879400),(935,218256548134952),(936,220455571390504),(937,216059672625224),(938,3187043),(939,990912328437547147),(940,4722884429816101527578),(942,162179173138438),(943,3350823),(944,164380478373928),(945,32038452888361113923944458),(947,3099395317538511470598),(948,827043686533867342118183862342),(949,4722830383870988599310),(951,3547439),(952,1918682085339255078928),(954,168778524885032),(955,1666430276136091730),(957,129758144315491),(959,13872496542762679066649),(961,1292563332980850710),(962,3547447),(963,968387733029568659),(966,14314948153214964662301),(967,576493741612089370),(968,544759813427198308464242081834),(969,32644945066126123295170586),(971,13208332681418425950255),(972,1013430327111753930),(973,3187015),(974,195168951697480),(975,218258695880776),(976,3285347),(977,3318099),(978,222656742391880),(979,224306009833544),(980,10551929453568162258970),(982,32039633624114613744893967),(985,576493191252230170),(986,264946977058590268120166260767),(988,846853145309220565352855535686),(989,3514703),(991,3187027),(992,27808651491856696322809878),(994,124829228345221518832894039),(996,2596433184796295188168745448374294),(998,3514711),(1000,576478346570055702),(1001,2842911),(1003,86445058993852977741291542),(1004,3514715),(1006,29017651170518961222123548),(1008,53332421574688),(1010,8634067138824709456011),(1011,3514721),(1012,3579060201952221806617),(1014,4722762847470307696671),(1015,316940156329556390618482655263),(1018,3023207),(1019,3449191),(1020,11585073225236054728730),(1021,995413729042038982),(1022,8892344073305158189212),(1027,3383659),(1028,3416427),(1029,3481963),(1031,15503909071),(1032,9150670556728431042760),(1034,62129588273200),(1035,62129588469840),(1036,111526358554691710335696904),(1038,128658296430691),(1039,3416435),(1040,3449203),(1041,1544798451580682290),(1043,36272091640008665385730100),(1044,10469777501),(1046,1040449725315760270),(1048,1414180314733232157),(1049,102266997989527),(1051,66528171753532),(1052,576493741612023834),(1053,7859263322892843270280),(1054,127007485706375),(1055,940939013525417476616874319901),(1056,1504253408134668358),(1057,6774587278111916776881606179225670),(1058,9187523510829667803318),(1059,9003105606939157643476),(1060,6862891436128740794384),(1065,1080977169931051089),(1067,8265069165717538734161),(1069,8929282601847367581901),(1070,1049465170840576134),(1071,990912328101871750),(1072,963870386419859479),(1075,133605495578802),(1076,2744631),(1077,1058470171944280203),(1078,129206509101195),(1080,1049465171444646094),(1081,711654509138894875),(1084,576514084523606048),(1085,86446239585456102966550550),(1088,55616380669045303061651592),(1091,7600896314764337471503),(1094,616567590146571189319584022696),(1099,8855364983771751915550),(1104,4722780864068108902429),(1105,569514684466311517818929283094),(1114,7896044216647773003834),(1134,12765561280206010277917),(1136,8043744286519219970071),(1137,1062225701984066208323351543830),(1138,1094498968695120058),(1145,12766200861180406939674),(1147,747786514375139103323181146126),(1150,4722884455657577693222),(1152,133605361377478),(1153,95667176218673),(1154,12322934001327489499206),(1155,1612398074985767010),(1156,576524531696156754),(1157,11142342353119804121105),(1158,129755929460842),(1159,9150621011627119288416),(1160,10551947470165694996502),(1161,6420237140058287759494),(1162,10551893412126692392977),(1163,1094503917638443206),(1164,13577312604388730871887),(1165,13872496542763753201752),(1166,2892063),(1167,279803768724178316658479456278),(1168,576514084792041504),(1169,2842752),(1170,4722776342873476685846),(1171,544999334170386520),(1172,70376529690716),(1173,108207753172554966517997666),(1174,86446239585456102966550542),(1175,8855148803293056737310),(1176,3099395317540793450536),(1177,10551803352778528759833),(1178,3481959),(1179,544988887132012576),(1180,544988887400448032),(1181,1058466873409683663),(1182,74962330121229603585056975),(1183,14430101639),(1184,13557612622),(1185,110514207260777),(1186,8707854111270720045196),(1187,9187577560622601748679),(1188,11142297321521979711530),(1189,3473521),(1190,62129588420650),(1191,2482463),(1192,13892698183),(1193,118210788794503),(1194,10551947470165694996494),(1195,11142315338119512449038),(1196,1094477525801844870),(1197,3501628076212217737214886696519013108675723278),(1198,129206508986507),(1199,1711434386102509621),(1200,986399382491603083),(1201,14508844018487257410519054),(1202,10551974489564368805902),(1203,1824007880823758854),(1204,88521223381088),(1205,55314591967526261657600136),(1206,3481935),(1207,255041945181199821217651351566),(1208,3449143),(1209,13872496542763753201720),(1210,8117553798961654112390),(1211,120407060603014),(1212,32342160285471893740666909),(1213,3416379),(1214,2580767),(1215,127008023109834),(1216,15100797079),(1217,3481903),(1218,17833685210871661313736710),(1219,120407194820742),(1220,1121530463741853896),(1221,15680196381248863199246),(1222,3449175),(1223,12323393359143632035854),(1224,4722776353871411855374),(1225,2547999),(1226,4722830383871055749134),(1227,1544778107864006670),(1228,9150593984536427307062),(1229,2892119),(1230,3416445),(1231,213310893555784),(1232,990912324880752787),(1233,1302574),(1234,120410952876179),(1235,87420973473870),(1236,4722848401019082522671),(1237,1094504467595583658),(1238,3383631),(1239,136905372786861),(1240,3416411),(1243,2031745),(1244,23879015370781403396653070),(1245,29319366026487971778347025),(1246,1032515441575166139564779077658),(1247,7932928698149116207240),(1248,7637843854910089724038),(1249,121510196502728),(1250,990912328639307915),(1251,133055537406035),(1252,13208413754460270542886),(1253,8633787858466026315806),(1254,1630414672786972714),(1255,8670987641972487217325),(1256,118211795402899),(1257,1085494517279801526),(1258,3481969),(1259,129206173802669),(1260,11585037195888474431514),(1261,120410080493651),(1262,132506721845357),(1263,132503567728809),(1264,833263249520951440),(1265,38687803191194301768220703),(1266,905332389169143944),(1267,1966209),(1268,118208171532426),(1269,136355885252797),(1270,1918659564040838266886),(1271,32340684347767820887670790),(1272,569517102945257196904988704902),(1273,16175169585),(1274,11142315338119445266446),(1275,1666398390298755122),(1276,1715904447336759322),(1277,129207784136843),(1278,4722884455657577725994),(1279,129207784038539),(1280,66496823744058005491163275),(1281,1094495670428459155),(1282,109411956121219791879364655),(1283,53332488683552),(1284,186372858675272),(1285,1612416766616289350),(1286,1058466323049865370),(1287,1711429987989159996),(1288,16712106089),(1289,932353984919879819),(1290,136349642858551),(1291,986406525961584774),(1292,576487143736950822),(1293,118211393167510),(1294,1013428127551553686),(1295,1094495120404332698),(1296,1657386792460615728),(1297,13892804747),(1298,968390482010407111),(1299,123709890977992),(1300,132505983885488),(1301,113812742217867),(1302,10469482555),(1303,133605361377430),(1304,118211393175753),(1305,133605831188693),(1306,15570215027),(1307,120410617782426),(1308,968391031161798803),(1309,13288718414),(1310,1117025214578606280),(1311,136905439903956),(1312,14094090326),(1313,968389382498336903),(1314,1531950),(1315,123709823377565),(1316,7933045821426375999626),(1317,1094498968963555482),(1318,15101288648),(1319,1302582),(1320,129207314800838),(1321,16712106153),(1322,118209782145162),(1323,10551929440923711389721),(1324,36573880323514957748928556),(1325,316941969902793790093026131999),(1326,576514084792107040),(1327,7600842271573506523158),(1328,4722848418613416312911),(1329,53332421525578),(1330,27506161805062804009533446),(1331,1099011915513651410),(1332,1292566082363932698),(1333,123705595469969),(1334,132506856521949),(1335,73752592532275843088703636),(1336,1630365194696540234),(1337,7342524800849396482188),(1338,109413823348873),(1339,136905372786864),(1340,27506272503542194532073478),(1342,4722803382066446860314),(1343,34456525915544701768908806),(1344,64987548258139110620332170),(1345,1040449725517127830),(1346,1558298803491651610),(1347,32039412254177976394006534),(1348,1585320400987529296),(1349,4722722284834474082321),(1350,34155733482338970832723993),(1351,576524531562012764),(1352,61057026490673648194666635),(1353,1085494518957400233),(1354,12987052816778052313120),(1355,945838393240854617),(1356,708167595791243854139286085654),(1357,108211921663782136115421254),(1358,1414162721943052317),(1359,12617969311018801094687),(1360,12987084341976047550493),(1361,1035948325181448397),(1362,129206173646947),(1363,9187577529283231768722),(1364,837765199746654355),(1365,56221766037669437796352171),(1366,4178636939805184104210838994542614),(1367,1058459725509836934),(1368,8929278100440655380518),(1369,14430126215),(1370,13893189703),(1371,13893189767),(1372,508960090381549647),(1374,118211393020039),(1375,1950088878576943126),(1376,1035946125889749192),(1377,1035945575932575944),(1378,7637672709877644050571),(1379,86441553801710807428620317),(1381,130307229122760),(1382,13208413754460270772294),(1383,4722875442959758254112),(1384,10551893420373096783894),(1385,136904701657257),(1386,1121523315976364201),(1387,1121529913046130869),(1388,73450914556265487358607560),(1389,75264524642109967228846280),(1390,1040455772629491847),(1391,136905574195431),(1392,94904624852840169098043423),(1393,7932820611757857931399),(1394,8671005660219757420744),(1395,12618090910408166268950),(1396,12322785372643577421855),(1397,1117026313418997970),(1398,891425031574052344718489616454),(1399,4543799557154074705592787447980093),(1400,27506272503543844001349638),(1401,132506990256299),(1402,1058466323049701515),(1403,11437373169657520209951),(1404,225331384349017657608155389958),(1405,8707921672962785788108),(1406,9187428909396083916950),(1407,100949475365906288218857546),(1408,8486515705333017067720),(1409,136905372827879),(1410,10551893412126692425745),(1411,118211795427475),(1412,133605831123122),(1413,1053962173465329862),(1414,132506856521932),(1415,15089828482505968271366),(1416,1842020078430904330),(1417,123623216985036756824997898),(1418,1121529914053157077),(1419,26297235985448724523532298),(1420,106390194929469433955590176),(1421,10589007621191241433136),(1422,1433658),(1423,195164521971718),(1424,123709823361169),(1425,186368428949510),(1426,1932092624492609558),(1427,10551803340134145040398),(1428,1121528814071767261),(1429,111833755868118619773624370),(1430,86871888371745),(1431,1040449725516931207),(1432,136905372278929),(1433,299616249518986732073845473305),(1435,132506923385005),(1436,995415378242396298),(1438,1080993118353596618),(1439,8966198612941531087050),(1440,1080993118353457354),(1441,14428987415),(1442,12618009843415447429145),(1443,27506272508047443628711954),(1444,1666466567536140370),(1445,297137346941367964621597106216),(1446,1058466322848006215),(1447,11142887295272188502030),(1448,13577312603838975057999),(1449,30830486416546749686562822),(1450,120960977551387),(1451,12322934001327489499150),(1452,14429634643),(1453,1558295504352436253),(1454,3039579),(1455,118211594018951),(1457,34457559077345613054541842),(1458,7627077366491404415415201427030088),(1459,179771359182854),(1460,79167052046361),(1461,71335294236807155785498762),(1462,132503232192657),(1463,1080977166776893528),(1464,14020070494803673833564),(1465,1089990971021230278),(1466,1058470170803527819),(1467,1085494518957662409),(1468,1040455773166362759),(1469,8707921672962785788105),(1470,8966203116541158547657),(1471,132506990485703),(1472,118210788843673),(1473,127008022667399),(1474,9150679564477508780242),(1475,1094504467595583690),(1476,118210789040281),(1477,1044962121573015718),(1478,15089576277628300640262),(1479,517290349550164463064450039035320150122540),(1480,2596428233035990418629316967653398),(1481,986374640459923590),(1482,222108463186019),(1483,1085496717980950733),(1484,28110587807869520008265734),(1485,986406530055225478),(1486,14429634631),(1487,198465338834984),(1488,11142090152090762821673),(1489,8966104026352293486731),(1490,1058466873409265803),(1491,127008761258150),(1492,73450951463264434129682638),(1493,127008022642823),(1494,8523382168583599734931),(1495,118207768879242),(1496,63475173277808086433841299),(1497,8929215044004330766538),(1498,777500098112323837167787278395),(1499,1094498968963309715),(1500,71636972158769917806723212),(1501,1657386792259428429),(1502,86867525984283),(1503,132502963200105),(1504,132506856513737),(1505,14429085719),(1506,1612416773058781222),(1507,120960977158219),(1508,121510733349021),(1509,127008022716551),(1510,118210788843655),(1511,2891904),(1512,8560329705972183711912),(1513,127008023060630),(1514,16712106041),(1515,1121529364297343187),(1516,1058466323184050376),(1517,132506923630797),(1519,1085496717980852429),(1520,1121528814004502732),(1521,71032730754029767500349595),(1522,1121523315976560841),(1523,12618090910408166268998),(1524,136905439903965),(1525,1121529364297343197),(1526,136905439977673),(1527,6715191360210583502862),(1528,1121529362350801076),(1529,544988887400505424),(1530,990912328638898323),(1531,1121528813870399662),(1532,56825306493165181198278796),(1533,108207457502166255464276015),(1534,1612416766616059942),(1535,13208990287230585585702),(1536,134706416558269),(1537,6752269527285920612497),(1539,2351232),(1540,1058466322848161951),(1541,576477796478664718),(1542,130306826453197),(1543,7637672708777528352904),(1544,4169446096402129739835),(1545,9187573052624927908041),(1546,73148867582310617599099087),(1547,1094495670428688586),(1548,1058462474557808840),(1549,8670987639222433071242),(1550,932356186828841099),(1551,932325396946477190),(1552,7416311777693990502540),(1553,986399382491603098),(1554,1666395090622799925),(1555,1089990971021189321),(1556,13892935819),(1557,1058470171139195019),(1558,129207784562827),(1559,127007486197961),(1561,13208413748962376736809),(1562,10551929453568162258958),(1563,13892698187),(1564,819750800968704143),(1565,127006881923177),(1566,2434178864865948489930935166894132),(1567,8966158071747718054092),(1568,7707632598309672750977353947643976),(1569,9187564043226314096814),(1570,1121529913046376658),(1571,1121529913046393045),(1572,129206509478030),(1573,132506856521931),(1574,129206509478086),(1575,3121280),(1576,1121528814071611596),(1577,133605092409491),(1578,9187573055923731357870),(1579,136905372410025),(1580,86441553801713007995387935),(1581,851282596369686674),(1582,113812742193227),(1583,123709823377561),(1584,1040445326933483655),(1585,13355924648406880313355),(1586,1040455772629557383),(1587,1094495670428213395),(1588,136904768299161),(1589,136904701190297),(1590,113812741644303),(1591,8264934055531237351455),(1592,5903674262249538740366),(1593,1117026313418735794),(1594,986402131471908998),(1595,13577731441903123890273),(1596,13355951674954057736271),(1597,4464639049123836264488),(1598,66496823753066854013345931),(1599,74962367014719950362837190),(1600,116009685147786),(1601,118211392749703),(1602,1094503917571096746),(1603,14020102016151365050397),(1604,74961665795205130460020768),(1605,1842004685268148230),(1606,1824007878944710662),(1607,123709890822301),(1608,15101132957),(1609,1058459725644292241),(1610,932356186829086859),(1611,120960977551507),(1612,121510666248348),(1613,8117414157133615882380),(1614,1121529913046163637),(1615,11585037213481465929757),(1616,10551947455322220896270),(1617,1040448076048335047),(1618,9187559539076595622088),(1619,127008761233447),(1620,1117024664621220021),(1621,113811198722191),(1622,136904768422005),(1623,1085496166949920910),(1624,118210788909194),(1625,83022926962826),(1626,132506990272685),(1627,98416425255046),(1628,136905372336297),(1629,8966135548799832473746),(1630,14020102020550418202669),(1631,1094498968963571890),(1632,1094498968963571893),(1633,6125438744705404038538038238920710),(1634,73450582456316567458594962),(1635,8523413684433464967302),(1636,6789122481387425939603),(1637,118210990121095),(1638,127007485845639),(1639,131957301944492),(1640,1040455773166624934),(1641,7416487421928285585556),(1642,1612398074918617126),(1643,1040449725651321031),(1644,69823804979453883109982342),(1645,1666447868322136114),(1646,31131758528153741401669642),(1648,129206173147179),(1649,129204025663563),(1650,1878064824006098994),(1651,4722848400468722704410),(1652,11437499272096421175334),(1653,127008023109782),(1654,968390482010407062),(1655,128107534688406),(1656,127008760782983),(1657,1089992620221554834),(1658,8965694131158787776541),(1659,1121528813870399654),(1660,1414162722278776874),(1661,13208990287230585815110),(1662,1049465171377447046),(1663,30829600828698431366184966),(1664,136905372827849),(1665,129207784546474),(1666,927828394320977935),(1667,12322888959833724805134),(1668,113260301246479),(1669,69520835506141548071215146),(1670,12765628834750780792858),(1671,119853277708320),(1672,123155906691105),(1673,7600896314770914394139),(1674,10588822942266880737311),(1675,1085496717980573866),(1676,164378196393990),(1677,837756402579759239),(1678,9150404799263593086998),(1679,96217938935951),(1680,1094503917571063974),(1681,126458199138375),(1682,1094503917638443174),(1683,127008760971335),(1684,995415378779332754),(1685,7600878300365559554063),(1686,12618554794363924963350),(1687,14905478146905801613352),(1688,224308023312483),(1689,100949475365900790123339790),(1690,12322906976431257542726),(1691,3383424),(1692,8486321992267675230262),(1693,8966104026349072146571),(1694,7933045807683017572498),(1695,96217066512527),(1696,130304208887976),(1697,132503232192687),(1698,1058466873409249419),(1699,1843233),(1700,133605831221461),(1701,13577348635934797389872),(1702,1085494518957547689),(1703,1085466478122467473),(1704,7416311777694326096017),(1705,1049465722005807314),(1706,1896078671618916402),(1707,86441553675605619815735313),(1708,990912328639144093),(1709,599232500292500700848365093064),(1710,13355929156955920621615),(1711,981871586695684126),(1712,83565098557457),(1713,4722884447410435317786),(1714,136351656902713),(1715,9187577560622870315189),(1716,8892398125847945208020),(1717,1121524415823773900),(1718,8043694749126906568850),(1719,129207314800782),(1720,1835137),(1721,26297162157915291007500302),(1722,8855364996965891448886),(1723,123709756276893),(1724,6752323570481717518472),(1725,123155906789409),(1726,120406858768467),(1727,108203104088588605979025455),(1728,108202698242195238399959087),(1729,224308023345251),(1730,599232500292500697545736077446),(1731,9150666051479267508390),(1732,2103172047373022330904),(1733,8707921672960638042284),(1734,8966135551550222188726),(1735,1080993118353195178),(1736,14429577351),(1737,128103306305670),(1738,7637744776267170939016),(1739,134706416476340),(1740,1116992770998689846),(1741,891425031574052344718489354278),(1742,1099011914909573335),(1743,1094502817254269082),(1744,13577312603837296934929),(1745,103367622207080622914215958),(1746,8855148803289835233310),(1747,7932820613957418115208),(1748,11437499272096421175318),(1749,12322785372643845726225),(1750,981870484633411611),(1751,12765664862997775466522),(1752,136901614051382),(1753,14430126103),(1754,1292583126337929242),(1756,136904768757875),(1757,7896044219949998620695),(1758,131955220553809),(1760,100949106358957323512569887),(1761,11437373169657520111647),(1762,968389380619190406),(1764,11437247068317056942099),(1765,1819518574713471015),(1766,9187311814154826997899),(1767,4543799557155107736773363735101585),(1768,131951059410991),(1770,13355951674954057474095),(1772,15100797081),(1773,8855504637145870639246),(1774,1121528812594897041),(1775,222657614946376),(1776,1080993118353178669),(1777,224306882388040),(1778,1058470171944239243),(1779,222109000056931),(1780,10847144907794660253719),(1781,15089702393262884872232),(1782,1842038771873669164),(1783,15089981649979047354423),(1784,111829881547431942942285874),(1785,13208337187768711438383),(1786,13893156879),(1787,127007485730951),(1789,1914089222441812010),(1790,12987016787981838319633),(1791,1058466873409659027),(1792,8523413693231168536719),(1793,8043618171433854951451),(1794,129207314800775),(1795,120410415939723),(1796,120410415964299),(1797,1751932692720738310),(1798,1085496716705767594),(1799,1085496717511073962),(1800,15100747921),(1801,8966135553199758000274),(1802,1751930493697449994),(1803,1121523314298642585),(1804,130306960687304),(1805,11437526291494759424041),(1806,6288294709540321106910483858055195),(1807,17833574498879822037737478),(1809,299598718729367594470465421318),(1810,136905506594969),(1811,3911169165217732329512),(1812,1823983689688825871),(1814,11585037196439035723823),(1815,8855504637700055998634),(1816,8892109854235006476430),(1818,7416419864085382987921),(1820,1010267275345448851108805279782),(1821,123709756252305),(1822,86441553765684210439553055),(1823,15100780689),(1824,123709823328401),(1825,132506654736553),(1826,12618523254323059023903),(1827,66497856824778177679360139),(1828,108202661326189092844003375),(1829,1058458625931436205),(1831,1049431081818857606),(1833,86441406191725022686732313),(1834,136905573703833),(1838,16174678121),(1839,113259361722383),(1840,12765628834200420605963),(1843,133605830647955),(1844,136905372786872),(1845,225330477396380492665574211590),(1847,1121498023584923801),(1848,2434154103344120398951144307089448),(1850,134702188298408),(1851,981886983952621703),(1852,66498483964537087903039633),(1853,39216688545571643131650155491791970444),(1854,66196547657538609962229900),(1855,55617266144289887205113992),(1856,132506654679185),(1858,5903665248452677296264),(1859,136901345615989),(1860,7859141725703172726934),(1861,111829881506892948957519927),(1862,12765561280206010277919),(1863,1121528813870047385),(1864,14020102023299264585757),(1865,8707921662516351344815),(1867,614090803558139169737283010694),(1868,71334740848004539675189385),(1869,83569393541151),(1871,544988887333396512),(1872,1094503917571096749),(1873,71032730817082911062605962),(1874,66800715464475091397607563),(1876,129758144356491),(1877,3874072990348069928984),(1878,1035937327380496551),(1881,1040455771018895529),(1882,47688366808428672603897123629693132814),(1883,34456636605016344422055954),(1884,1499182),(1885,981871590654828571),(1886,27808651527885493341773846),(1887,100949475365906288218857486),(1888,86871619936289),(1889,8486497687635838484680),(1890,11142761248908380553254),(1891,86871888822305),(1893,126458200178759),(1894,15100797085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226c03c83131b29 0xe9c37982471b9a 0x8cc11e806d113e 0x4740b6838b14ea) (w 0x142c28885310db6 0x232c64885d107e2 0xfd45f486250c06 0x2fb45f58b010ff6)) (q (w 0x26dc00e868b02b6 0x1b66b885c913ce 0xe8c4f080b70479 0x2e203cc0dd048e) (w 0xe9c1248dd9061a 0x8f203cc0dd00f2 0x91c18c80b7137e 0x37436d86c506ce))) (q (q (w 0xe841ef823c816f 0xfc15880b700f2 0xfcc0db84a101ba 0x3244513806d0ffa) (w 0x2fac580893f0ba2 0x2fb42e48be90c4a 0x35c400e868b02b6 0x2fc201fc9e7136e)) (q (w 0xc64298824702da 0x2b405784f5047a 0x128406e803f0012 0x1b41f987fd036e) (w 0x289c5f48b010c4a 0x17442e48c9117d6 0x74345815b17da 0x766b889e7136e)))) (q (q (q (w 0x39ba01fc84711a1 0x36d4563406d874a 0x315c36f40798306 0x3761d186e0816f) (w 0x15a20adc3d71161 0x49c44f416d898a 0xb0c1dc423390ca 0x244445842b1858e)) (q (w 0x384442842c387b2 0xe9e75c889e858f 0x2f2242c3271161 0x21c436b40bd87c2) (w 0x13be6ad84ee8dc3 0x21da118c2310929 0x1a8c46846f3846e 0x1cd676088c88d47))) (q (q (w 0x17223e3c62518d1 0x265444e47d58ae6 0x15723fdc8f71176 0x742ce4847899a) (w 0x22ee2668528913b 0x34da47bc07b1139 0x1f5c45b49b3803a 0x7449047d790f6)) (q (w 0x1a54410819890f7 0x26de2b9855e936b 0x26fe3408d371025 0x14921fdc3fb0bd9) (w 0x1bd24f3c545024a 0x160467a4a758f9a 0x2aee00e87b294f7 0x26c4564c01d0d3d))))) (q (q (q (q (w 0x2cee00e86f4966b 0xc9c2e2c01d0b89 0x2f7653a852896c3 0x1bb25f8c7cd0a51) (w 0x744844c05989e 0x30c63e68b3a9213 0x1eec0fe85210931 0x313e672869e8a43)) (q (w 0x15f42b08e611cd5 0xffc1fb89b10afe 0x11143f7869f14c2 0x24c0fe457d899a) (w 0x7f424885288d3f 0x25b438e47ef8ac2 0x28401880e898af 0x7060e0871c98d3))) (q (q (w 0xce019814112d5 0x7dc4b5c7191675 0x1fe222807e99bf 0x78a672c07501d5) (w 0x17d436b4cf58222 0x1b5c2a786de9ab7 0x35c6405871c8a9f 0x301632986f91809)) (q (w 0x328a6cac01d1329 0x36de25084a308a2 0x292a6dfc4c30abd 0x12cc2324dc782fe) (w 0x374e34885609b9b 0x7026ebc0a70945 0x301c0fc41c1888a 0x388600e869c9bf3)))) (q (q (q (w 0x12724e3c9c711e5 0x1343b34e2b88fa 0x237413a80f709f6 0x7e400887d914fa) (w 0x6043e886f50e32 0x23764908a5d0856 0xf346438ce10771 0x14e429e87a699c3)) (q (w 0x12bc25487a69c67 0x13a42738344895f 0x1bec2c389209c6f 0x394600e88789c9b) (w 0x395e1fe8b250de9 0x24a272cc01d0331 0x29e42264e5b8d5a 0x12ec260899e9cc3))) (q (q (w 0x398e58085c88983 0x36400d81710079 0x10ec2ff84a30502 0x187420685d10dbe) (w 0x3666b8863a807b 0x2f9c29388e1111d 0x18ee2fa864882e3 0x22fa324c133113d)) (q (w 0x2322447c8e90326 0x2afc34e48e99d36 0x35c600e80d8957f 0x1eca4d4c01d1351) (w 0x25f454e47b3864e 0x399637c86f492fb 0x30a416686410575 0x7450c42bb85f6)))))) (q (q (q (q (q (w 0x14a427d84d89cd7 0x9b415d4e6d8a4e 0x1a2434384a10946 0x9b61ee83130152) (w 0x193a15dcc0712a9 0x27324aac4610566 0x2c6c0fc49cd8ca6 0x30aa58dc0810986)) (q (w 0x40c4d04c0788ba 0x30ae09189249343 0x173a6a8c2351aa1 0x6940f04e73846e) (w 0x3a5604984989d07 0x65e09981971869 0x20524dac5d51369 0x208c2924e9d8966))) (q (q (w 0x3a9e00e8e569047 0x14922dbc01d0b6d 0x6644c68a5d1afa 0x22ee1fe88ba9afb) (w 0x2cea696cd2d1189 0x2d444644b25964a 0x3ac628684f49d5f 0x116c3254ec98db6)) (q (w 0x357e6af88909d9f 0x35ec68881a91401 0x215c4784ed1841a 0x11842f1485390a6) (w 0x1fa416ccd1105a 0x15e452d407f8af2 0x64c75a81f890af 0x3b4e25b84969d6b)))) (q (q (q (w 0x1b6276ac43d14e1 0x19ea1cec39d0d7e 0x149a36cc4250852 0x3b662a08ed7824e) (w 0x170a572c40f15c9 0x2a425145c392fa 0x23446f888c692fb 0x3b6e46688cb118a)) (q (w 0x233446589b511a1 0x14fc48d49b5803a 0x3b761328ba69237 0x120a76fc4c5032d) (w 0x28ac4e04ee18a7e 0x222410888509dc7 0x5644744ee590ee 0x345e1568d169dcf))) (q (q (w 0x2a82107c20f0b65 0xc5c14945b38df6 0x1bee1158c7c8527 0x3732550c7011b7d) (w 0x1bdc7484c7d8e02 0x37e37f80de9b7f 0x11a237fc9c50fc9 0x16044bc4469938a)) (q (w 0x25e61f78ec28fcb 0x3b8a063c01d018d 0x1be454749c5800a 0xee1f7803a8df3) (w 0x5c2547c7011721 0x7468e41718a32 0x2c6e1828b1a9723 0x37a68ec0a70941))))) (q (q (q (q (w 0x7455840df8d92 0x1bde37b8e5a9563 0x2a32567c701159d 0x7452f4217842e) (w 0x2a3600e8d0a94bf 0x2c6a19dc01d0675 0x64c4ad47018e02 0x2c6e5e3849492b7)) (q (w 0xc2265ec3cb1979 0x29a2184c74f0ee6 0x1c72685cb270302 0x20cc353498b9316) (w 0x251e35e89469067 0x1f4e2ae87d303f1 0x2bea4fcc9f90de1 0x1540f54dcd8ce2))) (q (q (w 0x79202ac1c3037e 0xe4432641bf85a6 0x396e491856085a7 0x24b64968e0303f1) (w 0x380e275833f0d51 0x70a4a2c43b1289 0xd2c53f4e9180b6 0x35ea53fc37706ea)) (q (w 0x258a761c20d03ce 0x2202771cd051ba2 0x16bc4584ee98276 0x7446388c310a2) (w 0x745e745af9112 0x43e09d810e979f 0x235202ac05503c9 0xff42264eeb8af2)))) (q (q (q (w 0x15bc67985709ddb 0x3514013885e99e7 0x231c528845d1ade 0x217e2b985791052) (w 0x174c0cc87f70be5 0x19146a0864e9ddf 0x154c1c983949de3 0x117c4b043938a96)) (q (w 0x127c1fa85f0872b 0x252412a807b0cf2 0x743d9449f8ed6 0x154e1ef8d108a97) (w 0x2e8a10fc21f1191 0x266c226467988c6 0x22fe25988be9337 0x2e8e2ee8ad31de1))) (q (q (w 0x1a12779c3111971 0x1afc6b346858cca 0x14c438a856c9acf 0x305c2738ab308c6) (w 0x21a64348dc28e2b 0x305e018822f02e9 0x3bd624984731085 0x2b3277bcd671de1)) (q (w 0x378a3facd4b0fea 0x3be62418465095a 0xc2e185830f0491 0x1f72187c3f50899) (w 0x44474147dd88f6 0x3bee6188ae69d07 0x2bf277ec99d1591 0xe8429a85310bee))))))) (q (q (q (q (q (q (w 0xc144b745f7828a 0x745304085810a 0x298600e8d6292df 0x24d477fc01d0e39) (w 0x1c744b684989e03 0x5ec1af81749e07 0x3c1608e8c0a86bf 0x22dc0c1887310e9)) (q (w 0x248c4e348739b5a 0x1c642904875803a 0x248e14f88388a43 0x21924e3c05f090d) (w 0x3b2a6d6c8c31ca6 0x18d2729c3f518fe 0x2334222871d1016 0x245a783c01d118e))) (q (q (w 0x18861fa8ecb0c42 0x3682784c40b1831 0x368646788511ba2 0x2fb2785ca1f0299) (w 0x22c3b54bed8d16 0x4b46e44f0d853a 0x11c423b86349b93 0x9f413985ee88ef)) (q (w 0x10cc40c86809e1f 0x177473344338862 0x10446588ba69033 0x37145844cb18bba) (w 0x43436d4dc589ba 0x219410e88c8821b 0x34e669c88aa843b 0x2522788c53f10f1)))) (q (q (q (w 0x1d041614f13853e 0x16e4773801d0d3a 0xb0e432889f0246 0x36a400980490339) (w 0x25940fb80f106ea 0x20bc3a0872d0f0a 0x7435685b30da6 0x48c2dc8ee70aa2)) (q (w 0x1e146d48b1c81e3 0x1fac07845b38246 0x227c46982c30b66 0x141a078c8651aca) (w 0xdd40098087085e 0x25940fb816702ca 0x38843a0872d0f0a 0x74232848308ea))) (q (q (w 0x48c2dc8ee70aa2 0x2194078889b179e 0x3c66b2889f11a6 0x14c427585e117bd) (w 0x192c614800b175e 0x1994229897f156e 0x59e583800a82cb 0x22c468881930fa5)) (q (w 0x2dd44ae8889118e 0x2c4d384c509b6 0x179c58385310bc2 0xfcc03d85b910be) (w 0xb0e4618c8302ca 0x17c24d8a390015 0x5941f98c830586 0x34442ce41659186))))) (q (q (q (q (w 0x50c005888912ba 0x59408e813b027e 0x1ec46185b9003a 0x226c2e9879682cb) (w 0xf5c1ec864f113e 0x26743fb8c871162 0x222465087390e76 0x21dc46385310402)) (q (w 0x1e6410685730a16 0xfcc2e885c91922 0x7432586510cca 0x128403d849d07ea) (w 0x226a100c97f1196 0x1ec00e82f70ed6 0xa544bf88cb0942 0x199457942c38402))) (q (q (w 0x52417b8787056e 0x2c161889f07ae 0x2adc25082011852 0xb0e6478a468403) (w 0x1a2217bc01d18ad 0x66417e87f717f6 0xbdc76988cf132a 0x2832217c3fd003a)) (q (w 0x230c4d384ed0362 0x141e4f48a2e8363 0x16ce00e8d231e05 0x30e41f986211e05) (w 0x17740d98a4b176e 0x15c421e85070b66 0x2c4c384ed146e 0x7404f8099014a)))) (q (q (q (w 0x2f2052c48900f6 0x1ec05285b319e2 0x2f621e81b10912 0x306c14a83d717dd) (w 0x226c03d801d0c9e 0x9c30088cb1a3e 0x15c4276800b004a 0x392452740bd817a)) (q (w 0x177446581990fee 0x7400280bd0ba6 0x2c444d8007134e 0x27fc05e4199918a) (w 0x36fc62040bd8bba 0x1ebc32888770f3e 0x2324227864b0b22 0x12ac258804300ba))) (q (q (w 0x125c776800b096a 0x1f3426284ed0ae6 0x15c42b788350f76 0x16cc21e8d370dea) (w 0x66405e88cb1a46 0x1a2c03d88c5040e 0x21442aa801d0c62 0x141a052c1b1014a)) (q (w 0x139c5af89871a76 0x10bc42840a5814a 0x226c6c888c5149e 0x1ec058809f134e) (w 0x9c69088cb000e 0x2bc45ee40b1804a 0xa9a05ec4990962 0x32340c981998eca)))))) (q (q (q (q (q (w 0x265460582bf0322 0x64c0ad41b18ed6 0x1d040d881fd113e 0x3b920adc01d0d3a) (w 0x2fa0d8c0a30706 0x49443281b11c22 0x227c1eb88b10576 0x18c4006815b0266)) (q (w 0x2314058888900f6 0x9c69088cb1136 0x2fe464801d004a 0xeec12782c51d6d) (w 0x6c61dc82e905ca 0x10fc25685bf1cc1 0x230c76585b31a0e 0x2fc2dc8d110146))) (q (q (w 0x64c15d81b1053a 0x4ac44f83d71162 0x1eec3e6815b0266 0x1a7437a876f0e36) (w 0x18c4345807b1136 0x2c4444800d003a 0x348446588c5118e 0x341a05fc025004e)) (q (w 0x227c0998c57017a 0x21444618ecb07ba 0x231405f80a1016a 0x232c006801d00f6) (w 0x222401280271a42 0x8c29a88c70162 0x25ac0fc40b5804e 0x2d40138a50817b)))) (q (q (q (w 0x56e2738b5e817f 0x2c4444807b0179 0x113c4cb8eec8363 0x262a127c7b11c66) (w 0x322c0c7824f094e 0x65c44f83d71162 0x1474241424f803a 0x26b43a087e303f6)) (q (w 0x10f42b984990f7a 0x93c26285710ada 0x18c403d81b102fe 0x2c4444800d003a) (w 0x230c46588c50aaa 0x348405a815b1d96 0x6c605f8025004e 0x15c4127c43d0b65))) (q (q (w 0x3bb21ddc15b00f6 0x346a217c01d14ea 0x227c2b483d70b22 0x5fc4dc85b5087a) (w 0x1ec21784c50776 0x56c46288891196 0x1d5454d442f9192 0x289c21d899f0c06)) (q (w 0x341c2b484710856 0x26e43fb896d087a 0x7ec0bf873b0e7a 0x131428e84fb0776) (w 0x6c318868b00f6 0x232446588c51112 0x56c76581b1085e 0x2c405a80bf1186))))) (q (q (q (q (w 0xeee01280271a42 0x15ba05ec0bd1111 0x2f605e817f049e 0x10be34e8741164d) (w 0x22c405e859110ee 0xeec0cb889f07ae 0x230c76581b11192 0x222400e807b017e)) (q (w 0x2d40ad88c50162 0x2f601280271a42 0x16342c8811b1d8d 0x8342e580bf841a) (w 0x13142df8eec8363 0x10f43dd85691a0e 0x231400e85b30dea 0x28c46188c91196))) (q (q (w 0x2d40ad81b11a22 0x9400d80271a42 0x2c403d80070046 0xeee00e8a75017a) (w 0x4cc0bd8db111a5 0x10ee77685290a7e 0xcc18a839b0491 0x74c6de8c6f02ee)) (q (w 0x1eec2b88d0703aa 0x742d986f5087a 0x232410688cb118a 0xe2c43440339186) (w 0x149c2df817b1a0e 0xcc44f813304aa 0xeec618843b098a 0x2844618ecb1136)))) (q (q (q (w 0x34446bd87350146 0x2f410681b11192 0x222405a815b118a 0x9c69088cb0162) (w 0x1c01180250036 0x16c5c9401b80f6 0x230c03d85b2804b 0x942b8843d141a)) (q (w 0x2c4c71940278036 0x341c77684a70b7e 0x1bd43a087bb0f9a 0x7403d88c30d3a) (w 0xce46480431112 0x297441a84bb1881 0x227c06f8d371242 0x194452883f5032e))) (q (q (w 0x2744288d110c96 0x164421188c90066 0x17c6a28c230ae6 0x1314276800b00ba) (w 0x1a2c03d8025004e 0x294444801b003a 0x22c2012c5e50a32 0x65c44f83d7085e)) (q (w 0x2747728a5107ea 0x294444801d00f6 0x15c4262802510ee 0x11c4683402780be) (w 0x26e439e844f12da 0x289a019c181164e 0x35ec05f80a18072 0x1c443d880331dca)))))))) (q (q (q (q (q (q (q (w 0x494095813110ca 0x15540c08d73023a 0x3b1a019c8771112 0x3b946bd80b19c22) (w 0xf5c44f8197016b 0x230c76580331162 0x15c42b784c5004e 0x1ec004804300be)) (q (w 0x146405288890c62 0x230a013c0250bca 0x13b45068571049e 0x6c03d80270016) (w 0x10ba013c5e50a32 0x2f64588033803a 0x3b1c2e580a102e9 0x2ec05e820d1af6))) (q (q (w 0x28643b888900f6 0x3b1c5288cd3144d 0x10bc49d820d1af6 0x3fc08188b10142) (w 0x16c00584ed0372 0x1ec0128877004e 0x294444801b003a 0x4cc1258abe804b)) (q (w 0x1aa444f81b3063a 0x13b440c8bb7141a 0x232c2ee89ff0016 0x6c00e8519004a) (w 0x3b1a012c0a51112 0x2ebc2ce87350b22 0x287c2b6811d00be 0x222400e807b145e)))) (q (q (q (w 0x9446284e7014a 0x2c0818a2e804f 0x231400d802700b6 0x174439a4025804a) (w 0x1674050c20d004f 0x2ebc444801d00f6 0x47400d800b028e 0x2ee4b581fc814b)) (q (w 0x2c27580a50a61 0x7477740a58036 0x29412a89ff1196 0x2f652288cb113e) (w 0x22c40c9801d1e09 0x172c10685ae817f 0x232468889ba81ff 0x2fc29a83f501fe))) (q (q (w 0x21441ec88b10326 0x26c461814d1112 0x231c03d80af0156 0x3862055c0a5004a) (w 0x1fd446985c9194a 0x233c6e8894107ea 0x194424488cb0402 0x250205fc0ab1136)) (q (w 0x2fe24480bf0816 0x25041eb83f50179 0x233c38081931162 0x2ac44d8025118e) (w 0xdf469e40bd90a2 0x59429886db0d4e 0x3fe1f984dd0d7a 0x167444f8e150981))))) (q (q (q (q (w 0x15e407f80c71242 0x383451883f309f2 0x2fc4648d11017a 0x27fc32585d30ca2) (w 0x244c004804300be 0x7403d88510172 0x2ac01288c70036 0x292055c4891112)) (q (w 0x35fa052c0ab013a 0x159432740ab8c0a 0xa4472740bd8c8a 0x3fe2e88d10817f) (w 0xe0c6b04103841a 0x4440ba415b90a2 0x1ec6b788c682cb 0x4cc61a89110363))) (q (q (w 0x74e2bc8bf28373 0x3c420dcc1b91161 0xd8c0f341d5803a 0x466004806b0232) (w 0x177c463833b1c25 0xfcc2298451119a 0x28c207883d156e 0xf7444d83df1112)) (q (w 0x339c6e388c68403 0x177c584831d0676 0x222400e88cd1bee 0x226c1eb88b107be) (w 0x25443f4424f87ba 0x5d21bec88910ca 0x5040188235022e 0x28c71f88c906fa)))) (q (q (q (w 0x222445888c70326 0x1294015886486fb 0x228438c843d041e 0x177435383790dea) (w 0x28cc289850b0a22 0x2224462801d0ae6 0xfbc1eb88b107be 0x35ec2bd88dc8057)) (q (w 0x222400e8e411192 0x2492107c877118e 0xde64328ec7024a 0xdf443b802b041e) (w 0x8041278d6f118e 0x222405188c5003a 0xae1eb88b107be 0x806444801d06f1))) (q (q (w 0x80410785731ac5 0x21dc0c0801d118e 0x27f446542019112 0x233421e8df7053e) (w 0x346c1008d6f19e6 0xf7c05188c5003a 0x23441ee889b1162 0x27f2100c3d70056)) (q (w 0x37dc14f88cb186e 0x741be85ad119a 0x22c41ef80a3118a 0xac46883dd1136) (w 0x27f2100c20107ae 0x10f422988cd053e 0x20f455b83f31196 0xac4688201081e)))))) (q (q (q (q (q (w 0xf5c1ee88b11136 0xae005801d0146 0x1582100c603120d 0x231c21e84cd0326) (w 0x83e4588c1b08ba 0x3744127c6510d0d 0x17544ab8d5d05fa 0x260c405820f119a)) (q (w 0x178437a871d0fb2 0x22c4462801d11a2 0x2224428808107ae 0xf7444d85e507be) (w 0x10f41278638841f 0x255c17e8dd1156e 0xa7c38e89831016 0xf5c458801d119a))) (q (q (w 0x21441ee889b0102 0x1da127c3df1112 0x21945728597022e 0x83410a85531dca) (w 0x11744638e770576 0xf5c458801d08a6 0xf7c44488510102 0xf7444d824f0036)) (q (w 0x6e55b820f0bca 0x7e4463817f19e5 0x1c64081801d0576 0x226c040801d0dea) (w 0x22c41ef888910a2 0x99c30085dd07ba 0xac00d88cb0832 0x396a03bc3d70016)))) (q (q (q (w 0x117446384cd0326 0x17744688077087a 0xf5c45888c5003a 0x99c30083df1112) (w 0xac00d88cb0832 0x10f455b40778016 0x1dc466829f01b2 0x99c20c86010ba6)) (q (w 0x22c444d801b1196 0x2c00e83d707ba 0x3744510401b8056 0x21e4471402b919e) (w 0xbf450c40778dea 0x114c60d40d9852a 0x14003801a841f 0x93e3e68524842b))) (q (q (w 0x8521bcc3df0e69 0x8c3824215957a 0xeee20b895286fb 0x38a1cdc39b1cfd) (w 0x300c124440f80e6 0x35ec1cd840f082f 0x154c051803107be 0x2daa207c141041a)) (q (w 0x53c521442f93ae 0xde62078378829f 0x14d2207c4fd09ad 0x30a4033443b9d5a) (w 0x274511845500de 0xfd403d819680df 0x10e4148862e887f 0x113e71786468873))))) (q (q (q (q (w 0x255c4a48e291bcd 0x1dac2ec4471853e 0x1c2c12087551c52 0x375423883010606) (w 0x2641054471853e 0x14ac65d44ab8342 0xa464144b1998e 0x1b6a260ccd119b2)) (q (w 0x137435e85311066 0x1a1c74982b689f3 0x38342298665166e 0x2de31280b68a0f) (w 0x7a2289c1231221 0x12aa0f4c34118b6 0x356c29644ab8456 0x14b42fa8d8c8a33))) (q (q (w 0x14742fa8e028a3b 0xccc709451d8a5a 0x1596383871e8aa7 0x15822bdcc071d45) (w 0x1f640c687d101ee 0x14fc29345978dea 0xe7c24a459d87fa 0x15c42b6843d0ae6)) (q (w 0x1f8c4db8568873f 0x7e41188737087a 0x2a12118c39f02fe 0xe441ba439f887a) (w 0x18862598e4c8b67 0x3462380c5451dad 0x7441c470581ea 0x133c09587ee8e3f)))) (q (q (q (w 0x12cc28f84968e5b 0x2e342a44737959e 0x1e1e17b8d348a93 0x1b523ccc7c31cd9) (w 0x64c0fe46d5803a 0x1ebe2a28b248f3f 0x2ed23e8c18910ed 0x20da3e9c8d109ce)) (q (w 0x1ab460247e9879a 0x11a44d0800a8fdf 0x1fd62ea8c7888d3 0x20be041898f1229) (w 0x313a419cb351a19 0xc9c41b87590aae 0x348446845578d5a 0x16fc57884929073))) (q (q (w 0xff472b85290a7a 0x124e37a87cd0f76 0x1bd62ba8577133d 0x166208cc1190df5) (w 0xfca2bbc577094e 0x1d4539485f89f2 0xfcc2058dd690d3 0x228614f89e290f3)) (q (w 0xc9c18f832508e1 0x1c74450876f1016 0x164c61f44718d3a 0x32fc468469d8b2a) (w 0x75e0eb88d08e3b 0x9346e1827905cd 0x1cf44c1873b12e2 0x1cf609188648e77))))))) (q (q (q (q (q (q (w 0x6041088a69164d 0x1aa446842118102 0x23764c283b48d53 0x13142e986910d51) (w 0xf1419183b68d23 0x241e5d488d091c7 0x34ca3cfc0930f3d 0x12dc04240838106)) (q (w 0x244e3c18914810b 0x233a490cc5311a1 0x3b924a0c8cd0fde 0x9224a9cec71c22) (w 0x5f231fc9af0c7e 0xa3e21c862f051e 0x259600e80931bf1 0x2a2a4bfc01d137d))) (q (q (w 0x1974494498b803a 0x15822bfc01d0afe 0x1cb2494c191088e 0x2d1c24a472d831a) (w 0x265e0498ae9132b 0x1b065c286c114cd 0x2afa4d3c09b1521 0x743d9832705c2)) (q (w 0x26ae4d588d08f67 0x23424dbc5dd1acd 0x1a2c1a344e789ce 0xcce19988d0868f) (w 0x234219bc33711a1 0x1afc46843398672 0x1a9635288d08d7f 0x2342353c6a711a1)))) (q (q (q (w 0x1a2c36245dd8bba 0x25664ac88d08d8b 0x23422f1c68b0bc5 0x1a6c46846a18d42) (w 0xd1634583448d37 0x119227ac68b09e9 0x742414465803a 0x1b4e00e86d28907)) (q (w 0x1b42367c01d0d9d 0x137446846d1803a 0x138627088d089bb 0x13ca272c4e511a1) (w 0x1a2c27b44f38d16 0x13b627688d089ef 0x19fa275c4eb11a1 0x7433d467f803a))) (q (q (w 0x1bae00e86ea8cf7 0x19f2378c01d0de1 0x74376467d803a 0x157e00e855e8ddb) (w 0x1bba2ccc01d0b31 0x1a2c1a146ef803a 0x1af635e88d08687 0x234219fc33f11a1)) (q (w 0x74340433d867a 0x26e650f88d08d03 0x28fa2f0c68b0bc1 0x292c46849bb8d16) (w 0x275e57588d0937f 0x1fb22e3c01d0b8d 0x2e1446847ed803a 0x287e3458b729433))))) (q (q (q (q (w 0x2342510cb1511a1 0x245c4684a2396fa 0x193600e864c922f 0x234251bc01d16c9) (w 0x2c244684a339466 0x20fe00e883e9473 0x2faa51fcc4711a1 0x304c4684a438d16)) (q (w 0x292e62a88d0948f 0x310252ecb8711a1 0x24044684a69803a 0x29d63458bb29203) (w 0x134a1bfc37f11a1 0x31fc46844d3803a 0x2a463458c269517 0x234254dc68b1829))) (q (q (w 0x33144684ab798ce 0x2b9666088d0957f 0x23421aac35511a1 0x32744684aeb967e) (w 0x2c263458be895e7 0x23f258ac68b1801 0x352446848fd803a 0x2cfe63988d0963b)) (q (w 0x234256ccad911a1 0x23944684b479b3a 0x2d7e65d88d091cb 0x23423c7c01d0f1d) (w 0x28bc4684b659b3e 0x264600e8990945f 0x2342319c01d0c65 0x384c4684ad795ae)))) (q (q (q (w 0x744de88d096d7 0x278e00e89e2937b 0x23425b9cc8511a1 0x744fe4a039406) (w 0x97e12f88d093fb 0x198a52dc01d14b5 0x7453e4663803a 0x1f2600e87c894fb)) (q (w 0x234219dc33b11a1 0x743ac4b7d9d42 0x24f6345893c8eb3 0x321a533ca6711a1) (w 0x745564b85803a 0x216e345885a955b 0x652558c68b1561 0x189c4684195803a))) (q (q (w 0x2e1e5db88d08c4f 0x1a5a492c01d1249 0x1a2c6c24697803a 0x16b634585ac971b) (w 0x23425c9ce6711a1 0x743b5414d829a 0x2ea66c688d08ed7 0x77a5d9cc3f11a1)) (q (w 0x7453d41df803a 0x1a2c3154a7b91a2 0x2ed63458bd68c57 0x1fea58cc01d1631) (w 0x1a2c27747fb803a 0x223644688d089df 0x30aa5dbc68b1b2d 0x34944684bd7803a)))))) (q (q (q (q (q (w 0x15f600e857c97bb 0x33821cbc01d072d 0x740e04be9803a 0x2fae00e8ee08383) (w 0x215a5f7c01d1af9 0xe744684857803a 0x2fee3458eda873b 0x26d2600c68b1d91)) (q (w 0x7436c49b58d16 0x302e00e8c4e8db3 0x3ac2416c68b1059 0x7465e4c138d16) (w 0x251e4a388d0982b 0x33ca613cc4511a1 0x7403f4c2b8d16 0x21d6345887480ff))) (q (q (w 0x127a38ac71511a1 0x3c2c468449f803a 0x2e8e5d188d09873 0x339a61fcd6711a1) (w 0x744fc4c41803a 0xb4e00e82d293f3 0x3be215dc01d0575 0x19e44684c45803a)) (q (w 0x311e70188d08cf3 0x2342219c01d0865 0x3bdc4684c4f9ca6 0x315600e8f0c98a7) (w 0x234262bccb111a1 0x7449145538aa6 0x206640c88d09247 0x2342012c02511a1)))) (q (q (q (w 0x7406c44b18962 0x13e627c88d081b3 0x234262dcdc511a1 0x7405e45e78bce) (w 0x43608688d0817b 0x1de00e868b00ed 0x234228ec51d11a1 0x7411840a5814a)) (q (w 0x165e00e85968463 0x155a345c86711a1 0x742494557803a 0x15de00e85768927) (w 0x228242fc85f11a1 0x742384867803a 0x11c634e88d0803b 0x234231fc63f11a1))) (q (q (w 0x1b04468469d9c4a 0x22864db88d08d83 0x20ca0e5c9030395 0x18cc1dc48338b02) (w 0xee60c48581079a 0x37ea319c0611c8d 0x23aa468ceff0baa 0x1bb2481c8e70a7e)) (q (w 0x1dbc71049b78d1a 0x230c3f2887698cf 0x177c56b47e5919a 0xd4c6054c6f873a) (w 0x388438d83231c5a 0x326c0e181e698e7 0x23d40e688828387 0x23d62b98a069107))))) (q (q (q (q (w 0x31fe44f83271369 0x232c4668d7f113d 0x21fc1098894990b 0x21fe1938c408427) (w 0x132a643c08f03f9 0x2cec3ec87e70e5e 0x326e32886ec8997 0x1bb23f4c5870fd1)) (q (w 0x1f76356872b0fba 0x35da64ec10109e5 0xb3c1ea422d845a 0x329618e86a69943) (w 0x2f1a658c17f19bd 0x10f45754bc78b22 0x32f62bc887a9977 0x233265fc6e310f5))) (q (q (w 0x35c2660c3271352 0x13346054cc58bb2 0x334e0408d9499a3 0x39643fb8df31195) (w 0x3c042f74cd98c06 0x220e44188ea99c3 0x12723e8c7d1118d 0x198437848eb8bea)) (q (w 0x339e25c85988cc3 0x33ce1b98de906e1 0x346e18a807301d5 0x255a3d9c7b30175) (w 0x29cc2964d1f8196 0x175c6e5869494e7 0x17ac2ff88ca9a43 0x1eec30181cb1da6)))) (q (q (q (w 0x388459d897f0ede 0x12dc44d86731ba2 0x41451741cb90a2 0x3292082cabf0e3a) (w 0xa0412445eb8d56 0x2afe2e98cfa8503 0x2422652c3f51bad 0xfea282c4c90a0a)) (q (w 0x133420343fb885a 0x3b4a203c6f50f36 0xd5c1a1479b87ea 0x2b7c1b082488687) (w 0xc36188830d1cd2 0x234a188cbf11675 0x2fb456d43619282 0x29843738c0a9283))) (q (q (w 0x2b6e19384cd0eb2 0x2342507cefd141d 0xc146694bf18ca6 0x307e60f8d1099a7) (w 0x2272691cc310a49 0x64c6da4d258102 0x21544278a991a67 0x10f4005845f07ae)) (q (w 0x2192427c4c51a4a 0x51424e884f16d2 0x4740838889157a 0x21566998910909f) (w 0x22c2427c84f1d71 0x213a42ac8c710aa 0x21cc66f484f9456 0x28ae6fa889c9223))))))))) (q (q (q (q (q (q (q (q (w 0x41c55e884f0015 0x213c083801a909f 0x35dc60f84a496d3 0x834002845f016a) (w 0x1ac50981e29a67 0x8340028c1f1a22 0x18c0f14a13816a 0x1734509406380b2)) (q (w 0x34a4278850f041a 0x10f442a4a139a66 0x222450984c5023a 0x41c4278b6907ae) (w 0x226c4b58a9890ab 0x32c40f1496b992a 0x25ae4b5823500d6 0x244247bc8f70949))) (q (q (w 0x143c1eb885512d6 0x284c08e8d2909e2 0x22244278b6902a6 0x47447b4153820e) (w 0x213c08388891426 0x54e5b4815308be 0xc42427cb5519bd 0x215646283f5098a)) (q (w 0x54c47bc52b023a 0x8d611a8a0082a7 0x234a488ca111909 0x23144b5c8c903aa) (w 0x284651688b09403 0x54c083837d02ad 0x2a660838caa945b 0x32ca078c0f11111)))) (q (q (q (w 0x2d5629584a3020e 0x2da610680631af5 0x14ac444811d1455 0x30841f94c95945a) (w 0x307422a80591843 0x14ac2514059813a 0x8c60f4455945a 0x115664a810708aa)) (q (w 0x28b42958a990945 0x54470880b89533 0x41c54c84a30046 0x1154516852b02a6) (w 0x8c29589c48047 0x2bc25140b9945a 0x28b429580230172 0x234a05cc9810047))) (q (q (w 0x8a0a8c8650f5e 0x158c694415387be 0x1ebe05c88c888ab 0x54c083837d02a9) (w 0x131453188c682ab 0x1ebc21e8b5508be 0x1144278415582aa 0x220c460437d87e2)) (q (w 0x22e40c485608f5f 0x2aba0c4c8e710fa 0x8c0aa813d020e 0x62429f87ae90fb) (w 0x2cec3e687d90a4a 0x177c2fa8b0a8313 0x18c0c486d7021a 0x143c28683db0406))))) (q (q (q (q (w 0x47427b84f108d6 0x231421e80b9098a 0x4fc1be845502a6 0x21f4083802302aa) (w 0x41c0aa813d18ea 0x82425240b98046 0x8e01180b911ee 0x79a05cc4f50299)) (q (w 0x1b7a038c0711d4a 0x115c53a41078c4a 0x12d424b410d87e2 0x1c0c1e2878c82a7) (w 0xc9c0c381851352 0x556126825310fe 0x25320c4c1270b65 0x277c31642038ba6))) (q (q (w 0x3ec59184d88413 0xff4753831109f6 0x227466f8049011e 0xf1627388c486fb) (w 0x2bc424581350a4d 0x16f425681df0a46 0x136659d87d90f9a 0x1a227bc995092d)) (q (w 0x1c6406881f90392 0x1e9c3908b3b0e4e 0x140433f86570caa 0x3a034c3050866) (w 0x34c00b80f30aca 0x57c17381fb03f2 0x206c3b787410e52 0xc142cf855f00d2)))) (q (q (q (w 0x1c9c068400f979e 0x258c48580470eda 0x1ec00783050542 0x1a60998310808f) (w 0x3465e481a703c9 0x2d1c1f985110e29 0x34e2ee8a23172e 0xfca0afc2f70931)) (q (w 0x17742bd41c98d7a 0x17741ec8104860b 0x340c41e84668867 0x2d7c1ad83bd1de2) (w 0x245c14286a30d52 0x17746788007000a 0x2c721adc83904ce 0x36434343bd8bba))) (q (q (w 0xfcc5458d031ad2 0xd6c1de84f118ae 0x1c2ee89170496 0x20e4132889b000a) (w 0x1af40db83f281b3 0x3641aa861d18a6 0x99c48b82850bba 0x5342e440d99072)) (q (w 0x139461341b7901e 0x1266251846686b7 0x245af83bd09e1 0xbe45b98d030932) (w 0x331c41c83d905ea 0x6de0db80d90bba 0x20e42ee83810d51 0x17741c08a388933)))))) (q (q (q (q (q (w 0x13c2286c1b71072 0x20e424c850d070e 0x2cfa1c3c009036e 0x2c15b833d048e) (w 0x98c06c85dd07ae 0x12661c38839036e 0xe0435489c30b91 0xa142ee861d18a6)) (q (w 0x6dc48b88390932 0x28e419e800a8703 0x168471f89c08933 0x340c23385c907be) (w 0xe1c24c838116e6 0x20e406c81b704c6 0x1b7c50c40d98bba 0x340c1f98ba706f6))) (q (q (w 0x211450c41b78bba 0x2dac27881b716be 0x10d420884670012 0x340c5b983f3081a) (w 0x2b620dbc0d90bba 0x18bc016800b08c2 0x177433882431b0e 0x177458e81b684c7)) (q (w 0xdee48385c8836f 0x3641bd840d1831 0xdee2ee8b1d14ba 0x1774122833317a1) (w 0x3bc413083408703 0xe062ee8bdd0702 0xe1e1de8acb06f5 0x2f445b583d71551)))) (q (q (q (w 0xfc13f82eb1cea 0x10d42088aeb0d12 0x3642ee83ed174e 0x6dc1bd82cd0c82) (w 0x7e201fc387077a 0x2f5206cc0890322 0x6de60585c50d56 0x35c213fc33b0d51)) (q (w 0x9fa166c631103a 0x64c59a88f3098a 0x15542448889151a 0xa7c16686310bbe) (w 0x27b213fc3df088a 0x1a1c46742cd84f6 0x19445648809140a 0x95473582fd0382))) (q (q (w 0x232c13f889f053e 0x18c414f87e48383 0x21d4462427f8912 0x17b4299869885d7) (w 0x2a0430c85fe8677 0x2acc20d8bab1902 0x15bc64b81bc86f7 0xe1e66583f2837b)) (q (w 0x281a089c4df0225 0x2e6429243bd8aa2 0x10543f688c48a1b 0x5245d6441587ea) (w 0x14ce2ee8b3e8293 0x28622b2cbd307e5 0x177400484eb18b6 0xd0465483808b3f))))) (q (q (q (q (w 0x2cfc1228e968b67 0x340c23f82b30b66 0x2d7c26e856507da 0x2eac2cf800b0bba) (w 0x15962f385648b67 0x2c23f8b750b65 0x167c2b285dd0cca 0x2f4447447f9756)) (q (w 0x214c6e88ee31a0a 0x3acc1488ec301ca 0x2cfc12483d50702 0x226c2ee89ff007e) (w 0x253c49640bd9112 0x18cc461809305d2 0x92c4f583671d86 0x9141998d870d4a))) (q (q (w 0x11fc1ef8889017a 0x15c61c889b0cca 0xabc15a8a5d185a 0x2c03080650566) (w 0xa541f88bab0b3e 0xfc2ee85651a06 0x116c61f8ba280af 0x15e02b85dd0aca)) (q (w 0xbd413482431555 0x14743548bdd0672 0x2c2758c470c4e 0x15946818bab00ae) (w 0x31c202bca2f0bba 0x317429140658456 0x63400a8b52817b 0x337c188853d0092)))) (q (q (q (w 0x9a62668efb113a 0x182c2f684270d9d 0xc7435586a48523 0x12442087668567) (w 0x29944c8855b0ac2 0xcce26685430a76 0x1bd219cc54108c9 0x1c6425680d91c2a)) (q (w 0xd9e59d8e51140e 0xdce1b9899303ed 0x20e21c0ccef1715 0x106e5d580290836) (w 0x2ba2232cc3b0da9 0x24745f542f785ee 0x2c942478e5088ff 0x372c12c870e8a3b))) (q (q (w 0x156e0998af706ee 0x29422b2c1331139 0x255a21fcd6f087e 0x4ec298459f98ce) (w 0x8bc053820a8b67 0x2cec3dd84f6845f 0x18960a380568c17 0xfca313c2550311)) (q (w 0x13ac087462d9aa2 0x19342f585c48c5f 0x9b61ec826c8bd7 0x2d21ecc1ed10e5) (w 0x2e4694463383da 0x19060f68aac8173 0x3a351c08d0e21 0x233444488c90102))))))) (q (q (q (q (q (q (w 0x16c703400f90a2 0x21dc14f82108e43 0x214446688891162 0x2dcc20683951422) (w 0x30a470483df07ae 0x1284057889b093a 0xcc43b421188be 0x29b2019c8891162)) (q (w 0x12841088cfd004a 0x15bc4dc8005093a 0x44587421188be 0x21445898c1d10aa) (w 0x1c6425c84c31c66 0x10c59d887b140e 0x23142b785730ae2 0xf7c444845f1372))) (q (q (w 0x1c9e4648211119e 0x1c6c41a8be91199 0x60471089b3141e 0x15cc2c888771422) (w 0xf7c444845f0ade 0x84446783d71162 0x1ac21b80e28423 0x2d45098c1f072a)) (q (w 0x844393820d1a22 0x26e41ef8009000a 0x2712108c45f0ae2 0x1c841084727881a) (w 0x34440ad8ee48423 0x1ca61ef80b482b7 0x1ca403d80ad0065 0x1db60c0871e8e53)))) (q (q (q (w 0xe52394c7291c0d 0x24615845f1462 0x1ca40d5821108be 0x3c26188c88423) (w 0xf5c108400f90a2 0x22c43ac889e8423 0x2be0578e06872b 0x2132394c4e1128d)) (q (w 0x1e3645688a71542 0x3e467800f1135 0x2b40048005183d 0x8346bb47af9c0e) (w 0x27477287af0fcb 0x289a3d7ce07015a 0x2272393c0af0e4e 0x224a40dc8c50c92))) (q (q (w 0x206c4428da51b2a 0x2b43d78727013a 0x2bc44d8e0700f6 0x5e2393c7570422) (w 0xf8c4f083c103ba 0x301c59b86a1047a 0x10d43938b0d0d12 0x117c27985d10b46)) (q (w 0x164402e809d015e 0x1d5c2c7858d144e 0x844002800902ae 0x117c2b88e07015a) (w 0x117c3ab8a271462 0x274021800e82f3 0x5e43d78e07015a 0x26e405785e1180e))))) (q (q (q (q (w 0x27cc3fd400f88be 0x10d62408e210ede 0x91c1678e370781 0x28f451480b70632) (w 0xfcc240800f086a 0x178460385a30816 0x226c108856f101e 0x17404e807b015e)) (q (w 0x136c22f89b91c0e 0x11a007c45f0ae2 0x213445688ab0986 0x11c03d8564808f) (w 0x65c4cc8a06808f 0x127455183f518a2 0x381c04e807b008e 0x3c46281790f5e))) (q (q (w 0x15bc2858573098a 0x226c108845f0ae2 0x15944534047815e 0x1ebc703807b008e) (w 0x84400788c502f2 0x2664581878c808f 0x229c4d98a070fc6 0x10340cb83f30902)) (q (w 0x1ec023849d07ea 0x5e43d78e07013a 0x13140078211118a 0x15c42b7850b0ae6) (w 0x2dfc210404788be 0x226424e86511652 0x14fc49784bb14d2 0x281c43d88350a7a)))) (q (q (q (w 0x11c448884b1366 0x381c056809d000a 0x30ac46281790f5e 0x15bc2b9800f0012) (w 0x266c5f5404788be 0x33f436b88af1332 0x231424e843f07ea 0x2dcc603869b1112)) (q (w 0x15bc2b9804700ba 0x246158571098a 0x2b43d78179001e 0x1422f82111c0e) (w 0x2bc21f88a6815f 0x15c426280471112 0x1ebc0bc800f118a 0x84422f8e07015a))) (q (q (w 0xca41bb400f8e42 0x3c6ff800a808f 0x2be0448710815b 0x4120bcc4e70ad9) (w 0x27ec1054211988e 0x199475485068633 0x117e14a871e886b 0x171459d868f049d)) (q (w 0x93e1c8812705a6 0xb4e21284751731 0x19f2279c51d1139 0x26cc73588130bd2) (w 0x222404188508a0f 0x226a041c8cb119e 0x1124631451d8d3e 0xed402783b68b47)))))) (q (q (q (q (q (w 0xf2c15886f08d1f 0x11b623688cc8563 0x274a26cc4d903a5 0x17745af469b881a) (w 0x1c8609b80648d43 0x2a0bec3a502f9 0x8340738c6900d6 0x344469f8b2d1d82)) (q (w 0x4dc0b247278b72 0x5962bc87c8826f 0x7c457385bb14c1 0xff40af475783e6) (w 0x1ebe0a389a48f1b 0x1bd23e4c5e90d29 0x11cc43d46f5897e 0x2cec3dd84a7092a))) (q (q (w 0x47e08f870e8ff7 0x206e46381931161 0x267a41ec5790ded 0x36470a83670a8e) (w 0x226a06ccb3b0e32 0xf0c3ac484592ca 0x50c018835e9097 0x215641b88d2909b)) (q (w 0x1c9a439c11707e5 0x5741bb47278626 0x27b20aec32719d2 0x261243ac297053a) (w 0xedc38f8297053a 0x2f4214ece210e36 0x221c05d471f8bba 0x20ec29847b38f66)))) (q (q (q (w 0x36cc6d4411b8236 0x220e08e837490fb 0x1a52109c21311dd 0xd2443ce1b1c4e) (w 0x377c12040358286 0x23bc2cf88b8911f 0x15745ae89f68b3f 0x214472f81529133)) (q (w 0x1eec29a83f51192 0x320c46181539676 0x22b60a583e11136 0x332c62f8bcb1601) (w 0x46c0e880e29183 0xc41058007182e 0x364464188c1115a 0x233208dc20d0296))) (q (q (w 0xf7c44f88b110fe 0x226c105817f07b6 0x8340a58d9107c2 0x14d420982c283a3) (w 0x86c43b48ad8296 0x88443288ad10a2 0x21a4233421b8236 0x174410e81a30a6a)) (q (w 0x320c0e88c1b0436 0x364410583e107b6 0x52c002820d0bc2 0x2aca0e8cbcb0236) (w 0x1d4071421b89ba 0x84209821b07e6 0x27c2e8821d179a 0x7460e8811b041a))))) (q (q (q (q (w 0x46c0e885d10441 0xe6c124411b841a 0x92420989e483a3 0x86e03a807307e6) (w 0x83407f820d15c5 0x46c10680270236 0x104e08d80a0804f 0x172c64781db0069)) (q (w 0x5d408b821a806b 0x3444018884d02f6 0x9c2098143006a 0x35ea013c11b041a) (w 0x46c10680270ba2 0x79c1e187ee804f 0x1ac6a281ab119a 0xd66888d7b041a))) (q (q (w 0x46e6bd802712e9 0x365446586191715 0x226c03d82fd05e6 0x83439380e301d6) (w 0x35ec013800b00d6 0xda468887350072 0x1a041fa89428287 0x3ac03d82fd092e)) (q (w 0x50c46784b301c6 0x26cc59d88130f76 0x2c035820d1192 0x1cd401c8d7b004e) (w 0x226a0a1c8c31a22 0xbf432581950b3e 0xb4468d807b0136 0xe8407180eb0592)))) (q (q (q (w 0x14d40bd82490822 0x227c0a2839b1806 0xe4035820d0286 0x3c68887351792) (w 0x35ec013800b0236 0x4446a88bc88137 0x1cd408d809b0276 0x328204dcd111af6)) (q (w 0x1ac11a81e7022a 0x116473e8c208237 0x1cd4106806b00be 0x369a0a1cd111af6) (w 0x6fa0cacbc90072 0x43c0ca81e506ae 0x50c005811109d2 0x35ec39a8027041a))) (q (q (w 0x35ec04d89771a22 0x254c3f2809b804e 0x9c005409b8136 0x8220a1c09b0f5e) (w 0x214c4ff83a913c2 0x10dc24b85e102f6 0x26ec3dd83f50822 0x308c6778b3b1702)) (q (w 0x1ec02f84db1186 0x28bc10585310956 0xf84007813f07be 0x364c0714195841a) (w 0x2d8450a838b0dbe 0x12ac08e806b0132 0x177a0edc20d0442 0x19e42c985951766)))))))) (q (q (q (q (q (q (q (w 0x227c0ed8179020a 0x50c0ca88b107be 0x50e04d8d47004e 0x87c09f860f0415) (w 0x1ebc0138143043a 0x261c04d8d47041a 0x73204dc0270136 0x2cec3ec887716b2)) (q (w 0x22c404d88c9118e 0x26a20a1c21d027e 0x27440054195863a 0x29ca0e6c02713d2) (w 0x36a45c8838b1802 0x76e44f820d064e 0x1bec0f485150d4d 0x1e140ed814d09ba))) (q (q (w 0x47409f88b11c42 0x684255809900d6 0xf7c04d81cd0012 0x15442f541cd8286) (w 0x76e27c8d6511a6 0x92c12a882d1195 0x38843c281db02ba 0x219445883e11136)) (q (w 0x47409f802313d2 0x29c46483df113e 0x19400541db839a 0x29c0ed81e98956) (w 0x7360a18027039a 0x76e053802703d1 0x76c4f4806f10f1 0x39c144804083b7)))) (q (q (q (w 0x68408c404181c6 0x46411f80408233 0x4fc4f4809900d6 0x23320f4c027041a) (w 0x13144b786990ef6 0xc9c72c88210a62 0x15cc59c814d0902 0x57a104c8c71186)) (q (w 0xf520afc07b087a 0xfd40af848705aa 0x78c1b181010a6e 0x230c103820903ce) (w 0x83445880410016 0x12ac1ef889f004e 0x26c0e681db03d2 0x1060a1807507da))) (q (q (w 0x834005819f19e9 0x57e03a84ab004e 0x22cc45b896f1179 0x43c262842f1982) (w 0x4445fc83c30686 0x534240800b033e 0x226c0af85731672 0x227c013804107c2)) (q (w 0x76c0f484ab07be 0x50c03a809b039a 0x39642e98d548083 0x7941e18cc11836) (w 0x13142758101064e 0x67c1f085311136 0x119c1ef889f041a 0x9c00584ab0136))))) (q (q (q (q (w 0x7a445884ab03b6 0x1040a1809b039a 0x73404d80410b36 0x43e0d08ac48083) (w 0x226c6ca880f1195 0x1a2405f813682bf 0x1ec0af82fd1ba2 0x227c005819f0416)) (q (w 0xf8444d810f07be 0x88409f8027041a 0xf840a9889a817f 0x88409f80bf1186) (w 0x125a020c1430082 0x351c02040bf973a 0x43e26e852c8083 0x1e143b1827306ed))) (q (q (w 0xb047108787069e 0xc9c3d9854b16c2 0x4740a2889f072a 0x26c40d84f50a62) (w 0xe5209bc0411112 0x3a342628531028a 0x50e44488b10e6a 0x1a9a0a9c2730e7d)) (q (w 0x8c296415f8d7a 0x736054889a8343 0xfca0edc17f0a95 0x2c0738b0700ea) (w 0x9c1068c2905da 0x79608180a91af6 0xfcc275806f0015 0x23342ea88e51752)))) (q (q (q (w 0xbf433e86510c8e 0x174c1ee81e505f6 0x18144e48acd0496 0x128c1fa826d119e) (w 0x26cc40980270152 0x234c0818e590fee 0x7960208d471196 0x369c08580d503c5)) (q (w 0x10f42508c1f0222 0x64c74685610ae6 0x37c2988891098a 0x9c10683e3028a) (w 0x231c4588d7b0206 0x1f640f280410136 0x7966a388d31676 0xe46078da70015))) (q (q (w 0x8346a38d7b03ca 0x2840208103004e 0x10405041e58082 0x81e41e88c883d3) (w 0x116c0058baf1991 0x81c328864515f6 0x9c10689730716 0x231c6bd85e103d2)) (q (w 0x232c04d89b31056 0x351c46986ad03ca 0x2dec51e42098082 0x19442f08209119e) (w 0x231c46981e5040e 0xe9a103cd470136 0x42434a829f064e 0x207c40488cd0baa)))))) (q (q (q (q (q (w 0x81c46986ad1592 0x231c0f288c31196 0x2322084c8b10136 0x2482103c60518ee) (w 0x3a4408d42098276 0x10dc10dc0eb01c6 0x83410fc535083e 0x2c035809b029a)) (q (w 0x9c0f281e90412 0x1046888109016a 0x1ec6ca889a847f 0x3ac07182fd0616) (w 0xa26035811502d2 0x23c4487848d0cf5 0x15e405d86510cca 0x23341f98d5f090e))) (q (q (w 0x13742b081df088a 0x2cec3ec88c7098a 0xe456089b31026 0x18c0bf8e9101c6) (w 0x51444f828903c6 0x2c035823f023a 0x83468888c31196 0x53402080b5004e)) (q (w 0x7a408482090136 0x4240a685cb03ca 0x18e04d820d03ca 0x262446786ab0df1) (w 0xdc01c82491c62 0x2744ae8c0f119a 0x34446bd8735041a 0x82400541098ae6)))) (q (q (q (w 0x9c0a6869d0212 0x79610685d10e6a 0x2c1c0bb8ddd1cdd 0x39520f4c13b0222) (w 0x4240378c510d86 0x2cc40f4800b12ba 0x35ec0138a910c56 0x8342e887351a22)) (q (w 0x2d8444f410983ca 0x1b7c08e81450716 0x287c6d3885d171a 0x42415c89790072) (w 0x34446bd802703ca 0x42610685d10e6a 0xe2c60088710dbd 0x4740a2889f16c2))) (q (q (w 0x13ba0f2c027171a 0x44458385311aa2 0x34446bd81e50276 0x42c73c41e58e6a) (w 0x444583853107e6 0xfd467d41e98276 0x8fe29885351826 0x1b6c02a83651941)) (q (w 0x1fdc11f816f02d2 0x39c46685d51cb2 0x307c035895d181e 0x79454881e90016) (w 0x232c6888d7b004e 0x174445881090e6a 0x26c0208063041a 0x45c74c83f282df))))) (q (q (q (q (w 0x9240f58d6d05a2 0xdc01c8ca10236 0x307c0358c0f01ce 0x35ec39a820d0016) (w 0x3a44073411b9a22 0x1ac02a82351942 0x514144889e83cb 0x1ac0f2821f041a)) (q (w 0x1a74104800b0236 0x26c013810902de 0x232c4588d111af6 0x10410685d10e6a) (w 0x1ac10d406380c6 0xb2c4b7890c8213 0x42c0f0835d0492 0x14c40bb8037098a))) (q (q (w 0x44409d820d1b4e 0x203c461809b118e 0xfcc03a848108fa 0x46e2b98063160e) (w 0x7a20b7c6ad0d9d 0x4ec1068d510236 0x10410680ff0222 0x7f207fc041016a)) (q (w 0x23c38c84c51b66 0x234c2658b3b03be 0x18ea08dc8c91112 0x19ec296843d0ca2) (w 0x204c26288cd0a46 0x77c60882950fb2 0x227c2a58b3b1366 0x36f458486030bee)))) (q (q (q (w 0x206c08d8a43119e 0x15cc0a688891192 0x230c04d88c71162 0x104031880f1a8e) (w 0x7ac08b81368237 0x50c29683c307ea 0x2cec0ef87d9098a 0x230c46388b1041a)) (q (w 0x3fc005806b0086 0x46c6888d7b004e 0x104444809b1036 0x203c6a388c91b7a) (w 0x231c464857900c6 0x792021cd470136 0x45c0bb805506ba 0x8340a2853109ea))) (q (q (w 0x2c6888d7b0136 0x9c02080ff1a8e 0x3a445dc41378236 0x50e18a8e310d0e) (w 0x78c02a817f1095 0x454740824883cb 0x834021814303ca 0x3fc005806b1162)) (q (w 0x351c6888d7b004e 0x18c04d811b0082 0x43a021c137113e 0xc4c44d410f94de) (w 0x19446ed8793026f 0x5dc08783f3090e 0x924222836506ba 0xdc01c82cf119a))))))) (q (q (q (q (q (w 0xf0c07180e716e6 0x1540bf8e9100c2 0x22c410681e316d2 0x203c461809b118e) (w 0x3fc005806b00c6 0x351c6888d7b004e 0x10e021811b0082 0x26c10681690211)) (q (w 0x344401380ff0016 0x351c6bd80430236 0xa1c0bd40558082 0x39a030c03701d6) (w 0x92465082d5138e 0x14d420883f300c2 0x1ac031820d00aa 0x344401380ff0016))) (q (q (w 0x10c08b81150236 0x1560208d471af6 0x9241f982d11cf5 0x38c07380370072) (w 0x45c02a8ec31d22 0x1ac08d8043022a 0x351c6bd8d110016 0x10404d8027041a)) (q (w 0x10602080a101fe 0x2c01c805f1d09 0x5e44dc85b31792 0x9c10681ad09ce) (w 0x1046888d7b0e6a 0x1ac0a681e68087 0x10410681a912ba 0x694088862e80ab)))) (q (q (q (w 0x104013800b12b2 0x38a031cd7b0e6a 0x18204dcd11041a 0x2dcc030c8cb0512) (w 0x1ac106809b00be 0x53476883d7113e 0xf44124803712ba 0x1cd4021805507a6)) (q (w 0x18c15a8d7b1a22 0x104446540558082 0xa2c1f98d95128a 0x834075848705fa) (w 0x269c44d83d7113e 0xdc768811700f6 0x3b0c1e983d10492 0x9c0338c1f029a))) (q (q (w 0x1ac0d480430012 0x1cd40208d7b00c6 0xf4c02a866d1a22 0x19c60f814d1d86) (w 0x6a40218009004e 0x104688806300d6 0xc5c07540559af6 0xf44124803700aa)) (q (w 0x307c0a68ec307a6 0x1cd4013820d00ce 0x1040d480090086 0x34446bd806300d6) (w 0x4541e881e080ab 0x26e01b80e280cf 0x19c155805d0492 0x18c0d48d1100d6))))) (q (w 0x83402087351af6 0x45c512805881d7 0x79c0f08071029a 0x17c04d824907a6) (w 0x1ac03380eb00aa 0x83402180630352 0x34446bd87350082 0x87))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,14698537099),(13,963884131992879242),(14,4169446078257771700255),(17,14161666199),(18,129207314276466),(19,14429511713),(21,13577884581332817412143),(23,12987016787981905813536),(25,837756402578751502),(26,4543804511029778163380255812624417),(29,8892249488366194991249),(30,1121523315909451977),(31,1058472921126355058),(32,14429929505),(33,1008924524635111457),(34,436881602803654685),(35,11437499269896189689875),(43,1058472920454709362),(48,38218733002227617033402464854944604215),(50,5866771763054372855950),(51,56523960509000859153277068),(52,391858252256043039),(54,136901614207129),(55,113813211979915),(59,554663031952743786333545431062),(60,225331384312115152915699851293),(63,3948040130970779901969),(65,100954161410891702050938959),(66,34155954825249060334985233),(80,10604445729),(82,71032878373021100350234738),(85,886401642377635721902182293551),(86,1058466873409659014),(87,15089792453708613804038),(88,1013396788047126561),(90,10604478497),(91,16712081577),(92,8154442781860782784658),(93,17044175241230),(94,104579721240502737086144538),(95,12323393397626606575630),(96,13577312604388663763017),(99,1117019163707097185),(104,66196068168295132548989075),(105,8892389116448727556210),(108,20106541055307373028807192243696033815),(110,1121530463204581529),(111,1035928528602734689),(112,53199119357155448965939336),(119,29319808793396580555415574),(120,9150404802563739115617),(129,10604380193),(130,8338914727845095194738),(131,136905372401833),(134,8670960626972396986483),(137,64987621918987124745617555),(140,544757696257681158551547027595),(143,14942002325038624227334),(155,132503030603822),(164,8523382168583600005267),(166,995415378846400626),(167,968389382498607239),(168,1116976276310638614),(169,4427475311459307937816),(170,34760565182894980355907613),(173,86871082541087),(174,93695994037013331371630617),(175,1121513419297931378),(178,34760196392146838866886678),(179,968391028141801606),(181,8670879544034477555811),(182,120960977551443),(183,1693419988063158360),(184,846816880043695580120248672326),(185,8080597252170094690443),(188,990912328974418034),(190,9187239745015581409416),(196,11437526309087280939033),(202,806203161198420015),(203,26297162157928485549760526),(204,14905446625006609326090),(206,27202970889757340920266758),(208,118211393142935),(215,842258351462817825),(216,129206508535823),(217,8523413693231168536710),(219,9186996507748172447766),(220,708172734500929640585205383199),(222,66499000662538279307149450),(223,66497783078335928956305556),(224,8485984209099603533871),(225,4462669911486872350414054800588938),(228,1121531011081502834),(229,59848248285538505636569102),(230,113809185431598),(231,15100797073),(232,453138044387519280696312119432),(233,544988887333396560),(234,544988887064903712),(235,126034722989373092901904415),(236,118211594149912),(237,698121168120897578),(238,121508719665298),(239,50583642456090),(251,1288047087694594070),(252,1288047087694594062),(253,1288047087694561294),(254,1288046537603203086),(256,1612416773058781282),(257,124802153930794),(259,111229440473698957228081255),(260,118207768846450),(263,71032730763038616022532234),(264,8338914727844826472562),(265,8634085119684489592865),(266,13893034119),(267,4169401059855831392281),(270,123155772538913),(272,123155504037921),(278,123709756268701),(279,7637668203529170501777),(280,542281209391555010140188172302),(281,100065759387671),(282,66496713050082214595928203),(288,222104838832168),(295,4464630028179209642009),(303,9187537021625127215218),(305,2765619115073187683853327991137435515696070770),(308,2332729673507765141262236626706454),(309,34759827421229969580310534),(310,132505044115601),(314,12765561280205473407007),(319,5755866086190589894703),(320,101716906573991),(327,74962256302711064495333524),(328,113652235457531251960594505),(329,8892371075658583056529),(334,18136064257743956060880902),(340,1085496717980590253),(344,14020939676883748233242),(345,124252666609715),(349,409860003831472142),(353,123708481200285),(355,15100747792),(358,31736221446968253834412038),(361,28110587830386968389304326),(364,8892389092256384262289),(373,8634058128876406464538),(375,71032730817082910458577057),(377,100067437764751),(379,360331405596942367),(386,71032915284523648158122098),(388,4132304886632550826000),(390,1121528813869998255),(391,1540340479873966162),(392,47834259308566),(396,71032730551344142352498827),(397,72541969418522507976229004),(406,17531416866987303042629638),(409,471006293541859169428238257925715126272006),(411,102816485367922),(412,12986944724889504055321),(413,7505377983404543734616880419979314),(414,100617327632498),(415,102816350888050),(418,819754100241612915),(419,837768498751094899),(426,9187577556224219463794),(428,34457559077345613054541847),(429,1121520566324584562),(431,815239503753166984),(432,1117024664687632444),(435,240187873930742777726315520023),(441,16926990841650492131721238),(444,1008920128266493985),(445,596756922334663842718372937863),(446,282281462117727569246406565910),(447,9187537022178641166450),(448,1040449724912812182),(449,15100780697),(451,968390481808662663),(457,4464512927989814886425),(458,837769593967050778),(459,409845160357371918),(461,55315034689386229911437448),(462,9187564043223428407410),(463,1558357078010716186),(468,136351858475181),(476,114860719424477891580616733),(477,118211392774279),(478,544988887400054809),(482,120410684145750),(492,981886983817388059),(501,220457719136328),(509,13208332681419567013961),(515,56826829549478661405584010258208637000),(519,12470512455318239862802),(522,8523328116583991533599),(523,55314997849942927288221841),(525,1058472920454586482),(537,71032915284528045936205938),(538,1085496716705767610),(540,136355549880457),(541,8486470643495065673878),(543,581898014790096534916907139103),(550,1540279456911474758),(551,1080993118353334442),(554,995413179554685074),(559,94012271190042),(562,8523287566047618203704),(564,8117553796213009211526),(566,128655343083563),(568,8523391177982414659698),(571,1630361895557537869),(572,162181455118376),(575,10588976087196683132960),(577,1585320401323098144),(578,102262299353139),(585,255044967901613269402349912070),(586,1504246261309063182),(588,8338887688651923308658),(591,59489078611643519304379446552884011050),(597,716158662482206859),(599,1837530776011939919),(600,38386042735230309766337391595998986354),(608,8523413693780991590574),(617,4243215057748501389391),(620,2454411749915782900117336423145498),(624,120410819158130),(626,117112149532786),(627,120410953375858),(629,118211661160562),(630,120410684416114),(633,29319698144468330805977110),(635,826971452515142071626267508750),(636,1121514519010951282),(642,517967839459205205),(643,34156139364758386114945066),(644,1666466566462398514),(646,56826383301802037027020098710056026118),(649,86441553675610017862246425),(651,9003002017000365203609),(652,9187577554025263587538),(654,10552321279929815875606),(656,1062178850905948235338357096462),(657,1558296054712582170),(658,1540279456911474710),(659,1540279456911376406),(660,1540278906820018198),(663,13288783958),(665,9150643533478043730034),(676,240187269024894923367306575878),(677,517946396431958042),(679,1121523862779265176),(681,68312352552513623454531698),(683,4464630029826665177143),(685,51509958133631061579194132508788801546),(686,1558296054712647706),(687,1585320401323032608),(688,1558295504352788506),(690,391843406298734606),(691,129207382008015),(699,12986944727089064566861),(701,8670987648569691291822),(702,4243233072146943696927),(703,63779258458189),(715,409868250168680467),(716,1585320401323098192),(718,103367622153040725921095702),(719,70730425426523139070091278),(721,13355924648407215857675),(722,63778184716348),(723,100949106403997718168330257),(724,67797402372312750923445173886997069834),(725,10551974491763392094230),(726,581898014790542441863391010931),(727,8043708259925788590112),(728,56831271426894235342291427456484769871),(729,118211594100883),(730,26599578080272879938953242),(731,355810211233259542),(736,66528171720760),(737,2176940998273362272278),(738,30790016974870),(739,544983387359035417),(750,129208120270962),(752,15436898419),(753,15705333875),(755,118211795402866),(757,63473070155292609173970966),(773,27506272508047993652527118),(777,36271648864101102147436584),(784,508960089508675613),(786,8671010164365583343730),(787,93696215596118192817561625),(790,64080595418306683960721553),(793,10469253151),(799,1121528813869924466),(800,62266542601536204991356950),(804,100061396852759),(806,66528238829624),(816,1711418441103540269),(817,940869492838205937824014409800),(820,1058458625931321514),(821,1121528812594921645),(823,1630365194696540202),(829,1657386792527921232),(830,1657386792527921200),(831,1657386792527724592),(832,1657386792259289136),(834,1121528814138663081),(837,121510330515570),(839,1414163272303001611),(840,97863179329587),(843,542278793642921171429886263318),(845,1085494517682479286),(846,136901345615986),(847,10551893420373029634070),(848,71032915243979706371031154),(849,15089648338520537948170),(850,134155586650226),(851,134154512908402),(852,124258908258418),(862,136905641074802),(863,136905640812658),(864,9150643533480057020530),(866,134704402956403),(869,940940819793613608619046830160),(871,1693419988130267224),(872,1693419988130267192),(873,1693419988130136120),(874,66527433523256),(876,1657386792527667271),(880,9187577553474702426318),(885,208914994790492),(886,208914994790460),(887,208914994659388),(888,208914457788476),(889,123705863905308),(890,14315182361289060737105),(891,66528171884636),(892,63779258589276),(893,8117283551094550700171),(894,111225640025575111036100625),(895,1053963273782313099),(896,12618117929805699014681),(897,213856219643910),(898,1346604327673872390),(899,216055242899462),(900,218254266155014),(901,213308745809960),(902,34456525915544702910005266),(903,222652312666118),(904,224851335921670),(905,224853617901608),(906,1058466873409724530),(907,11585609222867453886511),(908,3514655),(909,3547451),(910,1017933926738837618),(911,71032952232041246404968562),(912,5866771764703640297614),(915,72844237703856221324058657),(916,9187519000632098349170),(917,1711434386572542012),(918,856757880895007686586643243027),(919,12987052816778924777545),(921,136905372541104),(922,123155906756641),(923,826978101976098343806891646990),(925,86743637538542289527496718),(926,83566574952471),(927,4427475311459307946008),(928,3547423),(933,3318049),(934,216057524879400),(935,218256548134952),(936,220455571390504),(937,216059672625224),(938,3187043),(939,846785747067592254316488155151),(940,517946946456313882),(942,162179173138438),(943,3350823),(944,164380478373928),(947,3099395317538511470598),(948,827043686533867342118183862342),(949,463901001343385614),(950,270248416054075421),(951,3547439),(952,1918682085339255078928),(954,168778524885032),(955,1666430276136091730),(959,13872496542762679066649),(961,1292563332980850710),(962,3547447),(966,463918595677175822),(967,32989308665882),(968,544759813427198308464242081834),(971,13208332681418425950255),(972,1010262439420710375717817466898),(973,12323321319691535917070),(974,195168951697480),(975,86441553765684210439544854),(976,3285347),(977,3318099),(978,222656742391880),(979,224306009833544),(980,10551929453568162258970),(982,32039633624114613744893967),(983,120410952949907),(986,264946977058590268120166260767),(988,846853145309220565352855535686),(989,3514703),(991,3187027),(992,27808651491856696322809878),(994,124829228345221518832894039),(995,136905372278937),(996,111829918476949987696984103),(998,3514711),(1000,119857236893723),(1001,777500097263769103972054827067),(1002,1843293),(1003,86446239720617418101612566),(1004,3514715),(1006,7707615265637301317279372867502108),(1008,53332421574688),(1010,123709756252193),(1011,3514721),(1012,544998783340470301),(1014,396364600662482975),(1015,544998784414605372),(1018,109412029935226482185691215),(1019,3449191),(1020,11585073225236054728730),(1021,436892599731879950),(1022,8892344073305158189212),(1027,3383659),(1028,3416427),(1029,3481963),(1031,15503909071),(1032,9150670556728431042760),(1034,62129588273200),(1035,62129588469840),(1036,1058472916428152946),(1037,119859249930267),(1038,128658296430691),(1039,3416435),(1040,3449203),(1041,35063091916325800731099158),(1043,36272091640008665385730100),(1044,10469777501),(1047,827030392371196752716760342545),(1048,1414180314733232157),(1049,481935193209544730),(1051,66528171753532),(1052,1058472919313989746),(1053,7859263322892843270280),(1055,114860719424482289627127837),(1056,1504253408134668358),(1057,6774587278111916776881606179225670),(1058,783669768019501082),(1059,12765664863547799822362),(1060,6862891436128740794384),(1063,8117553791803418992662),(1066,136347160117308),(1067,3579078225698459222047),(1069,8670987648570161209459),(1071,9187446934790850691186),(1072,963870386419859479),(1075,3947868974391784497183),(1077,1058470171944280203),(1078,129206509101195),(1080,1049465171444646094),(1081,918844285683703957),(1082,17833574512392270791196678),(1085,53332488618016),(1086,93699684065904603773206583),(1087,4243233054552609906714),(1088,55616380669045303061651592),(1089,1396198901371297830),(1091,4126059831970073725397927969633190445918314540),(1094,616562451916671906465533198450),(1095,3579087224650907090984),(1099,8855364983771751915550),(1100,36574249208860684732219418),(1102,17594266599438),(1104,1121525515335147634),(1105,569514684466311517818929283094),(1114,7896044216647773003834),(1117,103367400792108542871592982),(1119,8855274878243026100282),(1128,517973337956999210),(1134,6368825186185023938097789209231366),(1136,8043744286519219970071),(1137,11585073224685896048666),(1140,123155503128607),(1141,1049465722005741770),(1145,12766200861180406939674),(1146,121502545149984),(1150,517972787932479526),(1152,120410953269362),(1153,9150593986729276547159),(1154,12322934001327489499206),(1155,71335294367430789385797746),(1156,63779392733266),(1157,11142342353119804121105),(1160,886440332763668364233016238127),(1161,195611150781955346336275677201),(1162,10551893412126692392977),(1163,1058473471284658290),(1164,13577312604388730871887),(1165,113643491678320666228826199),(1167,279803768724178316658479456278),(1168,118207567519858),(1169,481918149437284378),(1170,409860003831472150),(1171,544999334170386520),(1172,12765556771658379026443),(1173,108207753172554966517997666),(1176,3099395317540793450536),(1177,10551803352778528759833),(1178,3481959),(1179,544988887132012576),(1180,544988887400448032),(1181,1058466873409683663),(1182,74962256293718162583183475),(1183,14430101639),(1184,75264524642109967228846195),(1188,11142297321521979711530),(1189,3473521),(1190,62129588420650),(1192,13892698183),(1193,123705662603297),(1194,1058470171138973835),(1195,11142315338119512449038),(1196,842271545871089778),(1197,427444833521999235499864098696168592367630),(1198,129206508986507),(1199,1711434386102509621),(1200,986399382491603083),(1202,355810211233259546),(1203,1824007880823758854),(1204,88521223381088),(1205,1117015858729320480),(1206,3481935),(1207,481935743771099215),(1208,3449143),(1209,13872496542763753201720),(1213,3416379),(1214,113812742463633),(1215,62129386946608),(1217,3481903),(1219,120407194820742),(1220,1121530463741853896),(1221,355801964828868625),(1222,3449175),(1223,12323393359143632035854),(1227,6774550139004043850762385377976338),(1228,9150593984536427307062),(1230,3416445),(1231,213310893555784),(1232,120960977133715),(1233,1302574),(1236,481918149437308975),(1237,1062978720179241074),(1238,3383631),(1239,136905372786861),(1240,3416411),(1241,413),(1242,1053968764427460658),(1243,14020043469356679004211),(1245,136904768651379),(1246,126037084249176273226006554),(1247,1017933926604423282),(1252,13208413754460270542886),(1253,8633787858466026315806),(1254,1630414673122517034),(1255,8670987641972487217325),(1258,3481969),(1259,1117016966630621298),(1260,11585037195888474431514),(1261,120410080493651),(1262,132506721845357),(1265,2176963526168177623071),(1267,12618117929806504124441),(1270,1918659564040838266886),(1271,32340684347767820887670790),(1272,569517102945257196904988704902),(1274,11142315338119445266446),(1275,1666398390298755122),(1276,3984911084076289835034),(1277,129207784136843),(1278,517972787932512298),(1280,1117015867252146208),(1281,990912327095312498),(1282,109411956121219791879364655),(1283,53332488683552),(1284,186372858675272),(1285,1612416766616289350),(1286,1058466323049865370),(1287,62129588371516),(1288,12483526717),(1291,986406525961584774),(1292,9150643533480191475826),(1293,118211393167510),(1294,1013428127551553686),(1296,1121528813870293106),(1299,123709890977992),(1301,932353976664580118),(1303,120410952876146),(1305,124259646742642),(1306,15570215027),(1307,931039717331005828323848421448),(1308,124259109585010),(1309,13288718414),(1311,1121520566459342962),(1312,14094090326),(1313,1121528813870358643),(1314,1531950),(1315,9187537021627811831922),(1316,7933045821426375999626),(1317,9187564045425672831090),(1318,15101288648),(1319,1302582),(1320,129207314800838),(1321,16712106153),(1322,118209782145162),(1323,10551929440923711389721),(1324,36573880323514957748928556),(1325,29319845736439718850330655),(1326,1062978720179503218),(1327,927837191353401366),(1328,517964540790104090),(1329,53332421525578),(1331,1099007517198532722),(1332,940870701837821535947617566792),(1333,123705595469969),(1334,132506856521949),(1336,1630365194696540234),(1337,64987511157456789147074700),(1338,8117553798412569755763),(1339,136905372786864),(1340,27506272503542194532073478),(1341,62678270173213),(1342,436899196801646618),(1343,6287829244992428595538186706436102),(1345,1040449725517127830),(1346,1558298803491651610),(1347,32039412254177976394006534),(1348,1585320400987529296),(1350,8486430115495793778730),(1351,279803768576604364068803043350),(1352,981902930159935603),(1353,1085494518957400233),(1354,12987052816778052313120),(1355,945838393240854617),(1357,72544220164526320643596403),(1358,1414162721943052317),(1359,12617969311018801094687),(1360,12987016787981905428497),(1361,1035948325181448397),(1362,129206173646947),(1363,9187577529283231768722),(1367,1058459725509836934),(1368,1053968764359983142),(1369,14430126215),(1370,13893189703),(1371,990912325082046578),(1372,508960090381549647),(1373,32438948806682),(1374,118211393020039),(1375,13208990287238907355206),(1376,1035946125889749192),(1377,1035945575932575944),(1379,86441553801710807428620317),(1380,416),(1382,13208413754460270772294),(1383,508960090113040416),(1384,10551893420373096783894),(1385,136904701657257),(1386,1121523315976364201),(1387,1121520564311597170),(1388,71032952232058840738758770),(1389,4243161012352003268634),(1390,1040455772629491847),(1391,136905574195431),(1392,94904624852840169098043423),(1394,1017933926738862194),(1397,8855495628300301713522),(1398,891425031574052344718489616454),(1399,4543799557154074705592787447980093),(1400,27506272503543844001349638),(1401,1121520564580032626),(1402,1058466323049701515),(1403,11437373169657520209951),(1404,225331384349017657608155389958),(1406,9187428909396083916950),(1407,100949475365906288218857546),(1409,136905372827879),(1410,10551893412126692425745),(1411,118211795427475),(1412,136904768725107),(1413,1053962173465329862),(1416,1842020078430904330),(1417,123623216985036756824997898),(1418,134705007009907),(1419,26297235985448724523532298),(1420,12986944727088460570656),(1421,100953423491586954449510414),(1423,195164521971718),(1424,123709823361169),(1426,48384350666774),(1427,10551803340134145040398),(1429,111833755868118619773624370),(1431,1040449725516931207),(1432,136905372278929),(1433,299616249518986732073845473305),(1435,132506923385005),(1436,995415378242396298),(1437,428),(1438,1080993118353596618),(1440,1080993118353457354),(1441,14428987415),(1442,12618009843415447429145),(1443,1099002568590942322),(1444,1666466567536140370),(1445,297137346941367964621597106216),(1446,1058466322848006215),(1447,11142887295272188502030),(1448,13577312603838975057999),(1449,30830486416546749686562822),(1451,12322934001327489499150),(1453,1558295504352436253),(1455,8338874179505261527154),(1456,517946396499173398),(1457,34457559077345613054541842),(1458,1049459124130234482),(1459,179771359182854),(1461,8338910223695174844530),(1462,132503232192657),(1463,1080977166776893528),(1464,14020070494803673833564),(1466,1058470170803527819),(1467,1085494518957662409),(1468,1040455773166362759),(1470,1058472919582482546),(1473,127008022667399),(1474,1711427238203187229),(1475,1017933924591100018),(1476,118210789040281),(1479,517290349550164463064450039035320150122540),(1480,1116992773346967574),(1481,124255217016946),(1482,222108463186019),(1483,1085496717980950733),(1484,28110587807869520008265734),(1485,986406530055225478),(1487,198465338834984),(1488,11142090152090762821673),(1490,1058466873409265803),(1491,127008761258150),(1493,127008022642823),(1495,118207768879242),(1496,63475173277808086433841299),(1497,8523382168583935721586),(1498,1121528813870276723),(1499,134704335847539),(1501,1657386792259428429),(1502,86867525984283),(1503,132502963200105),(1504,132506856513737),(1505,14429085719),(1506,1612416773058781222),(1507,1013430323218956363),(1508,121510733349021),(1509,127008022716551),(1512,8560329705972183711912),(1513,127008023060630),(1515,3357573164031870754841),(1516,1058466323184050376),(1517,132506923630797),(1518,1058473471284396146),(1519,1085496717980852429),(1520,1121528814004502732),(1521,71032730754029767500349595),(1522,1121523315976560841),(1523,12618090910408166268998),(1525,12987052816778924843040),(1526,136905372541043),(1527,66194370657973198062354454),(1528,517976086736068650),(1529,544988887400505424),(1530,990912328638898323),(1531,1121528813870399662),(1533,111834272426527470155358258),(1534,1612416766616059942),(1535,13208990287230585585702),(1537,6752269527285920612497),(1538,63779258589244),(1540,1058466322848161951),(1541,63779392602162),(1542,130306826453197),(1546,1711431637256331309),(1549,8670987639222433071242),(1551,67707483562114764608946209),(1553,986399382491603098),(1554,1666395090622799925),(1555,1121520566325100658),(1557,8080637785666051260531),(1558,129207784562827),(1559,127007486197961),(1560,343),(1561,13208413748962376736809),(1562,10551929453568162258958),(1563,13892698187),(1566,2434178864865948489930935166894132),(1567,1121525514999603314),(1568,481917599077490714),(1569,9187564043226314096814),(1570,15054128484548048707616),(1571,1017931725836279922),(1572,129206509478030),(1573,132506856521931),(1574,129206509478086),(1575,614090803705659092327314899015),(1576,1121528814071611596),(1577,9187537018878160076914),(1578,3800385095994014294027),(1580,86441553801713007995387935),(1584,1040445326933483655),(1586,1040455772629557383),(1589,136904701190297),(1590,113812741644303),(1591,9187564044872695849074),(1593,4243233067197262110767),(1595,13577731441903123890273),(1596,13355951674954057736271),(1597,4464639049123836264488),(1598,12987016787981637378080),(1599,8634112154473709068347),(1600,116009685147786),(1601,118211392749703),(1602,108207494967663784778072111),(1603,10551893411576601034759),(1604,74961665795205130460020768),(1605,1842004685268148230),(1606,1824007878944710662),(1607,123709890822301),(1608,15101132957),(1609,1058459725644292241),(1611,120960977551507),(1612,121510666248348),(1613,208923115028540),(1614,963886882651021427),(1615,11585037213481465929757),(1617,1040448076048335047),(1618,113810124972103),(1619,127008761233447),(1622,136904768422005),(1623,1085496166949920910),(1624,85214298890262),(1626,132506990272685),(1627,98416425255046),(1628,136905372336297),(1629,8855495628300300992587),(1630,53332421509152),(1631,526981086296277024),(1633,6125438744705404038538038238920710),(1634,13060808273374600577066),(1635,8523413684433464967302),(1636,6789122481387425939603),(1638,127007485845639),(1639,131957301944492),(1640,522480784801194034),(1641,4169428061659701960721),(1642,1612398074918617126),(1643,1040449725651321031),(1644,1049465163591639087),(1645,1666447868322136114),(1646,31131758528153741401669642),(1647,17594266632214),(1648,57181517660198),(1649,129204025663563),(1650,7563957791726800871560),(1651,12987016787981905887309),(1652,11437499272096421175334),(1653,127008023109782),(1654,968390482010407062),(1655,128107534688406),(1657,767611684168065468537604784168),(1659,1121528813870399654),(1660,1414162722278776874),(1662,1049465171377447046),(1663,30829600828698431366184966),(1664,136905372827849),(1665,129207784546474),(1666,927828394320977935),(1667,12322888959833724805134),(1668,113260301246479),(1669,18136064199188913963900942),(1670,12765628834750780792858),(1671,119853277708320),(1672,123155906691105),(1673,7600896314770914394139),(1674,10588822942266880737311),(1675,1085496717980688557),(1676,164378196393990),(1677,8892109854235006476424),(1678,113813010768017),(1679,747748125482682656079890096145),(1680,67133519155187911042231414372339908647),(1681,48384350765078),(1682,211686776753012753),(1683,127008760971335),(1685,7600878300365559554063),(1686,12618554848791562485782),(1687,14905478146905801613352),(1688,224308023312483),(1692,8634112154473641828406),(1696,130304208887976),(1697,132503232192687),(1698,1058466873409249419),(1699,1843233),(1701,13577348635934797389872),(1702,1085494518957547689),(1703,1085466478122467473),(1704,7416298266895443984529),(1705,1049465722005807314),(1707,86441553675605619815735313),(1708,990912328639144093),(1710,13355929156955920621615),(1711,1008926173902381086),(1714,136351656902713),(1716,8892398125847945208020),(1717,1121524415823773900),(1719,129207314800782),(1720,58830449360938),(1722,8855364996965891448886),(1723,123709756276893),(1724,6752323570481717518472),(1725,123155906789409),(1727,108203104088588605979025455),(1728,108202698242195238399959087),(1729,224308023345251),(1731,9150666051479267508390),(1732,2103172047373022330904),(1733,8707921672960638042284),(1735,1080993118353195178),(1737,128103306305670),(1738,463901001410535438),(1740,1116992770998689846),(1741,891425031574052344718489354278),(1744,13577884581332817403951),(1745,103367622207080622914215958),(1747,7932820613957418115208),(1748,11437499272096421175318),(1749,12322785372643845726225),(1750,86445796845599329597259807),(1751,12765664862997775466522),(1753,14430126103),(1755,1040451924674601102),(1756,136904768757875),(1757,7896044219949998620695),(1758,131955220553809),(1760,100949106358957323512569887),(1761,11437373169657520111647),(1764,11437373171306787553299),(1766,72544220164525770350887084),(1767,4543799557155107736773363735101585),(1768,131951059410991),(1769,104576326593708772664172570),(1770,13355951674954057474095),(1771,113812742332561),(1772,15100797081),(1774,1121528812594897041),(1775,222657614946376),(1776,1080993118353178669),(1777,224306882388040),(1778,1058470171944239243),(1781,15089702393262884872232),(1782,1842038771873669164),(1783,15089981649979047354423),(1784,111829881547431942942285874),(1786,13893156879),(1787,127007485730951),(1790,12987016787981838319633),(1791,1058466873409659027),(1792,8523413693231168536719),(1794,129207314800775),(1797,1751932692720738310),(1799,1085496717511073962),(1800,15100747921),(1802,1751930493697449994),(1803,1121523314298642585),(1805,11437526291494759424041),(1806,6288294709540321106910483858055195),(1807,17833574498879822037737478),(1808,432),(1809,299598718729367594470465421318),(1812,1823983689688825871),(1813,121509928083654),(1814,11585037196439035723823),(1816,8892109854235006476430),(1817,1837521980254511180),(1818,7416419864085382987921),(1820,1010267275345448851108805279782),(1821,123709756252305),(1822,86441553765684210439553055),(1823,15100780689),(1824,123709823328401),(1825,132506654736553),(1826,12618523254323059023903),(1828,108202661326189092844003375),(1829,1058458625931436205),(1832,53332220182560),(1836,420),(1838,16174678121),(1841,1035951623783432392),(1842,3506289),(1844,136905372786872),(1845,26391433527334),(1847,1121498023584923801),(1848,2434154103344120398951144307089448),(1849,123709823361177),(1852,66498483964537087903039633),(1857,56826413324833400894414988),(1859,136901345615989),(1860,7859141725703172726934),(1861,111829881506892948957519927),(1862,12765561280206010277919),(1863,1121528813870047385),(1865,8707921662516351344815),(1866,12322780866295170981919),(1869,83569393541151),(1870,508965588275159088),(1871,544988887333396512),(1875,463919145969901590),(1877,3874072990348069928984),(1879,13577812506696349450319),(1882,18943669410329915171187442776304508942),(1884,1499182),(1885,981871590654828571),(1886,27808651527885493341773846),(1887,100949475365906288218857486),(1890,11142761248908380553254),(1893,126458200178759),(1894,15100797085),(1895,1062978718434410635),(1896,67707963308071667656384545),(1898,1630414673122517090),(1900,12618009843414642122777),(1902,1040455772226838663),(1903,63774047033422727061168142),(1907,123147517157401),(1908,64986551913254707258335368),(1909,981897974974750798),(1910,12618036865563303231567),(1912,1058470170803470504),(1913,136905372328105),(1914,6774587279018832520536411041497158),(1917,517963990832963606),(1918,381),(1919,424),(1923,1053962166820683855),(1924,8670938105125499658439),(1927,1612345298024603689),(1929,91277847448039477437923375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5c02ac3450781 0x2c0d482ab00b3 0x91c03983d31d06 0x1cd40208027041a) (w 0x17e0218d111af6 0x834020806700b1 0x18e18b8ce480b3 0x3b3c3288efd0dd9)) (q (w 0x1c635687ef119a 0x10c0388a5311a5 0x1cd401b8063119e 0x35ec688805f0492) (w 0x5146014063841a 0xfc4362806280e3 0x45c76840638086 0x35ec39a8b150d8a))) (q (q (w 0x5f42b9885480e7 0x1cd401b820d1da2 0x1044030409b9a22 0x26c08b83f3113e) (w 0x1641e1806300e2 0x10c004805f0492 0x35ec0d480671a22 0x18610680410e6a)) (q (w 0x231c038c5791191 0x233c0218035106e 0xe9431486dc806b 0x18401d803511a6) (w 0x26c08b81dd07e6 0x1641e1806300e6 0x92400480431a22 0x1cd46bd81a900ce)))) (q (q (q (w 0xd602f820d0082 0xdc01a805d01c5 0x8340d480670492 0x34446bd87350082) (w 0xdc0ba403580be 0x4ec08880670492 0x83401a800b034a 0x35ec39a8041004e)) (q (w 0x44a01ac05f1a22 0xdc1f98249066a 0x69409d81111aa2 0x1ac03a800b1b4e) (w 0x35ec688805f006a 0x104013820d0e6a 0xd62b98836804f 0x1041ed8d47004d))) (q (q (w 0x17cc21e816a804f 0x14d426283f50ac2 0x2cec3ec814b1566 0x7044668e590fee) (w 0x227c46188c704aa 0x226c1ed83df0bca 0x68c0bf8c8307c2 0x27c115814b0416)) (q (w 0x2eac46540378016 0x22c400580370296 0x2ce473c403787b6 0x12040f1403b88ce) (w 0x1a2467783f300ea 0x70446640418d0e 0xec60d88c3118e 0x14c42f081011162))))) (q (q (q (q (w 0x8ac3d7889b1242 0x51c03280a7033e 0x230c6de80be8087 0x1ec59d87bb1192) (w 0x1660a38065014e 0x167c46983bd10c9 0x12045218ee90c96 0x9241f9857306ba)) (q (w 0xe040f181e1056e 0xbcc06b8317062a 0x16402082fd01b6 0x13ac26f81010076) (w 0x1ebc44d83df004e 0x29c03d819f0456 0xdc021814700ca 0x14c201dc3db07c2))) (q (q (w 0xde01b803b028e 0x364c36f828d0a9d 0x2d84644403b81c6 0x359408e80270ae6) (w 0xdc25583df027e 0x462020c3db149e 0x10e11586fb0a1e 0x142c02084e70171)) (q (w 0x4fc00480230086 0x8ac53980370956 0x12ac09f806b0132 0xf7c115803b006e) (w 0x4fc0358099000a 0x1bc2002c0370956 0x19f412085bd058a 0x2eec63d87a50cf6)))) (q (q (q (w 0x1b8c33d40378d6e 0x1b3c01b84bf17e6 0x204c415838f071a 0x2b244d986d5133a) (w 0x2f0c0ef40378a7e 0x386c152403b99be 0x3854387870b0eca 0x1d64471804b0792)) (q (w 0x60409781290a96 0x10619385ab164e 0x1f8c4928b1901b1 0x19841f540439366) (w 0xe6439f87890796 0xd3c1a886ee80b3 0x14e4411405980b2 0xdda02ec4c90d66))) (q (q (w 0xc741bb405f8026 0x18e0478c8a80c3 0x23f2033c18d19bd 0x35c2039c013002a) (w 0xdda04cc04f00a2 0x9e45d0409b864e 0x2e62e98a0a813f 0x2fe40d8a61118d)) (q (w 0x39241bb831d0d21 0x3c446440d784aa 0x1c446c183fa81b7 0x11d428640e395e2) (w 0x1f3421280150092 0x2c9466f889d140e 0x3bec03b88e71676 0x281c1698e5080ef)))))) (q (q (q (q (q (w 0x337c44e8049002a 0x2c9459d87cd0a4a 0x3c62708c2681d7 0x3af207fc165116d) (w 0x722080c4cd0af2 0x1094203410988a6 0x281c72887cd17ce 0x28243dc410f9676)) (q (w 0x25b44208583095a 0x3bfc5038e51131a 0x28846ee41139cb2 0x466779889a822f) (w 0x22da08dc75d04b5 0x1a543498327099a 0x2240c780ba8277 0xe3c12d875b0e0e))) (q (q (w 0x1e141938da906ee 0x263469641439c42 0x26e099809a828b 0x9a453e8b111c65) (w 0x2b3c47c410f821e 0x12fc728414791b2 0x21443cd81ca8297 0x92c59d87bb119e)) (q (w 0x1dbc44d8dd105ce 0x11fc62c41659c42 0x181401b41698af2 0x5d61f6841c82d7) (w 0x2ec20bece9d1185 0x13b419e8139034e 0xbc5f588de833f 0x6a64c58850834b)))) (q (q (q (w 0x176a0e4cd151869 0x38f446141cb963e 0x188c64741dd918e 0x21ec246852283c3) (w 0x79e1ee884483cb 0x79206cca9501b1 0x2cec38c81f90af2 0x2b244d8881b1192)) (q (w 0x2a1424681d283d3 0x227c09980bb1192 0x234c56489b10326 0x7ae1ee8027118a) (w 0x2a140ef872f15e1 0x1f9c56489b10af2 0x232401388c51676 0x7ac44d879f0262))) (q (q (w 0x234c0c98b3b0e32 0x7a401388c51162 0x384439e41e9918e 0x226c1ee889f0b5e) (w 0x12240f6892512ca 0x7ae458819303d2 0x7aa10dc9690ba1 0x7a646381e91a8e)) (q (w 0x21da0f5c2cb0385 0x8fe432821f8706 0x47409980571189 0xa260f488c2850f) (w 0x33ac4628c371b5d 0xaec4d8811d00f6 0xa360c98ac9124a 0xaae14482a59162))))) (q (q (q (q (w 0x1de215cc80f1189 0xb2e19782c99c52 0x922167ce2b1615 0x24230855316fa) (w 0x186448b42d18bba 0xcf451c83f3081a 0x2f7c40782d10016 0xb4e2ee8a9318ca)) (q (w 0x2192176c80f0511 0x23244928e11024a 0x3ad4040885110ae 0x23141ee889b119a) (w 0xda42f288b105da 0xbce155828905a6 0xbe641c82f90945 0x1b041248d431c85))) (q (q (w 0xbe420683f309ca 0x25540058bdf0552 0x2322154c5dd15ba 0x5a644f88d302d2) (w 0x26741dc8c9110ed 0x316439c897b1362 0x5a45e0889f119a 0xaa445882f3118a)) (q (w 0xf8c155828905da 0x27d20b4c2f303da 0x1804251824b00f6 0x5a60b488c68513) (w 0x1b4c36782b11d55 0x20ac41a83230e36 0x211c3e288990fb6 0x3b9c46485790a7e)))) (q (q (q (w 0x1ab401388c5099a 0x21942b98b328553 0x234c15483830b9e 0x2314106881b1162) (w 0x18cc1b488c7004e 0xaa60b481e91186 0x54454283831191 0x128c25083f5087a)) (q (w 0x1f644ad807b03e6 0x388459d876f0e36 0x206c45882d3119a 0x18cc1ee889b0552) (w 0x9c46285e506d2 0x7a40b488c3118e 0x10546fa80ba82a3 0x64c464853f0553))) (q (q (w 0x4cc2e888b111a6 0x231c4618151113e 0x5a41068027118a 0x3854385415183d2) (w 0x10c2a6836682d3 0x33ac08788c48087 0xf7444d811d010e 0x12242f282bb124a)) (q (w 0x14fc15c410f8326 0xaae70888c883d3 0x227c289804310ca 0x24940f385af0e82) (w 0x231c0f688c31c42 0xae2021c8b11036 0x227c49282d38266 0x231c152804285db))))))) (q (q (q (q (q (q (w 0x1d5c2ba84f68087 0xbce01388c50966 0x175c25b850509ed 0x1c3c3a487f1044e) (w 0x24c3cf81310006 0x1cb417984cd1252 0x23143ec8e210e82 0x2cec3dd87cd004e)) (q (w 0x4cc6438142844f 0x279c1138eb9113e 0x1d043e687d90e5a 0x18c47108b3b017e) (w 0x206c2f288c305d6 0x9c46284cd1162 0x10c05a81c5118e 0x2ad45f3422783da))) (q (q (w 0x231446988c90a7e 0x36bc21e85cd004e 0x2fc3e687d90ae6 0x2314106881b1676) (w 0x89c4638043004e 0x10e4698151119e 0x79a113c7131c65 0x1f0c20742eb9036)) (q (w 0x233438888f31a1a 0x22414381290266 0xaec49287d9011e 0x230c175889f1676) (w 0x22c440d88c70086 0x25ac37a8a5a85d7 0x21943818e111192 0x21c092812b10a2)))) (q (q (q (w 0xaec4928081011a 0x231c75c880f118a 0xbac0a888cf1162 0x231c45882eb05da) (w 0x45608a82348257 0x2f745d38873051d 0x1bc10742358bba 0x22458b8526851f)) (q (w 0x16642ba860b03e6 0x1f8c259853f0aee 0x1f343ec872d1366 0x231471087411676) (w 0x176463c42eb804e 0x23c04487110fe6 0x233447984450a42 0x1cb417588c9007e))) (q (q (w 0x1d043e687d91012 0x230c7108b3b1592 0x206c46380430bca 0x23144698151119e) (w 0x18b2175c12b004e 0x2c24c81390222 0xa3c11a826105a2 0x9c10683dd06f2)) (q (w 0x344439a85dd016a 0x10546fa4235807e 0x227c09982a8851f 0x232429f823505db) (w 0x206c02181ed007e 0x9c46288d302a2 0xb2a0a8c2eb0256 0x7cc1a68525099e))))) (q (q (q (q (w 0x3ae44ad8c411246 0x9c46285e506d2 0x1f34710871b0ede 0x232429f82ed1676) (w 0x9c46288cd118e 0x234c17581511a8e 0x10c095881b1162 0x129c2c2855e8087)) (q (w 0x1d043dd882e8257 0x38ca0a8ce211676 0x23c3f18c8b0256 0x227427989b319be) (w 0x2f744fd8b64846b 0x106c38e8385196e 0x198a175c5dd00ae 0x281c49c85470d5a))) (q (q (w 0x20d42b78a950ae6 0x25944d9817f0fc6 0xbb646188d30c62 0x104429684c51815) (w 0x1ab402288771792 0xbce458889f064e 0x351470783870015 0x1143c88877052a)) (q (w 0x325c2b484db0d5a 0xc9c469804305e6 0x3aa179c8b1113e 0x3ae462853f0266) (w 0x3ae444f80db05e6 0x234c02181ed05da 0x2422176c6731192 0x175c20486af0992)))) (q (q (q (w 0x322c3f987ab0f4e 0x1eec54a8e950032 0x1fec4d98b3b0fc6 0x7b468489650b6e) (w 0xdec50b42f39186 0x227c06d80eb175e 0x115c23182f31d72 0x17940f682ed087a)) (q (w 0x234c45886310086 0x160c58b40db9192 0x281c089818f0316 0x7b468489650ff6) (w 0x192427940eb9186 0x231429f80eb1d72 0x10c2aa80db01a6 0x230c46488d31162))) (q (q (w 0x2e241fa82f681a7 0x2eac5cd40db9d72 0x21dc6a28baf0a62 0x219406d889f0082) (w 0x1c644b888c50e36 0x25ac71085510ae6 0x2b3c49c8b3b1cb2 0x234c45886310086)) (q (w 0x34c46788c91b7a 0x92c76240419186 0x10c1758a0081b7 0x10406988c91b7a) (w 0xbb40828a0085db 0x34c6de80410bba 0x37fa020c8c90086 0x231400d853f11ea)))))) (q (q (q (q (q (w 0x3c46488d3101e 0x16d2069c0430082 0x4cc34b817f156a 0x227c40788c50a7e) (w 0x117446488d301a6 0x2862020c0430082 0x17742c68b3d08aa 0x98c1218d8a81a7)) (q (w 0x99c41c8ba71b0e 0xbac60d800b08ae 0x98e1ee85dd170e 0x18645d382f10d11) (w 0x206435042ed944e 0xbc62ee89bf09c2 0x17742e482ed07c5 0xbce6178a2685db))) (q (q (w 0x15cc2c88a110e55 0x20d417dc5c905f3 0x234c02180411366 0x4940c0823e8617) (w 0x3ae445885b703ce 0x10c02082eb118a 0x2a11fc30b1186 0x297c627886b1dba)) (q (w 0x286426284ed0622 0xbc41768287118a 0x177411f889f020a 0x7b402180410616) (w 0x227c099884e847f 0xbcc64b88c50036 0x8fc22e800f101e 0x2c5a020c0430082)))) (q (q (q (w 0x131418885250a76 0x5fc0c7818b0ada 0x2cec3e687190d3e 0x5fc2548b1a847f) (w 0x1eec38c869f047e 0xc441d42eb9676 0x2b453a802305db 0x11746178bc91276)) (q (w 0xcbe5e480ac8617 0x198c08e84c90a49 0x2fcc1cd88350f9a 0xa4c12489b31676) (w 0xcd6356853f1572 0x26cc5f988350cc5 0xc9c02e83438d5a 0x346c19a889f0266))) (q (q (w 0x2ae42118039119e 0x1cd410685731792 0x232429f81ed1a22 0xcd64618027118a) (w 0xf941f485850685 0xd1674483f28687 0xe41cd8d1b0491 0xd0c11f811d068a)) (q (w 0x3ae414985c10716 0x14fc6888735041a 0x43446188c51192 0x234c0f680b5066a) (w 0x9c02186311162 0x50a086c6730082 0xd0c1ff84d1047e 0x4cc29f87ed1816))))) (q (q (q (q (w 0x43444f86ad064e 0x9c46285e50ce6 0x2d419a88c31192 0x10445888d303da) (w 0x2a086c0430c62 0x325c2b4823f85da 0x125408e843d14ea 0x1cd41068d0905d6)) (q (w 0x2cec3dd81ed1a22 0xbae01388c51186 0x2a7c1ff84d10285 0x3ae444f81330fda) (w 0x36f459d87cd05d6 0xcd46a2810d119e 0x10c31885e51186 0x232429f80b51162))) (q (q (w 0x7b44698027118a 0x834021830b0082 0x344439a80b5004e 0x245a086c1ed0082) (w 0x2cec6b487cd061e 0x13142b18a5d15d6 0x14fc2c985951432 0xbae4698027118a)) (q (w 0x35e45b680e10491 0x391435042ed8526 0x2cec3e682ed113e 0x9c462853f041a) (w 0x2c018802511a6 0x23241758ab71a8a 0x3444021810d016a 0xbb60f680410e6a)))) (q (q (q (w 0x1a842628c31153d 0x2adc1768263113e 0x2d402182eb1a8a 0x2314464853f03da) (w 0x4344698041004e 0x98e3f280b4821b 0x434021804103da 0x43609982348083)) (q (w 0x6965f581a511fd 0x5e138801719fd 0x542175ce331889 0x5c4fa4151896a) (w 0x16dc0c7818b12ae 0xda475c81e71a12 0x1dbc46185e503da 0x1fa443b40179c42))) (q (q (w 0x2fac4628b771792 0x3112176c8b10ae6 0x4ac54a87a70a8e 0x33a413b8cf28617) (w 0xc2c3af8ded0da2 0xc9c3568c1510ce 0x22c42f28017113e 0x230c46488cd11a6)) (q (w 0x26cc41a882b0fc6 0xc3e0208e5912e2 0x50401080e103a1 0x92c30081b31c02) (w 0x34244ab89f505fa 0x22c42f18eb91526 0x386710876f119a 0x13441ff88670285)))))))) (q (q (q (q (q (q (q (w 0xc9c0998a9f0fda 0x9c4628b3b0f9a 0x97463984788287 0x11241fb83ff04d6) (w 0xbdc18183010882 0x36f44ab8b5713ea 0x3ae40708d09119e 0x344429f8143113e)) (q (w 0x9c46287351af6 0x1eec3b7830f041a 0x23244618b3b1c42 0x7b445888d3119a) (w 0x2a070c0410bca 0x50e632800f0292 0x11342628bf51051 0x281c176828907ea))) (q (q (w 0x14fc3b787e30f9a 0x231471089b31676 0x3ae463281430016 0x2334458800f0bc6) (w 0x14fc1478c348293 0x38843a0880f118a 0x227c46488d301c2 0xfd403d8ede83a3)) (q (w 0x165424e84a10ad6 0x5240e8425d88a2 0x104469804301c2 0xf0c49141499192) (w 0x103429380d103de 0x1dbc3e6828907ea 0x178c75c8e211676 0x34601388c5041a)))) (q (q (q (w 0xc9c13688671135 0x2c08880d1113e 0x35ec688853f1bee 0x52401388c50e6a) (w 0x10c070800f03da 0x10446688d31162 0x63c0fc41499192 0x1134098826b010e)) (q (w 0x12e414483f50a4e 0x232429f896b097e 0x3ae459d87cd11a6 0x35ec08880d083a3) (w 0x7b400d81d10e6a 0x1dbc2f1893d001e 0x234c29f8e210e82 0x34646488cd119e))) (q (q (w 0x227c20a8ca70135 0x388429f878501a2 0x23240a4893d118a 0x178c07088b111a6) (w 0x2a0a068c0410086 0x38600784e714aa 0x11c455b86ff0015 0x7ea0a4c4e7165e)) (q (w 0x174c35241d1825e 0x305432d86ab0c6e 0x5fc5f7426b8536 0x67c005428999be) (w 0xa3e29f8288833f 0x342c43b42ed8266 0x10c06881491422 0x10446688b1053e))))) (q (q (q (q (w 0x52675c81ed1a12 0x524462853f01d5 0x22c406880430aaa 0x3ae75c88c911a6) (w 0x33fa0a4c3c50461 0x149c0c7818b07fe 0xd3400042318d3e 0x7bc4918c41058a)) (q (w 0xb9417482710462 0x388438c87cd0ede 0x9c462853f1676 0x7b44618d0901d6) (w 0x232446980d10bca 0x22c475c829f06d2 0x2faa000c041119a 0x15c42b981a71af6))) (q (q (w 0x35c43f3843d192e 0x13b45c385d31676 0x3c070801b118a 0x34475c829f0002) (w 0x234c45881ed0086 0x64648041119a 0x18e44e806319bd 0x18c09781290e21)) (q (w 0x174c2d1830b01d7 0x227c46688b1020a 0x1f8c4618ac91012 0x4cc27941ef9366) (w 0x227c0f788c50a7e 0xecc1bb41ef9186 0x14846b8824b0463 0x122c24785ff0ba6)))) (q (q (q (w 0x164c2cc861913ae 0x26cc3f185731792 0x13140998e5912e2 0xfd459d87cd153e) (w 0x5fc28e42718fda 0x9c455b856d0e4e 0x1c6446188cd1162 0x13140998d111af6)) (q (w 0x2cec3e6889f153e 0x7bc01388c50a7e 0x10406881ed0002 0x9c646988c90086) (w 0x2d7c21e85d314e1 0x2ae42b98ab70ad2 0x2a7c2628271119e 0x9c4628d7b0a7e))) (q (q (w 0x2b243e6880903de 0x10c06888c31676 0x10446688d303da 0x7be000889f1192) (w 0x203c138c2ed1189 0x444f88c911a6 0x35c2162c04303de 0x10f4663829f0ba6)) (q (w 0x9b424e8df71136 0x223c37542ed919a 0xdc36c86cd182a 0xe3417688cf0ca6) (w 0x2a7c26285eb071e 0x1fb440988350f9a 0x3444d98b3b082a 0x7bc02088cd1162)))))) (q (q (q (q (q (w 0x232429f81ed1a22 0x9c462813311a6 0x6000889f058a 0x7ec3208e3f1a09) (w 0xde59d871903da 0x10445880171199 0x16342c78bb2802f 0x7be6bb80b481a3)) (q (w 0x834000804303da 0x2f045264017802e 0x1040008043058b 0x242c71d885085db) (w 0x23341b0829f1422 0x226c710876f1162 0x417683dd119e 0x2e1a187c0410086))) (q (q (w 0x233c14f82038406 0x22c44668eb90036 0x384007804105da 0x5e021830f002e) (w 0x2142070c73d1721 0x24cc58288650476 0x1cf40d4423b8302 0x8ec43b83830472)) (q (w 0x10c5e08a270b9e 0x227c46188b10002 0x10400b8b3b0e32 0x386070889e8353) (w 0xc1a11dc23b0de5 0x162c33f84731b56 0x1d3c3ef84af0ee6 0x2902176c38f1bda)))) (q (q (q (w 0x36a457b8307823a 0x13f426282ed061f 0x2a744fb83c70796 0xd8400e865316e2) (w 0x16e40218555064e 0x233446988b10002 0x20d4409889f1186 0x25c459d87bb1366)) (q (w 0x388438d8e591042 0x6a446780170082 0x1aac3e988c485db 0x2e1460287a90ae6) (w 0x22c443b8a110302 0x176476a43358ca6 0x18c0bf87f30ade 0x28bc462406399be))) (q (q (w 0xd1608e81330687 0xbb419a859100c6 0x1c6c40481a9119e 0x388456488350e32) (w 0x230c44f89b31676 0x10c2f288b1119a 0x18e00b80010082 0x382054c0a91b6d)) (q (w 0x4cc2e188770706 0x4193880f118a 0x5c44f88b100c6 0x29c42e98adc81c3) (w 0x164455b843d0016 0x1c6c03d83350942 0x226c4058719106a 0x2cec4d98e21113a))))) (q (q (q (q (w 0xb14467801d1296 0x38440788c50266 0x3c45888cd113e 0x4020804300c6) (w 0x10c0008263002e 0xf742bd400183da 0x153433140178bc2 0x15e465e87e10a8e)) (q (w 0x18da021c9b3106a 0x378a031c29b0cb6 0x114c50e40e18182 0x98e2c880ac8353) (w 0xb0466f81691b11 0x18d446880530762 0xd3c72c87f71e1e 0x904090811e82d3))) (q (q (w 0x14c1d882c119be 0x3c3c31a88d102d2 0x14e1a78e590fee 0x231c40d8dd31575) (w 0x191c21e845d052a 0x2cec3ec88b10c8a 0xf7439e889e823f 0x15b20b4c8511c22)) (q (w 0x1a5426283af006a 0x396441086ad1212 0xebc595403582fe 0x1ab437b86ed0ae6) (w 0x31c44f42ed82fe 0xc2c38880eb001a 0xbb4328811f1186 0x17840c7818b006a)))) (q (q (q (w 0x20d43f188d31162 0x472c88211366 0x230c0578c44806b 0xc9c44f8017152e) (w 0x242434a84c501ee 0x26cc3f186ad1162 0x4408e8e591042 0x17c41fa8b88802f)) (q (w 0x9046f68273113e 0x23146ef8de310ca 0x1b3c29f854d0aa2 0x160c1e58a590da2) (w 0x1bdc376895f0b0a 0x20d441586ad1162 0x2be72c87f71366 0xc2c044832b0e21))) (q (q (w 0x47c14a88c31576 0x5c05786510c8e 0xd466f81f90022 0x22c42f08043118e) (w 0x1f8c46986ad1196 0x459d87191366 0x206a00bc6730c62 0x26cc41a88d305f6)) (q (w 0x16bc50d8c90806b 0x219452b88c51c7e 0x231c41f88770706 0x26cc41a88b103da) (w 0x474710871b0fb2 0x47e59d871919be 0x2c843438a111935 0x2c1444d88510626))))))) (q (q (q (q (q (q (w 0x7e40f688c31a12 0x1ec08f82f91ade 0x5c464803503f2 0x26cc41a88d30d5a) (w 0x230a00bcb3b0e32 0x2af444d8e0b12ca 0x227c06f83dd001a 0x197c4cf87a71bda)) (q (w 0x2eec2a3854d118a 0x204c458891b015e 0x26cc41589730c0a 0x446588cf124e) (w 0x172a01ac8d30d5a 0xe4c17dc86512d2 0x21dc176865d0cbe 0x22c440d818105f2))) (q (q (w 0x396441089b3106a 0x86c43b42ed9192 0x22c4463883f0437 0x1c6c3ec89b3106a) (w 0xcae59d88c91c42 0x230c1a7cb05058d 0x1ec432832b1ade 0xbb466f81f902c2)) (q (w 0x249c4b980351192 0x1ab44658017119e 0x1c644d9882b11a6 0x20da00bc0011676) (w 0xd60c783af1732 0x120c367858314b1 0xd466f811d152e 0x2bc06f8659001a)))) (q (q (q (w 0x305441587e31196 0xc8c4d988350d5a 0x1f7201ac4c51162 0x6041d7883709fa) (w 0x355c44d40af8326 0x21dc71f885107ba 0x233445888c70772 0x7b46848eb885db)) (q (w 0x1f64176892b03f2 0x1ec4648e210e36 0x31fc01a80af03f2 0x1fdc4158291119a) (w 0x207448488cb1cb2 0x20d43568017136a 0x1c6445888d31366 0x14a01ac0011676))) (q (q (w 0x233c1b089730ca6 0x5c40e88cd006a 0x26cc564882b1012 0x1ab400088cb1162) (w 0x10ac331401791a6 0xdf201ac55f0906 0xfca029c78d03ea 0x14d421a840b0bce)) (q (w 0x139c0a7800a815f 0x16720a7cb87001e 0x192446242ed8266 0x1c52195c11d145e) (w 0x23e21abc02f0ae6 0xd7629f859d18fa 0xd865f585730acd 0x37c185800d0e21))))) (q (q (q (q (w 0x6a60d484a081bf 0x2044250436380f6 0x15e401d4365995e 0xd9e03d8d6e8077) (w 0xaec59d87d903c9 0x15341ac41e59186 0x1f8453e81df0d6e 0x15e449288570086)) (q (w 0x15e461b87c086f7 0x231c1bd88b08703 0xdee33986311036 0x227c2e8823b0e79) (w 0x2cec44d871907ba 0x22c44618965124a 0x148a1c2c81b118e 0xe1e250843d0faa))) (q (q (w 0xaec59d807b0fb2 0xe1440d88c71162 0x5c469837b1192 0x15342a387ac86f7) (w 0x15e43f08a85005e 0x206c46988c914fa 0x231c15d88cf0c62 0x1f644d987e31162)) (q (w 0x172a1bdc37b1676 0x1cf4462823b029a 0x226c1ee889f0266 0xaec0f688c31a12) (w 0x1c6445888c7124a 0x8ee00b837b1676 0x2314092838310c9 0x22c453d88770352)))) (q (q (q (w 0xdec11d811d118e 0x5c49282bb00f6 0x77a0d4c8c71162 0x215c2a6854706b2) (w 0x29f44928d0f0af2 0x206c4698017118e 0x3904432423b9162 0x1c443e184d7024a)) (q (w 0x22407b84fd0ae6 0x230c2d788f31a1a 0x44466881b03da 0x22c446389250576) (w 0x21421accb3b0fb2 0xe1c1ac437b9c7e 0x1ec3ec823b1192 0x206c0d482bb1676))) (q (q (w 0x6a64588017118e 0xc2c06f80eb113d 0x1f8c458818f0316 0xf7419540df9366) (w 0x8ee66f89651136 0x5c00088d301be 0x230c46480df8352 0xe1e0128d6e86b3)) (q (w 0xd660d4801706b2 0x231476581250621 0x15b438a8865098a 0x60443b85910706) (w 0x5a21c9c8b102fe 0x337c4b2889b160a 0x2cec38c88c30726 0x231421e805282d3)))))) (q (q (q (q (q (w 0x21dc2c887150ade 0x1554458817f0302 0x5c461823b0727 0xd640d480011196) (w 0x8ee0d48017070e 0x6a1acc14f0209 0x4cc1d3c89f170e 0xd64462853f0512)) (q (w 0x234c06f88c3001e 0x42ef80170352 0x164443b40df8476 0xef60bf81810ada) (w 0x22c4273810503ce 0x2f1c43b41e79186 0x15540bf818100a6 0xdf40928865069e))) (q (q (w 0x22c446181e7118a 0x2cec38c85551196 0x16444f382fa80a7 0x6041de8877098a) (w 0x1ea41d341259192 0x3c1ac88c5024a 0x1f3406f88c900a6 0x8ec2ef8b3b0e32)) (q (w 0x5c45888d30352 0x4c419940178002 0x134c1fe872d1176 0x1f643e687bb0e32) (w 0x38440ad40539676 0x338c37840df83da 0x150c53c41258a46 0x7cc04780891d4e)))) (q (q (q (w 0x9c46285610f1a 0x343422288410303 0x6a601388c507fa 0x7cc09880e31a0d) (w 0x1eec0d48ea7088e 0x39643fb8b3b0fb2 0x38e01388c5099e 0x22407e87110f31)) (q (w 0x1c640fe8c870a52 0x38c0c041318f9a 0x14fc02985771dda 0x26cc3f18027118a) (w 0x14e59d87d90f9a 0x38e4648379018d 0x1ec1fa85790179 0x227c09980bb0fda))) (q (q (w 0x1f6402988c301c6 0x232c463881b1676 0x234c464853f0002 0x14e00b8027118a) (w 0xc468d839b082d 0x227c68380c71b7a 0x1fb43dd811d03e6 0x232c1068b3b1d4e)) (q (w 0x14fc0f68d110e6a 0x230c46288d31192 0x405a80271d96 0x226a05ec01703da) (w 0x9544fa40c792fa 0x128c466889b00f6 0x1dbc1fa8a5112fa 0x232c4588e210fda))))) (q (q (q (q (w 0x232429f81ed1a22 0x14c01388c511a6 0x5c05e80e3113e 0x600b8d470002) (w 0x37200bc0b70c7d 0x22fc45940538d7e 0x37604781d0817b 0x1a24332862310bd)) (q (w 0x2bf429840e38d0e 0x1d044c781fa8303 0x6a63f189ad0fd6 0x15b2071c31301c5) (w 0x15ba0e8ca43176a 0x1ca41f941e7967a 0x2c1338839174e 0x2b5c778845708c6))) (q (q (w 0x7ce2ee8ad5170e 0x2b020b9c1ab02e5 0x1cdc44e41ab89b6 0x11a211dcb3b0f76) (w 0x14642988ab30a22 0x35ac4dd42fb89b6 0x303458142fb85f6 0x2d7c40c856c8627)) (q (w 0x46e139811a8667 0x14c429a84db19ad 0x62c08d8376869f 0x28aa08dc3271b52) (w 0x1af436d4359882a 0xdf6125846486f3 0x1c7a1d3c4c51419 0x1aa21e2c6191a9a)))) (q (q (q (w 0x46a1e4c023196e 0x1e742eb43d5831e 0x290c5da893a87bb 0x283443a81da87d3) (w 0x93426284d106a2 0x26c34c869504a6 0x39642e289711042 0x5ea0edc133064e)) (q (w 0x18046638029003e 0x2f242068a50803f 0xc414580e88053 0x6cc70085fd1b0e) (w 0x2a7c2398b988517 0x1fb455c83f707fe 0xfae0288b3b0f9a 0xa5c38787f31a41))) (q (q (w 0x1a3c1da818b1916 0x208419387591c5a 0x94c710871b1cb2 0x1aa4640817a87f7) (w 0xddc1ba831d0716 0xfcc5d380390496 0x101e2ee846308ae 0xfca1e2c5dd0789)) (q (w 0x10262ee82f1172e 0x2d5c4cb853907d5 0x2cec05d87bb031a 0x95404d43eb8266) (w 0xd4c30489ec881f 0x1a6434a833b01ee 0x396441087f7076e 0xcee08e8e210e36))))))))) (q (q (q (q (q (q (q (q (w 0x1a6434a84ff09a9 0xede25c8a6886a7 0x10f42b7857310f6 0x20244d988350c72) (w 0x3012208c6531592 0xecc1d8829b0ab6 0x63c72c89710822 0x2fbc29e828f0316)) (q (w 0xcea14dc17f0266 0x152c2ea82c10546 0x337c0978759064e 0xbc55080968547) (w 0x1c2438887251bc6 0x227400a89c8812f 0x39643fb812f04b2 0x104e01d88d48677))) (q (q (w 0x52a20bc25519a9 0x8c43b5414b8a9a 0x231409981f104aa 0x5ac4624231804e) (w 0xf1c4d4416b804e 0xb2c0fc43238646 0x337c38c80f5069a 0xb2e59d8c411246)) (q (w 0x10fa20fc4fd140d 0x1764031442b898a 0x4a45b38404885f 0x27ba21bc133025e) (w 0x23421fc3290642 0x39644b8889d06ee 0x2a7c2dd86f8888f 0x29fa224c4c50d56)))) (q (q (q (w 0x11360248255011a 0xcc415f83030ee9 0x7c407c876b1b2a 0xafc387819888ab) (w 0x7d43b58d95009e 0x2d5a0ccc129025e 0x22604481f900a2 0xfcc20581a119d9)) (q (w 0x7dc22681fa8343 0x21220fbc7410f0a 0x7b466f8d13122a 0x1c8a0fdcb3b0e32) (w 0xae204ac0950e0e 0x113659d87e717d6 0xa7c78980cd0ed5 0x10e3568042819b))) (q (q (w 0x2e5222cc4cd14c5 0x118656d8e8b12ce 0x12cc01783fd1de9 0x2b3a232c53d0a72) (w 0x2f2c00544698a7e 0x118c61544738f5e 0x21ea23ac009036a 0x21f223cc8971abe)) (q (w 0x23142eb87f31bda 0x334434a83cb098a 0x1794356855713ee 0x20847108785064e) (w 0x13a42d9447d9cb2 0x13a44d0853088ff 0x13f462a87668903 0x2f4253812d026a))))) (q (q (q (q (w 0x6941ae81471dda 0x2a543e6853f03aa 0xc4205ecb3b0fce 0x37240e5813501ae) (w 0x9541fe8e4918aa 0x1fdc71087850c62 0x2f444d41479cb2 0x1fc466240bd87c2)) (q (w 0x44c6ef848b07fa 0x2a540ea853f17d6 0x2e12089cb3b0fce 0x75632981a58b0e) (w 0x1ab467487c90da1 0x3c0de435d864e 0x188c53641bd88ba 0x6f21f0ca4d0b92))) (q (q (w 0x226a0dec45d05e6 0xb6c15b426584ca 0xf8e16d83e2856f 0x30a17ac2f51135) (w 0x273c44d40c385b6 0x121e16d8a4a8907 0x2f421bfc2db06fd 0xb6c5f1448b85b6)) (q (w 0x123e649889a891b 0x306a24ac2db17ed 0xb6c663449785b6 0xc6e16d831a8933) (w 0x226a254c2db1b15 0xb6c52f425f84be 0x134e749889a8997 0x16b226bc2db0af5)))) (q (q (q (w 0x21ac44d44db85b6 0x137e16d8c4289bb 0x226a272cb791135 0x9b444d44e992aa) (w 0x130616d84c084db 0x10ea258c2db0961 0xb6c107443b85b6 0xc36186889a841f)) (q (w 0x226a275cadd1135 0xb6c0b244338866 0x13be65a889a82cb 0xc12279c2db0e3d) (w 0xb6c1e2430585b6 0x13d6630889a878b 0x226a054c0a91135 0xb6c00f40e381c6))) (q (q (w 0xb6e01388c4803f 0x32e06780cb05cd 0x86074802119f9 0xed2074c4cd036d) (w 0xe3444382970796 0x17043c2871b1042 0x6de1938e211cb2 0x71e62081c71351)) (q (w 0x6561e5819504d5 0x2e3a135c0cf1a3d 0x5d423344f7832a 0xae20bac4970932) (w 0xfd41be42b98a82 0x119e000888886fb 0x329442844fd9346 0x95437e85058be2)))))) (q (q (q (q (q (w 0x18144ea89351346 0x232c46488cf1296 0x37bc1ae450d88ce 0x20846f1867b06ae) (w 0x23143f1882b0f0a 0x39640a5893913aa 0x231c05e89b31c42 0x230c3028cbd1296)) (q (w 0x232c46488cf1b7a 0x2f628684671162 0x52e464816b119d 0x2f646980bd1196) (w 0x474286c5e70341 0x20ac1ae8375086a 0x208471087851366 0x144e12a88b11cb2))) (q (q (w 0x10c28ac4d7118d 0x2ba021c6310bc2 0xda42898d65027e 0x14fc1b08d0e815f) (w 0x268c02180af118a 0x19cc23389b30fc6 0x10e46488cb017a 0x17c43b5860d1bd5)) (q (w 0xc7c38884010022 0x1e141b8837501ea 0x95472c87f71c42 0xc9438840af98aa) (w 0xf2c3b583b50122 0x31540578ded052e 0x1f8c38d830b09fa 0x10c46189b31c42)))) (q (q (q (w 0x10e45888cb1192 0xecc105807b0ed5 0x12ec11140af82fe 0x29643a686cb0e8a) (w 0xf2c1e686e50dce 0x47409a80af053a 0xdc430686b70d72 0x83436a864d06ea)) (q (w 0x20d43f182550a7e 0x38843c286271366 0x155c28a40bd85b6 0x141209fc8b10bc2) (w 0x74c2d280cb0d9a 0xb6c09f8387118e 0x1fdc710876f04aa 0x1b3a09fc8cb1cb2))) (q (q (w 0x2a242c286e714b2 0x1d1411180cb17e6 0x14fc1e583cd0e9a 0x26cc41587e305b6) (w 0xed2065ce210ede 0x4d41b589ed052e 0x4fc4618ea718aa 0x2f41c7838d0196)) (q (w 0x1e1438d86271b92 0x232c4d182551c42 0x14fc23380011162 0x234c464804305b6) (w 0x4fe15983708087 0x49214bcdd91ac9 0x231c3e8858108be 0x2cec3ec89b3106a))))) (q (q (q (q (w 0x8cc1a1412590ee 0x3b3450881251bb2 0xda41ae8375023a 0x38843c289b31056) (w 0x232c4588e591042 0xda44658255052e 0x234c27e84670086 0x1b6c28488708087)) (q (w 0x6e444442978dbe 0xa761b483e28373 0x22c446581471185 0xa9a18fc8c50567) (w 0x12c00882c10e0a 0x2524674837106ea 0x3382008c2551b2a 0xc6424b404b84aa))) (q (q (w 0x10f403d8d09023a 0x95457f8ebf06ee 0x232446788c3064e 0x38843c288b11196) (w 0xc662f08b3b0f76 0x6e21a1c2b305b5 0xd7671087411346 0xc4440d84c50779)) (q (w 0x38843a081330f52 0x268c44443619162 0x20ba1b0c361077b 0x4c70f4401896e) (w 0x117e61a809b0f52 0x17c460586031959 0x14d429883f5098a 0x38843c28377023a)))) (q (q (q (w 0x262225bce590fee 0x302c35585350816 0x2bdc4628531098a 0x38843c28da9023a) (w 0x2462205c3270086 0x102c4618dbd197e 0x131460586990bd2 0x36a4462811d0a62)) (q (w 0x204c1938af719d2 0x208471087851366 0x12ee46788cb1cb2 0x6c644e89250361) (w 0x23140d8836d096d 0x38843a083270372 0xe2c44488cb0086 0x160c07585a88a0b))) (q (q (w 0x4ac0178089197a 0x1414284c8c31b7a 0x232446788890976 0x26cc3f186311196) (w 0x2cec3dd8e210e82 0x2cf405644bb9162 0x12ea289c45d1c0a 0x95467445159346)) (q (w 0x38843c288cb0a0a 0xc400545199162 0x12ac032886502f6 0x4740b080a70456) (w 0xddc43b88510716 0x95441f8dfd19d2 0x232c4678d0f118e 0x22c42f084d7064e))))))) (q (q (q (q (q (q (w 0x1e144d988350fc6 0x2cec3ec8e210e36 0x58625b88c480cb 0x32f467484650716) (w 0x230c6de8255159e 0x1f8c19388cb119e 0x1eec71087851366 0x22c425d80651676)) (q (w 0x10c31885151192 0x231c5de8ada80cb 0x2cf40b6446585b6 0x2414099843d0622) (w 0x1eec46488cf1112 0x230c1fe816d9676 0xb6c01384651536 0x1942f088cb1162))) (q (q (w 0x125a25dc9a30957 0x231c2668a63087a 0x14562f084d710da 0xb6c10688c90632) (w 0x19625584bb00ca 0x222445885050815 0x38fc20088508633 0x231471f80828803)) (q (w 0x21dc18c88c30802 0xc9c0328889153a 0x39943dd87191162 0x20e710871b119e) (w 0xc6603289a31a8e 0x231c4188ecd10ed 0x8ca255c4d70817 0xa5c46284bb9bb2)))) (q (q (q (w 0x33a41bb838b0956 0xc9c04188cb04aa 0x1942f083691162 0x2084710871b0f0a) (w 0x20e02183191cb2 0x103e465840f1111 0xc6471087851162 0x1d12282c08305b6)) (q (w 0x21409a82250e0e 0x5746e4837718aa 0x233c25582551186 0x1e142dc85e11196) (w 0x7b416d8e210e36 0x20c28288b1064e 0x2312032c0650632 0xec462408386ae))) (q (q (w 0xe1c0dc88c71036 0x38843a088891192 0x1d043dd8509010b 0x26cc7108b3b0fc6) (w 0x232c46488cf1112 0x22420aec0650c62 0x574458422588f2 0xc662158a0c82bb)) (q (w 0x230a1abc065070d 0xcac66f88cb0726 0x574032836906ae 0x86c432432b9112) (w 0x16e44638bd714f6 0x22c40ae80650437 0x268c0aec8890656 0x945a687968657))))) (q (q (q (q (w 0x19426b85d31196 0xcac1abce590fee 0xacc04188c28727 0x1f8c4648065119e) (w 0x20e1c9832b1366 0x29a41fa86750be1 0x214425f84b91bae 0x9546fe8cbd0af2)) (q (w 0x232c4678d0f118e 0x1fdc4d988350fc6 0x32f4463442b9cb2 0x20c21584799b7a) (w 0x10c364832b1192 0x105a041c15d00ca 0x414480832b8ba6 0x232c15988c5082f))) (q (q (w 0xe4c72c87f706d2 0xe4e032815d1346 0xe4c7668a110249 0x20e0ae80831162) (w 0x268c68881cd1add 0x15e461b8274824b 0x2cec3ec88c91112 0x34440e688c71162)) (q (w 0x4964d18083024a 0x4c412880590b89 0x7c42dd853d0be6 0x2a242d881330ba6) (w 0x36f4444816d1d7e 0x20d43f188c9119e 0x2cec3e687bb1366 0x1cd40ac8e590fee)))) (q (q (q (w 0x155416d88c307fa 0x57655f83548263 0x4c646586c90261 0x3afc099808f0925) (w 0xb6c46488cf1112 0x4c44638b3b0f76 0x19446588b11186 0x268c09280430106)) (q (w 0x17cc1fa8a50811f 0x27a092c4d70ba6 0xddc1e3873f075a 0x4cc0eb8dc30562) (w 0x232444485790462 0x26cc41a8ac905b6 0x388438d87850ede 0x231c39a815904aa))) (q (q (w 0x9540a388c3024a 0x19436488cb1162 0x39643fb808305b6 0x23a092c08f0086) (w 0xb6c03282b306ae 0x2ba098c08f0106 0xc744de86a70046 0xd44787873e828f)) (q (w 0xdc409381350396 0x197c0a383770d1e 0x2b242d286f10d56 0x1fdc38d89b3106a) (w 0x9546e485791cb2 0x1282093ce210f0a 0x8cc117817f073e 0x232416d8369023a)))))) (q (q (q (q (q (w 0x127c2cc4147814e 0x2a1439f843d02c6 0xdd41d683af013e 0x1dbc4d987e306ee) (w 0x2cec3ec8e210f0a 0x15e412a8e590fee 0x1a020b1c3c70796 0x37442618cc30c12)) (q (w 0x58c09a814710a2 0x9546e48127078e 0x232c46488cf118e 0xb6c10686c90c62) (w 0x1e143b789b31026 0x22c459d87d91c42 0x23c021808300ca 0x23c1598131024a))) (q (q (w 0x19604182db00ca 0x1960328d470105 0x20e463881b0075 0x2fb40228877065e) (w 0x23140d8811d1906 0x1d0403281b91112 0x22c419380431c42 0x12dc28a88c4811f)) (q (w 0x268c12a8ce90716 0x232c4648327011e 0x10c71087851162 0x135c1958a50811f) (w 0x212092ce590fee 0x13e40d04085811e 0x180c2e9804a824f 0xd435586d706aa)))) (q (q (q (w 0x231c68785790a72 0x18c446588c9024a 0x26cc41a87e30ce6 0x49c46280851346) (w 0x10c032808f086a 0x134c343403586d2 0x13ba042c66508a6 0x404463408f8cce)) (q (w 0x40644481331192 0x4961bc8be10dbd 0x9b4098c9a31a21 0x58e23288b0828f) (w 0x6e645c8459116d 0x135c0b1851505b5 0x19401a81470bc2 0x1a7411041cb9192))) (q (q (w 0x2dc59b8249014e 0x57a0ebc45d1ade 0x34040ef83f3098a 0x47418e8667015e) (w 0xe8c1ba83710492 0x954092838b074a 0x2be4658e210f0a 0x21941108ca51db1)) (q (w 0x15e459d87cd015e 0x51c16d820d118e 0x174c66c40af83ae 0xfcc35e83550dae) (w 0xe8c12486671a02 0xda40a38125074a 0x2bc02588ec82bf 0x174c31e86830c06))))) (q (q (q (q (w 0x38c42508249187e 0x88410e8b31014e 0x10d41f188b102be 0xd410681470396) (w 0xd6021806506d2 0x46452682ef0e65 0x1c643eb404b8ba2 0x1fe444487950266)) (q (w 0xc1c1b940af9d76 0xe2c4588327015e 0xf64288850b0db6 0x222464883f31422) (w 0x174410685c917da 0xd42f0804b010a 0x12e4d1804300ca 0x21611e81e10a9d))) (q (q (w 0x21434e808f0491 0x172402589a304da 0x10c1b481190ba2 0x1464025c065006a) (w 0x22c43e88758810b 0x135c0428ecd1422 0xd46a3804b0bc2 0x1a2c0038aa6810b)) (q (w 0x128c2d084210d7a 0x30241028ecd1932 0x49c2e883e30b92 0xd40258085086a) (w 0xd6021806506d2 0x12e5f681ab07e5 0x2324461810d1111 0x2e5c02588c5010b)))) (q (q (q (w 0xd402188b10bc2 0x9cc02c404b80ca 0x2bdc02e85bb0a7a 0x222409987ed0136) (w 0x1cd40ac82db1192 0x38843c289b3106a 0x230c1fe805d864e 0x12c16d88cb1162)) (q (w 0x12e01a80430d92 0x231c40d857903c9 0x12c45888c91112 0x268c0258163006a) (w 0x54407188508097 0x230c4448085118a 0x268c01a88b11192 0x23e02180650096))) (q (q (w 0x4d40cd80030e61 0x17143c7868f025a 0x922057ce210e36 0x1f1c35e80e39bba) (w 0x1fdc1b4815d0d3a 0x1cd446183fd1cb2 0x23c16d88cb1a22 0x10c032804b1346)) (q (w 0x1c44175404b806a 0x5840958dc9026a 0x31541bb8ce90716 0x2324461832704aa) (w 0x26cc3f188b11196 0x10c01a8e210f0a 0x20c42d4408f8096 0x185411183e507ce)))))))) (q (q (q (q (q (w 0x1c4400188050e92 0xddc6e4827d026a 0x36040f68ed919d2 0xc9c12a8c550b4e) (w 0x2324461840f1d96 0x1c6c3c288b11196 0x2cec3e687bb1c42 0xb6c0138e590fee)) (q (w 0x19cc3648631011e 0x10c01a804b00ca 0x39643fb84168007 0x14428408f86d2) (w 0x32f453d84b510ee 0x230c462808f118e 0x22c446588c90566 0x12c00183e3006a))) (q (q (w 0x12c001834306d2 0x2fb47314003806a 0xd400180650097 0xd8400140658086) (w 0xd40328ecb118a 0x231425d840e80cb 0x33a41bb838b052e 0xc1b488cb04aa)) (q (w 0x39644108e210f0a 0x22c41938043006a 0x23c0a6404380ca 0x5a41c240658b92) (w 0x268c00180351112 0x194465408f8086 0xd4021808f063e 0x1f4456d40358006)))) (q (q (q (w 0x351c01a4043918e 0x1041de40038006 0x11a446140358006 0x19646988c9119e) (w 0x37fa047c2f30159 0x2e9423940298052 0x14fc35681b6821b 0x1dfc26281d88233)) (q (w 0x20ac19386ad13ee 0x396441088b11366 0x49c08c88c4824f 0x22c401a85e50c62) (w 0xc020888911a6 0xbe408640359192 0xc318847d118e 0x43645889b3106a))) (q (q (w 0x23142e38dd910c9 0x10444488d3021a 0xd445883270006 0x4360d18c22806b) (w 0xdda059c0b309b5 0x12c208cc13504a6 0x177420d80570c4a 0x149c1fa8498824f)) (q (w 0x192096c11d027a 0x14fc4648d0f060a 0x268c4648127118a 0x10401a888906d2) (w 0x1022032c8d30006 0x232429f8d0f078a 0x14ca09ec127118a 0x13b424582450682))))) (w 0xbc42048a190c32 0x10444489a30bba 0x28f 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644522015),(1,129208052826167),(2,1008924524702572689),(7,14698537099),(8,51513710409124042249651836107134205999),(11,136905372786802),(13,963884131992879242),(14,4169446078257771700255),(15,571996609764393329138481700911),(16,576949579437717825921834164366),(17,14161666199),(18,129207314276466),(19,1761313),(20,8671010166567827906707),(21,13577884581332817412143),(23,12987016787981905813536),(25,837756402578751502),(26,1117021912687337527),(27,68009678249576630774390806),(29,7932536850888888934426),(30,1121523315909451977),(31,1058472921126355058),(32,1117021915707818015),(33,8043483040906991853623),(34,436881602803654685),(35,11437499269896189689875),(37,75264524637605817912770675),(41,1121523862712033394),(42,465521978768795551508016021619),(43,1058472920454709362),(44,7707612782805456480798398090641432),(46,554644894597461671141515386913),(47,11437229051168694591495),(48,1396214294466838550),(49,1630361895557357613),(50,74962256311731459633635360),(51,409845160357314579),(52,391858252256043039),(54,136901614207129),(55,113813211979915),(56,15033147483),(57,517972787932028935),(59,4543799557756877097648252462030870),(60,225331384312115152915699851293),(63,3948040130970779901969),(65,8043748792318340366367),(66,67707446668594175959031840),(68,827030388608137522873677111307),(71,71032915311551844401627270),(74,23575160368203281872273414),(75,58488323967003641029886833213271261190),(76,58830448975883),(77,93695994163116321102151711),(79,1360118426701742121),(80,10604445729),(82,71032878373021100350234738),(84,8523382166934332252206),(85,886401642377635721902182293551),(86,1058466873409659014),(87,1825632284031550256575039469240348),(88,1013396788047126561),(89,581898014790542433616583876655),(90,10604478497),(91,16712081577),(92,1612416774937829446),(93,17044175241230),(94,26420860842832211546966486843767660574),(95,8043618148896148742175),(96,13577312604388663763017),(97,7600770205733803311151),(99,113812742217774),(101,1349335296964400948680427982191979571938836504),(102,747748126294438480562763456529),(104,8523409193480704680050),(105,41210936229538910693161489344259833970),(107,7261870192064704909931283600498710),(108,58488486226286213858576681870402248727),(109,11142761253863632003114),(110,10551893424771143294983),(111,123705326051359),(112,123324010913296564483792989),(113,9187564032777866510481),(116,75259875432023017860251670),(117,123615579906902095955222538),(119,29319808793396580555415574),(120,1121520566727778418),(127,4422025842050874692518251537367062),(128,554663029886708449526910738464),(129,10604380193),(130,8338914727845095194738),(131,136905372401833),(132,75264672234066509316030578),(134,986399382491619485),(135,4685749180932399450771056817864735),(137,2454453844713153936413725003431968),(138,66497598507309101627875467),(139,9187564043222757023858),(140,11437373169107428827143),(141,421969244703354975981790823339307602886662),(143,68010120971471783198973978),(146,1121528812058116210),(147,581901641863149195329455145007),(149,1585320400450592800),(150,56829182616027506851043782725544370223),(152,123154966364193),(155,132503030603822),(157,916141522391061676920597569591),(158,328071252469952132485361332253545902497824),(159,93700089475438910080737318),(161,8523413695980551921847),(162,15533140412437671641110),(163,614091105937190564324160487538),(164,4442129982848297215513963608137742),(165,8855446028224481910817),(166,995415378846400626),(167,8338914727846504489074),(169,4427475311459307937816),(170,34760565182894980355907613),(173,86871082541087),(176,616549754395036704839307771942),(178,1080943080708104206),(179,968391028141801606),(181,4464621029226963197985),(182,39881606799420940012939663760616374327),(183,1693419988063158360),(184,846816880043695580120248672326),(185,986401031759044747),(186,319903810948424822068940415737287215726639),(188,990912328974418034),(190,927803652826734640),(192,9187446923794593398934),(196,11437526309087280939033),(202,114861308819568322664587309),(203,26297162157928485549760526),(204,262474420308425731350280232983),(206,27202970889757340920266758),(207,66195440839381188409868402),(208,118211728761036),(210,1711427238538731549),(212,106695636041274122821689358),(215,842258351462817825),(216,8670901992204095709206),(217,8523413693231168536710),(220,67707889516568129596637242),(222,581901642232232709337057050780),(223,66497783078335928956305556),(224,8485984209099603533871),(225,4462669911486872350414054800588938),(227,3947868971642803986461),(228,26296202859673312393682958),(230,113809185431598),(231,15100797073),(232,9187564043225844105331),(233,544988887333396560),(234,14020034461607534223389),(237,39050514736427039979787215294714732575),(238,86446239810636085341716511),(239,50583642456090),(243,8855495625552529277082),(244,1040445321497026649),(245,36558191909944769534374045653771845770),(247,1013430323420315681),(249,9187537021628080119922),(251,8782565639842110285384908540207126),(252,1288047087694594062),(253,62266542601589531305304086),(254,1288046537603203086),(256,1612416773058781282),(257,66195440794323749981478954),(259,111229440473698957228081255),(260,118207768846450),(263,71032730763038616022237231),(264,8338914727844826472562),(265,8634085119684489592865),(266,13893034119),(267,4169401059855831392281),(269,68010120647181825246232607),(271,15100747804),(274,72543814300120751429386270),(275,29319735037954830299922472),(278,123709756268701),(282,29319661214940391251632150),(285,34155733464320174276730894),(287,527426233476203905599208038538),(288,222104838832168),(295,4464630028179209642009),(302,4442360272339221196769321334079519),(303,9187537021624724111406),(305,8670983144970063683718),(306,127004801294382),(308,2332729673507765141262236626706454),(309,91277847348960285098778641),(310,132505043869742),(312,66196584375353379920281631),(319,5755866086190589894703),(320,101716906573991),(323,8671010108833265868823),(324,66192267688615845080326166),(325,41210936219633878815707976101895807121),(326,69823103552755339480006687),(327,66193153172863779785138198),(328,113652235457531251960594505),(329,8892371075658583056529),(333,2442086786775935095271995637090824382457307163),(334,102265185034287),(337,35725335143630825470854223937457610778),(338,69823103872524109310328863),(340,69823103431138356452605974),(341,10268844128),(347,837764100167647279),(348,1040445319886348313),(349,409860003831472142),(353,123708481200285),(354,1085496168560730331),(355,15100747792),(356,1382630926206517263),(357,282282669899700414925699801114),(358,31736221446968253834412038),(359,1053963823470993606),(360,4766938251050645703121184612245618),(361,1040445317067300887),(364,8892389092256384262289),(365,704545),(374,846787560677709626745616261151),(376,71032915284526946693070962),(377,8523409193480704614602),(378,11476983854),(379,360331405596942367),(381,75264155689210246304727155),(388,4132304886632550826000),(389,15054128497742792220704),(390,1121528813869998126),(391,767586297205482418590357798943),(392,47834259308566),(393,9187564043225844564173),(396,581898014790398278840720031775),(397,72541895577494771071025199),(401,517972784979550255),(406,17531416866987303042629638),(409,4766938253468718757337367620010098),(410,4237569029898014253176685569937117031585546271),(411,102816485367922),(412,12986944724889504055321),(413,36574175471404191230189575),(414,100617327632498),(415,102816350888050),(418,986350994248163351),(419,837768498751094899),(423,1040451924875903126),(425,916177787546131378791088799762),(426,9187577556224219463794),(428,69823103431138356519755798),(429,1121520566324584562),(430,71032029692123342906441760),(431,815239503753166984),(433,8670983142771040370703),(434,9150670556728431075470),(435,129207314800655),(444,136903493353586),(445,15100780560),(446,8522940745992001486887),(447,9187537022178640674863),(448,512550096709821963447423983638),(449,15100780697),(451,129207314800754),(458,837769593967050778),(459,409845160357371918),(461,55315034689386229911437448),(462,9187564043223428407410),(467,1058466322848104531),(468,136351858475181),(475,63140763971220427259786144653282779208),(476,114860719424477891580616733),(477,118211392774279),(478,376862),(482,72846451641938078321229871),(484,8338860649461973041266),(490,51509917566327511716527200114661572614),(492,981886983817388059),(494,3911169165219880075336),(496,1121528814071718107),(497,102266796490799),(500,75264524660127114852950131),(501,18777313059524875155148092229839740942),(509,2332729662324020583085567151235103),(512,6775032977332139319517479619002399),(515,3456935409583053020034272996305668249305407510),(517,11585568708063194996786),(520,298112943495832390547729516215631488565280),(521,539806844491725536589450043418),(522,8523328116583991533599),(525,1058472920454586482),(527,436897548071493664),(535,109420847483397314911363117),(537,71032915284528045935706158),(539,23576710133417695275835402),(540,136355549880457),(541,8486470640196463542319),(543,284758549830683712087677796358),(547,19109822793423367188100046196108943382),(548,56829466532602900906766336955311726623),(550,8523328073703642333216),(551,1080993118353334442),(554,155187536750620208121331455836306624733211),(559,421997657215505529257503794614824891318303),(560,7504776311600451459777818459037702),(562,8043492048104367513633),(563,16644522142),(566,128655343083563),(568,8523391177982414659698),(569,1040451924875534474),(570,8670956120620299018355),(571,1630361895557537869),(572,1080983771161567264),(575,120410952900755),(576,120960977658003),(577,8670987641972487200814),(578,102262299353139),(579,9187564045425672339503),(581,8560329705972183662639),(582,71032730754029767500193839),(583,1058459725644046382),(586,1121528813870399535),(587,8670987639222432776239),(588,8523413684433464639535),(591,59489078611643519304379446552884011050),(596,8707921672960638025775),(599,1837530776011939919),(603,616559126115843452928707149862),(608,8523413693780991590447),(613,927828387811295254),(619,8670987648569691291695),(620,2454411749915782900117336423145498),(622,1058470171943985198),(623,9187564043226314096687),(624,120410819158130),(626,1040455773166034990),(627,120410953375858),(628,1058470171138678830),(629,1040455772629164078),(630,120410684416114),(633,71032952232041246001872943),(634,1040445326933155886),(635,63145794622822810432672123905678729263),(638,16644522030),(643,34156139364758386114945066),(646,968387733029568626),(649,1080993118353580239),(651,9003002017000365203609),(657,1558296054712582170),(659,1540279456911376406),(660,1540278906820018198),(663,13288783958),(676,240187269024894923367306575878),(677,517946396431958042),(679,1121523862779265176),(686,1558296054712647706),(687,1585320401323032608),(688,1558295504352788506),(690,391843406298734606),(702,4243233072146943696927),(703,63779258458189),(715,409868250168680467),(716,1585320401323098192),(718,103367622153040725921095702),(721,13355924648407215857675),(722,63778184716348),(725,10551974491763392094230),(731,355810211233259542),(736,66528171720760),(738,30790016974870),(750,129208120270962),(752,15436898419),(753,15705333875),(757,63473070155292609173970966),(773,27506272508047993652527118),(777,36271648864101102147436584),(784,508960089508675613),(787,93696215596118192817561625),(793,10469253151),(804,100061396852759),(806,66528238829624),(820,1058458625931321514),(821,1121528812594921645),(823,1630365194696540202),(830,1657386792527921200),(834,1121528814138663081),(839,1414163272303001611),(845,1085494517682479286),(846,136901345615986),(847,10551893420373029634070),(848,71032915243979706371031154),(849,15089648338520537948170),(850,134155586650226),(851,134154512908402),(852,124258908258418),(862,136905641074802),(864,9150643533480057020530),(871,1693419988130267224),(872,1693419988130267192),(874,66527433523256),(876,1657386792527667271),(880,9187577553474702426318),(885,208914994790492),(886,208914994790460),(887,208914994659388),(888,208914457788476),(892,63779258589276),(895,1053963273782313099),(896,12618117929805699014681),(901,213308745809960),(902,34456525915544702910005266),(903,222652312666118),(904,224851335921670),(905,224853617901608),(907,11585609222867453886511),(908,3514655),(909,3547451),(910,1017933926738837618),(912,5866771764703640297614),(922,123155906756641),(925,86743637538542289527496718),(926,83566574952471),(927,4427475311459307946008),(928,3547423),(933,3318049),(935,218256548134952),(936,220455571390504),(937,216059672625224),(938,3187043),(943,3350823),(944,164380478373928),(947,3099395317538511470598),(948,827043686533867342118183862342),(949,463901001343385614),(950,270248416054075421),(951,3547439),(952,1918682085339255078928),(955,1666430276136091730),(961,1292563332980850710),(962,3547447),(971,13208332681418425950255),(975,86441553765684210439544854),(976,3285347),(977,3318099),(978,222656742391880),(979,224306009833544),(980,10551929453568162258970),(983,120410952949907),(986,264946977058590268120166260767),(989,3514703),(991,3187027),(995,136905372278937),(998,3514711),(1000,119857236893723),(1004,3514715),(1008,53332421574688),(1011,3514721),(1012,544998783340470301),(1014,396364600662482975),(1018,109412029935226482185691215),(1019,3449191),(1021,436892599731879950),(1022,8892344073305158189212),(1027,3383659),(1028,3416427),(1029,3481963),(1031,15503909071),(1034,62129588273200),(1035,62129588469840),(1036,1058472916428152946),(1037,119859249930267),(1038,128658296430691),(1039,3416435),(1040,3449203),(1043,36272091640008665385730100),(1044,10469777501),(1048,1414180314733232157),(1049,481935193209544730),(1051,66528171753532),(1052,1058472919313989746),(1055,114860719424482289627127837),(1057,6774587278111916776881606179225670),(1067,3579078225698459222047),(1069,8670987648570161209459),(1072,963870386419859479),(1078,129206509101195),(1085,53332488618016),(1087,4243233054552609906714),(1088,55616380669045303061651592),(1089,1396198901371297830),(1094,616562451916671906465533198450),(1102,17594266599438),(1104,1121525515335147634),(1105,569514684466311517818929283094),(1114,7896044216647773003834),(1128,517973337956999210),(1134,6368825186185023938097789209231366),(1136,8043744286519219970071),(1140,123155503128607),(1141,1049465722005741770),(1150,517972787932479526),(1153,9150593986729276547159),(1154,12322934001327489499206),(1155,71335294367430789385797746),(1157,11142342353119804121105),(1160,886440332763668364233016238127),(1161,195611150781955346336275677201),(1163,1058473471284658290),(1164,13577312604388730871887),(1165,113643491678320666228826199),(1167,279803768724178316658479456278),(1169,481918149437284378),(1171,544999334170386520),(1173,108207753172554966517997666),(1176,3099395317540793450536),(1178,3481959),(1179,544988887132012576),(1183,14430101639),(1184,75264524642109967228846195),(1188,11142297321521979711530),(1190,62129588420650),(1192,13892698183),(1193,123705662603297),(1195,11142315338119512449038),(1196,842271545871089778),(1198,129206508986507),(1200,986399382491603083),(1202,355810211233259546),(1206,3481935),(1207,481935743771099215),(1208,3449143),(1209,13872496542763753201720),(1213,3416379),(1215,62129386946608),(1217,3481903),(1219,120407194820742),(1220,1121530463741853896),(1222,3449175),(1228,9150593984536427307062),(1230,3416445),(1231,213310893555784),(1233,1302574),(1236,481918149437308975),(1237,1062978720179241074),(1239,136905372786861),(1240,3416411),(1241,413),(1242,1053968764427460658),(1243,14020043469356679004211),(1247,1017933926604423282),(1252,13208413754460270542886),(1253,8633787858466026315806),(1254,1630414673122517034),(1259,1117016966630621298),(1260,11585037195888474431514),(1261,120410080493651),(1262,132506721845357),(1265,2176963526168177623071),(1270,1918659564040838266886),(1271,32340684347767820887670790),(1272,569517102945257196904988704902),(1274,11142315338119445266446),(1275,1666398390298755122),(1276,3984911084076289835034),(1277,129207784136843),(1278,517972787932512298),(1281,990912327095312498),(1282,109411956121219791879364655),(1283,53332488683552),(1287,62129588371516),(1288,12483526717),(1292,9150643533480191475826),(1296,1121528813870293106),(1299,123709890977992),(1301,932353976664580118),(1303,120410952876146),(1305,124259646742642),(1306,15570215027),(1307,931039717331005828323848421448),(1308,124259109585010),(1309,13288718414),(1311,1121520566459342962),(1313,1121528813870358643),(1314,1531950),(1315,9187537021627811831922),(1316,7933045821426375999626),(1318,15101288648),(1319,1302582),(1320,129207314800838),(1331,1099007517198532722),(1333,123705595469969),(1336,1630365194696540234),(1339,136905372786864),(1341,62678270173213),(1346,1558298803491651610),(1347,32039412254177976394006534),(1348,1585320400987529296),(1350,8486430115495793778730),(1351,279803768576604364068803043350),(1352,981902930159935603),(1354,12987052816778052313120),(1358,1414162721943052317),(1359,12617969311018801094687),(1361,1035948325181448397),(1362,129206173646947),(1367,1058459725509836934),(1368,1053968764359983142),(1369,14430126215),(1372,508960090381549647),(1377,1035945575932575944),(1379,86441553801710807428620317),(1380,416),(1382,13208413754460270772294),(1383,508960090113040416),(1384,10551893420373096783894),(1385,136904701657257),(1386,1121523315976364201),(1387,1121520564311597170),(1388,71032952232058840738758770),(1391,136905574195431),(1392,94904624852840169098043423),(1394,1017933926738862194),(1398,891425031574052344718489616454),(1399,4543799557154074705592787447980093),(1400,27506272503543844001349638),(1401,1121520564580032626),(1402,1058466323049701515),(1403,11437373169657520209951),(1404,225331384349017657608155389958),(1409,136905372827879),(1411,118211795427475),(1412,136904768725107),(1413,1053962173465329862),(1417,123623216985036756824997898),(1419,26297235985448724523532298),(1427,10551803340134145040398),(1432,136905372278929),(1437,428),(1438,1080993118353596618),(1440,1080993118353457354),(1441,14428987415),(1442,12618009843415447429145),(1443,1099002568590942322),(1444,1666466567536140370),(1445,297137346941367964621597106216),(1447,11142887295272188502030),(1448,13577312603838975057999),(1449,30830486416546749686562822),(1451,12322934001327489499150),(1453,1558295504352436253),(1457,34457559077345613054541842),(1461,8338910223695174844530),(1462,132503232192657),(1463,1080977166776893528),(1464,14020070494803673833564),(1466,1058470170803527819),(1473,127008022667399),(1475,1017933924591100018),(1481,124255217016946),(1483,1085496717980950733),(1484,28110587807869520008265734),(1485,986406530055225478),(1487,198465338834984),(1495,118207768879242),(1498,1121528813870276723),(1499,134704335847539),(1501,1657386792259428429),(1503,132502963200105),(1504,132506856513737),(1506,1612416773058781222),(1508,121510733349021),(1509,127008022716551),(1513,127008023060630),(1515,3357573164031870754841),(1516,1058466323184050376),(1517,132506923630797),(1518,1058473471284396146),(1519,1085496717980852429),(1522,1121523315976560841),(1526,136905372541043),(1528,517976086736068650),(1529,544988887400505424),(1533,111834272426527470155358258),(1534,1612416766616059942),(1535,13208990287230585585702),(1541,63779392602162),(1542,130306826453197),(1546,1711431637256331309),(1551,67707483562114764608946209),(1553,986399382491603098),(1554,1666395090622799925),(1557,8080637785666051260531),(1558,129207784562827),(1559,127007486197961),(1561,13208413748962376736809),(1562,10551929453568162258958),(1566,2434178864865948489930935166894132),(1570,15054128484548048707616),(1571,1017931725836279922),(1572,129206509478030),(1573,132506856521931),(1574,129206509478086),(1576,1121528814071611596),(1577,9187537018878160076914),(1578,3800385095994014294027),(1589,136904701190297),(1590,113812741644303),(1591,9187564044872695849074),(1595,13577731441903123890273),(1598,12987016787981637378080),(1599,8634112154473709068347),(1600,116009685147786),(1602,108207494967663784778072111),(1603,10551893411576601034759),(1605,1842004685268148230),(1606,1824007878944710662),(1608,15101132957),(1611,120960977551507),(1614,963886882651021427),(1615,11585037213481465929757),(1617,1040448076048335047),(1623,1085496166949920910),(1624,85214298890262),(1628,136905372336297),(1629,8855495628300300992587),(1630,53332421509152),(1636,6789122481387425939603),(1638,127007485845639),(1639,131957301944492),(1641,4169428061659701960721),(1645,1666447868322136114),(1646,31131758528153741401669642),(1647,17594266632214),(1648,57181517660198),(1650,7563957791726800871560),(1651,12987016787981905887309),(1652,11437499272096421175334),(1653,127008023109782),(1659,1121528813870399654),(1660,1414162722278776874),(1664,136905372827849),(1665,129207784546474),(1666,927828394320977935),(1667,12322888959833724805134),(1668,113260301246479),(1670,12765628834750780792858),(1671,119853277708320),(1672,123155906691105),(1675,1085496717980688557),(1676,164378196393990),(1678,113813010768017),(1681,48384350765078),(1682,211686776753012753),(1683,127008760971335),(1685,7600878300365559554063),(1687,14905478146905801613352),(1688,224308023312483),(1692,8634112154473641828406),(1696,130304208887976),(1698,1058466873409249419),(1699,1843233),(1701,13577348635934797389872),(1703,1085466478122467473),(1705,1049465722005807314),(1708,990912328639144093),(1710,13355929156955920621615),(1714,136351656902713),(1717,1121524415823773900),(1719,129207314800782),(1720,58830449360938),(1722,8855364996965891448886),(1723,123709756276893),(1725,123155906789409),(1727,108203104088588605979025455),(1728,108202698242195238399959087),(1735,1080993118353195178),(1737,128103306305670),(1738,463901001410535438),(1740,1116992770998689846),(1741,891425031574052344718489354278),(1744,13577884581332817403951),(1745,103367622207080622914215958),(1748,11437499272096421175318),(1750,86445796845599329597259807),(1751,12765664862997775466522),(1753,14430126103),(1755,1040451924674601102),(1756,136904768757875),(1757,7896044219949998620695),(1758,131955220553809),(1760,100949106358957323512569887),(1761,11437373169657520111647),(1764,11437373171306787553299),(1766,72544220164525770350887084),(1767,4543799557155107736773363735101585),(1768,131951059410991),(1770,13355951674954057474095),(1771,113812742332561),(1774,1121528812594897041),(1775,222657614946376),(1776,1080993118353178669),(1777,224306882388040),(1778,1058470171944239243),(1782,1842038771873669164),(1784,111829881547431942942285874),(1786,13893156879),(1787,127007485730951),(1790,12987016787981838319633),(1797,1751932692720738310),(1800,15100747921),(1802,1751930493697449994),(1803,1121523314298642585),(1805,11437526291494759424041),(1806,6288294709540321106910483858055195),(1808,432),(1809,299598718729367594470465421318),(1812,1823983689688825871),(1817,1837521980254511180),(1818,7416419864085382987921),(1820,1010267275345448851108805279782),(1823,15100780689),(1828,108202661326189092844003375),(1829,1058458625931436205),(1836,420),(1838,16174678121),(1842,3506289),(1844,136905372786872),(1845,26391433527334),(1847,1121498023584923801),(1848,2434154103344120398951144307089448),(1849,123709823361177),(1859,136901345615989),(1860,7859141725703172726934),(1862,12765561280206010277919),(1863,1121528813870047385),(1866,12322780866295170981919),(1869,83569393541151),(1870,508965588275159088),(1871,544988887333396512),(1875,463919145969901590),(1879,13577812506696349450319),(1884,1499182),(1887,100949475365906288218857486),(1890,11142761248908380553254),(1893,126458200178759),(1894,15100797085),(1895,1062978718434410635),(1900,12618009843414642122777),(1907,123147517157401),(1909,981897974974750798),(1910,12618036865563303231567),(1912,1058470170803470504),(1917,517963990832963606),(1919,424),(1923,1053962166820683855),(1924,8670938105125499658439),(1927,1612345298024603689),(1929,91277847448039477437923375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104444813d1345 0xda4001803500ca 0x21dc1148e8880cb 0x4f651c831d1062) (w 0x1722032c06511a5 0x51c50c84ed01a6 0x49c032803f05e2 0xc02088891346)) (q (w 0x4fa032c03506d2 0x4fe710864d0f0a 0x1b54125860317b9 0x122a09fc5dd027e) (w 0x177421c8bdd0506 0xd7c1d4828082a3 0x444278415d82f6 0x29ec09e88771432))) (q (q (w 0x5dc0a88147118e 0xe2c6b2812d02f6 0x14fc38d87cd027e 0x234c4648e211676) (w 0xb6c10685dd1162 0x9c02088891346 0xd41b4800300ca 0x13b406985cc8083)) (q (w 0xfc17881471432 0x19410680270082 0xd60018369006a 0x10672c88210275) (w 0x230a032c0851161 0x144c46788c9120a 0x180459d87bb07ea 0x12a432282f5087a)))) (q (q (q (w 0x34e0018d8f0ce2 0x74424089fb0015 0x17ec4a0802d1486 0x34c30b8cf707d2) (w 0x2a016c003006a 0x325c4fd848d09ca 0x115c42d81e7167a 0xb6001802d172e)) (q (w 0x152c34c817f13b5 0x34e72c8821064e 0x1aac2628d530db9 0x36a434a86990716) (w 0x38843c285d3064e 0x22c2096ce591042 0x1174325829501a6 0xa5432180d28277))) (q (q (w 0xadc32540d38ba6 0x1b6a09ec00f08ba 0x1a543558c6b1cde 0x22c403283270e6a) (w 0x19c42e9813b1346 0xc01682fb118a 0x19601a8e591042 0x146c58b85851571)) (q (w 0x230c5ab89050116 0x13fc26888c9119e 0x22c419386950d32 0x11d415b864b087a) (w 0x208403283e3027a 0x174c59d8e590f76 0xb417d88c50ce2 0x1961b48003006a))))) (q (q (q (q (w 0x18f45da8a430ad1 0xd458180648117 0xd4032808b0006 0x22c2032c02d0006) (w 0x115c016864b01a6 0x121434c408b80ca 0x30342628e591042 0x19401685d30116)) (q (w 0x1964d18464805b 0x23ac36e408b86ba 0x174c03680410d56 0x10f45a2864510c6) (w 0x22e445b81b9099a 0xb459d87cd0116 0xc40788c50ce2 0x11e44644041806a))) (q (q (w 0x13146d9812c8117 0x208419385d30d32 0xb404540d39cb2 0xb403240418082) (w 0x2322020c0411162 0xd7446288890106 0x4ee4078002825b 0x4c44d1802d0259)) (q (w 0x2fa020c041091e 0x222446480bf8af2 0x19603288b0825b 0x10601680410116) (w 0xc44482d30361 0x1c8400541319162 0x21944368ccd014e 0xae443b813d90a2)))) (q (q (q (w 0x231c68788311bfa 0x38843f1871b119e 0x4c445883271366 0x231a09fc0031192) (w 0x1e14410811908c2 0xc9c16d8e211cb2 0x18c409f81479162 0x22c09fc0030bca)) (q (w 0x17943188041028e 0x39ba016c02d0006 0x14c2020ce6918d6 0xe8c2a7415f976a) (w 0x185c05b8e690492 0xb401a800306d2 0x1140d38876805b 0x23241de83270632))) (q (q (w 0x117427a800b1162 0x203c462800f0006 0x268c08040b78006 0x2dc458813b118a) (w 0x2cc4c383a6816f 0x76c41088890d32 0xc9c26b85d31cb2 0x22c440788c50167)) (q (w 0x26bc00180b7027e 0x2de0168003006a 0x1ec43d384270ed1 0x1d0404480ea8203) (w 0x4ee59d87bb1c42 0x231434c853d07b9 0x68c2b68473098a 0x3514080813b1112)))))) (q (q (q (q (q (w 0x1eec41085730b0a 0x396443d88770a02 0x36f43108acf1676 0x18c446488cf1186) (w 0x22c419385550bca 0x2dc04580b70006 0xb40018035135e 0xa6014800a816f)) (q (w 0x2cc4d184f51af6 0x3c05b82db1162 0x378a059c00308ba 0x9cc12d80590ebe) (w 0x26c57b83ff07ee 0x1cd4444805d02b2 0xc9c46482db1346 0x38843c289b3106a))) (q (q (w 0x2ec1d883fa8203 0x4cc4f1809b15ee 0x1e1419388891a12 0x9f44bf413f9c42) (w 0x210a02cc05904f2 0x147c12686131776 0x2bc2e28371078e 0x2ae429e854100b2)) (q (w 0x38843c288351026 0x1f8c5448b3b0f76 0x143c64e40599366 0x1642b9856d037e) (w 0x1b2431881c50346 0x83401682bd048e 0x230c4648555004e 0x22c409f81ed064e)))) (q (q (q (w 0xd405b82db0166 0x38ca02cc0030bca 0x2dbc0c287110cba 0x21dc1ca868f0de2) (w 0x46402c8a111052 0x1e1438d8a890202 0x26cc71087e3106a 0x233c4618dbd064e)) (q (w 0x17941b488b11192 0x2dc16d80350d92 0xd44d780b30006 0x2da016c02d0006) (w 0x18c40a3802d00ca 0xb405b80030bca 0x7fc1f184f4805b 0xbcc2b785cd015a))) (q (q (w 0x3b34021405988ba 0x203c46288b10262 0xda4001802d00b2 0x1ea2021c02d1a8e) (w 0x231409f813307aa 0x37454e88770802 0x1d043c2871b0f76 0x22241938e211676)) (q (w 0x179445888cf1186 0x10e021802d0006 0x34c5e58de50015 0x187451340598f5e) (w 0x1a542628a350ada 0x1c3c3f885d70d32 0xa5402c88c50232 0xed4347818502fe))))) (q (q (q (q (w 0x8b45088877072a 0xc2f2863106d2 0x1e144588327005a 0x39644108e210e36) (w 0x1c6c4d1840b006a 0xb445883271c42 0x185c6dc40438086 0x10c01a800300b3)) (q (w 0x351c0164043805a 0x2c242e6402d8086 0x73442840438c2e 0x231c07783810986) (w 0x314a032c8c9119e 0xfca057c3550212 0x15c1ad888d0906 0x13ac274800b0792))) (q (q (w 0x17745f2851304be 0x10cc11a88c48167 0x230c6de80ef118e 0xa1c09888b11192) (w 0xda4001802d1112 0x222414381310996 0x4f205bc003005a 0x343c43b84c30572)) (q (w 0x233c4638a7b197a 0x232445885dd0a26 0x34e05b802d0006 0x82a06ec9a3016d) (w 0x351411488391902 0x21940d183f50666 0x21dc29e88430ae6 0x32f419c8a89004a)))) (q (q (q (w 0x1884567812b005e 0x233c4618dbd0116 0x26cc3f185dd0c62 0x23144648b3b0f76) (w 0x2dc06980dd024e 0x2de1b48003005a 0x222411b828703f5 0x153c4d185d11c22)) (q (w 0x115c1f9861d06fe 0xbc42898ad318a6 0xd42ee80b7007e 0x2de01683690006) (w 0x241ad820f07e5 0x37633884a881a7 0xd04278824707e2 0x2cc06986a116d6))) (q (q (w 0x2ce2ee851317ca 0x20e440c82650015 0x5b420383f503ce 0x8342ee82f109ba) (w 0xa1c46187351a22 0x2cc71087851112 0xda4001802d004e 0x3be01a80b705b6)) (q (w 0x2a1455c853d15e1 0x206c2bc8e8d190e 0x1d043ec80ef118e 0x23244678e211676) (w 0x2cc46188b105b6 0xda401a80b7004e 0xb40018889050e 0x268c0f740ef9346))))))) (q (q (q (q (q (q (w 0x2dc10680ef007e 0x79a077c003005a 0x372080c463036a 0xfcc30e84f30486) (w 0xbc4080849708ae 0x91c6e640dd8bba 0x2dac278834107e2 0x5d2080c5dd0d42)) (q (w 0x177408080070012 0x40406e83e28203 0x2dc01380b301de 0xb41b48003006a) (w 0xc01a802d002e 0x10f40d385708007 0x20740228a7110ee 0xb646483bd119a))) (q (q (w 0xc9c5cd800b119e 0x2b24404893f1162 0xb201ac00f0006 0x2c467881d19b6) (w 0xc9c0078ac91012 0x1c2a016ce591042 0x2bdc70586b504e6 0x31fc03187a90136)) (q (w 0xda41de88cd103a 0x202471087850e82 0xb2022c3271592 0x23144588045001a) (w 0xba006c003006a 0x2334329813b01c2 0x232446788c31112 0x26cc40987e31196)))) (q (q (q (w 0xc00688b1005b 0x23341518bfa801b 0x208446588cf1036 0x3419380031cb2) (w 0x2bda006c8891162 0x38843c2809b02a6 0x1ad4444832705b6 0x2b2440486ad00c6)) (q (w 0x396441085d50d2a 0x22c439a8159064e 0xc00688cd1196 0x1cf4658400d9346) (w 0x13141c185910ad6 0x2a7434c843d10ee 0xef4466881d14e2 0x2084710871b119e))) (q (q (w 0xc56488091cb2 0xd64588327001a 0x1aac4628a911311 0x207400086951be2) (w 0x232c44488c7119a 0x268c0018e591042 0x1164588327006a 0x30cc35883f91261)) (q (w 0x13fc37088d3159a 0x1aac32b8655098a 0x31fc7838bfb0d32 0x233c46188cd103a) (w 0xc9c3fb83691196 0xd40018e591042 0x27b201ac0451162 0x17b4268827704b2))))) (q (q (q (q (w 0x168c34c86b511fa 0x207463f8ecb00c6 0xda446588c3119a 0xc9c56488090fee) (w 0x32022ce591042 0x3572006c0351a8e 0x20746428f130cee 0xda446588cf119a)) (q (w 0x1fdc710876f1162 0xc56488091cb2 0x4c08d400d801a 0x4cc61a87a9031e) (w 0x10c46f140138136 0x31f4017808901d6 0x232440788c31232 0x1d044d988130fc6))) (q (q (w 0x233c59d87bb1c42 0x203c20088c2806b 0x4c43b88c5006a 0x23344448653153a) (w 0x1d0400685e5119e 0x1eec710871b0f0a 0xc45883271676 0x349c02e40139346)) (q (w 0x404d86c90496 0x1e1416d85e31112 0x22c400680031c42 0x268c0098d470026) (w 0x233400e8888801b 0xc00688b1119e 0x2144261802a8027 0xc0c1134035919e)))) (q (q (q (w 0x230c0be812b18fa 0xd400288c51a3a 0x26cc40987e31192 0x388438d87170026) (w 0xc9c4d483cb0646 0x233c3298639087a 0x23345648809053e 0x17600680031162)) (q (w 0x1564262856b118d 0x5fc5b889f70ae6 0x3b3402e4089887a 0x34710871b0e2e) (w 0x22c419380130006 0x3b643a5822280bb 0x9ec5a582410137 0x31dc74e84411512))) (q (q (w 0x194c16d88c31b7a 0x347401a80c5119e 0x26cc40987e3006a 0x10f40f68b3b0f9a) (w 0x2cc2e888c88167 0x194c1e586390112 0x21fc4d481c70646 0x23340098327053e)) (q (w 0x26cc41a88b1119e 0x2b244048e591042 0x1741068003001a 0x281c28186ba801b) (w 0x246c46440138df2 0x18e421e849e80bb 0x18143298817040e 0x1dbc40988cb11a6)))))) (q (q (q (q (q (w 0x202472c87f71c42 0x233414f88cf1592 0x13f445880031366 0x179427b88d28113) (w 0x202446788cd0112 0x26cc5648813106a 0xc458800d09fa 0x20e08280828113)) (q (w 0x4cc3d4829b00c9 0x7b40168083118a 0x233c00688b106d2 0x232c2ef88c9119a) (w 0xef40018e210e82 0x22c41698064805b 0xecc02f4065805a 0x12429e8411012e))) (q (q (w 0x30d41ac817f0316 0x203c46281330f52 0x1b24458800d00ca 0x232446688cf0112) (w 0x1d044d987e3005a 0xb60018e210f0a 0x4ec2c184310f4d 0x2b3c0178b510256)) (q (w 0x233c458802d1186 0x204c3f188c9119a 0xb61de80031366 0x18241e383cb0ee1) (w 0x16ec40b8815141e 0x31c688402f8b7e 0xbc3f683f51d96 0x233c45881ed0432)))) (q (q (q (w 0x9c16d88c9119a 0xef44658003005a 0x164c2708516805f 0x196054805f8d7a) (w 0x1294413853d0829 0x131c21e8443078e 0x3a345428a0f0df2 0x194463881b0af2)) (q (w 0x224364800d039a 0x21dc59d87d905b6 0x22c44d9883503aa 0xbc4678003119a) (w 0x7b468888c91d36 0xf2c3094065805a 0x16ec29e8a0f078e 0x16145a5409785b6))) (q (q (w 0x9ec04b87ed0b32 0x36f474e8b511512 0x1b2445880651186 0x232446688cf0112) (w 0x26cc40987e305b6 0xbc2f28003005a 0x2094009402d877a 0xc0412087511bbe)) (q (w 0x141c0608cf90606 0x38844a688130e36 0x1b2400688cb1366 0x233c32988c90112) (w 0x2334458802d053e 0x108c086402f8006 0x4c2bc8ddf118e 0x1e8443b843d104a))))) (q (q (q (q (w 0x75467c86390fe2 0x1c6c40488890bb2 0x2b2400e894d106a 0xa7c32989b31c42) (w 0x22c4006802f0bca 0x233446780890d92 0x4e01688c90006 0x27b412084030135)) (q (w 0x372402683030602 0xb6c12a876b0a0e 0x2cec3e68e210f0a 0x339c27f8826805f) (w 0x3b6436c8ddf0df2 0x1d2c1118541168a 0x31401785d90fe2 0xd40ea8cf90c72))) (q (q (w 0x20d438d87cd1012 0x744a687e31026 0x26cc7108b3b1592 0xb414f801305b6) (w 0x233c46688c90ca6 0x1b2400188b1001a 0x17c6db40138112 0xb61be8700803b)) (q (w 0x21dc19a83b9118d 0x233446788b1001a 0x1c6c3a089b3106a 0xc59d87d91c42) (w 0x4c1de8383001b 0x231c2c885c8805f 0x22c4444800d17ae 0xbc4d188650026)))) (q (q (q (w 0x1d9a017c29d001b 0x10b425e807d030e 0xc942c489570cfa 0xac42889230de2) (w 0x284438b88771ba2 0xbc0098ecd1a3a 0x1dbc4d988351026 0x18e421e8e210e36)) (q (w 0x233432988b1053e 0x345648809119e 0x73c6d0402b8006 0x4c466802b1186) (w 0x344d98813005e 0x351c009400d8006 0x13b42b6400d801a 0x333400789870016))) (q (q (w 0x1a240108dd68027 0x3b340aa88768043 0xae710878519d2 0x8ac010c0a70041) (w 0x2e7c30a4005800a 0x234c35689b4805f 0xc4588327006b 0x196193830e80bf)) (q (w 0x1e8c66f818b09a9 0x117c120812317ae 0x13140328f0f0e7e 0x1acc35a80630d32) (w 0x26d4465881d1112 0x38843c28741119a 0x1b2456488090fee 0x268c72c8821064e)))))))) (q (q (q (q (q (q (q (w 0x17c00188b100c7 0x26a43728d5c80bf 0x202446689b5103a 0x22c4032c3271592) (w 0x17e001805f00fb 0x268c688826d0089 0x17c16d8027001a 0x22c403288b10006)) (q (w 0x351c03140458006 0x1144588327006a 0xc03e40358006 0x2ff46254035806a) (w 0x11625184a107ea 0x26fc43b825d18a1 0x1ea446385ab02fe 0x231404288570266))) (q (q (w 0x232444480010106 0xd42ef800d06d2 0x22c40018e210e82 0x22c41f0821a80bf) (w 0xd40008003001a 0x268c02fc05f1112 0x360404882cc80c7 0x372402288c318aa)) (q (w 0xda40828195118a 0x1e144d988350bbe 0x2b244048e590fee 0x33e412a876f1e26) (w 0x1dac03d8e210e36 0x232c45888cd053e 0xd400680630006 0x21dc002885080cb)))) (q (q (q (w 0x70464f80cd1186 0x232403288c7197a 0xbf402f871b001a 0x22c446688cb1e26) (w 0xc710876f00c6 0x28443e88922800b 0x23340028ecd00ca 0x17c03188b10006)) (q (w 0x17e5518c50800b 0x167429384030129 0x248c4d4804906d6 0x37241c780cb0192) (w 0x189c29f8cf90ed6 0xa7c7898255017a 0x427e88d31112 0x388438d87850ede))) (q (q (w 0x233416d8b3b0f9a 0x232c45880050006 0x3c46ee40639192 0x1a743da8249118e) (w 0x3b2c75385bb0b7e 0x9b40998cb91186 0x344439a8889026e 0x233416d80270bbe)) (q (w 0xc4d188c91196 0x18c00688b1000a 0x1145464063806a 0x95472c87f706d2) (w 0x196465876b00f6 0x24413d819513d9 0x844618c551b02 0x3724064885100ca))))) (q (q (q (q (w 0x95467c876b05fa 0x232c031829f1e26 0x20d401a800d1162 0x1c6c3c2876f1366) (w 0x202472c87f71c42 0xb6c013820d1592 0x860028003119a 0x160108d470009)) (q (w 0x28da010c0f100bd 0x7a449b86cf085a 0x1c4c402830b1186 0xc9c3568e1b182a) (w 0x142f2800d0ce6 0x26cc41a882b0fc6 0x1c6c14f8cf90f0a 0x4a01ac8b11c42))) (q (q (w 0x7a42268d0f0ae6 0x9344414063800a 0x23143898ded145e 0x20d42aa8113032a) (w 0x33e456488090f0a 0xc2c710871b053e 0x3432032c9b30fc6 0x14fc4b78b6301f6)) (q (w 0x231c68785790a8e 0x230c0958a9500ca 0x26cc3f1803500c6 0xd64588b3b0fb2) (w 0xc9c6b283830e2d 0x22c400183690056 0x4a015c0011112 0x284449187d1144e)))) (q (q (q (w 0x145e088b10586 0x9fa009c00d0006 0x230c52688c71d9a 0x23245e0802b0026) (w 0x22c444488d3006a 0x388438d8001000a 0x13f4001800d119a 0x1ba40678bf2806b)) (q (w 0x1d2c31c8b4f0446 0x27b412080510092 0x26a470d8119182a 0x27dc3f4824f01f6) (w 0x443f83270d5a 0x1e143b789b3106a 0x2b244048e591042 0x13f4466829f19f2))) (q (q (w 0x22c40018e210e36 0xb6c46988c90a7e 0x9ec7354049806a 0x18e1c7824d0daa) (w 0x1d1c3aa842f0e9d 0x109429340658e86 0x1adc12087a5026a 0x1bbc32d865911ba)) (q (w 0x27640d2818717e6 0x26cc41a83cd0b0e 0x1c6c67c8b3b0f9a 0xa7c29f80631c42) (w 0xe44016818880fb 0x2cec3e68e210f0a 0x1c4c6988d70805b 0x68c2b78195087a)))))) (q (q (q (q (q (w 0x74c5f988c70ae6 0x21dc016822304d6 0x124031806500fa 0x142f288c90a7e) (w 0x20243b789b3106a 0x222401a82db1592 0xa7c67c88d30002 0x388438d84fd119a)) (q (w 0xb2024c8b10006 0xe0c432802d8a8a 0x230c52688c704fe 0x1245e0802b0026) (w 0x22c4466888911a6 0x388438d8001000a 0xd416d8003001a 0xc34344400189fa))) (q (q (w 0x3400280010c2e 0x35743288b028027 0x202400984df0ba6 0xda445888cd1592) (w 0x40028003001a 0xec42b88c48003 0xe45888c71036 0x2322002c001113d)) (q (w 0x3041db400d8006 0xae75c80048027 0xd600283df08cd 0xaa024c001149d) (w 0x34444406387c6 0xac2f084d700cb 0x1961c3806480fb 0x43c463407d80fa)))) (q (q (q (w 0x18c45888891192 0x29442fa8b088107 0x85401584d7015a 0x21603e803500c6) (w 0x216042808300f9 0x2b5c0698aaf1de1 0x2142ee8ad517ca 0x18c10a802b00fa)) (q (w 0x38fc43b407d806a 0x26c441f808590a2 0x2b2441a871b0102 0x231c4d98e210576) (w 0x135c458802b1112 0x22603e802b0bc2 0x2040424091870e 0x22c401582bb14f6))) (q (q (w 0x22403e8889118e 0xa9446340858122 0x98c0de40899112 0x1f403182150112) (w 0x11740474089810a 0xfa047c063042a 0x1f4042808f0112 0x27c462683f280fb)) (q (w 0x22040888e890072 0x8544ae800b0272 0x34446bd8027041a 0xa201cc7350742) (w 0xe46bd8215001e 0xb6a014c03500c6 0xa4042c8c7025a 0xb44005408980fa))))) (q (q (q (q (w 0x177456a8be501a6 0xac01c80290112 0x9c01a8063042a 0xa603e8d4700fa) (w 0x232c466846d17e1 0x1f6467802b0052 0x2260078b870015 0xb2a047c5df042a)) (q (w 0x445888cd1036 0x23e04780918056 0xb8c71483030481 0x18a04accdd13ea) (w 0x1f4047c029011e 0x2f2464b407d9112 0x75431c8877087a 0x50c007801b0ca6))) (q (q (w 0x18c2f1808317ca 0x233446788b100fa 0x267440488c908da 0xd401580291592) (w 0x3c101800a8037 0x18c10a801b0122 0xa423688cd119e 0x1bc651401b8056)) (q (w 0x6c444406f8946 0x28443b688768037 0x11b448588511c7e 0xac710876f1162) (w 0x222400d8029119e 0xa7c5f888ce8037 0xac01488b1119a 0x78c06a84a080fb)))) (q (q (q (w 0x4e408881a71102 0x8540078bc90016 0x1cd41d08d11041a 0x216042801a8107) (w 0x21404189cd119d 0x202403e88cb17ca 0x18cc01a85e31592 0xa4466829f00c6)) (q (w 0x1f600d88b10056 0x112c0ef84cf0129 0x233c4648a850af2 0x2b84491834d0796) (w 0x1dbc04488c70326 0x2b24710897b1362 0xb6c10a85df1196 0x67a041c8cd053e))) (q (q (w 0x70a042c735001e 0x2e4c03a85f9059e 0xe246e78e3507e6 0xcf409c81111d12) (w 0x344410680290016 0x6c04287350742 0x2260318035042a 0x22404e837900dd)) (q (w 0x6c39a83a11a22 0x27e2044c063006a 0x233c14f865300e2 0x231c0c980890786) (w 0x233403e8083010a 0xa410a802b1162 0x351c031801b0c66 0x3200dc8890036))))))) (q (q (q (q (q (q (w 0xa62f0802b09ae 0x1a1c03d82fd05c9 0x207446886511256 0x1fdc710876f1196) (w 0x22c4466829f1cb2 0x3401580290036 0x39ac17e8688801b 0x33dc125802b08da)) (q (w 0xfa401a86170bc6 0xa601a801b001a 0x22e46dd88b501fd 0xa344634071918a) (w 0x18c0148e8f00e2 0xd400d800d101e 0x82014c065001b 0xa404885df029e))) (q (q (w 0xd4031801b001a 0x1af41898c508043 0x2c19e84ed0d4e 0x18c0488215001e) (w 0xd400d8021090e 0x1282006c00d0056 0x3444440219896 0xa65f68a4c801b)) (q (w 0x2fb464883d9023d 0xd400d800d0052 0x3400b808f001b 0x36444801b006a) (w 0x194421e8d011585 0x38a014c8d113fa 0xa7c014837918de 0x9c4658039119a)))) (q (q (q (w 0x344459887350742 0x1cd445883a11cd2 0xd400d802b00c6 0x1240068d47001a) (w 0x4741fa852e801b 0x222426582f70476 0x36f40068d091186 0x3401588cf1192)) (q (w 0xa665e88a48037 0x230a00dc0490035 0x340158d0502ca 0x6e00d8e3f0073) (w 0x22246848b2710ed 0x1c6400d800d1162 0x222200dc02b1676 0x1c6400688b103ba))) (q (q (w 0x6a031c02b1676 0xbda002c00507be 0x230c44488c91b7a 0x232c1fe802b001a) (w 0x3400282db1186 0x6e002820d0ba2 0x231c0bf843d1855 0x34243cf869f16ae)) (q (w 0x230c01388891192 0x1dda032c8b1001a 0x1c60d983890ba6 0xc6c124805b0229) (w 0xa547678669199e 0x1c412582611d8a 0x116c0b988c7099a 0x9c1068e8907e6))))) (q (q (q (q (w 0x3bfc4c1802b0742 0x3416d8e591042 0x6c000889f1c2e 0x35ec0358735006a) (w 0x19202dc039000a 0xac005805b023a 0x2cec38c8eff12da 0x332202dc005119e)) (q (w 0x35ec106805b0272 0xd4000889f0742 0xd1a02dc0050e6a 0x50401883890736) (w 0x227c106800704ce 0x36c30040658002 0x16c46685e3053e 0x260c70b8065083a))) (q (q (w 0xe400d80271dfe 0xe8400688b11af6 0x4002889f0e6a 0x7aa02dc02b006a) (w 0x35041248907055e 0x17744508d0315aa 0x227c106800d03e6 0x180c75740658002)) (q (w 0x204c762824b0bfe 0x230c40688070ede 0x22c4466829f001a 0x2e1c0b9800a80d7) (w 0x375450285d3118e 0x227c013841d00d6 0x35ec00688c30002 0x1ae00288cd1162)))) (q (q (q (w 0x1ac0a0803102f5 0xde41f9807500ca 0xe84015805b1c2e 0x227c10687351af6) (w 0xd4467801b0002 0x8342e88039000a 0x602002c049000a 0x6e1d081070876)) (q (w 0x38cc3d3841f1dd9 0x23146838b13095a 0x25b43e6818f0036 0x25943fd811d0e82) (w 0x16dc7108eff1676 0x232468488cb000a 0x445888c3113e 0x3424019401b801a))) (q (q (w 0xac00d8383001a 0x1524622401b88ce 0x1f9c090818f1916 0x2cec26589650ff6) (w 0x342446488c31162 0xac00d8865001a 0x14006804a8067 0x474298806309ce)) (q (w 0x340158467006e 0x346d640338066 0xcc4628b3b0e32 0x6e444801b0056) (w 0x2594001817f03a1 0x232400688c3000a 0x5c233801b0056 0x16400d8467000a)))))) (q (q (q (q (q (w 0x5c233801b000a 0x2224002801b08ce 0xb6c05f88c68007 0x2efc2f6401b9192) (w 0x2d3c2ea8d5d05fa 0xce4588005119a 0x119c24b8bed12c1 0x10f4019801b000a)) (q (w 0x35ec4658dc107fa 0x202459d87bb0bc2 0x1dbc77f89351592 0x230c04982db1c42) (w 0x1744006802b0006 0x6e4448003041a 0xc44f8e8f0e69 0x119c002801b0002))) (q (q (w 0x119c001820d0086 0x2f6a00dc0050036 0xae3428c530172 0x39c4b080310185) (w 0x111417e88c719ca 0x10f401588cd169e 0x24d475c80931b82 0x388477f876f12da)) (q (w 0x230c16d88cb07fa 0x1d41f688b1001a 0x174439a83a1024a 0x444f820d016a) (w 0xc08180050036 0xa4c124400d88ce 0x2222015c39d022e 0x174439a802b001a)))) (q (q (q (w 0x83444f81030036 0x1400084670006 0x368c43240018092 0xeac0004003918e) (w 0x233c6a588d2800b 0x6e19b8000801b 0x2015c3d10001 0xad40004031855a)) (q (w 0xd64ac80008067 0x201bc1bb0001 0xf040004039835a 0x12600282a68087) (w 0x2025c0050661 0x2914000405987ae 0x18e1ed800080b7 0x2032c3bf0001))) (q (q (w 0xf4c000406b867e 0x1d6579800080e3 0x203ecd590001 0x280c000408395ea) (w 0x2267258000810b 0x2047c0050339 0x6bc000409185b2 0x25e5ba8000812b)) (q (w 0x204dc0050e19 0x311c000409d9a2e 0x2a6002832c814f 0x662000c0550001) (w 0x140fb4055800a 0x160028454815b 0x3d407b8d390d31 0x2acc00540b38252))))) (q (q (q (q (w 0x1bfa05bc4e70422 0x139c05b86c71466 0x1a4a05bcae5168e 0xa205ccd391b32) (w 0x36bc47040299aea 0x231459d8cdf0fb2 0x10dc3ff8aec817b 0xbb446540bf9c2a)) (q (w 0x306469889f1186 0x175401082010945 0x31e35e89888187 0x230c463883310ed) (w 0xdc00540c9919a 0x26642668068806f 0x1f3446281711206 0x2b1c46340699676))) (q (q (w 0x19bc46640cb913e 0x3240c188c6819b 0x230a064c88910ee 0x222446688c70afa) (w 0x230c03f88c8819f 0x1fe4668851118e 0x227c54683670ed5 0x227a069c05b1196)) (q (w 0x34247658889032e 0x4cc0a240d5918a 0x2314469889f0a7e 0x17842898a8c81b7) (w 0x19c4f640dd80b6 0x25cc213838d086e 0x21c4e48301124e 0x9544a486ad0676)))) (q (q (q (w 0x234c44f88c70ed6 0x260c4d9882b1196 0x12244678eff126a 0xa070c889151a) (w 0x4cc48588c9058e 0x396444488d301b6 0x3bfc4c18b3b0f9a 0x227c16d802700b6)) (q (w 0x9bc06e80e1119e 0xa5402d80310492 0x233c5f888ca81bb 0x37614a80dd119a) (w 0x17c2071c05503f1 0x181412a807b12a2 0x232c469889f0ed6 0x2a344678eff126a))) (q (q (w 0x38e071889c81cf 0xb7432386510019 0x18c4465889f01c6 0x204c59d87191112) (w 0x16c2f080e71366 0x2ac466400d81ba 0x24d446588d3113e 0x16c00688cf1dfe)) (q (w 0x1a34708805c801b 0xddc4288ce110ca 0x334c12a86050c4e 0x222446588d30266) (w 0x39644b889b31056 0x233c44f82db00b6 0x113c021400d801a 0xe2c25b80bc80bb))))))))) (q (q (q (q (q (q (q (q (w 0x90419083711c3a 0x260c73583030602 0x95472c89711dfe 0xa546f080488157) (w 0x165c71487650156 0x31244638b41087a 0x1ec68480870a26 0x18c42f088cb01c6)) (q (w 0x227c055cb3b0e32 0x1f0c1a940bd9112 0x27bc38887f50642 0x2cc0978133086e) (w 0x181c30482a1088e 0x207412a8bf111fa 0x24d446588cd190a 0x202444f80dd9dfe))) (q (q (w 0x2f44448ac9103e 0x36006805b119e 0x39ac04f8e291a5d 0x95477f89830ed6) (w 0x27c14a805c813f 0xddc18e83290642 0x178446582551b86 0xb6c0998e5912e2)) (q (w 0x233c444805b113e 0xddc201843e80bb 0x9545f888fd0c12 0x4cc46588cd190a) (w 0x227c16d805b013f 0x39644b88eff126a 0x34467805d1112 0x2f63e3886e801b)))) (q (q (q (w 0x38e59d871901c5 0x14d41fa8e5d0be1 0x95477f8935023a 0x2c1c4ae800a81cf) (w 0x359442883bb0342 0x39c18b885081d7 0x2045ef80eb06ea 0x25c412a863101c6)) (q (w 0xaaa073c05b1cb2 0x5146b288510a7e 0x39c46281331b86 0x2741248d091ade) (w 0x39644b885e1001a 0x38c040807b04aa 0x232c469805b0c62 0xdc2073c89f1112))) (q (q (w 0x902075c321071a 0xa642ea870f1866 0x38c059812f0542 0x3bfc49a889d0ed6) (w 0x25c412a80eb1042 0x1c4471c40ef9cb2 0x2cc097827b0542 0x208444e8d950ed6)) (q (w 0x24d412a85ef1cb2 0x323426a40b39dfe 0x18443ff88030f7e 0x1b4460584fb0862) (w 0x9341b6836f0b82 0x4bc35689b31056 0xe3c13d86d081eb 0x3ac17382e913de))))) (q (q (q (q (w 0x254455840eb81ea 0x3bc03d8d0901ef 0x16c46588d304aa 0x196c02689ec81df) (w 0x1dac4688d7100e6 0x1ce0778888809b 0x20dc376847b1731 0x2a607e80a9069a)) (q (w 0x2a412b801911f9 0x1c6444e81f90132 0x208434a88351676 0x3bfc49a82911cb2) (w 0x34aa00cc9b31056 0x22ac00c807b06ca 0x2e469c88af1b32 0x208403988a9110a))) (q (q (w 0x3402d80e71cb2 0xe2c09981608033 0x25c412a837106ee 0x370a04cc05b1cb2) (w 0x366c214840504fa 0x2a612a87970bde 0x14d45db83f517fd 0x47409988c50a62)) (q (w 0x1b7a05cc05b04aa 0x3bfc49a85f10c06 0xfd46fa8d0881cf 0xe2c31880e301ce) (w 0x3bfc49a80b906ea 0x16c12a8e5912e2 0x227409180bc81df 0x2045988858817b)))) (q (q (q (w 0x3bc12480bd01f7 0x3400c809d00b6 0x2ca05ec8890bc2 0x39a059c0e30baa) (w 0x2e41ba838b12a2 0x39644b88eff126a 0x2e602d807b04aa 0x3c3c026c9ef0099)) (q (w 0xdd41bb80f90696 0x23f421480bf19be 0x2e446d85d51afe 0x2cc0468093010e) (w 0x24d4364867304aa 0x16c72c89711dfe 0x14c45db89108173 0x227461a811d118a))) (q (q (w 0x3bfc49a8b3b0e32 0x11fc23540bf80b6 0x1c0048d930842 0x350416b800101ca) (w 0x8434383f105aa 0xc546ee84a10946 0x236442c8249195e 0x1ec049808101f6)) (q (w 0x602d80b9017e 0x1dac13d8299005d 0x24d402240099b2a 0xbe03d88931dfe) (w 0x2db424889dd0c69 0x240178d051116 0x1e5c3018429184a 0x22544e582551afe)))))) (q (q (q (q (q (w 0x202c41080011126 0x2f477f8e59126a 0x64364867300b6 0xc22000c89f001a) (w 0x36543b58279057e 0x128c1fa80688013 0x24c46180df1ade 0x3594062800900f6)) (q (w 0xdd4013867302b6 0x39644b883770642 0x16c12a82db0266 0x1d840244019913e) (w 0x7f413c82bf009e 0xb6c0998d950ed6 0xfd451d402f8c62 0xbc03d809301ce))) (q (q (w 0xddc1c583210032 0x396438c897106ea 0x4cc02d82551676 0x3400082db113e) (w 0x314004402f9196 0x230a022c67302b6 0x11403d809301ee 0x9541ba83770642)) (q (w 0x25c416d889f0266 0xbc465805b1cb2 0x64448001001a 0x233a006c2471b1d) (w 0xbe1268e6b0606 0xa5402d80d301c1 0x2e62f08001001a 0xbc05c80ab119d)))) (q (q (q (w 0x42f0800d052a 0x3644f888900b6 0x372017c429086d 0x3bfc72c88211016) (w 0x3444f8889119e 0x954735400d80b6 0x13c68c80488157 0x20144db80a88093)) (q (w 0x10c38883c30f56 0x194404c831d0652 0x178405582950c8e 0x3bfc49a89b3106a) (w 0x24c0468e5912e2 0x16c31880e3010e 0x2f146fa404f8d92 0x26602d8d090d12))) (q (q (w 0x34339804f05fa 0x38c77f893504aa 0x13e02d86311196 0xb0400885971c45) (w 0x1ab46b786ed118e 0x26cc41a88d31a12 0x39644b88eff1306 0x38c043808d00f6)) (q (w 0x10f402d80ab0c62 0xa54323864f0ca2 0x262008c05b0156 0xbf477f893504aa) (w 0xd24006804f0022 0x232c07185e10002 0x11a008c05b0c62 0x4444440478252))))) (q (q (q (q (w 0x11c7144011913e 0x30c466404f85be 0x19cc059807b1a12 0x1b244448eff126a) (w 0x232c008800d00e6 0x231a006c89f00b6 0x230c21e8d6f1b5e 0x7c404987d90c9e)) (q (w 0x365459d829500f6 0x178402d88cb0156 0x3444f888905b6 0xac06182128023) (w 0xc7446180430ba2 0xddc14a807b0126 0x232c12a80ab1b2a 0x24d416d820d0266))) (q (q (w 0x16c72c89711dfe 0x3444f80111112 0x3b9c1cc40118002 0x11402785d10f16) (w 0x1b244b88dc304f2 0x232c12a80191cb2 0x227c16d834900b6 0x2224000800d041a)) (q (w 0x5402640198022 0x207455888cd008a 0x9546e1804704f2 0x39644b882db1196) (w 0x4400c888900b6 0x3444f80010692 0x402e800c8003 0x3bfc49a809e8023)))) (q (q (q (w 0x227c16d8e5912e2 0x222402d8011001a 0x14a2000c001119e 0x59c0d0400d81ae) (w 0x27ec4328c490776 0x7e403d8cdf0246 0x2cec38c87a9118a 0x17840fc8d0902fe)) (q (w 0x2cec38c800102fe 0x4644f888900b6 0x23346bf802f11f9 0x232c12a8eff126a) (w 0x337c4b281f9010e 0x16c710874102fe 0x227c00880011112 0x231467588c28023))) (q (q (w 0x24c66f87a9023a 0x230a00cce210e82 0x1594462402b8126 0x11e2db805a805f) (w 0x15bc66780331d9d 0x11fc22b80890016 0x21940bf8b83069e 0x230c08e812312ca)) (q (w 0x136017805b113a 0x22c1cb840110ed 0x231446188cf118e 0x22743a087bb0266) (w 0x440268e211676 0x57c462404d9112 0x13e44e811d0266 0xb9c17482bf0091))))))) (q (q (q (q (q (q (w 0x4cc09780f50ede 0x25942658e2101e6 0x179402d88d31186 0x13402786730c62) (w 0x24402040498022 0xac02488888083 0x231a024c88900b6 0x12cc22288c9149a)) (q (w 0x14d41fa82f71d2a 0x2cec3dd88cd119e 0x30d44628bd300b6 0x227408e8b3b0e32) (w 0x342446180110092 0x1ab4075404d80b6 0x20ac3c288d3119a 0x4a4710876f1366))) (q (q (w 0x137c33985e5025e 0x30d444e805b03f2 0xac2f18b3b0e32 0x12402d8011009a) (w 0xb4c44e402b9112 0x44407802a8093 0x21dc71f88c8809b 0x214446380cb04d2)) (q (w 0x16c59d87190102 0x35bc02688c50912 0x179402d801903ea 0x44015804900f6) (w 0xdd413e867c809b 0x18e417082dd088e 0x1284466843d0ca6 0x204c710878500f6)))) (q (q (q (w 0x16c56488091366 0x13400c81f5119e 0x44015805b0092 0x109c0338b528033) (w 0x231403b80691206 0x12545a48ade8093 0x3a7c469404f899a 0x21da02ec8c71192)) (q (w 0x214426680790472 0xa3c4644069918e 0x1304462813311a6 0x178c26f805b0bc6) (w 0x122039c2c500b6 0x21c46281330912 0x10f40344049811a 0x1cc02484a10ba2))) (q (q (w 0x179444e807b0102 0x2314099801909be 0xac02685e30982 0x227c444805b0022) (w 0x16dc5a182f68023 0x8ec46240198966 0x233c4618d091192 0x1260b788d28057)) (q (w 0x23a008c0590021 0x1441ff8c2b01da 0x12cc5ab82f7087a 0x9c6bd88c9038a) (w 0x1360bf855505b6 0x2ec59d87bb0ba2 0xb6c099820d00b6 0x12bc30540518022))))) (q (q (q (q (w 0x1fc42eb86930a06 0xc441ff870f0e22 0x3bec0c681911042 0x231c05d8e59099a) (w 0x16c4618d0900a2 0x18c400882db0266 0x1462f2889f119e 0x3424467804d0d3d)) (q (w 0x2cec3dd87191186 0x9c06d88c8809b 0x36846bb80b080d3 0x83446188cd009a) (w 0x16c00889b31026 0x4416d889f0266 0x33c16d404d80a2 0x136026801100a2))) (q (q (w 0x35ec47480410bc5 0x9c10685d11282 0x2fca020c01102b6 0x20042b98753094e) (w 0x131426486110ada 0x2a7c0248429071e 0x232429f87ed0b82 0x5fc02088d30ba2)) (q (w 0x26cc05d87cd1056 0x16c4618d091676 0x4416d8133041a 0x13a020c6730bca) (w 0x12616d8e591042 0x234c0348a6b0005 0x60c3e688770092 0x231c05d8b3b1cb2)))) (q (q (q (w 0x4cc02d815b1a12 0x227c026804105b6 0x342405d40038022 0x4416d889f0266) (w 0xc000817f00b6 0x30bc611400380b2 0x8c11f40418072 0x2f241f9807d09c6)) (q (w 0x35ec688800f041a 0x178c24c40238e6a 0x8c2068df700b2 0x16c020845d08a2) (w 0x446bd8d110006 0x8c02c80008047 0x8e0088d7b0072 0x8346bb801112a6))) (q (q (w 0x10a011c0230022 0x1a4a024c03100e2 0x1362e982491d0e 0x124026806d003d) (w 0x83463580e9063a 0xfd444f8e591042 0x7e16d84cd0622 0x1f6405d8c6d0ac1)) (q (w 0x37dc24c40499676 0x1240bf801f0bc6 0x227c099831107ea 0x1cd46bd8d110006) (w 0xb6c02d88c7099a 0x7e02c80230022 0x7c02c80691cb1 0x4200fc0230022)))))) (q (q (q (q (q (w 0x12200fc01f1a8e 0x4cc0bf831107ea 0x7c001889f0002 0xb6c01188c7099a) (w 0x644480590022 0x2001c3fd0019 0x132c02d400180c6 0x314c30e8bd8801b)) (q (w 0x3882008cad309e6 0x8e091801f815a 0x227c4448123008d 0x12639a88651186) (w 0x227c461873d008d 0x16444480491a8e 0x1fdc06b404780c6 0x229a024c3110f0a))) (q (q (w 0x187c56c404d8052 0xc46e6824907da 0x5e2018c5dd00ea 0x128a027c00101a2) (w 0x11a028c4a11e12 0x8c4654069901e 0x16c4448865113e 0x144a011c00100b2)) (q (w 0xae4144406d8bba 0x231444488651192 0x11c02c806910c2 0x2c20c8a2a80e3) (w 0xf451380851112 0x1a4430800f00e2 0xf6000804700b2 0x20443b837b1191)))) (q (q (q (w 0x231c44e80cb042e 0x16c4448865119e 0xf4710874100b2 0x16403488c510c2) (w 0x227403d8020807b 0x203c30b88611112 0x16402d803d090e 0x860118001008e)) (q (w 0xea01ec001070d 0xb4462404780aa 0x227c01088d300d2 0x86011886500b2) (w 0xd424c8a391945 0x8e000805900b6 0x20e400d82850491 0x1c20c8b6b122e))) (q (q (w 0x28401040078046 0x4c65e401b80c6 0x204c0008d0f0af2 0x194c46389b3106a) (w 0x2b446c4013919a 0x16c0008e210b6e 0xe001805a8043 0x16a016c7fb01b1)) (q (w 0x4200fc001003e 0x177402c805b01e2 0x20c01a40118002 0x1774273871d0836) (w 0x19451c40698002 0x19240064065937e 0x4444806d001b 0xfca038c069118a))))) (q (q (q (q (w 0x19402d8b97078a 0x1c4039c0010bba 0x20c5d7407180b2 0x400d84e7145e) (w 0x1e61f780c680ef 0x247a041c1331111 0x82042c8c31052 0x2314041888900e2)) (q (w 0x16401e889f00ee 0x2314099802080e3 0x22600f88ec8107 0x314a045c463012d) (w 0x31ac1f9800b08b6 0x6c523841b014e 0x13ca047c0010bba 0xc45698d031ad6))) (q (q (w 0xd5435e808f00b6 0x2ba018c0010bba 0x17740188be518d6 0xc600080710036) (w 0x236401080550825 0xa4467805b0032 0x132010c2251192 0x18c411280210106)) (q (w 0x142010c03100e2 0x403c8001014a 0x7a010c0310042 0xa644f88cb0266) (w 0x84444804d918a 0x64435140218062 0x19c44e84b91c66 0x4cc65e87e119be)))) (q (q (q (w 0x227c46488cf118e 0x6600c805a8063 0x2314099853f151d 0x222402d88c30032) (w 0xc44624019913e 0x234c00c84c100a3 0x1c402d88c9119e 0x42ee88890042)) (q (w 0x2314023801e8033 0x232c46380310043 0x222402d889f1192 0x16403886310032) (w 0xc668480e28033 0x11e000848700b5 0xc644f80311195 0x232c46380290041))) (q (q (w 0x8602d889f1192 0x18c40388019008e 0x3bac37540559112 0x25b44ce8e9511ae) (w 0x92c1bb87810efa 0xc74328861b17ba 0x26ac21e86ab0492 0x25c53386c10d52)) (q (w 0x2c1fa852b0066 0x106c053811d0932 0x177404e805b00ae 0x3a7c46f400b8002) (w 0x4cc2db88d711aa 0x1c402d800b118a 0x2e44f80550032 0x13045ef8c2d000d)))))))) (q (q (q (w 0x16c2ee809d0016 0x1e00c80710002 0x1c03886310041 0xfa003c0591112) (w 0xd8a005c0010022 0x7c07188c5023a 0x227c46580290062 0x2c00cc63100b6)) (q (w 0x34462400b800e 0x4039806d00d2 0xbfc07e809a801b 0x228c489873b071a) (w 0x21440998c350392 0x1dc70888c501aa 0x6c00088c31a12 0x95400588d3000e))) (w 0x16c44f800d1196 0x2e00080251ade 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,886468442723354571917809344534),(2,18943791107252536569136287516289392667),(3,129207649943584),(4,277329700742956809251503341582),(5,8670956103028044988447),(7,14698537099),(8,136904970133723),(9,70730203768366028689252384),(11,136905372786802),(12,71032878418043352727683103),(13,152),(14,616563963110808357464184045682),(15,463901000336662550),(17,8523413689382743392390),(19,1761313),(20,1035927975692075039),(21,594278926599015243120862560287),(22,58488486226286213858482093633776574478),(23,963800558974787598),(26,98415552807026),(27,120406926311558),(28,14698127515),(29,7932536850888888934426),(30,15772377295),(31,1058472921126355058),(32,1040451924339015837),(33,103366039781530),(34,40046198248770844950248077581019766798),(35,136905372819687),(36,8783325735027301528129008740720662),(37,1378164161628233746),(38,1035945574253461535),(39,1040455223679312026),(40,594278926746625237701697470495),(41,1121523862712033394),(44,183),(45,46),(46,1117015867520639008),(47,616566985978863333128791556303),(48,1396214294466838550),(49,159),(50,124259512524914),(53,12013690994),(55,8523350638984000815243),(57,1085496718316495030),(58,136904365744242),(62,120960977617053),(63,8634085152673194180639),(66,510078448461942679459137314838),(68,69521499201562002369798166),(69,129207784661131),(72,1085496714423672977),(74,85221144535073),(77,4206091864026900660242),(83,124259243548786),(90,10604478497),(91,74962034910267431640809586),(93,17044175241230),(96,846825948758446330531533217823),(100,1053962173397844124),(102,1630431715552673834),(120,1121520566727778418),(139,9187564043222757023858),(164,4442129982848297215513963608137742),(165,8855446028224481910817),(166,995415378846400626),(168,614090803705735640322612805679),(174,74960116183138948078551176),(181,4464621029226963197985),(188,990912328974418034),(212,106695636041274122821689358),(233,544988887333396560),(254,1288046537603203086),(260,118207768846450),(271,15100747804),(302,4442360272339221196769321334079519),(312,66196584375353379920281631),(324,66192267688615845080326166),(325,41210936219633878815707976101895807121),(327,66193153172863779785138198),(340,69823103431138356452605974),(356,1382630926206517263),(365,704545),(379,360331405596942367),(418,986350994248163351),(428,69823103431138356519755798),(449,15100780697),(501,18777313059524875155148092229839740942),(522,8523328116583991533599),(548,56829466532602900906766336955311726623),(568,8523391177982414659698),(571,1630361895557537869),(588,8523413684433464639535),(613,927828387811295254),(620,2454411749915782900117336423145498),(627,120410953375858),(646,968387733029568626),(649,1080993118353580239),(657,1558296054712582170),(686,1558296054712647706),(687,1585320401323032608),(703,63779258458189),(722,63778184716348),(750,129208120270962),(757,63473070155292609173970966),(821,1121528812594921645),(845,1085494517682479286),(846,136901345615986),(850,134155586650226),(851,134154512908402),(852,124258908258418),(892,63779258589276),(904,224851335921670),(908,3514655),(910,1017933926738837618),(951,3547439),(961,1292563332980850710),(979,224306009833544),(995,136905372278937),(1004,3514715),(1014,396364600662482975),(1019,3449191),(1022,8892344073305158189212),(1028,3416427),(1031,15503909071),(1044,10469777501),(1052,1058472919313989746),(1085,53332488618016),(1102,17594266599438),(1178,3481959),(1198,129206508986507),(1206,3481935),(1208,3449143),(1217,3481903),(1222,3449175),(1231,213310893555784),(1240,3416411),(1241,413),(1259,1117016966630621298),(1287,62129588371516),(1292,9150643533480191475826),(1296,1121528813870293106),(1303,120410952876146),(1307,931039717331005828323848421448),(1308,124259109585010),(1311,1121520566459342962),(1316,7933045821426375999626),(1336,1630365194696540234),(1339,136905372786864),(1347,32039412254177976394006534),(1348,1585320400987529296),(1359,12617969311018801094687),(1362,129206173646947),(1380,416),(1384,10551893420373096783894),(1399,4543799557154074705592787447980093),(1403,11437373169657520209951),(1404,225331384349017657608155389958),(1413,1053962173465329862),(1451,12322934001327489499150),(1453,1558295504352436253),(1461,8338910223695174844530),(1473,127008022667399),(1495,118207768879242),(1501,1657386792259428429),(1508,121510733349021),(1518,1058473471284396146),(1519,1085496717980852429),(1529,544988887400505424),(1551,67707483562114764608946209),(1566,2434178864865948489930935166894132),(1572,129206509478030),(1595,13577731441903123890273),(1600,116009685147786),(1629,8855495628300300992587),(1641,4169428061659701960721),(1668,113260301246479),(1671,119853277708320),(1672,123155906691105),(1681,48384350765078),(1682,211686776753012753),(1699,1843233),(1703,1085466478122467473),(1720,58830449360938),(1738,463901001410535438),(1753,14430126103),(1758,131955220553809),(1760,100949106358957323512569887),(1761,11437373169657520111647),(1782,1842038771873669164),(1787,127007485730951),(1800,15100747921),(1802,1751930493697449994),(1817,1837521980254511180),(1828,108202661326189092844003375),(1836,420),(1842,3506289),(1848,2434154103344120398951144307089448),(1849,123709823361177),(1860,7859141725703172726934),(1870,508965588275159088),(1887,100949475365906288218857486),(1893,126458200178759),(1919,424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4005803f0031 0x82400d4007800e 0x1c444400b8002 0x34241f5400780b2) (w 0x232416d88c31b7a 0x10545dd8e32801b 0x2f7441c87110c06 0x204c000824b04a6)) (q (w 0x26a00cc05b1366 0xb9c13c834b0602 0x63400c8dc306ee 0x4cc00080bb0322) (w 0x3bfc4c18e5912e2 0x32ec291401980b6 0x6403d81f11892 0x15e456489b1001a))) (q (q (w 0x16c4678011118e 0x1c16d889f0002 0x572008c0471192 0x1941458a191902) (w 0x177400d808b0a26 0x86000805b02a2 0x64154801515f1 0x1fb469184bf0972)) (q (w 0x8446381d3001a 0x9c106805b119e 0x14fc44f81331a22 0x1c16d801111a6) (w 0xffc57c400d9192 0x1fb469184a7095a 0x4cc46184d903a6 0x8a00ac2db0a7e)))) (q (q (q (w 0x544ae8bdf1bee 0x234c0068073118e 0x344400085dd0022 0x364648007113e) (w 0x3afc3de80490f6d 0x16c4618d091d96 0x232c46482db004e 0x1a9c355857e8023)) (q (w 0x21c26284cf150e 0x7f42ae8523011a 0xddc18e834b000a 0x1c643ec89711b86) (w 0x231c2bc8e651cb2 0x18c40088489007a 0x95446482db0266 0x1c44f800d1196))) (q (q (w 0x922002c00100b6 0x6c00087c70d3a 0x2d400288cf0122 0x227a002c0071a22) (w 0x2a92008c0070296 0x37047248295087a 0x1dbc4b6893505d2 0x30468487cf0f96)) (q (w 0x227c12a82db1186 0x2200cc05b000e 0x370c251838d00f6 0x39643f6897107ea) (w 0x14fc00886730032 0x232c12a800511a6 0x31402d88c9001a 0x1c16d889f1a22))))) (q (q (q (q (w 0x1c02c8d471112 0x230c0998148800b 0x40428dbd1a12 0x30f2003c8cf00b6) (w 0x21ec29e8539079e 0x4cc14486f9141e 0x20a4003880f118a 0x23343648001119e)) (q (w 0x400b8877000a 0x42388178800f 0x1ec00e40098072 0x6c000802b113a) (w 0xfca006c00900b6 0x132c34d825d1442 0x244628133001a 0x232400080070072))) (q (q (w 0xd1400f400780b6 0x1e00388cb0002 0x14c53b81171a9d 0x2600d80010c2e) (w 0x157a003c007113d 0x36f468488c30352 0x15e4028805b101e 0x1c02d88c9118e)) (q (w 0x203c040802e801b 0x16c004807f10a2 0x360028007001a 0x232446780131195) (w 0x14003800d0d92 0x365417e866a8023 0x92401d801f03ea 0x16c46488c71196)))) (q (q (q (w 0x4451f801b0f8e 0x142ef800100ea 0x340268007001a 0x132a003c889113e) (w 0x4273880f1b66 0xb4265400d80b6 0x26cc3f18d091186 0x34463880f0023)) (q (w 0x234c138800d80b6 0x231c1ac80108027 0x2314099853f0026 0x16c46488d3001a) (w 0x231a006c89f000e 0x4646488d30022 0x2b42009cd0f1191 0x402d83450f06))) (q (q (w 0x2ebc5244017863a 0x95400b88c3001e 0x139c00d805b1196 0x4053871d0002) (w 0x3e00680050bbe 0x4cc147801f11f5 0x3c46281330112 0x3e44f8007001a)) (q (w 0x11bc0c88e15133d 0x231408e850d0076 0x4400f85470a9a 0x232c463801300ba) (w 0x16c00088c911a6 0x227c0078007001a 0x39c2003c0591112 0x2d5c17b8a8904f6)))))) (q (q (q (q (q (w 0x34246de8c771d3a 0x1f8c46482db1186 0x233c32989b31026 0x29c42e98498801b) (w 0x7421e849b0146 0x24467800d0082 0x1b2468888cd0036 0x3bfc4b68ac91012)) (q (w 0x16c0038001016a 0x1124467400f800a 0xc7402f86a50d52 0x95400183771186) (w 0x3c2ef88cb01e2 0x232409988cd004e 0x39643fb898d12e2 0x227c002805b0002))) (q (q (w 0x332001c00705b6 0x1a9402185d3052a 0x1bc1c58e88801f 0xd457b8c1f02ae) (w 0x254007831d00d6 0x1be46fb83c30d56 0x24467800d141e 0x2334013820d0036)) (q (w 0x2b2440486c91a22 0x3bfc4b68e5912e2 0x231c2bc805b05b6 0x405a889f0006) (w 0x264648007000a 0x42c0888aef0b49 0x1aa451c8b6b0d56 0x9541bb831d0d4a)))) (q (q (q (w 0x231c00485df1196 0x232472c89710006 0x2d4013820d0036 0x4002805b1a22) (w 0x1c44f82db0266 0x1adc51b40039112 0xa646f688050f4e 0x174c6b88a7108ee)) (q (w 0x16c2f285eb13ae 0x264d9882b0002 0x232c354825500c1 0x2fcc21180090bbe) (w 0x15cc2c98bc9087a 0x2a7c262807d0ae2 0x234c46688c90a7e 0x2b2440481330006))) (q (q (w 0x16c72c898d12e2 0xe416d889f000a 0x360038001016a 0x2c2c21e83f10011) (w 0x4cc4668015093a 0x74c2128ac91012 0x1fb41fa800d118e 0x232429f8a9f098a)) (q (w 0x39644c6800311a6 0x1c44f82db000a 0x12c16480448013 0x370c1bb88cf071a) (w 0x24465825502d6 0x232429f8a9f099e 0x4cc00188d30002 0x16c72c898d12e2))))) (q (q (q (w 0x3446382db113e 0xe02c8889000e 0x227c42881331a49 0x2602d8007918a) (w 0x360018e110035 0x2e0c0058037009d 0x34004400b8036 0x2e001800b0013)) (q (w 0x203c0a68e730191 0x14001801b0002 0x3c7088006801f 0x2c001801b00b6) (w 0x28bc1c187fc8017 0xb9c08e88cf05fa 0x334c51f80811306 0x214477f8255003e))) (q (q (w 0x177c44f88cb000e 0xc002805b0016 0x1e00680010036 0x177c00080b70011) (w 0x60058007000a 0x14c42628b5b043d 0x231c00f88c5023a 0x6c44f88cb0052)) (q (w 0x2c56489b10002 0xa000c8890006 0x18c02c80011a8e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h104 h108 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,Z755,Z1765,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z308,Z3957,Z308,Z308⟩,(R u82 Z998 82),(R u98 Z1948 98),(R Z2884 u55 55)⟩,⟨(R u65 Z441 65),Z1186,(R u34 Z2128 34),(R u63 Z3272 63)⟩,⟨Z621,(R u95 Z1378 95),(R u62 Z2339 62),Z3577⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3837,(R u65 Z118 65),(R u65 Z118 65)⟩,Z795,(R Z1796 u97 97),Z2683⟩,⟨⟨Z332,Z4038,Z332,Z332⟩,Z1039,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2958⟩,⟨Z517,Z1239,Z2185,Z3380⟩,⟨Z646,Z1430,(R Z2380 u126 126),Z3635⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3883,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1855,Z2736⟩,⟨⟨Z351,Z4063,Z351,Z351⟩,(R u18 Z1081 18),Z2029,Z3001⟩,⟨Z546,(R Z1282 u81 81),Z2230,Z3467⟩,⟨Z668,(R Z1498 u125 125),Z2456,Z3704⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3923,(R u65 Z237 65),(R u65 Z237 65)⟩,Z952,Z1894,(R u62 Z2773 62)⟩,⟨⟨Z400,Z4114,Z400,Z400⟩,Z1141,Z2096,(R (R Z3123 u108 108) u128 128)⟩,⟨Z575,(R u82 Z1329 82),(R Z2302 u61 61),Z3517⟩,⟨Z718,(R u127 (R u95 Z1599 95) 127),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u95 Z767 95),(R Z1770 u33 33),Z2654⟩,⟨⟨Z315,(R (R Z3966 u32 32) u96 96),Z315,Z315⟩,(R u82 Z1008 82),Z1958,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨(R u65 Z449 65),(R Z1208 u32 32),(R u34 Z2137 34),Z3321⟩,⟨Z628,(R Z1391 u123 123),(R u62 Z2348 62),Z3585⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,Z804,(R u34 Z1802 34),Z2693⟩,⟨⟨Z336,Z4044,Z336,Z336⟩,Z1053,Z2014,(R (R Z2964 u123 123) u125 125)⟩,⟨Z524,Z1251,(R Z2196 u59 59),Z3399⟩,⟨Z652,(R Z1442 u96 96),(R u63 Z2390 63),Z3642⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3896,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1868,(R Z2749 u119 119)⟩,⟨⟨Z361,(R (R Z4070 u32 32) u96 96),Z361,Z361⟩,(R u82 Z1103 82),Z2067,Z3071⟩,⟨Z554,Z1288,Z2236,Z3472⟩,⟨Z680,Z1508,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3719⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3929,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z964 u81 81),(R Z1901 u97 97),Z2789⟩,⟨⟨(R Z404 u104 104),Z4129,(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1155 u31 31) u55 55),Z2103,(R u62 Z3197 62)⟩,⟨Z593,Z1341,(R (R Z2323 u111 111) u125 125),Z3539⟩,⟨Z722,(R u34 Z1723 34),Z2598,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,Z779,Z1780,(R Z2670 u50 50)⟩,⟨⟨Z319,Z3972,Z319,Z319⟩,(R u82 Z1012 82),Z1971,Z2932⟩,⟨Z486,Z1215,(R u98 Z2160 98),Z3327⟩,⟨Z633,Z1404,Z2359,Z3593⟩⟩,⟨⟨⟨Z172,Z3866,Z172,Z172⟩,Z810,(R u34 Z1813 34),Z2700⟩,⟨⟨Z343,(R (R Z4050 u32 32) u96 96),Z343,Z343⟩,Z1064,Z2018,Z2969⟩,⟨Z530,(R Z1260 u17 17),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3446⟩,⟨Z657,Z1455,(R u63 Z2398 63),Z3670⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z3903 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z926,Z1880,Z2753⟩,⟨⟨Z377,(R (R Z4076 u32 32) u96 96),Z377,Z377⟩,(R u82 Z1115 82),Z2080,(R Z3093 u59 59)⟩,⟨Z559,(R u18 Z1303 18),Z2242,Z3491⟩,⟨Z702,Z1532,(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3733⟩⟩,⟨⟨⟨Z282,Z3938,Z282,Z282⟩,(R u18 Z971 18),(R u34 Z1906 34),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u1 Z411 1),Z4137,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u95 Z1160 95),(R Z2112 u97 97),(R u62 (R Z3201 u61 61) 62)⟩,⟨Z608,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3546⟩,⟨Z726,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3831,(R u1 Z103 1),(R u1 Z103 1)⟩,Z786,Z1791,Z2679⟩,⟨⟨Z328,Z3979,Z328,Z328⟩,Z1027,(R Z1984 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨(R Z509 u66 66),(R Z1229 u96 96),Z2170,Z3337⟩,⟨Z639,(R Z1420 u32 32),Z2370,Z3613⟩⟩,⟨⟨⟨Z185,Z3875,Z185,Z185⟩,Z818,(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z347,Z4056,Z347,Z347⟩,(R Z1072 u81 81),Z2025,(R u62 Z2978 62)⟩,⟨Z541,Z1271,Z2224,Z3462⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),Z2435,Z3684⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3912,(R u65 Z227 65),(R u65 Z227 65)⟩,Z937,Z1887,(R u62 Z2761 62)⟩,⟨⟨Z384,Z4108,Z384,Z384⟩,Z1126,(R Z2089 u33 33),(R (R Z3119 u123 123) u128 128)⟩,⟨Z565,(R u82 Z1322 82),Z2285,Z3498⟩,⟨Z713,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3739⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3949,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z981 18),(R u34 Z1918 34),Z2878⟩,⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1172 95),Z2117,(R u63 (R u62 Z3266 62) 63)⟩,⟨(R Z615 u108 108),(R u95 Z1368 95),(R u62 Z2332 62),Z3560⟩,⟨(R Z748 u31 31),Z1752,Z2636,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3799,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u95 Z756 95),Z1766,Z2647⟩,⟨⟨Z309,Z3959,Z309,Z309⟩,(R u82 Z999 82),(R u98 Z1949 98),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨(R u65 Z443 65),Z1189,(R u34 Z2131 34),Z3317⟩,⟨Z622,(R u95 Z1379 95),(R u62 Z2341 62),Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3840,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z798 u32 32),Z1799,Z2690⟩,⟨⟨Z333,Z4039,Z333,Z333⟩,Z1043,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2959 u123 123) u125 125)⟩,⟨Z518,Z1242,(R Z2191 u59 59),Z3384⟩,⟨Z648,Z1436,(R Z2381 u126 126),Z3637⟩⟩,⟨⟨⟨Z194,Z3884,Z194,Z194⟩,(R u82 Z906 82),Z1860,Z2745⟩,⟨⟨Z352,(R (R Z4067 u32 32) u96 96),Z352,Z352⟩,(R u18 Z1083 18),Z2031,Z3007⟩,⟨Z547,(R Z1283 u81 81),Z2231,Z3469⟩,⟨Z670,Z1500,Z2458,Z3706⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3924,(R u65 Z238 65),(R u65 Z238 65)⟩,Z961,Z1898,(R Z2776 u50 50)⟩,⟨⟨(R Z401 u104 104),Z4115,(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R Z1151 u31 31) u55 55),Z2097,(R u62 Z3194 62)⟩,⟨Z584,(R u82 Z1331 82),Z2307,Z3521⟩,⟨Z719,(R (R u95 Z1600 95) u96 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3806,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z772 u111 111),Z1777,Z2655⟩,⟨⟨Z316,Z3969,Z316,Z316⟩,(R u82 Z1009 82),Z1959,Z2912⟩,⟨(R u65 Z450 65),Z1211,(R u98 Z2148 98),Z3323⟩,⟨Z630,Z1394,Z2351,Z3586⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,Z805,(R u34 Z1810 34),(R Z2696 u114 114)⟩,⟨⟨Z340,Z4045,Z340,Z340⟩,Z1057,Z2015,Z2965⟩,⟨Z525,Z1254,Z2211,Z3432⟩,⟨Z653,Z1447,(R u63 Z2392 63),Z3651⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3897,(R u1 Z206 1),(R u1 Z206 1)⟩,Z917,Z1872,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z362,(R (R Z4073 u32 32) u96 96),Z362,Z362⟩,(R u82 Z1107 82),Z2070,Z3085⟩,⟨Z556,(R u18 Z1290 18),Z2239,Z3473⟩,⟨Z694,(R u62 Z1509 62),(R (R (R Z2483 u104 104) u108 108) u111 111),Z3721⟩⟩,⟨⟨⟨Z275,Z3930,Z275,Z275⟩,(R Z966 u81 81),(R Z1903 u97 97),Z2795⟩,⟨⟨(R Z405 u104 104),Z4131,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1156,Z2106,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z594,Z1344,(R Z2324 u111 111),Z3540⟩,⟨Z723,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2604,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,Z781,Z1781,(R Z2671 u50 50)⟩,⟨⟨Z320,Z3975,Z320,Z320⟩,Z1021,(R Z1979 u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨Z489,Z1218,(R u98 Z2161 98),Z3328⟩,⟨Z634,Z1410,Z2362,Z3594⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,Z812,(R u34 Z1814 34),Z2710⟩,⟨⟨Z344,Z4053,Z344,Z344⟩,Z1065,Z2019,(R u62 Z2971 62)⟩,⟨Z531,Z1265,(R (R Z2220 u108 108) u123 123),Z3456⟩,⟨Z658,Z1464,(R u63 Z2399 63),Z3680⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3906,(R u1 Z213 1),(R u1 Z213 1)⟩,Z934,Z1881,(R u62 Z2755 62)⟩,⟨⟨Z378,(R (R Z4077 u32 32) u96 96),Z378,Z378⟩,(R u82 Z1119 82),Z2083,(R Z3094 u59 59)⟩,⟨Z560,(R u18 Z1306 18),Z2243,Z3493⟩,⟨Z704,Z1534,Z2488,Z3735⟩⟩,⟨⟨⟨Z287,Z3940,Z287,Z287⟩,(R u18 Z972 18),(R u34 Z1910 34),Z2859⟩,⟨⟨(R u1 Z417 1),Z4138,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1161,(R Z2114 u97 97),(R u63 Z3235 63)⟩,⟨Z612,(R (R Z1364 u31 31) u59 59),Z2329,Z3547⟩,⟨Z729,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2620 u55 55) u59 59),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3832,(R u65 Z115 65),(R u65 Z115 65)⟩,Z788,Z1792,Z2680⟩,⟨⟨Z329,(R (R Z4019 u32 32) u96 96),Z329,Z329⟩,Z1032,Z1997,Z2946⟩,⟨(R Z510 u66 66),(R Z1230 u96 96),Z2172,Z3339⟩,⟨Z640,Z1423,(R Z2376 u126 126),Z3620⟩⟩,⟨⟨⟨Z186,Z3880,Z186,Z186⟩,Z821,(R (R Z1850 u104 104) u108 108),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z348,Z4059,Z348,Z348⟩,(R Z1074 u81 81),Z2026,(R Z2989 u50 50)⟩,⟨Z542,Z1274,Z2226,Z3463⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),Z2448,Z3686⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3914,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z940 u17 17),Z1888,(R u62 Z2762 62)⟩,⟨⟨Z385,Z4109,Z385,Z385⟩,Z1129,Z2091,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z569,(R u82 Z1323 82),(R Z2297 u61 61),Z3500⟩,⟨Z715,(R u127 (R u95 Z1595 95) 127),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3741⟩⟩,⟨⟨⟨Z300,Z3951,Z300,Z300⟩,(R u18 Z983 18),(R u34 Z1922 34),(R Z2880 u55 55)⟩,⟨⟨(R u1 Z424 1),Z4156,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1178 u119 119),(R u34 Z2119 34),(R u63 (R u62 Z3267 62) 63)⟩,⟨(R Z616 u108 108),Z1369,Z2333,Z3572⟩,⟨(R Z749 u31 31),Z1754,(R (R Z2641 u119 119) u123 123),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u95 Z758 95),(R Z1768 u33 33),Z2652⟩,⟨⟨Z310,Z3964,Z310,Z310⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨(R u65 Z446 65),Z1192,(R u34 Z2134 34),Z3318⟩,⟨Z624,Z1381,(R u62 Z2343 62),Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z802 u32 32),(R u34 Z1800 34),Z2691⟩,⟨⟨Z334,Z4040,Z334,Z334⟩,(R Z1046 u17 17),(R (R Z2010 u111 111) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨Z519,Z1247,(R Z2193 u59 59),Z3385⟩,⟨Z650,Z1440,(R u63 Z2385 63),Z3639⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z907 82),Z1866,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z353,(R (R Z4068 u32 32) u96 96),Z353,Z353⟩,(R u18 Z1087 18),Z2064,(R (R Z3016 u114 114) u126 126)⟩,⟨Z548,(R Z1285 u81 81),Z2233,Z3470⟩,⟨Z671,Z1506,Z2459,Z3716⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3925 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z962,(R Z1899 u97 97),Z2782⟩,⟨⟨(R Z402 u104 104),Z4122,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1153 u31 31) u55 55),Z2100,(R u62 Z3195 62)⟩,⟨Z588,(R u82 Z1332 82),Z2311,Z3524⟩,⟨Z720,(R u34 Z1719 34),Z2594,Z3760⟩⟩⟩,⟨⟨⟨⟨Z88,Z3809,Z88,Z88⟩,Z777,Z1778,Z2656⟩,⟨⟨Z317,Z3970,Z317,Z317⟩,(R u82 Z1010 82),Z1962,Z2921⟩,⟨(R u65 Z452 65),Z1212,(R u98 Z2151 98),Z3324⟩,⟨Z631,Z1398,Z2356,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,Z807,(R u34 Z1811 34),(R Z2697 u114 114)⟩,⟨⟨Z341,Z4046,Z341,Z341⟩,Z1058,Z2016,(R u62 Z2966 62)⟩,⟨Z528,(R Z1256 u17 17),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3439⟩,⟨Z654,Z1452,(R u63 Z2394 63),Z3661⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3901,(R u1 Z207 1),(R u1 Z207 1)⟩,Z922,(R Z1875 u33 33),(R Z2751 u125 125)⟩,⟨⟨Z363,(R (R Z4074 u32 32) u96 96),Z363,Z363⟩,(R u82 Z1109 82),Z2076,Z3086⟩,⟨Z557,(R u18 Z1293 18),Z2240,Z3488⟩,⟨Z695,(R u62 Z1510 62),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3722⟩⟩,⟨⟨⟨Z276,Z3931,Z276,Z276⟩,(R Z967 u81 81),(R Z1904 u97 97),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,(R u95 Z1157 95),Z2109,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z597,Z1349,(R (R Z2325 u111 111) u125 125),Z3542⟩,⟨Z724,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3829,(R u1 Z101 1),(R u1 Z101 1)⟩,Z782,Z1789,(R Z2673 u50 50)⟩,⟨⟨Z322,Z3976,Z322,Z322⟩,Z1023,(R Z1982 u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨Z497,Z1224,(R u98 Z2163 98),Z3333⟩,⟨Z637,Z1414,Z2364,Z3595⟩⟩,⟨⟨⟨Z176,Z3873,Z176,Z176⟩,Z814,(R u98 Z1828 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z345,Z4054,Z345,Z345⟩,Z1069,Z2020,(R u62 Z2972 62)⟩,⟨Z532,Z1267,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3458⟩,⟨Z659,(R (R Z1469 u31 31) u61 61),(R u63 Z2401 63),Z3682⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3908,(R u65 Z225 65),(R u65 Z225 65)⟩,Z935,Z1882,Z2756⟩,⟨⟨Z380,Z4104,Z380,Z380⟩,(R u82 Z1120 82),(R Z2086 u33 33),(R Z3096 u59 59)⟩,⟨Z562,(R u82 Z1316 82),Z2276,Z3495⟩,⟨Z706,(R (R Z1548 u96 96) u126 126),Z2499,Z3737⟩⟩,⟨⟨⟨Z288,Z3945,Z288,Z288⟩,(R u18 Z973 18),(R u34 Z1916 34),Z2871⟩,⟨⟨(R u1 Z420 1),Z4139,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1166 95),(R Z2115 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z613 u108 108),(R (R Z1366 u31 31) u59 59),Z2330,Z3553⟩,⟨Z735,Z1746,Z2623,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,Z790,(R Z1794 u97 97),Z2681⟩,⟨⟨Z330,Z4034,Z330,Z330⟩,Z1037,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2947⟩,⟨Z512,Z1235,Z2174,Z3341⟩,⟨Z643,Z1424,(R Z2378 u126 126),Z3632⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3881,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z824 u96 96),Z1852,Z2732⟩,⟨⟨Z349,Z4060,Z349,Z349⟩,Z1076,Z2027,Z2994⟩,⟨Z543,Z1277,Z2228,Z3464⟩,⟨Z665,(R u95 Z1484 95),Z2450,Z3688⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3918,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z941 u17 17),Z1892,(R u62 Z2767 62)⟩,⟨⟨Z387,Z4110,Z387,Z387⟩,Z1132,Z2093,(R (R Z3121 u108 108) u123 123)⟩,⟨Z571,(R u82 Z1325 82),(R Z2299 u61 61),Z3505⟩,⟨Z716,(R u127 (R u95 Z1597 95) 127),Z2525,Z3745⟩⟩,⟨⟨⟨Z306,Z3952,Z306,Z306⟩,(R u18 Z985 18),(R u98 Z1936 98),(R Z2881 u55 55)⟩,⟨⟨(R u1 Z426 1),Z4158,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1182,(R u34 Z2122 34),(R u63 Z3269 63)⟩,⟨(R Z617 u108 108),Z1370,(R u62 Z2335 62),Z3574⟩,⟨(R Z750 u31 31),Z1763,(R (R Z2642 u119 119) u123 123),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z764 95),(R Z1769 u33 33),Z2653⟩,⟨⟨Z314,Z3965,Z314,Z314⟩,(R u82 Z1007 82),(R Z1955 u104 104),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨(R u65 Z447 65),(R Z1203 u32 32),(R u34 Z2135 34),Z3319⟩,⟨Z626,(R u95 Z1384 95),(R u62 Z2345 62),Z3582⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z803 u32 32),(R u34 Z1801 34),Z2692⟩,⟨⟨Z335,Z4041,Z335,Z335⟩,(R Z1048 u17 17),Z2013,(R (R Z2961 u123 123) u125 125)⟩,⟨Z522,Z1248,(R Z2195 u59 59),Z3397⟩,⟨Z651,(R Z1441 u96 96),(R u63 Z2388 63),Z3641⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3886,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z910 82),Z1867,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z359,(R (R Z4069 u32 32) u96 96),Z359,Z359⟩,(R u18 Z1094 18),Z2065,(R (R Z3017 u114 114) u126 126)⟩,⟨Z551,(R Z1286 u81 81),Z2235,Z3471⟩,⟨Z674,(R u62 Z1507 62),Z2460,Z3718⟩⟩,⟨⟨⟨Z244,Z3928,Z244,Z244⟩,Z963,(R Z1900 u97 97),Z2783⟩,⟨⟨(R Z403 u104 104),Z4124,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1154 u31 31) u55 55),Z2102,(R u62 Z3196 62)⟩,⟨Z590,(R u82 Z1334 82),Z2320,Z3536⟩,⟨Z721,(R u34 Z1720 34),Z2597,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,Z778,Z1779,Z2665⟩,⟨⟨Z318,Z3971,Z318,Z318⟩,(R u82 Z1011 82),Z1965,Z2922⟩,⟨Z455,Z1214,(R u98 Z2152 98),Z3325⟩,⟨Z632,Z1403,Z2357,Z3591⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3864,(R Z165 u2 2),(R Z165 u2 2)⟩,Z808,(R u34 Z1812 34),(R Z2699 u114 114)⟩,⟨⟨Z342,Z4048,Z342,Z342⟩,Z1059,Z2017,Z2968⟩,⟨Z529,(R Z1259 u17 17),(R (R Z2218 u108 108) u111 111),Z3445⟩,⟨Z656,Z1453,(R u63 Z2396 63),Z3665⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3902,(R u1 Z211 1),(R u1 Z211 1)⟩,Z924,(R Z1877 u33 33),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z373,(R (R Z4075 u32 32) u96 96),Z373,Z373⟩,(R u82 Z1113 82),Z2077,(R Z3092 u59 59)⟩,⟨Z558,(R u18 Z1299 18),Z2241,Z3489⟩,⟨Z701,(R u62 Z1519 62),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3724⟩⟩,⟨⟨⟨Z277,Z3934,Z277,Z277⟩,Z970,Z1905,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1158,(R Z2111 u97 97),(R u62 (R Z3200 u61 61) 62)⟩,⟨Z599,Z1355,(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨Z725,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,Z784,Z1790,Z2678⟩,⟨⟨Z323,Z3977,Z323,Z323⟩,Z1025,(R Z1983 u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨Z498,Z1227,(R Z2166 u108 108),Z3335⟩,⟨Z638,(R Z1415 u32 32),Z2368,Z3596⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,Z816,(R u98 Z1829 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z346,Z4055,Z346,Z346⟩,(R Z1070 u81 81),Z2021,(R u62 Z2977 62)⟩,⟨Z539,Z1268,(R (R Z2222 u111 111) u123 123),Z3460⟩,⟨Z660,(R (R Z1470 u31 31) u61 61),(R u63 Z2402 63),Z3683⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3909,(R u65 Z226 65),(R u65 Z226 65)⟩,Z936,Z1886,Z2757⟩,⟨⟨Z382,Z4105,Z382,Z382⟩,(R u82 Z1121 82),(R Z2088 u33 33),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z564,(R u82 Z1319 82),Z2283,Z3496⟩,⟨Z712,(R u127 (R u95 Z1592 95) 127),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3738⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z3946 u32 32) u96 96),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z974 18),(R u34 Z1917 34),Z2872⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1169 95),(R Z2116 u97 97),(R u63 (R u62 Z3265 62) 63)⟩,⟨(R Z614 u108 108),(R (R Z1367 u31 31) u59 59),Z2331,Z3559⟩,⟨(R Z747 u31 31),Z1751,Z2630,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3835,(R u65 Z117 65),(R u65 Z117 65)⟩,Z792,(R Z1795 u97 97),Z2682⟩,⟨⟨Z331,(R (R Z4035 u32 32) u96 96),Z331,Z331⟩,Z1038,(R (R Z2006 u104 104) u111 111),Z2948⟩,⟨Z513,Z1236,Z2179,Z3352⟩,⟨Z645,Z1428,(R Z2379 u126 126),Z3633⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3882,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z826 u96 96),Z1854,Z2733⟩,⟨⟨Z350,Z4061,Z350,Z350⟩,(R u18 Z1077 18),Z2028,Z2995⟩,⟨Z545,Z1280,Z2229,Z3465⟩,⟨Z667,(R u95 Z1485 95),Z2453,Z3697⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3919,(R u65 Z233 65),(R u65 Z233 65)⟩,Z950,Z1893,(R u62 Z2768 62)⟩,⟨⟨Z391,Z4112,Z391,Z391⟩,Z1135,Z2094,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z574,(R u82 Z1328 82),(R Z2300 u61 61),Z3506⟩,⟨Z717,(R u127 (R u95 Z1598 95) 127),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3749⟩⟩,⟨⟨⟨Z307,Z3956,Z307,Z307⟩,(R u82 Z997 82),(R u98 Z1937 98),(R Z2883 u55 55)⟩,⟨⟨(R u65 Z437 65),Z4163,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1185,(R u34 Z2125 34),(R u63 Z3270 63)⟩,⟨Z618,(R u95 Z1372 95),(R u62 Z2337 62),Z3575⟩,⟨(R u95 Z753 95),Z1764,(R (R Z2645 u119 119) u123 123),Z3793⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
