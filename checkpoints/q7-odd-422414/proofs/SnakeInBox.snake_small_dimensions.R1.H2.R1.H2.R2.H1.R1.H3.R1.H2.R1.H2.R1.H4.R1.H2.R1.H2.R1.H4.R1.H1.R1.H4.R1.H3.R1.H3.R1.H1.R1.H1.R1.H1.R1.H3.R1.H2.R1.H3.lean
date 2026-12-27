import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 12482723875) (lf 548875) (lf 548875)) (lf 62126769446929) (lf 14832836821) (lf 13872528070710125199448)) (node (node (lf 1204243) (lf 12885729344) (lf 1204243) (lf 1204243)) (lf 66524816023577) (lf 68725718605909) (lf 3326217)) (node (node (lf 120407060603019) (lf 136355683172466) (lf 120407060603019) (lf 120407060603019)) (lf 11953940565911115726914) (lf 13208364209916567142438) (lf 3318163)) (node (lf 3825606697) (lf 100949364644900102929465414) (lf 7449960551) (lf 3408255))) (node (node (node (lf 1368199) (lf 16644333688) (lf 1368199) (lf 1368199)) (lf 8855234388183685070992) (lf 66526963769417) (lf 8255266907)) (node (node (lf 86321931657363) (lf 16643981379) (lf 86321931657363) (lf 86321931657363)) (lf 9150449853405433495704) (lf 139103322218709) (lf 3440943)) (node (lf 990878240020267148) (lf 1646665) (lf 132506789404841) (lf 3539303)) (node (lf 58827831894059) (lf 53331750412305) (lf 132506990739664) (lf 123154966773776))) (node (node (node (lf 1269899) (lf 138550143057966) (lf 1269899) (lf 1269899)) (lf 1482805) (lf 123709622395033) (lf 1056831)) (node (node (lf 12282159251) (lf 16107880560) (lf 12282159251) (lf 12282159251)) (lf 12953542813) (lf 1843297) (lf 3350935)) (node (lf 417827) (lf 58829174317131) (lf 129207851638955) (lf 3441009)) (node (lf 7315267629) (lf 132506252353737) (lf 2007157) (lf 14362542104))) (node (node (node (lf 1433739) (lf 12482797626) (lf 1433739) (lf 1433739)) (lf 11437260579116744491030) (lf 104576584825608357357895706) (lf 8657969217)) (node (node (lf 972878684850667668) (lf 136354475212896) (lf 972878684850667668) (lf 972878684850667668)) (lf 1135012671294636188) (lf 106993846205060452603936802) (lf 3359055)) (node (lf 30239724216359) (lf 1679437) (lf 110016824881924623227781164) (lf 3408249)) (node (lf 11142328850567662002214) (lf 120410819158163) (lf 1135043461982617780) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 13825761358) (lf 1335431) (lf 1335431)) (lf 132503030849705) (lf 14832803989) (lf 16712114409)) (node (node (lf 5570453523) (lf 133053792796736) (lf 5570453523) (lf 5570453523)) (lf 106115288719513) (lf 68725987057741) (lf 3277079)) (node (lf 12550627467) (lf 14228750536) (lf 1908841) (lf 3473761)) (node (lf 15637749927) (lf 114912858300615) (lf 7449927727) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 105564793733166) (lf 92919001325703) (lf 92919001325703)) (lf 63225878454323) (lf 136903762043093) (lf 68727329366109)) (node (node (lf 954862087519248530) (lf 123159127523406) (lf 954862087519248530) (lf 954862087519248530)) (lf 67623924883483) (lf 139103322218653) (lf 3162419)) (node (lf 4362313753) (lf 14564270279) (lf 136904835670185) (lf 3391851)) (node (lf 129204361732267) (lf 62128917192721) (lf 1085497268139327664) (lf 133050571571216))) (node (node (node (lf 13624369291) (lf 113261912113206) (lf 13624369291) (lf 13624369291)) (lf 7852171285) (lf 9150593986187843240088) (lf 909407)) (node (node (lf 14429905047) (lf 123159932829786) (lf 14429905047) (lf 14429905047)) (lf 12550774941) (lf 70925010313297) (lf 3522881)) (node (lf 1466531) (lf 58829174300683) (lf 129758144315562) (lf 3539313)) (node (lf 1450157) (lf 8855446076609906966728) (lf 68727329415253) (lf 126454038577176))) (node (node (node (lf 1695879) (lf 123157785346106) (lf 1695879) (lf 1695879)) (lf 828762948696850582) (lf 121510733373595) (lf 3195139)) (node (node (lf 1269787) (lf 128658296356966) (lf 1269787) (lf 1269787)) (lf 4228341815) (lf 133056343859362) (lf 3490127)) (node (lf 56628540203047) (lf 7315529805) (lf 139104127639757) (lf 3506553)) (node (lf 11745452199) (lf 981902380739747986) (lf 2039991) (lf 123155772080156)))) (node (node (node (node (lf 89070240874630) (lf 15033720928) (lf 89070240874630) (lf 89070240874630)) (lf 106114751766673) (lf 14564384967) (lf 1121530463204868280)) (node (node (lf 12013707411) (lf 1753155) (lf 12013707411) (lf 12013707411)) (lf 136902151184565) (lf 123709890978005) (lf 3178789)) (node (lf 120409073868939) (lf 12027628456416746422278) (lf 66527500755017) (lf 3260771)) (node (lf 12416524425) (lf 114363102478534) (lf 111225898279995991999184976) (lf 95667175669776))) (node (node (node (lf 110512261243017) (lf 119858445107246) (lf 110512261243017) (lf 110512261243017)) (lf 63225878437907) (lf 123709622509721) (lf 14020102025499227553884)) (node (node (lf 10268893331) (lf 133054732320846) (lf 10268893331) (lf 10268893331)) (lf 11585104751532957843482) (lf 8265136760400524181660) (lf 3473719)) (node (lf 6510092317) (lf 15638077641) (lf 1925227) (lf 3539307)) (node (lf 129205167022219) (lf 123709085573321) (lf 64329148424243) (lf 10200834072))) (node (node (node (lf 918828891648401546) (lf 12214640694) (lf 918828891648401546) (lf 918828891648401546)) (lf 12416622741) (lf 52233044189211) (lf 8658067577)) (node (node (lf 5972893719) (lf 133055537627226) (lf 5972893719) (lf 5972893719)) (lf 16980123829) (lf 123709890961617) (lf 3227973)) (node (lf 1384611) (lf 120410282221707) (lf 62129722712141) (lf 3473779)) (node (lf 1433647) (lf 1728595) (lf 112434676543674628493180980) (lf 136349643374616))) (node (node (node (lf 1187857) (lf 133053390143546) (lf 1187857) (lf 1187857)) (lf 35737953558569) (lf 120960977617050) (lf 3326211)) (node (node (lf 50031738707979) (lf 138553901154406) (lf 50031738707979) (lf 50031738707979)) (lf 4362543153) (lf 893029) (lf 3293523)) (node (lf 127005338443943) (lf 15906480331) (lf 139104127393965) (lf 3375485)) (node (lf 35737416622121) (lf 6241820755) (lf 1892567) (lf 131951865233436)))) (node (node (node (node (lf 1122439) (lf 16107462768) (lf 1122439) (lf 1122439)) (lf 132504104607913) (lf 972895731106496662) (lf 8389615675)) (node (node (lf 14161207443) (lf 15435874371) (lf 14161207443) (lf 14161207443)) (lf 136901614182553) (lf 139103053766869) (lf 3162407)) (node (lf 121506572230805) (lf 118211393151111) (lf 108807456308923179341512744) (lf 3408231)) (node (lf 32438747504683) (lf 53331750412361) (lf 132507057856721) (lf 9664225296))) (node (node (node (lf 2885902347) (lf 128654538260526) (lf 2885902347) (lf 2885902347)) (lf 6863008549520194945170) (lf 136904298930389) (lf 139104597410012)) (node (node (lf 14429659287) (lf 15034138720) (lf 14429659287) (lf 14429659287)) (lf 12550758555) (lf 9298167940976408625308) (lf 3440955)) (node (lf 6510092305) (lf 15638012041) (lf 109412288176133265261609002) (lf 3342701)) (node (lf 8633913991695749628042) (lf 132505178595473) (lf 13651140116928103333938) (lf 102264782405656))) (node (node (node (lf 11745239175) (lf 133053121708086) (lf 11745239175) (lf 11745239175)) (lf 1499191) (lf 52232909905995) (lf 8658034801)) (node (node (lf 119309428007061) (lf 126458870415456) (lf 119309428007061) (lf 119309428007061)) (lf 16980025501) (lf 15101264080) (lf 3162439)) (node (lf 1482921) (lf 129207314768011) (lf 59930564993069) (lf 3277173)) (node (lf 34637770743847) (lf 12470404363979179180050) (lf 139104933028053) (lf 95667980976156))) (node (node (node (lf 14026940553) (lf 113262583201856) (lf 14026940553) (lf 14026940553)) (lf 66524279136281) (lf 53332555817045) (lf 3482023)) (node (node (lf 14698127515) (lf 138554169589866) (lf 14698127515) (lf 14698127515)) (lf 581699) (lf 57731273482311) (lf 3440987)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 7584211051) (lf 3473789)) (node (lf 62126769446959) (lf 14564368595) (lf 2039929) (lf 11677319203))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106114751783085) (lf 16443449557) (lf 13872528070710125199416)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 106115288719541) (lf 68725718605853) (lf 3375377)) (node (node (lf 120409073885339) (lf 138554706460786) (lf 120409073885339) (lf 120409073885339)) (lf 1679561) (lf 13208364209366475784230) (lf 3375457)) (node (lf 7046897705) (lf 12322920488879407095882) (lf 7449960527) (lf 3441023))) (node (node (node (lf 1630343) (lf 16912769148) (lf 1630343) (lf 1630343)) (lf 1466419) (lf 66526963769369) (lf 8255266875)) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 123709890928797) (lf 3457327)) (node (lf 1269911) (lf 5436416071) (lf 136905372803273) (lf 3178857)) (node (lf 58827026554891) (lf 62127843434513) (lf 132506990739632) (lf 126453501706256))) (node (node (node (lf 1400971) (lf 102266795671606) (lf 1400971) (lf 1400971)) (lf 3825639475) (lf 136904298930329) (lf 1007727)) (node (node (lf 14429642899) (lf 16242098290) (lf 14429642899) (lf 14429642899)) (lf 16980123835) (lf 53332690051161) (lf 3375425)) (node (lf 811043) (lf 58829040082955) (lf 129758144512202) (lf 3457393)) (node (lf 11879686315) (lf 123709085524113) (lf 68727597867123) (lf 119856968712216))) (node (node (node (lf 1695883) (lf 113262180548666) (lf 1695883) (lf 1695883)) (lf 12416639143) (lf 104576584825607806998102042) (lf 8657838145)) (node (node (lf 7969822186296669536392) (lf 138553498501216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362592315) (lf 106994141370980030466244642) (lf 3408207)) (node (lf 56628003282983) (lf 5436448843) (lf 139104396091627) (lf 3424633)) (node (lf 11142328850567594852390) (lf 133605361377491) (lf 2040051) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 1753123) (lf 1204363) (lf 1204363)) (lf 106114751783057) (lf 16443416725) (lf 16712114393)) (node (node (lf 82814444134824463330082835) (lf 136352327729216) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 136902151184567) (lf 68725987057693) (lf 3293463)) (node (lf 14698111115) (lf 1630279) (lf 66528037642343) (lf 3490145)) (node (lf 12416589993) (lf 14027448523) (lf 7449731119) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 11677491246) (lf 92919001391241) (lf 92919001391241)) (lf 32439284424723) (lf 119311441764505) (lf 114852675792889672658419804)) (node (node (lf 1237015) (lf 126457662455886) (lf 1237015) (lf 1237015)) (lf 11584834533905444192282) (lf 139103053717661) (lf 3359031)) (node (lf 6509797401) (lf 15638012103) (lf 1117024664621465768) (lf 3441003)) (node (lf 129205167038635) (lf 123709085573325) (lf 1990771) (lf 136349106503696))) (node (node (node (lf 13624500363) (lf 14362787894) (lf 13624500363) (lf 13624500363)) (lf 12416622771) (lf 9150562459341049888920) (lf 909375)) (node (node (lf 7896026202252887867526) (lf 126458467762266) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 16980074669) (lf 6510321745) (lf 3547567)) (node (lf 1859747) (lf 120410416455883) (lf 129207784521898) (lf 3359091)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 64329148440629) (lf 128653061865496))) (node (node (node (lf 13892968583) (lf 126456320278586) (lf 13892968583) (lf 13892968583)) (lf 1515577) (lf 120410684874907) (lf 3219847)) (node (node (lf 32437539397651) (lf 131956831289446) (lf 32437539397651) (lf 32437539397651)) (lf 4228341807) (lf 133056612294818) (lf 3539279)) (node (lf 56628003266567) (lf 7315628109) (lf 139104127639725) (lf 3539321)) (node (lf 96768768688294) (lf 1089988771796639890) (lf 1990887) (lf 10469810204)))) (node (node (node (node (lf 1105927) (lf 15435874339) (lf 1105927) (lf 1105927)) (lf 132504104607917) (lf 14564384919) (lf 8389615731)) (node (node (lf 14161191059) (lf 14630469699) (lf 14161191059) (lf 14161191059)) (lf 106115288604825) (lf 123709890977997) (lf 3195173)) (node (lf 8043618171440365453450) (lf 118211393167559) (lf 66527500754985) (lf 3309923)) (node (lf 15637881001) (lf 1712209) (lf 111225898279995991999184944) (lf 100065222246416))) (node (node (node (lf 900812294115631238) (lf 123156980039726) (lf 900812294115631238) (lf 900812294115631238)) (lf 92487031301390908245950482) (lf 136903762043081) (lf 16980549869)) (node (node (lf 118207768879251) (lf 136353267253326) (lf 118207768879251) (lf 118207768879251)) (lf 94905178124557991190806554) (lf 9298167940976811344028) (lf 3522871)) (node (lf 4362280977) (lf 14027399305) (lf 59930565173291) (lf 3178861)) (node (lf 6862972516324592599178) (lf 132505178595529) (lf 13651140117479000129618) (lf 10939990040))) (node (node (node (lf 918828892453707914) (lf 126456051843126) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443187381) (lf 51133398278219) (lf 8658067569)) (node (node (lf 119307280507029) (lf 136354072559706) (lf 119307280507029) (lf 119307280507029)) (lf 12953428125) (lf 123709823844560) (lf 3260741)) (node (lf 1417379) (lf 129207314800843) (lf 62129722712109) (lf 3506547)) (node (lf 26941189349415) (lf 63228026200147) (lf 112434676557187076642734132) (lf 138548666662936))) (node (node (node (lf 10035389090457605734408) (lf 136351925076026) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 35737953558553) (lf 120960977551514) (lf 3350935)) (node (node (lf 10537361555) (lf 131957099724906) (lf 10537361555) (lf 10537361555)) (lf 11806492703664705568816) (lf 958565) (lf 3342675)) (node (lf 127005875364007) (lf 14832771277) (lf 1080994218401956012) (lf 3391869)) (node (lf 26941189333009) (lf 7852433491) (lf 1892535) (lf 133051376877596)))) (node (node (node (node (lf 10134560903) (lf 16241279011) (lf 10134560903) (lf 10134560903)) (lf 132503030800529) (lf 1777753) (lf 8255332459)) (node (node (lf 12013756563) (lf 15704342595) (lf 12013756563) (lf 12013756563)) (lf 9150449853405433594024) (lf 121510733455517) (lf 3162411)) (node (lf 14832345243) (lf 963883583378350214) (lf 108807751488355205353373736) (lf 3424615)) (node (lf 58827026571307) (lf 62127843434569) (lf 132507057856689) (lf 113259361976336))) (node (node (node (lf 5033385995) (lf 131953073193006) (lf 5033385995) (lf 5033385995)) (lf 8929061901273753084066) (lf 123709622493337) (lf 1056891)) (node (node (lf 100615582834823) (lf 1753189) (lf 100615582834823) (lf 100615582834823)) (lf 102816283967642) (lf 6510338139) (lf 3473723)) (node (lf 1297089473536000016) (lf 8560262142083443769480) (lf 109412288176133265261412394) (lf 3285391)) (node (lf 1417261) (lf 132506252353741) (lf 134706483716307) (lf 105563317338136))) (node (node (node (lf 13892722823) (lf 136351656640566) (lf 13892722823) (lf 13892722823)) (lf 11437260579666835947558) (lf 52232909905947) (lf 8658034785)) (node (node (lf 119309428007049) (lf 128657893703776) (lf 119309428007049) (lf 119309428007049)) (lf 16979959965) (lf 123709823844560) (lf 3211591)) (node (lf 1482925) (lf 981897982156300426) (lf 68727060930637) (lf 3342709)) (node (lf 61026049810471) (lf 120410953392339) (lf 139104933028021) (lf 100066027552796))) (node (node (node (lf 14027202705) (lf 14362869824) (lf 14027202705) (lf 14027202705)) (lf 66524816023605) (lf 53332555817037) (lf 3514795)) (node (node (lf 102814874558611) (lf 133057014022256) (lf 102814874558611) (lf 102814874558611)) (lf 614467) (lf 57731273482279) (lf 3473755)) (node (lf 8486322021408760414342) (lf 14832738445) (lf 7584211047) (lf 3539325)) (node (lf 62125695688721) (lf 14832804051) (lf 66528306077785) (lf 11678277678))))) (node (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (lf 132503030849709) (lf 14564368533) (lf 13872528070710125068344)) (node (node (lf 3422773267) (lf 128655746220096) (lf 3422773267) (lf 3422773267)) (lf 101717107974297) (lf 68725987057749) (lf 3391763)) (node (node (lf 12550627475) (lf 138555109113976) (lf 12550627475) (lf 12550627475)) (lf 1745097) (lf 15638257831) (lf 3408225)) (node (lf 11879653543) (lf 12322920488879407095878) (lf 7449960495) (lf 3473791))) (node (node (node (lf 9740205152083657170950) (lf 100067235512366) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 32439284441139) (lf 66526426767385) (lf 8255135803)) (node (node (lf 117108525670547) (lf 14362984526) (lf 117108525670547) (lf 117108525670547)) (lf 32439015923739) (lf 139103322218701) (lf 3506479)) (node (lf 1261718) (lf 7047028807) (lf 136905372803241) (lf 3211625)) (node (lf 58827831861259) (lf 62128917192777) (lf 132506990543024) (lf 128652524994576))) (node (node (node (lf 1663115) (lf 105565330604086) (lf 1663115) (lf 1663115)) (lf 7852171315) (lf 136903761928345) (lf 1007711)) (node (node (lf 12282159239) (lf 16644751480) (lf 12282159239) (lf 12282159239)) (lf 12550840477) (lf 53332555800657) (lf 3440961)) (node (lf 1368227) (lf 58829979639883) (lf 129758144512170) (lf 3482023)) (node (lf 1417387) (lf 132505178546321) (lf 66528306159701) (lf 123155503644696))) (node (node (node (lf 13892968587) (lf 14362820666) (lf 13892968587) (lf 13892968587)) (lf 12416639127) (lf 121510733439179) (lf 3162371)) (node (node (lf 972878684850667656) (lf 16241279077) (lf 972878684850667656) (lf 972878684850667656)) (lf 4362592311) (lf 133606435250403) (lf 3440975)) (node (lf 56628540153895) (lf 6241755211) (lf 132507057873101) (lf 3449251)) (node (lf 11879702699) (lf 120410953375891) (lf 2040039) (lf 14362574876)))) (node (node (node (node (lf 1335435) (lf 1753251) (lf 1335435) (lf 1335435)) (lf 132504104607919) (lf 9003002018649834406036) (lf 16712016089)) (node (node (lf 10134659219) (lf 138551351017536) (lf 10134659219) (lf 10134659219)) (lf 101717107875993) (lf 68725718556701) (lf 3178785)) (node (lf 14698373275) (lf 56630151028807) (lf 62129454243913) (lf 3514795)) (node (lf 11879653513) (lf 14027448519) (lf 1974385) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 113261375242286) (lf 110511187435657) (lf 110511187435657)) (lf 63225878470707) (lf 123709622509769) (lf 14020102025499227619436)) (node (node (lf 30238247673875) (lf 128656685744206) (lf 30238247673875) (lf 30238247673875)) (lf 11585104751532957909034) (lf 139103053652125) (lf 3408183)) (node (lf 4362313745) (lf 13490512009) (lf 1080992019110232232) (lf 3457387)) (node (lf 102816082649227) (lf 132505178595533) (lf 67627817787491) (lf 138548129792016))) (node (node (node (lf 112710479093899) (lf 119858981978166) (lf 112710479093899) (lf 112710479093899)) (lf 1482931) (lf 1794139) (lf 778303)) (node (node (lf 1253401) (lf 128657491050586) (lf 1253401) (lf 1253401)) (lf 16980074653) (lf 6510288977) (lf 3178821)) (node (lf 368681) (lf 129206509478091) (lf 1941613) (lf 3391859)) (node (lf 1417357) (lf 8855378520966094717072) (lf 68727597867093) (lf 131951596797976))) (node (node (node (lf 1695919) (lf 128655343566906) (lf 1695919) (lf 1695919)) (lf 35737953558581) (lf 120960977617098) (lf 3285391)) (node (node (lf 50031738724379) (lf 133056342933606) (lf 50031738724379) (lf 50031738724379)) (lf 4228309039) (lf 827491) (lf 3162451)) (node (lf 88858040197222780681601030) (lf 14027432139) (lf 139104396091597) (lf 3187075)) (node (lf 1450033) (lf 1089990970819895442) (lf 1990871) (lf 126454307012636)))) (node (node (node (node (lf 4764917767) (lf 15436374118) (lf 4764917767) (lf 4764917767)) (lf 132503030833297) (lf 14430134471) (lf 8389615723)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 136902151184553) (lf 139103322218715) (lf 3309861)) (node (lf 1286173) (lf 118210990497927) (lf 66528037642313) (lf 3342691)) (node (lf 15637749897) (lf 53331750412365) (lf 111225898279995991998988336) (lf 102264245534736))) (node (node (node (lf 900812294652502150) (lf 11677769774) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816619585683) (lf 119311441666201) (lf 16980549853)) (node (node (lf 10268893319) (lf 138552290541646) (lf 10268893319) (lf 10268893319)) (lf 12550824107) (lf 9298167940976811278492) (lf 3359035)) (node (lf 6509764625) (lf 15638143177) (lf 59930564976683) (lf 3244397)) (node (lf 8633859947400709554314) (lf 132506252353743) (lf 13651140117479000129586) (lf 95667712540696))) (node (node (node (lf 1187979) (lf 128655075131446) (lf 1187979) (lf 1187979)) (lf 1482901) (lf 51133398278171) (lf 8658067553)) (node (node (lf 119307280507017) (lf 138553095848026) (lf 119307280507017) (lf 119307280507017)) (lf 16980123821) (lf 15101296856) (lf 3293509)) (node (lf 1482915) (lf 120410416439435) (lf 68726792478797) (lf 3539315)) (node (lf 61026184060971) (lf 63228026183699) (lf 139104933028083) (lf 10469269532))) (node (node (node (lf 14026940557) (lf 138550948364346) (lf 14026940557) (lf 14026940557)) (lf 66524816023607) (lf 120410617757850) (lf 3416479)) (node (node (lf 10537361547) (lf 133056611369066) (lf 10537361547) (lf 10537361547)) (lf 12953526449) (lf 1892455) (lf 3359067)) (node (lf 127005338427527) (lf 15906513101) (lf 1135037413930401964) (lf 3416479)) (node (lf 62125695688745) (lf 7852466261) (lf 1761463) (lf 136349911810076)))) (node (node (node (node (lf 11208302727) (lf 16241680498) (lf 11208302727) (lf 11208302727)) (lf 132504104607889) (lf 66526963769429) (lf 8255332443)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 9150449853405433594008) (lf 139103053766861) (lf 3359023)) (node (lf 14832345237) (lf 1035941177416278150) (lf 136905372803303) (lf 3457383)) (node (lf 58827831877675) (lf 44535523123217) (lf 132507057660081) (lf 14362476560))) (node (node (node (lf 5033517067) (lf 133052584837166) (lf 5033517067) (lf 5033517067)) (lf 8929043885775664726162) (lf 136903762026649) (lf 1056879)) (node (node (lf 118207768879239) (lf 15436791910) (lf 118207768879239) (lf 118207768879239)) (lf 12953542837) (lf 6510338127) (lf 3506491)) (node (lf 319523) (lf 1663051) (lf 109412288176132714901618730) (lf 3375473)) (node (lf 3288703019) (lf 123709085556881) (lf 16309313747) (lf 10201096216))) (node (node (node (lf 1433745) (lf 138550679928886) (lf 1433745) (lf 1433745)) (lf 11437260579666835947542) (lf 104576584825608357357961290) (lf 8658034753)) (node (node (lf 828746454143238280) (lf 131956428636256) (lf 828746454143238280) (lf 828746454143238280)) (lf 1135012671697354924) (lf 1859683) (lf 3260743)) (node (lf 98967590600866) (lf 1053955576194228362) (lf 68727060930605) (lf 3252619)) (node (lf 91277957943850287122169894) (lf 118211795902611) (lf 1117027414004367540) (lf 102265050841116))) (node (node (node (lf 114910844559497) (lf 119859653066816) (lf 114910844559497) (lf 114910844559497)) (lf 66524279119897) (lf 68725987057755) (lf 3547567)) (node (node (lf 120407060603027) (lf 136355548954736) (lf 120407060603027) (lf 120407060603027)) (lf 680003) (lf 13208364209916567371846) (lf 3490139)) (node (lf 1384489) (lf 8707854109071898132620) (lf 7584211023) (lf 3359103)) (node (lf 62126769446953) (lf 16443416787) (lf 66528306077753) (lf 12214255651))))) (node (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 106114751783081) (lf 16443482325) (lf 13872528070709319761976)) (node (node (lf 5570256915) (lf 131954281152576) (lf 5570256915) (lf 5570256915)) (lf 106115288719529) (lf 53332555767837) (lf 3162391)) (node (lf 14698111123) (lf 1745101) (lf 1044962122311188646) (lf 3440993)) (node (lf 12416524455) (lf 12322920488879339946054) (lf 7449927759) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 102266258800686) (lf 84122371432583) (lf 84122371432583)) (lf 63225610018867) (lf 123709622509781) (lf 2072701)) (node (node (lf 954862087250813074) (lf 119860592590926) (lf 954862087250813074) (lf 954862087250813074)) (lf 67623924949035) (lf 123709890863261) (lf 3522863)) (node (lf 1946361873) (lf 14027399367) (lf 132506789159081) (lf 3359083)) (node (lf 90067113590792198824411146) (lf 62127843385361) (lf 132506722107568) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 12214362166) (lf 11476885643) (lf 11476885643)) (lf 7852204085) (lf 9150593986187843240136) (lf 1007679)) (node (node (lf 14429642887) (lf 16913186940) (lf 14429642887) (lf 14429642887)) (lf 16980074677) (lf 6510321753) (lf 3473729)) (node (lf 1400995) (lf 50033081278475) (lf 1062978719843958954) (lf 3506545)) (node (lf 15906218155) (lf 132506252353681) (lf 66528306159669) (lf 10201374744))) (node (node (node (lf 1433735) (lf 119859250413626) (lf 1433735) (lf 1433735)) (lf 12282388647) (lf 121510733439131) (lf 3187075)) (node (node (lf 972878684850651272) (lf 16643981413) (lf 972878684850651272) (lf 972878684850651272)) (lf 4362592303) (lf 128658297348258) (lf 3457359)) (node (lf 30239724199943) (lf 5167996941) (lf 132507057873069) (lf 3473785)) (node (lf 11879702695) (lf 133605361344659) (lf 2040023) (lf 119857237147676)))) (node (node (node (node (lf 1335443) (lf 14631067738) (lf 1335443) (lf 1335443)) (lf 132503030849681) (lf 14564384979) (lf 136905641238745)) (node (node (lf 10403094675) (lf 13825065027) (lf 10403094675) (lf 10403094675)) (lf 106115288703129) (lf 105181121517887267174711324) (lf 3326241)) (node (lf 120409073868947) (lf 56630151012359) (lf 62129454243881) (lf 3162467)) (node (lf 15637815465) (lf 13893198023) (lf 62129722499121) (lf 10939924496))) (node (node (node (lf 110512261177481) (lf 14362722350) (lf 110512261177481) (lf 110512261177481)) (lf 63225610002451) (lf 136904298930391) (lf 14020102025499227619420)) (node (node (lf 1252013892092182534) (lf 131955220676686) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 11585104751532957909018) (lf 9298167940976811344076) (lf 3424567)) (node (lf 6509797393) (lf 14564335817) (lf 1117020816129196200) (lf 3506539)) (node (lf 129205167055019) (lf 114912858316945) (lf 64329148555347) (lf 85772107743256))) (node (node (node (lf 112711552868493) (lf 123157516910646) (lf 112711552868493) (lf 112711552868493)) (lf 1515701) (lf 52233044189267) (lf 14093889000143992897598)) (node (node (lf 3825410071) (lf 131956025983066) (lf 3825410071) (lf 3825410071)) (lf 12953493661) (lf 106390194929471084095537232) (lf 3195205)) (node (lf 10773348927599370633250) (lf 129207314784459) (lf 68727060930667) (lf 3424627)) (node (lf 1941677) (lf 8855446076609772716176) (lf 68727597867061) (lf 133051108442136))) (node (node (node (lf 927837190414745734) (lf 131953878499386) (lf 927837190414745734) (lf 927837190414745734)) (lf 66524279136309) (lf 990912328639266970) (lf 3293443)) (node (node (lf 50031738707987) (lf 136354877866086) (lf 50031738707987) (lf 50031738707987)) (lf 1581121) (lf 860261) (lf 3277139)) (node (lf 100617059377319) (lf 14832738507) (lf 139104396091565) (lf 3219847)) (node (lf 35737416622125) (lf 1744981) (lf 1990839) (lf 128653330300956)))) (node (node (node (node (lf 4765048839) (lf 15704809578) (lf 4765048839) (lf 4765048839)) (lf 106114751733905) (lf 14430134423) (lf 8389615707)) (node (node (lf 12013723795) (lf 827459) (lf 12013723795) (lf 12013723795)) (lf 136902151184537) (lf 123709890977949) (lf 3326245)) (node (lf 10537361557) (lf 127008023109831) (lf 66528037642281) (lf 3359079)) (node (lf 1400875) (lf 62127843434573) (lf 111225898279995991730552880) (lf 105562780467216))) (node (node (node (lf 1138699) (lf 126455514972206) (lf 1138699) (lf 1138699)) (lf 133603213598867) (lf 136903762043033) (lf 16980484317)) (node (node (lf 12282175639) (lf 14631485530) (lf 12282175639) (lf 12282175639)) (lf 12550824091) (lf 9298154428528259072156) (lf 3391803)) (node (lf 6510092313) (lf 14564270217) (lf 109412288176133265261609034) (lf 3309933)) (node (lf 8633913990596238000266) (lf 123709085573265) (lf 13651140117478999998514) (lf 100065759117336))) (node (node (node (lf 1187975) (lf 131953610063926) (lf 1187975) (lf 1187975)) (lf 2007221) (lf 51133398212635) (lf 8658067521)) (node (node (lf 119309428007063) (lf 15033213024) (lf 119309428007063) (lf 119309428007063)) (lf 16980123805) (lf 15101296848) (lf 3342661)) (node (lf 1417385) (lf 129206509461643) (lf 68726792478765) (lf 3228021)) (node (lf 61026184060967) (lf 12470512453668838203458) (lf 139104664576213) (lf 10940022812))) (node (node (node (lf 11879456905) (lf 12885450816) (lf 11879456905) (lf 11879456905)) (lf 66524279136297) (lf 1810525) (lf 3449251)) (node (node (lf 12550643867) (lf 136355146301546) (lf 12550643867) (lf 12550643867)) (lf 12953518256) (lf 61029942616163) (lf 3391835)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 1135039063399170220) (lf 3441021)) (node (lf 35737416622097) (lf 7852499029) (lf 1117025763931635894) (lf 138548935098396)))) (node (node (node (node (lf 1237127) (lf 16643981347) (lf 1237127) (lf 1237127)) (lf 7084346957107568115856) (lf 53332287332377) (lf 8255332411)) (node (node (lf 14161436819) (lf 16241279043) (lf 14161436819) (lf 14161436819)) (lf 9150418326558640242840) (lf 139103053766813) (lf 3408175)) (node (lf 14832345229) (lf 1035945575462789254) (lf 132506789404873) (lf 3506535)) (node (lf 32438747488267) (lf 62128917192783) (lf 132506789224625) (lf 119856431841296))) (node (node (node (lf 1155211) (lf 136351119769646) (lf 1155211) (lf 1155211)) (lf 8929061900174174208146) (lf 136904298930377) (lf 1056863)) (node (node (lf 118209782161559) (lf 15705227370) (lf 118209782161559) (lf 118209782161559)) (lf 12953542829) (lf 6376087631) (lf 3522875)) (node (lf 352291) (lf 50033081294923) (lf 130307900334251) (lf 3408241)) (node (lf 7315234859) (lf 132505178579089) (lf 1099011914909499570) (lf 113259898847256))) (node (node (node (lf 1695889) (lf 105565599039546) (lf 1695889) (lf 1695889)) (lf 11437260579666835849238) (lf 104576584825608357357961242) (lf 8657969249)) (node (node (lf 972861642219094152) (lf 133055940280416) (lf 972861642219094152) (lf 972861642219094152)) (lf 1135009372759752860) (lf 63229100089443) (lf 3342663)) (node (lf 1368103) (lf 1053962173263995018) (lf 110016382146554406048989228) (lf 3375481)) (node (lf 11142328850567662002218) (lf 133605361361107) (lf 1135041812513849524) (lf 105563585773596))) (node (node (node (lf 936845489248239752) (lf 123158187999296) (lf 936845489248239752) (lf 936845489248239752)) (lf 66524816023593) (lf 53332555816989) (lf 3383707)) (node (node (lf 102814874558603) (lf 138554572243056) (lf 102814874558603) (lf 102814874558603)) (lf 811075) (lf 13208364209916567371814) (lf 3244381)) (node (lf 3825541159) (lf 1695823) (lf 7584210991) (lf 3383707)) (node (lf 62125695639569) (lf 14295916693) (lf 66528305946681) (lf 12215148598))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241e3d081fb1065 0x24260fd82011051 0x24243c881f90f2d 0x15f425e83809213) (w 0x15f4455490b873e 0xbfc27e490d8af6 0x50c27f490f85f2 0xcbc1844911827a)) (q (w 0x245648485969227 0x245e475857f106d 0x245c2bd85891075 0x24663bf8716922f) (w 0x238248dc7650d41 0x1b0a48ec8d90a16 0x19f4364491f8efe 0x24863b287628d93))) (q (q (w 0x248e3b187650e81 0x249e30189258b2e 0x1a72494c4350611 0xb94412492b8efe) (w 0x142c300492d85ce 0x19fc3be864e925f 0x24ce3bf875e9263 0x24d633b87630c09)) (q (w 0x1df249bc77f0e05 0x1dfc35a49398efe 0x24f609c87a29277 0x1d7a49fc6790e39) (w 0x250632789399272 0x1a724a1c92f0af6 0x24cc355491f923e 0x25161a9846c9267)))) (q (q (q (w 0x251e00f80450021 0x1cf24a4c36d1225 0x25363be894b8efe 0x7724a7c1390f49) (w 0x2494497495182d2 0x254e495873c924b 0x2556467847f0fe1 0x20a23c3c7870c9d)) (q (w 0x188c433495785d6 0xb9442149598c42 0x12ec45b495b85c6 0x142c48a495d9172) (w 0x257e0d081de922b 0x258617382e3104d 0x258e3ce83170f45 0x25960a482370021))) (q (q (w 0x96a354c76d0d51 0x94c2f0496784ea 0x77448f82f284a7 0x25ae17581f912d3) (w 0x164a38bc94b0e2d 0x153c28586071246 0x8e24b6c5810ca2 0x24ec361496f8496)) (q (w 0x12544464971855a 0x16824b9c87d10fe 0xfe44a449758ac6 0x11cc23884d509ae) (w 0x2234160887492ef 0x25ee147815c92f3 0x13624bec44301cd 0xb3442f497f8882))))) (q (q (q (q (w 0x13624bcc97905ae 0x2e40924981876a 0x212a4c2c82f1307 0x261e09280b70172) (w 0x424c4c06d1149 0x2636030898b901a 0x263e21880b901bd 0x2646412806d1091)) (q (w 0x1ffc4c9c0610021 0x264c4204995904a 0x19fc3b849939046 0x2e421a80de932f) (w 0x266e386870a9333 0xbda373c7450dcd 0xf0426c499d8432 0x1ba638686e8933f))) (q (q (w 0x19dc35746a58d4a 0x3f408080109343 0x1bd63bf86f481fb 0x268e433861710e9) (w 0x1ada33dc67b0d79 0x19ec37e46bd8eea 0x217c33188688cf7 0x269e32b88e2934b)) (q (w 0x26a6464866310f9 0x3f640180fd10cd 0x3fc4d5c80f0021 0x3f607e810301f6) (w 0x1dc24d6c98312b9 0x208c00849af8dea 0x26ce40280109363 0x424dac8110021)))) (q (q (q (w 0x72416f49b79006 0x1b5a4ddc2f71373 0x26f634b83010ce6 0x12844dfc3b10611) (w 0x270626a84d9094a 0x26fa4e1c3170721 0xf9400849c58926 0x1e0e3c1864e938f)) (q (w 0xc2425283ab09ad 0x27264e084410876 0x272e25284a10611 0x24a24bdc29312f5) (w 0x5cc0f5442b8856 0x20c403688a69253 0x273e25f88b6939b 0x12fc4e8c9c91149))) (q (q (w 0x26ac03188a693a7 0x275e33c86a293ab 0x22a2363c6c703c2 0x424ecc9b500c6) (w 0x276e40688a500c6 0x276c4eec4bd1171 0x49405880b913b7 0x2786495877093bf)) (q (w 0x278e33f869d03c1 0x2796454806d1065 0x20ba4e3c9c708e9 0x27a645289e780da) (w 0x21e44f5c3ab0611 0x41c085801093db 0x12fc40688b713df 0x238c25d88d493e3)))))) (q (q (q (q (q (w 0x27d63bf86aa93e7 0x11b24fbc0b91315 0x27e624a84d71292 0xc242ee83750c71) (w 0x165c33e874893f7 0x27fe3ff801093fb 0x193c35187450f09 0xa2405b80dc8d47)) (q (w 0x280e33e86a69403 0x21ec42582751189 0x281e24e8308940b 0x2382504c7750ee5) (w 0x282e427887f04ea 0x20bc15e820702b9 0x28360e48865101a 0x283e42489c910b9))) (q (q (w 0x208c420820302b9 0x284e15f897a9423 0x18ba50ac8430ffe 0x81c4204a178c26) (w 0x20340ae4a119422 0x286e36683009433 0x572411c82302b9 0x200c43a8a1d85aa)) (q (w 0x284250fc28f0526 0x1a5a510c85d05da 0x20a2339c14f0ce6 0x21144d982ed00c2) (w 0x288e05881248d2f 0x217c34b8a25820a 0x289e03189b28d2f 0x28a603180611059)))) (q (q (q (w 0x43408481051355 0x28b60d781ea9457 0x20a2513ca2710f1 0x21140368a2f85da) (w 0xb944c84a3190f2 0x42518ca3105ce 0x1522519c109020a 0x1af43564a35835e)) (q (w 0x28e64cb86e0946f 0x1efa51dc4e50a89 0x49251ec7b500da 0x1dfc3704a3f820e) (w 0x1bde3ba86f69483 0x2314521c651118d 0x195c328888a948b 0x292632e88c4948f))) (q (q (w 0x23fa4bec29712f9 0x222a525c8b5076a 0x2382526c6590cc2 0x2382527c6550ca2) (w 0x222a528c6590cbe 0x2382529c87f0cb6 0x294e52986630cba 0x2956427865b10b5)) (q (w 0x28764088a1d11c5 0x272a48dc91b0d5d 0x4740544a578a3e 0xc2208ec2550812) (w 0x296626b839106de 0x256443686251199 0x296e1d58a5892b3 0x135452ec08d0239))))) (q (q (q (q (w 0x2a252fc0e701ca 0x954530c08f022e 0x280452f8125080a 0x21e252fc289016e) (w 0x165a531c8290b16 0x1fec00847178e2e 0x102408c80a894cb 0x161c45e4a67811e)) (q (w 0x20240084a69914a 0x236432d88ee94d7 0x5e60a2817894db 0x16942d183310a5d) (w 0x237432d88fc94df 0xcd42d34a5194a2 0x19e43a14a71865e 0x23cc2c2883a8e87))) (q (q (w 0x15fc2bc883894e7 0x161446d4a7394e6 0x120c4644a759066 0x152253bc7e911c6) (w 0x15da53cc1c5039e 0x1dfc3934a7b86ea 0x181a53fc75f14fb 0x2a0e2c88a819246)) (q (w 0x21a4542c1a10561 0x193432280e9021a 0xa840ac829c950f 0x55c0ad829e853b) (w 0x2a263b2874e8543 0x2a2e1ba81c70ae9 0x20cc2d385a303d6 0x24740af816911ba)))) (q (q (q (w 0x1ab4301825b0a12 0x1d3433f86750ebe 0x191431f85b50e96 0x236c46c84df0c9a) (w 0x2a3647088e30b86 0x5a446e820d1065 0x1ab4301825b123a 0x1d3433f86750ebe)) (q (w 0x18fc2da8a8d0e96 0x236426f864d0c8a 0x238447185c311b6 0x2a462d188dc951f) (w 0x15d2549c54d0a9e 0x11b42d385a306e6 0xf4448e88c911ba 0x16cc301833d08b2))) (q (q (w 0x1c9c3a587610a6e 0x1dc43b9867f0cea 0xa7c0c98a930c5a 0x18fc15082f5049e) (w 0x236426f86490c8a 0x238447185c311b6 0x17b446f826b0be2 0x21a450988b90bea)) (q (w 0x20441358a8f045a 0x237c2fa884f0be2 0x180a22cc8b90bda 0x153c48e853914fe) (w 0x238432486450c7e 0x1dfe3bf874a9427 0x17d40c5824f0535 0x64c5374a8f9172))))))) (q (q (q (q (q (q (w 0x14e446e854d1526 0x9ac32486451426 0x55c07b82e09527 0xb8615d824f0536) (w 0x14242d38a8b0b45 0x1c9c33f875f0c06 0x65c5098a9311ba 0x88c116886905c2)) (q (w 0x170c22c8a8f151a 0x213c46c88df09be 0x236c2fa85f10bda 0x18fc45c88e111c6) (w 0x15342d1445984d6 0x180c26185090c56 0x1d7c322863f0c0a 0x43409244c38ee2))) (q (q (w 0x15d2509c0b90e4f 0x2a2e2d385a306ea 0x14bc2d34a8f8326 0x15d418183751527) (w 0x2a562f88a8f14de 0x12f425d810d1399 0x51c02381b503a2 0x17d414e84591306)) (q (w 0x55c0ad829a952f 0x2a6e1b7835c9533 0x1b454ec47108ea 0x2a860e889cd153f) (w 0x2a5e2fa8a99152d 0x2a6454b8043036d 0x6d254bc1470bea 0x10c0368aa3838a)))) (q (q (q (w 0x12f454b88a5028e 0x62c10f4a9788b2 0x5a40d0896a954b 0x20b443188ad115e) (w 0x18fc43c88491156 0x55414d4aa78c92 0x92c11e4aa982a2 0x2aa42f682e1020a)) (q (w 0x1a4008424b8bea 0x2aa62fa8aa905c3 0x15c5528a95154d 0x9ac5548a6b00ce) (w 0x17c40208459097a 0x17d454c8a970496 0x17c09c879e8497 0x92c08388a710fa))) (q (q (w 0x92e22c84bd0976 0x2034452810705c1 0x12f4020824b12ba 0x4e43ce424b88b2) (w 0x2a5602f845910f6 0x2aa454bc0c30249 0x2a561258063152a 0x22942fa89830539)) (q (w 0x4e443e4a99897a 0x2a5454c4aa78f3e 0x1062125c4590496 0x2a661c78a958856) (w 0x1ab2554ca7d0ee1 0x1d2a555c74d0eea 0x16d44cbc62f132e 0x191431f822d155b))))) (q (q (q (q (w 0x1f5c558c48b155f 0x277c08680f91006 0x207414f85c309be 0x5543ff8815102e) (w 0x12ec4ea801102a2 0x1a40318459097a 0x2ace2f685f10bea 0xe3c25c84010831)) (q (w 0xf9423a84710696 0x49225cc0c3020e 0x2abc4338ab5820a 0x1f9c2e184df0916) (w 0x233442688cb11a2 0x17d422c84bb0972 0x2acc06185ed0be2 0x12e407981248973))) (q (q (w 0xcea25ccab30186 0x93c14f81910326 0xe2c24d83090892 0x11d4238834b071e) (w 0x41c09282650132 0x112612782de8677 0x112224dc75f0c0d 0x25c15081b50576)) (q (w 0xcec406806d04ca 0x1a44c5810713be 0x1dda132c95d00c6 0xcee3b1862f0cee) (w 0x262c08382650249 0x18c03484b912ba 0x11c40218a9a84cb 0x218c08682bb08ea)))) (q (q (q (w 0x16cc111822d07a2 0x84c26144b98b6a 0x142c3df88af12f6 0x1d7c30286030846) (w 0x137c25c874b0cfe 0x212445588b10b86 0x22b42fa85f10bda 0x99440488a5114e)) (q (w 0x12ec13586450c7e 0x92e1258459097a 0x31c132c0c30021 0x17c42f688ec8987) (w 0x22f42f588c28ec7 0x2a0a54dc76312f7 0x192431f854f0a16 0x2ace50487609507))) (q (q (w 0x28fa55bc6030c56 0x1a44d88a3f8186 0x22d44638ab980c6 0x12f41258abb93e6) (w 0x28fc008424b88b2 0x2afe0318069157b 0x208445988c511a6 0x116425d84bd0496)) (q (w 0x88c15d88648497 0x78c12d81970342 0x1934324869d0d56 0x78c48d825a88b3) (w 0x246e48d81e29583 0x2b0e11681a11581 0xa540ae82bf10ca 0x1e7409c887b0522)))))) (q (q (q (q (q (w 0x2294425816900be 0x230c45c880d117e 0x9ac3268649117a 0x27a42f185e50bd2) (w 0x2b0a562c5e713ba 0xaea561c64d0c92 0x2b141254ac79546 0x1a45198ac68497)) (q (w 0x10c5514ac580c6 0x12fc4644ac78576 0x2b140868ac99152 0x1992565c811158e) (w 0xc3488acd8eda 0x66c0d18acf829e 0x2b0c565886895a3 0x2b4e11181d111be))) (q (q (w 0x146a56ac5c50c09 0x146e277814f0aa6 0x158424285c90c5d 0x2b5428d814d0a1e) (w 0x14f41a18301083e 0xc05781a30a72 0x1c8c39986690d12 0x19ac33686910d9a)) (q (w 0x1b6436d86dd0cce 0xbe419280150622 0x97c27f850309de 0x1dc439486af0e36) (w 0x19fc33a86770ebe 0x18fc34e869f0d42 0x12f432686490c8a 0x17c3ca414d89be)))) (q (q (q (w 0x15c3cf41a390c6 0x68c15d810d1456 0x21f20d1c4bd0976 0x88c15d810d05ee) (w 0x2afc4324325832e 0x12ec43188671006 0x4e41928343897a 0x7840cb81ed0346)) (q (w 0x8bc113814d03c6 0x92c32686491586 0x53625d82230282 0x22c44688abf1185) (w 0x12ec25e814d103a 0x2b14436414d95a6 0x23d425e822d115a 0x7440a688db102e))) (q (q (w 0x108c302414d8446 0x1f042e0875f0347 0x11644ef85bf0cfe 0x1a4008810707ce) (w 0x203445284e700c6 0x178c31f88bf118a 0xc962f6895d13ba 0x88c0a685ed1172)) (q (w 0x179c45c414d89ea 0x116627a8a8d083f 0x2b2c11b806913b1 0x237c2f689dd1152) (w 0x236c0d0886908b2 0x7840f681e303a2 0x96c35786770d42 0x1166324864d029a))))) (q (q (q (q (w 0x18c008823710c9 0x229403481a1064a 0x12f42f688bf101a 0x146e1c585a6864b) (w 0x7ec28484751182 0x16e43ce84ff07a2 0x230c086805f09be 0x1924322895d114a)) (q (w 0x25c092455383da 0x524126823d0b93 0x19a60348a2b0576 0x229c2e184df0971) (w 0x19a445988b51162 0x96432285530bce 0x1c7435686750e9a 0x7840cb86b10cf2))) (q (q (w 0x116419284bd0976 0x1abc33b86a103c6 0x1924326814d04b6 0x2afc466432589ea) (w 0x205c45f84b9915a 0x19a625e84bb0aa7 0x19a40d083250685 0x1abc33b86a103c6)) (q (w 0x1924326814d04b6 0x1dd43a6414d88b2 0x41c1f28a9c864b 0x18403388c9136a) (w 0x20cc1bf84bf13ba 0xf94550445993ca 0x20b40338a6b020e 0x2af2334ca29139a)))) (q (q (q (w 0x19a403680690ff6 0x27a4334c9cd1452 0x19ae22c84bb097a 0x1dfc3af414d829a) (w 0x16d4555825c8cdb 0x19aa344c64d0c8a 0x22e20a6c14d02d2 0x53446c866b8be2)) (q (w 0x1b760368ac48db3 0x12f440688a510ca 0x205436e886a8e47 0x8b439185f11156) (w 0x1b7654d84bd0446 0x22ac40a8abf1195 0x12f425d8a8d8be2 0x2af605581249543))) (q (q (w 0x19fc3558ac584ba 0x193431f86050ebe 0x18c034898b020e 0x1f02565c4bd114a) (w 0x41c56584231446 0x229403180691316 0x1794462895d097a 0x1b6436e8aa1117a)) (q (w 0x179446246d9829a 0x2a6c46388bd0b86 0x23bc2e188f08dbb 0x1b6436e85e70be2) (w 0x21220a6c14d1536 0x17d43ff884d157e 0x12f425d814d0db3 0x2b2e06081249543)))))))) (q (q (q (q (q (q (q (w 0x2b5e4c58ad3820e 0x2294425806300d2 0x12f45508ad992ba 0x17d445c4aa1829a) (w 0x5360a68aa1109e 0x982550c2790f89 0x193432285b51556 0x16cc22788c89557)) (q (w 0x1adc3a68a17150e 0x1a7c33f86750ee2 0x4940f681e10d3a 0x116405c816905ee) (w 0x193432486450c7e 0x23842e185f5109e 0x17c446c84df0bce 0x1f1446d85ed11be))) (q (q (w 0x213c4708a0b04f2 0x238c45c85f50bce 0xb7a3a6c14d0496 0x3e4008815302aa) (w 0x2a1e0208a2b020e 0x1a41a18ab10fc5 0xd0e25e810d01f2 0xaf4558c4050151)) (q (w 0x2a1a56dc0dd01ca 0xd0e3a684bb0686 0x634543c3370065 0xbdc04780dd01c2) (w 0x48c034805f0022 0x229c407887d0f86 0x12ec12580410686 0x9e413a874d097a)))) (q (q (q (w 0x277c3d9424b829a 0x1efa1a1ca6b157e 0x27541a1806313be 0x10ac0724343952e) (w 0x2b7e00f812495bb 0x12f425d824b0686 0x137c0a682790e9a 0x9642fc84f50bee)) (q (w 0x2ae445a424b8b56 0x13d42fb824b13e6 0x16ac12c874d097a 0x41c4c5424b8bf2) (w 0x1a403189df1573 0x2b864ae88a50f82 0x53413c824b151a 0x92e3a684bd0976))) (q (q (w 0x2a3647785f11189 0x2a342f285e71179 0x2aac1168722951b 0x1a44c580ab012e) (w 0x49425e88a500c6 0x18c0b4898b020e 0x257445289e900d2 0x92c54684df097a)) (q (w 0x208455f47238e9a 0x179c571c8d31166 0x1d3425e84bb0e46 0x170c55d424b8496) (w 0x1c8c4628ae30e47 0x277c09a87c08e47 0x262c083805f0f3a 0x12f4452806300d2))))) (q (q (q (q (w 0x1c8c2f3895d0e9a 0x12ec25e85530496 0x179c461424b8e9a 0x17b446245538bc6) (w 0x234255dc5531202 0x17b440e88b1157e 0x92c55d827915c2 0x1d3425e84bb029a)) (q (w 0x92e2f788c2829b 0x17b442c4abf9096 0x2b6255fcabf0bea 0x12ec25e814d0db2) (w 0x1994001414d8e9a 0x24d43bb46658cce 0x1b6635e87188ccf 0x98413c822d1575))) (q (q (w 0x282439f474d84be 0x2b662e185b6926b 0x1a7a570c1071369 0x2b9635b8ae38eea) (w 0x2b9e13982750fa1 0x2ba643981a1107d 0x2094575c2751051 0x21e409887e295db)) (q (w 0x237c25e88b095df 0x213c25e884895e3 0x238425e88b295e7 0x22d425e88e295eb) (w 0x2be6086847095ef 0x229a57dc04b08e9 0x229e56484bb097a 0x65c3178aa90a79)))) (q (q (q (w 0x1924322863f0576 0x2b263b8862e9553 0xcf455482231559 0x18fc238847508ee) (w 0x2a843024aa98c8a 0x18ba550c41b0856 0x122c3174aad88ee 0x2bfe1d9830895fb)) (q (w 0xf6c1bc83910aee 0x105623a8473082a 0x1934322822d0565 0x2c0e0b481e29603) (w 0x18ba33ec67d0d7d 0x153431646bf8b86 0x191431f8afc960b 0x22942f388b295fb))) (q (q (w 0x273458188ca960f 0xd0a584c64d0c92 0x22cc416827900ce 0x16dc1e8847506a6) (w 0x12ec0a686450e46 0x271a1a1c5e7097a 0x2b12391c35300d2 0x1ab4116864d0686)) (q (w 0x2c2435c86770e9e 0x1adc33a869f0be2 0xd0e25d84bd032e 0x4403380691059) (w 0x10c0a38343020e 0x19d434f85f11612 0x12ec25e81970d6e 0x13a41a985428687)))))) (q (q (q (q (q (w 0x5a40d988ab038e 0x2c241a181d103c6 0x53432686490be2 0x65c0a384bd0976) (w 0x19d434f82a30b56 0x150a1a1c0430d6e 0x1b740e385b509ba 0x78c0b483530366)) (q (w 0x25744f488a503a2 0x53432686490c8a 0xa8c0cb8147097a 0x1adc33a869f045a) (w 0x10c35c86770e9e 0x68e13c81a2938f 0x271a4f4c9830f7e 0x30c53543438686))) (q (q (w 0x1c8c4e3c125003e 0x51c25e814d0086 0x105c57d80108e47 0x10c0348264958b) (w 0x51c39188a7024a 0x49404c83ea84cb 0x1c8e23a847307f6 0x9944ae88a506a6)) (q (w 0x5341a18b0101d2 0x9962d58197097a 0x1c8a1a1c0990249 0x22944328353021a) (w 0x1c8e25e814d12ba 0x2bee2d58265152e 0x2bec09280c71589 0x51c2d582650e46)))) (q (q (q (w 0x41c1708862958b 0x12f4562810d008e 0x28aa562c14704ca 0x2c2257dc4bb00d2) (w 0x68c3af867f0d3a 0x170c57d89ad0f86 0x27cc45388d310ce 0x1c8c2f385f1158a)) (q (w 0x12f425d863f04ca 0x2132132c5ab032e 0x6ca4d6c95d0bea 0x2c260238ac580da) (w 0x150c0e38415021a 0x212420ac4e906a6 0x2c2e0a385f50be2 0x71c39182a31611))) (q (q (w 0x212c2f984e90a86 0x2c2c4528353028e 0x9944d684bd0b56 0x2b12584c14d0976) (w 0x11cc1fd83eb0016 0x150c0e38b0908ea 0xd4c15185f309d2 0x2c2c45287231096)) (q (w 0x5342d58265135a 0x9960a384bd0976 0x11d41f3806913b5 0x262a562c14d06a6) (w 0x11c0838b0980d2 0x12f445288c3158a 0x10544584ac584ca 0x12f40a68ac50bda))))) (q (q (q (q (w 0x99454d84f5028e 0x25742f688d0882b 0x12ec1328415158b 0xd4c274854a84cb) (w 0x140a20ac8b1103a 0x42c5844b0b82d2 0x152c2de8475020e 0x10542f688a506a6)) (q (w 0x53454d84f5158a 0x105613284bd0976 0x11cc3b884770c55 0x276c3a581070cfe) (w 0x212c11680690b6a 0x153427a85f30dba 0x152c2a484dd09d2 0x231c452872306a6))) (q (q (w 0x534322863f101a 0x10542d58265097a 0x2c360a584e88e47 0x1dcc33a876113d1) (w 0xf9423884770c56 0x15142a686450c7e 0x22cc2e185f515e6 0xd4c57b84bd0bce)) (q (w 0x1c8c2f88b0d0a96 0x10540a682650b56 0x27a44a3812493d3 0x152c1a984bd1012) (w 0x16ac39185f1161a 0x251e20a814d04ca 0xabc4f4c93b0ee1 0x1f8c1168afd161f)))) (q (q (q (w 0x3a408680f910c6 0x2bdc45985c3128e 0x2c342a5835315e6 0x1c8c2fa85e70be2) (w 0x12f40a6864d0c8a 0x1c8e20a85ab04ca 0x68c1e88a990f85 0x19d43a587610b6e)) (q (w 0x18fc3b887730cfe 0x179c46985c30c8a 0x12ec57d8867045a 0x3cc03489aa8e97) (w 0x170c3a58afd0fce 0x203c26185e711a6 0xd5c26181250976 0x13a42a2854b06e2))) (q (q (w 0x229c40789ad0be2 0x16ac391895d13e6 0x53425d8265082a 0x31c06189d884cb) (w 0x1242a5441586fe 0x2c3c50b4723808e 0x8b44da80f314ee 0x191431f8a3310d2)) (q (w 0x3a447188110c9a 0x1054092872300d2 0x238458688df0b86 0x179c2f885ed109e) (w 0x5344ae88a70bea 0x1062391c26511c6 0x2384550874b8046 0xd3c45489dd0bce))))))) (q (q (q (q (q (q (w 0x11dc1e8846d06a6 0x1dc43a78a170b6e 0x1ae433f86770ebe 0x18fc11682af0d6a) (w 0x238c0a6864d0c8a 0x22e235ac72304ca 0x1ad44a3c8df0bda 0x1a445446b584ca)) (q (w 0x9942fa89f393ba 0x23842e188de9533 0x1ad44f985e70bda 0x26d454c884f0246) (w 0x434083810b10d2 0x3a4391826511c6 0x27ce26181248d6b 0x99435a8a999022))) (q (q (w 0x10c022854a9543 0x17b45868aa115ef 0x11d2550c14d0be2 0xd4c4ed8afb8686) (w 0x2a844ee88a900d2 0x1ad43918265029a 0x25741a988a4829b 0x142c303426593ba)) (q (w 0xd6425e89c68d6b 0x1512391c26506a6 0x65c46e89c78ac6 0x1a840f081e3120e) (w 0x5a412d86af0cee 0x53432686491066 0x1b864a586e0920f 0x9941ac87231531)))) (q (q (q (w 0x99420a81248e47 0x233a4a5c723114e 0x142428581ed0b4e 0x1d7c350860703c2) (w 0x1aac357867f0cee 0x12ec40789f29533 0x1c8c45383571296 0x10ac3e2472384ca)) (q (w 0x8c483841904f2 0x2384586805700ce 0x130c2f888d90bce 0x26d4235834f1022) (w 0x21a41168049020e 0x17d44278723021a 0x252e13285ed11be 0x21a24f9c5c10c71))) (q (q (w 0x1a44838a33045a 0x213c586806d00be 0x237c2f888d90bea 0x99439188110bda) (w 0x392483c94b114e 0xb540ae842b031a 0x9e417b82d10f8a 0xd34483826b1416)) (q (w 0x2384261894b114e 0x17d40a68811109e 0x1c8c02482650bce 0x27454a87c2920f) (w 0x26b446989ab04f2 0xd4c1a68069071e 0x1c8c02482650bce 0x2b724a5c9070976))))) (q (q (q (q (w 0x9e400887bf0032 0x2bcc57a834f020e 0x17d4261894b114e 0x1c8c02482650bce) (w 0x252e1358907097a 0x20264048353101d 0x106412d841b1531 0x5a4433809d045a)) (q (w 0x232c4e68a2b1356 0xe3c4d68ac511a6 0x18fc1a980690716 0x17c42f3864d0c92) (w 0x12f440484c31296 0x1c8c02489070976 0x4bc3cd426584ca 0x3e400887e300ae))) (q (q (w 0x202413288a7020e 0x12448384bb097a 0x2a042cb42658e46 0x202651b825a8e47) (w 0x1f02483c5630c71 0x18dc239494b84f2 0x282e19c8610939b 0x2a0642785e911c1)) (q (w 0x2a562f485e71095 0x2a6646285f510b5 0x41c0d980670021 0x10c2618125021a) (w 0x152c2a181470ad6 0x2a862f685f1161a 0x13a256ec22d0b71 0x13a257ac5e50bc6)))) (q (q (q (w 0x6ca57ec5ef0be6 0x11c034806d1456 0x18c2614b0f828e 0x51c58781251623) (w 0x15ac2a588a70976 0x17c42f68b0d0a86 0x2c3e0a6826512ba 0x1a40368a330365)) (q (w 0x2c3c20a8125008e 0x15ac2a58147114e 0x17c42f68b0d0a86 0x11e0a6826512ba) (w 0x229220ac499140d 0xf9423a49dd93ba 0x19245814a07821e 0x2a844ee4b0f8c9a))) (q (q (w 0x2c4e0238265029a 0x2a844ed810715f5 0x9940a68b1300d2 0x2cc20c4047808e) (w 0x5a456142658856 0x2b1c163823c93b7 0x2b0e08784709543 0x1cb251bca370559)) (q (w 0x2c4e35d8afb8e8a 0x95c31c4b158a7a 0x204425d880e962f 0x18e412b85dc901f) (w 0x204611682ae8bbb 0xac258cc1a10a75 0x26b258dc53b1626 0x1dd439449ad8976)))))) (q (q (q (q (q (w 0x14e258fc6ad163b 0x1caa589c2b11626 0x16cc29b874f0eca 0x2c8633e82ac8e9f) (w 0x1e724a9c95303bd 0x277402f8b23826a 0x57c2834b259172 0x1ca65718728964f)) (q (w 0x41c59289df0f81 0x203403180690022 0x2a5c406c95d13ba 0x41c515886692bb) (w 0x277600384bb12ba 0x27744348a330249 0x2034061800f000e 0x2bcc03182e093bb))) (q (q (w 0x17d455042e18ffe 0x12f443447ff8bda 0x10403187ff10c6 0x28ce023814d0022) (w 0x200c550c10d0575 0x2752401c149101e 0xdfc03489d90976 0x1a4431480f914e)) (q (w 0x200c4348a33097a 0x229c08687fe914f 0x200c023814d101e 0x20340e88a97029b) (w 0x7444ee814c8fff 0x12ec4344803901a 0x229e083810510ce 0x200e0cb81a11005)))) (q (q (q (w 0x205c25d84bd0971 0x2034023880311b6 0x200e2a685a08973 0x275646c84bb1195) (w 0x2b124d6c9ad109d 0x1adc58088df0976 0x26b4587869f0cea 0x2574074810713aa)) (q (w 0x20342f685f10bea 0x229c3ff495d8972 0x2c0078aa312ba 0x8f23ffc1d1008e) (w 0x6d40868ac702b6 0x17d40a380430372 0x12f445548a78bda 0x19d434f8b0f11b2))) (q (q (w 0x25765788b010d6e 0x1a44ae80e90249 0x17b42f88011018e 0x229c0a685f505c2) (w 0x25760e88047101e 0x11d44d6c4170249 0x2c024eac041008a 0x1ecc35b89df01d2)) (q (w 0x276c34f82790cea 0x205c40a881d161e 0x27544ae80091042 0xb8440788a7029a) (w 0x11c0e884b90ffe 0x17b42f885e70bea 0x1db4376414d901a 0x12ec25e866885c3))))) (q (q (q (q (w 0x11c406814d08b2 0x5362e188b4808f 0x135426c84911389 0x12e61da84d288b3) (w 0x19a6034806d14c9 0x221a33ac33700fd 0x7dc3d346ed8b4e 0x7440fc87ff9076)) (q (w 0x1ffe48487fe901b 0x18c2407c63f0d69 0x9e444548a78a9e 0x27164f7812492bb) (w 0x11d24eac5f510f5 0x153c2ca49d987c6 0x1c6e3b2871a93b7 0x27b23b2c0c90249))) (q (q (w 0xc224eec8790762 0x124c26b49df8926 0x28ce200830893db 0x289a562c49308d9) (w 0x164a513c87900d2 0x14ce0ee84ff0a66 0x16842d2818f0a5d 0x109c2168308958f)) (q (w 0x2bc621f830895c7 0x2bce181830714b5 0x2b8c26c4b25871e 0xe2c43d8b251653) (w 0x2cae5718418964b 0x135a592cb25008d 0x8c4e24b2d86da 0x21e425f887d100a)))) (q (q (q (w 0x11945954b2f964a 0x2cb45954b3186de 0x103c26a4b2d9662 0x2cbc5988b2d1667) (w 0x12fc43f887d10f6 0x2c965928879097a 0x21ec5928b3308d9 0x27741c84b2d808e)) (q (w 0x12ec43f8a2707ba 0x12fc43c8b2510f6 0xe42597cb2d10fa 0x21fc5978b2b0756) (w 0x12fc25d887910f6 0x2cbe5928b2d10fa 0xdcc4ee83fb1655 0x21e41c88b2f008e))) (q (q (w 0x119c09249dd964a 0x21fc43e84931656 0x2cbc4ee84bd097e 0x12444ef49dd90f6) (w 0x21ec20884d8964b 0xe3443c4b2f93ba 0x2cb4598c87d097e 0x2c4a596cb2f13ba)) (q (w 0x2c4e32686490c8a 0xdcc18484911661 0x27745978327165a 0x201418c89c4965b) (w 0x12f443c84bb10fa 0x2cb443d89dd10fe 0x27760228474938b 0x1ade35b87750dc5))))))))) (q (q (q (q (q (q (q (q (w 0x1cf4350871d0a65 0x1ac433f86770cf2 0x142c12f86ab0d5e 0x1934324863f04f2) (w 0x130a299c1fb02d2 0x7740cb854b06ae 0x245439e867f0d3a 0xed43cb888703f6)) (q (w 0x1934324863f076e 0x2c3402389c5100a 0x7442f3888b0bda 0x21142f8888302d2) (w 0x11d233bc3930bea 0x31c4f7867986b2 0x201425f887d0986 0x136233fc9c5082e))) (q (q (w 0x11c33f88790cee 0x217a209c9c50826 0x11a42e18aa9155e 0x271420b847712e6) (w 0x17d442280470982 0x220c26f85e71116 0x21f42f688890be2 0x27144028b108cef)) (q (w 0x11c433b84748cff 0x12fc43e80c713de 0x104c442867f10f2 0x104e4e28417100a) (w 0x271440280610985 0x104e43d84131052 0x18c2261c3b113d5 0x6842a781df13c2)))) (q (q (q (w 0x193432486450c7e 0x19fe0e78a7a8cef 0x4234ec9fd0d4d 0x7b417b46a78f66) (w 0x1f9c093879e8d57 0x93c17b46af8f86 0x1ece3b886308e3b 0xc040018acd0d99)) (q (w 0x8941158ace8d9b 0x5a438b84fe900b 0x95c2f047178a16 0x12fc46945e18c6a) (w 0xb0425b49159166 0x18fc38b49c58586 0x54400847178c92 0x26ac25f8a6a82a3))) (q (q (w 0x27be1e0830893c3 0x27f642684bf1091 0x2aa63df84bf0f85 0x2b3626c837309a9) (w 0x2c4618183070896 0x2c02596c9cf1149 0x26f40a74b2f95ca 0x2cc60e482f6937b)) (q (w 0x2cce26b832f09a9 0x100c31c4b35892a 0x22dc07687e4966f 0x153c24186309673) (w 0xc2259dc6450c7e 0x264065402f805e 0x1954331888c967b 0x12cc18384b4967f))))) (q (q (q (q (w 0x12d62b183cc8967 0x11ca3a3c70d0e8d 0x20c25a0c49d069e 0x186c30e88390cf2) (w 0x2d0e1a983908cf3 0x18125a2c3bd09ad 0x170c49cc64f1272 0x2d2637b8780968f)) (q (w 0x13a25a5c64f08ba 0x1b32274c5ed0be2 0xd721a3c33f068e 0xd76238846d0092) (w 0x168a5a6c3790ae9 0x153c29b4b4f8432 0x169a5a8c6150af2 0x10ec1844b538a3a))) (q (q (w 0x10e45784b558882 0x27be1dd89ee95e3 0x169c2d081cb1699 0x1cb43a286fa96af) (w 0x1cb61a2853d08ba 0x252418483750a8d 0x6401a4745865e 0x89c4de403580fe)) (q (w 0x185c23e846096b3 0x16cc386875296b7 0x15a42a147538dfa 0x1c2e3a3870a96bb) (w 0xbda3a3caf700dd 0x6140bc4b5f842e 0x2d8e3c0864e96c3 0x11fc42082cd0fb1)))) (q (q (q (w 0x1dd43c04b6588fa 0x1dce315864f0ee6 0x1ed236bc6d70601 0x1dc4316478181c2) (w 0x2fe05f87b496cf 0x1df63be8937099d 0xacc49bc67d0f11 0x248c2c84b698c9e)) (q (w 0x20ec48b850b125e 0x1b2c3594923906e 0x193c12e87890d67 0x2dae2f6882e8d97) (w 0x133a5b6c0230721 0x2dbe2c8870b8e16 0xbda5b8c26b05ed 0x8642d38b738326))) (q (q (w 0x2dde1c984d696eb 0xc7a5bcc6b304c1 0x24ba5bdc39116da 0xdd426949419282) (w 0x25343274b7d86f2 0x2dfe28584fc929b 0x18aa368c6d10601 0x18e25c0c591126a)) (q (w 0x4ac3da45d58baa 0x2e161a68b7a9707 0x2b125c3c3090986 0x1b541804ac5869e) (w 0x2e2609387d88dab 0x423bec77d0c9d 0x1e4407a80f300ae 0x4c409c89850fb2)))))) (q (q (q (q (q (w 0x2e2e41487fb8ff6 0x20a25c6c1391051 0x1c3437e4b8f8262 0x1c3608884748dfb) (w 0x1f6249bc9370c9d 0x245c4a04b91971e 0x209a4a0c8371076 0x126431c4b9385d2)) (q (w 0x150c025835a8933 0x24dc1574b958a8a 0x20ec48b8b7e926f 0xa0405f4b97906e) (w 0x18e205fc82915da 0x21025ccc5d70942 0x11dc23e8b9b8c72 0x2e7e1c98596973b))) (q (q (w 0x2d263278b4908bd 0x135c5d0c40109b1 0x2e9628485a29747 0x18025d3c9cb0c71) (w 0x14742d04ba98a12 0x139e0a584e69757 0x5da11fc149047d 0x52c2754177828a)) (q (w 0x8f60a4823c89d7 0x6da0d9c1470365 0x51c0da41b7828e 0x5ee0a2817a836b) (w 0x8e211dc1490475 0x51c0dc42398292 0x25be0a4896e8373 0x19a23ffc2ef0ffd)))) (q (q (q (w 0x52c57a466980c6 0x2bf60a58afc95eb 0x13a22f0c4070bc1 0x196449744e98296) (w 0x14662778518925f 0x174a2e8c4f30ba1 0x50411945d389e6 0x5b609e816c8467)) (q (w 0x157a2b0c4f10ac1 0xbf41eb455f89e2 0xf6617e83d887af 0xc420d3c13f034d) (w 0x50c270431185f2 0x138e0a184e289c3 0x68a50ac2891429 0x12ec5ad41a38cb6))) (q (q (w 0x2eb617182f296b7 0x1d324b3c2e512cd 0x1864542474d85d2 0x2ebe25184d4950b) (w 0x2b424b5c66112d5 0xbec1a34ad1827e 0x2dbe32f8b6e868f 0x2a8a52dc30314b5)) (q (w 0x19bc0014aa3828e 0xe33880028cdf 0x53a045c6850115 0x1a4c0a746718d22) (w 0x53e34a814e8d0b 0xc02348c6cf0601 0x1e2432743018da6 0x193e3c2864e8d27))))) (q (q (q (q (w 0x1c3a045c7750115 0x1db434346958eda 0x1a663b686988d0f 0x1a1234dc76d0d35) (w 0x1dbc34846858ede 0x1b3e3ae87568d23 0x1c42368c75d0da1 0x1cec18046d38e76)) (q (w 0x1a2e380868a8603 0x19ba378c7010de1 0x1c0436a466f8e02 0x1a0636086808dab) (w 0xa347c6c10d1d 0x51400840038d82 0x5560aa8010828b 0x420a5c14b0021))) (q (q (w 0x5240084147828e 0x54e0a980108293 0x42360c8070021 0x20740084701902a) (w 0x1c4640c80108e1f 0x4239dc7d70021 0x205c00847579042 0x463c780108ebb)) (q (w 0x572004c00902b9 0x3c0ae400d801a 0x57617f84e0801f 0x572270c2ff09c5) (w 0x13b4270415d89da 0x138e32b8bac89c3 0x25aa3b6c2eb1509 0xc2c1c8476f8afe)))) (q (q (q (w 0x1e1621784d88eeb 0x1b8a3c4c3f909a9 0x55c549478f8dee 0x20923ebc5750396) (w 0x201e17488290516 0x18b240ac0ed055d 0x52240bcb631412 0x26f240cc00d0012)) (q (w 0x32a40ec5110a26 0x2a8c15d4821803e 0x1b0a4b5c00b013a 0x25342ca4a859262) (w 0xd2e1a58b7a9527 0xe0a5d6c56d158d 0x160c310864f0dce 0x1141af4bb1868a))) (q (q (w 0x20ba5dac3911767 0x72c2ba4bb7884e 0x135a0e5c5a10b4e 0x73c2b94bb9876a) (w 0x3d401f81209777 0x23412a80a6977b 0x1c525dfc1250242 0x129c5a24bc18006)) (q (w 0xafc02181b49787 0x18b25e2c2bb036b 0x29925e3c595126a 0x2f26006800f0012) (w 0x44a5e5c2791271 0x49c3da4bcd800e 0x2a4e2a78a92979f 0x51a5e8c36d08d9))))))) (q (q (q (q (q (q (w 0x20bc59580c70186 0x2e542a283570712 0x2c341fd867f0a86 0x245c5c0854f1072) (w 0x1244418861d0726 0x20ec23b8b6b107a 0x2f4e18484a11082 0x2f4a5eaca090c5d)) (q (w 0x20f42e1883b0a16 0x20dc18484a11082 0x2a243724bd396d6 0x2f5e18783848dcb) (w 0xf541a34bd98b0e 0x187422f8461068f 0x31c3a34bdb897e 0x2f645ed80e9024a))) (q (q (w 0x24843018511105e 0x1ddc1358a410dea 0x167431582f70ee2 0x1fe441a8b950a9a) (w 0x20f441f85c30c3a 0x20dc1e38393161a 0x20c41da882d097e 0x16d437283828deb)) (q (w 0xe02372cbc50446 0x31c3738b2b0616 0x4242308a650df6 0x209c37280e9020a) (w 0x20bc2fa882505d2 0x20e426f8bb1068a 0xfec23b83ef0dea 0x2dac41e85c30c3a)))) (q (q (q (w 0x161c1c984a11082 0xed441684bf106e 0x1244418883f17a6 0x17d441746e58612) (w 0x1dc4498892d0deb 0x12fc37288290c5e 0x2f4c1da882d0b0e 0x1244418861d08ee)) (q (w 0x2dac41e883f0b86 0x20dc18484a11082 0x1d1e50487188dcb 0x117a5d0cba10611) (w 0x1b945d049af935e 0x2e862f8882e8dcb 0x179c41746e58dca 0xa4414a8bc8978b))) (q (q (w 0x1b965e286e497a7 0x201a5ecc1ed16e1 0x2dea403c82712c2 0x16c422f4bdd9766) (w 0x18ba5efc62f102a 0x1b9426a45b18b62 0x2f860e385768dcb 0x1e025f1c5430a96)) (q (w 0x20a413580bf0502 0x1e062a68590817f 0x248e2e1854f1245 0x1b925f2c0210289) (w 0x1cda372c309176e 0x20da2afc55f0daa 0x248c41d4be78be2 0x24bc53f8b509247))))) (q (q (q (q (w 0x37a53fc5c309be 0x8b401388250176 0x40c080882714ca 0x40e2a188388177) (w 0x25045e585f31049 0x29925a8c6130b86 0x26f2132c265017a 0x165a2adc55d0ab6)) (q (w 0x9ac2fe82f703da 0xbdc0e482209797 0x1d7c5e5860697d3 0x2f2e3af86010e7a) (w 0x164255ec0e91579 0x2eec31c4beb929a 0x18e25f7c5d917db 0xd4c5f14bf18bb2))) (q (q (w 0x120c0768bde97c7 0x17042e18b9a97bf 0x2fce56686e49737 0x1be25facb1713f5) (w 0x1d4c22e4bf79512 0x34c09047538c3a 0x6341104bf9824a 0x297c14482f70392)) (q (w 0x20e41a28a7e97f7 0x20dc56385431076 0xdcc41785f109d2 0x2dac41e837906de) (w 0x40a53fc83f0dca 0x20bc2f884e91246 0xe4c1b683750776 0x2dac41e8a7f09ae)))) (q (q (q (w 0x40e20d883f0dca 0x129426b837517e9 0xc1c5b581031082 0x2fcc418882d0dca) (w 0x248e28485a08207 0x14f429b81bf0ac1 0x2e3e1688b8e94ff 0x20f25f9c1c91791)) (q (w 0xd145a54bf596d6 0x15f41c14b4b8b06 0x6f41584bfd873e 0x171c5b2814f104e) (w 0x2d9630e87f9106a 0x5745b284530b65 0x1c4c5fe834508ae 0x142c28b85150daa))) (q (q (w 0x20ac41a85910b2a 0x19f41cf847908f6 0x1ba43c18a890d26 0x15f4498873d0f0e) (w 0xb5c05f44538c3a 0x17745cd840b1272 0x114c2a680bf973a 0x187441f85ab0afa)) (q (w 0x102e23f87d908ee 0x187441f85ab017d 0x2fe23f87d908ee 0x115e2be839f0ef9) (w 0x24e430081830a31 0x1e0c49084df0b5e 0x1b44392873514fe 0xd145a583d30d22)))))) (q (q (q (q (q (w 0x11e630e8b63163a 0x14da205c40b105d 0x158c41c834509be 0x2fc41b847b8a9a) (w 0x102c41d882f0be2 0x20b44198b63163a 0x2e8441b40bf8c3a 0x20b405f840b8b0e)) (q (w 0x14245768606817f 0x16942d085f3043a 0x1e4441c8563158e 0xe641ca83a108f2) (w 0x24844cd84cf0726 0x20ac41a87830f0e 0x187422b883b1082 0x2fc2058519907e))) (q (q (w 0x20c4416883317ea 0xe7c1c140bf9082 0x12ac25683088e4b 0x1df616b88288957) (w 0xa4c5e44a7f8fb2 0xb545b2c2d105ee 0x165c3fd81ed1052 0x30061cf850b17ff)) (q (w 0x2f6a23dc61d08f5 0x13344c280e917ae 0x1bdc37485f1106e 0x1fe441a8b630f0e) (w 0x1ed420e8421105a 0x2f9a5ebc61d0846 0x131c5eb8bdb8b0e 0x20fc4178831105a)))) (q (q (q (w 0x2fe41980bf17ea 0x1ce25ebc61d0f0d 0x2f5c5fa47398ce6 0x15f420d84cf1336) (w 0x300e419883b073e 0x20ec41f84531065 0x100c2ee4453905a 0x16ac229854d173a)) (q (w 0x300c5fa84771066 0x1462229c841105a 0x21042b188390b06 0xb643ec45198836) (w 0x8745e488290262 0x1e442d2821b042a 0x266c26783930742 0x2cda5cec84117ae))) (q (q (w 0x2e3c5e44b378802 0x16942d081c30a42 0xdbc1b987d90a92 0x2cdc18485dd095a) (w 0x161c2c188371072 0x20cc2d58519173a 0x2f22256c41b1082 0x2fd228cc21b042a)) (q (w 0x2fc229882d095a 0x11ec5f344ad9062 0x20bc2b188390b06 0x20e42c18b63163a) (w 0x177223dc61d0ac6 0x16ac23d8b8f966e 0x114c256847717ea 0x2104418882d017e))))) (q (q (q (q (w 0xe641ca8478817f 0x2e2a229c583099e 0x282450b447985ae 0x15f423dc5c316c6) (w 0x2e2e2a7862a895b 0x1ed2601c47d0959 0xdfc05f47fb8ff6 0x20fc601844d0982)) (q (w 0x16442858be69807 0x2e525f3c39f0afa 0xdfc41c8c0589d2 0x15344178303089a) (w 0x301c1a28724980f 0x2f9c5eb8c030dd2 0x15f43278743105e 0xc0c6024725907e))) (q (q (w 0x130442080bf0ac6 0x170c50b40bf905e 0x2d8c50480bf17cf 0x20e441d837f107e) (w 0x300e0748984817f 0x1182602c5f1158d 0x1ed405f83451806 0x1bf4392844d0846)) (q (w 0x2e7205fc83f17ae 0x200a5cec8410ac6 0x18043158c038a12 0x1e0c4908b9d0b86) (w 0x133c1c98b631412 0x114a5cecbd71336 0x2fc5ce883917ce 0x2f5c5b1899b1412)))) (q (q (q (w 0x20ec41f882b106a 0x29fa05fc40b0e4a 0x1ed4229c1370256 0x1fee09b87fa8e4b) (w 0x210253fc15d0b69 0x1f64420872508f2 0x2fe05f847d08fe 0x2fd223ccc01106d)) (q (w 0xa3c5e440bf817e 0xc9c2d047258526 0xcc42d14b9d8656 0x8742d34c078b4a) (w 0x302e2f6883c9813 0xf2a606c4e50a85 0xc1c2d085a30a32 0x180428485dd060a))) (q (q (w 0x20fc31c85c104ae 0x1e4410e8b648a33 0x1ed4098812f1052 0xb3c5e44b6588a6) (w 0xb4410b8bc8981f 0x1e44608c2d505ee 0x4c409788291827 0x1b4437f848e982b)) (q (w 0x16cc04483d8891f 0xd3c2a146ff8b6a 0x13e41c24c178aca 0x286c17084cb0dfe) (w 0x20d42e186010a22 0x1e0c4908a891056 0x121424487870dd2 0x20f441f8ba1106e)))))))) (q (q (q (q (q (q (q (w 0x2fc417840b0bda 0xd045b2848e85c3 0x137c2d985370b8a 0xc2419085f1106e) (w 0x20e41ae83d107b6 0x15342b1856f0ada 0xdfc41588350a32 0x20bc23b84c1107e)) (q (w 0x2c743c189211512 0xb84420840b16c6 0x13e62d580bf1062 0x14462ca82f10ef9) (w 0x30543ec848f06d6 0x24e4300826b0a2a 0x1e0c490882b106a 0xdae420864f0e86))) (q (q (w 0x305441487250f69 0xe0a60ac1310256 0x145460a848f06ca 0x2e6c2a681cf0b22) (w 0x11dc415883506d6 0x210432787430dd2 0x14421b2c787073e 0x2b542ee87d90a9a)) (q (w 0xe7c1b283ef090e 0x20fc2d584f91076 0x1d0c3c1892108ee 0xb84420840b0c9e) (w 0xb864178c0b017e 0xbdc10c8213181d 0xd9613585f515da 0x2d8a170c4c705c1)))) (q (q (q (w 0x170c605436b97aa 0x15b41ae440b86d6 0x2e407244878a32 0x121c20a802d086a) (w 0x20e426f85b307a2 0x1804135850912ea 0x2a24260883f1272 0x114c3da87831242)) (q (w 0x123e2d585f1106e 0x169424f821d1721 0x2ea27cc563120e 0xcf43ec8473022e) (w 0x14dc5b2842b0b72 0x15bc2b683d107ca 0x130428c84870a9a 0x20e42d584530f6a))) (q (q (w 0x4c416a88288177 0x127c3ec8b6508a7 0x13e441c84df0176 0x17c441b848f0b82) (w 0x2c743c189211512 0x102c4208c0b16c6 0x133c1c983a10f22 0x20ec5ed87871336)) (q (w 0xb8441f837f08ae 0x2ee05f8831105e 0x17c441b858708f5 0x20bc17085ed107a) (w 0x7140d9440b907e 0x1062243c4710572 0x10545ce826584ca 0x11942ee4487890e))))) (q (q (q (q (w 0xd3c1ac848707b6 0x17c458685430a8a 0x156429b44878ac6 0xe0a247c6710682) (w 0x1bbc18083950682 0x160c41588350dfe 0x160c2478a1a8603 0x8bc01b86648683)) (q (w 0x2cc05e86cb14ca 0xe563fc882b0156 0xaec2a684670bb9 0xdc1a48aa30a6e) (w 0x8bc1168665104e 0xf441ed85b90446 0x5941a083950832 0x13f427f830b061e))) (q (q (w 0xc042fd85ff0b8e 0x20dc26f85f5104a 0x2a2458e86e90be2 0x1e0c5b187870e36) (w 0x20f424388390b06 0x106c3fc882b106a 0x1ed4417841d0842 0x20c441f80bb0846)) (q (w 0x17b42058841017e 0x2e8423c40bf905e 0x108c3da84ad1082 0x193c3a1883f0176) (w 0x2fc41d82e10afa 0x170c5c540bb907a 0xb8660a87d8817f 0x2ee41785ed0175)))) (q (q (q (w 0x187c41381110cf1 0x4441ac84728603 0x15ac16682e08223 0x209c57c83db0bba) (w 0x210430d88390c3e 0x2ec417883d0c26 0xd06126823c85c3 0x17b417043498576)) (q (w 0x187c60542e1905e 0xcbc19a8974872b 0x15140d58b648817 0x20e42b185f1161a) (w 0x20f430988410c36 0x127c3ec8395104e 0x20f4309884105c2 0x5b223cc82f0176))) (q (q (w 0x19c434c82c315d6 0x13fc0e08181061e 0x165c2c88607172e 0x24bc28585ad0b8e) (w 0x1fe441a85f1106e 0xe7c30988410c86 0x24643a189211076 0x133c38187090e0e)) (q (w 0x123e41d839f02db 0x242c520873d1801 0x29940878475067a 0x20dc132830b062a) (w 0x106c21187b50be2 0x21043218301091e 0x5b2132c83b0c26 0x20ec1cf883d08ee)))))) (q (q (q (q (q (w 0x108c4c287b482db 0x11e4132846702da 0x184c4208415093a 0xe544138477107a) (w 0x20fc05d882f05c2 0x2fd20b6c82f0bda 0x2ec0b688310c3a 0x2f40598a648177)) (q (w 0x11cc04e83ea82db 0x124c1a78ac504cb 0x27bc26b42e1860e 0xe5604f896a8603) (w 0x7f4179447987d6 0x173c2e6855b04fe 0x15da0fec6310c5e 0x123e2a585430356))) (q (q (w 0x12b60728a5d01cd 0x13e6180842709a9 0x144605d8833105e 0x40c28cc42d133d) (w 0x17fe5868b948207 0x147e181851f0395 0x1b9428884930205 0x2ec419882f06fe)) (q (w 0x2ec419882f0a32 0x10c45a887b48a23 0x20cc41784d50836 0x20f441f857d0176) (w 0x1466288883b1082 0x282428c8477142d 0x144441d857d16c6 0x20f441f85c30c26)))) (q (q (q (w 0x1772288cb6b1082 0x135c3728375060e 0x102c4cf45199666 0x20e43c08b948cf3) (w 0x142c3278bb10e86 0x20dc58689170726 0x40c2f884d91076 0x20c430e882f085a)) (q (w 0x14644e584a5092a 0x2ec419851106fe 0x24c205dc83f107a 0x2dac05d41038c3e) (w 0x1446216882e8177 0x394073808d0151 0x1a6610e82f68a33 0x150c2a5837917c1))) (q (q (w 0x2ee5e280ba8ddf 0x49237fc2970959 0x15b431c490b81f2 0x29762f4882492d7) (w 0x150a229c4531829 0x10a41844aa38aca 0x2b5641784338866 0x10f6222843d0611)) (q (w 0x244a222c29705ed 0x1682489c40106e6 0x9942364aeb8aca 0x2d461a78b5c84cb) (w 0x69e338869b034d 0x1a6e3c18a890b65 0x87a5aec2570bbd 0xc1c37241c38386))))) (q (q (q (q (w 0x27bc4ba421f860a 0xd1e1e9834696cb 0x2dba575c9ef15d5 0xdcc1844b6f8a9a) (w 0x2e4616684b09717 0x19c23c0c7430f01 0x1dd25cbc4e10d2a 0xc1c1324ba1867a)) (q (w 0xc225d8cbe30dde 0x17c3c84bdb8aca 0x2dea5f1c13517c3 0x2512600c3910652) (w 0x71c0d94c0b87f2 0x16e412285d2981f 0xff44a242458b66 0x2fbc1844c15880e))) (q (q (w 0x10545f8830897df 0x2ec61a98bb097e3 0x30663ec812f0f21 0x177260dc0b10cd1) (w 0x152a60ec3090ad2 0x302a60fc3570086 0xd345514c0b8802 0x6cc5038a649547)) (q (w 0x152c0e38c1f16da 0x1b6a503c3530a86 0xb445e44c218d22 0xea41358c129847) (w 0x210426786071052 0x170c381875f0ff6 0x142c48b89411262 0x2dba609c8371076)))) (q (q (q (w 0xd4c50385430726 0x142c609861d1062 0x2ec416883b122e 0xb546114b6f906e) (w 0x12c618284b09847 0x158c4838365180a 0x181c2e085c31082 0x3062612c83f0c02)) (q (w 0x181428483651812 0x285c3bb8921184a 0x2dd461188410b86 0x20cc50387fb1052) (w 0x281e2748aa3107e 0x7141ab82c30365 0x158c2a28543171a 0x1f625c6c5c31082))) (q (q (w 0x18141b28c09825e 0x1e443838921171a 0x281c1c983b9099e 0x2f1441f85f116de) (w 0x20b42748833107a 0x13345ff43658176 0x1dc435f84cd9082 0x108c3da89310e7a)) (q (w 0x20dc41d850b122e 0xb0c4144a078be2 0x21045b7c8270ff6 0x281e50386130c3e) (w 0x19a25c6cbe7107d 0x2e409280e1011e 0x2ffe05d882d04d6 0x4bc5ba83b90f21))))))) (q (q (q (q (q (w 0xaf415f87d91792 0x209c3fd88290582 0x180c27b85b5045a 0x20dc2fa882517fe) (w 0x1dfc05d882d0be2 0x24842e18ac91262 0x20fc4208b8d0eee 0xc4c1c48c049593)) (q (w 0x209c1618aec8713 0x16dc27b822d0c06 0x20dc2fa88250ea6 0x1be44908a890be2) (w 0x6ca27bc83108ba 0x2e6c0e283fb1722 0x117437b8b6309ee 0x5b41c4841907a2))) (q (q (w 0x150c418833d06ae 0x2b242b184870a8a 0x2a8c21187b50836 0x2f1441f8365140e) (w 0x20b42748833107a 0x121c418416d8176 0x5b4309861d1082 0x106c21187b5140e)) (q (w 0x20fc41e883306ca 0x1afc420416d978a 0xe4c4148b751846 0x17c460984cf0ff6) (w 0xd5e49887710e06 0x20ec28580bf0999 0x1ed449887710e7a 0x20dc2c083570846)))) (q (q (q (w 0x13fa1b2c61b0be2 0x2d621c4c51302ca 0x18ac2da85570aaa 0x2dba243c61b0b86) (w 0x121c42085b5045a 0x108420e871b0712 0x1dc43c18a8906ae 0x137c30d85811262)) (q (w 0x17d441285f1106e 0x121e41a882b0ff2 0xe441dc80730f21 0xcf41b18367037a) (w 0x156401285370a72 0x1b7c34886850d02 0xc2c00b83110db6 0x171c2fd84fd09fe))) (q (q (w 0x108c1b28389090e 0x2c741ab8421083a 0x1e0c5b186830e36 0x186c2c084df1262) (w 0x209441b816d1072 0x20ac41a85f50be2 0x20cc05d882d0ff2 0x9641e8bc5107e)) (q (w 0x20ba039c7251821 0xdbc5194025804a 0x1e1c37e846082db 0xd5e1b885a0837b) (w 0x2bfa1b2c34d0721 0xc0c5c24367875a 0x102c59b8308890f 0xc1c22344cd8ac6))))) (q (q (q (w 0xdc43eb44f78606 0x155612682388a27 0x2b1a1abc3570395 0x14845a745138a26) (w 0x17ee11b82ba8ab3 0xca012cb6b0049 0xf84238468180ee 0xc1c2b685dc8d07)) (q (w 0x1a460c281768d0b 0x1ed407c8c1b0249 0x2ec41686bf97c6 0x122c3ec847d1062) (w 0x1b6e41980251082 0x20a43da82d500e5 0x20cc36d87fb17c6 0x1df2039c0bb105a))) (q (w 0x1b6c03987910272 0x94418847f0fb2 0x1afc3ec40259066 0x2ec416802508a6) (w 0x12c6db1066 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(18,8264925041732094509102),(23,954875282531164297),(26,62871522110316104501043340),(35,1835103),(69,126033542186047456325828627),(93,6420043450085575999534),(95,7707632599821125231960260919255132),(126,707150362641645626),(129,124826313759667768529502267),(136,1058466873409495179),(142,14832279698),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,9298086821201158496334),(167,14905419600110310195234),(168,92918531571846),(169,95117554827398),(170,99515601338502),(174,194620672491619),(182,121510599155912),(187,819750800968704134),(188,1035923583082487942),(189,1035927981128999046),(209,13872496542762679066649),(211,2028384577127457100133599765872650),(217,837765199746654346),(218,1053948428227559595),(219,1053944578930204810),(220,1053944579064422538),(222,2596450519885927888721681714757658),(225,7084346957107501006992),(229,9298244509318241714380),(254,284378990019264943986674732126636339133730541925810210),(271,1013427025824710702),(281,11289920813158069854226),(284,837769598330101906),(285,1089973376620331187),(286,1089971177462849682),(287,1089973376486105234),(290,7545972485668694533214476157222994),(293,14362796146),(297,1135043461982617785),(306,8929215044004330766538),(334,1116998273120780440),(336,1116994424628682904),(368,8929282601297611768013),(384,132506252443860),(392,1468216364308684806),(402,3416435),(413,13909421561056970309724),(416,133053122240658),(417,14161232019),(419,2332724719933924086383570313297926),(420,8929066404872709161106),(421,69521315265630145689002184),(427,9298244509318241714379),(430,8634067138824709456076),(434,1058460275534569670),(435,132505379938511),(437,316950433490448339557239455806),(452,108203325463027739284398121),(458,1053958323832209555),(491,1522279352254496851),(492,1522266157712302098),(517,1139543212648243401),(521,12885680192),(522,139103053766856),(527,16711942240),(533,119311441690777),(537,136903762043084),(542,136903761952921),(546,136902151110809),(548,1135009373095297180),(555,2596450520792732942904845803315262),(556,123709756735695),(572,73148646126798443791212718),(573,2596457951153937287620437081817150),(579,8671005660219488985293),(583,76171182131347189529133243),(588,1139544861982810325),(589,15200693644016407478328),(597,139103053611165),(598,995414277253963912),(600,8265136760399987286172),(601,1135030266232520860),(602,626469297404125666106557399184),(604,1085491220020134095),(609,123709286916303),(614,1139543212648243404),(624,194621209395299),(625,11806479192865622130736),(627,15705358563),(628,1859799),(629,16242262243),(635,1117015867454570701),(636,132506252443863),(648,1013429226660282414),(649,623996742093032377856596467912),(652,65289816507438526236926088),(653,1085495067438309552),(655,9298244509318174605513),(665,20106865613482366968483541180318138385),(681,2039922),(682,102266796662930),(684,1085497268072095913),(685,20771479616325677961960456857401491490),(687,2271899778577775247328590166507564),(688,13429788193594314162220),(728,940873120095352197866945404979),(740,12013748371),(744,13724936101522781667380),(745,13724936103172250435636),(746,1139547611231781084),(750,9335169527061367455956),(752,16645005533),(765,1094477525197996179),(767,73148720008360226878767308),(807,15643415502335595233342),(818,14351864145614343323654),(819,14056995511447220584504),(820,13892730926),(821,15503982688),(822,3088755),(823,14942159955973048975366),(824,14315123789751604543522),(825,15089887040847405711394),(826,8006823787225169404044),(827,309519165923780306318905442351),(828,1139543212648308937),(829,2842939),(830,3547451),(831,138554573168849),(832,900817243528568966),(833,990912328840200339),(834,9335169527061703000269),(835,3186967),(836,287236849347511855567058911254),(837,3318039),(839,3350817),(840,819752450638798982),(841,15938563407514948059198),(842,3187043),(843,58035154645469445224915002),(844,132504104665233),(845,2596450521700091462463364203692094),(846,91580853711258267641577520),(849,11179303436497883742270),(850,2744623),(851,684627416971264024),(852,3186995),(853,12953518129),(855,981870490875461722),(857,3547447),(858,113643749955255696299327544),(859,2744635),(862,3416379),(864,80273610948675),(867,11843305125368624963622),(868,3547457),(869,2596450519885927753594450164989974),(870,2028448957264014187361744988487686),(871,3252597),(872,14647165200672710262850),(873,3285347),(874,14942313105852063088706),(875,15052993570294320398402),(876,2941243),(878,138552827355238),(880,3023183),(882,8301953677456122576942),(883,3481935),(884,3514703),(886,8560226104488653357120),(887,9298240006267967611082),(888,3318099),(890,12282347566),(891,3416411),(894,3514715),(895,9187473962985214648456),(896,1035908187906162790),(901,111528129662833258088038480),(902,986403780672577675),(903,1089951383434608754),(904,1080944184179867760),(907,2454451367624186462040841685172271),(909,3449191),(910,12953493680),(913,2596448044913134032524009166798896),(915,14698373270),(916,2973999),(918,20272958265725159303583896166506029098),(924,13466573562360965169186),(925,702641815480746012),(929,3481969),(930,8670987647470515396778),(931,3121511),(933,972895731106103431),(934,11437247068317056966678),(935,2474741208495294084009736333312074),(939,1116972981198831736),(942,1053922586415644778),(945,14429339750),(946,14429905050),(950,11585118287070851620890),(951,34154552746586023922057254),(953,2596457951153752797660602337820734),(954,114363102478407),(959,3383667),(960,128457112667268170233217104),(961,15495841549745918820414),(962,136904298914000),(963,15790989454925271646270),(964,123709823819987),(967,2842959),(985,15200693646216638857308),(1023,1080959577744744497),(1025,132506722107501),(1026,16616688732438838669006218255830958086),(1027,9187316319954550644782),(1028,11621728020403931463718),(1030,1080943079768596527),(1031,113643491664804369251631160),(1032,94905178363250421312970778),(1034,94905178255164030256037917),(1035,316950433490448339558178996286),(1036,810746350761476242),(1038,20106703344301110340738612848971055138),(1040,963870386017198226),(1041,1135006073687965820),(1107,114852675792889672457085020),(1155,1139544862318485724),(1156,864786795631353905),(1157,14698127510),(1158,126457662546031),(1159,1612349146718330947),(1160,1612349146718330915),(1161,14832836817),(1162,1117012568180719711),(1163,131956831797359),(1164,3383655),(1165,11474370243894366781478),(1166,9150621011627119288416),(1167,2629935),(1168,3449209),(1169,132506990542953),(1170,21270102391356941145946674840776343600),(1171,2596448045819939104729817162383408),(1172,1040432131049119914),(1173,3383599),(1174,100067235602495),(1175,13872496542763753201752),(1176,15237587132713985097790),(1177,3088695),(1178,3121521),(1179,316949526353262665233898815514),(1180,2596450523211285630467598665105464),(1181,3383611),(1182,1035907085978312769),(1183,3481959),(1184,326709291078435961818335451485943710072878),(1185,2596450523211285643983345752408126),(1186,1058466873409683663),(1187,15033319520),(1188,119311240405195),(1189,963853891261636663),(1190,13614273654227544555582),(1191,1053921484756230209),(1192,747749032988717620942231429162),(1193,13614192556444741918762),(1194,8855419025868775497821),(1195,864786790262235195),(1196,128657491705979),(1197,102266795728959),(1198,9150449786876590481433),(1199,91277958146519967740592175),(1200,102266258858047),(1201,932354533937168400),(1202,1094477525801844870),(1203,11437526296992653131814),(1204,2596420795723388815156560611590182),(1205,1139544862318362829),(1206,309521583996834513706558095408),(1207,837771247731761298),(1208,11843359168564891631658),(1209,8154325639884241059904),(1210,1139543212648366288),(1211,123709823869082),(1212,86319984803898),(1213,14362230886),(1214,9187491964736656015496),(1215,123709018415257),(1216,132506252411087),(1217,14429667481),(1218,95667847634990),(1219,10336018486),(1220,14362730574),(1221,117657543196806),(1222,117659489419398),(1223,1013428123927216264),(1224,100060793061422),(1225,1134987379439796270),(1226,819735405523288110),(1227,13688060632172455690332),(1228,968384431072116872),(1229,3514721),(1230,132504104665257),(1231,132506252411081),(1232,3449143),(1233,1135026965348048954),(1234,1008911882130563130),(1235,1135030260057505857),(1236,1008926176184377434),(1237,981864992377716826),(1238,14430134426),(1239,115154685747236362636640282),(1240,1134987379708313724),(1241,864771402066083904),(1242,1008886590141939808),(1243,837749804301860922),(1244,1135009372759793820),(1245,9298028310144627409052),(1246,2028448957264014187371642338213922),(1247,1013426478418354380),(1248,139103322177743),(1249,1040449725382910154),(1250,8154442781860312916155),(1251,1139543212648317098),(1252,139103322103961),(1253,139103322218696),(1254,1139541012551123098),(1255,119861129502799),(1256,1139534415145410638),(1257,9335065928871204085851),(1258,12886401088),(1259,3481903),(1260,1094495120404332698),(1261,911162559152462536124947628080),(1262,120410617364619),(1263,1013431426891808968),(1264,8043708237934213775455),(1265,15237506034931182460966),(1266,123151745400878),(1267,14362992686),(1268,3121467),(1269,1013426478418354376),(1270,123709756670157),(1271,132506252378321),(1272,963855541401804879),(1273,139104060407925),(1274,3383607),(1275,689133765914607750),(1276,9335065931624279081170),(1277,626472622208433566263493066932),(1278,981897980679020598),(1279,819735405792378934),(1280,869295343665315976),(1281,3547439),(1282,1117010368218447929),(1284,3416445),(1285,9187577545777181294729),(1286,963876435008110638),(1287,8301854572422441320502),(1288,9298028306845622304814),(1289,120410953179289),(1290,869296443176206390),(1291,14020102025498824958044),(1292,117659825176744),(1293,14315123807345938333762),(1294,8265010638717283434592),(1295,7121280983697672077370),(1296,76169447898688190000627775),(1297,10336018579),(1298,12550611091),(1299,105562914799680),(1300,9328771118),(1301,102814740168794),(1302,1058448728581857446),(1303,864786790262235191),(1304,105565330718783),(1306,1062978718233223343),(1307,11474424287090700599338),(1308,3121487),(1309,1094504467595583658),(1310,83568118579224),(1311,14698602643),(1312,3383631),(1313,138552827453561),(1314,138555109851265),(1315,136352327803005),(1316,136353804197953),(1317,9298172437973059895374),(1318,136352327802993),(1319,136354475286653),(1320,136355549806721),(1321,136354475802753),(1322,1117015865105063990),(1323,9335137996915838034141),(1324,8301989710653403234502),(1325,1013426478284120262),(1326,136900875042862),(1327,1013416031312617608),(1328,116560313409685),(1329,927847088032440384),(1330,783706608773414958),(1331,121508115734677),(1332,126458200178799),(1333,927821796849270862),(1334,1117019166458519654),(1335,9150670557827942449320),(1336,132505715417264),(1337,131957100232815),(1338,1053965469784858720),(1339,9298167939323382202461),(1340,15772237997),(1341,1135039063399211180),(1342,3383659),(1343,916182623507745332878251966514),(1344,123153356161078),(1345,2535600816102068336287974356025400),(1346,11843386223151427600446),(1347,977373487780929670),(1348,3449203),(1349,9298244509318241452204),(1350,983142),(1351,76171219020309195453202601),(1352,8707908161061572706400),(1353,21270183535850636224066439779113746480),(1354,2039862),(1355,14429667475),(1356,16643981366),(1357,933990),(1358,8634062630277010899082),(1359,8634062630274930524298),(1360,120409074057386),(1361,1085496717980852429),(1362,7084382987553988771984),(1363,981890281547505754),(1364,981897978665754648),(1365,287236849347511855016967454742),(1366,14020520861914041892980),(1367,309520072913306434920503533623),(1368,977380085656101010),(1369,3121529),(1370,12550586515),(1371,2596457951153937292122937868648504),(1372,986405976541315206),(1373,983154),(1374,221207),(1375,933942),(1376,272365549059270748955935588390),(1377,990912328639144083),(1378,1058469622188753101),(1379,9150670557827942711496),(1381,12282183827),(1382,15101264077),(1383,2028404384168011861222355525255174),(1384,2170465435547780508135207559380998),(1385,14698340499),(1386,1121515617918500910),(1387,986405978420363398),(1388,111830250549877308759097394),(1389,477901379235328234814671306888),(1390,111830139837875022511693879),(1391,1261703),(1392,8265127718561686536288),(1393,123709622509772),(1394,2580783),(1395,1116976274834137143),(1396,9150422825756194070571),(1397,8892389116998885998797),(1399,927847086824366158),(1400,136904298930380),(1401,123708951339206),(1402,2040035),(1403,15772434571),(1404,120960977617083),(1405,3481963),(1406,1859767),(1408,94904920018759747295854618),(1409,91277958128505568962666538),(1410,14020592919508079820916),(1411,13825409102),(1412,117661636903050),(1413,108202919603130169624551471),(1414,16242229475),(1415,11142297343512682029098),(1416,1117016417008984216),(1417,32644945174231755805507610),(1418,95207409795660822098821162),(1419,139104060407989),(1420,896305464738883709021490470959),(1421,2474726351099091641509265270980634),(1422,3416427),(1423,2974007),(1424,15975429841075831193642),(1425,117657408643097),(1426,123709890977992),(1427,1044962122311188519),(1428,123709488234700),(1429,8302003222551595630742),(1430,119861130412127),(1431,91580374014819517065412634),(1432,12953518253),(1433,15101296841),(1434,139103322202313),(1435,139104060383445),(1436,981902376980406299),(1437,114852565058373787126030365),(1438,7896156823134823178374),(1439,138551351058529),(1440,1139539913039519898),(1441,1058466322915647686),(1442,123709823754385),(1443,21270183535853054260186620573977657400),(1444,2596450519885927888721682251628570),(1445,2596450518979233524010710370738238),(1446,1135037413930541228),(1447,1085497268139204777),(1448,1139539913509396685),(1449,1121528813870252208),(1450,123709622419609),(1451,9298244509318241820880),(1453,12765709902292852490266),(1454,138554908754132),(1455,106115221495953),(1456,1035925232752582790),(1457,15348267597156242407486),(1458,9335137998015416770772),(1459,15200693646216638922860),(1460,2596450519885927753596099096821786),(1461,16308879406),(1462,114363102478471),(1464,12953452601),(1465,128106058088617),(1466,132505111371945),(1467,15101296721),(1468,15975159621249294188566),(1469,8486466158589753508040),(1470,130307229155533),(1471,108203325476542386793103430),(1472,21270183535851543029125133690326450256),(1473,783709904556113949),(1475,71032878418060948539039944),(1476,783712100156645393),(1477,121510263660744),(1479,9335169527061367455961),(1481,837765192430837806),(1482,8707921672962785788108),(1483,282282369181081190045405478946),(1484,1139544312227045589),(1486,132506990485703),(1487,111228886720091576758763568),(1488,114363101438023),(1489,15101239504),(1490,132506990280809),(1491,1139544861982859464),(1492,13873000952519625441368),(1493,1121528814205984976),(1494,76473708761179823231574216),(1495,123709555384477),(1496,623994928667413969166757707983),(1497,128657491853515),(1498,8634058125577939419334),(1499,1013429227465588782),(1500,132506252443855),(1501,131957302051020),(1502,120956816359563),(1503,8117522241875204046988),(1504,13097485548602093813766),(1505,123708816728209),(1506,16711532590),(1507,2596457951153752811172501670985776),(1508,810743601982406702),(1509,8356830640249743220153587906314320),(1510,8043618171440365387911),(1511,783709901133422609),(1512,990912328639324365),(1513,9187347845151943131182),(1514,15385161086953734439004),(1515,129359785583222627934887998),(1516,12952477745),(1517,1085497818096500936),(1518,579425459663930110651060027592),(1519,4237612590691432268234321509566406882228658205),(1520,113811130794000),(1522,11208376458),(1523,14020102025499160502364),(1524,8855306451275415355536),(1525,2596450520793212621307754507272254),(1526,9335151511563212128460),(1527,76473745650166570851860680),(1528,9335174027361318961352),(1529,810745251384066094),(1530,11677876270),(1531,3039579),(1532,8117544759873340907660),(1533,72543851081006264855240848),(1534,12322934001328496173130),(1536,8486479672687237652682),(1537,132505110683753),(1538,9150670557826936078536),(1539,132506990485680),(1540,783712103579369489),(1541,1058466323519676623),(1542,1094504467595583690),(1543,1067455377946534026),(1546,1103511116020621519),(1547,1085496717980950733),(1550,76473708765686172443377864),(1551,129207784562827),(1552,12064621030353373036610),(1553,1139516820275134510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ba039c5c31281 0x130c26b445395c6 0x2ec4168025043e 0x130c22984d88d7f) (w 0x129c05d882d043e 0x1ca35fc0250d7e 0x10bc18b883f158e 0x20b4012821f0986)) (q (w 0x20bc20d86130176 0x12dc1818a5b06f2 0x87c26184d909ae 0x210405d882d004a) (w 0x19ec15840738d7e 0x130c4f68ae28cf7 0x2ec4168025043e 0x130c26c8073105e))) (q (q (w 0x2ec4168025043e 0x272c60e407397ea 0x1b6e4e584d68d7f 0x20b410f84c300e6) (w 0x2ed2039c0250176 0x144403946df8652 0x102c5da4073804a 0x1362205c3030652)) (q (w 0x20b410f84c300e6 0x135a012c0250176 0x14946114073892a 0x14462b68ad48177) (w 0x144437ccb4f1845 0x20fc33188290176 0x210432f883b0cb6 0x18cc30845118caa)))) (q (q (q (w 0x1be42b78bd30e4b 0x198c41485110176 0x197c41d865b107e 0x2ee41986551082) (w 0x20fa288c2bd104d 0x210432886f9978a 0x10fc4e54753804a 0x13523bec4d909ae)) (q (w 0x196437c47d79396 0x1b6a37cc0251076 0x15b422947fb866a 0x2ec26c87fb0b42) (w 0x114e37c8753004a 0x1cba3fdcbb713dd 0x1fec26a48398dd2 0x1be422989ef0942))) (q (q (w 0x9601280bb0ea6 0x168205dc67d0561 0xd72229c30906f2 0x2bc237cc30907f2) (w 0x12545dc47538756 0x18e430785a08ff7 0x73c2d149418ada 0x1c2c2cb49ed8426)) (q (w 0x209c1748a5c8e17 0xbda519c2bd140f 0x28ce0128a3317e6 0x1e4450382c11811) (w 0x9417b8a07842e 0x19045e34a339466 0x20ca52dc64b0c8e 0xafc5e94a339466))))) (q (q (q (q (w 0x945198807900e 0x20dc28589249467 0x20943c885f30752 0x209c5e482e9042e) (w 0x192c32082c1059e 0x2092492c1c903da 0x20dc41385f305d2 0x24845e4892f057a)) (q (w 0x285c3c88777042e 0x24943ec848b025e 0x72401286410b86 0x1e441d4870a924b) (w 0x2f243ec82170916 0xba441382bd0582 0x17bc41b88250a16 0x1904492883d0bd6))) (q (q (w 0x7240f680250c96 0x20fc419841b05ee 0x17ac41b470b9076 0x2f8441649258a16) (w 0x2b261cf83a914bb 0x1d9c3a18ad58b2e 0x9432586410c0e 0x2092576c26b0836)) (q (w 0x209c5e482e9050e 0x2bfe12782c105a6 0x170c333c667142d 0x163c2674b598c82) (w 0x1da4504899b0c62 0x19043038aed0ec2 0x9ac20d80250c8e 0x2d6441e89250916)))) (q (q (q (w 0x9457f87d90916 0x20fc385826b0836 0x20cc420883b1466 0x173c2e6855a8b1f) (w 0x192c3208ad48e17 0x190428b86070302 0x2f2417485108303 0x18442f4818f104a)) (q (w 0x165a288c2f70392 0x192c32083a50a2a 0xe940c0870a874b 0x18c42e08511107e) (w 0x1d0c50489210c5e 0x20d438487050e0e 0x191c32087f91056 0x60601282f703da))) (q (q (w 0x19040c08ac9099d 0xffc2374181804a 0x29945de8045014e 0x49456580b7003e) (w 0x209c17480f9104a 0x20c43ec82c1059e 0x29e23b847d0916 0x144412b8a071791)) (q (w 0xe9601282f70392 0x3940c6807717d1 0x20bc21187b50172 0x29c0c083a5107e) (w 0x60641d802505ee 0x21021d2c0ed08bd 0x6062c788330302 0x170c41b85eb1079)))))) (q (q (q (q (q (w 0x248430386050a16 0x144601286410e0e 0x133c097839f14b9 0x1f64403883f0a22) (w 0x9ac012864115fe 0x29e41d8025014e 0x106406f83ff0151 0x42453280230032)) (q (w 0x2e44c28a2501ee 0xa2441282e9104e 0x20bc21187b5051e 0x940538807107e) (w 0x163c41988410302 0x6062c58848814f 0x144602080f313fd 0x1eda2c7c28110b5))) (q (q (w 0x6bc15d47058172 0x212c21187048e0f 0x13942a5470590b6 0x1da654284e28e13) (w 0x1fe628a85170ab5 0xaea403c57913b5 0x186442148358362 0x229e30a88a6924b)) (q (w 0x7be0f781f10ce1 0x261625384a30611 0x27fa4edc24d0575 0x214a503c00f001a) (w 0x212c2c38a338be2 0x214c2f8884a94bb 0x840f38690950b 0x162452e89908d23)))) (q (q (q (w 0x245034a85950a 0x141628281ea9593 0xa7a56acae31095 0x15fc4124aed849e) (w 0x277e20089de95ff 0x2dbe239809d08d9 0x2e1620083f908e1 0x2e3627385bf0bed)) (q (w 0x2e46084810513fd 0x152c2a2837106b5 0x2ede14982f69737 0x281e16982cf140d) (w 0x216a5dcc2cf1591 0x2ee25e2c423152a 0xce401a4bb985a6 0x5ea19cc07f032a))) (q (q (w 0x5c40f54bc78312 0xafc15e8ac897a7 0x2f8e0e485a497c3 0xe7c3c9805f1091) (w 0x7340284bf38752 0xe8c3c94bf58242 0xa4c5644bff90ae 0x10542384c09851e)) (q (w 0x304e11685b49823 0x29ba60cc54d0a71 0x78260dc157040a 0x6844a9469d8d3a) (w 0xdb41e54953900e 0x2c060cb8b00983b 0x522611c0c71369 0xfec5c54c25812e))))) (q (q (q (q (w 0x18b25c5c47508e6 0x6b41a445578aae 0x19fc2b38448984f 0x30ae57282b09853) (w 0x1fa2616c1a111b5 0x1e82617c7a1025a 0x42c5704c318266 0x30b6616886895c3)) (q (w 0x8f2404c809055d 0xab2619c2bb057a 0x30de0ef8c3595ca 0x19243268b2f03bd) (w 0x152c6078542965f 0x30e6394853a981f 0x30ee3e080c30d4d 0x1cea61ec1310e75))) (q (q (w 0x5a43804c3f8256 0x5ac0b18ace9883 0x5ae0fd879482c7 0xcf4621c54d0a91) (w 0x311e49a8596988b 0xc4617c8c210621 0x77238bc1fb0e2d 0x8b412d4c219406)) (q (w 0x247e48f81dc9893 0x13b617f84ed159d 0x312e36189f504b5 0x15da5aec63516b9) (w 0x30d40f14c4d839e 0x19243268c36986b 0x16944374c378c8a 0x3e424f8472989f)))) (q (q (q (w 0x314060898a98a3 0xfac1fd847298a7 0x2c0654c558e1a 0xfec1f54c57800a) (w 0x316e0b488d898b3 0x317618483df1821 0x136462fc4a30985 0x3186023844309aa)) (q (w 0x318e05880b51355 0x2352632c08f0249 0x272a633c8d10b86 0x2f6a36fc9130dbe) (w 0x135a5edc5a514e2 0x1d4e02384d50ea6 0x8fa634c32b063d 0xca418f4c6b849a))) (q (q (w 0x191426f85b498db 0x31c629185a098df 0x31ce2a283710a95 0x165a63ac12b0fbd) (w 0x28bc4224c778746 0x316c4274a2f925a 0xd3c249847298b7 0x31ee07b812498f3)) (q (w 0x151263ec5670a89 0x1a4a626cc73189a 0x31fe30c8b219642 0x320600680090e1d) (w 0x320e10382030011 0x34004814703d5 0x5160068009028a 0x26da642c293051e))))))) (q (q (q (q (q (q (w 0x2f22643c00d0012 0x2b2400782ed190a 0x321614782930512 0x2654644c2e9136d) (w 0x74409280b500c2 0x322664489fe9917 0x323643382e91099 0x322c033810b1911)) (q (w 0x323e0838a229917 0x32461448c8b9916 0x20925c9c2ed1725 0xa245c98a1505d6) (w 0xe8c2d288569927 0x1e3c1c14c958726 0x1934325864708c2 0xd1453c88548f1f))) (q (q (w 0x73c64a878f067a 0x26443c9848301da 0xb4c50a87db10ba 0xa2402e81d105aa) (w 0x313a4c8c2bf1926 0x21b2627c3930746 0x1e3c19e834514f2 0x49424180e9189e)) (q (w 0x287c3ee88630f2a 0x264464482e90162 0x19c036806100ba 0x73c6498c91191a) (w 0x264614482bf05a6 0x32120a2c00f0289 0x4bc39d49919322 0x1045f24a1f8022)))) (q (q (q (w 0xbb45e44a7983d6 0x1e525f2cbe1057e 0x3c6434c4f825e 0x2dae5b5823c990b) (w 0x1f724c8c2f51321 0xfb2648c795025e 0xe0a649c46707f6 0xe8c1a288070dc2)) (q (w 0x3400789b2992b 0x190464a4c978012 0x26ca64ac64d0c96 0x19c34b4c9980ce) (w 0x1a5e517884505d2 0x326e030806702a9 0x326264ec0b70249 0x4244d94c9980c2))) (q (q (w 0x4bc3cb4c9f820a 0x255c42f4ca18fbe 0x328e0e7854492af 0x2e6a652c5ed10f5) (w 0x61c0f54ca795fa 0x26444ea4ca98316 0xfa234bc9910d2e 0x15ac2a243e987f6)) (q (w 0x2d405889948ad7 0xb941738125016e 0x19c5c849918d2e 0xb94171892d1086) (w 0x22ba496c9910d2e 0x1fda655c3a10752 0x26d2656c47d08fe 0x32be4348109020a))))) (q (q (q (q (w 0x21922b3c56714dd 0x264449681050bea 0x1840a9869705c6 0x4b43c84cb180ce) (w 0x4140848a6500ae 0x26444b080f70fb2 0x1a5e658869705ce 0xa1434b85f51431)) (q (w 0x1f62142c92d051a 0x4ac3ee428d9706 0x108c3d746978f72 0x25844ab49918fea) (w 0x2e0e4f785a692af 0x256c42f82e91089 0x19c0308c889963 0x321c1748ac89913))) (q (q (w 0x32ce09387da990f 0x32d63c981250a22 0x2caa65bc1270fb9 0xcf418585430ad2) (w 0x19343258383070a 0x32ee2b185a29973 0x265402e80c31969 0x209414287b700ce)) (q (w 0x32d617485f505d6 0x7ac033818702f5 0x13e42508b82997b 0x17c44354cbf841a) (w 0x142465f886f0a16 0xd141c04cc190e6 0x33161a283829987 0x21b403688630746)))) (q (q (q (w 0x331e520864d0c96 0xe8c092809d1971 0x1b464488630186 0x323265cc8431726) (w 0x322465c8a3f198e 0x32fc43785f1161a 0x32c452088431726 0x32e40c98aec9973)) (q (w 0x32d42f382850bda 0x3cc54b4aed8bea 0xa8416f8c891973 0x210c5c982850bce) (w 0x181a65fc5f5196a 0x12a43af84d50836 0x9ac3208cc115da 0x210c5c985e710e6))) (q (q (w 0x4d443481270fba 0x32c465a82850f72 0x93c65f4aed8bea 0x1743ca4aed95da) (w 0x32d44218b9315da 0x41454b4aed8bea 0x1740308010952f 0x2bb454b8cb580ce)) (q (w 0x51c1f28a9e997f 0x6bc0d6810d00ce 0x17d42f3829c953f 0x32641728994853b) (w 0x2a5c4cac1d100ce 0x2a5c03381469983 0x49c39d41ad835a 0x2bb2664c0f7198f)))))) (q (q (q (q (q (w 0x332465f41ad835a 0x18403382850d4e 0x8f265fcaed152e 0x32fc12782bb0bda) (w 0x2bb454b81ad0bea 0xa76142829c835b 0x32fe41882ed1099 0x27fa664c04b028d)) (q (w 0x213a532ca6505da 0x2352665c83305da 0x32b665687e70916 0x1ea20a6c14d1161) (w 0x2342666c7ad0b86 0x17d45324ccf8b86 0x2bb4161829c99a3 0x1e4c65987b699a7))) (q (q (w 0x332c1468cd585da 0x17b42078c9309aa 0x120c5ac4cd78bea 0x216c42e8abf16b3) (w 0x2d6441e4cd98fb6 0xbb43ec8841107e 0x32fc20c841b19b2 0x3dc2fa85ed19ae)) (q (w 0x49402b8023021a 0x6b4142826b018e 0x334c5768a970bce 0x2d6611e82ba9083) (w 0x334e26a8acd096d 0x33543da8b890f21 0x49406482c100aa 0xa1454b8cd10212)))) (q (q (q (w 0x2bb40d68841053a 0x215c176883a835b 0x212c176882e853b 0x2f92420c1ad1077) (w 0x20ea5c4ca2f057a 0x20ea5f2ca65152e 0x33560928cd1818e 0x1f6c4c381270f6d)) (q (w 0x2e2410b82c10f26 0x335e517884105ee 0x335c1768b6b0575 0x33545f2800b0086) (w 0x2afa5b5ca2f057a 0x212442887fd068e 0x1d0c621859497cb 0x19045f2845f0df6))) (q (q (w 0x2154326864b0c8e 0x28bc17b81ed192a 0x1e4c1d1878f067a 0x20ea37dc849053a) (w 0x18c241dc30d1466 0xe143718a091886 0x1e3c19e86fb1076 0x120c64a83a310aa)) (q (w 0x19043ed87931092 0x7b4326864b0c8e 0xa7614e8a2f05ee 0x87c05480dd179d) (w 0xbb43ec80a70f22 0x19343208069053a 0xbdc5108013197e 0x86410b8cd1145e))))) (q (q (q (q (w 0x3a442082f7031a 0x4240828a6501ee 0x28bc15e82c3021a 0xa765c48b6b0572) (w 0xa40728ab101b9 0x4bc3c54029816a 0x1e46033829c8df7 0xaea3ecc18d01b9)) (q (w 0x27dc09241498292 0xb0c4c9483b80c2 0x1c445cd875d192a 0xbdc0f6820d03ca) (w 0x29ac41d810d1456 0x7444ca8cb50296 0xa740368061125a 0x2a5c3e0483b944a))) (q (q (w 0x81c15e800e9083 0x28e41c1492d8406 0x1a9a4fbc3a3114e 0x20ec14e80611082) (w 0xb9442547918f22 0x265414e483b90f6 0x6bc5cd48418582 0x1846638cb4932b)) (q (w 0x21043c8829d00ce 0x288620d84d89083 0x28ce14e8cc11095 0x330451982e510f5) (w 0x6bc2a54a33853a 0x13ac28385f69473 0xaf4654814494cb 0x182c2254ab1857e)))) (q (q (q (w 0x2a7259bc639166e 0x2cda1a1c00b0686 0x12da59bc4d51666 0x29da5b5c303060a) (w 0xd144fb4a77995a 0x236c46e87a111c6 0x2dac59949e593ca 0xc241e68ba293ef)) (q (w 0x2c442ba85a313ee 0x2dac54589e496d7 0x27960078193052a 0x64c14a8b6b1191) (w 0x1904591800f13ca 0x3340e8864d0c96 0xb0c02e8a970f22 0xd0c15e82c1057e))) (q (q (w 0x2104082806d035e 0xa740f28a3305ee 0x64c14a8b6a93cb 0xbdc4f28a77001e) (w 0x3340d781e50686 0x1b402e8a970f22 0xb0415f81050586 0x28cc14e8841057a)) (q (w 0xa742e482ba853b 0xbda14ec841020a 0x106c26a4791852a 0x2a2a4f2c4771083) (w 0xfa2519c1eb035e 0x2dae2df85ed08ce 0x13525c4cc4b05e5 0xf0c1844bcf8886)))))))) (q (q (q (q (q (q (q (w 0x194c3164be5877a 0xd6408084729897 0x32b62bf85968203 0x6da65fc18b0b45) (w 0x33060ab8ca90086 0x7e4663c50b0b25 0x27bc28f4cd18b12 0x95c483451f860a)) (q (w 0x147628e85a299ab 0x267a1d2c6250749 0x166431c4cd7887e 0x336e2ed863899b3) (w 0xc2266ec34508c1 0x153c5f54cdf878a 0x24ac0ef4beb8ca6 0x14e2670c1a10b0a))) (q (q (w 0x18643274ce38342 0x339e3ad85d099cb 0x293c471865b1209 0x2cfc4d3887e949f) (w 0xbac07681bc934f 0x2cfe14280e0837b 0x1f02674c6f51049 0x30a2675c7b70bea)) (q (w 0x152c0f482690c6e 0x1e3c1a288bf172a 0x41c079835b116e 0x3a44c588a50136) (w 0x494033806100da 0x7a623b83930bea 0x13540f4806118a5 0x108c45c8acd09b2)))) (q (q (q (w 0x17d42f988c5161a 0xb444fb41e98836 0x28fc5dc800f079a 0x174103820d0392) (w 0x136417b8c8900da 0x2f14576884f159a 0x33ac0f488451096 0xa8c20d8abf0b56)) (q (w 0xbac1748ce905c6 0xf320f4c2e9152a 0x1f023c7c06d00ba 0xbda576c8b90846) (w 0x30a61038bc5850e 0x33a618283070799 0x23e2576caed1189 0xd442374ced868a))) (q (q (w 0x1d1c27f43518926 0x33be02181ea8e8f 0x72412a818d1791 0x2dc59f80e505ee) (w 0xa1420d8957104a 0x33ce4ea8cb099e3 0x39c3828a0b0065 0x2b2412a8257167e)) (q (w 0x1c16142841b109e 0x23c08b83050151 0x39409282550066 0x19c38280b7167e) (w 0xbdc10382030416 0xa8c20d8cf119e6 0xa1417482eb05c6 0xccc019470583d2))))) (q (q (q (q (w 0x12b4103820b1417 0x23c64c4cf185ee 0x32c405b8b3f024a 0x136467884d4967f) (w 0x2cfe1428067167e 0x297c184833309b1 0x255c412821f159a 0xa8c20d8705167e)) (q (w 0xba417582e30c82 0x2d544cf41e983d2 0x4144c547058606 0x8641098ac892af) (w 0x84410b8ac899e3 0x33d624b897699e7 0x130a67bc4311095 0x135426b8cf9884e))) (q (q (w 0x2b562498ad499f7 0x277a4afc58512bd 0x2b544fe4cfd885a 0x27fa56ac04706fe) (w 0x2d7267fc0b1016a 0x2746494b5d880e 0x314e0648c529927 0x33fa604c2891811)) (q (w 0x274c0234cff816e 0x12662eb849893a7 0x2062403c653100d 0xecc6384819801e) (w 0x2f9e3288be698e3 0x321a453c653114d 0x185c40a4c87801e 0x102e197840a902b)))) (q (q (q (w 0x13b2053c047014d 0x15f463b41438286 0x31de3118ce289db 0x3012668c65919a1) (w 0x186c05f4c058bce 0x159e0ab8566817f 0xd0a014c1590051 0x19644a14343820e)) (q (w 0x2d1e3288b469287 0x2e02396c4bf0e59 0xc0c1a54b818ca6 0x115e32f84568697) (w 0x156a5a5c6211695 0x13bc3fc455b89e2 0x1c2e278870a8ff3 0x58a63fc2e318fd))) (q (q (w 0x13bc40e4163827a 0x2fae2bc8bea903b 0x254a0dec6250379 0x18745ef49538b0a) (w 0x2f2e32c8bca97bf 0x2ff240bc651102d 0x161463b4bfd897a 0x2fe32c80be98ef)) (q (w 0xa2613c00b184d 0x184c5a34029800e 0x1cb62c1872c968f 0x2d2a22bc4bd08ad) (w 0x195c63f4b4b897e 0x2fae30a8bea98ff 0x281a4a9c65312a5 0x1f6c14282f7040e)))))) (q (q (q (q (q (w 0x32c409a812f0f6e 0x209402e879300ce 0x281e17482a305d6 0x338e17b81ad1095) (w 0x281e1748a07109d 0x81c64382cf1965 0x32c410587930406 0xba417588250546)) (q (w 0x2cfa659c2e90f6e 0x20941718cb319ee 0xa8c50382e905d6 0xba41518cb119c6) (w 0x281e26f84fe85d3 0x26f259fc0051799 0x8345ff45518aa2 0x71c0db49bd8416))) (q (q (w 0x5120dbc1eb19de 0x13620e3c2870506 0x1c542704bcd95e2 0x32c61b6835a97ff) (w 0x275617189d505d1 0x306a659c1ad105d 0x338e0e781c51252 0x5be0b9816f14dd)) (q (w 0x7c13485ef18d5 0x3cc5654173800e 0x33de17b89d498d7 0x7ac67b81c5038d) (w 0x1d9a0e3c9d505d2 0x11dc5bb47818f02 0x33de0b684d696ef 0xbdc1748263038d)))) (q (q (q (w 0x142c48241c793aa 0x4ac37d426391e2 0x275465982f68df7 0x6ca0e3c2eb038e) (w 0x32ce2a285430096 0xbae17586f505d1 0x1bd63d083a31151 0x1e72680c06105d5)) (q (w 0xa0c1344d038746 0x304565800f0136 0x19c0f38d0314d6 0x340417485f500da) (w 0xbac10382030416 0xb8c2fa887b038e 0x31cc2bb4d0185d2 0x142c4804d038a8a))) (q (q (w 0x314c1344d0591da 0x71c174806103ce 0x2862683c24d05d6 0x71c684c203040e) (w 0x341c17485f505d6 0x342e04d82689a0f 0x32640f380c11596 0x71c17482e31a0e)) (q (w 0x3c38041e785d6 0x81c1018c83001a 0x1d5c28587229907 0x7a432586410e02) (w 0x17cc68081c703da 0xbac030826b0bd2 0xbac03382e903ce 0x192c32087229a0f))))) (q (q (q (q (w 0x34040e381ed03d2 0x220c1418c8283d3 0x9ac28581e88e47 0xbac2f981e70e46) (w 0x7a617182e9038e 0x222c1018283001d 0x79c0c58d0703d2 0x71c17482e30bd2)) (q (w 0x3c3ab41e785d6 0x18c20f4c009001a 0x1c8e31782e38e16 0x340646185c3118d) (w 0x21fa683c3450a79 0x17d44604d0d89a6 0xbac0f3820d1a1f 0x71e4ea82e9038e))) (q (q (w 0x2b8a0d4c1a903d5 0x1d1c31641e7894e 0x191c320854f09be 0x170c64042e98c96) (w 0x3400787571362 0x3c0a542eb8012 0x23ea3a3c009001a 0xbda4eac8ff0b86)) (q (w 0x26f44244d11840e 0x344e2858602937b 0x201a386c3590e19 0x24d64538807926a) (w 0x191c24189af17cd 0x142c17449af8c9a 0x184c23d42e98b86 0x142c27f447b8ca2)))) (q (q (q (w 0x345e1038bd29a2b 0xdaa68cc10f14f1 0x634256436b8c2e 0x345a68dc2f709aa) (w 0x8b412e4d17835e 0x71c14e87b89a3b 0x65c61581de9a3f 0x3b433b87cb0a92)) (q (w 0x1e2c54b81fb0f72 0x18c02f87cd0d4e 0x19243268b6d158e 0x1b43da89c30c8a) (w 0x5b41bc84a70f5e 0x2aa43e0842d15c6 0x17e426884770f86 0x30ae2f887c08cef))) (q (q (w 0x1f0402384931651 0x1f043c280469a43 0x349626c80469a47 0x11c3e8867709b1) (w 0x270233bcd211a46 0x19dc3e989cb085a 0x1f3a33bc0470f82 0x1cfc5048be70bda)) (q (w 0x3486324863f0b2e 0x34840fd806d0f69 0x1f4c2f387d10a16 0x272c3e6878b0f82) (w 0xe4c1d883b5076e 0x11dc61587c90cee 0x42c4ee4677808e 0x2cac0638c3b13bb))))))) (q (q (q (q (q (q (w 0x119c4d64b2b8f82 0x124418483271656 0x1f0455480470926 0x124c5718d250cee) (w 0x19dc3e080471552 0x26b60638c3a8cef 0x2cae06080c50d4d 0x28f62bf857d1479)) (q (w 0x1a9a363c6c705e5 0x30ae004800d001e 0x3c00680090eb9 0x3c00481469877) (w 0x340048a6a9a43 0x16144744d23801e 0x71c4134d278b12 0x30e44af4d29804a))) (q (q (w 0x30e62c286230342 0x5a429b872903c1 0x21ac30d84df05da 0x34ae2c288711086) (w 0x30e669581c71871 0xb4416a85e71431 0x6842c28b1a9a57 0xac258dc1c70c46)) (q (w 0xbb44214d2d8c46 0x8643c84d2f838e 0x96a695cd2b1a63 0x137c0b48c77163e) (w 0x7aa58fc22d05da 0x34ce0af8c77832e 0x34d630f861b10d9 0x3400780091369)))) (q (q (q (w 0x3c0048a1e9a6f 0x71c6244d39801a 0x330e2c18cc29893 0x331642a8cc51091) (w 0x1c0269dc00d0021 0x34f6006800f0012 0xe0a69fc00f1901 0x1a4a352c1df0d4a)) (q (w 0x5a44774c219842 0xee42d34d4190b6 0x71c3298ce49a87 0x24de0e3893699cb) (w 0x15aa2d6c5ad09fd 0x8ac13041ab8356 0x53a2b5c1c70106 0x5fe279817f048e))) (q (q (w 0x2ce05980bd028d 0x2f64d385db14a5 0x91e30184fb1891 0xabc2db84550c5d) (w 0x18f435e83251412 0xca4d3c6430c96 0x221a03cc33300f2 0x23a2406c80d1212)) (q (w 0x7844af885502d2 0x162c2c288ac9213 0x1da632b87689a8b 0x351e330865d11f9) (w 0x10c43f284a716a9 0x5a44f18bca9a93 0x218a4f1c57f0a16 0x2a4a6a5c1c7053a))))) (q (q (q (q (w 0x16926a6c6530746 0x11826a7c563043a 0x2f5233dc6250cf6 0x15f41908b630e16) (w 0x11dc25188c10612 0x1745fa8b4f114a 0x262c0d9808d00da 0x2244092801f18ae)) (q (w 0x153415181c71016 0x2e5a5eac65102fa 0x18c40e085c30b9e 0x2d8c50484c70c5e) (w 0x1b5624286d48383 0x2e5e24484850dad 0x340a244c4890da9 0x9bc33946d582b6))) (q (q (w 0x3ec4c54d5184ee 0x354e0798a2281f7 0x11dc23e8945116d 0x230c6808c129aab) (w 0x14e2609c8c70c32 0x15e45494d5795f6 0x150423a4a938c2a 0x13621f3c3e70b7e)) (q (w 0x355c672454196aa 0x355e30c85790a9e 0x1a4a6acc3c70b49 0xd342a440bb8176) (w 0xedc26c4d5b8aca 0x13542518be49abb 0x2d546b0c4d91abf 0x1b45344d639786)))) (q (q (q (w 0x354c3f24d658bd6 0x262c099812d0f82 0x17403380610f3a 0x28626b4c87b1acf) (w 0xa4c50c4d6b85a6 0x35b616782f705a6 0x35aa6b7c15f03d5 0x34226b8c71d0f22)) (q (w 0x35aa684cd6d059e 0x7146b74d6b859e 0xbdc135844904b6 0x35d62f588bc9ae7) (w 0x33943a184ed1311 0x1b45964d778ca6 0x35e46478c9a9af3 0x22f455d850b1aee))) (q (q (w 0x35ee0e28a189aef 0xa7c0e7851d1979 0x35ee4608a191af6 0x262c4d38c8f116d) (w 0x19c03086ad1a02 0x35b42228d73118a 0x230c1168627038e 0xc9c18d49a790ca)) (q (w 0x169c29f85071afb 0x61c65481930ab2 0x15f445f88c11af6 0x19c4528a690b06) (w 0x1c744d38d7b80da 0x17ac65e49a785ee 0x24c45ea87b29aff 0x48423b8497165a)))))) (q (q (q (q (q (w 0x2c440928051011a 0x24dc55e86ca8f67 0x23042be898897ab 0x212c6b289a7041a) (w 0x17ac6bb49899ad2 0x23040f6898910ca 0x2864105879d041a 0x16ac6b482070406)) (q (w 0x49c6b587e4934f 0x1e744d38d658f82 0x269e6b482070416 0x273c6bbcb39126d) (w 0x1b464d88a5191e 0x1e7264dc619059e 0x230c1168c9b1aca 0x230450c8653134e))) (q (q (w 0x834103820b0406 0x26246b488651096 0xb7c0e28d7e934f 0x326e38e82f71ada) (w 0x4d407987b31171 0x19c328879d1316 0x33bc462805d00da 0x61c14a8ca90326)) (q (w 0x18640e38d6b05a6 0x1e723d9c7c105ee 0x1ecc3f2812700ba 0x219464d87b38f82) (w 0x35a44d389890c4e 0x1a4c64789ce9937 0x1acc32888a51316 0x2314036806700c2)))) (q (q (q (w 0x71c6b684451ae6 0x1ecc43286190c4e 0x8b46b489a71312 0x21944258c9b1186) (w 0x262619385a68f67 0x32ea4d3c3ab16a9 0x274445c4c9b8a42 0x13521d4c3a90746)) (q (w 0x142c54d49d196aa 0x22fc2b489d09acb 0x745434d6d8c46 0x93c12a80e101ba) (w 0x35ce6038414803b 0x2d526bfc021178d 0xfcc2e94d8186ea 0xc0421c84d48ba7))) (q (q (w 0x71c30f88109b07 0x135c21d8be49023 0x7c59e4d8589aa 0x3a459c812508e2) (w 0x361e62b8112967b 0x81c10182d11431 0x35a43d988c71b13 0x64c65d8cc09b17)) (q (w 0x1f026c7c2f71b1b 0x28643f28bb70256 0x1c7445c82d505ae 0x1ecc4638d691b16) (w 0x3634588878e9b23 0x135c16a8a19176e 0x364438e82f71666 0x362c6b487b3118e))))) (q (q (q (q (w 0x364e30f88c28f1f 0x32a40cb8d7b0175 0x22dc31282f7038e 0x363446086591af2) (w 0xb5450c8bb705ee 0x362c4628d6905a2 0x12a443284951672 0x1e3c3d988c71b22)) (q (w 0xb543c88a188f1f 0x35a43c78d8905a2 0x28623c7c7b3118e 0x14a430847b385aa) (w 0xb5431a8a19052a 0x14a64e5843f05a2 0x20bc6b4c5891519 0x17c3ce4d798bf2))) (q (q (w 0x303a6c4c1391af7 0x22926c5c35315ee 0x3626417858b1b12 0x6842704d8d9172) (w 0x2bc00a81e30a06 0x8ac0f786950d0e 0x96c12f8c49044a 0x2d1a0f7c1c702d2)) (q (w 0x17ac4618c130382 0x22e440588bb0a62 0x1da432b87831512 0x11c46381c70c32) (w 0x8b454d41c1917a 0x22fc0d08c7f0d0f 0x4dc0f781f10382 0x1acc3c1871b1172)))) (q (q (q (w 0x202c32b86931406 0x71c30c87691176 0x28146c68047118e 0x1e3c417887b118a) (w 0x7820e0c8651096 0x1da63498a0302d2 0x31fe0e386570c32 0x4dc63f82f103dd)) (q (w 0x1acc501880b1176 0x18643c1871b0d26 0xbc645e81c70cae 0x1acc115856b126d) (w 0x7826c6c1c70d26 0x17941784d919406 0x22e40e08d89118e 0x20bc4258865008e))) (q (q (w 0x199a0e0c87b0f1e 0x136426b841b08ee 0x195c4628a051a02 0x230c1da88c710f6) (w 0x22f445285eb0bca 0x15fc2c4858b1182 0x71c36342f1905e 0x1362333c1690cae)) (q (w 0x1e741e38ba317b6 0x7b40fc81f71182 0x1c540cf800297b7 0x57415681670106) (w 0x8b46248d1d1022 0x202c44888c31826 0x36264638619038e 0x27d449d877f1aea))))))))) (q (q (q (q (q (q (q (q (w 0x2f6c33384e30d86 0x281429881c105e2 0x20bc463887b118a 0x3656432884b0f1e) (w 0x247e0e3891f09c5 0x29c46cbc3790611 0x366e26c8d998b4a 0xf1c6cecba30602)) (q (w 0x7b40fb879d1b3f 0x5a43b788c1123e 0x1dbe45f81a1118e 0x71c2718ce10d85) (w 0x2e8c6cb8300923f 0x1e7428f83c70b4a 0x7b40fc81f71182 0x22fc3b788bd123e))) (q (q (w 0x20bc4258a051b2a 0x231c43d81c105e2 0x154a3b7c8650f1e 0x1a7c35e82ad045a) (w 0x247e30c81c703ba 0x33864f784911659 0x365626a84d91302 0x1e746cbc12d0fc9)) (q (w 0x31862218d5d18c2 0xccc57a86d50a31 0x2cb424b84910612 0x247c0cb8d9518c2) (w 0x2b3426c84d518fe 0x9ac13987c10886 0x2f6c46381690cce 0x199e2fc884b151a)))) (q (q (q (w 0xdec19cc3390b51 0x135c578844306f2 0x23043ce83c709b2 0x1b560f681f903ee) (w 0x247c5edc1691519 0x199c45f81a10daa 0x704178876f0bf2 0x1e3c417884b10f6)) (q (w 0x96a0e0c865118e 0x35d2178c1c7146e 0x1e3c41786678b12 0x247e0b48a9a8edf) (w 0x28de13b816104b5 0x29fa630c1a1117d 0x106c5d4417f82fe 0x11dc2a684b90b42))) (q (q (w 0x24843b88be70c5a 0x71c15686b91276 0x1e7253fc3b50c32 0x58440241f383e6) (w 0x2ea60cc819f02ce 0x78c63fc1691ae9 0x133a6cac667038e 0x280c6ca4da18842)) (q (w 0x11c30c86670d26 0x36560e388b90caa 0x22f4055816904c1 0xa946d1c5eb024a) (w 0x199c34986b301d2 0x22e432a80470c32 0x31143184da5838e 0x1e1c37e847d16b6))))) (q (q (q (q (w 0x2d6e32a8b631412 0x4c02b81f31009 0x49402081071316 0x7ce40588bb1122) (w 0x97c0558b5b116e 0x7840f682f704d6 0x22ec44889371752 0x1a4c3598a031016)) (q (w 0x195402386190cce 0x67c0cb81c71172 0x212c0d088bf0332 0x20bc43288c70382) (w 0x212c6ca8da50f1e 0x231c432878f105e 0x68c4998d1c96b7 0x262c05887c104f2))) (q (q (w 0x494055801f00c6 0x35545f34d95838e 0x2a243b885b707a2 0x231c30c86b91276) (w 0x22fc461822d1a02 0x20442c588a50b0a 0x162c4528d9501d2 0x231468088c31172)) (q (w 0x11f423888b69aab 0x11c074847b08ee 0x20441e881c71172 0x2d8c35e83250b6e) (w 0x230c680822d1aaa 0x212c0e388c516b6 0x219430c878f105e 0x231c45c8655008e)))) (q (q (q (w 0x35c410c8d6a9aab 0x16140d08b209ae3 0x179445e4b21838e 0x5a45bc86929b2b) (w 0x179405588bd0b12 0x8b40e380e9024a 0x11c45c86551186 0x35a449b4b798c32)) (q (w 0x1954023861916f2 0x230c11685f91172 0x212c4328d5516b6 0x2d6e463878f105e) (w 0x368c45e82a51605 0x3a433381c70bd6 0x1a4c581c6b31406 0x2de63338619038e))) (q (q (w 0x203c31888031181 0x2c0c45e876b0ef6 0x136420d83350bd6 0x2fd425184c30612) (w 0x2c43e08b1104f2 0x17c031898b011a 0x2ce45bc8b2d08a2 0x23143288619116e)) (q (w 0x2360748125003e 0x2302228c65116f1 0x1f0413b87050e16 0x202c448874d04be) (w 0x2302401c321038e 0x151460384dd1a2a 0x2c3c0f0819703da 0x153440186b113ae)))))) (q (q (q (q (q (w 0x1c843bd86310c5e 0x199c30c81c71606 0x16ac54d81690ca2 0x18c4401862e9607) (w 0x1a7c3508a091342 0x2c0c45f81a103c6 0xc242288a9b02d2 0x25dc23b84930922)) (q (w 0x3a409280ab011a 0x199c2d58619038e 0x97a046c8c50ca2 0x49405581e117b2) (w 0x5f4009880488a3 0x22440798d6b1316 0x1522581c80b1176 0x6f40e78b79867a))) (q (q (w 0x2c0c3f284490906 0x67c0cb82f70082 0x11440d088bf0332 0x2d8c35e82b11752) (w 0x22ec405808d126e 0x1a4c50186b31122 0x231c46286510c32 0x20bc0e08b5b0cce)) (q (w 0x21940e3884b0f1e 0x97c05581f29607 0xbdc581826b116e 0x6645d481e103da) (w 0x280c35982b1033e 0x2d8c34989370d7a 0x71c40588bb1122 0x231432886670c32)))) (q (q (q (w 0x231c0e08b5b011a 0x2194425878f105e 0x3456135825c9607 0xac435d89d7161d) (w 0x2dd450c4d55838e 0x1c744608567076a 0x15226b4c1ed03f6 0x18c45d1854d0716)) (q (w 0x1f944fb8483170e 0x1f025c3c8b7118e 0x49405580b10e9a 0x18c4c58b8701e6) (w 0x2824463861900d2 0x219435089a10d3e 0x71c0f088c70ca2 0x22f40b488c510ca))) (q (q (w 0x2d6c3ce8d691096 0x65c3c7882f0382 0x1864596805f1aaa 0x2194463808d0cce) (w 0x2d6c2f588bd1606 0x1d363c7882f1096 0x23045c3c1f50e15 0x112418485670642)) (q (w 0x124450486310c5e 0x31e43568477092e 0x2ac091825f12ee 0x18640e3880b1122) (w 0x231c462865110ca 0x20bc42588bd02d2 0x7b417b826b0f1e 0x20222b3c1c116b6))))) (q (q (q (q (w 0x159c0f94809838e 0x7b417b826b1012 0x70443288c70c32 0x20bc42588bd02d2) (w 0x2ffc1c441f38f1e 0xe2611588050006 0xc222b3c0411571 0x1244318862f1006)) (q (w 0x25dc63c80ab08ee 0xe240098567024a 0x28244d0871b055e 0x78434f86a10d7a) (w 0x35540cf819903e6 0x17ac45e81690e9a 0x202c45d88910a62 0x199c2d58619038e))) (q (q (w 0x2d6c04688c50ca2 0x212c3c7882f118e 0x2a6a0f9cb0310ca 0xac435d89d7161e) (w 0x2c0c0f988bf0342 0x186442581c7011a 0x20bc2d58b5b10ca 0x78a046c8c70f1e)) (q (w 0x159e0d081f3838e 0x128c25384c31799 0x2bc23a9c7530e9b 0x200e26b84d9094e) (w 0x2d8a046c5e30119 0x1aec35e89d7161e 0x2ae62c481c7055a 0x24dc35980e908a1)))) (q (q (q (w 0x16240e38b038d26 0x2af41304bff82d2 0x1a8435e89a11022 0x13d42fb4d558d3e) (w 0x19c434a815c9ad3 0x1dfc1208a371826 0x1dec3b88a190d66 0x36645f382190426)) (q (w 0x2e8c26b819908ee 0x22941da898114fe 0x22ec2bf858b1182 0x230c11681c71016) (w 0x29fe68088c70ca2 0x18640e38b211606 0x231c32888c3045a 0xfc437883d89607))) (q (q (w 0x2f9c389845b010e 0xc94504815d0b6e 0x114405586ad1556 0x114632480e9024a) (w 0x2aae17b81ed03c1 0x11446d1c80904d6 0x71c58186490ace 0x230c11688c70c32)) (q (w 0x21c0a144519a02 0x16dc0cf819904de 0x1acc1568d891826 0x1a4c49b86bd064a) (w 0x71c5908a7f16c6 0x1944461822d0c32 0x5840b38d01118e 0x268468a82f6810f))))))) (q (q (q (q (q (q (w 0xab461b86b903da 0x33d445b4a7f838e 0x3a407580ef0fca 0x9bc0ae86889607) (w 0x199433786710e26 0x29fc0cf81991606 0x224407481250156 0x1a26116880b1176)) (q (w 0x106c5aa894b0c09 0x11dc45b84d505c2 0x1dc42db8be7089e 0x1ae449d89211512) (w 0x186445f86891022 0x113e32888c3045a 0x27bc302843b1295 0x135426b88c10836))) (q (q (w 0x2f9c31684770a9e 0x1ae449d89210ee2 0x18640e381a1055a 0x11422dbc651045a) (w 0x230c11681c71aaa 0x584227808688a3 0x35a42db845102ce 0x3404463884b1186)) (q (w 0x1a8c5ff4087918a 0xed4670444f838e 0x2bc426a84d90cfe 0x3552228c54518e6) (w 0x11422dbc22d038e 0x186455c844f032e 0x5a42b388bf118e 0x1bc1e384d8889f)))) (q (q (q (w 0x362c57b801f15e2 0x3a459c812505c2 0x23046d18d7110ca 0x159c45f844f0ca6) (w 0x13d40b48b0d0b6e 0x8b44638619038e 0x21c6bc884b1186 0x2d6c432882f011a)) (q (w 0x1b2a227c78f0382 0x2ac389819902fe 0x2a24092866f055a 0x3a458180f10cfa) (w 0x224449b86930f06 0x59c11681c71016 0x30dc0fd879c82ff 0x113c546445180be))) (q (q (w 0x20bc04680870bf2 0x1e3c0e08b5b10ca 0x4dc0f782f2810f 0x280c359871b011b) (w 0x71c34987830d92 0x7ba0e0c5890cc6 0x27d448c81dd026e 0x16240e386c31256)) (q (w 0x22ec40588b902d2 0x301c5a08c5c83df 0x23043f2856301f2 0xbcc0f681f90262) (w 0xa9c4b3444f8cc6 0x113c36181ef13ea 0x187c45f88b71186 0x28140e086230c4a))))) (q (q (q (q (w 0x71c40588bb118a 0x5a443d88b9008e 0x71c04641c19096 0x2302046c5890cc6) (w 0x7e428481ef9976 0x540f0850103da 0x67c0cc814f0cde 0x2c841568261117e)) (q (w 0x9b42f188c3045a 0x1acc38d808d04e2 0x363435e86c91406 0x22445b186930f06) (w 0x11c0e3880b1176 0x5a42c488b90cc6 0x178c461408d9096 0x704046844f8c3e))) (q (q (w 0x1e3c417808710f6 0x754349408d90ca 0x31245c482f10d66 0x71c2f588c3045a) (w 0x1e3c417884b10ca 0x70645c8663008e 0x75c0ed897105e5 0x74c17941d5838e)) (q (w 0x1a4c35e86c9055a 0x230c11681d516c6 0x21940e381c11aea 0x11c3c7882f1096) (w 0x70645e88b90cc6 0x7040ebc61f1535 0x23443d8865140a 0x17662ec83668383)))) (q (q (q (w 0x174e2da85d30b71 0x19cc34a875b02ba 0x36540e046958ce2 0x2edc50c408d811a) (w 0x7ca0e0c2d105aa 0x7ba4b8c1690b12 0x14040f685090a16 0x7be2c4801503c2)) (q (w 0x23040f081ed1975 0x138427f85090a16 0x7bc12f8d510e2a 0x25c40cf81990712) (w 0x202c45d8891117e 0x25c60b48589038e 0x2b3a53fc1a103c5 0x67c0cc826f03de))) (q (q (w 0xab451b825b04c2 0x71c40588bb1122 0x8b44b84ab982d2 0x1c6c2b388bf1572) (w 0x363435e8a030d66 0x5a45b186930f06 0x1eca55cc1c70b12 0x158c2ac87b385a2)) (q (w 0x15fc2c288c1117e 0x234043878f105e 0x2d060f681c0959f 0x2d6e13c87c103c2) (w 0x2ffe32d8ab91ae9 0x2d6e0e38b5b1891 0x53c0ae85c70b69 0xb5c3f24c138e26)))))) (q (q (q (q (q (w 0x59c609866f01d6 0x28dc0cf819916b6 0x8b44088b21055a 0x280c3598bff1186) (w 0x2d8c34986bd064a 0x224455c88bd159e 0x21940e3880b1176 0x21c3c7882f1096)) (q (w 0x231432d808d008e 0x5a40f940eb9172 0x230410c8cba946f 0x2f02567c5090a16) (w 0x13fc28084e1002a 0x2b3e56787b296b7 0x107436987590ba1 0x13fc301860709c2))) (q (q (w 0x248438d85d18cb6 0x1b4c3508a368da7 0x8940b488c50c4e 0xc3c6c588a48da7) (w 0x189445b8623117e 0xa44c5475990ca 0xdc16b8c8f0f66 0x138438987590cde)) (q (w 0x1c6c27f850109ba 0x202c44881f30d42 0x1f04135822b02d2 0x2b3c15386d304f2) (w 0x187c31288b7117e 0x22e404686430c46 0x21943c7882f010e 0x7720f9c84b118a)))) (q (q (q (w 0x152a115c1c71682 0x8e42df812508d6 0x22440558b5b0102 0x137446188bf1016) (w 0x20bc425816909fe 0x22c33742398f1e 0x67c15482390eb2 0x1bc41eb822b032e)) (q (w 0x107412082490e26 0x137427085c115da 0x140430186070ba2 0x275c49f875f09fe) (w 0x96c35886ad13ea 0x189c0e3880b1122 0x22dc32188b90cb6 0x20bc42581690c4a))) (q (q (w 0x22fc30f8acf0f1e 0x23446288650c46 0x22e07581f3010e 0x1384389868b015d) (w 0x13fc280856b002a 0x268438d82ab04c2 0x28dc34f86a10d7a 0x5613c8169038e)) (q (w 0x13fc3908a031555 0x6646a8871509c2 0x7cc045826b002a 0x202c45d8169159e) (w 0x1e3c417884b038e 0x190c462808d010e 0x3ac30f8623117e 0x75c432401590ca))))) (q (q (q (q (w 0x2ce200ac0eb002a 0x2ff4452408b85ae 0x1522057c33d06a6 0x65c04580af139a) (w 0x2c8415680e9117e 0x178c461822d1022 0x1e1c5b186e90d7a 0x197c2bf884b038e)) (q (w 0x11c4328d2b1182 0x21c00a878f105e 0x5422788b9011a 0x158c2d2401590ca) (w 0x22c53f88be8117 0x7dc460879d078e 0x280c17981ed03f2 0x19740e386930d92))) (q (q (w 0x22a046c1690b12 0x7dc460879d078e 0x97a057c1ed03f2 0x27d448c838903de) (w 0x1b0c0cf81991256 0x22fc05782f312d2 0x71c40588bb1122 0x3ae0b485890cba)) (q (w 0xac40ebcabd04bd 0x1a7c35086bd1342 0x3ac0d08b0f03df 0x2360468169038e) (w 0x2e2417880af18c1 0x8b404641f3838e 0x2360b4865d03e6 0x1a1a115c3c709ad)))) (q (q (q (w 0x231443d8a05011a 0x1e3c4178087002a 0x2a6a11cc8651096 0x67c0cc866f1826) (w 0x97415782ad0106 0x1b0c4fa893b0efe 0x224445f80af05e6 0x2340e3880b1176)) (q (w 0x19740f9816102ce 0x169c52b84d683e7 0x7dc460879d078e 0x1b0c17981ed03f2) (w 0x7cc0d082ad1276 0x22f432e81c70472 0x231443d8a05011a 0x1e3c4178087002a))) (q (q (w 0x7ba046c8651096 0x2e644f741ef838e 0x78a0f9c5630116 0x2a6a11cc1c703de) (w 0x1eca124c84b1572 0x7ce0f982a98432 0x24ac4fa891912e1 0xe4c51042ab845a)) (q (w 0x1cf43af8597101e 0x7cc4608acf0556 0xe2611688c3117e 0x180c33983f519cd) (w 0xe243af81f5101e 0x230454d8acf0556 0x8e40cc824903e6 0x202c45d88bf123e)))))))) (q (q (q (q (q (q (w 0x8b446182250c4e 0x7bc2b341f59096 0x8b40fa891f0342 0x75c69641ef9096) (w 0x1a7c35086bd1342 0x75e0d08567038e 0x75a0fac4011b31 0x23040f988bf18fe)) (q (w 0x8b446181ef0cb2 0x2a6a0ebc8c51096 0x1e7420d83a913c6 0x86410b8d1b1182) (w 0x71c17b87b303da 0x9e43e0826b03df 0x92639e84ec8473 0x1dbc0eb822d0471))) (q (q (w 0x212c432822d1186 0x54043878f105e 0xbc20ebc08d118a 0x8e62d5884b123e) (w 0x106c2a2863709a9 0x1d7c27f880f09ba 0x96c35889f5127e 0x22f40b48ab9159e)) (q (w 0x7cc46086590bd6 0x8e40cb81a1117e 0x7ba11cc84b038e 0x9e43e0826b0b56) (w 0x21943b7884b0472 0x54043878f105e 0x7be0eb808d118a 0x19e44e489cb166d)))) (q (q (q (w 0x230445f88a50ac6 0x8e62bf85850b16 0x70459e84951671 0x71c0f081ed05ae) (w 0x275c40482ab8472 0x212c0e3825b0d62 0x36045c742f1905e 0xe2624a84d709aa)) (q (w 0x273c0b48b2102fd 0x27244528389116e 0x2f520bfc2391186 0xed42d343a9838e) (w 0x29921ebc4511182 0x135c5998b37096a 0x27c424a802300ae 0x64c1eb88a5165a))) (q (q (w 0x2cbc0f682f70f66 0x974055812501d2 0x71c15686b91342 0xf5e58888c31096) (w 0x97460980ad0cdd 0x53a056c9a11512 0x2c0c344866f0b8e 0x66405686b91022)) (q (w 0xea41eb81a1033e 0x71c40588bb1122 0x8e446188c51096 0x59c0b0817f0f82) (w 0x212c178815f02d2 0x16dc155417f905e 0x19ba155c84b1012 0x67c0cc8c131606))))) (q (q (q (q (w 0x1af419282ad0342 0x494055825d0d5a 0x202c45d889101d2 0xaa40e042f1838e) (w 0x141c011806e8383 0x169c27583b5078e 0xbdc3d981931936 0x67c0cc80ac8553)) (q (w 0xaa40f681df12be 0x49402081c10f82 0x275c4d0825d0156 0xbc415786bb0d72) (w 0x5a40b38161117a 0x22ec44882ab02be 0x230c42581c71016 0x1964460882f0472))) (q (q (w 0x2302056c8c502fe 0x2cb449b82190cb2 0xbdc1c48b390f66 0x2724452858b05ae) (w 0x2b413582790f82 0x231404681d703de 0x1e3c417884b10ca 0x1e72046c015010e)) (q (w 0x2b6099877d078e 0xf620bfc5e30119 0x16d42dc85cb08b6 0x1a5438986f302ba) (w 0x67c0cc866f0006 0x204415680830342 0x24ec3bf89311a3a 0x59c0b081d513ea)))) (q (q (q (w 0xbcc5c486c302d2 0x1f5a041c22d038e 0x1f020aec4430e0a 0x1984460815d015a) (w 0x202c45d88910106 0x20bc36a85f90c4e 0x2cb46bb40839096 0x12a424a858b0cc2)) (q (w 0x57426a88a51182 0x9cc3e084431392 0x5fc461822d0106 0x20bc425886510f6) (w 0x23400a80870f1e 0x110c29484d48107 0x576093879c815b 0x2f6c15541c1842e))) (q (q (w 0x230c425822d0bf2 0x1f940e087b283ab 0x75413582f705ae 0x20c0bf80ad0f82) (w 0x1e3c4178865011a 0x35d2041c015010e 0x188c30f88c301d6 0x20bc63f884a811b)) (q (w 0x20c30f88c30f1e 0x2345c440ad90ca 0x22fc057863b038e 0x231450280ad0c46) (w 0x2194041887b1096 0x1e3c4178087002a 0x2b657884d4811b 0x22fc04685d50ad2)))))) (q (q (q (q (q (w 0x125430f88c30c46 0x20c31288b7010e 0x181a046c01510ca 0x7cc460863b1aca) (w 0x22fc30f88c3011a 0x5443280830c46 0x16ec2a140af810e 0x2e645d3894913f2)) (q (w 0x35b426a8b3309ae 0x187c4618623117e 0x3ae31288b7092a 0x2b3c05787811731) (w 0x22f420d844b0726 0x17ac26a8b3309ae 0x18ec42588c504f2 0x189445b84950c86))) (q (q (w 0x187c46181f31182 0x3ac3e08623117e 0x21c00a8083011a 0x187c46185e310ca) (w 0x337a00ac8650106 0x6841564083877e 0x86c10a8a18810f 0x2be26f8d56811b)) (q (w 0x2292075c5890205 0x1ce42b0417f8b16 0x1cf40818abe8383 0x71c45e850b195a) (w 0x231400a825910ca 0x15c020898a83ab 0x1e7412c8c6b130e 0x4dc09c87e50f82)))) (q (q (q (w 0x21ec45c80150262 0x11ec4f2894283af 0x7ce5d18d9a83df 0x2c6211cc5270611) (w 0x9762c58625068a 0xaa626b83bd0159 0x1df415483c31395 0x1f045758b548557)) (q (w 0x138c30082810a12 0x1dec3bb86c91242 0x22fc4618d01142e 0x231c32b85850cce) (w 0x11ec55f42f18836 0x9640e388c505e2 0x5423b8865118e 0x26045d18d67105e))) (q (q (w 0x21ec0eb83b509ae 0xdbc5d58c0085e3 0x135c1788af106f2 0xbc60eb8981076a) (w 0x10ec1d4c1330f81 0x8ac26a83010f3a 0x71c23d824a87af 0x92e2c5801510ca)) (q (w 0x92c46285e90029 0xf5c23b8d67105e 0x229443d88c703ae 0x2b9469642f185e2) (w 0x1f021ecc1a112be 0x7ca1fac12912fe 0x20bc0fb879d078e 0xbc40f683d71ace))))) (q (q (q (w 0xfd20f9c87b03ae 0x12a44e587e50782 0x75c43d81f307ae 0x7542f9801483e7) (w 0x15fc26b83930cc2 0x21ec0eb8d67105e 0x1e720eac1f31182 0x135415484430752)) (q (w 0x21ec0eb81d50553 0x21ec6b3882f03f2 0x22920eac1f31182 0x128c12584d90986) (w 0x1f043f2882f1a92 0x75c099812d1ace 0x22920f9c47710f6 0x174417805f0496))) (q (q (w 0x7ce23b81f30f3a 0x1f043ce8be512fd 0x1f941848129025a 0x92e24b84910926) (w 0x7542f481f31189 0x25fa0f9c8c7002a 0x1f043ce82f18786 0x272c3f28129025a)) (q (w 0x21ec0f981d50952 0x3e43f241d583ae 0x1e741d5812d165a 0x135c6c2898716aa) (w 0x1f389aa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362820790),(14,6678478051239745732752),(18,95663820357678),(20,828755250638954631),(23,954875282531164297),(26,62871522110316104501043340),(35,1835103),(57,139103322202320),(60,114910240514182),(65,132505379938449),(67,94905178327221624293965871),(69,1139543212648169648),(70,1085485170021507217),(83,9298240000218438680622),(86,136904298954956),(87,309519770608105091763198713898),(89,968367938397724810),(93,316949526353262665233898749978),(94,1103505066894467201),(95,114852565094406983399596124),(117,1022577162319166834596290977839),(125,7896048723000072159366),(126,707150362641645626),(128,1058466873409249419),(129,124826313759667768529502267),(136,1058466873409495179),(142,14832279698),(161,29922832695026112912244742),(162,810744701695393960),(163,94018043199622),(164,6899847980176219652230),(165,124804368777350),(166,9298248997517256466510),(167,14905419600110310195234),(168,92918531571846),(169,95117554827398),(170,99515601338502),(174,117657408086041),(177,2089335797133173826439968242941962),(181,6862837375892594237487),(182,121510599155912),(183,74962293209700666021634215),(185,837770698042949767),(187,819750800968704134),(188,1035923583082487942),(189,1035927981128999046),(191,117661569507375),(192,927841586245976111),(209,13872496542762679066649),(211,2028384577127457100133599765872650),(212,1058442681200779430),(213,1139539913509134509),(214,14429921343),(217,837765199746654346),(218,1053948428227559595),(219,8744810635517526139046),(220,1053944579064422538),(222,2596420804489207969647326115782685),(224,2515296122368525333366585419956258),(225,7084346957107501006992),(227,516155),(229,9298244509318241714380),(234,117660630597726),(235,123159665180858),(243,1013431426757615773),(244,1116991675178483832),(247,306274901891032344625654151350435724378174),(249,68010194884569762552619062),(250,1085489020795486384),(254,284378990019264943986674732126636339133730541925810210),(271,1013427025824710702),(277,132506252443793),(281,11289920813158069854226),(284,1085495617529675945),(285,1089973376620331187),(286,1089971177462849682),(287,1089973376486105234),(290,7545972485668694533214476157222994),(291,511836190030376160359003292279129674022967),(292,124524082295753612439453713),(293,1013431426891825217),(297,1135043461982617785),(302,109411771653779054783848495),(305,9298276032309361516649),(306,8929215044004330766538),(322,12416393279),(326,783712107270774830),(334,12550848575),(336,1116994424628682904),(340,1121520017039081537),(341,139104932864145),(368,8929282601297611768013),(369,4237315833064344105112890494180186472870903842),(372,309521584070648513799190470694),(373,76171477310752275358351477),(376,123708548259985),(384,132506252443860),(392,30226244894692669781499910),(402,3416435),(412,72846488431829688402452620),(413,13909421561056970309724),(416,133053122240658),(417,128657558978707),(419,2332724719933924086383570313297926),(420,8929066404872709161106),(421,8486488679886492393677),(424,8302021236950171861131),(427,9298244509318241714379),(430,8634067138824709456076),(434,1058460275534569670),(435,132505379938511),(437,316950433269060380278733365310),(452,9335169527060629250201),(458,1053958323832209555),(466,104575551798932480008347677),(492,3947882487389555646490),(499,604188190085763263703031169171),(500,995415378779332754),(517,9335137988668561154249),(521,12885680192),(522,139103053766856),(527,16711942240),(533,119311441690777),(537,136903762043084),(542,136903761952921),(546,136902151110809),(548,1135009373095297180),(553,8892375600151817486536),(555,36876406899306595483246654),(556,123709756735695),(572,73148646126798443791212718),(573,37783396492997436017180734),(579,8671005660219488985293),(580,122408351372412926619615298),(583,76171182131347189529133243),(588,1139544312226996437),(589,15200693644016407478328),(597,139103053611165),(598,995414277253963912),(600,8265136760399987286172),(601,1135030266232520860),(604,1085491220020134095),(609,123709286916303),(614,1139543212648243404),(627,15705358563),(628,1859799),(629,16242262243),(630,111225898279992691517685777),(635,1117015867454570701),(636,132506252443863),(642,1049465718582927530),(648,819741454247182390),(649,623996742093032377856596467912),(652,65289816507438526236926088),(653,1085495067438309552),(654,1121528814205984944),(655,9298244509318174744777),(665,20106865613482366968483541180318138385),(672,123709018439833),(680,153825742750172195952898288667683769876514),(681,2039922),(682,102266796662930),(683,114852675792889672658411565),(684,1085497268072095913),(685,2535581007851665260734022372622370),(687,2271899778577775247328590166507564),(688,13429788193594314162220),(711,9150404751430072582169),(726,886402246914341514360197537830),(728,940873120095352197866945404979),(740,12013748371),(745,7545972485668694533214476156960818),(748,9335174032310597722319),(750,9335169527061367455956),(752,16645005533),(765,1094477525197996179),(767,73148720008360226878767308),(807,15643415502335595233342),(818,14351864145614343323654),(820,13892730926),(821,15503982688),(822,3088755),(823,14942159955973048975366),(824,14315123789751604543522),(826,8006823787225169404044),(827,121506236194840),(829,232760536037143350028437635098),(830,3547451),(831,138554573168849),(832,900817243528568966),(833,990912328840200339),(834,9335169527061703000269),(839,3350817),(840,12215263399),(841,15938563407514948059198),(843,837755302799220794),(844,132504104665233),(845,2596450521700091462463364203692094),(846,2596428236965589632699067529551910),(849,11179303436497883742270),(850,2231297813310500709282568787583018),(851,684627416971264024),(852,3186995),(853,12953518129),(855,981870490875461722),(857,3547447),(858,113643749955255696299327544),(859,2744635),(862,3416379),(863,76473708765686172778922184),(864,80273610948675),(867,316945897915452736225166090278),(868,3547457),(869,2596450519885927753594450164989974),(870,2028448957264014187361744988487686),(871,3252597),(872,14647165200672710262850),(875,15052993570294320398402),(876,2941243),(877,139103322112200),(878,138552827355238),(879,626468390340880123453956022476),(880,3023183),(882,8301953677456122576942),(883,3481935),(884,3514703),(886,8560226104488653357120),(887,9298240006267967611082),(890,8265069165717538734161),(891,3416411),(892,70730278001255868154872008),(893,83572548182045),(894,3514715),(895,9187473962985214648456),(896,1035908187906162790),(898,132506252288153),(899,1058448728716075162),(900,1094503917571096746),(901,2535600817311215543840439949131810),(902,1058466323049701515),(903,1089951383434608754),(904,1080944184179867760),(907,2454451367624186462040841685164049),(909,3449191),(910,12953493680),(913,517250467903362317518515721863677423714338),(914,9335174027911947288760),(915,14698373270),(916,2973999),(918,302089711967283698051882541098),(925,702641815480746012),(929,3481969),(930,8670987647470515396778),(931,124806650757288),(933,972895731106103431),(934,1121520017106133149),(935,2474741208495294084009736333312074),(937,1121520016166199391),(939,1116972981198831736),(942,1053922586415644778),(945,14429339750),(946,14429905050),(948,2596450519886259939106263547641903),(950,11585118287070851620890),(953,2596457951153752797660602337820734),(954,114363102478407),(958,139104932864208),(959,3383667),(961,15495841549745918820414),(962,136904298914000),(963,15790989454925271646270),(964,123709823819987),(968,136902151110825),(985,139102583791784),(1003,139103322177736),(1004,6789199049178161004692),(1020,2535600816102142132265419658395682),(1021,1139543211977171151),(1023,1080959577744744497),(1025,136904298856605),(1026,16616688732438838669006218255830958086),(1027,14056981996249687916592),(1028,36874414466278706613895194),(1030,8855301942176215605295),(1032,1414193508872806426),(1034,94905288935628472513347613),(1035,309521886523477858789484118078),(1036,98968060395688),(1038,2454431560583041301546289728946210),(1040,963870386017198226),(1041,1135006073687965820),(1050,1058448728715903115),(1052,2974031),(1053,117660630564927),(1056,15101296729),(1107,1711436585461702748),(1155,1139544862318485724),(1156,6125867125761139764114778331938863),(1157,14698127510),(1158,126457662546031),(1159,1612349146718330947),(1160,1612349146718330915),(1161,14832836817),(1162,1117012568180719711),(1163,131956831797359),(1164,3383655),(1165,11474370243894366781478),(1166,9150621011627119288416),(1168,3449209),(1169,132506990542953),(1170,837769594638655542),(1171,2596448045819939104729817162383408),(1172,1040432131049119914),(1173,3383599),(1174,869297544299405459),(1175,13872496542763753201752),(1176,15237587132713985097790),(1177,3088695),(1178,4612194984015327526960),(1179,38690127728669758738284570),(1180,2596450523211285630467598665105464),(1182,1035907085978312769),(1183,3481959),(1184,76473745654662473696542925),(1185,302093943871829718097587798078),(1186,1058466873409683663),(1187,15033319520),(1188,119311240405195),(1189,963853891261636663),(1190,13614273654227544555582),(1191,1053921484756230209),(1192,747749032988717620942231429162),(1193,309519165923712735831820468271),(1194,8855419025868775497821),(1195,963873134997487750),(1196,128657491705979),(1197,102266795728959),(1198,9150449786876590481433),(1199,11142315339769518096431),(1200,102266258858047),(1201,932354533937168400),(1202,1094477525801844870),(1203,11437526296992653131814),(1205,1139544862318362829),(1206,309521583996834513706558095408),(1207,837771247731761298),(1209,8154325639884241059904),(1210,1139543212648366288),(1211,123709823869082),(1212,86319984803898),(1213,14362230886),(1214,9187491964736656015496),(1215,123709018415257),(1216,132506252411087),(1217,14429667481),(1218,123709890822301),(1219,10336018486),(1220,1085495067035623600),(1221,117657543196806),(1222,117659489419398),(1223,1013428123927216264),(1224,9150287705671201398812),(1225,1134987379439796270),(1226,71032730812578761746538634),(1227,13688060632172455690332),(1228,968384431072116872),(1229,3514721),(1230,132504104665257),(1231,132506252411081),(1232,3449143),(1233,1135026965348048954),(1234,1008911882130563130),(1235,1013429227197423769),(1236,1008926176184377434),(1237,981864992377716826),(1238,968357492902936600),(1239,309521584070549420860808339482),(1240,1134987379708313724),(1241,864771402066083904),(1242,1008886590141939808),(1243,837749804301860922),(1244,1135009372759793820),(1245,9298028310144627409052),(1246,62266800973118305089495094),(1247,1013426478418354380),(1248,139103322177743),(1249,1040449725382910154),(1250,8154442781860312916155),(1251,1139543212648317098),(1252,139103322103961),(1253,139103322218696),(1256,123709823746201),(1257,1139528363737342043),(1258,9298249016208954138736),(1259,3481903),(1260,1094495120404332698),(1261,102816485294234),(1262,14698561675),(1263,1013431426891849928),(1264,8043708237934213775455),(1266,15100256345),(1267,14362992686),(1268,3121467),(1269,1013426478418354376),(1270,132506721984685),(1271,132506252378321),(1273,139104060407925),(1275,1135030815786868892),(1277,626472622208433566263493066932),(1278,981897980679020598),(1279,819735405792378934),(1280,869295343665315976),(1281,3547439),(1283,108203104102101054196080678),(1284,3416445),(1285,941344690761965702),(1286,963876435008110638),(1287,8301854572422441320502),(1288,9298028306845622304814),(1289,120410953179289),(1290,869296443176206390),(1291,14020102025498824958044),(1292,117659825176744),(1293,14315123807345938333762),(1294,8265010638717283434592),(1295,5756041755717075517537),(1297,10336018579),(1298,12550611091),(1299,105562914799680),(1300,9328771118),(1301,102814740168794),(1302,1058448728581857446),(1303,105565331505215),(1304,105565330718783),(1305,623994626140594960057253593254),(1306,1062978718233223343),(1308,1058470170803527855),(1309,1094504467595583658),(1310,83570467921944),(1311,14698602643),(1312,3383631),(1313,138552827453561),(1314,138555109851265),(1315,136352327803005),(1316,136353804197953),(1317,9298172437973059895374),(1318,136352327802993),(1319,138555109933185),(1320,136355549806721),(1321,136354475802753),(1322,1117015865105063990),(1324,8301989710653403234502),(1325,37783212016548399215534128),(1326,100063007858742),(1327,1013416031312617608),(1328,116560313409685),(1329,927847088032440384),(1331,121508115734677),(1332,126458200178799),(1333,927821796849270862),(1334,1117019166458519654),(1335,9150670557827942449320),(1336,132505715417264),(1337,131957100232815),(1338,1053965469784858720),(1339,1135030266030686301),(1340,792729753094414482),(1341,1135039063399211180),(1342,3383659),(1344,123153356161078),(1345,2535600816102068336287974356025400),(1346,12214722614),(1347,977373487780929670),(1348,3449203),(1349,9298244509318241452204),(1350,983142),(1351,76171219020309195453202601),(1352,8707908161061572706400),(1353,316950433158366405036788400176),(1354,2039862),(1355,14429937811),(1356,16643981366),(1357,933990),(1358,8634062630277010899082),(1359,986406528444915883),(1360,120409074057386),(1361,1085496717980852429),(1362,7084382987553988771984),(1363,981890281547505754),(1364,981897978665754648),(1365,91281020652839763314073638),(1366,14020520861914041892980),(1367,309520072913306434920503533623),(1368,7121285487298843369642),(1369,3121529),(1370,12550586515),(1371,2596457951153937292122937868648504),(1373,983154),(1374,221207),(1375,933942),(1376,272365549059270748955935588390),(1377,990912328639144083),(1378,1058469622188753101),(1379,9150670557827942711496),(1380,819754099772031030),(1381,12282183827),(1382,15101264077),(1384,2170465435547780508135207559380998),(1385,14698340499),(1386,8154438261760695328822),(1387,986405978420363398),(1388,111830250549877308759097394),(1389,477901379235328234814671306888),(1390,111830139837875022511693879),(1391,1261703),(1392,1008926723457204320),(1393,123709622509772),(1395,1116976274834137143),(1396,9150422825756194070571),(1397,8892389116998885998797),(1398,1117015867252736089),(1399,927847086824366158),(1400,136904298930380),(1401,123708951339206),(1402,2040035),(1403,15772434571),(1404,120960977617083),(1405,3481963),(1406,1859767),(1407,819750797277257782),(1408,94906986144187786790887450),(1410,14020592919508079820916),(1411,13825409102),(1412,117661636903050),(1413,108202919603130169624551471),(1414,16242229475),(1415,11142297343512682029098),(1416,1117016417008984216),(1417,32644945174231755805507610),(1418,95207409795660822098821162),(1419,139104060407989),(1421,3984978645767281827866),(1422,3416427),(1423,284758853980834193189330411567),(1424,38690127715158959856173103),(1425,117657408643097),(1426,123709890977992),(1427,1044962122311188519),(1428,123709488234700),(1429,824242304827080728),(1430,119861130412127),(1432,12953518253),(1433,15101296841),(1434,139103322202313),(1437,114852565058373787126030365),(1439,981886983818403975),(1441,1058466322915647686),(1442,123709823754385),(1443,309521584070634995852476137528),(1444,2596450519885927888721682251628570),(1445,38689574245281106435366974),(1446,1135037413930541228),(1447,1085497268139204777),(1448,1139539913509396685),(1449,1121528813870252208),(1450,123709622419609),(1451,9298244509318241820880),(1452,73146911988722732079726738),(1454,16443654365),(1455,106115221495953),(1456,1035925232752582790),(1457,15348267597156242407486),(1458,9335137998015416770772),(1459,15200693646216638922860),(1460,2596450519885927753596099096821786),(1461,73753441132047226266411154),(1462,114363102478471),(1463,120960977551507),(1464,12953452601),(1465,128106058088617),(1466,132505111371945),(1467,15100256337),(1468,129758144053323),(1469,8486466158589753508040),(1470,130307229155533),(1471,108203325476542386793103430),(1472,2535603292889062664220725840937040),(1473,1085495068646342832),(1474,120411087610010),(1475,20771641895413477735140884063891873826),(1477,986403230916870298),(1478,614092012594657280801826586802),(1479,9335169527061367455961),(1480,842273196279382070),(1481,102266258841655),(1482,8707921672962785788108),(1483,123315045737123898500644930),(1484,1139544312227045589),(1485,8670987648019868237962),(1486,132506990485703),(1487,111228886720091576758763568),(1488,114363101438023),(1489,15101239504),(1490,132506990280809),(1491,1139544861982859464),(1492,2028404386284037923464322595741730),(1493,1121528814205984976),(1494,76473708761179823231574216),(1495,123709555384477),(1496,623994928667413969166757707983),(1497,128657491853515),(1498,8634058125577939419334),(1499,106114684625049),(1500,869294794916208694),(1501,131957302051020),(1502,120956816359563),(1503,8117522241875204046988),(1505,123708816728209),(1506,106115154444457),(1507,1049465169229701254),(1508,810743601982406702),(1509,1020120927506570785450281861200),(1510,136904298856652),(1511,136904298954905),(1512,990912328639324365),(1513,1040428282691272873),(1515,129359785583222627934887998),(1516,12952477745),(1518,579425459663930110651060027592),(1519,517286693199637728055689100903967705489437),(1520,869297544634892342),(1521,132506990543021),(1522,123709286916241),(1523,1711436585998639196),(1524,8855306451275415355536),(1525,37783101309060161110409278),(1526,9335151511563212128460),(1527,76473745650166570851860680),(1528,9335174027361318961352),(1529,819717261098623030),(1530,66498447057536491931697290),(1531,3039579),(1532,8117544759873340907660),(1533,72543851081006264855240848),(1536,8486479672687237652682),(1537,132505110683753),(1538,1085497266998477000),(1539,132506990485680),(1540,869296444452053046),(1541,1058466323519676623),(1542,1094504467595583690),(1543,8670987639222433071242),(1544,1139531116342476954),(1545,4505254168279410255556399132841752717999538210),(1546,1103511116020621519),(1547,1085496717980950733),(1548,109416530981314513498554410),(1549,9150670557827942441133),(1550,8265082710607321956496),(1551,129207784562827),(1552,2596450519885927753590051581542438),(1553,8265109701964690702432),(1554,98416425255046),(1555,8929066404873044705419),(1556,106115154436265),(1557,810742502202212376),(1558,8634085135073625366571),(1559,1008892088102420545),(1560,1008885487811174425),(1561,73147133372170714242826386),(1562,302090617333334194386635145254),(1564,4908912632723541230892363903533103),(1565,1053941280395296874),(1566,5756041752418271895617),(1567,5756041752418271895577),(1568,69518621698681120282239015),(1569,129206173646957),(1570,129204025663563),(1571,115154907193743536548347952),(1572,11437499272096421175334),(1573,14020088513050675388524),(1574,1135039063265132714),(1575,837748702038147101),(1576,139102919409821),(1577,12282159242),(1578,599229175598864247485581377675),(1579,963870386017198219),(1580,1089992620221554834),(1581,8486511180284925698087),(1583,1013431426220679325),(1585,981868841540862042),(1586,10067550355),(1587,9298249004114326233178),(1588,1049465171377447046),(1589,12282208403),(1590,1035947225669755014),(1591,111829918476951087208980530),(1592,1121528814205788361),(1593,129207784546474),(1594,864776896872185881),(1595,96768768655403),(1596,1058469622188712090),(1597,12550643862),(1598,1085496717980573866),(1600,8929034874177625145458),(1601,8486371567602402451558),(1602,837768498281513018),(1603,6863008549519725232191),(1604,837769597994287167),(1605,8080511673882777952319),(1606,981886985562701887),(1607,14698094739),(1608,837755302262349882),(1609,133055739748507),(1610,309519165923762284773838815249),(1611,864790096045736000),(1612,105564861513792),(1613,9335137998015349260457),(1614,12282183833),(1615,864793943195304000),(1616,864776900026572864),(1617,129207784284330),(1618,16309026880),(1619,8670951612624236003466),(1620,101716571013289),(1621,1080977166776803345),(1622,111225898279992691584794671),(1623,1008891537675518010),(1624,981899631557959818),(1625,8707921672960638042284),(1626,11745247248),(1627,837755296490397713),(1628,14429692051),(1629,1139543212648366256),(1630,8486335539904828006570),(1631,1085497268139139241),(1632,1053944579802652841),(1633,100949253964441708053258310),(1634,6774904225824438300010909658644534),(1635,911162559004888583535338512432),(1636,111611907031174),(1637,1008906383766847551),(1638,9298248963432396005392),(1639,8929205985121787617370),(1640,111225640025577860217970735),(1641,9298172442927037055132),(1642,1139543212648267957),(1643,136905372737737),(1644,9335151512112900833489),(1645,1139547610761887925),(1646,856691383371008017142481805338),(1649,9150670528687260426413),(1650,15643401986588910796859),(1652,1080981022584717456),(1653,10200989720),(1654,9298212923638247186507),(1655,96768768655499),(1656,8892199938323725557814),(1657,7121262966551994310710),(1659,1013429227130282184),(1660,1013429227600093391),(1661,123709823836367),(1662,1013431426891849943),(1663,84122774093878),(1664,1135040161366614133),(1665,9298240006267967209642),(1666,9150675058121249792105),(1667,896305464738879200475201789994),(1668,963876434874704025),(1669,6789226069126792003731),(1670,8117540284313809715264),(1671,16107626608),(1672,106115221545129),(1673,113643749955257346237980728),(1675,8671010152272834715817),(1676,8080516174183870578843),(1677,8302007716804031750297),(1678,93695994050526330485137430),(1679,100065759191064),(1680,810742502403670154),(1681,927840490828922958),(1682,14497218655),(1683,128658296397871),(1684,102266259095598),(1685,139104932995265),(1686,11585037197538547286042),(1687,102266795712559),(1688,136905372475561),(1689,96768767647783),(1690,128655343706227),(1691,1008905284121591904),(1692,6641602578040793202785),(1693,54408008319304680359378960),(1694,1035926881885814886),(1695,1089970077414260850),(1696,9150620988537844391975),(1697,1085495067438088337),(1698,128656685785135),(1699,136355549028417),(1700,1013431426757107740),(1701,113261912113215),(1702,20771662167918654304475664884731084817),(1703,9335137998013805895825),(1704,123617129618052973334986786),(1705,10537345171),(1708,1085497267669303441),(1709,1085496716705767594),(1710,123709555335313),(1711,1013428677441200273),(1712,123709554925713),(1713,123705595469969),(1715,14362730561),(1717,117660697559197),(1719,96768768688167),(1721,9335137998564434337968),(1722,16309207142),(1725,14362992656),(1726,963885233048445062),(1727,128108541165735),(1729,136905372737756),(1730,123709823328401),(1731,4422095188154644224748008728879250),(1733,8670987648569691291822),(1735,76473450290565817780527273),(1736,15975375797879564525606),(1737,133055269265467),(1739,117658213687313),(1742,132506252345520),(1743,132506252083345),(1744,871548477747684348347361656905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc629890b1659 0x10143ce87e5177a 0x1f0422581330252 0x2ccc26a82a903e6) (w 0x365a0f9c25909ae 0x17c4c5879d18d6 0x9644c380690082 0xaa60f9824b165a)) (q (w 0xaa43e081331af5 0x7540f9824b165a 0x7560eb887b002a 0x9340ac801d04d1) (w 0x75e14387b2803b 0x1eca0f9c01503aa 0x7540f982f7042e 0x1fcc2e187f683e7))) (q (q (w 0xaa630988d08497 0xaa21d4c5211a85 0x184c47a42a98c2e 0x72428e43d78c2a) (w 0x15e445743f5839e 0xe7c3d3441d8b06 0x240a227ccab0f36 0x114615488d50c3a)) (q (w 0x22aa22dc6130e1d 0x2372235c58b0b12 0x11f41b544b58ca6 0x149410d85a686d7) (w 0x163c3db44e18772 0x25743dd44e395ce 0x34690452995ce 0x187431088f48acf)))) (q (q (q (w 0x15ae4a68cac8ad3 0x20622c7c5890ed1 0x22ba2dbc2150436 0x326a2ddc58b0afe) (w 0x16ec69188ab0436 0x16fe2c58d450b12 0x172e43f82e71065 0x17463d6847d0f3d)) (q (w 0x21ea2eac6650e65 0x2352333c8b90cc6 0x13bc30046738c32 0x186c468467989e6) (w 0x3ea2b4c569119a 0x3c69d40fb81fe 0xcc07340ff8012 0x19ce31286728d0f))) (q (q (w 0xea2344cae911ed 0x1fe465643a98436 0x1a5648d82608d17 0x1e32356c22d126d) (w 0x3682369c1310272 0xd1c22f43998732 0x102406f434788c2 0x153c45746d58802)) (q (w 0x244c09046f1915a 0x1c4e09887da8de7 0x34004800f0e75 0xb6c16c8c848e2b) (w 0x2400787108e73 0x73c5454759801a 0x3c433747698b46 0x25e43ef476f81de))))) (q (q (q (q (w 0x1e0611182608eef 0x2eaa3c7c54f1701 0x5a4503480f8ada 0x21c431188f49177) (w 0x186c47c491b9a6a 0x23cc69588f6923f 0x344c47b493b91f2 0x21ca4a6c8e911e6)) (q (w 0x2576435886f1a26 0x25a647b862111a5 0x25c632f865511fd 0x273643781a111e5) (w 0x8824e7c1fb0f59 0x30d2110c15902b6 0x5ac43749e38342 0xa746978d2882d7))) (q (q (w 0x1ab630f86ac93e3 0x240a339c6731345 0x21c24d1c61f0c32 0x268c43a89f58c26) (w 0x28162bf871093f3 0x288615e82bf1431 0x28de30e862510e1 0x28dc433861f11a1)) (q (w 0x1f0c31287b894af 0x1f0c30e87ce94cb 0x2134312884294ff 0x3400489aa9573) (w 0x158c2ac4acf801e 0x2b9e3108cdc95cb 0x1e32574cb230f81 0x1bee37d87af026a)))) (q (q (q (w 0x2c0e615812b0e29 0x267258cc1350f29 0x4ac3f1499d850e 0x11f43e94b238f7e) (w 0x17462e881350f86 0x1fc2597cb471a7d 0x219259bc7cd0256 0x34043174b39838e)) (q (w 0x27d259ec8c7118a 0x158c65949a39346 0x17cc16a8b0d13eb 0xf5c48f89029683) (w 0x208c59781e887af 0x22c41d087a8923f 0x268c6808942965f 0x231457688c1117a))) (q (q (w 0x2d1c47d49a3918e 0x68447c4b5b91fe 0x2bc47e4b8990ea 0x240447788f70d12) (w 0x2312057c873120a 0x23f25d5c5f50bd2 0x1d0c2764b5b96b6 0x126e498849a9783)) (q (w 0xb4411f4bd58a16 0x8642908a8a97b7 0xb4c3ac4bfd82ae 0x1a2c2ca4bff859e) (w 0x3ac3b8468b8afe 0x15aa075c62d0e02 0x55c16f456b8a16 0x364c4324c2b82b2)))))) (q (q (q (q (q (w 0x30de2a78772986b 0xf5c0888c590e19 0x24075411188a2 0x32cc0e3854d001a) (w 0x32144118c8105d6 0xb3c17b82d30432 0x2c344fc81d118d6 0x17bc2f985e90df6)) (q (w 0x1a4c501895e801b 0x321461d81c701d7 0xbdc16981ed0432 0x349c37d89f9059e) (w 0x362f785f3001a 0x1c360e38b190f71 0x268a58cc0430365 0x17a4064870d0982))) (q (q (w 0x8fc2f9818504d2 0x31ac16782f717d2 0x1bec2f7800d03a2 0x1a5e0e38696801b) (w 0x1c04386c5c31285 0x17a42f9875715da 0x1c444d881c70bea 0x31ac02a870f136e)) (q (w 0x3402b84c10d32 0x11ea62cc5ef13f2 0x1d5c0e3857f0916 0x26dc38889b10e76) (w 0x115c5914c5d8e1e 0x15462e4b37966e 0x93413480c118c3 0x5e4108821d05be)))) (q (q (q (w 0x30ac2f485f305ee 0x3402b85ef18b2 0x845b0400d83a2 0xb3c17b823f04d2) (w 0x8fe05b8c6b0be6 0x8fc17b801d1371 0x31725b0c0b70bde 0x17cc34c81791a16)) (q (w 0x17bc11f8c2b0bd2 0x4940208b6100ae 0x360e8800d016e 0x26dc4d881c7168d) (w 0x4920bcc70f0eae 0x28140bc423f81ea 0x32140e3891e940b 0x281403185bb05a6))) (q (q (w 0x17d4574491f98d6 0x1c02502c00d0512 0x31ac02a81790b12 0x73c537417980ae) (w 0x2bb40bc844916c3 0x130410e85f30bea 0xa1c145828904d6 0x5e650285ef001a)) (q (w 0x15c48f85f515d9 0x29dc02f8b36923f 0x1a5c4fc8acb020e 0xa1c5028179123e) (w 0x1304576826b0506 0x17bc006828b0512 0x5e448f805718c2 0x13041418287140a))))) (q (q (q (q (w 0x9ac144828b0bde 0x1e2006c5f5001a 0x74440640798032 0x203605c89ac82f3) (w 0x1ce248fc0b71655 0x71c1574739859a 0xac60e382b0855f 0xab2159c1c70565)) (q (w 0x71c40a42ad838e 0x257e0e3895e902b 0x330a4d6c1c71a59 0x18843964a05897e) (w 0x40e0e381028e5b 0x346a0b9c02102e5 0x19646634b2b8526 0xf660e383d8966f))) (q (q (w 0x21a1ccc65b0731 0x2c08840878c46 0x316630c86308223 0x254a0d3c13f034d) (w 0x13c42af4953838e 0x19ee0e3867a8abf 0x72590c6231641 0x5045d4401d849e)) (q (w 0x163e176858e9753 0x2da20e0c4f10381 0x162c3524b69838e 0x24260e389088d4b) (w 0x2012363c2e70d8d 0x19541b541418282 0x2ee0e380ba86d7 0x278a34ac2ed0d29)))) (q (q (q (w 0x71c5ef48058b0a 0x2f7e2c18d4c93c7 0x1a2a1a3c61d068d 0x19840fe468b8ca2) (w 0x27c632689f083fb 0x34725bfc57b16fd 0x15ec59b4c5d838e 0xe6625e8398966f)) (q (w 0x21a25ec4bf15cd 0x4444fc4087838e 0x242669389088223 0xdaa549c6531525) (w 0x188c402436b8976 0x201630a8bde8977 0x28621a3c4bf068d 0xe841c14ae78506))) (q (q (w 0x31560228c5497bf 0xbdc15e82191431 0xb045814c61857e 0x318414382831812) (w 0x17d400682bf04b2 0x314060814698c3 0x22ac0a6892e8183 0x30fc48f492f915e)) (q (w 0x15c0928acb00aa 0x247c0848956923f 0x30fe0148be892af 0x7c62a80c10291) (w 0x30608681251596 0x4940848c3f143d 0x74437d80b7144a 0x5260068c610582))))))) (q (q (q (q (q (q (w 0xb040a4805712ad 0xb0437d4149801a 0x255e00681490512 0x41439d812b0d4d) (w 0xb0402b891f0212 0x524144800d12ae 0x526161800d8bea 0x2f6a4abc4df0e01)) (q (w 0x2dc0928269011e 0x6140c686fb1402 0x61617b82d7042e 0x784134c15f04d1) (w 0x1a4c49b8a030446 0x71c30f80b701d2 0x34fc581891f0afe 0x6145f48759190a))) (q (q (w 0xb5c17b82d103da 0x3416a814903a2 0xa2416b8b02830b 0xb540c282870506) (w 0x16140754185801a 0x8646428c3b038e 0xb5417b82d103da 0x6145a0891b03ae)) (q (w 0x360a4800d03a2 0x22fc46081fb12bd 0x85c5e240eb8f3a 0xb544ce8a188293) (w 0x17d42f7800c830b 0x247e2a788da801b 0x123430087f90c59 0x11ec13e89211412)))) (q (q (q (w 0x71c5a3878316c6 0x1e5213ec5c30c26 0x2d063d4848d8c3e 0x2f163e7861f0f71) (w 0x2f6e3e586230f71 0x2fa63ca86250f3d 0x137c29c81d909fd 0x27340fd87a483b3)) (q (w 0x7644984c3f8342 0x2cdc39e891914fa 0x7662bf86130a9e 0x22e253ec0551369) (w 0x142c0ec4c55801a 0x2cf41c98c4683b3 0x1f9418484831746 0x231c22882c113ee))) (q (q (w 0x7ec28588b71182 0x23143ce88bd1182 0x245c0608c551622 0x2e8c2254c4783a2) (w 0x17cc6234c6189b2 0x311e62a81d117f6 0x31fe58883cd18c1 0x23d467289d712bd)) (q (w 0x3206438890311f6 0x22f446081d9117d 0x2bc64081d9918e 0x7b40e485771966) (w 0x31545fd8b1105ee 0x74448b8b0d188e 0x201e40380be9903 0x71c23d89e5168d))))) (q (q (q (q (w 0x9ac0ec89e582d6 0x2bc62a89171902 0x326e4638c4703a2 0x19fc22481c50a89) (w 0x35ac5fd89f718c2 0x2c346238c551936 0x326e640828703a2 0x2bc0ec89e5139d)) (q (w 0x2be0e889171182 0x328a0eccb3908f5 0x2ccc24b8449038a 0x326c0578bb118fe) (w 0x311c0e88c5517f6 0x230c640826b161a 0x71c241847a815f 0x22dc6b587e50afe))) (q (q (w 0x231c46288c110ca 0x2be2f980ae939f 0x2bc4f2c1491441 0x297c03b82f6988f) (w 0x5244e740778512 0x320607687f6939f 0x273e0578c47139d 0x311e43384830fb9)) (q (w 0x2b5e02b805515ad 0x2bc56b89cf1185 0x6403b8032815f 0x1de4ce870514be) (w 0x1ba4e7c99d1441 0xed40bf4ad78082 0x27dc2418c6103b2 0x231445b8d6b0fca)))) (q (q (q (w 0x1dc4ce88c3118e 0x5fe62a80af139e 0x112c2028bbd00dd 0x135c26a8b33076a) (w 0x27740aa41d9892e 0x11ba64dcba307d6 0x554237c10b008a 0x328e26a844b07f2)) (q (w 0x328c655c49113dd 0x76416f8c9b0782 0xbdc0b981c9043a 0x766569807703a2) (w 0x84c0e785f314dd 0x5fc0ec82831432 0x3154057899d139e 0x126c5a38262815f))) (q (q (w 0x238c53b847a82ff 0x28620ecc8e111be 0xaf40f44263850e 0xaf469f4283857e) (w 0x2f942a049cf857e 0x31566c284910926 0x326e0ab8afd1965 0x32b626a843b0601)) (q (w 0x236a057c5e9015d 0x2cdc2a68c9b12be 0x193c46c873d13ae 0x71c30f85f31262) (w 0x23744348d370afe 0x340e888e111be 0x2e3a006c2f703da 0x135a2b9c5730dbe)))))) (q (q (q (q (q (w 0x326c2a586370716 0x2c6457e89c10ae6 0x21922b9c2d50586 0x2b5c09246df8586) (w 0x18dc64d80ea95af 0x7442b98c7f1666 0x3ae1618b110292 0x2b4c4bb810b02a1)) (q (w 0x275c0758b37892a 0x1b7c0e3861f0c9e 0x5cc0e885f3122e 0xb4416182d5001a) (w 0x92445840eb815e 0x7b452b85731262 0x5243d4891705ee 0x23ec6828871038e))) (q (q (w 0x3ac59b82c30be6 0x3458881d102e6 0x2bc16882c305aa 0x272c4fd84d681d7) (w 0x3ac59584410876 0xb4416182d5001a 0x75c05787b3015e 0x2bc1688185015e)) (q (w 0xe8c4a9400d8bd2 0x136433a8034815f 0x362f7800c806b 0x237c46e870d11b1) (w 0x161c45740eb91c6 0x34120c2c90d11d6 0x21a20bfc49b02fe 0x2f220ebc1c71922)))) (q (q (q (w 0x92669482bd057e 0x19d60e3869710d1 0x18c431684830495 0x34da125c62d199e) (w 0x81c51046979606 0xafc14386968dbf 0x1a5e36f871d05ee 0x1a5c1448a0d05ed)) (q (w 0x3416082a3014e 0x80c1038ae68d2f 0x75c37d80ea8e1b 0x1bec47040eb93f2) (w 0x3ae576820b01d6 0xb7c00ec0b70039 0x80c2f980eb016f 0x19d44d140eb8416))) (q (q (w 0xb7c14481c51252 0x3ae075871d05ee 0xbac64181c71285 0xb3c642875903d2) (w 0x81c07589f915da 0x3ac68485f30406 0xbdc169826283af 0x1a5c07581d70e3a)) (q (w 0x20ba053c00d014e 0x2882075c6df001a 0x3ae07582f7050e 0x142c276806d125d) (w 0x250c666875f0e7a 0x2b4c65141d79262 0x278c23b88cf1666 0x23fc3f8886f17ce))))) (q (q (q (q (w 0x1af437b81d711f6 0x27e44988b630ee2 0x2ce410182df0416 0x17cc386817303da) (w 0x3ac053800d1a52 0x98e036818483af 0x1f243f6827d10d5 0x226447888ed11d6)) (q (w 0x17cc13181d71026 0x75e075800d1a52 0x135423b89f91679 0x15ec46042638836) (w 0x98c3b8893104fb 0x2ce40eb88bd04c7 0x3ac2f989f9014e 0x34a41038d6b118a))) (q (q (w 0x39a0ebc00d01d6 0x2da33ac4d91416 0x7ba05bc2030416 0xbac69f857b038e) (w 0x2ffc5088c851906 0x27e405380b7059e 0x34a42f98203040e 0x2de0eb800d01d6)) (q (w 0x75c05b801d03d1 0x34a4103820b0406 0x2d6a00ec00d01d6 0x98c13e80b782fe) (w 0x231445e8b3913f2 0xbdc13580eb014e 0x51200ec5f3003a 0x2674124820d0e3a)))) (q (q (q (w 0xafc6718d28814f 0x3400e80a70426 0x3ae2bd8bd4803b 0x1d0c4538b770b21) (w 0x181c3b087671412 0x720bfc50b0a9e 0x49c3d5401d8bde 0x13fc00b831083af)) (q (w 0x2404309890483df 0x23ac0fd87a28493 0x9f62ad8c4a84c7 0x11b2057c1fb015d) (w 0x120c5f342eb87c6 0x156e2c188aa8623 0xb0c00ec5f50039 0x34a42fa800c8d2f))) (q (q (w 0x187c46f400d8d2e 0x30a450c469790d2 0x3400e82d105aa 0x21a431188da801b) (w 0x362fa800c8dbf 0x1c363d181350f91 0x116a3b0c1471a05 0x4d43cb445b8222)) (q (w 0x24360d78c4c9027 0x24a608280f70e75 0xaea497c8130f75 0x22224d1c1af046a) (w 0x21f2505c8850c36 0x11c2508c85f0c4a 0x2a1c06e4a21893e 0xc9c18e4a8781c2)))))))) (q (q (q (q (q (q (q (w 0x414084875695cf 0x2c0e02a875695db 0x2cde44185811109 0x271a59ccbad0611) (w 0x2b1a59ec9f5038a 0x2ed41c8830306e2 0xc1c1d68b3896b7 0x2ed631b8d7296ef)) (q (w 0xe422adc55b11d1 0x161c4564bc986ce 0x1e2a2adc55b0b02 0x24a25eac139026e) (w 0x2ffe64f81090262 0x3282614c08f01bd 0x9ac13446d38da6 0x58e114816284d3))) (q (q (w 0x2cb222cc459008d 0x167438e4c4b80d2 0x14bc4f68cb30012 0x2ccc63f8b3d1856) (w 0x14607846909ae 0x19c57e80570bd2 0x754023801914be 0x2c4a57ec5f301f2)) (q (w 0x23041438a6f0a9a 0xf640f681fb05ee 0x22f443284df0342 0x20bc57e88bf157e) (w 0x96407481d500ce 0x17cc02b879d0bd2 0x17bc06080c5024a 0x30662585f500d2)))) (q (q (q (w 0x31646584bf1155 0x2afe46784bf115d 0x319a57ec4bf0f3d 0x302589c14d097e) (w 0x12441f540c18bea 0x30ae023847508e6 0xd741ed8bbb0bb9 0x11a5ddc047092a)) (q (w 0x6844d64c4b89aa 0x1a0e083868298cf 0x262c08580451855 0x17d42f780c115a6) (w 0xb542b98a189907 0x22dc4e982d11622 0x2b2c08281d500da 0x15ce02380c11316))) (q (q (w 0x31843a181fb173d 0x27dc5fd87790f3a 0x15cc463831100be 0x1f940ea806d105e) (w 0x18fc56580f3020a 0x230445b80470c92 0x2314060898b1186 0x18c2f48bab0a16)) (q (w 0x320c2f788bd1182 0x17d459645738bea 0x11a2b9cc830ae6 0x2ce23fdc5730ff6) (w 0x10bc565c427085a 0x135c0234b9f876a 0x144c19a835697f7 0x26041abcc0106a6))))) (q (q (q (q (w 0x15cc02383b50bd2 0x13345ad45138ff6 0x26042058c6d16ee 0x11c1da80c10bd2) (w 0x72a3fdc5130ae6 0x2d6c634831f0606 0x100463584b68397 0x307c4c5898117f6)) (q (w 0x3042f481cb090e 0x2c342b98047076a 0x17d428987fb0bde 0x262c1f589dc8397) (w 0x3045fd849115a6 0x72c0238b2d0bde 0x2b4c237898a863f 0x2cb424880c107f2))) (q (q (w 0x27bc24884d5008e 0x11c2b98b2d063e 0x265c63740c18396 0x191431f82bb0446) (w 0xc7e195831c8397 0xcae43184bf10cd 0x11be46a84bf1169 0x11ca060c5f50181)) (q (w 0x2b0a1aac3550082 0x12fc418448787ca 0x2bf43cd4513905a 0x1f8c25f87e68ae7) (w 0x2b8c1ba8b8e8ff7 0x219e26a8831885e 0x3024cbcae31381 0x2f441ae40c18be6)))) (q (q (q (w 0x17745be8bba93bb 0x2b12569c9ef008e 0x5257ecae3081e 0x65c6214b7d8182) (w 0x280c3a181df0b2a 0x193431f87550ea2 0x302c26a47518c92 0xd345714bbb8986)) (q (w 0x2b1c2b28ae2869b 0x12e4216834d1386 0x307e21784d497a3 0x9ac13c84ad0ced) (w 0x124c184833309a2 0x19da621c0470922 0x106c5aa860504f2 0x3172634c0470c7e))) (q (q (w 0x10b426c49339266 0x191431f8ab698d7 0x21cc05788fc956f 0x241447b87ab107e) (w 0x4b43c5483f9166 0x4cc3d74c6d8252 0x2efa636cc6d0f1a 0xf8c5624c6f81e6)) (q (w 0x2b1621386bf15c6 0x2b560608ad51091 0x2332641ccfd008d 0x1bc42a788cd897e) (w 0x31c09246f1957e 0x233646688ac9937 0x150c0628abf02fe 0xde427485f1180a)))))) (q (q (q (q (q (w 0x9e44e58ae308de 0x2b54641891502da 0x106c2188bfb0cee 0x5fe02386490c7e) (w 0x34925fdca9f0575 0x324c092417f82fe 0x328659284d69907 0x5fe023817f165a)) (q (w 0x328e09481330f19 0x104452c4cb380be 0x5fc02384d91746 0x1fc409687a69987) (w 0x333e6518676998f 0xc6466ec0c70831 0xd3420883908633 0x10460a98760869b))) (q (q (w 0x5b45b680631315 0x11c63084d7144a 0x30400a8d2502fe 0xc5466e417f9986) (w 0x10b418283ed13c2 0x234218ac047165a 0x2cb225fc8b1097e 0x1d86023817f18d6)) (q (w 0x31860bf8c6b008d 0x2714635c1330825 0x1f04599805f0f3a 0x11c4bf8c61002a) (w 0x5fc18283030182 0x80449a47618ec2 0x10460a58410938b 0xd6457b85bd08e9)))) (q (q (q (w 0xc0c6348ad48b7b 0xf9e1f385fa95ab 0x7c0658c250686 0x43409285e118ae) (w 0x31a606080150182 0x11c0bf8b3312fe 0x2b52661cc610ec2 0x330c46185c30676)) (q (w 0x18fc6928b3308ee 0x23140bf80470c8a 0x11c59a8c61118e 0x32cc19dc76102fe) (w 0x19dc3b08047092e 0x2cd6099801095ab 0x49461285e11719 0x2d0c232846900d2))) (q (q (w 0x2ccc1948c0100c6 0x30402385eb1a4a 0x318419d876102fe 0x5dc0c382f688d3) (w 0x13ac2fb85070d22 0xca45a1806d00d2 0x2b542098d25066a 0xcec3b0817f0182)) (q (w 0x11c26b846918c2 0x5de023817f12fe 0x5fe42a876d1085 0x43423a83951855) (w 0x1f9402f815c8677 0x19dc2178b2d0e9a 0x11c26c844309ae 0x10fc650446982ee))))) (q (q (q (q (w 0x11a4023817709b2 0x1bc42858b8082ef 0xe4c3228649157e 0x64403c446982ee) (w 0x2e44c7869181c2 0x1bc60bb804709a2 0x2aa23a5c0c70e95 0xf1c2b986f1024e)) (q (w 0x2c4c3fd840908d2 0x272c4c2830908de 0x5dc1b9804708ee 0x17c406285ed122a) (w 0x320c20c4469965a 0x1d360bb804709a2 0x2e428985331551 0x2ac061831500c2))) (q (q (w 0xc9c55f85730e9a 0x31423483c10786 0x2cb448a85ed0be2 0x11c06089fd119a) (w 0xc5659685e702ee 0x2a0a234c43109a9 0x13e426a8abf0836 0x5dc1c9804704f2)) (q (w 0x245406089fd165a 0x11a4023476188de 0x30c06389e088d3 0xf7420c476d965a) (w 0x2aa443387608ff7 0x17b42f880c508d2 0x23345968177008e 0x2cb40238c1f062a)))) (q (q (q (w 0x33e40234315862a 0x2d545d7476182ee 0x4cc09687c10fca 0x100c4e048cd808e) (w 0xb043f2440397da 0x1c42541c8070906 0x135256ac1050212 0xec41d58ae3130a)) (q (w 0x11a5c0c177008e 0x5dc1d58ae31382 0x2a5c031871097db 0x275418c8aaf10de) (w 0x270423b83fb11fe 0x130c57184df1896 0x215c47e88f311d6 0xed41d580c111f6))) (q (q (w 0x20da18cc04702ee 0x1e8c40381fb00da 0xedc3b188f111d2 0x17c41c984770632) (w 0x1d846258177008e 0x282459d48378bda 0x240c2a785910e7e 0x192431f87f311a2)) (q (w 0x1c5a59dc1770726 0x1e3a38bc1770726 0x191432487ad199a 0x21723c7c1770726) (w 0x1e3c0fd8717100e 0xe4c0608b3b09be 0x249a3c7c50b02ee 0x23e413c81fb0b86))))))) (q (q (q (q (q (q (w 0x1e3c42a88f50f4a 0x30432488370a16 0x19dc5c08319076e 0x1b410f84090de2) (w 0x312c23b84c30c7e 0x17c42f683930ec2 0x1e3e0bb8047062a 0x1eac48281fb1269)) (q (w 0x1b410f878f11ee 0x1d8462584770986 0x5dc1db83930c7e 0x17b42f88319008e) (w 0xc541d58997062a 0x279a10fc177008e 0x1e741da88c103f6 0xc660bb8047076e))) (q (q (w 0x2a6c46684131506 0x22dc46283ab0726 0x230445f80c1002a 0x130c1db879d076a) (w 0x231c0bb8047062a 0x11dc4534761843e 0x2d544a5896c8f1f 0xc643c784d50836)) (q (w 0x142c2c8873f1412 0x18fc463854f0ec2 0x23141d583930c92 0x230445f80c11096) (w 0x87c0238315076a 0x272c201421f82ee 0xed41d584c3043e 0x5dc02383150762)))) (q (q (q (w 0x11a201c5e7043f 0xc6449a473f8ea6 0x22fc45b83930906 0x5dc02383b51182) (w 0xc5410f873f0fca 0x272c5f747538806 0x87c2018753118e 0xc541d583b50762)) (q (w 0x13e210fc177008e 0x5dc02383c1164a 0x125c5f28cc6862b 0x100e0bb80470922) (w 0x27723a9c31511fd 0x1d8626a840f881e 0x5dc02383150806 0x309c0da4403843e))) (q (q (w 0x31c08681cb0e22 0xc9c557874d10de 0x28fc0bb8477164a 0x23ac26f80c110ae) (w 0x23cc2f688fb0be2 0x6d610f8047062a 0x6d40e5c40f1895 0x5dc18a88fd13aa)) (q (w 0x87c20184130bda 0x11a0dac21f0ea6 0x333a18ac21f12ee 0x2f94193874d0172) (w 0x11c2488497164a 0x11c3b0821f02ee 0x100e2f6821f02ee 0x1c3c29980611079))))) (q (q (q (q (w 0x24043d488f50ec6 0x28fc2f680c110b2 0xa84224440f843e 0x24cc4a6444985ee) (w 0x7b4403885510da 0xe4c060863f0892 0x14ce2e1858d02ee 0x43423a80451539)) (q (w 0x201c42a4753843e 0x5dc1c985331886 0x125c22481ed08ee 0x14ce0608047043e) (w 0x14cc41f80610ead 0x105c33b840f0ea6 0x1d3405580c70172 0x12445928be5064e))) (q (q (w 0x28fc0da858d02ee 0x87c02384030826 0x5dc0e585ed0be2 0x31c4c94403843e) (w 0xc9c3d6874d0e2e 0x11c2488b2517ca 0x30442e85ed02ee 0x72c51f85f111e2)) (q (w 0x23e448188f109be 0x17b42f88403120a 0x6d60da821f02ee 0xf8c1ed883115a5) (w 0x11c0da849513ba 0x11620dac21f02ee 0x5dc02383ab15c6 0x6d62f3821f036a)))) (q (q (q (w 0x72e0da8c69043d 0x3044b782bf1031 0x7ec4a988648807 0x10c03082bb105e) (w 0x100c05a8b6b1316 0x94c14780a901be 0x139c0e58b2b095a 0x2c9419984d10bd6)) (q (w 0x1e744e284130686 0x12444f788c117ca 0x6d445f8495118e 0x87c1c98477092e) (w 0x26320e5c177008e 0x201c0fd882f02ea 0x13ac46185f70a0e 0x23043ce83430396))) (q (q (w 0x27bc5f28331064e 0x22fc46288c7164a 0x11dc0da83930182 0x11c248849502ee) (w 0xdcc24889bf043e 0x5d610f8177008e 0xc540e5c10d0029 0x6d40ba821f0182)) (q (w 0x72e0e5897682eb 0x94e06081b50029 0x208218ac1c51979 0x6d406081250686) (w 0xcea201c21f021a 0x5dc1c5806d0bc6 0x100c10f8175036a 0x1bfc209425384a6)))))) (q (q (q (q (q (w 0xccc460879d138a 0x231c18489ef17ca 0x6d40bb8393117e 0x124424a8477159a) (w 0x94c0ba844309aa 0x2cb20bac21f008e 0x2af440841b58bda 0x1dec359867d18ba)) (q (w 0x11dc0da84bf17ce 0x9e406089fd08de 0x3044fe89150656 0x94e0638cc8843f) (w 0xcee06085ed0029 0x1d342a282530ddd 0x19fc0ba8a3f09d2 0x5dc59289ef064e))) (q (q (w 0xcec5be80470922 0x2cb210fc677043e 0x2f940ae42538bce 0x124424b85e70fca) (w 0x11c33b821f04a6 0x3a4580415d82ee 0x2ac26e81250e8a 0x19f43bf8c5d0b6a)) (q (w 0x18143b5875f0d66 0x8b4625841b084e 0x9e40da84bf1626 0x11c322863f122a) (w 0x2aa40ae817502ee 0xcac06089fd165a 0x5740238b2d183e 0x2df457e8c4a843f)))) (q (q (q (w 0x57410f8175008e 0x32c4b283e682bb 0x178400f85ed18ae 0x5d408680c1024a) (w 0xf7c4a48c4a843f 0x43410f847108e6 0x87e0ae8177036a 0xfec3a58af713c1)) (q (w 0x2adc2858abf13de 0x13a40628b950a9a 0x13441b98a970be2 0x5d40bb804708ee) (w 0x3044fe8279165a 0x280c0fd81de818b 0x2afc2b98513032e 0xdd451a85490ed6))) (q (q (w 0x252430289ef17ca 0x18fc20d842715c6 0x5dc02386490c9a 0x312c5898b2d02ea) (w 0x245413c8b13018a 0x3042378aa913fa 0x51a062c21f02ba 0x3041a082bb0362)) (q (w 0x6bc037432b82ea 0x2c04b82bb17ca 0x1244092801f0656 0x5d40868177008e) (w 0x31419dc10d12ee 0x3160ae8047043e 0xcec129421f8bc6 0x11c0ae80c5043e))))) (q (q (q (q (w 0x13541c586ee818b 0x5dc02383b502ea 0x11c0bb83ab15c6 0x87e062815d89d2) (w 0x1b92129c0c1002a 0x17ec0368197161e 0xec41d5863f020a 0x280c5848177008e)) (q (w 0x18fc18c85970e92 0x212c03183930c92 0x2a6c55d850b0182 0x11c1da88c10b56) (w 0x94c06285ed02ee 0x89c39e868a8633 0x1d440ef85b51256 0x1b940cb84dd03f6))) (q (q (w 0xe2c03682bb091e 0x262c0828125184a 0x1914324864d0c7e 0x18c1d883ab0726) (w 0x231c060884b1186 0x1e74448880b1182 0x94c26183ef076e 0x5d40628047076a)) (q (w 0xc6410f8d0102ee 0xc6609387e484a7 0x87c462806904a5 0x1cfc18c4253818a) (w 0x87c3e0879d04a6 0x3140bb8047076e 0x13e420486f0818b 0x87e023817713de)))) (q (q (q (w 0x11a4566835b0ddd 0x5d4092804109d2 0x87c05c80470862 0x31210fc0c5165a) (w 0x8c0aa425388d2 0x119c378841914ce 0x2e464781250082 0x31412980470862)) (q (w 0x5d408585bc84a7 0x39412880a88633 0x94c5be40a981be 0xc644c5433b843e) (w 0x289409280b50656 0x87c129833b021a 0x5760ae821f818a 0x5451280630821))) (q (q (w 0x314060806902ba 0x11c10f83b502ea 0x158c5ca40c582ee 0x11c433817682bb) (w 0x2bdc3b6421f818a 0x272c27483270e9a 0x5dc02381b5043e 0x6d65968175018a)) (q (w 0x125406085ed0395 0x94e02380c5036a 0x11c0628495043d 0x3040e581b504a6) (w 0x11c06281b5092a 0x6d45f680c4836b 0xb0c63541cb808e 0x543ce89d30f82))))))))) (q (q (q (q (q (q (q (q (w 0x31406081cb116e 0x5dc02381b5076e 0x30424a8bba8183 0x5dc0ba80c5036a) (w 0x3064988047808e 0x23fa062c5291089 0x23520bac6590ca2 0x15f447941779902)) (q (w 0x194c47e41b5883a 0x267c4c241cb8ca2 0x1e6c09c8878843f 0x4a43f342539152) (w 0x11c076867a8633 0x1fa19dc3450657 0x31c612438b842e 0xc0c18284ae87bf))) (q (q (w 0x100e4a788da87cf 0x103e5ea8c310f89 0x11c0b486a303c5 0xdcc1bc8ac68823) (w 0x11665b985a28827 0x6d620e81b51159 0x97a20ec3c309b1 0x2c6213bc27702ca)) (q (w 0x5d44824467838a 0x11a648f88dc82eb 0x3442237c2070f21 0x351c443448f8526) (w 0x2bbc45444af949a 0x22a42c188da897f 0x144e2b18c0689cf 0x221a258c3030961)))) (q (q (q (w 0x21fa294c65f0cc6 0x23ca299c40f125e 0x233a2b9c8f70cb2 0x22ca2dec8d30cb2) (w 0x7a22f0c8a90cb6 0x236a2fbcd370cb6 0x34a40d086890cb6 0x23aa2fdc0470546)) (q (w 0x272a31fc8ef0cb2 0x4a443f4645885a 0x197444646498fd2 0x1e2a326ca47120a) (w 0x4a409686a700aa 0x1cec02a8ca28cef 0x31b233bc6770f5e 0x19de54b867700ae))) (q (q (w 0x32120bac1cb02e9 0x260a0e5c2150436 0x195445a421b81ee 0x138c363467b9152) (w 0x11a623488e28d47 0x12d64b884b511c5 0x217c43481310fb9 0x1b9609888e08d8f)) (q (w 0x1e5c0bc83a30d39 0x11c5a4469d910e 0x266408c89828de3 0x5360a688b28233) (w 0x1bfe459858311ed 0x1c5e45a858311f1 0xc4618889e91029 0x1cfe15789e917cd))))) (q (q (q (q (w 0x117a230c04708c1 0x11c22e445f808e 0x133e02384ce88bb 0xe0a231c04708c5) (w 0x11c1c24383808e 0xe060238380870b 0x2d1a1c3c047070d 0x11c3654745808e)) (q (w 0x1d2602389388d97 0x1a4a3a5c047102d 0x11c3c14693808e 0x1d460238b628e9b) (w 0x193a3a9c0470f0d 0x11c5b4464f808e 0x1db602389e28ec3 0x40a3bdc04717ad))) (q (q (w 0x11c0124103808e 0x6f602381bc804b 0x2faa1d2c0470749 0x11c34d4783808e) (w 0x1e1e02389428d37 0x1a923c7c0471989 0x11c3b946a5808e 0x201e0238d288ee7)) (q (w 0x24da23dc04708f5 0x11c4024815808e 0x205e0238b20900b 0x3082410c0471525) (w 0x11c2c74837808e 0x2ee02380ba8b1f 0x2da356c0470d59 0x11c07540b7808e)))) (q (q (q (w 0x20fe0238c3681d7 0x2f7a0ecc04703b1 0x11c0534865808e 0x126e023849a814f) (w 0x72006c0470019 0x11c2b5401d808e 0x15ae37e8752808f 0x16945bd83711765)) (q (w 0x195c4634371876a 0x5a434a486790f6 0x219e2f388668d2b 0x5ea456ccd71649) (w 0xa440a248cd8042 0x35fc0f548eb852a 0x1d643298822922b 0x203a148c2950522))) (q (q (w 0x15bc5f1480f8776 0x494079870e923f 0xbca493c05500ae 0x67c337814f04da) (w 0x77c0b081670332 0xb943648a0303c2 0x15c02a870e829f 0x4e449387a88cdf)) (q (w 0x3142495c1310fe6 0x295c4fc891b06b2 0x24c605c88c2925f 0x24ae09b87cf1256) (w 0x24ce3a9899b099d 0x1ea409a89310f9d 0x2c4387493780aa 0x19bc3d44939816a)))))) (q (q (q (q (q (w 0x24dc49c87cf026a 0x24dc06188c2926f 0xa4c1478d3e926f 0x252e49b81249287) (w 0x253606f891300fd 0x106c32a847d1265 0x11f616b80e51206 0x162c23e82d31285)) (q (w 0x71c41e88b1165e 0x295c03380690032 0x249c387887111a2 0x10407980f701f2) (w 0x7845c3855e88fb 0x2ea41f9839918b2 0x280c3b8833f068a 0x2ec40a836b1336))) (q (q (w 0x30437881bd10b2 0x240400687530d26 0xb542228903149e 0x227c47281bb0422) (w 0x20f42c584c11036 0x115a19fc47f038e 0x1a6407088fb0836 0x71c23f833f1286)) (q (w 0x41c43888d114ae 0x19bc4588105011e 0x4bc3d4805d00be 0x252c074847d0fe6) (w 0xcfe49b892b1112 0x4ac3d489270fe5 0x24dc19f87cf026a 0x358457188c2867f)))) (q (q (q (w 0xcfc46f836b9786 0x157e0f388c288fb 0x19be19f88df09ae 0xb4c167846f1a7d) (w 0xcbc0368c7e88df 0xddc637870e924f 0x2b8c213806100ce 0xcfc46f846f124e)) (q (w 0x19bc489858d08fa 0x21642c78762924f 0x3dc07c800d14ae 0xddc4808bbf0cb2) (w 0x237c5718427085e 0x7ec3378913067e 0x11f43d48927107a 0x13e4461466f9186))) (q (q (w 0xcfc46f866f11f6 0x249e10c81f48cdf 0xcfc46f855f0cdd 0x19be0cb85488abf) (w 0x7ec1c181df067a 0x24ae458857d0f52 0x13b468285f11185 0x24ce25489030ca6)) (q (w 0x240449981ff0e45 0x23d4495802508de 0x280c39e8771114e 0x1d4c34980c10dd2) (w 0x11dc3d4881b113e 0x2614190849708a2 0x237c25489030ca6 0x11be458857d067e))))) (q (q (q (q (w 0xa74391c5e90019 0x194c23781c710e2 0x240c33f83b111f6 0x12a44c2821f0726) (w 0x11f42af84d509b2 0x21c2237c33f11be 0x17fa23ec1c7053a 0x1dc445388f50bca)) (q (w 0x15f42f4847d0182 0x163433f83bd1162 0x124415484770c4e 0x49c3d48be509aa) (w 0x237c3e7846f0fe6 0x9dc385455f867e 0x180c2c880d1084a 0x227c4768d05016e))) (q (q (w 0x9e4313858d1036 0x1cf434986b31202 0x2a6a05bc0c10ebe 0x11f405b827789ea) (w 0xaa42af800d10b2 0x22c42be84d50922 0x49c3d48be50726 0x237c3e7846f0fe6)) (q (w 0x109c46140b7867e 0x237c5f280b70553 0x1fcc09387a9067e 0x273a05bc7cf08de) (w 0x124c19b80530716 0x114415f89df00aa 0x1fcc09387a913f2 0x135c26c846f0f9e)))) (q (q (q (w 0xb8a19bc33f11be 0x1d243b885170a2a 0x11f413c80c10936 0x227c480800d10b2) (w 0x230a171c57d1036 0x11dc19b82e3085e 0x2dc26c84d70836 0x1f3c19f88df0c4e)) (q (w 0x191446140b79162 0xcfc46f84d909ae 0x128415484d485c7 0xcfc46f82e317ca) (w 0x11bc3f981270f52 0x2de05b89030f9e 0x194c48082ab1205 0xaa619f88df0cb2))) (q (q (w 0x1ea4154805f016d 0x1f3c23787f3024e 0x34fc0e68034816f 0x8ac38e84d9124e) (w 0x2dc47d821d078e 0x11bc3f981270f52 0x2de19f88df0f9e 0x2ec5018ba903c1)) (q (w 0x22c42c58693102a 0x372154c89f11ca 0x1a401980631272 0x273c43880ed0552) (w 0x250c69f883d04aa 0x8741098219041a 0x216423e85a503da 0x11444818651001a))))))) (q (q (q (q (q (q (w 0x24041bc87f311a2 0x2d544c28b251396 0x1c1426c84d70886 0xaae05b833f11be) (w 0xb8e07080b50ce9 0x2ec35981d304bd 0x20f42c582a90d26 0x22c4055893900c2)) (q (w 0xcdc03c80de866f 0xafc328887101da 0x9ac14b89431202 0x2cac42c847d05c6) (w 0x2344228890300ee 0x124425084090fe6 0xed421d84d5130a 0x1c1415583c713de))) (q (q (w 0xaae05b833f11be 0x18bc1f987f90935 0x92c241845f0836 0x206c44f88d119a6) (w 0x1fcc135833f11be 0x1dc43a986fd1206 0xa5c48086590182 0x2dc14282ab11f6)) (q (w 0x20f40ff82a88497 0x1c3c00980670282 0xe0c01e824b191e 0x205405d86e9044a) (w 0x22c4674857d0ea6 0x2164142889f11ca 0xa5c48086590512 0x3a415588fb016e)))) (q (q (q (w 0xe4c3d481250082 0x1c3c5aa8c28807b 0x1e401e80690756 0x49402081bb016e) (w 0x21c4169833f11be 0xb540ab89cf13f2 0x2054112824a807b 0x240432c828910b2)) (q (w 0xaac47d80b7052e 0x9403688b083ff 0x2c940ff857f0afa 0x237c5d1897f09ae) (w 0xa1415588fb067e 0x10244a641ff816e 0x1e401e8d8517ca 0xb5443889f903fe))) (q (q (w 0xb4c0e489cf039a 0xcfc46f8157016e 0x37a01ec12501d2 0x28a20ffc4d514ce) (w 0x442112c57f0afa 0xafc438411185aa 0x20f40b381610282 0x1a4c359825f00c2)) (q (w 0xdc11281110d96 0xf405580b91272 0xa5c42c89010cb2 0x239413582850512) (w 0xaac47d80b7113e 0x20d201bcb310376 0x24c405b403d8212 0x2cac03c84ac8223))))) (q (q (q (q (w 0x1a02112c4d509b2 0x95406e824b8032 0x298406e425f9a7e 0x10ec12f8159031a) (w 0x44409282250882 0x237c01b894305ee 0x152201bc0b7067e 0x10743d440b786ea)) (q (w 0x272c3f98441025a 0x222419f88df0952 0x1dc40fe4111806e 0x71c34980c10d92) (w 0x88c01e41fd8cae 0x9d441086cb11ea 0x2ac49c885908fa 0x21c407b8125193a))) (q (q (w 0x206c44f88e503fa 0xc84481865708ee 0x804088849708a2 0x1fcc4c2870511f6) (w 0x222419f88df025a 0x22c42be8abb006e 0x23ec4bf83930762 0x4b43f989850e0a)) (q (w 0xdc444833f11be 0x89602a81fd8f52 0xbcc0f0826910b1 0x1a4c3648a03029e) (w 0x25844388a5703f2 0x41404d8107107a 0x1c3c092805d0102 0x23942be82251272)))) (q (q (q (w 0x15c32b881b113e 0x2224088890303fa 0x17c458414f806e 0x2b1a0a7c1fd029e) (w 0x1c1413a88590be6 0x110c4808b5506f2 0x53c47d83c709b2 0xdc444833f11be)) (q (w 0x248c303422583fa 0xb9c17986c51242 0x16940f6820f107a 0x2d544808379044a) (w 0xf1c26c841b0886 0x195c0fe814f11f6 0xcfc46f81111206 0x1d42088c0371112))) (q (q (w 0x361446f414f9412 0x2fe20fec111067e 0x1ea409687f306ee 0x44426a8b5503fa) (w 0xdc444833f11be 0x44419f88df09ae 0x257c49588f4844b 0x16ec32789d70dce)) (q (w 0xdd41d5865d11f6 0x110c5aa89010776 0x237c26b84d50726 0x3e452b8111067e) (w 0x7dc07b8871038e 0x3d43878067107a 0x4b43f9822501e6 0xdc44481fd0f52)))))) (q (q (q (q (q (w 0x1ea41b587f28223 0x4443e781330252 0xcfc46f80371112 0x295c1668450806f) (w 0x6843b041018202 0x10642f8831c8223 0x8962f4801c83fb 0x118a12fc10d08e5)) (q (w 0xe0a134c5b917ee 0x17d414e42858dc2 0x31c06189b28553 0x217c154887a8557) (w 0x148459c42a9838e 0xc0c18383bb15d6 0xcfe11c8b64866f 0xdae0e481cd00fd))) (q (q (w 0xe2e31e863b0e9d 0x15821f9c47915f1 0x7940e144418baa 0x117e1b7835a8387) (w 0x34da237c8670c99 0x21fa23ccc970cc6 0x11f629488dd0cc2 0x11bc16382cb08f1)) (q (w 0x144c0e185448a2f 0xc4c5ad8563067e 0x125425084a51396 0x12bc1da8b9f0972) (w 0x13a42f885e714a6 0x149428b41c388de 0x236433188828a27 0x21ec33088c08a2f)))) (q (q (q (w 0x236c33188848a53 0x175646681ea8abf 0x169a303c1c30ccd 0x2f72326c5250316) (w 0x2d4c2d3856d0a46 0x11e232bc08b0b4a 0x1976237891f049e 0x2112330c9810c0d)) (q (w 0x11e233ac84f0cc6 0x19fe2378b17123e 0x198423e89c108dd 0x149432686108cc3) (w 0x237c33188888d03 0x12bc21f847c8d8b 0x125419784d6887f 0x1972370c66108de))) (q (q (w 0x30e2326ca530c9a 0x1794036802507e6 0x157c31b85e90bc6 0x190419e86e114a6) (w 0x153453881ed0386 0xc1421f83350b42 0xca41978b4308de 0x10fc5e4840b0cc2)) (q (w 0x198423783050652 0x294c1da86da87e7 0xc2221fc3f308de 0xed421c8b7b101e) (w 0x19841f9843f0cce 0x11f20e1c46f0386 0x11f421c877d13d6 0x198423781c3095e))))) (q (q (q (q (w 0xed45d141c387e6 0x181c3308439095e 0x181c1f989ea887f 0x70c3038cf7087e) (w 0x199a0e1c66107e6 0x19fc1f9c56d0866 0x70c23e84e108de 0x55221fc4d714a6)) (q (w 0x103402283e100b6 0x179c1848b7b0cae 0x10fc30885230b36 0x2f432682550bca) (w 0x19fc2b7856d08f2 0x135c529847d09c2 0x11f205ec46f0386 0x10360e183b9076e))) (q (q (w 0x11bc20a863718e1 0x11ba21fc47d14a6 0x6cc4e346078c6e 0x1141b78b0d06be) (w 0x31c41638b7b0bc6 0x83c23c85e50c0e 0x11bc21f8657042a 0x11f4270840d017a)) (q (w 0x294c2f38a530386 0x856524887a8387 0x12544e5840b133d 0x11bc20680bd0386) (w 0x2f43be84ae817b 0x2f6206846f0386 0x22a20e1c6fd0979 0x103605e88790cc6)))) (q (q (q (w 0xbf4368839d0f41 0x12f423183f10992 0x11e412085d3054a 0x1cd410782050d9e) (w 0x6740d08561004a 0x2c741928a051a0e 0x1c7c38c86e90dfa 0x190431e863b09fa)) (q (w 0x294c2fc846f0c4e 0x10341a2847d0b1a 0x118a107c4f109be 0x1cdc332876f07aa) (w 0x6940ce85610e66 0x1bf458e8d07027e 0xa961a2871f0e32 0x18ec1ea823104d1))) (q (q (w 0x6940ce84408463 0x1cc433e89ac833b 0x18ec118819d1a0e 0x9a61a286270c7a) (w 0x1cb454483f70b65 0x286c68383d30e56 0x3c40778665033a 0xc3c152891104d2)) (q (w 0x13c410782f9061a 0x11bc313863d0c76 0x137c206847d0b1a 0x9141fb838a833b) (w 0x14dc3958a8908aa 0x2202107c63d0c76 0x26b2122c8d70cc6 0x8c2078c0f1034a)))))))) (q (q (q (q (q (q (w 0x83c22e40ef81de 0x1d6c36b83d308c6 0xc3407880ef0006 0x244427f84fd002e) (w 0x19f438d86fd121e 0x14dc398872b0e5e 0x16842848525033a 0x10cc1b0856d0b4a)) (q (w 0x18f431d84df0cce 0x17e423e846f0c4e 0x10341a2824514a6 0xc2f186c48007) (w 0x1682001ca531352 0x11bc529847d07e6 0x10544a086f8802f 0x3bc19a801681df))) (q (q (w 0x2f4237855f0006 0xe28b847d14a6 0x11bc001860d12e9 0x1682001c47d14a6) (w 0xfcc23e8a530a26 0x294c2378003134a 0xe52985e508fa 0x244c2ce860b0c71)) (q (w 0xc529847d08de 0x20c2148666802f 0x3be001847d14a6 0x19f412f8c671349) (w 0x170426f85b30eaa 0x18e42af83d101d2 0x18ec60b846d1716 0x1b141e58375183a)))) (q (q (q (w 0x11bc23e80bd0bc6 0x20e429e40f194a6 0x137c1a281a10706 0x18ec4d28b3d0abe) (w 0x103423e846f0c7a 0x17d433a419d83a2 0x4fc0cd81c1044e 0xc9429e85370b6a)) (q (w 0xd141c186e3163a 0x5f465d855f09be 0x18e423c85c10c1e 0x199c0ce82c70596) (w 0x145c58680f11352 0xd841ba86c50a3a 0x5c07783cb0bc6 0x11bc313863d0c76))) (q (q (w 0x11f42c68a53017a 0xcbc4898393081a 0x336c23c40178006 0x294c23782050412) (w 0x183c4b540f188fa 0xf2c1ba80f10b46 0xcbc00b802501de 0x294c23e80031226)) (q (w 0xe05e846f0c82 0x85200bcae30429 0x2f600184270872 0x2f605e89ef0005) (w 0x135a062c4e30189 0x5c00140ef894a 0x5c2528684802f 0x11ba00bc00308de))))) (q (q (q (q (w 0xc00b80bd0efa 0xc05e84d6802f 0x2f43228214817b 0x11bc00b85ab0aa6) (w 0x2f9426b40178006 0x12bc2178528817b 0x1352001c003002e 0x179c29440178952)) (q (w 0x10743eb40f1895e 0x6764cf87d68337 0x3c4001846f14a6 0x11bc0ce8666834b) (w 0x6942f380f10006 0x2c0258b588007 0xc142f383ea8097 0x21401d816281e3))) (q (q (w 0x2161858b268077 0x18420b1c3930705 0x163c42141a599b2 0x7520e0c90910d6) (w 0xd7c4e38567058e 0x18e4022836f123e 0x1494304859b16f6 0x179c32b8af50a46)) (q (w 0x8561278610841f 0x1c92118c5db041e 0x916036805f154a 0x15bc50c86330d01) (w 0x83c2d082310bce 0x7dc2c7420f8bca 0x1d744ff80110c36 0xc38787011366)))) (q (q (q (w 0x149412285a68463 0x17c0128231001e 0x28c4036806300d2 0x158c2f285e90bc6) (w 0xc2420a8682848b 0x9a4291821484d3 0x179c107834b02aa 0x1a412285db0bca)) (q (w 0x31c45f8424580c6 0x9a42b7824484d3 0x17942f3820f0696 0x149465f8610841f) (w 0x34dc2558d38848b 0x1bec034868684d3 0x21fa152c3b30772 0x954152830d985e))) (q (q (w 0xecc134824f05b2 0x18d412283b9076a 0x1b4c18642458c6e 0xed412282db04d3) (w 0xa6429942458772 0xed40348231001e 0x15bc2f181a5049e 0xee42f485d90c72)) (q (w 0x920d2c063048a 0x17644834231945e 0x9140368231034a 0x6962f2820f0bd2) (w 0x83e2a1836d1729 0x8c62da8a890e99 0x6960d285f9160d 0x1652122c7430c9d)))))) (q (q (q (q (q (w 0x1c2445e42998402 0xf40d8858f0682 0x2d4463898b0c2e 0x32740928987059a) (w 0x359c07b8a25105e 0x4b409987e50f82 0xc19e8345117e 0x212a152c1d510f6)) (q (w 0x28ec45e81690bde 0x230c30e864e861b 0x7842ca854d061a 0x1b9c0cb8a030e7a) (w 0xe0c35286eb1482 0x1692186c57d0746 0x2ac417b432f8772 0x229a1a5c1af041a))) (q (q (w 0x2a6a0a7c653029e 0x1fe428585cf142e 0x165c1078af5118a 0x3043a187710b2a) (w 0xe4c448880b0c9e 0x22dc30b88a50afa 0x1094075435f9182 0x18c431788bd0e16)) (q (w 0x30446187710bd6 0xa543e088c508f6 0x2864135817d0526 0xd7c0f6871d05ee) (w 0x15f430b814f117e 0x22942bb88b7118e 0xafc59289cb07de 0x202c1e18be5076e)))) (q (q (q (w 0x23041b984771122 0x1b7428588c4829f 0xbdc50c862f052a 0xa5646386530e3a) (w 0x21ea1afc35308e9 0xe2e15e82c51b2e 0xa2c46286510039 0x7cc10e88c705ee)) (q (w 0x136200ec1d5002a 0x22e41e3822b124e 0x1f9414987c10256 0x1c7417b82c11432) (w 0xa2e00e821d057e 0x21ec09b8d9f1171 0x28944c5439d8516 0x741f9c05700aa))) (q (q (w 0xe761ce83f78f82 0x741ce82c50119 0x2361f987c0803b 0xfda162c8b9026e) (w 0x21ec00e87e50252 0x2a54006401d8516 0xa2e12c88c70ca6 0x74460801503e6)) (q (w 0x7ca1cec9e503e7 0x1dc414a43f3857a 0x120c30b80c10936 0x1354561841b116e) (w 0x262c03f8099029e 0x15c41780530b76 0x49402e805500be 0x644135839d053a))))) (q (q (q (w 0x7446088c50cb2 0x1e4458882c3118e 0xb043f2812b1172 0x85c17b82930f82) (w 0x7cc15f83f31432 0x41402b898a8133 0x2660f980990212 0x21ec0ea81290119)) (q (w 0x1d144bd408d8132 0xb3435188c702d2 0x212c41782e70836 0x2bc40fc88c509c6) (w 0x358441785bb18a6 0x15402f8c7b1786 0x74460805d1ac6 0x26443d81d50006))) (q (q (w 0x21ec162808d0fca 0x5200ec09903aa 0x262c0208c9d0582 0x21ec09787e51aa6) (w 0x22e4574879d0272 0x45c500408d803a 0x49407b8019002a 0x21ec3f2808d016a)) (w 0x22e409c812f15d2 0x52046c01d0f3a 0x6407b81d514be 0x26604680b5024a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1572993),(4,98967590600839),(6,136352395354240),(7,98967590600851),(8,657604719695413264),(10,14362820790),(11,139103322177693),(14,1753233),(18,11677450286),(20,828755250638954631),(23,954875282531164297),(26,68009751991583457846370444),(27,1982578),(29,156547004622504095305528774521976065941531),(30,129205167079563),(35,21270122686145945190466385291262689327),(37,73147502307052189104947339),(57,139103322202320),(59,1085491218207924377),(60,14027128969),(65,132505379938449),(66,1044962122310148135),(67,1414189110826254383),(69,1139543212648169648),(70,1835222),(76,117658281517191),(83,1085473625350701102),(84,65289816381322892860866696),(86,136904298954956),(87,37783101309046414865981457),(89,968367938397724810),(91,1058460825156141226),(93,4722915982501283708954),(94,123709823811729),(95,114852565094406983399596124),(96,1860057023036375102),(98,1116998272919207993),(117,316949526759176625790363615288),(119,139103322112205),(120,1121529362283831442),(125,963873135131844742),(126,707150362641645626),(127,810742502202146832),(128,8929282598544671334523),(129,1860057022566613051),(136,316949526353321210379183185946),(140,8154429265010962407560),(142,14832279698),(160,2028404386284037923462673126735878),(161,29922832695026112912244742),(162,810744701695393960),(163,94018043199622),(164,106115154387089),(165,124804368777350),(166,9298276038911934242894),(168,92918531571846),(169,95117554827398),(170,99515601338502),(174,76473450479738995181469900),(177,1504317181889470538),(181,8855274904080005603375),(182,121510599155912),(183,74962293209700666021634215),(185,102266930913415),(186,138555110064257),(187,9298140883638609731611),(188,1080969473349263407),(189,1035927981128999046),(191,777497073694674787718605955098),(192,927841586245976111),(194,131956832059503),(205,139103322177681),(206,139104395993304),(209,13872496542762679066649),(210,9335174030109896605774),(211,247605539200129040543652315146),(212,1058442681200779430),(213,1139539913509134509),(214,14429921343),(217,837765199746654346),(218,131957100494959),(219,8744810635517526139046),(220,1053944579064422538),(222,316945898911707530491018469405),(224,6125867125761287662362829290602543),(225,15827788350986566361114),(227,516155),(229,8892168412026620747834),(234,14362869946),(235,1116971880478384153),(236,5111781311527983705351632295034942),(243,1013431426757615773),(244,1116991675178483832),(247,487302628425351566927432808165945480118343),(250,1085489020795486384),(254,65289927305010855409795206),(255,68010047157495888950247560),(263,8707921672962785812686),(266,1121530463204868277),(269,118210050629785),(271,1085491220087242909),(272,1080963428250927248),(274,138551418609792),(277,132506252443793),(280,316949526574718196101484625970),(281,11289920813158069854226),(284,1085495617529675945),(285,1089973376620331187),(286,1089971177462849682),(287,10537320587),(290,1661898639432073278),(291,511836190030376160359003292279129674022967),(292,1135043461780562040),(293,109963042422921),(297,1008919579114733646),(302,109411771653779054783848495),(303,120960977551547),(305,8855473062466562695215),(306,8929215044004330766538),(308,123158188490896),(315,1892466),(318,517249969382001811664715306640063750012962),(321,1116998823010697336),(322,1661888741008597066),(325,1135024766795047025),(326,783712107270774830),(328,76171514195240371220742273),(332,911162558709727166455712587793),(334,12550848575),(336,1116994424628682904),(338,64684615308977967148171281),(340,12885426239),(341,968379483135492160),(342,1414197357163462698),(343,1414197357163462682),(344,1414197357163397146),(345,11585104749883086422042),(368,8929282601297611768013),(369,68010047175517434285293712),(372,309521584070648513799190470694),(373,1094495670428688586),(376,123708548259985),(384,132506252443860),(390,319900984350997633377441933129020325879825),(392,37783396492986988307562525),(394,8486335539904828006573),(396,981870486714064921),(399,1049465170840576134),(402,3416435),(405,3394610777814538207261),(407,1085497266461343889),(411,76473708761182573151494313),(412,72846488431829688402452620),(413,32342160285471893740666909),(415,76473450479738445022986409),(416,133053122240658),(417,128657558978707),(419,57491443542417847953778846112267059206),(420,8929066404872709161106),(421,1085496715766096047),(422,8670983143871089344719),(424,8302021236950171861131),(426,120960977592459),(427,5111781311225973615914001228234959),(430,8634067138824709456076),(431,1058466323049865370),(434,1058460275534569670),(435,132505379938511),(437,114360820310152),(440,4888640139939974774716667598012592),(448,12322920481182758551622),(449,1504262754050629706),(450,1504262754050629702),(451,1504262753983479878),(452,9335169527060629250201),(453,117660295012369),(458,1053958323832209555),(460,12987052816778924777545),(466,12765561280206010277917),(468,1085494517682217105),(491,138554707361915),(492,481917598943272986),(495,118209513709706),(499,1135030266232520905),(500,995415378779332754),(506,136905372786861),(513,1053965467771551809),(517,9335137988668561154249),(519,123155504037953),(520,316949526353303197630276689962),(521,9150670554528803823816),(522,139103053766856),(526,123709555286161),(527,16711942240),(533,119311441690777),(542,136903761952921),(546,136902151110809),(548,623996740321928747607938793624),(551,1080977169931051089),(552,138554707230843),(553,8892375600151817486536),(555,36876406899306595483246654),(556,1085497265521819817),(557,76171255823703907029196923),(559,995415378242396298),(560,12765696388745191309338),(563,12483674283),(564,9298240005718076661856),(565,126457662529583),(573,4612231017211601059902),(579,990912328974688403),(580,122408351372412926619615298),(582,837748703783444496),(583,106114617516185),(588,1139544312226996437),(597,139103053611165),(598,995414277253963912),(600,1008927827197239452),(601,1135030266232520860),(602,138554573062273),(604,1085491220020134095),(605,3947882487389689864230),(606,12765628834750780792858),(607,1008919579114831950),(609,123709286916303),(614,1139543212648243404),(615,12987084341976316444752),(627,1053965471932342368),(628,1859799),(629,16242262243),(630,111225898279992691517685777),(635,1117015867454570701),(636,132506252443863),(642,1049465718582927530),(648,819741454247182390),(652,65289816507438526236926088),(653,1085495067438309552),(655,9298244509318174744777),(665,123158188458128),(672,123709018439833),(680,153825742750172195952898288667683769876514),(681,2039922),(682,102266796662930),(683,114852675792889672658411565),(684,1085497268072095913),(685,128658297176175),(691,98967590625448),(692,133056612221051),(693,1562819447629922366),(697,1117024664687747178),(711,4722915978652724625455),(726,886402246914341514360197537830),(728,940873120095352197866945404979),(731,1085466478256726161),(733,131955220668463),(734,1117024663614005338),(735,76472158959926164293804079),(740,12013748371),(741,1008911881324986431),(744,9298140881440928964701),(746,8486322025807343861928),(750,9335169527061367455956),(752,1117015866715676750),(763,9150593965844059193473),(765,74962034901235487602073643),(767,73148720008360226878767308),(799,1117024664419311718),(802,1139534415615697111),(804,1008911880117026841),(807,1909596618937450558),(818,14351864145614343323654),(820,13892730926),(821,15503982688),(822,3088755),(823,129758144315435),(824,14315123789751604543522),(825,138553096355963),(827,968376734692081729),(828,1693423836756484184),(829,1135030265225158734),(830,3547451),(834,9335169527061703000269),(836,9150639005139001606187),(837,500916415749506919409726149589796422803490),(839,3350817),(840,7969934776287353798793),(841,1945625415956414526),(842,33249260316406956922585110),(843,1089994267609227360),(844,132504104665233),(845,316949526574718196101484789822),(846,326702976636983691730984230891915558903846),(850,24181431311156690110767146),(851,684627416971264024),(852,3186995),(853,12953518129),(854,4722884457303892221978),(855,981870490875461722),(857,3547447),(858,113643749955255696299327544),(859,2744635),(862,3416379),(863,76473708765686172778922184),(864,80273610948675),(867,1008911882130784314),(868,3547457),(869,316949526353118546747019640854),(870,2028448957264014187361744988487686),(874,995412625906122888),(875,15052993570294320398402),(876,2941243),(879,1053965470590263392),(882,1117015860943790109),(883,3481935),(884,3514703),(886,8560226104488653357120),(887,9298240006267967611082),(888,316949526353253673979106279450),(889,8006828266634064593036),(890,8265069165717538734161),(891,3416411),(893,85772108693601),(894,3514715),(895,1117021364273741935),(896,1035908187906162790),(898,132506252288153),(899,1058448728716075162),(900,1094503917571096746),(901,2535600817311215543840439949131810),(902,1035911486843437153),(904,1080944184179867760),(905,819740900598489142),(906,810742502202245148),(907,1135035762783256687),(909,3449191),(910,12953493680),(913,12953510016),(915,14698373270),(916,2973999),(924,139099496489018),(925,702641815480746012),(927,309521886523473345290963402778),(929,3481969),(930,37783396492997435614281784),(931,124806650757288),(932,316949526759190140437536423992),(933,37783433413510480809263166),(934,1891582220427968574),(936,1873567821918486590),(937,1927611017446932542),(939,1116972981198831736),(940,1080962878159519856),(942,1053922586415644778),(945,14429339750),(946,14429905050),(948,1135039612953886896),(950,7708172398800220013494626989596701),(953,316950433490448339558178979902),(954,114363102478407),(955,864759302471499804),(957,15790989451076980924478),(959,3383667),(960,11437787504121773080598),(961,4612194984016132833342),(962,136904298914000),(963,36876702132791713634910270),(964,123709823819987),(967,827014676003959753419099078710),(968,136902151110825),(985,139102583791784),(1004,6789199049178161004692),(1020,2535600816102142132265419658395682),(1021,7969961830873688096915),(1023,1080959577744744497),(1025,136904298856605),(1026,37783101309046415067316241),(1027,12483674158),(1028,36874414466278706613895194),(1030,118207634554904),(1032,1414193508872806426),(1033,864770299802419225),(1034,4722915982501283774490),(1035,576519580135342127),(1036,98968060395688),(1038,2454431560583041301546289728946210),(1040,4612194984014522073136),(1041,1135006073687965820),(1048,76473487328187847724949713),(1051,316949526353118542348436193318),(1053,117660630564927),(1055,2596457951153752811172501603975230),(1056,15101296729),(1074,12322920490528607387665),(1107,1711436585461702748),(1110,1121528813467705563),(1117,886399828804411835974293053487),(1141,9187347845152077373612),(1155,1139544862318485724),(1157,14698127510),(1158,9298240006267967332527),(1161,14832836817),(1162,8597218666330316988586),(1163,131956831797359),(1164,3383655),(1165,133056611958907),(1166,9150621011627119288416),(1168,3449209),(1170,837769594638655542),(1172,842258351731556380),(1174,869297544299405459),(1175,1089973374942273659),(1178,4612194984015327526960),(1181,8633945489401927565418),(1182,1035907085978312769),(1183,3481959),(1186,1058466873409683663),(1187,15033319520),(1188,119311240405195),(1190,547222695745580433061920735368),(1192,747749032988717620942231429162),(1193,37783101309046964621803567),(1194,8855419025868775497821),(1195,69518621698681124309262435),(1196,128657491705979),(1197,102266795728959),(1198,7626800101776549144912080545464376),(1201,932354533937168400),(1202,1094477525801844870),(1203,11437526296992653131814),(1204,1117021365079072888),(1209,8154325639884241059904),(1210,1139543212648366288),(1211,123709823869082),(1212,86319984803898),(1214,9187491964736656015496),(1215,123709018415257),(1216,132506252411087),(1217,14429667481),(1218,123709890822301),(1219,10336018486),(1220,1085495067035623600),(1221,117657543196806),(1223,1013428123927216264),(1224,9150287705671201398812),(1226,71032730812578761746538634),(1227,1139534415212961996),(1228,968384431072116872),(1229,3514721),(1230,132504104657065),(1231,132506252411081),(1232,3449143),(1233,8670811988390866796691),(1235,1013429227197423769),(1237,981864992377716826),(1239,309521584070549420860808339482),(1240,1134987379708313724),(1241,864771402066083904),(1242,1008886590141939808),(1243,837749804301860922),(1244,1135009372759793820),(1245,9298028310144627409052),(1246,62266800973118305089495094),(1248,139103322177743),(1249,1040449725382910154),(1251,1139543212648317098),(1252,139103322103961),(1253,139103322218696),(1254,8855491099955487432747),(1256,123709823746201),(1259,3481903),(1260,1094495120404332698),(1261,102816485294234),(1270,132506721984685),(1271,132506252378321),(1272,12215238719),(1273,139104060407925),(1274,76473450479738993033724076),(1275,1135030815786868892),(1276,138554706968699),(1277,626472622208433566263493066932),(1279,819735405792378934),(1281,3547439),(1283,108203104102101054196080678),(1285,1089999765570019392),(1286,963876435008110638),(1287,8301854572422441320502),(1288,981890284366291008),(1289,120410953179289),(1290,869296443176206390),(1292,117659825176744),(1294,8265010638717283434592),(1295,5756041755717075517537),(1296,1139531116342124698),(1297,10336018579),(1298,12550611091),(1299,105562914799680),(1301,102814740168794),(1302,1058448728581857446),(1305,623994626140594960057253593254),(1307,133053390217307),(1308,1058470170803527855),(1309,1094504467595583658),(1310,83570467921944),(1311,14698602643),(1313,138552827453561),(1314,138555109851265),(1317,9298172437973059895374),(1319,138555109933185),(1320,136355549806721),(1322,1117015865105063990),(1323,133055538217083),(1324,8301989710653403234502),(1325,37783212016548399215534128),(1326,100063007858742),(1327,1013416031312617608),(1329,927847088032440384),(1330,981886983549706264),(1331,121508115734677),(1332,126458200178799),(1333,927821796849270862),(1334,1117019166458519654),(1335,9150670557827942449320),(1336,132505715417264),(1337,131957100232815),(1338,1053965469784858720),(1339,1135030266030686301),(1340,792729753094414482),(1341,1135039063399211180),(1342,1008886590611701856),(1343,1089990966792642584),(1344,123153356161078),(1346,12214722614),(1347,55616786497414924738887814),(1348,3449203),(1349,9298244509318241452204),(1350,983142),(1351,76171219020309195453202601),(1352,8707908161061572706400),(1355,14429937811),(1356,16643981366),(1358,8634062630277010899082),(1359,986406528444915883),(1360,120409074057386),(1361,1085496717980852429),(1363,981890281547505754),(1365,91281020652839763314073638),(1366,14020520861914041892980),(1369,3121529),(1370,12550586515),(1372,981886985562972214),(1376,272365549059270748955935588390),(1378,626472621950201671078523887816),(1379,9150670557827942711496),(1380,819754099772031030),(1381,626472622171585121259710243024),(1382,15101264077),(1383,981883686357368922),(1384,2170465435547780508135207559380998),(1386,1080966725309087856),(1387,927837190817448070),(1388,111830250549877308759097394),(1389,477901379235328234814671306888),(1390,111830139837875022511693879),(1391,1261703),(1392,1008926723457204320),(1393,123709622509772),(1394,9335137998015349399721),(1395,1035942827086372998),(1397,8892389116998885998797),(1398,1116995522328051832),(1401,123708951339206),(1402,2040035),(1405,3481963),(1407,819750797277257782),(1409,1116972981668593784),(1410,14020592919508079820916),(1413,108202919603130169624551471),(1414,16242229475),(1418,95207409795660822098821162),(1419,139104060407989),(1420,102266259734699),(1421,3984978645767281827866),(1422,3416427),(1423,284758853980834193189330411567),(1425,927827295346630734),(1426,123709890977992),(1428,123709488234700),(1429,1013428676367556761),(1432,12953518253),(1433,15101296841),(1434,5387097863744825860121),(1435,1053968769527701568),(1438,9335137998015013798062),(1439,981886983818403975),(1440,1089973374069727248),(1441,1058466322915647686),(1442,123709823754385),(1445,38689574245281106435366974),(1446,1135037413930541228),(1447,1085497268139204777),(1448,1139539913509396685),(1450,123709622419609),(1451,9298244509318241820880),(1454,16443654365),(1455,106115221495953),(1456,9150670554525783662760),(1459,15200693646216638922860),(1462,114363102478471),(1463,120960977551507),(1464,12953452601),(1465,128106058088617),(1466,132505111371945),(1467,76473708761179823164465352),(1468,129758144053323),(1469,8486466158589753508040),(1471,13208413754460270772294),(1473,1085495068646342832),(1474,120411087610010),(1476,9298212957725321977899),(1478,614092012594657280801826586802),(1479,9335169527061367455961),(1480,842273196279382070),(1481,102266258841655),(1483,123315045737123898500644930),(1484,1139544312227045589),(1485,8670987648019868237962),(1486,132506990485703),(1488,114363101438023),(1489,15101239504),(1490,132506990280809),(1491,1139544861982859464),(1492,247607957310063223079140941863),(1493,1499256),(1494,76473708761179823231574216),(1495,123709555384477),(1496,623994928667413969166757707983),(1498,1139543211708735664),(1499,106114684625049),(1500,869294794916208694),(1502,120956816359563),(1503,8117522241875204046988),(1504,128453091209501157257248785),(1505,123708816728209),(1506,1089973374606598168),(1507,1049465169229701254),(1508,1085484072322023622),(1509,1020120927506570785450281861200),(1510,136904298856652),(1511,136904298954905),(1512,614091105937163543278098448591),(1513,1040428282691272873),(1516,12952477745),(1517,1053944577587634200),(1520,869297544634892342),(1521,132506990543021),(1522,123709286916241),(1523,1711436585998639196),(1524,981886983012835344),(1529,819717261098623030),(1530,66498447057536491931697290),(1533,8080642281020952273050),(1534,9298244509318174482601),(1535,864793943195304033),(1536,8486479672687237652682),(1537,132505110683753),(1538,1085497266998477000),(1540,869296444452053046),(1541,1058466323519676623),(1542,1094504467595583690),(1543,8670987639222433071242),(1544,1139531116342476954),(1545,4505254168279410255556399132841752717999538210),(1546,1103511116020621519),(1547,1085496717980950733),(1548,109416530981314513498554410),(1549,9150670557827942441133),(1553,8265109701964690702432),(1558,8634085135073625366571),(1561,73147133372170714242826386),(1562,133055269781627),(1565,1053941280395296874),(1566,5756041752418271895617),(1567,594281947880267333963476230187),(1568,69518621698681120282239015),(1570,129204025663563),(1571,8043618171438351753274),(1572,11437499272096421175334),(1574,1135039063265132714),(1575,837748702038147101),(1576,139102919409821),(1578,123709756219537),(1579,963870386017198219),(1581,8486511180284925698087),(1582,11437499272096421175318),(1583,1013431426220679325),(1585,981868841540862042),(1586,10067550355),(1590,85772108693569),(1593,129207784546474),(1594,864776896872185881),(1595,96768768655403),(1596,1058469622188712090),(1597,12550643862),(1598,1085496717980573866),(1599,614090803336724210853124178064),(1602,837768498281513018),(1603,6863008549519725232191),(1604,837769597994287167),(1605,8080511673882777952319),(1606,981886985562701887),(1607,14698094739),(1608,837755302262349882),(1609,133055739748507),(1610,309519165923762284773838815249),(1612,105564861513792),(1613,14429667463),(1614,12282183833),(1615,864793943195304000),(1618,16309026880),(1619,8670951612624236003466),(1620,101716571013289),(1621,1085491220087267537),(1622,132506252443801),(1623,1008891537675518010),(1624,981899631557959818),(1626,11745247248),(1627,837755296490397713),(1628,14429692051),(1629,1139543212648366256),(1630,8486335539904828006570),(1632,1053944579802652841),(1637,1008906383766847551),(1638,9298248963432396005392),(1640,111225640025577860217970735),(1641,9298172442927037055132),(1642,1139543212648267957),(1652,1080981022584717456),(1653,10200989720),(1654,9298212923638247186507),(1655,96768768655499),(1656,8892199938323725557814),(1657,7121262966551994310710),(1661,123709823836367),(1662,1013431426891849943),(1663,84122774093878),(1667,896305464738879200475201789994),(1670,8117540284313809715264),(1671,16107626608),(1675,8671010152272834715817),(1676,8080516174183870578843),(1679,100065759191064),(1681,927840490828922958),(1685,139104932995265),(1688,136905372475561),(1689,96768767647783),(1691,1008905284121591904),(1692,6641602578040793202785),(1694,1035926881885814886),(1696,9150620988537844391975),(1698,128656685785135),(1700,1013431426757107740),(1701,113261912113215),(1703,9335137998013805895825),(1704,123617129618052973334986786),(1705,10537345171),(1708,1085497267669303441),(1709,1085496716705767594),(1710,123709555335313),(1711,1013428677441200273),(1712,123709554925713),(1715,14362730561),(1717,117660697559197),(1719,96768768688167),(1722,16309207142),(1726,963885233048445062),(1729,136905372737756),(1730,123709823328401),(1731,4422095188154644224748008728879250),(1733,8670987648569691291822),(1735,76473450290565817780527273),(1736,15975375797879564525606),(1742,132506252345520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa205ac58f1ae9 0xe2c15f8a190526 0x21ec00c8a5f002a 0x1e7404c87e5025a) (w 0x2b7a04cc08d003a 0xa1c0b9414f81ee 0x1f940a780151ad6 0x1f04099812710f6)) (q (w 0x26600e879d0132 0xa2a0a7cce9177d 0x1f0409387e505ae 0x23400e879d14be) (w 0xbdc0c6899d1182 0x5d41124173850e 0x49c3e080770bd2 0x5cc6b587b30fca))) (q (q (w 0x1de046801d0f3a 0xd0445b86170169 0x201445f803d18f2 0x23040ba8063114a) (w 0x8642218b550212 0x2cac4c581ed141a 0x49c3e08a25176e 0xb0c3f28a19118e)) (q (w 0xa8c160838b057e 0x1dc4258015053a 0x264046801d0f3a 0x1c144c28cac802b) (w 0x35240698bbc80ef 0x22fc49a88c6816b 0x22dc152830d002e 0x2d426a8477092e)))) (q (q (q (w 0x7dc03b88c10746 0x18c417883b114a 0x359c64e81251316 0x1f043f280fb144a) (w 0x75443d8133025a 0x23404c80150006 0x1bca00ac01d0f3a 0x14842d3401d80ea)) (q (w 0x236011831a80eb 0x2d9a04ccafb0c9d 0x18542a786530182 0x34e04f823c816b) (w 0x3ee6c282f11395 0x271a0b9c47f08c1 0xc9c0464191835e 0x14840b880750a0e))) (q (q (w 0xe0c3748752811b 0x7ce2c4895083ab 0x215c42e8b731975 0xb5422c8ac8844b) (w 0x215c42e82d119e2 0xc42d86590ca2 0x2c6c6c78806850f 0xb5c3ed834501da)) (q (w 0xa2e2a688551086 0x21341ae878913dd 0x18dc16188490516 0x2b2411282870ada) (w 0x21741688cf105aa 0x216c32c865110ae 0x112a14ac00314aa 0x134c1fc8a7115c6))))) (q (q (q (q (w 0xa2c426835d052a 0x8945db82c31092 0xb4467882d51592 0x215c2b6800314aa) (w 0x217414386370cb2 0x2c6a145c85b0ca2 0xcf45c2882501d2 0x2dec1848371036e)) (q (w 0x29c457180750312 0xa2c25c83b50b4e 0xa1c2a6856d0c6e 0x33c4564822510aa) (w 0xb0c16882d51086 0x1964328885710ba 0x62642d800314aa 0x6de0e3829d1085))) (q (q (w 0x7840f18c3f02d5 0x222430e887c844b 0xae405d8842850f 0x214a145c0e9032e) (w 0xa5642d86590d6a 0xa961cd83970dad 0x141a162c5f10029 0x5ca186c5eb09d6)) (q (w 0xb4442e417381da 0x31142ca431b8ca6 0x1ba439e878f0706 0x215c18d87530182) (w 0x8344de82031592 0x2a140968845040e 0x1b442481ed03ca 0x213402e87930fb6)))) (q (q (q (w 0x27fc08281071572 0xc6e0db806700c2 0x17ac42e876d10b1 0x32a40a28cbd05aa) (w 0x19f417b871d0516 0x1a4c42286fd0ee2 0x6dc09687530182 0x1f6c036884914ba)) (q (w 0x2134421805d0f26 0x27fc08281071572 0xa2e18d806700c2 0xbdc2f2831511d5) (w 0x135a0c4c0030312 0x624145431583ea 0x30c00a41898636 0x19c03089ff024a))) (q (q (w 0x4820c4c1890517 0xc6e5fa84d706ee 0x62414580670a21 0xa2e2b185dc8313) (w 0x1eda1b8c5110249 0x170c3b9438b8256 0x2cc400143978c26 0xe762168ac48737)) (q (w 0x14f2133c2670575 0x10c400a40998132 0xfde1a0803c87e7 0x10360e786371699) (w 0x20cc0d08b15010d 0x17a454085d5045a 0x137c2c0861b0bf2 0x35bc012442591b2)))))) (q (q (q (q (q (w 0x26438d81a109fe 0x2374528891d0e9a 0x160426f842514de 0x10960e3861b11b2) (w 0x10a600182d5149d 0x190466587230b95 0x205c01d82b08867 0x57c0f588330342)) (q (w 0x247435e893f09fe 0x137c46e87510c9e 0x236453784250b02 0x6ec0ab84290cd6) (w 0x72446d88d7112a 0xee0e281cf038e 0x24fc25a8ba51175 0x21c00186bb05aa))) (q (q (w 0x8b44198a75102e 0x179454085d511b2 0x71401d85f90bd2 0x72446d8157039e) (w 0x142c0e78a908077 0x21e2c088bb0a12 0x29bc46e846919a1 0x7240ab81cf0596)) (q (w 0x3443f88d911c2 0x1d0c49f8087109e 0x238441984330c9e 0xec434841f0852) (w 0x236c46c85810392 0x346417481d8810f 0x99c0b788e31a1e 0x73c16482cb02be)))) (q (q (q (w 0x160404381eb0baa 0x23842d5815711b2 0x72401d8869083e 0x251c0e2866b11b6) (w 0xec30d89468077 0x9e43d5403b91b6 0x13340d240878f16 0x6965868b3c82df)) (q (w 0xd9c20a8c15120d 0xfc02941bb8766 0x2dbc0a841d980fe 0x2d0c1a983550046) (w 0x1b9c0b184d684cf 0xa16142859482c7 0x2c08783951539 0x33540e5808a821f))) (q (q (w 0x2e8c34b839f10de 0xe4c52b849f1236 0x21bc26684d28397 0x2d041d083a30d2e) (w 0x127c48d83090396 0x9920e5c39314ae 0xc1c1a78b5109d2 0x218c133873884cb)) (q (w 0x246c13283930396 0xf3a0e5ca57093e 0x3f45b684d500b6 0x30546058473120e) (w 0x127c132830906a6 0x2ebc5718c3480b7 0x99418489070792 0x295c48d805b093e))))) (q (q (q (q (w 0x3e423840fd946e 0xc2407e826787fa 0x295c24f891b04ca 0x22c0c7897481fb) (w 0xba607c8a568593 0xd3e01281f90509 0xcf45fa89b700b2 0x288423983ff07c2)) (q (w 0x191c31d854d05d2 0x25e452b849f0c86 0x1ce4164886f0c4e 0x16601b861f1236) (w 0x218c02c82670c71 0xc240e58a3700b6 0x187c07e891b04ca 0x16652b849f006e))) (q (q (w 0x177407883e51869 0x1641748a21060a 0x30d202dca57093e 0x80414240f18bce) (w 0x190c31d805d1682 0x2ccc34b839f069e 0xcf41a9886312f2 0x15342b1886f18a2)) (q (w 0xdc30f805900b6 0x18ec52b891b093e 0x16631386430c8e 0x16e09682cd0fcd) (w 0x295a07ec2cd0631 0x17220e5c4510586 0x16c3cf42658136 0x114452b89ab00aa)))) (q (q (q (w 0x72c14380370c3a 0x140348ca680b7 0x295c11a82b500b6 0x9941a0405b8ad2) (w 0x3dc3f3405b80b6 0x15c3cf8125025a 0x18746318ab51356 0xf40e58287006e)) (q (w 0x16e52b856900b6 0xa1c02d80fd14fd 0x18742288a570396 0x244c0fa405b806e) (w 0x72e102881881fb 0x1f3a118c4df0461 0x2b2133c7d30c26 0x2da056c9851786))) (q (q (w 0xb9c15440b786da 0x113c37a88dc850b 0xa361468832850f 0xbda15ac1af0a89) (w 0x189446442e78416 0x17ec32d886885d3 0x34ac33d43198d12 0x14fc18643418bc2)) (q (w 0x5c42908bd30a0e 0x1b46a5430d8ab2 0xa74413434f84b2 0x71c12c82ed069e) (w 0x209c0828668869f 0x3244174355838e 0x20b41aa8125104a 0x19043914355869e))))))) (q (q (q (q (q (q (w 0xd3c1aa81b7050a 0xd3e1a781b6850b 0x2292142c06d0509 0xa161a782850bea) (w 0xb543ac865903d1 0x5d40a4834f85a2 0xd5609387f48293 0x17d446086591755)) (q (w 0x49c3f843958e46 0xf8609387f68793 0x7a41fec6511045 0x84c4fb82cf083f) (w 0x30041ab81f502da 0x293c1da898109ae 0x17d42f485f30e46 0x293c00641f5872a))) (q (q (w 0xe544ce81f486af 0x109616885f683eb 0x34ac4ce842985aa 0x7d46958433801a) (w 0x102c4e54439872a 0xed44e0807309ae 0xe540fa84390817 0xb541688d2283eb)) (q (w 0xe560fa8395133a 0x3421cc6511165 0x7d41ca88b50bd2 0xe5610682f683eb) (w 0xa0e15e83fd0505 0x220c4448a0b0461 0x2fea118c003110a 0x8e45c143fd821a)))) (q (q (q (w 0xc141ed8c108473 0xb0c0948a0a887f 0xf5c48d82cd0fde 0x236a220c0370c36) (w 0x282c2b481310712 0xf5c16687ef0586 0x186c22087cb1236 0x4c45054389806e)) (q (w 0x246c16687ef0586 0x112e01b861b07ae 0x112c46d8495179d 0x1f2c1eb85690712) (w 0xe2601b861b0882 0x521ebc4650831 0x112e1c484418bda 0x113e3ae86151361))) (q (q (w 0x24a2228c30715d5 0xd0400144558212 0x5260a480028683 0xa22ec49d0d09) (w 0xbb40f942918522 0x5ce312817283e7 0x116a231c1c70975 0x1884683445b8c4e)) (q (w 0xcee241833a88cb 0xa12141c2c30505 0xed45e84469992a 0x11be30f873e88db) (w 0x104a208c5890821 0x12402544138606 0x11ce2c088ba8097 0x20fa0b7cd2b02dd))))) (q (q (q (q (w 0x196402344798ca6 0x11f605c81fc808f 0xfda046c2090119 0xaa411843f78016) (w 0x126e154869c8463 0x5d224ec2ed0181 0x184c56c42918522 0x11962c18464895f)) (q (w 0x3aa141c2830005 0xbb420840eb8cb2 0x12e62c486948823 0x2d21cbc651072d) (w 0x15e423c40b58af2 0x11e2bf804688f3 0x8c21cec42f0739 0x13444184231966e))) (q (q (w 0x126e2c5849a8977 0x2224ec9590939 0x1d72264c293051e 0x13460828a2b0c42) (w 0x2182270c06d0049 0x1d1a271c89b0c46 0x78a165c2cb058e 0x1fa2278c53b0e52)) (q (w 0x10cc1ab450781da 0x16a21abc00d14a2 0x17d452144338a4e 0x2eac1ab800d092a) (w 0x144c27c88c48a27 0x145e1ab800d02ea 0x194428984f9118d 0xd5c00681750a2e)))) (q (q (q (w 0x1eac32c87a68a2f 0xfe4266835c8a3b 0xd7603983010776 0x52467485ef13f5) (w 0x13541688b3306ba 0x340fa837f00e6 0x52628983570a2e 0x144e469865111a9)) (q (w 0x145e3d686510f55 0x47c1bd805500a5 0xf1c4ce822b006a 0x87417b828906ae) (w 0x7340e78338806b 0x87417b8289006a 0x169201ac357078e 0x21d2029c213039e))) (q (q (w 0x1f4208fc8730ca2 0xf843e941cd86aa 0x26ec14481cd0ca2 0x3401a851702b6) (w 0xd616982d5057e 0x3b40bb86510fe9 0x17d452241778a26 0x11dc0b141cd801a)) (q (w 0x684158832b0d76 0x18940768c3b068a 0x1c541618c8513ea 0x7341688acf0e8e) (w 0x7444ce814906ae 0x7d401a80a70b16 0x3416b841e814f 0xd44ce80a7059e)))))) (q (q (q (q (q (w 0x1fd432c87f0806b 0x21bc32c8872814f 0x19642fa88c48293 0x17a401a8d0f001a) (w 0xd62178014801b 0x23520b1c2790e91 0xd140ea41cd99da 0x7d621a803283ab)) (q (w 0x23ba0e5c2090395 0x16a144c8b30b0e 0x10b4269432b8bda 0x25cc05e4339958e) (w 0x41c4d9435790fe 0x161408845238216 0x210c30f88588223 0x14a62f380148a4f))) (q (q (w 0x16c24f810100b1 0x222202cc9f90712 0x1462080c85f0c3e 0x249442e40318062) (w 0x10044898452893f 0x1f4c30c87b888a7 0x221c1cf88788a33 0x1e5430c87ac873f)) (q (w 0x1f7430c87f68a77 0x3c62f180f08a7b 0x2b640183c30159 0x2f0c5948ae31abd) (w 0x158611683108abf 0x29a40ae85ed1619 0x102c24a84a50ab6 0x614036891682bb)))) (q (q (q (w 0x2ca400a415d82ba 0x12942508be5030b 0x2d5401889ca8ab7 0x128425481590526) (w 0x344254031894a 0xcc42cf852c8ad3 0x22842a888f68663 0x142c287850d103e)) (q (w 0x14362cb859509de 0xe0a287c56b0979 0x94406f452d868a 0x11422f425181ca) (w 0x85c01781d88aa3 0x76610c8074805f 0xcfe2b18b99067d 0x1fc43fa87870fd9))) (q (q (w 0xa661d182988ad7 0x13f22b6c00d0539 0x343ef41ef83de 0xa0613c82810fb6) (w 0x1f443d580fb11c1 0x15de094812d0262 0x167e47081390f55 0x14da140c2810f5d)) (q (w 0x31d21b1c36306d2 0x4c43dd4369826e 0x19222e5c7af0f8a 0x134a1b4c5cb06d2) (w 0x11344468973073a 0x17d406245d390fe 0x4ac3bb45d981d6 0x222415485d90c3e))))) (q (q (q (q (w 0x176644187bb1116 0xc0c2b283ad1809 0x6540c980e28bb7 0x940f285a70a5e) (w 0x158c44686130822 0x22241c7838d0a86 0x179c27485ed0832 0x17d41ee80a3108a)) (q (w 0x10c0598069028e 0x220c1548003032e 0x152a051c5db0612 0x1fec4d940b389d2) (w 0x1a40598045071e 0x21e405185db0612 0x261426b40a38172 0x6564b2870681c7))) (q (q (w 0x119401c830f0d99 0xd8c19183d507a6 0x2d2c26f84bd070e 0x2bec37383450a5a) (w 0xe63a986fd0c9e 0x217c087810d0691 0x22141a281a110fa 0x2c3412c833d0a96)) (q (w 0x10440cb8ca509ea 0x43e43c81d10006 0xd8e284850b0dd9 0xe4c1cf8b2910fd) (w 0x106c2628d0c871f 0xe5c2e184770c02 0x15341c789c7111a 0x11cc442854518e6)))) (q (q (q (w 0x43c1c1839306c6 0x2c3443d85e71116 0x32940cb81ed1112 0x1b9c43c84110b1e) (w 0x3043af864f127e 0xc15481d114c6 0x21142f8888309ea 0xb1c2b3410f8bea)) (q (w 0x6ae0d589c70592 0x248438d85ad0c01 0x221c50985d8858f 0x4042e9888d0356) (w 0x43c1c4805b0c26 0x17b444485e709d2 0x65c0f141ab8be2 0x16442a6854506c7))) (q (q (w 0x162427482a90006 0x21142f8888302d2 0xe3e2f683890bea 0xe3c4438363138d) (w 0xc16386a10e82 0x179c44584e90552 0x17c444181690b12 0x6ac1c985f5108a)) (q (w 0x2224309888d0712 0xcf435242c78bda 0x32ec0cb854303da 0x142c44389c70ac6) (w 0x184c44682c70a12 0x222c27482a90712 0x22242f888830bce 0x6ac1c988790bda)))))))) (q (q (q (q (q (q (q (w 0xdfc54b8a268357 0x1eec2118356858f 0x22340868a13087e 0x43c30981010356) (w 0xc443850b0936 0x17b444485e71116 0x21142f8888302d2 0x6ae22688790bea)) (q (w 0xc241458b9d07ad 0x150c0d8843f0556 0x13344e38563021a 0x7442f685e7167a) (w 0x16c0d584e9182e 0x43c1c48613111a 0x11ca087c5ed1112 0x220c44282310bfa))) (q (q (w 0xc4c05141ab9112 0x10ac25783d10832 0x13a459e8aa3111a 0x1d44192837f03a2) (w 0x6ac13080ab018a 0x5a434986b31892 0xc080864f127e 0x8b444185890552)) (q (w 0x222408782c710be 0x179c44585f5108a 0x163a051c5f10bda 0x40402f80a302f2) (w 0x220c001810f058e 0x17b42fa88450be2 0x20545d480ba8147 0x43e07c8ade8203)))) (q (q (q (w 0x26020d5c3f901bd 0x8c6295852f066a 0x52145c36b05b9 0xffc0d542c78bea) (w 0xb7617488688357 0xc32d86551275 0x36141bd8b5485d3 0x15439d431389b2)) (q (w 0x15ec2f887ec866b 0x9ec13f827c86af 0x1fe41218c1284fb 0x1224316854f0aba) (w 0x1e1c30081830a2a 0x170c3f087d50fd6 0x3043b8875f090a 0x184c32c874d1512))) (q (q (w 0x346a887da8307 0x9f431687df0aba 0x1dc40c18421172e 0x1f843ea87eb0182) (w 0x12142e186130cb2 0x1fb42f887e48307 0x60e0c182438af6 0x16cc26e85f11761)) (q (w 0x1fbc3bf894507a2 0x15f42bc875f0fc6 0x16342b587450c0a 0x184c2d586270cb2) (w 0x60c26387f50b86 0x1fd4313847714ee 0xd5c23d41838fd2 0x60c13ec7f50fca))))) (q (q (q (q (w 0x1f9c24087f88307 0x1d1430082e104f6 0x135420d8b550862 0x1f5405a862d0fde) (w 0x1d7c23b85ab0fc2 0x9f432c80c10ee2 0x1fd430985c30306 0x120417087e6816b)) (q (w 0x1f542a787f90fde 0x1804137862d0fc2 0x106c5aa84310e8a 0x1d7c23b85ab09aa) (w 0x170c32c80c10ee2 0x1f7c00687db0c26 0x1fd413e8183016a 0xa044208744816b))) (q (q (w 0x11dc0c187f5016a 0x135205ac24304fa 0x1d5a0c1c4d7134e 0x3a137c0c70186) (w 0x26da13dc2cf05a6 0xa7213ec06100ce 0xe4c601427f858e 0x9fc163895a8503)) (q (w 0x2e4c0db42c78552 0xd5e00689f085c3 0x1746274363858e 0xdae13f8363038e) (w 0x9fc3ee8cb904f9 0xd8c0e3836b002a 0xf4c3fc8bc084fb 0x2f9c4d78a5b0ef2)))) (q (q (q (w 0x218440086410b86 0x9fe14283a3038e 0x31fa1b5c1ad0029 0x3a409280c30162) (w 0x1f7462389f704fe 0x21bc642827b0482 0x7b410682070406 0xdfc439836b05ee)) (q (w 0x11044388795050a 0x21a402e800d1912 0xd8c13e856d038e 0x9ee313844d058e) (w 0x7942f28b0d1735 0x9f6030837f089a 0x9f413fc36b05ed 0xb1c142844104f6))) (q (q (w 0x17942ea427b86c6 0x7141fa891484fb 0xe5e17b82c6871f 0x7b410584690f29) (w 0x21b41b182c7072e 0x21ba13dc1c704f6 0xb1c1b1827b072a 0xa7413dc36b038e)) (q (w 0x2a2a1b1c2c7001a 0x64c0a2436b857e 0xdac17b871d057e 0x22a4273850e86d7) (w 0x64c0f4439791b6 0x1f421cfc2f70e3a 0x1d5c09281330162 0x2ca21e8c06700c2)))))) (q (q (q (q (q (w 0x1a2a1e9c4f91956 0x8e21ebc57f048a 0x2c9465642398432 0x22b46c143f98e0a) (w 0xc5618a89808843 0x23221fcbb5120d 0x2f1c28d408d8a7e 0x865168a390042)) (q (w 0x2452234c0fd043d 0xc0c5d644818b36 0xd361a687be890b 0x193c49f877516fd) (w 0x1efc26182850cb2 0x122621787d1084e 0x1f4c2a685c30e95 0x1f442c08b77158e))) (q (q (w 0x7ac012449b8f92 0xc8c28681ed03a6 0x14dc0cb81bf02be 0x7bc04c84ff16fe) (w 0xcf439e893f15f6 0x30432785c70b8a 0x196428587870912 0xe2426f849b0f9a)) (q (w 0x1f242c085ed006e 0x1f44216841b0f8e 0xa145718361085e 0x1f2c21387bf0986) (w 0xc5c2168a5883a7 0x1efc21384c303a6 0x109c3df84c3069a 0x1f0c0868c7883a7)))) (q (q (q (w 0x1e1c0e383630f72 0x1afc3e982670b86 0x106c2f687d1006e 0x1f242138ae3085a) (w 0x159419c41ef885e 0x7bc3e689ef0826 0x17c42138ae3085e 0xb942b687ba83df)) (q (w 0x33ac191c1c70f72 0x272c25d84d68673 0xce43c385c30fa6 0x1f443e6842d0836) (w 0x17b401b8389085e 0xd360f785f10f92 0x8a440e83f10c5d 0x2a2430085570b6a))) (q (q (w 0x1d3434d875f0ee2 0x1f4c32885c30182 0x1ec401b84df090a 0x1f443e483610f7a) (w 0x1ee45ed85ed038e 0x17c41a6842713de 0x7bc3e581d30b06 0x8a620d842f15c6)) (q (w 0x27bc21785f11595 0x1d221b0c427069a 0x17d43db80c505ca 0x1f2c30a85830f76) (w 0xfc63e887d30ca2 0x7b4106858f0f69 0x16a2242c00d0f6e 0x18042848485160a))))) (q (q (q (q (w 0x15b4060875f0ee2 0x74c2c1841b07e2 0xd344f785f10f92 0x1f2c30a8229084e) (w 0xd843e9865103de 0xda0e9c42f0fa2 0x8a62e181ef8bda 0x1f441b087d303a6)) (q (w 0x8a43e841d3885e 0xd864c087be869b 0x2ab21f8c20d0ed1 0x1dc426a87d30ca2) (w 0xd3430a81d30182 0x19443e487cb0b02 0xce619c87d30fa2 0x170c060854d16cd))) (q (q (w 0x13a401b8267056a 0xc8c3e986510bda 0x2ca1a6c5f50f6e 0x10441c18197067a) (w 0x11b426987bf0726 0xc8c32786e703a6 0x32ac1da820e8823 0x65c0f981ed0b4a)) (q (w 0x11dc315854d0a8a 0x30450187710822 0x17b427482670d26 0xc8c3e887d30ca2) (w 0x1ed42fa87b7041f 0x1f4c11487d1069a 0x161c1b0434d8fa2 0x1f240e98339069a)))) (q (q (q (w 0xd360e989808673 0x3144b384fb0c05 0xd863db87d10f76 0xd841068b71048d) (w 0x1d7c54480250b6a 0x3043a6820f0d66 0xd343df85870d26 0x19442f68037045a)) (q (w 0x1edc0e387d10fa6 0xce43dc85190f92 0x1dc455684d4841f 0x83c3e585810182) (w 0x1f443e9865103a6 0x1ee40e385190f92 0x1f443e982290672 0x6742f885e70bea))) (q (q (w 0x17d43db420f83a6 0x203409242298646 0x19da191c061048f 0x1eec191833981ee) (w 0x49419c87ba8647 0x26843c04339901a 0x5a40f086a10576 0xcaa1a6c7b70f92)) (q (w 0x1f2a1b0c34913b2 0xa641a485350e12 0x1ba439e81df0706 0x1a4c3a980c11406) (w 0x1efc1d1834d06c2 0x18c02180ab0192 0xc1148125008a 0xc8c3da81f90afe))))))) (q (q (q (q (q (q (w 0x2c10787cd0f76 0xce408480550f16 0xc8e2f887c88533 0xce65e289d914c9) (w 0x1edc19c858f0645 0x1043da87ff0eca 0x83c022805500c2 0x91c14c87bb0006)) (q (w 0xdc3568cea8673 0x8b401b434d8bda 0xd32208c5ed19d6 0x1ee419c80e9147a) (w 0xc10787cd0532 0x15f423d80368533 0x272c3df85ed0fa6 0x107426a8d5d08ee))) (q (q (w 0x83c3e6822903a6 0x1ed40fd80468673 0x17c43e48b0d121a 0x99c2e184790f96) (w 0x17b43e987cd006e 0x135423b8229041e 0xce43c584d90726 0xa6416181d30fa2)) (q (w 0x15843e943398bce 0x135459289cb0f86 0x74c1828baf0f5e 0x1ee414c800d0f6e) (w 0xc162f387d10672 0xab40c38c770049 0x1c743c5829f03f6 0x8b41828be505ee)))) (q (q (q (w 0x8a45e286930cfa 0x7b414c800d0f6e 0xdc081873d0b2e 0x142c19c87b90bda) (w 0x17c43e4857b0726 0x1f342f387d10cb2 0x83e0e984d9041e 0x19f46248d330559)) (q (w 0x51a114c22d0d66 0x1a9a182c0f501e6 0xce602a80571972 0x103c17785cb0f82) (w 0x1f4469587cc869b 0xc8a236c65b0cbe 0x8b4359826102d2 0x30cc32a87b90d26))) (q (q (w 0x162c3e9803704ce 0x2ac3da82d713b2 0x49403080450f7e 0x3e435380630086) (w 0x1edc3e2810f147e 0xd343dd800d1a3e 0x15c51f86a6821f 0x1f1408786fb00aa)) (q (w 0x195423687d2821f 0x15c02a86a684cf 0x3b4208881488db 0x17c3da87bf0b16) (w 0x2a5c3dc8a6500ba 0x1eec13387af08da 0x43c3e187c5069a 0x99e13387c48823))))) (q (q (q (q (w 0x34ac4e6865f1859 0xba218cc8070632 0x191427c42e98cbe 0x11e600a846d833a) (w 0x672242c2e911b6 0x67624a840b06ba 0x1a2432884851711 0xd7647981d10a52)) (q (w 0x30ea205c48511e5 0x23dc69882bf057a 0xd7420588f90ca2 0x15ca1aec00311e6) (w 0xd761ae858d0a52 0xc6443486551711 0xd740d081d10006 0x315c00f806e8633))) (q (q (w 0x32a205c00d024a 0x102c59f8ad7012a 0x11e40a44485801a 0xb0c294835d0342) (w 0x19441aa44898006 0x169410e851707c2 0x27bc27c84a706f2 0x74c213817515c6)) (q (w 0x1224001842f0862 0x10e445a4355802a 0x184419884d88873 0xcc600182f716ba) (w 0x126e00182bf0505 0x179c24d821908b1 0xafc00a8acd0aea 0xd561aa84890006)))) (q (q (q (w 0xd5422cc52902e9 0x14a408f43558912 0xd740d0848906aa 0x34dc32a882286ab) (w 0x34c4244c2bd06bb 0x126e00182bf1a56 0xc24d82c3149d 0x12bc16184b4895f)) (q (w 0xc6600183550632 0x3442b865910b5 0x195447843558006 0xafc24444af91b2) (w 0x99c00144898006 0xba617488da84cf 0x34427865510b9 0x194442d44c38006))) (q (q (w 0x18f456044c590ba 0x129401744d38c82 0x139e0018be509ae 0x3416184410475) (w 0x13fe126800309f7 0x34286c5e30475 0x5d2287c24d0006 0x172411e45158bc6)) (q (w 0x5d428782b70a2a 0x934001800d09fe 0x8f415b85c889ff 0x154c2d5823d8476) (w 0x143e1268003001a 0x107c15f82650aa9 0x143c1268003001a 0x11a41e3831a84cb)))))) (q (q (q (q (q (w 0x2c04d809116ea 0x934006855505be 0x1312005c00302ae 0x32a048c003001a) (w 0x2ac00f84b90ec6 0xadc11b8bb7024a 0xc6400685ab0016 0x13fc00182650446)) (q (w 0x3411e850f0122 0x107a005c24d0006 0x2c0e482190a52 0x2e27f824d0006) (w 0x2a00fc49508e1 0x2e126800309f6 0x26e434865b10e5 0x32e434865510e9))) (q (q (w 0x294425a82c30a19 0x8de1268003001a 0x17ac536816908c5 0x34ac11d8a550136) (w 0x934111800d0586 0xfd41ae423b8006 0x8f6527800317fa 0x126c11184630195)) (q (w 0x130c11e84af02d2 0xba411b823b149e 0x293a005c24d0016 0x312211bc0031a62) (w 0x275c4d081f317b2 0x8b415686bb0d72 0x8ee0b480030c76 0x130c52783190aa6)))) (q (q (q (w 0x32e11b84890196 0x293c06585e5095d 0x1c745b0841e8197 0x13d40018bb7088a) (w 0xa7c1508a8e846f 0x93c2948003001a 0x8de00182f7046e 0x23ba11ec0fd1b05)) (q (w 0x2ff4126c8f10ca2 0x99600182bf0506 0x99469885e51a79 0x99600182bf057a) (w 0x260215bc71d0005 0x149469e423d847a 0x15341c982d30b52 0xcec12e852d0fda))) (q (q (w 0x2bec15b823d1156 0x232c15686bb0dce 0x214c4748421045a 0x154c2f288f110d6) (w 0xc006863d0c76 0x32c11b82650632 0x9761cf8002847b 0xcec28983f90891)) (q (w 0x10e412e82d30fea 0x99408f8319001a 0x8dc3b480cb0006 0x97611e865111ee) (w 0x32c12e83b50629 0xac435b838284bb 0x5dc1c98a4b068a 0x107c1fc80530a26))))) (q (q (q (q (w 0x18f431d871d0892 0x47c2c68003001a 0xb3c169841e80a7 0x2ff412e88f900a6) (w 0x8dc132823d049a 0x14e06583190006 0x23da11bc4f90029 0xa0a11ec8f90ca2)) (q (w 0xc02982130432 0x2d5c26b425d8a52 0xda132c3b50462 0x119426f82838882) (w 0x32ac24981848563 0x10e41588513046e 0x7cc34f8b1d04ca 0x32c0f68219049a))) (q (q (w 0xc02980910632 0x12f20c2c529047a 0x2c944c2851302ee 0x1a7c37b823708ee) (w 0x7b4320863d03be 0x47c11e80530632 0x61428f852904ba 0x5dc1ec42658196)) (q (w 0xed426b8b25130a 0x61428f82650872 0x14a411e825d023e 0x14e065805303da) (w 0x15bc21240cb88f2 0x17da08fc0031a56 0x34ac2d28b170392 0xc0ec811f0006)))) (q (q (q (w 0x8641098424823f 0x13c20bbc0031a56 0x14242a685011742 0x1c6c0bb85a70b4a) (w 0x29b40b481e30d42 0x190431e863b023e 0x34ac52a82e90632 0xd04001800d00a6)) (q (w 0x1b64156411f8196 0x18f431d822d140e 0xdc2eb863882ef 0x29b462d809b02ee) (w 0x142429085990586 0xc0068d2b14aa 0x26c58f8282830b 0x34ac52a82e90586))) (q (q (w 0x32c001800d00a6 0x99c13c8a6d0a9a 0x168c0068a55176e 0x34ac184865b030a) (w 0xba408f83b3075a 0x32c1a0831900a6 0x47e16280030432 0x30620c2c4f51519)) (q (w 0x142435d85a315f6 0x137c1168177055a 0xc10c863d0c76 0x3452a82e90506) (w 0x26a0ecc0031a56 0x29b46a081d90586 0xc64006811f030a 0xc0298d2b0196))))))))) (q (q (q (q (q (q (q (q (w 0x7662148002823f 0x14c69580cb023e 0x32c0ec411f8006 0x8f602980031a56) (w 0xd9c20383fb1719 0x17b42f5840d0b4a 0xc10c8d2b001a 0x5a40bb809a84bb)) (q (w 0x15642848a6d0586 0x34ac0068a55169e 0xdc174840d0006 0xd0408f823d04ba) (w 0xc6400580530196 0x3411d8a548017 0x156453682830006 0x34ac18c82c30136))) (q (q (w 0xe12065c00300a6 0x1d41c98463010a 0x14e426f8a6d0a42 0xab435d86e715f6) (w 0x18ec161809b045a 0x346958a550c7a 0xdc27580030432 0xc64065854d0882)) (q (w 0x76402982e90016 0x1d602980031a56 0x10344e589ef0865 0x8f410c80750942) (w 0x1212042c00300a6 0x8641158bb709f2 0x2c1bf81d10006 0xb5c161823d00ea)))) (q (q (q (w 0x67402980850006 0x25da005c05300ea 0x3a407685bd092a 0xb1431f405394a2) (w 0x1aec4eb81e302d2 0xd5418c86410c7a 0xaca03ac00b0a52 0x18ec053807500a6)) (q (w 0xb0c0a4822d0632 0x14a41aa82830006 0x1d600182d70016 0x177a042c34f0005) (w 0x135430884a30bc6 0xd40ba409b831e 0x1d422c40cb896a 0x1794198400b8016))) (q (q (w 0x47e107801480eb 0xed42f6859d0bfd 0x13e420983d31652 0x2c00a85f102ea) (w 0x5de29480030e3a 0xa0c7c6590f99 0x35620bbc17705a2 0x2120cec003043a)) (q (w 0xb0c4fa423b8a52 0x2c0e880030e8e 0xc11d82d5047b 0xe6c20f425d82ee) (w 0x340bb829f04ba 0xb7a0bbc5290006 0x2cc234845f0096 0x3427c83d30bda))))) (q (q (q (q (w 0xc6ce83b50776 0x54415c8c9a8097 0xb7c01e8a970096 0x88c00a84f908d2) (w 0x864005815702b2 0xc0bb852902ea 0xcf40598014807b 0x1ac40cb86e70706)) (q (w 0x18f401e825b09a6 0xbdc13580910c82 0x36741da84390726 0x5d40bb80030432) (w 0x93201ec5290016 0x24401e8169058a 0x63c3e8403d8a52 0x12c093851c8097))) (q (q (w 0x2b9429482d7014e 0xc0058177007a 0x24657180148097 0x139c18384a109aa) (w 0x55c00182d70096 0xa025c03d02ee 0x275c555418f85ae 0x204440486bb04d6)) (q (w 0x542f68037045a 0x18ec161814900a6 0x5a400186410c7a 0x29c1aa804b0c7e) (w 0x14e294803d031e 0xcdc19f82c30349 0x5dc01e804b00a6 0x2c0e880030a52)))) (q (q (q (w 0x12e1f984d4807b 0xf40ba80030062 0xc404281748063 0x167438e841e8063) (w 0x2d5400185411656 0x21610c8bb680a7 0xc20f828f05c5 0x2d54184819d0812)) (q (w 0x1c140428053195a 0xb4411e40538006 0x14bc22889ed00a6 0x214162800b0e0a) (w 0xc6001803d0062 0x1c00d811d01c1 0x12b403e83330066 0x111459584d509b2))) (q (q (w 0xf401882970886 0x2b940ec401b8006 0x29440058a4f0006 0x2cf2018c01b0a52) (w 0x2c0e880030586 0x6c2948a4f14a2 0x2c2208b0c8017 0x1254528400b8062)) (q (w 0x1b42a8401b976a 0xc6320800b004a 0xce2a184e90029 0x14a431b801b0062) (w 0xb0c6c78a508037 0x2c01282d5028a 0xc600182d10c82 0xb540a282c31b1d)))))) (q (q (q (q (q (w 0x1904005802505a2 0x17b435f403d8006 0x1746748c7f00a7 0xf459984d700da) (w 0x6c0a28031176e 0x1904005802505aa 0x51200dc00305a2 0xb5400d82d10f22)) (q (w 0xc320800b004a 0x834103823a8037 0x2c012801b0063 0x9200dc0030c82) (w 0xc320800b0062 0x2c0a280248063 0xc16882d50c82 0x941618cc0807b))) (q (q (w 0x6c00186410016 0xc4001803d05ee 0x941ca81748037 0x6c00186410016) (w 0x11a405281208063 0x19c2248147060a 0x28cc5c18ca9001a 0x2edc1f8845100a2)) (q (w 0xf1c0c38cef02ae 0x83401881930b4e 0xc320800b004a 0xc600d8a4f02ea) (w 0xc400d81cf083d 0x27b42828c1a807b 0x1c7420f803d038a 0x6c0ba8003041a)))) (q (q (q (w 0xc4320800b004a 0x178c03a84d48063 0xd425a403d8062 0xf400d80ca80a3) (w 0x12d410382030522 0x19040058025041a 0x9f203ac01b0006 0x2c012800d0f22)) (q (w 0x1d401880030c82 0xbdc103803c80eb 0x2c01281c50522 0x12d403a80030c82) (w 0x714475403d8036 0x83403a803105ee 0x190400580250006 0x142005c03d0007))) (q (q (w 0x2c018801b0006 0x234c4b481d48007 0x2592005c00311ee 0x6e15d806100ce) (w 0x239c45086290071 0x1d3454485b5103e 0x137c1a285370446 0xc6001864f15f6)) (q (w 0xb3444585770fe9 0x22cc01889050586 0xa2400d803711de 0x2a74469403180da) (w 0x1d5c04f88f70062 0x2412018c06d00ce 0x121c23b86370c62 0x265415a854d118a))))) (q (q (q (q (w 0xa2406087710062 0x1d5c00d8b0d00da 0x222a018c00300ce 0xb0c00f87f50dca) (w 0xc402d8249059a 0x19c3ab809f0036 0x19c3ab8235053a 0x6bc0c282bb00c2)) (q (w 0xc60338aec8037 0xb9454c401b8036 0xf4201cc56d1116 0x222c02e87ab0062) (w 0x23f46ce88e08063 0xf61c983a30742 0x24b401e83430015 0x1bfc3ab87ab0062))) (q (q (w 0x19c030805d1166 0x2e01c801b00da 0x205437887710b61 0x6e00186190182) (w 0x21d2018c34d0f75 0xe60e38c8d04f6 0xc2be82450b2d 0x14610281a8807b)) (q (w 0x213a03aca3b006d 0x122c22b409f8256 0x215c3ed885d109e 0xf8c01b40a59092) (w 0x32e2728036814f 0xfb208ec00305e5 0xc30141218b56 0x5d62d583ea8293)))) (q (q (q (w 0x18c20bbc0030b29 0xc2c941858006 0x63e001862c830f 0x18ba0cec003099d) (w 0x276401b41a58006 0x7562d58b0c8353 0x3020ecc0030d95 0xc3a440c18006)) (q (w 0x8d600186928407 0x1d4211dc0030e99 0xc3a9423d8006 0x926001864e848b) (w 0x1dea126c499006d 0x303401b425d8006 0x99e2d586be84cb 0x324a13dc5ab171d))) (q (q (w 0xc0de427d8b56 0xa26001869a837b 0x3332148c00309d9 0xc40a42b18b56) (w 0xade00188168567 0x19e215cc003106d 0xc2c742df8006 0x2ee00180ba85c7)) (q (w 0x1ab2174c00312b9 0x16ac4fc42f38006 0xc562d5845a860b 0x12ea18cc5ab08b9) (w 0xc24e431b8b56 0xbae17580368663 0x53219bc0030de1 0xc0e0414d8b56))))))) (q (q (q (q (q (q (w 0xcee2d5892e8383 0xfda04cc0030131 0xc081433f8b56 0xd062d583488207) (w 0xe2202dc5ab00b5 0x16ac29343438b56 0x44600181108693 0x1620b1c00302c5)) (q (w 0xc08040598b56 0xd3e00183968203 0xda001c00307ad 0x16ac0694037832a) (w 0x1d740d089b681a7 0x656092804103c6 0xaa21aac1371025 0xb0c48642a985ca))) (q (q (w 0x42453c814b041a 0xda172c1af020a 0x1d1c0308d1703aa 0x6bc17289db057e) (w 0xb941a5890c85cb 0xdaa172c0670586 0xb0c172835d841a 0x14b41fe89aa86cf)) (q (w 0x7641d186e90446 0x1d745358711048a 0x113c0da82790022 0x2a5c055880d13fe) (w 0x184036800b053a 0x34033805d024a 0x179c161836705ca 0x120c0e182448017)))) (q (q (q (w 0x26c20e1c58306c6 0x115407481c30586 0xb943ae84d11456 0x19c084806d14d6) (w 0x32d2005c00b020a 0x11540058c9f025a 0x262082c067020a 0x65c2f881ef12ae)) (q (w 0x96408283450682 0x19c0368a6b0b06 0xd02005c00b0552 0x19c00589ab153e) (w 0x2a72005c259020a 0x2c0f741c3814e 0x6bc1a080368017 0x19c005875d006f))) (q (q (w 0x2622005c259020a 0x88e20c831d063e 0x238a005ca970015 0x22d40e687ad10ca) (w 0xb962fa89fe839b 0x2e033800b152e 0xb9422589a30311 0xc7e005810500ce)) (q (w 0xdc19583430385 0xc7c12c8a9700da 0x18408280670016 0x192c2c280248017) (w 0x41609b834c806f 0x27fa088c22d0221 0x32e40e1c05500ae 0xc7e00a81350f26))))) (q (q (q (q (w 0x15402b8cff06e1 0x106413e81ee868b 0x28fc20e84b0869b 0x144418e89ff00de) (w 0x6242f880230082 0x15c3c941898832 0x213c25881350a22 0xd8e09587da863b)) (q (w 0x213c3db831d01f2 0xe2a18ec42d086a 0x213c23d885b086e 0x3e4592885d0fb6) (w 0xd9e5428477082a 0x21143c98d4f10a9 0x4c40978857097a 0x12cc12e84570dfa))) (q (q (w 0x11dc42480e9109e 0x21344898a850836 0xdae3ed836700b6 0x216c1b8c47b10b9) (w 0x6dc21784a5070b 0xd1a1c4ca8508ee 0x97437e899b0732 0x9742f3885a84bb)) (q (w 0x213c1b585110026 0xc241b3884d0712 0x3a40db87fd10a2 0x100454284771092) (w 0x62418e827d0312 0xbda0c4c01504fa 0x21143c9821d01ae 0x4c409788570f6e)))) (q (q (q (w 0x106c0db84570256 0x19145aa8d8684bb 0x9744278495094a 0x1f6c4248189012a) (w 0x1e1a04ac4770692 0x215c19b8b7f0b5e 0xc2420a8b77109a 0x106c23b830b0652)) (q (w 0x8ec38d885b0802 0xe4212ec853150a 0x41c4268461067a 0x11dc031806913fe) (w 0xc2e48980e90692 0xc244e5831709ed 0x254185832904ba 0x11ec42e840101d2))) (q (q (w 0x91437e847710b6 0x25654281b70692 0x213c09589870f6d 0x25423d885d0c8a) (w 0x6dc542847710b6 0x27c3db40958fb6 0x25404fc437085e 0x27c3ed40958fb6)) (q (w 0x4c41618844813f 0x216c1b88645109e 0x1f6c5428477013e 0x15c5c88982813f) (w 0x4ac09787b70f26 0x2d143c9425d8fb6 0x10c4107830b824e 0x1f6c12e884f15c6)))))) (q (q (q (q (q (w 0x99a04fc1b7013e 0x9761838303085e 0x213c2188129041d 0xc2a133c7db0e26) (w 0x2b8c04f87db012a 0x213a18ec431041e 0xcde18e832986c6 0x2521a3c48b08f5)) (q (w 0x1a6442b4095813e 0x1e4c16a8c0917e6 0x5da1a4c19d025e 0x15c460484cb0d56) (w 0xc6442b827b0a9a 0x2541a4847f109a 0x1c0c39e834710ba 0x10ac21b885b0206))) (q (q (w 0xc7442783370f6e 0x27c4218267108a 0x6dc3ed8a850836 0x323c02a89fe812b) (w 0x1edc3c98057013f 0x3ee07d87928207 0x2efa04ac0950029 0x2fd20bbc30906ee)) (q (w 0x109c2028c57003a 0x135c0928177060e 0x99e07c84971666 0x150a13dc4270029) (w 0xcc42a431989d2 0x19c01281fb07b2 0x2ccc18483751292 0xc0442b80bd0f26)))) (q (q (q (w 0x210c07484d704f6 0x2540db851101ee 0x2ccc26b827b02ee 0xe12019c3f3012a) (w 0x11dc48984a91006 0x2540db8a850066 0x2561698c088067 0xc7642282d70fb5)) (q (w 0x266420c80930151 0x272c25083270666 0x24e05c8913002e 0x244c193834d130d) (w 0x1a4436a40a98172 0x2e405483090812 0xca2054c3731226 0xc72194c4ab1396))) (q (q (w 0x15a218ec1370256 0x21143c9841d0c8a 0x12a43ed8129024e 0x1edc194831d109e) (w 0xbdc1688cf2863b 0x213a194c2d51812 0x3ee098812d01f6 0x4bc42784a51651)) (q (w 0x5419487930152 0x2a618e80fb108a 0x213c09c82d71089 0xcde05487db0952) (w 0x12ac00a802d0231 0x4660758852805b 0x1f6c19b802d0f25 0x52016c31d0152))))) (q (q (q (q (w 0xca442240a98172 0x3ee1a287db01f6 0x213c0cd8b450121 0x1edc01687db0256) (w 0x9dc08c431d81f6 0x216c06288571572 0xb3420d803304ce 0x213c00b80ad0456)) (q (w 0x6dc16b8845026e 0xc7407d87b7005a 0x142c13b8852815b 0x80455c803d01f7) (w 0xcc42b885b18a2 0x10ec16683931292 0x5c50780770886 0x4cc42787b709ae))) (q (q (w 0x6dc16b88450272 0x2b43c9802d0c4e 0x1edc025884e8233 0x4643ed8127025e) (w 0xb601680ad0f26 0x21740db80fb0f05 0x97c426404b805a 0x2b642e849f0c2e)) (q (w 0x214c132804b10a9 0x2b40608bcb0a16 0xdb442b844310b6 0xcc3db839306ea) (w 0x135c180841b150a 0xb40db8acd0616 0x6f2025c7db060e 0x210c2a6885516f2)))) (q (q (q (w 0x209458c8185114e 0x2d7c105885717c2 0x122c60482f70d32 0x4ac3db812f0f26) (w 0x185c0608771109e 0x3ee0db802d10ba 0x210c1be833d02e5 0x3ec02782bf039e)) (q (w 0x1e4c0db82450dfa 0x217430b884f025e 0x2bfc42b404f805a 0x46617b86990416) (w 0x17c2d285bb1049 0x302467981cf00ba 0x13c0b9c119051e 0x1e4c02b809f109a))) (q (q (w 0x213c09587b7025e 0x7ba027c7db0096 0x111442d884b068e 0x1edc016885d036e) (w 0x39a0dec84f0256 0x33cc03e8c0904aa 0x29420d81bd0422 0x20c42488570afa)) (q (w 0x213430b804f075e 0x1edc3c98057013e 0x12c427812b025e 0xb442e81b7060e) (w 0x1384424404b8fb6 0x2092027c57d0afe 0x215c02e83b90302 0x6dc03d81bd009e)))))))) (q (q (q (q (q (q (w 0x215c02781bc814b 0xbdc60481cf0b4a 0x13e3ed80a5036e 0x844604811901f5) (w 0x27c42687db009e 0x1352027cd8500ae 0x4ac42780bd04f6 0x13e3ed804f0f6e)) (q (w 0x4bc3db89d1109d 0x1f6c0278793024e 0x4bc081404b8096 0xb442784b30256) (w 0x25f2027c7db0096 0x39a04fc44500fa 0x1f6108807d1812 0xe942e780890465))) (q (q (w 0x69423d80ed0566 0x216c03e82f7142a 0x9143b886fd013e 0x102442b857d0182) (w 0x15045aa8309078e 0x185c1788477036e 0xb442e8c55109a 0x4ec34686a91092)) (q (w 0xbbc2608071019a 0xbdc06d807e80fb 0x1734152800280ff 0x215c1208825034a) (w 0x7b410e8cf30416 0x30442d877100fe 0xdec56681730886 0x185c424807d06e6)))) (q (q (q (w 0x4ec426805f0d1e 0x1ff442880cd18aa 0xb442e81b7108e 0x1f6c025847705de) (w 0x1c6038804f0982 0x13c56680330505 0x11ec0f7884a80fb 0xf1c42b807f8afa)) (q (w 0x21740db84b71746 0x13c0258477005a 0x2124294885b00fa 0x12441e1802e8113) (w 0x17c044402f964a 0x14a4150829f005e 0x13c02582f70e3a 0xa017c07d00e2))) (q (q (w 0x185c1f78ba30726 0x211c3fe884d096e 0x12c016885d036e 0x215c0f6807d009e) (w 0x20946798241043a 0xe42d802f0416 0x2c9420e842d0029 0xe027804b0006)) (q (w 0xbc001807b1799 0x1362001c04f00fa 0x1e4c09387b707e6 0xbe3ed804f0006) (w 0x261a038c26510a5 0xa3c00a80b903fe 0x244c5958079095a 0x1e4c09387b7005e))))) (q (q (q (q (w 0x13c3ed804b0006 0x5fc33780ba8007 0xbe42e86171086 0x253436181ed0239) (w 0x36406d83130182 0x6dc542891301ae 0x33fa025c26b1b0a 0x361436a804f80aa)) (q (w 0x213430b804b19a6 0x217409487b718aa 0x213c0968793005a 0x1f6c00188450262) (w 0x22623e801480fb 0x334c1fd807d004e 0x185c6c282f10096 0x315402f885d109a))) (q (q (w 0x1e4c01681290f6e 0x2114098884f025a 0x222025c7db0006 0x3614178840107f6) (w 0x9c098884f00be 0x4a43db812d0f26 0x1f63ed8003108a 0x20940748b91005d)) (q (w 0x8d402e81250cfa 0xdbc1bc8a8501aa 0x9c03e84b719a6 0x213430b8d85036e) (w 0x1e4c098884f18aa 0x211409487b7025a 0xb442e87db0006 0x27fc63280dc805f)))) (q (q (q (w 0x1f602a805719fe 0x4b43c981290f6e 0x12c3ed8003108a 0x33fc06e4003805e) (w 0x12e05081c2805f 0x22600182931771 0x3cc00e824f0515 0x70c06c80d718f6)) (q (w 0x22403e8003005a 0x12c06f401d80fa 0x76001801d009e 0xc0e185111445) (w 0xba00ec01d004e 0x2ee45db8bbd031a 0x9e00180950006 0xf442a850b00e1))) (q (q (w 0xdd4056885b1042 0x110c1c988490402 0xcc5aa843b1292 0x135426b818310ae) (w 0x211409c884f00ee 0xb442e81b7004e 0x9e00e87930006 0x25fc19989990029)) (q (w 0x211409c884f130a 0x9c00e87930006 0xccc04a80e6805f 0xbc00183cd007b) (w 0x9c1b98913003a 0x1dc01e83ca8097 0xbc00e80030096 0xf601383731226)))))) (q (q (q (w 0xb4c5648cf1176d 0x33fa025c003059e 0xf3c19980df00c6 0x317c489804b06e6) (w 0x9c00e8003007a 0x129c2a0401d805e 0x1a403189fe807b 0x261a025c0031aa6)) (q (w 0x1c6001804f81ea 0xa5c0c481ef088d 0xf9c06e80df0daa 0x27fc092890b0032) (w 0x354c025807119fe 0x9c017801d007a 0x49408b8003005a 0xc027800319fe))) (q (w 0xc2af8014803b 0x1c2c3b88184804f 0x8e442b80c10406 0x261425384010642) (w 0x6dc42387fd08ee 0x106c001802d10ba 0xbe42d817d150a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,12215091254),(4,98967590600839),(5,14429937839),(6,1581239),(7,98967590600851),(8,657604719695413264),(10,214),(11,139103322177693),(13,309519770497357066727313596442),(14,12215066678),(15,1139534415481421978),(16,4888642615820090189410923829395631),(18,11677450286),(19,123707273125942),(20,828755250638954631),(22,16980033590),(23,41210631958728302396978542639359393846),(24,123158188458008),(25,1013429225384730678),(26,16711950553),(27,11677851755),(28,1135026965348532287),(29,128657894252640),(35,302093943761104205012525252655),(40,1085496714558021798),(41,76473708734155477158101192),(44,102265118482547),(45,14630740083),(57,139103322202320),(58,1062978720179241074),(60,14027128969),(63,450647957696362400403432128566),(65,132505379938449),(66,132504104542361),(67,9150269686871960772624),(69,1139543212648169648),(70,4888647569091589104426689272045737),(72,15101272268),(73,9335065932723656466585),(76,36876296263881447094861866),(77,5111783782269832241735640053784733),(81,118210385412143),(83,120410953375858),(84,1253527),(87,37783101309046414865981457),(89,129207046324394),(90,74959156763271189135605788),(91,129206643695786),(93,549499631638495258),(94,123709823811729),(95,114852565094406983399596124),(96,227057339318334),(98,1116998272919207993),(101,129208120270962),(105,950359589014364275),(113,123709018407069),(117,36876702119275416187813944),(119,139103322112205),(120,16711630971),(126,132505983983792),(127,810742502202146832),(128,2474726348679727301708119231750170),(130,123155503652929),(135,1008926727483883544),(136,36876480731300742438445082),(142,1441187619047669808),(143,15100739608),(144,981901281160478835),(160,2028404386284037923462673126735878),(161,29922832695026112912244742),(162,810744701695393960),(163,94018043199622),(164,1693419988130267192),(165,124804368777350),(166,9298276019114752237646),(167,4868323061667661309640852731199628),(168,92918531571846),(169,95117554827398),(170,99515601338502),(174,1139537164663234671),(177,302093943871816199050220724249),(181,8855274904080005603375),(182,121510599155912),(183,9335174030111171772494),(186,963886882650996851),(187,66498742439654141279289496),(188,1080969473349263407),(189,1035927981128999046),(195,13577312605488510992432),(199,1711436586065756268),(200,9335137998015013806255),(202,50183103385286863412447743389467009062),(205,139103322177681),(206,1585320401323098192),(209,13872496542762679066649),(211,247605539200129040543652315146),(212,986406529451376754),(213,959382729375531144),(214,14429921343),(217,837765199746654346),(218,131957100494959),(219,12214329398),(220,1053944579064422538),(221,9335137998014544224463),(224,747786514375157185346621800495),(227,516155),(229,1085466478256726191),(230,6774948800129883323955737816694894),(233,1013429227599626264),(234,15436898419),(235,1116971880478384153),(236,36876296061196372843839510),(243,1013431426757615773),(244,1116991675178483832),(247,1761394),(249,11142297321521979711530),(250,65592158570734187537571974),(254,65289927305010855409795206),(255,68010047157495888950247560),(263,123709487775768),(266,1121530463204868277),(269,118210050629785),(271,1085491220087242909),(272,1080963428250927248),(273,4888630232188051152108594956255366),(274,6125881982250684735394071783530534),(276,1072109273214112289925089394743),(277,132506252443793),(280,9150634525732053311656),(282,237502699782206),(283,16175079644),(285,230905630015550),(286,228706606759998),(287,10537320587),(289,85769491177500),(290,235303676526654),(291,118207835881496),(292,233104653271102),(293,109963042422921),(294,1139540462795399282),(296,972877035583225992),(297,1008919579114733646),(302,76473229073769166389485683),(305,8855473062466562695215),(307,8302021240796919079064),(308,123158188490896),(311,1117010915222438008),(315,1892466),(318,121510196109427),(319,12953452607),(320,132498466873425),(321,114),(322,639039),(323,1080987069696835665),(324,36876517660845727308988478),(326,1008901984512835630),(328,13577312602188029493265),(330,931005871429744064899861381174),(332,1013428126544494616),(334,12550848575),(340,12885418039),(341,968379483135492160),(342,1414197357163462698),(343,1414197357163462682),(344,9297807598024261525520),(345,549499631638560794),(346,1062978719843836079),(347,58827831918639),(348,36876296061191974260391974),(354,231),(355,1572927),(356,1139543212648169641),(357,139103456157864),(366,1008926175781675104),(367,206716307021912),(368,102266796621887),(369,549495783079411759),(370,968354193495605302),(371,106115221545105),(372,931005871798895159290219675704),(373,990912328974811250),(377,517974434247008282),(384,132506252443860),(386,138550948356211),(390,72846303919362302492926121),(392,37783396492986988307562525),(394,7895864062768952860787),(396,129758144422090),(397,9335065930524633210995),(399,819741450354212889),(401,118207701368856),(402,3416435),(405,14631493755),(407,1085497266461343889),(408,124830224933323939089145903),(410,702641815950508060),(412,968360241749172248),(413,837755851682832499),(415,1058448728984215667),(416,6899902032168378056819),(417,15704481907),(421,1085496715766096047),(423,4746638506656271877670347106402330),(424,8302021236950171861131),(426,105562780737561),(427,12953436223),(430,9298244509315624296623),(431,1058466323049865370),(432,532375274546506089148324135035),(434,1058460275534569670),(436,123158188490904),(448,12322920481182758551622),(449,1504262754050629706),(451,1504262753983479878),(455,75264524651092974677385389),(458,132504104665263),(462,9335110970919221928151),(468,1085494517682217105),(484,1080949679992283153),(489,1085491219953017036),(495,118209513709706),(496,1134992876326035473),(500,995415378779332754),(513,1053965467771551809),(517,64685132277231425112178832),(519,123155504037953),(520,8265109704713872482328),(522,139103053766856),(526,123709555286161),(533,119311441690777),(542,136903761952921),(543,9335151512113035042992),(548,623996740321928747607938793624),(549,1917051),(553,1085495068377948360),(554,102814740168732),(562,13355924648408021327914),(563,12483674283),(565,126457662529583),(566,139104395993303),(567,37783396492987538063376410),(569,108203104088588605979025455),(573,4612231017211601059902),(574,65289927305010855409819782),(576,72846525437937515333279914),(579,990912328974688403),(582,837748703783444496),(583,106114617516185),(598,995414277253963912),(600,1008927827197239452),(607,1008919579114831950),(612,869296444452053127),(614,1139543212648243404),(625,128655343706179),(628,1859799),(636,132506252443863),(643,8264843959346414444571),(657,986393881913376832),(660,249),(665,123158188458128),(669,1135009370343432208),(670,1135009371148738588),(681,2039922),(684,1085497268072095913),(685,139103322218641),(687,123709487816849),(688,37783396492986988307603485),(719,1117015862554853441),(731,1085466478256726161),(733,131955220668463),(735,76472158959926164293804079),(744,9298140881440928964701),(802,1139534415615697111),(818,14351864145614343323654),(822,3088755),(824,14315123789751604543522),(825,138553096355963),(827,968376734692081729),(830,3547451),(837,500916415749506919409726149589796422803490),(844,132504104665233),(851,684627416971264024),(855,981870490875461722),(857,3547447),(864,80273610948675),(867,1008911882130784314),(868,3547457),(879,1053965470590263392),(883,3481935),(884,3514703),(887,9298240006267967611082),(893,85772108693601),(896,1035908187906162790),(899,1058448728716075162),(901,2535600817311215543840439949131810),(902,1035911486843437153),(904,1080944184179867760),(907,1135035762783256687),(909,3449191),(910,12953493680),(915,14698373270),(925,702641815480746012),(929,3481969),(930,37783396492997435614281784),(939,1116972981198831736),(942,1053922586415644778),(962,136904298914000),(963,36876702132791713634910270),(968,136902151110825),(1004,6789199049178161004692),(1026,37783101309046415067316241),(1027,12483674158),(1030,118207634554904),(1040,4612194984014522073136),(1041,1135006073687965820),(1157,14698127510),(1158,9298240006267967332527),(1161,14832836817),(1162,8597218666330316988586),(1163,131956831797359),(1164,3383655),(1182,1035907085978312769),(1183,3481959),(1188,119311240405195),(1193,37783101309046964621803567),(1194,8855419025868775497821),(1201,932354533937168400),(1210,1139543212648366288),(1215,123709018415257),(1216,132506252411087),(1217,14429667481),(1218,123709890822301),(1223,1013428123927216264),(1224,9150287705671201398812),(1226,71032730812578761746538634),(1227,1139534415212961996),(1229,3514721),(1231,132506252411081),(1237,981864992377716826),(1240,1134987379708313724),(1241,864771402066083904),(1242,1008886590141939808),(1243,837749804301860922),(1244,1135009372759793820),(1245,9298028310144627409052),(1249,1040449725382910154),(1251,1139543212648317098),(1252,139103322103961),(1253,139103322218696),(1259,3481903),(1261,102816485294234),(1270,132506721984685),(1271,132506252378321),(1272,12215238719),(1273,139104060407925),(1281,3547439),(1288,981890284366291008),(1294,8265010638717283434592),(1295,5756041755717075517537),(1297,10336018579),(1298,12550611091),(1308,1058470170803527855),(1310,83570467921944),(1311,14698602643),(1329,927847088032440384),(1331,121508115734677),(1333,927821796849270862),(1335,9150670557827942449320),(1337,131957100232815),(1338,1053965469784858720),(1341,1135039063399211180),(1342,1008886590611701856),(1346,12214722614),(1347,55616786497414924738887814),(1348,3449203),(1355,14429937811),(1360,120409074057386),(1363,981890281547505754),(1369,3121529),(1379,9150670557827942711496),(1380,819754099772031030),(1382,15101264077),(1384,2170465435547780508135207559380998),(1386,1080966725309087856),(1389,477901379235328234814671306888),(1390,111830139837875022511693879),(1392,1008926723457204320),(1393,123709622509772),(1395,1035942827086372998),(1401,123708951339206),(1402,2040035),(1405,3481963),(1409,1116972981668593784),(1413,108202919603130169624551471),(1420,102266259734699),(1425,927827295346630734),(1426,123709890977992),(1428,123709488234700),(1433,15101296841),(1434,5387097863744825860121),(1439,981886983818403975),(1442,123709823754385),(1485,8670987648019868237962),(1486,132506990485703),(1491,1139544861982859464),(1499,106114684625049),(1500,869294794916208694),(1503,8117522241875204046988),(1508,1085484072322023622),(1521,132506990543021),(1522,123709286916241),(1524,981886983012835344),(1535,864793943195304033),(1538,1085497266998477000),(1543,8670987639222433071242),(1553,8265109701964690702432),(1565,1053941280395296874),(1566,5756041752418271895617),(1568,69518621698681120282239015),(1571,8043618171438351753274),(1572,11437499272096421175334),(1574,1135039063265132714),(1581,8486511180284925698087),(1582,11437499272096421175318),(1590,85772108693569),(1597,12550643862),(1598,1085496717980573866),(1603,6863008549519725232191),(1605,8080511673882777952319),(1608,837755302262349882),(1612,105564861513792),(1613,14429667463),(1620,101716571013289),(1623,1008891537675518010),(1624,981899631557959818),(1626,11745247248),(1627,837755296490397713),(1628,14429692051),(1632,1053944579802652841),(1656,8892199938323725557814),(1661,123709823836367),(1662,1013431426891849943),(1671,16107626608),(1681,927840490828922958),(1691,1008905284121591904),(1692,6641602578040793202785),(1698,128656685785135),(1705,10537345171),(1709,1085496716705767594),(1710,123709555335313),(1712,123709554925713),(1726,963885233048445062),(1733,8670987648569691291822),(1736,15975375797879564525606),(1742,132506252345520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf63af82770529 0x9ac3c8802f046d 0x213430b8bb905ee 0xb442e800304ce) (w 0x1edc3c98133108a 0x106c01e402f803a 0xbc42b80c10066 0xbdc5dc826b0f22)) (q (w 0x4cc4228a85036e 0x1e4c133884d0c2e 0x2174001801d0f6e 0x1c2c0c3402f805a) (w 0x142c06083a70e7a 0x9dc4298787008e 0x2ee40be8207104a 0x6dc42387fd10b6))) (q (q (w 0x185c0198a850836 0x21740018267109a 0x33c442b81ed005a 0x1e4c0998845005e) (w 0xd400e87b7004e 0xbe0c5809a804f 0xb401781c91591 0x102a017c0270006)) (q (w 0x46c23d820703de 0x212442b857d1772 0x4cc1d883c1108a 0x216c3c98477130a) (w 0xbc6b084d509b2 0xc016885d036e 0xbe013801d0f6e 0x26141d8807f1091)))) (q (q (q (w 0x6dc26a84d908ee 0x216c001802d10ba 0x87c26a4033804e 0x1e445dc40358006) (w 0x35843c98133108a 0xcc00e87b70006 0x9c017803510ae 0xbe18f8002804f)) (q (w 0x743db8027109e 0x1e4c2af884a804f 0x7401787b68067 0x4cc019402f909e) (w 0x743db8003108a 0x9c00182cf005e 0x129c1d88b288007 0x52200eccfb130a))) (q (q (w 0x167c44540278b82 0xb7409c8be8805f 0x129418440339422 0xffc00c847c806b) (w 0x2e421580e101ca 0xefc1e283690106 0x15bc134832f17c6 0xb5414d81c905b6)) (q (w 0x4201ec15702b6 0x11b401e4047825a 0xf6294801504b2 0x472025c5071191) (w 0x8bc568827103e2 0xf54568404f844e 0x96c2dc826d04e2 0x13bc17c830f009e))))) (q (q (q (q (w 0x11cc0b484650a06 0x8d435986c909be 0x2bec11d8a890e36 0x15c4d9404f8492) (w 0xd54038ccb900aa 0x54254803110fe 0x1f62f8870080ef 0x26d203fc0c31845)) (q (w 0x20e02a8cb900ae 0x17d40014089826e 0x1dc044840e812b 0x12a400a82d70062) (w 0x1e5c048841c80ef 0x1f7c3dd89cb024e 0x22603b8369094a 0x22463680910335))) (q (q (w 0x22603b8369094a 0x8b407580d103b1 0xb0c3ca8091838e 0x5743d180870f56) (w 0x11b42f885e70f4e 0x340168127002a 0x26e24a805b0112 0xb0c13c80910fb9)) (q (w 0x1fc43f6815d0fea 0xb423685f10bce 0x125402d8089001a 0x156c00a809b00ee) (w 0x28fc39d4091823e 0x12c402a801500ae 0x26e09580770122 0x174146858b0565)))) (q (q (q (w 0x4941168b2301d2 0x2a5c06187dd00be 0xb402b83350256 0x16c00a812b001a) (w 0x1dc048809b082a 0x28fc4da409b8112 0x2e6a04fc05700aa 0x2c641a785f103aa)) (q (w 0x3a4657805d038e 0x26d402f8125152e 0x16c02b82d500fe 0x5402a809f1192) (w 0x22404884770136 0x22420880148113 0x1fa2044c0770122 0x1bec3d087c5024e))) (q (q (w 0x1de03b80910112 0x189c149828f1439 0x34dc53387d88113 0x22417b82d505a2) (w 0x1dc00a80b9024a 0x640c681f48113 0x49453380dd01c2 0xbcc64840918172)) (q (w 0x287c024854914e6 0x3a453380dd0162 0x6744cd82448093 0x11d414385bb00b6) (w 0x5d450f804500c6 0x100402481250162 0x201c58c84ad0836 0x123c0c6821913e2)))))) (q (q (q (q (q (w 0xb440488d390052 0xbdc16a82c30c6e 0x34016807708ee 0x34e2016c2690112) (w 0xb4149828f05aa 0xb603b82690112 0xd44bf80930029 0xb601684a100ee)) (q (w 0x21ea01ac6e70491 0x12664c88290146 0x26ca044ca890475 0x4e44d94091987a) (w 0x472049c011136a 0x26da04dc2350d92 0xb8a050c1070216 0x105c00a40a583da))) (q (q (w 0x3461628700815b 0x8d206ac12103dd 0x942f881c11406 0x366169814481af) (w 0xc1c18189850601 0x2edc01d8d3681b7 0x9dc62d403b8e3a 0x68415b82b9045a)) (q (w 0x7b4106802514ea 0x213c0e388db0076 0xb1462d403b801a 0x9453a81a10572) (w 0x1b7c46d81ed041a 0x37e434800d038e 0x236c141822d056d 0x3442781c7004a)))) (q (q (q (w 0xe3c01d829e81cb 0x3438e8d3713da 0x21a40728cc101ca 0x37c17b80df0dbe) (w 0x37e161835c8077 0x2242072c2570429 0x1ba41c340e78be2 0xbec17c84e3048a)) (q (w 0x36207dc5830a62 0x366167820d091e 0xbf417f861f15b9 0x41e0f788908207) (w 0x161c08cc06d111d 0x187c0818325047a 0x39c08388990237 0x1840368994823f))) (q (q (w 0x39c08381d5089a 0x26a098c11f10c2 0x224c1a9888f0b0e 0x7b410688770262) (w 0x120445185a70c26 0x6bc51c82b50322 0x226412c811f10c2 0x47e073810703aa)) (q (w 0x223c2c380350701 0x167445180210c26 0xbec17c82b50322 0x861c981d51132) (w 0x47c010811b10c1 0x39c44c8259020e 0x10fc2848026806b 0x7742b181ed0b46))))) (q (q (q (q (w 0xa9c45088a31126 0x218407886190c4a 0x152c0ea8106804f 0x78c447819706a6) (w 0x1c7c37482fb070e 0xbfc28187211406 0x20ac2c4816905f2 0x46e0738899006a)) (q (w 0x225409c805f0f31 0x21dc6ad84cd1302 0x224c30b88a30586 0x24fc12480270236) (w 0x96c50189190ebe 0x162428187210d66 0x20ac0b482f905fe 0x47e0738899006a))) (q (q (w 0xe041c982c90595 0xbec4e3811f111e 0x96c013871f0dd2 0x280c48c875f0d66) (w 0x224c30b88a30e42 0x140c49f82490236 0x162417c82ff02d2 0x39c44c80351056)) (q (w 0x7dc1978798823f 0xb0c1c08877111e 0x7740f6808b0726 0x228c2b1811f032e) (w 0x9c08d88930c2e 0x1ba43af824904b6 0x246449f8a030d66 0x5a428187210e3e)))) (q (q (q (w 0xbe401a882b0b12 0x39c44c82ff05f6 0x1c8450181e2804f 0xbe42c481690a06) (w 0xd6073889905fe 0x20aa08dc5e71121 0xa2201ac03500da 0x2400785c1062a)) (q (w 0x179c07286110aa6 0x9cc45087bd087a 0x8242b2887704ea 0x16844518205041a) (w 0xbf417f89750b4e 0x2282072c02704d6 0xad443b827515ea 0x96448a8481041a))) (q (q (w 0x7ba08fc1af01ce 0x47c07288910042 0x22642c3802704b2 0x154c450402181ce) (w 0x228c43b861304ea 0x7b41c9808b05ee 0x1ba412481f30702 0x1c8438f893f1406)) (q (w 0x8441581690a06 0xbe401a888f0b0e 0x39c44c82ff05f6 0xe1a01ac02704d6) (w 0x140c38f86e905f6 0xbfc415858902d2 0x22e073889905f2 0x5bc2a986131145))))))) (q (q (q (q (q (q (w 0x289403486c081cb 0x39445082790f7a 0x223c6ad888f00c6 0x9240458035032e) (w 0xbfc0b48503127e 0x2264415858905f2 0x46201ac02701ce 0x21da010c0350042)) (q (w 0x46c4508275072a 0xe1a013c02704d6 0x2b1a01ac2fb05f2 0x6ec1a98bc9173a) (w 0x158c1268035111e 0x186431288a31126 0xc94124810301e2 0x1c7c38c893f0dd2))) (q (q (w 0x20ac2c481690a06 0xbe40108861004e 0x86073889905fe 0xaa4430834b1055) (w 0x8601081c705da 0x71c07d402781be 0x8444d802710c2 0xe041408536804f)) (q (w 0x1c6c3738afb09fa 0xbec17c823b0492 0x41a01ac58105fe 0x9c15480350686) (w 0x8444d80e71132 0xd6010844a804f 0x8141048241001d 0x1ac0f581a70d82)))) (q (q (q (w 0x14dc0af8165037e 0x1c6c57d81970a06 0xd411d82490132 0xbec17c82a300ca) (w 0x1604000889705fe 0x39c44c80211136 0x9c447828503a2 0xee409c87988003)) (q (w 0x14242d083b5112a 0xbe411d871b09fa 0x92457d85370a9a 0x427182ff050a) (w 0x2264010889b0b02 0x9c44782fb01ce 0xd41068876806b 0x14dc284854d0b46))) (q (q (w 0x92438d8afb09fa 0xa1400084e30476 0xbfc17d82f9004e 0x2264010889b0b02) (w 0x112c124400181ce 0xbb40b48503127e 0x226c2c080011056 0xbe407388990042)) (q (w 0xbe4585400185fe 0x444e857f05fe 0x8407388988043 0x9d408e86c31232) (w 0x22740fc82ed1142 0x17c444c40278002 0x364439040358042 0x179444c81690042))))) (q (q (q (q (w 0x7e42bf82ed004e 0x20ac000889d10ee 0x9e30981ee8043 0xbb411d871b0069) (w 0x9c000889d0afe 0x20ac44882c31146 0x187c04440218042 0xbb40f780278206)) (q (w 0x444e882b0afe 0x86448802110c2 0x218408381c7004d 0x444e88990af6) (w 0x400580208003 0x211a000c0e71122 0x644880010bea 0xd02010c0e906bd))) (q (q (w 0x1ba013c343035e 0x2b9c20c40358b6e 0x12040e580fd0b4e 0x17c40ea8545121a) (w 0x25c003848707ca 0xc14383802713b6 0xd0c02d83530bea 0xd407e8222804f)) (q (w 0x34c00384870be2 0xaec4ed8341012e 0xd4c1ac85f5060a 0x9e013834300b6) (w 0xd0c01384e91899 0x2cc02d8305021a 0x1c9c18240278686 0x30c4d8403580b6)))) (q (q (q (w 0x6c401a8065818e 0x184c1a18305004e 0xd630f86c6804f 0x271a035c39d09a9) (w 0x15c581408989d2 0x2d14571408b9972 0x26601381ee812f 0x344f8820d04fd)) (q (w 0x37e005835681a7 0x1254039831b09a9 0xb441038c8680e7 0x39616a800d05ee) (w 0x39e06f81ad06ae 0x1e52078c00d1915 0xa140f6820b0522 0xbdc06981c710de))) (q (q (w 0x9e40a487670e86 0x21bc43985c30a16 0x1ee4006884301a6 0x17c42f381c710d6) (w 0x71c0738875035a 0x34e1ab80df01e2 0xb840d680e50071 0x3414e80d3001a)) (q (w 0xe61638283002a 0x2302069ca3f1181 0x255446e84d50862 0x288c07980d308ee) (w 0x11f4196841881bf 0x2304072c431131e 0x1c04e808f0162 0x6c0f740b19446)))))) (q (q (q (q (q (w 0x23fc46085f1122e 0x233c058806d1392 0x2b5443780e901a6 0xe406f8a23000e) (w 0x4bc02f87a68037 0x288c07988dd0fe2 0x4bc3d340b18036 0xbcc2dd802500ba)) (q (w 0x21bc07488c103de 0x3cc3f8800715aa 0x237468788571446 0x6e01c80b10036) (w 0x2ca2058c2f303dd 0xe40f040d381de 0x39e01c81de81bf 0x1d12077c03904c1))) (q (q (w 0xe40ec40f18072 0x30601c80c081e7 0x8ea07dc0390469 0xe412240fd8072) (w 0x41e01c82488207 0x9208cc0010cc9 0xe423d40258072 0x47601c88048237)) (q (w 0x50208fc0391041 0xe407541318002 0x4ee000868a81d7 0x58a0a0c0390449) (w 0x408041578072 0x2d601c80b48003 0x35a027c039009d 0xe404d40d78072)))) (q (q (q (w 0xe601c81948137 0xfa2080c4c10209 0x1c5c0e640d581aa 0x56e0068448820b) (w 0xa7a0aec5870645 0xbdc38e85a70326 0x1b43cd415f841a 0x1c7407f416380ba)) (q (w 0x1e9c0b8820d05a6 0x58c2c3857d0e1a 0x33426085330df6 0x2c8a0b2c05d026a) (w 0x1b443c416f80be 0x5ce09a816282e3 0x32d41868cb91af9 0x57c38e814500ce))) (q (q (w 0x1e9c02885e5041a 0x161c2be87a50e1a 0x340b9837f0b06 0x59402e85330df6) (w 0x14609a80cd0982 0x5340c78ab30345 0x9dc2a688b51166 0x33414f85590752)) (q (w 0x1c7416b85e5001a 0x22ba0a2c21d0d32 0x162c321814500be 0x22aa0a2c0250afe) (w 0x16242c5814500be 0x34001816f004a 0x144012858b019a 0x51402f8a62828b))))) (q (q (q (q (w 0x520a2c051026e 0x1a4008814d9972 0x51437d879b00c6 0x4d402880250b16) (w 0x5343534051819a 0x342066c06300a2 0x162403180cd1aa6 0x3360368069004a)) (q (w 0x346535857d0e21 0x36403080671aa6 0xb3c0428d2281b3 0x942c585bb05a6) (w 0x2342ac40d981b2 0x1c740ae829f1952 0x1f2410685e505ee 0x160c2c380250f96))) (q (q (w 0x28f43df87cd0b16 0x3402880cd01b2 0x3362be879a811b 0xac42da866d0291) (w 0x190c26e80cb045a 0x160c0b140cb98fa 0x1eac06587a5006e 0x7144f6850905aa)) (q (w 0x160c03687e28197 0x76c01240d9806e 0x19f41148c49055a 0x170c0a4876b0d66) (w 0x3643f78075045a 0x32c09787f50fee 0x32440e781c514de 0x84c4f682bf0a12)))) (q (q (q (w 0xa3c14b8d3905aa 0x34001864304d6 0x1d604686fb010a 0x1f8c03480a9150d) (w 0x2b401040a98df6 0xc44543846f0f3e 0x9dc03487ab045a 0x1e943cd85e50916)) (q (w 0x2a409787a30f5a 0xb4415e82551922 0x84c2c585891a72 0xe5417b8025006e) (w 0x34001808500ea 0x92010c08d0df6 0x1e9c2bf857d02c6 0x90c3f840758042))) (q (q (w 0x2340108075025e 0x15f40b880248043 0x6e203ac8870afe 0x28fc19a4085981e) (w 0x108c0ab408d80ae 0x55a054c7ab0562 0x22c4d884230b86 0x9c054805700aa)) (q (w 0x340018cb905ae 0x22e0f7813500a2 0x2ac09280e905e5 0x1acc16187dd18ba) (w 0x16c07880fb0fee 0x26443fa808d04f2 0x1440f7808b0df6 0x14600680030256)))))))) (q (q (q (q (q (q (q (w 0x8b462480cf01dd 0x23617380248117 0x22a028c5e700a1 0x1bea054c6b302d2) (w 0x46a056c4c10822 0x1f4416b87d30ba2 0x130408785e70042 0x7bc02880ad0672)) (q (w 0x14610787c48043 0x32e403180691369 0xb8c2f888d8815b 0xec05788dc8197) (w 0x7ba01dc86911b6 0x316c07d86b30116 0x19c012858b0be2 0x3d443482dd136a))) (q (q (w 0x3400180f701f2 0x2b44548cb900a2 0x2cc01d408b8042 0xb5c47180830f42) (w 0x18401280450086 0x22a4045812500fe 0xee1608021015a 0x1fe02b8a9714f9)) (q (w 0x22a4012858b0161 0x21a4025805f00ba 0x49c3d0809f00fe 0x34001803b0fd2) (w 0x25a01dc02100a2 0x19c2025c19b0c8a 0x67c2da811909e6 0x22e09f822d0332)))) (q (q (q (w 0x21cc43a827901e1 0x67c0a1808a812f 0x59c0b080970332 0x280c54480e701be) (w 0x3f412081ef0836 0x16ec00784d901f6 0x87410b821100f6 0x12c0ad867303da)) (q (w 0x44c02f80810bce 0x1c0405480fa8097 0x362c53585f10b16 0x7bc30f81110eba) (w 0xc51f80a10296 0x12a03dc0e903a2 0x34001807b0abe 0x15c01d802100a2))) (q (q (w 0x1ee2f387568097 0x187c11680f304f2 0x26dc535858b03de 0x49405580c300be) (w 0x14400680030096 0x492025c0570042 0x2060868aa107be 0x34045c34103dd)) (q (w 0x2a5c0a38a97012f 0x46c03d409f80ae 0x29ac2c581ef0906 0x26ac16189b100be) (w 0x115454b81470102 0x1540258057013e 0x1ee65b87948097 0x6a435780ed0161))))) (q (q (q (q (w 0x104022800d0006 0x144025811500f6 0x179c043409f8042 0x27c246822d01e6) (w 0xc08a812700f6 0x12c0108051001a 0x27e02081250156 0x3cc13c85e70fe9)) (q (w 0xc03d861f045a 0x79c5df40a9801a 0x5a413140ad884e 0x27bc05980d70282) (w 0x135426c85f10946 0xcec07d8a03015a 0xc04f81ef0152 0x7440108051001a))) (q (q (w 0xec09280ab0096 0x104022803f0086 0x2a62f8846a813f 0x2ca204fc063013e) (w 0x1fb41da831706ca 0x2ae3f187f10fde 0x2ca2054c01d0151 0x1e9c4b183b515e6)) (q (w 0x2a405581270f36 0x162c2bf80370b12 0x270c118403783a2 0x10bc229816d0432) (w 0x260427c8d9d085a 0xf243d340a9876a 0x21c07587a28157 0x106c21789c30f56)))) (q (q (q (w 0x135c26c853b06de 0x56a043c0d31652 0x14ec2f387a3014a 0x21c1d589970be2) (w 0x14f417187ec810f 0x2961d589970be2 0x1fd43f6827901d5 0xdbc20d842f1386)) (q (w 0x2ca426b84d90a7a 0x49c0fd80a501a6 0xc05480ab010e 0xec0108051001a) (w 0x9dc3f640878096 0x14f43fb82e3016a 0xadc3f740a583f6 0x2940f7822d04ba))) (q (q (w 0x2be3c6842f15c6 0x7bc01685e70149 0xc3c680af09aa 0x12c03d803b001a) (w 0x1eaa052c02100a2 0xb42f387ad0236 0xb626a847703de 0x2be0ad82211371)) (q (w 0xbac2e08be902ad 0xadc3d240cf974e 0xdd4067822d04ba 0x2bc32280d31292) (w 0x10b42178ae30f56 0x49c016841b084e 0x34001858d014a 0x1ec01d803703a2)))))) (q (q (q (q (q (w 0xb601080510096 0x2b8c48983791809 0x2cfc64d40a5885a 0x29456683d300de) (w 0x21c01680ab09f2 0x74401d802100a2 0x4ea016c09f0096 0x21e43785cf0b9a)) (q (w 0x37c09e800110ea 0x30439e82f703da 0x633980fb1406 0x2ec0cc819f0261) (w 0x29607d867d055e 0x21d4400816b010d 0x5f40a88013014a 0xb7c0ab8001053e))) (q (q (w 0x3043af873d001a 0x5f405240018ce6 0x21cc47381e90026 0xb4c33980010eae) (w 0x5dc07482d7059e 0x79c07180db0726 0x10b42178ae304ce 0x32e4006841b084e)) (q (w 0x19408d826e8003 0x35419385e70832 0x128c4c281ef092e 0x135426c801708ee) (w 0xdc0168cb90002 0x1440068003013e 0x6025803b0042 0x2d2009c3e10f59)))) (q (q (q (w 0x7bc2fc811b0906 0x4c055857f0d5e 0x12c00082c10586 0x202016c02100a2) (w 0xde0868c9b028e 0x43401b8043012d 0x46c0094037952e 0x11dc19f8d450582)) (q (w 0x18c23684f903de 0x326c0374081801a 0x106c23580f0810f 0x48c01184190be2) (w 0x4c04bc1d100de 0x74404380f704fa 0x7bc006800304f2 0x204054846d09f2))) (q (q (w 0x12c0108051005a 0xb601d8001006e 0x179c01bc1d70fe9 0xb4025802100a2) (w 0x472000c0010582 0x208c61d82f703da 0x442a382d7053e 0x51c535815502a2)) (q (w 0xdb403387110296 0x2b8c07180db06ea 0x32e4006842d085e 0xb61698061003a) (w 0x26c43b880bf0eb9 0x34406086ef0eae 0x75403385e70e22 0x125c1ad89ef004e))))) (q (q (q (q (w 0x11dc0f784a30be2 0x135456684d9002e 0x32e400e8061005a 0x49c066811a803b) (w 0x56c10680ab016a 0x1dc00985e7006e 0x94005801d03de 0x11dc01080510002)) (q (w 0x94036803b09aa 0x158405a402d8002 0x33f405581ef0d5e 0x34c26b815f0026) (w 0x10bc01b800b00f6 0x1440068003003a 0x4012802d0042 0x27cc0ab404b8076))) (q (q (w 0x14a03dc44b036a 0x1ec217842d084e 0x49c3f740538836 0x79408f85490f4a) (w 0x14c009815b03da 0x244c4a483750156 0x1b402583930776 0x109c2178ae3006e)) (q (w 0x34001801d005a 0x2c01d802100a2 0x9402e8001004a 0x162417940018002) (w 0x17c41618701136e 0xa4c3ec401d804a 0x86047800f176e 0x3a402080690039)))) (q (q (q (w 0xb5c014401d9306 0x7403784c90012 0x260c02080b90042 0xb44006800305aa) (w 0x2b82004c1ef0002 0xb5c0898a1f00e6 0x2c16a80670042 0x10405c81ef0012)) (q (w 0x2600082d11306 0x16fc01080b1136d 0x17c16182d5004a 0xb44004805d00ae) (w 0x10405c800d0006 0x26000898301d2 0x92a00ec117150d 0x95407080dd086a))) (q (q (w 0xa3c0ac80b90e3a 0x744dd40298002 0x94046800b091e 0x842f8870105c6) (w 0x2e417b81ed0392 0x7601389830082 0x131c20d84d51369 0x162408d80f108ee)) (q (w 0x9ac17a81eb004a 0x1c0414b8757028e 0x34149817b1362 0x311c05f886c8043) (w 0xbcc3b8887310ea 0x9448b801b0662 0x7140f58a6f0a8a 0x354c00782f5039e))))))) (q (q (q (q (q (q (w 0x5ec0108a97147e 0x3a402085f109d2 0x7414b82931306 0xc00481ef0052) (w 0xba2007c001001a 0xbd40e78a6f05e6 0x11ac060875f04d6 0x9c07485c30be2)) (q (w 0x22cc2c582f28037 0x26ec074801b10e6 0x7621881fe8037 0xcf427480850165) (w 0x242c10d81050706 0x4bc08187f70dd2 0x22d447183a10b16 0x7bc01380410f5a))) (q (q (w 0x9403480570012 0x3c00c801d00ce 0x44c180b90052 0xbdc16984c88043) (w 0x119c5cd81c103da 0x260c020800d0436 0x17c4033802500d2 0xafc264402d89d2)) (q (w 0x260c0168b3f15b6 0xb600c80070172 0xa4c14b801b0991 0x260c08680f91376) (w 0x6e033802500d2 0x17c44eb846b020d 0x94010801b005a 0xa4007806700d2)))) (q (q (q (w 0x400481ef004e 0x482000c00d0006 0x4e447140098356 0x9d400480970f5a) (w 0x17d42f38003005e 0x1c00280010146 0x15c0338025018e 0x4940f780690032)) (q (w 0x15c13480c71216 0x32c00140078002 0x1e8443f81f70bea 0x260008033004a) (w 0x42f8893d0145 0x3e00182e3001b 0x28c006804f0805 0xf40d9808903de))) (q (q (w 0x162c002800f02f2 0x2a9c019802504a6 0x242fa80030002 0x9a4485821b000e) (w 0x15c0338001003a 0x31c09280690032 0x9a416c8006800b 0x400282510862)) (q (w 0x1600c8057018e 0x9c02d807700d5 0x135413e8124800f 0xc62004c0c70832) (w 0x2b8c216816d06f2 0x65c05b84d6801b 0x3427c817901ce 0x2b8c00380fb1406))))) (q (q (q (q (w 0x702003c0010a66 0xd0c03380250bea 0x2c9427c81790e4e 0x3ec501842d018e) (w 0x1a423580070686 0x8c0048067004a 0x400280570a66 0x13c3d1400d8be2)) (q (w 0xc3cd879f0f4a 0x3405185f50266 0x83c00480070686 0x1a4299802508d6) (w 0x402b80670046 0x1f7a002c5f1000a 0x1e6368797024e 0x1352002c00503dd))) (q (q (w 0x46a004c49704ce 0x31b4009803700ea 0xf4c0f78be50bce 0x2b3426c84770922) (w 0x36000820f09aa 0x2f41a88c6d1365 0x342138ae319fa 0x2400f8a3f000a)) (q (w 0x409280b90192 0x17c46ae846a8013 0xa6402e8431004a 0x4b409482f30022) (w 0x28439d800303de 0x42c07c85f50a46 0x14000800901d2 0x17c0684009947e)))) (q (q (q (w 0xc09680ff05e6 0x5540a9815109f2 0x17d429180a10e76 0x3a408580f904fa) (w 0x29c51f80050002 0x4a4123400d8012 0x3e51f80050e76 0x3c4c1805518d9)) (q (w 0x49c02a8796801f 0x1f7c4d98983041e 0x28fc0028001001e 0x2ccc0bb80e2801f) (w 0x242a009c983092e 0x4c00740198172 0x2600483db001a 0x26cc09b880d1215))) (q (q (w 0x28fc0028001136a 0x154299400d8012 0x24000800d0032 0x15404889b4801b) (w 0x14000800d04d2 0x252006c009147e 0x12fc2c581ef05e6 0x9436380e900be)) (q (w 0x494000826900ba 0x3e00083690172 0x405c81010555 0x310401c401380aa) (w 0x3ec50185f11736 0x162c0a3814b001a 0x174012800514d6 0x17c2fa80031972)))))) (q (q (q (q (q (w 0x20c007801300aa 0x32e40494013801e 0x2e411f8001000a 0x3c00980010a66) (w 0x4e003820e801f 0x940f785bb0235 0x1eb4008806100c6 0x11dc00281330f56)) (q (w 0x13405640199972 0x26ca00dc43101ea 0x10c40e9801b166a 0x42538cb909b6) (w 0x1c0e9401b800a 0x4a003c0010862 0x1c26c40138002 0x7400d8b28803b))) (q (q (w 0x260c03c81fe8037 0x4cc14c880d0862 0x26cc008815502a2 0x4665c80050002) (w 0x764c184f9029d 0x267c2f380190145 0x2b400b801d130a 0x944c1803f041e)) (q (w 0x4403080f500c6 0x392008c01b0002 0x2740478419071a 0x2e409280410226) (w 0x6c00880070026 0x1e007800d000a 0xac2fa81550535 0xffc0d583dd01c2)))) (q (q (q (w 0xedc1e18be508fa 0x10c42f380050002 0x4621884d90172 0x222c4468a630235) (w 0x1fdc2c5811a8027 0x4c09487f50fc6 0x34c26b847703ce 0x7bc012842f0002)) (q (w 0x4410784d900ba 0xf740fe401380be 0x151c61d40178186 0x1c440fc8a7b12a6) (w 0x5540a981511362 0x26cc0a58147136e 0x66c02e8025002e 0xe4c002800117ca))) (q (q (w 0x2b8c1e183c7076e 0x4c1db83bd1962 0x154003800f001a 0x241954007800e) (w 0x7bc02c80348013 0x1c00480070002 0x2a5c1b0809a800f 0x9cc00381250192)) (q (w 0x12409280c90006 0x11402180b9041e 0x42402a812502f2 0x942dd8a970002) (w 0x1ba001c0070016 0x2600280070016 0x940fc82e300f9 0x26cc17287110016))))) (q (q (q (w 0x1c0028001152e 0x4433b82cd0132 0x400189b30012 0xe0038a97000a) (w 0x31463d80f100c9 0x12a40f7841b0eae 0x8ac26c87850cee 0x242c583c70022)) (q (w 0x44d985f514d6 0x2c0128a97000a 0x22a001c003000e 0x42409280430192) (w 0xe0038a970006 0x31ec02f8b351019 0x2a5c00180631366 0x260028001000e))) (q (q (w 0x19dc39d8011008d 0xc03189b30012 0x1c54b80050002 0x1fc5ff81248007) (w 0x41b482690172 0x160018007000a 0x14cc041813700e1 0xc002821b0062)) (w 0xa8001000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h71 h79 h94 h95 h97 h111 h114 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3985,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1202,(R u98 Z2154 98),(R Z3092 u59 59)⟩,⟨⟨Z406,Z4071,Z406,Z406⟩,Z1413,Z2335,Z3359⟩,⟨⟨Z653,Z4165,Z653,Z653⟩,(R u34 (R Z1729 u2 2) 34),(R Z2619 u59 59),Z3756⟩,⟨(R u18 Z981 18),Z1979,(R u63 Z2817 63),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4014,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1231,Z2240,(R u63 Z3138 63)⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,Z1445,Z2367,Z3539⟩,⟨(R Z719 u80 80),Z1799,Z2680,Z3792⟩,⟨Z1038,Z2020,(R (R Z2906 u119 119) u128 128),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4033,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1288,Z2267,(R u63 Z3236 63)⟩,⟨⟨(R u79 Z550 79),(R Z4120 u43 43),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u94 Z1529 94),Z2435,Z3613⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,Z2745,Z3828⟩,⟨(R u18 Z1089 18),Z2054,Z2965,(R Z3929 u43 43)⟩⟩,⟨⟨⟨(R u79 (R u71 Z340 71) 79),Z4051,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,(R Z1367 u59 59),Z2300,(R u63 Z3273 63)⟩,⟨⟨(R Z614 u80 80),Z4139,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u94 Z1552 94),Z2511,Z3680⟩,⟨Z922,Z1905,Z2779,Z3859⟩,⟨(R Z1154 u7 7),Z2097,(R Z3017 u114 114),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1215,(R u98 Z2161 98),(R u123 Z3099 123)⟩,⟨⟨(R u1 Z426 1),Z4076,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1426,Z2343,Z3427⟩,⟨(R u79 Z658 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3761⟩,⟨(R u82 Z1000 82),Z1985,(R u63 Z2824 63),Z3886⟩⟩,⟨⟨⟨Z175,Z4019,Z175,Z175⟩,Z1242,Z2252,Z3194⟩,⟨⟨(R Z510 u66 66),Z4105,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1467,Z2371,Z3553⟩,⟨(R u16 Z789 16),(R u98 Z1827 98),Z2693,Z3803⟩,⟨Z1053,Z2031,(R Z2911 u128 128),Z3915⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4038,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1308 18),Z2272,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z557 79),Z4124,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u94 Z1534 94),Z2449,Z3619⟩,⟨(R u82 (R u65 Z864 65) 82),Z1868,(R (R Z2750 u119 119) u125 125),Z3832⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2058,Z2971,Z3934⟩⟩,⟨⟨⟨(R u79 (R u71 Z344 71) 79),Z4056,(R u79 (R u71 Z344 71) 79),(R u79 (R u71 Z344 71) 79)⟩,(R Z1388 u95 95),Z2311,Z3319⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R u63 Z1566 63),(R (R Z2538 u97 97) u114 114),Z3686⟩,⟨Z935,(R u34 Z1917 34),Z2787,Z3863⟩,⟨(R u71 Z1167 71),(R Z2112 u97 97),(R u127 (R u123 Z3051 123) 127),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4000,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1222,(R u123 Z2204 123),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4081 u43 43),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1433,Z2356,Z3488⟩,⟨Z664,(R Z1768 u43 43),Z2655,Z3771⟩,⟨(R u82 Z1010 82),(R (R Z2005 u111 111) u119 119),Z2880,Z3900⟩⟩,⟨⟨⟨Z187,Z4024,Z187,Z187⟩,Z1254,Z2256,(R Z3201 u30 30)⟩,⟨⟨(R u79 Z539 79),Z4111,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1471 u30 30),Z2377,Z3577⟩,⟨(R u16 Z793 16),(R u98 Z1837 98),Z2700,Z3809⟩,⟨Z1069,Z2042,Z2922,Z3920⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4042,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1328 82),Z2280,(R u63 Z3265 63)⟩,⟨⟨(R u16 Z572 16),Z4130,(R u16 Z572 16),(R u16 Z572 16)⟩,(R u94 Z1539 94),Z2472,Z3635⟩,⟨(R u82 Z901 82),Z1887,Z2756,Z3839⟩,⟨Z1129,Z2064,Z2990,Z3938⟩⟩,⟨⟨⟨Z353,Z4062,Z353,Z353⟩,Z1399,(R (R Z2325 u111 111) u125 125),Z3327⟩,⟨⟨Z638,Z4157,Z638,Z638⟩,(R u16 Z1623 16),(R u34 (R u18 Z2560 18) 34),Z3704⟩,⟨Z950,(R u98 Z1937 98),Z2799,Z3873⟩,⟨Z1187,(R u34 Z2122 34),(R u127 (R u123 Z3061 123) 127),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4010,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1226,(R Z2218 u111 111),(R u63 Z3128 63)⟩,⟨⟨(R u65 Z447 65),Z4091,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1440,Z2361,Z3498⟩,⟨Z704,Z1790,Z2670,Z3786⟩,⟨Z1025,Z2016,Z2897,Z3904⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4029,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1282,Z2261,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u79 Z545 79),(R Z4115 u43 43),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u94 Z1481 94),Z2381,Z3593⟩,⟨(R u16 Z797 16),(R u98 Z1841 98),Z2722,Z3817⟩,⟨Z1075,Z2047,(R Z2938 u59 59),Z3924⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4047,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1341,Z2287,(R u63 Z3269 63)⟩,⟨⟨Z607,Z4135,Z607,Z607⟩,(R u94 Z1545 94),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3642⟩,⟨(R u82 Z907 82),Z1898,Z2763,Z3847⟩,⟨Z1140,(R Z2086 u43 43),Z3003,Z3943⟩⟩,⟨⟨⟨(R u71 Z386 71),Z4067,(R u71 Z386 71),(R u71 Z386 71)⟩,Z1404,Z2330,Z3335⟩,⟨⟨(R u79 Z648 79),Z4161,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u34 (R u1 Z1663 1) 34),Z2597,Z3737⟩,⟨Z966,(R u98 Z1948 98),(R u63 Z2808 63),Z3877⟩,⟨Z1191,(R u98 Z2145 98),Z3071,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1210,(R u98 Z2157 98),(R Z3093 u59 59)⟩,⟨⟨(R u1 Z417 1),Z4073,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1421,Z2339,Z3392⟩,⟨⟨Z654,Z4166,Z654,Z654⟩,(R u98 Z1735 98),(R Z2620 u59 59),Z3758⟩,⟨(R u18 Z985 18),(R Z1982 u7 7),(R u63 Z2820 63),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4016,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1235,Z2242,(R u63 Z3139 63)⟩,⟨⟨Z489,Z4101,Z489,Z489⟩,Z1447,Z2368,Z3540⟩,⟨(R u79 (R u71 Z761 71) 79),(R u34 Z1800 34),Z2690,Z3793⟩,⟨Z1039,Z2021,(R (R Z2907 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4034,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u18 Z1290 18),Z2268,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z551 79),(R Z4121 u43 43),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u94 Z1530 94),Z2436,Z3614⟩,⟨(R u18 (R u1 Z840 1) 18),Z1862,(R (R Z2747 u119 119) u125 125),Z3829⟩,⟨(R u82 Z1103 82),Z2055,Z2966,Z3930⟩⟩,⟨⟨⟨(R u79 (R u71 Z341 71) 79),Z4053,(R u79 (R u71 Z341 71) 79),(R u79 (R u71 Z341 71) 79)⟩,(R u123 Z1376 123),Z2302,(R u63 Z3274 63)⟩,⟨⟨Z615,Z4140,Z615,Z615⟩,(R u63 Z1557 63),Z2513,Z3682⟩,⟨Z924,(R u34 Z1906 34),Z2781,Z3860⟩,⟨(R Z1155 u7 7),Z2102,(R u127 (R u123 Z3045 123) 127),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3995 u43 43),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1216,(R u98 Z2163 98),(R u123 Z3100 123)⟩,⟨⟨Z429,Z4077,Z429,Z429⟩,Z1427,Z2345,Z3428⟩,⟨(R u79 Z659 79),Z1746,Z2652,Z3762⟩,⟨(R u82 Z1007 82),(R u71 Z1988 71),(R u63 Z2826 63),Z3895⟩⟩,⟨⟨⟨Z184,Z4020,Z184,Z184⟩,Z1247,Z2253,Z3198⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,(R Z1468 u30 30),Z2374,Z3572⟩,⟨(R u16 Z790 16),(R u98 Z1828 98),(R Z2695 u114 114),Z3805⟩,⟨Z1058,Z2039,Z2912,Z3916⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4039 u43 43),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1316 82),Z2273,(R u63 Z3245 63)⟩,⟨⟨Z562,Z4127,Z562,Z562⟩,(R u94 Z1535 94),(R u16 Z2450 16),Z3620⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,(R (R Z2752 u119 119) u125 125),Z3833⟩,⟨(R u82 Z1115 82),Z2059,Z2975,Z3935⟩⟩,⟨⟨⟨(R u71 Z345 71),Z4059,(R u71 Z345 71),(R u71 Z345 71)⟩,Z1394,Z2320,Z3320⟩,⟨⟨Z624,Z4154,Z624,Z624⟩,(R u63 Z1568 63),(R (R Z2539 u97 97) u114 114),Z3688⟩,⟨Z936,(R u34 Z1922 34),Z2788,Z3864⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2114 u97 97),(R u127 (R u123 Z3055 123) 127),Z3953⟩⟩⟩,⟨⟨⟨⟨Z88,Z4005,Z88,Z88⟩,Z1223,(R u123 Z2206 123),(R u63 Z3125 63)⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1437,Z2357,Z3489⟩,⟨Z669,Z1777,Z2656,Z3773⟩,⟨(R u82 Z1011 82),Z2011,Z2881,Z3901⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4025,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1259,Z2257,(R u94 Z3221 94)⟩,⟨⟨Z542,Z4112,Z542,Z542⟩,Z1473,Z2378,Z3579⟩,⟨(R u16 Z794 16),(R u98 Z1838 98),Z2707,Z3810⟩,⟨Z1070,Z2043,(R Z2933 u59 59),Z3921⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4044,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1329 82),Z2281,(R u63 Z3266 63)⟩,⟨⟨Z595,Z4131,Z595,Z595⟩,(R u94 Z1540 94),(R (R Z2482 u111 111) u128 128),Z3637⟩,⟨(R u82 Z902 82),Z1892,Z2757,Z3840⟩,⟨Z1130,Z2070,Z2991,Z3939⟩⟩,⟨⟨⟨(R Z376 u7 7),Z4063,(R Z376 u7 7),(R Z376 u7 7)⟩,Z1400,(R (R Z2326 u111 111) u125 125),Z3328⟩,⟨⟨(R u79 Z645 79),Z4158,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1628 u30 30),(R u34 (R u18 Z2561 18) 34),Z3706⟩,⟨Z961,(R u98 Z1942 98),(R Z2802 u114 114),Z3874⟩,⟨Z1188,(R u34 Z2125 34),(R u127 (R u123 Z3062 123) 127),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4011,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1227,Z2223,(R u63 Z3135 63)⟩,⟨⟨(R u65 Z449 65),Z4093,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1442,Z2362,Z3517⟩,⟨(R u94 Z707 94),(R Z1794 u97 97),Z2673,Z3787⟩,⟨Z1027,Z2017,Z2898,Z3906⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4030,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1283,Z2262,(R u63 Z3232 63)⟩,⟨⟨Z546,(R Z4116 u43 43),Z546,Z546⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z2385 63),Z3594⟩,⟨(R u16 (R Z802 u15 15) 16),Z1850,Z2724,Z3823⟩,⟨Z1076,Z2051,Z2946,Z3925⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4048,(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1363 u59 59),Z2289,(R u63 Z3270 63)⟩,⟨⟨Z611,Z4136,Z611,Z611⟩,(R u94 Z1546 94),(R (R Z2487 u80 80) u128 128),Z3644⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),Z2767,Z3849⟩,⟨Z1142,Z2091,Z3004,Z3944⟩⟩,⟨⟨⟨(R u71 Z389 71),(R Z4068 u43 43),(R u71 Z389 71),(R u71 Z389 71)⟩,Z1407,Z2331,Z3337⟩,⟨⟨Z650,Z4162,Z650,Z650⟩,(R u34 (R u1 Z1666 1) 34),Z2598,Z3738⟩,⟨Z967,(R u98 Z1949 98),(R u63 Z2811 63),Z3879⟩,⟨Z1192,(R u98 Z2148 98),Z3085,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3988,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1212,(R u98 Z2158 98),(R Z3094 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4074,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1423,Z2341,Z3403⟩,⟨⟨(R u79 Z656 79),Z4167,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u98 Z1736 98),(R u123 Z2629 123),Z3759⟩,⟨(R u82 Z997 82),(R Z1983 u7 7),(R u63 Z2821 63),Z3884⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4017,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1236,Z2243,(R u63 Z3140 63)⟩,⟨⟨Z492,(R Z4103 u43 43),Z492,Z492⟩,Z1464,Z2369,Z3542⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1802 34),Z2691,Z3794⟩,⟨Z1043,Z2028,(R (R Z2909 u119 119) u128 128),Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4035,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u18 Z1297 18),Z2269,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z555 79),(R Z4122 u43 43),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u94 Z1532 94),Z2446,Z3616⟩,⟨(R u82 (R u65 Z859 65) 82),Z1866,(R (R Z2748 u119 119) u125 125),Z3830⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2056,Z2968,Z3931⟩⟩,⟨⟨⟨(R u71 Z342 71),(R Z4054 u43 43),(R u71 Z342 71),(R u71 Z342 71)⟩,(R u123 Z1377 123),Z2307,Z3317⟩,⟨⟨(R Z616 u80 80),Z4147,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u63 Z1560 63),Z2525,Z3683⟩,⟨Z926,(R u34 Z1910 34),Z2782,Z3861⟩,⟨(R u71 Z1158 71),Z2103,(R u127 (R u123 Z3049 123) 127),(R Z3950 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3996 u43 43),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1217,Z2166,(R u123 Z3105 123)⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1428,Z2348,Z3469⟩,⟨(R u79 Z660 79),Z1752,Z2653,Z3763⟩,⟨(R u82 Z1008 82),(R u71 Z1991 71),Z2859,Z3896⟩⟩,⟨⟨⟨Z185,Z4022,Z185,Z185⟩,Z1248,Z2254,(R Z3199 u30 30)⟩,⟨⟨Z515,Z4109,Z515,Z515⟩,(R Z1469 u30 30),Z2375,Z3574⟩,⟨(R u16 Z791 16),(R u98 Z1829 98),(R Z2696 u114 114),Z3806⟩,⟨Z1063,Z2040,Z2917,Z3917⟩⟩,⟨⟨⟨Z282,Z4040,Z282,Z282⟩,(R u94 (R u82 Z1319 82) 94),Z2276,(R u63 Z3246 63)⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,(R u94 Z1536 94),(R u16 Z2453 16),Z3632⟩,⟨(R u18 Z890 18),Z1881,Z2753,Z3835⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2060,Z2977,Z3936⟩⟩,⟨⟨⟨(R u79 (R u71 Z346 71) 79),Z4060,(R u79 (R u71 Z346 71) 79),(R u79 (R u71 Z346 71) 79)⟩,Z1395,(R (R Z2323 u111 111) u125 125),Z3324⟩,⟨⟨Z628,Z4155,Z628,Z628⟩,(R u63 Z1571 63),(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨Z938,(R u98 Z1932 98),Z2793,Z3866⟩,⟨Z1182,(R Z2115 u97 97),(R u127 (R u123 Z3056 123) 127),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1224,(R u123 Z2210 123),(R u63 Z3126 63)⟩,⟨⟨(R u65 Z443 65),Z4085,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1438,Z2358,Z3495⟩,⟨Z671,Z1781,Z2664,Z3774⟩,⟨(R u82 Z1012 82),Z2013,Z2883,Z3902⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4026,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1273,Z2258,(R u94 Z3222 94)⟩,⟨⟨(R u79 Z543 79),Z4113,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u94 Z1478 94),Z2379,Z3589⟩,⟨(R u16 Z795 16),(R u98 Z1839 98),Z2710,Z3813⟩,⟨Z1072,Z2045,(R Z2934 u59 59),Z3922⟩⟩,⟨⟨⟨(R u79 (R u71 Z328 71) 79),Z4045,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,(R u94 (R u82 Z1331 82) 94),Z2283,(R u63 Z3267 63)⟩,⟨⟨Z600,Z4132,Z600,Z600⟩,(R u94 Z1541 94),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3639⟩,⟨(R u82 Z903 82),Z1893,Z2761,Z3841⟩,⟨Z1133,Z2083,Z2992,Z3941⟩⟩,⟨⟨⟨(R u71 Z383 71),Z4064,(R u71 Z383 71),(R u71 Z383 71)⟩,Z1401,(R (R Z2328 u111 111) u125 125),Z3331⟩,⟨⟨(R u79 Z646 79),Z4159,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u94 Z1643 94),Z2594,Z3733⟩,⟨Z962,(R u98 Z1943 98),(R Z2804 u114 114),Z3875⟩,⟨Z1189,(R u34 Z2131 34),(R u127 (R u123 Z3063 123) 127),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4012,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1228,Z2235,(R u63 Z3136 63)⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1443,Z2363,Z3536⟩,⟨(R u94 Z716 94),(R Z1795 u97 97),Z2678,Z3789⟩,⟨Z1032,Z2018,Z2901,(R Z3907 u43 43)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4031,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1285,Z2265,(R u63 Z3234 63)⟩,⟨⟨Z547,(R Z4118 u43 43),Z547,Z547⟩,(R u94 Z1527 94),(R u63 Z2390 63),Z3595⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2726,Z3826⟩,⟨(R u18 Z1077 18),Z2052,(R u123 Z2952 123),Z3926⟩⟩,⟨⟨⟨(R u79 (R u71 Z334 71) 79),Z4049,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,(R Z1364 u59 59),Z2297,(R u63 Z3271 63)⟩,⟨⟨(R Z612 u80 80),Z4137,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u94 Z1548 94),Z2488,Z3647⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1901 u97 97),Z2768,Z3854⟩,⟨Z1151,Z2094,(R Z3015 u114 114),Z3945⟩⟩,⟨⟨⟨Z398,Z4069,Z398,Z398⟩,Z1410,Z2332,Z3339⟩,⟨⟨Z651,Z4163,Z651,Z651⟩,(R u34 (R u1 Z1668 1) 34),(R Z2615 u59 59),Z3739⟩,⟨Z970,Z1955,(R u63 Z2814 63),Z3880⟩,⟨Z1200,(R u98 Z2151 98),Z3086,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1213,(R u98 Z2160 98),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z424 1),Z4075,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1425,Z2342,Z3422⟩,⟨(R u79 Z657 79),(R u98 Z1739 98),(R Z2643 u119 119),Z3760⟩,⟨(R u82 Z998 82),(R Z1984 u7 7),(R u63 Z2823 63),Z3885⟩⟩,⟨⟨⟨Z172,Z4018,Z172,Z172⟩,Z1239,Z2250,Z3177⟩,⟨⟨(R Z509 u66 66),Z4104,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1465,Z2370,Z3543⟩,⟨(R u16 Z788 16),(R u98 Z1826 98),Z2692,Z3801⟩,⟨Z1044,Z2030,(R (R Z2910 u119 119) u128 128),Z3914⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1303 18),Z2270,(R u63 Z3240 63)⟩,⟨⟨(R u79 Z556 79),(R Z4123 u43 43),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u94 Z1533 94),(R u16 Z2448 16),Z3617⟩,⟨(R u82 (R u65 Z862 65) 82),Z1867,(R Z2749 u119 119),Z3831⟩,⟨(R u82 Z1109 82),Z2057,Z2969,Z3932⟩⟩,⟨⟨⟨(R u79 (R u71 Z343 71) 79),Z4055,(R u79 (R u71 Z343 71) 79),(R u79 (R u71 Z343 71) 79)⟩,(R u123 Z1382 123),Z2309,Z3318⟩,⟨⟨(R Z617 u80 80),Z4149,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u63 Z1562 63),(R (R Z2537 u97 97) u114 114),Z3684⟩,⟨Z934,(R u34 Z1912 34),Z2783,Z3862⟩,⟨(R u71 Z1161 71),Z2109,(R u127 (R u123 Z3050 123) 127),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1218,(R u123 Z2199 123),Z3111⟩,⟨⟨(R u65 Z437 65),Z4079,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1432,Z2354,Z3475⟩,⟨Z663,Z1765,Z2654,Z3765⟩,⟨(R u82 Z1009 82),(R u71 Z1997 71),Z2875,Z3899⟩⟩,⟨⟨⟨Z186,(R Z4023 u43 43),Z186,Z186⟩,Z1251,Z2255,(R Z3200 u30 30)⟩,⟨⟨(R (R Z534 u15 15) u43 43),Z4110,(R (R Z534 u15 15) u43 43),(R (R Z534 u15 15) u43 43)⟩,(R Z1470 u30 30),Z2376,Z3575⟩,⟨(R u16 Z792 16),(R u98 Z1836 98),(R Z2697 u114 114),Z3808⟩,⟨Z1064,Z2041,Z2920,Z3918⟩⟩,⟨⟨⟨Z289,Z4041,Z289,Z289⟩,(R u94 (R u82 Z1325 82) 94),Z2277,(R u63 (R Z3247 u59 59) 63)⟩,⟨⟨(R u16 Z571 16),Z4129,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u94 Z1538 94),Z2456,Z3633⟩,⟨(R u18 (R Z900 u2 2) 18),Z1886,Z2755,Z3837⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2063,Z2978,Z3937⟩⟩,⟨⟨⟨(R u71 Z349 71),Z4061,(R u71 Z349 71),(R u71 Z349 71)⟩,Z1398,(R Z2324 u111 111),Z3325⟩,⟨⟨Z637,Z4156,Z637,Z637⟩,Z1606,(R u34 (R u18 Z2557 18) 34),Z3703⟩,⟨Z948,(R u98 Z1936 98),Z2794,Z3868⟩,⟨Z1184,Z2117,(R u127 (R u123 Z3057 123) 127),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1225,(R u123 Z2212 123),(R u63 Z3127 63)⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1439,Z2359,Z3496⟩,⟨(R u94 Z703 94),Z1789,Z2665,Z3784⟩,⟨Z1023,Z2014,Z2884,Z3903⟩⟩,⟨⟨⟨Z194,Z4028,Z194,Z194⟩,Z1280,Z2259,(R u94 Z3223 94)⟩,⟨⟨(R u79 Z544 79),(R Z4114 u43 43),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u94 Z1479 94),Z2380,Z3591⟩,⟨(R u16 Z796 16),(R u98 Z1840 98),Z2721,Z3816⟩,⟨Z1074,Z2046,(R Z2935 u59 59),Z3923⟩⟩,⟨⟨⟨(R u79 (R u71 Z331 71) 79),Z4046,(R u79 (R u71 Z331 71) 79),(R u79 (R u71 Z331 71) 79)⟩,(R u94 (R u82 Z1332 82) 94),Z2285,(R u63 Z3268 63)⟩,⟨⟨Z601,Z4133,Z601,Z601⟩,(R u94 Z1542 94),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3641⟩,⟨(R u82 Z906 82),Z1894,Z2762,Z3845⟩,⟨Z1136,(R Z2085 u43 43),Z2997,Z3942⟩⟩,⟨⟨⟨(R u71 Z385 71),Z4065,(R u71 Z385 71),(R u71 Z385 71)⟩,Z1403,Z2329,Z3333⟩,⟨⟨(R u79 Z647 79),Z4160,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2595,Z3735⟩,⟨Z964,(R u98 Z1944 98),(R Z2805 u114 114),Z3876⟩,⟨Z1190,(R u34 Z2134 34),(R u123 Z3068 123),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4013,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1229,Z2236,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z452 65),Z4097,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1444,Z2365,Z3538⟩,⟨(R u94 Z717 94),(R Z1796 u97 97),Z2679,Z3791⟩,⟨Z1037,Z2019,Z2904,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4032,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1286,Z2266,(R u63 Z3235 63)⟩,⟨⟨Z548,(R Z4119 u43 43),Z548,Z548⟩,(R u94 Z1528 94),(R u63 Z2396 63),Z3596⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,Z2733,Z3827⟩,⟨(R u18 Z1083 18),Z2053,(R Z2963 u125 125),Z3928⟩⟩,⟨⟨⟨(R u79 (R u71 Z335 71) 79),Z4050,(R u79 (R u71 Z335 71) 79),(R u79 (R u71 Z335 71) 79)⟩,(R Z1366 u59 59),Z2299,(R u63 Z3272 63)⟩,⟨⟨(R Z613 u80 80),Z4138,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u94 Z1551 94),Z2499,Z3651⟩,⟨Z917,(R Z1903 u97 97),Z2776,Z3858⟩,⟨(R Z1153 u7 7),Z2096,(R Z3016 u114 114),Z3946⟩⟩,⟨⟨⟨(R Z405 u80 80),Z4070,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1412,Z2333,Z3341⟩,⟨⟨Z652,Z4164,Z652,Z652⟩,(R u34 (R u1 Z1669 1) 34),(R Z2616 u59 59),Z3745⟩,⟨(R u18 Z972 18),Z1958,(R u63 Z2815 63),Z3881⟩,⟨Z1201,(R u98 Z2152 98),Z3087,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
