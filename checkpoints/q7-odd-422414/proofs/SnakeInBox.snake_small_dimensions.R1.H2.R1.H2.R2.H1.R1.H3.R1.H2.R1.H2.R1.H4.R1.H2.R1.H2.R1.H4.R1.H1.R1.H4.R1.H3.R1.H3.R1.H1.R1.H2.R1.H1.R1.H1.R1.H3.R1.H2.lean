import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133056611369066) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62125695688745) (lf 1843408) (lf 3293523)) (node (lf 81605370651179753903570950) (lf 136901614182553) (lf 68726792478797) (lf 3539325)) (node (lf 32437539397643) (lf 1663051) (lf 70926621122617) (lf 138548935098396)) (node (lf 98967590600866) (lf 5973385299) (lf 3391763) (lf 16643981366))) (node (node (lf 11208351879) (lf 63225878470707) (lf 57731273482311) (lf 3309923)) (node (lf 936845489248256140) (lf 11585104749883086422042) (lf 62129722695761) (lf 9664225296)) (node (lf 6241624093) (lf 7315497035) (lf 8389615707) (lf 16643981342)) (node (lf 3825606697) (lf 51133398212635) (lf 3408175) (lf 14630469699))) (node (node (lf 5033385995) (lf 12416622771) (lf 66527500754985) (lf 3506539)) (node (lf 14161240211) (lf 139100905906333) (lf 64329148555347) (lf 10200924184)) (node (lf 2080563215) (lf 1712209) (lf 139104664527069) (lf 15436374118)) (node (lf 58827831894059) (lf 68725987057755) (lf 3277113) (lf 138552290541646))) (node (node (lf 95118293049483) (lf 1396146674501828630) (lf 1925227) (lf 3473779)) (node (lf 117657878806662) (lf 14430101703) (lf 68727329415253) (lf 10469269532)) (node (lf 319523) (lf 16174948497) (lf 8658034785) (lf 15435874350)) (node (lf 11611234445) (lf 138553499295900) (lf 3260741) (lf 136354072559706)))) (node (node (node (node (lf 1204363) (lf 136355548954736) (lf 1204363) (lf 1204363)) (lf 11879686289) (lf 106993846205060452603936802) (lf 3473755)) (node (lf 113259362508938) (lf 67624059232307) (lf 68727060930605) (lf 3441023)) (node (lf 32437673615371) (lf 50033081278475) (lf 13872528070710125199416) (lf 442398)) (node (lf 56628540153895) (lf 118211661586583) (lf 3440927) (lf 1753146))) (node (node (lf 13356032135) (lf 98968060313746) (lf 1612345848116068390) (lf 3457383)) (node (lf 1812127763) (lf 33539064438813) (lf 13577380161132188991568) (lf 123154966773776)) (node (lf 103914386186381) (lf 44535523139655) (lf 8255332411) (lf 1335350)) (node (lf 12416524455) (lf 104576584825608357357895706) (lf 3522863) (lf 16107044931))) (node (node (lf 11476770955) (lf 12685090997) (lf 13282196226605860028456) (lf 3309933)) (node (lf 99516339658901) (lf 12685090993) (lf 13651140117478999998514) (lf 113259898847256)) (node (lf 10551960965571011592206) (lf 53331750412305) (lf 139104597410012) (lf 16241279011)) (node (lf 129204227498123) (lf 68725987057749) (lf 3440955) (lf 15436791910))) (node (node (lf 1171471) (lf 31339772813337) (lf 13355992207901063725098) (lf 3342709)) (node (lf 101715094462601) (lf 14430036103) (lf 112434528969722038816768052) (lf 10469457948)) (node (lf 1368227) (lf 63228026200147) (lf 3195139) (lf 16643981358)) (node (lf 15906349229) (lf 6376087631) (lf 3211591) (lf 128657893703776)))) (node (node (node (lf 1105927) (lf 16174686377) (lf 128658297348258) (lf 3318163)) (node (lf 97316511015053) (lf 32439015923739) (lf 132507057873069) (lf 83572547584016)) (node (lf 120407060603027) (lf 99740291233316286277107722) (lf 16712106216) (lf 1753118)) (node (lf 127004935774343) (lf 118211594469526) (lf 3178789) (lf 15435874362))) (node (node (lf 92919001391241) (lf 3825639475) (lf 127558852821158) (lf 3211625)) (node (lf 5570453523) (lf 11658617006051033448476) (lf 132507057856689) (lf 131951059927056)) (node (lf 121508719730837) (lf 12322848423038629232654) (lf 2072701) (lf 13825761358)) (node (lf 15637815465) (lf 120410684874907) (lf 3277107) (lf 119860592590926))) (node (node (lf 13624270987) (lf 16443220149) (lf 16712016103) (lf 3408241)) (node (lf 30238247673875) (lf 680003) (lf 134156727894226) (lf 10201374744)) (node (lf 2080579601) (lf 15101206735) (lf 1056891) (lf 442414)) (node (lf 4094009387) (lf 105181121517887267174711324) (lf 3244349) (lf 16644751480))) (node (node (lf 43432789811215) (lf 66524279136281) (lf 129758144512170) (lf 3424633)) (node (lf 101165338640532) (lf 127008023044231) (lf 136905641320629) (lf 119857237147676)) (node (lf 368681) (lf 12470512450370236071954) (lf 3326211) (lf 13825065014)) (node (lf 25841409253391) (lf 53332555800657) (lf 3342667) (lf 138553498501216)))) (node (node (node (lf 4765048839) (lf 1466419) (lf 860261) (lf 3490145)) (node (lf 114910844559497) (lf 11584825526706189451290) (lf 138554371817644) (lf 10939924496)) (node (lf 119857170497674) (lf 129207314768011) (lf 16712007864) (lf 15435874334)) (node (lf 1384489) (lf 66526426865689) (lf 3326245) (lf 16643981370))) (node (node (lf 1812062219) (lf 7852204085) (lf 127008761233574) (lf 3359083)) (node (lf 14161191059) (lf 12684992669) (lf 1085497268139327664) (lf 85772107743256)) (node (lf 990895282651873420) (lf 936862535504150670) (lf 114852675792889672658419804) (lf 14631067738)) (node (lf 8560118009301034123400) (lf 120410617757850) (lf 3424567) (lf 128656685744206))) (node (node (lf 7453250302387237781643) (lf 31339772796951) (lf 136905372803241) (lf 3539313)) (node (lf 10256524826167014998022) (lf 1630279) (lf 2007157) (lf 133051108442136)) (node (lf 6509797401) (lf 123709085573265) (lf 8658067577) (lf 1753134)) (node (lf 7315365933) (lf 139103322218653) (lf 3547567) (lf 126458467762266))) (node (node (lf 25840603750407) (lf 136901614280857) (lf 1941613) (lf 3375485)) (node (lf 1269787) (lf 1908945) (lf 136355885498548) (lf 128653330300956)) (node (lf 1482915) (lf 133605361344659) (lf 3514795) (lf 15435874358)) (node (lf 1360112928808026126) (lf 106390194929471084095537232) (lf 3490127) (lf 133056342933606))))) (node (node (node (node (node (lf 1138823) (lf 136355146301546) (lf 1138823) (lf 1138823)) (lf 62125695688721) (lf 15101296848) (lf 3342675)) (node (lf 113809185431691) (lf 1116994424494424216) (lf 68726792478765) (lf 3359103)) (node (lf 50031738724379) (lf 50033081294923) (lf 66528306077785) (lf 286750)) (node (lf 1368103) (lf 7852433491) (lf 3490067) (lf 16912449590))) (node (node (lf 13355835527) (lf 63225610002451) (lf 57731273482279) (lf 3342691)) (node (lf 936845489248256136) (lf 1548349) (lf 62129722695729) (lf 113259361976336)) (node (lf 86322065875085) (lf 7315529805) (lf 8389615675) (lf 16912449566)) (node (lf 7046832169) (lf 50033349713947) (lf 3440943) (lf 15033172035))) (node (node (lf 5033517067) (lf 12685058227) (lf 66528037642281) (lf 3539307)) (node (lf 14161436819) (lf 1548473) (lf 64329148424243) (lf 10200989720)) (node (lf 17044242358287) (lf 53331750412365) (lf 139104664527037) (lf 15704342563)) (node (lf 58827831861259) (lf 53332555816989) (lf 3309881) (lf 14631485530))) (node (node (lf 95118293082253) (lf 1396146674501730326) (lf 59930565173323) (lf 3539315)) (node (lf 3825410071) (lf 15503843527) (lf 68727329415221) (lf 10940022812)) (node (lf 352291) (lf 132506252353681) (lf 8657969249) (lf 15704342574)) (node (lf 15906218155) (lf 6510338139) (lf 3293509) (lf 138553095848026)))) (node (node (node (node (lf 1335435) (lf 138554572243056) (lf 1335435) (lf 1335435)) (lf 16174686381) (lf 106994141352965631956762658) (lf 3490139)) (node (lf 113259362508934) (lf 33539064422427) (lf 110016824868412175078228012) (lf 3473791)) (node (lf 50031738740763) (lf 58829174300683) (lf 13872528070710125068344) (lf 475166)) (node (lf 30239724199943) (lf 14430126278) (lf 3473695) (lf 14630469690))) (node (node (lf 84122371432583) (lf 133052988022946) (lf 1612345298024710182) (lf 3506535)) (node (lf 5570224147) (lf 68723570860077) (lf 13577380161132188991536) (lf 9664503824)) (node (lf 121508719730843) (lf 12322848423588720623686) (lf 8255266907) (lf 475171)) (node (lf 15637749927) (lf 104576584825607806998102042) (lf 3211569) (lf 16241279043))) (node (node (lf 13624254603) (lf 12416622741) (lf 136905372803303) (lf 3342701)) (node (lf 98966248267922) (lf 12617973936) (lf 13651140116928103333938) (lf 14362542104)) (node (lf 2080612377) (lf 62127843434513) (lf 139104597409980) (lf 16241680498)) (node (lf 94569476931722) (lf 53332555767837) (lf 3473723) (lf 15705227370))) (node (node (lf 25839664226315) (lf 66524279136309) (lf 13355992207350703931434) (lf 3252619)) (node (lf 101715094446217) (lf 127008023109831) (lf 112434676543674628493180980) (lf 10469531676)) (node (lf 1400995) (lf 63228026183699) (lf 3260675) (lf 16912449582)) (node (lf 15906218125) (lf 6376087583) (lf 3342663) (lf 131956428636256)))) (node (node (node (lf 1543626759) (lf 132503030800529) (lf 133056343859362) (lf 3375457)) (node (lf 114910844559503) (lf 67623924949035) (lf 139104127639725) (lf 85771570872336)) (node (lf 120407060603019) (lf 129207314800843) (lf 136905574121656) (lf 14630469662)) (node (lf 92370185240710) (lf 14430027926) (lf 3227941) (lf 15704342586))) (node (node (lf 10268844169) (lf 4094074931) (lf 1044962122311188646) (lf 3228009)) (node (lf 82814444134824463330082835) (lf 11658900734476825231388) (lf 132507057660081) (lf 133050571571216)) (node (lf 121508719730829) (lf 114912858300559) (lf 68727329366109) (lf 1753123)) (node (lf 12416524425) (lf 120960977617098) (lf 3424565) (lf 123159127523406))) (node (node (lf 11476885643) (lf 16443154581) (lf 136904835915945) (lf 3457393)) (node (lf 30238650343447) (lf 811075) (lf 134156727894194) (lf 126454038577176)) (node (lf 6509813785) (lf 16174948559) (lf 1056863) (lf 475182)) (node (lf 7315234859) (lf 139103322218715) (lf 3277117) (lf 16913186940))) (node (node (lf 43433863553039) (lf 11511308765289616048152) (lf 129758144315562) (lf 3449251)) (node (lf 828746454143238280) (lf 1712327) (lf 139104664576181) (lf 123155772080156)) (node (lf 10773348927599370633250) (lf 133605361377491) (lf 3350935) (lf 1753142)) (node (lf 1360113478899417126) (lf 6510321753) (lf 3359055) (lf 15704342629)))) (node (node (node (lf 10134560903) (lf 32439284441139) (lf 893029) (lf 3514795)) (node (lf 792713258540826760) (lf 11585104750433446281258) (lf 138554573168812) (lf 9664053264)) (node (lf 1286173) (lf 119860593516682) (lf 136905574121656) (lf 15704342558)) (node (lf 3288670247) (lf 66526963769369) (lf 3326251) (lf 16912449594))) (node (node (lf 2885804043) (lf 7852236853) (lf 1908841) (lf 3391851)) (node (lf 10403111059) (lf 16980091053) (lf 132506990543024) (lf 10200793112)) (node (lf 990895282651824268) (lf 114363102478478) (lf 114852675792889672658419772) (lf 15033172003)) (node (lf 1400875) (lf 1810525) (lf 3473719) (lf 131955220676686))) (node (node (lf 1155085) (lf 31339772698647) (lf 16175145129) (lf 3359091)) (node (lf 118207768879251) (lf 56630151012359) (lf 68727597867123) (lf 136349643374616)) (node (lf 6509797393) (lf 132505178595473) (lf 8658067569) (lf 14630469678)) (node (lf 90673421238059478307651596) (lf 138553499295962) (lf 3178821) (lf 128657491050586))) (node (node (lf 43432789794823) (lf 12416524441) (lf 68727060930667) (lf 3391869)) (node (lf 32437673631771) (lf 1712265) (lf 138554908754100) (lf 131951865233436)) (node (lf 1417385) (lf 119861130453138) (lf 3547567) (lf 15704342582)) (node (lf 1450033) (lf 15101296848) (lf 3539279) (lf 136354877866086))))) (node (node (node (node (node (lf 1204359) (lf 138554169589866) (lf 1204359) (lf 1204359)) (lf 62125695639569) (lf 1859683) (lf 3359067)) (node (lf 113809185431687) (lf 33539064487979) (lf 59930564993069) (lf 3383707)) (node (lf 32437673615379) (lf 58829174317131) (lf 66528305946681) (lf 1335326)) (node (lf 30239724216359) (lf 6241853525) (lf 3293463) (lf 548922))) (node (node (lf 11208417415) (lf 92487031319405306755432466) (lf 1612345848116297798) (lf 3359079)) (node (lf 936845489248239752) (lf 33539064504349) (lf 70926084153425) (lf 14362476560)) (node (lf 103914386186389) (lf 7315628109) (lf 8255332459) (lf 376867)) (node (lf 7046897705) (lf 104576584825608357357961290) (lf 3457327) (lf 15435874371))) (node (node (lf 9597722763) (lf 12148170901) (lf 13282160193960349040680) (lf 3178861)) (node (lf 1220629) (lf 1548465) (lf 13651140117479000129618) (lf 10201022488)) (node (lf 52228882915343) (lf 62127843434573) (lf 139104664395965) (lf 15704809578)) (node (lf 90067113590792198824411146) (lf 68725718605901) (lf 3359035) (lf 15034138720))) (node (node (lf 94567664820362) (lf 1396146124410372118) (lf 13355992207901063921738) (lf 3277173)) (node (lf 84122774184073) (lf 13893165191) (lf 68727597867093) (lf 10469359644)) (node (lf 417827) (lf 1080987069898670224) (lf 3162371) (lf 16107044910)) (node (lf 12685025453) (lf 6510338127) (lf 3342661) (lf 15033213024)))) (node (node (node (node (lf 1335443) (lf 138554706460786) (lf 1335443) (lf 1335443)) (lf 132503030833297) (lf 106994141370980030466244642) (lf 3539291)) (node (lf 113259295359110) (lf 67624059232299) (lf 110016824881924623227781164) (lf 3506559)) (node (lf 50031738707987) (lf 99739700883462732043010058) (lf 13872528070709319761976) (lf 548894)) (node (lf 56628540203047) (lf 118211594469526) (lf 3490079) (lf 15033172026))) (node (node (lf 9731907719) (lf 133052920774802) (lf 128108608643271) (lf 3539303)) (node (lf 3422773267) (lf 68723570860061) (lf 13577380161132188794928) (lf 126453501706256)) (node (lf 103914386137229) (lf 12322848423588720623630) (lf 8255266875) (lf 1335354)) (node (lf 12416589993) (lf 121510733439179) (lf 3244337) (lf 16912449603))) (node (node (lf 10403045515) (lf 16443187381) (lf 16175145191) (lf 3285391)) (node (lf 98966516703378) (lf 581699) (lf 134706483716307) (lf 119856968712216)) (node (lf 2080612369) (lf 62128917192781) (lf 139104597278908) (lf 16644333688)) (node (lf 1417261) (lf 68725987057741) (lf 3506491) (lf 16107880560))) (node (node (lf 43431850270727) (lf 31339772715033) (lf 130307900334283) (lf 3375481)) (node (lf 828746454143238280) (lf 118211393151111) (lf 112434676557187076642734132) (lf 113260167282716)) (node (lf 1466531) (lf 12470512453668838203458) (lf 3285391) (lf 475190)) (node (lf 26941189349415) (lf 6375989279) (lf 3162443) (lf 133055940280416)))) (node (node (node (lf 4764852231) (lf 16174686353) (lf 133056612294818) (lf 3440993)) (node (lf 97316510998665) (lf 67623924949019) (lf 139104396091565) (lf 9663922192)) (node (lf 119857237680274) (lf 120410416439435) (lf 16712106168) (lf 15033171998)) (node (lf 126455112851618) (lf 118211594469526) (lf 3260709) (lf 16107044922))) (node (node (lf 11342651529) (lf 7852171315) (lf 1044962122311188646) (lf 3309929)) (node (lf 10134659219) (lf 12685058205) (lf 132506990739664) (lf 136349106503696)) (node (lf 846763051944411276) (lf 113813078204559) (lf 68727329366077) (lf 1753251)) (node (lf 15637881001) (lf 120960977617050) (lf 3359031) (lf 13825253454))) (node (node (lf 13624369291) (lf 9002857885867424759956) (lf 15638257833) (lf 3482023)) (node (lf 30238650327059) (lf 696397) (lf 134156727763122) (lf 128653061865496)) (node (lf 6509813777) (lf 14027448465) (lf 1007711) (lf 548910)) (node (lf 4094042157) (lf 123709890977949) (lf 3309885) (lf 123159932829786))) (node (node (lf 25840603750411) (lf 12416622745) (lf 1062978719843958954) (lf 3187075)) (node (lf 101165338640520) (lf 1908935) (lf 139104933028021) (lf 10469810204)) (node (lf 1384611) (lf 120410953375891) (lf 3449251) (lf 14630469686)) (node (lf 1360113478899417102) (lf 6510321745) (lf 3440975) (lf 128658296356966)))) (node (node (node (lf 11208302727) (lf 63225878454323) (lf 958565) (lf 3162467)) (node (lf 936828446616682632) (lf 11585104750433446281242) (lf 1974385) (lf 9664118800)) (node (lf 4093878299) (lf 128656686538890) (lf 8389615731) (lf 16107044894)) (node (lf 3825541159) (lf 1794139) (lf 3375405) (lf 13825065027))) (node (node (lf 5033287691) (lf 7852171285) (lf 66528037642343) (lf 3441003)) (node (lf 12013723795) (lf 16980091037) (lf 132506722107568) (lf 10200834072)) (node (lf 2080595991) (lf 114363102445710) (lf 114852675792889672658288700) (lf 15033720928)) (node (lf 32438747504683) (lf 53332555817045) (lf 3506487) (lf 133054732320846))) (node (node (lf 86321394720907) (lf 30239992635415) (lf 16712016041) (lf 3391859)) (node (lf 118207768879239) (lf 1468216364241534982) (lf 66528306159701) (lf 138548666662936)) (node (lf 6509764625) (lf 16175079633) (lf 8658067553) (lf 15033172014)) (node (lf 11879686315) (lf 123160135155868) (lf 3195205) (lf 131956025983066))) (node (node (lf 43433863536647) (lf 16711622825) (lf 62129722712141) (lf 3416479)) (node (lf 50029859676187) (lf 1908873) (lf 138555110105268) (lf 133051376877596)) (node (lf 1482921) (lf 133055269986450) (lf 3383707) (lf 16107044918)) (node (lf 62125695688749) (lf 1843420) (lf 3162451) (lf 138553901154406))))) (node (node (node (node (node (lf 1335431) (lf 133057014022256) (lf 1335431) (lf 1335431)) (lf 11216124826914660876304) (lf 63229100089443) (lf 3391835)) (node (lf 79174434898054) (lf 33539064487963) (lf 68727060930637) (lf 3408255)) (node (lf 50029859659795) (lf 58829979639883) (lf 13872528070710125199448) (lf 376862)) (node (lf 56628003282983) (lf 7852466261) (lf 3408159) (lf 13825065018))) (node (node (lf 13355901063) (lf 133602810945683) (lf 1612345848116297766) (lf 3424615)) (node (lf 1204243) (lf 68723570860085) (lf 70926083956785) (lf 119856431841296)) (node (lf 121506572230805) (lf 1695823) (lf 8255332443) (lf 1335342)) (node (lf 11879653543) (lf 104576584825608357357961242) (lf 3506479) (lf 15704342595))) (node (node (lf 10403029131) (lf 16443154611) (lf 13282196222757368004648) (lf 3244397)) (node (lf 86321931657363) (lf 1515697) (lf 13651140117479000129586) (lf 10201096216)) (node (lf 52228882882575) (lf 62128917192783) (lf 139104127525053) (lf 16107462768)) (node (lf 90068884478223274941366282) (lf 68725718605853) (lf 3391803) (lf 1753189))) (node (node (lf 94568470126730) (lf 1515577) (lf 13355992207901063921706) (lf 3309941)) (node (lf 101715094462613) (lf 15503909063) (lf 68727597867061) (lf 10469425180)) (node (lf 811043) (lf 1728595) (lf 3187075) (lf 16241279022)) (node (lf 15906250925) (lf 6510338079) (lf 3162439) (lf 126458870415456)))) (node (node (node (node (lf 89070240874630) (lf 138555109113976) (lf 89070240874630) (lf 89070240874630)) (lf 11879653521) (lf 133606435250403) (lf 3244381)) (node (lf 79724190736521) (lf 67624059232283) (lf 139104396091627) (lf 3539327)) (node (lf 50031738707979) (lf 99740291179273090748661770) (lf 136905641238713) (lf 13825064990)) (node (lf 56628540137479) (lf 14430126230) (lf 3522847) (lf 827450))) (node (node (lf 10268778631) (lf 1482805) (lf 127558852821190) (lf 3178857)) (node (lf 5570256915) (lf 68723570810909) (lf 13577380161131920359472) (lf 128652524994576)) (node (lf 121506572181645) (lf 12322848423588720590862) (lf 8255135803) (lf 13825064995)) (node (lf 11879653513) (lf 121510733439131) (lf 3162419) (lf 14362984526))) (node (node (lf 11476787339) (lf 12685058197) (lf 132506789404841) (lf 3375473)) (node (lf 1237015) (lf 614467) (lf 134706483716275) (lf 123155503644696)) (node (lf 6509813789) (lf 62128917192721) (lf 139104060407996) (lf 16912769148)) (node (lf 3288703019) (lf 68725987057693) (lf 3522875) (lf 16242098290))) (node (node (lf 25840603766799) (lf 66524279136297) (lf 129758144512202) (lf 3408249)) (node (lf 84122707067016) (lf 127007486173319) (lf 139104933028083) (lf 14362574876)) (node (lf 1859747) (lf 12470404363979179180050) (lf 3293443) (lf 548918)) (node (lf 26941189349391) (lf 1843297) (lf 3244363) (lf 136354475212896)))) (node (node (node (lf 4764917767) (lf 1080961228892078224) (lf 827491) (lf 3473761)) (node (lf 114910844559501) (lf 67623924883483) (lf 131957302050988) (lf 9663963152)) (node (lf 119857237680266) (lf 129206509461643) (lf 136905574121656) (lf 827422)) (node (lf 126455045701766) (lf 66526963769429) (lf 3309861) (lf 16241279034))) (node (node (lf 1138699) (lf 4094107701) (lf 127558852591782) (lf 3342697)) (node (lf 10403094675) (lf 16980091061) (lf 132506990739632) (lf 138548129792016)) (node (lf 990895282651873428) (lf 114363102478534) (lf 68727329235005) (lf 14630469667)) (node (lf 15637749897) (lf 120960977551514) (lf 3408183) (lf 126457662455886))) (node (node (lf 13624500363) (lf 31339772796967) (lf 16712081641) (lf 3506545)) (node (lf 30238650327047) (lf 1459221260487196738) (lf 133605831098546) (lf 131951596797976)) (node (lf 1946361873) (lf 132506252353743) (lf 210015311839326) (lf 13825065006)) (node (lf 7315267629) (lf 139103053766813) (lf 3350935) (lf 14630559834))) (node (node (lf 43433863536651) (lf 16711622837) (lf 129207784521898) (lf 3219847)) (node (lf 101165338624136) (lf 1630345) (lf 138555110105330) (lf 126454307012636)) (node (lf 1417379) (lf 133605092909203) (lf 3482023) (lf 15033172022)) (node (lf 1360113478899384334) (lf 6510288977) (lf 3457359) (lf 131956831289446)))) (node (node (node (lf 10134610055) (lf 32439284424723) (lf 1892455) (lf 3260771)) (node (lf 7674638247921714299016) (lf 11585104750433446215706) (lf 70926084186217) (lf 9664151568)) (node (lf 4093878293) (lf 128657491845258) (lf 8389615723) (lf 16241279006)) (node (lf 7046766631) (lf 51133398278219) (lf 3359023) (lf 1753155))) (node (node (lf 2885902347) (lf 93091568025198314593337364) (lf 62129454243881) (lf 3457387)) (node (lf 14161207443) (lf 139100905971869) (lf 1990771) (lf 10939990040)) (node (lf 2080595983) (lf 113813011087502) (lf 114852675792889672121417788) (lf 1335397)) (node (lf 32438747488267) (lf 53332555817037) (lf 3522871) (lf 136353267253326))) (node (node (lf 95117487743115) (lf 1396146674501828646) (lf 1117024664621465768) (lf 3424627)) (node (lf 83573018345606) (lf 1468229558381068294) (lf 66528306159669) (lf 10469228572)) (node (lf 1335331) (lf 15101206673) (lf 8658034801) (lf 827438)) (node (lf 12684992683) (lf 138553297944732) (lf 3227973) (lf 133055537627226))) (node (node (lf 43433863667727) (lf 16711622809) (lf 62129722712109) (lf 3441021)) (node (lf 32437539397651) (lf 127557309087880) (lf 2039929) (lf 136349911810076)) (node (lf 1482925) (lf 133055538421906) (lf 3326223) (lf 16241279030)) (node (lf 26941189333009) (lf 15101296848) (lf 3277139) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d72408c3730715 0x122a409c6a90406 0xf94195448b8836 0xb4c2124815868e) (w 0x59c2134817859a 0xbcc19d481982c2 0xb641c5481b867e 0x207e03781f4903b)) (q (w 0x168a312c6850c49 0x208e31388218ce6 0x20963f3843d0fdd 0x19c2413c04f010d) (w 0x103c21746718ce6 0x167e342859e9053 0x155a415c43d0a0d 0x1a0a416c57d0d06))) (q (q (w 0x1a142e246838d0a 0x1c741a786948b8b 0x20c62bb8628905f 0x1a0c33648338856) (w 0x20ac41ac5570d07 0x20e618983b2906f 0x193a41dc01f0679 0x15ec2c7483d8d0a)) (q (w 0x21060c681f2907f 0x155a421c59f0c9d 0x15ec347468d8d1a 0xe4a2c7c58f0aae) (w 0x14b43c5484581ba 0xf9c38948478a56 0xfac38a484987c6 0x7d2424c8490faa)))) (q (q (q (w 0x1c1c385884b8382 0x1a9417586ac909b 0x16be33a85ae909f 0x14ea428c24d09f9) (w 0x214e2ac84e7054e 0x215610084430955 0x8a242bc2f30725 0x123c25a48598482)) (q (w 0x217615e813890b7 0x3a42fc2bd0f35 0x15f433c48618e6a 0x218e15e87228afb) (w 0x17da432c61b0c31 0xd7420045f78caa 0x17e630d85f890cf 0x15d42dc48698b4e))) (q (q (w 0x181634286048aeb 0x21ae3c585210f35 0x161c436c67d0b8d 0x1ce639c800e90df) (w 0x3a438c74f001d 0x1cb400748738e7a 0xb5c2b985e48e5b 0xd4420048758b32)) (q (w 0x21e6175833690ef 0xff2344c6890aad 0x15dc2d2487b87a6 0x21fe133826290fb) (w 0x45608b80090229 0x45e3d783ed0e21 0xa722dac6850b69 0x15d42c448818432))))) (q (q (q (q (w 0x12bc2bd86589107 0x221e05d80e0910b 0x1a2a394c729001d 0x155c2d288898caa) (w 0x16a2445c1f70b4b 0x223e0fb888d8af6 0x1632448c67d0cf5 0x147429e45798af2)) (q (w 0x8942b685b08b1b 0x1cd40c0456d8b2a 0x1cd62ed82d68b63 0x16623a7c74f0301) (w 0x14522b9c1730ae6 0x21b42db459989de 0x2256132829d1127 0x11c244bc4ef09a5))) (q (q (w 0x1a142f94899881e 0x227633e86069137 0x3da44fc4570a31 0x13bc28848a184fe) (w 0x1f3422587c89147 0x15742ac87ee914b 0x1c542b08720914f 0x157c2b187ee9153)) (q (w 0x1ddc2b087809157 0x16e641085b8915b 0x208636e855b0dad 0x22be12781310199) (w 0xcf419b8051010d 0x1e4c29787da9163 0x19cc2fa4847908e 0x1c441f587c29167)))) (q (q (q (w 0x22de18a83b2916b 0x1efa45cc43d0851 0x3a45dc72107da 0x1cc400748bd8e4e) (w 0x1f141f387108e63 0x1f9c1f38718917f 0x230e203871a9183 0x101c3f448c58e3e)) (q (w 0x231646283e70fda 0x1cf639e83e70e09 0x231e3f385610ff5 0x12f2464c2f30979) (w 0x12da465c1a70356 0x2022466c4bb05f2 0x22ae45587eb0ac2 0x1f52467c5770ca5))) (q (q (w 0x234637987f1078e 0x234e0ef81e908e5 0xa7a31cc6850c71 0xa0a46ac2ad0382) (w 0x197a46bc17b02fe 0x13c04d48d98ce6 0x1a1432d40498092 0x236e23c84b68d0b)) (q (w 0x193a46ec499096d 0x19f42db48df8d0a 0x15f432d48e18cba 0x196e176833e8afb) (w 0x19ba471c3410679 0x19be28485391122 0x1592472c5b903f1 0x42c888e78cea)))))) (q (q (q (q (q (w 0x10ec28448e982e6 0x23b60a686a891d7 0x142a477c4dd0a15 0x136c39048f18736) (w 0x23d633e865c91e7 0x23de26388e104c1 0x1c8a47cc1c103f1 0x159400048f391e6)) (q (w 0x224432845658ace 0x1946013833c8acf 0x132247dc4d90a75 0x19f42d048fd89b6) (w 0x6522e3c5c711ff 0x7043b4419582d2 0x52c36749018f32 0x24160ac86de9207))) (q (q (w 0x173a483c18d03f1 0x9c4478457b8af6 0x23c60c6842a8b9f 0x19e2209c16f0825) (w 0x242e14e89098b8a 0x16322bbc5770b75 0xc4c19f490b9216 0x13c0288476921b)) (q (w 0x244618987ae921f 0x12ba489c84303ed 0x143248ac34f0406 0x123c2384917887a) (w 0x246e26c84c69233 0x1c3a2f9c83d0be5 0x1c5241ec3e507ce 0x20f641e87b307da)))) (q (q (q (w 0x152248ec8490626 0x224c12f491f89b2 0x248e24785489243 0x249635d83e70d9d) (w 0x249e3bb83e70e11 0x3a494c2210995 0x52c379473d8e7a 0x24b606d838c9257)) (q (w 0x1a52497c43b05fd 0x1642498c6df02b6 0x24ce0b985fd0cea 0x197249ac1510d51) (w 0x11e448f465d91fe 0x24d438a4937898a 0x1d741f387069273 0x24f626c854c9277))) (q (q (w 0x24fe3f483e70e35 0x172c4a0c6550c7d 0x153c12885489287 0x15de2bb8628928b) (w 0x11a24a3c2210539 0x250c14f49498382 0x19f431d494b88d2 0x119a4a7c5b7129b)) (q (w 0x26a4a1c29f1286 0xd4c19e4951841e 0x12ce259849692a7 0x18f24aac4790a9d) (w 0xa6a32fc65f0ce6 0x113425a49578af6 0x256e42181f492b3 0x18ea4aec1830865))))) (q (q (q (q (w 0x11e425a463b91fe 0x17f633a85fc91ff 0x19d42f6495f8bb6 0xb5c18685db0bdb) (w 0x258e18983b892c3 0x6e24b2c1fb0959 0x245a4b3c2f705ea 0x11ec29f49178aa6)) (q (w 0x25ae171833c92d3 0x12b24b6c3730771 0x19cc313496f88f6 0x25ce175833e92e3) (w 0xcda4bac04d0675 0xdd41c5497785c2 0x25ee176839492f3 0x7ca4bec3b1071d))) (q (q (w 0xd5c25d497f8b72 0x146412684fa9303 0x3041c749838a22 0x250e2aa8942930b) (w 0xe2c4c3c2f30801 0x24de49b84649313 0x10a42bbc57704c5 0x16a644285a89317)) (q (w 0x98a35fc6bf001d 0x239c2ed45b98b72 0x23a22edc2d70002 0x4d2442c21b043e) (w 0x3a473c0610572 0x10ec289417582ea 0x21d643a8172931b 0x9924c7c2f90801)))) (q (q (q (w 0x186c32b497f92fe 0x26461b9838e8caf 0x14424c9c313066d 0x1bc34e499588ba) (w 0x15b40b949978ea2 0x266633e85868adb 0x1a0e2ab86830a15 0x2274343499b89b6)) (q (w 0x267e2ab83a5133b 0x26861f1855d0782 0x176e18183090bb5 0x268e17c82f3086d) (w 0xc724d2c40f09a1 0xc761da83b300aa 0x11924d3c211096d 0x181a4d4c51f08f6))) (q (q (w 0x79c24c46079332 0x18224ccc4bd096a 0x1ae231fc63f0caa 0xea24d5c691029a) (w 0x22c24d6c5210782 0x25d24d7c33d0042 0x175c2f8497580aa 0x17c6000830f0ae2)) (q (w 0x1d6a32bc6570c31 0x1474290876706e6 0x26ce0aa869a9363 0x10c24dac3470951) (w 0x53c37249b7889e 0x26ee34385569373 0x19ee33d867d0d0d 0x26f629c86878aae))))))) (q (q (q (q (q (q (w 0x3b22f2c5e505ad 0x19e429d49bf8056 0x270e0a987069383 0x1b024e2c3fd0eb9) (w 0x222431449c79386 0x1d9421e84250aae 0x22261a083fa8c53 0x19ee2ab867b0a7d)) (q (w 0xa844e4c57b0d1d 0xe2c3ac49cb8aae 0x16fe2ec85be939b 0x17662ab82610d1e) (w 0x273e1c58027071d 0xcda4e8c341066d 0x14224e9c33b0046 0x7c19f49d584ce))) (q (q (w 0xfe24bdc97b05da 0x99232bc4a90cae 0x1a2c2ab49d78b7e 0x1c1a32ac6550d17) (w 0x55438349d99366 0x194e32a865293b7 0x10f421246558952 0x10c40d4851893bb)) (q (w 0x177c16b49df88a6 0x278622585108bbf 0x271a4f1c4ef0a91 0x1c9e393800f01b6) (w 0x27960dd830108e5 0x186630c861b0d19 0x42c15049e787f2 0x27ae08583a893d3)))) (q (q (q (w 0x13422f1c5e305ad 0x91c27e49ed880a 0x14324f7c4d109ae 0x67c2244835906a) (w 0x1b020cfc4250856 0x27c61cd838f01b6 0xb5a4f9c10b0ea5 0x85434d495f92be)) (q (w 0x186c30549f582aa 0x27264e485568c17 0x1d824fbc8370ec9 0x27dc3b046298c52) (w 0x11bc02b831a93ef 0x272414e49f988e2 0x1d844ee87649393 0x189e459862693f7))) (q (q (w 0x22ce2ab899d074d 0xe2a4cec43b096d 0x5bc20849fd85d6 0x64e0b481928823) (w 0x10520cbc169032d 0x5ac0e5441582de 0x8b60b6822c8397 0x8a2115c16d0455)) (q (w 0x5b442c422982da 0x71e0b181c690b3 0x1112415c55f1055 0x107427544458832) (w 0x214e291885289d7 0xc4216fc2cd05bd 0xb3c1874311859e 0xc36167830c861f))))) (q (q (q (q (w 0x1122223c419088d 0x107427644498832 0x13a620e84e889db 0x1232112c1650449) (w 0xb441b6448d8836 0xdbe168836e86db 0x7121b8c2d106e1 0xb3416e41c582c6)) (q (w 0x102e0b3840a85bb 0x1032204c1670811 0x15842e7440d82ce 0x26b61f189ac8b9f) (w 0x235242ac55f10a9 0x14844d048d58a46 0x17c616785f09343 0x195a2edc2cf0bb5))) (q (q (w 0x15bc00046578ac6 0x15c62b880008adf 0x22b4c5690001 0x160c05940018ad6) (w 0x2ce2c080b28ad7 0x5ca2c0c59102e5 0x16540b945838b26 0x5ce2cb81728b23)) (q (w 0x8fa0edc59d03b5 0x177416b423f8b66 0xb5e2f082d68b27 0x2ca2abc68f0aad) (w 0x19cc11f40b38cfa 0x15ae30d856a847f 0x179a2cac6750c39 0x19dc2b445978cea)))) (q (q (q (w 0x164e33b85928ad3 0x160a2cec66b0c65 0x19ac2ef45838cd6 0x1776326861e8b67) (w 0x1642000c64d0001 0x193416b45918c9a 0x1616308858485af 0x15ba2efc6110c01)) (q (w 0x18442f1456f8c22 0x15fe2eb857e8bc3 0x15c22cdc5d70b35 0x5a400745718bae) (w 0x5e60bc800e82d3 0x3a0b7c16f001d 0x5ac007415f82be 0x5b60b6800e82d7))) (q (q (w 0x3a0bbc177001d 0x1c1400745d78e7e 0x179e3a0800e8bc7 0x3a300c74b001d) (w 0x1b8c00746118e8e 0x18763a6800e8c37 0x3a30fc745001d 0x1c0c0400f8d32)) (q (w 0x2e0058180800f 0x102a006c00d0301 0xb4c204418185a6 0x102e169840c8813) (w 0x10220c0c4170301 0x105c2054409882e 0x103616c83368817 0x18ce005800702d9)))))) (q (q (q (q (q (w 0x21d2326c1030dc9 0x194c256466b8882 0xcdc028831e8ce7 0x25043454675867a) (w 0x19de3b187651352 0x19f62a681e9092d 0x22f2347c3410801 0x22744dd469985de)) (q (w 0x1c161b389ec8dc7 0x188a39fc9af086d 0x1d160c087418ae2 0x180a2b3c5670a75) (w 0x1c45e46038ae2 0x13523a3c00b001a 0x11ec33d474b86ce 0x19ca33dc7630eca))) (q (q (w 0xb6c197467388f6 0xdac2ed406d80da 0x26be343853c8e9b 0x1d1a4f6c14d0e0d) (w 0x12ea4ffc27704fa 0x130c29e4a018922 0x259623c89648987 0x126a501c47908dd)) (q (w 0x2816237847703c6 0x214c22181d510e9 0x19e425484ad0a76 0x178431a4a078c9e) (w 0x282602888bc8c6b 0x22f2505c313076d 0x28361c789cf0176 0x283e3a982210ea1)))) (q (q (q (w 0xed405d80551179 0x28461c789cf0766 0xec44ba89d31179 0x24b406e88bc93a7) (w 0x284e15e8136925b 0x121c43a4a158dca 0x11ec2544a178912 0x286e12487469433)) (q (w 0x281250ec67d0a91 0xd9c1c74a1f8626 0x288e12884f89443 0x4ec09c80b70195) (w 0x289e0118394944b 0x153a514c43b0969 0xe2a2a4c5491446 0x28ae16c8a2386ce))) (q (q (w 0x1232516c815074a 0x28be235846503a6 0xe92518c95f06e1 0xc1c4cf4a33860e) (w 0xb7e00a82de933f 0x28d61a3832d102a 0x1d4c15181cf053d 0x136426f854d02e6)) (q (w 0xeec29387250ebe 0x28dc1cf84c4946f 0x28d418383a10812 0x164c2f085e90c42) (w 0x12a4256843d0886 0xef41df87550ebe 0x23642ab857b068e 0x193c34685f90d12))))) (q (q (q (q (w 0x279a1cfc527105a 0x69422243a1868e 0x13044f3c6830a0e 0x28bc3448671080e) (w 0x164c2d986310c8e 0x2534183899f06d2 0x1192260c5271376 0x123c3b18307080e)) (q (w 0x15c42f54a2f88f2 0xdac01f8a37802a 0xea440a832d146a 0x2274183899f08d2) (w 0x1a342fc89bb129a 0x28da01fc3470a4e 0xcb451a836b0072 0x149c1d283a9102a))) (q (q (w 0x5c0a44039868e 0x176c383807b065e 0x1024262836b0746 0xe418185e10c42) (w 0x12a4281843d007e 0xe5c39287550ebe 0x1a2446c8557107e 0x1a342fc89bb113a)) (q (w 0xd1c293882d0c9e 0xfe2938a2e8073 0xcb403dc13f0e0d 0x1a3444e85f90752) (w 0x3d21b5c3071376 0x149c34643a3836e 0x28d61b38394945f 0x1a6c51bc2150975)))) (q (q (q (w 0x21941fc83410692 0x130251dca2f1473 0x1422260c3f90686 0x28f622184af0342) (w 0x131c284843d0811 0x28f40b98233046e 0x122424385e10c42 0x233c1cb85390b1a)) (q (w 0xe8446c86711122 0x136c34489bb0d16 0x11ec29c4a3f868e 0xf0426d8a3f1483) (w 0x1312521c9bb1122 0x1d8420482e71446 0x75c257843d0a06 0x178432386210916))) (q (q (w 0x29163aa875f0b66 0xd1c52283031459 0xdac3b48759072e 0x1a2446c860b0bf2) (w 0x1d7c3aa87251486 0xe8401c8347145e 0xe63b4868b119e 0x12fc2a48479073d)) (q (w 0x290c3b580390776 0x1d7c3aa87250ed2 0xe2c05f837e8073 0x28b6173839f8726) (w 0x1dac24789f90826 0x10ec4ea4a438eb2 0x27564fa84b70596 0x163423c82a30e0e)))))))) (q (q (q (q (q (q (q (w 0x12fc52184db0a72 0x26ec44886890ce2 0x1d8c3b283270ed2 0xb9c226842e9487) (w 0x290c1fb836a948b 0x28ea521c039073a 0x23fa51dc76b091e 0x141c29c88ff8876)) (q (w 0x1a243388a3b09b6 0xfe41a089bb1122 0x5ca51dca2f10ca 0x163411b81a50906) (w 0x266c2f085070a72 0x267c260836909b6 0xfe41a18a3b0ec6 0x219433888911486))) (q (q (w 0x1d7c51786891376 0x1d943b487250eaa 0x940c944c18072 0x290e20484c69477) (w 0xfc20a8a450ec1 0xfe3b584bf091e 0x12fc01f85490ed5 0xeec4dd894d0eb2)) (q (w 0xe43b284c10782 0xfe173842e8073 0x10f43b084c1881e 0x233c3b184a90876) (w 0x11e41a3868b06d6 0xe9c4f98706948f 0xb641c583671493 0x2274202840f0c52)))) (q (q (q (w 0xd1c1b587631376 0xdac3b189f90eca 0x291c1a3839d064e 0xe43b387590eca) (w 0xb9c1c94a478ed2 0x293613585089497 0x1d8a527c40f13f1 0x17fc1b84a51860e)) (q (w 0xea416b8707020e 0x26ec1b5889d0686 0x1d543af8307133e 0xdae2078a44820f) (w 0xb2c13d82750e8d 0xdc2529c70713ea 0xa8c5294a55815e 0x11e44dd88910a7e))) (q (q (w 0x1d8c247876b0922 0xe5c1cd86c1020e 0xbd417984b4820f 0x23344fa870694a7) (w 0xe4523810714af 0x29541d241078ed2 0xb7c1954a47935a 0x41c1d042df865a)) (q (w 0x296610a84bc94ab 0xca42128a5b8876 0x17fc3108a470816 0xd2416b85e10d36) (w 0xfe427283410686 0x227444888650a72 0x1a244dd868d12e2 0x123c1b5876b0ec2))))) (q (q (q (q (w 0x1d9c3aa875f08c2 0x1ec198432988f2 0x141c52287610842 0x10141a18a310706) (w 0xea423283f9015e 0x22744a685f910ca 0x1a244dd868d0ce2 0xca43b18307133e)) (q (w 0x1ee3aa875f08f2 0x1d9403d8a390d19 0x1da401c810714aa 0x41e20789ee80f7) (w 0x11ba03dc07b0eb1 0xfcc03d4329881e 0xc1c26087628687 0x10ec2c985e905be))) (q (q (w 0x1d543af84790952 0xc9c52744c18ec2 0x1d8426082df14a2 0x17a43b28347073a) (w 0xb7e3aa875f0b26 0x1306286823909d5 0x199416f843d1056 0x19c42fc88cf05ae)) (q (w 0x1d94344868d0d16 0xefc3b487550ebe 0x1d9c03d83c1077a 0x291216fc3430072) (w 0x1d8c1838465080a 0x153a4f7c47906d6 0x25344f78a39857a 0xf0c37283bb1376)))) (q (q (q (w 0xe43b383c10ed6 0x141a4f7c07b05be 0xaf416544c18982 0x10841fa832a948f) (w 0x119416b86650982 0x11e42478763060e 0xef41df87550ebe 0x1a2433883c10ed6)) (q (w 0x1a342fc89bb129a 0xb7c4f78a390ec2 0xf0c37283bb0ed2 0xe403d83c10ed6) (w 0x10da01cc7590686 0x13cc269407b85ce 0xb7e0a7870685af 0x18c4344867113cd))) (q (q (w 0x75429d43438b26 0x8c40b98489095a 0x17843108409098e 0x236426d899b147a) (w 0x26ec44886890ce2 0xac2318c68b119e 0x14ec503823703aa 0x22f2158c4db1336)) (q (w 0x183c1e849e78222 0xd9c26843d18b66 0x1314058836e8c1f 0xc6450649ef898e) (w 0x22f2503c3b3076a 0xecc1db83750226 0x28e615a800a941b 0x1d543af84db0685)))))) (q (q (q (q (q (w 0xe52528c41f093a 0xdac18e4a5581ba 0xc9c528876706e6 0x1d6c3ac83bb0ed2) (w 0x29461e483cd0072 0xcbc195803d0621 0xfd44f78421080e 0x16cc39a85ef0bfa)) (q (w 0x1d543af84db0a0e 0x17e4344867111b2 0xc461e483cd0d1a 0x54c16c8a550d81) (w 0x1c1c45e83f50656 0xed418080550222 0x1b941dd83730766 0xc441a14421879e))) (q (q (w 0xf343aa875f068e 0x1d821a1c4db0792 0x1d9c3b48a510622 0x1d6434685f90842) (w 0x12b2188c0390eb6 0x16cc23d85d10562 0xc443b2882b0c62 0x10843b384db0686)) (q (w 0x1d7c1e783cd0792 0x1d6c3b487250eaa 0x19c441687590072 0x17e44dd88910d12) (w 0xac634588cf0d1a 0x137418282df07a1 0x1d8420384c508ca 0x105418e8367148a)))) (q (q (q (w 0x152423c848f0ec6 0x1da419387550ebe 0x1a2446c87590776 0xac43b589bb129a) (w 0xc4625f80390eb6 0xd0e25681fb148d 0xb7c37283d1064a 0x1d543af868304ce)) (q (w 0xc963b5868b119e 0x153416f82bd0dc9 0x1dac1dd832509b2 0x11e41a14325868e) (w 0x23bc2a486e504ce 0x1d941a383250796 0xeec3b484bf0622 0x1a2c46786890ce2))) (q (q (w 0xac601c82b10ed6 0xc4639380dd138d 0xfd419582d9072a 0xecc1da830100aa) (w 0x17e4158876706e6 0x1d6c3ac83bb0d1a 0xdcc50842b18072 0x22f41738844864b)) (q (w 0xdd445e43438632 0xf2e18c8a07108a 0xac21e8c2d90725 0x167432342b187e6) (w 0x167610a82ca8843 0x1a0c29e82670546 0x141a2d9c9bb1122 0x1746344867114b6))))) (q (q (q (q (w 0xdac4cc842d0715 0x44c1f0436b86e6 0xc6450385fd92da 0x1044318c38f0622) (w 0x1d9c1b984d106d6 0x14c42d984d909b6 0x21941fc834107de 0x113442d436b8d1a)) (q (w 0x16cc20a8a448b67 0xf5c16f86e48b67 0x1c9e2478a368c8f 0xc741b38a0f0995) (w 0x1c9c3b184070c8e 0x236425f85b30ec2 0xb9c1c5431d8d12 0x1344477c4110b67))) (q (q (w 0x174426c8727138f 0x1dac18e876706e6 0xd041a4869b06d6 0x1d94346886507f2) (w 0xac43b483270742 0xc7601c875b0eb2 0x1d4c15682211215 0xee407c81130dca)) (q (w 0x273c45e83190ea2 0x26ca1b5c4db13e2 0xd417f870706c2 0x113442284370326) (w 0x17461cd86c105ce 0xeb445e82e90795 0xe6c360836b06ea 0x14e423c846f0632)))) (q (q (q (w 0x257c4f7436b89b6 0xdac3b184070902 0x26ec46c88910a72 0x17443b084130d12) (w 0x1d543af876709b6 0x17f21b5c3970eb6 0xa8c4ea43cb8632 0x1c1c29c853d08f2)) (q (w 0x26ec44886890ce2 0x135410c85d88903 0x1d4424084d90a0a 0xdac1b9838f019e) (w 0xe43ad87590562 0x64a1b5c769063a 0x211421b8481834e 0x123c173844d119a))) (q (q (w 0x294c496838c8ba3 0xe341d68548871b 0x1744209846f0632 0x2c4301438d891e) (w 0x63c26284c713de 0x109421580370a06 0x273c16c88bd0ea2 0x1c943aa89f10716)) (q (w 0x1214232418f872e 0x15942f28581060a 0x88c0c480370ae2 0xe4c06e8751117a) (w 0x109421382d905b6 0x1314265850309be 0x1d7c0c7836706ea 0x1d6c1cb87250eaa))))))) (q (q (q (q (q (q (w 0x1d84203839b0d82 0x23644a68a45031f 0x105434489bb12e2 0x1d643b3838d0ec6) (w 0x1da418e839b0d82 0xdac3b580390eb6 0xe343238324871b 0x1d6c3ac836b0ed6)) (q (w 0x10ec01f436b8072 0xe3623784790952 0x12a423c86470a91 0xe3420284c50a06) (w 0x16cc1b383750686 0x1d9c3b4839b0d82 0xc441e843438eb2 0xc0418c8815090b))) (q (q (w 0x1526254847908de 0xd0c3b08413087a 0x1d7c2308a3f0ed6 0x1d6c3ac87250eaa) (w 0x23643b4831d0072 0x1a2c46785f90d12 0x1d941a382b10d1a 0x2902158c76706d6)) (q (w 0x1414264434389b6 0x33c50787510bb2 0x16cc1b382e70726 0x1a2446c831d0eb2) (w 0x1d8c0c787690ece 0xe43ac87670562 0x23644b88769063a 0x63e4dd894d0d12)))) (q (q (q (w 0x1b94158c11312d9 0x1c1c40a814f0602 0xe3c1c5831105b2 0x1a342fc818f06e6) (w 0x1d6c3ac836b0eca 0x136426940398072 0xc760a78a14831f 0xdae21c82f50861)) (q (w 0x1d4a282c4cd13f1 0xe42e8c7670a52 0x180e17883928bfb 0xc963ac83250bf9) (w 0x13022feca530715 0x192c334848b05aa 0x75c0d082390ae6 0x19c4257882b0a1a))) (q (q (w 0x195c30b8615119e 0x1daa260c43d07f2 0x17f230bc5230c8e 0x185c3a945fd891e) (w 0x1d4a192c039064a 0x191e3ad86178a5e 0x152a01cc039064a 0xdf2192c9f9099a)) (q (w 0xffa1bec3b70182 0x3e4440465786ba 0x1422432c3b509aa 0x121c254490b8946) (w 0xe44e24345868a 0x257e179839e925b 0x11344cc49b38802 0x27560678a20938b))))) (q (q (q (q (w 0x27be1da83670991 0x1d4a4f8c301076d 0x1d741ea86e5055a 0x24b41dd858d0072) (w 0x136c28e89bb1122 0x26cc3b587670ed2 0x24b601c875d0eb2 0xeec4dd889d1491)) (q (w 0xdcc4d88a078eb6 0x1004179838b06ce 0x1d64496876b07fa 0x20b2496c0390eba) (w 0x288c50349b18a52 0xf4c20082f30eb2 0x24b401c875d07fa 0xff41e9875b0c2e))) (q (q (w 0xe649680390eba 0x3d407b80b50199 0x24b62288982819b 0x7943a381ad0a31) (w 0x112c2a784b709ea 0x72a491c48f1246 0x11bc238831903be 0x64a503c48f0a9e)) (q (w 0xc0449b40298052 0x24de1da83b706ce 0xa62188029085d 0xa2508c27f0d81) (w 0x284250ac45113be 0x131426c851502a6 0xe421689cd06ce 0x260c202868911b2)))) (q (q (q (w 0x1d743b38039142a 0x284622b8982939b 0x152250ac3110725 0x1d641a389830876) (w 0x27342098a110eca 0xe434585f7119e 0x15263ad87070eba 0xfa4e6c0530395)) (q (w 0xb9c4bc403f88a2 0xcaa4bcc319117a 0x12161808319090a 0x1452496c92d0071) (w 0x1d1a511c0c909f6 0xdf41d941ad835a 0x1144012843686fb 0x25e64bc860305e2))) (q (q (w 0x14544ca88d31435 0x101426284d90a9a 0x16cc1b38979071a 0x1d941a387670eb2) (w 0x234c2a7438d9246 0x233c1c649238926 0xe4344868b11b2 0x12161a38484871b)) (q (w 0xedc49189cd08ed 0x17dc3ac84851247 0x1d6c50387650d16 0x25e613f8518890b) (w 0x1d741c684130909 0x26e21c6c5490eb6 0x15241c6848587ae 0xe36383875d0eb6)))))) (q (q (q (q (q (w 0x12a4360843b12f1 0xd1c416864f02a6 0x152601c8a110eca 0x15224dcc1110769) (w 0x1dac508876508f6 0xe22a4c7630072 0x87426349cd9422 0x166c2b981c509c6)) (q (w 0x14e20e2c7250ebe 0x7142f283c909c2 0x12a425681cf087e 0x11ec185830508ce) (w 0x1d7c3b28677068e 0x19e432784070eaa 0x253434488d9105a 0x1d720e2c7631376))) (q (q (w 0x13861c687070a92 0xaf42a4c27f0595 0x54c4fa86e50d82 0x64a503c039029e) (w 0xe4c21a80250352 0x153c4b282ca886b 0x1b9436082bd04fe 0x1d941a3814f02a6)) (q (w 0x1d74416864f140e 0x138627080390e0e 0x24b43b08a110389 0x7163b587670072) (w 0x71221ac4350a31 0x1d6c1c684e1090a 0x1d920e2c7070eba 0xe3621d84570952)))) (q (q (q (w 0x260a0e2c5d10389 0x714200848585f2 0x7143ad887b0072 0x1a2446c84c4838b) (w 0xe74516875889c3 0x27cc1d345d1838a 0x12a41808a02925b 0x1464085843b135a)) (q (w 0x54c360827f0ea6 0x104c4e68765068e 0x1a34327860b0ba2 0x1d743b58707105a) (w 0xe40e287670a4e 0x273612884fa92cb 0x27ce24982c10a9d 0x27e2501c03101e9))) (q (q (w 0x27fc28c4a07891e 0x124c254843b1437 0x1d941a389f908f2 0xc9c1ce8413140e) (w 0x714293882d0c9e 0x1d744b285d10ece 0xbd41cf49658072 0x1d644c181c5073a)) (q (w 0xe744d949838072 0x25964b28759038a 0x281e15f82c10e8d 0x28de16c839f0eb1) (w 0x74c0cf84210919 0x119423583230942 0x25c44a6832b084a 0x1a3434489bb0bf2))))) (q (q (q (q (w 0x17443b08407146e 0x1d8c18389830a62 0xe427f875f12ca 0x1d9c0e28527073a) (w 0x7161b4874c833f 0xe2a191c2f50721 0x1d641b4c37305ea 0x108623c854a8723)) (q (w 0x174612482bb0e8d 0x1d423a6c3471431 0x86406789658bb2 0x67c13384d50646) (w 0x1d4c09c864c8647 0x3e423988d303c2 0xe9c1d2830113fe 0x11e419183670c9b))) (q (q (w 0x1d341c6876307b6 0xf041ce8765068e 0x20b432787590eba 0x1dac290868d0c16) (w 0x115c01c85150876 0x7ec16543238072 0xa8c1a384af071b 0x1d3422b87648e9b)) (q (w 0xc8c26c850f0a7a 0x193c3ae83c10072 0x10ec290882d0cf2 0x2ac2ec43238ed6) (w 0x19341c08a310162 0x121c3b1875107b6 0x1d543af83a108f6 0x1a34305839d097e)))) (q (q (q (w 0x14e423c851904ce 0x67c191851109b2 0x19e43ae83c10072 0x19363b58521105a) (w 0x11e43268a570ec9 0xc8c28884d90a72 0x148401c882d0cf2 0xc8e3ae876b0782)) (q (w 0x1d6c318c3730c61 0x19360cf875d0646 0x104426b821912c9 0x1464133864d05ce) (w 0xe2c1c780cf06d2 0xc8c3ad803906e6 0x1d72326c759033e 0x18c04d46318c62))) (q (q (w 0x12f424881ac8e9b 0x18c43ac41ad896a 0x1dac28f87630eb6 0xc8e0cf83230c9a) (w 0x193c25485d10841 0x20b41c886468843 0x26543ae83470842 0x13bc288843b0a2a)) (q (w 0xe4601c8323033e 0x1744318c4950a95 0x26541c8876513fe 0x67c19184ef0a2a) (w 0xe464c783238072 0xe2a01fc40f007d 0x14e423c83270a0a 0x67c26c882d0cf2))))))))) (q (q (q (q (q (q (q (q (w 0x14e423d8763130e 0x144426c882d0cf2 0x1dac01c83230722 0x261c40843918eb2) (w 0x191e0cf87590a0b 0x1d6a1c8c3230722 0x1dac1c885210c8e 0x6b44cc43918646)) (q (w 0x115c288851909e2 0x67c1c8876506ba 0xff20d6c0390646 0xc8c0d683918776) (w 0x191e4c78510835b 0xe40cf864d89de 0x103201cc1ad0646 0x1364289419f8602))) (q (q (w 0xc8e175842e835b 0x1d62021c04312c1 0x78c0e5440d8646 0xbb441d839292c3) (w 0x2596170838a9077 0x25dc18083a506ce 0xe43ab87670a4e 0x1d9c293868d0c16)) (q (w 0x2866041833e9307 0x260e1ce895f1305 0x114c1c98a3b0871 0x22f251bc2eb0646) (w 0xc3a51fc0850106 0x152a187c7350bda 0x27fc2e885ed8926 0x260e4c187589483)))) (q (q (q (w 0xcfc523ca3f13b1 0x292601c87570626 0xdd45248415146d 0x1d5c3ac89fd05d6) (w 0x260c3ad875d0072 0xcec02781ca946f 0x150417c851094a3 0x78c52884851246)) (q (w 0x248e189846f08ee 0x1d4401b82230ae1 0xd9c18885eb0996 0x641c5839305ba) (w 0x1d54212842705b2 0x131a528c7590e4a 0x10ec28884d9141e 0x1a244b888d914a2))) (q (q (w 0x248c3b18525080e 0x1d9c3ad80390eae 0x260c51b87610826 0x282419e49238eba) (w 0x260e17588791076 0xe4a187c041061d 0x27f41758983017e 0x283e170839e9307)) (q (w 0xc5c23b804f0675 0xe45078756946f 0xc4c4bb4a0f8eb2 0xe2c05f8a4894ab) (w 0x1d5c52a82e110ae 0x283c3ae87590072 0xe44c18756941f 0x28dc41d88bc9493))))) (q (q (q (q (w 0xedc06089d294ab 0x29224e9c3131072 0x283c20a832305f2 0x1632524c0390eae) (w 0x29243ac4a5789b6 0xe941888a349493 0xcdc19e830100a2 0x1d5c51ac2e10623)) (q (w 0x1494346860b0072 0x285252dc7670eb6 0xb8450ac337062a 0x296c01c875714bb) (w 0x1d941ad89d894b7 0x1d5c52d8a51087a 0x23644b884070072 0x14943b487610d12))) (q (q (w 0x29463b187590ece 0x294252dc5930bd1 0x248c3ae8a0f1492 0xaec15b87469247) (w 0x11040c48426941f 0x292629187528313 0x1d6a528c76b0c32 0x1a343058a3514ba)) (q (w 0xfe41a080390eae 0x22f2528c75d14a2 0x29443ac4a5f85ca 0x260a524c76b1492) (w 0x199c2744a518682 0x265452046678bc2 0x1a6a520c4ef0a2a 0x276c4c18a6186aa)))) (q (q (q (w 0x20b2532c75d14c7 0x13441b9875b0a56 0x1d5c3098a650822 0x29043b184ef0072) (w 0x299649187691492 0x152c51f81eb0139 0x27fc2e882fd06ee 0x1454288899509a2)) (q (w 0xd3c4c1869b0822 0x1d5c53283f90682 0x290427787650072 0x1d7449187691492) (w 0xeb433e89e28ba3 0x17443ac467d89de 0x186452883f88ba3 0xc4230cc0390eae))) (q (q (w 0x184c30583f90682 0x18624c1c82d0d1a 0x18663ae876b0a42 0x292650a834107f1) (w 0x1d8c28f882d0c26 0x18643ad8373020e 0x13fc491875d05d6 0xe43ab876b0ba2)) (q (w 0xd0451a46198eb2 0x1a34309860b07f2 0xe43ab8521105a 0xf2c4f383e094a3) (w 0xc4c41c897b0772 0x13644fb43cb86e6 0x1d8c208851f09a2 0x29443ad83730796)))))) (q (q (q (q (q (w 0x17443b580390eae 0x1d6430c875d1246 0xddc17c8a5487c3 0xbac20785b31052) (w 0x1d7429589828c33 0x260e01c875705d6 0x184c416852d0ea5 0x1d8c4c1875b1492)) (q (w 0x248c3ae82eb0c32 0x26e24c1c0390eae 0x1c1c0a786e507ae 0x1d624f3ca3f06f2) (w 0x185c41649839306 0x183c1d34a498c26 0x1c1c314810b080a 0x1364305831105b2))) (q (q (w 0x1d4c29789f70d1a 0x1d5c52483f90682 0x274426043118072 0x27ec230831305b2) (w 0x136426884050822 0x185431286711056 0x12fc392875f0c26 0x2972260c7610eca)) (q (w 0x14c426083f90682 0x1d5c188875b06e6 0xf844c187590072 0xc46491875d0ba2) (w 0xe43ab8a630eb1 0x8ec1c3866687c3 0x174617a83368983 0x28fc45e83170675)))) (q (q (q (w 0xd3c41d869b0c1f 0x130429c46158682 0xd5451a44c18a7e 0x1a3430589d90a42) (w 0x1d641e5875b0a42 0x248c3ae80390eae 0xb9430743cb8ed6 0x183e51f8355067a)) (q (w 0x199421f81d50b21 0xd3427484a9095a 0x14e426083870476 0x20b433d864f0cf2) (w 0xf2c3b1851f08f6 0x1d7c3b583e10ec2 0x12fc3ae87250eaa 0xf2e18887651246))) (q (q (w 0xf863b489231482 0x1d7401c8a630ead 0xe943ad44c18eb2 0x28fc19c83010cfa) (w 0x1084305834f0d36 0xe43ab882d0d1a 0x10861b384ef0eca 0x14ac3ad867d066d)) (q (w 0x134426980c30842 0x130420882f505f2 0x265421d83e10ec6 0xf2c27785150a22) (w 0x1d7401c87570ed2 0x140c25443cb9246 0x1a1c41685390c9e 0x182c49643e188f6))))) (q (q (q (q (w 0x18643b1852b0d1a 0x20441b3875b0e0e 0x1d5c3ac82eb13fa 0xc8418744218072) (w 0x182c25483a7074a 0x185c416868d0c9e 0xdcc1bb875b0c2a 0x1d7c230896506ce)) (q (w 0x10f401c87570eaa 0x109c00c82dc861f 0xd9c1d284630c52 0x11f42c985e912ca) (w 0x10f43aa875f0952 0x20b432787650ec2 0x1a244b8868d0c16 0x1d8c1fb80390eae))) (q (q (w 0x1d941cb8761061e 0x204200cc4210eb2 0x14ac00c44c185c2 0xc3c3b184c10eb6) (w 0xe5c3ac84210ec2 0x1d5c3b283110796 0x66491875d0072 0xe3a187c35312ed)) (q (w 0x11e425c431186ee 0xcf450483368797 0xddc1a982e11076 0x108601c875712ca) (w 0x269a25cc2430451 0x181c0a444e9889e 0x248c21087588b27 0x123c46640198032)))) (q (q (q (w 0x181e17087588843 0x119a30ac4510a21 0x26ec33b894d0086 0xe43aa875f080e) (w 0x1d8c3b2847b0a3a 0x109421d89988087 0x287a30bc33d05b2 0xcfc00f86030826)) (q (w 0x18661898a0d05da 0x11aa1bec31306f9 0xde44dc41c38386 0xe4c05f89fc8c53) (w 0x19b4283466785d6 0xa0614085188cef 0x1da233dc8cf0951 0x19f626c84ef13ee))) (q (q (w 0x1032392c23b0a11 0x20b432784a90876 0xbac50a440d88f6 0x641e0875b0eb2) (w 0x1dac01c87570eba 0xdf630c837c8ebf 0xdf43b184150819 0xf3c37283f50776)) (q (w 0x1d7400c83c10eb6 0x1d9c28e80390eae 0x27c2206c7650ed6 0x11e451f84650222) (w 0x25c44a684bb0c2e 0x1c1c34489bb13ea 0x1d8c3b08043080e 0xf241dd89d30ebe))))))) (q (q (q (q (q (q (w 0x1a6c3b3851d079a 0x1d6c1e786e513b6 0x1d7400c876b0782 0x10a30bc0390eae) (w 0xd6c206876106fa 0x1d5c4ed869b0c2e 0xf341e483bb0072 0xf3c37283c10eb6)) (q (w 0x1d9c3ae80190ed6 0xcf418a86988087 0xc5452f437d8676 0x18a4523833b067a) (w 0x1d6c1e786e50086 0x641dd876b0782 0x10e01c87570eba 0x10c01c8a610ead))) (q (q (w 0x281a021c75d13b6 0x4e4050809d035e 0xcf2206c97500ba 0x23c07746078c0e) (w 0xaf418e813b0176 0x181c51f80c70e0e 0x1b941dd89c30d82 0x1d7402180190786)) (q (w 0x1d6c1aa80390eae 0x1d744ec80390eae 0x24dc0888a5e863b 0x1a244dd88d9129a) (w 0x14944b58761080e 0x274c19e840d0ec6 0xe43ab80190776 0x1d5c1aa8043063a)))) (q (q (q (w 0x31c50946078072 0x181c30bca3f0222 0x1b0402180190776 0x1d5c3ae831d1386) (w 0x14b433e46078072 0xdf43078763143a 0x1d4c31489e706aa 0x1d5c1f986070ece)) (q (w 0xc7416f86e50072 0x1d7400c83bb0086 0x109447f846486fb 0x1a244dd8971129a) (w 0xc0416c8761080e 0x1d8c19d833d12d6 0x181e01c875713a6 0x1b944e186170d81))) (q (q (w 0x27d4051460f85be 0x18a445e802b0e0e 0x183c20686070ece 0x1d4c4e987630a5a) (w 0x270c360837d06b6 0xb7c37280390eae 0x641dd8043063a 0x663ae89d90eba)) (q (w 0x10e17083770715 0x1d5a16fc2b50269 0x6600c803910ee 0xffa01cc5af0449) (w 0x13d428a422587a6 0x1d1c27a851a863b 0x12f424a821113fe 0x15843b48457096a))))) (q (q (q (q (w 0x15743b585630eca 0x1d1c27a854a86fb 0x12dc4d3820b141e 0xffc24a8a1a87ff) (w 0x15843b4837d05f2 0x15743b585630eca 0x64200837d8eba 0x156c3b2835d07ff)) (q (w 0x103600c837d0ed6 0xff41ec89ed0dc9 0xdf41ff835f0d36 0x153200cc40d0032) (w 0x13cc2a5437d89e6 0x10362fc864087ff 0x146225ac57b053d 0x79c2a5451b84fa))) (q (q (w 0x139c2728a168b5f 0x9405f81688c0f 0x185e17683928c1f 0x14fa30cc40f08ed) (w 0x110c50b4629855a 0x19f628f89688c83 0x1a6608281090ae1 0x1ca234dc52f13d5)) (q (w 0x1a72372c00d0016 0x1d5e384875382aa 0x1b92240c0210901 0xae415a86e5800e) (w 0x4e405b813a8eb7 0x1d7e17e80a4816f 0x1d860f281e70a9d 0x26a2281c5030a71)))) (q (q (q (w 0x9ec37247058e0a 0x2ec1c7476384ea 0x1da642b89928ecb 0x22fa0adc15b0dbd) (w 0x20f230bc83d0c2e 0x242433e476b86aa 0xcea45ec2ad11aa 0x23563b5883d0106)) (q (w 0xce617680850671 0xdd43b283b91091 0x1cf247fc8bf1092 0x22fc19c88ff11aa) (w 0xcf219cc76b107a 0xcf246ac2ed010a 0x22fc41e876b05c2 0x23fc19a838a91ff))) (q (q (w 0x22fc46a873d06ea 0x212419c83150ed6 0xe2c45f4335907a 0xbb43b2873c8673) (w 0x2492176c3b50672 0xb8419c476582ba 0x131a19cc83d117e 0x237c254476b8442)) (q (w 0x1c84479843d098a 0x22fa46fc5550aa6 0x1cf247fc83d05c2 0x22fc19b83151076) (w 0x23fc1a9883d1092 0x212419c8375107a 0x7c30b4923917e 0x21241b984848c2f)))))) (q (q (q (q (q (w 0xc0419b492d917e 0x12a432786391352 0x1a541a7883d0aa6 0x24de23d8715066a) (w 0x6c19b83150e79 0x24b41c98937125e 0xd3c46f8375107a 0x11ec38a83350d2a)) (q (w 0x248c38e893f0e46 0x21241b9871f118a 0xb8419c8367117e 0x126a46fc83d117e) (w 0x11bc23b81e3061e 0x20f445f83730826 0x237c19c891d1092 0x13c39e48df883e))) (q (q (w 0x23fc3b4833f003e 0xdd41b9841308ee 0x20f445f891d12ca 0xf5c0ad47699092) (w 0x1cf402683b702b7 0x1c5441e833f0c2e 0x21241ba83350d2a 0x17ba47fc8df117e)) (q (w 0x11fc18682350b06 0x1314265818708fa 0x1a140f9846708d6 0x1964327888d0c72) (w 0x11e425641878aaa 0x13144708262846b 0x146426c8267061b 0xb8447f447d8a22)))) (q (q (q (w 0x1d922f7c8bf107a 0xc5439e82e1108a 0x20f445f83750bde 0x212419a86950e2a) (w 0x22fc45b82ec8bdf 0x56c2f78849107a 0xcd434a87151092 0x193c11a415b91be)) (q (w 0x105411ac59f08e6 0x1c74191820303ee 0xc3c17c893b0306 0x1a439e804f1346) (w 0x21e419f86170682 0xbac19a86950aa6 0xdd441e815b0e32 0x212445f833906e6))) (q (q (w 0x1054307836a85db 0xe4c176891d062a 0xbac424833906e6 0x22fc41e815b0e32) (w 0xe2c307839282b7 0x8d611a81f685db 0x256a19ac5a903ed 0xeda2d4c96f0382)) (q (w 0xcfc00f873d009a 0xdd441e82e10726 0x17be42488bf0672 0x211449283551269) (w 0xce417083750e7a 0xc5445f815b07ce 0x20ec41e88490bde 0x20f42f783150e7a))))) (q (q (q (q (w 0x22fc424833906ea 0xeb44bb883c8bdf 0x22fc42483390bde 0x10540c182348c2f) (w 0xbe41a0842f1346 0x61c0e0878c846b 0x1cec3f2839d064e 0x1cf401b87ed06ce)) (q (w 0x1da4462893f06ea 0x7c41382351182 0x204c354806f10ae 0xd4c3f5893b06aa) (w 0xeb430b883d05c2 0x212419c83730bde 0x154c0ad83e7117e 0x249c0c6847c830f))) (q (q (w 0x23140c384af104a 0x209c11a88c10ed2 0xd9c2aa8553003e 0xd041d683730fda) (w 0x215c06782f905c2 0x1bc1a987eb1026 0x17bc1aa86a91276 0x185c42488bf0672)) (q (w 0xcfc0ad83e7107a 0xce42f782e1075a 0x56e41e8849117e 0x8a20c3c0bd02d9) (w 0x8d626b84d1048e 0x135a19cc37309ad 0xf9e1b984d1048e 0x135a0e8c1d111d1)))) (q (q (q (w 0xf9e1b983e70452 0x10bc21c81ab0325 0x185e0c588e88bdf 0xa7a31cc2eb0725) (w 0x7043f446598b8e 0xbe428c473d8f1a 0x1da617385ee8ecb 0xa6a413c9210539)) (q (w 0x20f60fa85c78b8e 0x212623b896108dd 0x10e245bc2210e59 0xc5440d48bf85d6) (w 0x231617585ee9183 0x153246fc31308ed 0x101c26248e187ba 0x23fe101869e898b))) (q (q (w 0x10ec26c85670955 0xb722b3c5190a2a 0x132248ec2cd14b6 0x22340f9492191ea) (w 0x2496110825e9247 0x105e169841711d1 0xe4a493c2eb086d 0x634204492d85ea)) (q (w 0x171e2e381f8925f 0x8601080230871 0x20f249ac43b0955 0x6fc474483d8aaa) (w 0x6343f34937837a 0xb9617289529277 0x24fe10d82a70535 0x56a4a9c87702b5)))))))) (q (q (q (q (q (q (q (w 0x1554262495b87fa 0x258642c8514898b 0x25a626984d10186 0x1fc34a496b89de) (w 0x1bc351497580e6 0x12ba4bac9750e1e 0x24ec3bb49778696 0x1c7407d86fa9277)) (q (w 0xd1c19649838f2a 0x26d62b189b4934f 0x155a28bc2f90a2d 0x1c300495792ae) (w 0x1c39649b98016 0xdfa4e1c00d0016 0x2c2f149d1875e 0x134a4e9c00d000e))) (q (q (w 0x103c21c49d990a2 0x279e207843093b7 0x11c24f5c02f01dd 0xd3c3dd49ed8926) (w 0xf0c38043498692 0xe6c36649f18782 0xd7425e49f58fc2 0x27ee24784b693ef)) (q (w 0x15cc4ffc6230301 0x9dc13e8006940f 0x1bc41e787e29413 0xf7c1fe49f193e2) (w 0x283e277854a941b 0x23423a5c4d90e95 0x11ec38d48d193e2 0x284e24b854a93e3)))) (q (q (q (w 0x28561c789cf01bd 0x286e18c8113076d 0x21604180850bc5 0x3ba50fc43d0955) (w 0xd744e24a358066 0x6a40d382ca947f 0x291e22584b69483 0x292624a820b1199)) (q (w 0x12f2528c8d90995 0x123c2a54a5588ae 0x26ec4a6846694b7 0x57435d4a5d8382) (w 0x241648286ba82bb 0x1c4a52fc2e30ce9 0xc1c1d44a61860e 0x156c23d865494c7))) (q (q (w 0x29960e084668cab 0x1a2a533c3c10e25 0xb9c3884a698a46 0x29b6207896a94d7) (w 0x29ac20780030bdd 0x29bc0bf81ca94df 0x29ce1bb871094e3 0x13f253ac0c30451)) (q (w 0x14c453a84d308a2 0x29ac414840f14e2 0x8a400285ee94ef 0x29e453984d694f3) (w 0x29ce535840f14e2 0xd3c38788770e29 0x167c32784af12ee 0x27c34a820303e6))))) (q (q (q (q (w 0xbe417e85e30042 0x292438e8a730abe 0x29dc39184ef0e42 0x1c1c53c84d309ae) (w 0x29c44e981dd03c2 0x60c21d81bb14de 0x20a420784390356 0x19a4275402194d6)) (q (w 0x7f42b98399013f 0x12ac42a850d0a12 0x16ec2da88cf0cda 0x3cc35d827104be) (w 0x1c5c38185ef004a 0x1c242af84390306 0x86412082450e0e 0xbf411784f309a6))) (q (q (w 0x124c390871d13a6 0x12fc2988a6d091e 0x20a421c81ab0876 0x84238847914d6) (w 0x29ac53c40f3881e 0x5fc27e84d3081e 0x8423880f30936 0x29ac4148451081e)) (q (w 0x865358829089a 0x3ce38585230e45 0x229c3f88561101d 0x101c419868a8357) (w 0xe6c35d43998a4a 0x215618388049067 0x14ea453c64f0951 0xad44e94a6b8afa)))) (q (q (q (w 0x86c2ec4a6f8572 0x11c0324a7184d6 0x274a539c1370276 0x274a53bc2110416) (w 0x1c7a53cc27d04ee 0xc7c40d4a7b8042 0x29f622c88dc863f 0x29fe1c582f50a31)) (q (w 0x193c1dd89550959 0x2a061a3882d0742 0x2a0e108820b0dc9 0x1d4a542c2c70ec9) (w 0x28dc0e547538412 0x11ec3b8877b08e2 0x193c25784ab068e 0x126c209877f1362))) (q (q (w 0x1b9427a84f10f06 0x1d4c3be85630eda 0x145438481fb08a2 0xb1c28c81b10876) (w 0x2a14200877702b6 0x1d4e163851908ae 0x26c6104820f0dc9 0x1a3251bc3d507f9)) (q (w 0x2a161e987830a46 0x2a143ba852f0d19 0x33c07a4a8587fa 0x42c200814905f6) (w 0x15e41fe83d50eea 0x1ddc36186e7150a 0xb1c0aa8151029a 0x2a0c3be855f0eda)))))) (q (q (q (q (q (w 0x1c244cb87530f02 0x1dc23a9c9b10d3a 0x265e0ad83ed10ee 0x2a0e1ae835f042d) (w 0x1d4c0bf817d0802 0x3da542c709132e 0x1fc3b84a878192 0x2a2e26c82549513)) (q (w 0x1b9c546c033150d 0x54c0a7869d0d86 0xb1c542877702aa 0x1d4e38489970ea6) (w 0x1dda3abc7570eed 0x265e384815507fa 0x12ca542c2fd01ed 0x3044e844b383ce))) (q (q (w 0x1a6e1f5869a93a3 0x18ca4b7c55b12dd 0x148c49f4633801a 0x295e2ac8a56927f) (w 0x105a33ec55b0cf9 0x14b4532441782ce 0x28c61688a3094cb 0x22f21a1c5250685)) (q (w 0x5ec53e48bd8ab6 0x20de2af883694fb 0xe824cdc5591335 0x14ac4cf43a18ac6) (w 0x28f62af8a3c933f 0x190250bc41b142d 0x106c30346418832 0x19ae20c866a8c0f)))) (q (q (q (w 0x2a022b3c55b0acd 0xc0454a8187ca 0x156c1a240898112 0xd161f289a68117) (w 0x266a1a1c55f0685 0xf941d0499b8a3a 0xf961f4899e8743 0x16a232ac51f0ca9)) (q (w 0x158c54045a98ab6 0x1fc40a78700933f 0x2a0627e84d2934f 0x109a513c01f144d) (w 0xc4c40d4a8f880e 0x2a4e311840a9523 0xcba54ac43b11b9 0x15c0e54a978c4e))) (q (q (w 0x72a54cc47108de 0x2264194805703ba 0x1aa41a587b280af 0x2a6e24d84708697) (w 0x1c005800d0c39 0x2a7e18b881a953b 0x2a863e784db0fa5 0x11aa551c30708d5)) (q (w 0x13e4318463f8c7e 0x21c426d89b88c63 0x1c005800d0c3a 0x2c006816e954b) (w 0x340b44aa7800e 0x174617c85d082d3 0x273a554c43d0a11 0x1342f14aab86e6))))) (q (q (q (q (w 0x79c2384aad803e 0x80c34a4aaf9536 0x14743438a569563 0x1d2c29e46878ab2) (w 0x182c33c874b874e 0x2ace290868d105a 0x1c6a4d7c521135d 0x2ad638f80218042)) (q (w 0x2ade13e84530a31 0x98255cc27d0a25 0x29ac2634abb8442 0x9dc5534a6b8a3a) (w 0x2ae62898ab9157b 0x1aea55fc40102b5 0x2b064a986c907da 0x1afa561c4770da9))) (q (q (w 0x2b16003800b001a 0x3400580070c3d 0x34003816a958f 0x2c00387309593) (w 0x6343b84acb801a 0xe0c48e4acd8f6e 0x144c2a184b6959f 0x2b4e10882ca95a3)) (q (w 0x2b562a584b10a25 0x1bc256bc82303ed 0x2b541654ad981f6 0x299432f84c695ab) (w 0x197e1108529080e 0x7ca56dc44b0051 0x63432ec4c70cba 0x88456d85e7080e)))) (q (q (q (w 0x149455381fb0ea6 0x1cb410587470382 0x26e40b58919158e 0x2a9c006800b000e) (w 0x2b5426c84ef09ea 0x2b56165820b15a6 0x2b76263843b0359 0x63441888d9084e)) (q (w 0x179c2e585c9080e 0x14a40e08adb0536 0x246456387470442 0x26e40b589c30546) (w 0x1c5538633112e 0xadc15d800d0016 0xadc15d86e515aa 0x13bc2894adf95aa))) (q (q (w 0x14b40e0894a95c3 0x1ecc18387d49297 0x2b96296829e95c7 0x2b4256cc10b15b1) (w 0x2b5456f821108b2 0xb2422b84b695a3 0x143c2a542c995a2 0x143c16384b68a1f)) (q (w 0x97a164cad10592 0x143e0c68a65129e 0x9f413b84950e8d 0x101c287474795a2) (w 0x179c4e1850f8442 0x180422b87470052 0x340038ac7112e 0x1b94553800b0c66))))))) (q (q (q (q (q (q (w 0x99c23c848f092a 0x1b96568827d04ee 0x112419083830c69 0x11ac26584c70346) (w 0x70428781f3084e 0x20c443e8525080e 0x16dc47a85bb1282 0x143e0c6822104be)) (q (w 0x1e4a164c6e50591 0x1b2a292c5290a4a 0x6344c5463581a6 0x1db40e0877a8dcb) (w 0x253e067838e8e8f 0x2c006800710e5 0x40c08586de9317 0xfa41f5870e95a3))) (q (q (w 0x18d631a877287d7 0xfe256ac00b001d 0x179a1cdc39b0ac2 0x2b7e005800d000e) (w 0xcb24dcc00d1371 0x155a434c1f510d2 0xd6c25e49239246 0x2ba6179881095cf)) (q (w 0x742534c55b14d1 0xee0fb81f30076 0x15d412f82670595 0x746151828d0d12) (w 0x2bae054821f04c9 0x10740ce823902e5 0x36c06e816a95db 0x2bc603f87b295df)))) (q (q (q (w 0x7da579c3db026d 0x108c4924af5830a 0x155c33685bf0a12 0xd4c42d4423905a) (w 0xf5c2a6485b89ee 0x263e4c7851895ef 0x212c3bd818d0fe9 0x11ec53247f583ee)) (q (w 0x2bee05e838e95f3 0x2bf60f581e70141 0x142257fc3c90bc1 0xf3433545358a6a) (w 0xf341e485e48cd7 0xf361e68afe9603 0x281a57fc6210301 0x122a503c4db09ce))) (q (q (w 0x12bc255834d03a6 0x122e28183f883a7 0x140e137826b0ae5 0x1a92430c31910c1) (w 0x6342134b038146 0x2a843b54b05887a 0x1dae3e985230f9e 0xdba339c51f0ce5)) (q (w 0x69c01449339266 0x1f2420789b6960f 0xcea4dbc183031a 0x1592584c083062a) (w 0x12d42ab4b0b8212 0x1f0c08589ac896b 0x236a4d6c3010626 0xc4c45a48db8876))))) (q (q (q (q (w 0xd642004b0d822e 0x14f41dd8402961f 0x19e426984d906be 0xd7c2004403905a) (w 0x22d408589c89623 0x1d2a589c7110f86 0x16c23a5c891113a 0x28dc3774b158572)) (q (w 0x2c5258cc0fb162f 0x21bc0a44b15856a 0x2c643e1486f853e 0x9dc28a4b198216) (w 0x35c2b24b1b89e2 0xafc16085b0963b 0x2c7e22789fa857f 0x155a475c4d911d5))) (q (q (w 0x153c24787cb0a5a 0x9e01380e09643 0xa3e143828f0bb1 0x16c2591c1a30a11) (w 0xfea15fc2bf06fa 0xe0c27643fb86a2 0x23d407c89ee89db 0x14a458989bb1392)) (q (w 0x56c1e988b493df 0x2c9e08789ca964b 0x14224a3c529128d 0x287c21e8479123e) (w 0x2ca6277854c923f 0x16c2595c5290f9d 0x124c5074b2d8576 0x14b429487cb0f9e)))) (q (q (q (w 0x2cc64528518965f 0x27de3e688a513ed 0x22644b4847911f5 0x25a6487881a91f7) (w 0x2cd61898b339092 0x2722224c449084d 0x155c2df821f15d6 0x2ce621d8ae6966f)) (q (w 0x12f259dc43b0a31 0x102c0c44b3d86c2 0x15942b785810c42 0x1a941b18400967f) (w 0x2d060c1836a86c7 0x23ea5a1c267131d 0x138c26348fb881e 0x15bc31181730812))) (q (q (w 0x62c0c280a90ae2 0x88429189251576 0x2ce610a8b3889c7 0x103c02b84b10051) (w 0x2d1e13788e8968b 0x2b9a5a4c0d501ae 0x75c4744ae7842a 0x7e429f818b030a)) (q (w 0xedc03483bb03ea 0x42c08487c31036 0x24fc14f821f01f2 0x1ccc3e3879f0536) (w 0x13943354b4b8a46 0x14ec29f8853084e 0x1f2423c8405031a 0x6f430c847308ee)))))) (q (q (q (q (w 0x1e7c4d68b4b0376 0x19ae2ae85230e66 0x276454082510595 0x6343e4840f09a6) (w 0x7d40fc821903f6 0x214e3e985230536 0xa440a480d7167d 0x9ac5a34b3f8436)) (q (w 0x2cfc132825f01ae 0x1a342bc818d166e 0x1a244b885570b7e 0x14fa59fc1bd037e) (w 0xc0423c832d07ea 0x2cfc3e486191132 0x1ebc03f88530376 0x1ccc3e3879f0cd6))) (q (q (w 0x17e43e887590ee6 0x15ec446868d0c16 0x25c441686790aae 0x15740ad85230d12) (w 0x118425f87d30f8a 0x10144ee87cc8cd7 0xcfc424835b05b2 0x1bc3528a9f0676)) (q (w 0x1f240c681f900d2 0x2cca429c7590ee6 0x2d2412f4b33881e 0x6340df828504ca) (w 0x26b459987c910a6 0x1dcc39987c70f3e 0x1f4c15382ab0eb2 0x103c1b548538f12)))) (q (q (w 0x60c0c687c9168f 0x1d643b981f91693 0x9bc0c2825e969b 0x35c2b28581169f) (w 0xa2c142814901aa 0x1ebc03f8b4d037e 0x19ac15582a710a6 0x1dcc39987c70f3e)) (q (w 0x182c2bc87d10eb2 0x155c2df888d0d1a 0x56c291868912e2 0x1e243e987c50aba) (w 0xb2c15a8a808cd7 0x7ec0a1826304ce 0x10440c681f303f2 0x8538f92))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,770094),(16,133606165790750),(19,117661100073106),(20,127558852821160),(28,14352080331592878678034),(29,3367548648892260790728930442054176270729756678),(31,1121529913650503895),(33,133605092876435),(36,792727552393306248),(43,1094504467595583665),(54,100949106390483070995275783),(61,127558852731046),(66,932325396946477086),(68,13825605775),(69,13577366650333038239821),(79,15053101674829869383732),(89,126033542186047456325828627),(91,990895282651816076),(102,828761297952907400),(121,16912441374),(131,9298276039463637147858),(138,14631010459),(139,14362984543),(173,1835103),(174,83569393516561),(175,80273610948643),(180,6641602578041531351174),(181,94018043199622),(182,98416089710726),(183,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,95117554827398),(188,99515601338502),(192,194621209362531),(195,98416425255046),(196,13208413748962376736809),(199,133605830836341),(201,11275657350),(202,15436415143),(203,15436406918),(207,114363101438023),(213,138555109933185),(214,136904768422005),(225,109412288162616966606446603),(226,284756435538809092576119111686),(227,10994736874783114616842),(229,11544125578),(232,3570021031304758581428486513451046),(233,61151870920151990288516444850930188331),(237,124523344187269095199424524),(274,139103322202320),(276,12081062034),(277,16241819827),(278,16241811602),(282,133605831098514),(287,127243722429311588778786836),(320,136904768299161),(327,316941062064586814320378339350),(344,8966104026352293486731),(351,76473524199154695452033181),(356,16980582641),(363,1139544311555596466),(366,179225630400518),(367,815237854552817804),(370,132505043845255),(374,118210788909194),(390,2474741208494851245030336559890454),(391,132505581248714),(392,133605092409491),(398,139104932528309),(399,1053962173464821898),(401,1044962122311327951),(402,626471110829865676385589772476),(404,1094504467595583690),(410,316946806048744545341571121166),(412,1094498968963571890),(417,114852565094406983399596124),(418,12322934001327489499150),(420,1080977166776803345),(421,8265069165717538734161),(433,132506252394512),(436,133606300934359),(437,15503999142),(438,1522279352254496851),(439,1522266157712302098),(440,1522279351851835410),(446,1139544311153000629),(454,12617973809),(456,1843293),(460,38689869460746878073749542),(461,106389936675054052161749017),(463,133055538454726),(464,4501514514075512143951),(465,1049439879589732502),(485,1085495067505197165),(486,14942425704640249831490),(488,14429634631),(496,21270183535853054186386133480525996112),(498,4722848418613416312911),(499,1094498968963571858),(501,13825204315),(509,15101296847),(511,1139544312226742453),(513,40379884753664065144495237093424611388),(516,194620672491619),(517,194621209395299),(518,2974031),(520,15705358563),(521,16242229475),(522,16242262243),(523,29922832695026112912244742),(528,139104396075184),(529,174244845044915012151693700691945658449975),(538,9187523510829668032710),(546,1621357445551800360),(547,1621361843598311464),(548,891425031574052344718489354278),(574,5050894432363975042791408939614230),(576,11879637135),(578,138555177189585),(581,4237620726563626614101396905160139809355432016),(582,13429788193594314162220),(601,130307833077937),(602,38690127656593473002618906),(604,12685041810),(608,133605361377487),(609,7707632599821125204926016757661747),(610,111829918476951087208980562),(624,38690127755702903992205394),(625,18582121524761859277412751017284279087255094233091331544277002),(628,132506990731433),(629,13724936101522781667380),(630,13724936103172250427444),(641,123617129618052973334986786),(642,133605764063447),(647,163354646046384696539016463816118745096239),(651,136905573933240),(653,16712007849),(658,15704481907),(666,930969599781064648770395283512),(676,136901815566489),(683,237503102533726),(690,14351864145614343323654),(691,616549754764057169553382670384),(692,14499438098204019736582),(693,129660319644891343849947155),(694,2312442300355490579888528234397714),(695,14942159955973048975366),(696,15089733908562725388294),(697,15089887040847405711394),(698,3449143),(699,1616823056242884630),(700,3514655),(701,3547451),(702,3121523),(703,3350799),(704,14315123789751604543522),(705,14647165183078376472610),(706,3318039),(710,114852675792886374056296508),(711,157788509519966),(712,14794739135668052885538),(713,12802463742563576889358),(714,3187043),(715,3187015),(716,139104933011640),(717,3350827),(718,132503769120913),(719,3383599),(722,166584602542174),(724,309519165923712734181814820878),(727,1139544858761240749),(728,117659825176744),(729,15503909074),(730,3383607),(732,1364621477110136854),(735,3547447),(738,3383611),(739,302075505649868013033444655118),(743,13872496542762679066649),(744,15638061258),(747,80273610948709),(748,38690127656591273710993430),(749,247615514018881117781284241414),(750,3285347),(751,3318099),(752,1824012830304206914),(753,80273610948638),(754,1837523629186318402),(755,1035908187906162790),(758,1139544861915447469),(759,127008761233542),(760,262466865186225991416331452422),(761,3023183),(763,3481935),(764,3514703),(766,1139543212648227026),(768,1089951383434608754),(769,127008022642823),(770,3383643),(771,309521584144435491191057088546),(773,3514715),(775,116009685147786),(776,1080944184179867760),(778,16712106215),(779,136123914015001899112730726362450023825418),(780,1094503917571096746),(781,702641815480746012),(782,1116972981198831736),(783,1053922586415644778),(786,3383655),(787,2941263),(788,940873120095352194018654511133),(792,76473708765689468830515373),(793,98968060395688),(794,117657944973335),(796,127008023109782),(797,2973999),(799,12802589885139417382954),(800,2535600816102142132265419658395682),(803,16712106209),(806,139104933011681),(808,936862532081139847),(809,202868486258782),(810,4612194984016132948048),(811,16175079644),(812,11179276380811836080154),(813,968387732895285383),(814,2474741208494851100910749900685350),(815,287236849716500806075570118703),(819,127008023109779),(821,76171477315286115045523487),(823,2596457951153937292122937868648504),(824,3449209),(825,38690238422652149052342320),(826,1053962173532463302),(827,15200693644017212915800),(829,15680308985535077875792),(830,14020088508102268911676),(833,38690127778221451616387128),(834,3383667),(835,4612231017210527318076),(836,230906032767070),(837,233105056022622),(838,235304079278174),(839,1843281),(844,123615100291544634567647238),(845,12765561280205473407007),(863,684627416971264024),(881,190773858353246),(882,31435871654542306642878486),(898,896342341883292443312474710090),(914,113643749955250745678168117),(915,1139543212648169617),(916,80273610948662),(918,80273610948666),(920,927821796849270862),(922,1747451636638908482),(924,981864992377716826),(926,1053965464549842987),(927,8560329696078256980112),(928,13097485548602093813766),(930,282281160218219458583758716934),(931,128646484713515),(933,567631366935083183760035983048725752152090),(934,6494033123002691993736),(935,1135006073687965820),(937,1450038),(939,15033565238),(941,103915124400182),(943,1049453074198962316),(944,139102986313901),(945,101716369547318),(946,16711819448),(948,127008761372806),(949,916151800327005093586069315639),(1018,91282533492991351870316558),(1032,133605361377478),(1033,1008885488952279089),(1034,12322934001327489499206),(1035,196819561537603),(1036,196819561537571),(1037,13893189774),(1038,14430126151),(1039,11142049619144025038865),(1040,1135039057694302232),(1041,2941231),(1042,9150621011627119288416),(1043,302075505649895039029792260122),(1044,1094503917638443206),(1045,13872496542763753201752),(1046,227057742069854),(1047,1080943081916342302),(1048,3481959),(1049,684613670324084766),(1050,38690127778214854546620472),(1051,36876702132791713634959448),(1052,1058466873409683663),(1053,118211460325511),(1054,235226743528457478738983337998),(1055,3547423),(1056,11142297321521979711530),(1057,3023151),(1058,118210788794503),(1059,15705260155),(1060,129207784521866),(1061,11142315338119512449038),(1062,1360145914559447054),(1063,932354533937168400),(1064,138555110105273),(1065,1900520476924289249056858630720540109952527006509314596891),(1066,9298212923638247186507),(1067,14430118038),(1068,12416606354),(1069,74962440810706743259365583),(1070,1139531662541144204),(1071,103914385932346),(1072,8670956120623251865734),(1073,103914385932318),(1074,6369280803736156874078517545369659),(1075,1974497),(1076,232756908816962640674497576974),(1077,138553095839802),(1078,3416379),(1079,2474686722508953642401609564733454),(1080,1134987379708313724),(1081,1008886590141939808),(1082,247613398103490327562007412770),(1083,1843407),(1084,1040449725382910154),(1085,16980386011),(1086,3481903),(1087,1396217593001721878),(1088,11585361489697134043162),(1089,2547999),(1090,16616688732438838669006218255830958086),(1091,117658147283078),(1092,15101296721),(1093,38690127656586875127513102),(1094,3547439),(1095,1950085030084919310),(1096,3416445),(1097,2580791),(1098,302075505649890532680580415510),(1099,1139547611231699122),(1100,1094504467595583658),(1101,3383631),(1102,3416411),(1103,16712081592),(1104,136899466526856),(1105,139104933011688),(1106,1121524414682103910),(1107,15200693639618629533776),(1108,136354475286558),(1109,136355549806721),(1110,136354475286582),(1111,121508719665298),(1112,936862535235272838),(1113,38690127656611067336474650),(1114,14631485535),(1115,5387070839946763231283),(1116,13208413754460270542886),(1117,136353267253343),(1118,309519165923766777377276010522),(1119,1040455773166624934),(1120,120410415939723),(1121,1053905541636317214),(1122,1040455773166624902),(1123,1117019166458519654),(1124,132506722033840),(1125,132505111175335),(1126,16175169712),(1127,3481969),(1128,1135030266030686301),(1129,129206173802669),(1130,968388282986668167),(1131,136351858401432),(1132,3449203),(1133,132502963200105),(1134,9298244509318241452204),(1135,1058470171944542378),(1136,9335151502766045102236),(1137,113812742193233),(1138,1400645325454360590),(1139,779209057533853835),(1140,2028404384168011861222355525255174),(1141,13873055053439984148536),(1142,1008885487810895901),(1143,128658095923410),(1144,13208332681418425950255),(1145,1135043453391888414),(1146,3416435),(1147,302092432677594131828148944918),(1148,11142315338119445266446),(1149,63143380721484705236625015661474562108),(1150,111830250549877308759097394),(1151,648580472641036335),(1152,136347495784491),(1153,1008889885857407005),(1154,85772108308510),(1155,11142297321521912561678),(1156,3121467),(1157,930969599633468180381940777009),(1158,1058466322848465038),(1159,129207784038539),(1160,1058466323318267982),(1161,1661854653933207566),(1162,111225898279992692725637137),(1163,113643491664804369251631160),(1164,1139543212648317098),(1165,13651694063531701583922),(1166,3689727159996663783430),(1167,62481180355089345362587648679091830832),(1168,15385134060407697850418),(1169,38690127656586875127545894),(1170,11437499272096421175334),(1171,1044962121573064870),(1172,111830139837875022511693879),(1173,1008892084880662553),(1174,15638126742),(1175,13060772240176380764199),(1176,85771571437598),(1177,2028463814962743016479027989069842),(1178,13577853047339735679024),(1179,16616688732437931827063051094646210566),(1180,123154966773785),(1181,1035951066040360999),(1182,139102986403957),(1183,11585118260682304167978),(1184,3481963),(1185,267427390867306544109615136794),(1186,139104060407989),(1187,11585073225236054728730),(1188,109412288167125514036142127),(1189,32644945066126123295170586),(1190,3416427),(1191,14430126103),(1192,761188061149233288),(1193,1695839),(1194,139102986403949),(1195,38690127656593473002684458),(1196,132506990731472),(1197,1802335),(1198,1044962122311188519),(1199,133055538454737),(1200,136905573687442),(1201,1058466323049865370),(1202,14430126287),(1203,896317492729028774),(1204,1058470171139195019),(1205,139104933011682),(1206,1094495120404332698),(1207,13577366650333239574576),(1208,3449191),(1209,1040449725315760270),(1210,113259361722383),(1211,111225898279992691517685777),(1212,16712007833),(1213,968389382498762887),(1214,986406529518493846),(1215,16624574910307145563291670),(1216,1085497267669557424),(1217,131951865233435),(1218,118207903088787),(1219,1843399),(1220,15101255890),(1221,1008905284121591904),(1222,136905573728361),(1223,16711950520),(1224,133605361377430),(1225,1058466322915647686),(1226,16712106153),(1227,14764392465),(1228,1135039612953886928),(1229,4612231017210527285304),(1230,132506990280809),(1231,626454483893438820745411682352),(1232,563003285842837578),(1233,15503859878),(1234,1099011915513651410),(1235,1135030261869674527),(1236,13356005721448725102666),(1237,702645114417438744),(1238,7018295619367111311143578477486111),(1239,38690238436155800974745660),(1240,98967925956662),(1241,133056008241367),(1242,13577312604388730871887),(1243,601711705544260172884920885287),(1244,1089970077414260850),(1245,228707009511518),(1246,38690238463189494440640604),(1247,6789090952341408063623),(1248,124524082349806706056069180),(1249,98967590600762),(1250,1135039612953878736),(1251,1099011915446411474),(1252,38690127656593473002684442),(1253,38690127656592922642825242),(1254,138554908754109),(1255,14430126215),(1256,133055739748507),(1257,98967590600734),(1258,14429085719),(1259,1950088878576943126),(1260,9298276039463032791218),(1261,1094503917571063974),(1262,13208413754460270772294),(1263,136904701657257),(1264,136905574195431),(1265,1139547611231781084),(1266,129758143275051),(1267,1094503917638443174),(1268,94905178255162380384550943),(1269,84122707067015),(1270,1139539913509019818),(1271,4462659989830088026284924535791666),(1272,1053911039865626654),(1273,1139539913106366621),(1274,9150566928848098377817),(1275,9187491976283071316070),(1276,1062978719844090062),(1277,1139543212648366256),(1278,127008023134415),(1279,224308023312483),(1280,1085496716772638893),(1281,828755250437603473),(1282,1135039063265132746),(1283,2535600817310809674953263623241762),(1284,136901614207111),(1285,1058466873409659034),(1286,138553566380188),(1287,1139547611231781052),(1288,138555177189617),(1289,9335151511563211866284),(1290,118211594092690),(1291,309519165997517728723721584674),(1292,932356186828841099),(1293,1058466873409249419),(1294,1139544862251368668),(1295,111225898316026438285582384),(1296,14429634643),(1297,76171514204242620793954453),(1298,8117414168128732201100),(1299,118211594018951),(1300,132506990542953),(1301,14429085767),(1302,133056410894551),(1303,1927611016977039451),(1304,4206308054953573842962),(1305,856691383371008017142481829967),(1306,84122707067025),(1307,15101288605),(1308,851274898848587915),(1309,11275657367),(1310,113652604392412726822567977),(1311,1135039612953878753),(1312,12617851047),(1313,916182623507745332878251966514),(1314,132506655146199),(1315,1121528814205984944),(1316,16980517037),(1317,15503909014),(1318,113643749955257345633607733),(1319,8966180598543021719758),(1320,15532708012446477598770),(1321,16175169735),(1322,136905372598448),(1323,14020088512500852293692),(1324,132506722107537),(1325,1139544862318485692),(1326,316949526279534255527774609455),(1327,1053969321029140687),(1328,981843547941068830),(1329,856691383371008017142481805338),(1330,13355929156955920621615),(1331,981853444753825822),(1332,1909594969065898043),(1333,316950433269082905973854011442),(1334,1139547611231772903),(1335,103915124400158),(1336,316949526759091033205973098518),(1337,8117414163730685657232),(1338,14161445043),(1339,132503232192542),(1340,136901614207006),(1341,129208119345182),(1342,9298280541963685331113),(1343,136903627784376),(1344,9298276039463032750258),(1345,1013424827003142312),(1346,128105453920404),(1347,828761847775830152),(1348,927771213206642703),(1349,6936804533563976482933),(1350,828761847775830161),(1351,13208386729564038815782),(1352,129207314800782),(1353,224308023345251),(1354,9298244509314483322985),(1355,13245185627274198171662),(1356,129758144512172),(1357,9298240006267967209642),(1358,1116991675178483832),(1359,129206508961931),(1360,1135040161366614133),(1361,109412288162616967747461162),(1362,76171477310752275358351477),(1363,124806650757288),(1364,113643749955257346237980728),(1365,133605361377415),(1366,698140965169389598),(1367,9298240006267967250602),(1368,648580472037040158),(1369,4929066279031579845472555744329754),(1370,127001244287006),(1371,16711999657),(1372,1121530463204958380),(1373,11437499272096421175318),(1374,1121521114201555112),(1375,1704031),(1376,10201325592),(1377,8338838141910135947288),(1378,810742502202212376),(1379,1053941280395296874),(1380,810742502403670154),(1381,927840490828922958),(1382,1035941169227751463),(1383,35364769946384300396568582),(1384,85768014356507),(1385,132503769120937),(1386,54408008319304680359378960),(1387,1616818657659502606),(1388,981870484633411611),(1389,1121528813870399656),(1390,916150891492403735600097411122),(1391,1035926881885814886),(1392,1139547611231748280),(1393,8265123242997524987979),(1394,11585037196439035658266),(1395,132506722099345),(1396,133605361377489),(1397,11437247068317056983059),(1398,14905496164052754554914),(1399,968367938397724810),(1400,8265069139324829949967),(1401,76170591758954743282745492),(1402,11142081144891508072462),(1403,1139544860841705629),(1404,109412398870107956040917039),(1405,118211594313875),(1406,1067467472507117710),(1407,222109000056931),(1408,15053106169082507141186),(1409,7896143309036734971920),(1410,108203325476538538166509615),(1411,1044962122311016615),(1412,986402681496150155),(1413,963137300016918435382201303046),(1414,129206979223647),(1415,15101190289),(1416,1843345),(1417,65894352951988664249311282),(1418,117660429123741),(1419,123709756719132),(1420,1013427567862210587),(1421,16712097973),(1422,963137299869344482792256454666),(1423,9335137998015349260457),(1424,8762627419283298188611834432176187),(1425,113643749955257342412333097),(1426,139103053725791),(1427,316949525762953342426439565323),(1428,1139547611231649980),(1429,133055269265467),(1430,1139528366153957544),(1431,76473745533047688618008635),(1432,1121513967308374118),(1433,1094503917571137738),(1434,129207784661199),(1435,316949525762813730838326591507),(1436,132505043869801),(1437,16711614569),(1438,132506721845393),(1439,52662273027385487139639426982804636963599024980514936855187415054),(1440,15503999015),(1441,16711950393),(1442,8966203116541158236328),(1443,133606435250342),(1444,8966176083386709696551),(1445,284378443896436931817558840689807240799367192513953823),(1446,11142927924436998111246),(1447,11437526291494759424041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec3e683531389 0x148c5a5830108d2 0x27163e581c10fa6 0x16040c081d714c9) (w 0x61434c85650c46 0x1fc42581f90316 0x214c20f89c50f5e 0x3ec08482190dde)) (q (w 0x1e7c572829b020a 0x12fc29187330f8e 0x1f4c3e581c1127e 0x97c10c89d890a7) (w 0x7cc0fd82cb04ce 0x2d2e3e48411031a 0x60457c8155040d 0x15cc2c186230b5a))) (q (q (w 0x1f1c42581f9030a 0x26ec4a6888d0e66 0x155c2bd81c1127e 0x2d46155855d0a46) (w 0x160453281a30a69 0x87c4ec8565080a 0xb2c133825f0432 0xa8c0e081f303f6)) (q (w 0x87c4e545358556 0x61429a4b53820a 0x1e42b285810a6b 0x107c5a98b5100ea) (w 0x214c15182ab1696 0x19ac3e581c1127e 0x1ccc3e3879f097e 0x22343e887590ee6)))) (q (q (q (w 0x19b42ab857b0b7e 0x26ec4a6882d0cf2 0x1f4c3e2855d0a46 0x992335c78902b6) (w 0x105a429c1f90286 0xaac429818b030a 0x2d4c4e5829b0212 0x15ec2df888d127e)) (q (w 0x27ba5a5c5230aae 0x2d4634389ef8776 0x9bc06a80d7082d 0x16fc0c6842304ca) (w 0x2492211c2210aae 0x188c2818573030a 0x2d4415384230812 0x16fc39987c708c2))) (q (q (w 0x6f40df85230aae 0x108e38882211696 0x2d2c21181c10f95 0x1f3c550876b0442) (w 0x1f4434488d90cd6 0x1e2429187590ee6 0x1f142ae815b0e22 0x26b440d466b8fa6)) (q (w 0x206e034807f0f5e 0x15942c081fd1661 0x2d2e0c5818504fe 0x7d40fc86cb031a) (w 0x1e7c084881b02a6 0x2d463e987330f8e 0x160420581a3084d 0x1e42b885650c46))))) (q (q (q (q (w 0x6340f981f900ea 0x1e244d68b3296ab 0x2d6612e814896af 0x1ebc03f8b5b83f2) (w 0xaac5aa87c916ae 0x11845a889cb053e 0x1d6439987c70f3e 0x182c2bc8b53097e)) (q (w 0x1a244b8888d0d1a 0x148c2ab857b127e 0x1e243e987730aba 0x11ec241820696a3) (w 0x98c29d85ab0342 0x1bc0a184d90ad2 0x7cc0fc84d300f2 0x120e20f818d0822))) (q (q (w 0x54c0fc8b4b0d95 0x27143d7807f1096 0x42410c84830f92 0x1f1c3cf8ae50536) (w 0x24fc2ae85230e66 0x18d2241c7cb0fa6 0x684165826304fe 0x1d403c85650b02)) (q (w 0x1e7c0f981f903f6 0x16ae3b987330f8e 0x42403a8b591395 0x62c0c285810aca) (w 0x120c15182ab0b56 0x19e44a6893f16a2 0x15e444685bf0af6 0x155c41689bb16a6)))) (q (q (q (w 0x1ccc3e3879f0d1a 0x1e2429187590ee6 0x2c2a241c7d30aba 0x66458a45ab820a) (w 0x53c44282cb0dde 0x1e7c148814901ae 0x1f140ad87330f8e 0x109c2518448938b)) (q (w 0x188411c840b0a76 0x15942b7862f0b02 0x99412f80d70342 0x1b2c0fd827f138a) (w 0x1f1c3cf815303ee 0x6fc0e084ff0e66 0x22343468579037a 0x20b433c85570b7e))) (q (q (w 0x63459b868912e2 0x148c3e2855d02b6 0x102c16e842a8c5f 0x15bc2b486210bd2) (w 0x2cdc317807900fe 0x1e7c47d87c9031a 0x6ec25f87730e66 0x19e40e087cb037e)) (q (w 0x148c3448971105a 0x18be3e2855d02b6 0xb2c2c081fb15e9 0x35406b827f0aca) (w 0x1e7c0a981490d96 0x109a4e2c7330f8e 0x11dc01d8405034a 0x2d5c4d680d50f92)))))) (q (q (q (q (q (w 0x7c43d7826504be 0x27140f7807900fe 0xa8c153828b050a 0x22342df89710c5e) (w 0x155c34485790c16 0x1ccc3e3879f0d1a 0x1f4c2ae85230ee6 0x1f2c0de81bf0376)) (q (w 0x56c3e284830382 0x16020f7c7590f12 0xaac0c581850b56 0x272c14d893f10a6) (w 0x155c2bd85bf111a 0x27bc29e44838a46 0x35c2d585810472 0x249413281f70342))) (q (q (w 0x20b433c85bf111a 0x1ccc1108483037a 0x15ec4a3879f0f8e 0x18be38885230aae) (w 0x15bc3118aed1485 0x6340c584e30d32 0x251c082881b0c5e 0x15ec2df868d0c16)) (q (w 0x148c34488d90aae 0x7043e581bd037e 0x1c442ae82210906 0x138e3cf87c70e66) (w 0x854104849b08e5 0x24944d682670596 0x1bc0f887af0d4a 0xa9c14589c500fe)))) (q (q (q (w 0x6f43e584e30546 0x120c0dd81c1037e 0x15e4305888d0b7e 0x1f3c110868d0aae) (w 0x1f142ae866b03de 0x1ccc3e3879f02b6 0x1f4c29187590ee6 0x2d320f7c7110f12)) (q (w 0x1a92271c5cb10fa 0x1a4037833b06b2 0x1c443ac8b0d09c6 0x148c43689bb022e) (w 0x7bc3e987d10ab2 0x26043e644e38f12 0x1f32317c47908f6 0x281c1dd81fd0cae))) (q (q (w 0x18bc4a1853b0a7e 0x7d40fc81fb030a 0x156439987c7120e 0x171433c85cb10fa) (w 0x1a9232bc523053e 0x206e037866b961e 0x45c27187cb0cae 0x1dcc14f886d1376)) (q (w 0x7bc58c85230eb2 0x1f442ac87890e22 0x2d1424d44e38fa6 0xb2c0be817f00ae) (w 0x1f2420789d91502 0x1f1c3cf846116aa 0xa8c25f87590e66 0x2d4c27182a70556))))) (q (q (q (q (w 0x25c42ab888d0ee6 0x15644e582190d12 0x2c643e985230fa2 0x15e3c4871103de) (w 0x1d403c85351109 0x253402b87cb16b6 0x15e444685bf0cda 0x155c41689bb1396)) (q (w 0x1ccc3e3879f0d1a 0x2c6429187590ee6 0xaac3e885590e22 0x1e243e984e3054e) (w 0x28dc45a405783de 0x138c15686ef00ae 0x15e0f787d30f12 0x22140fb81ff0d49))) (q (q (w 0x35c12e840f0806 0x1e7c59f81490f92 0x6fc25f87330f8e 0x15e40e087cb037a) (w 0x8642ab888d0d1a 0x100e2ac85231392 0x1fc037866b0f5d 0x2c643b9840309c7)) (q (w 0x14d606a8b1c8807 0x14d40a481f104c9 0xa9c1428b4f0b02 0x155c2bc85bf0806) (w 0x1ccc3e3879f0d1a 0x156458c85230ee6 0x12a2201c1bd037e 0x109c312864f0d1e)))) (q (q (q (w 0x63443387cd087a 0x11cc3e4840508f2 0x100c586861908ee 0x15c0dd81c10f96) (w 0x1d643b987d10ab2 0x1e240f787110fa6 0x7ec0c689f680af 0x138c201c1f503f2)) (q (w 0x21b443e89bb0ab6 0x2d6a32bc7110b96 0x1a342ab8579111a 0x6c410585b0920f) (w 0x14544bc82cb09e2 0x15e40a4863504fe 0x156c3e684030b4e 0xa8c2718773120e))) (q (q (w 0x1dcc32b82a1053e 0x195e3888b190a46 0x100e0fa82030805 0x1962483c3d512b5) (w 0x1bc3778403055a 0x22d458786a5120e 0x148c3b98657022e 0x109a201c7111632)) (q (w 0x196631086578816 0x1f244bc856f0876 0x23ec31a80d704ba 0x15e433c89710292) (w 0x1e7c346882d0d12 0x1f2c25f87730e66 0x18dc205844891f7 0x7fc4fb85730c46))))))) (q (q (q (q (q (q (w 0x1ccc3e381f703f6 0x2212224c4ff097e 0x6f40df818b030a 0x20fc29a8148927f) (w 0x11240ff862d0b02 0x7dc39987c70f3e 0x156c3e6893f06c6 0x1e7c10d821f11f6)) (q (w 0x148c3b987330f8e 0x6f40df81bb1632 0x82c50043638382 0x13c422c85b106ba) (w 0x18d413f851512f2 0x17343e685790292 0x148c4e4829d0ab6 0x196445244499632))) (q (q (w 0x35c4bc856f0876 0x25c42bc81490c6a 0x23ec2d185a70ab6 0x112410f893f06c6) (w 0x1dcc39987c70f3e 0x6ec58c84bf0a46 0xd8e0e087cb037e 0x25e4224c2fd01e9)) (q (w 0x1736067863504fe 0x1f244fb89b71689 0x9942ad818d0f9a 0x16242bc85750d1a) (w 0xd8c14285cd0292 0x1c4458c85230ee6 0x15c20181c10f96 0x1d643c487d303de)))) (q (q (q (w 0x99c2e685b886c7 0x1f34101856703ee 0x11e4156818d10ce 0x11cc35286ef0f92) (w 0x2c3458789070c32 0x138c1b18117116a 0x100c0dd81c10f96 0x148c3ac877300ae)) (q (w 0x1e240f787110fa6 0x20e431787ca80af 0x295c29d83670776 0x171446c86790992) (w 0x20f414d81fb0b92 0xd8e2ac82210a46 0xd8c201c2ad162d 0x120c08b88b51036))) (q (q (w 0x1f1c3cf85591542 0x88438887d30e66 0x18d455d43638f9e 0x634598826704fe) (w 0x172443e857503f2 0xa8427187730b96 0x1c443e985231632 0x20f22b3c7730442)) (q (w 0x1a94156806f0406 0x22d44838b0f0dde 0x159c2ad8483022e 0x1f1c3cf83630fa2) (w 0x88438887d30e66 0x1daa1b1c7730f9e 0x148c344842311b2 0x2a843e985590f9e))))) (q (q (q (q (w 0x10142018a6a8847 0x2c34239847708f2 0x15645508423116a 0x100e3e782210fa6) (w 0x1c44211cb191391 0x9fc51180f08acf 0x1bbc0a480cf0c6a 0x15e42b382ad0516)) (q (w 0x1c443e985230d1a 0x16e63b987cf0442 0x156c2e6c8670f99 0x1f4427187d30b72) (w 0x1f2c3b981bb0806 0x1d6438883630382 0x229410184aa8b73 0x172c28888cf0876))) (q (q (w 0x29ac20f894709b2 0x11e42028413055a 0x2c6423b86ef0d4a 0x2c344838b0f08e6) (w 0x16e42a98117116a 0x7043e584030fa2 0x1f3c11083630376 0x1e2438881ef00ae)) (q (w 0x15e3e987590ee6 0x181a0f7c1c112ad 0x2a4c0c443638402 0x62610f88850ae2) (w 0x25aa201c4210f99 0x144c21d8427080a 0x1a244b8818d09de 0x27ec3e645b98ee6)))) (q (q (q (w 0x131c27684ca8c5f 0x1966334840909db 0x1dae2c085730b2a 0x103c26988eb0861) (w 0x15bc0df8b268fa7 0x132c26e80ab06de 0x177c4dd88f5098e 0x1f2427786149037)) (q (w 0x11a41eb89549073 0x20f608780410f86 0x1c420a1c1430e21 0xaf4452c6ef01f6) (w 0x50c13182670596 0x22d60f981f903f6 0x23ee0c688eb853e 0x7ec21d843d0c5d))) (q (q (w 0x4c00b81f70852 0x7dc0fd89fa8c5f 0x10ec21e80150f9a 0x188c20584270856) (w 0x62431782630a06 0x1f2c47d81bf037a 0x63439987c70f3e 0x70445a8ae48313)) (q (w 0x9ac31788e8916b 0x97c13281bf037a 0x1f1c3cf829b169e 0x622317c18d0e66) (w 0x22d43e5862f0442 0x21b444685bf12e2 0x26ec2ab8689166e 0xadc596462f831a)))))) (q (q (q (q (q (w 0x6441bc886091d3 0x16c41d5836b0f86 0x226430c84930602 0xd9c47581bb0522) (w 0x182c10c82d709ae 0x22d43e5840f0d1a 0x16fc4dd886d111a 0x158431787c90aae)) (q (w 0xde629a87108323 0x6f4430c26b0b02 0x2d3c12f8265037e 0x1f1c3cf81910536) (w 0x16fc4dd886d0e66 0x25620c8c5610aae 0x11e423f87cd1346 0x2214310818114ca))) (q (q (w 0x229415e883d0ade 0x24fc3e9829f0f96 0x1e7c10c821f04ae 0x1f2425f87330f8e) (w 0x11fe0c2818b0306 0x10ec452c4ab0f99 0x2264218891908f2 0x6ec0f688b5881e)) (q (w 0x11fc0f7829b0f96 0x18bc3e481910306 0x19c44dd894d10da 0x1584416864f0d12) (w 0x249443082648323 0x2d3c39987c70f3e 0x137c26348618442 0x23ae31081730812)))) (q (q (q (w 0x15bc47dc1050e21 0x6f4430818b11d6 0x7bc14d8b4f037e 0x6443e78221128e) (w 0x155c43688f50b7e 0x1f1c3cf862f1376 0x1d643b987890e66 0x1f442b0815b00ae)) (q (w 0x7f420141918f8a 0x1d4388486183f6 0x22141008402920f 0x4c0fd8861120e) (w 0x1f1c3cf81f903e6 0x27ea201c18d0e66 0x10ec21e87cd0422 0x102c00b87409287))) (q (q (w 0xffa3a0c4270852 0x1f3447485b1091e 0x13aa4a1c43d1286 0x102c1cb85dd0cca) (w 0x158421385090a1a 0x1f3410589fa89d7 0x177621d843d1286 0x1996338897109d5)) (q (w 0x100e0c6840304c5 0x16d4418866d09d5 0x19942d184030b76 0x6343e587d10a62) (w 0x1e438844038436 0x7cc4838861110a 0x1ccc3e3879f03f2 0x1eba4a1c7d104de))))) (q (q (q (q (w 0x14b43e582db166a 0x25563c4852f0f86 0x241c4abc1490e21 0x102c31089550ade) (w 0x15e42138429080a 0x250c2d185a712e2 0x6340ad87330f3e 0x100c12c8295043e)) (q (w 0x1f2c3e785dd0526 0x15c3e2852d0a52 0x1dcc3e887890eb2 0x250e34c87108807) (w 0x1e7c14c81f9002a 0x8a426949818e66 0x1ccc3cf8741014e 0x63421384050f9e))) (q (q (w 0x15ba4d6c7590ee6 0xa5c4d689550166 0x177c1b68981037e 0x8bc11e86210c46) (w 0x101420584d9072e 0x10a4284850d09d6 0x20c4436866d084e 0x16ec2db85b510fa)) (q (w 0x14c4399879f04be 0x63429787c50ac2 0x1f3c2ee87590ee6 0x1e2429687cb0a52) (w 0x64420180570fa2 0x9940a182988167 0x109c31685bf0af6 0x218428186230816)))) (q (q (q (w 0x1ccc3e381f903e6 0x36211ec18d0f96 0x1d0431081090b0a 0x10a457580170816) (w 0x25c414c8265084e 0x16842d1886d0aea 0x634399879f047a 0xde4132401784e2)) (q (w 0x102c213862d0b7e 0x6f428185810c46 0x9ac1378017037e 0x6342ee84030166) (w 0x1dcc39987c70f3e 0x1f2c3e880570eb2 0x64429487cf0a5a 0x11343e640178f12))) (q (q (w 0x1d640cc82010052 0x241c00988848167 0x1ccc3e3879f04c6 0xbdc1798b02847b) (w 0x10ec22288290406 0x8f42da866d0a12 0x218405985730c6e 0x7e40f9806903f6)) (q (w 0x15843ac87330f8e 0x1dcc10d87c9081e 0xbdc13d80f48167 0x1b2c06788290052) (w 0x14242e782630876 0x2cc2d186710aea 0x1f2420785610ee6 0x17bc17187ae8167)))))))) (q (q (q (q (q (q (q (w 0x8f63ac801100fa 0xdc03b89111091 0x7cc430823d110a 0x1ccc3e3879f03f2) (w 0x15c3ac87730f12 0xc4c599423d881e 0x15e40a4807f0f5e 0x9bc12c823d0b4e)) (q (w 0xa4c26984d90166 0x1d643b98219052a 0x103c3e2815b00ae 0x14b43e587c90e22) (w 0x14bc3e185290f9e 0x2a443d740b38f12 0xa4e3ac806900fe 0x97c29a826b0b01))) (q (q (w 0x17ec41f85bf0292 0x1f343d78201068a 0x186448c83010626 0x21840dd81bf052e) (w 0x1f1c3cf81f703f2 0x1f0c3e2815b0e66 0x14b43e5840f0a5e 0x76a14ac5290f9e)) (q (w 0x153c09c847900b6 0x160415e83d710c2 0x3e407d85ab0dde 0x1ccc3e3879f0532) (w 0x9ac06b80d5126e 0x15d45a7825f04ca 0x16842d1859f10da 0x1f1c3cf80b3052a)))) (q (q (q (w 0x15c3ac87730e66 0x1f2438882930fa2 0x1f2c29787c3002e 0x2d040c887890a5a) (w 0x1f3c00b87c9081e 0x64429685290f96 0x124c20840178f12 0x16c410c8a0f112e)) (q (w 0x9dc13e825f11d2 0x63420f85b904ce 0x16e3b985570b7e 0xc0418983450f5d) (w 0x6ec58984770167 0xa6c13281430f96 0x104c110894703de 0x21b42df805b0f9e))) (q (q (w 0x1a344dd85570bf2 0x158c3b9841f031a 0x2ae202dc2c90f9a 0xaec474819188a6) (w 0x299423c8a0e83b7 0xa5e277840503b6 0x56c3e2805b1071 0x5c3c4875900ae)) (q (w 0x8e41c189328533 0x11dc20284c70996 0x804589839d0166 0x2cdc132814303ee) (w 0x272439987c7124a 0x223447a868d0bf2 0x7bc3e585570b7e 0x21b414d81bd0376))))) (q (q (q (q (w 0x2ce11085631376 0x124c0e9843b1571 0x76c2b7854b0c92 0x131c26584d9015e) (w 0x14c4399879f080a 0x1f2c16487cd0ac6 0x10c423c8934815f 0x62c0f680af08e2)) (q (w 0x6ec0df80b30306 0x23d432787cb0536 0x20b40f789c910da 0xa643e782211376) (w 0x1dcc3c4805b0f92 0x1f342b1875902b6 0x1f1402b80170592 0x1e403a856e80b7))) (q (q (w 0x2be0b9871100eb 0x2cbc2d840b38402 0x166413b827d11d2 0x16c29487cf03b7) (w 0x5e02b8789002e 0x19940f981d50a05 0x102c311821b050a 0x16e4b8818d084e)) (q (w 0x8e60ea81bd03e5 0x1f1c23085dd00b5 0x16e25f85310e66 0x1f442b0818f0a11) (w 0x1ac103418f8f8a 0x11042c188850b5a 0x98c009818f087a 0x63439987c70f3e)))) (q (q (q (w 0x1ae10d82190fa2 0x1f1c3cf826f015d 0x104403580af8e66 0xa140fc81f300b6) (w 0x1f4420f821b043e 0x63411c86710f8a 0x11842ee865680b7 0x50c0fc406b897e)) (q (w 0x1f2c0e0818f9396 0x994281862300d6 0x25c411c805b04be 0x155c344888d0b7e) (w 0x1ccc3e387d10ac2 0x16e0c687c502b6 0x2b8413b827d0b61 0x124c20284270876))) (q (q (w 0x5fc53a420792d6 0xa6624b889709a2 0x1a244b882070822 0x13bc50787cd0ac6) (w 0x15c3c4805b0592 0x5c15187c502b6 0x1d643b9818d083e 0x155c446818e80b7)) (q (w 0x63c0df8378831f 0x9945a7826b0b02 0x16fc11c8925040f 0x1f442b08557111a) (w 0x88439987c70f3e 0x19142cb82dc86db 0x10a425781d3068e 0x34413943798ac6)))))) (q (q (q (q (q (w 0x10fc2c8803b0b82 0x6340fb801306f2 0x7ec0e8403b846e 0x9940c781c10076) (w 0x25c43278239124a 0x1a24416888d0b7e 0xb243e685630aae 0x1f3c110836d09fe)) (q (w 0x1f1c3cf818d00b6 0x1d643b987890e66 0x1f140ad80570a62 0xf41d5403b802e) (w 0x68c11e88850f86 0x135c26c83670a12 0x1f1c3cf840f09a6 0x19c4346860b0e66))) (q (q (w 0x4c0f982190d12 0x7e43b985bf04c6 0x1e242ab888d0eb2 0x221426c8b2280b7) (w 0x11ac23c803d0a96 0x173c06c40d194ca 0x188426c858500ea 0x344202818109a6)) (q (w 0x98c009805b0f96 0xa140fc81f3015e 0x86410d821f050e 0xa8c39987c70f3e) (w 0x19c42df89bb129a 0x155c44682390d12 0xdb43e787d10ac2 0x1f1400b803b0f92)))) (q (q (q (w 0x1e243b9875902b6 0x81c12f405b80ae 0x1f1c3cf823900b6 0x5c3ac87730e66) (w 0x15842ab85bf111a 0x1e240ad87c50fa2 0x299401e874480b7 0x7540ec884b08d2)) (q (w 0x212c26c890a815f 0xc8401e854b091a 0x604532846b08f2 0x16042b985950c96) (w 0x1f4c3e580af110a 0x86c10f828504ae 0x1ccc3e3879f0432 0x60c3e482a30a62))) (q (q (w 0xf625f81850316 0x192c28484a30919 0x1042a5857109b2 0x299423584790642) (w 0x20f437740418a62 0x27fc02040d18202 0x2a442580af0ae2 0x1ccc3cf82610286)) (q (w 0x2ba020c2a301a2 0x2be399879f11f6 0x7462e980ff0565 0x2bc2c085910aca) (w 0x1f2c068804104d6 0x1f1c3cf89cb168e 0x1f2415185310e66 0x16fc44689bb129a))))) (q (q (q (q (w 0x12fc34486710aae 0x7b445a87ca8083 0xf402081bb0382 0x22344dd894d0f92) (w 0x193c34486710aae 0x6140c58183105a 0x15cc11d85ce807b 0x1024084862301b2)) (q (w 0x23ac2c2881b0ade 0x50c05481f503aa 0x23d439987c70f3e 0x19c42ab888d1376) (w 0x158411089cb0d12 0x1ebc1eb8a0a8083 0x1c44085807f0f86 0x75415481f50dde))) (q (q (w 0x13741b740a981f2 0x131c265810301fe 0x188c2e984090566 0x23ac28185910bbe) (w 0x1041478a710152 0x14c439987c708c2 0x155c44689bb11ea 0x1062b082211396)) (q (w 0x1f24020841506d5 0x137c2b940418f9e 0x2ac20484c90c46 0x26ec47a88eb1036) (w 0x7c4475856f12ae 0x7040df81bd0516 0xf43e782210082 0x16c0c1818b030a)))) (q (q (q (w 0x1a344dd857911ea 0x1f1c3cf87d10ac2 0x1d643b987890e66 0x5c3e2815b00ae) (w 0xa5c3e540418076 0x8843e78a6d112e 0xa6202dc7730432 0x13bc50787cb052e)) (q (w 0xa8c3ac878914da 0x10402b82c9002e 0x1962054c03b0f92 0x35438840af8c46) (w 0x4c29a808081b3 0x74c1a3834f0c8a 0x6840d281f7095e 0x6fc057857f0ae6))) (q (q (w 0x99411b818f0382 0x1f1c3cf823904be 0x22344dd88f50e66 0x20b432785570b7e) (w 0x152431a40818ac6 0x50c0fa81fb0e22 0x1ccc3cf8942831f 0x76422384aa8343)) (q (w 0x74420b41d383aa 0x13b406881d30b22 0x68431b8669015e 0x272c0c7828f046e) (w 0x14c43b987330f8e 0xb243e684ff0546 0x193c2ab888d11ea 0x26ec4a6805b105a))))))) (q (q (q (q (q (q (w 0x2ac55d40af8f92 0x10243118571046e 0x1dac11d84c70992 0x2bc0e081bf037a) (w 0x1f3c040818b030a 0x23d42df805b0152 0x1e7c4dd8557129a 0x1dcc3c487330f8e)) (q (w 0x1f2400b815b0a62 0x158c3ac803b09fe 0x15c02082c90f9a 0x2c84452403b8f8a) (w 0x167c44683d70c9e 0x76415482390dde 0x13aa020c2a303aa 0x16d4418866d0e4a))) (q (q (w 0x15ba02dc25f0b76 0x99448380d90026 0x18b444685bf03f2 0x140c0b9862300d6) (w 0x10402d826b04de 0x1f1c3cf818d0bba 0x1f2c29887730e66 0x83c15f40418f9e)) (q (w 0xf5c13389f30596 0x15d435286ef04be 0xa542d18155029e 0x1f2c14482a30f8a) (w 0x1f3c29787c30a5a 0x1c441498b410a52 0x1dcc02087c9081e 0x1f140ad80570eb2)))) (q (q (q (w 0x5c14682890aa2 0x14bc3e1852d0f96 0x1e2401d85290f9e 0x5c0ed87d0802f) (w 0x1e2401d85290f9e 0x123c25d401780ae 0x1061ec83fc8077 0xa7c02dcb190e21)) (q (w 0x98a035c5a110da 0x21b42df829f0286 0xea040c9bb0aae 0x1dc442403b86ba) (w 0x10041ac87af00fa 0x7f410182010d4a 0x7cc0fd803b0f9a 0x1f1c3cf806b03f2))) (q (q (w 0x2d243e740778e66 0x150c52085b08153 0x226416b84d30926 0x19c43e4840f0fa6) (w 0x1dcc3e786890c5e 0x23a41ff85b0815f 0x123c01d820b0422 0x193c336891e8077)) (q (w 0x1714312818881a3 0x366110859f0b6a 0x1f3406c8b2501a1 0x8843e787cb0076) (w 0x1f24586861881a3 0xe1c04f41438f9e 0x80448b85090ae6 0x177406c80d10cda))))) (q (q (q (q (w 0x2bc01d87cd0286 0x2a403b81bb037a 0x14c439987c70f96 0x8843e7821b0432) (w 0x224c13140778ee6 0x1c440a28147053e 0x70403581f90102 0x2534338847e80d7)) (q (w 0x1f3c4dd868910da 0x45a040c18d0442 0x1ac040809f90ee 0x2b92035c77300ee) (w 0x16e2d0886d00b6 0x1de0fc84e30e21 0x21ba02dc1c100b6 0x2063888b1909c6))) (q (q (w 0x2a658c807f10dd 0x70402d825d0101 0x157c3e6803b0f96 0x8843e7806b0aa6) (w 0x2cc0f9405b8ee6 0x1e7c446823903f2 0x1da035c7330f8e 0x2c941fd4077911a)) (q (w 0x1dc040c557022e 0x63404f803c80ef 0xa143e78077007b 0x16e3b9822100b6) (w 0x16c03bc55f0b99 0x45c054405b8fa2 0x21dc054c7af0e22 0x2ce2c78148815f)))) (q (q (q (w 0x1f4068c711022e 0x6fc0de8291110a 0x1ccc3e3879f015e 0x21dc3d7825904de) (w 0x1f2c0e080a880fb 0x1f42af87cd0076 0x21dc12c82210f9e 0x157c035855680fb)) (q (w 0xa1443387cd022e 0x16c12b887700fa 0x1dcc3c4821b043e 0x1f4400b80570eb2) (w 0x1ae01a81b880b7 0x21b404f80771375 0x634413407d8536 0x1c442b38b190286))) (q (q (w 0xec3e6855f097e 0x1f40dd81c10f96 0x45c211407d8ee6 0x7e2057c8770e22) (w 0x1c44054807f04b6 0x70414d85cb10fa 0x157c3e6803b0f96 0x1f443b87af015e)) (q (w 0x16fc040403b8ee6 0x1dcc01e825e80fb 0xf603b807d0076 0x3442ab825b111d) (w 0x2c6403f81fb0abe 0x1ebc08b82cb0f9a 0x99c43b88670e22 0x1e2401d82a3007a)))))) (q (q (q (q (q (w 0x5c02b87590ee6 0x23aa01dc05b0fa2 0x2d3c12f856f031a 0x3540e081bf037a) (w 0x272c47a85bf01ae 0xf64dd85570bb2 0x2c7c22784150861 0x9d431885b080ef)) (q (w 0x1de03b88e90596 0x8bc03ec5350b01 0x7d42d881bf037a 0x1dc0fd82110416) (w 0x20643b87af00fe 0x15d43e482610c6a 0x60c0c6818510fa 0x251c41385cb0b92))) (q (q (w 0x27c01e855f0f9a 0x1dcc3e787111632 0x1f443cf87c70e66 0x152c202891a8153) (w 0x7043e5848f1232 0x21b447a82a10376 0x18d404087c8815f 0x97c1308183031a)) (q (w 0x2bc2d085b7169e 0x157c3e680a90546 0x1c4458c809f007a 0x1dcc39987c70f3e) (w 0xf63ac87cf0fa2 0x3440df81bd00f9 0x1ccc3e3879f1396 0x1ebc388807f022e)))) (q (q (q (w 0x6fc0de841680fb 0x21f446c81f9098e 0x172c2e480d701aa 0x7da040c29d112a) (w 0xb2c05781fb0b42 0x2ba040c0810546 0x52403b8587058a 0x60c0c6825b0f92)) (q (w 0x157c28087cd0102 0x45c58c807f00fa 0x9ac13387cf0e22 0x1b2c43b87af04de) (w 0xec01e87d104e2 0x1d643b9878900b6 0x15a01dc01700ae 0xf601d80170c9a))) (q (q (w 0x256a02dc27f131d 0x16c31a85d9164a 0x1de38887730442 0x2c4c4e483d312b5) (w 0x1c4458c87730442 0x1f40a8866a8103 0x8dc02d86cb04da 0x1dcc11080770102)) (q (w 0x52203bc7111632 0x1f62de857909c6 0x18d403e8b431575 0x2c6403b855300b6) (w 0xf43e787730e22 0x15c3ac87890076 0x21ec02b403b802e 0x1e2401d852f0f86))))) (q (q (q (q (w 0x42c3a54017802e 0x42c44085230782 0xc1c34d403b8a46 0x15e1b08a54807b) (w 0x1de12682490a95 0x252203ec44d1679 0x4ea040c52f060e 0x136c38040a980c6)) (q (w 0x147c29087da815f 0x36616c843681a3 0x14f208bc5210e95 0x1ac20a1c3c10a42) (w 0x5161a486a3068e 0x26ba0a3c55b0fd5 0x84c25e41898782 0x1c220c7c35b08b2))) (q (q (w 0x2c56441a19512 0x13d413c851483a3 0x76e32984ae83b3 0x1a9a103c18d1115) (w 0x1c8a109c6b70782 0xf943d3423994ce 0x10a211ec2d10f42 0x8644e4425795ae)) (q (w 0x96e29187e284b3 0x26a12ec0630271 0x3456a42858062 0x1408c4289800e) (w 0xcc052428d8006 0x96e297825a851f 0x3c2149c9011005 0x239413242958192)))) (q (q (q (w 0xa6602e809c852f 0x1fa215fc2211391 0xc4076434995c6 0xea40e283a686b3) (w 0x9e42788514838b 0x1f8c295880484f3 0x11ec3dd40d181a2 0x3430d436d8f72)) (q (w 0x18421b7c00b000e 0xde60058007001a 0x1f5c39b87a110e9 0x12dc0f488dc870f) (w 0x20141e087da873b 0x100e1a080a087f7 0x1a6a20bc1c113d1 0x742211c1c10c7e))) (q (q (w 0x634547443f83ba 0x270c2968ac68883 0x1e5c2968800888b 0x53c38544478a4a) (w 0x200a246c6e908ff 0x125e40287ff0592 0x137638d814f0df1 0x137e15d82b7154d)) (q (w 0x138e38d852d0e15 0x13ae0a781550d25 0x13b60bf82b71425 0x1406401852b0fc1) (w 0x1c72286c1550d4d 0x148c3c945499562 0x14b428f879a8acf 0x158c2ae880a8aff))))))))) (q (q (q (q (q (q (q (q (w 0x16164d387228b07 0x163e3ca81c10ffd 0x16460be817f042d 0x1c2a275c4eb1261) (w 0x1c8a2cbc78700fe 0x7042e3459f92de 0x16c647f87948b5b 0x16d63dd82030d45)) (q (w 0x1c7a15fc529057d 0x96c43545b98a52 0x1c2c297871284b7 0x270c291874e8b83) (w 0x14a4291880c8b8b 0x1e6c28e87968b8f 0x23b437945c78b8e 0x1a8a275c4eb0e2a))) (q (q (w 0x5d22e6c70f02aa 0x55410945cf8632 0x149c29787968427 0x1e2c29487de8ba7) (w 0x14bc36245d38ba6 0x14bc3b645dd8d9a 0x1c39c45df8eea 0x1ae230dc00d0016)) (q (w 0x18be4828153029e 0x298a274c48f09d1 0x78c19446318a56 0x8541bc46358c32) (w 0x5540ae463f8412 0x1a540a9869082bb 0x1cc353415d82ba 0x80c0fb46458f62)))) (q (q (q (w 0x19163ee86a70c8a 0x19263e0836d0a7d 0xb2a325c0cb0269 0xad44dc464d8412) (w 0x159e2bf85668ca7 0x195e15c82b50c35 0x201232cc633112d 0x4ea2b3c57f0ace)) (q (w 0x11d22bfc2b900c2 0x7860f081eb0636 0xe4a23ac2b90c99 0xae451c464d85ee) (w 0x1e6c0e088048ccb 0x2c00381688cd3 0x16be2d78a1282d3 0x1ec22f6c2bb0bd9))) (q (q (w 0x20d2335c7870a5e 0x13e42f64691887a 0x20b429988a68d47 0xd1c21e88370742) (w 0x1a9622788dc8a67 0xb2a0f3c1e7042d 0x23405046b98cca 0x1c460a786fa8d97)) (q (w 0x76a392c43d1229 0x31c07641db887a 0x1d0659587888e67 0x1f723a2c47b1379) (w 0x1a44308474b8cfa 0x2bb230ec5e70c3a 0x83c31f475982c2 0x1a8e0bf86a28c7f))))) (q (q (q (q (w 0x1c923c4c55f143d 0x148c31447258abe 0x59e0b38a068c53 0x24fa0f7c52d03dd) (w 0x14ac20b47af82ca 0x108e2978422882f 0x22120b8c17103a5 0x15740c441d382ca)) (q (w 0x122e2b0848a8313 0xea0e2c5270389 0x2ec556403b87c6 0x50e2ae81428a4f) (w 0x59a318c3e90c61 0x156c3394167883a 0x15e10680568ce7 0x16b20c4c3e30311))) (q (q (w 0xfa40e2420d8a5a 0xee2ae803a838b 0x1f720f1c1e303a1 0x1f6435387e10e4a) (w 0xfa623d87e887c7 0x16b636c85290d89 0x1f0e36a852d0d89 0x1f1634f852f0d4d)) (q (w 0x7042c782030d5d 0x1a4e0a886928f8f 0x262a3e4c9ab0d75 0xad416547cb856a) (w 0x1f240a586928f9b 0x1f260f48a9a8d27 0x1b6a3e8c1510e39 0x17ac16e47d382a6)))) (q (q (q (w 0x12bc1b184a88bd7 0x10f440b88190a12 0x14162828a0c86c7 0xa721d9c3730765) (w 0x1a5240bc2ad01f6 0x1a4c36f86bb02ae 0x2066426871a8d27 0x1f6240dc219082d)) (q (w 0x1c2a413c7910a5e 0x14a44dc45b98b72 0x14a43f648399386 0x14b43f4483d8f1a) (w 0x53434f484d8f1a 0x99c1c648618dd2 0x21ae10782ca871b 0x21be36281530e15))) (q (q (w 0xd5443ac0330139 0x1ce2440c05d0106 0x153a442c72d0a5e 0xf5c1da488b88da) (w 0x1e5429787dc911f 0x5b448c8a809127 0x5b60b7816b02f2 0x1c3a44ac353066d)) (q (w 0x2c22452c71b0c62 0xfb43d848a786b6 0x104a1f5c3eb0e26 0xc4c486884905de) (w 0xfb43db42ef8006 0xfb43dd48b58e32 0xfb43e048dd8e3a 0x14419e48e58e46)))))) (q (q (q (q (q (w 0xfae4a983ea91d3 0x1a144ee8a2b0989 0xd0c20386790c4a 0x1a161c483b8898b) (w 0x1ee2476c3ed0f79 0x1c7a47dc71b07da 0x136c26248ed91da 0xbb40b788be898b)) (q (w 0x144333c2eb0cce 0x205c3c348ff867a 0x56a40bc70f0dda 0xfb43b8490186a2) (w 0x10ec4ae43ed8e12 0xc5c41d8666920b 0x2414284466790f2 0x19fc2df867104c6))) (q (q (w 0xe4c1a180cf0d02 0x154c51f82e711ba 0xfb44ad83bb02b6 0xd0e47284db11f6) (w 0xbfc465801d0325 0xb2a00ec44d086e 0x5f40bf88af1506 0x9c456080cd01ee)) (q (w 0x56c17d83d504ce 0x23b420a83428aa7 0x60c202830c8687 0x15541a18437140a) (w 0x136c1c5836707da 0x23ea186c8ed11ca 0x22d420984c5140a 0xdd41d68553061a)))) (q (q (q (w 0x12141c580cf1176 0xfb447683bb10ae 0xd7446e83d311ca 0x56c4ad82f305f2) (w 0x2ba455f8901157e 0xfac0ad809f157e 0x56e1738810813f 0x112c21881a714f9)) (q (w 0xbcc1c5430d95b6 0x32e05c80ca8687 0xd762af85591015 0xe4a1f5c74b0fb5) (w 0x2022011c023003e 0x1c6a1f6c5590ab6 0x1316389870f07ca 0x154e04f810b074d))) (q (q (w 0x5760ae89390d9d 0x11a4318828b0cf9 0x20b44a0860b0cf2 0x11ec2ad8a690d1a) (w 0xf438e4555813e 0x964559403d8fba 0xd9c1f24259813e 0x6342d281f88cff)) (q (w 0x1fc0e085a5813e 0x219c1ed46818eea 0x155618385548e97 0x966156810304b1) (w 0xd9c404c5530989 0x227420082f30716 0xfb412d83bb1376 0x6245ac09f0e96))))) (q (q (q (q (w 0xd9c268840514ca 0x26f426c870f0aa6 0x253444e836d0f72 0xdb604f83ed1376) (w 0x71a01ec5550079 0x166c4e5814900fe 0x28c42f280b10156 0xe5c18483030556)) (q (w 0x42c34d85530076 0x1ffc401871b0742 0x8f401e87e90fe6 0x20fc2bd889d06da) (w 0x96c25f85571376 0xeec45a809f07da 0xc144d4403d8e96 0x81421e838702ce))) (q (q (w 0x1a9c15586550ce6 0x10041af83eb0682 0x253444884e709ca 0xfb41dd89bb0e8a) (w 0x27c3ed87e10fba 0xd1c1f083a08157 0x1f6c05587d5013e 0xf43d887dd0fc2)) (q (w 0x1d2c1f6825b0776 0x292c0bd8a3a807b 0x293c207849b06d6 0xd9c2a9871c8157) (w 0x26ec44e82f30716 0xddc11440b1813e 0x1394526817282cf 0x15bc2ed8489040a)))) (q (q (q (w 0x10f403684a9095e 0x1c2434a810f021a 0x1c64387870d0e06 0x154c1d383a50e2e) (w 0xd7c179838b06ce 0x17e4327866d0162 0x26ec346882d113a 0xeec20083410156)) (q (w 0x1d2c1f6803d04b6 0x154c390406d813e 0x1004179838b06ce 0xeec4dd806d113a) (w 0x27c3a583ed04b6 0x2c616d85da80db 0x62036c06d07b5 0xd0435384af0406))) (q (q (w 0x1f6421e840106be 0x20b432787e10156 0x27c12d874b0fba 0x14f411b8508838f) (w 0x109c0cd8607142e 0xe5c39a85950816 0xd1c29989b5095e 0x25c404581c70faa)) (q (w 0x1a24448864f0cda 0x12fc1dd89bb105a 0x1f5c3d0846104b6 0x1f6421e87b10e6e) (w 0x1f741f6803d0156 0x27c03687e10e96 0x1b626c8646807b 0x114417384cd0869))))))) (q (q (q (q (q (q (w 0xe4a045c6150b66 0x2f442c419b930e 0xe3c53f84d7038f 0x524067819a840b) (w 0x8f6045803c8337 0x134a01dc86d0075 0x1834202857b1036 0x42c18386310846)) (q (w 0xc0e4f8871c85b7 0x1344269827702cd 0x1fc00c41678a2a 0xc263718552860b) (w 0x10441028367098a 0x8f401e825b0776 0xae4325423d813e 0xc1468a0903c2))) (q (q (w 0xe2c1bb84cd01be 0x1d94179885704fe 0x191c27883df0802 0x1c3a0f0c03d047a) (w 0xa3604f823d8612 0x1b5a0f0c1e107b5 0xd7c13f86b10fa2 0x156c3f584010eca)) (q (w 0xf43a581e10aba 0x1f6c23c89f883c3 0xe2c2668745137a 0x191c26c840105e6) (w 0x1f742ad825b0776 0x27c01e874b03c2 0xd74407403d87b6 0x1c42c9855283c3)))) (q (q (q (w 0x33c1b387230216 0xbcc42b86b70716 0x96c1dd840106be 0x27c01e87e30f82) (w 0xfa43f5403d87b6 0xc26519871a80e3 0x81a1aec47b0101 0xb9c00e436d80e6)) (q (w 0xe1e5888692803b 0x135a1efc2e91089 0xf861c78235017a 0xc221f4c8471011) (w 0x1b8c184c09f0aa6 0x31c06d80ee87d7 0x1c3c1a3871c8817 0x10d629785528847))) (q (q (w 0x20a2299c86707b9 0x2b44459455585e6 0x1ecc16d87148b27 0x1c722cdc7e90faa) (w 0x1f743dd87ff05b6 0x1efc16d84968bb7 0x15843f085611152 0x36c11446078b36)) (q (w 0x1eea318c38f09aa 0x1ffa323c7bf0abe 0x1f72325c8030abe 0x37a339c7e10abe) (w 0x273c26a8631017a 0x27c2c94631871e 0x2b6403f80b28dc7 0x211c37187b10e26))))) (q (q (q (q (w 0xb6c39040b3813e 0x157c323864b0fc2 0xb9c1c980cf0166 0xddc11484d30822) (w 0x642ed863106ce 0xeec299809f09da 0x29040c940b3807a 0x215c4d1802505b7)) (q (w 0x7615e8411003a 0x1ec43ed86810fb1 0x1314346860b07d2 0x29141f4c09f108e) (w 0x127400c8607003a 0xd9c1ec85310776 0x27c059803d138e 0x18240a2867a803b))) (q (q (w 0x10dc1d38afd0876 0x64c07c804d1346 0x39c422813502de 0x11e442382cb11ae) (w 0x284c0f5817b06ce 0x134c20882e70726 0x152c4e383770452 0xaf42d785db0b36)) (q (w 0x2cc1ec88ab0032 0xeec01e801d09da 0x29743ed44c5813e 0x642698405098a) (w 0x7427688ab0452 0x152c23c89c706ee 0xf405983d9057a 0x1efa00ec09f108e)))) (q (q (q (w 0x2a72059c7b30ac2 0x82c262c98b0ac2 0x53c4c5459b8422 0x181e47783e08bb7) (w 0x2c44318c14d0d4d 0x211c37186f10e26 0x1c842af871c8cf7 0xd04182832c8d03)) (q (w 0x18242fb86810802 0x192c3398309060e 0x181c1b3867b0c8e 0x14cc1ee809f108e) (w 0x15843f443058776 0x27c00c81c10526 0x1f842b087d48613 0x168444e84350cf7))) (q (q (w 0x1fc0c6830903f2 0x22a446380b3115a 0x27c522801907d2 0x27c11e87b08dc7) (w 0x27c45583ea847b 0xb9c42285ee87d7 0xe844fa801907d2 0x8f41f587d50fba)) (q (w 0xd9c26686e31156 0xf6442383bb0c0e 0x27c00e803d060a 0xe4c01285ee803b) (w 0x8f620782e706d6 0xc1604f852f0b25 0xc1438986310de1 0xc16588898906ce)))))) (q (q (q (q (q (w 0xfa63fd855f0fed 0x10940c684a50ef9 0x25c42fb832f0856 0x10140a485890b16) (w 0xe2c1f080cf05b2 0x66a1f5c09f071e 0xd9c21a860d107e 0x1a0456883e907d6)) (q (w 0x25d418286470ce6 0x641dd823d1622 0x66e04f801d0a66 0xc161f188430c89) (w 0x17f20cdc19b07b9 0x1c621f1c48f064a 0xfae390871d13ba 0x1efc3dd89dd0f6d))) (q (q (w 0xfac085814900fe 0x1a34344857912e2 0x27721f5c09f0a5e 0x1f6403f8347152e) (w 0x1f843ea87dd0e26 0xb6420283eb0f62 0xe3c1c583e1019e 0xf641f188ab0032)) (q (w 0xf40cd82bd047a 0x10a21f5c09f003a 0x10f40c683970162 0x1c2438a810d0742) (w 0x1c5c381871d0e32 0x154c1d283a70e42 0x1a34344860b12e2 0x27c455852f051a)))) (q (q (q (w 0x11e432789b48163 0x1334213854b0c4a 0x2164543410d880a 0x1504192428d8452) (w 0xcc086828d09a6 0x63421e86cd060a 0x1c4c3ba87d902a6 0x1ec43f087d50fba)) (q (w 0xfac1b383770162 0xf6415e83e3047a 0x7400c83bb0336 0x1c5200ec09f007a) (w 0x2c631786f31206 0x1042086c21502b9 0x9dc55385ed08a2 0x1664288899502ce))) (q (q (w 0x7601e801d09de 0x104201ec20b0975 0x136438241678322 0x26ec3a283e5129a) (w 0x7820c8c09f060e 0x63434e419b87da 0x2bec50a41e18d5a 0xc960bd86a4860b)) (q (w 0xfae3d9855d0f81 0x1e52038c0710fe1 0x1e1c3c9879b0322 0x74068874b0336) (w 0x64600e878b0776 0x258426943ed8116 0x181433c853909b2 0x8141b38377074a))))) (q (q (q (q (w 0x11ec2ad809f0776 0x1e4c3cd8795060e 0xcb2102c4110f0e 0x1d2c10244258d1e) (w 0xfb40c8801d01a2 0xeec0368744840b 0x1f742ad87db01a2 0x64410287e30e96)) (q (w 0x2122036c3db013e 0xdb43c840d1880a 0x2ac3b6869f0b62 0x1e1c0368b1110ce) (w 0x1e6c3cc855904b6 0xf6c04f8019003a 0x642d8836c80db 0x219c34f87950ab6))) (q (q (w 0x96c3c8876d1622 0x22c00e87870f36 0x1df2036c06d013e 0xf6a045c7f7031a) (w 0x51c3f8406d80da 0x1cc21240ab8b06 0x2c4404f869f0032 0xc1c1d286090bee)) (q (w 0x181c3c9884706ce 0x51e04f878b0776 0x157c21e891312ed 0x1e6429987950b62) (w 0x743c3869f00e6 0x2af20c8c09f0032 0x25ac2cc89950bda 0x6340c8820589de)))) (q (q (q (w 0x2c4400c823d0f22 0x1e1c03683d9028e 0x51e04f801d0eda 0x1e4c208867f09a1) (w 0x11fc3c641918c2a 0xd9c303436d8dd2 0x1e642b0879307ca 0x1e2c0a3878d0776)) (q (w 0x6421f2c01d0f0e 0x13bc16487950ac6 0x1e2c03683bb07ca 0x740a3878d0f0e) (w 0x51c00e836c8323 0xf96073813486db 0x29404d8857009a 0x17419a81fb0596))) (q (q (w 0x1a7c019840b0e5a 0x54c36283df02aa 0x63421e870b0b2e 0x1e541a3823d0f22) (w 0x1db43c383e30032 0x1e343cc85610322 0xdb415e801d028e 0x644102809f00da)) (q (w 0x27c459401d80da 0x51e530871a80db 0x295a0c8caa70cb1 0x522102c29d1212) (w 0x27c1d44149813e 0xdb604f83a6847b 0xfe21d2c09f0749 0x27c1d543a7813e)))))))) (q (q (q (q (q (w 0xcb604f832c8753 0xcaa197c09f065d 0x27c198432b813e 0xeae04f899a8663) (w 0x20b21f1c09f0bb1 0x27c34143ed813e 0x109604f855687f3 0x26ea23fc09f0d11)) (q (w 0x27c34644a5813e 0x14e604f868a8a67 0x28ba2a9c09f1395 0x27c00c4557813e) (w 0x160e04f86548033 0x13821ccc09f0731 0x27c41b44e1813e 0x176604f88688b27))) (q (q (w 0x1a1a2fec09f1379 0x27c4e44607813e 0x189604f8ab28c13 0x29a21cdc09f0735) (w 0x27c0f74631813e 0x45e04f811683df 0x122a241c09f0905 0x27c491448b813e)) (q (w 0x81e04f82068c8f 0xafa25ac09f0969 0x27c34842bf813e 0x196604f87448cab) (w 0x20d230ec09f0c39 0x27c0ed4673813e 0x76e22c851a813f 0x295228dc18d052d)))) (q (q (q (w 0x1244208467f8416 0x1a1e4e685148d07 0x257a344c3010749 0xf54516468b87a6) (w 0xc1c0e085d88d1b 0x1a96041833c8d23 0x291a371c07f065d 0x31c51a47058922)) (q (w 0x4a44a889b88e6f 0x191a094c2b9056a 0x70421482730346 0xe0c2f882dd1056) (w 0x17fc1b882d50702 0x15a400085c30bd2 0x98c10f821b00ea 0x25cc3fc818d04ca))) (q (q (w 0x8f403f80790f7a 0x16fc33688310292 0xfb429c85790c16 0x221c0368533084a) (w 0x33c3a487ab0efe 0x62b180f90e3e 0x26c23a820f1371 0x68e07280e70192)) (q (w 0x415a83bb0275 0x85410788071372 0x636c81a30412 0x26c01880e90d71) (w 0x174c3ef87670002 0x13408980550f2e 0x1b64001803700ba 0x9d44dc40018d66))))) (q (q (q (q (w 0xb5610780f704e7 0xb760d1809b0412 0x1bf4091806305a9 0x9ce13d827285ab) (w 0xb7403182d50596 0x180400f801b0252 0x1acc36c80bb0002 0x6c07b40018dfa)) (q (w 0x180406d87ce8037 0xb2c096801b0253 0x6e031827300ba 0x83c04a8a871371) (w 0x1bf403182730036 0x26e410782848037 0x68c09a82b9056a 0xd7200dc6fd0036))) (q (q (w 0x18c440087df1282 0x1d9c3de8473076e 0x13c02888070936 0x22bc30083610106) (w 0x7c05280f7016a 0x11409441a3901a 0xaf44dc80310346 0x7c1658797056a)) (q (w 0x32416f412984e6 0x4a4048820f1372 0xae41f284748123 0x400d809100c6) (w 0x53c36c86b30dfa 0x638f815302aa 0x3ac05288570f9d 0x18c15c8475026a)))) (q (q (w 0x280c4dc401b8412 0x24600d82730192 0x3b409a80310ca5 0x24600d82730122) (w 0x324096886b1371 0x1f344dc412984e6 0x4a40768031012a 0x1bf400d82730122)) (w 0x1c7c0aa814f0d66 0x1b8002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133051041333345),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,214),(12,46),(13,1089955782487588961),(14,1094496220117393614),(16,133606165790750),(17,14429577351),(19,117661100073106),(20,127558852821160),(28,14352080331592878678034),(29,1032515439619671655611281924127),(30,132506990543021),(31,1121529913650503895),(32,16980385949),(33,133605092876435),(36,792727552393306248),(43,136905372311697),(45,16711950489),(53,8560118009301034123417),(54,4722915972607826870298),(56,9298240005718076661856),(58,122406174417886809864421391),(59,139104060121269),(61,127558852731046),(62,132506654736529),(64,109411771653779054783848495),(66,932325396946477086),(68,13825605775),(69,1080990361922691111),(79,38690127778219802952859696),(84,8117414164280441471121),(85,138554573062273),(87,9297861641219789971484),(88,15033663640),(89,1117015866715676750),(91,990895282651816076),(101,116010557571221),(102,828761297952907400),(104,129206173384803),(108,127558852329543),(121,16912441374),(131,9298276039463637147858),(134,132506184982680),(138,14631010459),(139,8458366497383761163934009743867930),(161,14020088509750865256508),(162,1080977169931051089),(163,1053962164874338334),(164,1288046537603203086),(173,133606166716631),(174,15033630864),(175,80273610948643),(179,9187577555674530676905),(180,98967590600871),(181,94018043199622),(182,74962367019223544285446278),(183,124804368777350),(184,911232676960712175905661231149),(185,14905419600110310195234),(186,92918531571846),(187,95117554827398),(188,99515601338502),(192,194621209362531),(195,98416425255046),(196,563013731606028348),(199,1121528812259319953),(200,9335174031206992150696),(201,11275657350),(202,15436415143),(203,15436406918),(205,138555110064257),(207,114363101438023),(208,113253321924623),(213,138555109933185),(214,136904768422005),(225,109412288162616966606446603),(226,7017998479299053705295266750611462),(227,12416606359),(229,11544125578),(232,98967590625448),(233,2028404386284037923462673126735878),(236,139104932503705),(237,16712081577),(240,1035907082286850064),(241,130304208887976),(243,1080994214576455824),(247,4722848401019082522671),(258,2535603294400293644624122555547674),(259,38690127697123120131727374),(262,32340979549720044529565710),(265,9298140877039728304159),(274,139103322202320),(276,12081062034),(277,16241819827),(278,16241811602),(282,133605831098514),(284,1135026959375114270),(286,12765696388745191309338),(287,127243722429311588778786836),(299,31435871654537908059422734),(300,601677549331157989900134342685),(301,16913219707),(302,8117414164280441520273),(313,1089972826193207410),(316,136905506594969),(320,136904768299161),(324,810742502202146832),(326,806230655230951560),(327,936845489785151628),(329,136355146301483),(330,828761847775830166),(331,16624574905800796888285198),(332,7674552679528794251400),(344,8966104026352293486731),(351,4722884429816101527578),(356,16980582641),(363,1139544311555596466),(365,12617834630),(370,132505043845255),(374,118210788909194),(375,8929282597998270988423),(385,1080992561818869790),(386,118211594313880),(388,9150639026026702135339),(390,9298280541963685781730),(391,132505581248714),(392,133605092409491),(398,139104932528309),(399,1053962173464821898),(401,1044962122311327951),(402,9298244509318174343337),(404,1094504467595583690),(405,1504246261309063238),(406,1504246261309063182),(407,1504246261309030414),(408,1504245711217672206),(410,316946806048744545341571121166),(412,1094498968963571890),(417,14430126289),(418,12322934001327489499150),(420,8634085152673193787467),(421,8265069165717538734161),(428,6789163011584847675537),(433,511845831598317143719820537812029953998895),(436,133606300934359),(437,15503999142),(438,12765696388745191374874),(439,810742502202245148),(444,1080962878159519856),(446,1139544311153000629),(451,15100772504),(454,12616933425),(456,1843293),(460,4722884455657577693222),(461,12987052816778924785689),(462,9298244509318241558704),(463,133055538454726),(464,4501514514075512143951),(465,1049439879589732502),(466,12765696388745191374922),(467,12987084341976316444752),(468,12765696388194831515674),(469,563016481593032760),(473,1094495670428688586),(485,1085495067505197165),(486,14942425704640249831490),(488,14429634631),(495,14429659271),(496,133605831139538),(497,4722915952814201389078),(499,1094498968963571858),(500,1117024664419311718),(501,1135030265225158734),(502,27717009530),(508,4722915988552423243832),(509,9298212975316300472413),(511,1139544312226742453),(513,792713258540826705),(516,194620672491619),(517,968360241816297608),(518,2974031),(520,15705358563),(521,16242229475),(522,16242262243),(523,94904624852840169098043423),(528,139104396075184),(529,1080977166776803358),(530,28992077946),(538,12765561280206010277919),(543,98967926169768),(544,108203104088588605979025455),(546,1053941280395296891),(547,16242262139),(548,128105453920406),(570,101166680875153),(574,5050894432363975042791408939614230),(575,28186771578),(576,11879637135),(577,174245343079359018887799839951105105870879),(578,138555177189585),(581,63145469517485875874361892038716915792),(582,10469777466),(587,1053910490579599466),(594,27918336122),(601,130307833077937),(602,4722915955013493014554),(604,12685041810),(608,133605361377487),(609,7707632599821125204926016757661747),(610,9150593965844059193473),(622,128653330301025),(623,139103456174248),(624,4722915985803577147474),(625,15704481822),(628,1139543212648358057),(629,15033663632),(630,1139544862251368629),(640,1117021365079072888),(641,123617129618052973334986786),(642,1135040711861395612),(646,981863890114265119),(647,163354646046384696539016463816118745096239),(651,136905573933240),(653,31131869222130632009891854),(658,15704481907),(659,85222285762590),(665,28723642490),(666,117570471175457090184601610),(668,28455207034),(676,1080943078694838302),(681,4722915954463133220890),(682,1094503917638443217),(683,235304079220827),(690,14351864145614343323654),(691,16913350779),(693,129660319644891343849947155),(694,2312442300355490579888528234397714),(695,14942159955973048975366),(696,15089733908562725388294),(697,15089887040847405711394),(698,3449143),(699,1616823056242884630),(700,3514655),(701,3547451),(702,3121523),(703,990887036314615947),(704,14315123789751604543522),(705,563012083009781840),(706,138553498763388),(710,114852675792886374056296508),(711,1080992560945946667),(712,131953543487632),(713,4501550553319300980824),(714,3187043),(715,113253590360079),(716,139104933011640),(717,9150670551227517247617),(718,132503769120913),(719,111230473072524620821037086),(722,38690127697123120064577550),(724,309519165923712734181814820878),(725,117570471193471488694116358),(726,133051108515864),(727,9335151511563211866289),(728,1080943079298834479),(729,15503909074),(730,8855364976073895190575),(732,16241352734),(735,3547447),(736,14630739998),(738,1135006073687965819),(739,16913416315),(742,113259362132046),(743,8670956114573656211590),(744,15638061258),(745,16242131067),(747,80273610948709),(748,24181431311148993462222862),(749,8264952087524080345117),(750,119856968982552),(751,14630740022),(752,1824012830304206914),(753,80273610948638),(754,1837523629186318402),(755,1035908187906162790),(757,224305607139334),(758,139104597401773),(759,127008761233542),(761,3023183),(763,3481935),(764,3514703),(766,4722929499901061333084),(768,1089951383434608754),(769,127008022642823),(770,3383643),(771,563016481593065532),(772,4722915955013493080090),(773,3514715),(775,116009685147786),(776,1080944184179867760),(778,16712106215),(779,136123914015001899112730726362450023825418),(780,1094503917571096746),(781,981883686357368922),(782,41210936217133817416515543698309316664),(783,1053922586415644778),(786,601692661014597148005957599258),(787,2941263),(788,114852675792881974466011165),(791,10470228065),(792,233104854622267),(793,98968060395688),(794,1094503917571096749),(796,127008023109782),(797,2973999),(799,98967925956720),(800,2535600816102142132265419658395682),(802,747788327321254800621033611302),(803,4722915948415617941542),(804,63143441561285572801942744025963020348),(805,1117024664687747178),(806,14429634697),(808,936862532081139847),(810,38690127778219802952925240),(811,981888633891168346),(812,38690238463189494776291420),(813,968387732895285383),(814,2474741208494851100910749900685350),(815,287236849716500806075570118703),(818,103915124400267),(819,1058472920455184591),(820,1135035757279698987),(821,119860592861262),(823,2596457951153937292122937868648504),(824,3449209),(825,4722915988551617937464),(826,1053962173532463302),(827,15200693644017212915800),(829,1117015867520983130),(830,14020088508102268911676),(831,136905372598445),(832,136355549028382),(833,1085497817761079469),(834,8080642289268698595479),(835,1135044011536916664),(836,12766061196807749984338),(837,9335142496116747722961),(838,8929264586899236511901),(839,1843281),(840,264946674421302480245042307086),(841,10470228112),(844,123615100291544634567647238),(845,12765561280205473407007),(849,1139547061408850093),(850,936862535235281035),(860,828759099734990987),(863,684627416971264024),(869,62871743471232343826579590),(881,12322785372643577421855),(882,31435871654542306642878486),(898,9187564045425672847533),(904,1080949679992872991),(914,111225640025575111036100625),(915,1139543212648169617),(916,80273610948662),(918,80273610948666),(920,927821796849270862),(921,6789108968389319221384),(922,1747451636638908482),(923,707149264204226705),(924,981864992377716826),(926,1053965464549842987),(927,8560329696078256980112),(928,16242098299),(931,128646484713515),(934,6494033123002691993736),(935,1135006073687965820),(937,1450038),(939,15033565238),(940,1819518574713471015),(941,103915124400182),(943,1049453074198962316),(944,139102986313901),(945,101716369547318),(946,16711819448),(948,127008761372806),(949,33798608175557174692189309418885897135233647837218),(964,13577348635934797389872),(983,247607957310063223079140941863),(993,128653062004760),(994,119856432111632),(995,72544182901655031775617067),(996,76171182140359338062487722),(997,8264992619920727711840),(1001,1116976278525452319),(1018,91282533492991351870316558),(1032,133605361377478),(1033,1008885488952279089),(1034,12322934001327489499206),(1035,94908277600937028084154418),(1036,1360215733547810830),(1038,14430126151),(1039,11142049619144025038865),(1040,1135039057694302232),(1041,2941231),(1042,9150621011627119288416),(1043,126458467934310),(1044,1094503917638443206),(1045,13872496542763753201752),(1047,1080943081916342302),(1048,3481959),(1049,684613670324084766),(1052,1089970077414260859),(1053,118211460325511),(1054,133055940354144),(1055,3547423),(1056,11142297321521979711530),(1059,15705260155),(1060,129207784521866),(1061,11142315338119512449038),(1062,128657893843040),(1063,932354533937168400),(1064,138555110105273),(1065,6288294709540321106910483858055195),(1066,9298212923638247186507),(1067,14430118038),(1068,12416606354),(1069,74962440810706743259365583),(1070,1139531662541144204),(1071,103914385932346),(1072,85771571118111),(1073,103914385932318),(1074,6369280803736156874078517545369659),(1075,1974497),(1078,3416379),(1079,10201342010),(1080,1134987379708313724),(1081,1008886590141939808),(1082,936832844864536716),(1083,1843407),(1084,1040449725382910154),(1085,16980386011),(1086,3481903),(1087,1396217593001721878),(1088,932331444797317259),(1089,2547999),(1090,981864992377716859),(1092,15101296721),(1093,9335110972018800550076),(1094,3547439),(1095,1139531116342124698),(1096,3416445),(1097,131956026073200),(1098,132505044336838),(1099,1139547611231699122),(1100,1094504467595583658),(1101,3383631),(1103,16712081592),(1104,136899466526856),(1105,139104933011688),(1106,104580717400684026562592794),(1107,1085487920612253835),(1108,136354475286558),(1109,136355549806721),(1110,136354475286582),(1111,121508719665298),(1112,936862535235272838),(1115,5387070839946763231283),(1116,13208413754460270542886),(1118,309519165923766777377276010522),(1119,1040455773166624934),(1120,120410415939723),(1121,1053905541636317214),(1122,1040455773166624902),(1123,1117019166458519654),(1124,132506722033840),(1126,16175169712),(1127,3481969),(1128,1135030266030686301),(1129,129206173802669),(1130,968388282986668167),(1131,136351858401432),(1132,3449203),(1133,132502963200105),(1135,1058470171944542378),(1136,9335151502766045102236),(1137,113812742193233),(1139,779209057533853835),(1140,936862535571259531),(1141,4505254168279410255556399132841752717999538210),(1144,13208332681418425950255),(1145,1135043453391888414),(1146,3416435),(1147,302092432677594131828148944918),(1148,11142315338119445266446),(1150,111830250549877308759097394),(1151,69823399119559065517736070),(1158,1058466322848465038),(1159,129207784038539),(1164,1139543212648317098),(1166,3689727159996663783430),(1168,15385134060407697850418),(1170,11437499272096421175334),(1171,1044962121573064870),(1172,111830139837875022511693879),(1173,1008892084880662553),(1174,15638126742),(1175,13060772240176380764199),(1181,1035951066040360999),(1182,139102986403957),(1184,3481963),(1186,139104060407989),(1187,11585073225236054728730),(1189,32644945066126123295170586),(1190,3416427),(1191,14430126103),(1196,132506990731472),(1199,133055538454737),(1201,1058466323049865370),(1202,14430126287),(1203,896317492729028774),(1204,1058470171139195019),(1205,139104933011682),(1206,1094495120404332698),(1208,3449191),(1209,1040449725315760270),(1210,113259361722383),(1212,16712007833),(1213,968389382498762887),(1214,986406529518493846),(1215,16624574910307145563291670),(1217,131951865233435),(1218,118207903088787),(1221,1008905284121591904),(1222,136905573728361),(1224,133605361377430),(1225,1058466322915647686),(1226,16712106153),(1227,14764392465),(1228,1135039612953886928),(1230,132506990280809),(1231,626454483893438820745411682352),(1232,563003285842837578),(1233,15503859878),(1234,1099011915513651410),(1240,98967925956662),(1241,133056008241367),(1244,1089970077414260850),(1247,6789090952341408063623),(1248,124524082349806706056069180),(1249,98967590600762),(1255,14430126215),(1256,133055739748507),(1257,98967590600734),(1258,14429085719),(1259,1950088878576943126),(1261,1094503917571063974),(1263,136904701657257),(1264,136905574195431),(1265,1139547611231781084),(1266,129758143275051),(1267,1094503917638443174),(1269,84122707067015),(1270,1139539913509019818),(1273,1139539913106366621),(1276,1062978719844090062),(1278,127008023134415),(1284,136901614207111),(1287,1139547611231781052),(1288,138555177189617),(1289,9335151511563211866284),(1290,118211594092690),(1291,309519165997517728723721584674),(1292,932356186828841099),(1293,1058466873409249419),(1294,1139544862251368668),(1296,14429634643),(1298,8117414168128732201100),(1299,118211594018951),(1300,132506990542953),(1302,133056410894551),(1306,84122707067025),(1310,113652604392412726822567977),(1312,12617851047),(1314,132506655146199),(1316,16980517037),(1317,15503909014),(1320,15532708012446477598770),(1321,16175169735),(1323,14020088512500852293692),(1324,132506722107537),(1325,1139544862318485692),(1327,1053969321029140687),(1334,1139547611231772903),(1335,103915124400158),(1337,8117414163730685657232),(1339,132503232192542),(1340,136901614207006),(1341,129208119345182),(1342,9298280541963685331113),(1343,136903627784376),(1344,9298276039463032750258),(1346,128105453920404),(1347,828761847775830152),(1349,6936804533563976482933),(1350,828761847775830161),(1351,13208386729564038815782),(1352,129207314800782),(1354,9298244509314483322985),(1356,129758144512172),(1357,9298240006267967209642),(1358,1116991675178483832),(1359,129206508961931),(1361,109412288162616967747461162),(1362,76171477310752275358351477),(1363,124806650757288),(1364,113643749955257346237980728),(1365,133605361377415),(1367,9298240006267967250602),(1370,127001244287006),(1371,16711999657),(1373,11437499272096421175318),(1377,8338838141910135947288),(1378,810742502202212376),(1381,927840490828922958),(1382,1035941169227751463),(1383,35364769946384300396568582),(1384,85768014356507),(1385,132503769120937),(1388,981870484633411611),(1390,916150891492403735600097411122),(1391,1035926881885814886),(1395,132506722099345),(1396,133605361377489),(1399,968367938397724810),(1400,8265069139324829949967),(1401,76170591758954743282745492),(1403,1139544860841705629),(1404,109412398870107956040917039),(1407,222109000056931),(1408,15053106169082507141186),(1410,108203325476538538166509615),(1411,1044962122311016615),(1416,1843345),(1421,16712097973),(1428,1139547611231649980),(1434,129207784661199),(1436,132505043869801),(1437,16711614569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13430080230f9d 0x24607580c70136 0x4ec4e8838f0f9d 0x18c15c84750122) (w 0xd644dc40918412 0x25613982b5024a 0xb2c10782951371 0x1bf40488273012a)) (q (w 0x40aa814f0d66 0x1c7a000c71f0036 0x600086d902a6 0x109200dc0f90291) (w 0x1fb2048c149107e 0x100204ac00110ce 0x7dc3fc81831346 0x1acc101806f040e))) (q (q (w 0x156c318887d1622 0x43f6880d0b8e 0x1d9c38f87970efe 0x1fb204ac095100e) (w 0x1aca076c00107fa 0xf6437e8b11029a 0x1fb438f809501da 0x20c14c40018002)) (q (w 0x3b60e08552812b 0x15ca094c203103d 0x17cc19641a383aa 0xa16124854c84e7) (w 0x197214cc8831575 0xb562a8818d0442 0xb5216ec01d1365 0x81c3b642df880e)))) (q (q (q (w 0x14e21acc7f50f22 0x6c422f435d919e 0x9661e3825886e3 0x45a1f2c55b0f81) (w 0x248425243c7878e 0x170e03f81488ad3 0x12f22f4c35b0975 0x250429c45f1889e)) (q (w 0x156c1f689c08be7 0x8f228fc51f08f6 0x13d4509423d8786 0x17e429945ff82fe) (w 0x120419e4601865a 0x3041bd44338866 0xc0419640c1875e 0x7e43e385b0875f))) (q (q (w 0x40c11e448183ee 0x8f629483ec8207 0x17f628e84db0bf9 0x11aa329c68f0fd5) (w 0x42c3ca45f38be6 0x151c24c465d8fba 0x275c212449983d2 0x154e11085528d1f)) (q (w 0x1ace2e383d30ba5 0x1b662a781df08e1 0x25a237ec04500cd 0x9cc256471f8626) (w 0x1d1603f834484e7 0x4294853110bd 0xa0622e82808e93 0x174c1eb87490a9d))))) (q (q (q (q (w 0x27cc5468a728e93 0x150c22385d307ae 0x13e4129824d0e92 0x16b40a985b88e93) (w 0x20f23a4c7490e97 0x174c1eb874907fa 0x174c1eb83fc8e93 0x20f40a985ac8ecf)) (q (w 0x20e414085b90ece 0xf5c4f9874909ea 0x174a140c4470ba6 0x14c442f828115ee) (w 0x1762140c0010a52 0x115417f47498376 0x1b9621e86e488ab 0x2723b3c07f0661))) (q (q (w 0xd143e0402d805a 0x158c38a409d8fe2 0x54c369477f8e3a 0x3323cbc7190fce) (w 0x8e438a47ab836e 0x5141a587ea8f6f 0xd2e2b38532828b 0x1f523dec92b0d9d)) (q (w 0x15843c647bf8a5e 0xfaa149c2930612 0x1c8a059c0b30592 0x25cc00b43098aba) (w 0x1f3627785ae8f8f 0x1f3e1bc855f1539 0x1ad21f2c3e50f75 0x14623e8c6a90ac2)))) (q (q (q (w 0x1a94458445988b2 0x1a7c29686ae8faf 0x1f7e57480168fb7 0x1be23f6c847088e) (w 0x138a3fac6e90a5a 0x9ec16547f9829e 0x3ac09d47fb841e 0x8240f58475014a)) (q (w 0x153427987fb088a 0xf5c22382bd0a9e 0x1fe43fa88470ace 0x1f6c0aa84e2888b) (w 0x54c2714445888a 0x2132222c4450f86 0x211c3f68445044a 0x14bc08144458ace))) (q (q (w 0x1f0e2958aa28207 0x1f5a102c5290409 0xf9432447d78006 0x19262ad865887cb) (w 0x96204fc55f013d 0x15641b142598a42 0x196628e88fc86c7 0x17f232ac55f0ca9)) (q (w 0x9d400345598ab2 0x14b43c245fd84f6 0x14ac38947db8f4e 0xd5446a452b8e36) (w 0xbac00182ec8fdb 0xe2a176c8c5117e 0x18ec0fc47f5899a 0x3ec3cc47f988d2)))))) (q (q (q (q (q (w 0x20064c1855f0dfe 0x201e35a855f0d61 0x1bea1bec2b706f9 0x534404c6ff0abe) (w 0x1e542af8798901b 0x1fc4291878c901f 0x1ef631787bc9037 0xf8a40fc62f0e29)) (q (w 0x1b3c3f7827101a6 0x11c09d482d8e2a 0xfe208ac119022a 0x42c3c3483584e2) (w 0x1dda3c3c70f0f62 0x13408c482d905a 0x20fe42a87e2906f 0x2cc41f855d0691))) (q (q (w 0xc2438a43498156 0x202c41f809c8613 0x42c3ea409d8f82 0x18061838600907f) (w 0x210e38c8aa90e41 0x211659481e913c5 0x1194206c40d0659 0x840e087c290ab)) (q (w 0x8638787130e16 0x1c52399c0db0e65 0xf043e047c395e2 0x1f4e3e9872090bf) (w 0x1ec208ac115026d 0x78c23b47b190be 0x189c45c41e388de 0xa042e34627865e)))) (q (q (q (w 0x171c13b831c8503 0x1ace35983fc90bf 0x171c22389ed1071 0x2bbc3a548698826) (w 0x1d0422381c9125a 0x114422e883910d2 0x72642f86b3107a 0x20f40e489790e95)) (q (w 0xaec2a746b387a6 0x1acc2e384470926 0x174c2e3885f1072 0xd4066444784fa) (w 0x72422385188d67 0x111e1c780168393 0x11b42e8801d002d 0x228c0e4884712d6))) (q (q (w 0xda400b45d18392 0x1d2e0e488a30e83 0x17460e48a0f0ba2 0xb043a5840107b9) (w 0x228c4ca82f90322 0x151c0e484ef00ee 0x1de0e485990ba2 0x174636e85230d89)) (q (w 0x7222b6c78f0ad9 0x1d0603b825b0e82 0x1462158c3190561 0x54c07947418e82) (w 0x1d0440d827f0ba2 0x141400b474180ee 0x1d0412d83d50392 0x148c35b407780ee))))) (q (q (q (q (w 0x5bc26b45058d3e 0xe3c1da81870176 0xecc1b989cf0632 0x96c2b38017030f) (w 0x1c023a0c1c900ee 0x3ca3a5c6e90a46 0x26523c7c50502aa 0x20e60e4874109de)) (q (w 0x20e40c882490b31 0x1dc3a088451652 0x14bc3f040778392 0xc3a0e4c0770f32) (w 0x926170835311d2 0x21e2187c02b0e99 0x1d06175835111d2 0x12ec21d84790cdd))) (q (q (w 0x9ec359466f897a 0xb72359c3d902fa 0x21dc16ec01707a6 0x2116183832c9073) (w 0x217e07a824b01dd 0x1e2c07e8ad10dd1 0x53437c40fd95b2 0x1bf4051478b8d5e)) (q (w 0x21a60e084b48dfb 0x1b8a435c2110be1 0x164c37b488385b2 0x21e2443c6fb0dfe) (w 0xa1243cc83b11fe 0x124c36c4285849a 0x22761b98a268db3 0x22ce30487af0969)))) (q (q (q (w 0x12ba45ac10b0751 0x1bc38e435d86ba 0x7c32848bb8d62 0x19d61a986748ca3) (w 0x187a3dfc7bf0f19 0x5bc396852d11be 0x157424b48cb910a 0x12842ac44978ac2)) (q (w 0x14741f68613074e 0x15cc15586e8874f 0x1bd4250853b046e 0x68a250c1a50dc2) (w 0x68e29d84ad046e 0x1224320823111d5 0xf3425081a308f6 0x164c28381a51602))) (q (q (w 0x136c37586e10dea 0x19e4336864f0792 0x157c23f88d907da 0x140c37343c98a3a) (w 0x28f40d18489079b 0x19e41e483f11602 0x1bd41f6864f0cda 0x14742af86eb0dc2)) (q (w 0xaac1e641a389b6 0xf2637086f50dd2 0x68c1f983ab0dfd 0x23aa0d1c6f30dfe) (w 0x2aa422186410466 0x136c28e855f0a12 0x17942f083c90912 0x181c2ac88d9090e))))))) (q (q (q (q (q (q (w 0x1bac37086f508fe 0x147426d86490abe 0xe5c1f6866d0793 0x1bcc28e86ff0abe) (w 0xe9c33b43cd8346 0x1bcc0d183cd07da 0x1bfc26d851d0abe 0xd9c2d986ee8347)) (q (w 0x15cc311840909c2 0x181c2ac82370912 0x19242af86e10dea 0x141c0d2851d09b6) (w 0x14742c9855f0a16 0xfb433641a589b6 0x157c24e8887034a 0x69628e86ff09b6))) (q (q (w 0x10f4554838d095d 0x28f42c085950812 0x1b8437a84010682 0x15a427082330abe) (w 0xa8c24483c90702 0x181c2ac864f0cda 0x157c32481a507da 0x68c37f84db0a3a)) (q (w 0x11c20d1c1a30722 0x1d457f41a58f92 0x8ce0e0884b1082 0x165403a85a50301) (w 0x7f4100858102e6 0x1d60e08af90466 0x5ce39185830e39 0x266417987f51489)))) (q (q (q (w 0x112c4f088a3007e 0x6065838430807f 0x1ea01fc03f002d 0x291400b407b8962) (w 0xbae17588788467 0x5543f34381803a 0xad415c800c8723 0x10b405e8394874f)) (q (w 0x5221e4c4d109aa 0xdcc43243cd8216 0x2216c4d907e3 0x10b400043f187e2) (w 0x110e1568606885b 0x1d04000815b0039 0x2ba41a8801c8897 0x12261dd8434890f))) (q (q (w 0xff4250cae90039 0xff434584848a07 0x140e43b84010a06 0x1b72243c48707f9) (w 0x257c1b383d30cb2 0x1b1400082210686 0x121c2d6847f11b2 0x140c36d855f0d86)) (q (w 0x10041fe88670dae 0x140e4ed8000890f 0xef61de83bf0e69 0x120a1dfc3d710b9) (w 0x6ec241450b8382 0x142c36a831900b2 0x147635e86c70da2 0x243c2028a5108fd))))) (q (q (q (q (w 0x157428586d50a3a 0xd9c11083bf0dba 0x26441c780010b5a 0x2402e811301be) (w 0x1b4436386bd0006 0x1aec36286c10d86 0x2341ba89628a3b 0x100a2afc0230d7e)) (q (w 0xc0409a832d058a 0xdd41c783b9016a 0x1b6c242802c816b 0x1afc50a83670cb2) (w 0x2a44364807f016a 0x1b0c36282210abe 0x1aec36086dd0002 0x282444f8a9a805b))) (q (q (w 0x196426586db080a 0x8842e886dd06ce 0x1b5a05ac6c50d86 0x2852162c34514b2) (w 0x1b5a05ac005016a 0xf8c1a282670b3a 0xed406783010266 0x1afc1ba838f0772)) (q (w 0x1fc0168063016a 0x14742af8a910d92 0x11fc46c85330bf2 0x88424181bb0ba2) (w 0x1b1436086d10002 0x1b742ae86bd0d8e 0x242016c6bb0d86 0xbbc364807f129e)))) (q (q (q (w 0x132a05ac6c1144e 0x2d41b383b101a2 0xb407c81110d7e 0x4110847f11b2) (w 0x147435d86c50d86 0xb636e855d0ba2 0x99404882910b49 0xe5436480cf00fe)) (q (w 0x63421582d9121a 0xf9c202840f0da6 0x1b143618005113a 0x20c421285bf06e6) (w 0x1fc16240b58a72 0x258c18086c915d2 0x1afc088896d06d2 0x174429985f9016a))) (q (q (w 0xb41b986dd0aba 0xb628e86bb0d82 0x419c807d0821 0x85428582190442) (w 0x86c10f8074816b 0x142c44689410442 0x1b5c03ac4250a72 0x4ce19c800081a3)) (q (w 0x157436a80b501a1 0x1af436e85d1005a 0x1b0436186d10d8e 0x2016c6bb0d8a) (w 0xedc1d980f90aa6 0x14e44a084690602 0x1b6c16486d6816b 0x2d2068c5610ac6)))))) (q (q (q (q (q (w 0x1b2205ac52d0382 0x212459a83010e8a 0x17e446c84c7080a 0x16b4360853308fe) (w 0x1b5c0c380010442 0x34405a86d5091e 0x153c2a6847909b2 0x147401683d7057a)) (q (w 0x1b1435d87bd02ba 0xb636186cf0d82 0xfcc1cb86410915 0x136c1d5850907ee) (w 0xfb433c866d0c26 0x34436e40b58aba 0xec00040d18aba 0x1df42b187768077))) (q (q (w 0x34606886ce830f 0x1c8435a81550fdd 0xb1613b8254843f 0xbbe3ee85630fa9) (w 0xb242c785630e79 0x1be2149c0190526 0xda60a480fb0082 0xdd603f88770f71)) (q (w 0x1dac1cbc5990001 0x23d40c684ff0cd2 0x15440f881490b0e 0x6f40c285810b56) (w 0x1fcc3d7818b02c6 0x643a381c10f4e 0x1fa4433858e8763 0x7041d8855d0ab6)))) (q (q (q (w 0x158c24b43b18032 0xee443387e88773 0x9a41d844038ffe 0xd7c240426984ce) (w 0x1e9c3f9877b0f5e 0x100c24e84010f26 0x9821afc3b90fd2 0x21f41af826504d2)) (q (w 0xda42c4858b0aea 0x1e4c3bd837501a6 0x1274325855b100a 0x1c6c1dc87e90806) (w 0x9fc3b242618daa 0x1274325840104c2 0x9861dc87e90806 0x9a602d8867101d))) (q (q (w 0x19a42ad88670f29 0x9840e0826886bf 0x1e342ae866884d3 0xa4e13081c10526) (w 0xa4a1b4c14b0dd1 0xd7e13081c106be 0xff438583d906d1 0x70414982690d8a)) (q (w 0x1ac2130c35f04c2 0x1d3a134c6b70ab6 0x1c72149c98b0aba 0x1ff21afc7230ab6) (w 0x1aa21b4c7e70aba 0x1fa21bac6b70aba 0x208c22043b18772 0x15743c143b99082))))) (q (q (q (q (w 0x26341dc44038eee 0x9dc12385148917 0x82c10881ab0526 0x34c07880d0892f) (w 0x33c16488ad1152 0x13141208497048a 0x84410584970592 0x3c41138026893b)) (q (w 0x10c421b815d082a 0x91c120854b0962 0x6344638183048a 0x1274456821912fe) (w 0x84410582c9098a 0x7ec10a8261092e 0x9c03d854a804f 0x25fc0c1818d118e))) (q (q (w 0x22b42628247093a 0x86413084970592 0x219c105821103f6 0x2f40618446804f) (w 0x1644061c22900f7 0x89e01380ab1622 0x21040c1836b07d1 0xa842e5887d03e6)) (q (w 0x203c34080411002 0x8ac3e684cf1156 0x89c3a985af048e 0x9842a881fb004e) (w 0x90416540278432 0x12e2013c0270186 0xa4a013c02700f6 0x8540c785e903d2)))) (q (q (q (w 0x1fc03783eb06ea 0x1e6203dc1ab0612 0x1e6a061c78d0ac2 0xa820c7c78d0aba) (w 0x22342df857b10a6 0x236c23341f38aa2 0x7cc3168643151e 0x4203818f0442)) (q (w 0xc241d882610aa2 0xd22113c403031a 0xfac19680170672 0xdd41a0835300de) (w 0x13c414980570cfe 0x6ac01384d314fa 0x8ae20f84110612 0x7e402b806f06e9))) (q (q (w 0x17ec278888d0526 0x98411584d314fa 0x63418481ab004e 0x89c20f84110806) (w 0x1c042ae86f280af 0x13c416f8000844f 0x57406482c509b2 0xa4c0c7814d044e)) (q (w 0x84410a820b06ea 0x9c130805703f6 0xc2420181ab0762 0xc3401f841480af) (w 0xae453e8292807f 0xfc1b480570f7a 0x89a0c7c3090356 0x63a123c2b50296)))))))) (q (q (q (q (q (q (q (w 0x15c0688247021a 0x6ac184803f06d2 0xad40a68226821b 0x84410a829306ea) (w 0x94428a418f83ca 0xda402b810d04fe 0x2a3a086c1ab007e 0x8ac1ce80010876)) (q (w 0x17e42d18971031e 0x43403d81f90b4e 0xfc1b4818d00ae 0x100c1d881ab0612) (w 0x12fc343403f84c2 0xfe433803e80af 0x203dc3570675 0x794262410d89ae))) (q (q (w 0xb242a784bb128a 0x12f420a8432831f 0x131422682e306fa 0xb24435818f092a) (w 0x119c203800083cb 0x63c262847906fa 0xb242a882110416 0x10a40cf87f8831f)) (q (w 0x12f425d843b08f2 0x168c4a68971031e 0x231c0c681f90b42 0xec4130855103ca) (w 0x2cc01f82c9115a 0xc8c00b418f90ce 0x1bc1a9818e833f 0xfc16488a90fa2)))) (q (q (q (w 0x231a113c8670166 0x426c865f03ca 0x22b41d8837d0a9a 0x17a4061847906b6) (w 0xb2443380b3042a 0x796113803f056e 0x6dc0c780690145 0xd6c24a81e5098a)) (q (w 0x89c10a8ae70bd2 0x219c059803f0592 0x7961768016831f 0x1312113c2f50ce9) (w 0x1102115c2bb056e 0x1bc31687d11672 0x8840c6851b03e6 0xc845674247915a))) (q (q (w 0x11ac26384cb0832 0x198c220842b08ce 0x7cc06b862d0c86 0x231c0c68407048e) (w 0x22b42a8822103ca 0x105406180b30592 0x22a41d88261097e 0x796433803f0592)) (q (w 0xd4c2a0803d0989 0xf616484d305ae 0x11341718ae70e7d 0xf420881f386a6) (w 0x2cc01381e50002 0xf60c7803f10ce 0x134c1a985410975 0x79610881f30822))))) (q (q (q (q (w 0x67a0f9c2111199 0x1bc454419f889e 0x110421d8ae70fa2 0x18f4446897103f2) (w 0x63420384670c86 0x154423c819f118e 0x416488ad0762 0x63c01e81e5082a)) (q (w 0x9c01f88670166 0xf601e81f304c2 0x5a0c7c07f1151 0x67e183867b0672) (w 0x9842a8818f0ff2 0x11e41d8803d004e 0xb24456818d03e6 0x79620f8411007e))) (q (q (w 0xc0418383b70cf5 0x63c42a42478592 0x15ec14f80f9048e 0x134c20284670c86) (w 0x9842a884990a86 0x11e41d8803d004e 0x8442f8834103e6 0xb240f288c70186)) (q (w 0x10342344247807e 0x29044d1429f8aa2 0xb240f288c70be2 0x91a0f2c211007e) (w 0x23220f2c1e50546 0x18ec23342478422 0x15440c6840703f2 0x113c123842e858b)))) (q (q (q (w 0x10540c782c5118e 0x7cc23c81e50002 0x22b41d8803d04c2 0x231a0f2c03f0592) (w 0x12fc16284150466 0xb241d88261115a 0x1f7c00041f3807e 0xa7c183867b03e6)) (q (w 0xec401e82610682 0x20f9c03f0592 0x63416287f9033e 0x9842a88411118e) (w 0x22b41d8803d004e 0x8ca0cfc03f0592 0x16844a68467080a 0x113425e81fb03ea))) (q (q (w 0x7cc1d882610aa2 0x28a41dc419f833e 0x22b41d88959118e 0xffc000826103f6) (w 0x67c23c820b098a 0x794115803d031e 0x30a0f9c03f0592 0x1364061c4c70442)) (q (w 0xd042ec84630a96 0x23d41ff800103e6 0x82c0fa84c50b42 0xec4130855103f6) (w 0x63c0cf8479115a 0xb2401e81e50456 0x67c23c88cd007e 0xf401f82c9031e)))))) (q (q (q (q (q (w 0x158c3c6403d90ce 0x158c379403f8f2a 0x74c14d419f8df6 0xde42b1898a83cb) (w 0x784101808a83e7 0xf413081f903ea 0x8ce43b897483c3 0x22ea123c2b70bfd)) (q (w 0x1dfc03786a90ac6 0x82410781f2853f 0x99c26c848a858b 0xb3c24f850f05aa) (w 0x10644a6846b08ce 0x210420383b90b42 0x1fda16ac4ff0aa2 0x67a16bc7e70ac6))) (q (q (w 0x1d8407d82ef07ae 0x21b40f982a1082e 0x7d40c085a108a6 0xb1416a829f05ae) (w 0x91c130855103f6 0x411084150efe 0x153a0c0c03d007e 0xbbc1eb83bf03d6)) (q (w 0xa8420b819f01f2 0x2aec2db886d0296 0x9fc0f980d101a6 0x604165826704fa) (w 0x9842a880010442 0xf43bf803f048e 0x13bc30a84108303 0x6060138181112e)))) (q (q (q (w 0x6060c0883907f9 0x20e40c083fd0761 0x1a720c0c1810762 0x1043734247829a) (w 0xf40c38b11048e 0x6060c087090302 0x1cc348887b0ee9 0x21dc20087710682)) (q (w 0x1db4588869d0406 0xf40c3877b0efa 0x176443d8146848f 0xd042a482330e1e) (w 0xf413088770802 0x10e444185b48467 0x21f42fb81e103ea 0xa6c10685cb0306))) (q (q (w 0x154400084150442 0x642106c03d04c2 0x59e44b84ef02ce 0x8340fa84a70ca5) (w 0x172c43e803d12ea 0x98400082210536 0x91c15188770aa2 0x60415d82b702ce)) (q (w 0x2182106c3ef004e 0x1e2a150c181057a 0x60415e82a1041a 0xa7c0f0420d8466) (w 0x172c43e89df007a 0xfc0f982210536 0x59c0008415041a 0xf401382610aa2))))) (q (q (q (q (w 0x60415b82bb0546 0x2b7422041e1848e 0x23644ef82d7080e 0xa6c2e585c91062) (w 0x59c00084150442 0xec401f81f304fa 0xf401382610aa2 0x60415b82bb0546)) (q (w 0x2c440f04027848e 0x13cc2764027804e 0x534588880682cf 0xf401388ab0d02) (w 0x60402088088303 0x9e01e80271156 0x60615d82b70f9d 0x2aa0f0c1511041))) (q (q (w 0x836013803d1622 0x834134805b03c1 0x9c0cd80ab06be 0x5441344027807a) (w 0xf64108b1106be 0xf458880410d25 0x87414e403d90ce 0x108434041e1854a)) (q (w 0x36606c832e841b 0x11bc23883010e91 0x8ce1088420843b 0xf40cd86b307f9) (w 0x834020880c848f 0x8360cd8b11100e 0x8340f382dd0a9d 0x2c4443b82470302)))) (q (q (q (w 0x60643380270336 0x6020cdc38b002d 0x104a01ec03d00b6 0x6c421f847108a2) (w 0x16642a085450596 0x9c01e80ab09ea 0xb2a02dc4570a2a 0x124c2a181f30362)) (q (w 0x60601e80ab004e 0xaec15e87ab03e5 0x2ac27a81810a9e 0x25e428a805b08ae) (w 0x284202dc27f007a 0x23320c0c2c91636 0x604149820b0922 0xf416481db004e))) (q (q (w 0x99c20288f68303 0x144428c802909b2 0x8842288ab70aa2 0x2ac0138a6d0002) (w 0x61c3bf80d3007e 0xf402d80d10302 0x265413b81f28053 0x2ac01385ed0a2a)) (q (w 0xd9c0cd420d807a 0xb644b580010992 0x23d42138429080a 0x9942dd85b71062) (w 0x3443bf80d30aa2 0xa416b818d00b6 0x2ac10684d9030e 0x66e21d803d0302))))))) (q (q (q (q (q (q (w 0xeec1eb869b05dd 0x7cc0cf83010db2 0x182c13e814b03c6 0x9940cd85bd0a32) (w 0x13bc00084130442 0xb5c0c6820d09ea 0xfc3bf80d30052 0x9c0c081870156)) (q (w 0xa601e805b01a2 0xf3201fc59d02b9 0x2794196405b80fe 0x198444685f703ea) (w 0x25641a081fb0cc6 0x113442d80b3031e 0x108410584c507fe 0x13a41158a5b091e))) (q (q (w 0xa445581ab004e 0x154406140ab807a 0x452d84d9115a 0x108410584c507fe) (w 0x6ac24784e90456 0xf401488ab004e 0x101410e40ab8156 0xd04059818f0156)) (q (w 0xffc226895910b6 0x296c0fd820b098a 0x123c274822b0842 0xa445580270356) (w 0x82c54c40ab807a 0x22ac059c48f0842 0x9c01e80290356 0x6ac11984de8187)))) (q (q (q (w 0xf401488ab004e 0xffc2cd40d18186 0x30c20980d10842 0x22ac0d5848f0156) (w 0x64013803d0052 0x1f842808600804f 0x2014c0271006 0x19e4261403d8622)) (q (w 0x148c1f6860900da 0x9c1ae40ab804e 0x34617d8a868187 0x58c0b28161052d) (w 0x8840f8868e8297 0x25d20b0c0270aa6 0x226400041638412 0x101454c830282cb))) (q (q (w 0x136427a84c70e46 0x12b421d84790a26 0x236438e842306ba 0x606013807708fe) (w 0x33c06982950d91 0x16040b8829a830f 0x6740c681f10c6e 0x2aec13286990b56)) (q (w 0x1cbc3dd818702c2 0x1fc03c879d0f6a 0x8bc58887c30302 0x684110827709fe) (w 0x15d42cb823d0c9e 0x1dc212857b08fe 0xc743e04171804e 0x165c1108077102e))))) (q (q (q (q (w 0x6043e141878342 0x193c0d082211622 0x61c03f8597047a 0x9dc03b84250af6) (w 0x7ec10a802702e2 0x58e4ba800102c6 0x20b8c8330e41 0x13cc000418186e6)) (q (w 0x63e2698000830f 0x20cdc4d10001 0x103c000419d89aa 0x68625f84f6833f) (w 0x13ea0d5c4bf09f1 0x12fc20a41e3897e 0x7ce266800083e3 0x141a106c4bf06fd))) (q (q (w 0x9c284421d804e 0x8ce1bb80008457 0x12a2123c0270959 0x9c29f4261804e) (w 0xa4e01384aa84d3 0x14f214ac0270a75 0x12fc1164297804e 0xa7e01384ae845b)) (q (w 0x2150c0270b19 0x12fc20942c592da 0xb5601383e28593 0x216bc4bf073d) (w 0x9c1f642dd9052 0xb8e01383f885bf 0x11fa176c0270849 0x9c25242ef804e)))) (q (q (q (w 0xc3601385328613 0x155a188c0270a71 0xca4000431d804e 0xca625f8a2c8643) (w 0x121219cc8110001 0x12fc4af433b897e 0x10e02180008693 0x21abc4c10001)) (q (w 0x9c1cc435d87ce 0xda601384e086bf 0x21b9c8970001 0x2aac00043759502) (w 0xdfe25f8aa486ef 0x182211ac2350001 0x18940004399804e 0x2ba4000439f804e))) (q (q (w 0xee64c880008763 0x20f7c02703dd 0x120a08bc027022e 0x186400043e3804e) (w 0xfa6013864687cf 0x12d2103c027040d 0x18d400043eb804e 0xafe01382be87db)) (q (w 0x21fcc4bf0d45 0x9c30e4403934a 0x103e25f85c6881b 0x18a2209c0270ce5) (w 0x12fc41e4415804e 0x5b60b680008833 0x220fc4bf0b71 0x9c2d2401d803a)))))) (q (q (q (q (q (w 0xf861f08000884b 0x21d9c3b30001 0x9c036415b82b6 0x4013825880db) (w 0xcd6013833484b3 0x21acc02706b1 0x2c6c000442f9146 0x10e62aa80008867)) (q (w 0x2223c0270aa5 0x9c139444d93ce 0x113e01385f284e7 0x24211ec0270479) (w 0x9c1e34091804e 0x12fc2e943c78002 0xd2e013834a88a3 0x2229c0270ad1))) (q (q (w 0x64400040218042 0xdf61be80008323 0x3b222bc0270cdd 0x9c42140ed804e) (w 0x11a6013883488c7 0xa02235c0271059 0xac40004281897e 0xe061c080008563)) (q (w 0x22ca237c02710d1 0xf24000447f804e 0x120e25f868c8793 0x142a242c4a10001) (w 0x9c03a448b804e 0x1d61ff8000804f 0x20b3c1670001 0x41c000427984f2)))) (q (q (q (w 0x41e25f81628003 0x4e20b1c9750901 0x2a3a1ffc0b70232 0x1a44714495887a) (w 0x126611082d4892f 0x1d8a24ec22101d9 0x712054c2bd0152 0x110a0e2c31d0c16)) (q (w 0x2c4434e431d879e 0x12863a982ca893f 0x12960a986c304fe 0x1b9c3ad845d0a31) (w 0x9fc1658709029e 0x2a40738856894f 0xaf41be89b10596 0x153413a81aa8953))) (q (q (w 0xaf425484a50942 0x55437386c30d3a 0xff43bb814f02a6 0xb5c00e44a58e12) (w 0xf5c1aa82f30953 0x53c0aa86e70d3a 0x12ae41c87090eee 0x127a256c1530e11)) (q (w 0x1ddc1ec86e702ae 0x1dda0abc6c3095a 0x1c240a7814d093e 0x1ddc0aa8708893f) (w 0x127c37383d9095f 0x29425587728963 0x9d43b189b100c6 0x1a7401982bd0942))))) (q (q (q (q (w 0x55c24f86e70962 0x294252877282af 0x1d8c4d880eb00c6 0xaf425082750152) (w 0x127c37340a982ae 0x1dda054c0a9093f 0x1b0c37381591622 0x1043bb41598152)) (q (w 0x1b0c0ac870902a6 0x55c4cb40418152 0x26c2020c0410d3a 0x28c054c0f70192) (w 0x4b41654157893e 0x25e04b80f7093e 0x55c04b80a90135 0x7c07a4097893e))) (q (q (w 0x42c303839e8153 0x1441db87750782 0x12e43c080a90e52 0xa8c09881250eda) (w 0x31c38482cb094e 0x25c04980410f06 0x24e24f8b110eee 0x13405d801f0e51)) (q (w 0x24e04980f68153 0x1ca402e89b10149 0x31c0648093003e 0x3d404b849f01ee) (w 0x127c03187628127 0x2a409a40978126 0x9ec4d8875b0136 0x24c073849f04ea)))) (q (q (q (w 0x215c00b4093812e 0x24c42f89b1014a 0x1a72049c033012e 0x9ca04bc093132e) (w 0x5a054c47b060e 0x1dec16e81578652 0x80c04f80a90ef2 0x14843c0875100e6)) (q (w 0xbcc17d87751142 0x1df41b283d505f2 0x1a7424f80410f06 0x1dc404b83410126) (w 0x25c43384ae812f 0x1d5a04bc0930d3a 0x25e049809706a2 0x1a7404b8401095d))) (q (q (w 0xe4c00b40978126 0x4c425082f301ce 0x1ddc04b83fd0802 0x24c34e870902aa) (w 0x5443844093893e 0x2c4404986c30d3a 0x25c2568776812f 0x7204bc0930d86)) (q (w 0x1bc10340a987aa 0x9ce16b801682b3 0x89c16ec08d0145 0x10841b08a5905fa) (w 0x160048005042a 0x3c413a827b0019 0x19406381350176 0xaf4524800502ba))))))))) (q (q (q (q (q (q (q (q (w 0xa3a002c00907ae 0x1ef4113c21506c2 0x292400484eb00ce 0x89c317428f800a) (w 0x2924033828f0e2a 0x16004800509d6 0xa3e13a827b0015 0xd8411380330df9)) (q (w 0x13ac10a87150c5e 0x6dc07b43079492 0x22bc15b84b70016 0x6de14782cb0a8e) (w 0x1ef40db8067044d 0x13ac10a8a49060e 0x15040c74067800a 0x187c08588cd093a))) (q (q (w 0x21640b7872d0e72 0xb2c00c88470bfa 0x3a113c2150842 0x1a183c87302aa) (w 0x32418385fd15a6 0x4641138065026a 0x19c15e83d7000a 0xb5a032c0411492)) (q (w 0x92407b801d05ee 0x2c06480f101c2 0xc14781b70422 0x19c1eb800500ca) (w 0x9cc0c740659492 0x29642a0841105ea 0x21641b088cd00fa 0x854210803f000a)))) (q (q (q (w 0x19c15e815d07ae 0x12a2032c06500fb 0xbc17b80e11162 0x9d454380f101a2) (w 0xbe10a8a770192 0x6dc16585fd0bc5 0xaf403e8a49005e 0x19c1eb800500ca)) (q (w 0xbe1b58718800b 0xfa2032c183031a 0x704032825f071a 0x88417685bf0e0e) (w 0x14ac15e804103e2 0x82033c71b07ae 0x1c6420289a314be 0x60c0c680651282))) (q (q (w 0xb2c0fd83e90622 0x1c1c0e0852b057a 0x5a032c71b0e16 0x63438c89a30702) (w 0xc7c452407d8306 0x4c0e98037021e 0x23e412f826300d2 0x16fc305820103fa)) (q (w 0xbb418683e9111a 0x14ac389870d0e2e 0xb2c133871b0382 0x14ac0e083e903f6) (w 0x641dd807d0e36 0xaf4020870b00ce 0x4e00283d70e3a 0x1c841038497013d))))) (q (q (q (q (w 0xaf4165839703f6 0xcdc1b3868880cf 0x98c0678857071e 0x74170806704ce) (w 0xc342df860b002e 0x1c1c2e0818d05da 0x1041dd8a7b0e32 0x19e38e83d70e26)) (q (w 0x1aec10680b901e1 0x99c06780e3071e 0x16fc0c6892504ca 0x1f6110845105da) (w 0x5c03e83290e31 0x4c03387070e16 0x4e1eb8041000a 0x55a033c0030ed1))) (q (q (w 0x24203ec487005a 0x42c00c810f82c2 0xf5c3ea84190f1a 0x2c443de411987b2) (w 0x54c08c41578d26 0x4660ab804101a6 0xb2423b407d80fa 0xc0436a81bb00fa)) (q (w 0x42c34d8417088e 0x15ec30586c50442 0x46436682ed061a 0x1041eb84510776) (w 0x1f600b81570032 0xe1c08cc3d90026 0x1f603e8119103e 0x2c4408cc83909d5)))) (q (q (q (w 0x1bc40a787d482af 0x61410081f682c3 0x6de0a085350b02 0xaa415281bf021e) (w 0xbb415f8447111a 0x10643c680fb0eba 0x1cec3f287a30fd6 0x7d20ddc041029e)) (q (w 0xa2c11b82b303aa 0x10243ac84c683ab 0x75414d81ef037a 0x62c2b786210baa) (w 0x42409f8105031a 0x88408782d504ca 0xbb42bd85bf111a 0x41629482ef11b2))) (q (q (w 0x8ec492892f098d 0x15bc0db8621046e 0xafc22381bd037e 0x35c06a813d01da) (w 0x22342df88d9020a 0x88429482ed05de 0x1ba437d801901db 0x6ec37086f50dd6)) (q (w 0x332082c0410a62 0x42613d80cd8062 0x6ee15d82b713a6 0xb54132826f0c2d) (w 0x3d40ec80cf0e42 0x16fc381870d0e2e 0xcc0eac22f05da 0xa6c08080ff037a)))))) (q (q (q (q (q (w 0x15ec38586df0732 0x16cc00b40ff85da 0x15ac0c683670e32 0x75407a80cf04ca) (w 0x47c22381bf0066 0x9d407f82a9023a 0xbb42df830d0dbe 0x1c2c1108019083e)) (q (w 0x55c0208005020a 0xba07fc07d0232 0xfe40c1818d03e2 0xb2c133827f124a) (w 0x1fec07f89d30412 0x6417685bf0376 0x104082841f0e16 0x46403e8157000a))) (q (q (w 0x4cc05e83b88083 0x236417740bd86ba 0x4062df82ec81ff 0x19e4150411984ca) (w 0x19f44488308823b 0x6ee2fb8310823f 0x149a0acc20302b1 0x6e03480cf0036)) (q (w 0x1a7435684410d5d 0x5cc1a7871483ab 0x5ce38d86950e3a 0x21c448c819108bd) (w 0xc044d0803305fe 0x5d40b7817702f2 0x37c439873902d6 0x1fb417586a5066e)))) (q (q (q (w 0xe2405f836706aa 0xccc17f4201802e 0x5bc0b6847708be 0x16c20b6c16b02ea) (w 0x22a113c549079a 0x143211bc1f7048e 0x223411b8549044e 0xc34176864f0af2)) (q (w 0x11e4249825b05be 0x1f14103423788e6 0x1a404981550d5a 0x63421e83348127) (w 0x1c6438e87210477 0x24e03480930e12 0x24c0fd828f0371 0xd0417c82370016))) (q (q (w 0x13c19b8019032e 0x1a40b683170492 0x5b60cf85ee8127 0xcd211bc2fb1161) (w 0x1fac412893b1026 0x8dc12483410126 0x33c00c80871162 0x3740b68201017e)) (q (w 0x24e03480170712 0x243c0f9827f0a2d 0xe2404980871162 0x21e00b80dd0402) (w 0x137c14786b911c1 0x11cc0f981e70936 0xc5c4878249009e 0x21c0be817f02f2))))) (q (q (q (q (w 0x5c06e8201017e 0x24e18385e2810f 0x374043833f062e 0x80400b8389017e) (w 0xdb2043c20102ba 0x21a0b6c8d101fa 0x21e00b838905ae 0x126c0f3c3d709d5)) (q (w 0x11cc4d1819302f6 0x13402782c9076e 0x264c48683130e3e 0x5ac0b78476809f) (w 0x7c44a8355009e 0x60448683131326 0x5c1c480bf010e 0x101c45b84ca809f))) (q (q (w 0x7c30f87290bce 0x21e29280bf06ce 0x18442f38159001d 0x572007c5e30e52) (w 0x64007816b81ba 0x2364043833e801f 0x149430788bf05de 0xe24027818103e2)) (q (w 0x10ec23e4201802e 0x30c203818d0e42 0x20bc2a487190e4a 0x1c6c34a87150e3a) (w 0x1ad211bc5250e12 0x125421d8369035a 0x56435781d5080e 0x63429282ef12e2)))) (q (q (q (w 0x1ac40aa87ea835b 0x63443f81ac84bf 0x6b629282ed0b7e 0x25a139c3910d59) (w 0x8dc12f8273035a 0x6446282df0c9e 0x225410080031432 0x14941c48367019e)) (q (w 0x13c00b818103e2 0x149405f800e835b 0x6b418a860f117e 0x5c0c0804f03e2) (w 0xd4c3288306801f 0x6b418a80bf001e 0x2364043833c801f 0xe24007835505de))) (q (q (w 0xc5430788bf0a4a 0x60402781f1035a 0x2874391400f802e 0xda423284d90606) (w 0x7c461894d05ca 0x1c6c2f187190612 0xc5430788bf001e 0x7c40d68301075a)) (q (w 0x2fc1b381810a4a 0x1c8a007c04f002e 0x1b7a043c2390c92 0xc041d283c300ca) (w 0xdcc2318267067e 0x19b4208871306ce 0x21c186860b05be 0x19638d87090e3a))))))) (q (q (q (q (q (q (w 0x864132818d0031 0xe240678065010f 0x1c6417685bf0e2a 0x13c00788470e12) (w 0x21c0c74065802e 0x19426c8709019e 0x1c6417685bf0822 0x196027800f108e)) (q (w 0x21400c8549040d 0x834032408780d2 0x1c2438c80bf010e 0x196027800f108e) (w 0x9241a9883b0bc5 0x19600b80bf00ca 0xe2443c860f1345 0x8c41488038810f))) (q (q (w 0x98c13280ad077a 0x182c2df83a9074a 0x101418682ed089e 0x60c18082f90646) (w 0x1c5c1b389a312e6 0xe638987150e1a 0x7dc0d6c87d0621 0x15244d180190306)) (q (w 0xd5401c80690032 0x3c42380cf06a6 0x21e4027871b0e12 0xb5c00b80650712) (w 0xe600780170712 0x19640586690251 0x1a5c35780270d6d 0x80634f86a10d56)))) (q (q (q (w 0x80c3f485a90f19 0x8040aa806f00ca 0x39c25982ca80cb 0x8c615e81150a9e) (w 0xbb4446806504bd 0xd5427582310032 0x13c00788470682 0x37c00b82490072)) (q (w 0x1f5c04b80bf0006 0xf72032c0170712 0x10d435342319102 0x212c3c642378d3e) (w 0x55403782030fd2 0x182c446825f046e 0x8c400c830d05da 0x211c1b380650776))) (q (q (w 0x92401c804f001e 0x2fc00180df002e 0x2fc0b5830680cb 0xe600b80650072) (w 0xe41aa83890679 0x7043964039802e 0x7c30f85e7084a 0x2fc00c803900d2)) (q (w 0x21c027800f108e 0x21dc04b801700ca 0x1e6a01cc965001f 0xa5439187e3079a) (w 0xc3416f85790cf2 0x9cc38c404f84b6 0x1e44085810e80cb 0x114438c87790fb2))))) (q (q (q (q (w 0x13f4146819c810f 0x2fe09a80e50192 0xe6001803901c1 0x25d415f80910e15) (w 0xc01a80de82d7 0xf5c0d082548463 0x720d0c339045a 0x17410b4255841a)) (q (w 0x1ae4332813500c2 0xc06f80e90462 0x3dc473828e8463 0x8c600180df0462) (w 0xca40438207012d 0x25d400e808788a2 0x19c0d6835884bf 0x1042033c01903e2))) (q (q (w 0x159c033835d02b6 0x16412f83bf0632 0x64044813912ea 0x7ec03081dd08ea) (w 0x25e405f40598596 0x604162888f0096 0xc2e780668097 0x4bc1db40678502)) (q (w 0xd9434282fe8113 0x19c044813907aa 0x1fec0fd80e50096 0xb2c064800b0362) (w 0x33c043404b81ce 0xcbc56681f680cf 0xc3417685f9111a 0x19ac0c68626810f)))) (q (q (q (w 0x177c41388930392 0xbfc16c82e7010e 0x741fe8365028a 0x644ba804b00ce) (w 0x16400587fb0362 0x38406782cb03f6 0x32407280e70072 0x12e00180df0462)) (q (w 0xe2404383b504b5 0x7ec0d882ff05b2 0x111450d825a80b3 0x22c0f6812880cf) (w 0x58c1ac817303aa 0x25c44ba8a1b0672 0x21e176888d05de 0x81c0c682270c89))) (q (q (w 0x2234043809700ca 0x10ec18682ed0af2 0x65c02c89670372 0x199415e8003019e) (w 0x5141b2801912ea 0xb9c22a405987fa 0xff41b2866500b2 0xe407082bd00ce)) (q (w 0xc06f80e501ce 0x166118804b0262 0xd0c208820d06e9 0x73c148856c80cb) (w 0x7e40fb826b015a 0x21e0a5826304ca 0x7f420d81e50f25 0xa7c130858303da)))))) (q (q (q (q (q (w 0x60c0c581b90876 0xa419682cf010e 0x8404887870cba 0x22342bd894d013a) (w 0xc242fc85750c9e 0xc3417782df05da 0xa8c1ba84050332 0x8615e80970972)) (q (w 0xcbc3d987b107c9 0xb7c16c85f90cf2 0x19401082d7061a 0xd0425c82bd0546) (w 0xfec28f87dc8043 0x27403882970312 0xb7c2fc804f0cf2 0x8428a834b09b2))) (q (q (w 0x126c1db801908e6 0xff4033806900a2 0x83c024809b014a 0x1994098812d00b2) (w 0x12c15182bd0572 0x8c407380e50192 0x37c0708037019e 0x2062010c0390006)) (q (w 0x644ba80910a92 0xe7a014c2ed111a 0x24438987230f6e 0x644ba825b02d6) (w 0x3dc01883fd012e 0x12e43328125051e 0xa8c15e82b90256 0xa2024c11301f2)))) (q (q (q (w 0x81c38c4029908e 0x8ec449404b8122 0x12e02581c9104e 0x2442fc832f0e1d) (w 0x10dc22882d9061a 0x25c025802907ce 0x7ec00c8975028a 0x49c1fe804f8596)) (q (w 0x6bc0d881a701ee 0x3e413d87fb0596 0xb54110870a80a3 0x16600e84510122) (w 0x33c13380e70afe 0x112a032c11301f2 0x19402783fd0906 0x3e40fd82170096))) (q (q (w 0x14400181930032 0x33c02a811300a6 0x39c02c8114809f 0xb2a02cc0cf04ce) (w 0x12407c8059009e 0x37c01c80210226 0x25c067800301c2 0xca41f68028809f)) (q (w 0xbf4543800b0096 0x16416581fb009e 0x3e400c8975012e 0x124070805500a2) (w 0x44c02980cf0072 0xa600180df0042 0xa41a084010289 0x2a1c00540298072))))) (q (q (q (q (w 0x12e16584750132 0x13e07482c70135 0xa4027804b10e9 0x1240288047009a) (w 0x8402a811300a6 0x33c00180df0072 0x10e40cb806a8043 0x65c50d83288053)) (q (w 0xd407b81b90262 0xc1ce84bd0052 0x9ec10882cb057a 0xbf4543402988b6) (w 0xe2c0d08254806b 0x146453980f705ee 0x82c00580c9006a 0xd633286b9042a))) (q (q (w 0x26c4ba8059012d 0x4d407c804d0226 0x3a4147820b00c2 0xa4332803501ce) (w 0x37c01c80210032 0x1262001c00301c2 0x7408a40218502 0x216439680210266)) (q (w 0xb0c394816f04ce 0x39c00180cf01ba 0x67406081348053 0xd6466885103d6) (w 0x1c8a01cc1eb1199 0x11e410f85590122 0xeec01a88cd0502 0xe409a813b01f2)))) (q (q (q (w 0x1d340e3897510ce 0x7c2fe82b91492 0x33c00c802901c2 0x7e13f80e901ce) (w 0x29dc0038867060d 0xc00f82150416 0x232c176401f84ea 0x2b7c0c682630b7e)) (q (w 0x5a455380e1117e 0x33c003876303a2 0xa613a82670006 0x233201ac0dd02ed) (w 0xd400b40398d06 0xc00f80190052 0xa607d82be803f 0xb3c00c81c1089d))) (q (q (w 0x1e1423087db05a6 0x27f40078638808f 0x24a2025c79f0093 0x13e16882d30a52) (w 0x12c3ce81bb0ecd 0x1463aa82cf059a 0x14429180b30f59 0x14602387a7033e)) (q (w 0x14e16882cf1169 0x17dc3b3804b0f39 0xb3c16687550cc2 0x12e3c28051009e) (w 0x13e29480ff009d 0x14a025c04b0e19 0x13c3c240518a5e 0x1cc39386a080a7)))))))) (q (q (q (q (q (q (w 0xb3419583310682 0x294c44a4055859e 0x123c02a879d0626 0x148c29787ad0f42) (w 0x18ac41885f90622 0x1e143aa818d0856 0x12c3d282d3059a 0x12c02387a68097)) (q (w 0xb4c16688f08097 0xd0411287a280ab 0xcac44487a280b3 0x14bc18885f7102a) (w 0xb3c16687a1003a 0x1643d64065864e 0x17e431888150656 0x1e9402a862b1062))) (q (q (w 0xb3403280bd033e 0x12c3d48755059e 0x13c02387a70f0a 0xeca023c79f0f0a) (w 0xd5c3d0404b8626 0x154315860b00a2 0x14c3cf80490f4a 0x1e14023879d0e1a)) (q (w 0xb12023c76f0eaa 0x2c4435b404f8626 0x1c8c0a981510fe2 0x14e05e801680a3) (w 0x61c20140558822 0xbc428140018002 0x1c72012c603004a 0x2ec1dc405982aa)))) (q (q (q (w 0x1fac58886b080cb 0x1bec38e814f029a 0x1ae06d838e80cf 0x1cd2039c0470ae1) (w 0x11c2b24087808e 0x22e0238a168113 0x14d204cc04707c5 0x11c0e9409b808e)) (q (w 0x2b602385aa813b 0x11fa059c0470f5d 0x11c01340bb808e 0x2fe02381e4804f) (w 0x122a05ac0470169 0x11c0db40c1808e 0x11e02380ec81bf 0xdea001c0090005))) (q (q (w 0x20c240400984aa 0x80434a40e180d2 0x1c9439040e58d62 0x3b638e86950e32) (w 0x1c6c2a4882f0b3d 0x79a07fc1550e3a 0x55440d412587a6 0x24ea093c50501e6)) (q (w 0x92407280e101fe 0xbb416f888d0c9e 0xa0402482c9166a 0x20c00c84eb077e) (w 0x5c16288c1008a 0x11643b8097062a 0x20e022804d153d 0xc54453807b09d5))))) (q (q (q (q (w 0x1ee022804d0226 0x63403985eb06bd 0x149424e87910e56 0x138c24e805280e7) (w 0x1044384871b0e16 0x156041805480a7 0x634039822304c9 0x2443c8879300f2)) (q (w 0x149417685bf021e 0x7f40f080de80f3 0x1d0c3f987930df2 0x35c0a0807306b2) (w 0x22342bd807901aa 0x19c02a852505da 0x20c03d8053012e 0x3e400c8037064e))) (q (q (w 0x1343e380450226 0x21c2022c315008a 0xf402886dd07be 0x156106839480a7) (w 0x28d405c82e910e1 0x14436e8393071e 0xbcc205805480cf 0xff420083d505f6)) (q (w 0x5340aa87010fe2 0x14436e80670d6e 0x22e2029c72300a6 0x15dc45c405587a2) (w 0xce41dc82d9019e 0x1ce18581c280cf 0x1e61a083cb04d1 0x4ea02cc0590d61)))) (q (q (q (w 0x1b203dc0630582 0xac42f408381f2 0x24f423440b981ba 0x218c03e828101ab) (w 0x18bc0a983ab00a2 0x2f2028c09704e2 0x170427183b308da 0x18bc009854f01aa)) (q (w 0x54c3e9817100a2 0x67203ec3ef012e 0x108a06ac181060a 0x1edc1cd834114b2) (w 0x184c26c843b01aa 0x3cc16f84690826 0x9c41f7815d00fa 0x54c3e9817100a2))) (q (q (w 0x35411c407d812e 0x1c3c23483a109b2 0x1c7404b87d302e2 0x1e41cd40e182a6) (w 0x136421d80d50f6e 0x104c07086130cf2 0x3cc10782df08d2 0xa8c15e886314de)) (q (w 0x5c4138805100fa 0xfbc0ae862f0fa6 0x1c72028c09702a6 0x104c32a843b15ce) (w 0x119c25183e880f3 0x60c4928ab50382 0xc8c493871d080a 0x250421d879715ce)))))) (q (q (q (q (w 0xc4420980790b7e 0x1e60ae809705da 0xa0427180130095 0x21bc03c80f30b82) (w 0x1f4c0b882710e0e 0xfbc04b80510c5e 0x10c042404b82a6 0x1e5a021c3550142)) (q (w 0x2492028c18d0092 0x1c1c02180510202 0x99c53c80630412 0x10e0ae8077012e) (w 0x88449280e304c9 0xbb403ec5bf00f3 0x11744e9405180a2 0x144042c4330a32))) (q (q (w 0x21bc02184750e0e 0x25c0ae862f00ee 0x10e025815307de 0x30c2fc843b01b1) (w 0x29e40424051861a 0x7dc0c180508187 0xbb4103888d0f2e 0x1c7421180c3020e)) (q (w 0x274c165803f03f6 0x10c387809714de 0xfbc317870700ee 0x146025815314f2) (w 0x1c642df818d00f1 0x21404b8ab705da 0x21bc03b8a7900a2 0x1460a9804b0e0e)))) (q (q (q (w 0xec415883770d95 0x7405e815b0822 0x292c3cb4085944a 0x33c2df8079031a) (w 0x99c042802105da 0xae4031820908ea 0x21bc383805102fe 0x10c0ae862f00ee)) (q (w 0xfbc04b81530096 0xa9c0df80de8087 0xbb415f8447111a 0x12e04b8047021e) (w 0x124416485e913f1 0x1b5402586d70e0a 0x64362810b093a 0x1b4404b81cd0412))) (q (q (w 0x114408d86cd0d7a 0x9dc15a803e80a3 0xafa03cc1db158a 0x25c023804b0556) (w 0x83c13e82ca8097 0x356085804a8187 0x1e436b80190d8a 0x1af4368845100a2)) (q (w 0x46c35d815d0d9a 0xb4317843300a3 0xc2203cc3ef0086 0x1b1436e803b00ee) (w 0x2b1406182a3057a 0x1aec0ae86cd00f2 0x10c016862f00a2 0x7987de))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150643533480057020530),(1,10537328779),(2,139104395985117),(3,98967590600839),(4,995415378577965202),(5,98967590600843),(6,98967590600851),(7,14161666199),(9,1139533865859391518),(11,214),(12,46),(13,157240565883023),(14,995415378846400626),(15,72844606683779739640062098),(16,5792795585541298380822),(17,14429577351),(18,1058472920454586482),(19,20771662167917747351698897698812084255),(20,4243021385370123362333),(22,1008926727483883544),(23,124255954845726),(26,7932879158553416450186),(28,1085493969268637869),(29,1032479775902164654429017956383),(30,118207567519858),(31,1085490668116574360),(32,139103053250675),(33,118207701327897),(34,14698537099),(35,20605366691575290173057595742850637852),(36,15503909071),(37,20273059692629061204795608033734656026),(39,8670956121173276180594),(40,75263897394226728635621400),(41,1135025313664811132),(42,108206793631067478386597926),(43,1135044007980105843),(44,131951059927137),(45,86441553765684210439544854),(50,986406526297202802),(51,4442380053990820946317379467927590),(53,118211594100883),(54,549489738181656602),(56,9298240005718076661856),(57,109412288162616966941990923),(58,1139540460714762354),(59,2039931),(60,1121514516259209313),(61,9335043388333347733649),(62,15975398314228903624729),(64,109411771653779054783848495),(65,698125018626482258),(66,35727181028617829255543852213606645874),(67,213311967363148),(68,1751918947952836614),(69,37783101318056362429972514),(72,549456198714441742),(73,1008886590544625798),(74,7674777866107433869448),(75,54),(76,2535548806298001085418097323819039),(77,14351814606019314769930),(78,247605841542286926641138581510),(79,4501550551669362262064),(84,8302030246898272804978),(85,37783175028475312430604314),(86,14351832620417824284678),(87,9297861641219789971484),(88,15033663640),(89,30225322453892447301099559),(90,2535603294400293739220055494131746),(91,990895282651816076),(92,968373435955814535),(93,302087594944998184267639218202),(94,124259512541298),(95,427414925608023961080626757365047582867462),(96,2535566149850188328264132368547871),(101,116010557571221),(102,6789212559977244467345),(104,941353489338179737),(106,20273059692629062385441279093701337116),(118,911198831170329051800814346270),(121,16912441374),(126,119857236664347),(129,12765583798203610259485),(130,9335133488363374272543),(132,810740852129472657),(134,124258908258418),(138,8117549280515599794322),(139,1032495794575179479632694444058),(140,549469394464718870),(142,15200680130469484527676),(143,4612235519711515476028),(146,139103053766800),(147,138553498665083),(161,14020088509750865256508),(162,1080987069696835665),(163,1053962164874338334),(164,1288046537603203086),(171,139103322218652),(172,36876406926307849530499089),(173,127008291610738),(174,15033630864),(175,80273610948643),(176,1008926173768138783),(178,1062978720179241074),(179,1139542662825025650),(180,98967590600871),(182,7018337712351167179808287438290975),(183,124804368777350),(186,92918531571846),(187,95117554827398),(188,99515601338502),(192,120410953375858),(195,139104664068210),(199,134155586650226),(200,9335173996571838972018),(201,11275657350),(202,15436415143),(205,134155586912370),(206,134154512908402),(207,129208120270962),(209,9150287690829002579996),(210,9298240006267967348906),(213,136355884990579),(226,284756435575738609517805649926),(229,11544125578),(236,139104932503705),(241,138554908246131),(247,481918149437308975),(249,134705409843314),(258,309521584070553912365539541018),(259,4501469454986541129742),(262,119860928594035),(265,9298140877039728304159),(270,1693419988130267224),(271,136354475409528),(276,12081062034),(277,1693419988130267192),(278,12013682803),(281,118211661160562),(282,124258907996274),(283,104580126825650490355998736),(286,27716902971),(287,127243722429311588778786836),(291,1657386792527724592),(299,31435871654537908059422734),(300,563012631691485213),(302,8117414164280441520273),(308,14020088513050138345532),(316,136901345615986),(320,10537099379),(322,139102986379445),(324,810742502202146832),(329,1657386792527921200),(330,14020088513050675347516),(331,14020088513050675216444),(332,10588949044705781800982),(351,517946946456313882),(362,549469944556175382),(365,12617834630),(366,62871743471232343692345478),(367,3383418),(369,549505682778030136),(374,3539066),(375,3440762),(386,118211594313880),(388,3407994),(390,3506298),(391,53199119343642451060572295),(392,3473530),(398,4612231017210728374301),(400,1062978720179503218),(402,9298244509318174343337),(407,1504246261309030414),(412,120410953269362),(413,138555176919155),(418,12322934001327489499150),(420,119861197545587),(427,120410953343090),(433,62481180615028041366011207636954316847),(437,15503999142),(439,810742502202245148),(440,1117024664621465777),(442,9298276030114096889970),(444,1080962878159519856),(446,139102986346610),(447,76171477031524700146016371),(460,549472143847866394),(465,1049439879589732502),(467,103915124400275),(471,1504313881341321230),(473,990912328974811250),(476,120410952876146),(483,1032495794575179479080858001434),(484,73753072219680453824766066),(495,14429659271),(496,124259244064882),(501,549472143847800858),(504,6369280796784796499743474813730875),(511,8117549280515599728778),(516,194620672491619),(518,5030631862443092946351994677428280),(519,16912441459),(520,15705358563),(522,14020088505352482938909),(527,8255332382),(528,139104396075184),(534,6369221375360531353796518561153083),(535,139104932921458),(537,16711590002),(538,12765561280206010277919),(543,98967926169768),(545,4612231017210392829981),(546,1917051),(548,128105453920406),(550,1058473471284396146),(552,14630740083),(553,549502933931802674),(555,4888575750733743588933439448645688),(556,136905372401833),(565,9150593950447540371506),(567,4501487472134567878682),(570,101166680875153),(578,995413729176305778),(579,123709487775768),(580,12766142244557941071903),(582,10469777466),(590,36876480731300742438445082),(604,12685041810),(622,128653330301025),(629,15033663632),(641,1058472919313989746),(655,563013732679901244),(676,1080943078694838302),(697,15089887040847405711394),(700,3514655),(701,3547451),(702,3121523),(704,14315123789751604543522),(706,138553498763388),(713,4501550553319300980824),(730,8855364976073895190575),(735,3547447),(736,14630739998),(737,10551893420373029634070),(738,1135006073687965819),(742,113259362132046),(747,80273610948709),(749,8264952087524080345117),(750,119856968982552),(753,80273610948638),(756,1085497266461343889),(764,3514703),(766,101716369547399),(770,3383643),(771,563016481593065532),(773,3514715),(776,1080944184179867760),(781,981883686357368922),(783,1053922586415644778),(791,10470228065),(792,233104854622267),(793,98968060395688),(799,98967925956720),(806,14429634697),(811,981888633891168346),(813,968387732895285383),(818,103915124400267),(819,1058472920455184591),(824,3449209),(841,10470228112),(845,12765561280205473407007),(876,1139539913509404845),(881,12322785372643577421855),(882,299615645461810701747874029590),(904,1080949679992872991),(918,80273610948666),(920,927821796849270862),(921,7932928700348475007112),(923,707149264204226705),(924,981864992377716826),(933,138548935090204),(934,6494033123002691993736),(935,1135006073687965820),(943,1049453074198962316),(964,13577348635934797389872),(967,138548129783905),(987,1135030266030170142),(991,123159933050976),(993,1008919572671488015),(994,119856432111632),(997,8264992619920727711840),(1014,118211392708743),(1021,103365435662481),(1033,1008885488952279089),(1037,138553498493024),(1038,14430126151),(1042,9150621011627119288416),(1045,13872496542763753201752),(1047,1080943081916342302),(1048,3481959),(1051,119857170497679),(1053,118211460325511),(1055,8265123182521163702299),(1058,12322906976431257542670),(1060,129207784521866),(1061,11142315338119512449038),(1062,128657893843040),(1063,932354533937168400),(1064,138555110105273),(1067,14430118038),(1068,12416606354),(1075,1974497),(1079,10201342010),(1081,1008886590141939808),(1083,1843407),(1090,981864992377716859),(1093,9335110972018800550076),(1094,3547439),(1101,3383631),(1111,121508719665298),(1112,936862535235272838),(1118,309519165923766777377276010522),(1122,1040455773166624902),(1126,16175169712),(1128,1135030266030686301),(1129,129206173802669),(1131,136351858401432),(1132,3449203),(1136,9335151502766045102236),(1145,1135043453391888414),(1166,3689727159996663783430),(1171,1044962121573064870),(1181,1035951066040360999),(1184,3481963),(1187,11585073225236054728730),(1189,32644945066126123295170586),(1191,14430126103),(1208,3449191),(1210,113259361722383),(1212,16712007833),(1213,968389382498762887),(1214,986406529518493846),(1218,118207903088787),(1221,1008905284121591904),(1230,132506990280809),(1231,626454483893438820745411682352),(1247,6789090952341408063623),(1249,98967590600762),(1255,14430126215),(1257,98967590600734),(1258,14429085719),(1269,84122707067015),(1296,14429634643),(1298,8117414168128732201100),(1306,84122707067025),(1316,16980517037),(1317,15503909014),(1323,14020088512500852293692),(1335,103915124400158),(1337,8117414163730685657232),(1339,132503232192542),(1341,129208119345182),(1342,9298280541963685331113),(1343,136903627784376),(1346,128105453920404),(1349,6936804533563976482933),(1354,9298244509314483322985),(1356,129758144512172),(1358,1116991675178483832),(1363,124806650757288),(1367,9298240006267967250602),(1370,127001244287006),(1371,16711999657),(1373,11437499272096421175318),(1377,8338838141910135947288),(1378,810742502202212376),(1381,927840490828922958),(1391,1035926881885814886),(1401,76170591758954743282745492),(1410,108203325476538538166509615),(1416,1843345),(1437,16711614569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a432680cf0121 0x2141aa80a1014a 0x82403b86c50216 0x1e40bf82b900c6) (w 0x57401686cd00a2 0x10c35d862f07de 0x1e646b847480a3 0xaf436e803b0611)) (q (w 0xb2c36285dd0546 0x1b2050c6cd041e 0x247409f882b0706 0xfd41a3834d002a) (w 0x27c214820707ee 0xb7c336818d087a 0x1b5200ac2ef12e2 0x211418084790642))) (q (q (w 0x1fc1a38345048e 0x5436980490d92 0xb7c186864f0bf2 0x640fd86cd0da2) (w 0xad401f86d70596 0x25c36d80a1158a 0x14403c802d0d76 0x10c1f7862f02ba)) (q (w 0xfbc021802d0bba 0x10c01685dc813f 0x7cc56140a187de 0xe3c04081cb0636) (w 0x2894067847900ba 0x16c142854f0a9a 0x1e436686c9003a 0x16e36282bd0032)))) (q (q (q (w 0x1a4119894f0121 0x6cc04a80a302ea 0xd9c036408186aa 0x9041dd819d012b) (w 0x204141824d050a 0x15e44a0805b0fda 0x42c163830d0622 0x57401686cd0d8a)) (q (w 0x14435d862f07de 0x16e050809f0086 0x30e12682410339 0x2b1206cc4051609) (w 0xd9c4bd80c30102 0x1a6c21a82c70602 0x1e435d86c50216 0xf0404f815d0c5e))) (q (q (w 0xb4366805b0dba 0x144186860b07de 0x20a040c0a10086 0x92c061813706ce) (w 0x1b407c8af28107 0x672065c3670196 0x20c065830509fa 0x18bc0288081003a)) (q (w 0x1b741e080a1013e 0x10c01686cd00b6 0x16e04f82c307de 0x42c11083c10409) (w 0xa8c15e86c50dba 0x71406b80208103 0x20e08586bd0da2 0x21ba04fc04b0031))))) (q (q (q (q (w 0xfc36b801901aa 0x46c1f786bd0da2 0x25c31786bb0102 0x1af4368809e807f) (w 0x16c228862f0236 0xfbc01686cd0216 0x1b22040c0430d76 0x136c041845706b6)) (q (w 0x1b5421086dd0782 0x1b5c10a8019093a 0x1aec0ae810b0102 0xfc13380970c5e) (w 0x14436d805b08a2 0x10c1f7802d0d9a 0x121c367402d90de 0x6f40df809c807f))) (q (q (w 0xbb42bd829d07d6 0x14649d82628087 0x6043ea84890229 0x30c30583670466) (w 0x1c542228021061a 0x14202dc24b0f1a 0x63c2df8051833e 0x1efa040c02105da)) (q (w 0x8404080c30302 0xb2c126824100b6 0x1e4138898b056a 0x1c5406980190fde) (w 0x1f2a02dc78d007e 0xf6a03cc2cb08ea 0x28943af842f06ae 0x18c010808506aa)))) (q (q (q (w 0x99c13b82c31316 0x34c3c6805b00f2 0x25c016803f0e2a 0x75c14380be80b7) (w 0x119c2e1807303ea 0x249c20287b30f86 0x98c49d818b0862 0x22342df857b1282)) (q (w 0xc3417683110af2 0x1e3442681c108d6 0xfc38a80d30fca 0x6a413e80190fd2) (w 0x1ce0cc8267036a 0x1fac1ba83250821 0x1cec23580270432 0x1fa40be87150fca))) (q (q (w 0x9c3f540838fe2 0x1f9439d809714fa 0x2163f887e90e2a 0x21423582210105) (w 0xb2c3c6884d057a 0x64016809700e6 0x1441ba407380b6 0x9c410c82210b7e)) (q (w 0x34c3f7846b05da 0x136414a40518e2a 0x20e54c818f08f2 0x1f9c49d8b3b084d) (w 0x25c40418405033e 0x1fc416f82ef0cf2 0x20e0bd82190442 0x20c55b893b0231)))))) (q (q (q (q (q (w 0x1c54069801900a2 0x5f404b802d007e 0x206c16582bd0546 0xb4165878d057a) (w 0x2f2028c07300b6 0xaf41eb83b31116 0x16fc176881b0f7e 0x84226893b04c6)) (q (w 0x6d40d4878d0107 0x16c039805104ce 0xfc04b871501a6 0x1465888019005a) (w 0x20c2df884d05d9 0x24ec1b8819504c6 0x1fc202dc78d0032 0x1fa44268167004e))) (q (q (w 0x1cec02d802500e7 0x1fac3c680210fca 0x1c5401084330032 0x824107898b042a) (w 0x6f42c040258f1a 0x8840258099015a 0x10cc041c097008e 0x9c413687ef00ee)) (q (w 0x1cec08d8011004a 0x1c5406987eb0fca 0x2c443c6898b045e 0x14410a820f0412) (w 0x25c016803f0032 0xbb40c5807c8023 0x1fbc03b84330106 0xfc04b827104da)))) (q (q (q (w 0x1fac38a87e50e76 0xb43c6822f0032 0x1f9439d8072804b 0x140a039c78d0fd6) (w 0x1cc0008a4b0712 0x94010843300b6 0x34c3c680110326 0x82458887151316)) (q (w 0x46c0288215041e 0x64016803f012e 0x4458880b08023 0xf541a484008023) (w 0x1a4c010c8770152 0x5741fe801102ba 0x841fe40118022 0x1c040d186fa8043))) (q (q (w 0x1adc221869e804b 0x1c2a016c14d0d6a 0xb439087230886 0xeec200833b004a) (w 0x219c01083fd02ae 0xff41a884848043 0x8658880210802 0xb606e800302e9)) (q (w 0x3d201fc09b0121 0xc413d8733005a 0x215c05140318022 0xb2c08a80eb01ce) (w 0x31c03d800c80a3 0x174170808c80b7 0x8c41b83930272 0x16c08a805101ce))))) (q (q (q (q (w 0x16e15e82cb04ea 0x4e413a80630e9d 0xae43a740738596 0x36c0294077856a) (w 0x142029c837009a 0x1d3c0298063016e 0x1dc165807304ea 0x14e008803100b6)) (q (w 0xffc05b804d00a1 0x186c026c0630272 0x1ce32b82cb04ea 0x9d44c582b90099) (w 0x14c03983c100f2 0xeec01880110042 0xac011874c809b 0x5da029c98b10e6))) (q (q (w 0xdac20640238046 0x4ec07580a506c2 0xa6400d407384ce 0x23c09180ef019e) (w 0x5a405e828100e6 0x8c55385fd1386 0xb2c13a827f04ce 0x212200dc1130222)) (q (w 0x184430f801f12fa 0xa0400c804b093a 0x270c05e85d702be 0x25c4e98aa70bfa) (w 0x3e400882750236 0x5da039c1130222 0xfcc00d8073061e 0x84088811300a6)))) (q (q (q (w 0x1341dd8031012e 0x6e00882cb04ea 0xe4c17982e105b9 0x17407580e70bfa) (w 0x6c09c813700c6 0x6e1dd80110596 0x1454110837f08a5 0xafa029c36703c6)) (q (w 0xb0c02983b501f2 0x171455389c3017a 0xa8c15e82b50572 0x25c1dd804d0036) (w 0x9fc02b401b8062 0x1343038a9c809b 0xae403b8aa7017a 0x4415182bd056a))) (q (q (w 0x114a029c01b0062 0x88426d82d513aa 0x6ac2a640579386 0x15c3a783d700bb) (w 0x2a9c54e80bd0502 0x9fc1338031012e 0x4402982cb04ea 0xac011874c80af)) (q (w 0x215c052402382ee 0xc089813501d6 0x4402b80630046 0x1cda011c0530596) (w 0x8e008802301b6 0x3403189850269 0x292015c0db018e 0x26097800906aa))))))) (q (q (q (q (q (q (w 0xdd441b825d154d 0x834004805b00a2 0x9fc51a80eb071e 0xb2c13a802b10b2) (w 0x12c04a83e08013 0x57c1bc810b0032 0x22142f1816f0bae 0x7c39c81770e5a)) (q (w 0xac00480dd0006 0x4408d82cb04ea 0x26011801b0062 0x1cc2015c10b0155) (w 0x52403f8235001e 0xac08b85870032 0x42c0038aa7019e 0x13640c7400f9386))) (q (q (w 0x15ec33c89470286 0x2a9c21a860d0c0a 0x2884015c9c30216 0x12e403b898b001e) (w 0x29bc33283a70cae 0xa8c15e82b50572 0x25c00d80230012 0x26fa004c0310042)) (q (w 0x36c078400f81ba 0xc078401b8192 0x324007801b02f2 0x2abc30f401b84ea) (w 0xa0402380270a62 0x270c08d8097017a 0x57c2eb8aa7087e 0x8e003800d0016)))) (q (q (q (w 0xf0408580950219 0x1463198aa70e9e 0xfcc462899f1595 0xd9c00a806d15be) (w 0x1440c88235153a 0x186c442810b0096 0x262c2eb815f0046 0x2a9c0058007001a)) (q (w 0x6c4e1863f13a6 0x25c00880210236 0x82410a81fb0062 0x432006c0090032) (w 0xf04025802b06ce 0x175c0af861b0216 0x2a9c003898b0046 0x1dc2e289c30c7e))) (q (q (w 0x29bc33283a70972 0x3415182bd056a 0x2410a82090032 0x46c01080970062) (w 0xdbc2ed89d28013 0x562918398801b 0x86411082330339 0x14c415684fd002a)) (q (w 0x41401e401b81f6 0x36c00d87f11492 0x824165827f012e 0x6e0a7878d0022) (w 0x3a402f82f30149 0x273c1c7838b02ee 0x1b6423787e88047 0x1b40f983bb0242))))) (q (q (q (q (w 0x6040b088e10f7e 0x2924082802306ce 0x1e3407d80190022 0xae10482cb029e) (w 0x604018c8510339 0x5411082590faa 0x21640158585055a 0x53c3c680fb0036)) (q (w 0x824165827f012e 0x8400487fb001a 0x14c401840158022 0xae4a78aba8037) (w 0x1ac00dc8590035 0x9fc13380970056 0x16fc00882090596 0x114a015c52305da))) (q (q (w 0x582018c0af0442 0xc401ec18102da 0xc34305802b06ce 0x1bfc04b85310a46) (w 0x1ba410482cb04fe 0x8400887fb001a 0xb8a015c0150012 0x1b426c803187e6)) (q (w 0x58447080fd0a5e 0x8a025c3670302 0x414025838f01b6 0x99c01587011492) (w 0xb2c13f86ff0de6 0x1fec00686e90412 0x5400480210022 0x9640338712802b)))) (q (q (q (w 0x2d415786068047 0x8a015c3cf081e 0x47c55a8719031a 0xf3c01582ad0a46) (w 0x98a011c7030a62 0xae0c68055019e 0x56c0a381030e25 0x1c6453d80490e1e)) (q (w 0x182c2df89710056 0x1b7c18682ed05de 0x33c37287188057 0xce41dc815b05b2) (w 0x172015c02b0b82 0x8c2c2802b0082 0x1c8404b86df04ce 0x6410482cb04fe))) (q (q (w 0x443fd800d091a 0x8400a87150012 0x6c1e484b68057 0x60423c84d90072) (w 0x1c4c20a8297017a 0xc7416f82590cf2 0x161407983cf055a 0x1234015871d1492)) (q (w 0x5438a86df0e42 0x3410482cb04fe 0x2401080110ff6 0x131a00dc2c3002b) (w 0x1c844798a570afa 0xac0f185148057 0x7bc38d8471080a 0xee2015c2210e0e)))))) (q (q (q (q (q (w 0x13640ce84b901b6 0x19e438982970302 0x12615182df04b2 0x3cc24683cf0056) (w 0xaec0ef81e90b0a 0x541518011012e 0x2436f80210e2a 0x3344e9402b8036)) (q (w 0x4400d802b0012 0xae26e87e88037 0x44006c1090019 0x62025c0210012) (w 0x1b8437a82210182 0x14604b814f091a 0xa637980290f19 0x14604b802b00a2))) (q (q (w 0x4fc2fc83af11a5 0x123437682bf061a 0x12ec1a08029029e 0x6c15185e900a2) (w 0x16140f48209012e 0xaec20780090042 0x92028c0150096 0x24008814f009a)) (q (w 0x5402582bb0036 0x8404b802900a2 0x6c00a82a30012 0x234418083b28053) (w 0x1c445e894b0776 0x16143f586f30056 0x60453f8824809b 0x96441887d5084e)))) (q (q (q (w 0x10143f3893b0c62 0x161402681a502ca 0x12c15d81df03d2 0x1e3407d80190586) (w 0x8400486f30fd6 0xa400d80150546 0x101440e842a8097 0xec0b080bd0302)) (q (w 0x18c4184818d1062 0x25c0b286f70032 0x2342028c14f0df6 0x147c2bd83bb085a) (w 0x14401582ed023e 0x77c0f485850e96 0x123415180210576 0x12c006814f0df6))) (q (q (w 0x5401080090022 0x233200dc0290036 0x6c10a801503d2 0x840048011001a) (w 0xd8454284bc801b 0x9d410a82cb049e 0x58200ac00d0022 0x67418481810076)) (q (w 0x16140a7848d004a 0xf3c18e80488037 0x1c5436f870b0e42 0x6740c087d48053) (w 0x3ec18482bf078e 0xa400d86f30f1a 0x16141518011012e 0x1c4438e401b8042))))) (q (q (q (q (w 0x90c28a801a8053 0xb2c00dc2b704a2 0x4400682750012 0xa43f5402b802a) (w 0x3413a801a8053 0x6e00480150022 0x1bda01dc3670079 0xec000819b01b2)) (q (w 0x9c305897109ba 0x9437f830d05de 0x5401480970a2a 0x1bd4370848d0032) (w 0x440068275029e 0x600480210b0a 0x4129803301ed 0x6008800d04ea))) (q (q (w 0xd1c37b86670dd9 0x193c12387890682 0x145423c86ff05be 0x4140c3807502ce) (w 0x9d40a7801b0002 0xa40fd8011001a 0xac0108009002a 0x10ec22688248003)) (q (w 0xb7c16d864f0526 0x59c28a84790172 0xadc082818700ea 0x5e200dc01104ea) (w 0xc4c027865b00ca 0x1f5403487c3008a 0x2ec12c888d03ee 0xab415f804d05da)))) (q (q (q (w 0x1e3407d801b0b0a 0x25c00087e50de6 0x5401481fb001a 0xac00c80210012) (w 0x8c137808a8003 0x19e4134829709ca 0xab4381872105be 0x8f408e401b879e)) (q (w 0x6c28a827909b2 0x8bc04b82ad079e 0x8438a801104ea 0x1e24202802e8037) (w 0x153c26c8479098e 0x25c11080410a9a 0x1e2438c40238e42 0x1d40b3847914f6))) (q (q (w 0x94c0074025856e 0x104011854d0326 0xbbc32788d9004a 0xadc0ec872105be) (w 0x1b7c385801b0b0a 0xac0fd80190002 0x44006827502fa 0x8400480150052)) (q (w 0x206c0a780f28003 0x91407b400f8e96 0x61c0c08033033a 0x1efc297848c8037) (w 0x54082801b02c2 0x3c008800d04ea 0x5601080090002 0x5420f801b0b81)))))))) (q (q (q (q (q (q (w 0x840048001001e 0x6008800d04ea 0x206c3df812506f9 0xfa004c4eb0502) (w 0x6140c58581015a 0x7d40fb81bf037a 0x24006c2ed111a 0x1c543c686a900de)) (q (w 0x8bc04b873b0fca 0xad4165801903f6 0x8400084eb04ea 0x3434f40098022) (w 0x3e0aa86ab0d2e 0x29c263822d1515 0x160431180890812 0x6140c580b30ae6))) (q (q (w 0x7dc0df81bd156a 0x223446c81f51096 0x1c2c38c82ed05de 0x81c00787170e06) (w 0x5e2007c22f012e 0x3c441d80db0006 0x25d4064827501a2 0x1453940158032)) (q (w 0x2400a800f0f1e 0x5fc0be8019042e 0xad416581fb0192 0x9d4010800109d6) (w 0xc04940058022 0x4275801101b6 0x35c04840098042 0x1e34354804300de)))) (q (q (q (w 0x3744f5400f8e2a 0x2432680ee802b 0x4200ac011002a 0x2442b401b87be) (w 0x262a00dc4570036 0x82c53b828902aa 0x2c04940238422 0x20454a4007800e)) (q (w 0x3c336813d0456 0x1f9404b84eb05be 0xb2c151878d0e2a 0x64003819904f6) (w 0x13f406380230452 0x42758011002a 0x2e00284ff0042 0x1f5404d83c5010d))) (q (q (w 0xe1407c81130122 0xdc03082e30272 0x2c15c83df0126 0x1f9438a86a900de) (w 0x6c1dd80310e76 0x8c00c8015018e 0x8400084eb000a 0x2e29880970022)) (q (w 0x7fc1f8883f001d 0x1cec176800d0af6 0x1c54354806f0f1a 0x84c3db401b8032) (w 0x14dc00d819d0302 0x31c11480970776 0x42758011002a 0x107429880050042))))) (q (q (q (q (w 0x2a9c5258038804b 0xa8c165827b003e 0xdd4466847904d2 0x8c11482df0cf2) (w 0x13ac0088015018e 0x13fc00280210002 0x139c00fc0250a62 0x14c427e800b09b6)) (q (w 0x7a005c00509fe 0x9ac27f84fd09b6 0x1429881270016 0x7e04b80210002) (w 0xfcc23c899d0439 0x19e400f8297052a 0xb2c15182df0cda 0x14c4093800b04ce))) (q (q (w 0x8400080050046 0x4f40f68264803f 0x3c00680990b7e 0x1cec298812705da) (w 0x1aa4037878d0fca 0x1e3400d82210e2a 0xa8c457801f0fca 0x99c137826b0596)) (q (w 0x14c427e81270016 0x8c00c8015018e 0x8400084eb000a 0x2e04b84ff0022) (w 0x2924165827b000d 0x3e01184eb057a 0x1fc435b81550e45 0xb2c15c80068037)))) (q (q (q (w 0x2c10f827f08b2 0x14011800f0036 0x13ac0088015018e 0xe8a005c0210002) (w 0x3e4bc827f005a 0x1c22480030069 0x1413f8979001e 0x13ac0088015018e)) (q (w 0x22001c0210002 0x3d2003c01101ba 0x2600880070c9a 0x86c27382a7047d) (w 0x1e3400682ef04d6 0x1bc39d87e50e2a 0x3b2006c7150d52 0x193c1b186ad02aa))) (q (q (w 0x17d444d867112e2 0x5144ba85cd065e 0xe4c16c82e105ce 0x99c0038003043e) (w 0x2400c800b00b2 0x32004c0210002 0x31400c8813024e 0x1fac04b8003043e)) (q (w 0x400585310012 0x292a004c0150042 0x6041ca400d800e 0x11c12b87bf05b2) (w 0x1bc1018159031a 0x1f9439d80070236 0x20943f3878d0d52 0x13ac0048715001a)))))) (q (q (q (w 0x2c3f58001012e 0x3600c80030042 0x193c16f83b90b81 0x153423c81ab048e) (w 0x4c41785490a9e 0x16400280070006 0xaf400680190016 0x4004801b09d6)) (q (w 0xee43e240058042 0x1b8c42785b4801f 0xfcc1fa8593048e 0xe4c1b382d9046e) (w 0x17e430583b9071e 0x3c16f830d0c9e 0x153c2a6847909b2 0x11c0038003043e))) (q (q (w 0x2c02c86ab0d3e 0x46c00281550d2e 0xaf40068019012e 0x4004801b09d6) (w 0xb8445840038042 0x49400e83df10ae 0x1a5c34f80470006 0x6400281550d56)) (w 0x2400d800d00b2 0x13ac08d800b000e 0x4404b80210002 0x2e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h43 h55 h59 h95 h96 h97 h100 h108 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4159,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1189,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3704⟩,⟨Z322,Z1440,Z2761,Z3879⟩,⟨Z626,Z1852,Z3084,Z3960⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z2119 34),Z3403,(R Z4048 u91 91)⟩⟩,⟨⟨(R u65 Z126 65),Z1248,Z2597,Z3773⟩,⟨(R Z403 u80 80),(R Z1473 u31 31),Z2871,Z3904⟩,⟨(R u16 Z687 16),(R u34 Z1911 34),(R u63 Z3127 63),(R Z3979 u79 79)⟩,⟨(R u18 Z981 18),Z2285,Z3538,Z4083⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1316 82),Z2656,Z3808⟩,⟨(R u65 Z450 65),Z1546,Z2920,(R Z3922 u87 87)⟩,⟨(R u16 Z729 16),Z2011,Z3220,Z4006⟩,⟨Z1038,Z2332,Z3585,Z4113⟩⟩,⟨⟨Z281,(R (R Z1364 u31 31) u59 59),Z2700,Z3839⟩,⟨(R (R Z564 u79 79) u91 91),(R u100 Z1777 100),Z2971,Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),(R u100 Z2056 100),(R u63 Z3270 63),(R Z4028 u87 87)⟩,⟨(R u82 Z1108 82),(R (R Z2381 u102 102) u106 106),Z3637,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1222 96),Z2511,Z3738⟩,⟨(R (R Z350 u79 79) u87 87),Z1454,Z2768,Z3883⟩,⟨Z632,Z1867,(R Z3093 u59 59),(R (R Z3964 u79 79) u91 91)⟩,⟨Z926,Z2211,Z3463,(R (R Z4054 u43 43) u93 93)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1282 u91 91) u93 93),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨(R u1 Z417 1),Z1508,(R Z2880 u55 55),Z3909⟩,⟨Z705,Z1959,(R u63 Z3137 63),(R Z3984 u91 91)⟩,⟨(R u82 Z998 82),Z2300,Z3543,Z4095⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1325 82),(R Z2673 u36 36),Z3816⟩,⟨Z497,(R u96 Z1643 96),(R Z2935 u59 59),Z3928⟩,⟨(R Z750 u31 31),Z2020,(R (R Z3224 u125 125) u128 128),Z4011⟩,⟨Z1059,Z2341,Z3593,(R Z4118 u43 43)⟩⟩,⟨⟨Z300,Z1397,(R Z2724 u55 55),Z3849⟩,⟨Z599,(R u100 Z1781 100),Z2989,(R Z3945 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2070,Z3319,(R Z4032 u87 87)⟩,⟨(R u82 Z1120 82),(R u63 Z2396 63),Z3644,Z4136⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1226 96),(R (R Z2537 u97 97) u114 114),Z3756⟩,⟨Z382,Z1464,Z2783,Z3895⟩,⟨Z651,Z1877,(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R Z3970 u43 43) u79 79)⟩,⟨Z953,(R (R Z2220 u108 108) u123 123),Z3488,(R Z4059 u93 93)⟩⟩,⟨⟨Z184,(R u18 Z1290 18),(R (R Z2642 u119 119) u123 123),Z3794⟩,⟨(R u1 Z426 1),(R Z1521 u32 32),Z2898,Z3914⟩,⟨Z716,(R Z1984 u55 55),Z3177,Z3994⟩,⟨(R u82 Z1009 82),Z2320,Z3559,Z4104⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),(R u100 Z2681 100),Z3827⟩,⟨Z515,(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z3932⟩,⟨(R u16 Z782 16),(R u100 Z2042 100),(R u63 Z3232 63),(R (R Z4017 u87 87) u91 91)⟩,⟨(R u18 Z1081 18),Z2354,Z3601,(R Z4122 u43 43)⟩⟩,⟨⟨Z309,Z1404,(R (R Z2748 u119 119) u125 125),Z3860⟩,⟨(R (R Z614 u80 80) u108 108),Z1792,Z2995,Z3951⟩,⟨(R u18 Z890 18),(R Z2088 u43 43),Z3327,(R Z4038 u91 91)⟩,⟨Z1141,Z2446,Z3670,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1235,(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨Z398,(R Z1468 u31 31),(R (R Z2804 u102 102) u114 114),Z3899⟩,⟨(R (R Z670 u79 79) u93 93),Z1898,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z3975 u79 79)⟩,⟨Z970,Z2239,Z3496,(R Z4063 u93 93)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1303 18),(R (R Z2646 u119 119) u123 123),Z3801⟩,⟨(R u65 Z441 65),(R u96 Z1540 96),(R Z2908 u119 119),Z3918⟩,⟨(R Z721 u80 80),(R Z2006 u111 111),Z3198,Z3998⟩,⟨Z1021,(R (R Z2328 u111 111) u125 125),Z3575,Z4109⟩⟩,⟨⟨Z244,Z1344,Z2691,Z3832⟩,⟨(R Z534 u43 43),Z1746,Z2965,Z3937⟩,⟨(R u16 Z790 16),Z2046,(R u63 Z3265 63),(R (R Z4023 u43 43) u87 87)⟩,⟨(R u18 Z1094 18),Z2371,Z3620,Z4127⟩⟩,⟨⟨Z317,Z1436,Z2753,Z3873⟩,⟨Z618,(R u100 (R u98 Z1837 98) 100),(R (R Z3015 u106 106) u114 114),Z3956⟩,⟨(R u82 Z903 82),Z2109,Z3337,(R Z4044 u91 91)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2456,Z3686,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4160,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1192,(R (R (R Z2487 u80 80) u108 108) u128 128),Z3706⟩,⟨Z330,(R Z1444 u91 91),Z2762,Z3880⟩,⟨Z628,Z1854,Z3085,(R Z3961 u79 79)⟩,⟨Z917,(R u34 Z2125 34),Z3408,(R Z4049 u91 91)⟩⟩,⟨⟨(R u65 Z127 65),Z1251,Z2598,Z3774⟩,⟨(R Z404 u80 80),Z1500,Z2872,Z3906⟩,⟨Z702,(R u34 Z1917 34),(R u63 Z3128 63),(R Z3980 u79 79)⟩,⟨(R u18 Z983 18),Z2294,Z3539,Z4085⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),Z2665,Z3809⟩,⟨(R u65 Z452 65),(R u96 (R u95 Z1633 95) 96),Z2922,(R Z3923 u91 91)⟩,⟨Z735,Z2013,Z3221,Z4007⟩,⟨Z1043,Z2333,Z3586,(R Z4114 u43 43)⟩⟩,⟨⟨Z287,(R (R Z1366 u31 31) u59 59),Z2706,Z3841⟩,⟨(R u16 Z571 16),(R u100 Z1778 100),Z2972,Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),Z2057,(R u63 Z3272 63),(R Z4029 u87 87)⟩,⟨(R u82 Z1109 82),(R u63 Z2385 63),Z3639,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4164,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1223 96),Z2512,Z3739⟩,⟨(R (R Z351 u79 79) u87 87),Z1455,Z2778,Z3884⟩,⟨Z634,Z1868,(R Z3094 u59 59),(R (R Z3965 u79 79) u93 93)⟩,⟨Z934,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3464,(R Z4055 u93 93)⟩⟩,⟨⟨Z172,(R (R Z1283 u91 91) u93 93),(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨(R u1 Z421 1),Z1509,(R Z2881 u55 55),Z3910⟩,⟨Z707,(R Z1979 u55 55),(R u63 Z3138 63),(R Z3985 u93 93)⟩,⟨(R u82 Z1000 82),Z2302,Z3546,Z4097⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1328 82),Z2678,Z3817⟩,⟨(R (R Z509 u66 66) u106 106),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2938 u59 59),(R Z3929 u43 43)⟩,⟨(R u16 Z778 16),Z2021,(R (R Z3225 u125 125) u128 128),Z4012⟩,⟨(R (R Z1070 u87 87) u93 93),Z2342,Z3594,(R Z4119 u43 43)⟩⟩,⟨⟨Z303,Z1398,(R Z2726 u55 55),Z3854⟩,⟨Z605,Z1789,Z2990,Z3947⟩,⟨(R u82 (R u65 Z862 65) 82),Z2083,Z3323,(R Z4033 u87 87)⟩,⟨(R u82 Z1121 82),(R u63 Z2398 63),Z3651,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1227,(R (R Z2538 u97 97) u114 114),Z3758⟩,⟨Z389,Z1465,Z2788,Z3896⟩,⟨Z653,Z1892,(R (R Z3119 u123 123) u128 128),(R Z3971 u79 79)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3491,(R Z4060 u93 93)⟩⟩,⟨⟨(R u100 Z185 100),(R u18 Z1293 18),(R Z2643 u119 119),Z3795⟩,⟨Z429,(R Z1526 u32 32),Z2901,Z3915⟩,⟨Z717,Z1988,Z3194,(R Z3995 u43 43)⟩,⟨(R u82 Z1010 82),(R (R Z2323 u111 111) u125 125),Z3566,Z4105⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1334 82),Z2682,Z3829⟩,⟨Z518,(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z3934⟩,⟨(R u16 Z784 16),(R u100 Z2043 100),(R u63 Z3235 63),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u18 Z1083 18),Z2358,Z3602,(R Z4123 u43 43)⟩⟩,⟨⟨Z310,(R Z1420 u32 32),(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨(R Z615 u108 108),(R u100 (R u98 Z1826 98) 100),Z2998,Z3952⟩,⟨(R u18 (R Z900 u2 2) 18),Z2102,Z3328,(R (R Z4039 u43 43) u91 91)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u16 Z2448 16),Z3680,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1236,(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨(R Z400 u80 80),(R Z1469 u31 31),(R (R Z2805 u102 102) u114 114),(R Z3900 u87 87)⟩,⟨Z671,(R (R Z1900 u97 97) u102 102),(R (R Z3123 u108 108) u128 128),(R Z3976 u79 79)⟩,⟨(R u18 Z971 18),Z2242,Z3525,(R Z4064 u93 93)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1306 18),Z2647,Z3803⟩,⟨(R u65 Z443 65),(R u96 Z1541 96),(R (R Z2909 u119 119) u128 128),(R Z3919 u79 79)⟩,⟨(R Z723 u80 80),(R (R Z2008 u111 111) u119 119),Z3199,Z3999⟩,⟨Z1023,Z2329,Z3577,Z4110⟩⟩,⟨⟨Z247,Z1349,(R u100 Z2692 100),Z3833⟩,⟨Z542,Z1765,Z2966,Z3938⟩,⟨(R u16 Z792 16),Z2047,(R u63 Z3266 63),(R Z4024 u87 87)⟩,⟨Z1100,(R (R Z2376 u102 102) u106 106),Z3632,Z4128⟩⟩,⟨⟨Z318,(R u96 Z1437 96),Z2755,Z3874⟩,⟨Z621,(R u100 (R u98 Z1838 98) 100),(R (R Z3016 u106 106) u114 114),Z3957⟩,⟨(R u82 Z906 82),(R (R Z2112 u97 97) u106 106),Z3339,(R Z4045 u91 91)⟩,⟨Z1182,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3688,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1201,Z2488,Z3733⟩,⟨Z333,Z1452,Z2763,Z3881⟩,⟨Z630,Z1855,Z3087,(R Z3962 u79 79)⟩,⟨Z922,(R u34 Z2128 34),Z3428,(R Z4051 u93 93)⟩⟩,⟨⟨(R u65 Z128 65),Z1260,(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨(R Z405 u80 80),Z1506,Z2876,(R Z3907 u43 43)⟩,⟨Z703,(R u34 Z1922 34),(R u63 Z3135 63),(R Z3981 u87 87)⟩,⟨(R u18 Z985 18),Z2297,Z3540,Z4091⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1322 82),(R Z2670 u36 36),Z3810⟩,⟨Z459,(R u96 (R u95 Z1634 95) 96),(R Z2933 u59 59),(R Z3924 u93 93)⟩,⟨Z739,Z2014,Z3222,Z4008⟩,⟨Z1044,Z2337,Z3589,(R Z4115 u43 43)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R (R Z1367 u31 31) u59 59),(R Z2721 u55 55),Z3847⟩,⟨Z593,(R u100 Z1779 100),Z2977,(R Z3943 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2061 u102 102),Z3317,(R Z4030 u87 87)⟩,⟨(R u82 Z1113 82),(R u63 Z2390 63),Z3641,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1224,Z2513,Z3741⟩,⟨(R (R Z352 u79 79) u87 87),Z1456,Z2779,Z3885⟩,⟨Z637,Z1874,(R Z3096 u59 59),(R Z3967 u79 79)⟩,⟨Z935,(R (R Z2218 u108 108) u111 111),Z3465,(R Z4056 u93 93)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1287 u91 91) u93 93),Z2623,Z3792⟩,⟨(R u1 Z423 1),Z1510,(R Z2883 u55 55),Z3912⟩,⟨Z714,(R Z1982 u55 55),(R u63 Z3139 63),(R Z3986 u93 93)⟩,⟨(R u82 Z1007 82),Z2307,Z3547,Z4101⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),(R u100 Z2679 100),Z3823⟩,⟨(R (R Z510 u66 66) u106 106),(R u34 (R u1 Z1663 1) 34),Z2946,Z3930⟩,⟨(R u16 Z779 16),Z2025,(R (R Z3226 u125 125) u128 128),Z4014⟩,⟨Z1076,Z2343,Z3595,(R Z4120 u43 43)⟩⟩,⟨⟨Z307,Z1402,Z2732,Z3858⟩,⟨(R Z612 u80 80),Z1790,Z2991,Z3949⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2085 u43 43),Z3324,(R (R Z4034 u91 91) u93 93)⟩,⟨Z1130,(R u63 Z2402 63),Z3661,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1228 96),(R (R Z2539 u97 97) u114 114),Z3760⟩,⟨Z391,Z1466,Z2794,(R Z3897 u79 79)⟩,⟨(R (R Z667 u79 79) u93 93),Z1893,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z3972 u79 79)⟩,⟨(R (R Z965 u87 87) u91 91),(R (R Z2222 u111 111) u123 123),Z3493,(R Z4061 u93 93)⟩⟩,⟨⟨(R u100 Z187 100),(R u18 Z1297 18),(R Z2644 u123 123),Z3799⟩,⟨(R u65 Z434 65),(R u96 Z1538 96),(R (R Z2906 u119 119) u128 128),Z3916⟩,⟨(R Z718 u80 80),Z1997,Z3195,(R Z3996 u43 43)⟩,⟨(R u82 Z1011 82),(R (R Z2325 u111 111) u125 125),Z3572,Z4106⟩⟩,⟨⟨(R u65 Z238 65),Z1337,(R u100 Z2683 100),Z3830⟩,⟨Z524,(R u34 Z1723 34),(R (R Z2961 u123 123) u125 125),Z3935⟩,⟨(R u16 Z786 16),(R u100 Z2044 100),(R u63 Z3239 63),(R Z4020 u87 87)⟩,⟨(R u18 Z1087 18),Z2359,Z3603,Z4124⟩⟩,⟨⟨Z314,(R u96 Z1432 96),(R Z2751 u125 125),Z3866⟩,⟨(R (R Z616 u80 80) u108 108),(R u100 (R u98 Z1828 98) 100),Z3004,Z3953⟩,⟨(R u82 Z901 82),Z2103,Z3333,(R Z4040 u91 91)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u16 Z2450 16),Z3683,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1242,(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R Z401 u80 80),(R Z1470 u31 31),Z2859,(R Z3901 u91 91)⟩,⟨(R u16 Z674 16),(R (R Z1901 u97 97) u102 102),(R u63 Z3125 63),(R Z3977 u79 79)⟩,⟨(R u18 Z972 18),Z2276,Z3527,Z4079⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1308 18),Z2652,Z3805⟩,⟨(R u65 Z446 65),(R u96 Z1542 96),(R (R Z2910 u119 119) u128 128),Z3920⟩,⟨(R u16 Z725 16),(R (R Z2009 u111 111) u119 119),Z3200,Z4000⟩,⟨Z1025,Z2330,Z3578,Z4111⟩⟩,⟨⟨Z275,Z1355,(R u100 Z2693 100),Z3835⟩,⟨Z547,(R (R Z1768 u36 36) u43 43),Z2968,Z3939⟩,⟨(R u16 Z795 16),(R u100 Z2054 100),(R u63 Z3267 63),(R Z4025 u87 87)⟩,⟨(R u82 Z1103 82),(R (R Z2377 u102 102) u106 106),Z3633,Z4129⟩⟩,⟨⟨Z319,(R u96 Z1438 96),Z2756,Z3875⟩,⟨Z622,(R u100 (R u98 Z1841 98) 100),(R (R Z3017 u106 106) u114 114),Z3958⟩,⟨(R u82 Z907 82),(R (R Z2114 u97 97) u106 106),Z3341,(R Z4046 u91 91)⟩,⟨Z1186,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3697,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4162,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1208 u32 32),Z2499,Z3735⟩,⟨(R (R Z347 u79 79) u87 87),Z1453,Z2767,Z3882⟩,⟨Z631,Z1866,(R Z3092 u59 59),(R (R Z3963 u79 79) u87 87)⟩,⟨Z924,(R u34 Z2131 34),Z3462,(R Z4053 u93 93)⟩⟩,⟨⟨(R u65 Z129 65),Z1271,(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z406,Z1507,Z2879,Z3908⟩,⟨Z704,Z1958,(R u63 Z3136 63),(R Z3982 u87 87)⟩,⟨(R u82 Z997 82),Z2299,Z3542,Z4093⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),(R Z2671 u36 36),Z3813⟩,⟨Z486,(R u96 (R u95 Z1637 95) 96),(R Z2934 u59 59),Z3926⟩,⟨Z742,Z2019,Z3223,Z4010⟩,⟨Z1046,Z2339,Z3591,(R Z4116 u43 43)⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),Z1394,(R Z2722 u55 55),Z3848⟩,⟨Z594,(R u100 Z1780 100),Z2978,(R Z3944 u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3318,(R Z4031 u87 87)⟩,⟨(R u82 Z1115 82),(R u63 Z2392 63),Z3642,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4167,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u96 Z1225 96),Z2525,Z3745⟩,⟨Z380,Z1457,Z2781,Z3886⟩,⟨Z638,Z1875,Z3112,(R Z3969 u79 79)⟩,⟨Z937,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3467,(R Z4057 u93 93)⟩⟩,⟨⟨(R u100 Z176 100),Z1288,(R (R Z2641 u119 119) u123 123),Z3793⟩,⟨(R u1 Z424 1),Z1519,(R Z2884 u55 55),Z3913⟩,⟨Z715,(R Z1983 u55 55),(R u63 Z3140 63),Z3993⟩,⟨(R u82 Z1008 82),Z2309,Z3553,(R Z4103 u43 43)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1331 82),Z2680,Z3826⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),Z2947,Z3931⟩,⟨(R u16 Z781 16),Z2031,(R (R Z3227 u125 125) u128 128),Z4016⟩,⟨(R u18 Z1077 18),Z2345,Z3596,(R Z4121 u43 43)⟩⟩,⟨⟨Z308,Z1403,(R (R Z2747 u119 119) u125 125),Z3859⟩,⟨(R (R Z613 u80 80) u108 108),Z1791,Z2992,(R Z3950 u43 43)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2086 u43 43),Z3325,(R Z4036 u91 91)⟩,⟨Z1132,Z2435,Z3665,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1231 u87 87),(R u34 (R u18 Z2551 18) 34),Z3761⟩,⟨Z395,Z1467,(R (R Z2802 u102 102) u114 114),Z3898⟩,⟨(R (R Z668 u79 79) u93 93),Z1894,(R (R Z3121 u108 108) u123 123),(R Z3973 u79 79)⟩,⟨(R (R Z969 u87 87) u91 91),Z2235,Z3495,(R Z4062 u93 93)⟩⟩,⟨⟨Z194,(R u18 Z1299 18),(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨(R u65 Z437 65),(R u96 Z1539 96),(R (R Z2907 u119 119) u128 128),Z3917⟩,⟨(R Z720 u80 80),(R (R Z2005 u111 111) u119 119),Z3196,Z3997⟩,⟨(R u82 Z1012 82),(R (R Z2326 u111 111) u125 125),Z3574,Z4108⟩⟩,⟨⟨(R u65 Z239 65),Z1343,(R u100 Z2690 100),Z3831⟩,⟨Z529,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2964 u123 123) u125 125),Z3936⟩,⟨(R u16 Z788 16),Z2045,(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63),(R Z4022 u87 87)⟩,⟨(R u18 Z1089 18),Z2365,Z3613,Z4125⟩⟩,⟨⟨Z316,(R u96 Z1433 96),(R (R Z2752 u119 119) u125 125),Z3868⟩,⟨(R (R Z617 u80 80) u108 108),(R u100 (R u98 Z1829 98) 100),(R (R Z3012 u106 106) u114 114),Z3955⟩,⟨(R u82 Z902 82),Z2106,Z3335,(R Z4041 u91 91)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u16 Z2453 16),Z3684,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1247,Z2594,Z3771⟩,⟨Z402,(R Z1471 u31 31),Z2870,(R Z3902 u93 93)⟩,⟨(R u16 Z683 16),(R (R Z1903 u97 97) u102 102),(R u63 Z3126 63),(R Z3978 u79 79)⟩,⟨(R u18 Z974 18),Z2281,Z3536,(R Z4081 u43 43)⟩⟩,⟨⟨(R u1 Z211 1),Z1311,Z2654,Z3806⟩,⟨(R u65 Z447 65),Z1545,Z2912,Z3921⟩,⟨(R u16 Z726 16),(R (R Z2010 u111 111) u119 119),Z3201,Z4003⟩,⟨Z1037,Z2331,Z3579,Z4112⟩⟩,⟨⟨Z276,(R (R Z1363 u31 31) u59 59),(R Z2695 u114 114),Z3837⟩,⟨(R (R Z559 u79 79) u91 91),(R (R Z1770 u36 36) u43 43),Z2969,(R Z3940 u79 79)⟩,⟨Z830,(R u100 Z2055 100),(R u63 Z3269 63),(R Z4026 u87 87)⟩,⟨(R u82 Z1107 82),(R (R Z2380 u102 102) u106 106),Z3635,Z4130⟩⟩,⟨⟨Z320,(R u96 Z1439 96),Z2757,Z3876⟩,⟨Z624,(R (R u100 Z1850 100) u108 108),Z3071,Z3959⟩,⟨(R u82 Z910 82),(R (R Z2115 u97 97) u106 106),Z3390,(R Z4047 u91 91)⟩,⟨Z1188,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3703,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
