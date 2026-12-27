import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479627 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 58827831894059) (lf 136903762043033) (lf 86871082516496)) (node (lf 97316511015049) (lf 101167352037526) (lf 1908965) (lf 1335342)) (node (lf 6789122479188201341064) (lf 869298094524989600) (lf 139104933028053) (lf 123159664394326)) (node (lf 53330676293663) (lf 5302214671) (lf 3522875) (lf 53330676293663))) (node (node (lf 11208417415) (lf 26941189349415) (lf 14698569931) (lf 86871619387416)) (node (lf 12013723795) (lf 136902151184565) (lf 136904835915945) (lf 12214255662)) (node (lf 102814874558611) (lf 47834057990151) (lf 2072795) (lf 126458870415456)) (node (lf 106113677910169) (lf 1080987069898653896) (lf 3490127) (lf 106113677910169))) (node (node (lf 9597722763) (lf 106114751733905) (lf 123709890928797) (lf 136349643374616)) (node (lf 47830836387863) (lf 846779546229620890) (lf 132507057873069) (lf 119858981978166)) (node (lf 121508719730837) (lf 15638143177) (lf 3326211) (lf 131957099724906)) (node (lf 352291) (lf 14832836821) (lf 3162467) (lf 352291))) (node (node (lf 918828891648401546) (lf 16443154611) (lf 123709890961569) (lf 138548935098396)) (node (lf 118208171532435) (lf 139101174472861) (lf 1974385) (lf 131954281152576)) (node (lf 87421577519247) (lf 7315529805) (lf 3473695) (lf 87421577519247)) (node (lf 100616656707719) (lf 66526963769431) (lf 3375481) (lf 100616656707719)))) (node (node (node (lf 1204363) (lf 1053936882281627786) (lf 123709622395033) (lf 105562780467216)) (node (lf 6493974569610265067656) (lf 66524816023607) (lf 128108608643271) (lf 1335374)) (node (lf 7969822190145161576584) (lf 630857) (lf 1135041811574325428) (lf 128657222615126)) (node (lf 35736342732817) (lf 53331750412361) (lf 3440961) (lf 35736342732817))) (node (node (lf 40133852274697) (lf 3154468879) (lf 68725987057755) (lf 102264782405656)) (node (lf 14161436819) (lf 136901614182553) (lf 9150634525732254580904) (lf 639022)) (node (lf 102815008776331) (lf 127008023044231) (lf 1794235) (lf 138553498501216)) (node (lf 123708011454623) (lf 6107603027) (lf 3359067) (lf 123708011454623))) (node (node (lf 11476787339) (lf 1080961228892078224) (lf 139103053652125) (lf 10469359644)) (node (lf 30238650327047) (lf 68723570860077) (lf 9298240007368016167084) (lf 12482887738)) (node (lf 8117414157133615939724) (lf 1663051) (lf 3514795) (lf 138554572243056)) (node (lf 1466531) (lf 14832803989) (lf 3342697) (lf 1466531))) (node (node (lf 25840603766799) (lf 12685058197) (lf 123709823778976) (lf 105563719991326)) (node (lf 118209782145159) (lf 1441187618913452080) (lf 132506990543024) (lf 16107044931)) (node (lf 87971601760398) (lf 14832738507) (lf 3195173) (lf 87971601760398)) (node (lf 1035920284480454790) (lf 66526963769429) (lf 3539321) (lf 1035920284480454790)))) (node (node (node (lf 1543626759) (lf 11879686315) (lf 9150593986187708924056) (lf 123154966773776)) (node (lf 7674638256168252833928) (lf 106115288719541) (lf 127558852821158) (lf 15033720928)) (node (lf 50029859676187) (lf 1876169) (lf 1693419988130267192) (lf 123159932829786)) (node (lf 53328528744465) (lf 62128917192721) (lf 3195205) (lf 53328528744465))) (node (node (lf 900812294115631238) (lf 62126769446959) (lf 68725987057741) (lf 117657945423896)) (node (lf 117108525703317) (lf 9150449853405299277976) (lf 7181262891) (lf 827438)) (node (lf 8043618171440365453450) (lf 5973352521) (lf 1711436585663037500) (lf 16108003440)) (node (lf 106113677893777) (lf 118211795902611) (lf 3539291) (lf 106113677893777))) (node (node (lf 9887797121270329483274) (lf 100617462112403) (lf 9298154428528259072156) (lf 117658213859356)) (node (lf 118207768879251) (lf 106115557187765) (lf 925799) (lf 15369453626)) (node (lf 18144022454295) (lf 99740291179273090748661770) (lf 3522833) (lf 18144022454295)) (node (lf 1417379) (lf 1540278906820018198) (lf 3285391) (lf 1417379))) (node (node (lf 87420906365067) (lf 1396146674501828646) (lf 106993846205060452603936802) (lf 123155906297886)) (node (lf 1253401) (lf 106115557171377) (lf 203417436569682) (lf 827470)) (node (lf 18144022470673) (lf 14027432077) (lf 3408183) (lf 18144022470673)) (node (lf 15637749927) (lf 123709622509781) (lf 3391869) (lf 15637749927)))) (node (node (node (lf 13355786375) (lf 12684992653) (lf 1558296054712582170) (lf 131951059927056)) (node (lf 10134659219) (lf 136902151184567) (lf 136905372803303) (lf 16107044899)) (node (lf 87421711769747) (lf 125358554317000) (lf 136905574121656) (lf 131956025983066)) (node (lf 88521357631633) (lf 132506252353737) (lf 3342663) (lf 88521357631633))) (node (node (lf 2885787659) (lf 62126769446929) (lf 123709890977949) (lf 15369175064)) (node (lf 17044108140563) (lf 1414162721943142426) (lf 1941613) (lf 16107044910)) (node (lf 85837127663781805736280076) (lf 13490512009) (lf 3162371) (lf 128658296356966)) (node (lf 123705863905425) (lf 7852433429) (lf 3440993) (lf 123705863905425))) (node (node (lf 112710479093899) (lf 4094107701) (lf 1585320401323098192) (lf 126454307012636)) (node (lf 100615582834823) (lf 106115557138589) (lf 876591) (lf 136351925076026)) (node (lf 1288047087694594070) (lf 128656552321162) (lf 3522845) (lf 1288047087694594070)) (node (lf 1482925) (lf 118761685926038) (lf 3424627) (lf 1482925))) (node (node (lf 1187857) (lf 100617327796375) (lf 860261) (lf 131951999451166)) (node (lf 119307817394327) (lf 106115490054320) (lf 2007157) (lf 16107044942)) (node (lf 35736342749209) (lf 8707854109071898132620) (lf 3359035) (lf 35736342749209)) (node (lf 12416524425) (lf 136904298930391) (lf 3539325) (lf 12416524425))))) (node (node (node (node (lf 1138823) (lf 90068884478223274941366282) (lf 136904298930389) (lf 10939924496)) (node (lf 114908697059465) (lf 100617260679318) (lf 1941733) (lf 12483584058)) (node (lf 7969714099905612644488) (lf 581699) (lf 139104933028021) (lf 14362124374)) (node (lf 18143888220177) (lf 12322785372643846045710) (lf 3350935) (lf 18143888220177))) (node (node (lf 13355901063) (lf 3288719403) (lf 14698569883) (lf 10200834072)) (node (lf 14161207443) (lf 106115288604825) (lf 136905372803273) (lf 12482723886)) (node (lf 102814874558603) (lf 98531217785703672605851654) (lf 2072763) (lf 128657893703776)) (node (lf 123705863954585) (lf 1008921229187940496) (lf 3359063) (lf 123705863954585))) (node (node (lf 10403029131) (lf 132504104607913) (lf 139103322218701) (lf 138548666662936)) (node (lf 47832447000599) (lf 1548349) (lf 139104396091597) (lf 123157516910646)) (node (lf 6936696433977169445004) (lf 14564270217) (lf 3350935) (lf 136355146301546)) (node (lf 811043) (lf 16443449557) (lf 3309923) (lf 811043))) (node (node (lf 1171471) (lf 12685090997) (lf 123709622460577) (lf 10940039198)) (node (lf 100615985488007) (lf 139100905906333) (lf 7584194609) (lf 138551351017536)) (node (lf 720663361889681550) (lf 5436448781) (lf 3490079) (lf 720663361889681550)) (node (lf 127005875314855) (lf 53332287348761) (lf 3408249) (lf 127005875314855)))) (node (node (node (lf 1335435) (lf 7315234859) (lf 136904298930329) (lf 9664315408)) (node (lf 7674566190327676371080) (lf 66524279136297) (lf 128108608643239) (lf 14362001443)) (node (lf 7969822190145161560200) (lf 11953940565911115726914) (lf 2039929) (lf 131955757547606)) (node (lf 53328528777233) (lf 62128917192783) (lf 3522881) (lf 53328528777233))) (node (node (lf 84122371432583) (lf 3154436111) (lf 53332555816989) (lf 105563317338136)) (node (lf 10182981059645553156114) (lf 7084382990303170461848) (lf 1925227) (lf 14362001454)) (node (lf 120407194820747) (lf 117661167575174) (lf 138554170359994) (lf 15436914790)) (node (lf 88521223381137) (lf 6107619411) (lf 3391835) (lf 88521223381137))) (node (node (lf 13624270987) (lf 1466419) (lf 9298167940976811344076) (lf 102265050841116)) (node (lf 47830836371463) (lf 68723570860061) (lf 9298226494919463764140) (lf 117660227125306)) (node (lf 8117414155484147122316) (lf 50033081294923) (lf 3547567) (lf 138555109113976)) (node (lf 1859747) (lf 1761367) (lf 3244397) (lf 1859747))) (node (node (lf 43432789811215) (lf 16443220149) (lf 123709555343520) (lf 10603839518)) (node (lf 6715326495144419672198) (lf 1441187618913452064) (lf 132506722107568) (lf 14362001486)) (node (lf 87421510402190) (lf 13758980237) (lf 3326245) (lf 87421510402190)) (node (lf 7046897705) (lf 66526963769417) (lf 3187075) (lf 7046897705)))) (node (node (node (lf 4764917767) (lf 12685025453) (lf 1794139) (lf 15369109520)) (node (lf 1543675923) (lf 136901614297269) (lf 127008761233574) (lf 1876131)) (node (lf 50031738724379) (lf 1745101) (lf 1693419988130136120) (lf 15369715802)) (node (lf 53330676293657) (lf 132506252353741) (lf 3227973) (lf 53330676293657))) (node (node (lf 900812294652502150) (lf 62125695688721) (lf 68725987057693) (lf 119856968712216)) (node (lf 954862087250813074) (lf 1414163272303001642) (lf 15906726115) (lf 1876014)) (node (lf 8043618172539877081226) (lf 14027399367) (lf 1711436585662906428) (lf 16643981413)) (node (lf 123705863938193) (lf 120410953375891) (lf 3318163) (lf 123705863938193))) (node (node (lf 86321394720907) (lf 102816485367955) (lf 1843297) (lf 119857237147676)) (node (lf 87421443301511) (lf 106115557187757) (lf 925775) (lf 126456320278586)) (node (lf 18144022454287) (lf 120410282221707) (lf 3277077) (lf 18144022454287)) (node (lf 1482915) (lf 119311441649815) (lf 3482023) (lf 1482915))) (node (node (lf 87420906365063) (lf 1396146674501828630) (lf 126459139874978) (lf 15369224222)) (node (lf 48932092846103) (lf 106115557171361) (lf 203417436569650) (lf 1876046)) (node (lf 35736342749213) (lf 15906611405) (lf 3424567) (lf 35736342749213)) (node (lf 12416589993) (lf 136903762043093) (lf 3416479) (lf 12416589993)))) (node (node (node (lf 10134610055) (lf 15906349229) (lf 1558295504352788506) (lf 136349106503696)) (node (lf 10403094675) (lf 136901614297257) (lf 132506789404873) (lf 16107462768)) (node (lf 87421711769739) (lf 1630279) (lf 136905573990584) (lf 136354072559706)) (node (lf 106113677910173) (lf 123709085524113) (lf 3342667) (lf 106113677910173))) (node (node (lf 2885804043) (lf 106114751766673) (lf 121510733455517) (lf 126454038577176)) (node (lf 47830433718291) (lf 12685107379) (lf 110016382146554406048989228) (lf 16643981358)) (node (lf 103914386186389) (lf 14564335817) (lf 3187075) (lf 131956831289446)) (node (lf 123708011454617) (lf 14564368595) (lf 3490145) (lf 123708011454617))) (node (node (lf 95118293082253) (lf 12416622771) (lf 1585320401323098144) (lf 128653330300956)) (node (lf 118207768879239) (lf 139101174472885) (lf 843855) (lf 12885540928)) (node (lf 1288047087694594062) (lf 1679437) (lf 3359007) (lf 1288047087694594062)) (node (lf 1876141) (lf 118761685827734) (lf 3506547) (lf 1876141))) (node (node (lf 82209907429036952849072140) (lf 828762948696850582) (lf 893029) (lf 136350046027806)) (node (lf 101715094446217) (lf 106115490054304) (lf 8389599349) (lf 16643981390)) (node (lf 53328528793625) (lf 5436465227) (lf 3391803) (lf 53328528793625)) (node (lf 15637881001) (lf 123709622509721) (lf 3383707) (lf 15637881001))))) (node (node (node (node (lf 1204359) (lf 129204227498123) (lf 123709622493337) (lf 9664053264)) (node (lf 97316510998665) (lf 1515577) (lf 2007269) (lf 12886237248)) (node (lf 7969822190145161576596) (lf 614467) (lf 136905641074869) (lf 15369683030)) (node (lf 35736342732825) (lf 1712209) (lf 3375425) (lf 35736342732825))) (node (node (lf 13356032135) (lf 3288719375) (lf 990912328639266970) (lf 10939990040)) (node (lf 12013756563) (lf 136902151184553) (lf 136905372803241) (lf 12885426222)) (node (lf 102815008776339) (lf 127008023060679) (lf 1925339) (lf 131956428636256)) (node (lf 106113677910161) (lf 1080978823225868432) (lf 3408215) (lf 106113677910161))) (node (node (lf 13624254603) (lf 132504104607889) (lf 123709890863261) (lf 86871887822876)) (node (lf 30238650327059) (lf 35738222026781) (lf 139104396091565) (lf 131953610063926)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 3416479) (lf 138554169589866)) (node (lf 1368227) (lf 14564368533) (lf 3342691) (lf 1368227))) (node (node (lf 43431850270731) (lf 12416622741) (lf 123709823844560) (lf 10603577374)) (node (lf 118208171532423) (lf 9298010295745849426076) (lf 132506990739664) (lf 639043)) (node (lf 87971601793174) (lf 7315496973) (lf 3522847) (lf 87971601793174)) (node (lf 127005875298439) (lf 66526426882121) (lf 3424633) (lf 127005875298439)))) (node (node (node (lf 1335443) (lf 7315365933) (lf 8265118743802991411352) (lf 117657408552976)) (node (lf 7674638256168252850316) (lf 66524279136281) (lf 128108608413863) (lf 14362632278)) (node (lf 1269787) (lf 1679561) (lf 66528305946681) (lf 136353804124246)) (node (lf 53330676293661) (lf 53331750412305) (lf 3547567) (lf 53330676293661))) (node (node (lf 110511187370119) (lf 1450033) (lf 68725718605853) (lf 10201096216)) (node (lf 86321931657363) (lf 9150449853405433594024) (lf 7315742763) (lf 14630469678)) (node (lf 8043618172539944263826) (lf 126457260597382) (lf 2072701) (lf 15705350250)) (node (lf 106113677893785) (lf 6107586579) (lf 3440987) (lf 106113677893785))) (node (node (lf 11476885643) (lf 3959873587) (lf 9298167940976811344028) (lf 105563585773596)) (node (lf 47832447049751) (lf 68723839311925) (lf 9298240007367613317292) (lf 119859250413626)) (node (lf 8117414157133615890572) (lf 58829979639883) (lf 3383707) (lf 8117414157133615890572)) (node (lf 10773348927599370633250) (lf 1540279456911474758) (lf 3309933) (lf 10773348927599370633250))) (node (node (lf 43433863553039) (lf 9002857885867424759956) (lf 1013430876934635680) (lf 117658348077086)) (node (lf 7895918115861830975622) (lf 1441187618913386528) (lf 1085497268139327664) (lf 14630469710)) (node (lf 1318945) (lf 14832771277) (lf 3326251) (lf 1318945)) (node (lf 11879653543) (lf 66526963769369) (lf 3219847) (lf 11879653543)))) (node (node (node (lf 9597689991) (lf 11879686285) (lf 1558296054712647754) (lf 126453501706256)) (node (lf 1812127763) (lf 106115288719529) (lf 1908841) (lf 15436374118)) (node (lf 50029859659787) (lf 1876173) (lf 1693419987324829752) (lf 126458467762266)) (node (lf 53330676293649) (lf 123709085556881) (lf 3293509) (lf 53330676293649))) (node (node (lf 1006739467) (lf 35737416605713) (lf 123709890978005) (lf 123155503644696)) (node (lf 954862087519248530) (lf 1414163272303001626) (lf 15772442827) (lf 15435874350)) (node (lf 1286173) (lf 14564270279) (lf 1711436585126035516) (lf 16644874360)) (node (lf 123708011454621) (lf 119860996235410) (lf 3375457) (lf 123708011454621))) (node (node (lf 95117487743115) (lf 837768498751226002) (lf 53332555800609) (lf 123155772080156)) (node (lf 100615985504407) (lf 106115557187741) (lf 925743) (lf 128655343566906)) (node (lf 17044242358287) (lf 129206375243915) (lf 3522841) (lf 17044242358287)) (node (lf 1417385) (lf 118761685926086) (lf 3359091) (lf 1417385))) (node (node (lf 79174434898054) (lf 1396146124410372118) (lf 128658163130530) (lf 126454441230366)) (node (lf 84628054144109948558278664) (lf 106115288670369) (lf 203417436438578) (lf 15435874382)) (node (lf 53328528793629) (lf 14832738445) (lf 3506487) (lf 53328528793629)) (node (lf 11879653513) (lf 119311441764505) (lf 3441021) (lf 11879653513)))) (node (node (node (lf 11208351879) (lf 15906218125) (lf 14832853203) (lf 138548129792016)) (node (lf 12013707411) (lf 136901614297241) (lf 132506789404841) (lf 16644333688)) (node (lf 102815008792731) (lf 47834058006599) (lf 136904768684216) (lf 138553095848026)) (node (lf 123705863954589) (lf 132505178546321) (lf 3359055) (lf 123705863954589))) (node (node (lf 5033287691) (lf 132504104607917) (lf 121510733389981) (lf 128653061865496)) (node (lf 17044108140551) (lf 12685107355) (lf 139104396091627) (lf 16912449582)) (node (lf 121506572230805) (lf 15638077641) (lf 3227907) (lf 136354877866086)) (node (lf 123708011454609) (lf 14832804051) (lf 3514795) (lf 123708011454609))) (node (node (lf 112710479126669) (lf 12685058227) (lf 1585320401323032608) (lf 131951865233436)) (node (lf 118209782161559) (lf 106115557073053) (lf 843823) (lf 123158187999296)) (node (lf 1288047087694561294) (lf 5436448843) (lf 3408159) (lf 1288047087694561294)) (node (lf 1026919682631073954) (lf 118211594469526) (lf 3539315) (lf 1026919682631073954))) (node (node (lf 82209907429036952849072136) (lf 101167352135846) (lf 958565) (lf 138549069316126)) (node (lf 119309428007061) (lf 106115489988768) (lf 8389566549) (lf 16912449614)) (node (lf 35736342749201) (lf 5436465223) (lf 3440955) (lf 35736342749201)) (node (lf 15637749897) (lf 136903762043081) (lf 83572547584016) (lf 15637749897))))) (node (node (node (node (lf 1335431) (lf 837764100167843978) (lf 136904298930377) (lf 102264245534736)) (node (lf 114910844690577) (lf 66524279136309) (lf 1892455) (lf 639011)) (node (lf 7969822186296669536392) (lf 811075) (lf 1135043461982748884) (lf 126458199326806)) (node (lf 53328528777241) (lf 53331750412365) (lf 3408193) (lf 53328528777241))) (node (node (lf 13745036271623) (lf 3154468903) (lf 1810525) (lf 10200924184)) (node (lf 14161240211) (lf 136902151184537) (lf 8855486620552901755048) (lf 548910)) (node (lf 120407194820755) (lf 118210990497927) (lf 1925307) (lf 136354475212896)) (node (lf 123705863954577) (lf 1728595) (lf 3424599) (lf 123705863954577))) (node (node (lf 10403045515) (lf 864788446778294416) (lf 139103053717661) (lf 10940022812)) (node (lf 47830836371475) (lf 68723839311931) (lf 132507057627309) (lf 138550679928886)) (node (lf 8117414157133615939732) (lf 8560262142083443769480) (lf 3449251) (lf 136355548954736)) (node (lf 1400995) (lf 16443482325) (lf 3211625) (lf 1400995))) (node (node (lf 43431850270727) (lf 16443187381) (lf 123709823844512) (lf 102265185058846)) (node (lf 118209782210711) (lf 1581121) (lf 132506990739632) (lf 14362001475)) (node (lf 87971601793166) (lf 14027432139) (lf 3178789) (lf 87971601793166)) (node (lf 819747502366670982) (lf 66526426882073) (lf 3449251) (lf 819747502366670982)))) (node (node (node (lf 89070240874630) (lf 7315234829) (lf 9150562459341049888920) (lf 119856431841296)) (node (lf 7674638256168252850312) (lf 66524816023577) (lf 127558852821190) (lf 14631067738)) (node (lf 32437673631771) (lf 1745097) (lf 1693419988130267224) (lf 138552827412566)) (node (lf 35736342700049) (lf 62127843434513) (lf 3178821) (lf 35736342700049))) (node (node (lf 92919001391241) (lf 35737416622097) (lf 68725987057749) (lf 10201186328)) (node (lf 99516339658901) (lf 9150418326558640242840) (lf 59930565173323) (lf 15033172014)) (node (lf 8043618172539944263818) (lf 4899528713) (lf 1711436585663037532) (lf 16107044965)) (node (lf 123705863938201) (lf 120410953392339) (lf 3490139) (lf 123705863938201))) (node (node (lf 13624369291) (lf 102816619602099) (lf 9298167940976811278492) (lf 10469621788)) (node (lf 87421443301523) (lf 68723839311901) (lf 925803) (lf 123157785346106)) (node (lf 1302559) (lf 50033081278475) (lf 3244301) (lf 1302559)) (node (lf 1384611) (lf 1540279456911474710) (lf 3342701) (lf 1384611))) (node (node (lf 43433863667727) (lf 1499191) (lf 1859683) (lf 119857371365406)) (node (lf 7896026202252887867526) (lf 1441187618644951072) (lf 7852417075) (lf 15033172046)) (node (lf 18144022470681) (lf 15906513101) (lf 3359031) (lf 18144022470681)) (node (lf 12416524455) (lf 66526426767385) (lf 3375485) (lf 12416524455)))) (node (node (node (lf 11208302727) (lf 15906250925) (lf 1558296054712647706) (lf 128652524994576)) (node (lf 3422773267) (lf 106115288719513) (lf 108807456308923179341512744) (lf 15704809578)) (node (lf 50031738740763) (lf 1876181) (lf 136905574121688) (lf 128657491050586)) (node (lf 88521357631641) (lf 132505178579089) (lf 3342661) (lf 88521357631641))) (node (node (lf 1812045835) (lf 35737416572945) (lf 123709890977997) (lf 10201374744)) (node (lf 1237015) (lf 1414163272302936090) (lf 1062978719843958954) (lf 15704342574)) (node (lf 85837127663781805736280084) (lf 15638012103) (lf 139104664527037) (lf 16913309820)) (node (lf 106113677861009) (lf 1744981) (lf 3408225) (lf 106113677861009))) (node (node (lf 112709673787531) (lf 837769598262853778) (lf 53332287299617) (lf 15369207836)) (node (lf 118208171548823) (lf 139101174472891) (lf 876623) (lf 131953878499386)) (node (lf 10551681742394114621454) (lf 119860459298954) (lf 3490077) (lf 10551681742394114621454)) (node (lf 1482921) (lf 972895731106496662) (lf 3391859) (lf 1482921))) (node (node (lf 86871016292486) (lf 101717107957911) (lf 827491) (lf 128653464518686)) (node (lf 101715094462613) (lf 869298094524989600) (lf 203416228479026) (lf 15704342606)) (node (lf 18144022437905) (lf 15906480269) (lf 3522871) (lf 18144022437905)) (node (lf 15637815465) (lf 123709622509769) (lf 3506557) (lf 15637815465)))) (node (node (node (lf 13355835527) (lf 8707709976289488486540) (lf 121510733439131) (lf 85772107743256)) (node (lf 10403111059) (lf 106115288703129) (lf 136904835915977) (lf 16912769148)) (node (lf 120407194837147) (lf 56630687948871) (lf 2072811) (lf 15369764960)) (node (lf 88521357598865) (lf 132506252353681) (lf 3457359) (lf 88521357598865))) (node (node (lf 5033385995) (lf 132503030833297) (lf 139103322218709) (lf 131951596797976)) (node (lf 30238650343447) (lf 12550824091) (lf 132507057873101) (lf 12214452278)) (node (lf 121506572181645) (lf 14027399305) (lf 3260675) (lf 138553901154406)) (node (lf 8264866511433774596240) (lf 14295916693) (lf 3539297) (lf 8264866511433774596240))) (node (node (lf 112711552966797) (lf 12148170901) (lf 1585320401054597152) (lf 136349911810076)) (node (lf 100615985488019) (lf 139101174472877) (lf 647215) (lf 15369502784)) (node (lf 1288046537603203086) (lf 7315497035) (lf 3440927) (lf 1288046537603203086)) (node (lf 30239724216359) (lf 1777753) (lf 3252619) (lf 30239724216359))) (node (node (lf 114908697059469) (lf 101167352135830) (lf 1876195) (lf 376867)) (node (lf 119309428007049) (lf 106115221553312) (lf 8389566517) (lf 119861129461846)) (node (lf 53328528793617) (lf 5302214727) (lf 3506491) (lf 53328528793617)) (node (lf 1400875) (lf 119311441666201) (lf 85771570872336) (lf 1400875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ce11982390d49 0x8cc30282310c11 0x8ce26986f48463 0x1cea11cc33b0631) (w 0x137435c42338466 0x156a119c23309a2 0xfb431d44d18bf6 0x1d362fd85848e77)) (q (w 0x162a3a7c11702b1 0x1cec390458b8a96 0x179c2f2473b8e7a 0x1b3a3a8c5890e7b) (w 0xffc18c4753822e 0x1d5e2f385b88eab 0x13442da47598bca 0x17823aec15d0eb7))) (q (q (w 0x17ec2bc475f8bf6 0x1d7e3af856e8af3 0x15923b0c3670471 0x10ac32e45658a96) (w 0x3343a747638e32 0x1d9e06d83da8ecb 0x18423b4c11702b5 0x9c23b5c18102fa)) (q (w 0x1234254476d8512 0xb1c1744337866e 0x13ac1b784e68edf 0xccc19d83da8ee3) (w 0x1dd62bc85848ee7 0x1b723bbc1a902d1 0x13923bcc1ad035e 0x100428e477b897a)))) (q (q (q (w 0x1dfe14f81dc8efb 0x1e062f885f30b6d 0x5a23c1c0d702c9 0x1e0c355478581ae) (w 0x15342f747878cca 0x16ee2de85ba8a9b 0xbfa2cfc5d30b3d 0xe6423545d38486)) (q (w 0x16862de85a08f13 0x156a2b9c5470ae5 0x17cc2c3454d8a9a 0x1e2e176855b8be2) (w 0x15ea3c6c5fb0b51 0x1e3e2ae857b8be6 0x17ba347c68f001d 0x1a7c00747918f1a))) (q (q (w 0x1a16342800e8f27 0x3a348c691001d 0x84c17246838d06 0x110c21f83188f2b) (w 0x1dfe151877e8887 0x4b23aac3f50ea9 0x3a096c12f0012 0x15ba097c3190d26)) (q (w 0x1d44289456f8bf6 0x1e5e2f385a68d27 0x17ec2d147998abe 0x157a3cec5e10f37) (w 0x354080479f8ae6 0x93413a47a1852e 0x1e963cd85b48f47 0x158a3d3c5f30be1))))) (q (q (q (q (w 0x1d342d145498a92 0x1c1434681dc8ac7 0x1a362c7830a8b47 0x1a7e39b869f03b9) (w 0x1c1633c84d30cd5 0x1d3637084d30db5 0x150e0e685430ad5 0xa0a2b5c0cf02c9)) (q (w 0xad23d4c1c50392 0x49c0b247ab849a 0x16762fd859c8f5b 0x1ae23d7c5f30b55) (w 0xbf23d8c6b50932 0x1ed616f87b3847a 0x9a41e481410169 0x42423381418132))) (q (q (w 0x4ec05a47b78216 0x5941e282690136 0xbec06a87a10f6e 0x1ada3d0c2970376) (w 0x1ee635487b789ae 0x1eee33584d70ced 0x1ef632482cf0d79 0x1a943dfc4df0db5)) (q (w 0x1f0e340800e8f83 0x2d23d4c7a9001d 0x4f604d83c9027a 0x1c1e37584db0e0d) (w 0x2d2344c689001d 0xec41ec425f84be 0x7a23e3c3f50f8b 0xcf425441e9838a)))) (q (q (q (w 0x14623e4c4e909ce 0x13aa3e5c481090a 0x1ae23e6c33b0682 0x1ada3a0c74109b2) (w 0x133e3a084d5099e 0x1d0635583e10d75 0x1abc3e7c4d90e45 0x1ca421687108fa3)) (q (w 0xdbc26647d38caa 0x80415b47d58906 0x76415742018596 0x179c2ec47d783aa) (w 0x17522bec57d0bb3 0x65c0b245d58bf6 0x14ca3ecc0d70bcf 0x15142f887db89f6))) (q (q (w 0x91e0f982468a8b 0x17c6299855b05d5 0x5923eec55b0a65 0x7ec1a347df8232) (w 0x1f8613182e4868f 0x179429985470be9 0x394070800e8a8f 0x132e24184ca8bcb)) (q (w 0x14e23f1c7a70bc5 0xfb428947e58bd6 0x1fa627d867a8fcf 0x4022ebc5f30bad) (w 0xd0c01847eb8102 0x1fa63f4867c8fdb 0x14e629d85390001 0x9ca29dc1270d21)))))) (q (q (q (q (q (w 0x1dd415b47ef849a 0x1fc617282f88eeb 0xa2435247f38486 0x152c2c047f58d42) (w 0x160614687e68a97 0x11ce0e5847f08e5 0xe8a3f3c5790bdd 0x1fde27384e9067a)) (q (w 0x59a3fcc7590a29 0x13923fdc04d0092 0x12e427247fd8936 0x20060d481648fff) (w 0xcb2401c4fb0df9 0x20161ee83d9066a 0xc62403c4370631 0x7dc25448098782))) (q (q (w 0xc62254c4e509d2 0x11a2405c3f107ee 0x101c18c480d833a 0x203e1de8318880f) (w 0x145c28e82670a11 0x204e21a88069023 0x13ec40ac3e70a25 0x20661de83b4902f)) (q (w 0xbf2312c625001d 0x22a40dc2ff04c6 0x1c404682410066 0x43f2858e903b) (w 0xef423347e58616 0x73c007481f87b2 0x20861cc8318839f 0x208e28b84851021)))) (q (q (q (w 0x119a412c07102cd 0x1dda413c46b06da 0x119a3bbc167013e 0x59a414c4690676) (w 0x113a415c071034e 0x1d9a226c44d0626 0x1d6c22d444f8eaa 0x1d9e06081588eb7)) (q (w 0x11a2416c5f30ab9 0x1f92417c1bd072a 0xada418c34b069e 0x20ce08787670f1e) (w 0xbaa41ac3f907b1 0x1a4c1754837859e 0x119c0d983a48d27 0x20e6189830f08ca))) (q (q (w 0xca41dc24309cd 0x660fc80190672 0xbea41ec49909d5 0x20b42d5483f835a) (w 0x10242028318905b 0x8b424a84ea9083 0xa3c17785151087 0x101e2018406908b)) (q (w 0x1062410c3931041 0x12da423c34d0222 0xcec3b0831906de 0x212629283b48ec3) (w 0x187a425c10f02b1 0xca426c5fd02e2 0x213e048808d002a 0x176a428c4290831))))) (q (q (q (q (w 0x214e2d784f10b7a 0x166a0fcc1f90061 0x41a885410b06 0x9ce3cf827286a3) (w 0x1d5c22d459b82b2 0x1e640ae45a78b4e 0xe2422f4757879e 0x215612082fe8f3f)) (q (w 0x4022cbc5970615 0x37431348578056 0x216e2ad853490b3 0xbfa42ec2c70d45) (w 0x16342bb477f8efe 0x217e16586488aef 0x8e1ea802307b1 0xad2430c2850a21))) (q (q (w 0xa1417f48638596 0x7ee0fd82fe90cb 0xf52433c24305f1 0x7a2196c023065a) (w 0x21a613e827f0042 0x163a435c0cd02b1 0x163e18585c10bd6 0x181431382450efd)) (q (w 0x6040bf817b0d4a 0x1dfe359868102da 0x1472436c797079d 0x21be250849103de) (w 0xcaa2c9c5930615 0xcae2478491004a 0x126428b4871892a 0x21d63de86a490e7)))) (q (q (q (w 0x106243bc1f1094d 0x16541854879822e 0x21ee0d488268b2b 0x3a196c3f90659) (w 0x17940b4811900e6 0x199432486050236 0x6040c681950f0e 0x17961e5868102da)) (q (w 0x5fc35282450c09 0x16f42d746818302 0x1fd414788588b5f 0xb0c17c47f58d4a) (w 0x11a41e0846a90b3 0x21fe3f3853290fb 0x5a2440c49909c9 0x1992441c165008e))) (q (q (w 0x6f4302488582d6 0x56c3de806b0d4a 0x17cc2f7855d0a66 0x105c2d485ab0bf6) (w 0x5b435e86490222 0x16ae035815a8b53 0x97a2f9c2990a35 0x72412a425f813a)) (q (w 0x79e0e281e684ab 0x1422283c4850a0d 0x72c23a4509890a 0x81e0e3820688eb) (w 0x95a104c1c70411 0x120419b42578392 0x129e24084a6866f 0x1322266c4830999))))))) (q (q (q (q (q (q (w 0x70410144c98906 0x80e23c84968383 0xc8a23dc47b0975 0x70c23843038606) (w 0xc8e06887c68387 0xd42238c4411071 0xc144184351860a 0x125e2a08000860b)) (q (w 0x225dc53d0001 0x159c0e640018a7e 0x7362b481cc8a7b 0x155a185c5910615) (w 0x16342a8453f8b7a 0x15462c685548a83 0x17022aac58d0ab1 0x17b40e645578bd6))) (q (q (w 0xc2e2f6830a839b 0x164a25dc5df0975 0x174400045598bbe 0x159e2d985948003) (w 0x125a2b4c5830ad9 0x71400744978b06 0x74e0e9800e838b 0x3a0e5c1cb001d)) (q (w 0x72400741c7838e 0x7460e8800e8393 0x3a2b6c663001d 0x1a6c00745838d2a) (w 0x1646323800e8b1b 0x3a2c9c69d001d 0x180c00745958d2e 0x1e00381dc801f)))) (q (q (q (w 0x772005c00b03b9 0xc1c0e1400d801a 0x11fc23a41c388ee 0xc1e0f8833683bb) (w 0x1a8219bc16f1065 0x218a23ac6a50532 0x39c35044778226 0x2c00381c88b67)) (q (w 0x199408b87668b7b 0x5b40d7819d0c4e 0x174614788368b83 0x14ca2efc37309d1) (w 0x17ae213844510be 0xf3a2f6c82d02b5 0x132a2fdc5130f3a 0x180e27284eb042e))) (q (q (w 0xbf22d9c5b30cc9 0x10b4423464785ba 0x1a5642d82ec8cc7 0x2ca34bc46f10e1) (w 0x5140a4809904d2 0x125c2e2409982ca 0xe540d984688d37 0x1d4428a469d888a)) (q (w 0x1394116849505de 0x1c3e1479d89d2 0x8f43e1c00b001a 0xbec17e82a3053e) (w 0x1409847c78d66 0x192408887669063 0x5b40dd81b50c4e 0x12e411686948ecf))))) (q (q (q (q (w 0x1a5624c84e509d6 0x20ce2af83e710d9 0x9f241cc28510b1 0xeb4182484783da) (w 0x216e20b841910b3 0x217e35a84db0d51 0x17ea3c8c791082d 0x134c35440c38186)) (q (w 0x21cc42f45fb8d72 0xa8415287c290bf 0x1e4429948638d66 0x133a3c8c2cb0226) (w 0x12bc297486d8a4e 0x12be3d3841509e2 0x21c635185270f71 0x109c35583ab0f22))) (q (q (w 0x10d435684410c92 0x10fc35e86bb09f6 0x16ca443c6b30632 0x11dc1c0824d02be) (w 0x15942a5878d0832 0x44c29985f90bde 0x2dc27d86a30596 0x222629387b68b67)) (q (w 0x221c1ec86a90b66 0x19241de83c1084e 0x1aec21a86ad0882 0x1acc18c843f0d7a) (w 0x9341748474910f 0x17bc29a847709c6 0x16c43c6858b0a96 0x1a8c1658113082e)))) (q (q (q (w 0x1ae443683ab050a 0x217c32486bd084e 0x1ab4220843f0d56 0xf1c443851b086a) (w 0xba635983190782 0x14cc23b84ef082d 0x17ec439832c887f 0xf1c44383bd05d2)) (q (w 0xba635983190782 0x3041e7856305dd 0x189c33283e7051e 0x6bc0ce82310d4a) (w 0xcb60b681b3036a 0x11d61e7879902ad 0x10b4167878b0a65 0x174431344e389f6))) (q (q (w 0x8c42fc81b90b16 0x10b416784e30a66 0x8c60b684fb0d4a 0xeac3b380c11065) (w 0x6ec31381a90cca 0x30e14680c289df 0x10b416785470a25 0x5dc3ab42cf89f6)) (q (w 0x143a2a3c3e70182 0x11d22b1c4f10d2e 0x1814060806b0222 0x6a40de86490cca) (w 0xc1223ac16d036a 0xdfc1e880cb018e 0x157c3d787970836 0x1ac088815b0aba)))))) (q (q (q (q (q (w 0x6bc30286650c92 0xf9431381b90346 0x5b433f86b107ce 0x106c1bf83cc818f) (w 0x15742af87af0f2e 0x1924035811102b6 0x68c0d786050cca 0x31e063816d0372)) (q (w 0x1e6c33280c1079d 0x11ec2b385cc8197 0x136c35a43e5841a 0x171e2e382028b9b) (w 0x8d411b82cd039a 0x178417782eb0a22 0x1a6c0e141cd8b0a 0x13c405e80b9022a))) (q (q (w 0x13442ea815d02b6 0x1ac26d84d7039a 0x1f7208ac4fb051e 0x19243de8837085a) (w 0x13ec08a8665033a 0x19fc35386b10a5a 0x5a208ac28f02da 0x1ac2a341cd80e6)) (q (w 0x211211bc665046b 0x157c268873d0b0a 0xbbe0d18784859b 0x11d22a3c2310c91) (w 0x11d60dd862707ce 0x1af42e8c51f0f6d 0x181234dc2cf0d2f 0x19240d9819d046e)))) (q (q (q (w 0x189c1f3828f0d36 0xeac23a86a5018e 0x1af421685b2818f 0x1adc11bc51f0a4e) (w 0x15842cf8383069a 0x1994035811102ae 0x6d40d486050c92 0xd3605b816d037a)) (q (w 0x147c293885d0d79 0x135c2c286b705d6 0x21c223ac15909a2 0x5b43328475022e) (w 0x8dc3db44758d52 0x1fd423a819d0c92 0xc6c05b834d0d4a 0x31c35583d507b2))) (q (q (w 0x147c26740c78d52 0x13bc11886bd069b 0x1ae41d5832d0c92 0xe1406384668463) (w 0x10b435e40c788ca 0x1adc3d7851f082e 0x4440ad84d70aba 0x1814324866500d6)) (q (w 0x5b40de81b50352 0x1aec06383a708ce 0x1acc18c83b705d2 0x11c42a3432d8d52) (w 0x12e425b44758d72 0x14c40ff834908de 0x1e9c15b841b09e2 0x15742bd87af0bae))))) (q (q (q (q (w 0x11d41cf86050b56 0x1a8c27d8117058e 0x5b428f85270d7a 0x1edc33286a50d52) (w 0x45434b43498d52 0xa3c270869b07de 0x19243138605074a 0xd240ce81a3034e)) (q (w 0x119c354832d0d4a 0x1aec06383a708ca 0x1acc18c83b705d2 0x4561af8350818f) (w 0xcb635685250f71 0x10b43c840c7818e 0x147c27d86bc8693 0x1ad41afc6b70ac6))) (q (q (w 0x175c2f084db09ae 0xfbe35485a50f36 0x176439e84d706bd 0x594086841b0b5a) (w 0x2ec35a8665060a 0xc7c18e80b70182 0x1ac41e683cf0642 0x1aa435583ab0cfe)) (q (w 0xf7c35d83b707de 0x1aac1d584050c4e 0x1acc18c80c707e2 0xbec10982488177) (w 0x2ec196431d85fe 0x17840ce80ca8177 0x13ec16785130c92 0x106a065c28f0756)))) (q (q (q (w 0x15e43c682b70962 0xb1408982eb0b0a 0x8c416685c10c92 0x147c29186b70d46) (w 0x1a9414780cb0d7a 0x32e0b683ab09de 0x12b42ae87a70a61 0x304087833702b2)) (q (w 0x6a432486650596 0x1a4a118c16d036a 0x8c4352828f058e 0x1adc35186bd09f6) (w 0x1ab429285290a42 0x2ec0b684630196 0xfc420286ab0c4e 0x1acc18c80c707be))) (q (q (w 0x134c35c40bb8d76 0x8f416982fc818f 0x8c626084e68197 0x16aa166c86305ea) (w 0x19240ce8665022e 0x13443d38533085a 0xb1c17585850b0e 0x147414282cd0d4a)) (q (w 0x5b4439849909f2 0x1aa429386a30b9a 0x17ec1cf860508ce 0xc6420182e908ca) (w 0x1aa43db80bb0d66 0x10fa05dc6a90d2e 0x1eda166c42d0226 0x2ec19642cf8a4a)))))))) (q (q (q (q (q (q (q (w 0xba61c980c68177 0x189a18fc8270175 0x6cc0d78605046a 0x13ec21685a8846b) (w 0x143a190c6490a5a 0x1cf40ab851101e6 0x4442d885ad0aca 0xf62079c06b0cc6)) (q (w 0x3cc1d386b7046e 0x189c35586050642 0x6ec27781bd0cca 0x8b427186a510f6) (w 0x13942748649092a 0xe4c2328373088a 0x5b427d84d30d72 0x1aa405d831f0d2e))) (q (q (w 0x1052079c6bb0d5a 0x26c059415790a6 0xf7211bc14d0292 0x1254272431f803e) (w 0xc862d6873d0a1e 0x17aa174c2e908d1 0x1254351850f0fc6 0x1ae435b84e50a4e)) (q (w 0xdcc1b684d309ae 0x1aa405d82e909f6 0x1aa434b83df0d76 0x1acc3e142e981e6) (w 0xf341be8458865b 0x16b43d787970b6e 0x11643d283cc866f 0xcdc20a837b06fe)))) (q (q (q (w 0x35c1ec43378756 0x111c224831886bf 0x8fe11f832c86fb 0xed21dbc6970d51) (w 0x28e1ed83d50146 0x139c180849510c1 0xc060c086810d4a 0xb0c2f287c70d49)) (q (w 0x83423d43ef8a66 0x216a21fc52f0a66 0x123a223c15b0022 0x1ffa23ac3250936) (w 0x11ee287852f092a 0x1992258c51f0d79 0x13c41d3835f0efe 0xc6c0a9838289df))) (q (q (w 0xe9c1af83d50cca 0x159c1a58851082a 0x1ac427781c30b86 0x54e2d785a10d4e) (w 0x130429785ef0baa 0x192218dc6b70972 0x5d418086a505ba 0x163c0e143018302)) (q (w 0xe9c20a84f10696 0x54c180866506be 0x17bc2fa85d50e7a 0xc6c2d786a70d62) (w 0x54e27d83ef09f6 0x13ec0a985f707dd 0x4341d3841682a7 0xc06332878706be))))) (q (q (q (q (w 0xc6e08b84470e9d 0xc6e18d85270d45 0x1e3433f86b10602 0x11742df85b50aca) (w 0x136c26b86b702a6 0x15943c6831a82a7 0x199421f85f90bde 0x70c0ab83a706be)) (q (w 0x15642b385cb0b86 0x1ac422b837b070e 0x135c35b867f0d4e 0x21d20abc4db07be) (w 0x1992180c1970342 0x1e9c29983010636 0x16d42db85650f1a 0x54c0b6845d0b7e))) (q (q (w 0x1a5c29684fb02ae 0x134c35c867f0d62 0xfac1ef84d70d6e 0x189c3a083e907c2) (w 0xbf20a9c6bb07da 0xc2c2e34157848a 0x143c28983a903d6 0x17d43c6873d082a)) (q (w 0xea420a43018bde 0x12e42e583210ab2 0xe1c180852f087e 0x136c1c2837b0712) (w 0x10fa180c4fb09ae 0x17242e782030612 0x8340f582590a86 0x14bc299850f0a26)))) (q (q (q (w 0x16dc2dc87a70e7a 0xedc27d830108b2 0x1aec33f86a70d62 0x135c26d84d30d72) (w 0x70c279415382a6 0x54c214869683d7 0x80e16786ac82a7 0xb64005415382a6)) (q (w 0xc0612282fe84b3 0x1e0422d430b8362 0x97c083431b8a66 0xc8619483da820f) (w 0x19921a5c0a504fd 0x11a211ac19d046a 0xcd424743b79042 0x2084272846b0966))) (q (q (w 0x134c35a86b90936 0x8d4174830f09b6 0x14ac1d583490c92 0x1acc27d82cf0d5a) (w 0x1af40a986af0d76 0x8d644486a30d56 0xbec08481410215 0xedc1f884668283)) (q (w 0xe641c980ba87ab 0x12fc3ce439988ca 0x189c26b828f0d6e 0xf7c231880b07f6) (w 0x1acc1ea839902da 0x1aec0a986af046a 0xc3c19980a287df 0x1a941f780c6888f)))))) (q (q (q (q (q (w 0xba41fb878887df 0xc3c19280a285d3 0x118407985cd08af 0x54c357823505d2) (w 0xfbe16783ef018e 0x118e186849b0c05 0x2ec07984370731 0x1e9c39e847a81e7)) (q (w 0x4442d5855d0abe 0x199416786ad085a 0x6d40d486050c92 0x1acc1ea882f02da) (w 0xe4c35d86bd09f6 0xfbc07983df0176 0x11960a986af046a 0x119421b846105d1))) (q (q (w 0x1abc11a80bb01e6 0xb3c22840f382a6 0xfdc1cc8789036a 0x8d4079830d061e) (w 0x31c0a986af07de 0x10ec18c40f38ba2 0x13e428c4153887a 0x1e9c1758533050a)) (q (w 0x11742df85b70b16 0xc8211ac695070a 0x126411a42cf81ca 0xba614c82f8846b) (w 0x1244247802503cd 0xa0412d825483cf 0xe660f2825b8506 0xff41ed43ef81c6)))) (q (q (q (w 0x8fc1d14325864a 0x8fe27384e503e6 0xc6221dc4a30631 0x81a230c3fd07e6) (w 0x3a4190404d809a 0x123c19a832a88cb 0x13be15382fe88f7 0x21cc288c3c71021)) (q (w 0xdb411c452d8932 0x128c40842398782 0x12fc27244a3861e 0xbae16382ea8a87) (w 0x14622a3c2c705d9 0x20422acc5030526 0xcb22b0c30f067a 0x141411f82a90982))) (q (q (w 0x21cc25188110a3a 0x134c35a86b90932 0x2042154c6b309b6 0x1ad435c83130932) (w 0x1acc26d84d30552 0xcdc1f1862701e6 0x1abc10186bd0852 0x158e13585088553)) (q (w 0x12cc260886f0659 0x14742828313047e 0x1acc24c88731022 0xaa43558457018e) (w 0x1734101841301e6 0x12642e6423f8a3e 0x128c05d83131022 0xaa6079823f0d66))))) (q (q (q (q (w 0x2ee18783130175 0x1ec2154c2a9018d 0x104e07984db09a6 0x104c06388210ef5) (w 0x1acc11f80bb0552 0x2ac07a423f8f6e 0x1a8c27f80b70226 0x149c21f802902d6)) (q (w 0x19942e785970aa6 0x19403584970002 0x1a9c358806300ce 0x11841ad84d30cfe) (w 0x189c0c886b70d66 0xf7c19b86ab0802 0x8fc07982030852 0xdc3f24001821a))) (q (q (w 0xe0c03d8027065e 0xea41d6800100fa 0x1a9c3588851082a 0x1acc230835b0cfe) (w 0x1aac20086270322 0x15442a080f3066e 0x16d43c6859d0b7e 0x10a422c85b70f4e)) (q (w 0x611f83df0406 0x221201bc3a910b1 0x81c3518049022e 0x1d8429383d30422) (w 0x12608686b3091e 0x13dc27e80970609 0x122031c03709e2 0xdc20b806308de)))) (q (q (q (w 0xe0403e80270052 0x15043c685d50002 0x18142df85b50322 0xe141cb822d08b2) (w 0x1adc25f84e509ce 0x126433f86b109ae 0x1acc23084d30d72 0x1aac200862707e6)) (q (w 0x80c21483df066e 0x1edc258823f01e6 0x150a000c5cd0d5e 0x2ec06380279042) (w 0x3cc00086b3080e 0x63db8413047e 0x118a014c2c70469 0x16c04440378676))) (q (q (w 0x18e16982f88093 0xc0a032c2cb0599 0x125c1a885990612 0x105c009803f012a) (w 0xeac1e783cd082a 0xfe3ac845a8027 0x59a033c29905f5 0x127441d404f809e)) (q (w 0x1e6c3c6801280d7 0x105a009c45b0b6a 0x1494267407b8bda 0x256040803080fb) (w 0xed204bc3bb0769 0xeac1e740ab87e6 0x3041d587568177 0x3ce06f8164818f))))))) (q (q (q (q (q (q (w 0x1aa207ac3b507ad 0xdcc27240018002 0x126424742038632 0x8fe152851c846b) (w 0x146c17d83c70ac5 0xb3625b852a8553 0x116c181c5450b6d 0xc261e18508860b)) (q (w 0x62c18d432f8a32 0x3540b4431b8866 0xd6e1b5806086a3 0x1afa1c0c113082d) (w 0x1afa1c1c6a109be 0x1dd42a343ad89a6 0x110418c43cd858e 0x137c35043cf888a))) (q (q (w 0x1056165831a8827 0xcde21483370d7d 0x144a1d6c3ad0d89 0x12b4298428f851e) (w 0x11661e08806887f 0x9e2018027080d 0x904237c2a305fd 0xb6414f82fa892f)) (q (w 0x128e11d8646893b 0x532256c2d905f5 0x213a258c1490136 0x7f604881fd068a) (w 0x5140a3821900c1 0x135e088815a868b 0x145a26dc18b0c89 0x25c1ed44f18a22)))) (q (q (q (w 0x13de05081c8812f 0x1a3a27ec0e10f59 0x9c227fc0e501c2 0x4ac29d4511849a) (w 0x150607081648a77 0x150e31880e10c49 0x9fa2a2c12b02cd 0x7a40eb81ef04aa)) (q (w 0x25c1ee41ef84b6 0x154612684f4812f 0x12da2a9c7cb0e69 0x8f4031447388e6) (w 0x12ec2a780508ac7 0x7bc00e825a80a3 0x7400f84928977 0x159e20883d88a9f))) (q (q (w 0x3be001800901dd 0x13da147c3e7051d 0x13de140827d01c6 0x1fc2248c4990921) (w 0x7a40eb81d503da 0x7b613f827d01c6 0x18022c3c11b02cd 0x182a036c06d00de)) (q (w 0x1b6036866b00d2 0x1b74334817f0c11 0x19ac087864e8b1f 0x1c34145998d92) (w 0x176a2cec6d10016 0xc0c22e459f8b76 0x1676006859c8607 0x15b220fc41f1031))))) (q (q (q (q (w 0x3433980070016 0xdbc26545a18ce6 0x144a1b7c4e709d6 0xeac1a4403f807e) (w 0x67e0cf81cc8997 0xa0a016c02d0205 0xe4437c45a9814a 0x10ac3304391871a)) (q (w 0x49434845ab8852 0x5a22d6c6cf0252 0xfb430f45b18346 0xfb431945b38cbe) (w 0x109429545c18e36 0x4642a0435986b2 0x49609285408b87 0x1ea22a0c0e70f51))) (q (q (w 0x171e073807100e6 0x5aa226c44d06f1 0x7c04b45c980ea 0xc4c1da85668b97) (w 0x10cc38e4567861a 0x18722d5c5ab0ca6 0x149c10445cd89f6 0x169e2d380ba8413)) (q (w 0x11422e7c2d105f5 0x1f4a2e8c30d061e 0x174441445d98b56 0x17ae15282fe8bcb) (w 0x17b61ca839b0631 0x146428d834110ed 0xc3c43b851c8bef 0x17ee2fb85090786)))) (q (q (q (w 0xe8a301c4cb0cdd 0x208423146278626 0x12642734463861e 0x19ac26f86648c8f) (w 0x199626f866a8c93 0xc62339c29b0a39 0xf9c061467f873a 0x18e14c80628187)) (q (w 0x18a2340c29904f9 0x1f22341c6d907ce 0x1472349c1db0436 0xf842a946958532) (w 0xf9c31a46978e3e 0xf8c393469b87c2 0x18c234dc69b0c82 0x3ca318c70107da))) (q (q (w 0xe922d4c0df0b52 0x712350c30f0626 0x1c32351c1270256 0x1092318c69b0c62) (w 0x7121a9c43706a6 0x28412a46a58016 0xc2356c28104fa 0xb642d046b1867e)) (q (w 0x21043c446b385ba 0xaec13e46b5861a 0xce401842bb8d5a 0xce61ed8109004a) (w 0x1dac30081950ce1 0x1ae6405846a8d6f 0x107a22cc3f708b1 0x1141ad441f814e)))))) (q (q (q (q (q (w 0xd6e35b858e808b 0x125a24ec1ad0939 0x342de458f836e 0x67e069819e8b7b) (w 0xfba223c33b088d 0x1f2c2fb43ef800a 0x694001881c8bef 0x1ca40ba86608d6f)) (q (w 0x1676368859c8d7b 0x20c218fc01b063d 0xe3430e46c58006 0xa4417c46d18dfa) (w 0x1d5e1b383568e83 0x7a218dc4fb0635 0xaec3acc255000a 0x120c273476184ba))) (q (q (w 0x97413f44838902 0x1dae08c80f28ecf 0x3ca3bac1870c99 0xc6a1a5c0df0696) (w 0x3540b2431b8596 0x1dfe0f186ac8ef7 0x7ae29e855703d5 0x146229ec19b0959)) (q (w 0xe3c377455784d6 0x98413f438f8c22 0xb2c3ed47818a32 0x2c00685928f0f) (w 0x1c023c5c735000e 0x1c3a3c8c7110176 0x8f4031479d89f6 0xcbe197869480c7)))) (q (q (q (w 0x2404f82090581 0x1e9606e827e8413 0x1cda3d6c4451015 0x1e4a39bc73509f6) (w 0x2c006859309f6 0x72a2c9c737000e 0x11fc003800b001a 0x1cde12785bc88ff)) (q (w 0x2c3c9c00d0389 0x1ede27d87488f63 0x9fa283c3c30a0d 0x8601081e10e6e) (w 0x20220f0c0470ad9 0x15b61ec83dd066a 0xa023dcc3e70175 0x147200ec01d0036))) (q (q (w 0x3b219ec33d0676 0x782076c3f90816 0x78c39b41e18036 0xcba1fcc27f0502) (w 0xc2428e440b894a 0xa9425087bd8a32 0x119c0fa81408943 0x150a0a0c1bb05fe)) (q (w 0x18921e5c3cb01ca 0x1c31c800b001a 0x1c2ca45438c72 0x18e6396800d0016) (w 0x1cb60068007038d 0x3400580070d11 0x136439c47c38de6 0x1f1e000873989ba))))) (q (q (q (q (w 0x1da43e9c10f0ca5 0x147c3e347dd82b6 0x18e23e3c5190932 0x12640f347f189b2) (w 0xcb428f87f08feb 0x219c3e385030fff 0x1ffa281c2f9047a 0x1f1e28182db05be)) (q (w 0x129428185371075 0x1f1c25285190f8e 0x14de08b87d28a07 0x131431c84d910c5) (w 0x140c15282a1097a 0x1f1e26e8582897b 0x1c3e9c4dd0e55 0x140c15282a10f8e))) (q (q (w 0x1ffc3e9800a8fff 0x1ffe28182a1054a 0xa943ff87d30019 0xa643fa85030542) (w 0x140c15082a508fe 0x140c15282a1065a 0x140e4078022865b 0x1ce231dc4dd0c75)) (q (w 0x147c27387d38932 0x425e832d047a 0x340038690865b 0x61c2fe44bd8016) (w 0x10c03047f58316 0x1912030c14d028e 0x1b2a3ffc113022e 0x201e31486670182)))) (q (q (q (w 0x20260bb817b0c21 0x12f2407c00b001d 0x1c2c144bd8e3e 0x160e395800b001a) (w 0x1cae26f84d90ded 0x206600088118a3e 0x240ec4d90e85 0x69417e48318e56)) (q (w 0x20de26f86ee9067 0xeac2a846af8d5e 0xcfc04180308aa3 0x121424085168107) (w 0x211611d82fc8903 0x45c429c06902b5 0x216e0d4816690b3 0x165a42ec4fb0a61))) (q (q (w 0x1e7a217c431085e 0x4642b5479f87d6 0x13ce2cf84f28ad7 0x14622cfc11b1049) (w 0x43c32848258932 0x119c22085ec90bf 0x1a74420886188d6 0x219e29286fe90c7)) (q (w 0x702436c2dd0b45 0xb6443641c18ad2 0x21b63c7815e8ad3 0xa8429e4871856e) (w 0x4419887e490eb 0xd8c01a83b90126 0x56422d845d0a66 0x17bc09c813702b6))))))))) (q (q (q (q (q (q (q (q (w 0x15e429f85490b76 0x43c21982b50afe 0x5c3f640118596 0x98c13481050202) (w 0xd62158380802f 0x24e1db840308cd 0x119c23484050bd9 0xcc60d0846e826f)) (q (w 0x1aac1b1c4df0dd5 0xa2c0ef82708773 0x9c63af87ee83bf 0x14ca145c2a105f5) (w 0x135438544038852 0x14fe203878888df 0x11a42358445080d 0x43405b88008d57))) (q (q (w 0x1d7e22184668e17 0x13a427584c70875 0x131e1cb867e8877 0x17ea33fc4d90e11) (w 0x13aa2fbc5f704c2 0x9f21cec49b073a 0x4da24dc25d04c6 0x208435541378372)) (q (w 0x5c13d46ab8882 0x216200bc25d03ae 0x14213dc4290eb6 0x2f41b28039041e) (w 0x4e415b85350172 0x15542a587a71096 0xb2c2df85b70aca 0x12644344039821e)))) (q (q (q (w 0x13ec33040518532 0x2f626f86fc8173 0x10a426c84dd0025 0x83e1d584f48273) (w 0x18121b2c4df0001 0x193a27ac60b09be 0x1816000855589be 0x23f2c0bd0001)) (q (w 0x9cc435487789b2 0x84c3234273819a 0xe2c30c487b8436 0x21c5c3910c16) (w 0x137437a439189aa 0x221e000888589be 0x1bb2444c4d30e49 0x116c22f8429071a))) (q (q (w 0xf041a0840c9117 0x169a1a0c51b0a32 0x135437c488d8852 0x18fa448c4df111f) (w 0x137c317489389aa 0x1a1c09c86ec912b 0x137c37e81398dca 0x2c39648978002)) (q (w 0x226626a865c8e5b 0x226e2af87970175 0x1a2213ec1c504f9 0x10a4307489d89be) (w 0xdb41d1489f8c3a 0x9d411382b89143 0xadc11182ec84eb 0x1574268857b0b0a))))) (q (q (q (q (w 0x229626f86c89147 0x15f63d5857d0aa1 0x193a453c8a50001 0x1c82454c6ed0226) (w 0x1e9c032472189ba 0xf32456c78d1157 0x228c3b482250452 0x143a112c2c7022e)) (q (w 0x14721e6c47d08f2 0xd841f244798932 0x21a21b0c52f0a66 0x3440743e58e6e) (w 0x223c000447d800e 0x9f60e4827c8e6f 0x1da60c681950bfd 0x2407c2390289))) (q (q (w 0x342c8488f9122 0x1632451c00b000e 0x22be0058007001a 0x1f6a458c18d0c9d) (w 0x1c5a459c5790bde 0x193245ac7450852 0x130c44048b782ea 0x86e10d84e68987)) (q (w 0x192a108c2110e59 0x43c0ad48b982ea 0x1df6153877c9177 0x22f633588590c15) (w 0x194c03781750fb9 0x19be36686ed0cde 0x22fe0ba817f0bfd 0x802460c1b705f9)))) (q (q (q (w 0x1d2c32f867b021e 0x135c33748c38db2 0x1af635e867c8cdf 0x41e06e81070f49) (w 0x23160eb81d90491 0x1802180c1b70601 0x199a26dc8bf09b6 0x192a463c6c900de)) (q (w 0x1f763ee866f8cde 0x1f0a444c8890ddd 0x5c432a48c989be 0x217e42f86ca9197) (w 0x9d2466c2dd0fe1 0x15742af857b0ae6 0x163626a858c84eb 0x1c92467c2d31089))) (q (q (w 0x5fc13d48d189aa 0x7de0fb832e84f7 0x22aa469c23d05f1 0x135c2ae857b0f5e) (w 0x18aa455c06902e2 0x188246ac18102f6 0x1a3a46bc1810326 0x2366006800b000e)) (q (w 0x236e0bd81750c3d 0x236c31081870c89 0x237e03480c691bb 0x1bea398c731115d) (w 0x2362457c62f07da 0xfb436c47138e26 0x186c1f685fc91b3 0x116c22e88af071a)))))) (q (q (q (q (q (w 0x20ce11d8832871b 0x1fd430f81910bfd 0x238621486fc8feb 0xfb632183ed0e95) (w 0x19be33388c70cdd 0x1b4246cc8d90c51 0x238e22f845b0852 0x23961c6842907d9)) (q (w 0x239e11d82450e61 0x2242472c8e511c5 0x8f446448e9848a 0x1834429866c91d7) (w 0x23b60d882fe90a7 0x7de14a81d703ed 0x17da477c5f70501 0x64431048f187f2))) (q (q (w 0x5ec2fe48f382fe 0x174a479c8f30c02 0x225c38348f5852a 0x18bc0c3864e8e0f) (w 0x18fc0c3865c912f 0x1c343ce8532830f 0x1d6c3a748f78e1e 0x1494395475b8852)) (q (w 0x154e2a985bc91f3 0x23ee0d8823b05ed 0x1d1626c85250e89 0x23f616e82d90e25) (w 0x1d6e364875b0dd9 0x1d6a47fc1b102ad 0x23e4480c0bd09be 0x148406083e302f6)))) (q (q (q (w 0x2ec3cc874e9207 0x137c36486ed120b 0x3041f1817b1206 0x169a483c5291207) (w 0x13642938717116a 0x1d2444687188e2f 0x241c38b488d89aa 0x240c06083e302f6)) (q (w 0x19421f1c9030a46 0x8f400882f905ba 0x1a2c37387030d96 0x201238bc5a30e1e) (w 0x201614083dd004a 0x5740ac806f0b31 0xbe412081be916b 0x7540eb82e505f6))) (q (q (w 0x14641fe84a69207 0x52a1fec2990be6 0x85616e82f9042a 0x238c368888b0c1d) (w 0x129e26885b508be 0x227c38e85c11115 0x1d74368c38d11ca 0x22bc3ad475d80da)) (q (w 0xb7447d475b8dfa 0x8f410d82f89117 0xf6c2468770913f 0x11d411e84110632) (w 0x23b4481477183b6 0x6c425148e38482 0x183401c86510947 0x18c4214827b08b6))))) (q (q (q (q (w 0x1a2c37386cb0b46 0x3c422986ff0e1e 0xd0c1ed403982f6 0x181a00cc0330032) (w 0x564034860f022e 0xf7c480434382ba 0x1d02303c4990d2a 0xc7412481bf05b2)) (q (w 0x181c448424983b2 0xa64434852502f6 0x219a303c0b70e56 0x19440d8860d04f6) (w 0x1b9c38186cb0022 0x1132307c70f0d16 0x92402b80870362 0x74c23084b50966))) (q (q (w 0xa643e58493104a 0x572226c5250be6 0xff4122806d094e 0x3a41e98525089a) (w 0xf7c05b84530c1e 0x124c39c40e98be6 0x3a40ee867f07a6 0x98417480670be6)) (q (w 0x28413c825504ba 0x5ec07886070496 0x1942d940e987c6 0x9e646c83ed0b82) (w 0x137c3ad43ed88b6 0x5ec05b80e90a4a 0xb0c20140e981e2 0x55c34f87130b26)))) (q (q (q (w 0xfb21fec1b10946 0x1e9c2da83fd0bb2 0x1574268857b0f5e 0x1d743ad806f02ba) (w 0xfb60bd80f108a6 0x1d0a12cc2dd04b1 0x3a439543fd9186 0x113626e873a81d3)) (q (w 0x9743b08499065d 0x2ac40244938532 0x17cc41283df0c1e 0x8f42de826104a2) (w 0x149424982e900ce 0xa6413f824b0f96 0xd041e385088157 0x274054821507ba))) (q (q (w 0x154c12a848d014a 0xc7412481bf065e 0x9fc3e585f70a16 0xf7204ec2990502) (w 0xf7c30783f31092 0x1e0403385f3091a 0xa0412e826104a2 0x6fe14c827f0496)) (q (w 0x1c0c36580110ca1 0xf74387868b0dce 0x954246888b0152 0x2740df832f0aa6) (w 0x142c22980ab0bee 0x9fc12582810f96 0x1e0419740ab8532 0x21c1bc41bf8532))))))) (q (q (q (q (q (q (w 0x97426482e900ce 0x9543d4805703b2 0x2a4210841d08c2 0xa6413f83dd07b6) (w 0x794246867f0a56 0x6fc3e985f7013a 0x1f2c13f82810156 0x1bb2043c4530532)) (q (w 0x137c04ec6c9117a 0x2ae36885bf0aca 0xf8c043817b01e2 0x149407480f102f6) (w 0x2a418383dc842b 0x16f412a8717113e 0x91417c848304ba 0x5ec1f18087042a))) (q (q (w 0x9fc125828101e2 0xae210ac72b01d2 0x152c3ee866f02aa 0x12dc2df81ff0aca) (w 0xfb41ab845f0946 0x139c1c283a30912 0x8f426087c909d2 0x104418b83130b7a)) (q (w 0xf741ec833507be 0xa0c00480a90496 0x149401c845304b6 0x3a404382150522) (w 0x5561f180f102f6 0x122c044804b096d 0x130410f84e705e6 0x120c0058055040a)))) (q (q (q (w 0xec41ee4055848a 0x139c1cb83070632 0x71400684c109d2 0x7941ce801900aa) (w 0x6612284830522 0x7a43e484c1000d 0x2ac12284830032 0x21c292803902aa)) (q (w 0x3c40bd83e301d2 0xd6201cc2150522 0xcd420883c10626 0x29405483dd07b2) (w 0x15612d82830012 0x186a01cc0390e55 0x1b643a5871b04f6 0xe601c8890810f))) (q (q (w 0x2ae12d81e50f51 0x1cfa074c1d70efd 0x16dc3d384dd10ba 0x149425c845f010e) (w 0x13ac1b7883b070a 0x5ec35681f1065e 0x238c07481d503ae 0xbe4161845301e2)) (q (w 0x8cc01c82950486 0x55601c829501d2 0x1ab40f886950899 0xf7c14a80e903ae) (w 0x3c4229803902aa 0x556293872a8073 0x18c1f240398072 0x1ce20f4c2990f96))))) (q (q (q (q (w 0x23bc43441f18a4e 0xaea0ffc2990f96 0x90c17c81d703c6 0x75c2054205852a) (w 0x13543a34215852a 0x92616f88d2843f 0x94600580070f25 0x1bb201cc8110071)) (q (w 0x56403788c7022e 0xcd4208406f82ba 0x199215dc3d907ba 0x8540f440398072) (w 0x127416e873083d3 0x340e2868085e7 0x2c2de800705f3 0x17f4183c49d05ba))) (q (q (w 0x5b4033817f117e 0x150c16c88dc862f 0xd5e13d86328683 0x114c2fe88e30681) (w 0x5b417d82ff0426 0x184c24e847c8683 0x19721acc17f117e 0x1ba434c872f0022)) (q (w 0x190a1b7c7490dae 0x3e42fe862906ae 0x9ac1748067048a 0x209434a832f037e) (w 0xe444943578932 0xe8e42f885286f3 0x9fc12584d506dd 0x16fc2b28343016e)))) (q (q (q (w 0xc740d685d908b6 0x2dc45a436f88a6 0x9742df827f0aca 0x84c2ec82e508b6) (w 0x6dc03382ff060e 0xde43e5845306de 0x3a4292803906ae 0x19c1838898878f)) (q (w 0xde41e3816d02ea 0x3a401c87cb06ae 0x152c45643578a4a 0x16fc2da85b70c3e) (w 0xd042fe845b0616 0x190c319842904f6 0x10a418243798c52 0xb7447e869f0586))) (q (q (w 0x1f721e3c49d107e 0x116c2df856500da 0x114c04383c70bb2 0x14941bc835701d2) (w 0xb7417d40878072 0x21c0b688bf06b2 0x3a401c83790602 0xf1c3c540878a4a)) (q (w 0x223447b4379893a 0x9fc3d287a7016e 0xb9422d825d0b6e 0xb0c10983790bb2) (w 0xdbc0db82fb05fe 0xdbe01c889308a6 0xbec44c84d505e5 0x224c1b7816d02ea)))))) (q (q (q (q (q (w 0xe42928357010e 0x136431e408781d2 0x9ac07c806685e7 0x209434a832f037e) (w 0x233441f43578932 0xc6c32d436f893a 0x1d1436a87430c2e 0xd5c1b7831b89b2)) (q (w 0xe429582f30602 0x21c267808701d2 0xd5e24c8694810f 0x1e9c2da836108b9) (w 0x5fc42c855d09a2 0x37419c43618852 0xb743c583e10ad2 0x6b424e883f0d5a))) (q (q (w 0x22ac38d433987be 0x1d2c36c861b0cbe 0x1b2c3ce8360878f 0x1c3c37f86e70e06) (w 0x1a1c00843dd8c1a 0x193c36486e50de2 0xf743d2824b0dfa 0xf1c1f483eb07c2)) (q (w 0xc0419c84db09be 0xe42558525112a 0x21c1ef835709c2 0xe417943e381d2) (w 0xebc08342f387c6 0x119423a83d90062 0x15ec100410781ba 0x1c3c42f86cb0aba)))) (q (q (q (w 0xf841d187090ca2 0xdbc26d8107103a 0x77429582f30602 0xf7c1ab80e907c6) (w 0x9ac1744087810e 0x21c44840e9918a 0x4141df825e810f 0x41e06e87a507b2)) (q (w 0x1c1a12fc0390c75 0x9842f983df0802 0x124c174823d0aa6 0x149410a8869062e) (w 0x1ab2130c7cb0a16 0x17ca174c7cb0bf6 0x3a40ff831d01f2 0x97c13082e903ae))) (q (q (w 0x19a074c0870072 0x222c0d8854305b2 0x21a412580110c3e 0x18a4321834111c6) (w 0x114c31b86230c5a 0x974434401180f2 0x90411d830705ca 0x440db84ef00ce)) (q (w 0x21c01c87cb01d2 0xd6419c83788023 0x20fc17f82dd0486 0x9ec38a4079835a) (w 0x1374369873f0c2a 0x9405481ee81d3 0x1e941ed83d90502 0xfac1f083dd01ba))))) (q (q (q (q (w 0xf1c07483df07d2 0x12ac270852500f2 0x8cc043801104be 0x1d643564011810e) (w 0xc04119402590d2 0x21c01c80110c76 0x4633280870e72 0x9ec1f483eb06c1)) (q (w 0x136431e85250c66 0x13ec310862d0c6e 0x17f427080390c82 0xa442a186290946) (w 0xe414b8643052a 0xa5c44980110532 0xc0a03cc0390022 0x8f426084e9070a))) (q (q (w 0xb2c26c863d1126 0x1e446d861f0866 0x188431486430c82 0xa5c14c82950a86) (w 0x204401c80110522 0x195c451401182aa 0x1e60ea87f28073 0x1a5c30981910b4d)) (q (w 0x39c13e85690016 0x150c34f8429016e 0x95416e88fd04fe 0x66c3b5853d05f6) (w 0x12cc11a408788a6 0x103419e83350ffa 0x20940df83c301ce 0x1bb2054c3570932)))) (q (q (q (w 0x1b2432786fd00ca 0x152c3c687a709be 0xe342df85b50b6e 0x81404385d90fea) (w 0x44054852507de 0xf4c206408788a6 0x21c39540a98786 0x1fec1034087910a)) (q (w 0x1a64009871881bb 0x11bc26f84d50dd2 0x21e043889081d3 0x18620dfc01d04f9) (w 0x1b5c32e87b7082a 0x7fe10f84d50e92 0x13da10fc0710a89 0x13a12ac27d03ca))) (q (q (w 0x38c0e6404f80e2 0x38c2cf827c81c7 0x4404381a50ed6 0x87c02782cc84bf) (w 0x1034189827d099a 0x1464073849f0916 0x9ac3b381ed0a36 0xb9406e825d0936)) (q (w 0x19c17f823b048a 0x13e0d2834b01c6 0x3a206ec4d5030d 0x176431880dd09b2) (w 0x121c2c6821f08a6 0x9743b381ed01ce 0xbfc11d824505ca 0x6941a580e305f6)))))))) (q (q (q (q (q (q (q (w 0x44043825f009e 0x39c0b4404f88a6 0x11c0df40878b8e 0x1dac06a816502d2) (w 0x5c3ca40dd8342 0x68406e82fb05fe 0xd2c44e40dd81aa 0x67c0b28169008e)) (q (w 0x13c0d080d501ba 0x86c17e404f8022 0x11c03a40e9847a 0x23419f8032830f) (w 0x149418d41bf8112 0x197c032871a83db 0x164a10dc6d90e96 0x145428984950462))) (q (q (w 0x1e343d3873d0436 0x16d42db85b90a96 0x1764295845b0b7e 0xa44229863103da) (w 0x440cd82f5052a 0xa1414b829902da 0x12c03a4231809e 0xc4c1d7856d084a)) (q (w 0x1dc41d986a48097 0x1a8c0b5804b0576 0xfbc29281dd00aa 0x1fe410d404b81ce) (w 0x16d43c685b70f4e 0x176422e85bf0a96 0x1e343d3827908a6 0x16fc2da85b70a96)))) (q (q (q (w 0x139c1c2849508ba 0x120c00684c109d2 0x1fda02ac4530bb2 0x7142b3800b0982) (w 0x12c295805504b6 0x114c241823101ce 0xa6414b8291050a 0x13c17a816d052a)) (q (w 0x12e00883ef0336 0x156229863103fd 0x1b4203ec04b00f9 0xe9c1c0878d0b6a) (w 0x16cc46c85c107b2 0x1f42ec81ff07be 0x114c025805501ce 0xa640b680110336))) (q (q (w 0x12e442804f052e 0x59202ac2dd0f65 0x154464407d8236 0x164a0ffc2950522) (w 0x1454289849501d2 0x1e343d3873d0436 0x16d42db85b90a96 0x7b42ec845b0b7e)) (q (w 0xa5414884530c62 0xa5c14c87f50096 0x5a20f6c04f050a 0x61e0738165030e) (w 0x61c02781ff03d9 0x2244008804b07de 0x37c0e8404b910a 0x1bf4292813883db))))) (q (q (q (q (w 0x137c39588970dd6 0x14aa09cc4530c62 0x21c27e85a90032 0x6fc03881ed0272) (w 0xa5c0ff87e10432 0x38c02782950532 0x91400881a502ae 0x167c3e341398096)) (q (w 0x1f820dfc0e30ed6 0x91409c81bf0d26 0x13c14a829902ae 0x2244008804b034a) (w 0xa0c15f816a8023 0x42025c1e50a9e 0x54041401182aa 0x20e0b081e0809f))) (q (q (w 0x239a09cc0d70795 0xc4423141618482 0x7860cc859e837f 0x8220f2c2930f01) (w 0x75c25040a18142 0x506151814083db 0x852028c4a500a1 0x120c3e44209865a)) (q (w 0x8c61888560842b 0x218a00bc263002d 0x76c21d425f8356 0x98614c832e83b7) (w 0x1dda041c09f0105 0xc4435a409f8352 0x8c619d823084f3 0x59402581290f51)))) (q (q (q (w 0x189a025c0e7024a 0xdb4276427b861e 0x90c3f8429386e6 0xbec12482ff05b6) (w 0xa443da87f08493 0x92628f8249052a 0x1ea2008c8190021 0x5a4023834b003a)) (q (w 0x234200ec0e702ca 0xafe0d482bb8022 0xb3600881a90e41 0xb6e3d785d7095d) (w 0xa1405b856307f1 0x178c2d285130f22 0x1c442ec83ab05b6 0x1c7c29385290e46))) (q (q (w 0xb6e39484fb0e02 0x1c42174c0110f9d 0xba429282f38996 0x195416682db0d9e) (w 0x1ca427d87010336 0x1a6c39380110352 0x440d487010342 0x147c3e842bf857e)) (q (w 0xafe00881a9057e 0x6c431a88df0c21 0xeac1a48655035a 0x149c36785250e22) (w 0x13ec380816d05d2 0x1b3a0d8c0110e52 0x1f44293852505e6 0x6c431887790caa)))))) (q (q (q (q (q (w 0x1ca439384fb05ce 0x4415f87010ce2 0x149430186668363 0x19143f486770a4e) (w 0x31c38e42cd8cfa 0x13ec03486430e8a 0x2ec37640c78b9a 0x2ee1a1855f0f2e)) (q (w 0x18cc1d583490c85 0x2ec06088070c3e 0x137c39585270a4a 0x2ee26c82cd018e) (w 0x149434184cb0c65 0x13ec26c863d0a4e 0x2ec1f3861f0c86 0x10b43d388f68177))) (q (q (w 0xe8c37f82cb0aba 0x1c2429385250d96 0x1c3c336865109b2 0x86a05dc0bb018f) (w 0x1e9c293821b8a4a 0x15743a1857b0f5e 0x1a4060815d09b2 0x19ec30d86410e1a)) (q (w 0x6d40de81bb0176 0x204415f816d0362 0x57600888368183 0x149436988ab0e29) (w 0x196433a873f03d2 0x137411987390c2a 0x126401383568363 0xa643e5867903d3)))) (q (q (q (w 0x19744558718857f 0x7a43a486190dae 0x1cac2938525057e 0xa643e584d50362) (w 0x6a406081bd036a 0xcb41a641b182ba 0x372060c0c10362 0xd2c12a40dd852e)) (q (w 0x3cc03886908363 0x1a4212ac0e302ce 0x19543b582bf83c2 0x14ec38883ab0692) (w 0x95607182550b5a 0x12f416dc2910b9d 0x1952173c8f50196 0x149429e87110996))) (q (q (w 0xbfc10982e9097a 0x23d439484fb05f6 0xba600882e70d9e 0x1e343d380650e21) (w 0x17842f185250a96 0x205432a87d10bd2 0x18d4174828503fe 0xaec17386cf01ba)) (q (w 0x1c0439484fb04aa 0x19606080110e4e 0x58206ec87d081d 0x20417f416189aa) (w 0x35414b87a10b62 0x105c21680388103 0x2dc400810d023a 0x17843cd878d0f72))))) (q (q (q (q (w 0x1c4c2d188150756 0x1a7c2a185930f16 0x105a0ffc2850522 0x1e6c3c687b90e16) (w 0x10b41d587db0bde 0x150c3c587130b46 0xb5416880390d3e 0x7fe0ff82fb0586)) (q (w 0x16c400a80810061 0x23d406a82790f42 0x32c29481fe8103 0x23aa040c08111ea) (w 0x23d417d82fd0522 0x23220ffc0c11122 0x30417f821311ea 0xaee265864e84ab))) (q (q (w 0x1bf436486ed1006 0xd8c26f82e78df6 0x2040ff82550a7a 0x95603280c11122) (w 0x1f0a06ec7cd01b9 0xd8c26f82e700aa 0x224404088f50522 0x19612a80c100ca)) (q (w 0x192040c4351041 0x5dc2ff406591f2 0x1a40b884d684ab 0x19f430e871d0cc2) (w 0xb9e426862080d3 0xba633e816f0cc1 0xbce33c816f0cb9 0xb4e16982d10f15)))) (q (q (q (w 0x11aa181c2d90979 0x60c05d43079082 0x188430086b30c8a 0x224406088f500ca) (w 0xb9c0b78254862f 0xc5c03280bb04ab 0x119c20283b68177 0xc6e11e87c2862f)) (q (w 0xb3633686b30599 0xe7c12280dd08d5 0x15416c87c281bb 0xc7405d86fa863b) (w 0x440ff883701ba 0x137c44880c111ea 0x23d416887c28177 0xa5c17d82ff0426))) (q (q (w 0x1b2415d86ec81bb 0x226c38e41ff89f6 0x1942034c1ff00d2 0x31e30680c702e2) (w 0xf7c05b88f900d1 0x5c06c80310216 0x374172826904f2 0x4417f82130dde)) (q (w 0x136417d82cd018e 0xc0406088f509be 0x19444880bb052e 0xc624e87c2802f) (w 0x84c01880170df5 0x2ec14b82fb05fe 0x30444888f509be 0x1c00582f8802f))))))) (q (q (q (q (q (q (w 0x142c16881f70aa6 0xc610982990f96 0x97413580510a31 0x126401240518532) (w 0x7dc448805104c2 0xa6403382ff0062 0xd3400bc0c1002e 0x406080170492)) (q (w 0x9614882fa802f 0x136c30888cb0ce1 0x11ac358810a80cb 0x2ee179863e80d3) (w 0xad2060c16f0ca9 0x14aa063c2cb021e 0x5940c38087024e 0x207a06cc3ef01ce))) (q (q (w 0x3761ca85ed1016 0x42e3a484d30df9 0x61a0fbc2d902c1 0xfec083418787de) (w 0xa442564107852e 0x92626e858283ff 0x32c16980250f15 0x554000402591ea)) (q (w 0x440d4883682ab 0x574000425d8002 0x986216878682bb 0x193c2ae87a70dfa) (w 0x149404e86ed0d92 0x5740de84df0e56 0x554000816d04ba 0x2740da8836813b)))) (q (q (q (w 0x1bea04ec0010022 0x135c2ae87af0cc6 0x149c29487430e36 0x86c1fe41558cbe) (w 0x15742bd87af0f4e 0x55436c810f02b6 0x6f432f867b00da 0x4439381b50352)) (q (w 0x5b404e874b0d76 0x149c0ee804a813b 0x2ac00c85a88097 0x11c02580d9030e) (w 0x740b28169052e 0x1fc200cc20501ce 0x81429380cb05b6 0x13a410e87e0803b))) (q (q (w 0xe741cf82ff109e 0x982025c157048a 0x193c12a815b0a9a 0x1bf433585990d92) (w 0x137c39585250dda 0x574083804b00da 0x27400c8205003a 0x764478017110e)) (q (w 0x7402a81ff1191 0x223c443809d040a 0x10dc0df8318803b 0xf1a055c525086a) (w 0x2ac01281070096 0x1c9c39a801707aa 0x1e2a012c88f0022 0x19ec012805503fe))))) (q (q (q (q (w 0x27400c8001003a 0x223c00b8887040a 0x75c14a8078802f 0x7642388688033) (w 0xb9c32281830c01 0xb7c422402584aa 0x5e40c80168097 0x1e646a88d70cd1)) (q (w 0x3ca04ec1910c11 0x48c32240ab8332 0x27431540d98252 0x2b40d58100813b) (w 0x41e45b866881e7 0x41c0c681810c89 0x1b6c0c0866a820f 0x4143f68100821f))) (q (q (w 0x5760cb877a82ab 0x61e0ca81930bf9 0x18220d5c18d0b21 0x7fe3b4864d0316) (w 0x172a102c1790c5d 0x2cc0a5421b800a 0xa0c06a82b0843b 0x73c0e281c904fa)) (q (w 0x31c36441c983a6 0x1cb212ac66b0c9e 0x6242fe425d847a 0x73607281cc84d7) (w 0x17fa141c3e70c5d 0x187a148c185031e 0xc9c1eb426b84d6 0xa5e0c7800e852b)))) (q (q (q (w 0x145c14284f90be1 0x68c23342b18a3a 0x1414155851c8577 0xb36439886f0932) (w 0x1f82169c1a908cd 0xb6e17f82fd0fae 0x9aa16fc1291055 0x6c1ed426b8522)) (q (w 0x5cc2ff401f803e 0x202433842e782fa 0x1bba179c8f30c6a 0x5bc334410f821e) (w 0x187a0b7c64d0c56 0xc3c22542f982f2 0x63c308431d861a 0x1a420c3c1870c6a))) (q (q (w 0x90c2f5432f8326 0xce61b685de866b 0xcee1b683730951 0x7f219ec4a50ce5) (w 0x1a7a0fec36d06ea 0xbe21a0c58f093a 0x6e423542f982e6 0x5f430541b98736)) (q (w 0x113a1a1c6db0cd6 0x5cc3384349864e 0x41e08386dd0caa 0xd3605680d10205) (w 0x2760c3809d0db9 0x110a0c3c171001d 0x22c436d436187ee 0x189416f85fc86c7)))))) (q (q (q (q (q (w 0xa4216fc1850312 0x187c2c880d91056 0x191206cc14f05be 0x9aa148c621030a) (w 0x364072816900e6 0xbe414840d9824a 0x5cc371416f82de 0x4743ec42918cc2)) (q (w 0xb7e1fd846a823b 0xbe61cd81a708d5 0xdbe32281890c01 0x9721b1c3630ddd) (w 0xb9c1b7425d8486 0x5b4235839f05cf 0xdce40186fa86df 0x98613087e708ed))) (q (q (w 0xde61e787ad08ad 0x8fa15ac8b30569 0x8f40ed423f894a 0xe063cc83d083b7) (w 0xde200dc01b0435 0x99c155421b8872 0xaae1c984c284cf 0x20f21bcc50110e5)) (q (w 0x40a10bc881042e 0x51209ec467027a 0x5920a2c0530236 0x5dc315438d8342) (w 0x39407086848727 0xe76416841a8737 0xada1d1c49908f5 0x11a2105c20d0416)))) (q (q (q (w 0x1d7a106c1a70bda 0x1d7a17cc1a705f2 0x121441043b38f12 0xde643983791102) (w 0x123a1e1c8110d51 0x193a195c32b0666 0x1a8404c43c782e6 0x9e41e783168797)) (q (w 0x1fe03f880e87a3 0x155a05ac3c90169 0x99c28e43d384c6 0x10240dc42678a2e) (w 0xf5e21584188373 0x11e20d7c1af07a1 0x842184c8250612 0x84617e82fb03e6))) (q (q (w 0x21c21e8c11307ad 0x235436e43d78586 0x1e9c21f82b287b7 0xc417f43dd8af6) (w 0x31a018c29900ce 0x134c30540c78f1e 0xe8623883a087c7 0xf6a1f2c19d1051)) (q (w 0x1e431a867102f2 0xbb42ad840280f3 0xc240f8800085db 0x223c13b824f0a46) (w 0xe2c1c7872483e3 0xa6c25287bc84ef 0xc2447882808613 0x7c412785bd0536))))) (q (q (w 0x1b5c26986c8849f 0x5b411d82fe8537 0x19c16b80308613 0x31e063884a8063) (w 0xc6a076c1a901d9 0x23d403382ff00a2 0x7a443440518532 0x954100824b0dee)) (q (w 0x1b445d855d0af6 0x193c00c866b0b32 0x5b40de81b50352 0x1bf400b829900a2) (w 0x1bcc000888f0786 0x198d92 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,46),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,106115153797167),(9,144296673199045706213600313230392679481376),(11,16644579511),(12,1013416031514189902),(13,119861197004935),(14,1035929081647349937),(15,118761685377159),(16,68915671629080378624761991),(17,118761685926023),(18,711654513233231905),(19,75264524660127665212891353),(20,5050916748228279694518374927654944),(22,65289410570967669760229511),(24,1121502422638190752),(26,12765583798204147130397),(27,9298244509318174679241),(28,810742502202245148),(31,36574286124867380446691360),(34,111611974123661),(36,53199119357155448965939336),(37,1139516820207960209),(38,102266125508763),(39,114910240563337),(42,1085473624679514269),(48,544755279439118145865691332752),(49,9187564022332975931565),(50,1008893188419747873),(52,4564077006535383658608659358941318),(53,1085497268072095913),(54,86871082655759),(55,708167595791306904534069272598),(60,1008911880251703329),(61,27808651527870649867649038),(62,720663362091008139),(63,4624926718781908451817054773846159),(64,8892357587952935330001),(65,85222285762590),(67,7932924198398517723281),(73,9187564041576979857568),(74,7379494858986439647366),(75,981902929555538066),(76,544757696257681158551681302668),(78,1008911879848984609),(79,1013416029701955726),(80,846779545826812051),(81,981903480452710598),(84,74054971570132142487961751),(85,6752224489640446550161),(90,995394484165582994),(92,1134992876125462556),(93,8855148809893817745441),(94,16912449583),(96,8264843959342521901081),(97,4464634531228745654297),(99,37781108803955435071840278),(101,1085473625619144864),(108,4564074531561704300151951996756001),(110,68917073721255861844885649),(113,824246703410520199),(116,1085495066498539680),(118,616562149648228911029689663622),(119,963870386017198219),(121,55616380669045303061651592),(122,65894427130827613953769618),(131,1008911880251736097),(133,16913399932),(135,1008911880251097121),(138,269902967976462551764787347462),(142,968376734893449369),(146,968376734960574611),(150,981886983952629915),(151,7822338331537795268742),(155,1026944424863801489),(156,968361341193633816),(158,557138306314228841378277933192),(160,1013428676367556761),(162,66496823753066854013345931),(169,1026942225773822109),(170,455612715245090992391564951686),(171,1085473625686147217),(174,824246153520562329),(176,869293696008462383),(183,864778000343957537),(195,44131105699797611298676765),(207,87421443252359),(213,47153494035810483368894497),(215,1085492869622636697),(216,8523224525001301680266),(220,123708548259985),(223,9298244509318174744777),(224,15089914059146635075594),(225,194620672491619),(226,91819019944070),(227,94018043199622),(228,74960485190077466081837190),(229,124804368777350),(230,968361891486376071),(231,92918531571846),(232,95117554827398),(233,99515601338502),(237,9187564032779745763501),(238,1917155),(239,11437526291494759424041),(240,87421711687819),(242,1121523862846480534),(243,1044962122311057576),(245,61479147827040502342054075154961858594),(246,1135044010798751913),(247,8486340044052466122886),(248,1121499123834839191),(251,7121294490098776285231),(252,900821639964467334),(253,1049444827861950624),(254,70428083376767420421308561),(255,864776900026572833),(257,72846340947973834312122568),(258,684590028676145183),(259,102266125508746),(260,1121528811319910569),(261,1414190210337841178),(262,8412728728488221335697),(263,1666395639909113906),(264,8412584595705812050080),(266,9150670557827942449320),(267,1121528813870252205),(269,8523422706478744264861),(270,4462655056206179551408873255616652),(271,986376289995858059),(274,37782289463144991374442527),(280,138555176919241),(281,1966310),(282,1121528813870399686),(283,544757697290793403921059741836),(284,125359158403281),(287,1121528812863496361),(291,864792845160382608),(292,1035926881885814831),(295,76171514141193877023252652),(296,1026919682631073959),(299,102266796662930),(300,8412584596254762442891),(301,837770147146154130),(302,8892357570357997478059),(303,1026944420635943057),(304,4612231004014038630429),(307,75264192533143952200892568),(309,702645114417717281),(312,1697889498870243350),(313,26296202859679909463449626),(314,86742604520875811462660118),(315,131956428898385),(316,1085491218744606873),(317,123159598211216),(318,828762946549137542),(321,684613669787197518),(325,1121502422705283232),(327,13872496542762008059929),(328,9298023790048297885727),(329,1085495068377850032),(330,7969961829224621981831),(331,44131105699797613446176793),(333,16107651130),(340,76171514109684623221391520),(341,9335174030110903509197),(344,616564265231213465769741877280),(346,37783396389387154447810586),(349,1013430876934234265),(351,67705712670180088998838368),(358,5050916748232006472816148891484312),(359,1040450275608092807),(361,1013430876934512799),(365,5111781296717240300404234865836184),(367,1013428127618302105),(371,711654512695713825),(372,9297870667660967288857),(373,11806479192865622130720),(374,309520072249192106574746091552),(375,1013428124329910414),(377,1008893188151312417),(380,9335079445721628532881),(384,1085473625417654417),(385,67706967192906584519057504),(386,37783396411922746716946464),(387,8412728721890614706329),(388,869295894763282465),(389,1085473625417687185),(395,8892357587952867737753),(398,1135030266232520905),(399,118211594018951),(400,1040450275608019079),(401,118211795427475),(402,1121523315238314134),(405,1044962122311319761),(406,139104932995265),(407,67705232969259177191153689),(408,869291496448450713),(410,1121528811319795872),(411,55010736915383252377329718),(412,132505983885488),(413,74962293182703810289180872),(414,1121528812863414441),(416,76169447853639547732762748),(417,864777999538044961),(418,544755278406032920444406988938),(419,65289669010057027776749704),(420,8412683683695116361863),(421,828762947488833683),(422,65289927079803932852248712),(424,824246703410585742),(425,8302021236950171861131),(427,9187564043225643098295),(428,477896845173195353846318374943),(429,1008911880251637793),(431,972895731106177177),(432,9335079445721964552407),(433,1008911880116879393),(434,79),(439,72846082639478968474411041),(441,138555109056590),(444,76473745654671270729228504),(446,1139536064882999453),(448,1292580927314640918),(449,1490998),(454,869282149592932502),(456,113),(457,7084234306634415071249),(460,8523233532199885226119),(461,7932964730244871307328),(462,1292583126337929242),(464,72543519129699226295533725),(465,9187564043226314383574),(470,16107618358),(473,9335137994166656237728),(475,8892357587952868163744),(476,1753174),(483,702604427185627167),(485,39881302521167578875452785532247081100),(486,206716307021912),(487,1026944424931295389),(488,12765583798203610259485),(489,136904768463029),(490,8892357587952868188320),(491,57123921881760154756759566),(494,126035128903319903525101618),(497,9664602128),(498,1013430875927601309),(503,1040433780786192519),(515,1121521666642092236),(521,12214460470),(527,14832787611),(535,123315045737123898500644930),(547,119861197545673),(555,1040451375187288265),(556,8412728729038447386839),(569,1062978720112394410),(571,11585118278274758623261),(572,1121528813870317752),(575,124806650757288),(576,16711983320),(584,1121528813870399654),(587,869287647553724561),(590,106115020071065),(593,106114483200145),(596,74962293209726508034818248),(598,869295895300276381),(600,8117414157133615882380),(605,8486340044052466122895),(606,1008905284121591904),(611,1085492868750647441),(613,4612208486017780899869),(615,1966314),(625,37783396384886302861164573),(631,1121502421899804825),(632,9298280537015480721624),(633,194071587733554),(634,1179664),(638,986406526632845459),(639,8043748777478558138458),(641,68916926151810173283926151),(643,138555110105305),(648,1396148323836420134),(662,76171514199764864455123160),(667,981870484633411611),(668,14351864145614343323654),(669,8265127720761850642528),(671,75264524628598617919791264),(672,7932924197847889428614),(673,810742502202212376),(675,11806479192865622065184),(676,3514655),(677,3547451),(680,13651113082135461191735),(682,10469367836),(684,1139547610493149365),(690,3547423),(693,720663362091032723),(694,8412710711340798935190),(695,3383607),(697,3449143),(699,3547447),(700,3383611),(701,3416379),(702,35062206468091818094813210),(704,13872496542762679066649),(707,720663362090942603),(709,3547457),(710,1080944184179867695),(712,702641815480746012),(713,9298276004824792498293),(714,1053922586415644778),(715,15052993570294320398402),(717,16926990841650492131721238),(718,837768498281513018),(720,810742502202261534),(725,1135026963334570077),(727,3514715),(733,3514721),(737,968361891486474387),(740,5866758252255289360518),(744,1135028616763613340),(745,1085473625417785504),(746,3383667),(747,3416435),(748,1135030266030686301),(754,9298172442926029996188),(755,716158662750707862),(758,1026944424327389329),(770,1277980),(792,1117015867252736089),(796,1053941280395296874),(803,1121528814205984944),(804,1294366),(832,1121502422369714342),(834,864771402066083904),(836,80273610948686),(838,14315123807345938333762),(839,981864992377716826),(840,1008886590141939808),(846,123708816728209),(847,1135006073687965820),(853,75264524628598619060306077),(855,1835104),(857,7121294485151041167390),(859,515043509754858294182025461899),(860,8412728725739174199456),(862,9298167906338033598497),(866,981886983818403975),(898,16107421726),(905,981883686357368922),(917,1916975),(918,1026919682631098536),(923,1966158),(926,3449209),(928,869298094457921712),(934,16107700288),(935,10551947470165694996502),(936,3088705),(937,8264979067335235330075),(938,1026940026482163865),(939,119860794843274),(945,8855419025868775497821),(946,86441553801713007995387935),(949,824246703410618515),(950,11437526296992653131814),(951,11806479192865622130736),(953,118211527385238),(954,7084252339176946802713),(957,824246703410593945),(958,1121523864994062489),(961,968361891486449817),(962,968361891486441614),(964,1085491219751575712),(965,1116991675178483832),(966,3383643),(975,12987052816778052313120),(977,1396148323769171990),(979,3416445),(981,1414163272303042586),(982,8412728729038313152669),(984,8412526040113757872262),(989,15704768542),(991,12885426223),(992,1572928),(993,98967590600782),(994,972895731307430035),(997,16711983288),(1002,1135039063399211180),(1004,968361341596418201),(1005,1711436585998450748),(1007,720663362091008147),(1009,3121529),(1010,2064508),(1013,455615435328185125307208048783),(1015,1396148323836420118),(1023,711654509138894875),(1024,1013416029702013078),(1029,1026944424662982860),(1030,1013430876397363357),(1033,1026944424931451080),(1035,13872514559909296537625),(1036,253),(1037,106115020226720),(1040,1085492869623087313),(1041,1135044010866049236),(1042,1121530463808970936),(1043,123709555318944),(1045,1013397337668722827),(1047,1013430876196315281),(1048,234),(1049,869298093786652817),(1050,1121520016703504534),(1051,15033172015),(1052,106114683740217),(1054,1121528813870252208),(1055,869298094524833945),(1057,132505110650929),(1064,12765709902292852490266),(1066,869295894494970001),(1067,55616491349509745386070151),(1069,1013416029702013070),(1072,8412728726285708402833),(1074,106114684551225),(1077,10551929453568162258970),(1078,1418650926796947470),(1082,1121502422235340957),(1083,107),(1084,12765561280205473407007),(1085,1121528813870096557),(1087,1418702609883824188),(1088,1121528814205984976),(1089,87971601760395),(1090,1884207),(1091,230),(1092,16107962464),(1093,869295894763380881),(1095,240),(1096,1966127),(1098,10200932376),(1099,702645111263707169),(1102,80273610948655),(1104,1008927826593251472),(1106,12482723887),(1107,1523770),(1108,981870485908709403),(1111,1116976276981882958),(1116,6862891410292029530143),(1120,869298093987930257),(1127,869297544030847121),(1134,711654513232846881),(1136,1134960438653182030),(1140,106114751537199),(1150,8043649714780571410522),(1151,1085473625686122641),(1154,27506309415035391927640086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479627,get4 s2479627 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479627 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x400c80110ddd 0x1a040f882808023 0x3e405440198532 0x209411a803701da) (w 0x740ee80a106ae 0x1ec416887410a4e 0x93c010827f0412 0xc4196801900c6)) (q (w 0x1cdc00882990f96 0x8143354011802e 0x90415182f6802f 0x19a40b886088033) (w 0x6200ec2e70c9a 0x4640554019836e 0xc60cc81448043 0xd2201bc1970ad5))) (q (q (w 0x12042784051861a 0x19e0a7806e80c7 0xcea037c16d01b1 0xc3c1d040a1861a) (w 0x14618880508153 0x2a2050c3150141 0xa7c00340a98626 0x47c2f340ab8546)) (q (w 0x12740d6821081b3 0x3e60da846681db 0x18d2008c3650021 0x532060c8dd0182) (w 0x4b6099812d0086 0x19ac37681170d91 0x6f60238132828b 0x7a60b68149020d)))) (q (q (q (w 0xbaa0f8c4d30e8d 0x34407942018512 0x4b6096814681e7 0x38a102c8e10dd9) (w 0x49c34242098332 0x147c3a441278256 0x8e410142358596 0x62430842038782)) (q (w 0x6260ff86550dba 0x5b4069801502d1 0x117c1c4842e81a7 0xe7c05441ff88b6) (w 0x1a7435c880b0bda 0x1264101852c8153 0x90612682608473 0x1642061c3ab0185))) (q (q (w 0x134c38c4187830e 0x994081424b8dda 0x1ffc325424f8212 0x44629b86cd0222) (w 0x1b6a12ac3650c5d 0x1eaa130c64f058a 0x15742bd87ef1072 0x197213fc55f0ae6)) (q (w 0x1b6a0b9c67902e6 0x61432a4017802e 0xa6643f82b68503 0x204a15bc3cf1019) (w 0x5f433c41b98372 0xe4a162c6e10c32 0xb4636f8609035e 0x5f42fe8613035d))))) (q (q (q (q (w 0x522168c2d102f2 0x2402980b304d2 0xefc1dd81028167 0x120406e846a85af) (w 0xbae269864e85cf 0xc3e08d807102c5 0x1242188c0d70719 0xc3a128c25108fe)) (q (w 0xb74006430f8332 0x6740b3431585b2 0x5ac0cd86c482cf 0x170a18dc0e502d2) (w 0x6cc054433b8336 0xf5404086b88153 0xb5407682c08693 0x846145821081db))) (q (q (w 0xa2e13c8813062d 0x24c21b853f1025 0xc5e08f87d88583 0xd5e10b84990655) (w 0xc2183c1bb060d 0x88415940318166 0x1afa059c24d0a22 0x4420942218022)) (q (w 0xd841ea42218442 0x2fc12a43898766 0x27c098885a8717 0xe3624c8822813f) (w 0x1b6a136c50704d9 0x894364438f878e 0x89626f86fd0dda 0x223a1acc3590b41)))) (q (q (q (w 0xdc40304393873e 0x1861328263029a 0x98e30081790bf9 0x98c0c7817d0c41) (w 0xbae175865c84c7 0xfe1b98205007d 0x52209bc1b9026d 0xe2a099c4b10266)) (q (w 0x64c12a41b98376 0xafe0e682be8743 0xece18c83710131 0xf14077807f0689) (w 0x5941d9831307e2 0x10e41f2846902ce 0x24203fc19d023e 0x2182048c2ff01fe))) (q (q (w 0xd941b140ef8366 0x59e0ca87c081ff 0x6ce14f82a30015 0xd1634881750b21) (w 0xbec0f982650015 0x734342400b85fa 0x21b1c5c303c2 0x64c14043c18b1a)) (q (w 0xa043ba86dc8503 0x2374338428184aa 0x4e37280128787 0x1bb437d83730185) (w 0x6ac34243c589be 0x1a440ca86848357 0x13c09e4195801e 0xf1e1b286f2809f)))))) (q (q (q (q (q (w 0xbf21edc3fb06bd 0x45c1ce42d585aa 0x11ac03c439d8e9e 0x9661e3825887cf) (w 0xf1c05443ed907e 0xfce15185d28153 0x1540d943f9835a 0x6b444783f907da)) (q (w 0xf1c008800301d6 0xdc41bb84e881d7 0x51e0a3814b05ea 0x52e189843d0769) (w 0x1b0c36383370d81 0x18c40008895078a 0xdde0da8826866f 0x11cc12e82a10551))) (q (q (w 0x11241b483390142 0x842050c3c7097e 0x8da108c3c705b2 0xb7402f82f7054e) (w 0xc4c108825d0e5a 0x21d4099405f878e 0x76c000824905b2 0x11cc1b5835506ce)) (q (w 0xc4c11f805f0a4a 0x52202fc0a1097e 0xdc40ec82d9009a 0xc34254836708e6) (w 0x139a0edc3c7097e 0x76c12e821503f6 0x17c254836708e6 0x149c25f830d0142)))) (q (q (q (w 0xd943e1405f878e 0x17c02a84bf00d6 0xbdc1cb80608143 0xb640ec833909d2) (w 0xdb403082fa83b7 0x18612282d903b2 0x28e05183370771 0x149410384b70912)) (q (w 0x51c0a68043008a 0x147c256829f04ca 0x91416c83130022 0x76c0ec806109ca) (w 0xddc293805f0142 0xc4c0514045897e 0x122402684b68147 0xa7c13281430146))) (q (q (w 0xbec16c81d90022 0x112421e837506d2 0x76c03084e5008a 0xddc29380a105b2) (w 0xe32022c4bf00be 0xc4c02f8045065a 0x1361e38318808b 0x202a02fc3c70ea9)) (q (w 0xf1c4104061878e 0x28e1e384068143 0x1a006c3c70019 0xf1c2964007878e) (w 0x7661e383d4828f 0x54a0edc3c7076d 0xf1c0134153878e 0x7ee1e3837c804f))))) (q (q (q (q (w 0x15b2103c3c70bd9 0xf1c2814211878e 0x8de1e3825e842b 0xd8206ec3c701b9) (w 0xf1c3d6423f878e 0x9761e383ce8493 0xbe212fc3c7098d 0xf1c1064265878e)) (q (w 0x6be1e381ae841b 0x202154c3c70d71 0xf1c0554081878e 0x80e1e382028157) (w 0x3b211cc3c70471 0xf1c12840ed878e 0xbe61e3831484a3 0xa2a15bc3c7056d))) (q (q (w 0xf1c160428b878e 0xc561e383488583 0xe22049c3c70125 0xf1c09b4319878e) (w 0x86e1e3821a826f 0xc1a19bc3c70d55 0xf1c1d94307878e 0x1fe1e3807e8673)) (q (w 0x6ca077c3c701dd 0xf1c00541b3878e 0xd261e384588017 0xc4c186825d03b5) (w 0x1a9c26f86e483b7 0x6de0db84ee861b 0x8410481e10d09 0x5bc05482628413)))) (q (q (q (w 0x5dc334431380f2 0x98e131862b0c12 0x17221a0c4a30681 0x46400480050042) (w 0x20bc03040df81be 0x1ca4054861c8233 0x19f4174817b02ee 0x1c9409b861882ef)) (q (w 0x19e405d817502e2 0x34410842e98cba 0xf441bd845c86ab 0x1eac2bf85af0b76) (w 0x19743b18113046a 0x1542089c6d70e32 0xc3434642358bae 0xd9e186859686c3))) (q (q (w 0x7fa1b4c30d0a71 0x53c06041ff861a 0x4460a781108183 0xf0a004c00901d5) (w 0x4410440c18182 0x82619b809281d7 0xb6a0e4c0110391 0xe0443542db8022)) (q (w 0x7e4082430d819a 0x7e61dd83bf05ae 0x1b8a19bc36906c1 0x5ec32181810682) (w 0x1ca435e817f0c3a 0xfec413417b8cfa 0x5b40bd81770c86 0xd061a086bc82f7))))))) (q (q (q (q (q (q (w 0x5b41a080dd060d 0x3bc39440dd82f6 0x37437182910302 0x5dc321805f0cfa) (w 0xd3407a40dd82f6 0x974220833f0666 0x1ca407c83070872 0x5f40bf86610dc6)) (q (w 0x17c06e861d02e2 0x5b40bd81770c86 0x68c14540dd8cfa 0x1c9411b863e81df) (w 0x5cc162818102f2 0x14d207ac6e10cf2 0x18ba07cc2c90416 0x16020bbc6fb051a))) (q (q (w 0x1bec1b985310fc6 0xabc03584b90dfa 0x942035c01101e2 0xb0c170806b054a) (w 0x15447f830b1036 0x135426f86f9048a 0x137426f86f50002 0x441c188970002)) (q (w 0x426f80f102da 0x137c30581930f82 0xcc2035c1910002 0x15424e87c30486) (w 0x95400084df1122 0xd620bcc06b02da 0x5b402a849d07e6 0x19e20bdc45305e6)))) (q (q (q (w 0x5ec1c8861902fe 0x89c000417982f2 0x15dc2a585110566 0x193c0c5860a82fb) (w 0x5e60bc800109be 0x59e0bc816709e9 0x426f87df0c9d 0xd9434440cf819e)) (q (w 0x137c0f0864e82f3 0x5b406781790002 0x1f040c6819f04aa 0x33e0b3806b04aa) (w 0x5320bfc365021d 0xae20c0c05b05c6 0x9c4289418b90da 0xa3405f859a831b))) (q (q (w 0xfac19b4191849a 0x11741ae803d0752 0x56c43c803508b6 0x10ac2a485af0b76) (w 0x36c015824e806b 0x67e45c8666807b 0xafa0d1c06b04a9 0x68c357420b8b86)) (q (w 0x99411f81188347 0x8dc47482da846f 0x4c404180a7106a 0x2272041c14f013e) (w 0x20a04fc16d09fa 0x7340d1809f0152 0x38444e408382da 0x7340d180831002))))) (q (q (q (q (w 0x49444e408382da 0x20e0b68083039a 0x179435b839f1121 0x87c41582370086) (w 0x68c0b6808303c2 0xfc412480988087 0x60c10d864e8107 0x2244442860b03b2)) (q (w 0x68c12a816d09be 0x6c03a40438086 0x10e02180008133 0x27e17b888b0605) (w 0x50a0d1c0a90345 0x2e16c80530016 0xa4a08cc11908cd 0x9141cf82a903fa))) (q (q (w 0x30408c83910176 0x2ee021816d0346 0xbcc012821b1109 0x9602180010176) (w 0x94060c1d91121 0x10c00080bb05e6 0x115c119402582da 0x119c21c81af04ba)) (q (w 0x17441d2404387f6 0x119c40c846b104e 0x5b4012804307f6 0x1c140b883e28177) (w 0x10c05d82e905d6 0x61a05dc16d004a 0x8541aa80690366 0x192441380cb0282)))) (q (q (q (w 0x2841e483bd04f2 0xfec233846b0086 0x1b22065c16d004a 0x1b40af84df04fe) (w 0x2dc0d9823d0002 0xd541088069030e 0xf241de8827042a 0x20406581110142)) (q (w 0x441c1804308d6 0x119c05d82790c92 0x941fd814102da 0xfec1c9846a80d3) (w 0x1a60b6802500d2 0x1b60b684970049 0x2ac02e8773025d 0x124044808f0366))) (q (q (w 0x4b405880fb01ee 0x604006404985ee 0x14c03b4081815a 0x3f400f81bd0292) (w 0xa7c040812d0092 0x1a7a03bc2e105ee 0xbdc0a4829f00b6 0xb6416e869e8103)) (q (w 0x6f406880dc8143 0x16c2588048815b 0x20414f869f015a 0x1b403b80a105ee) (w 0x12203bc16d004a 0x52409984b1008e 0xa7c389804980b6 0x122040c8fd05ee)))))) (q (q (q (q (q (w 0x27c14f84bd05ba 0x1a403b80810852 0x109c036816d004a 0x1de46080248093) (w 0x178c1ee85250b29 0xa9c3c585930a26 0xbfc00382c3050a 0x167425e824d08aa)) (q (w 0xb7412c82f90142 0x12403b82e105b2 0x94008838302da 0x1fba024c06d00d2) (w 0x17e40a8857710ca 0x6dc3c587db056a 0x1acc050859d049a 0xb0c17082d905ba))) (q (q (w 0x5b40088383004a 0x94460804900da 0x2024c16d05aa 0x36c42b407782c2) (w 0x74c091800a8103 0x1dc14f80af0102 0x94024823b02da 0x3412980ec8017)) (q (w 0x1b4012800b0242 0x9b2005c0490476 0x12c40a18449014a 0x414042840100be) (w 0x1b605780d101e6 0xffc0fd825704d9 0x14c082814d0802 0x20403681d30012)))) (q (q (q (w 0x584008829f015e 0x40b680250016 0x12400081f70092 0x168400683448013) (w 0xbec11d81b30156 0x2e00c816d05fa 0xe42d081750979 0x94004800a8033)) (q (w 0x5f42fc400b80d2 0x67c219824d0fb6 0x19ec02588cf0d7a 0xa1415182a70032) (w 0x94008838302da 0x1a4338800b0586 0xc24005c0090c8a 0x5b442a85a08033))) (q (q (w 0x1812005c00b0032 0x1a400586af02ea 0xa7c180400b8012 0x1972005c0250016) (w 0x1354392867902ea 0x403480090016 0x2e0ef81ea8013 0xa8c08081f505ed)) (q (w 0x40b388368033 0xb2004c0690012 0x12f2016c3ff01b6 0x90c032823d02f6) (w 0x20fc09d81548073 0xffc06980948093 0xbec13481050202 0x35c0b687851036))))) (q (q (q (q (w 0x9414f81d70012 0x26c17280188097 0x7540e78125006e 0xc443c2804701ae) (w 0xc4415e82e48033 0x12409d87ea806f 0x84c3c28019006e 0xc4406b82fb05fe)) (q (w 0x24412f88908033 0xbc410c800100ea 0xa8c0068785008e 0xc8c1ec804b0032) (w 0x9418880a701ae 0xde004816d1032 0x3401b883300e9 0xa8c1888785008e))) (q (q (w 0x5b440c804b0032 0x5e2006c0250012 0x5b43c2800d008e 0x3601280090622) (w 0x4f200cc423063d 0x6c3c2403787f6 0x1e1400c83108093 0x94004800d0092)) (q (w 0xc04c400982da 0x62407280d900e6 0xdc001c00900e6 0x5b40728165002a) (w 0x93c1fd8002801b 0x54072816d001a 0x23c1b880888007 0x5b40018168801b)))) (q (q (q (w 0x5b40b4400381ca 0x41a480c0802b 0x5b400a8073013a 0x25c16780030012) (w 0x221c00280e50652 0x18240c1864c8007 0x1440a9401584d6 0xc0048079020e)) (q (w 0x641a4846a8033 0x5b4234401982da 0xc0bf8019004b 0xc9c1a340198012) (w 0x17402d804d000e 0xac00f808a806f 0x11ac1ad404982da 0xc004816d0092))) (q (q (w 0xc004816d07ce 0x240b683e68093 0x4fc016404b8006 0xda016c46d04ba) (w 0xf408481030162 0x36c016835b0056 0x240b680490096 0x11ac083402d8006)) (q (w 0xc004816d005a 0x22c00c801a805b 0x17c02e816d0056 0xfec004835b020e) (w 0x98a00cc003005a 0xde0b7802d8152 0x2400c804980f2 0x97423340198006)))))))) (q (q (q (q (q (q (q (w 0x98c1ad801d07f6 0xcfc001800902da 0x2a40b7404b8032 0x24025802b00f2) (w 0x2401b402b8006 0xed414a404b8006 0x2c4233843904ba 0xfec06d8103000a)) (q (w 0x16e015816d0096 0x40c02d80b508cd 0x12c06d83fb049e 0x12e015800502da) (w 0x140f484230769 0x1c10983710046 0x3401e810903e6 0x2c400f8051009a))) (q (q (w 0x1e401580db0206 0x241ad8019020e 0x52c001804b02da 0x140288023009a) (w 0x5b406d81030162 0x12c08380790056 0x3d2002c0090006 0x97c087800789a6)) (q (w 0x1e41ad800507ea 0x2400180190096 0x16004817e8007 0x10e40b683fb08cd) (w 0x14004802d000a 0x5bc09b801c801b 0x36002800d0012 0x6621c807f08cd)))) (q (q (q (w 0xc54103826b0e99 0x119c413846b086a 0x1a1200fc00902da 0xd24106835304d6) (w 0xc00f83f100c2 0x35c073801909fa 0x66004816d02ca 0x16440c283db04a9)) (q (w 0x64095811f024e 0x5b427e80030012 0x107c0ec83c08033 0x5b427e80030256) (w 0x4e40b2401f8032 0x13f40018591030a 0x87c135402382da 0x8e0b680230f06))) (q (q (w 0x9540c1821f0c11 0x8c32686850f06 0x5b427e80030012 0xf9419c82b68047) (w 0x7c01187830872 0x660b68019075e 0x64c12a813901b1 0xc00486910d0a)) (q (w 0x3400c816d09fa 0x5b410f809c803f 0x64004801f062e 0x6ac348401f801a) (w 0x62406b816300e2 0xc004801f0502 0x3400c816d09fa 0x47c0d5853a803f))))) (q (q (q (q (w 0x13f400c801f0256 0xc004816d001a 0x6600480fe801b 0x7e00c816d0415) (w 0x2406b83a10735 0xd7c1d8889c8047 0xae00183f50002 0x5b401583a106c5)) (q (w 0x78400f80190012 0x7d4019401f8032 0xc2015c08b011a 0xdb4015402d8236) (w 0xb440c844b063a 0x35c011807100a6 0x170a011c00302da 0xc44e402d82da))) (q (q (w 0x8c187802d0002 0x82c00c800d003e 0x65200fc01902da 0x1f40048003005a) (w 0x2404e80d702da 0x97200fc019003e 0x8e0308467088e 0xaa200ac01504a9)) (q (w 0x164041402d82da 0x1a12018c3fb0236 0xfec12a8031052e 0x5b422285c308da) (w 0x52018c0030012 0x52019c00907f6 0xcc23540158012 0xc4016403382da)))) (q (q (q (w 0x13c177402d8066 0x95409c83fb0fb2 0x3c0e981cf031e 0x170c00180090d0a) (w 0x7641e5403182da 0x1e2444740338fb2 0x104041803304ba 0xc408d85870fb2)) (q (w 0xf6a016c02d02da 0x5940238131014e 0xb400a80d705de 0xb600f800d02da) (w 0xbc04381d30559 0xefc16b83b1020a 0xc004820706be 0x35c1fd816d05ce))) (q (q (w 0xc60b683fb08d6 0x1552019c16d08d5 0x9412487c1030a 0x95401980010012) (w 0x3843e240258062 0x136425b8638807b 0x74c0e881cf0faa 0x401e81cb038e)) (q (w 0xe7c001820704ca 0x941ca875700c2 0x36016801f001a 0x9600f83930059) (w 0xfdc03080570055 0x1c400182df08d6 0xb4006802502da 0x134c1c7400d803e)))))) (q (q (q (q (q (w 0x1f0400fc1730e0a 0xe7c00680090152 0x6bc26982c4804b 0x941a18263003a) (w 0x340bf8009001a 0xb7a012c0330012 0xfec0bf402b82da 0x34012817e805b)) (q (w 0x24006802d0012 0x36004800d0092 0x2400280f1006d 0x940158254804b) (w 0x1c36d4025800a 0x240028025073e 0x19a4168888e800f 0x240028007003a))) (q (q (w 0xfec1b7801e800f 0x1400480070626 0x6bc10d8232803b 0xc4c1fd8467003a) (w 0x1c002800902da 0x63c1778542800b 0x1d40e981cf03a2 0x140928685001e)) (q (w 0xc004816d001a 0x3e0188004800f 0x1a1400780a900dd 0x5b40068005024a) (w 0xe00380030012 0x14a4003c0230551 0x59406b801503b6 0x223c00181291056)))) (q (q (q (w 0xe0b6800d000a 0x64c1b1400f8032 0x47412a809d0416 0x340028003001e) (w 0x5e2001c16d0012 0x6640e685c303c2 0xe741bf830c800b 0x1c6c37d83ab022e)) (q (w 0x411287c08013 0x3e3a98710801b 0x241200ac0cd0f45 0x2436c4019819a) (w 0xf343994009819a 0x1afc10086fc803b 0x7e36d86c90df6 0x32011c3e10031))) (q (q (w 0x1d4428740259032 0x139411684950a8e 0x143a015c4fb09d2 0x162c39e85471086) (w 0x12e429885f90bea 0xae27d82c70056 0x5c08781af071d 0x5e0128365029e)) (q (w 0x9400b814f01e9 0x143411a40178722 0x643b282730aba 0xe1c218845c8033) (w 0x5e2928016804b 0x20c2015c02b0df9 0xfa40ff402d802e 0x96012879f06ce))))) (q (q (q (q (w 0x14bc064803b0229 0x5640ad82b910a2 0x15942a585af0bde 0x10a42ee85db0baa) (w 0x20f412384788063 0x126419583570746 0x1c1de84508067 0x6e41ec8467104e)) (q (w 0x6ec1454007816e 0xee14186fa806f 0x13ca01ec5251061 0x962e280250386) (w 0x12610d81b503b1 0x127402a83f30f85 0x15dc005404b835a 0xc414385bf0592))) (q (q (w 0x1bf401f845b060a 0x1a1c378820506e6 0x2e12686ed0df6 0x19a018c04b0c5d) (w 0x137c0a286c904ea 0x147c005404f829e 0x5143958877090e 0x93402780c5029e)) (q (w 0x137c35f803d0d92 0x962005c0110002 0xef4344812d005e 0xc8c05881f905ae) (w 0xf640d68045009a 0x11611482b8805f 0x10ac01a807b0afe 0xf641d3802f0c9e)))) (q (q (q (w 0x2c1ef84570642 0x13c05b80c50192 0x8c0c883b90c5e 0x1bec3768145049a) (w 0x1bc436486870d7e 0x426f88910e56 0x2e01e814f0022 0x45c12680190011)) (q (w 0x6440f881768013 0x10c1c582550b36 0xe2a00cc24d036a 0x42a003c00707f6) (w 0x641758007018e 0x45c00483b90a3e 0xf412584cf049a 0x2c4448011075a))) (q (q (w 0x90432a40098536 0x2c35740198e52 0x33402780008017 0x8e110824d007a) (w 0x13c00381b90631 0x93401183b90002 0x2401e800b0442 0x1df43174007914e)) (q (w 0x13c06680bf0772 0x137c36486bf049a 0x126401e80010022 0x57a003c007111e) (w 0x15c42a4857b008a 0xf5c17b40098aea 0x5414282270456 0x3340b680090fde))))))) (q (q (q (q (q (q (w 0xe0c12680030772 0x127401c400b8022 0x1940b3800f0016 0x1c447814f05e6) (w 0x2a007c03d0002 0xf40078245028a 0x223c0a7800109be 0x632005c8a7000e)) (q (w 0x1bec1b981770076 0x5b429082c1006e 0x441c180030772 0x89c115818a801f) (w 0x9340668009002a 0xd9400781450002 0x441c180cd029e 0x223c00380030772))) (q (q (w 0x1e44388a70016 0x1c12004c3e10025 0x1c324400b800e 0x4e00d831a801f) (w 0x176432982cb0569 0x1a3c0b2833b021a 0x5638d871d09fe 0xd3c01284df0381)) (q (w 0x7432f80b90c9e 0x11dc15c841901f2 0x152c3c687a70e7a 0x16fc2da85b70b72) (w 0x176412687e508b6 0x43405383d907be 0x5e419d80e102ca 0xfa00ac24d002a)))) (q (q (q (w 0xd9437d88af02ee 0x5444180d70037 0x121c2558013114e 0x1494443851f001e) (w 0x1bec10280088027 0xee41b286870dda 0x149424384ab0026 0xbea004c8870a3e)) (q (w 0x3a412882a107a6 0x1aba009c3350932 0x221c44780130012 0x1bf2004c2211062) (w 0x44a00ac64f08ee 0x16fc2a5801509a6 0x14942d5824b08ba 0x66c28f829b049a))) (q (q (w 0x2400581a504ee 0x6a005c4cf1112 0x147c00481a10a4a 0xb2c2994015801e) (w 0x1e9c32786fd0d92 0x20942db84df09f2 0x191c1c282f508ba 0x79c2d584b31102)) (q (w 0x12640f685250002 0x66c443851f002a 0x2c0048011001e 0x972004c6af1062) (w 0x2e0ec82490f12 0xc2001c0030771 0x3e00486ef00d6 0x22a437683730af9))))) (q (q (q (q (w 0x1c42008c1570586 0x440b387270032 0x223c28f86c9001e 0xc0b6852509be) (w 0x2242007c0010012 0x240b6800f0026 0x8844188001110e 0xee4061862e8013)) (q (w 0x90432780490096 0xdcc37e85250dda 0x426f86c90df6 0x2444788870a3e) (w 0xb4c335400f9062 0x401384df028e 0x24a008c499065a 0x6fc11c87bb0352))) (q (q (w 0x3c443832d0022 0x8840048007111e 0x152c059876e800f 0x26163858b0aee) (w 0x1db2007c0070f81 0x15bc2bc82b3044e 0x7c37e8585058e 0x93426f826f000e)) (q (w 0x1b2428f86fb0002 0x4600084df001e 0x137c08780cf0ddd 0x1c00880010027) (w 0x205c00485e8802b 0xa24077862f0dfa 0x177410786ec8033 0x6437e84fb0012)))) (q (q (q (w 0xc33587bf0512 0x1bec28f84df049a 0x4400a88a709be 0x40038017111e) (w 0x4621480288013 0x56000851f0179 0x137c37782050051 0x1c00a87bf114a)) (q (w 0x149428f8009110e 0x40098001111e 0x343354013800e 0x1c000852509be) (w 0x12cc323400d8a3e 0xaec13382cd03e6 0x18c23c8823001a 0x1c4478499004e))) (q (q (w 0x4c28f888704de 0x18c049400d8012 0x5b44478499004e 0x2428f8013001a) (w 0x26000872b110e 0x18ba006c19d0411 0x1242009c60b031e 0x195200ac1cb038a)) (q (w 0x5e04e869103c2 0x6601081e10391 0xd441a5804704f9 0x5a00dc29d0ef6) (w 0x4d401080eb0326 0x38c00d82550502 0x6c425d401782da 0x46c14e80d506a2)))))) (q (q (q (q (q (w 0x62404e876b02ba 0xe0c0b68007002e 0xb432440178012 0x1c3df401d800e) (w 0x860048382803f 0xcf41bc84c504a1 0x12642ac82ab0146 0xa6411182ec8047)) (q (w 0x1bb4454820504c2 0x147c36483730dfa 0x1c00f872b09be 0xfbc00c803d0002) (w 0x20dc00e88870042 0x8bc176401f8002 0x1bf4376860b058e 0x137c28f86c906e6))) (q (q (w 0x4003872b0f7e 0x441b801f007a 0x1b2401586fa803f 0x3c39584df0a3e) (w 0x41cf846b07be 0x223c00f801d034e 0x18bc14783b8804b 0x1cf40ce81af0016)) (q (w 0x151c27185890c9e 0x147c11783730dfa 0x1b2437d86ed0c16 0x439587bf09be) (w 0x1c00f8025007a 0xcba005c01d111e 0x27412a80e303c2 0xe640e4401f82da)))) (q (q (q (w 0x221400e80090706 0x7c06a815d0236 0x400e80df000e 0x3c004800b0706) (w 0x6426f8012803f 0x3c00e888707de 0xe0c00f888f035e 0x3e00080090016)) (q (w 0x1bf429284cb0dd9 0x147c364864f06e6 0x2c001872b09be 0x6a001c00f0002) (w 0x228410e400b832e 0x94410b887b04f6 0x78c0b581e50082 0x96c08d8499064a))) (q (q (w 0x14073854103de 0x208a002c0df111e 0x2204118827b081a 0xcc0ee84b30a3e) (w 0x221424c801503c2 0x34003800b000a 0x8406f8003111e 0x2212002c001003a)) (q (w 0x4010800507de 0x9c1584005803a 0x1bb4008842d0dde 0x1b2432782610dfa) (w 0x1cac3df84df0a3e 0x221c24c8007007a 0x223c00180050002 0x51c2e88202800f))))) (q (w 0x5c04980230582 0x1264003816d0706 0x240018005110e 0x1cac293801d111e) (w 0x2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h87 h95 h97 h103 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2479627 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1038,Z2259,Z3897⟩,⟨Z385,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R Z3982 u87 87)⟩,⟨Z612,(R Z1658 u128 128),Z3003,Z4115⟩,⟨Z787,(R u55 Z1974 55),Z3596,Z787⟩⟩,⟨⟨(R u65 Z128 65),Z1130,(R u125 Z2319 125),Z3919⟩,⟨(R u65 Z446 65),Z1433,Z2682,(R Z4017 u87 87)⟩,⟨Z650,Z1764,(R u127 (R u125 Z3153 125) 127),Z4135⟩,⟨Z809,(R Z2058 u103 103),Z3686,Z809⟩⟩,⟨⟨(R u65 Z221 65),Z1225,Z2368,Z3938⟩,⟨Z519,(R Z1494 u95 95),Z2783,Z4040⟩,⟨Z716,(R u98 Z1839 98),Z3327,Z4158⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2154 98),Z3765,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1323 82),Z2474,Z3960⟩,⟨Z551,Z1542,Z2859,Z4075⟩,⟨Z761,(R u34 Z1917 34),Z3464,Z761⟩,⟨Z951,Z2229,Z3858,Z951⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1072 u87 87),Z2267,Z3903⟩,⟨Z400,Z1401,Z2623,(R Z3994 u103 103)⟩,⟨Z616,(R u34 Z1719 34),(R Z3016 u121 121),Z4119⟩,⟨Z791,Z2016,Z3616,Z791⟩⟩,⟨⟨Z159,(R u55 Z1145 55),Z2332,Z3924⟩,⟨(R u65 Z452 65),Z1440,Z2697,(R (R Z4022 u87 87) u103 103)⟩,⟨Z658,Z1792,(R u127 (R u125 Z3166 125) 127),Z4140⟩,⟨Z813,(R u57 Z2070 57),Z3733,Z813⟩⟩,⟨⟨(R u65 Z232 65),(R Z1231 u87 87),Z2375,(R Z3943 u87 87)⟩,⟨Z529,Z1509,Z2801,(R Z4053 u103 103)⟩,⟨Z721,Z1852,Z3337,Z4164⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2161 98),Z3800,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z308,(R u82 Z1331 82),(R (R Z2485 u111 111) u128 128),Z3966⟩,⟨Z558,(R (R Z1628 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),Z4095⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1936 98),Z3489,(R (R Z775 u95 95) u111 111)⟩,⟨(R Z966 u87 87),Z2235,Z3864,(R Z966 u87 87)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1103 82),Z2275,Z3909⟩,⟨Z405,Z1421,(R (R Z2642 u119 119) u123 123),Z4000⟩,⟨Z622,(R u98 Z1737 98),(R (R Z3093 u59 59) u64 64),Z4124⟩,⟨Z795,Z2031,Z3633,Z795⟩⟩,⟨⟨(R Z190 u66 66),Z1191,Z2343,Z3929⟩,⟨Z498,Z1446,(R u55 Z2716 55),(R Z4026 u87 87)⟩,⟨Z669,(R u34 Z1810 34),(R (R Z3199 u61 61) u64 64),Z4146⟩,⟨Z817,Z2094,Z3741,Z817⟩⟩,⟨⟨(R Z270 u2 2),Z1264,Z2380,Z3950⟩,⟨Z542,Z1527,(R u63 (R u55 Z2811 55) 63),Z4058⟩,⟨Z725,Z1875,Z3399,Z725⟩,⟨(R u82 Z902 82),(R (R Z2196 u47 47) u59 59),Z3823,(R u82 Z902 82)⟩⟩,⟨⟨Z328,(R (R Z1363 u31 31) u59 59),Z2511,Z3972⟩,⟨Z565,Z1643,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4106 u103 103)⟩,⟨Z779,(R u98 Z1944 98),Z3574,Z779⟩,⟨(R u82 Z1000 82),Z2250,Z3874,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1119 82),(R (R Z2300 u47 47) u61 61),Z3914⟩,⟨(R u65 Z434 65),Z1427,Z2678,Z4009⟩,⟨Z645,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3119 u123 123) u128 128),Z4129⟩,⟨Z805,Z2054,Z3651,Z805⟩⟩,⟨⟨(R u1 Z200 1),Z1202,Z2359,Z3933⟩,⟨Z513,(R (R Z1473 u31 31) u61 61),Z2753,(R Z4030 u87 87)⟩,⟨Z695,(R u98 Z1829 98),Z3317,Z4153⟩,⟨Z821,(R u34 Z2137 34),Z3760,Z821⟩⟩,⟨⟨Z282,(R u18 Z1299 18),(R (R Z2456 u47 47) u64 64),Z3955⟩,⟨Z546,Z1538,(R u63 (R u55 Z2821 55) 63),Z4063⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1901 u97 97) u103 103),Z3458,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z910 82),(R (R Z2219 u111 111) u123 123),Z3837,(R u82 Z910 82)⟩⟩,⟨⟨Z353,Z1381,(R u34 (R u18 Z2557 18) 34),Z3977⟩,⟨Z598,(R (R Z1654 u95 95) u128 128),Z2965,(R Z4110 u103 103)⟩,⟨Z783,Z1955,Z3589,Z783⟩,⟨(R u82 Z1010 82),Z2255,Z3879,(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1046,Z2261,Z3899⟩,⟨Z386,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3986⟩,⟨Z613,(R u34 (R u1 Z1663 1) 34),Z3004,Z4116⟩,⟨Z788,(R Z1980 u47 47),Z3613,Z788⟩⟩,⟨⟨(R u65 Z129 65),(R u55 Z1133 55),(R u125 Z2321 125),Z3920⟩,⟨(R u65 Z447 65),Z1437,Z2690,(R Z4018 u87 87)⟩,⟨Z652,Z1769,(R u127 (R u125 Z3154 125) 127),Z4136⟩,⟨Z810,(R Z2059 u103 103),Z3716,Z810⟩⟩,⟨⟨(R u65 Z225 65),Z1226,Z2369,Z3939⟩,⟨Z522,Z1500,Z2793,Z4041⟩,⟨Z718,(R u98 Z1840 98),Z3328,Z4160⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2157 98),Z3773,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z300,(R u82 Z1325 82),Z2479,Z3962⟩,⟨Z555,Z1546,(R u55 Z2863 55),Z4078⟩,⟨(R Z772 u111 111),(R u34 Z1918 34),Z3465,(R Z772 u111 111)⟩,⟨Z952,Z2230,Z3859,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1083 18),Z2268,(R Z3906 u103 103)⟩,⟨Z401,Z1403,Z2624,Z3995⟩,⟨Z617,(R u34 (R Z1729 u2 2) 34),Z3071,Z4120⟩,⟨Z792,Z2019,Z3619,Z792⟩⟩,⟨⟨Z172,(R u55 Z1148 55),Z2333,Z3925⟩,⟨(R Z484 u2 2),Z1441,Z2700,(R Z4023 u87 87)⟩,⟨Z659,(R (R Z1794 u97 97) u103 103),(R u125 (R Z3175 u121 121) 125),Z4142⟩,⟨Z814,(R u57 Z2076 57),Z3735,Z814⟩⟩,⟨⟨(R u65 Z233 65),Z1235,Z2376,Z3945⟩,⟨Z530,Z1510,Z2804,Z4054⟩,⟨Z722,Z1854,Z3339,Z4167⟩,⟨(R u82 (R u65 Z866 65) 82),Z2170,Z3813,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z309,(R u82 Z1332 82),(R (R Z2486 u111 111) u128 128),(R Z3969 u103 103)⟩,⟨Z559,(R (R Z1629 u31 31) u64 64),(R (R Z2910 u119 119) u128 128),(R Z4103 u103 103)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1938 98),Z3496,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z985 18),Z2240,Z3866,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1113 82),Z2276,Z3911⟩,⟨(R u1 Z408 1),Z1424,(R (R Z2646 u119 119) u123 123),Z4004⟩,⟨Z628,(R u98 Z1739 98),(R (R Z3094 u59 59) u64 64),Z4126⟩,⟨Z796,Z2051,Z3635,Z796⟩⟩,⟨⟨(R Z191 u66 66),Z1192,Z2345,Z3930⟩,⟨(R Z509 u66 66),(R (R Z1469 u31 31) u61 61),(R u125 Z2731 125),(R Z4027 u87 87)⟩,⟨Z670,(R u98 Z1826 98),(R (R Z3200 u61 61) u64 64),Z4149⟩,⟨Z818,Z2103,Z3756,Z818⟩⟩,⟨⟨Z275,Z1267,Z2435,Z3951⟩,⟨Z543,Z1528,(R u63 (R u55 Z2814 55) 63),Z4059⟩,⟨Z726,Z1887,Z3417,Z726⟩,⟨(R u82 Z903 82),Z2205,Z3830,(R u82 Z903 82)⟩⟩,⟨⟨Z331,(R (R Z1364 u31 31) u59 59),(R (R Z2538 u97 97) u121 121),Z3974⟩,⟨Z575,Z1644,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z4107 u103 103)⟩,⟨Z780,(R u98 Z1948 98),Z3575,Z780⟩,⟨(R u82 Z1007 82),Z2252,Z3875,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1120 82),(R (R Z2302 u47 47) u61 61),Z3916⟩,⟨(R u65 Z437 65),Z1429,Z2679,Z4010⟩,⟨Z646,Z1746,(R (R Z3120 u123 123) u128 128),Z4131⟩,⟨Z806,Z2055,Z3670,Z806⟩⟩,⟨⟨(R u1 Z206 1),Z1222,Z2362,Z3934⟩,⟨Z516,(R u125 Z1480 125),Z2776,(R Z4032 u87 87)⟩,⟨Z703,(R u98 Z1836 98),Z3318,Z4154⟩,⟨Z822,(R u98 Z2145 98),Z3762,Z822⟩⟩,⟨⟨Z287,(R u82 Z1316 82),(R (R Z2458 u47 47) u64 64),Z3956⟩,⟨Z547,Z1539,(R u63 (R u55 Z2823 55) 63),(R Z4067 u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),Z1905,Z3460,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z912 82),(R (R Z2221 u111 111) u123 123),Z3840,(R u82 Z912 82)⟩⟩,⟨⟨Z377,(R Z1388 u95 95),(R u34 (R u18 Z2560 18) 34),Z3979⟩,⟨Z605,(R (R Z1655 u95 95) u128 128),(R u57 Z2966 57),(R Z4112 u103 103)⟩,⟨Z784,(R u55 Z1961 55),Z3591,Z784⟩,⟨(R u82 Z1011 82),Z2256,Z3881,(R u82 Z1011 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1059,Z2262,(R Z3900 u87 87)⟩,⟨Z391,Z1394,(R u98 (R u82 Z2587 82) 98),Z3988⟩,⟨Z614,(R u34 (R u1 Z1666 1) 34),Z3007,Z4117⟩,⟨Z789,Z2011,Z3614,Z789⟩⟩,⟨⟨(R u65 Z130 65),(R u55 Z1139 55),(R Z2324 u111 111),Z3921⟩,⟨(R u65 Z449 65),Z1438,Z2691,(R Z4019 u87 87)⟩,⟨Z656,Z1780,(R u127 (R u125 Z3164 125) 127),Z4137⟩,⟨Z811,(R Z2060 u103 103),Z3718,Z811⟩⟩,⟨⟨(R u65 Z227 65),Z1228,Z2370,Z3940⟩,⟨Z524,Z1503,Z2794,Z4046⟩,⟨Z719,(R u98 Z1841 98),Z3331,Z4161⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2158 98),Z3774,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z304,(R u82 Z1328 82),(R (R Z2482 u111 111) u128 128),(R Z3963 u87 87)⟩,⟨Z556,Z1551,(R (R Z2906 u119 119) u128 128),(R Z4079 u103 103)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1924 34),Z3467,(R (R Z773 u95 95) u111 111)⟩,⟨Z963,Z2231,Z3860,Z963⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1094 18),Z2271,Z3907⟩,⟨Z403,Z1404,Z2630,Z3996⟩,⟨Z618,(R u98 Z1735 98),Z3087,Z4122⟩,⟨Z793,Z2020,Z3620,Z793⟩⟩,⟨⟨Z176,Z1182,Z2339,Z3926⟩,⟨Z486,Z1442,(R u55 Z2704 55),(R Z4024 u87 87)⟩,⟨Z667,(R (R Z1795 u97 97) u103 103),Z3177,Z4144⟩,⟨Z815,(R u57 Z2083 57),Z3737,Z815⟩⟩,⟨⟨(R u65 Z237 65),(R u57 Z1248 57),Z2378,Z3946⟩,⟨Z531,Z1513,Z2805,Z4055⟩,⟨Z723,Z1866,Z3341,Z723⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2191 u47 47) u59 59),Z3816,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z310,Z1337,(R Z2487 u128 128),Z3970⟩,⟨Z560,(R (R Z1630 u31 31) u64 64),(R Z2911 u128 128),(R Z4104 u103 103)⟩,⟨Z777,(R u98 Z1942 98),Z3525,Z777⟩,⟨(R u82 Z997 82),Z2242,Z3868,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1114 82),(R (R Z2297 u47 47) u61 61),Z3912⟩,⟨(R u1 Z417 1),Z1425,Z2647,Z4006⟩,⟨Z633,(R u98 Z1740 98),(R (R Z3096 u59 59) u64 64),Z4127⟩,⟨Z797,Z2052,Z3639,Z797⟩⟩,⟨⟨(R u1 Z195 1),Z1196,Z2356,Z3931⟩,⟨(R Z510 u66 66),(R (R Z1470 u31 31) u61 61),(R u125 Z2743 125),(R Z4028 u87 87)⟩,⟨Z671,(R u98 Z1827 98),(R (R Z3201 u61 61) u64 64),Z4150⟩,⟨Z819,(R (R Z2115 u97 97) u121 121),Z3758,Z819⟩⟩,⟨⟨Z276,(R Z1286 u121 121),Z2448,Z3952⟩,⟨Z544,Z1529,(R u63 (R u55 Z2815 55) 63),Z4060⟩,⟨Z735,Z1888,Z3439,Z735⟩,⟨(R u82 Z906 82),(R (R Z2217 u111 111) u123 123),Z3833,(R u82 Z906 82)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z1367 u31 31) u59 59),(R (R Z2539 u97 97) u121 121),Z3975⟩,⟨Z587,Z1649,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z4108 u103 103)⟩,⟨Z781,(R u98 Z1949 98),Z3578,Z781⟩,⟨(R u82 Z1008 82),Z2253,Z3876,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1121 82),(R u125 Z2308 125),Z3917⟩,⟨(R u65 Z440 65),Z1430,Z2680,Z4014⟩,⟨Z647,Z1751,(R (R Z3122 u123 123) u128 128),Z4132⟩,⟨Z807,Z2056,Z3680,Z807⟩⟩,⟨⟨(R u1 Z207 1),Z1223,Z2364,Z3935⟩,⟨Z517,(R u125 Z1483 125),Z2781,(R Z4033 u87 87)⟩,⟨Z704,(R u98 Z1837 98),Z3321,Z4156⟩,⟨Z823,(R u98 Z2148 98),Z3763,Z823⟩⟩,⟨⟨Z288,(R u82 Z1319 82),(R (R Z2459 u47 47) u64 64),Z3957⟩,⟨Z548,Z1540,(R u63 (R u55 Z2824 55) 63),Z4070⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1906 34),Z3462,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2222 u111 111) u123 123),Z3841,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z378,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3980⟩,⟨Z607,(R (R Z1656 u95 95) u128 128),(R u57 Z2971 57),(R Z4113 u103 103)⟩,⟨Z785,(R u55 Z1964 55),Z3593,Z785⟩,⟨(R u82 Z1012 82),Z2257,Z3895,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1070 u87 87),Z2266,Z3902⟩,⟨Z399,Z1398,Z2594,(R Z3993 u103 103)⟩,⟨Z615,(R u34 (R u1 Z1669 1) 34),(R Z3012 u121 121),Z4118⟩,⟨Z790,Z2013,Z3615,Z790⟩⟩,⟨⟨Z146,(R u55 Z1142 55),Z2329,(R Z3922 u87 87)⟩,⟨(R u65 Z450 65),Z1439,Z2696,(R Z4020 u87 87)⟩,⟨Z657,Z1781,(R u127 (R u125 Z3165 125) 127),Z4139⟩,⟨Z812,Z2064,Z3719,Z812⟩⟩,⟨⟨(R u65 Z231 65),(R Z1229 u87 87),Z2374,Z3942⟩,⟨Z525,Z1504,Z2795,Z4049⟩,⟨Z720,Z1850,Z3333,Z4163⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2160 98),Z3794,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z307,(R u82 Z1329 82),(R (R Z2484 u111 111) u128 128),Z3965⟩,⟨Z557,Z1606,(R (R Z2907 u119 119) u128 128),Z4081⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1932 98),Z3488,(R (R Z774 u95 95) u111 111)⟩,⟨(R Z964 u87 87),Z2233,Z3861,(R Z964 u87 87)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1095 18),Z2273,Z3908⟩,⟨Z404,Z1413,(R (R Z2641 u119 119) u123 123),Z3998⟩,⟨Z621,(R u98 Z1736 98),(R (R Z3092 u59 59) u64 64),Z4123⟩,⟨Z794,Z2021,Z3632,Z794⟩⟩,⟨⟨Z184,Z1190,Z2341,(R Z3928 u103 103)⟩,⟨Z497,Z1444,Z2706,(R Z4025 u87 87)⟩,⟨Z668,(R u34 Z1803 34),(R (R Z3198 u61 61) u64 64),Z4145⟩,⟨Z816,Z2091,Z3739,Z816⟩⟩,⟨⟨(R u65 Z238 65),Z1262,Z2379,(R Z3949 u103 103)⟩,⟨Z539,Z1516,(R u63 (R u55 Z2808 55) 63),Z4056⟩,⟨Z724,Z1867,Z3375,Z724⟩,⟨(R u82 Z901 82),(R (R Z2193 u47 47) u59 59),Z3817,(R u82 Z901 82)⟩⟩,⟨⟨Z320,Z1341,Z2488,Z3971⟩,⟨Z562,(R (R Z1631 u31 31) u64 64),(R u57 Z2922 57),(R Z4105 u103 103)⟩,⟨Z778,(R u98 Z1943 98),Z3572,Z778⟩,⟨(R u82 Z998 82),Z2243,Z3873,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1115 82),(R (R Z2299 u47 47) u61 61),Z3913⟩,⟨(R u1 Z423 1),Z1426,Z2670,Z4008⟩,⟨Z634,(R u98 Z1742 98),(R (R Z3118 u123 123) u128 128),Z4128⟩,⟨Z804,Z2053,Z3641,Z804⟩⟩,⟨⟨(R u1 Z199 1),Z1199,Z2357,Z3932⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),(R Z2749 u119 119),(R Z4029 u87 87)⟩,⟨Z694,(R u98 Z1828 98),Z3221,Z4152⟩,⟨Z820,Z2117,Z3759,Z820⟩⟩,⟨⟨Z277,(R Z1287 u121 121),Z2453,Z3954⟩,⟨Z545,Z1530,(R u63 (R u55 Z2820 55) 63),Z4061⟩,⟨(R Z746 u47 47),(R (R Z1900 u97 97) u103 103),Z3456,(R Z746 u47 47)⟩,⟨(R u82 Z907 82),(R Z2218 u111 111),Z3835,(R u82 Z907 82)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z1370,(R u34 (R u18 Z2551 18) 34),Z3976⟩,⟨Z594,(R Z1653 u95 95),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z4109 u103 103)⟩,⟨Z782,(R u98 Z1950 98),Z3579,Z782⟩,⟨(R u82 Z1009 82),Z2254,Z3878,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1126,Z2309,Z3918⟩,⟨(R u65 Z443 65),Z1432,Z2681,Z4016⟩,⟨Z648,Z1763,(R u127 (R u125 Z3152 125) 127),Z4134⟩,⟨Z808,Z2057,Z3684,Z808⟩⟩,⟨⟨(R u1 Z212 1),Z1224,Z2367,Z3936⟩,⟨Z518,(R u125 Z1492 125),Z2782,(R Z4038 u103 103)⟩,⟨Z715,(R u98 Z1838 98),Z3323,Z4157⟩,⟨Z825,(R u98 Z2152 98),Z3764,Z825⟩⟩,⟨⟨Z293,(R u82 Z1322 82),(R (R Z2460 u47 47) u64 64),Z3959⟩,⟨Z550,Z1541,(R u63 (R u55 Z2826 55) 63),Z4072⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1911 34),Z3463,(R (R Z750 u31 31) u47 47)⟩,⟨Z922,Z2223,Z3854,Z922⟩⟩,⟨⟨Z383,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),(R Z3981 u87 87)⟩,⟨Z611,(R (R Z1657 u95 95) u128 128),(R u57 Z2972 57),Z4114⟩,⟨Z786,(R u55 Z1970 55),Z3595,Z786⟩,⟨Z1023,Z2258,Z3896,Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
