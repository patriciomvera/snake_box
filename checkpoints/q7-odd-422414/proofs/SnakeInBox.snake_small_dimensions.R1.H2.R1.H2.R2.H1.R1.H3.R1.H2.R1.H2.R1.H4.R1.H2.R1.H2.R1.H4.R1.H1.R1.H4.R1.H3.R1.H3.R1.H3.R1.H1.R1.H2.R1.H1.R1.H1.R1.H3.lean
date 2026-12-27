import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2515420 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 126456051843126) (lf 141838208024582) (lf 141838208024582)) (lf 15637815465) (lf 62127843434513) (lf 203417436569650)) (node (lf 13892968607) (lf 1466419) (lf 972895731106496662) (lf 3211529)) (node (lf 7969714099905612644488) (lf 11584834534455803985946) (lf 105181121517887267174711324) (lf 3539279)) (node (lf 18144022470681) (lf 7047159881) (lf 66527500755017) (lf 3441021))) (node (node (node (lf 13355901063) (lf 1884262) (lf 13355901063) (lf 13355901063)) (lf 102815948431499) (lf 132506252353737) (lf 66528306077785)) (node (lf 5570256915) (lf 7852236853) (lf 103972048106303450790821912) (lf 3277089)) (node (lf 32437673615371) (lf 139100906021045) (lf 9298167940976408625308) (lf 3244381)) (node (lf 123705863954585) (lf 50033081278475) (lf 59930564976683) (lf 123154966773776))) (node (node (node (lf 10403029131) (lf 128657222615126) (lf 10403029131) (lf 10403029131)) (lf 11611234445) (lf 14631469267) (lf 68726792364093)) (node (lf 47832446984211) (lf 11437260579116744491030) (lf 51133398212635) (lf 3522863)) (node (lf 120409073868939) (lf 1679561) (lf 12986944728738600452128) (lf 3178857)) (node (lf 56628003282983) (lf 1053962173263995018) (lf 68726792478797) (lf 136349643374616))) (node (node (node (lf 918828891648401546) (lf 136354877866086) (lf 918828891648401546) (lf 918828891648401546)) (lf 1450033) (lf 16443416725) (lf 1974497)) (node (lf 819742003801809030) (lf 11511025036863824265240) (lf 53332555817045) (lf 3178821)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 1917155) (lf 3359091)) (node (lf 1035923583082487942) (lf 8707854109071898132620) (lf 1080994218401956012) (lf 117658348077086)))) (node (node (node (node (lf 2617319431) (lf 138550679928886) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 62128917192721) (lf 8389599349)) (node (lf 927837191354318982) (lf 32439284424723) (lf 53332287348821) (lf 3490065)) (node (lf 7969822190145161560200) (lf 102816351084699) (lf 123709890977949) (lf 3408215)) (node (lf 53328528793625) (lf 15638012103) (lf 13282160193960348811304) (lf 3408255))) (node (node (node (lf 9740205152083657170950) (lf 2064508) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129204361715851) (lf 8855446076609906966728) (lf 1693419988130267192)) (node (lf 116560313385109) (lf 16443154611) (lf 123709622509769) (lf 3227941)) (node (lf 50031738707979) (lf 139100905906333) (lf 6510338079) (lf 3408225)) (node (lf 123705863938193) (lf 120410416455883) (lf 1630361895557480490) (lf 136349106503696))) (node (node (node (lf 1400971) (lf 126458467762266) (lf 1400971) (lf 1400971)) (lf 12684992653) (lf 7852433491) (lf 1711436585126035516)) (node (lf 47832446984199) (lf 828762948696850582) (lf 12765570287955624935450) (lf 3326259)) (node (lf 981886983952621706) (lf 1630279) (lf 15101305041) (lf 3391851)) (node (lf 56628003266567) (lf 6241787981) (lf 68726792233005) (lf 1277980))) (node (node (node (lf 10671497351) (lf 138554169589866) (lf 10671497351) (lf 10671497351)) (lf 11216124826914660876304) (lf 48934106488855) (lf 3195139)) (node (lf 31337759301641) (lf 101717107875993) (lf 68725718605909) (lf 3293509)) (node (lf 1302559) (lf 127007486173319) (lf 1612345848116297798) (lf 3506547)) (node (lf 3288670247) (lf 1504253957957607494) (lf 62129722695729) (lf 128653464518686)))) (node (node (node (node (lf 1122439) (lf 126456320278586) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 123709085573321) (lf 8389566517)) (node (lf 10035389081661512712200) (lf 102266796671155) (lf 53332287348761) (lf 3326235)) (node (lf 32437673631771) (lf 103366643761306) (lf 121510733389981) (lf 3539287)) (node (lf 53328528777233) (lf 15638143177) (lf 132506789404873) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 126457662455886) (lf 110511187435657) (lf 110511187435657)) (lf 3288703019) (lf 5839167571) (lf 16712016057)) (node (lf 47830433718291) (lf 16443220149) (lf 119311441666201) (lf 3326247)) (node (lf 102815008792731) (lf 4228341807) (lf 6376054863) (lf 3514795)) (node (lf 1008894837687255184) (lf 120410282221707) (lf 129758144512170) (lf 100065759117336))) (node (node (node (lf 13624500363) (lf 138553095848026) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 14564368595) (lf 1139544861982818492)) (node (lf 118208171548823) (lf 101167352037526) (lf 120410684874907) (lf 3522871)) (node (lf 51129237069837) (lf 56630687948871) (lf 123709622460577) (lf 3285391)) (node (lf 127005338443943) (lf 14027432139) (lf 132507057873101) (lf 123155772080156))) (node (node (lf 13892837521) (lf 132503030849705) (lf 12617996333166656798742) (lf 3326211)) (node (lf 48932092846089) (lf 1116994424494424216) (lf 68725718605853) (lf 3342663)) (node (lf 86441664369572614550798358) (lf 1035945575462789254) (lf 127558852821190) (lf 3408249)) (node (lf 3825606697) (lf 114363102478534) (lf 1657386792259289136) (lf 1425454)))) (node (node (node (node (lf 1237127) (lf 1687630) (lf 1237127) (lf 1237127)) (lf 10994520702001000833034) (lf 123709085573265) (lf 138555110105268)) (node (lf 1812127763) (lf 4094074931) (lf 66526426865689) (lf 3473695)) (node (lf 50029725442059) (lf 68723570860085) (lf 139103053717661) (lf 3440987)) (node (lf 88521357631641) (lf 50033081294923) (lf 136904835670185) (lf 100065222246416))) (node (node (node (lf 2885902347) (lf 138552290541646) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 6107586579) (lf 2072701)) (node (lf 47830433718279) (lf 30239992635415) (lf 9150593986187843240136) (lf 3408175)) (node (lf 120409073885339) (lf 4228243487) (lf 53332555800609) (lf 3342691)) (node (lf 1482925) (lf 129206509461643) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 112711552835723) (lf 136354475212896) (lf 112711552835723) (lf 112711552835723)) (lf 1360121175547961382) (lf 14832836821) (lf 2072817)) (node (lf 100615985488007) (lf 66524279136297) (lf 120960977551514) (lf 3391803)) (node (lf 121508719763613) (lf 12027736546106405347334) (lf 1859683) (lf 3457393)) (node (lf 127005875364007) (lf 15906513101) (lf 130307900154029) (lf 138548935098396))) (node (node (lf 13892968587) (lf 1080961229026328744) (lf 118211661586583) (lf 3482023)) (node (lf 119307280490633) (lf 33539064422427) (lf 53332555702301) (lf 3408207)) (node (lf 88521357615255) (lf 7047028807) (lf 1908841) (lf 3219847)) (node (lf 12416524455) (lf 53331750412361) (lf 7852548147) (lf 113261912113206))))) (node (node (node (node (node (lf 1138823) (lf 128655075131446) (lf 1138823) (lf 1138823)) (lf 12416524425) (lf 62128917192781) (lf 203417436438578)) (node (lf 783713206245867654) (lf 32439284441139) (lf 118761685827734) (lf 3326221)) (node (lf 7969822190145161576596) (lf 11584834533905444192282) (lf 123709890978005) (lf 3162451)) (node (lf 18144022470673) (lf 5973286921) (lf 66527500754985) (lf 3539325))) (node (node (node (lf 13356032135) (lf 1917034) (lf 13356032135) (lf 13356032135)) (lf 129205167038635) (lf 123709085524113) (lf 66528306077753)) (node (lf 5570453523) (lf 12416622771) (lf 123709622509781) (lf 3293473)) (node (lf 50029859659787) (lf 103916399599773) (lf 6510338139) (lf 3342685)) (node (lf 123705863954577) (lf 58829979607051) (lf 1630362445917470794) (lf 126453501706256))) (node (node (node (lf 11476770955) (lf 136353804124246) (lf 11476770955) (lf 11476770955)) (lf 15906218155) (lf 14631485651) (lf 1711436585663037532)) (node (lf 30238650327047) (lf 101717107957927) (lf 50033349713947) (lf 3244337)) (node (lf 981871590655615114) (lf 1745097) (lf 12986944728738332016672) (lf 3211625)) (node (lf 56628540153895) (lf 1053962173398212746) (lf 68726792478765) (lf 138548666662936))) (node (node (node (lf 10671497355) (lf 138553901154406) (lf 10671497355) (lf 10671497355)) (lf 62125695688749) (lf 9003002018649834406036) (lf 138555110064352)) (node (lf 963857191877664902) (lf 11511308765289616048152) (lf 53332555817037) (lf 3195205)) (node (lf 8117414157133615939724) (lf 118210990497927) (lf 1892455) (lf 3391859)) (node (lf 1035927981128999046) (lf 1695823) (lf 1135037413930401964) (lf 119857371365406)))) (node (node (node (node (lf 2617434119) (lf 1523770) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 123709085573325) (lf 8121131093)) (node (lf 927837191354269830) (lf 3959873587) (lf 66526426882133) (lf 3522833)) (node (lf 1269787) (lf 846779546229620890) (lf 139103053766869) (lf 3424599)) (node (lf 53328528793617) (lf 13490512009) (lf 13282196222757367775272) (lf 3441023))) (node (node (node (lf 84122371432583) (lf 117661569302606) (lf 84122371432583) (lf 84122371432583)) (lf 129205167022219) (lf 8855378520966094717072) (lf 1693419988130136120)) (node (lf 116560313417877) (lf 12685090997) (lf 136904298930391) (lf 3309861)) (node (lf 85231410240267290920763402) (lf 1135011022429913260) (lf 6376087639) (lf 3440993)) (node (lf 123705863905425) (lf 129206509478091) (lf 130307900137643) (lf 138548129792016))) (node (node (node (lf 1663115) (lf 128657491050586) (lf 1663115) (lf 1663115)) (lf 15906349229) (lf 6241853525) (lf 16980484285)) (node (lf 84023517546404981246148614) (lf 101167352135846) (lf 12765570287405265141786) (lf 3359031)) (node (lf 1286173) (lf 47834058006599) (lf 123709890896033) (lf 3457387)) (node (lf 10847144907794660253702) (lf 7315529805) (lf 13429734148749316948012) (lf 113260167282716))) (node (node (node (lf 11745239175) (lf 138554572243056) (lf 11745239175) (lf 11745239175)) (lf 97318524526737) (lf 47834326425623) (lf 3227907)) (node (lf 48929945346057) (lf 136901614297257) (lf 51133398294557) (lf 3342661)) (node (lf 18144022454295) (lf 127008023044231) (lf 1612345848116297766) (lf 3539315)) (node (lf 3825541159) (lf 1504253957890457670) (lf 1657386792527921232) (lf 131951999451166)))) (node (node (node (node (lf 10134560903) (lf 131953878499386) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 132505178595529) (lf 68727597867093)) (node (lf 10035389090458612408332) (lf 12215287987) (lf 66526426882121) (lf 3359007)) (node (lf 50029859676187) (lf 846779546229620890) (lf 139103053766813) (lf 3211609)) (node (lf 53328528744465) (lf 15638012041) (lf 132506789404841) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 128656685744206) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094009387) (lf 6107603027) (lf 16711884985)) (node (lf 17044108140551) (lf 1499191) (lf 136903762043033) (lf 3162411)) (node (lf 120407194837147) (lf 4228341791) (lf 6376054815) (lf 3539297)) (node (lf 160532187676712) (lf 129206375243915) (lf 1062978719843958954) (lf 102264782405656))) (node (node (node (lf 9887797121271134789642) (lf 126458870415456) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 26941189349415) (lf 14832804051) (lf 778303)) (node (lf 100615582834823) (lf 100617260679318) (lf 120960977617098) (lf 3211577)) (node (lf 51131384569883) (lf 47834057990151) (lf 15101272225) (lf 3375473)) (node (lf 100616656707719) (lf 14832738507) (lf 132507057873069) (lf 126454307012636))) (node (node (lf 13892968593) (lf 132503030849681) (lf 12617996332616565440534) (lf 3350935)) (node (lf 84122774184073) (lf 1531963) (lf 68725987057749) (lf 3244363)) (node (lf 10551960982613844549658) (lf 1646665) (lf 127558852821158) (lf 3424633)) (node (lf 7046832169) (lf 1712209) (lf 132507057856689) (lf 123156980039726)))) (node (node (node (node (lf 1368199) (lf 1753174) (lf 1368199) (lf 1368199)) (lf 10994736881380184383498) (lf 132505178595473) (lf 136355885252788)) (node (lf 3422740499) (lf 7852171315) (lf 66526963769417) (lf 3490079)) (node (lf 50031738724379) (lf 68723570860077) (lf 139103053652125) (lf 3473755)) (node (lf 88521357631633) (lf 58829174317131) (lf 1117020816129196200) (lf 1179664))) (node (node (node (lf 5033385995) (lf 119861129461846) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 12470404365078758055954) (lf 68727329366109)) (node (lf 47832447000599) (lf 11437260579666835947558) (lf 9150593986187708924056) (lf 3440943)) (node (lf 102815008776331) (lf 630857) (lf 53332555735073) (lf 3359079)) (node (lf 12081004712) (lf 129207314768011) (lf 68727060930667) (lf 119856968712216))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 1360121175480811558) (lf 14564368533) (lf 2072801)) (node (lf 118208171532423) (lf 66524279136281) (lf 990912328639266970) (lf 3522875)) (node (lf 121508719730837) (lf 12027736550504451858438) (lf 7181492323) (lf 3482023)) (node (lf 127005338427527) (lf 14027432077) (lf 139104396091565) (lf 100066161770526))) (node (node (lf 11745353863) (lf 1080961229026328720) (lf 118761685926086) (lf 3514795)) (node (lf 119309428007061) (lf 32439015923739) (lf 68725987057693) (lf 3440975)) (node (lf 10805829787) (lf 4899528713) (lf 66528037642343) (lf 3375485)) (node (lf 11342766217) (lf 62127843434569) (lf 7852417075) (lf 117659958689846))))) (node (node (node (node (node (lf 1130630) (lf 131953610063926) (lf 1130630) (lf 1130630)) (lf 15637881001) (lf 53331750395921) (lf 203416228479026)) (node (lf 927837190414745734) (lf 3691421747) (lf 118211594469526) (lf 3375377)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 123709890977997) (lf 3342675)) (node (lf 53328528793629) (lf 14027399367) (lf 66528037642313) (lf 3359103))) (node (node (node (lf 13745036271623) (lf 1966192) (lf 13745036271623) (lf 13745036271623)) (lf 102816082649227) (lf 132505178546321) (lf 66528305946681)) (node (lf 99516339658901) (lf 12685058227) (lf 136903762043093) (lf 3178789)) (node (lf 50031738740763) (lf 139100906021037) (lf 6510338135) (lf 3318163)) (node (lf 88521223381137) (lf 12175328513094859710474) (lf 1630362445917470762) (lf 128652524994576))) (node (node (node (lf 13624254603) (lf 138552827412566) (lf 13624254603) (lf 13624254603)) (lf 12685025453) (lf 5973385299) (lf 1711436585663037500)) (node (lf 47830836371463) (lf 101717107957911) (lf 12765570287955625001034) (lf 3277107)) (node (lf 981886983952629915) (lf 1745101) (lf 12986944727638820388896) (lf 3309929)) (node (lf 30239724199943) (lf 5436448843) (lf 68727060930637) (lf 86871887822876))) (node (node (node (lf 11745239179) (lf 131957099724906) (lf 11745239179) (lf 11745239179)) (lf 62125695688745) (lf 1761367) (lf 3162371)) (node (lf 963870386419851398) (lf 101717107974297) (lf 68725987057755) (lf 3227973)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 57731273482279) (lf 3424627)) (node (lf 1035927981531652230) (lf 12322848423588720623686) (lf 1135039063399170220) (lf 123155906297886)))) (node (node (node (node (lf 4764917767) (lf 119859250413626) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 132505178595533) (lf 8121131061)) (node (lf 1187857) (lf 11289668611578937106450) (lf 53332287348809) (lf 3326231)) (node (lf 17044376608787) (lf 103366643826858) (lf 121510733455517) (lf 3473751)) (node (lf 18143888220177) (lf 14564335817) (lf 13282196226605859799080) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 119860592590926) (lf 92919001325703) (lf 92919001325703)) (lf 837765199746654346) (lf 8855446076609772716176) (lf 1693419987324829752)) (node (lf 1237015) (lf 12416622741) (lf 123709622509721) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 1135011022027194524) (lf 6376087631) (lf 3473761)) (node (lf 1008894837821505680) (lf 113813212455051) (lf 129207851638955) (lf 85772107743256))) (node (node (node (lf 11476885643) (lf 131956025983066) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 7852466261) (lf 16980353213)) (node (lf 87421443301511) (lf 101167352135830) (lf 121510733439179) (lf 3408183)) (node (lf 33537319477275) (lf 56630151028807) (lf 15101304993) (lf 3244397)) (node (lf 10847144912192706764806) (lf 7315628109) (lf 13429788191944845393964) (lf 117658213859356))) (node (node (node (lf 13892722823) (lf 138555109113976) (lf 13892722823) (lf 13892722823)) (lf 132503030849709) (lf 12617996333166656897094) (lf 3260675)) (node (lf 48932092846103) (lf 136901614297241) (lf 68725718605901) (lf 3162439)) (node (lf 34636696870935) (lf 963883583378350214) (lf 1612345848116068390) (lf 3252619)) (node (lf 2751782921) (lf 14027448523) (lf 1657386792527921200) (lf 136350046027806)))) (node (node (node (node (lf 11208302727) (lf 136351925076026) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 114912858284177) (lf 68727597867061)) (node (lf 10035389090458612408328) (lf 12483723443) (lf 66526426882073) (lf 3408159)) (node (lf 32437539397651) (lf 102816283967642) (lf 123709890928797) (lf 3359067)) (node (lf 10625473221738958618640) (lf 8560262142083443769480) (lf 136904835915945) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 131955220676686) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234859) (lf 6107619411) (lf 136904835801273)) (node (lf 30238650343447) (lf 31339772796951) (lf 123709622493337) (lf 3309867)) (node (lf 102814874558603) (lf 4228309039) (lf 6375989279) (lf 3162467)) (node (lf 1417385) (lf 129207314800843) (lf 129758144315562) (lf 1245208))) (node (node (node (lf 86321394720907) (lf 128657893703776) (lf 86321394720907) (lf 86321394720907)) (lf 11142112670088899674150) (lf 16443416787) (lf 25636356158)) (node (lf 118207768879239) (lf 1515577) (lf 990912328639266970) (lf 3277113)) (node (lf 51131384602653) (lf 56630151012359) (lf 15101206689) (lf 3408241)) (node (lf 127005875314855) (lf 15906480331) (lf 139104127639757) (lf 128653330300956))) (node (node (lf 11745353867) (lf 132503030833297) (lf 119311441748119) (lf 3416479)) (node (lf 119307280507029) (lf 33539064487979) (lf 53332555767837) (lf 3342667)) (node (lf 10551960982613844549654) (lf 5436416071) (lf 127558852591782) (lf 3449251)) (node (lf 7046897705) (lf 53331750412365) (lf 16175177905) (lf 102266795671606)))) (node (node (node (node (lf 1630343) (lf 1785946) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 123709085556881) (lf 138554908508340)) (node (lf 5570224147) (lf 4094107701) (lf 66526963769369) (lf 3522847)) (node (lf 32437673615379) (lf 68723570860061) (lf 9298167940976811344076) (lf 3490139)) (node (lf 123705863954589) (lf 58829979623499) (lf 1117024664621220008) (lf 113259361976336))) (node (node (node (lf 5033517067) (lf 123159664394326) (lf 5033517067) (lf 5033517067)) (lf 11879686315) (lf 120410953392339) (lf 68727329366077)) (node (lf 30238650327059) (lf 11437260579666835947542) (lf 1794139) (lf 3457327)) (node (lf 120407194820747) (lf 696397) (lf 12986944728738600517712) (lf 3424615)) (node (lf 1368103) (lf 981897982156300426) (lf 62129722712141) (lf 123155503644696))) (node (node (node (lf 112710479126669) (lf 128658296356966) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 16443482325) (lf 2040049)) (node (lf 118209782210711) (lf 66524279119897) (lf 120410617757850) (lf 3350935)) (node (lf 6936696433977169445004) (lf 118211393167559) (lf 194620672491619) (lf 3506545)) (node (lf 127005875298439) (lf 15906611405) (lf 132507057627309) (lf 1294366))) (node (node (lf 13892837511) (lf 1080961229026295952) (lf 972895731106496662) (lf 3547567)) (node (lf 119309428072601) (lf 11584834534455804051498) (lf 68725718556701) (lf 3457359)) (node (lf 87971601793174) (lf 5973352521) (lf 62129454243913) (lf 3391869)) (node (lf 15637749927) (lf 62128917192783) (lf 6644457523) (lf 119858981978166))))) (node (node (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 62128917192777) (lf 2007157)) (node (lf 927837191354318986) (lf 3959857203) (lf 1777753) (lf 3408145)) (node (lf 7969822190145161576584) (lf 103916399648923) (lf 139103322218715) (lf 3359063)) (node (lf 18144022437905) (lf 14564270279) (lf 66528037642281) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 2031736) (lf 40133852274697) (lf 40133852274697)) (lf 129205167055019) (lf 132506252353681) (lf 1693419988130267224)) (node (lf 117108525703317) (lf 12148170901) (lf 119311441764505) (lf 3195173)) (node (lf 50031738707987) (lf 139100906021021) (lf 6510338127) (lf 3375457)) (node (lf 123705863938201) (lf 12175328519691929477130) (lf 1630362445917274154) (lf 131951059927056))) (node (node (node (lf 1269899) (lf 123159932829786) (lf 1269899) (lf 1269899)) (lf 15906250925) (lf 6241820755) (lf 1711436585662906428)) (node (lf 47832447049751) (lf 100617327796375) (lf 12765570287955625000986) (lf 3309875)) (node (lf 981886983818403978) (lf 14228750536) (lf 123709890961569) (lf 3342697)) (node (lf 56628540203047) (lf 6241755211) (lf 68727060930605) (lf 102265050841116))) (node (node (node (lf 13892722827) (lf 136355146301546) (lf 13892722827) (lf 13892722827)) (lf 62125695688721) (lf 48934106587159) (lf 3187075)) (node (lf 1253401) (lf 136901614297269) (lf 53332555816989) (lf 3260741)) (node (lf 8117414157133615890572) (lf 118211393151111) (lf 57731273252903) (lf 3473779)) (node (lf 1384489) (lf 1504253957957607498) (lf 1974385) (lf 126454441230366)))) (node (node (node (node (lf 4765048839) (lf 123157785346106) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 114912858316945) (lf 8389566549)) (node (lf 44533509529617) (lf 102816619602099) (lf 66526963769431) (lf 3244315)) (node (lf 17044376608779) (lf 103366643826842) (lf 139103053766861) (lf 3490135)) (node (lf 53328528777241) (lf 15638077641) (lf 136905372803303) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 123159127523406) (lf 92919001391241) (lf 92919001391241)) (lf 1053937981860438154) (lf 1728595) (lf 16712016089)) (node (lf 17044108140563) (lf 12685058197) (lf 136903762043081) (lf 3211559)) (node (lf 87421711769739) (lf 4228341815) (lf 6376087583) (lf 3490145)) (node (lf 1008894837821472912) (lf 129207314784459) (lf 129758144512202) (lf 86871619387416))) (node (node (node (lf 13624369291) (lf 136354072559706) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 7852499029) (lf 139104664395965)) (node (lf 100615985504407) (lf 828762948696850582) (lf 121510733439131) (lf 3424567)) (node (lf 51129505521691) (lf 56630687899719) (lf 15101272273) (lf 3309933)) (node (lf 100617059377319) (lf 7315496973) (lf 139104396091627) (lf 119857237147676))) (node (node (lf 11745353873) (lf 97318524493969) (lf 12617996333166656897046) (lf 3293443)) (node (lf 48932092911641) (lf 1116994424628740264) (lf 51133398229021) (lf 3211591)) (node (lf 10551960966121102983190) (lf 1035941177416278150) (lf 1612345298024710182) (lf 3375481)) (node (lf 7046766631) (lf 13893198023) (lf 1657386792527724592) (lf 138549069316126)))) (node (node (node (node (lf 13355786375) (lf 138550948364346) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 132506252353743) (lf 138555110105300)) (node (lf 7674638256168252833928) (lf 3825639475) (lf 66526963769429) (lf 3440927)) (node (lf 50029725442067) (lf 1548349) (lf 123709890863261) (lf 3391835)) (node (lf 10625756950164750401552) (lf 1663051) (lf 132506789159081) (lf 86871082516496))) (node (node (node (lf 1138699) (lf 136353267253326) (lf 1138699) (lf 1138699)) (lf 4094042157) (lf 5839151123) (lf 1121530463204868280)) (node (lf 47830836387863) (lf 31339772698647) (lf 123709622395033) (lf 3359023)) (node (lf 120407060603019) (lf 4228309023) (lf 1843297) (lf 3309923)) (node (lf 1482921) (lf 120410416439435) (lf 129207784521898) (lf 113259898847256))) (node (node (node (lf 112710479093899) (lf 131956428636256) (lf 112710479093899) (lf 112710479093899)) (lf 1360121175547961386) (lf 14295916693) (lf 2072825)) (node (lf 118209782161559) (lf 66524279136309) (lf 120960977617050) (lf 3359035)) (node (lf 103914386186389) (lf 12027664488512367419398) (lf 1013430876934635680) (lf 3441009)) (node (lf 100617059360903) (lf 14832771277) (lf 139104127639725) (lf 136349911810076))) (node (node (lf 13892837515) (lf 132503030800529) (lf 119311441649815) (lf 3449251)) (node (lf 119307280507017) (lf 33539064487963) (lf 68725987057741) (lf 3359055)) (node (lf 10551960982613777399830) (lf 5973286983) (lf 127008761233574) (lf 3187075)) (node (lf 11879653543) (lf 62127843434573) (lf 1085497268139327664) (lf 1490998)))) (node (node (node (node (lf 11208417415) (lf 1835104) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 132505178579089) (lf 2039929)) (node (lf 3422773267) (lf 7852204085) (lf 66526426767385) (lf 3211553)) (node (lf 50029859659795) (lf 103916399665309) (lf 9298154428528259072156) (lf 3539291)) (node (lf 88521357598865) (lf 58829979639883) (lf 1925227) (lf 119856431841296))) (node (node (node (lf 1155211) (lf 126458199326806) (lf 1155211) (lf 1155211)) (lf 12684992683) (lf 14363033811) (lf 68727329235005)) (node (lf 47830836371475) (lf 11437260579666835849238) (lf 51133398278171) (lf 3506479)) (node (lf 120409073901723) (lf 178126521466952) (lf 12986944728738600517664) (lf 3457383)) (node (lf 30239724216359) (lf 1053955576194228362) (lf 62129722712109) (lf 126454038577176))) (node (node (node (lf 918820095555379338) (lf 131956831289446) (lf 918820095555379338) (lf 918820095555379338)) (lf 96768768688294) (lf 14832803989) (lf 2040033)) (node (lf 118209782145159) (lf 66524279021593) (lf 1810525) (lf 3547567)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 1884387) (lf 3539313)) (node (lf 819750800968704134) (lf 15906480269) (lf 1135039063399416012) (lf 113260301500446))) (node (node (lf 13892968583) (lf 1080961228892078224) (lf 118761685926038) (lf 3383707)) (node (lf 6789122479188201341064) (lf 11584834534455804051482) (lf 105180088500219139439820828) (lf 3490127)) (node (lf 1318945) (lf 7047094345) (lf 62129454243881) (lf 3416479)) (node (lf 12416589993) (lf 53331750412305) (lf 203417436569682) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fce3d082670fe5 0x21be3cd82670fe1 0x21c61fe852707c9 0x1cea439c38d068d) (w 0x1e1c349473b8f0e 0x1aee3ba86ba8d27 0x20a43ac49d0f7d 0x21d442948778092)) (q (w 0x42c187487590c2 0x21ee3ba877290f3 0x21f63b987750ead 0x16d243fc38d0975) (w 0x12c41a348818092 0x22163c386b69107 0x1dcc443c7750e55 0x189a445c5431113))) (q (q (w 0x1a4c393488d8af6 0x1952448c175111f 0x1dba449c67f0f0a 0x1e1c39348958f0e) (w 0x22663c38784912f 0x150c44dc6550e4e 0x1b5e3c386d6913b 0x227e42f84090f45)) (q (w 0x22863f584090f2d 0x15bc39fc6790e7d 0x226644c876e9147 0x225436548a58caa) (w 0x229e1da84d2912b 0x12454c1fd0b39 0xf4443948ab8096 0x22be3c38752915b)))) (q (q (q (w 0x10541a348b18f0a 0xeb41a348b3881e 0x22d633e869c875b 0x1734372876d0e99) (w 0x1cc434445cd867e 0x95245bc75d0d13 0x22143a948b9838e 0x22ee3c78654910b)) (q (w 0x1a7432a867d0f21 0x22f619887f08d3b 0x1fdc45fc3370fb9 0x11fc06b80d11183) (w 0x123c24e881b0f6a 0x35424148c3890e 0x127440d87b5118b 0x20ea463c487091e))) (q (q (w 0x5ca464c5230a4a 0x11c26c48cb824a 0x81416548cd876e 0x95a467c1d50aea) (w 0x6643e648d1842a 0x127441d87b909ce 0x5fc2a18541091e 0x185418c864491a7)) (q (w 0xe141c6848291ab 0x18b443e85ec91af 0x16d243ec5bb0af6 0xc5c43c48d98096) (w 0x62405a817490f3 0xa8c14848db866e 0x69e0d3881e8523 0x207440f85071051))))) (q (q (q (q (w 0x19e435e825891bb 0x15ca46fc1750d32 0x20842c788e183b2 0x209c41287f10fee) (w 0x207c33088248b1f 0x20a4193880a91c7 0x1df43bf872891cb 0x23a6068817c91cf)) (q (w 0x23ae25680d10201 0x1dea476c0750009 0xba407f48ef8cfe 0x23ce398872e91e3) (w 0x1bfa37ec75b0df9 0x1afe35f86ff8e62 0x1247ac6770d9d 0x1e1c38a48f7826e))) (q (q (w 0x1b6247dc72711f3 0x23f634a86d98efe 0x1247fc1350009 0x19cc3754901825e) (w 0xd1a481c6ad067e 0xd941f849058822 0x24162828904920f 0x20623c5c78b0ca9)) (q (w 0xea426c4909876e 0x129c441490b8a1e 0x243633c86bc9107 0x12475c1a111d5) (w 0xb5415f490f80ee 0x207c292881a9223 0x245620583469227 0x14cc40d49179032)))) (q (q (q (w 0x4f400249198fba 0x24763ba870a9237 0x2486238891f8d2e 0x1dbc383c7870e0d) (w 0x249619987dc9247 0x195435e875b0f19 0x1b02493c2590d7b 0x247437d46c18cfa)) (q (w 0x24ae0ec82d29253 0xb02496c50f068d 0x123c403492f8516 0x1c9a3fdc7ff0ff6) (w 0x1dfc3be49318e0e 0x1a6e33d869a9267 0x1a9a497c32f125d 0x24d60d986d30ef2))) (q (q (w 0x19ee33d872f0a81 0xcfa49bc503068d 0x19cc35649398dc2 0x1d8c30146738366) (w 0x24ee38486ad8cea 0xc4449ec0470009 0xedc26c493f843a 0x250e03a87f09283)) (q (w 0x25163fb8005066a 0x124a3c89b0a81 0x243c40c4949844a 0x253609d80049297) (w 0x1fc24a7c22704bd 0x1bdc1f44951866a 0x89c2da49538cfe 0x255e4a9872692ab)))))) (q (q (q (q (q (w 0x1bda4acc65b0361 0x2576393895b8f0e 0x1a624afc77f0e2d 0x1aec36746998dfa) (w 0x2aa35dc2bf04b2 0x56e157845f02b6 0x117e1f8804b0105 0x15d2367c3b709a5)) (q (w 0x10d4424496183b2 0x209c2bd882492c7 0x20724b2c65f0cc2 0xce43f84967886a) (w 0x15ec2b649698fba 0x25b62ad87e892d7 0x2aa4b7c55b10a9 0x14440af4971854e))) (q (q (w 0x237e19c88de92e7 0x25d620685dd0bed 0x5d23c7c7310f1d 0x19e43ac49778d3a) (w 0x15823acc5f10cf3 0x211a4bcc04f0b6a 0x25ee3e8885b09e2 0x8fc4bec24b0b69)) (q (w 0x26061ec85e492ff 0x260e1a183450859 0x261618e82150601 0x1d924c3c42f09b9) (w 0x1e1c3b047658eea 0x26260cc817c8f0f 0xf4c1df498b81a2 0x191a4c6c4d709ba)))) (q (q (q (w 0x1f4002498f8c12 0x264e0ac832c9323 0x26563fe81c71091 0x1b363b1877f0d99) (w 0x180432388ef0ec1 0x18b23b0c28b063a 0x19dc3c048ef8ede 0x1233bc7730c8e)) (q (w 0xaac187477381b6 0x24cc3b847818546 0x26663bb8664932f 0x266e0d980010d4a) (w 0x18aa4cec20f042e 0x1274315499f8c16 0x1d8e3bf87629343 0x194c30086cd0579))) (q (q (w 0x268e10a825a8d9b 0x24d2c1bd0add 0x12332c6670cca 0x24cc3aa466781b2) (w 0x269e30486028eab 0x135a4d4c28b0579 0x104c1a349ab827e 0x26be00c8004935b)) (q (w 0x268233ec67d0db5 0x1b5c3bd46db85b6 0x268627d86428daf 0x26c6026804f0b6d) (w 0x26ce10585b90b61 0x26d6024804b0b6d 0x15162a288890c59 0x26de20482670be1))))) (q (q (q (q (w 0x1bda2e7c5cf0b61 0x22be2f886f7915e 0xe52285c50b1259 0x1d6c3a5492d8af2) (w 0x1d6e154861a8e97 0x1d224dcc2150b4d 0x33400249bb8efe 0x26f633e82fc819b)) (q (w 0x26424dfc88504ad 0x1ddc381499180ee 0x10242bd85448e07 0x270630488388a8b) (w 0x1372482c5031209 0x2043f849c3876a 0x19224e3c919138b 0x246c26c49c98b76))) (q (q (w 0x2736011894a9397 0x273e40d85311232 0x104420589371395 0xed44e783f100fa) (w 0x14c440c89191226 0x24de40d852b103a 0x14141a3841107e1 0x246448989cb0a06)) (q (w 0x14ac40e85311032 0x206448c807d1036 0x24644e6881b0a62 0x20824e6c81b0a62) (w 0x15e44b285590ae2 0x1d4c3a485ed0b46 0x1adc35c867f0cea 0x271c1f7886f04b2)))) (q (q (q (w 0x2464329808100e2 0xe5c40d85311032 0x20a433088250b76 0x208c0de89130cb6) (w 0x209a35cc9cd126e 0xe1c1b7474985b6 0x271e242847f126f 0x120a4e6c04f0009)) (q (w 0x5f24e7c4a906ba 0x6c45549cd939a 0x5f42a689ca93a3 0x16ec2f749d39236) (w 0x207c06e89d293ab 0x6c29a87dd0a4e 0x1ae44e8852d103a 0x1cf63ba873c93a7))) (q (q (w 0x1dd64e9801b1295 0xb324ebc55302f9 0x245a4ecc1e103f2 0x136248bc8190822) (w 0xd741a389db8a0a 0x245c02383f1087a 0x277640c843d000a 0xd1a4efc04709b9)) (q (w 0x140c26949e18a0a 0x279628284d293c7 0x20744ee89df0009 0x1f74294852f103e) (w 0x274400d89d30eea 0xc743e447758d72 0x14bc48787dc93a3 0xf8c48b89e3103a))))))) (q (q (q (q (q (q (w 0x7c011847c93a7 0x1ae448b84a313a6 0x8c242447d87c6 0x11641a349d3803e) (w 0x274c48d84dc93bf 0x14a44e9c81d0fba 0x11f44f3c81f0a46 0x279c35c447d8d72)) (q (w 0x278c4f2834693cf 0x1f741ae852f103a 0x1dd40f2808107e2 0x1ae423e890713ce) (w 0x14b44e9447d8036 0x1ae423e88190a6a 0x274e4e7881888fb 0x245c4f1c35d07e1))) (q (q (w 0x1f44a549e79032 0x27a63ee894b9032 0x20744f5c52d0a5e 0x11f435c843d13db) (w 0x20429787dc93df 0x6c4ee81e5103a 0x1ae440c8917120e 0x11f64f7847d0eea)) (q (w 0x209416d886f0d75 0x108421187b5104e 0xe5447580ad0c6e 0x7ec241861d0156) (w 0xd840db81f903fa 0x23b43f881e503be 0x142428383470952 0x6f432989cb0a0a)))) (q (q (q (w 0x1f744f787750fee 0x11f4296881d0a6a 0x196c41441e58d72 0x18ac35dc6090843) (w 0xaec365867f0ede 0x136409f880b0516 0x209c1a382db0a0a 0x12b425584a90f6a)) (q (w 0x1fdc0de8653090e 0x14d43ee89ef0eea 0x1ae423e852d103a 0x79400f80230906) (w 0x14a44f441e58d72 0x1ae640f852708fb 0xf4c26b41e583ca 0x79645581e48d97))) (q (q (w 0x120a3bac1b904fd 0x6c0f248eb8946 0x2776242881a83cb 0x12a625184a9068d) (w 0xb5416d82d10fed 0x27c61b3848493df 0xb4a4f9c5771041 0x21f44f949f58502)) (q (w 0x1ed424a89ef0ac2 0xed40be88230342 0x1f440e886f1236 0x2464295808100e2) (w 0x209c1f781e51036 0x20a433088250cbe 0x1f44e6487d8cb6 0xea440e852f0fba))))) (q (q (q (q (w 0x21f424185530952 0x11f440f487d87de 0xbc223ec3e310fa 0x13444eb487d836a) (w 0x14d43ee84850906 0x14b440e8527103e 0x11f440c85311036 0x273600e800488fb)) (q (w 0x120a23ec04b08fa 0x16d441149d78952 0x82c10a85b913e7 0x21bc18e82570c8a) (w 0x1f2435b877d0fe2 0x19d4034807b1016 0x272c09f81330cfe 0x18ac3ee876f0ee2))) (q (q (w 0x20a440c86090a6a 0x13641f889ef104a 0x209c330865b0a9e 0x121c25684ab0f6a) (w 0x11f40f286530906 0x2464298894a8a9f 0x1ae42a786759036 0x1ade48b83f08a9f)) (q (w 0xd1a2a7c54f13d9 0xf5c24288d708a6 0x11f440c83f10a9e 0x207428289d6922f) (w 0x245c293852d103e 0x140c35b49178a9e 0x14c42958819103a 0x153c48b881b1226)))) (q (q (q (w 0x14d44e9454f88fa 0x24f235bc7dd1232 0x27822a7c54f003a 0x197c41349138a06) (w 0x5f248cc609122f 0x14141a386b70a9a 0x13642a7881d0a06 0x27ac23e881d0a9e)) (q (w 0x153e187880a88fb 0x9ea35bc4950c55 0x1ae213dc27d036a 0x1dc3b9427d88fa) (w 0x149c40c85290fba 0x279a23ec27d103e 0xf8c1ae847b099a 0x14142548503068e))) (q (q (w 0xa0418a450388fa 0x2b43b086cd1016 0x156c411450584fa 0x16dc366c8210d73) (w 0x182428285590aee 0x12432f882705b6 0x137c23c84cd03ca 0x1f2429b84bd11ba)) (q (w 0x3743fb847d0a12 0x3443da8773027a 0x140c40c85350fba 0x12c26e41e584fa) (w 0x1f743b981e5027a 0x9f428188190a6a 0x11f602584d883cb 0x9f44d781e5008e)))))) (q (q (q (q (q (w 0x9f6229844083cb 0x27b2266c65f103d 0x24520f2c67503ca 0x26fc2f745038822) (w 0x19d64ec82d28a0b 0x19fe33f877b0c91 0xcfc00089990dc1 0xa0c144899a8dc3)) (q (w 0x240e48181b28ec3 0x150a48ac38706d9 0x1cc43ae49998812 0x143c1d784d8937f) (w 0x272e44188c48a1f 0x14fa4e9c3b507e1 0x13724ebc171111e 0x1dfc34a46cb8d96))) (q (q (w 0x195444c862a8d2b 0x14fa4ecc6091133 0x257c3c4489b9136 0x279e32a84c513c3) (w 0x1b824f5c52309ca 0x15d21ccc3990742 0xefa4f6c38f070a 0x27be26b84d3009e)) (q (w 0x27de2d482fb0c09 0x19fe262867f0e29 0x150a38ac5bb0b45 0x5c2498c4711262) (w 0x1c5a4fcc1250666 0x12d41a346958d2a 0x44c26444b5896e 0x223c2a14717873e)))) (q (q (q (w 0x1274445862c911f 0x10f41de488b8af6 0x4401a49fb868e 0xd942424035812e) (w 0x27fe27284c893fb 0x1952500c65b0659 0x23ec29f4a038f12 0x80c0194a05898e)) (q (w 0x19c436e86f48407 0x16ba1d2c001074a 0x26fc39746f58baa 0x15f420385ea8e5f) (w 0x1c2c443853e937f 0x221e44781708e17 0x5c2447c3fd0bd5 0x248619b80c71242))) (q (q (w 0x1c3a503c3f90a85 0x11c43c7c6550f1e 0x282e27d889a9413 0x28360e982e905a1) (w 0x1e22507c4e51135 0x1df632a877d0efe 0x1bac19f477f8c86 0x1e263bd86448dd7)) (q (w 0x14f2508c8e70c85 0x1c3a3c2c785112e 0xcdc504470f8e62 0x19f43c84897818e) (w 0xc0e32a83031413 0x1e44368c6df0da1 0x11fa509c655057a 0xfc250ac47b0042))))) (q (q (q (q (w 0xfc250bc34907e6 0xc7417f4a19803a 0x28541b7847a9437 0xfc450c8370943b) (w 0x2296452888c86e3 0xb2c166801f03c1 0x2886243853c943f 0x1952511c8fb0a81)) (q (w 0x15ec2b448b19162 0x289e0ff82d0944b 0x28a6395891d08dd 0xcfa515c1d50ae5) (w 0x8c1b646e58dca 0x15da516c5710ae6 0x22a42bb4a2f86d2 0xebc4f248a98ae2))) (q (q (w 0x28c609284c893cb 0x11ec24280d70975 0x1ba6374833e9467 0x189a11cc2390b99) (w 0x7bc2c645cd9112 0x19522c6c5690ade 0x25742a047858f0a 0x255c2a1488987ce)) (q (w 0x1c76398871c92af 0x1952398c14109b9 0x31c15e4a099412 0x118e0538462946b) (w 0x16c42d780510779 0x282650482fe946f 0x278632a89e1098d 0x11ea51cc35107c9)))) (q (q (q (w 0xd241f44a3b86ca 0x236e29488da947b 0x28324fcc52f13f1 0x148c4ff4a0d81a6) (w 0x232646488d293ff 0x24c2469c9451181 0x148c50749318a4a 0x14a62948886928b)) (q (w 0x2443c5231409 0x19c4000466f8cde 0x19a633480008ce3 0x2335c66b0001) (w 0x1a940d940018cda 0x1a9635381b28cdb 0x6ca353c6a90365 0x1b8c19f41b38d56))) (q (q (w 0xcfe373833e8d53 0x1952355c7910ca9 0x1b7c34546558f1a 0x1b7e3bb87348d17) (w 0x1aca371c7770dd9 0x1de433446b38eee 0x1a963bc86a48cd3 0x19aa354c7790d51)) (q (w 0x1db4353466b8eda 0x1b963b686e48d4f 0xcfa000c7510001 0x1c94351433f8ea2) (w 0x19be392866e8d47 0x1a0a373c7250dd1 0x1b7434646838dba 0x1a4636e86908d1b)))))))) (q (q (q (q (q (q (q (w 0x1b22358c6dd0d61 0x1b7433846c98dba 0x1b7622a875a8ce3 0x25e2374c3311309) (w 0x14cc44b46ed809a 0x124c24586e68e4b 0x1d461a483f08e6b 0x19543b6c6fd07d5)) (q (w 0x1de61cf8a388eef 0x286a3c6c95f0df1 0xb1414847918236 0x5600a81e08523) (w 0x240a44bc01b05a5 0x8ba4bcc5810b06 0x261618a830f047e 0x21e63238879098d))) (q (q (w 0x5ca502c8b10bdd 0x12c1e04a0f8d32 0x2fc3384a1b87e2 0x1b8251cc175018a) (w 0x1c5a51fc3530696 0xabc054471789e2 0x290e0af8a4182c6 0x8ba522c6710e71)) (q (w 0x6f42ba4a478092 0x292e1a485791493 0x61c2008a0f07cd 0x28162dd8a04941f) (w 0x42c526c42f09ad 0x29461b58484949f 0x294e45d869b02e1 0xe6252ac9330c8d)))) (q (q (q (w 0x1e342624a578872 0x1da438e84c694b3 0x295652a8a0294b7 0x191c3c885fb098d) (w 0x297e12185e494bb 0x120a530c5af0b6e 0x2ec2374a63815a 0x299e2dc85ea94cb)) (q (w 0x18aa534c01b0009 0xd2c1cc46778cee 0x1d12536c35314d7 0x1d8c2ff4a6f8dce) (w 0x172c373874e94e3 0x29142ae474f8476 0x29ce09f84d8948b 0x13440238a190009))) (q (q (w 0x171c2e2890294eb 0x29e6140860094ef 0x136253dc8b10bd5 0xed45304a7d8216) (w 0x2a06217847e94ff 0x2976278811b14b9 0x2a0e08984f1098d 0x59a542c7650e31)) (q (w 0x742424a878152 0x2a2e0ce89689513 0x1e124f3c39f13cd 0x7d42c4478587fa) (w 0x2a3e068847e951b 0x146628c851b068d 0x18a228dc5590c09 0x2a462c385f103e2))))) (q (q (q (q (w 0x11ea549c5bb0c85 0x1d342e54a958882 0x1d362ac86008b97 0x231254bc55d0c01) (w 0x35c24148c586d6 0x2a6e1b085749533 0x2a761e483c707c9 0x18aa54fc3d5077d)) (q (w 0xa32546c627151a 0xa043a64aa1856a 0x1b9439085008e9b 0x1b9639b855c8a03) (w 0x1c862e883af0b5d 0x2942551c8f709b1 0xf3411c4a5181be 0x8e62bd85eb0be2))) (q (q (w 0x168a552c3490905 0x14fa553c3cd078e 0x2aa632388e791ce 0x5f2549c6091525) (w 0xeec26c4aab827e 0x822557c141155b 0x25c40824ab1805e 0x15dc1c485729567)) (q (w 0x28a6514853e956b 0x120a55bc139061d 0xa941494ab986d6 0x120a55dc3150622) (w 0x4d41884abd86c6 0x12560c22b157f 0x10fc4f24ac381aa 0xd442364ac5868a)))) (q (q (q (w 0x2b262e285ea958f 0x2b2e1a183611529 0x180a566c0ad1501 0x1362567c281085e) (w 0xefc26c4ad1872e 0x2b4e19281ba877f 0x2b56288850d068d 0x16bc2db83dd14bd)) (q (w 0x2b5e06d8ab894bf 0x162a56cc0db0905 0xa8c14a458b94de 0x774537c2d305a2) (w 0x120a56ec0d915b7 0x10bc2694a3d947a 0x10dc05f847295bf 0x17462e885ae95c3))) (q (q (w 0x2b8e25784a5068d 0x16dc2ec804d0459 0x37c55c404d8b5e 0x13cc244853c95cb) (w 0x11641eb887295cf 0x2ba621f84d290e7 0x5d2575c5d5068d 0x1bd2075c09501d6)) (q (w 0xa4c18646f5875e 0x62405b893095db 0x2bc61a883e895df 0x2bce33686b30431) (w 0x2bd63c587650bfd 0x187257bc5790ae1 0xbc08342b18562 0x295e2198a5695f3)))))) (q (q (q (q (q (w 0x2bee29f88fb0991 0x5f2563c435158d 0x1e3c5634afd8216 0x2bfe39785408f1f) (w 0x2c061ee83d509a5 0xc421ebc3d7068d 0xe5c3a84b0392fe 0x297618e8a5c8ea3)) (q (w 0x23e423687510989 0xd1457447518e0e 0x2ba2582ca7f14be 0xd942b84b0788a2) (w 0x2c2e22888a69613 0x8b2586c3ab068d 0x642414b0f8486 0x12589c3671623))) (q (q (w 0x2c5e0368b1580ce 0x2c12532c49114c9 0x1cbc2f74b05876a 0x2c6e56a84d89633) (w 0x11bc236800d06b1 0x2c2e22c8b0a86b3 0x194258ec35f07e1 0xeac2e84b1f8dba)) (q (w 0x229c53a84d88ba3 0x1bbc1ab4a75876a 0x2c862b586a9001e 0x15aa591c6a90ddd) (w 0x5d20e1c5830386 0x10d43a84b25818e 0x2c9e1e989de8ea3 0x26b2594c3ab07e1)))) (q (q (q (w 0x104c4f1440d881a 0x12e61c884b88827 0x150a362c6c50519 0x150a4d6c5eb0e5e) (w 0x7745174b2b891e 0x7741b48574965b 0x2cc62288440965f 0x22a2599c49b0471)) (q (w 0x150a59ac5710722 0x1c3c3b445cd8b9a 0x2ce60fb81de966f 0x10244cc872f0be1) (w 0x2cee21a846e8e5f 0x17c259ec43508d9 0x1b243754b3f8af6 0x29c653887088d93))) (q (q (w 0x26625a0c67d0601 0x2aa258cc4091632 0x6445544b4389f6 0x8042ce4b4589f6) (w 0x184c53b4b478722 0x7c0024b498c2a 0x2d361b384829697 0x120a5a7c4df1135)) (q (w 0xd244ab4b51895a 0x149c23f8485090e 0x2d56113831496a7 0x16162c2858714ed) (w 0x201a2c3c22b0629 0x178c2fb4b578c12 0x47409086708bc7 0x2d6e14f864696b3))))) (q (q (q (q (w 0x2d7608f81230cdd 0x2d7e28b8515068d 0xc425b0c6090bfd 0x97459c4b638272) (w 0x139c443425d8036 0x2d9619383109673 0x16da5b3c2270621 0x18243134b698abe)) (q (w 0x2db60e8857296d7 0x13125b7c70711dd 0xef247dc53f11f6 0x2dc62db85b107aa) (w 0x190a5b9c95d07cd 0x74412f4b758c42 0x44c297817296ef 0xb44319848296f3))) (q (q (w 0x2df62b0857696f7 0x1325bfc1910f89 0x142c26b4b818abe 0xd1c22c84d69707) (w 0x2e1e06f8004970b 0x13525c4c73d0ad5 0xedc1f88873008e 0x1e403f80049717)) (q (w 0x2e3e3038636971b 0x95a5c8c39707e1 0xa941964b938d82 0x120a5cbc245172b) (w 0x114c1eb4b999662 0x6c21ebc4dd09b2 0x170c3224b9b85da 0x2e7e1128aba973b)))) (q (q (q (w 0xb42365c6cb1709 0x7f40ef4b8583b2 0xaea5d0c5710aee 0x1d643b34ba38516) (w 0x27c422884828eb3 0xf742f24ba586ce 0x16dc58785ae87bb 0x2e9e1b28576961f)) (q (w 0x2e825d4c74b0b51 0x10bc3024bab86ca 0x7e414a82cc975b 0x2ebe53781e1036e) (w 0x266a5d8cb990909 0x11020e0c1c90382 0x180a5d2c9f1174a 0x16e42da4bb38516))) (q (q (w 0x2ede2af85b2976b 0x952591cb2306ad 0xe2424142558d82 0x193c15843898722) (w 0x11fc00e89368563 0x297c26c464f890a 0x2ee612585e4926f 0x2eee5d7801b14dd)) (q (w 0x15da552c4871549 0x269a5dec01b003a 0xd843654bbf8502 0x17ba365c48508fe) (w 0x144c26c4bb5976a 0x15da5e1c1331783 0x114c21f4bc58042 0x2f263988bc789b2))))))) (q (q (q (q (q (q (w 0xb425e3cbc709b9 0x265c32246678cce 0x182424e8676932f 0xa0c18c82fc8cef) (w 0x6f44fa4bcb865e 0x2f36152829493eb 0x73633486af0399 0xf562d883d50b6d)) (q (w 0x1fda5e7c4010be1 0xff44d6495192a2 0x2dce5b98542935b 0x31c2374bd187fa) (w 0x1f740c5879a97a7 0xebc4ed4bd5903e 0x2f5e098817c93b7 0xf9a5ecc5d30b61))) (q (q (w 0xff440c4bdb87fa 0xc425efc5eb17bb 0x2ee61ea85b11772 0x254a4dec9bd0d55) (w 0x288c264495386a2 0x1ad2511c65309ce 0x2f8e10c8be18cde 0x221a5f2c8f30ed1)) (q (w 0x11c5344be7891e 0xa4c1854a6984be 0x2fae09d831097d3 0x9f25f6ca690621) (w 0xc9449f44cf899e 0x2fc62af85b097df 0x6ea4cbc9970c51 0x16c435c4bf3843a)))) (q (q (q (w 0x29a42af82470c02 0x15ec314876f0f0e 0x6ec14083110ac6 0x1d6235ccbf3061a) (w 0x15d420086010af2 0x743cd88190ab2 0x984135807f177a 0x20845348bef0eb3)) (q (w 0xbb441382d50d72 0x6ec16182810622 0xb941748bf3061a 0x2304492880b12d2) (w 0xe5c4618bd097eb 0x133c4aa881f17aa 0x194440c85610cb6 0x91c135807f177a))) (q (q (w 0x25a43298a6917de 0x2fbe492880b0622 0x207c5ea88c30a89 0x1e6c32d84df099e) (w 0x25a4123826b0ca2 0x181c5f7882104be 0xc4416181bb17ea 0xbb441382d5061a)) (q (w 0x230417282e917e6 0x133e492880b12d2 0x20942a2c26d14d1 0xc9426783111187) (w 0x25a4492880b17e6 0x230417282e90376 0x29a43ac893e899f 0x151441286b91042))))) (q (q (q (q (w 0xc4414082c30c12 0xbb441382d5061a 0x25a4492880b17e6 0x230417282e90376) (w 0xb4a2a2c4cf1052 0x265a35cc1d701a6 0x182446185bb0af6 0x20a416a8821104e)) (q (w 0x2fc44114759862a 0x97c0ec82c30eb2 0x151418b82450496 0x202c5f981bb099e) (w 0x230417282ed05d2 0x12267c92512d2 0x1d66112854580f6 0x25442a2c0750a89))) (q (q (w 0xe7c1ff8a229187 0x265e46184ce924b 0xb4a511c661103d 0xffc2a04bef819e) (w 0x1f243cd881f09f6 0x5fc0cc819f0342 0x1da4479894b02fa 0x194c304855b0c02)) (q (w 0x13c452d4bf1819e 0x4c440e87c90c06 0x296e0858653027e 0x13c43008a850991) (w 0x1f24304855b073e 0x202c09f8131103a 0x252c2a287f10662 0x209c5f8810b0ca6)))) (q (q (q (w 0x2fbc14084cf05da 0x2fbe41084cf132e 0x206a5f8c1d70fe1 0x2d165a28bf3891e) (w 0x133c00d854503c1 0x22225f7cbef03f2 0xaac2a7488987fe 0x1fdc177832f0546)) (q (w 0xc5411f830e85df 0x6ec3f883311016 0xbbc17282c303b2 0x76c46942ef83f2) (w 0xcc4405454f92a2 0x7640ee87f1129a 0xcbc4a6880a91a7 0x234c4a887f703b6))) (q (q (w 0x153e2a78bee91a7 0x234c2a782ed05dd 0x202a177cbef099e 0xd245be454f917a) (w 0x1504393895b07d2 0x207c27d894b07fe 0x67c0d087c90f36 0x133c329817f0332)) (q (w 0x22f61778bef0b3e 0x5f21b6cab506d9 0x15842bb801d129a 0x2fbc17788bd0b3e) (w 0x1fc2177c80b099e 0x2df619888bd8a8a 0x230a177c4cf05de 0x133c1778bef819e)))))) (q (q (q (q (q (w 0x6c4a6831485df 0x10d44ee4bf58586 0x296c40e801d085e 0xb4c140813f129a) (w 0x207c2418b4493bb 0x1e6c0be81a101fa 0xc5c329801d00d2 0x277418883230f92)) (q (w 0x2fd417688270c12 0xbbc4118223099e 0x254417482e50376 0x296e3f883311016) (w 0x296c002804b12fd 0x2fd430489dd0622 0x202c0dd88270446 0xcc417282ed05d2))) (q (q (w 0x208c26787f112a2 0xd4440d42ef85de 0x151426749dd9042 0x133c5f782ef14b7) (w 0x2d16155830c85df 0x97a5f7c6591049 0x6ec0fcc1ff03f2 0x10d4528881a97ef)) (q (w 0x1c643b28605085e 0x157c1cb84e70992 0x16c42da881f0ab2 0xa0440e87c90cb6) (w 0x42c4a6813f0262 0x175c1928311061a 0xba440581bb0446 0x1fc44a8833105ca)))) (q (q (q (w 0x20a4267865314b6 0x186c328433185de 0xf041a283d30baf 0x20641ed8a188783) (w 0x644127892500be 0xf04034879b04f6 0x4fc098881d0f92 0xc44085894d0276)) (q (w 0x207c32c83251046 0x254c40d405f8cb6 0x20842a184830e4e 0x5fc07e83fd118e) (w 0x144a5801d177a 0x17c184822102fa 0x209c26780cf0ca6 0xb9417481bb05da))) (q (q (w 0x1964412865b103e 0xcc42b082ef1052 0x253202fc4cf0a8a 0x17c169830f0036) (w 0x20a419284cf019e 0xb9417481bb05de 0x9ee1a4857680bf 0x6442f784e715fd)) (q (w 0x1e6c437881f0812 0x20743e480690cb6 0x253409f813114d2 0x90c12388250622) (w 0xc9402f85b90bb6 0x133c17788290ca6 0x17e17282e90376 0x133a177c73b0ad5))))) (q (q (q (q (w 0x17e02f880b16fa 0x2bb2198c43517cd 0x17c4cb43c1864a 0x133e1518b4480bf) (w 0x176e1ff84091069 0x231e27284e70fb1 0x29ba492ca510c9d 0x12ac178499783ae)) (q (w 0xd0c2204a518362 0x296e598848306de 0x2bfe427849d0f75 0x255e32983ff12ad) (w 0x153a5a2c6571051 0x265c2a74b7d91da 0x1fda5bec0dd16fa 0xf92197c80b065e))) (q (q (w 0x2df41974be7873e 0x2df60118b98865f 0x13141a4876d0e35 0x2fe60eb82d28edb) (w 0x15144a88bf5065d 0xc8c32f81b097eb 0x254402f82eb0376 0x209c272867697f7)) (q (w 0x1ed440e881f11ca 0xbcc02f82d50362 0x2a2c5004677862e 0x2fec17881b50cee) (w 0x120c00e800500c6 0x5f4151844108a2 0x17c169832f060e 0x2fee2a2895101ba)))) (q (q (q (w 0x197c17881b51401 0x17c16982a31516 0x1a40024a8b92a2 0xffc5b94bfd80c6) (w 0x194c3cd881f1296 0x2ffe5f2860296e7 0x74241848716e5 0x13641cb804b000a)) (q (w 0x2fec54581b102b2 0xc1c5fe817d02fe 0xcbc02f80dd05a6 0x6ea545c54512a2) (w 0x6c433b832305d6 0x1cc42a9895100be 0x121400e80050096 0x5f45fe8a8b08fe))) (q (q (w 0xb4c151832f060e 0x154e2a2895101ba 0x249233bc20505e1 0x1403e801d1732) (w 0x154c0bd83109517 0x2a2a5b9c32f17ea 0x2dcc0be813b027e 0xcbc2a2895101ba)) (q (w 0x2dce09f83109517 0x12144e6c0491399 0x2b540b24b9981ba 0x6ec52884af0482) (w 0x2ffa257c05f05e2 0x20a4413853f0c12 0x137c2898653103e 0x12ec1a0806102ca))))))))) (q (q (q (q (q (q (q (q (w 0x186243817f033a 0x1840d889db0951 0x12bc0da82eb045e 0x110414082a30152) (w 0x6c22882d30aa6 0x2ff44e680050906 0x10bc06e817d0092 0x15144a88a8b1732)) (q (w 0x2df4169406180be 0x4ec09f8309000a 0x3745458b9900c2 0x1862a2832f12a2) (w 0xfaa197c01d1761 0x11fa257c65314b2 0x13ec42845538882 0xc42463c8c70f9e))) (q (q (w 0x1fe24e6c13b0092 0x1c2c59d4a5986a2 0x2a2e2ad88008e17 0x26ba59cc4351671) (w 0xde42f849cd939a 0x1a244ad875d07d2 0x194c01380950d0a 0xc8418640278802)) (q (w 0x1d761138b708d0b 0x20a45b8c65b103d 0xd041a1851e96fb 0x25ee463897a9733) (w 0x2c62461c8c31181 0x1258cc49d0326 0xd1a5fac06b00ca 0x6ea5fdc41d0846)))) (q (q (q (w 0x30061388bff84da 0x300e1dd813709b1 0x30162d880510b5d 0x261c180090051) (w 0x17b2014c3fd0a81 0x24a41f24c078af6 0xc9c5b143e588da 0xa5c04d8aa09253)) (q (w 0x22ec37f83e6852f 0x1322550c52d073e 0x10941a34b63873e 0x302e09c84d69813) (w 0x167253dc5bb14f5 0x18d631a82050722 0x1f8a606c2150b49 0x18c41684c0f89ca))) (q (q (w 0x156c45186549823 0x30561c7859c9827 0x305e24784950f79 0x305c3e0849110b1) (w 0x20f424e87b89833 0xd0c1a2842a8f73 0x30643dc88429837 0x30661cf88688f73)) (q (w 0x110260ec04904bd 0xa541654c1f88aa 0xccc2a287dc9843 0x1f822a7c2f30a9e) (w 0x8a446c4c23891e 0x2cec59b860491b3 0xd444984b37886a 0x30964a483109263))))) (q (q (q (q (w 0x1fe22c5c34b0b15 0xac2613c80507fa 0x7b400442b188ba 0x7b62978a308013) (w 0x2cea22ec53317a5 0x37c5fc4a318a56 0x1de629687789677 0x5ca541c52f1505)) (q (w 0x14b438b4bd38a6a 0x2b9e2928ae68e2f 0x2b1a465c52f1195 0x14cc5704ac78a5a) (w 0x2c962998b2495c3 0x2bba4d6c5271359 0x14b43c74aef8922 0x249600c89248f1f))) (q (q (w 0xf922c5c3510b15 0x3f452843e58a62 0x28e62998a3894a3 0x2bc25fcc5350eed) (w 0xc0444c298a6a 0x14945324087810e 0xcce19988ca8113 0x2c92465c52b1679)) (q (w 0x149c5ed4a65866e 0xa62938028964b 0x1e1259ec52717a1 0x14b44f347858a4e) (w 0x283e29a8a0e93cf 0x1d424a9c53112a5 0x90c2f047518a56 0xd441ff83e897a3)))) (q (q (q (w 0x645444bdb8a4a 0x30ae01085749513 0x15aa616c4df09ad 0xffc3d54c2f8ab6) (w 0xffc3e54c319072 0xa941664c338f2a 0x2d0e3298b42986b 0xb2a10fc21f0375)) (q (w 0x63c3e44c37979a 0x15cc55a859c9873 0x30f61fe83e89877 0xd442bd8b6f08e1) (w 0xff44984b6f8ca6 0x1a9436982e09263 0x3106067817c987f 0x8b2621c1d51841))) (q (q (w 0x8b62d885af00a2 0x1b7e33686df152d 0x199c54bc1d70009 0x2bee2738afa988b) (w 0x311e3d08401105d 0x263a624c2950591 0xf542f24c4b863a 0xdb42bb4c4d8b62)) (q (w 0xe5c1cf89f286db 0x2e6e32f8b9a93e7 0x16a2627c39f0995 0x194c57d4c51873e) (w 0x2bee03082cc8ca7 0x240a629c6591051 0x35c16642df85be 0x315e28b84a898ab)))))) (q (q (q (q (q (w 0x6ea45bc8b70129 0x115430e4c59851e 0x31762bd862898b7 0x19c2261c4c30c09) (w 0x19c2086c10f021a 0x4e426c410f8166 0x27243aa89d498bf 0xc441918c588eab)) (q (w 0x31641664c61862a 0x1fba631c01f03a6 0xe1c4ef4c658cae 0x27524efc47f090a) (w 0x12545184c678802 0x6c00c82d098d3 0x1876147861c98d7 0xcb2569c32115a5))) (q (q (w 0x31ac0024c6d851e 0x31c6200875498df 0x3134639c2470b61 0x31de133879698eb) (w 0xb2a63cc39709b9 0x10bc6164c7b83b2 0xb440ea8c58985b 0x7541b64c7d859a)) (q (w 0x1df63be898e98ff 0x1f7a640c0df05a1 0x124c3134c8386a2 0x2fda2c2ca770b0a) (w 0xc841874a77899e 0x20c40e387f897ef 0x1f3e08887ce8ff3 0x1a5e30087650d2d)))) (q (q (q (w 0x3216417839f108d 0x18123e7c1250f9d 0x2b423f4c87950a 0x2e8e2a78ba29913) (w 0x46e08d81250f89 0x322e0c381890f41 0x1afe12b86bf07cd 0x195212ac2550d55)) (q (w 0x153c5044c8d8a9e 0x2da61158b689413 0x31d2647c01902f9 0xb4263ac5b10bea) (w 0xa241604c9198c6 0xf7e1ef85e48513 0x324e0f5829f0365 0x1f725d9c4351765))) (q (q (w 0x21bc4124c958672 0x200c0e3885c992f 0x21f264cc25911a2 0x13cc373487d8372) (w 0x27364e6817c9937 0x2fb2564c4031591 0x16c46268c750496 0x13cc3754bed844e)) (q (w 0xeec2db4c7589ee 0x281e24d8a06993b 0xb4264dc4f71935 0x28ba64fc1dd01a6) (w 0xdfc3134a2f83b6 0x328e00581ca9943 0x14f2652c20d0ce5 0xb5c3394b7596ea))))) (q (q (q (q (w 0x32a62e38ca785b2 0x17fa655c05502b9 0x1d2c2d24cad885e 0x32c62728540995f) (w 0xd6a659cbbd06d9 0x126c5914cb58de2 0xeec5b44b23892e 0x32de1db8b4a96d3)) (q (w 0x199250cc3b51431 0x1a9c2e54cb98242 0x16ec6578c8c8b97 0x2d065a086aa9977) (w 0x1992658c4091961 0xa2c5044cbd8186 0x1a7634e8bd2997f 0x2f4e16c81bf0575))) (q (q (w 0x19b465cc11d1971 0x96c18d81c5037e 0x1b0418182fd1796 0x33062a786ab0cfa) (w 0x14f265ec0bd1979 0x8544de4cc38936 0x183430049bd8a9e 0x331639b81b30aba)) (q (w 0x12820f6c39f03d9 0x16d2250c6a90e26 0x3022389c23d048e 0x85417e4c09883e) (w 0x2e1460e89ae998f 0x156c3024cc983b2 0x28ae1028a2a9997 0x156c50189bb0b51)))) (q (q (q (w 0x30860e78c20999b 0x224a667c34d0ad1 0xe7c4dc4cd18a9e 0x334e05682d09373) (w 0x207266ac04b0e25 0x6ea66bc829128a 0x150a66cc31f0646 0x89455f48919122)) (q (w 0x336e09a8c60957f 0x150424783ff106d 0x8fc1964cdd8a7e 0x4b211fc30f062a) (w 0x191a66fc66b0d1e 0x17642da4ce189ca 0x123c3d445d98446 0x2caa66eccdd0a7e))) (q (q (w 0x2caa671c7d71866 0x338c27d886d1862 0xff43d34b2b99ba 0x275a2edc5db0f3a) (w 0x16542ba479d8226 0xc441258b9493af 0x13941ff882c99bb 0x2952671c53f0a86)) (q (w 0x1d243da4a5589ca 0x1c7423384c68e93 0x2bac58685ae99cb 0x249e0e3892695d7) (w 0x2c3635588b516f1 0x1f52177c2ef0e4d 0x33945294ce7961a 0x1e72672c89b1176))))))) (q (q (q (q (q (q (w 0x12fc237479d89ce 0x22ec44d8a530e1e 0x1442d58a9e99d3 0x1eac272879e8b57) (w 0x2a7e60787ee8f57 0x1baa607c0291049 0x339227ac4f909ea 0x49452944f9824a)) (q (w 0x33ae1cf87a499cb 0x2de2676c11f0dc1 0xf2c3a74b798d36 0x3182323c6430c8e) (w 0x31645fb4cef8442 0x25144044bf78376 0x1434053815e99e3 0x33d605280fe99e7))) (q (q (w 0x15d257cc2e915f1 0x1af412d4cf786d6 0x88c2e9824e8d7b 0x1a3c095424f80b6) (w 0x295c263412b8cd6 0xfe466145d38992 0x20cc2dd88348d1f 0xa2c21a860494af)) (q (w 0x138c27086ea9987 0x560fd801499f3 0x33ee43484e51095 0x926195824902bd) (w 0x19ba67ec0550009 0x223a67fc1270252 0xb8a57bc34915ee 0x137c26d4935926a)))) (q (q (q (w 0x34062af89b489b7 0x1f22681c1850f91 0x5ac2634d0589ce 0x132a683c4351462) (w 0x6ea1d1c1230746 0x71c6174d09847a 0x219462e88669a17 0x317440a4d0d90ba)) (q (w 0x1e52409c8111026 0x4023cac1850316 0x31dc3f54d0f803e 0x1fb408886e898ef) (w 0x1ba640a886d0fae 0x1f5e06b8ab318a9 0x1e563ca8b7f0f2d 0x141610585b90a09))) (q (q (w 0x1f5a3e8c1830fa1 0x6243da4ab38686 0x124405b8ce896ff 0x1edc24e883699d3) (w 0x344e1fe889c9a23 0x1e4a40ac49d1029 0x34441ff87a9093a 0x3aa688c53f0a82)) (q (w 0x21b2075c8b50d16 0x1eca68ac7c3093a 0x13946184815902a 0x345268bc5430a7e) (w 0x211268acd1109ca 0x345a68cc7c30922 0x64c3d74d159a2a 0x6243c94d178316))))) (q (q (q (q (w 0x20e23c9cd170f2e 0x295c3244d1794ae 0x8c4e34a579072 0x338a011c2d1090a) (w 0x34543d5885115fe 0x2cd424147ab9a22 0x338e1a284ba938f 0x1352374c6e910cd)) (q (w 0xd944e34d11826e 0x2b2c65b8906938f 0x2c2459a88a9182a 0x310a59acc3b06ca) (w 0xff44484c43836e 0x32de1b284829123 0x23ba68ac22b0b6d 0x346e2bd88ef9126))) (q (q (w 0xff42a189530e4d 0x8423b891492a7 0x24560fa8c3e88ef 0x11fc081845712e1) (w 0x2f3a4b8c0d718aa 0x26da68ec2671162 0xed458749b78af6 0x287e14a8a1e961f)) (q (w 0x1dfa68fc2670e5d 0x8042b94d218b76 0x13ec5494d2383aa 0x2ace559836e9a4b) (w 0xd141d78a5f15d1 0x34a61dc80049a4f 0x30ce61884fb1865 0x1f363d684910f99)))) (q (q (q (w 0x199e00281dd0ccd 0x31be0be804718dd 0x2bea126c24d07bd 0x94464b43df81ba) (w 0xbfe2a782fe95f7 0xbf2180c54f0601 0x153c3c842fd8a9e 0x23462a788d08f23)) (q (w 0x2f9a298c53115e1 0x14bc1d14af18a5a 0x14be2938a068747 0x93a503c5231961) (w 0xaac61a424f84ea 0x14ce299892097cf 0xc0a490c335124d 0x153c64c43038a9e))) (q (q (w 0x1e76291879c924f 0x2d0261ac53512ed 0x148c3854b418a9e 0x29762a78a5c8e17) (w 0x1a723bbc52d0eed 0x149459545358a6a 0x3ae0c380ea8a4b 0x2c3234ec52b1a0d)) (q (w 0x153c4d44b0d8a46 0x2cae19a8bd29353 0x28d2293c5270d1d 0xc8c127468f866e) (w 0x28d62968b62849f 0x2cda5b1c54f198d 0x148c52a452b8a56 0x1e760c2879c8a47)))))) (q (q (q (q (q (w 0x349a52ac3391869 0x14b42e94b378e42 0x174e0c28b0c8a5b 0xefa586c04b1791) (w 0x263421f8453068a 0x2f4e5868004877f 0x1cba121c2430375 0x31ba61ac2670af6)) (q (w 0x29c42364c6f81ba 0x320e64187e694e3 0x302a64bc0630009 0x10042984c99885e) (w 0x31361258c4c9963 0x30ea4a7c1cf129d 0x43624cc783b2 0x1e843e887e48d8b))) (q (q (w 0x123c42247958f2a 0x3c431347d190b6 0x1a2c43d80950c52 0x10045e7875f0eae) (w 0x18403a8c4481e3 0x298e1a48a628eaf 0x3082683c4df0ef9 0x7f459a4c21836e)) (q (w 0x2cd65848ba7138e 0x349e18e811105fd 0x2a02695c6c111a1 0x13c46254a81890e) (w 0x16602c83e09897 0x34b61a481bd12d5 0xd2430289f50add 0x27d623f8483085e)))) (q (q (q (w 0x27d2637c06118dd 0x73c60e4d2f8ab6 0x34ce1fe85309a63 0x1e6a69acb7f0fb9) (w 0x30d64108825186a 0x7ec0f04d378fe2 0x34e60c9879a83f7 0x198a69dc5451a69)) (q (w 0x2b3c33a4d3d8a6e 0x206c30480d708fe 0x2b3e24784871052 0x3382697c0d71a5d) (w 0x2c6a473c4e511ce 0x325c4b44d3f826e 0x325c3cd4d379a6e 0x25a469b81931a83))) (q (q (w 0x67c61a41938f6a 0x1fc40c98c4102fe 0x2aca0c9c969129a 0xb440cc807703f6) (w 0x120c0308c6f000a 0x127440d87b501ae 0x25a40c98487091e 0x1cec66786ea8327)) (q (w 0x1c9c14f860b0ce6 0x222c2e685bd0b7e 0x156c1fe89ad0a86 0x79c03c88231032) (w 0xc541928c59136a 0x11c112857b184a 0xc945fb41e7800a 0x79c3da41fb8622))))) (q (q (q (q (w 0x139c38541e79a76 0x1cee03c88188b9b 0x1cea0f3c1e71041 0x35c40d80051262) (w 0xbba445c821015a 0x139c411853f0ab6 0x13c3e4881d0b6e 0x73c0fd81350282)) (q (w 0x141688225037a 0xbbe02f88211116 0x222e1938abf0009 0x20842bd82ef03cd) (w 0x1403281ac83cf 0x1ed4476805f12e2 0x121c247849d1036 0x1f720d6c88b0a6e))) (q (q (w 0x6b40f38545030a 0x6b62af888b0f92 0x206c3da805f18a9 0x64a0f3c48f093a) (w 0x153c4058d3d035a 0x344c40c4193904a 0x20745e483b7035b 0x1362177c81b0b9a)) (q (w 0x25da498c051169e 0x1e7440e4971815a 0x1e7609a81410f92 0x344c4d6c0671031) (w 0x20842bd8d1f0f36 0x143f887b5093a 0x1f242e9881c9567 0x273255fc1350282)))) (q (q (q (w 0x34d43e4894d064e 0x1ed4559817f031e 0x206c51e894a831f 0x1d4c243848f12b6) (w 0x1e6c20489b71a3e 0x25340678c41033e 0x58a559c8210af6 0xc9c0d28055169e)) (q (w 0x1e741778b4f8f92 0xbbe05680d7000a 0x1e6c40d89531359 0x1e76410857b1a3e) (w 0x4124d6c5d3169d 0x242c26c888302b6 0xba401781ad076e 0x2074498831103f6))) (q (q (w 0xbbc002879d135a 0x20842bd8d1f0f36 0x4163f88ab30fba 0x1f740828abf0009) (w 0x26da082c7f11566 0x6b63f8879b1162 0x1f2419381a51955 0x207422085d308ae)) (q (w 0x8845fb42ef957e 0x6943eb41fb83f6 0x7ec174802f15f2 0x2afc0d682ef087a) (w 0x206c06b847f000a 0x1f740828487091e 0x41641087f11566 0xc440d6c0490009)))))))) (q (q (q (q (q (q (q (w 0x1f740c287c9064e 0x1f22177c17f1882 0x25343ee818511fe 0x34f40c7810505de) (w 0x16e432841058326 0x1eb42e987ba831f 0x174c42442ef8f5e 0x6c22e9c7e70fa6)) (q (w 0x5f4031804916ca 0xd7448583468f3b 0x41608288249163 0x20842bd8d1f1a81) (w 0x137c4a049318fe2 0x254c44d89ad9032 0x1ee44984953903a 0x2062498c53701ba))) (q (q (w 0x347c3cd80671122 0x1ed43ee857b093a 0x1fc449880ad1042 0x33944a948918326) (w 0x123c410880b0fba 0x10bc26f8a289263 0x206a4a9c4dd09b2 0x224406780d71262)) (q (w 0x22460828193015a 0x252c3cd857b1a39 0x24c603187f11042 0x207445d869b0665) (w 0x64c498880b0fba 0x344c4d64931820a 0x1bfc61e49ad9136 0xd2445888bb1032)))) (q (q (q (w 0x206c23f8483087a 0x24c44d68487091e 0x22460c98d3d1122 0x120a498c4e10471) (w 0xe7c49880ad1442 0x2c941a489dd069a 0x20640bb83fd07d2 0x18c3ee812500ce)) (q (w 0x1a6c37f89b70f36 0x224c45d87270ea6 0x18e4410880b103a 0x34e43da49318fe2) (w 0x5fc62080631443 0x1f24289847c9453 0x24c451487dd030a 0x4140c98d3d1122))) (q (q (w 0x11fc40d4105800a 0x2246243848f030b 0x412498cd030fb9 0x1d4082c825127a) (w 0x207452686049567 0x280c26f84e70ec6 0x208c1fe855b128e 0x1f2403c89b51032)) (q (w 0xc542af82811042 0x8941888327044a 0x1a6c199880a949b 0x34b45374abf9176) (w 0x206c3da80d70906 0x26b4243848f093a 0x1e2c39e8abf103a 0x2bfa4d6c8210fba))))) (q (q (q (q (w 0x35c3d7881513f2 0x29344d647af815a 0x26b61148c9c902b 0x64c69e8ab31029) (w 0x20560028047020a 0x24c2526cd051039 0x24c2559c5451116 0xa9c0bf80631956)) (q (w 0x11ba55fc295054a 0x135a57fc48f12ce 0x2bfc2178b4f8a26 0x2afc16680ad08de) (w 0x123c498853717aa 0x22ec38780751036 0x206c2478d1b05aa 0x15b45528d1a95ff))) (q (q (w 0x29bc16681bd05aa 0x1e2c39e857b157e 0x34d45598aff01ae 0x208429b807517aa) (w 0x4140c98d3d000a 0x313c40c4105902a 0x4120c9c823103a 0x131a082c825127a)) (q (w 0x22ec38e889b1502 0x322240aca53015a 0x4144134a81890e 0x1e6c5ed894a820b) (w 0x14fc393806312b6 0x2ace40e882109ce 0x27741ff839f07c9 0x206c21a80771032)))) (q (q (q (w 0x19fa57fc0630f36 0xc5c472839709ca 0x16c456085b70b72 0x208a33fc2f30456) (w 0x2acc3e4867f15fe 0x207440d8435091e 0x1964463467f8abe 0x2ace0cc8c40918f)) (q (w 0x193a33fc67f0fb9 0x37403b864f94b6 0x31b233fc67f0fba 0x173c18a831117b2) (w 0x44c59c45cf8456 0x296e40d87c9091e 0x14fc338834f19f1 0x28c406280bf1196))) (q (q (w 0x1c3c410881b091e 0xd3c3704aff91e6 0x28c446580c5017e 0x2fc1ba86e0869f) (w 0x1c3c51888cb018a 0x14fc27184e1113a 0x21125b2c8bb11e6 0x2fcc4a28b650cb2)) (q (w 0x2d960b4803712d2 0x156c414876916c1 0x208c4458aff086a 0x4145b288211036) (w 0x19fc52d89b5006e 0xbba52dc81d0abe 0x226c243849d1a5e 0x339c39e8765118e)))))) (q (q (q (q (q (w 0x5a44b4878b0ba6 0x174e1cf873a85df 0x1d944fa80d70f69 0x1c64243849d0e7e) (w 0x174c26486530e36 0x208c2ad84e70226 0x157c2e788210f92 0x1f4c69787d48ba7)) (q (w 0x121c24e81130f5a 0x1d94682889b102a 0x173c2e9878b0e7a 0x4142e782ef0abe) (w 0xbbe2af8a5b0cfe 0x25a42e7c94518a5 0x18e456745d382d2 0x174c24e8c530f6a))) (q (q (w 0x4144b4878b0eca 0xc2a2e9c67f02d2 0x1c9c18b878714f2 0xc2e272853f11ce) (w 0x1d9c1a481bd1145 0x35c300848305a2 0x79c3da828100be 0x18241858487093a)) (q (w 0x208c445855b1052 0x1e41b741e79042 0x11fc24184410686 0x79c2e7848712e2) (w 0x89452d867f020a 0x207468082ef0ba6 0xbbe21a8cca83cf 0x202a0f3c1e70009)))) (q (q (q (w 0xd3c3ef430b8a9e 0x33943ee434f958e 0x3743d745cf9016 0x2eba2e9c49d175e) (w 0x22ec3878a31015a 0x1fba329c81b091e 0x205c05680dd19ca 0x174c4a28659175e)) (q (w 0x194c08288bb0d36 0xd3a2e9c1e70616 0x22ec387803700f2 0xd3e44d84e309c2) (w 0xd3c3f383331021 0x123c45d869b00ea 0x2b42e7434f9036 0x173c03c864e8b9f))) (q (q (w 0x79c185834f00ea 0x9c469841e78ba6 0x79e0f380048617 0xd3e13881cf04bd) (w 0x2f220f3c1e71039 0x2dcc002805180a2 0x141a889088b9f 0x302c26c842f14e2)) (q (w 0x2d0c55487c909be 0x156c4b485cf062e 0x2ea22e7c81b1046 0x17fc1a787670416) (w 0x136421781bb072e 0x137c6058323063e 0xc5c5a18aa90f92 0x208c2ad85cf184a))))) (q (q (q (q (w 0x1f2426f8c988b9f 0x174e505889b15ea 0xffc3b484df0cf5 0x12c3cd860109b2) (w 0xf7c4f480630502 0x194e4b4800502d2 0xc7c0dd830b0009 0xc5c5a187c90646)) (q (w 0x174c2e78653184a 0x208408288230ab6 0x173e1dd8bc88617 0x79c1858b690009) (w 0x2694168430b8c12 0x2bd43b3805f0e7e 0x2084411855b0bfe 0x10bc0028b690ba7))) (q (q (w 0x35c241847f0692 0x123c24e881b0f6a 0x20a4304830b090e 0x144188430b83ce) (w 0x19641854051800a 0xeec002430b820a 0x10bc57a855b1046 0x226c26f84d709b2)) (q (w 0x202c2a788210c12 0x26d42e946539052 0x2244241842f0692 0x206c3da800501ae) (w 0x194c243848f093a 0xc2c2af88290c12 0x79e082865903ce 0xfc2185c9dd1031)))) (q (q (q (w 0x11c0f3440d881a 0x13ec3e441e7800a 0xfb41de45d39052 0x194e514896887db) (w 0x207441484e50d39 0x194e32980048cf7 0x1f7233fca290009 0x280c48e895f0cf6)) (q (w 0x206c24786590f16 0x79c329867f020a 0x14033864e8ca7 0x34d406b853717aa) (w 0x24f40f386530cfe 0x19ee49e867e8ca7 0x302c18b8d0711c9 0x146179843f00a2))) (q (q (w 0x220c1d8c3b11635 0x33bc0dd471b8962 0x19d4147871b15f2 0x154679805101ae) (w 0x14dc5ea800512d2 0x19ec498817f1a6a 0x106c1db83f080a3 0x1df238dc3490616)) (q (w 0x16041708c750632 0x18244ec862703ea 0x20a2170ccd10ede 0x19c436982e1169e) (w 0x11c457080c50cd2 0x206c21f848f0e36 0x202c3c5891d006e 0xb8406b867485c3))))))) (q (q (q (q (q (q (w 0x39c08282b30fba 0x15467989691042 0x2afc498817f1a6a 0x19ec5ea800500a2) (w 0x23dc0f385370ca6 0x79c329867b1262 0xb862ad8c5080a3 0x207441186539032)) (q (w 0x14dc0328bd48cf7 0x1c6e4bc86268da7 0x14433f86d30009 0x6443cd405183ce) (w 0x24f402841e78f92 0x19fe0248b7280a3 0x274a369c051104d 0xa5239dc3b507ae))) (q (q (w 0x6dc0da82cf18fa 0xc52167c59d0c6a 0x5045e44767844a 0x1eb62ad8a248ed3) (w 0x1ebe4f783bb09a5 0x269a3e9ca2b1885 0xedc3b44815885e 0x228e5aa87f09117)) (q (w 0xc52463c13f1399 0x4f455648e78eb2 0x24261268bb691ef 0x40408382ad0155) (w 0xab61ec85ae8157 0x1fda4b8c1e51125 0x7458847498e92 0x79409284c6934b)))) (q (q (q (w 0x1f9234ac9f90d2a 0x1e4e3c987bd1916 0x1f243da81810fb9 0x28d417c89c88303) (w 0x1d2c38e877b0b4e 0x153c64688bb1126 0x1faa3dec1e50b76 0x14720f6c84d03da)) (q (w 0x2222449c3410686 0x71c35e488983ca 0xe7c3de46bd83ca 0x2736503879a8f7b) (w 0x27be41683fd1099 0x1c520f6c1ed10c9 0x4943ee49f5873e 0x272e1b189ca93f3))) (q (q (w 0x7943a48a130fed 0x24c6498881e9453 0x296e3ef83fd0fd5 0x207a538c0df1579) (w 0x1e144124a219442 0x2a0c3ef4a799032 0x1af43fb4a838f96 0x2222554cc951042)) (q (w 0x2064411879b073e 0x15402d822e9113 0x120c217876c955b 0x275a3b6c1e508fe) (w 0x76c2bb49d783a2 0x116450e4abd86d6 0x24cc43c445988a6 0x1ed243cc1e512be))))) (q (q (q (q (w 0x7944f04abf951e 0x287422c844093c3 0x27064e08836943b 0x1b5e62586d70f21) (w 0x1e465af8c571595 0x5c2563cb3b0009 0x7940ba417183ca 0x11b60f2846c82eb)) (q (w 0x14fa2a1c1e50a85 0x7940b9453f83ca 0x5be0f2816e82e7 0x13220bbc1e502ed) (w 0x79426344c983ca 0x13160f284c4898f 0x14f22a0c1e50a81 0x794238453d83ca))) (q (q (w 0x11ce0f2847288e3 0x132a237c1e508dd 0x7941f344cb83ca 0xfa60f283e887cf) (w 0x25da1f5c1e507d5 0x79446f497783ca 0x226e0f2889a91bf 0x27624ccc1e51331)) (q (w 0x79450949d983ca 0x22660f288989427 0x1e2a355c1e50d55 0x794501478b83ca) (w 0x22ee0f288ba9407 0xc0a32ac1e50ca9 0x794529430383ca 0x29760f28a5c94a7)))) (q (q (q (w 0x28f254ec1e51539 0x7946684a3d83ca 0xd660f28358959f 0x29ea44ec1e51139) (w 0x7946094a7b83ca 0x2bd60f28af495c3 0x251a57fc1e51631 0x794452494783ca)) (q (w 0x1afe0f286be914b 0x1df23bfc1e50efd 0x794397477d83ca 0x28260f28a088e5f) (w 0x32ea588c1e51919 0x7944de4b1983ca 0x28160f28a04937b 0x2dd25a1c1e51981))) (q (q (w 0x7946664b5583ca 0x9560f2825496cb 0x248227cc1e509f1 0x7945a0492183ca) (w 0x3ae0f280ea9683 0x32fa5bac1e519d1 0x79468d4ba983ca 0x2fce0f28d209793)) (q (w 0x1eaa5fbc1e51a39 0x79447747ab83ca 0x282e0f28a0a91df 0x64a028c1e500a1) (w 0x794082419383ca 0x304e0f28d12820b 0x23ea4a9c1e512a5 0x79436948fb83ca)))))) (q (q (q (q (q (w 0x1b4e5bc88ba83cb 0x28725bcc71d1175 0x1c3c2384c359226 0x312e0ce87c8987b) (w 0x11ca48fc91f08e5 0x6c0f14c4f86a2 0xea61d4890683c7 0xfa262ac019065d)) (q (w 0x1540af4a6394c6 0x1e46284879098db 0x1afa644c34907d1 0x158235fc39f042a) (w 0x31640ff8a2b129e 0x7645c282d310fa 0x2d3606f8b4c9917 0x150202cc5dd00b1))) (q (q (w 0x316a2eec3f509c6 0x195c166847f0552 0x316e26f89c88553 0x3182646c11102e5) (w 0x7fc6104c998272 0x327600180e29843 0x1a4c655c7270a85 0x32fe0ba83fd1977)) (q (w 0x330622380a10dc1 0x7542c982e91561 0x33364ae85409563 0x5f23cec13b0f39) (w 0x18da667c1310336 0x23cc29e42a98552 0x25a668c48f1176 0x22d43554ce590e6)))) (q (q (q (w 0x161a674c17719cf 0x24cc50145878276 0x934125816699df 0x3e404b424d8bca) (w 0x1d6a679c05d02be 0x16d23adc6510cae 0x8541814cf98baa 0x150c4ae83e89a07)) (q (w 0xf441f6495d87fa 0x33e61d58cf887db 0xe1e1c6838713a5 0x5a464a826704ad) (w 0x1f24273881e992b 0x34160be8ccf0346 0x5b40c9878d07d5 0x1bf41f5416d87c6))) (q (q (w 0x1c36239870d0f1b 0xe7c386416d82da 0x13c4210470d86a2 0x1f240ce8bd68843) (w 0x1f742a7880b0842 0x2f5e05684bd02da 0xc444dd820b0cf5 0x1de419381310df2)) (q (w 0x139c1ff88290f92 0x202c5eb881f09ca 0x5b43ee83e30a9e 0xd4425e859f073e) (w 0x1a44a6467b8e1a 0x19ec3cd8d050ef3 0x5b43ee854f1016 0xd4425e859f073e))))) (q (q (q (q (w 0xe7c257870d015a 0xa04295416d86a2 0x133441344af8b0e 0x12bc295c4950922) (w 0x1ed440d80ad0ab2 0x142e7881d019e 0x12be06e80d9129a 0x206c067852b0f69)) (q (w 0x196c5dc458781ba 0x14115894d0cc2 0x131233dc4af01b2 0x192c1cb882909ca) (w 0x19ec40f8c050b6e 0x161c518870912be 0x173c40e8435095e 0x2534002822b0622))) (q (q (w 0x2b406e80d91036 0x1ed402f8c6a895f 0x27743cd89570922 0x1194002894b00d2) (w 0x173e44b86748b0f 0x19ee3da84911671 0x19744a58727181d 0xcc4263882711f2)) (q (w 0x1f24273810b086a 0xcc609f881d0262 0x1c360c880690f35 0xcc440d817b18dd) (w 0x253409887c90e1a 0x225e518881c8663 0x2f5e4608a9712d1 0x303e1a4896113b9)))) (q (q (q (w 0x5b2682c1870f69 0x10043cd416d886a 0x253c1a7826f104a 0xfa41cf8823044e) (w 0x25a42a7880b07d6 0x334c2394d079182 0x10d468386fb123a 0x334e4608969039e)) (q (w 0x277460782011991 0x23044b4881b19a6 0x20645c68968981f 0x195c4134c0f981e) (w 0x140a08b0c99a7 0x202c607881d0032 0x25a40e782d10a9e 0x1bdc1f44c0f9182))) (q (q (w 0x16e420083490bde 0x157c4aa879b12c2 0x12c03282610402 0x1e440c894f136a) (w 0x202c112834f104a 0x255646089690a9e 0x9405084490dc1 0x181430085ef079e)) (q (w 0x1d4c0b78093012a 0x256c45a868b0ec6 0x960c387010df2 0x193418b87551051) (w 0x207426c8c2509be 0x9c01283e7073e 0x208420081870ab6 0x348c023804b0f36)))))))))) (q (q (q (q (q (q (w 0x1f7412f826104de 0x1e440c8037039e 0x202c112834f104a 0x158446089690a9e) (w 0x143da89551046 0xa0405680df01ae 0x73c60782cb05a2 0x97a012c8c112d2)) (q (w 0x318461282c7172e 0xc460831503f6 0x25a42a7880b044a 0x2e5c60e4027808e) (w 0x9e012802682df 0xb1c62c8cd504bd 0x8c40d43cf844a 0x132a3aac42f086a))) (q (q (w 0xe7c3aa8605150a 0x20742db88230ab6 0xf8c0858141009e 0xa045c2855f1042) (w 0x202c1128027059a 0x255646089690a9e 0x1f743aa8c870e2d 0x2e14410855b07c6)) (q (w 0x209a38bc8c112d2 0x263c41287558cba 0x20a426c84df1392 0x92c46c8823062e) (w 0xb340018c2518b2 0x202c01288c103f6 0x1dec02589690a9e 0x8c5864c0f8f0e)))) (q (q (q (w 0x20746078605085e 0x2364411855b0e2e 0x309441487c90496 0xf8c4aa81fb18c2) (w 0xa045c288210006 0x89401382cd18b2 0x202c01288c112d2 0x965eb80238a9e)) (q (w 0x206a011c023135d 0x94168402782da 0x2062011c8c10046 0x964b4802300fe) (w 0x1d5430f80511445 0x1d5618b8c5a8e2f 0x25a403c80250009 0xb4a011c0231032))) (q (q (w 0x964608969152e 0x322c608801d12c1 0x207c2008aee91b3 0x1f7432e865f104a) (w 0x2556011805f0f6a 0x182423889230d6d 0xb544aa8827092a 0x8c02f87b5016e)) (q (w 0x2dbc5f749238fba 0x1ed405b82d5092a 0x334c011805f0fba 0xc2c3cd89231052) (w 0x208403f806b1032 0x14161896911b2 0x153c40588c1004a 0x248e011805f08ca))))) (q (q (q (q (w 0x15ec3048c531049 0x8c16a862d0c56 0x2586304882892ab 0x208a319c6330045) (w 0x1dbc4a787871996 0x209c178895503fe 0x2a24243842f0c66 0x2084491881b134a)) (q (w 0xa3c161800511b2 0x153c40580250502 0x8c02f88c112d2 0x141c284832c804b) (w 0x18ce26c8781184a 0x18cc40e864f004d 0x322c4108051103e 0xc460854f1016))) (q (q (w 0x1e440c804b008e 0x21f4413802512d2 0x208a013c02300be 0x17c0138c8b1a02) (w 0x23040118969004a 0x5ba013c54f1016 0xc546128c610586 0x9c17581fb0006)) (q (w 0x23040118969044a 0x153c4058025008e 0x202c49e8314804b 0x230401282c50a9e) (w 0x8e01280190046 0x8c11289af0049 0x8e4b4854f1016 0x139440f84f11895)))) (q (q (q (w 0x5b43b4881c804b 0x208c06c800508ca 0x153c40588c3095e 0xdb441040278046) (w 0xc542b08027058e 0x1dc025894b0092 0x202c4a684af08ca 0x230c06c80050a9e)) (q (w 0x1bdc1f340278046 0x1e6c57d840113aa 0x15d20b7c8251032 0x8145868005003a) (w 0x31f43c081bb03aa 0x9c011813f08ca 0x15d2257c54f1016 0x7402f887d0c62))) (q (q (w 0x12bc5e9801b18d6 0x153c405813f08ca 0x4fc5e944af8046 0xc441928bb88c67) (w 0x1f41df822317b2 0x4fc23286330006 0x157c011854f1016 0x6745004769895e)) (q (w 0xc541478587103e 0x1da4257817d02fe 0x202c09f8003004e 0xb4a460c0230a9e) (w 0x9c00d88c1060a 0x11b2460c54f1016 0xfac37d891d0a56 0x29cc4d58397085e)))))) (q (q (w 0x2366011854f1016 0x2bec413860901e1 0x15e42cb8599104a 0x151c2a58913072a) (w 0x1ed432d882911b2 0x31642c3881f0342 0x1e6c3f888c1061e 0x74008894b0616)) (q (w 0xc03e806900f6 0x9c0be817f08ca 0x8c2a7880b027e 0x11945e98769095e) (w 0x8c2a7880b027e 0x78c81d1186 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(4,1188999232510689289),(10,126455515504777),(17,1294399),(18,725166959570427995),(19,10134151231),(20,12987016787981905813536),(26,515043509127709532471063355532),(38,71032730754029767500349595),(40,9150620989088540336225),(44,72845898136035275971076235),(47,12416393279),(48,118209916428351),(67,113261375897744),(68,12618009843415447429145),(85,65289816399338940839149704),(102,87421443301514),(117,1072082975572384044922563665937),(120,6040510527),(130,9150666050926625734753),(134,1841989291971141638),(135,15089576277628300705802),(141,711654509138894875),(149,17530531315172179787726854),(173,14832607381),(182,3948067152569081389119),(183,72543149884023191816978479),(184,10551816850933027127318),(185,1288063580436160538),(186,1288063580436160534),(187,1288063580369010710),(192,86871888822305),(194,118761349890134),(199,1139544860908814445),(201,12766200861180406939674),(211,88521223381088),(214,1400966),(217,222104838832168),(224,31131758528153741401669642),(225,13208413748962376736809),(230,30829600828698431366184966),(241,126456052383911),(242,1117019163707097185),(243,85771571437601),(246,7018308004812538888719964559761467),(252,101716571013289),(253,9334894775043940892811),(257,900821639964467334),(271,1058444880224018600),(278,8707921672960638042284),(284,61147003124512628533347499552801423432),(287,9298001285247925452954),(289,130304208887976),(292,5111711970866114490478215791067284),(294,623994324093756131316914692244),(295,8892389092256384262289),(298,279249568330498086),(302,12215263399),(317,127008760971335),(318,14832845011),(324,93694038682141518159069203),(328,102266997989527),(331,1378133375638200343),(340,75264192533156596718952598),(342,1058470171273437386),(344,16443482301),(359,5030631863352923613376155722498198),(367,299606879753503323454850826265),(368,13355924651156800397354),(375,13651072556336153288754),(382,1414163272303001642),(383,1414163272303001626),(384,1414163272302936090),(385,32438948806682),(389,126458200178759),(407,119861197062279),(408,6899906529720758181951),(409,1288079525166710815),(415,220457719136328),(423,1085468127255675049),(428,846849518089030855946956030024),(438,8523413693231168536710),(440,8486466158589753508040),(451,1058466323519627465),(452,128107534688406),(460,27506161805062804009533446),(465,12765628834200420605963),(466,32039412254177976394006534),(468,8523382168583667310797),(470,954876934080757899),(472,8080597252170094690443),(479,8634062632476034154634),(480,9334894774494990540970),(487,581888342498510284646044065931),(490,129207784546474),(491,986403230916870298),(494,1135039063399309484),(495,968374537145278527),(498,26599578134329822517215302),(499,183623811194954),(500,183623811194950),(501,183623744045126),(502,119860794843274),(518,1085484072322023622),(521,1085485721589465289),(528,123701299994653),(556,8486497687635838484680),(558,12617969311018801094687),(559,62871780463815627174445190),(561,73752592536779443454320793),(566,1540279456911474758),(567,1540279456911474710),(568,1540279456911376406),(569,1540278906820018198),(571,119310837670039),(574,120960977158283),(592,36271058496239748084465688),(596,123709622509772),(602,123709622419609),(604,9150634522432981614804),(609,13651032017341363142683),(610,1558296054712647754),(611,1558296054712647706),(612,1558296054712582170),(613,1558295504352788506),(614,2039904),(615,102816753819818),(621,986403780672307293),(634,1837521980522823709),(636,240188176272914178472988114975),(640,37480131907821365445066780),(641,123709286916303),(642,71635164107590729787113519),(645,139103053766856),(647,1139539913039519898),(652,139103053611165),(653,203424885522482),(657,4612208489316584243260),(658,7140032177226189398194071995605024),(659,12987052816778924777545),(660,240186966941153587736965496854),(661,5973401625),(662,104575478007445987801645062),(663,12987052816778052313120),(664,1504258906229702735),(665,26599578080272879938953242),(666,355818457570467866),(670,1585320401323098192),(671,1585320401323098144),(672,1585320401323032608),(673,1585320401054597152),(674,1433759),(679,516155),(681,981903480452710550),(706,62476251402708055010567876863376916520),(707,569507732294208461258707427360),(709,297137346941367964621597106216),(710,891425031574052344718489616454),(711,8338468814851498491950),(725,130305953980587),(741,33853944816841031007174696),(742,29319808829440770737152022),(743,1035928531555958934),(744,1085496717980852429),(745,138548934877277),(747,76473708738656327804879028),(748,1058458625931436205),(749,1080977169931051089),(750,12986944727088460570656),(753,623994626214584615929455706284),(782,9298262511619103187123),(793,986405978688970886),(794,131957033476281),(803,7707625169460437423097580949741640),(807,8486484176836486152326),(809,13356370509719738736682),(810,3473470),(818,213856219643910),(819,1040432681274564746),(820,216055242899462),(821,218254266155014),(822,213308745809960),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,8486326530506415587462),(827,1117020813109133464),(828,3481969),(829,45942760223581605286092826),(830,3547451),(831,986391685037809803),(833,3350797),(834,1139513522210095274),(836,3514641),(837,3547409),(838,3350807),(839,11437373169657520209951),(840,3350811),(841,3383583),(842,27808651527885493341773846),(843,157787704016946),(844,2744607),(845,3514655),(846,856757873737670986537629917215),(849,3318049),(850,216057524879400),(851,218256548134952),(852,216059672625224),(853,3539006),(854,229255959691314),(856,3350823),(857,3186987),(859,13872496542762007986201),(860,824256600088977543),(861,15100485749),(862,463904850170994730),(863,264946674421302481895047954479),(864,3547439),(866,17531416866987303042629638),(868,168780672630856),(869,8523382168583801094294),(870,15705358435),(871,990912328639307915),(872,3547447),(873,409861653098913821),(875,4612231004014038630429),(876,3416379),(877,13872496542762679066649),(878,136355885244595),(879,916110691831119367050493263912),(880,3099395317538511470598),(881,3187015),(882,222108463186019),(883,222656742391880),(884,6369300612288459074867893543829551),(885,224306009833544),(886,129757607059595),(890,1139539913509396685),(891,3023183),(894,3481935),(895,3514703),(897,3187027),(899,3383639),(901,29319845736440270485192726),(902,716146564296613917),(903,3514711),(905,129206173704365),(906,13356005721448725102666),(907,132506587684998),(909,7626485627525184335897074103386156),(910,3514715),(912,1085496717980950733),(914,396364600662482975),(919,34155991763778151360233489),(920,986403780672577675),(922,1824024375511933004),(925,8670956116774760267930),(926,3449191),(927,3481959),(932,136351656902713),(933,3481963),(934,203424886317172),(935,33853944816845430664527933),(936,124829265653040831970082903),(938,14020520895449146466411),(939,968374536943951935),(940,102816082649247),(941,9335115471769600229555),(942,71032730812578761746538634),(944,17833685210871661313736710),(945,3416435),(946,3449203),(947,842270998598467723),(950,65289927034732198289334346),(953,118208171532426),(954,1080963428250878096),(955,409871001766641726),(956,102815008776337),(958,563016480049315900),(959,563013732344234046),(960,102816753819802),(962,4169401060405654708286),(963,3383667),(964,1855551773738893372),(965,3440702),(966,233651523108934),(967,3800439155134609088574),(968,1040455223813529757),(969,1008893188151312417),(970,1008893188419747873),(974,76472823074230868873756811),(981,7140032177226632345236223594078240),(982,13208413754460539248710),(983,8117553796213143863435),(988,1117015867252736089),(990,37783101309053563839307835),(998,7895909108658951888924),(999,981870484633411611),(1000,9298167937122211668057),(1001,1040455771220271273),(1003,534855084556336815274632355976),(1017,8264925050529462878257),(1020,8486430115490425069607),(1021,9150593984536427307062),(1033,931005871798895159290219675704),(1034,1666447868993413170),(1079,95667176218673),(1080,12322934001327489499206),(1081,14832836817),(1082,9150621011629736509529),(1083,783720354011021446),(1084,1032498516613678037151657975890),(1085,3449209),(1086,136351858401432),(1087,9150593986187708997784),(1088,129758144315531),(1089,119311441690777),(1090,3023151),(1091,29319845736440270149648410),(1092,70729761154585853885636640),(1093,986405980031377547),(1094,13872496542763753201752),(1095,13577312604388730871887),(1096,945838393240854617),(1097,1135030266232520905),(1098,3088695),(1099,1540350925234429974),(1100,544999332492329016),(1101,436899747295903776),(1102,436897547735777312),(1103,8855473062466563088465),(1104,8855148803293056737310),(1105,1058448728715903022),(1106,4464634545523806371902),(1107,1058466873409683663),(1108,9150666051479267770566),(1109,1663110),(1110,119311240405195),(1111,1508768004556062768),(1112,76472638732920062094139546),(1113,116562259992721),(1114,3547423),(1115,13614057440758265421832),(1116,91277699689437103546294314),(1117,3506238),(1118,1302574),(1119,10603716663),(1121,1491007),(1122,1040450275608043655),(1123,986391685037818015),(1124,871575682010008341325995057232),(1125,1540281106246066246),(1126,120960977592459),(1127,1040440377856114857),(1128,1360145915297792047),(1129,1040423333815083071),(1130,14020088512500382261301),(1131,118211527385238),(1133,1288082823433150489),(1134,121504357154906),(1135,1771099121151472033814),(1136,1044962122311065775),(1137,917600),(1138,103914385932346),(1139,842270998598508698),(1140,968361891486449817),(1141,1013428127954157718),(1142,11745353862),(1143,544992735422562360),(1144,55314591967526261657600136),(1145,3514721),(1146,3449143),(1147,1058466873409265803),(1148,3383643),(1149,29319845736440270149992480),(1150,2580767),(1151,102814874558598),(1152,87421711769734),(1153,3099395317540793450536),(1154,1013431426891784399),(1155,1040449725382910154),(1156,76171182131349388417908877),(1157,1139531116141191322),(1158,3481903),(1159,13892837510),(1160,11437814525719537303574),(1161,123709890977992),(1162,3874072990348069928984),(1163,1843320),(1164,15100518517),(1165,120407194820742),(1166,3449175),(1167,1292580927314640918),(1168,56628540211247),(1170,968389382431498375),(1171,91282533493058972573630511),(1172,1139531114798727325),(1173,1040432131183337622),(1174,7969930299079226622057),(1175,1396148323769171990),(1176,123155906789409),(1177,3416445),(1178,4427475311459307946008),(1179,76171182131347190535766170),(1180,213310893555784),(1181,188574029463602),(1182,1269894),(1183,846779546028318854),(1184,990912328437547147),(1185,10671448110),(1186,4612122917624927993888),(1187,436899746759032864),(1188,102816082649222),(1189,1302606),(1190,102815008776326),(1192,12215238719),(1193,542278793642921171429886263318),(1195,29319698108434588065071121),(1196,1139499226880999568),(1197,3383631),(1198,4169401058206027399200),(1199,3416411),(1200,16912425077),(1201,1035947767908458579),(1202,15100354663),(1203,14630445139),(1205,13208413754460270542886),(1206,1053929181136314398),(1207,1053965465020031072),(1208,3383358),(1209,66196252509633430609363084),(1210,8892375592454766067885),(1211,34087008198678),(1212,36573880323514957748928556),(1213,1135030266030686301),(1214,1058456975791464618),(1215,129206173802669),(1216,1135039063399211180),(1217,1080987070167130256),(1218,8633918497494601515146),(1219,120410080493651),(1220,716158662750707862),(1221,968361341596418201),(1222,8634062630277010899082),(1223,1711436585998450748),(1224,1695903),(1225,9298154412583192723617),(1226,8486484158686758821927),(1227,837770147750133895),(1228,12987016787981636993041),(1229,1918659564040838266886),(1230,32340684347767820887670790),(1231,1693419986251063352),(1232,14020088509751603503133),(1233,11142315339769518088230),(1234,14497276039),(1235,1666400589724663858),(1236,1396148323836420118),(1237,990912328639144095),(1238,1058470171944280203),(1239,1237130),(1240,129207784136843),(1241,129207783759915),(1242,15772434571),(1243,111225640025575111036100625),(1244,109411771653779054783848495),(1245,3416427),(1246,481918149437308975),(1247,13577312604388663763017),(1248,1135043459364593742),(1249,1058466323049865370),(1250,13892837422),(1251,74962256293718162583183510),(1252,14020088508102268911676),(1253,968386083560824967),(1254,106390785351392678063595552),(1255,1013428127551529110),(1256,85770296074299),(1257,1058466322915647686),(1258,13577366650333239574576),(1259,1121523314097250473),(1260,563016479780880440),(1261,1058469622188712090),(1262,126458199138375),(1263,995413729243398294),(1264,414381199000584218),(1265,968388282987135177),(1266,1058469622188753101),(1267,3948017612972844769342),(1268,639006),(1269,4612122917624525439038),(1270,127007620407462),(1271,8855419053355559501905),(1272,968389382498336903),(1273,1062942976655351883),(1274,109412398870107956041179215),(1275,916185040805901156987932467227),(1276,86867525984283),(1277,64987548258139110620332170),(1278,1040449725517127830),(1279,12765709902292852490266),(1281,3407934),(1282,4612194984014522073136),(1283,106390084321065885076029457),(1284,32989308665882),(1285,4612122915973915475997),(1286,100616656593031),(1287,279798327893830694183488397329),(1288,1589839395724034140),(1289,279253966913945622),(1290,118761685926023),(1291,113813010128967),(1292,1058466322915647623),(1293,8634058125577939419334),(1294,69521389070625237620080840),(1295,69520097645399546329940136),(1296,123155504037921),(1297,1974368),(1298,13208413754460270772294),(1299,824256049930616982),(1300,9150404799259163901974),(1301,1040455771153162409),(1302,8560329705974331457736),(1303,1040455772629491847),(1304,1540281106246066198),(1305,614085967264501865862003212471),(1306,12765628834750780792858),(1307,8707921672962785788108),(1308,123623216985053249566662666),(1309,1040450275608510671),(1310,12323397936965059477583),(1311,26297235985448724523532298),(1312,544757696257672149703024877708),(1313,66498742218954119836795020),(1314,3911169165215450349574),(1315,128654538801323),(1316,127558852591655),(1317,127000640020519),(1318,119857237205085),(1319,120960976576539),(1320,537330963638765373199603695760),(1321,279240771163602966),(1322,355810211233259542),(1323,940910601039015841510602686524),(1324,7600878270131204579382),(1325,8855364983771751915550),(1326,114860719424487787185266717),(1327,9298240006267967611082),(1328,9298240006267967471818),(1329,12323397936960361848855),(1330,1288077325875019807),(1331,1657454962584387664),(1332,96768768688283),(1333,225331384385924658206408327174),(1334,27506272508047443628711954),(1335,102266863665302),(1336,972895730502393991),(1337,990912328102273183),(1338,1058466873409667279),(1339,842274846889312426),(1340,8855364950236311781438),(1341,4612194984016132833342),(1342,120960977551387),(1343,76171182131347190535807180),(1344,118211593576471),(1345,856716772695067061192363753550),(1346,3039579),(1347,544757697290793403921059741836),(1348,14430126215),(1349,1035927977034801206),(1350,931039717331005828323848421448),(1351,972895731106177177),(1352,113652604392412726822567977),(1353,14020088512500718198876),(1354,981903480452710598),(1356,972895730301067417),(1357,1044962121573015718),(1358,1504253408134668358),(1359,9298140884736309698590),(1360,481935193277063230),(1361,990912328102027398),(1362,118207567044679),(1363,1630361895557636173),(1364,1035927980456927274),(1365,986391133470056598),(1366,8633859946850014077069),(1367,1058466873409495179),(1368,72846303851798961763590289),(1369,824246153520562329),(1370,127008761258150),(1371,986391685037965469),(1372,1040450275608019079),(1373,102816552403098),(1374,1040455773166362759),(1375,972895731106177048),(1376,1058449279075721355),(1377,118207768879242),(1378,1058469622188785869),(1379,968374537145409674),(1380,13577366650333038387277),(1381,1040451375187288265),(1382,118761684885527),(1383,3383355),(1384,120960977158219),(1385,139100906021032),(1386,121510733349021),(1387,1040450275608092807),(1388,972895730300870791),(1389,1040433780786118791),(1390,1040433780786192519),(1391,120960977551443),(1392,481941789675601958),(1393,136903762043084),(1394,1040450275608289415),(1395,12987070831177098764368),(1396,990912328907784394),(1397,9335110971468507898056),(1398,846779546498138282),(1400,12322906976431257542726),(1401,17531343052985563827470346),(1402,63778251751486),(1403,911193692718559914615343013959),(1404,65288746528717261354746001),(1405,131951059410991),(1406,87971601760283),(1407,36574175493945280184918033),(1408,130306826453197),(1409,8670879544584166523034),(1410,76171182131347190535864527),(1411,8117553800061971488970),(1412,1044962122311327951),(1413,1058466323519676623),(1414,986405978688929931),(1415,71032730817082911062605962),(1416,3473467),(1417,118761685901447),(1418,13892722822),(1419,1695889),(1420,4612194984015730008106),(1421,986399382491603098),(1422,1040445877025063113),(1423,76473708738656327737770163),(1424,59485062437019035034756677438475403335),(1425,299610809242095478857383075846),(1426,1504264404458922058),(1427,121510599155912),(1428,1058460275534569670),(1429,11437526291494759424041),(1430,1040455772629557383),(1431,1044962121035997319),(1432,14631510227),(1433,500916249596007452945182734355896176640080),(1434,9150666051479267893455),(1435,9298217483321558614221),(1436,29319808829440770737152026),(1437,968374537145409671),(1438,4169401058206027431968),(1439,13577348635934461657136),(1440,32989308600346),(1441,37781108826483329887191071),(1442,2039932),(1443,1117024664621359281),(1444,37783396502006285545832488),(1445,11208417418),(1446,972895730905047175),(1447,1139531116342124698),(1448,1013428126947156118),(1449,64987511112390551941013536),(1450,7708187196958688130282974519984208),(1451,1116992771535577142),(1452,1842004685268148230),(1453,14020088496554242416693),(1454,1824007878944710662),(1455,123709890822301),(1456,1666400589724794962),(1457,11585037196439035723823),(1458,481941789944037418),(1459,1058449279075868826),(1460,1058472370967634059),(1461,1693422187489067096),(1462,1044962122311000233),(1464,2072672),(1465,986391685037899935),(1466,29319808824923427214450713),(1467,1040428282691272873),(1468,2842686),(1469,9187446931491174793366),(1470,1015904),(1471,83569393541151),(1472,71032878327982357176762523),(1473,1139531116342476954),(1474,1040432681274695830),(1475,118209782145162),(1476,1896072624640639014),(1477,8080651300866537078923),(1478,1695919),(1479,1121523865061097589),(1480,114363102445643),(1481,1950092726733496362),(1482,1135011021960085660),(1483,1135011021960126620),(1484,1135028616763613340),(1485,9187311815254539993232),(1486,14020088509751536091181),(1487,842273197621723275),(1488,8523413684433464967302),(1489,1396148323836420134),(1490,981902930159517831),(1491,1040455773166624934),(1492,32989308706842),(1493,69823804979453883109982342),(1494,203423811911730),(1495,8486340044054076768390),(1496,119861197455510),(1497,13651113082135461191735),(1498,111229846284081118363385904),(1499,1062978720112394410),(1500,76171182131347188388020378),(1501,1035930181158944918),(1502,15503999111),(1503,1666430276807368786),(1504,1139531115805253786),(1505,1139531115805270173),(1506,1040455769877831815),(1507,120410886193306),(1508,4464621029226359275576),(1509,11585118260682304167978),(1510,12685099187),(1511,13577312602188029493265),(1512,1080994218401956011),(1514,123155906691105),(1516,1085496717980573866),(1517,12322888965331752706065),(1518,113257281757265),(1519,13577731441903123890273),(1520,164378196393990),(1521,17531121683048928624328710),(1522,3039585),(1523,103916131229846),(1524,6936818044912748806298),(1525,846779545692659851),(1526,9298240006267967332527),(1528,100616522227758),(1529,4612208498113751253054),(1530,1433745),(1531,4169432578454475628561),(1532,355825057190625311),(1533,123709286916241),(1534,1302673),(1535,1085466478122492072),(1536,132503232192687),(1537,1058466873409249419),(1538,129758144512139),(1539,13577348635934797389872),(1540,132505379938449),(1541,990912328639144093),(1542,13355929156955920621615),(1545,4169401058206027333664),(1546,1117024664621293736),(1547,1008889887535603799),(1548,9298212923638247186507),(1549,1080981022584717456),(1550,96768768655499),(1551,16443457747),(1552,837770147884556457),(1553,7895918098815776399390),(1555,8855364996965891448886),(1556,12322888959833724805151),(1557,1044962118284271751),(1558,120406858768467),(1559,1612347497450889254),(1560,9298086833846011830353),(1561,76169927396920719559073873),(1562,69521536658088626178605256),(1563,851282596503937190),(1564,85768416796697),(1565,9150666051479267508390),(1566,1932092624492609558),(1567,2103172047373022330904),(1568,824246703410593945),(1569,1040433780853498025),(1570,828762948495466634),(1571,8265069165717538734161),(1572,6863017558368784269462),(1574,76171182140359338062487722),(1575,12618036865013211848726),(1576,13355924648408021327914),(1577,1974396),(1578,14631493767),(1579,1013431426757615773),(1580,842273747646120104),(1582,13872496542763753201720),(1583,990912328102273181),(1584,6899906535768945041562),(1585,6899911046515666509959),(1586,136899801874462),(1587,111225787599529898527817745),(1588,12618117932005862875158),(1589,12349530247),(1590,66496823744058005491163275),(1591,968374535937318975),(1592,309519165923766788373264859153),(1593,1058470169125691562),(1594,1837537373954220104),(1595,8855148803289835233310),(1596,120410617364555),(1597,1040432681274720431),(1598,8523238036351483216022),(1599,69823804974949733793865862),(1600,968375087236694151),(1601,8486430102296889712670),(1602,8265123242997524987979),(1604,183631797157967),(1605,74961924054142810022150294),(1606,10551816865776501252125),(1607,87971601793159),(1608,6899911046515666370695),(1609,1819518574713471015),(1610,11142342353119804121105),(1611,10671497350),(1612,8080516178031825715357),(1613,1824026575072108616),(1614,963857191877664907),(1615,1040432681274515591),(1616,13872496542762075299913),(1617,10847144907794660253719),(1618,15089702393262884872232),(1619,1842038771873669164),(1620,123617277286611945135743031),(1621,1855536378696826912),(1622,203423812059234),(1623,1914089222441812010),(1624,12322934004626561294353),(1625,1040455773099507878),(1626,15053002578592818323462),(1627,1040450275608486038),(1628,1751932692720738310),(1629,1292586425275514912),(1630,1751930493697449994),(1631,279803768576604372315140251670),(1632,28110587807869520008265734),(1633,13651032017342168522807),(1634,1000367381845491118793814278184),(1635,74962256293718160435437736),(1636,1040432681274704047),(1638,1508759207657734176),(1639,842260552030011537),(1640,4464548965584940433470),(1641,2072696),(1643,9298140851200600817696),(1644,103916399558813),(1645,6899906535768945041547),(1646,76171071234684124352708762),(1647,27202970889757340920266758),(1648,14020088509750865256508),(1649,9150593986187239162008),(1650,66801158213357756927279240),(1651,2351166),(1652,34086941048854),(1653,8633724794875492786192),(1654,225330477396380492665574211590),(1655,3121214),(1656,623976789503702350425024282656),(1657,36558171682014199202284711022618157201),(1658,55617266144289887205113992),(1659,1044962121572728967),(1660,1139539912234213546),(1661,9298212975316300472413),(1662,86321394720902),(1663,1824007880823758854),(1664,15772467339),(1665,481917599077490714),(1666,83565098557457),(1668,98967926169768),(1669,13208350699117684908079),(1670,931005871798913197877985361976),(1671,65288156192370657376403591),(1672,8117553796212875042955),(1674,1058470170803527819),(1675,9298240005716868702286),(1676,9298122867041077305433),(1682,114852565094405883485233181),(1683,11585118260681968443421),(1684,129206509461638),(1685,1950117466483327023),(1689,12322934004627232448591),(1690,86871619936289),(1695,986399382491603083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2515420,get4 s2515420 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2515420 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5620083ff11c5 0xf9405c837b0dc1 0x13ac24a8c690122 0x4640a8811709de) (w 0x6740d087c90f6a 0x5f40bf88c9103e 0x1c9c26284cb0216 0x256c345895f123a)) (q (w 0xf9c38086f90df6 0x12f401384650046 0x2461ca80f1086a 0x18244d3828110f1) (w 0x8c32d8829004a 0x153c40580f1086a 0x10843e441198ec6 0x5f40858131098e))) (q (q (w 0x8c2a7880b0232 0x257c0788435004e 0x230c198817c8233 0xdee011854f1016) (w 0xe6455980b10f69 0xcc427384e10f92 0x8c2a7880b01e2 0x1b1c14b860287cb)) (q (w 0xe64337899f0c16 0x131a14bc3a10a9e 0x30404c87f707ca 0x1c1c43d8a31052e) (w 0x1c9c395834b06a6 0xdec0bf88c912ae 0x8c08c881f091e 0x10d425e802708ca)))) (q (q (q (w 0x257c048839501e2 0x3a435b40918ec6 0x31a44378609012a 0x1ed46458829104a) (w 0x207c0d0865b0cc2 0x153c405817f1192 0x12f401384650046 0x230c046861f01e2)) (q (w 0x17c151867681d3 0x234c33382d30aea 0x230c074817d0276 0x1c241f483490616) (w 0x1dc439486870df2 0x153c40583950122 0x187c01384650046 0x1de40be409187c6))) (q (q (w 0x3a6011854f1016 0x3a208cc1d90aed 0xd2c14b40e9804e 0x1c1c3c3887b1196) (w 0x23ec29f87270e56 0x2ce427381170172 0x1ed460b87c90b9a 0x68c0cf819b103e)) (q (w 0x3c421a802302fe 0x2443cd40b981d2 0x252c01140918172 0x2e2048c0910173) (w 0x1c3433d40b987c6 0x4c433387c900be 0x202c085813b129a 0x3a607880230a9e))))) (q (q (q (q (w 0x2c6058812b110d 0xf9c51883a107ca 0x1c9c1a5895b0e0e 0x12440a5854312ae) (w 0x1e6c3da81b107fe 0x1c635806900be 0x10d401181690a9e 0x45e0bf881f01e2)) (q (w 0x13941a980b10e15 0x1e74248882912ae 0x1e6c04287b5006e 0x202c0a58ccf1566) (w 0x3c421a81690a9e 0x25440be817f1032 0x2c60118027103e 0x9c0be8c970361))) (q (q (w 0x12c581412b8046 0x31f404288890446 0x139c095805f033e 0x5fc08b80b10f92) (w 0x2e440c80e902fa 0x9c011854f1016 0x17e4a8881f01e2 0x161c0b689b51045)) (q (w 0x5f405c817f1032 0x207c07880270046 0x17c2af882112a2 0x153c40589510662) (w 0x8a013c81f0046 0x16d2013c0270a8a 0x12c024819d19ba 0x202c4a6800502fa)))) (q (q (q (w 0x9a02fc0230a9e 0x9e04888270cbe 0x230a048c17b0045 0x154402c40b198de) (w 0x5bc3b685470952 0x31f402587f1073e 0x7540fd8829004a 0x21406e82d10c9e)) (q (w 0x27a41f1875718d6 0x2440d1816900c2 0x9c40d80b1103a 0x166011854f1016) (w 0x7ec02c805f1045 0xb441ef864f03aa 0x1d5c635808501ba 0x5a403089e907c6))) (q (q (w 0x206c05880910346 0x8c2a7880b004e 0x1642a684d880b3 0xf8c63580850096) (w 0x1840b4875713d2 0x206c05880910346 0x1664618023004e 0x1dcc0588179173d)) (q (w 0x3744a8854f1016 0x17e013881b0046 0x1394444897f18f9 0x207c0bf881d0c9e) (w 0xf8c5fe8c6b00b2 0x202c03080b113d2 0x5a4013881b0a9e 0x12cc41340918046)))))) (q (q (q (q (q (w 0xcc3c387d7134e 0x2e541a08727036a 0x56429085410362 0x24426c843d09be) (w 0x5fc5a98311085e 0x12c02488290502 0x1d5c1f18c6b010a 0x27a45fe879b07fe)) (q (w 0x184058805f02f6 0x9c40d854f1016 0x207c461802302d2 0x12cc154403380b2) (w 0x7ec0ea81fd03ca 0x2ff41f180850f3a 0xb440bd89e918d6 0x2c403081690eae))) (q (q (w 0x202c01180271036 0x17c02c881f0a9e 0x2542019c8c30066 0x206c01983df11ce) (w 0x153c4058023004e 0x9c40d80b102f6 0x10d44f040238046 0xce48f8176804f)) (q (w 0xef202cc4350995 0x9643f8405f87a6 0x1c0445a817280c3 0x2c619283108123) (w 0x2e611d82350601 0xf9a074c43508e5 0x4ec0fd40918122 0x204449087f481e3)))) (q (q (q (w 0x10d42634117924e 0x16bc1e88a368257 0x5be3b2878a82db 0x137c2a041798c02) (w 0x17c44b8875282f7 0x1b8c21a83588337 0x125405b846e833f 0x7f60c389768347)) (q (w 0x1bfc0bb846b07d5 0xaa63568a02852f 0xe8c6764301886a 0x257c27684e90996) (w 0x280c4f383530696 0xcc621a839f17f2 0x290a1acccef1391 0x34c478437b9836))) (q (q (w 0x139429f402d805a 0x17420f8096872b 0x6dc0dc8278877b 0xf7e3a5865487a3) (w 0xf962dd89710f11 0x2ddc1008c890ae9 0x78c12f41d183a2 0x107e204854083c7)) (q (w 0x132a210c3fd0a85 0x1bfc45d44af8bfa 0x5d4061810c89cf 0x13944a344e982e6) (w 0x13be1cb83e689d7 0x132a0c9c9670325 0x18945d94521873e 0x1b44063845d1352))))) (q (q (q (q (w 0x1c643b2891d0e3e 0xf4c1f84547886a 0x152e512882087a7 0x1536244848d0dd5) (w 0xfee1fd83f70dd5 0x22ea2a8c4fb128d 0x1dfa2c3c351187a 0x19413f45978c12)) (q (w 0x11c4d745cd983a 0x180e0118a028bfb 0x16a2312c70f1175 0x2dfc40f43df87be) (w 0x19de30486008b53 0x2dda33dc28b0605 0x23f40bb468784e2 0x10b2356cd270222))) (q (q (w 0x77c2ba442d871a 0x1d6c22a86508d6f 0x115619385131816 0x2faa1f6c04b07d9) (w 0xa3c16646c78456 0x269400246e385ca 0x1c065c4878a8df7 0x8c05689770fb9)) (q (w 0x1d40328bd50e0f 0xd3c5ff825e8e13 0x197c384470b851e 0x5e62ad81788e13) (w 0x11ba386c3fd1409 0x2bec12b47199276 0xbbc41547298046 0x1cae41688331062)))) (q (q (q (w 0x1d5e69a85a90fc9 0x11ba3adc96f10a5 0x1e2c48e889b185a 0x3a61a880e88ed3) (w 0x11ba3b8c8971035 0x22ea3b9c58712c6 0x1dcc40d47798046 0x1e2c38787650e56)) (q (w 0x1dc23b9c0230ef2 0x206c3bc870f0a56 0x33c06e80ad0f6a 0x26bc09d80dd161a) (w 0x1e261d985b48f0f 0x20623ceca9f0fc9 0x294a3ebc7dd14aa 0x1fd63ee8023015a))) (q (q (w 0x24c45ea813518d9 0x1c244d7481182fe 0x21e63c387068e13 0x29c07a861d0c6d) (w 0x129431b461d858a 0x187407180a908c2 0x26bc00182c5051e 0x14c441044a58f0e)) (q (w 0x2a5440d87790dfe 0x25c1f98429068a 0x1654103820106de 0x12943178c610b32) (w 0x195c00184d91022 0xfc023804b0cba 0x5fc3848087135e 0x197c43c88191262))))))) (q (q (q (q (q (q (w 0x287407140878f0e 0x16541038b1b0212 0x56c3178c610b32 0x2c343b940e38622) (w 0x35c3ab415b808e 0x15d42af8bb902b6 0x38c31b848708ee 0x5fc49880870562)) (q (w 0x12c023831110f2 0xb1c16280ad0502 0x1e1c32e89af0006 0x215a043c6570cbe) (w 0x21a071c5db188e 0x2f5403389af0092 0x26bc3c3865f10f2 0x56e4d88bb8810f))) (q (q (w 0x1fba158c2270b61 0xb1640b87d9191a 0xcca163c3ff0aa1 0x139427c447799ce) (w 0x13e620083e8894b 0x16560b488bf19d1 0x11c624880bb08e1 0x215c3f988df0fc9)) (q (w 0x78600d81e08b33 0xb422edcbbd0105 0x10bc2364087810e 0x18be03e8bd48c3b) (w 0x208440d82ef1039 0x5e441047099046 0x6e41e041799046 0x1dce247888c8783)))) (q (q (q (w 0xf065e883c10bc1 0x150a2f0c48f0a7d 0x21c1654787891e 0xd0c21e8b82810f) (w 0x18761a8861c8597 0x34c0e982e90591 0xd1c5718a708fb3 0x74c17580868fe7)) (q (w 0x21e6033845e902f 0x2ada443cb4f1261 0x60c3cd4889864e 0x16a20c1c7c90fba) (w 0x88c5ec45a981ce 0x22fe13b8ab0912f 0x323245cc3351171 0x1b3c3d748c18a9e))) (q (q (w 0x1ebe1a089ca8d9f 0x2cda461c33902e9 0xd0c22c46f58dea 0x1afe2a786be88b3) (w 0x177a2a7c54f0d59 0xc43c43c18782 0x6260c48b748bbf 0x13a2356c1a519e5)) (q (w 0x8c0bc4337866e 0x14630f805082f3 0x32fa19ac3350d79 0x8c51443398672) (w 0xb3e1c882ce89d3 0x1d9a1c8c1331311 0x31c62746bd8282 0x21e656883e68ecf))))) (q (q (q (q (w 0x2e72464c0490df5 0x1b0c13448d38636 0x15443e642698d4e 0x32c2353c89d1a32) (w 0x25c439346c389ce 0x2274619889a8f9b 0x11c02583d691b3 0x1eec05a87fc91bf)) (q (w 0x514020816691c7 0x9240b040418292 0x92616d8898828b 0x8065b6820116ed) (w 0x289a290c1250a41 0x11c0a441f783ee 0xf0e02583c291cf 0x251a478cc1910a1))) (q (q (w 0x13945f948fb87fe 0x5fc0b1893091fb 0x248e65d8172923f 0x582493c4e51071) (w 0x249c41640418082 0x24ee1a8846c924f 0x8ec14e83cb0b95 0x18ac670864303ea)) (q (w 0x18243b7877b0c4e 0x90c2db423b89ca 0xb7416f42438b5e 0x16ba16ec499093e) (w 0xb7e2ab8c0500be 0x207a24cc3b71a7d 0x26445ea449f83ca 0x200406387e68b97)))) (q (q (q (w 0x200405d87be929f 0x207a3dfc93b08de 0x2f7441241e783ce 0x117452c894e9277) (w 0x11b4641846f08da 0x150c1fc8c7492a3 0x12c20949558a7e 0x9ac13781ba92af)) (q (w 0x259e32d893092c7 0x1b5a1f2c60907c9 0x2cfc41346d78516 0x19524b4c8251042) (w 0xe7c1f3478d8f1a 0x1eb61a887ac92df 0x1f1a02fc04b00bd 0x1f3c40681130236))) (q (q (w 0x64e5bc81928237 0x212214bc69b052d 0x213c425883b0f5a 0x1f3e2548aca8f8f) (w 0x327a406cb210ad1 0x2bec633498985da 0xcd24cfc8250f36 0x30414449c98426)) (q (w 0xf141e585a28513 0x7d40f5856a9397 0xe0c45b85f093d3 0x54404943838702) (w 0x102434488f3083e 0x22de5158c3a883f 0x28063da8c39103d 0x2272513ca8b1005)))))) (q (q (q (q (q (w 0x85445c489d891e 0x2c2c1c383469173 0x1aac45a88da9453 0x236e3da87f70046) (w 0x25c2515c0230d55 0x1bfc1f54a598046 0x12f462a81ac94e3 0x12141a48776835b)) (q (w 0xe7c012876d1662 0x964118023103a 0x19744128afb18e1 0x137c18b877d104e) (w 0x20a40128a730cfe 0x3740be81b503f6 0x6c002804b1046 0x8c2a287f11296))) (q (q (w 0x2e52545cbfd0f36 0x19fc18a81590c9a 0x12c06e817d14e6 0x7540fd882882b3) (w 0x2a2c0ac864f004a 0x6c002894b00ee 0x2a820fdc0dd02fa 0x20a432c88250802)) (q (w 0x208c06e881d004a 0x2ff43cd894b0046 0x31641748958804b 0xbcc41488e5064a) (w 0x276424e881e8c9b 0x2e5441387b5033a 0x8c0da82eb05d2 0x209a0cec63905aa)))) (q (q (q (w 0x29cc26f877d1736 0x29444d280050096 0xc5c326819d1932 0x2ff4147802516e6) (w 0x8c0fd82d305a2 0x22aa012c0dd02fa 0x92c52885b5134a 0x316411183111932)) (q (w 0x121c37d41fb851e 0xb4c0ce86c713b2 0xbac413802305aa 0x1152326c0dd05a2) (w 0x14dc57f81b10b72 0x314c4128afb16fa 0x209c3da864d1052 0x5f40fd82eb05d2))) (q (q (w 0x15143f882d105a6 0x6c606e8bfd0f36 0x192c62c819d1051 0xc4402585b512fe) (w 0x207462a81ad000a 0x5f416982d10362 0x92c63e419d81ba 0xf8c025864f0b6a)) (q (w 0xc44161894b000a 0x37440e81ad062a 0x1b1a0d8c19d0036 0x124025815912fa) (w 0x67400d80050362 0x1fcc288816482b3 0x2944228887d0152 0x23245448c6b01fa))))) (q (q (q (q (w 0x6d41208bfd000a 0x2614523828f060a 0x1240d6881d0eb2 0x3740be8159004a) (w 0x8c4ee878c804b 0x59635a821a82b3 0x314401c83550dc1 0x272c1ba84390866)) (q (w 0x279c2ad8a3507d6 0x1d2c37e839f12de 0x67645d871d0caa 0x6b620c841715f5) (w 0x16da0d8c57b1a15 0x155a0fdc5af0a0a 0x3342120c4b70822 0x296465542c389ca))) (q (q (w 0x1f7221cc48f060b 0x8c275445591b6 0x14160158d0e896f 0x1542326c31d0ef9) (w 0x15452046c78046 0x1d6603680048dc3 0x1e364128afb13a9 0x25da3f9c07f0fe1)) (q (w 0x29bc05680d31a0a 0x2326011807d0fba 0x23240ee81d303c1 0x143f9879b04a2) (w 0x32544d98c0683c3 0x23263cd882515f6 0x20a4161848f0475 0x179c3308659103e)))) (q (q (q (w 0x8c3f8859f1192 0x62440f423b8ea6 0x21c176865f0f6a 0x1954486823b104e) (w 0x8c410855f12e2 0x5bc30241898036 0x176c16985590502 0x6400d87dd0312)) (q (w 0x8c21a80051296 0x206c3ac83e303c2 0x339c0b9416f903a 0x4fc0c187dd0313) (w 0xed45e3810b0272 0x14011807f02de 0x1f720b7c75903c2 0x4e409f818302e6))) (q (q (w 0x184446e423b8216 0x119c570853f0382 0x25c4393897708d6 0x60a0e0c4df086e) (w 0x1f740e085cb0a12 0x135c03e84bd0046 0x2d94217820f042e 0xa041cb860502f2)) (q (w 0x1a6c11d8985178e 0x156c50187630ef2 0x142b08b2d1042 0x1d640f080230fe2) (w 0x7060b788231036 0x27c11dc0bf02ed 0x1f43ee83a30d8a 0x207421a8af50536)))))))) (q (q (q (q (q (q (q (w 0x20842ad81c10e12 0x1a6c38e8763165a 0x8c2b087791406 0xbcc00280070566) (w 0x208c40d875903c2 0x1fe002807f02de 0x21a04fc4510201 0xc03f416f8c62)) (q (w 0x786387846e8383 0x37c1b3801b16f5 0x33d2161c00300fe 0x1b4317436785ca) (w 0x1e6c4cc88248747 0x115c04f45cb903e 0x176e06f89f0813f 0x1bfc38e83e91505))) (q (q (w 0x10f440e88291176 0x1064211841d068e 0x2d441a4802307e6 0x196c23f842f0306) (w 0x60449884ad01ae 0x244c13e847e8c5f 0x12b4317855701ae 0x9f6498817f0302)) (q (w 0x114c13e838b0155 0x2d44256855708fe 0x24c40bf862f01ae 0x2c5c0c140ab8302) (w 0x18be312847284fb 0x2aea318c1b70ee9 0x5f449847098092 0x7c5e2477582fe)))) (q (q (q (w 0x77445b82d09193 0x15cc1028c3a916f 0xe4c103859c8ae7 0xe4e0698996840f) (w 0x2bd246dcc4d0b61 0xe6439b860f0aba 0x23961d0839f0cde 0x2f3a0d0c1a11881)) (q (w 0x19a434046f78dee 0x25664da8b0e8d03 0x317a4b7c1331315 0x274265497d8a26) (w 0x22ec38e811f14a6 0x137c66683e69367 0x275626e84d7072e 0xe5c393817b09a5))) (q (q (w 0x42c0b980910d26 0xb6c15f409193aa 0x15461fe855082f7 0xff44eac46907d1) (w 0x76402849dd9826 0x102c59449f183ae 0x291e1228a769483 0x6ea012c94d0049)) (q (w 0x1a1c1368c7b099e 0x1a1e0ec825f0e16 0x97c63d8a470619 0x42c5074a4783b2) (w 0x9ac5b383970f36 0x29dc3da82450e26 0x1824413808705da 0x1f7450187630c02))))) (q (q (q (q (w 0xa045c685451032 0x18e45f68559148e 0x20940ec825f0046 0x22ba507c2270d0e) (w 0x10042ba83e70af2 0x24fc1cb879b003a 0x3164122871304d6 0x206412f826103fe)) (q (w 0x1a1c41281d9171a 0x1a640e841ff844e 0x1e6c0c1840102ea 0x1941e78829064e) (w 0x17f40028a0f16ce 0x7fc5c28c6b015a 0x2e342a288190fba 0x89c34388250046))) (q (q (w 0x9fa0e8c227148e 0x97c2da87130bea 0x19463d81f903b2 0x120fcc0050096) (w 0x24ac00c81f90452 0x7fe01188ee83f3 0x7440ec89af14dd 0x7640b48a6f193a)) (q (w 0x23b21e7c0e703a2 0x7441e787dd15ba 0x22d40bf8174879f 0x18043e4876b02ba) (w 0x20a42ac86090a9e 0xdb449e803f104e 0x2e343ee865d0cb2 0xa9c05680cf0b9a)))) (q (q (q (w 0x29bc00281b9054a 0x7640118c21052a 0xe4c0fc82811016 0x1fc40e883cf0f6a) (w 0xa8c174821e854b 0x1ed41528cc904be 0x1fc40fc81d9079e 0x12c2f985b2843f)) (q (w 0x2af463980050b9a 0x74461081d911c2 0x5d43048696854b 0x1e6c0c388271052) (w 0x1943da865d0cb2 0x2b400280d70b9a 0x15145378c6b0fba 0x76401181bb0546))) (q (q (w 0xa9e0e881f90502 0x156415381b90529 0x74461081f9054a 0x8a45c38a6e854b) (w 0x8a60e881d9054a 0x8a4664829114dd 0x7640e881f9043e 0x2ef400241d18fe2)) (q (w 0x7442b0804903f3 0x35c3308792843f 0x1d41b687dd12ee 0x2b45de802300f2) (w 0x15841008c3b04e6 0x76410f825f03a2 0x15845de80050fe2 0x1bdc27c422983a2)))))) (q (q (q (q (q (w 0x19440c879b0523 0x187c2c7800500f2 0x15e42b182b30452 0x2ef408c834911c2) (w 0x97c13081d10ac2 0x8a63f881d9043e 0x1f7440d80b703f9 0xa4440c8081174e)) (q (w 0x15cc3cd82ed0f6a 0x6ec600826b104a 0x8a45c2892b0546 0x87c12f820104c2) (w 0x238408c85790692 0x1fc40ec80230ac2 0x4940bb408183a2 0x9540318afa8233))) (q (q (w 0x1964078880b042a 0x8c4d140f18046 0x20720fec1bd03b3 0x15c41a488cb0c66) (w 0x206c30486270af2 0x1974031899e8403 0x1d4c40c8201104e 0x20a438789710ede)) (q (w 0x6f407881fd1016 0x1b042b0836d18fe 0x208c3bc80230d56 0x1e6a100c0030102) (w 0x1dd4031881f058e 0x2acc06781a10f92 0x2534100852b0f6a 0x3c441481fd1016)))) (q (q (q (w 0xc1b68c7f037a 0x206c2b088231032 0x8c04086ab0d82 0x6861cb89f681e3) (w 0x82c26c87550621 0x16ec38a85a5072e 0x53c0a6898e83fb 0x87e12f87f08403)) (q (w 0x2bc2114c0231149 0x156c4fa425589ce 0x9ae531817484bf 0xaa2151c31d1411) (w 0xa2c3be8ba9097e 0x138c49c42a58c12 0x8545a142a789c2 0xaa21b6c28b058f))) (q (q (w 0xe4e145867b149e 0x135a1e7c3171751 0x120c40d44e38a0e 0x279c31d8af489cf) (w 0x8c32a874b0b46 0xf94412452b873e 0x24c22a7c8291046 0xfcc54845718cc2)) (q (w 0x12d42c285738aae 0x2b1432284df09fa 0x209c2a78609131e 0x2ac40e881b0cbe) (w 0x257c14387f714ba 0x21ec3a9877b0db2 0x25c45018a091752 0x8c2b888250f16))))) (q (q (q (q (w 0xc743ee811102fe 0x24c40c0865b1052 0x81408444fd8f92 0x202a084c2070b3a) (w 0x182457a420789fa 0x17143bf44fd886a 0xe8426544ed89da 0x47c11d43a18246)) (q (w 0x132e2a588248477 0x34422a5ca6d07cd 0x177a2b8c3b715aa 0x241403b835d00f2) (w 0x1822c2c8cd1226 0x6944b9406190de 0x2084329881c8b1f 0x16ce5268a348b3b))) (q (q (w 0x19ea2e6c8fb1031 0x156c65745fd8216 0x20c441986338caa 0x22842f746538046) (w 0x58a343c7eb0fca 0x15ec61741498292 0x1fdc14581788d2f 0x208c68587f68d33)) (q (w 0xa2c68146d99042 0x23cc293852c8def 0x338a293c8bb0e3a 0x13ec326452d8682) (w 0x1c4e58384d289f7 0xcaa312c6251461 0xd242734755848a 0x1a4c4ad826a89cf)))) (q (q (q (w 0x1dae1d78c5e84d7 0x78a3bac63b128d 0x19220f1c1b5043a 0x100c29e45c98b92) (w 0xaf465182ba8a7b 0x9d402d8096857b 0x157464986008f27 0x159c2ba882090f7)) (q (w 0x1bfc2bc806109f2 0x1aac45d819b0d82 0x1fc42f38afb0046 0x74030c79b0802) (w 0x252c03485450036 0x1d4c5da80f08acf 0x206c36189711042 0x10041f18023004a))) (q (q (w 0x3c44a6870881e3 0x18c3cd85e715f6 0x159c002804b0092 0x3c64a585450fe2) (w 0x2a32271c4e3110d 0x113c57a45458e8a 0x2d5c2a2444f8862 0xa9a2b3c8071936)) (q (w 0xd2427c419f833e 0x2296094867a910f 0x214442782db13b1 0xaa2427c0bb0c4a) (w 0x189430489d9056a 0x1eec3e187c1086a 0x156455a47b18f62 0x1f0e03580048f77))))))) (q (q (q (q (q (q (w 0x22be0ea80871885 0x20a2470c54f104d 0x13c409548ed93a2 0x9c31f82a891df) (w 0x23ee14584351752 0x86a495c5bb0c65 0x12b4547493f846a 0x27462848c0a9347)) (q (w 0x2e924fbc0df132d 0x99c4904a0381be 0x28c65d38bc6941f 0x103251acb1517a9) (w 0x2c521d6c957075a 0x2e1a4abc475169a 0x8c4bb4a4780f2 0x29342c28bd4949b))) (q (q (w 0x2b45238083152a 0x1f744ab8475169a 0x5fc0af81828107 0x255c023803f0e0e) (w 0x14041845308ae 0x1fc041c475169a 0x114027815e8e0f 0x255e0418442809f)) (q (w 0x291e0118a7d14a5 0x255c21f84531199 0x5c2041c0830e0e 0xedc056802314fa) (w 0x5c424c827c82e3 0x114c2398711116a 0x2b440d843f0686 0x11e41a487dd085e)))) (q (q (q (w 0x69463641718106 0x10640d5855688e7 0x11e40b884428e0f 0x8c31741718106) (w 0x840b880048887 0x6b44b440218106 0x25c43a9841707e6 0x342c3d240838046)) (q (w 0x21b20b8c7990f46 0x2274413462f8fa2 0x23b44054711903e 0x1c4601187108fa3) (w 0x396010801901c9 0x11d40108b1301c1 0xfcc275489d81ca 0x1fbc00283b907e2))) (q (q (w 0x8c52687e50fc6 0x260c5c6845e89d7 0x3545ea84eb0cb2 0x11e454a80ad113a) (w 0x392275c0e508ea 0x1b4070489d9586 0x19c2758021113a 0x31dc34344eb89d6)) (q (w 0x1cb445a867902ea 0x1e542cc85410e66 0x77c0da89810a26 0x27b426f85b9037a) (w 0x157c3f884d90b6a 0x1e4023804911be 0xfcc1da8023136a 0x1034459800513a6))))) (q (q (q (q (w 0x10f41da89d30032 0x11e401080ad09d6 0x31943f641df81ca 0x31dc3f389b7140a) (w 0x1e5c3f287eb1142 0x2e3c3d444eb8fd2 0x156c34b857915ea 0x1cf450787a502e2)) (q (w 0x5d20b8c1c70f16 0x16663d388570316 0x1b440e3891102e1 0x62c4bb41718d56) (w 0x1fda0c5c7a310a6 0x13ac2cc818b02e2 0x25c445d87530d36 0x19c03c87f11756))) (q (q (w 0x8c20689af0006 0x11d4010842f015a 0x3942b0843d08f2 0xedc4d7417183be) (w 0x18dc3f6417182e2 0xafc2bc862305aa 0x2e343f881c71a16 0x10bc60f896d15ea)) (q (w 0x1cf435586d10fd2 0x2b43f380230f16 0x5c40ef80e508ea 0x2eaa0c5c0210fb6) (w 0x15845d3801f171a 0x77c07280210316 0x62e01f815e803f 0x5fc0c5811b02ed)))) (q (q (q (w 0x1a6c02380231186 0x8c03c87f11176 0x114c22b801f015a 0x5c423a8479152a) (w 0x293208dc9af01ca 0x114c08d89af1022 0x11d40568a9508ae 0x7c072817108f2)) (q (w 0x15845d58082803f 0xee444040838fe2 0x34040da86b68237 0x424041811b1302) (w 0x1044281855508ae 0x196c32f86610bbe 0x7c072847908ea 0x844d7800301c2))) (q (q (w 0x7e4c889af00f2 0x203c42b82671171 0x1ffc42a87a110a6 0x8635589470d82) (w 0x11ea041c13709b9 0x10c48440e1803e 0x3965c986aa8087 0x8c3d8884f0fed)) (q (w 0xd141d78ae88237 0x5ee05d817a82e3 0x21a0c5c54b07d1 0x77e0dc82e718c6) (w 0x24c0b9815100a5 0x1a0c45d86890d36 0x17bc2df85bd0dd6 0x14e13383830896)))))) (q (q (q (q (q (w 0x2c04c86810011 0x9640ba8173012a 0x1b0445a868b01d6 0x26642a080530ebe) (w 0x32da004c7cd04ce 0x2b8c029ca3b003e 0xd94585840c8127 0x14a04ac3b500a6)) (q (w 0x195c5f640eb8956 0x99e52084a882a3 0xb9e0298873120d 0x121c1cac10009) (w 0x6ea0ebc1d7135a 0x5ca0efc1df102e 0x2bc08744798246 0x8c36683de821f))) (q (q (w 0x91413c44eb8b3e 0x31540024279806a 0x6d41958139026a 0xd041288279036e) (w 0x198432d81a900ba 0x6dc1e880348a97 0x6a4330854b150e 0x1741a2834104a2)) (q (w 0x64e0c9881a806b 0x2d2c4fd85910ae9 0x152e50a836b1572 0x28622aac5090aad) (w 0xab653f83b5055a 0x8ac1118c630009 0x177e21e83468b33 0x32aa311c34916a1)))) (q (q (q (w 0x277a31bc3e712b6 0x277a28ec51d08a6 0x61c3ee45df8bbe 0x1ffa0c3c7b50f36) (w 0x28441ca468199e2 0x182447e468389ca 0x209c40e88291046 0xa6415083008d0f)) (q (w 0x15a41bb86268d13 0x66429245818b02 0x122c1cc87768d17 0x3a21ccc0230926) (w 0x8c38044938e1e 0x1ade0118ce68d57 0x1a160dd8c590d09 0x10b2380c3891535))) (q (q (w 0xfc423d80670952 0x14c2598b34885b 0xfa437f87788e5b 0x56e115815a8ebf) (w 0x1e561f98261012d 0x62a3d0c55b10c9 0x1e8e01188bb0dfe 0x9a3d3c0231135)) (q (w 0x10bc28d40278046 0x8c0e3817a8a37 0x966011825882f7 0x96a12bc02304ad) (w 0x8c0ba425b8046 0x5ce011817282eb 0xafa0bbc02302ed 0x8c15d42bf8046))))) (q (q (q (q (w 0xb0601182c08577 0x27623d8c02313d5 0x8c4a247cd8046 0x20460118a128fd3) (w 0x2fe2294c0230a51 0x8c44c48178046 0x1e160118784909f 0x19523c5c0230f15)) (q (w 0x8c4f346558046 0x22660118a3890af 0x1e3a44dc02314a5 0x8c53d478f8046) (w 0x22860118ae0913b 0x251a45dc02315e9 0x8c3bf48c38046 0x1df6011877c8eff))) (q (q (w 0x14d23bbc0230eed 0x8c29145358046 0x23360118bc88a47 0x2fda46fc02317e5) (w 0x8c50548ed8046 0x24260118c1291fb 0x29e2488c02319ad 0x8c4f049458046)) (q (w 0xce0118032928f 0x165a4abc02319a1 0x8c2c345978046 0xcc601183308b0f) (w 0xf7a369c0230da5 0x8c3b443df8046 0x129601184a48ed3 0x1a9a162c0230589)))) (q (q (q (w 0x8c46c46a78046 0xaa601182a891b3 0x248a361c0230d85 0x8c12449238046) (w 0xa2601182888493 0xa5a23bc02308ed 0x8c0ce42978046 0x66e011819a833b)) (q (w 0x23920fdc02303f5 0x8c04848e58046 0x25b601189b28123 0x4622a8c0230aa1) (w 0x8c38641198046 0xa9601182a48e1b 0x622276c02309d9 0x8c1c941898046))) (q (q (w 0x95601182548727 0x277227ec02309f9 0x8c11d49718046 0x153e011854e8477) (w 0x3921f2c02307c9 0x8c27d40e58046 0x173601185cc89f7 0x24aa135c02304d5)) (q (w 0x8c326492b8046 0x189601186248c9b 0x149a010c0230041 0x8c1ac45278046) (w 0x18ce011863286b3 0xaf2470c02311c1 0x8c3ba42bd8046 0x23ee01188fa8eeb))))))))) (q (q (q (q (q (q (q (q (w 0x22227c023089d 0x8c23c40098046 0x64e011819288f3 0x1a1a340c0230d01) (w 0x8c18046878046 0x8e01186888603 0x2492055c1690155 0x5a413e46898bb6)) (q (w 0x6460c8841e84fb 0x312220fc9970fe1 0x81660a81b7040a 0x208c3ee8009103d) (w 0x1adc46040098f36 0x7640de8a308d6f 0x28ac36087f1008e 0x158441183b700f2))) (q (q (w 0x11445c549259016 0xeb61b28053075a 0x24961d6888b1249 0x2eea4bbc66117a9) (w 0x1f744bb8175015a 0x1dc03c87790d36 0x25d24c0c92500ce 0x2e545cb81b50b36)) (q (w 0x1242ef8311062a 0x1364209801f15aa 0x222c0a087310cba 0x104e1db89251302) (w 0x157c1d68047178d 0xeb61db8413136a 0x104e03380770305 0x166e40586b70f91)))) (q (q (q (w 0x104e20980770fba 0x15c41a0835d0859 0x235c1f8442d876e 0x10b400f8bae8ae3) (w 0x4dc1db8bc70006 0x1ade1db8bc68bbf 0x58a398c413026e 0x18d40d782cd179a)) (q (w 0x7c2b08b090e5a 0x1dc2288c030a06 0x241c2168067007e 0x177c398805305ce) (w 0xedc209813700f2 0x102440f41af875a 0x20943f8879b0012 0x16140338a350013))) (q (q (w 0x2da41d68077006e 0x136444582e70006 0x1e40d78141076e 0x142c4588570835f) (w 0x137426c82cb003e 0x11c0d783b7178e 0x202c5d487f6835f 0x27c10181028597)) (q (w 0x28d2101c45108ae 0x1adc2c280770006 0x24144f186b6875b 0x104e1db89411226) (w 0xfc41f98abb0041 0x10f40248067081a 0x137c173855f136a 0xeb420983b709b2))))) (q (q (q (q (w 0x860d780790fe2 0x1dc03380370011 0x157c4da8413075a 0x1f443be400980f2) (w 0x137c162865d0dd2 0x28ac33e87790d36 0xd7424c80091576 0x157c4da80211162)) (q (w 0x1fc40d784d905ce 0xeb403b804900f2 0xedc26e843d076e 0x1fba004c3b7178e) (w 0x863f287c50d8e 0x14004c0470011 0xb166188542835f 0x2f8a1d6caa507d1))) (q (q (w 0xe7c62885a3046a 0x1de42fd81e0846b 0xb6c05d82491022 0x9260698ada83c3) (w 0xbfa16dc50909ad 0x19221dbc2fd0072 0x59a05cc31b0172 0x2f5202dc05b0652)) (q (w 0x9a194c53717ea 0xff4048440d89be 0x104e05682c08123 0x10b61a88a710ef1) (w 0x1146029852d1451 0x230a24cc5650c01 0x1bfc1fa83e7078e 0x2bc33744dd8ef2)))) (q (q (q (w 0x142e1aa83ea815f 0x15c640e81251015 0x165a2c2c4c107cd 0xdac2bb45df89ca) (w 0x2d452a45fb83ba 0x834109899a8c6b 0x128c62b8a428d6f 0x83410987608dd3)) (q (w 0x28ac33e82ff1682 0x1b5e36b87c885ff 0x26a2377c6690ddd 0x1b7a396c7cd1502) (w 0xd841a346df9656 0x203c6958a2a8e63 0x2a144d3476190aa 0xe4462a44c7898e))) (q (q (w 0x1a406d8b5103ce 0x7fc41347c5803a 0x15d425585790e92 0x1f14034801b1442) (w 0x12ae1b58ad7090e 0x5f41698307118d 0x2ec425581dd15ba 0xc1e1b580db02fe)) (q (w 0x207441184010d7d 0x252c405879b104a 0xebc2db436b95f6 0x2bec12b820b18aa) (w 0x12a451586c10cc2 0x29bc08b42579442 0x1ec3f8801b01b6 0x36c3308afb1556)))))) (q (q (q (q (q (w 0x157c12b8a2b0d82 0x7456c807b0fe2 0x1f140348a2102fe 0x1f2203dcc55060e) (w 0x2b5212bc79b031a 0x1ec3ab89310f5e 0xd8c06a8b50860f 0xc1c28489130302)) (q (w 0xd44b9430780f6 0x1ac1e887f10152 0x1742518661012e 0x12b40c081870952) (w 0x1ec0bf83070aae 0x2e0408b40358022 0x2a24537857509a2 0x3543f8801d0036))) (q (q (w 0x1ac09c8a2b0d82 0x220c02e809704c2 0x1d5c015817f1262 0x2a603d803517aa) (w 0xf8405485f3168d 0x12cc1838a8909a2 0x24c4441805d012e 0x2f543ab802b02fe)) (q (w 0x153a054c07b006a 0x1ec498876b064e 0x2c944124363862e 0x2c6c3b0839707a3) (w 0x1d543bc850f0dfe 0x9140dd827706c6 0x2a42c78163014a 0x1b413087f11032)))) (q (q (q (w 0x209c02e809700d6 0x5fc25984b11106 0x2f540158931060e 0x269403d80350eae) (w 0x2d445ea403598aa 0x4c00b807b030e 0x1d5c4758bfa8153 0x5c00980a90056)) (q (w 0x1d7a009c03500f6 0xfcc24180178692 0x1b3429540a9806a 0x1584464881d1046) (w 0x22ec3048826860f 0x2a4183816d0ab2 0x10bc21e8457049a 0x196c40c8829142a))) (q (q (w 0x10642138b5f0946 0x197c2118bfb083a 0x1ec0bf8181030e 0x12b44d240a9806a) (w 0xba416540a98152 0xc5c15583270376 0x16c0af81670216 0x21cc498817f01f6)) (q (w 0x3024331888307b6 0x12cc01a8bd5094e 0x2a403d8757134a 0x55c1eb844080b7) (w 0x1d5c498817f01fe 0x16c07f80a50bae 0x354498801302fe 0xf64456838d10e6))))) (q (q (q (q (w 0x129c60486631106 0x2694259803517aa 0x2a24054807b0eae 0xd64988aa30027) (w 0x248441085911535 0x25c3f8826104ba 0x1540bf8c090652 0xc44988013000a)) (q (w 0x16e1598bd50eae 0xfa42f883491259 0x208203dc09704c2 0x1b0449082591492) (w 0x94c20940a99456 0x2a43ee8b430906 0x1fc2054ca2b0da2 0xe1405480d580ca))) (q (q (w 0x20941fe807b071e 0x1de43a986ff00b6 0x5fc145881f159e 0x4c00280551016) (w 0x2f543ab80311262 0x1d843f8405b9032 0x19413085b5020a 0x25c11e82470f26)) (q (w 0x235c0dd836105da 0xd9c57c8483020e 0x5fc02d87f701ae 0x15428888830a1a) (w 0x2f543ab8ad50062 0x4c00280350012 0x138c41440359262 0x4dc5e0882880b7)))) (q (q (q (w 0x24c40098035000a 0xd400988aa806b 0x58c0528754806b 0x1203dc05508e6) (w 0xc5c47040a98026 0x1364022816301f7 0x198409b865f0cb6 0x2a42848c0302fe)) (q (w 0x246a01ac207006a 0x18c3cd40458026 0x1447487b5031a 0x59e0bf80130f92) (w 0x59c002850908f9 0x2882022c013008a 0x2a44b7816780c6 0x79a0b6c035008a))) (q (q (w 0x114009816d192e 0x1e5412c4035806a 0x28ac37f86c107d2 0xd40a340458ef2) (w 0x2804068817f02fa 0x5f20b6c1e700c6 0x344009817f1202 0x5b60b68bfd1442)) (q (w 0x268c0c6c2570f69 0x7ea11ec51f08a6 0xdac3e7855f0802 0x1fc443788190096) (w 0x2094002807500ee 0x8f45af80130f36 0x196c25486610aae 0x15c374407582fe))))))) (q (q (q (q (q (q (w 0x155c00284ad025e 0x15e009817f0a2e 0x3440be8047028d 0x6360bf8147831a) (w 0x15e0c6805700e9 0x15244c5866106f5 0x2a40978077007e 0x5fc0a3805702fe)) (q (w 0x20a201fc16d006a 0x202c3e488270c9a 0xfc03180a880af 0xcac4bf88e0807f) (w 0x58c0af8317055e 0x197c02a88e707da 0x5fc0c0865b0a2a 0x2fec213803f006a))) (q (q (w 0x29c023847280c7 0x81c0318bfb0a2a 0x13e2031c0a9007e 0x165437f80ad0c46) (w 0x1f742b8879b0ef2 0x61c3308825006a 0x1d601f80631032 0x1d43fb80d70aa5)) (q (w 0x61c25686611836 0x18e01f803500c6 0x10432880a50c35 0x13941658829062e) (w 0x5fc59887851466 0x15c440f881d1262 0x12c424387dd006a 0x209401f87570966)))) (q (q (q (w 0x21cc5ea88191812 0x18c3ab888307b2 0x20641f98017007e 0x35c2ca87f6802f) (w 0x15c4220847f015a 0x1d5c01f87dd006a 0x5e00b803f00c6 0x147403ac0ad02ed)) (q (w 0x57a03bc69b0cb2 0x15401a817f11ce 0x2f544988013000a 0x1dc3bc4147807e) (w 0x1f7401a8571028e 0x1d5c0538345007e 0xd14214803f1262 0x5e03180170686))) (q (q (w 0x18e217807508fd 0x195c41484e5128e 0xd42b8881f103a 0xfc3bc869b0fba) (w 0x27fc1cb8bb680eb 0x207c40e88290d0e 0x1dc28c804080ef 0x19ec18b85b90416)) (q (w 0x15ec3fb82cb0bd6 0x1c7403a8827020a 0x209452c87790ea6 0x5fc3ee881f0ae2) (w 0x202c1f980350026 0x22cc05384150836 0x220c02988211262 0x5c3ab8bd5081e))))) (q (q (q (q (w 0x2edc4114075807e 0x2d044b2820b113a 0x202c2b888211052 0x93402783170fba) (w 0x196c5af80a70082 0x12b402980050a06 0x10440c38183104a 0x1d420c84170816)) (q (w 0x4c0bf83f3002e 0x38200bc03f006a 0x2d7c03ac9cf06ba 0x60c25680778aae) (w 0x3860bf818717aa 0x155c03a8b5f040d 0x51e01f801702fe 0x28d20b6c0730fe1))) (q (q (w 0x51e01f81470026 0x209c0098051103d 0xf520c6c147095a 0xcd42b7820b0ab2) (w 0x1e2c39e8b290692 0x76441141fb838e 0x1fdc0e381fb047b 0x1fc451586c1031a)) (q (w 0x129c1a388211016 0x1cc0a380170962 0x51e01f801701c2 0x9e40db81b50655) (w 0x174033814900e6 0x1da0a4c3410a2e 0x196c33081490952 0x3840a387570302)))) (q (q (q (w 0x5c01f803502fe 0x189c4b2882080ef 0x1ef40f641478c12 0x204c68684df103a) (w 0x51c24380ef0aae 0x1de452c871d0ede 0xd4330817f0c12 0x196c3da88291032)) (q (w 0x209c03b8757002e 0x1b840af40ef807e 0x6de2dc8596831b 0x121c2ab82df09be) (w 0x157c52c876f028e 0x196c414882701de 0xfc01a817f0eae 0x297a077c077002e))) (q (q (w 0x1fc20a3c55700be 0x25c130811717ea 0x28ac360814719fa 0x13e467583ea822f) (w 0x297c1cb83ea828f 0x207440c8825028e 0x1bfc32780d7022e 0x2a543bc83490716)) (q (w 0x196c61a84591732 0x5fc25685570cc2 0x1dc00b80350026 0x207a08bc55f01de) (w 0xdbc54a41478bbe 0x4c51b8341068a 0x20a40a385b90abe 0xd440e882700ee)))))) (q (q (q (q (q (w 0x148c40f41ed822e 0x156c170860105ea 0x180c3b189bb1046 0x8b20fdc8270c12) (w 0x198c2fb827304ea 0x7b424386270af2 0x18245ea855f002e 0x209c0a381fb0b72)) (q (w 0x208452c876f1052 0xd440e80771032 0x7b601f81171016 0x1804306860b1205) (w 0x2a643fb828b0386 0x16fc5128349069a 0x1e2c39e855b0b7a 0x28dc1d9800483f7))) (q (q (w 0x168a116c0130b5e 0x7ee2ad839f03f6 0x8b42dc888f103d 0x157c2bd81fb1046) (w 0x29643a98827103a 0x208430187631376 0x3bc08b880b1032 0x7ee412803500ee)) (q (w 0x168c2dc83c307c1 0x2074411855b073e 0x24c45ea805d1032 0x17546028004845b) (w 0x12c44418519045a 0x26ec0f6865903f6 0x45c49888210c06 0xfc01a80130abe)))) (q (q (q (w 0x1de0778077002e 0x9844b189210fe1 0x15405280f3012e 0x45e473847281df) (w 0x5fc06b80ef0fed 0x25c473807a81df 0x3bc241409780aa 0x28d4473836f02be)) (q (w 0xc402a84b31042 0x195c0098005012e 0x2f543ab80351262 0x5fc00b80770cbe) (w 0x19c50e40ef807e 0x4c00280ef1126 0x1d5c2598bd5006a 0x1dc32b803f0cbe))) (q (q (w 0x155c3c8820680cf 0x19c00b803f02fe 0x251c34d806280ef 0x1f742b887dd0ef2) (w 0xfc01a881d09be 0x1104053811680c7 0x24c401a80d708fe 0xfc03b800517aa)) (q (w 0xf3a077c0630026 0x1060af80410216 0x239c1f0864b02c5 0x11fc07980970096) (w 0x5fc0538441068e 0x4c0028055002e 0xfc03b8bd51262 0x19c01a8acb00c6))))) (q (q (q (q (w 0x5fc07787f70082 0x1402a880b006a 0x1dc5ea89310026 0x1fc2020c063007e) (w 0x239c48f406384e6 0xff41fc8646812f 0x24cc219881f0ebe 0x1ddc3018947073e)) (q (w 0x12140ae83490216 0x137c0bf80f701f2 0x182459382e71032 0x24c425885191052) (w 0x3be25684b3104e 0x5dc293800b0089 0xd243ee881f0ae2 0x3d43bc84850d36))) (q (q (w 0x19447387f102ba 0xb9c40c844101de 0x5fc04b84df164e 0x207425884a700ce) (w 0x1542598827006a 0x2f544988013000a 0x11601f8041095a 0x137c28c898f1051)) (q (w 0x26e441140979262 0x1ab403d85b90baa 0x26ec499809707c2 0x154405817f0c06) (w 0x20643f88bd51262 0x28d4025806511ce 0xd1c01a881d002e 0x12cc41384a70962)))) (q (q (q (w 0x12b45ea8013000a 0x11418b803f0082 0x1162dc81468083 0x1d22032c0470319) (w 0x22c12887cd0102 0x174330814900ca 0x209c24384a318ae 0x196c03b84a91052)) (q (w 0x1d5c0c081870cbe 0xfc00b80670082 0x5e009817f006a 0xd6052831f02b9) (w 0x4d41108cdb17d1 0x6e40da8323000a 0xfe49880170026 0x35c57c81f719c9))) (q (q (w 0x5c01a816317d2 0xef2020c02f02fe 0x11440e405d84ee 0xf9441183b10f12) (w 0x220c413805d104a 0x4d40bf84b10966 0x1d5c01f81bb005e 0xc9c414831717aa)) (q (w 0x2aea017c931002e 0x11600b8931026a 0x6ec02280d715f1 0x5fc3ab8bd5007e) (w 0xfc0dd8041005e 0x24c409a803517aa 0x1240bf80170eae 0x2f5467e8013000a)))))))) (q (q (q (q (q (q (w 0x1df2009c0131262 0x315c0c6402f89be 0x2fea01ac0550946 0xfe2ab815f08ae) (w 0xfc28485150881 0x16dc0ce8822807f 0x12440c855f1042 0x2d7c03a836100be)) (q (w 0x274440e847b09be 0x4d402a8035007e 0x2a40c3801702fe 0x10600980e70302) (w 0xfcc20c875f1031 0x11ec1a480410aae 0x4d402a8035007e 0x5fc0738181030e))) (q (q (w 0xd60548013002e 0xfc23f80d70e11 0x5c0bf813500aa 0xfe00984ad0152) (w 0x56c55d81b70dd9 0x182446f88230456 0x197c3308827104a 0x2a432d8829002e)) (q (w 0x1ed401f87dd0156 0x10626f8013006a 0x13242cb85b913e5 0x2aec0a0881d09e2) (w 0x23840aa88de808b 0x804022822b1046 0x1de4301871d1266 0x209440c88270c12)))) (q (q (q (w 0x10433087070cbe 0x20a401f80ab0f92 0x1f7405480170cb6 0x4c01a87b5095a) (w 0x1ca4442899e807f 0x89411587f11046 0x197c47040418416 0x20640208311062e)) (q (w 0x4c330865b1052 0x5c01f8183026a 0x2a6455d40458152 0x1be43b1867680bb) (w 0x156402e834907d2 0xc54140804502b6 0x4d4256865f104e 0x104412879b0802))) (q (q (w 0x1ed432d88291032 0x60c0098661006a 0x10600b80a9007e 0x57c44e80431045) (w 0x20840538965009e 0x14c28183f30a92 0x2094414804101c2 0x60c33081350cb6)) (q (w 0xd43da84ad007e 0x2a4009801702fe 0x5f406e8aba8027 0x124009817f002e) (w 0x2a400b80130276 0x24ec1d689088027 0x1bfc009881f1032 0x8dc32440178ef2))))) (q (q (q (q (w 0x17ac2f681b30a76 0x184c5648b490dce 0x255c31d85ea806b 0xb5c3138035080e) (w 0x24cc3a9876f05b2 0x123c3018a5903fe 0xfe52c8726806b 0x10644d8acd128d)) (q (w 0x10e33586f3074d 0x1b5418d85c9067d 0x2d6a022c2e3126a 0x1c62022c045053a) (w 0x13e218860f0912 0x17601c803b07bd 0x1fc202fc26d0fe1 0x275c3f84065843a))) (q (q (w 0x15c4013881c80cf 0x1d63738736804f 0x5ca03bc455103d 0x139434a407b80ba) (w 0xdd40cf408b886a 0x1e9c182870f1196 0x1e3c3f140978ef2 0x2a63f087e70fbe)) (q (w 0x1abc33481210b29 0x26a416082d90396 0x2ae51586d10516 0x1dc206bc10b1245) (w 0x1f4c66340e1923a 0x18b444a8ba281df 0x31c49740f38af2 0x3de1fe8c2881eb)))) (q (q (q (w 0x293207cc26d03c5 0x217a08bc7e7129e 0xc1209dc8311212 0x221c0304147880e) (w 0x1de437f88250f36 0x1fc457d8259037a 0x155a030ca2b0d82 0x110c243816b081a)) (q (w 0x1de4387817f1196 0x22d40ba4149886a 0x6360638a4c82bf 0x8201ac57b0069) (w 0x15c40c4402194b6 0x157427e8c52833f 0xe8406286710e72 0x10d411d81190a42))) (q (q (w 0x4c40d880b104e 0x180c4af8563033e 0x6d640e87790d36 0xdf41e584970e9d) (w 0x12dc3f485df19c2 0x78e1e98a1a836f 0x2c2424381bd01e5 0x2452079c053174e)) (q (w 0x19f431586270172 0x1c7c3b7877b050e 0x123c0958751098e 0x10d42d4881f09ca) (w 0x198430480131036 0x202c41386591052 0x25dc20d881d0ae2 0x6d440c82b302d2)))))) (q (q (q (q (q (w 0xd2401940b9833e 0x151c02c839707e2 0x10d42b8880b104e 0x6d440c841b103a) (w 0x1fdc063816912ee 0x67c009881b0172 0x2e665e866c8067 0x121c24780531035)) (q (w 0x14c1b28266836b 0x28ac45a817683db 0x87623b881c83f7 0x206c1fe84e10315) (w 0x113c0c5422d8026 0x1cdc0cb855d0802 0x314000866f0d42 0x8b421a83a10232))) (q (q (w 0x1c7451588b50476 0x1de437f80131036 0x1de4013870f0346 0x158c40c81930b3e) (w 0x206c21a880b0ae2 0x81c0a5881d0026 0x28d2000c169033e 0x90c11e414b8746)) (q (w 0xb4c3e982e5037a 0x13f41408559059a 0x52c32d8829134e 0x1d8c02c87b5072e) (w 0x1c7405680b70d82 0x1de40fd8a2b0c06 0x5a440585710102 0x67c009881b086a)))) (q (q (q (w 0xcc4128001103a 0x123c3124001904e 0xce009881b103e 0xcc32d88fb1051) (w 0x206c00087f7018e 0x202c413819f0026 0x1502000c81d0ae2 0x1512019c3f509ee)) (q (w 0xfcc06b41979936 0x241c24384b10e76 0x114406bc05306ca 0x1824323419f876a) (w 0x1e9c4618829092e 0x136429784df0a26 0x2b3c08587270ef6 0x202c2cf81890b36))) (q (q (w 0x206a0fdc819104e 0x7ec0004237831a 0x22ea0fdc5e7103e 0x15741ad860b0862) (w 0x2d6439c86f10dd6 0x1bfc29783eb001a 0x137456787790e4e 0x8f640c818914aa)) (q (w 0x8dc441854b0009 0x8f404087f700ee 0x7ec1cb83af0776 0x167c000856302d2) (w 0x7ee40f88271016 0x300c5618ab90009 0x206c3da88c10f92 0x121c24e84df0d36))))) (q (q (q (w 0x242446187790e22 0x24ec413880b0002 0x20640fd8825103e 0x207c0cf807e83f7) (w 0x67e00081fb0012 0x14ca06bc3b501ad 0x254c0858529142e 0x35c40d848f018e)) (q (w 0x5a40cf87f700ee 0x7ec1da881f104e 0x241458e419f8002 0x198410241fb9226) (w 0x2cbc453801f14ea 0xed40fd81af03ba 0x157435d88ba840b 0xfac0068b590e72))) (q (q (w 0x135c26c842f072e 0x1de408585090dfe 0x158c52a81890b36 0x202c0cf80010b3e) (w 0x263a11ec819104e 0x142428388dd0fa2 0x90e29b84bd09be 0x27943678abd0009)) (q (w 0x269c300842f0ab2 0x90c32d88290c12 0x2b3c3c5877b0eca 0xa2c4138001033e) (w 0x1fdc11b880b0fee 0x8f611e87f10102 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019715812147231),(4,14698537099),(9,1761313),(10,126455515504777),(11,8855446079908441407601),(15,14161666199),(16,5111761499046524597998770563842078),(17,50033618034741),(18,968376736504078470),(19,981886979522879519),(20,12987016787981905813536),(22,6752269527285920596103),(23,121504424468540),(25,12987070831176561827872),(26,309521583996816496009446613025),(31,353),(32,65289926773522866186215450),(33,32039854976035745423245318),(34,63140865398117378243453527212329074712),(38,71032730754029767500349595),(39,4612122915425703313430),(40,1035928528602734689),(41,127008090284239),(43,1135043458022735964),(44,1558295504688332826),(45,8080619747078285787169),(46,58830448975883),(47,132503030833198),(48,131953073455183),(49,132503030603822),(50,102815948431406),(51,1121523314097201198),(58,195168951697480),(59,123157517418648),(61,10552019549200209666059),(63,117661637206154),(64,15503646766),(65,986403780672331915),(67,1121499123901980838),(68,12618009843415447429145),(69,309514329630169990502728065046),(72,66196436765371994835517471),(73,1121523315238363340),(74,8892389116448727556303),(75,30831187478399294049468448),(79,7859263322892843270280),(84,69521278372140895468978206),(85,2454424119643551527220211970359302),(87,14942002325038624227334),(88,1139513521673158810),(92,16624648679265192862998538),(102,87421443301514),(106,9731924014),(107,4766938251352914051496491885002783),(112,1896135304252424214),(113,1080987069696835665),(114,3221610538),(116,12618036867212570648598),(117,1121523315909517519),(119,74962256293718160636829871),(120,12550660209),(121,571996610391686176894152540215),(122,11437373171306787553311),(123,100949475365906288218857503),(124,8892366574258851537069),(125,1135043461647253693),(130,9150666050926625734753),(132,614090803631881119930512515220),(134,1841989291971141638),(135,1841989291702673418),(139,8486322015906839584800),(140,1288079525166702614),(141,76171477202666982470254679),(149,1558296054712688666),(157,72544035606949261717733408),(162,623988277582909994478114914452),(163,508960090112991264),(164,68009751608732953795108895),(165,123159195140129),(168,9187559541825710022831),(172,126458199138378),(173,9298240006267967332491),(175,238046415151126),(178,14905446625006609326090),(179,1008893737907085345),(182,13892722734),(183,1121524412870746278),(184,1058466873409716429),(185,157232310509594),(186,157232310509590),(187,157232243359766),(188,128658296438834),(189,93696215596118192817561625),(192,86871888822305),(193,86871888756769),(194,118761349890134),(195,86871620321313),(196,2147737626),(197,100948663637102303665315858),(198,47832447057951),(199,1139544860908814445),(200,129661463554705191426285585),(201,1053962173935108122),(203,62476251402708054973642869016728633416),(205,62129386946608),(206,481941791152234575),(207,74962071826276324028448799),(208,916185044347716560333442605083),(209,12618117929806504124441),(211,88521223381088),(214,1013424829015400495),(215,14698537094),(216,108203325476540737525309487),(217,222104838832168),(218,1040445321497026649),(219,7707625170971742298597752312651808),(224,117661637206151),(225,13208413748962376736809),(230,30829600828698431366184966),(232,129208119910446),(235,8670987648568080588967),(236,1360145915297783846),(239,1121499123834781831),(240,544983939262373913),(241,8634071641874446803142),(242,1117019163707097185),(243,123155772473377),(246,1058472921126330575),(251,100617193595030),(252,15503999114),(253,8523409193480704614602),(254,7708211984171665776226566818062434),(255,66527433523256),(256,14020088512495348850715),(257,527426234951974958342899630214),(258,614089292400860168194367111351),(259,102265185861665),(270,119850727112735),(271,96768433111086),(276,544999334170386520),(278,826978101976125372004879835154),(282,60149737269758787654810196241998233606),(283,117651435421727),(284,61147003124512628533347499552801423432),(285,1288079527045750803),(286,74962071826266428423798815),(287,9298001285247925452954),(288,8302025738900263403673),(289,14020538927446150824057),(292,1040433780786143367),(295,8892389092256384262289),(298,481935193277063238),(300,166029477404710),(301,166029410254886),(303,109412398870107956376723535),(308,4132304886632550826000),(309,124829560836968210466340895),(317,127008760971335),(318,113809922727967),(324,11437373171306787553299),(328,4169432578455012507665),(331,129660504260980009196576794),(337,562982392370012186),(338,4612231004014105813047),(339,1747449987975569480),(340,7785300018),(342,76171182131347190535807111),(344,1062978719843836079),(349,1396146674501828646),(350,767611684168065468537604784168),(351,1396146674501730326),(352,1396146124410372118),(353,136903090692231),(354,871585957584250580057897762848),(355,37782879731931553494065183),(357,102266795687962),(359,614090803631948683272315519126),(365,1013430326775750810),(366,4464512927989814886425),(368,13355924651156800397354),(371,1040453024387555530),(375,13651072556336153288754),(382,1414163272303001642),(383,18136064257743956060880902),(384,63777782030386),(385,32438948806682),(386,53332220182560),(389,126458200178759),(407,119861197062279),(408,4612167953621134729247),(409,1288079525166710815),(410,56628540203050),(411,15090724712026558685213),(412,279803768576604364068803043350),(423,1085468127255675049),(428,563012083009683516),(435,55315034689386229911437448),(438,4612167936026800939039),(440,8486466158589753508040),(449,1058449279075721350),(451,1058466323519627465),(452,128107534688406),(456,986375740105891990),(457,8117553744526231134250),(458,12987070831177367224352),(460,299608995853370561062601113606),(464,12765556771658379026443),(465,123159194951713),(466,32039412254177976394006534),(468,8523382168583667310797),(475,1414163272303001611),(479,8634062632476034154634),(480,8855504637148823773366),(488,1504334223447285834),(494,1135039063399309484),(495,58830449360938),(499,183623811194954),(500,183623811194950),(501,183623744045126),(509,1837530776011939919),(527,837770146072289326),(528,12987016787981637378080),(534,56630687948874),(540,544988887064903712),(545,47834259308566),(558,12617969311018801094687),(559,62871780463815627174445190),(561,73752592536779443454320793),(566,1540279456911474758),(567,1540279456911474710),(568,12618009843414642122777),(572,1288079523354763275),(585,15827770336038032629782),(588,13651113089833116254247),(591,1117019166458962054),(592,36271058496239748084465688),(594,37782510941182860168790047),(599,12765592805402864934938),(602,123709622419609),(603,563003285842821152),(604,9150634522432981614804),(609,13651032017341363142683),(610,1558296054712647754),(613,13208949747138566045766),(614,2039904),(615,102816753819818),(621,986403780672307293),(627,118757322833991),(628,1116992773346967574),(629,126451018448938),(630,563013732679770189),(631,183632065593423),(634,1837521980522823709),(636,1504264403250888721),(637,563016480384835613),(638,563016480452206679),(640,37480131907821365445066780),(641,123709286916303),(642,65288156192370657376477319),(645,1504258905692782599),(647,1139539913039519898),(653,203424886579250),(658,7140032177226189398194071995605024),(662,1117015867454496920),(663,12987052816778052313120),(664,1504258906229702735),(666,43432857034778),(670,12987016787981905887309),(671,1585320401323098144),(673,1585320401054597152),(678,1837521980254511180),(680,4612194978516896579613),(682,8302021240248908120221),(691,511825889608668848169087311724323287924790),(696,119859249930267),(697,62481180285764706409408955042008801321),(704,113652235457531251960594505),(706,12322843926036474355739),(707,463919145969901590),(709,297137346941367964621597106216),(710,891425031574052344718489616454),(714,30238650351638),(715,68727597793372),(716,8670811988941159620775),(718,13356478657140603314218),(725,130305953980587),(729,856720399398518237010145697818),(741,12987588814957059964960),(742,927794855726546961),(743,1035928531555958934),(744,1085496717980852429),(745,138548934877277),(748,1058458625931436205),(749,968389382498607239),(750,12986944727088460570656),(751,563016481123344475),(752,12987052816778924843040),(753,623994626214584615929455706284),(765,1040455773166428295),(766,85216111026218),(769,416),(782,12618523262569463603279),(786,50033685356566),(791,9298276029016866521177),(792,131953543487632),(793,59380809392170),(794,2914833287466285522969),(795,3579064711052628934688),(803,7707625169460437423097580949741640),(806,563016480049291293),(809,8634112167667311427626),(810,424),(818,213856219643910),(819,1040432681274564746),(822,213308745809960),(823,222652312666118),(824,224851335921670),(825,224853617901608),(826,8486326530506415587462),(827,1666400589724794930),(828,3481969),(829,32439284351002),(830,3547451),(831,986391685037809803),(832,76170591596771825752129568),(833,37783211994024354503131168),(834,9334894775044209459368),(836,118211594346631),(837,479159448337096243073358752232683485192224),(838,3350807),(839,11437373169657520209951),(840,3350811),(841,3383583),(843,13208413754460539248678),(844,1053968768856653883),(845,3514655),(846,856757873737670986537629917215),(849,3318049),(850,216057524879400),(851,76170222544830296958304288),(852,216059672625224),(853,57181517660198),(856,3350823),(857,3186987),(859,17833574512392270791196678),(860,824256600088977543),(862,986391134678147211),(864,3547439),(865,508963388580814865),(866,17531416866987303042629638),(867,563003285104230429),(868,168780672630856),(869,8523382168583801094294),(870,15705358435),(872,3547447),(873,50029926801437),(875,5755947167477362286647),(876,13208922725544895512623),(877,13872496542762679066649),(878,136355885244595),(879,503669413082284387587133374349276860506156),(881,842273747780182166),(882,222108463186019),(885,224306009833544),(887,179771359182854),(890,1058470171944599757),(891,481917599413035034),(893,14497276042),(894,3481935),(895,3514703),(896,1040449724912812182),(897,3187027),(901,72844680538322124993282214),(902,4612194984015663063088),(903,3514711),(904,1117015858729320480),(905,990912329109127370),(906,13356005721448725102666),(907,132506587684998),(909,7626485627525184335897074103386156),(910,3514715),(912,1085496717980950733),(914,396364600662482975),(917,916146359718113035518801985586),(918,767587811867935584191443828791),(919,34155991763778151360233489),(920,1040449725651321031),(922,1824024375511933004),(926,3449191),(927,3481959),(932,136351656902713),(933,3481963),(934,203424886317172),(939,123155906756641),(940,13892722826),(941,1053968771675086944),(942,71032730812578761746538634),(943,5369356358),(945,3416435),(946,3449203),(947,103366957998188231465033759),(948,66194370657973198062354454),(950,65289927034732198289334346),(952,1540350933690155030),(953,113643491678320666228826199),(954,4612212999513684181024),(955,50033081270342),(956,428),(958,68727597662268),(959,68727262249052),(960,102816753819802),(962,508960090381549647),(963,12987052816778589241376),(964,1062978718434410635),(965,420),(966,111230030490288337657135151),(967,463920795304517711),(969,72845455256526777952116872),(974,9298167939323516395550),(976,1080992560946405475),(977,3357699280767577350162),(979,53332488683552),(981,7140032177226632345236223594078240),(982,108203325476540737525571663),(984,563003285842837578),(988,1117015867252736089),(989,127007083249763),(991,846820506821127387566534443087),(993,11745239178),(995,7261716727097430492021553135042639),(998,68727597629496),(1000,138550948626493),(1001,1040455771220271273),(1003,927828387811295254),(1004,824256599686324359),(1012,563003285842886688),(1017,13892640814),(1018,86871552294938),(1020,8486430115490425069607),(1021,9150593984536427307062),(1030,7261360160768925175141195976376392),(1032,30790016974870),(1034,1666447868993413170),(1035,43435675926559),(1063,66528238829624),(1067,481935743771099215),(1080,12322934001327489499206),(1082,9150621011629736509529),(1083,783720354011021446),(1084,12323415953562860650575),(1085,8195009662498192237714924686901287),(1086,136351858401432),(1087,9150593986187708997784),(1088,129758144315531),(1089,119311441690777),(1092,1139531114798792861),(1094,13872496542763753201752),(1095,13577312604388730871887),(1096,945838393240854617),(1099,1085496717980688557),(1100,15090724729618744729610),(1101,17594266632214),(1103,8855473062466563088465),(1104,58830784872486),(1105,1058448728715903022),(1106,409860005375066123),(1107,1058466873409683663),(1108,9150666051479267770566),(1111,1121523313157791913),(1114,3547423),(1115,74962256293718160435232903),(1116,91277847448039477437923375),(1117,7785431122),(1118,1302574),(1119,8892371075658583056529),(1120,1288061931168718877),(1121,53332488618016),(1122,1040450275608043655),(1125,1540281106246066246),(1126,544997684231733304),(1127,1040440377856114857),(1128,1360145915297792047),(1129,14020088509751536082989),(1130,14020088512500382261301),(1132,76169927396920719559032864),(1133,9298240006267967348906),(1136,1135043461647253564),(1137,8043600154838469697559),(1138,2535553767730561038655995003420678),(1142,508963937799495697),(1143,12765709898994048802842),(1144,9298212975317508284491),(1145,3514721),(1146,3449143),(1147,1058466873409265803),(1148,3383643),(1149,4612095893826194300954),(1150,563003285641101341),(1151,102814874558598),(1153,3099395317540793450536),(1155,1040449725382910154),(1156,508960090113040416),(1157,1139531116141191322),(1158,3481903),(1159,13892837510),(1160,1135026959375073312),(1163,1843320),(1164,15100518517),(1165,120407194820742),(1168,56628540211247),(1169,3579064711049474465818),(1171,9298140911124588765262),(1172,1139531114798727325),(1173,563012083009773610),(1176,123155906789409),(1178,4427475311459307946008),(1179,76171182131347190535766170),(1180,213310893555784),(1181,131955220553809),(1182,1269894),(1183,10994750418568285085706),(1185,10671448110),(1186,1080977166776893528),(1187,50583642456090),(1188,102816082649222),(1190,102815008776326),(1192,846820507706706249576388157522),(1194,123323420671523352985853984),(1195,544988887400505424),(1196,8670987648569691291822),(1197,3383631),(1198,4169401058206027399200),(1200,16912425077),(1202,15100354663),(1203,139098825392161),(1204,13577920662914648899632),(1205,13208413754460270542886),(1206,409868250168680467),(1208,100949475338879192359239703),(1211,132501755527201),(1212,36573880323514957748928556),(1213,1135030266030686301),(1214,1139531115805499549),(1215,129206173802669),(1218,8633918497494601515146),(1219,120410080493651),(1220,1121523313090437255),(1222,8634062630277010899082),(1224,1695903),(1225,9298154412583192723617),(1226,8486484158686758821927),(1229,1918659564040838266886),(1230,32340684347767820887670790),(1231,111230030490288337657126959),(1232,14020088509751603503133),(1234,14497276039),(1235,1666400589724663858),(1236,1396148323836420118),(1237,990912328639144095),(1238,1058470171944280203),(1240,129207784136843),(1242,15772434571),(1243,111225640025575111036100625),(1245,3416427),(1246,481918149437308975),(1247,13577312604388663763017),(1248,1135043459364593742),(1249,1058466323049865370),(1250,13892837422),(1251,74962256293718162583183510),(1252,463903200903553035),(1253,1630361895557537869),(1254,106390785351392678063595552),(1256,1013430326775996573),(1257,1058466322915647686),(1258,12322825909438941618199),(1261,1058469622188712090),(1268,1612345298024603689),(1271,8855419053355559501905),(1272,824254950284402785),(1274,109412398870107956041179215),(1275,968376186748395655),(1276,86867525984283),(1278,1040449725517127830),(1281,981902930159788167),(1283,106390084321065885076029457),(1284,32989308665882),(1286,100616656593031),(1293,8634058125577939419334),(1295,69520097645399546329940136),(1296,123155504037921),(1297,1974368),(1299,1053968768856514614),(1300,1058466323519627468),(1301,432),(1302,8560329705974331457736),(1303,1040455772629491847),(1310,12323397936965059477583),(1311,26297235985448724523532298),(1314,3911169165215450349574),(1315,8117553791803418992662),(1317,127000640020519),(1318,2147737622),(1319,120960976576539),(1322,355810211233259542),(1323,940910601039015841510602686524),(1324,413),(1325,8855364983771751915550),(1327,9298240006267967611082),(1328,9298240006267967471818),(1329,12323397936960361848855),(1330,1288077325875019807),(1331,1657454962584387664),(1332,96768768688283),(1333,225331384385924658206408327174),(1338,1058466873409667279),(1339,842274846889312426),(1350,931039717331005828323848421448),(1353,14020088512500718198876),(1356,972895730301067417),(1358,1504253408134668358),(1362,118207567044679),(1363,1630361895557636173),(1364,1035927980456927274),(1366,8633859946850014077069),(1367,1058466873409495179),(1369,824246153520562329),(1373,102816552403098),(1374,1040455773166362759),(1375,972895731106177048),(1378,1058469622188785869),(1379,968374537145409674),(1380,13577366650333038387277),(1383,3383355),(1385,139100906021032),(1386,121510733349021),(1387,1040450275608092807),(1389,1040433780786118791),(1390,1040433780786192519),(1391,120960977551443),(1394,1040450275608289415),(1395,12987070831177098764368),(1396,990912328907784394),(1397,9335110971468507898056),(1398,846779546498138282),(1401,17531343052985563827470346),(1403,911193692718559914615343013959),(1404,65288746528717261354746001),(1405,131951059410991),(1406,87971601760283),(1408,130306826453197),(1410,76171182131347190535864527),(1412,1044962122311327951),(1416,3473467),(1418,13892722822),(1420,4612194984015730008106),(1421,986399382491603098),(1423,76473708738656327737770163),(1425,299610809242095478857383075846),(1426,1504264404458922058),(1428,1058460275534569670),(1429,11437526291494759424041),(1430,1040455772629557383),(1433,500916249596007452945182734355896176640080),(1434,9150666051479267893455),(1437,968374537145409671),(1438,4169401058206027431968),(1441,37781108826483329887191071),(1442,2039932),(1446,972895730905047175),(1447,1139531116342124698),(1450,7708187196958688130282974519984208),(1451,1116992771535577142),(1452,1842004685268148230),(1454,1824007878944710662),(1455,123709890822301),(1456,1666400589724794962),(1457,11585037196439035723823),(1459,1058449279075868826),(1460,1058472370967634059),(1461,1693422187489067096),(1464,2072672),(1478,1695919),(1479,1121523865061097589),(1480,114363102445643),(1487,842273197621723275),(1488,8523413684433464967302),(1489,1396148323836420134),(1492,32989308706842),(1493,69823804979453883109982342),(1494,203423811911730),(1495,8486340044054076768390),(1496,119861197455510),(1497,13651113082135461191735),(1500,76171182131347188388020378),(1501,1035930181158944918),(1502,15503999111),(1503,1666430276807368786),(1505,1139531115805270173),(1507,120410886193306),(1509,11585118260682304167978),(1511,13577312602188029493265),(1514,123155906691105),(1517,12322888965331752706065),(1519,13577731441903123890273),(1520,164378196393990),(1521,17531121683048928624328710),(1522,3039585),(1523,103916131229846),(1524,6936818044912748806298),(1526,9298240006267967332527),(1528,100616522227758),(1533,123709286916241),(1534,1302673),(1537,1058466873409249419),(1538,129758144512139),(1539,13577348635934797389872),(1542,13355929156955920621615),(1553,7895918098815776399390),(1555,8855364996965891448886),(1557,1044962118284271751),(1560,9298086833846011830353),(1563,851282596503937190),(1565,9150666051479267508390),(1567,2103172047373022330904),(1568,824246703410593945),(1570,828762948495466634),(1577,1974396),(1578,14631493767),(1580,842273747646120104),(1582,13872496542763753201720),(1583,990912328102273181),(1584,6899906535768945041562),(1589,12349530247),(1594,1837537373954220104),(1596,120410617364555),(1598,8523238036351483216022),(1600,968375087236694151),(1602,8265123242997524987979),(1607,87971601793159),(1608,6899911046515666370695),(1611,10671497350),(1612,8080516178031825715357),(1613,1824026575072108616),(1616,13872496542762075299913),(1618,15089702393262884872232),(1619,1842038771873669164),(1620,123617277286611945135743031),(1622,203423812059234),(1625,1040455773099507878),(1626,15053002578592818323462),(1628,1751932692720738310),(1630,1751930493697449994),(1632,28110587807869520008265734),(1633,13651032017342168522807),(1634,1000367381845491118793814278184),(1641,2072696),(1644,103916399558813),(1647,27202970889757340920266758),(1659,1044962121572728967),(1660,1139539912234213546),(1661,9298212975316300472413),(1663,1824007880823758854),(1665,481917599077490714),(1668,98967926169768),(1674,1058470170803527819),(1675,9298240005716868702286),(1682,114852565094405883485233181),(1683,11585118260681968443421),(1684,129206509461638),(1689,12322934004627232448591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2515420 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc3fb80c7148d 0x240f681fb1036 0x40cf823d076a 0x11bc2458a3e833f) (w 0x47426b842f0886 0x1a6c0bb810b0242 0x21e20fdc7790e1e 0x5dc0fd810b07ee)) (q (w 0x8f63bc86ff0d36 0x91e1af841507e1 0x7c04fc02b013d 0x2b5445381af15d2) (w 0x1200fc3b5048e 0x91e2848c030492 0xac2828c2b0201 0x2fec0538109000a))) (q (q (w 0x300c25a85570846 0x10c423741018a12 0x1dec3878647015a 0x2b3c3bc895706ce) (w 0x123c3c288bf0376 0x1dec32341098c12 0x9263048acf12ae 0x1fdc063828b009e)) (q (w 0x209421287930212 0x1e141b980311052 0x5fc26f8ad50a26 0x123c0b48bd50eae) (w 0x2064009881b103e 0xcf427b82488213 0xe5c14b42498676 0x40c45d8713049b)))) (q (q (q (w 0xd1c51680a70ab2 0x10943c940a78ef2 0x29c01883670376 0x9240fd80ad02d6) (w 0x1f3431382d50af2 0x2b3c414876f0c12 0x1d5c0bf88bf0cb2 0x206c40f848f17aa)) (q (w 0x81c08481711032 0x167c405882702d2 0x179c0cf80130002 0x31c12481fa8063) (w 0xc43fb86591052 0x207c009881b0bce 0x5a410381091032 0x167c0cf880b104e))) (q (q (w 0x27c00240318002 0x2b41cb8ae909a6 0x1d5c0bf823d07ce 0x1de437f816917aa) (w 0x24ec009881b1032 0x4246018031104a 0x81c40580010b3e 0x67c0b48827103e)) (q (w 0x4c0bf8001003e 0x67c5ea8757040e 0x91c3da401f82d2 0x2064405823d016e) (w 0x81c2848661104a 0x209c0b48001003e 0xc60cf80131036 0x155c30087bb0855))))) (q (q (q (q (w 0x20a408084b50c12 0x3d432d84e9037a 0xc43fb80c70516 0x5fc3c588f50eca) (w 0x198440d88271016 0x2b140b482070a12 0x7c000819f0026 0x27e06385948063)) (q (w 0x13643fb80a78216 0x206c01883b5040a 0x5a410385090026 0x7e000819f003e) (w 0xc60f4800b0399 0x4061e68af71539 0x474468803103b1 0x2040c48a550242))) (q (q (w 0x1b0440c85630566 0x125c4aa40319456 0x40e019852f0dd6 0x18a45d181ef0579) (w 0xb1c08186b1194e 0x426145860911a6 0x23d401887f718a6 0x1c9c3b7877b0f16)) (q (w 0x209c411881914b2 0x5c62b1801f1016 0x125c08088c10a01 0x5c441289090052) (w 0x14bc01887f70212 0x158400084bd0ac6 0x207c41188271016 0x1dbc3a987271032)))) (q (q (q (w 0x1bfc34d8a590ef6 0x7c3c588f50ef2 0x7640de8cb28063 0x208c40585610102) (w 0x16a080ca2b0d82 0x2ac37b82c70216 0x1c94217843706a6 0x5a414580c708ba)) (q (w 0x4c40d87790e1e 0x16c08087f680b7 0xc4009881b091e 0x209c411881f1032) (w 0x7c00085631016 0x16e65085668063 0x242b08b2d0009 0x220c1f983a88157))) (q (q (w 0x3cc2438749060a 0x299440d40f380a6 0x28ac45a80f30203 0xc400f85610002) (w 0x1fdc40f88271016 0x7c00080310156 0x2ac3ac8bd48157 0x4018800902d2)) (q (w 0x2ae004807e8063 0x19c2079c0c302e9 0x42652680c3017a 0xc20b8c6610061) (w 0x1f4c61d419f8cb6 0x202c41181d9037a 0x3bc51587f10d82 0xc400f85610cc2)))))) (q (q (q (q (q (w 0x13fc1e383e681df 0x736653872307f6 0x1a3c05684870309 0x10bc0e689a90f9a) (w 0x349c4d3831b088e 0x196c41488e11526 0x14dc00084bd0516 0x208c413880b0062)) (q (w 0x29643bd87f71032 0x1d9447a87790dfe 0x7c515867d0f16 0xc60b8882501de) (w 0xb1c3f88a2f0009 0x1584145819f1052 0x202c00080310012 0x3bc3fb801f1046))) (q (q (w 0xc621781a08003 0x3be3a984971665 0xa429784970471 0x6da0b8c3fd1212) (w 0x107a0c2ca590ef6 0x170c2d2419f81a6 0x26fc63a41a18422 0x272c2de85ea836f)) (q (w 0x226c05c8c3e839b 0x18cc01e82f90466 0x1e2c39e89e90b46 0x13642b840b9853a) (w 0x2cc05741d98216 0xbe4119889b0366 0x168c31980b9007a 0xa743c5873d13d2)))) (q (q (q (w 0x2ce4e9821c815f 0xc142f583cd1645 0x2cc1f987111186 0x132c2b58349001e) (w 0x208441388250af6 0x1e2c39e8a590ea6 0x2562007c819103e 0xc0a039c57100e6)) (q (w 0x82c40e8571095e 0x16bc2d88397076a 0x2ce3bc871d1016 0x10243cd807302e5) (w 0x3c05985b90bd6 0x157c40f81711032 0x209c412857b1016 0x29643a987271042))) (q (q (w 0x462987790d36 0x3e414865b0b3e 0x144c5a7803103b1 0x42c2b881110f92) (w 0x26ec3c587651016 0x1b3441181730c06 0x3c3bc869b1052 0xbc26b400f8002)) (q (w 0x22ec300842f05ee 0x42c3c587650c12 0xbdc40a84d6805f 0x18242cb864509be) (w 0x7943fb40318216 0x40c3388109000e 0xc42dc80b31032 0x157c090811d005e))))) (q (q (q (q (w 0x1c9c00788271016 0x1e2c3b28a590ef6 0xd2454c402f8002 0x329c0f587f70ada) (w 0x326c63a87b50366 0x123c24d849d1036 0x25e43148627090e 0x235427b84f30636)) (q (w 0x182440585970c8a 0x1cf452c877b0ede 0xbc0b940738f16 0x3c3048185103a) (w 0x167c3bc869b104e 0x622017ca230bce 0x1fdc02880071972 0x171c49c86eb194e))) (q (q (w 0x1cc56484970936 0x31742bd87531016 0x20941148a590ede 0x3c30480011042) (w 0x15cc61f40b9904e 0x1ed41458287034e 0x171c21782dd134e 0x1f2401884d70b8a)) (q (w 0x42c2b881110486 0x1dbc3a986091016 0x1e2c3b28a590ef6 0x2e40b9881f090e) (w 0xbc412822918ba 0x209c00786091042 0x1de434d8a590ede 0x33043be402f8002)))) (q (q (q (w 0x25e2018c12105ee 0x224429f862709e6 0x1c018889b015a 0x208403980510b82) (w 0x1824469876f0e4e 0x202c1438a590ef6 0x208c34c8a23085e 0x1e2c39e876f0b02)) (q (w 0x5e436688bb1042 0x3c52c8609005e 0xc6000880b104e 0x238462e85bb015d) (w 0x1b344118031104a 0x180c3b789bb005e 0x4410880b14b2 0x209c00786090c72))) (q (q (w 0xff42c28028801f 0x137c1f98a74805f 0x1fc2018c5e10f0e 0x121c020406b80d6) (w 0x10a020c4e50fd2 0x14c41f583c50076 0x3bc4614043818a 0xe62039ca591212)) (q (w 0xd4411d80e9018a 0x1de4387869b0f1e 0x134c243861c815f 0x10b41f983970aaa) (w 0x4c40d817f0a62 0x14243bc870f0dfe 0x207c1d181e48173 0x44606380e081df))))))) (q (q (q (q (q (q (w 0x2be422d84b90411 0xb413b82e903a6 0xac3c983670376 0x14c40f283f31276) (w 0x1c9437f80ad0fee 0x20840bf87790b0e 0x123c0b48bd50eae 0x206440d8827103e)) (q (w 0x410380130616 0x5b2016c00f02d2 0x208440580f5038e 0x4c40d816917aa) (w 0x400780ef0fee 0xb6016878b11ea 0x209c40d80af1039 0x3c00988191042))) (q (q (w 0x1b3426540ef8002 0x3bc05c8820834f 0x3c10380011032 0x2ca05cc02d02d2) (w 0x13f41f986cd14ce 0x904412882906e2 0x1ed4330865b12ca 0x10d426f83970346)) (q (w 0x5fc2af802700b2 0xb441088271036 0x1d4c2b8881d0172 0x1de438e870f14b2) (w 0x9e000800f0026 0x208c0bc82f51631 0x2c1447086090d9a 0x20a441288270abe)))) (q (q (q (w 0x2e401386610cb6 0x3c4058013005a 0x9e32b800f8002 0x1ccc45a8a6302e9) (w 0x33da016c72712b6 0x25c452640b383ba 0x293205cc7790dfe 0x27ba077c4a1021e)) (q (w 0x1cc2087c543072a 0x68e23f8483087a 0x12cc47183330f65 0x31c05a881b00a6) (w 0x76621789c283a7 0x15720d1c8830345 0x238c0af407580ea 0x248c2a181250e66))) (q (q (w 0x796468882282bf 0xa7c4e186b70bf9 0x7140df842f086e 0x1d9407a86050c02) (w 0xa2c3c5881111ea 0x6c5d041e9818e 0x292c27c41ef8aee 0x21ea0fdc259179e)) (q (w 0x2d64106866f0e72 0x2d8c1db82fd023a 0x1e2c3b2828b1752 0x8160e28a2b0cfa) (w 0x10ea103c42f09b5 0x82630286010892 0x846424804110c5 0xb0211cc4971019))))) (q (q (q (q (w 0x51a11eca550ff2 0xd440d41478936 0xc644de40358026 0x111c3d34241850e) (w 0xa7c154843b088a 0x2e8c10681f10366 0x15740e383351242 0x19bc39c87050412)) (q (w 0x49414580c316b2 0x1d9447a811d0242 0x25644ca411d8f16 0x4863f8823d0582) (w 0x23d409080c70239 0x1fc42cf81250f16 0xd5a08ec28b0abe 0x31c06180bd0dde))) (q (q (w 0x8c433781648243 0x30c19a89210072 0xec5924125817a 0x2914661416582e6) (w 0x181c0c7423d8192 0x12fc26082a90b4e 0x63e30189bb09be 0x1b920c2c6090309)) (q (w 0x91e47d8cc319fe 0x1e5c3f58a070fdd 0x123c48442498fc6 0x4f41dd8bc684a7) (w 0x296c3ce88c2827b 0x1ce4653872c84af 0xc6c217881b0aba 0xa944d383010c02)))) (q (q (q (w 0x1b4414585630c12 0x9763c587651456 0xf7a133c4b70ff9 0x1d94302842f18f2) (w 0x1efc3db426d8f16 0x126431440898112 0x9ce14586091746 0xb6a13ac49503c1)) (q (w 0x1fc213bc42f0266 0x89c3f841cf839e 0x76e0ed87f0844f 0x21da042c2510109) (w 0x9c43f8427984a2 0x8be128822e84e3 0x1fc2112c2250fe1 0x1e43f8406f80de))) (q (q (w 0x9be13787f080f3 0x132143c25108bd 0x9445d7404d84a2 0xa761288674852f) (w 0x2eea14fcb9f0fe1 0x9445d542ab84a2 0xaf653487f0855f 0x1fc2163c75d0fe1)) (q (w 0x2cec3f842db8d72 0xb7e62287f085bb 0x287a171ca770fe1 0x9444ac42e584a2) (w 0xbde1a787f085eb 0x52180c9ad0fe1 0x9444c2401584a2 0xc1e55e87f08607)))))) (q (q (q (q (q (w 0x1fc218cc2511559 0x9442e74329958e 0xcce5b387f08657 0x1fc2158c2b10fe1) (w 0x1c2c3f8433b8d7a 0xcfe5c687f0867b 0x1fc21a2cbed0fe1 0x25243f8434793e2)) (q (w 0x3e607c87f0869b 0x1fc21a7c7c30fe1 0x75c3f8415182a2 0x186128806083af) (w 0x1fc208ec2510239 0x9440f7435793ee 0x946009881a83df 0x9421adc08f04b1))) (q (q (w 0x146c453435d8a62 0x53c504436185ea 0xc6c17e414f82aa 0x1d9416b86df041a) (w 0x1e2c3e686d10cfa 0x26f20aac28b1456 0x1e120a6cd03029a 0x3c3ee436389be)) (q (w 0xdbe038879a86d7 0x16c42dc85eb0812 0xcd44e243718af6 0x2b3c3a983710416) (w 0x202c410881f104a 0xdc6413855f06d6 0x1cc37f8d3304a1 0x209449d88190ef2)))) (q (q (q (w 0x18e42cf8821103e 0x1ce32c882706e2 0xd763bc86ff06b9 0xdba1b8c06f0f35) (w 0x2c4433c89c5136e 0x202c410881f104a 0x32a4139437b86d6 0x1b443b28c750bd6)) (q (w 0x51c46186790ede 0x2c4452c8a2b0f16 0x209449d88290af6 0x1cc4058821103e) (w 0xd4414437b86f6 0x1cc410881f104a 0x207201ac82706f6 0x157c0c2837b85ea))) (q (q (w 0x179c1b589c50b3e 0x1cc414881f006a 0x1d240668390870b 0x61413987c9103a) (w 0xd42f3859f09f6 0x29643b7881f1042 0x1e2c3b28a2b0da2 0x250c40580731052)) (q (w 0x329201ac36b0566 0xd542b683350b06 0xafc04d82830ce2 0x1cf451586d10576) (w 0x3364e481c70f16 0x334653820d0669 0x29643938103006a 0x207c41483851032))))) (q (q (q (q (w 0xd6039880b1042 0x20641ae83ff06e1 0xcd2066c821138a 0x10140ca427385f6) (w 0x25e43528b550d3e 0xc6c18e863d0c7e 0x1854064827305fe 0xafc15d85830c26)) (q (w 0x71c24781ff109e 0x5ec52c877b0e4e 0x7fe1288a2b0da2 0x202c2af82a506f5) (w 0x13dc31f871a84e7 0x6541ad895715ce 0xc6c18e86a50d3e 0x1dbc3938251091e))) (q (q (w 0xa0e51586c114b2 0xad44cd820d05f9 0x20642c389c90192 0xb6416b828304e6) (w 0x19f40bd828903fe 0x3340e38a2b0da2 0x3c40588211052 0x944247807306d6)) (q (w 0xd6413881f006a 0x22f41b540738cb6 0x121c240881a819b 0x8a421780ad08d6) (w 0xa2c30489a70582 0xd243b28a2b0da2 0x71c3c5873d12d6 0x1cc40588211052)))) (q (q (q (w 0x198401a4073819a 0xd64138073104a 0x29943ee40738cae 0x2094699881882f7) (w 0x1de437f8821103e 0xaa42bc8b8e83ff 0x11fc1a4842f0ada 0x1b4416080ad0906)) (q (w 0x8363c5873d1456 0x1fcc114c9b50009 0x1dd444742738abe 0x159413988191276) (w 0x11fc21782a90c0a 0x2b405a87b50966 0x1a3c5d189a91036 0x1b4452c87530516))) (q (q (w 0xd43c587651456 0x1cc41488251042 0x83425987b48507 0x206c52682b7016a) (w 0x28ac45a828b02f6 0xb543ee8821006a 0x202c40f87dd0506 0xa0e15681ae82f7)) (q (w 0x6220bdc8bd02f5 0x207c15987dd023a 0xdba08ec17b1016 0x2094414881d140e) (w 0x157c03982f50513 0x206a152ca590e4e 0x121c69982d5041a 0x20640e389091746)))))))) (q (q (q (q (q (q (q (w 0x1b441458821104a 0xa943bc86ff1456 0x5ec40f880b023a 0x27e447d411d806a) (w 0x5ee4148251103a 0xe5c2218a5f15bd 0x20943ee8871018e 0xd443bc86ff103e)) (q (w 0x4c0bd8b051032 0x1cc410880b04a2 0x34ca106c11d0abe 0x271440c87790dfe) (w 0x834410881f104a 0x23ea152c11d04a2 0x157c17a881d15fa 0x20840e382c1015a))) (q (q (w 0x28ac368880b0516 0x5fc039882903fe 0x834152811d04a2 0x1f92039c0350cbe) (w 0x12dc40e411d84ae 0x20920ffc8291276 0x1bfc128881f1a66 0x15c4020420d8ef2)) (q (w 0x84c45242a5903a 0x207c045881c855b 0xd2045c7dd018e 0x1f7201ac0730cba) (w 0x7ac0224073831a 0x1a3c0278539091a 0x1f74063872501ea 0x1d5c0738251103e)))) (q (q (q (w 0x28ac3688a590ef6 0x8743ee404f8516 0x174c2e6879a843b 0x20742478096856b) (w 0x1f7204bc827103e 0xbee45e8035003e 0x207c41282531031 0x2ec3e04253904e)) (q (w 0x1ed406880168177 0x2ff42e581b5093a 0x25a068c825103e 0x123c12989090062) (w 0xbf6412881f104e 0xd4567872701a1 0x2b3c39382fd1036 0x7c3ee8563104e))) (q (q (w 0x207217fc80b006a 0x20a412e89a704ee 0xa2c3ee859f0cb6 0x1e2c3b2882705fe) (w 0x9de01a801f1016 0xa8c26f8a4f1039 0x20a436b864d134e 0x1d9413b87c90cb6)) (q (w 0x202c14588270f16 0x2c9440c427785fe 0xa8e5e18397076a 0x1dc406082ad0479) (w 0x3061288013103a 0x79c0a780711289 0x94440f848f0f92 0x20a43048154829f))))) (q (q (q (q (w 0x3040a782a3047b 0x9442cf881f091e 0x1c3c37f828b104a 0x3063c587650ef2) (w 0x1cdc10981c50cdd 0x157412183930582 0x180440e843708ce 0x182412e89a702aa)) (q (w 0x1d94060865b1052 0x28ac3c5877b0da2 0x202c413828b159e 0xbec3ee85630b3e) (w 0x9dc1288035003e 0x10bc2438abe8183 0x18244d381550db6 0x158c2cf86591052))) (q (q (w 0x2b3c3b7828b006a 0x53e3c587651016 0x206c24786590479 0xbec2b1859f029e) (w 0x1f74413880b0182 0x7e40f8035003e 0x7e00f86610181 0xb02060c1331635)) (q (w 0x7a064c0c9038a 0xc1c002414f8cae 0x30140fc803482ab 0x7c0a7865d0bca) (w 0x26c40268154838b 0x1c841d786f5126e 0x1360a78035038a 0x19ec302810b130d)))) (q (q (q (w 0x5563c587650516 0x82c2d681c59016 0x82c0e241f98ab2 0x5520e2c3b50b6a) (w 0x5562ac820b0b5a 0x16d41cb83d1103d 0x1bfc405881902aa 0x1342ac81c50ef2)) (q (w 0x7c32e814f0bca 0x1340fc85b482ab 0x202a0e2c155075e 0x1e2c3b286050516) (w 0x15640e28b01085e 0x1ca026c155009a 0x22c4144073938a 0x5560ff881e8117))) (q (q (w 0x1f7440f82a51051 0x1ce0a780731036 0x121c25983f302bd 0xacc0298907103e) (w 0x1ca0afc01f006a 0x2f52039c9c5009a 0x1ce0b68073138a 0x5ea0e2c14f02a9)) (q (w 0x5ee40588bd029e 0x1ce0268073038a 0xacc3ee81d31499 0x7c51588b5006a) (w 0x2964393828883a7 0x74e0a7881f03a6 0x32441482471039 0x28ac3c586d10eca)))))) (q (q (q (q (q (w 0x7e6405828b04a2 0xd42b1859f03a6 0x7e40e281d3829e 0xd42b1859f00e6) (w 0x7c32e804d029e 0x1ce3f98004809b 0x57c3ee41ff8012 0xd404988bd0756)) (q (w 0x24e40581ff003e 0x24c40d89c50115 0x22e0ff814f1016 0xfcc1b08be50a85) (w 0x14c48382e7090e 0x246c0ec4093876a 0x1d943ee860500fa 0xbd42ac878b03d2))) (q (q (w 0x24c40d815f8516 0x74c40f880b0516 0x7c32e80350116 0x1bac1bb83e88117) (w 0x22d40b281088127 0x74e3bc86ff1456 0x1d20eccad70009 0x10bc40d8605091a)) (q (w 0x1f7409984d703b2 0x13dc601809303a6 0x112c37f876509be 0x1e2c46187c9090e) (w 0x24ec2a889090ef2 0x207c41488251032 0x202c14585630b3e 0x714045814f006a)))) (q (q (q (w 0x1d600f865d0116 0x944405815f00e5 0x31d2045c00900ea 0x7ac0e580450d62) (w 0x3d434783530696 0x1d5c3ee804f01ce 0x20a440f8251117a 0x1b4452c877b0516)) (q (w 0xbe410240939456 0x2d0c07a868f0b2a 0x1b4414587dd018e 0x7d40cd415f9456) (w 0x2042022c04503e2 0x1234248804513aa 0x1de437f877b0f0a 0x11652c872715ce))) (q (q (w 0x5140cdc457087d 0x4cc02284df09ae 0x5fc02681b90c3e 0xa2c40c881f0026) (w 0x202c0a7882902be 0x7c03a82510116 0x1532022c0350ac6 0x251408a86710b8a)) (q (w 0x1f2416583b70c92 0x32402287d10ba6 0x1b4433e8ae70126 0x296451587270ef6) (w 0x209440c893b0516 0xacc405881f1052 0x53c00f861f0ac6 0x22c01a807504a2))))) (q (q (q (q (w 0x1d2022c01f0cba 0x167c0fc804502f6 0x1d40a780350ac6 0x7e00f865f008a) (w 0xa201ac65706d5 0x208c2dd81d3036e 0x20a441288190fba 0x1d4c3938821103e)) (q (w 0x7c0ff803514b2 0x13610e880a808b 0x7ac49a4045808a 0x28ac36880f50d1e) (w 0x18443ee828b04a2 0x180c4dd86090342 0x1e2c3b2855b0c02 0xd441440758516))) (q (q (w 0x202c3ab80e700ea 0x7c02288231042 0x20cc0b8885c808b 0x1c9c42a886510ce) (w 0x11203aca590ea6 0xe5c1034045917a 0x1b3438a80290c0a 0x20a441288191046)) (q (w 0x1d9452c8727103e 0x22e30189bb0f16 0x217a049c65b0089 0x246434c40e78f42) (w 0x7c15980931052 0x3032022c80b008a 0x1b3436c88b90bd2 0xacc41088251046)))) (q (q (q (w 0x1cf451586c11016 0x7c30189bb0f16 0x22f43ee4045808a 0x172a049c0450002) (w 0x456029848702da 0x31d2049c6570125 0xa40b281090702 0x45440c888f0842)) (q (w 0x29643a98727103e 0x1de437f8a2b116a 0x299440d865f104a 0x208c3ee85bb001e) (w 0x24c0228829104a 0x22f400f8a2b116a 0x6f413d804e8213 0x1f7400780f50c3e))) (q (q (w 0x28ac36882510ac2 0x24c0228829003e 0x1f72027c1091016 0x13c32f80450002) (w 0x2d140074001917a 0x202c41187dd06da 0x172a027c01f0002 0x296439381b500e2)) (q (w 0x206a049c81f104e 0x209c049825301a2 0x13c52c8727008a 0x1e32022c65b0cae) (w 0x24e412879b0812 0x29643a9881f17fa 0x208c0228829009e 0x2072068c001003e))))))) (q (q (q (q (q (q (w 0x137c260842f09aa 0xe5c0858a93134e 0x169c068891701eb 0x20a410a86f70b76) (w 0x29643bd88251046 0x180c4dd878b0eca 0x202c145801f0002 0x66c0b04045808a)) (q (w 0x24e2068c513169e 0x14f4332860b06ea 0x49c5d988cb12ae 0x34440e8129031e) (w 0x1c3c52c8727091e 0xa2c3c587650ef2 0x1f246698b710216 0x26f40a680c9062e))) (q (q (w 0x208c14582150dee 0x28ac368880b104a 0x4c0bf801f0002 0x652084c04504a2) (w 0x162c0d984710d46 0x1c341cd8ae703e6 0x94440c893b17be 0x24c04688250b76)) (q (w 0x1d4c393809300e2 0x5a43bc870f14b2 0x169c07a8827099a 0x53412085bb0636) (w 0xa2c10a86f7137a 0x2094411804f1052 0x1d9452c877b1016 0x430189bb0f16)))) (q (q (q (w 0x60848045003e 0x2022c773103d 0x25840bc404f8cb2 0x202c1458071904e) (w 0x1ea049c01f009e 0x24a03dca2b116a 0x2049c0010cba 0xdfc54640f58cc2)) (q (w 0x20640da83050c4e 0x234c33987470206 0x179c14586091656 0x1c9c04985630002) (w 0x1b4452c877b0ede 0x28ac33e82151796 0x24e02788291016 0x209c04980f5103d))) (q (q (w 0x24e066801f1046 0x654320808f12ad 0xec35185a703ca 0x324469899b0366) (w 0x78405089bd1656 0xa2c30489a709f6 0x29643bd800f0dee 0x1e2c3b286d10d82)) (q (w 0x8545e586031376 0x28ac33e80cd1046 0x13c414880b003e 0x944413881f091e) (w 0x432e80f50126 0x206a00fc7f70003 0x20742b88041094a 0xee40f880b1052))))) (q (q (q (q (w 0x208c41486cd0e29 0x2f52047c825009f 0x26441b5409382da 0x32616181ae8143) (w 0x13602680a1003e 0x7c5ea82c31629 0x28432f804d0142 0x121c488404d9322)) (q (w 0x12050c053035e 0x1bfc07b881b06ae 0x208401d83010ef2 0x1f7440c881f0abe) (w 0xd402681d1104a 0x121c2734035803e 0x24243af80b9015a 0x13440c87dd0fae))) (q (q (w 0x209440f893b0077 0x31d201ac04d006a 0x16ec4df80f701de 0x112c0b280271052) (w 0x1a6c37f89bb154e 0xc143a986031186 0x20843668acf0ef2 0x208c40c88250102)) (q (w 0x3c30f804d1276 0x207c49d803b0fba 0xd4405801f104a 0x37451e400f809a) (w 0xd61338808804f 0x3c06e804d002d 0xe442e94017803e 0x1ed4067865702aa)))) (q (q (q (w 0x242412988c30922 0x7c02688191276 0x209400b881b001e 0x1b0c3cd400f903e) (w 0x206c02688191042 0x197c066401780de 0x197c007403b801e 0x1e6a066c36b00df)) (q (w 0x209c2bd8bfd11da 0x13441288191042 0x197c01d80cd01df 0x7ec3cd400f801e) (w 0xdac5fe8afb019b 0x1de437f8819001e 0xec32a890d0cf2 0x3e0378825009a))) (q (q (w 0xdac0078013002d 0x5c077836a802f 0xee5fe836a802f 0x1bf402680cd1031) (w 0x2bec32a8679121a 0x43fb80170102 0x1200bc8250076 0x43fb819f01aa)) (q (w 0xb4201dc00f0eae 0x20a037c0d317e2 0x110c40e842f0776 0xa5c00280ad01d2) (w 0xd4449880010fee 0x1de4387804d1032 0xb92041c2511042 0x34c0158a0d06ce)))))) (q (q (q (q (q (w 0xae00087f702fe 0x4dc4148c3701a1 0x228440e892b037a 0x2b441180e9042a) (w 0x5fc14b80050106 0xbb440589310026 0xd4400087f70eae 0x1de4387804d1032)) (q (w 0x24c401582511042 0x43fb875705da 0x197c01d8017001e 0x197c5ea402b802e) (w 0x57201dc00f002e 0xa545f380a5008e 0x1fdc176817f059a 0x15400b8001001e))) (q (q (w 0x1561cb8bc6808f 0x5dc592881d0216 0x4c3ee881f0232 0x2b4405804d1032) (w 0x1bf44988005008e 0x1d5c4c487790d36 0xec01580010fee 0x3c00b88250caa)) (q (w 0xaaa015c0170cbe 0xbb406782df0cce 0x79c5108ab3025e 0x197c00087f717fa) (w 0x3e00780170056 0x1ac02840178cc2 0xdac32e800e8057 0x10e2023c8bd0077)))) (q (q (q (w 0x20cc3d2808387fe 0x36415540cd90ce 0x7c40f882700a2 0x15a069c03b008e) (w 0x325a02bc81f0ba6 0x34c00f803b15ba 0x3c32c805681a7 0x206c243802680af)) (q (w 0x195438883050dfa 0x13440c879b07fe 0x207c069803b003e 0x21200fc00f0cc2) (w 0x2acc4108adb025e 0x207c5108bdb019e 0x1e6c026881904a2 0x198400087f717fa))) (q (q (w 0xec00787790dfe 0x5c02b801f008e 0x1f2c47e88388003 0x19740004017905e) (w 0x3e1798001801e 0x9844128c07104d 0x16e41138abb057a 0x2084000855f0562)) (q (w 0x9aa00fca590ea6 0x1cbc3a9830b090e 0x1e6c13085f10522 0x87c40c893b17aa) (w 0x4141a387f300d6 0x209c40f88210af6 0x89c00f88250fba 0x157c0a8401f8002))))) (q (q (q (q (w 0xc1200fc001003e 0xfc41f987110472 0x15ec1cb8349039a 0x1b3427584cb028e) (w 0x209c412881f1042 0x1cfc52c87531046 0x9e1f186550e96 0x242c36e83c10ca1)) (q (w 0xc9c4448513169e 0x9a01dc0010272 0x13d2023c20b003e 0x1f242978029066e) (w 0x20943ee881f1032 0x296439388270fee 0x25f2026ca2b116a 0x1d4275804d072e))) (q (q (w 0x2c7a02bc0010c72 0x22242898b4f0b56 0x409c832712fa 0x7c0238056819f) (w 0xec06740478416 0xee00f80471262 0x9840b981910f35 0x1a5c0de821f02da)) (q (w 0x20943ee881f1042 0x1de441387c91046 0x22d449886550e7e 0x24c402640479456) (w 0xec4948047009b 0x21b201dc001003e 0x198a02bc8611256 0x15443e4403b8076)))) (q (q (q (w 0x34e55d8000819f 0x20a2077c6570075 0x209441188211256 0x3be105801f01de) (w 0x207ac28f0001 0xc7c00040f78642 0x45611180008213 0x208cc22b0001)) (q (w 0x5040004127844e 0x4be09c80008253 0x2099c13f0001 0x4d400041378612) (w 0x4c60988000826b 0x209cc30d0001 0xc4c000413f8622 0x51618780008283))) (q (q (w 0x20a3c3270001 0x3c10d414d862a 0x546007828c829f 0x4b20aec00f0431) (w 0x194000412d801e 0x57e112800080cb 0x20b4c2210001 0xc8c0004171864a)) (q (w 0x5ee4a6800082f3 0x20c7caaf0001 0xa7c00041919772 0x66e0078be2832b) (w 0x20cfcbe90001 0x1e0400041a1858e 0x6de2678000836b 0x20e2cc590001))))))))) (q (q (q (q (q (q (q (q (w 0x3c57941cb98c2 0x7465b48000839b 0x20e9cc7d0001 0xb8c00041d99922) (w 0x7962ec800083c3 0x20f4c00f19bd 0x93c00041eb95a6 0x7e647f800083eb)) (q (w 0x20fdccd90001 0xc0c0004205847e 0x84e62f8000840f 0x210acd150001) (w 0xccc000421995da 0x87645180008437 0x2110c9ab0001 0xac400042239932))) (q (q (w 0x89e19d8000844b 0x2043c0870001 0x225c000422b867a 0x8f637180008473) (w 0x211fc00f0d89 0x5bc0004241868a 0x96012800082df 0x20fec1fd0001)) (q (w 0xd3400042438cfe 0x93e007893e848f 0x207cc0f90001 0x3c4000425d93a2) (w 0x77e0ef800081e3 0x2130c5990001 0xe0c000426792fa 0x2c6058800084d7)))) (q (q (q (w 0x213bc6850001 0x3c11a400182b6 0x3e007812482b7 0x26c04e8a270c09) (w 0x15444194125817a 0x62211ac8690faa 0xa26069827b8216 0x4bc14480210fc9)) (q (w 0x3bc32b81ff01a6 0x156c0fe40218076 0x24c44108829025e 0x195c01088251046) (w 0x19543bd874b0076 0x5a010c01f14b2 0x82c01340179212 0x156c43a813a804f))) (q (q (w 0xa040e2860505d2 0xb7406f842f05a2 0x57c03283bf131a 0x1e2c3b2810517e2) (w 0x4dc3fa82d28077 0x18e403a803b0216 0x219a077c10517e2 0xb742178075177e)) (q (w 0x57c1df898d0076 0xee3c58765020a 0x8d43178d2500ad 0x4bc16e87c9002e) (w 0x1dec077803b026e 0x414105882514b2 0xa0409b826c802f 0x1d6c3d6883d0652))))) (q (q (q (q (w 0x2154429815f0416 0x216441786550e7e 0x209400f8027002e 0x38c18240178042) (w 0xb743ec806b0f72 0x5c413b403b820a 0xc5c01d88e100af 0x1b34302403b8272)) (q (w 0x1e2c3b2898d085e 0x22d40b987dc80eb 0x1d4077c10b1456 0x414001803b0502) (w 0x8400b81ff103e 0x73c0434017803e 0x77c123403b85d6 0x196010801700ca))) (q (q (w 0x15c03580e30d4d 0xec00282dd05b6 0xec1118139044e 0x8400b80650192) (w 0x324058808a80af 0x3bc01d81c50502 0x5c02b8065003e 0x42c29a40578042)) (q (w 0x216a045c14d00eb 0x71403a80b103fa 0x19543bd874b0116 0x20bc42a875b14b2) (w 0x7c41280570fca 0x5c03280c90076 0x7fc40c40178042 0x208c41288270f5a)))) (q (q (q (w 0x208412886550e7e 0x91a00fc01f002e 0xec176822300de 0x5c3ab8931003e) (w 0x1fcc12340178042 0x21843b38836803f 0x25443fd848f0fda 0x1b345b040219036)) (q (w 0x269424383051862 0x1d94217806b104e 0x49c4c680050f16 0xad201dc65902be) (w 0x2d5c2ff405780c6 0x82032ca271012 0x10bc3bc870f0076 0x5c40f801f131a))) (q (q (w 0x5a00fc12702be 0x3bc00f403b8cb2 0x1be1408070803f 0x1d6c13640758cb2) (w 0x15c40f408b90aa 0x34c2fa82bc8163 0x7c00b855f044a 0x34c09480728193)) (q (w 0x3dc0dd40e3803e 0x3e440f80e300ae 0x34c15e8271025e 0x4e202bc017003e) (w 0x7c00b805700ea 0x4bc069401f8192 0x263202bc1271262 0x20a40b68609195a)))))) (q (q (q (q (q (w 0x156c3c586590eca 0x24c406a812f104e 0x15c411882117aa 0x5a00fc017003e) (w 0x75a00fc01f0cba 0x49c10e822b0abe 0x645f882c880af 0x7ac19681b7000a)) (q (w 0xaf402f81c50272 0xbdc11180570252 0x1fcc24f4057824e 0x7c00b865d00eb) (w 0x269c24382c48193 0xa0441389a50116 0x1c9c12382dd00d6 0x19743c5876514b2))) (q (q (w 0x2634217820b0cb2 0x57c1df805702be 0x19dc42d408b80ae 0x87c1a382810eb6) (w 0x19640458827029a 0x15c32e878b0eca 0x196408480b08117 0x7140a681451a12)) (q (w 0x17e045805f04e2 0x10bc41486091175 0x3542ad898d0cb2 0x209c4118bd51042) (w 0x15c32e80c900be 0xb4a02bc01f002e 0x4dc1238bf10032 0x7e00f8057057a)))) (q (q (q (w 0x24c400f803b0161 0x15c0948073025e 0x192c1124017802e 0x9c00fc55f0436) (w 0x51c02340278126 0x7e00f8027027e 0x1d2c105859d1045 0x157c00f81a10caa)) (q (w 0x132013c017032a 0x7c013813f028e 0x309c01a401f8cc6 0x21341708834804f) (w 0x26c40d0403590be 0x11e077801e8077 0xec41687c71099 0x1c3c010855f086a))) (q (q (w 0x94432a873f0ef2 0x5c19f80470026 0x68200fc81f003e 0xba010c03b032a) (w 0x1de437f8a590e4e 0x11e32b801e8077 0x30c20486c703d1 0x5cc526879f0132)) (q (w 0x24ac38a803d02da 0x212442588510ab6 0x28ac45a87fd109a 0x157c12086550e96) (w 0xd64119819a807b 0x10bc3d883a51256 0x1394201848708fe 0x30c41484b70fd2))))) (q (q (q (q (w 0x47c1f18a4d015a 0x227a026c03d0246 0x15e43184b70eb2 0x2024503816d0f31) (w 0x1c9c03c8057009a 0x1632026c03d14b2 0x293465e81210e82 0x21ac25b87e906fa)) (q (w 0x13442f880501ce 0x1cfc1f1861f0246 0xf42af82410caa 0x1340208828809b) (w 0xe74364404d807a 0x1234244829b02a2 0x1a0417787150bfe 0x20144018a271012))) (q (q (w 0x45c21a818d023e 0xf4026881b0312 0x1e2c3b286550e96 0x92201ec55f0482) (w 0xf452c872702da 0x7e023801f002e 0xf60a1801903f1 0x3cc026c96d02b5)) (q (w 0x20e4478855b02ca 0x21ac428886310d2 0x28ac45a855f0482 0x19543a587790dfe) (w 0x24e4359815c80af 0x1c3427989bf0462 0xa40b2892b0b76 0x2134424884b0066)))) (q (q (q (w 0x1c9c51588b5105a 0x1de437f8a590ea6 0x17e68b86528067 0x17c1fe803510c9) (w 0x7342bf880c806b 0x156c11982a10c1e 0x345c4198a570efe 0x90401d84031062)) (q (w 0x1cfc52c877b0abe 0x48c27284b70caa 0x2194079815a80e7 0x48c03980e7106a) (w 0x9042328041023e 0x1d2c51588b50abe 0xdf401a81010caa 0x15c0878033096e))) (q (q (w 0x9c45a87270e96 0x9045158a590caa 0x11c00f855f04ae 0x83440c401f802e) (w 0x7c4108bd502da 0xfbc240401f903e 0x2b41cb84c5085e 0x206c45a88f902ea)) (q (w 0x121c24787830ef6 0x182427286830c86 0x16dc2dc881d1052 0x209c32c855f0b62) (w 0x1f7400b801f024e 0x24c40f801f0cba 0x9c2af8020804f 0x196400f4021802e))))))) (q (q (q (q (q (q (w 0x170c2e08902804f 0x70c142849b092e 0x1c441489110c66 0x1cfc41088230d9a) (w 0x170c0e640358caa 0x70c14285df00f6 0x1b340388829006a 0x195439f88211046)) (q (w 0x9c3ee8827103a 0x19743fb80170042 0x2f5400fc81f003e 0x156c026402182da) (w 0x1d2c431886911e2 0x28ac45a84790caa 0x1de40638492804f 0x208440e88190fba))) (q (q (w 0x8400f82510fee 0x26d40d0401f802e 0x8600b855f04e6 0x2c9201ac075003d) (w 0x33ec0144047873e 0x334420404d9066 0x1e7c041883a80af 0x10cc42b4071905a)) (q (w 0x19c433286eb054e 0x177423c852f12da 0x15c0388819073e 0x29643938a2b116a) (w 0x1c461180a880e3 0x144015800718aa 0x5c413802b17aa 0x7e01a8021003e)))) (q (q (q (w 0x11e40ad83550eed 0x20bc057825112da 0x215442c875b190a 0x7c3f28853108e) (w 0x28ac32a88b50e96 0x7e00b8021006a 0x8632b865d0481 0x296439389cd1051)) (q (w 0x502015c65702da 0xd610583170216 0x1974412802b1039 0x207c00b801f0126) (w 0x20cc69988408057 0x1463bc86ff10ba 0x1ca019c03310a1 0x345c02f8041137e))) (q (q (w 0x29643a984651072 0x9541aa80268083 0x156c02083fd13ea 0x13401986550e96) (w 0x842013ca590e4e 0xcc01388310076 0xd4095402784ae 0x249c02f828114ae)) (q (w 0x1d94023882b0e56 0xcc3bd86ff0e3a 0x1de43c5802700a2 0x209432b825714b2) (w 0x157c010802b002e 0x142c0ad4027803e 0x9a019c39f0ab6 0x205a013c01f0cba))))) (q (q (q (q (w 0x20643ee8351073e 0x9444118821103a 0x1d2c23c8032806b 0x25b432a869b0dfe) (w 0x2154642882f0ef2 0x9c3f28853108e 0x157c010802b006a 0x5e45e801f002e)) (q (w 0x1e3c2b486211175 0x19542ad873f086a 0x214c1a8884710aa 0x1984120401f907a) (w 0x5a010c55f0cb6 0x3ec0a240278cb6 0x84013806f0042 0x9e00b8661002e))) (q (q (w 0x9a015c10b02e5 0x5a013c7dd04f6 0x9bc0c340218042 0x5e40f081bb01fe) (w 0xce0bf810902ae 0x69a01ac16d0305 0x4c01dc8270616 0x5c32a873f0cc2)) (q (w 0x197c010833f004e 0x4a40024017802e 0x2f1c02583be8043 0x1063f9893c804f) (w 0x91a00bc8bd002d 0x49c2b08017177a 0x2062025c0d3008f 0x1f74411881d0662)))) (q (q (q (w 0x4bc4b3404d9052 0x146009810b0326 0xd202fc0ef0095 0x17c02587f303f2) (w 0x18c40198218806b 0xaf41a7803d0022 0x46097813503f2 0x13f4019c0211039)) (q (w 0x90441488270ab2 0x24c40c1865b00d6 0x944023804b0022 0x23bc019401180be) (w 0x42c0fc87c91052 0x1de438e805104a2 0xd40088561177a 0x4602f804b002e))) (q (q (w 0x444bb80630579 0x204023804b00be 0x1040254011802e 0x197c13d811c8067) (w 0x12c01980210cae 0x91410c40218022 0x74033827f0c62 0xce0ed821f00d6)) (q (w 0x12c0fc865f1261 0x4402380330042 0x204008865d002e 0x2aa4008c8bd002e) (w 0x123c08840178416 0x207c40d88270fee 0x208419a87f68043 0x293400781728067)))))) (q (q (q (q (q (w 0x167c41087f7001f 0xd63bc869b0fba 0x6c4411403d8022 0x10641088270fee) (w 0xf441286550e7e 0x196c02240478022 0x15ec16086ab0bf2 0x208441380c7038e)) (q (w 0x23d452c876f0fba 0x1fdc12880110f16 0x502022c047104a 0x71c160828111b6) (w 0x1f744108041018e 0x209432a873f0abe 0x9443fb878b11ea 0x4400b8045008e))) (q (q (w 0x1c1410440178cae 0x2674338825f050a 0x49406180c70242 0x15f42bf8217149a) (w 0x1b340e3892b1142 0x208441488230db2 0x26ec3fb86550e7e 0xd43ee86030ec6)) (q (w 0x5e0088017104a 0xa0419a820b0299 0x23d441081c70582 0x1fdc12880c70f16) (w 0x5e00b87dd0022 0x5a01ac14701a1 0x1a6c00740418cb2 0xb5c15d400f8ef2)))) (q (q (q (w 0x70c0d94045850a 0x85c107855b0cde 0xcd400781250186 0x1d9432a873f149a) (w 0x1e2c47a81c7008a 0x1c0c5ae843a801f 0xe042c487410e8a 0x1f3431482a9088a)) (q (w 0x1dbc0df82b70572 0x11e061860914b2 0x267416c81f30c51 0x11c022825904b6) (w 0x20840078826808b 0x3302007c7dd0022 0xa643be8645079a 0x2282025c0a3047e))) (q (q (w 0x17402581c9001a 0x1de434d8a4d02e6 0x1e2c3b286010ef6 0x1dbc32a873f0b02) (w 0x2d5c401804b94b2 0x1944048a27100e 0x1d9400788010fb6 0x104008803d0f16)) (q (w 0xf621788ba801f 0x3e00b865d001d 0xcd40f8823104d1 0x179c4bb808d1242) (w 0x23d41608285057e 0x71c12880c70f16 0x5c00787f70022 0x53a007c7dd1042))))) (q (q (q (q (w 0x3a00bc03917c2 0x1f743bc869b0056 0x445de82ae8057 0x137c26c881c8073) (w 0x2c94014802f072e 0x2064412865b103e 0x1de437f8a590e4e 0x28ac45a81730216)) (q (w 0x31c40d8039005f 0xac32c8561149a 0x2202020c7f70fba 0x143c0d140518776) (w 0x3314142866c80bb 0xfea02fc26504c6 0xae42f786050866 0x17c0728259049e))) (q (q (w 0x19c439b86b50aba 0x207423c8b5d197a 0x1d9408587b500ba 0x22d405680bd0186) (w 0x62431a87530d82 0x29645158a4d0f16 0x1f742cf85630022 0x209c32c88251032)) (q (w 0x1e1a02fc02b0082 0x1a4c3938b711276 0x209c02f881b14ca 0x17e32b86590fba) (w 0x33e4594840f04f1 0x207c44180d718aa 0x7b43ee801100ee 0xac02983650082)))) (q (q (q (w 0x1fdc3ee823700be 0xf7408c87888083 0xebc0f2800509b2 0x42c25988c50346) (w 0x2b405a81890f6a 0x55202fc237149a 0x207a02fc05f0cbe 0xebc4ed8b1b019e)) (q (w 0x20943da81a30682 0x5cc08588291032 0x293445a80ad016a 0xac02082371456) (w 0x11fc2ae803c80c7 0x18245ae84ad0e6e 0x209c3da881d02aa 0x30c0b9881b1052))) (q (q (w 0x22d405680b5018e 0x158c0318a2b149a 0xac020805f0b3e 0x8c400b403d8fba) (w 0x1b0400bc25904b6 0x26406380c3008e 0x20a40c487d71456 0x167c2b18011104e)) (q (w 0x10401e865d0bce 0x133201ec7dd0056 0x120c1a4875f07fa 0x206c41287b50966) (w 0x2d43bc869b14ca 0x11e40c8a4d015a 0x58c0528319033d 0x54c3e481a502c2)))))))) (q (q (q (q (q (w 0x2384549831709be 0x208c41287b5133e 0x17e414810b104e 0x2d452c877b0ea6) (w 0x1de434d8173149a 0x10402388190022 0x18240224047807a 0x1dbc36888271046)) (q (w 0x2f451586c114b2 0x121c3b640458186 0x158c022882880c7 0x440b9865d0bce) (w 0x1de434d8a65149a 0xf4020802b008e 0xae400b403d8fba 0x27f42ac842f0c0a))) (q (q (w 0x30c0b9881b0072 0x1d9405680bd018e 0x1e2c526869b0d82 0x167c00887791456) (w 0x158401c8236802f 0x1f74015803d002e 0xae1f984ee802f 0x178200bc0170fed)) (q (w 0x1ffc3fd843900b6 0xe65ab88071036 0x1401484df031d 0xa61fe8ae5005a) (w 0x12ec08683731969 0x42c133805d0f92 0x2cf4491800d072e 0x121c23a833912ba)))) (q (q (q (w 0xff4048843d0052 0x206c32b85630022 0x2b9416780b28053 0xb600281dd01be) (w 0x209440c8029103d 0xa600b865704a6 0x230c37f85851039 0x20641fe87790312)) (q (w 0xa64128029103e 0x24243af80ad1549 0xf7201ec3fd14aa 0x464028813f0496) (w 0x2ca020c18f0252 0x11600281dd02de 0x209440f80b91031 0x10402280479036))) (q (q (w 0x11600b80290cc6 0x552028c2eb115d 0xb2014c029008a 0x10632d80410cbe) (w 0x4540c8874d0299 0x6ac11e8af90376 0x42c3b287b5096a 0x18243c580ad016e)) (q (w 0x209c52a818900c2 0x196c00888291032 0x104562865f1036 0x6ea020c029002e) (w 0x5340da81d5022a 0x2022c2cd05a6 0xa0401686010ab2 0x2b40858765008a))))) (q (q (q (q (w 0x1f5c0c486090f16 0x196c0088829104e 0xb600b80290cbe 0x11e42ae88990e71) (w 0x20a4413881d09fa 0xb440d87790d36 0xa432d865f0082 0xa63ee85630b3e)) (q (w 0x209440c803d103d 0x10632d802d8022 0x1ed400a81ab020d 0x121c16a80ed05a2) (w 0x184056888d18ba 0x206441387d70c12 0x1dbc41088251052 0xb432f804114b2))) (q (q (w 0xb60148011002e 0x10a020c65f008e 0xe5c5304043817e 0x624057804280b7) (w 0x209c40d87d70616 0x1de437f88211032 0x4401680410087 0xa63ee80290b3e)) (q (w 0x206440f803d008d 0x197c016c8250022 0x58c18c813e807b 0x137c0a987c90352) (w 0x20a44708a93062e 0x2964085877b005e 0x208c413818900c2 0xb401480111032)))) (w 0x29807a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1135039063265132683),(4,14698537099),(7,126456052301978),(8,46),(9,1761313),(10,126455045496879),(11,12215107616),(15,579425459885309057226846765135),(16,127248593108426458236633119),(17,50033618034741),(18,118209782210694),(19,1053962723690922138),(20,8855364983772825255967),(21,183632469254223),(24,871580820129416288927610495008),(25,126456051392554),(26,9335038907273910132890),(28,511843170911498228874783819827128893358112),(29,108208011521562439939965134),(31,353),(33,5030607098808817659633419493310495),(34,8671010146774672425110),(37,170161290386929942909721605097987768582175),(38,9298212975323011858519),(39,13356577745130109149258),(40,136904701305001),(41,127008090284239),(42,120410885800011),(43,614088989542130356399563874336),(44,1558295504688332826),(45,9298240006267967471691),(47,517290347319413881518372546674930464546840),(49,64985297241889630476427338),(55,1135043461244567731),(63,117661637206154),(66,927820697337643055),(67,136901547188390),(68,56829162284100301369451494536578220087),(71,13356577748428913426506),(74,8892389116448727556303),(75,74961665939292830409801760),(79,47832447049754),(80,76170849999871420150849568),(83,85217990074399),(85,120410886234295),(87,4464575986632948834335),(93,9150269673679834505239),(96,986399382491619485),(105,12215206042),(112,1896135304252424214),(114,3221610538),(116,12618036867212570648598),(117,1121523315909517519),(120,1302641),(122,12282405043),(129,123323420671536547729367072),(130,9150666050926625734753),(132,12685058205),(138,15772000427),(141,76171477202666982470254679),(148,14698111115),(150,10404368996933625331722),(151,14698127515),(152,10671595675),(153,14698143899),(158,1058466323317907595),(159,12617859226),(162,12617924762),(164,68009751608732953795108895),(165,123159195140129),(166,11946770586),(172,126458199138378),(179,1008893737907085345),(180,11611234443),(185,157232310509594),(187,157232243359766),(188,12684992669),(189,10671579270),(192,86871888822305),(193,86871888756769),(194,37783396479484438313132064),(195,86871620321313),(196,2147737626),(197,100948663637102303665315858),(203,62476251402708054973642869016728633416),(206,481941791152234575),(214,1013424829015400495),(215,14698537094),(224,117661637206151),(226,100617327837352),(229,824252201572737178),(232,129208053096587),(233,1040432681274671254),(236,828762948294066311),(241,8634071641874446803142),(243,123155772473377),(247,1040455772025569327),(250,1085496714423672977),(251,100617193595030),(252,10537361542),(253,12684951709),(254,940943845723931660218104897634),(256,14020088512495348850715),(257,527426234951974958342899630214),(258,1135006074090520730),(259,1053940179675463727),(265,120960977551517),(266,129207784521867),(272,120960977617055),(273,986388935117963421),(276,15772434566),(278,826978101976125372004879835154),(279,1053936882281431087),(284,132506923581613),(285,1288079527045750803),(286,100617461899414),(287,1992482575180009390086),(289,120409141010571),(294,129664783923621707680833562),(296,704545),(301,166029410254886),(302,123709756686493),(304,1058447079784145063),(309,129205234016390),(314,66526292402201),(318,113809922727967),(321,9298240006267967594703),(323,62871780463806830141816879),(334,8486326530504804843567),(340,7785300018),(353,136903090692231),(382,871584749913219444982980206624),(386,53332220182560),(405,1035928531555762223),(407,119861197062279),(408,4612167953621134729247),(433,995357646566129743),(451,1058466323519627465),(452,128107534688406),(464,12765556771658379026443),(465,123159194951713),(479,8634062632476034154634),(501,183623744045126),(509,1837530776011939919),(534,56630687948874),(545,47834259308566),(558,12617969311018801094687),(561,73752592536779443454320793),(566,1540279456911474758),(591,1117019166458962054),(602,123709622419609),(609,13651032017341363142683),(610,1558296054712647754),(630,563013732679770189),(638,563016480452206679),(641,123709286916303),(658,7140032177226189398194071995605024),(662,1117015867454496920),(663,12987052816778052313120),(714,30238650351638),(729,856720399398518237010145697818),(744,1085496717980852429),(749,968389382498607239),(752,12987052816778924843040),(753,623994626214584615929455706284),(765,1040455773166428295),(769,416),(786,50033685356566),(791,9298276029016866521177),(795,3579064711052628934688),(823,222652312666118),(824,224851335921670),(836,118211594346631),(837,479159448337096243073358752232683485192224),(838,3350807),(840,3350811),(843,13208413754460539248678),(845,3514655),(846,856757873737670986537629917215),(852,216059672625224),(864,3547439),(869,8523382168583801094294),(870,15705358435),(873,50029926801437),(882,222108463186019),(893,14497276042),(895,3514703),(896,1040449724912812182),(903,3514711),(907,132506587684998),(910,3514715),(914,396364600662482975),(922,1824024375511933004),(926,3449191),(932,136351656902713),(934,203424886317172),(939,123155906756641),(943,5369356358),(946,3449203),(948,66194370657973198062354454),(956,428),(965,420),(967,463920795304517711),(977,3357699280767577350162),(979,53332488683552),(981,7140032177226632345236223594078240),(988,1117015867252736089),(998,68727597629496),(1063,66528238829624),(1086,136351858401432),(1087,9150593986187708997784),(1100,15090724729618744729610),(1108,9150666051479267770566),(1115,74962256293718160435232903),(1117,7785431122),(1119,8892371075658583056529),(1126,544997684231733304),(1127,1040440377856114857),(1132,76169927396920719559032864),(1136,1135043461647253564),(1138,2535553767730561038655995003420678),(1145,3514721),(1147,1058466873409265803),(1159,13892837510),(1160,1135026959375073312),(1176,123155906789409),(1181,131955220553809),(1187,50583642456090),(1195,544988887400505424),(1204,13577920662914648899632),(1211,132501755527201),(1213,1135030266030686301),(1215,129206173802669),(1222,8634062630277010899082),(1225,9298154412583192723617),(1232,14020088509751603503133),(1234,14497276039),(1235,1666400589724663858),(1245,3416427),(1248,1135043459364593742),(1251,74962256293718162583183510),(1278,1040449725517127830),(1281,981902930159788167),(1293,8634058125577939419334),(1300,1058466323519627468),(1301,432),(1311,26297235985448724523532298),(1318,2147737622),(1322,355810211233259542),(1324,413),(1333,225331384385924658206408327174),(1369,824246153520562329),(1378,1058469622188785869),(1387,1040450275608092807),(1397,9335110971468507898056),(1405,131951059410991),(1412,1044962122311327951),(1426,1504264404458922058),(1430,1040455772629557383),(1434,9150666051479267893455),(1446,972895730905047175),(1454,1824007878944710662),(1455,123709890822301),(1461,1693422187489067096),(1480,114363102445643),(1494,203423811911730),(1496,119861197455510),(1502,15503999111),(1507,120410886193306),(1534,1302673),(1560,9298086833846011830353),(1568,824246703410593945),(1577,1974396),(1589,12349530247),(1600,968375087236694151),(1607,87971601793159),(1611,10671497350),(1684,129206509461638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2515420 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2092016c04b1175 0x1974014c7dd0052 0x269c21786ca805f 0x178201ec0450502) (w 0xf440d848f032e 0x2b4085881d0a5e 0x614479876f0eca 0x29643c58a550312)) (q (w 0x209c41486090ef2 0x179c2cf8563103e 0x18a01ec0110cb2 0x2074488839f09ca) (w 0x168412d40419052 0x3400589a107d6 0x1401b8671025a 0x1bfc2fd8041097a))) (q (q (w 0x2b452c877b0ef2 0x1b0452a81890132 0x1a4441488231456 0x226401b83be8017) (w 0x1824005881b009a 0x207c41388290206 0x1de4479869b0ac2 0xbc01e81890216)) (q (w 0x4400b80290cb2 0xaa2005c0290cc2 0x2062006c09b013a 0x1274065400b8016) (w 0x40c16a868d109e 0x1c5c40f800703b2 0x8e402184650cc2 0x342af82b30b3e)))) (q (q (q (w 0x295405688270c12 0x1e3bc88f31032 0x1c41186cd0059 0x20844138c530c12) (w 0x4401480170566 0x1e3ee802f0016 0x34a4130897f027d 0x1ed4176808703a6)) (q (w 0x42c050881b016e 0xb0c5268173015a 0x207c3bc869b0cae 0x4002400b8cbe) (w 0x195c32e800b0abe 0x600b80070586 0x2e07580a1103d 0x72c40e86d30f91))) (q (q (w 0x74c00281690012 0x206c05b87b505da 0x5cc056810b0016 0x1de434d82c3149a) (w 0x130c40e400b80a2 0x42c14e81fd0502 0x1a6c5268173015a 0x1d9452c877b0ef2)) (q (w 0x3630189bb0f16 0x2094005808f0d9a 0x180c4dd82c30022 0x432e88231052) (w 0x632b8017000e 0x27f42ac82811759 0xbf2005c9c7008a 0x1b92014c77911e6))))) (q (q (q (q (w 0x20a440e84fd16ba 0x6bc014865b104e 0x2c0e0881b018a 0x1d9405681730216) (w 0x1de43c58a4d0d36 0x5c2cf85630002 0x8c11f400b800e 0x196c41488e1134e)) (q (w 0x25c06284350246 0xf8c413881b103a 0x1de434d81730132 0x6bc3c58765149a) (w 0x15845968b350566 0x5c00385630016 0xee410a400b8002 0xa62af80050047))) (q (q (w 0x10f41c38aeb0505 0x7042ed8b4d1406 0x13a014c55f0052 0x207c32d8829001a) (w 0x26ec41188250d9a 0xa400881050c06 0x5c00380010016 0x6f416a8c80801b)) (q (w 0x20844128697119a 0x2d3424388271046 0x1cf4014800d0382 0x5c003800b0f16) (w 0xc440d400b8002 0x207c0c2881d012a 0x167c2f388271052 0x198432c877911e6)))) (q (q (q (w 0x209c5b58828801b 0x2c2424385790053 0x342b0865900a6 0x25a016ca590ede) (w 0xf8c40d81af0cc2 0x342b08b2d0ac6 0x2c0008017005a 0x28a4501400d800e)) (q (w 0x157c0118005169a 0x157c01185d100fe 0x2c00b8007001a 0x37c037832a8047) (w 0xb60048659000a 0xb45018661093d 0x4006800b0022 0x8e0118017000e))) (q (q (w 0x8c33081c1093d 0x1c00b800b001a 0x2c92000c7dd0002 0x42c009881f00aa) (w 0x1de437f865f000f 0x412880c70b2a 0x11341fd87a28017 0x19c439b855d0bfe)) (q (w 0x1d9422183530cde 0x10d4312811f0246 0x2c40e85950f16 0x412880c71032) (w 0x158c3fb88250b3e 0x3609780348017 0x2064412800702ed 0x1e3bc86ff0d36)))))) (q (q (q (q (q (w 0x412887f7018e 0x155c0158212802f 0x1ed43e484b50a12 0x20a40bb82750402) (w 0x31c0bf8819104e 0x1dec3bc86ff0d36 0x196c000825114b2 0x1fdc0098017158a)) (q (w 0x8200bc00b0002 0xfdc51f40218026 0x8ec09187a30886 0x20740bb848b086a) (w 0x2064413882501c2 0x1e2c3bc869b018e 0x1fdc00980170047 0x2e005800104a2))) (q (q (w 0x5fc32d800d1261 0x1a006c0010026 0x1fdc06380010cbe 0x17a00bc00104a2) (w 0x209c006817704ea 0x1a6c3fb80c71032 0x29643bd87530ef2 0x5c008800104a2)) (q (w 0x195c02640178016 0x5c000800b04a2 0x1fdc00980170046 0x255a005c00104a2) (w 0x1d0c26f86a907ea 0x10bc218858909ae 0x1174014837905b2 0x207c24787250f9a)))) (q (q (q (w 0x42c32e88270cc2 0x29642ca870f0ede 0x206400688290ef2 0x158c0008251018e) (w 0x198401040178bce 0x2c00b878b0cba 0x1312005c0010fee 0x28fc535818b0792)) (q (w 0x27c3fb401786a6 0x3c085800104a2 0xd8c26c400b8016 0x2c943af839708d2) (w 0x24c440f812f1276 0x1bfc4128819000e 0x2f1a003c2510ef2 0x81414089a7049a))) (q (q (w 0x1e2c3b287790026 0x1d34169402184a2 0x4a400281dd116e 0x5dc056823d0042) (w 0x197c41386090402 0x1de434d81810f92 0x1e2c3b28a590ef6 0x86000800d1052)) (q (w 0x5141a488cf03f5 0x269c1cb828107d6 0x1424413842f0426 0x8432f812f04ba) (w 0x1e2c37f8765000e 0x440c88290ef2 0x1a72003c00b001a 0x24ec116818b0912))))) (q (q (q (q (w 0x86412881904a2 0x19bc39a80c50c49 0x13f42ae84ed0e6e 0x196c41483310c12) (w 0x8440f865f104e 0x207421a823b0742 0x1a6c2b18819104a 0x1de438e870f0dfe)) (q (w 0x1e000800704a2 0x1312010c2ed010d 0xd4c00b88e50896 0x1bfc312844306ee) (w 0x5e21a87790e3a 0x71408a8169077d 0x22fc0fd8223028a 0x19844988757025e))) (q (q (w 0x8f40dd40238026 0x5c41180ad03ea 0x1d5c41488bf0662 0xe8432c85631262) (w 0x206434d823b086a 0x9443bc871d103a 0x1c33089770046 0x10b2003c00b0002)) (q (w 0x206400bc12f00aa 0x94400988211262 0x564562805a8047 0x4c40c865f0076) (w 0x8c3c5873d0abe 0x360038001001a 0xbb40108015020d 0x1e3c41380ad090e)))) (q (q (q (w 0x1d5c40e80af01d2 0x1c3c0bf88211032 0x209a00ac2510ef2 0x197c40e8821015e) (w 0x1c0068251002a 0x206400880010016 0x4c00b8930801b 0x1c410866104a2)) (q (w 0x36000800d1032 0x1d7c1f981490029 0x20641a8800d103a 0x4400580071042) (w 0x6ba003c00104a2 0x2e00380010746 0x40c1806d035d 0xda4454400d800e))) (q (q (w 0x158421f8343000a 0x9742848213076a 0x4009800d0cbe 0x2600580070012) (w 0x2e003827d0001 0x2c09780ab001d 0x1c00080130012 0x40a580068013)) (q (w 0x44c27889468017 0x207441487c9086a 0x432d800904a2 0x3940d683f0801b) (w 0xa040a6820b0b5a 0x1e2c3b285590c0a 0x165408581ef0ac2 0x207421a84430692))))))) (q (q (q (q (q (q (w 0x9443fb80c70022 0x2c00080070012 0x61c1018462802b 0x2b424384190a06) (w 0x110c236814916be 0x1c0bf834906be 0x94421a87790e1e 0xa0446740178002)) (q (w 0x862ac81bb0c0a 0x842bb81d50375 0x5e40848619002e 0x70432f865b04d6) (w 0x10d43c587650026 0x2c0068015103a 0x412880070012 0x118408481608043))) (q (q (w 0x5c5af86170c32 0x197c32d817f06be 0x286a00bc001000e 0x8e45483410822) (w 0x207401181f9002d 0x197c00480210ac2 0x1c0e0800b001a 0x3600a80010026)) (q (w 0x343fb80a7001d 0x8a2007c00104a2 0x5600981c10abe 0x16200bc1e30aad) (w 0x121c312816b1722 0x10640a48349002e 0x9443bc871d02fe 0xa1c1a48148802f)))) (q (q (q (w 0x5c57d896907e6 0x3c0e0881d002a 0x1c009800b0cbe 0x440068a590ea6) (w 0x6004800104a2 0x1f7400086610015 0x5f400c80848003 0xa4c0dc822e800f)) (q (w 0x2092004c20701a6 0x36000800b81e2 0x5ea007c1591031 0x4e09881e700d2) (w 0x56002804901a5 0x3200bc65d0019 0x10bc11040218cb2 0x1e9c38784df0112))) (q (q (w 0x196408d87f70ef2 0x16b406088d88047 0x2b5c3808bbd090e 0x1964019801b01b6) (w 0x34c105801100d2 0x30c431b40298002 0x2ea015c62f1072 0x1d243dc87690f9a)) (q (w 0x1dbc29280390332 0xac3bc8a5911e6 0x206c0018069000e 0x8a015cbc7072e) (w 0x1492011c81b0f72 0x8c0348199007e 0x840158563191e 0x400880291036))))) (q (q (q (q (w 0x5c00680150bce 0xa606d832e8047 0xae40d87b90235 0xac034868b000d) (w 0xa432c881b0006 0x5c011877911e6 0x5400680010022 0x5400180110012)) (q (w 0x25fc4c94007903e 0x3d412183bb11ee 0x3740be8045000a 0x240e880048013) (w 0xffc4d387a88013 0xc143b289c11862 0x121c140878b0552 0x1a244d282d3085e))) (q (q (w 0x196400480690036 0x34000865d01ba 0x88c2924009800e 0x15d440d85ad0b26) (w 0x3c00d801d177a 0xe5c010877911e6 0x4f40028069178e 0x34000865d0012)) (q (w 0x940004009800e 0x1eac5598524801f 0x1de44798c970037 0x197432c800f1036) (w 0x24003800d0002 0x210c0c288448047 0x23cc32c801b1076 0x1a400e8bb10ef2)))) (q (q (q (w 0x179c004802301b2 0x34000865d0b3e 0x9a004c81f000e 0x7dc2f14023804a) (w 0x12ec178887d0712 0x3f432e852d10fe 0x1bec21e80f518d6 0x26341df820702fa)) (q (w 0x84011800301b2 0x1c00680010022 0x7c42c40038012 0x3c0034011905e) (w 0x207c00d881a801f 0x5c5fe877911e6 0xc32c8001001e 0x672007c00d000e))) (q (q (w 0x20ac41d883f12f6 0x1eac00d80571566 0x2ef4008877911e6 0x1a400e8bb10cba) (w 0xc32c800f01b2 0x400380090ac2 0x6144144003801a 0x1e40f8827103a)) (q (w 0x1f4001890f0001 0x1a001c0010006 0x4cc2f3865d0cb2 0x167c000800d0006) (w 0x20742d98822800f 0x1de438e881f1032 0x4cc098810b000e 0xa003c0010006)))))) (q (w 0x403e800102f6 0x59c0024003800e 0x6400a40059882 0x4001817f02fa) (w 0x5fc0be8019000a 0x400980010006 0x198400540038006 0x30002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h71 h73 h95 h96 h97 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2515420 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4044,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1009 82),Z2021,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨(R u71 Z346 71),Z1235,(R Z2220 u123 123),Z3352⟩,⟨Z613,(R Z1471 u61 61),Z2354,Z3688⟩,⟨Z778,(R u34 Z1813 34),Z2655,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4073 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1057,Z2054,Z3085⟩,⟨(R u1 Z424 1),(R u18 Z1306 18),Z2247,Z3472⟩,⟨Z632,Z1533,Z2381,Z3745⟩,⟨Z810,Z1867,Z2710,Z3909⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4119,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1108 82),(R (R (R Z2115 u73 73) u97 97) u121 121),Z3197⟩,⟨Z528,(R Z1367 u59 59),Z2285,Z3543⟩,⟨Z664,(R u98 Z1735 98),(R Z2459 u64 64),Z3793⟩,⟨Z924,(R Z1903 u97 97),Z2761,Z3938⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4156,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1182,(R u98 Z2163 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨(R Z559 u73 73),(R Z1415 u32 32),Z2330,Z3632⟩,⟨Z720,Z1780,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3833⟩,⟨(R Z966 u81 81),Z1955,(R Z2802 u114 114),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4049,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1021,Z2031,(R u57 Z2966 57)⟩,⟨(R u71 Z351 71),Z1247,Z2224,Z3397⟩,⟨Z617,Z1490,Z2359,Z3718⟩,⟨Z784,(R u98 Z1828 98),(R Z2670 u50 50),Z3882⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z4078 u32 32) u96 96),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1065,Z2058,(R (R Z3093 u59 59) u64 64)⟩,⟨(R (R Z509 u66 66) u73 73),(R u82 Z1323 82),Z2254,Z3491⟩,⟨Z638,Z1546,(R u63 Z2392 63),Z3759⟩,⟨Z818,Z1880,(R (R Z2726 u55 55) u61 61),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4127,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u82 Z1119 82),(R u34 Z2125 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z532,(R Z1388 u95 95),(R Z2300 u61 61),Z3561⟩,⟨(R Z670 u73 73),Z1746,(R u128 Z2475 128),Z3803⟩,⟨Z936,(R u34 Z1916 34),Z2773,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4161,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1208 u32 32),Z2179,Z3319⟩,⟨Z573,Z1428,Z2335,Z3639⟩,⟨Z724,Z1791,(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨(R u18 Z971 18),(R (R Z1983 u7 7) u55 55),Z2872,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4059,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,Z2042,(R u57 Z2972 57)⟩,⟨(R Z375 u7 7),(R (R Z1282 u73 73) u81 81),Z2230,Z3449⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),Z2364,Z3724⟩,⟨Z792,(R u98 Z1839 98),Z2679,Z3886⟩⟩,⟨⟨⟨Z185,Z4108,Z185,Z185⟩,(R u18 Z1077 18),(R u57 Z2067 57),(R u128 Z3115 128)⟩,⟨Z516,(R u82 Z1332 82),Z2258,Z3506⟩,⟨Z647,(R u63 Z1568 63),(R u63 Z2399 63),Z3763⟩,⟨(R Z829 u96 96),Z1887,(R (R Z2748 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4132,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,(R u98 Z2145 98),(R Z3228 u125 125)⟩,⟨Z545,(R (R Z1392 u95 95) u123 123),Z2320,Z3579⟩,⟨Z680,Z1763,Z2479,Z3823⟩,⟨Z950,(R u98 Z1932 98),Z2782,Z3952⟩⟩,⟨⟨(R u71 Z335 71),Z1215,(R Z2195 u59 59),Z3327⟩,⟨Z585,(R Z1446 u96 96),Z2339,Z3651⟩,⟨Z747,(R Z1796 u97 97),(R (R Z2641 u119 119) u123 123),Z3859⟩,⟨(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),(R (R Z2884 u55 55) u64 64),(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4067 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1044 u17 17),Z2046,(R (R Z3013 u114 114) u121 121)⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),Z2239,Z3464⟩,⟨Z627,Z1507,Z2374,Z3737⟩,⟨Z804,Z1854,Z2693,Z3901⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4113,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),(R u57 Z2083 57),Z3177⟩,⟨Z521,Z1355,Z2270,Z3538⟩,⟨Z654,(R u63 Z1573 63),Z2448,Z3774⟩,⟨(R u82 Z910 82),Z1894,Z2753,Z3929⟩⟩,⟨⟨⟨Z283,Z4139,Z283,Z283⟩,(R (R Z1154 u7 7) u55 55),(R u98 Z2154 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z555,Z1403,(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨Z713,(R Z1769 u33 33),Z2488,Z3829⟩,⟨Z961,(R u98 Z1943 98),Z2789,Z3960⟩⟩,⟨⟨(R u71 Z342 71),(R Z1230 u96 96),Z2211,Z3335⟩,⟨Z606,Z1455,Z2344,Z3682⟩,⟨Z751,(R u34 Z1802 34),Z2647,Z3868⟩,⟨(R u82 Z998 82),Z2016,(R u57 Z2921 57),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4045,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1010 82),Z2025,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨(R u71 Z347 71),Z1236,(R (R Z2221 u111 111) u123 123),Z3380⟩,⟨Z614,(R Z1473 u61 61),Z2356,Z3697⟩,⟨Z779,(R u34 Z1814 34),Z2656,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4074 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1058,Z2055,Z3086⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),Z2250,Z3473⟩,⟨Z633,Z1534,(R u63 Z2385 63),Z3749⟩,⟨Z812,Z1872,(R (R Z2721 u55 55) u61 61),Z3912⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4122,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1109 82),(R (R (R Z2116 u73 73) u97 97) u121 121),(R (R Z3198 u61 61) u64 64)⟩,⟨Z529,Z1369,Z2294,Z3547⟩,⟨(R Z666 u73 73),(R u98 Z1736 98),(R Z2460 u64 64),Z3794⟩,⟨Z926,(R Z1904 u97 97),Z2762,Z3939⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4157,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1186,Z2166,(R u128 (R Z3316 u96 96) 128)⟩,⟨(R Z560 u73 73),(R Z1420 u32 32),Z2331,Z3633⟩,⟨Z721,Z1781,Z2594,Z3835⟩,⟨(R Z967 u81 81),Z1958,(R Z2804 u114 114),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4050 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2039,(R u57 Z2968 57)⟩,⟨(R u71 Z352 71),(R u57 Z1248 57),Z2226,Z3399⟩,⟨Z618,(R Z1494 u95 95),Z2361,Z3719⟩,⟨Z786,(R u98 Z1829 98),(R Z2671 u50 50),Z3883⟩⟩,⟨⟨⟨Z172,Z4103,Z172,Z172⟩,Z1069,Z2060,(R (R Z3094 u59 59) u64 64)⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1325 82),Z2255,Z3495⟩,⟨Z639,(R Z1548 u96 96),(R u63 Z2394 63),Z3760⟩,⟨Z821,Z1881,Z2736,Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4128,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u82 Z1120 82),(R u34 Z2128 34),(R u128 Z3218 128)⟩,⟨Z536,(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3572⟩,⟨Z671,Z1751,Z2476,Z3806⟩,⟨(R Z940 u17 17),(R u34 Z1917 34),(R Z2776 u50 50),Z3949⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4164,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1211,Z2185,Z3321⟩,⟨Z574,Z1429,Z2336,Z3641⟩,⟨Z725,Z1792,(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨(R u18 Z972 18),(R (R Z1984 u7 7) u55 55),(R (R Z2880 u55 55) u64 64),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,Z2043,Z2977⟩,⟨(R Z377 u7 7),(R (R (R Z1285 u73 73) u81 81) u121 121),Z2231,Z3460⟩,⟨Z622,(R Z1498 u125 125),Z2365,Z3726⟩,⟨Z795,(R u98 Z1841 98),Z2680,Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4109,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1081 18),(R u57 Z2070 57),(R u128 Z3116 128)⟩,⟨Z517,Z1341,Z2259,Z3517⟩,⟨Z648,(R u63 Z1569 63),(R u63 Z2401 63),Z3764⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1888,(R Z2749 u119 119),Z3924⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4135,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1130,(R u98 Z2148 98),(R u63 Z3246 63)⟩,⟨Z546,(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3582⟩,⟨Z681,Z1764,(R u128 Z2480 128),Z3826⟩,⟨Z951,(R u98 Z1936 98),Z2783,Z3955⟩⟩,⟨⟨(R u71 Z336 71),Z1218,(R Z2196 u59 59),Z3328⟩,⟨Z593,Z1447,Z2341,Z3665⟩,⟨(R Z748 u7 7),Z1799,(R (R Z2642 u119 119) u123 123),Z3860⟩,⟨(R u18 Z983 18),Z2011,Z2898,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4068 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1048 u17 17),Z2047,(R (R Z3015 u114 114) u121 121)⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2240,Z3465⟩,⟨Z628,Z1509,Z2375,Z3738⟩,⟨Z805,Z1855,(R Z2697 u114 114),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4114,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),(R Z2086 u33 33),Z3194⟩,⟨Z522,(R Z1363 u59 59),Z2275,Z3539⟩,⟨Z658,(R u34 Z1719 34),Z2450,Z3784⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1898,Z2755,Z3930⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,(R (R Z1155 u7 7) u55 55),(R u98 Z2158 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z556,Z1404,(R Z2327 u125 125),Z3596⟩,⟨Z716,(R Z1770 u33 33),(R u57 Z2499 57),Z3830⟩,⟨Z962,(R u98 Z1944 98),Z2794,Z3964⟩⟩,⟨⟨(R u71 Z343 71),(R Z1232 u96 96),(R (R Z2217 u111 111) u123 123),Z3337⟩,⟨Z607,Z1464,Z2345,Z3683⟩,⟨(R u71 Z752 71),(R u34 Z1803 34),Z2652,Z3873⟩,⟨(R u82 Z999 82),Z2017,(R u57 Z2922 57),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4046,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,(R u82 Z1011 82),Z2026,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨(R u71 Z349 71),(R u57 Z1239 57),(R (R Z2222 u111 111) u123 123),Z3392⟩,⟨Z615,Z1478,Z2357,Z3706⟩,⟨Z781,(R u98 Z1826 98),Z2664,Z3880⟩⟩,⟨⟨⟨Z146,(R (R Z4075 u32 32) u96 96),Z146,Z146⟩,Z1063,Z2056,Z3087⟩,⟨Z497,(R u82 Z1319 82),Z2252,Z3488⟩,⟨Z634,Z1535,(R u63 Z2388 63),Z3756⟩,⟨Z814,(R Z1875 u33 33),(R (R Z2722 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4123,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1113 82),(R u34 Z2119 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z530,Z1370,(R Z2297 u61 61),Z3559⟩,⟨(R Z667 u73 73),(R u98 Z1739 98),(R Z2461 u64 64),Z3799⟩,⟨Z934,(R u34 Z1906 34),Z2767,Z3940⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4158,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1189,Z2170,Z3317⟩,⟨(R Z564 u73 73),Z1423,Z2332,Z3635⟩,⟨Z722,Z1789,Z2598,Z3837⟩,⟨(R Z969 u81 81),(R Z1979 u55 55),(R Z2805 u114 114),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,Z2040,(R u57 Z2969 57)⟩,⟨Z353,(R Z1256 u17 17),Z2228,Z3430⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),Z2362,Z3721⟩,⟨Z788,(R u98 Z1836 98),(R Z2673 u50 50),Z3884⟩⟩,⟨⟨⟨Z175,Z4104,Z175,Z175⟩,(R Z1070 u81 81),Z2063,(R (R Z3096 u59 59) u64 64)⟩,⟨Z512,(R u82 Z1328 82),Z2256,Z3496⟩,⟨Z643,(R Z1552 u96 96),(R u63 Z2396 63),Z3761⟩,⟨(R Z827 u96 96),Z1882,Z2745,Z3918⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4129,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),(R u34 Z2131 34),(R u128 Z3219 128)⟩,⟨Z543,(R (R Z1390 u95 95) u123 123),Z2307,Z3574⟩,⟨Z674,Z1752,(R u128 Z2477 128),Z3813⟩,⟨(R Z941 u17 17),(R u34 Z1922 34),(R Z2778 u50 50),Z3950⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4167,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1212,(R Z2191 u59 59),Z3323⟩,⟨Z575,Z1430,Z2337,Z3642⟩,⟨Z736,(R Z1794 u97 97),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u18 Z973 18),(R u71 Z1988 71),(R (R Z2881 u55 55) u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,Z2044,Z2978⟩,⟨(R Z378 u7 7),(R (R (R Z1286 u73 73) u81 81) u121 121),Z2233,Z3462⟩,⟨Z624,(R (R Z1499 u95 95) u125 125),Z2368,Z3733⟩,⟨(R Z798 u32 32),Z1850,Z2682,Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4110,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1083 18),(R u57 Z2076 57),Z3117⟩,⟨Z518,Z1344,Z2262,Z3524⟩,⟨Z652,(R u63 Z1571 63),(R u63 Z2402 63),Z3765⟩,⟨(R u82 Z906 82),Z1892,(R (R Z2750 u119 119) u125 125),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z275,Z4136,Z275,Z275⟩,(R Z1151 u55 55),(R u98 Z2151 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z547,Z1394,(R Z2324 u111 111),Z3585⟩,⟨Z687,Z1765,(R u128 Z2481 128),Z3827⟩,⟨Z952,(R u98 Z1937 98),Z2787,Z3956⟩⟩,⟨⟨(R u71 Z340 71),Z1224,Z2200,Z3331⟩,⟨Z595,Z1452,Z2342,Z3670⟩,⟨(R Z749 u7 7),(R u34 Z1800 34),(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨(R u18 Z985 18),Z2013,(R u128 Z2900 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4069 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,Z2052,(R (R Z3016 u114 114) u121 121)⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2242,Z3467⟩,⟨Z630,Z1510,Z2376,Z3739⟩,⟨Z807,Z1860,(R Z2699 u114 114),Z3906⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4115,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1103 82),Z2091,Z3195⟩,⟨Z524,(R Z1364 u59 59),Z2276,Z3540⟩,⟨Z659,(R u34 Z1723 34),(R Z2456 u64 64),Z3787⟩,⟨Z917,(R Z1900 u97 97),Z2756,Z3931⟩⟩,⟨⟨⟨Z288,Z4153,Z288,Z288⟩,(R u71 Z1161 71),(R u98 Z2160 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z557,Z1410,(R (R Z2328 u111 111) u125 125),Z3613⟩,⟨Z718,Z1777,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3831⟩,⟨Z963,(R u98 Z1948 98),Z2795,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z344 71),(R Z1233 u96 96),(R Z2218 u111 111),Z3339⟩,⟨Z610,(R Z1469 u61 61),Z2348,Z3684⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1810 34),Z2653,Z3874⟩,⟨(R u82 Z1000 82),Z2019,(R u57 Z2932 57),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R u82 Z1012 82),Z2028,Z2965⟩,⟨(R u71 Z350 71),(R u57 Z1242 57),Z2223,Z3393⟩,⟨Z616,Z1479,Z2358,Z3716⟩,⟨Z782,(R u98 Z1827 98),Z2665,Z3881⟩⟩,⟨⟨⟨Z159,(R (R Z4077 u32 32) u96 96),Z159,Z159⟩,Z1064,Z2057,(R (R Z3092 u59 59) u64 64)⟩,⟨Z498,(R u82 Z1322 82),Z2253,Z3489⟩,⟨Z637,Z1536,(R u63 Z2390 63),Z3758⟩,⟨Z816,(R Z1877 u33 33),(R (R Z2724 u55 55) u61 61),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4124,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u82 Z1115 82),(R u34 Z2122 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z531,Z1381,(R Z2299 u61 61),Z3560⟩,⟨(R Z669 u73 73),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2474,Z3800⟩,⟨Z935,(R u34 Z1910 34),Z2768,Z3945⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4160,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1192,Z2174,Z3318⟩,⟨Z565,Z1424,Z2333,Z3637⟩,⟨Z723,Z1790,Z2604,Z3839⟩,⟨Z970,(R (R Z1982 u7 7) u55 55),Z2859,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,Z2041,(R u57 Z2971 57)⟩,⟨Z373,Z1262,Z2229,Z3445⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),Z2363,Z3722⟩,⟨Z790,(R u98 Z1837 98),Z2678,Z3885⟩⟩,⟨⟨⟨Z184,Z4105,Z184,Z184⟩,(R Z1072 u81 81),Z2064,(R u128 Z3114 128)⟩,⟨Z513,(R u82 Z1331 82),Z2257,Z3500⟩,⟨Z646,(R u63 Z1566 63),(R u63 Z2398 63),Z3762⟩,⟨(R Z828 u96 96),Z1886,(R (R Z2747 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4131,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,(R u34 Z2134 34),Z3222⟩,⟨Z544,(R Z1391 u123 123),Z2309,Z3575⟩,⟨Z675,Z1754,(R u128 Z2478 128),Z3816⟩,⟨Z948,(R u34 Z1924 34),Z2781,Z3951⟩⟩,⟨⟨(R u71 Z334 71),Z1214,(R Z2193 u59 59),Z3325⟩,⟨Z584,(R Z1442 u96 96),Z2338,Z3644⟩,⟨(R Z746 u7 7),(R Z1795 u97 97),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R u18 Z974 18),(R u71 Z1997 71),(R (R Z2883 u55 55) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,Z2045,(R (R Z3012 u114 114) u121 121)⟩,⟨Z405,(R u18 Z1290 18),Z2235,Z3463⟩,⟨Z625,Z1500,Z2370,Z3735⟩,⟨(R Z803 u32 32),Z1852,Z2692,Z3897⟩⟩,⟨⟨⟨Z194,Z4112,Z194,Z194⟩,(R u18 Z1087 18),(R u57 Z2080 57),(R Z3121 u123 123)⟩,⟨Z519,Z1349,Z2267,Z3536⟩,⟨Z653,(R u63 Z1572 63),Z2435,Z3773⟩,⟨(R u82 Z907 82),Z1893,(R (R Z2752 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨Z282,Z4137,Z282,Z282⟩,(R (R Z1153 u7 7) u55 55),(R u98 Z2152 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z548,Z1398,(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨Z703,(R Z1768 u33 33),(R Z2483 u111 111),Z3828⟩,⟨Z960,(R u98 Z1942 98),Z2788,Z3959⟩⟩,⟨⟨(R u71 Z341 71),Z1227,Z2205,Z3333⟩,⟨Z600,Z1453,Z2343,Z3680⟩,⟨(R Z750 u7 7),(R u34 Z1801 34),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u82 Z997 82),Z2014,(R Z2908 u119 119),(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R (R Z4070 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,Z2053,Z3071⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),Z2243,Z3470⟩,⟨Z631,Z1532,Z2380,Z3741⟩,⟨Z808,Z1866,Z2700,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4118,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u82 Z1107 82),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3196⟩,⟨Z525,(R Z1366 u59 59),Z2283,Z3542⟩,⟨Z660,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2458 u64 64),Z3789⟩,⟨Z922,(R Z1901 u97 97),Z2757,Z3934⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4154,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z558,Z1414,Z2329,Z3620⟩,⟨Z719,Z1778,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3832⟩,⟨(R Z964 u81 81),(R u98 Z1950 98),(R Z2800 u114 114),Z3969⟩⟩,⟨⟨(R u71 Z345 71),(R Z1234 u96 96),(R (R Z2219 u111 111) u123 123),Z3341⟩,⟨Z612,(R Z1470 u61 61),Z2351,Z3686⟩,⟨Z777,(R u34 Z1811 34),Z2654,Z3875⟩,⟨(R u82 Z1007 82),Z2020,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
