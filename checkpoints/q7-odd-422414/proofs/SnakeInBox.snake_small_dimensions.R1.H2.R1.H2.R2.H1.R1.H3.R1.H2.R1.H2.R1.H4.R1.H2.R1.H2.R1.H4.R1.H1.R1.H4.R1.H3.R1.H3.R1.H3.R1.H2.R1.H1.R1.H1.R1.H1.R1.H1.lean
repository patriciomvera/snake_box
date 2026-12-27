import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3506547) (lf 141838208024582) (lf 141838208024582)) (lf 88521357631641) (lf 14027399367) (lf 1630362445917274154)) (node (node (lf 43433863553039) (lf 119857371365406) (lf 43433863553039) (lf 43433863553039)) (lf 10994736874783114616842) (lf 62127843434573) (lf 68727597867061)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 48934106488855) (lf 3326221)) (node (lf 87421711769739) (lf 846779546229620890) (lf 6376054815) (lf 3162443))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (lf 1482925) (lf 12175328519691929477130) (lf 68727060930605)) (node (node (lf 113811198697611) (lf 128655075131446) (lf 113811198697611) (lf 113811198697611)) (lf 7315365933) (lf 132506252353743) (lf 13872528070710125199416)) (node (lf 118207768879251) (lf 12148170901) (lf 53332287348809) (lf 3293473)) (node (lf 8043618172539944263818) (lf 1135011022429913260) (lf 1859683) (lf 3490135))) (node (node (node (lf 900812294652502150) (lf 131951059927056) (lf 900812294652502150) (lf 900812294652502150)) (lf 819750800968704134) (lf 5436448843) (lf 1135039063399170220)) (node (node (lf 114908697043081) (lf 1785946) (lf 114908697043081) (lf 114908697043081)) (lf 1360113478899417102) (lf 5839167571) (lf 14020102025498824900668)) (node (lf 7896026205551422750854) (lf 1396146124410372118) (lf 12765570287955625001034) (lf 3506479)) (node (lf 846764701413228692) (lf 1630279) (lf 127558852821190) (lf 3162467))) (node (node (node (lf 11476885643) (lf 86871887822876) (lf 11476885643) (lf 11476885643)) (lf 12416589993) (lf 44535523106831) (lf 132506722107568)) (node (node (lf 5570453523) (lf 123159932829786) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 1744981) (lf 8657969249)) (node (lf 828750302635262088) (lf 136901614297257) (lf 68725987057749) (lf 3506491)) (node (lf 10671579279) (lf 127008023109831) (lf 132506789404873) (lf 3457387)))) (node (node (node (node (lf 9799024774) (lf 3309941) (lf 9799024774) (lf 9799024774)) (lf 123705863954585) (lf 14027399305) (lf 129207851638955)) (node (node (lf 25840603750407) (lf 131951999451166) (lf 25840603750407) (lf 25840603750407)) (lf 129205167038635) (lf 53331750412305) (lf 136905641074869)) (node (lf 47830836387863) (lf 837769598330101906) (lf 12617996333166656798742) (lf 3277079)) (node (lf 102814874558603) (lf 33539064438813) (lf 53332555800609) (lf 3440975))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (lf 56628003282983) (lf 129207314784459) (lf 13429788193594314162220)) (node (node (lf 6420178585566483398790) (lf 1523770) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12685025453) (lf 123709085556881) (lf 16712106216)) (node (lf 100615582834823) (lf 16443187381) (lf 48934106505241) (lf 3260709)) (node (lf 33537319477275) (lf 1499311) (lf 1917155) (lf 3440987))) (node (node (node (lf 1812062219) (lf 100065759117336) (lf 1812062219) (lf 1812062219)) (lf 1384489) (lf 7315529805) (lf 13577380161132188991536)) (node (node (lf 7674638247921714299016) (lf 1966192) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524477583) (lf 50033618214931) (lf 139104597409980)) (node (lf 48932092846103) (lf 828762948696850582) (lf 120410684874907) (lf 3408183)) (node (lf 1302559) (lf 56630687948871) (lf 127008761233574) (lf 3408231))) (node (node (node (lf 15944059559947) (lf 113260167282716) (lf 15944059559947) (lf 15944059559947)) (lf 15637881001) (lf 12322848423588720590862) (lf 6644457523)) (node (node (lf 14161207443) (lf 136354072559706) (lf 14161207443) (lf 14161207443)) (lf 132503030833297) (lf 6241853525) (lf 3227907)) (node (lf 32437539397651) (lf 833265998702641304) (lf 68725987057693) (lf 3309885)) (node (lf 18144022470673) (lf 963883583378350214) (lf 136905372803273) (lf 3309933)))) (node (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (lf 123705863938193) (lf 50033081294923) (lf 129207784521898)) (node (node (lf 81605370651179753903570950) (lf 1425454) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1053937981860438154) (lf 62128917192777) (lf 138554908508340)) (node (lf 47832446984211) (lf 3825639475) (lf 118211594469526) (lf 3359007)) (node (lf 120407194820755) (lf 103916399665309) (lf 106390194929471084095537184) (lf 3162451))) (node (node (node (lf 13745036271623) (lf 100065222246416) (lf 13745036271623) (lf 13745036271623)) (lf 56628003266567) (lf 120410416439435) (lf 139104127639757)) (node (node (lf 44533509529617) (lf 123157785346106) (lf 44533509529617) (lf 44533509529617)) (lf 15906349229) (lf 132505178546321) (lf 16712007864)) (node (lf 118209782145171) (lf 9002857885867424759956) (lf 66526426865689) (lf 3211559)) (node (lf 51131384602653) (lf 630857) (lf 57731273252903) (lf 3244381))) (node (node (node (lf 5033385995) (lf 117657945423896) (lf 5033385995) (lf 5033385995)) (lf 7046766631) (lf 15906480331) (lf 132507057856721)) (node (node (lf 1204243) (lf 128656685744206) (lf 1204243) (lf 1204243)) (lf 792729753094504590) (lf 120410953392339) (lf 139104597409980)) (node (lf 101715631349911) (lf 66524279136281) (lf 14698496154) (lf 3522871)) (node (lf 17044242358287) (lf 12027664488512367419398) (lf 62129454243881) (lf 3539303))) (node (node (node (lf 95117487743115) (lf 128653330300956) (lf 95117487743115) (lf 95117487743115)) (lf 32438747504683) (lf 113813078204559) (lf 203416228479026)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1080961228892078224) (lf 7852433429) (lf 3350935)) (node (lf 50029859659795) (lf 33539064487963) (lf 6510338139) (lf 3195205)) (node (lf 53328528793617) (lf 5436416071) (lf 1080992019110232232) (lf 3457393)))) (node (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (lf 368681) (lf 50033081278475) (lf 62129722712109)) (node (node (lf 113809185431687) (lf 117659958689846) (lf 113809185431687) (lf 113809185431687)) (lf 4094009387) (lf 114912858316945) (lf 66528305946681)) (node (lf 47832446984199) (lf 7852204085) (lf 118211594469526) (lf 3490079)) (node (lf 120409073868947) (lf 139100906021021) (lf 15101198496) (lf 3359063))) (node (node (node (lf 110511187435657) (lf 119856431841296) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 981897982156300426) (lf 139104396091565)) (node (node (lf 97316511015053) (lf 136351925076026) (lf 97316511015053) (lf 97316511015053)) (lf 26941189349391) (lf 8855378520966094717072) (lf 68727329366077)) (node (lf 6715326495144419672198) (lf 30239992635415) (lf 66526426767385) (lf 3309867)) (node (lf 86322065875085) (lf 1679561) (lf 1612345298024710182) (lf 3440993))) (node (node (node (lf 13624254603) (lf 128653061865496) (lf 13624254603) (lf 13624254603)) (lf 11879653543) (lf 15906480269) (lf 132506990739664)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 62125695688721) (lf 119861130461395) (lf 8658067569)) (node (lf 720660063086346376) (lf 11511308765289616048152) (lf 53332555817037) (lf 3359035)) (node (lf 10551960965571011592206) (lf 127007486189767) (lf 13282160193960348811304) (lf 3342697))) (node (node (node (lf 112710479126669) (lf 102265185058846) (lf 112710479126669) (lf 112710479126669)) (lf 58827831894059) (lf 114363102445710) (lf 8121131061)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 134154714497172) (lf 3514795)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 6376087639) (lf 3342661)) (node (lf 53328528744465) (lf 7047094345) (lf 59930565173323) (lf 3359091))))) (node (node (node (node (node (lf 1138823) (lf 3539315) (lf 1138823) (lf 1138823)) (lf 88521357631633) (lf 15638012103) (lf 1630361895557480490)) (node (node (lf 25840603750411) (lf 123155906297886) (lf 25840603750411) (lf 25840603750411)) (lf 10994736881380184383498) (lf 53331750412361) (lf 13724936103172250435636)) (node (node (lf 17044108140563) (lf 136355548954736) (lf 17044108140563) (lf 17044108140563)) (lf 3959840787) (lf 12617996333166656897094) (lf 3211535)) (node (lf 120407194837147) (lf 1548349) (lf 6375989279) (lf 3342667))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (lf 12081004712) (lf 120410416455883) (lf 68726792233005)) (node (node (lf 113810124955783) (lf 131953610063926) (lf 113810124955783) (lf 113810124955783)) (lf 11879686315) (lf 123709085573265) (lf 13872528070710125068344)) (node (lf 87421443301511) (lf 16443154611) (lf 66526963769431) (lf 3178789)) (node (lf 8043618171440365453450) (lf 1532087) (lf 7181492323) (lf 3539287))) (node (node (node (lf 900812294652559497) (lf 136349106503696) (lf 900812294652559497) (lf 900812294652559497)) (lf 1035923583082487942) (lf 6241755211) (lf 1974385)) (node (node (lf 114910844690577) (lf 1835104) (lf 114910844690577) (lf 114910844690577)) (lf 1360113478899384334) (lf 6107603027) (lf 14020102025498824769596)) (node (lf 1253401) (lf 12416639143) (lf 12765570287955625000986) (lf 3522863)) (node (lf 846764701413228684) (lf 47834058006599) (lf 127558852821158) (lf 3228003))) (node (node (node (lf 13624369291) (lf 100066027552796) (lf 13624369291) (lf 13624369291)) (lf 11879653513) (lf 43435743043599) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 5973385299) (lf 3162371)) (node (lf 1269787) (lf 136901614297241) (lf 53332555767837) (lf 3522875)) (node (lf 720663361889681550) (lf 118211393151111) (lf 132506789404841) (lf 3506539)))) (node (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (lf 123705863954577) (lf 15638012041) (lf 129758144512202)) (node (node (lf 43432789794823) (lf 136350046027806) (lf 43432789794823) (lf 43432789794823)) (lf 129204361715851) (lf 62127843434513) (lf 139104664330421)) (node (lf 47832447000599) (lf 100067639189650) (lf 12617996332616565440534) (lf 3522841)) (node (lf 120407060603019) (lf 68723570860077) (lf 53332555735073) (lf 3457359))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (lf 56628540153895) (lf 120410282221707) (lf 139104396091627)) (node (node (lf 1187857) (lf 113262180548666) (lf 1187857) (lf 1187857)) (lf 11879686285) (lf 132505178579089) (lf 136905574121656)) (node (lf 118207768879239) (lf 12685058197) (lf 66526426882073) (lf 3309861)) (node (lf 51129505521691) (lf 1499295) (lf 1892455) (lf 3490139))) (node (node (node (lf 2885804043) (lf 102264782405656) (lf 2885804043) (lf 2885804043)) (lf 3288670247) (lf 5436448781) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850316) (lf 2031736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745452199) (lf 5839151123) (lf 16980541628)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 14698561738) (lf 3424567)) (node (lf 18144022454295) (lf 47834057990151) (lf 1908841) (lf 3424615))) (node (node (node (lf 42333143965709) (lf 119857237147676) (lf 42333143965709) (lf 42333143965709)) (lf 15637749897) (lf 12322848423038629232654) (lf 203417436569682)) (node (node (lf 12013756563) (lf 138553095848026) (lf 12013756563) (lf 12013756563)) (lf 132503030800529) (lf 7852466261) (lf 3260675)) (node (lf 32437539397643) (lf 1116994424628740264) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 53328528793629) (lf 1035941177416278150) (lf 136905372803241) (lf 3342701)))) (node (node (node (node (lf 4764852231) (lf 3539321) (lf 4764852231) (lf 4764852231)) (lf 123705863905425) (lf 58829174317131) (lf 1941613)) (node (node (lf 87420906365067) (lf 102266795671606) (lf 87420906365067) (lf 87420906365067)) (lf 1053944578930204810) (lf 62128917192721) (lf 2039929)) (node (lf 30238650327047) (lf 4094074931) (lf 14430126230) (lf 3408159)) (node (lf 102815008776331) (lf 139100906021045) (lf 106390194929471084095471648) (lf 3277139))) (node (node (node (lf 9740205152083657170950) (lf 102264245534736) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 56628540137479) (lf 129206509461643) (lf 139104127639725)) (node (node (lf 82209907429036952849072140) (lf 126456320278586) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906218125) (lf 132506252353681) (lf 136905574121656)) (node (lf 118208171532423) (lf 1499191) (lf 66526963769417) (lf 3309863)) (node (lf 85837127663781805736280084) (lf 696393) (lf 1612345848116297798) (lf 3318163))) (node (node (node (lf 5033517067) (lf 119856968712216) (lf 5033517067) (lf 5033517067)) (lf 3825606697) (lf 13758980237) (lf 132507057856689)) (node (node (lf 1543675923) (lf 138552290541646) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 118211795902611) (lf 1056863)) (node (lf 101715094462601) (lf 66524279119897) (lf 120410617757850) (lf 3211577)) (node (lf 10551960966121102983190) (lf 12027736546106405347334) (lf 66527500755017) (lf 3178857))) (node (node (node (lf 112709673787531) (lf 131951865233436) (lf 112709673787531) (lf 112709673787531)) (lf 58827026571307) (lf 114363102478534) (lf 2007157)) (node (node (lf 86321931657363) (lf 136354475212896) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 16443416787) (lf 3416479)) (node (lf 32437673615371) (lf 33539064422427) (lf 6510338135) (lf 3227973)) (node (lf 18143888220177) (lf 5973286983) (lf 1117020816129196200) (lf 3482023)))) (node (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (lf 160532187676712) (lf 58829174300683) (lf 68726792478797)) (node (node (lf 113810124972175) (lf 119858981978166) (lf 113810124972175) (lf 113810124972175)) (lf 7315234859) (lf 123709085573321) (lf 70926621024345)) (node (lf 84023517546404981246148614) (lf 7852236853) (lf 53332287348821) (lf 3522847)) (node (lf 120409073868939) (lf 139100905971869) (lf 1843360) (lf 3408215))) (node (node (node (lf 110512261177481) (lf 123154966773776) (lf 110512261177481) (lf 110512261177481)) (lf 127005875314855) (lf 1053955576194228362) (lf 132507057627309)) (node (node (lf 88520417992841) (lf 138550948364346) (lf 88520417992841) (lf 88520417992841)) (lf 26941189316623) (lf 8855446076609772716176) (lf 68727329235005)) (node (lf 7896026205551489900690) (lf 1396146674501828646) (lf 1794139) (lf 3359023)) (node (lf 103914386186389) (lf 1745097) (lf 128108608643271) (lf 3490145))) (node (node (node (lf 10403045515) (lf 131951596797976) (lf 10403045515) (lf 10403045515)) (lf 12416524455) (lf 1062963875027697804) (lf 132506990739632)) (node (node (lf 5570224147) (lf 131955757547606) (lf 5570224147) (lf 5570224147)) (lf 11215841098488869093392) (lf 117661972979858) (lf 8658067553)) (node (lf 828750302635278484) (lf 101717107974297) (lf 68725987057755) (lf 3391803)) (node (lf 10805829787) (lf 113812943986823) (lf 13282196222757367775272) (lf 3359083))) (node (node (node (lf 1171471) (lf 1294366) (lf 1171471) (lf 1171471)) (lf 58827026554891) (lf 113813011087502) (lf 8389566549)) (node (node (lf 117110136348821) (lf 138553901154406) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 1761367) (lf 3547567)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 6376087631) (lf 3162439)) (node (lf 10625473221738958618640) (lf 5436416009) (lf 59930564976683) (lf 3391859))))) (node (node (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (lf 123705863954589) (lf 13490512009) (lf 130307900334283)) (node (node (lf 43432789794827) (lf 126454441230366) (lf 43432789794827) (lf 43432789794827)) (lf 129204361732267) (lf 62127843434569) (lf 139104933028053)) (node (node (lf 17044108140551) (lf 138555109113976) (lf 17044108140551) (lf 17044108140551)) (lf 11289668611578937106450) (lf 103366625961301253300994070) (lf 3490065)) (node (lf 102814874558611) (lf 33539064504349) (lf 1843297) (lf 3359055))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 129206509478091) (lf 13429734148749316948012)) (node (node (lf 113811198697607) (lf 136351656640566) (lf 113811198697607) (lf 113811198697607)) (lf 12684992683) (lf 132505178595473) (lf 13872528070709319761976)) (node (lf 100615985504407) (lf 12685090997) (lf 53332287348761) (lf 3195173)) (node (lf 8043618172539877081226) (lf 1532079) (lf 194620672491619) (lf 3359067))) (node (node (node (lf 1138699) (lf 138548129792016) (lf 1138699) (lf 1138699)) (lf 1035927981128999046) (lf 7315497035) (lf 62129722695729)) (node (node (lf 6493974569610265067656) (lf 1884262) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360112928808026126) (lf 5704933395) (lf 14020102025498287898684)) (node (lf 31338296188951) (lf 12416639127) (lf 12765570287955624935450) (lf 3244337)) (node (lf 846763051944411276) (lf 56630151028807) (lf 1044962122311188646) (lf 3309923))) (node (node (node (lf 13624500363) (lf 102265050841116) (lf 13624500363) (lf 13624500363)) (lf 15637815465) (lf 12322848423588720623686) (lf 7852548147)) (node (node (lf 14161191059) (lf 128657491050586) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 6241820755) (lf 3187075)) (node (lf 32437673631771) (lf 136901614280857) (lf 68725987057741) (lf 3178813)) (node (lf 1318945) (lf 127007486173319) (lf 136904835915977) (lf 3178861)))) (node (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (lf 88521223381137) (lf 1044949476249747592) (lf 129758144512170)) (node (node (lf 43433863536647) (lf 138549069316126) (lf 43433863536647) (lf 43433863536647)) (lf 837765199746654346) (lf 62128917192781) (lf 138555110105268)) (node (lf 30238650327059) (lf 102266662445202) (lf 118211661586583) (lf 3244315)) (node (lf 120409073885339) (lf 68723570860061) (lf 53332287299617) (lf 3490127))) (node (node (node (lf 13356032135) (lf 83572547584016) (lf 13356032135) (lf 13356032135)) (lf 30239724199943) (lf 129206375243915) (lf 132507057873101)) (node (node (lf 44532435656719) (lf 117660227125306) (lf 44532435656719) (lf 44532435656719)) (lf 15906250925) (lf 132506252353737) (lf 16712106168)) (node (lf 118209782161559) (lf 16443220149) (lf 66526963769429) (lf 3326245)) (node (lf 51129237069837) (lf 1433759) (lf 57731273482311) (lf 3539291))) (node (node (node (lf 5033287691) (lf 1245208) (lf 5033287691) (lf 5033287691)) (lf 3825541159) (lf 7315628109) (lf 13577380161132188794928)) (node (node (lf 7674638256168252850312) (lf 2064508) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11745452175) (lf 6107586579) (lf 16980476092)) (node (lf 84628054252200188107210760) (lf 66524279136309) (lf 120410617757850) (lf 3473719)) (node (lf 18144022454287) (lf 56630151012359) (lf 66528037642343) (lf 3457383))) (node (node (node (lf 9887797121271134789642) (lf 123155772080156) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8560118009301034123400) (lf 114912858300615) (lf 203417436569650)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 797232803100295312) (lf 7852499029) (lf 3293443)) (node (lf 50031738724379) (lf 1531963) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 18144022437905) (lf 1035945575462789254) (lf 132506789159081) (lf 3285391)))) (node (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (lf 725166411895472272) (lf 58829979623499) (lf 68727060930667)) (node (node (lf 113809185431691) (lf 1490998) (lf 113809185431691) (lf 113809185431691)) (lf 1417261) (lf 123709085573325) (lf 70926621122649)) (node (lf 47830836371463) (lf 7852171315) (lf 118211594469526) (lf 3440927)) (node (lf 120407194820747) (lf 103916399599773) (lf 106390194929471083827036192) (lf 3293523))) (node (node (node (lf 84122371432583) (lf 1179664) (lf 84122371432583) (lf 84122371432583)) (lf 10847144907794660253702) (lf 129207314768011) (lf 130307900154029)) (node (node (lf 82209907429036952849072136) (lf 128655343566906) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 2072701)) (node (lf 118209782210711) (lf 31339772796951) (lf 53332287234073) (lf 3326247)) (node (lf 85837127663781805736280076) (lf 696397) (lf 1612345848116297766) (lf 3375457))) (node (node (node (lf 9597722763) (lf 123155503644696) (lf 9597722763) (lf 9597722763)) (lf 7046832169) (lf 15906513101) (lf 132507057660081)) (node (node (lf 1812111379) (lf 119861129461846) (lf 1812111379) (lf 1812111379)) (lf 62125695688749) (lf 120410819158163) (lf 25636634718)) (node (lf 101715631349897) (lf 66524279021593) (lf 120410617757850) (lf 3277113)) (node (lf 10551960966121102983182) (lf 12027736550504451858438) (lf 66527500754985) (lf 3211625))) (node (node (node (lf 95118293049483) (lf 138548935098396) (lf 95118293049483) (lf 95118293049483)) (lf 58827831877675) (lf 936862535504150670) (lf 8389599349)) (node (node (lf 117108257235091) (lf 138553498501216) (lf 117108257235091) (lf 117108257235091)) (lf 32439284441139) (lf 14295916693) (lf 3449251)) (node (lf 50029859659787) (lf 32439015923739) (lf 6510338127) (lf 3260741)) (node (lf 53328528777241) (lf 7047028807) (lf 1117024664621220008) (lf 3506545)))) (node (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 1417385) (lf 12175256455500821782538) (lf 68726792478765)) (node (node (lf 113811198713999) (lf 123157516910646) (lf 113811198713999) (lf 113811198713999)) (lf 4094042157) (lf 132505178595529) (lf 66527500640313)) (node (lf 87421443301523) (lf 12416622771) (lf 66526426882133) (lf 3211553)) (node (lf 6862900449933387776138) (lf 139100905906333) (lf 15101198496) (lf 3424599))) (node (node (node (lf 756688309946753158) (lf 126453501706256) (lf 756688309946753158) (lf 756688309946753158)) (lf 127005338427527) (lf 1053962173263995018) (lf 1080994218401956012)) (node (node (lf 114908697059465) (lf 1687630) (lf 114908697059465) (lf 114908697059465)) (lf 25841409253391) (lf 1728595) (lf 68726792364093)) (node (lf 7896026202252887867526) (lf 1396146674501828630) (lf 51133398278171) (lf 3408175)) (node (lf 6936696433977169445004) (lf 1745101) (lf 128108608413863) (lf 3514795))) (node (node (node (lf 11476787339) (lf 136349643374616) (lf 11476787339) (lf 11476787339)) (lf 11342766217) (lf 1695823) (lf 1085497268139327664)) (node (node (lf 3422773267) (lf 136353804124246) (lf 3422773267) (lf 3422773267)) (lf 11216124826914660876304) (lf 119860996235410) (lf 8658034801)) (node (lf 828746454143238280) (lf 136901614297269) (lf 53332555816989) (lf 3440955)) (node (lf 10805829783) (lf 127008023060679) (lf 13282196226605859799080) (lf 3391851))) (node (node (node (lf 25840603766799) (lf 113260301500446) (lf 25840603766799) (lf 25840603766799)) (lf 58827831861259) (lf 1712209) (lf 8389566517)) (node (node (lf 954862087250813074) (lf 131957099724906) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284424723) (lf 48934106587207) (lf 3383707)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 6376087583) (lf 3211591)) (node (lf 10625756950164884619280) (lf 7047159881) (lf 1630362445917470794) (lf 3424627))))) (node (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (lf 88521357598865) (lf 15638077641) (lf 130307900137643)) (node (node (lf 43433863536651) (lf 128653464518686) (lf 43433863536651) (lf 43433863536651)) (lf 102815948431499) (lf 62128917192783) (lf 139104933028021)) (node (lf 30238650343447) (lf 102816485367955) (lf 12617996333166656897046) (lf 3522833)) (node (lf 120407060603027) (lf 68723570860085) (lf 53332555800657) (lf 3408207))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (lf 30239724216359) (lf 113813212455051) (lf 13429788191944845393964)) (node (node (lf 113811198828687) (lf 138550679928886) (lf 113811198828687) (lf 113811198828687)) (lf 15906218155) (lf 132506252353741) (lf 136905641238713)) (node (lf 118208171548823) (lf 12416622741) (lf 66526426882121) (lf 3227941)) (node (lf 1286173) (lf 1532063) (lf 1884387) (lf 3391835))) (node (node (node (lf 1006739467) (lf 86871619387416) (lf 1006739467) (lf 1006739467)) (lf 1035927981531652230) (lf 6241787981) (lf 13577380161132188991568)) (node (node (lf 7674566190327676371080) (lf 1917034) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702699) (lf 6107619411) (lf 16980541676)) (node (lf 48929945346057) (lf 12282290327) (lf 12765570287405265141786) (lf 3277107)) (node (lf 846764701413179532) (lf 56630687899719) (lf 127558852591782) (lf 3342691))) (node (node (node (lf 7453250302387237781643) (lf 1277980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416524425) (lf 12322848423588720623630) (lf 7852417075)) (node (node (lf 10403111059) (lf 131956025983066) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 7852433491) (lf 3195139)) (node (lf 50029859676187) (lf 136901614182553) (lf 53332555702301) (lf 3244349)) (node (lf 18144022470681) (lf 127008023044231) (lf 136904835915945) (lf 3244397)))) (node (node (node (node (lf 1543626759) (lf 3424633) (lf 1543626759) (lf 1543626759)) (lf 123705863938201) (lf 1663051) (lf 129758144315562)) (node (node (lf 43433863667727) (lf 100067235512366) (lf 43433863667727) (lf 43433863667727)) (lf 1053944579064430763) (lf 53331750395921) (lf 136355885252788)) (node (lf 47830836371475) (lf 1482805) (lf 14430126278) (lf 3490077)) (node (lf 102815008776339) (lf 11658900734476825231388) (lf 106390194929471084095537232) (lf 3539279))) (node (node (node (lf 7305658333200028598407) (lf 86871082516496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540203047) (lf 129207314800843) (lf 132507057873069)) (node (node (lf 44533509398543) (lf 119859250413626) (lf 44533509398543) (lf 44533509398543)) (lf 12684992653) (lf 123709085524113) (lf 136905574121656)) (node (lf 118208171532435) (lf 16443154581) (lf 53332287332377) (lf 3162407)) (node (lf 51131384569883) (lf 102266796621982) (lf 57731273482279) (lf 3178845))) (node (node (node (lf 2885902347) (lf 113259898847256) (lf 2885902347) (lf 2885902347)) (lf 2751782921) (lf 14027432139) (lf 13577380161131920359472)) (node (node (lf 7674638256168252833928) (lf 126457662455886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 12470404365078758055954) (lf 139104597409980)) (node (lf 84122774184073) (lf 66524279136297) (lf 14698561690) (lf 3506487)) (node (lf 18144022421519) (lf 56630687883271) (lf 62129454243913) (lf 3506535))) (node (node (node (lf 86321394720907) (lf 126454307012636) (lf 86321394720907) (lf 86321394720907)) (lf 1400875) (lf 114912858300559) (lf 203417436438578)) (node (node (lf 14161436819) (lf 128657893703776) (lf 14161436819) (lf 14161436819)) (lf 1080961229026328744) (lf 6241820693) (lf 3326211)) (node (lf 32437673615379) (lf 33539064487979) (lf 105181121531399715324264476) (lf 3178821)) (node (lf 53328528793625) (lf 1646665) (lf 136904835670185) (lf 3375473)))) (node (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 1008894837821505680) (lf 58829979639883) (lf 62129722712141)) (node (node (lf 87420906365063) (lf 113261912113206) (lf 87420906365063) (lf 87420906365063)) (lf 3288703019) (lf 132505178595533) (lf 66528306077785)) (node (lf 47832447049751) (lf 4094107701) (lf 14430027926) (lf 3473695)) (node (lf 120409073901723) (lf 139100906021037) (lf 1843408) (lf 3342675))) (node (node (node (lf 92919001391241) (lf 113259361976336) (lf 92919001391241) (lf 92919001391241)) (lf 10847144912192706764806) (lf 1053962173398221003) (lf 139104396091597)) (node (node (lf 79724190736521) (lf 131953878499386) (lf 79724190736521) (lf 79724190736521)) (lf 1433647) (lf 8265082710607389065360) (lf 68727329366109)) (node (lf 118209782145159) (lf 31339772698647) (lf 66526963769369) (lf 3244331)) (node (lf 103914654638235) (lf 178126521466952) (lf 1612345848116068390) (lf 3408225))) (node (node (node (lf 10403029131) (lf 126454038577176) (lf 10403029131) (lf 10403029131)) (lf 7046897705) (lf 14027432077) (lf 132506789224625)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 120410953375891) (lf 8658067577)) (node (lf 6789122479188201341064) (lf 11511025036863824265240) (lf 53332555817045) (lf 3309881)) (node (lf 10551960966121102950414) (lf 118211393167559) (lf 66528037642281) (lf 3309929))) (node (node (node (lf 95118293082253) (lf 100066161770526) (lf 95118293082253) (lf 95118293082253)) (lf 32438747488267) (lf 114363102478478) (lf 8121131093)) (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 16443416725) (lf 3482023)) (node (lf 50031738740763) (lf 1414163272303001642) (lf 6510338079) (lf 3293509)) (node (lf 53328528777233) (lf 5973352521) (lf 1925227) (lf 3539313)))) (node (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (lf 1482921) (lf 12175328513094859710474) (lf 68727060930637)) (node (node (lf 113810124955787) (lf 126456051843126) (lf 113810124955787) (lf 113810124955787)) (lf 7315267629) (lf 114912858284177) (lf 13872528070710125199448)) (node (lf 100615582834835) (lf 12685058227) (lf 48934106603545) (lf 3277089)) (node (lf 8043618172539944263826) (lf 851282596235411612) (lf 15101198496) (lf 3473751))) (node (node (node (lf 900812294115631238) (lf 128652524994576) (lf 900812294115631238) (lf 900812294115631238)) (lf 127005875298439) (lf 1053962173398212746) (lf 1135037413930401964)) (node (node (lf 97316510998665) (lf 1753174) (lf 97316510998665) (lf 97316510998665)) (lf 1360113478899417126) (lf 50033618231379) (lf 14020102025498824900700)) (node (lf 7896026205551489900678) (lf 1396146674501730326) (lf 51133398212635) (lf 3457327)) (node (lf 720662262378037388) (lf 14228750536) (lf 127008828350631) (lf 3539297))) (node (node (node (lf 13624270987) (lf 138548666662936) (lf 13624270987) (lf 13624270987)) (lf 15637749927) (lf 44535523139599) (lf 132506990543024)) (node (node (lf 5570256915) (lf 138552827412566) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 119861130453138) (lf 8658034785)) (node (lf 828750302635278472) (lf 101717107875993) (lf 68725718605853) (lf 3473723)) (node (lf 10671579287) (lf 118210990497927) (lf 136905372803303) (lf 3441003))) (node (node (node (lf 43432789811215) (lf 117658348077086) (lf 43432789811215) (lf 43432789811215)) (lf 10994520702001000833034) (lf 53331750412365) (lf 68727597867093)) (node (node (lf 954862087519248530) (lf 136355146301546) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959873587) (lf 48934106587159) (lf 3211529)) (node (lf 87421711769747) (lf 12685107371) (lf 6376054863) (lf 3342663)) (node (lf 10625756950164750401552) (lf 5973286921) (lf 1630362445917470762) (lf 3473779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e41a82d91121 0x2426243857508c9 0x242e23d840108ed 0xb02486c9070c9d) (w 0x2084388490f80fa 0x24460bb81d28e23 0x274489c49908ed 0x203e408880e922b)) (q (w 0x1ee248bc1771161 0x173434f47b99022 0x1c4638887b49233 0x207c36a491b83ae) (w 0x20843da491d8dfa 0x2486410881e923f 0x249636a89238f6a 0x20843ac49278b2a))) (q (q (w 0x2224249882e8eb3 0x24ae37b87cc9253 0x2484406492d8b72 0x152a497c6d51243) (w 0x97c2fa4931885e 0x24d601184789267 0xf8c1df84270011 0x20843f7493787ae)) (q (w 0xefa49dc81f1273 0x1c6a49ec499093e 0x9bc306493f8df6 0x1dcc40587e69283) (w 0x1c12313c3b70c4e 0x1fd63fa87058f7a 0x1b524a1c22f057d 0x1bec41549459052)))) (q (q (q (w 0x11e238dc71b0daa 0x7e42ca49478782 0x4ac28b49498926 0x25360bb81d49297) (w 0xb02486c5cd1219 0x128c23c494f84f2 0x1a041c386c092a3 0x125c1df49538dae)) (q (w 0x75a4aac40107d6 0xc224abc1ef020e 0x83c4614309863a 0x25663158658863b) (w 0xedc3d8880b0ee5 0x18ac305456b8ad6 0x23341cc88a892b7 0x206c40e87b692bb))) (q (q (w 0x257e250859e8f6f 0x1eea4b0c6fd1031 0x1fcc3c547bb8f7a 0x1e363de878c8f17) (w 0x1bd43a547418e82 0x1d2e0c580088deb 0x20843d24963830e 0x1d6a4b2c7b50f4b)) (q (w 0x259e389875b903a 0x1cb41db86f10ef1 0x25ae1f0847292d3 0x22f2412c8250da9) (w 0x108c2a8496d8862 0x25c637b873e92df 0x22fa4b9c34b067d 0x67a4bac8c30ae6))))) (q (q (q (q (w 0xefa0cfc1a1000e 0x25de45e81a1892a 0x25e643d8581117d 0x6444bdc1950011) (w 0x25fe408879c92fb 0x260e28489818e2a 0x1c523ccc8210f31 0x1fcc41349858dea)) (q (w 0xb0c39fc6d50e7e 0x1d0e37d8742930f 0xd024c4c97f0f11 0x148c452498b85fe) (w 0x1ed24c6c89d1132 0x207440d498f8f32 0x1be637c87189323 0x86c3a988170e49))) (q (q (w 0x264e3b783b68e33 0x1bc610d86f10e59 0x1cb637987fb0cdd 0x10c42a849958f36) (w 0x2666074854e932f 0x144a4cdc50d08f5 0x27c004499d89ae 0xde24d0c8bd133f)) (q (w 0x20843c249a385fe 0x208640e87a68f0b 0x1b5c46549a58f36 0xefc2538596934f) (w 0x1ac44d4c6850bd2 0xf5c23c49ab8d5a 0x26be36e88ca935b 0x11a44d8c78b0e2d)))) (q (q (q (w 0x26d631b865e9367 0x26de46186df1195 0x11e4239805f0151 0x26ee40887889373) (w 0x152a4dec98908d1 0x131c46049bf8862 0x270e2e685b69383 0x22fc45e89bd0a11)) (q (w 0x27162d18886937b 0x144a4e3c5a311dd 0x97c33049c989a6 0x101c2f949cb84b2) (w 0x21ba4e6c65f0cb6 0x273e459888502ca 0x75a414c7bd1051 0x1bdc3f849d18e36))) (q (q (w 0x23d42af88e08fe3 0xac4307486d90da 0xef425d49d3854a 0xf9423c49d58776) (w 0x276613c837a93af 0x20443fe49db871a 0x10f23aec75d13bb 0x24e43ed49df889e)) (q (w 0x24e6309865a8fb7 0x198432d84550c7d 0x874110836a93c3 0x278e33a86c286d7) (w 0xefa176c26105d9 0x20743a449e589a2 0x25843fc47498ff6 0x2586134840c8ff3)))))) (q (q (q (q (q (w 0x18024f3c80d0d49 0x223edc64d0fb6 0x11e24f4c133025e 0x205437149eb88fa) (w 0x86c000872313db 0x27c6139827b13df 0x222a4f9c5370d45 0x20743fd49f58cea)) (q (w 0x27e613c82c493ef 0x1f263fd881d0f91 0x23fdc9f51119 0xfb2371c6e50dc6) (w 0xac23c46e58802 0x27ee33a866e93eb 0x1b9623d86e508ed 0x1cf24fec5a30c05))) (q (q (w 0xbfc19e49ff903a 0x280e0cb854e9403 0x22502c49d077d 0x1bec3b14a0781ce) (w 0x1d8e1a889f28df7 0x20624f9c22f0b71 0x1bdc3a64a098eb2 0x18403186108def)) (q (w 0x282e217847a8e9b 0x283602e805f0c21 0x283e24982d90c9d 0x1b1a508c62b0c19) (w 0xe0c3654a138ce6 0x1b1a50bc673142b 0x184c5094a198c56 0x6642a74a138cd6)))) (q (q (q (w 0x1f863f987e09437 0xcb436347f38ebe 0x1bdc3e64a1d8d9a 0x18043f9837a8def) (w 0x1fce40e87dc8f9b 0x11e250fc4f309b5 0x195431e4a21893a 0x1ff440887de9447)) (q (w 0x289633585fd0ffb 0x1f72513c6fb06ed 0x27fe30182c113fe 0x1e023c8c8150f21) (w 0x12842cb4781902a 0x28ae21785549453 0x2242516c6850d95 0x25ea517c979014e))) (q (q (w 0x25ee2a5855101da 0x10bc518c979005a 0x15e4460857f117a 0x28c4bd4a33917e) (w 0x25e42178a3308f6 0x15e4460857f117a 0x25ec4bc4a33917e 0x28d645f85791182)) (q (w 0x232c51bc5cb0d51 0x11ea51cc90d0c9e 0x22f44bc8a350146 0x230251ac8bf0afe) (w 0x28d445f85791462 0x28d61a888ca9463 0x2314342890d1195 0x168446685c10d8e))))) (q (q (q (q (w 0x180c30986150b96 0x1fbc3ee864d0c9e 0x1cec39e86fd0de6 0xefc4648907057e) (w 0x126c25184a104f2 0x11e4454889108fa 0x1b4c01683a7075a 0x231c4bc8975044a)) (q (w 0x28c4211840f1466 0x15fc45e85791182 0xf642e046f3917e 0x108c26a85a9077e) (w 0x97c2a784310012 0xeac1d68241048e 0x28cc4bc86f312fa 0x23042bf88bd1462))) (q (q (w 0x27fa379c8bf0af2 0x170446485a1120e 0x22a412f89cb04f2 0xeac1d382470482) (w 0x26c517846f08e2 0x1bcc03d80a70146 0x22fc2bf88bd12f2 0x28c42078a33118e)) (q (w 0x1cf64ce80088de7 0x21ec2be88c10862 0x15f421888c08fbb 0x4d4098887b0012) (w 0x24341d587dc921b 0xeac43d47dd8de6 0x22f44e5c583121b 0x145a3eec7dd13ff)))) (q (q (q (w 0x11b428b4a2f87ae 0xb428b4a318b2e 0x1bcc3ee8a338052 0xb4012847b0fbb) (w 0x185432649ff93fe 0x204640887ca9477 0x25da51ec3e108f5 0x11da4bbc8bd0936)) (q (w 0x25dc2a88a3f80b6 0x22f426b84d10012 0x290e1eb83be9483 0x26fc00481310a25) (w 0x15f446188c11482 0x22f41d5887b0aee 0x1bcc3ee89ff1396 0x272e1c688668fbb))) (q (q (w 0xf844ffc3ad048d 0x1bcc3ee850f148b 0x152c460857d10f6 0xa40168510948f) (w 0x291e3798a471493 0x21ec524897d0aa9 0x29c23b4a499182 0x9401684749497)) (q (w 0x160c2bd8a48949b 0x291e3798a47117a 0x268645e80a31341 0x26845198a4508f5) (w 0x15ec2be88bd10f6 0x1bcc26884d31182 0x21ea522ca470fba 0x91c4608a4b0afa))))))) (q (q (q (q (q (q (w 0x25dc4b58a4d1482 0x291c3ee86f3117a 0x25ec43d4a41948a 0x29042bd88c10b06) (w 0x11ea519c6f31466 0x135c4d088bd005a 0x23042bb887b0aea 0x291c51988c30ae2)) (q (w 0x230443d897b0de6 0x28cc46185710aee 0x29062cb88c29467 0x91c1d6887b0aee) (w 0x1f7437983e108da 0xefa522c02d1466 0x135c26880090856 0xeb412383dd0a26))) (q (q (w 0x14342a74a47805a 0x21ec460897d148e 0x291445e85830af6 0xb451987dd0de6) (w 0x291e26b850e948b 0x1702524ca450de6 0x134c1df84250b52 0x27a4120851904be)) (q (w 0x15f445e887b014e 0x1f7452488c10af6 0x28cc02f8009148a 0x27a451740a78de6) (w 0x14ec2be843910f6 0x292e1dc8a330de6 0x29c5258a471181 0x17c0048a450de6)))) (q (q (q (w 0xb3c12340a79466 0x1442053c7dd014e 0x230c23c897709a6 0x23042bd8571117a) (w 0x291437989e91492 0x2302123c009014e 0x91c43d857d1492 0x25dc23c42478012)) (q (w 0x160c46182cf917a 0x291e0538a450aee 0x27fc2e084070b2d 0xeec523887b0b52) (w 0x15d44618a450fba 0x28cc2bd88c1086a 0x15c44614a47848e 0x11e4218849b1182))) (q (q (w 0x29145198a47117a 0x2302053c247014e 0x25b62b8857512da 0x902178c22105e1) (w 0x16a42e0825f075a 0x23042be887b13fe 0x29143ee84330862 0x143a3eeca33048e)) (q (w 0x230421583bf09a2 0x29c52286f30af6 0x22f2053ca33048e 0x1bca053c0a70fba) (w 0x29c0148a450a2e 0x233430a87da814f 0x241c31e839f0d9a 0x10c464821d043e))))) (q (q (q (q (w 0xbc23e849b0942 0x9e405386d308f2 0x10e45488c71122 0x196432f82650be5) (w 0x16740ed8978814f 0x144c4ba42478a26 0x166a123c46d048e 0x25d44bc86f383b6)) (q (w 0x113c21e85490a32 0x146445f47db80c6 0x23040d1857901da 0x25d43ed85968347) (w 0x18c0d185490a32 0x10f42a482468347 0x1672123c0630876 0x67c2b888c303b6))) (q (q (w 0x1f6e22784231182 0x1f6c45e85751481 0x68e0d18247089e 0x10a445e857b1181) (w 0x144c45f4247884a 0x10e42bf85490fb7 0x230a3eec063117a 0x15e42b888bf1462)) (q (w 0x1f7421789ff9182 0xeb443d4247848e 0x68e12381a28fbb 0x25e4518c3e30a31) (w 0x28ce2a4818312c6 0x21ec520c2050b39 0x15c42be844f1186 0x22f2522c8c1087a)))) (q (q (q (w 0x60c519887b0b06 0x28ce1238063148a 0x10fc2c1819710f5 0x2221fc063117a) (w 0x65c0cc89791462 0x21ea518c0630a92 0x28c4460857d074e 0x91c51981a3087e)) (q (w 0x113c20083be8347 0x1344123c5970a2e 0x230c46088bf0a26 0x10fe2ba857b0afe) (w 0x134426b89370a2d 0x24de21f88bd0a26 0x25dc02184d50011 0x153c218840f08da))) (q (q (w 0x8141058209085e 0x25d40f183a7075a 0x25e421f88bd0846 0x25d42cb81a3126e) (w 0x10fc45e89ff126e 0x10c23785968087 0x21ec26b89a08347 0x14642b885771182)) (q (w 0x11c40d189751186 0x22fa021c04308ba 0x10fc45e41a38a2e 0x184446340438086) (w 0x11be0ed8550887f 0x2682238c2791151 0x11cc23d897709aa 0x25e42bf854b117a)))))) (q (q (q (q (q (w 0x24de0218517117e 0x22f443d89a108f5 0x14642ba857709ae 0x10c49b89751186) (w 0x134c4bb8472926f 0x15c4461847b1342 0x22f40218579117e 0x23042be887b0af6)) (q (w 0x15e445f8519126e 0x1a4249bc9371182 0x27fe35486b10652 0x22a2518c0ed0a25) (w 0x1b4c51c4a33874e 0x9e421f46d3920e 0x1bf439d82bf04de 0x241c44a87ef045e))) (q (q (w 0xeac36988a91122 0x13cc2d383a7075a 0x10c1f08513118a 0x128c49b897708fa) (w 0x165c45e84a11192 0x230437985508da7 0x1b4c45f85790dfb 0x15ec37e46d38086)) (q (w 0x144a369c0430da6 0x160c460897709a2 0x1b4c43d89790afa 0xf8c4bd46d38b2e) (w 0x2304021857710f6 0x230c2ba88bd0ae2 0x10e3698975126e 0x27a44b6809f1335)))) (q (q (q (w 0x15d445e857710f6 0x6542aa80431186 0x15dc43d89e912da 0x231a369c0431186) (w 0x1cee46286fd8b46 0x39c004802b0a1d 0x25b6021854f126f 0x25b42a780630a95)) (q (w 0x22f44bb847492db 0x65402d887b0b06 0x284c2fe497b80c6 0x284e0ee859a9337) (w 0x22f42c18a3990f6 0x1b4c4bd85510862 0x25b426880430a1a 0x8c2c182ce92f7))) (q (q (w 0x25ec4f4800910f6 0x25b428680e909a2 0xcfa167c0430da6 0x19cc35446d38dee) (w 0x1ab413485f08def 0x15f451c496d8d52 0x23042b888c30086 0x99435842cf859e)) (q (w 0x28e61d6889092f7 0x25d22aac4350aa9 0x10c16789791426 0x68624d81a08087) (w 0x11ca167c9710581 0x27b43b749758942 0x27ba3b7c3b70002 0xefa4bcc2f505fa))))) (q (q (q (q (w 0x25a410d49ed895a 0xee01d83be92d3 0x1652522c6db1199 0x18c23d4a478926) (w 0x292e21485509493 0x1ab2526c42f08e5 0x20c2134c6a904d2 0x74a447c88f00fa)) (q (w 0x169a527c5810212 0x20743894a518b7e 0x1b5449086a294a7 0x164252ac6751243) (w 0x20844114a57924a 0x156c36a854114b3 0x1dba52dc5710db6 0x171a52ec4110832))) (q (q (w 0x1b1a52fc4070802 0x18c21d4a618562 0x75a531c54f0a96 0x12e2532c33d130a) (w 0xeec2cb859b0422 0xdd43384a67877a 0x19cc34f4a698c06 0x18542fe4a6b8b96)) (q (w 0x84202804094db 0x29c62ef866094df 0x29ce284898f0b29 0x1dba3d3ca530f4d) (w 0x27b225fc4c9097e 0x1c442ca49ed894e 0x294e0b281d28e23 0x293c08485251305)))) (q (q (q (w 0xefc268843894eb 0x29e61f0851894ef 0xfa51fc063147d 0x1dac3c14a7b84ce) (w 0x107e000841f0dde 0x109453ec6310c15 0x173c248864694ff 0x2a0e4c2833c9503)) (q (w 0x1e763ce87b90b21 0x191a388c71103a5 0x260c0e947b9890e 0x170a542c1171307) (w 0x1652543c23b0bc6 0x9641214a898906 0x1b5441487a09517 0x1b52546c5091053))) (q (q (w 0x156c52b4a8f9046 0x206c40e88229523 0x207635f881b8daa 0x1b023bcc779076d) (w 0x27c23d48239032 0x2a5632886a89527 0x207e40f891f0b1d 0x2a323d0c7bd0f41)) (q (w 0x1bec415491f822e 0x2a5e36a837d151b 0x20ac3a8c76d0ea1 0xd4454cc6d5067a) (w 0xac2894a9b8216 0x11f42394a9d8a1e 0x9c2394a9f8782 0x8c23d4aa188ee)))))))) (q (q (q (q (q (q (q (w 0x2a961c683789547 0x143a553c7510681 0xfb2554ca9d07d6 0x2462555c4731542) (w 0x45c0e9492f925e 0x2abe22a8596955b 0x16ca49dc93b0da9 0x96c3584ab18b9a)) (q (w 0xeda559c5e70b86 0xb41f447738ee6 0x172255ac5c10b86 0x24cc2e44ab787ca) (w 0x177c35449338b82 0x2aee0bb837c9573 0x151255ec4290a95 0x1ddc1db4abf82ee))) (q (q (w 0x2b062be86d48eef 0x1772313c29f0c4d 0x2b0e2d985b904a2 0x1eaa40fc81f0da9) (w 0x2a3436a47ab8f7a 0x2b162e585b2951b 0x10e2563c1170679 0x2b26306860b00ca)) (q (w 0x1f2a546ca8d06f1 0x248c2c947cb9376 0x150a491c55b1582 0x11924ddc6d514b2) (w 0xf244844a598792 0x2b2e152828c9583 0x1962566c3e10a1d 0x1fc0ea4acf8bbe)))) (q (q (q (w 0x1fc4d981d495a3 0x246636e89189367 0x27224abc57712ad 0x1b7c3b14ad38242) (w 0x24462be89108ec7 0x291a4a4c6e11291 0x15cc5394a478dc2 0x2a462b88a9094e7)) (q (w 0x1c4253ac57714e9 0x160c4d947118aee 0x248e2bb89229367 0x24dec0431379) (w 0x1bbc00046ed8dda 0x1b9e37380008ddf 0x2374c6e90001 0x1c8c10d40018dd6))) (q (q (w 0x1c8e392821a8dd7 0x86a392c7270435 0x1cac10d47278e52 0x1ca63b883b68437) (w 0x1b521dbc775076d 0x209c36a472b9056 0x1c3e3de870e8dab 0x1c2a383c76d0e0d)) (q (w 0x20543e0470b8eda 0x1dc640a877a8edb 0x1b9a397c8150e5d 0x205c39146e7902e) (w 0x1ca640b87288e47 0x1ba23bac80b0f85 0x202c39246e99016 0x1dce40587728e4b))))) (q (q (q (q (w 0x1c9a000c7ed0001 0x1fb41db47278fda 0x1c863d98720876f 0x1bb23bdc7b30f29) (w 0x1ecc3bb46ed8f66 0x1c063b587008eef 0x1bba39ac76b0e69 0x115451146ef8ed6)) (q (w 0x1e562c08aac8ed7 0x29d23d9c6db1521 0x160448f47bd83de 0x1f0e36d89228f83) (w 0x29623f6c3c108e5 0x17cc330480b882e 0x205631f82ad043a 0x5b45524817814e))) (q (q (w 0x20ae00f8242904f 0x247e2e985d512d1 0x1e52491c93b0c99 0x26c40ea4a2382ce) (w 0x10f253ac46b14b3 0x2a4623c847300be 0x196433082ad0c7d 0x1b2c158863c8c7f)) (q (w 0x2ab60ed854e954b 0x2b5608a810f0ddd 0xf0c3b74ad783ae 0x1bbc3e34ad98796) (w 0x2b76108859c95b7 0x119a56fc10103c5 0x296603f848b14b2 0x248a527c167149d)))) (q (q (q (w 0x4b428949238c2a 0x2b8e25e854e95c3 0x1be40e94ae582c6 0x7a44d94ae7928a) (w 0x19ac4ee878895d3 0x2bb640d86c295d7 0x1afa3e7c7ab0f9d 0x26442a0866b0bf2)) (q (w 0xc1f6847895df 0x2bc6555843d00be 0x1b0c41386670a85 0x2bd633386c295e7) (w 0x190257bc4f30d95 0x2be63058611054e 0x141a57dc1010a2d 0xf0c52e4afd8216))) (q (q (w 0x19cc3354aff8796 0x1ddc3eb4b018b42 0x2c164fb866a9607 0x1fa2583c62b1591) (w 0x1fa615086250eee 0x154256dcadb0b49 0x24dc2894197832e 0x28fc5508008926f)) (q (w 0x1c6c5684b098a92 0x2c2e50985168e37 0x25a2586c12b0011 0x191a587c6210c3e) (w 0xc941114b119276 0x1bbc3bf83d29627 0x2a9655286c6962b 0x58c2a74b178d0a)))))) (q (q (q (q (q (w 0x2c6e0b185509633 0x152a58ec6850d8d 0x2be258fc4bd081e 0x177c55a4b21885e) (w 0x2c9625e85129647 0x2bca593c6730d59 0x1b32579c55f02da 0xcb43474b29865a)) (q (w 0x2cb64ee87a89657 0x2cae3638b2b0d99 0x176240fc487103d 0x168c2fe4b2f84ae) (w 0x2cce377877e9663 0x19c259ac1270a25 0x1bc43f54b378b42 0xbac17482228fd7))) (q (q (w 0x193c12986a09673 0x185435f4b3b8bae 0x143c07484dc967b 0x2d061ee8b3f8a2e) (w 0x2d0e1ee85e10b81 0x2d025a2c08b0ddd 0x16843364b418776 0x2d260808512968f)) (q (w 0x17025a5c5a50cd9 0x100432c4b4d87ba 0x101c32d4b4f8806 0xf9c4a54b518cbe) (w 0x2d56096851696a7 0x2d5e315863714c5 0x2d66223844308c9 0x1194026800f0ddd)))) (q (q (q (w 0x13cc5954b5b88d2 0xaa432d4b5d8d8e 0x1a7c59786a296bf 0x2d863158b2a965f) (w 0x15b25b1c39b0445 0x16925b2c7730f62 0x10a43054b678f8a 0x135c3a54b698c5a)) (q (w 0x10825b5c54b0aa2 0x2db62348465009a 0x22229c453018d 0x11343134b6f89ae) (w 0x189e2e686470c9e 0x17f25b8c3c10a2d 0x1f625b9c44d0886 0x19d459e4b758de2))) (q (q (w 0x2dde21a8550967b 0x170a136c03704d9 0x19625bcc5c90806 0xf9c28b4b7b88fa) (w 0x18ac5a7850e96fb 0x4ac090800896ff 0x154407684da9703 0xef42148abd1707)) (q (w 0x2e1e3098662970b 0x191a5c4c3c90a05 0x100459f4b8b8c3e 0x172c5c34b8d8776) (w 0x2e3e0808b24970f 0x15425c8c4bd0cdd 0x18dc5954b93881e 0x3b421d8550972b))))) (q (q (q (q (w 0x2e5e53184db000e 0x2e6639287370501 0x164a5cdc13316f9 0x1e044c94925924a) (w 0x2c0c2ed478196da 0x164c3db86c49607 0x9023dbc569071a 0x18dc3634b9d805a)) (q (w 0x12f4207899a973f 0x17024cdc54f0aa2 0x145a5cec5c3173a 0xd2c3564ba187ba) (w 0x2ae427989fe9747 0xd0c5ce4ba58bbe 0x2e9e2e18ab30d62 0x142a5d4c4bd0a95))) (q (q (w 0x182a5d5c4cb021e 0x17a41df4bad8c5a 0x18d4030828c975f 0x17025d8c60b0c22) (w 0x17945a64bb38bca 0x2ed609b8b7c969b 0x2ede2b0851b0b1d 0x2ee61dd85e913fd)) (q (w 0x1b325c1cb830a95 0x88a4e9c63313a6 0x51c0eb4bbb86ce 0x61c2a74147816a) (w 0x2e9e2ef8ba6977b 0x2efe1a582f30691 0x1aae343835d0d55 0x29f2399c6ed0e65)))) (q (q (q (w 0xe4c3654a7d8852 0x27fa5e1c6871783 0x1e0a5e2c3bb080e 0x2db4042808b0dde) (w 0x2f1e1e48bab08d2 0x19aa5e4c25b06d1 0x17025e5c82513ba 0x172c2db4bcd8b96)) (q (w 0x1b325e8c6a9179f 0x2f563198bd3873a 0x1ac25ebc6850d51 0x984358436186c2) (w 0x2f6631585eb0cb6 0x88a5edc03702bd 0xee45644bdd8d0e 0x2f86227859697bf))) (q (q (w 0x2f8e1cd839d0445 0x20a45c4c4c71711 0x2f9608381d29053 0x1f8a5f3c4510a95) (w 0x1dc0624be98f76 0x2fb631c86c897d7 0x2bca3f6c40f0fd9 0x1fb42a04af3871a)) (q (w 0x1e963cc87a50a06 0x1fb659083bd1705 0x2e0a5f7c3e10b81 0xa9c1464bf18846) (w 0xf042d185b297e7 0xf8c49a851697eb 0x2fde342896c926b 0xeec5fb4bf9877e))))))) (q (q (q (q (q (q (w 0x2fee04a847a97ef 0x225fec4f3077d 0x300604c8bff812a 0x24c2601c685077d) (w 0x149457e4c0589e6 0x301e58b83be95fb 0x301c5f8c3bd17e1 0x302e58e83be9813)) (q (w 0x19b23f6c42f0fd9 0xf4a606c67d05ee 0x303e2838503002e 0x30461df86311655) (w 0x304e1dd83d7167d 0x184402ec05d08ed 0x10945d64c158866 0x15440768b08975b))) (q (q (w 0x3c2584c42f1262 0x1ca43be40f581ea 0x175411585b48efb 0x305e08b81d68457) (w 0x11da3d2c4c70f49 0xf042d94c19881e 0x307621984769837 0x1962489c4251225)) (q (w 0x10942394c1f88a2 0x281624b8a049843 0x2442611c2610cc1 0x114440a4c25822e) (w 0x307e60f863e902b 0xc1240ac815014d 0xbcc33843058e8e 0x16cc2e5863e8e8f)))) (q (q (q (w 0x11e423b83c10846 0x27ae1e089ea984f 0x180a614c3e508f5 0x8fc55b4c2b84fa) (w 0x3b40738a78956f 0x30be339866e985b 0x1ac25cac3bd1729 0x30ce2f38c3186ce)) (q (w 0x9025d9c3d91765 0x11541df4c3584b2 0x18f61de863c986f 0x141a61cc3db08f1) (w 0x5fc0f14c3b898e 0x30fe2638502987b 0x1ab2620c5cd0c9d 0x41c5324c438d0e))) (q (q (w 0x1e6e582879a988b 0x2c3a582c6fb06f5 0x150a587c6810cfe 0x3a40044c4782da) (w 0x145a625c0291893 0x126421e4c4d87c6 0x19d44524c4f88f6 0x5bc0b986ee98a3)) (q (w 0x5c40ba86ec98a7 0x26d625589b498ab 0x30d248ac4251229 0x11ea164c0250592) (w 0x11543074c358142 0x316618f86ca98af 0x152a20fc04d083d 0x1b2a62dc55101da))))) (q (q (q (q (w 0x8e42e14c5d8736 0x151c4d2850298bf 0x18342288438934b 0x318e251859c98c3) (w 0x31c065826314dd 0x70c07181c694df 0xaa415686cc98cb 0x31a612f824498cf)) (q (w 0x180234bc6970d7d 0xaa432f4c6b8826 0x59c2be81d498db 0x31c61ec83be98df) (w 0x172c32e4c7392de 0xf8c04c84788cbb 0x284052800898eb 0x31e63e4866a98ef))) (q (q (w 0xcfa63dc6730d5d 0x19cc1a5866b0e92 0xb423a4c6a90d62 0xe7c10e82a9048a) (w 0x87417089cc848b 0x31fe53688f498fb 0x11e2640c44f096d 0x187436049df93be)) (q (w 0x321621d854c9907 0x17042e4825f0481 0x322617f833a990f 0x20ea645c0f302b5) (w 0x28c4eb4c8d894a 0x2b7e03d8ade991f 0x2fce3088bf30c15 0x562648c3e10b91)))) (q (q (q (w 0xf846434c93880a 0x325e25e8670992b 0x3266118822913dd 0x19ba64dc5a30cd5) (w 0xbfc3374c9d8eba 0x1df63be83d0993f 0x23e2650c743057d 0x328e1a583510d62)) (q (w 0x145a652c4330b51 0x28bc1df4ca787c2 0x32a62018516945f 0xda2655c22f0b49) (w 0x32b63568269064a 0x9601280270b91 0x4f2657c1830aa1 0x23b2658c003000e))) (q (q (w 0xf6c5104cb3845e 0x18fc201847887b7 0x2bdc2a7463f893a 0x2bde2ef85c29443) (w 0x32d617a838706ed 0x8da65bc1a10b3d 0x196265cc6e70e62 0x11443084cbb8bd2)) (q (w 0x23c4174cbd8c1a 0x1f441b4cbf8102 0x274241bccbf10fa 0x32cc44e4cbf811e) (w 0x330608b85069967 0x230c43d81f11069 0x21f40b288689987 0x59443948699156)))))) (q (q (q (q (q (w 0x1642662c8b71112 0x18bc3064cc78ad2 0x332e08b8a649993 0x22f2666c48708cd) (w 0x33463238ccf890e 0x1caa3dcc6e10f71 0x23c43d4a27944e 0x1bb439c4cd3917a)) (q (w 0x230213fc27f19ab 0x64c0044cd7882e 0xf94017418f831e 0x33665bc83e88327) (w 0x336e46283c9117d 0x183266ec3c10b91 0x1a3266fc2850c66 0x157443a468d8d9a))) (q (q (w 0xeec26e48758ab6 0x214a670c51707d6 0x17ca671c8e90a6e 0x3bc18645f39952) (w 0x22c42ae886499cb 0x33a6315865a99cf 0x23aa675c41708c9 0x21d643a886b0ad2)) (q (w 0x19d433c891f11f5 0x1e763ce8c3a99db 0x12fa677c5a3113d 0x21b225fc4190822) (w 0x1854443486d90ea 0x144c54e813890eb 0x12a425783be99e3 0x33d60c5855099e7)))) (q (q (q (w 0x340194cf7886a 0xef425b400d87fe 0x33e624385928067 0x56267dc5cd0c91) (w 0x2ca450c4cfd8072 0x177c32d4b298c56 0x34062dd850e99ff 0x19c2681c0630339)) (q (w 0x17ac6114d0593ba 0x341e4f685969847 0x1aa2684c68504d1 0x18ac3644d0b8d0e) (w 0x343e34386c69a1b 0xefa688c4170a89 0x6342a74d138962 0x1f2e3e585b29a2b))) (q (q (w 0xfaa63ccc790b65 0x345e26e8b3f000a 0x2c4636c86151621 0x220268cc2790bfd) (w 0x179c2e14d1b8ab6 0x347e3a082c29a3b 0x11da690c42f08ed 0x230a691c4a3013a)) (q (w 0x24b436a4a45948a 0x101c2fa492d8b46 0x148c29588549a4b 0x217429288f29a4f) (w 0x14dc428485d9a4e 0x14dc4234d2791ae 0x33961918ce49a53 0x1f262d987c90ce1))))) (q (q (q (q (w 0x34ae1dd83bd0971 0x237642e8d2711b9 0x2aa23fcc7f90d81 0x1372693c50f0806) (w 0x4b443f4d2d89e6 0x128425988369a5f 0x18fe1dc863e9a63 0x2f924f0c5eb13c1)) (q (w 0x100c3584be583ce 0xf0c58144038a1e 0x34ce31886cc9607 0x225a62bc44f18ad) (w 0x20c3774897811e 0x1a2c1df4d358ef2 0x1dae156876a9a6f 0x2afa006c24f0019))) (q (q (w 0x1b6451d424f8afa 0x2afe24e8cba9477 0x33024f1c6d713c5 0x15e461d4cbb8b02) (w 0x202e2bd880a9877 0x2eda568c58315a1 0x15f44a64bb78ae6 0x2e262bd8b88929b)) (q (w 0x293a5d5c5811755 0x160460b4a4f83ce 0x33063708cf8982f 0x2782414c57b1051) (w 0xf2458149e1843a 0x24be36e892e9607 0x207a52ac6d714a9 0x160c52c481f8dc2)))) (q (q (q (w 0x2cee36e8b3a94b3 0x33424d2c5791349 0x19dc6764cd18dc2 0x2b5e2c08ad699db) (w 0x4fa5e3c583178d 0x2a0209dc13b000a 0x1b6c5db413f8dc2 0x2bf62b98afc9503)) (q (w 0x33325dbc579187d 0x15d46604c3f8aea 0x2cf636e8b3c9983 0x1eda40fc575103d) (w 0x15fc48e47b78db6 0x1e962bc87a4999b 0x11a2313c6dd0c4d 0x15cc1e484890102))) (q (q (w 0xc002819c8ae7 0x34e62d185b499f3 0x31a269dc42f0aa1 0x16da2dec02d0b7a) (w 0x113c21c4c698792 0x234c1e488fa9a7b 0xf0420789a49a7f 0x7d443349a588ee)) (q (w 0x170c5bc85f483eb 0x350624384688beb 0xd5e391875306ad 0x1d4e47d85cd1209) (w 0xa326a1c4b90b2d 0x3516306860b00ca 0x1db6375876d1695 0x19025a5c38d13c5))))))))) (q (q (q (q (q (q (q (q (w 0x17226a3c60d197a 0x10cc3724cd999b2 0x30ec46b4d498006 0x105c2a348d791c2) (w 0x353620b86029a97 0x1026a7c4f30a25 0xd544b44d518816 0x34be697884686ab)) (q (w 0x2fb26a9c4c70cd5 0x2d2346c6390d1a 0x13cc34847f58fea 0x35562e686a097db) (w 0x1bba052c0a51851 0x6342a84c29820a 0x2b8625e8ae09aaf 0x30ea6acc48b1475))) (q (q (w 0x18f43474d5b8a56 0x1ac231ec6cb0d9a 0xb644174d5d880e 0x1b5c40d89e29abf) (w 0x35861e4887c9037 0x11aa3fcc7f90cd9 0x1b2a6b1c9450f1a 0x32741be4a6194c2)) (q (w 0x15442a58163097a 0x32760b2886a86fb 0x19b26b2c1d5129a 0xbfc2d18d190ffa) (w 0x359e2ef8b9c8ffb 0x32723e6c2790f99 0x41c4284c9d82ee 0x9e44504851822e)))) (q (q (q (w 0x1b7c4924d699126 0x35b636f89269ad7 0x21860b6817710c1 0x22b26b7c16710c9) (w 0x35c642588790212 0x214442481091131 0x7b40f7883a9093 0xb043a0846690a3)) (q (w 0x226620786008e83 0x1982650cca10e55 0x160c53a4d73894a 0x35d636c86d494eb) (w 0x35de1e4808f08d5 0x2f926bcc117067d 0xbf41a04d7b82ca 0x116622c86409afb))) (q (q (w 0x35fe12683190435 0x36065228687136d 0x235a6a9c5a11aa5 0x131c64f48d78f42) (w 0x360e48388c8993f 0x253c450822f11ed 0x9841774d858586 0x31c13182ee9b0f)) (q (w 0xf242344d898196 0x5dc03e81d49b17 0x363e2b087769b1b 0x2e2a6c8c675125d) (w 0xa546a34b8b891a 0x15942b087789b27 0x365e21a86109b2b 0x363a544c5331511))))) (q (q (q (q (w 0x5411a4d8f8aca 0x366e13886f09b33 0x1bc234bc6970b1d 0x18846cec34f069a) (w 0x368603781bc9b3f 0x11e26d1c35f0445 0x2644eb4da580f6 0x306603d8c189b4f)) (q (w 0x164a6d4c7e10bfd 0x10bc62d4dab8ab6 0x960128cd89b5b 0x36be29685330ef9) (w 0x2a826d8c4311895 0x10c423b4db3885e 0x5cc3714db5812a 0x347611c8d1c9b6f))) (q (q (w 0x1caa6dcc5cb0b85 0x172c49c4b05960a 0x18b4214860e9273 0x1b142fd85449b77) (w 0x1b642498daa9b7b 0x36fe08986e29b57 0x1dba6e0c26f05a1 0x13c4069800f07ee)) (q (w 0x164c361844b008e 0x6cc0ea81d30b22 0x1be43dd8819036a 0xde43b087590e1e) (w 0x15dc1c681650ad2 0x178c67440478db6 0x102c204866081a7 0x6d60d085968367)))) (q (q (q (w 0x1a0a225c55d188d 0x1cbc37544f189ce 0x1cbe3398b908e1f 0x1baa3acc6731431) (w 0xbfc54647618712 0x355636e8d549723 0x1aca6e1c55d1249 0xf045e74dc58bde)) (q (w 0x16e41fa85dc979f 0x17943584dc78b6a 0x372e25e8a2a9b93 0x37361a782270675) (w 0x373e16281d10681 0x1bac6dbc16f1b6d 0xe2c11682271ba3 0x2a5c1bb8cb51b9e))) (q (q (w 0x1cac37d87510e86 0x37561a789ee9ba7 0x289a6dfc10d1b7d 0x184c67f4a2784f2) (w 0x376631b83be9baf 0x19c26edc6851409 0x19b2278c66d09e2 0x1f1410d85a50cf2)) (q (w 0x22404186ec9bbb 0x19241fc85da9bbf 0x176e14e82a10c9a 0x16726f0c62b0cbd) (w 0x12cc56e4de38966 0x21fe424887e9bcb 0x15426f3c4a10cc1 0x183a6f4c61100c2)))))) (q (q (q (q (q (w 0x2eba6f5c2a3055a 0x18ee32f86610c76 0x18ec5d7c4ab1a25 0x344e13c83768c77) (w 0x10841e2848308c9 0x32a6f6c7830ef2 0xc943644def80ee 0x168c3384df18652)) (q (w 0x37d65b48c0a9be7 0x18a26fbc03902b9 0x1a1c36547eb8fd6 0x37261b18dc89bf3) (w 0x168c54787f30c05 0x37f63ec8dc69bf7 0x2b726ffc08f1299 0x30643004e018946))) (q (q (w 0x3816109859a9c07 0x381e46687b31181 0x3826482855b11d1 0x35ca48dc91b0b29) (w 0x1c340be4e0b8bc6 0x2a0c3ca417d8dd2 0x156c36146e9822e 0x18d631a860e8e1b)) (q (w 0x17be1df85ef0d61 0x2a0e15882a919fd 0x21ec4488cd313a1 0x102e205803e9c1b) (w 0x2bb2707c5e70b8d 0xbac3304aed8ab6 0x21da708c4a50bd6 0x28d44264897912e)))) (q (q (q (w 0x21240858846946b 0x23c0eb4e1389f6 0x1ab270bc1091c2b 0x386e3438e1986ca) (w 0x13fe3d584ff0a85 0x261a49dc93b0c9d 0x9645ce4987845e 0x11040448d349c3b)) (q (w 0x151463784cd09c6 0x20841fb893f0a86 0x2a3c492872b14ae 0x2b9a69ac1670aba) (w 0x13fe52b894509fe 0x2b9c3d0853d0a0d 0x183a70fc94514ae 0x20441a4e21886a))) (q (q (w 0x38961618e23917a 0x20e2713c2eb01a5 0x2232422c8450ab6 0x1b8c3f24d1b9a36) (w 0x38ae17686b09c53 0x158e2b385630ef1 0x2b9a27fc17709fd 0x347c6c5456782ee)) (q (w 0x2d446404d1f845e 0x38be2ef86b09c5b 0x235646a81171135 0x1fa2718c6f918dd) (w 0x1afe35f86c30892 0x37ba719c3650445 0x11042a24def85d2 0x156454789251042))))) (q (q (q (q (w 0x26411f81929c6b 0x70a0c9c0350252 0x5dc4494e3780ee 0x38ee03c81be9c73) (w 0x6fa71bc39d1c6d 0x3dc0ab4e3d81f2 0x2f6e1af8bda9c7f 0x22705c2eb1c15)) (q (w 0x31a720c189030a 0x18bc15a4e4380de 0x31a215ac0770512 0x19cc70c4c69845e) (w 0x391607c815a9c33 0x19c2723c0f9038d 0x1de2724c2ff098e 0x9744154e4b8aae))) (q (q (w 0x24042ad88e49057 0xe8415781be91cb 0x5e40bd86ec855f 0xf045e687b89c9b) (w 0x25764ae8866979b 0xd622f7cbf70bdd 0x12f42a947198e32 0x393e260876e8aa7)) (q (w 0x7443778e350ef1 0x39460418089039e 0x2aea729c1eb10cd 0x15744334abb84f2) (w 0x395e1b18e2e9cab 0x131c61d81cb0a85 0x396e15182229cb3 0x8bc69c4e5d84ca)))) (q (q (q (w 0x105c0b38a589cbf 0x357e6af88889cc3 0x398e45d894d1119 0x22ae455808f10f1) (w 0x12d2732c1eb14a5 0x32c062844f0072 0x39a62d18d189ccf 0x7bc4264e6b90de)) (q (w 0x212c6ff88469cdb 0x387a427c84f10a6 0x32e270fc5250212 0xb6432782c30bae) (w 0x39be29b88b88baf 0x51e49f8707028d 0x212a738c35d1885 0x7e44234e6f9cde))) (q (q (w 0x7bc4164e7383e2 0x2fca416ce73105e 0x21a45734e73885e 0x18ac6a24869997e) (w 0x39de24389269ceb 0x23aa731ce6311d5 0x71273cc8bb02ee 0x5dc4194e7b82c6)) (q (w 0x75c0e9807d1072 0x39f60c5854c9073 0x2402236c46d0a99 0x2fea73fc8bb04f2) (w 0x36c44b54bfb8866 0x24cc6928acd1682 0x17d62fa83e117de 0x279a48dc4871235))))))) (q (q (q (q (q (q (w 0x279e2e6896b923a 0x1a3a673cce7115d 0xb5410d468f9a9e 0x165466687b49a4b) (w 0x95c1ab4ccd890e 0x36c651f80089a9f 0x283a2ebc0150bad 0xb41214a0f8b9a)) (q (w 0x24ee2e6893a9d03 0x3a0e4598a2711ed 0xb0c0b9816f0bad 0xb6424989d103aa) (w 0x251437c81f100fa 0xe3413c8b048baf 0x1d0c50785d69d0b 0x175e48e872b0fde))) (q (q (w 0x3a1e529891110d5 0x27f2744c5a31335 0x3a2e20789fd84f2 0x3a3642585251159) (w 0x31406584090081 0x35461358d509d1f 0x360a22cc2b308b1 0xccc7094d83856e)) (q (w 0x362e2bf8d8a9c27 0x112a675c57b19d5 0x15dc732444b8ae2 0x35de2bf8d768aef) (w 0x2a225c5c6d91715 0x1b7467d4a898aea 0x36ae2b88daa99f7 0x283a15ac2e90569)))) (q (q (q (w 0x8843464a0f8dba 0x332e2c08cca8d1b 0x385a732c20d0b35 0x1604542457f8afe) (w 0x2a160f48e608b03 0x176a023c1eb008d 0x1b6c57642198432 0x2bb62c18cbe8bb7)) (q (w 0x358a3cec5710f39 0x160c38d4cbf8af6 0x51e0f681468b07 0x1a5a2bcc5791cb1) (w 0x348461346978dbe 0x309e2b88d348e37 0x1c32544c6df1511 0xe5415a470d8db6))) (q (q (w 0x15ee2bd8d10856b 0x248a2bec57d1b19 0xba431d49238db2 0x15c62b885da8c77) (w 0x309a2bac5751bd9 0xeec01945db83d6 0x309e15382228067 0x2bba688ce6b10e1)) (q (w 0x2212577c82113ee 0x19a43014d359ac2 0x22240f388729ac3 0x36362458d8a9ac7) (w 0x22c26f6c2b11a8d 0xc12456c8ad0a46 0x6cc01f43058002 0x23d429188de8367))))) (q (q (q (q (w 0x216e6b1885a91bf 0xf4247ac3c115f5 0x97c2fa4d638efe 0x97e5f78c91194e) (w 0x17d61c6816506f1 0x23c25a5c55f1695 0x236e48188db0a46 0x291a456c8ad1171)) (q (w 0x4c44ce48b983e2 0x2fbe2438d8a9207 0x90a70bce6d10f5 0x3644466425d84ba) (w 0x7e60fc88349b23 0x232272cccd30589 0x21326c8c8c51b22 0x15c2730cd910a6e))) (q (q (w 0x8945df45718cea 0x270c33a866f0d42 0x203446288cd0b9a 0x204454789f7123a) (w 0xf0425e88c9104a 0x22fc09685170a26 0x2efe7308d910a46 0x219a6c8c0951a91)) (q (w 0x63c43d81eb1c82 0x390630986ce831f 0x221443785db11c5 0xf5c4b783be8bb7) (w 0x39864cb88bc90df 0x246a666c8c1199a 0x23044cb88bd19a6 0x213443d85370ace)))) (q (q (q (w 0x238a48dc1011152 0x39ae45988850ace 0xe8c44883ab1235 0x21ec2b38ccc9237) (w 0x4b445f85231152 0xe8c080891b024a 0x246e2488e4a824b 0x40c2ca85910dde)) (q (w 0x38dc6c44ccd8a6e 0x219c106806f1c97 0x16542c8847d0aba 0x36415e8a969d23) (w 0x14cc3be8e511386 0x213474885230a5a 0x37fc03d8089199a 0x1be44088835129a))) (q (q (w 0x20942eb8e350f6a 0x5dc2b3891d128a 0x2314454887b1182 0x30722ebc0451122) (w 0xccc2eb477d812a 0x175e5df83a30756 0x3502730ce771cc1 0x251466988bd0f1a)) (q (w 0x145c26883c110de 0x398429188bf0a26 0x224409283ab0bae 0x126471e83be824b) (w 0x1bc04a8e4b093e 0xf0457d8cda8baf 0x22f40ec848708d2 0x5dc43385d719a6)))))) (q (q (q (q (q (w 0xeac70b887b03d6 0x1be43c68a0f106a 0x230448e89450fde 0x79444888c51152) (w 0x7e60fc884c95f7 0x399c24382d31275 0x175c2a888bd00be 0x21ec0f5886700de)) (q (w 0x23141d58e171986 0x49457d81e50b0a 0x1652092c3a3177e 0x46c29184ff1236) (w 0x333437780010e12 0x1be44a680890106 0x24744a28e350f6a 0x231a08dc1770ace))) (q (q (w 0x1544207842f13fa 0x26722ebca8f0fe6 0x14dc45f884d025a 0x39dc45e47098a46) (w 0x46c46087090bae 0x224419983ab10f6 0x175e00480d11152 0xdc71b8b630381)) (q (w 0x1dc1ce81bc9237 0x55c1ad835f0446 0x7ac43380f31236 0x385c661887b023e) (w 0x242eb81e50756 0xe8c5df8585118a 0x8340ab4125824a 0x3cc48d415781e6)))) (q (q (q (w 0x11d45fa88c68baf 0x39dc23e88bd0efa 0x209440885cd1ada 0x16842d1843e93fb) (w 0x4b428b83c10b66 0x148c29b88bf109a 0x2044507883513fa 0x224448e88250fde)) (q (w 0x16c03088c50b9a 0x5fc433443f80c6 0x34408d855d10f6 0x316c74588c68237) (w 0x22f408d88c11262 0x1fcc0768a571cee 0x148c3ed411b951e 0x39c076811b13fb))) (q (q (w 0x2244199843f0012 0x1b3a08dc8c51152 0x184c0658d890552 0x1fbc49d8cfb08fa) (w 0xb541ab443f923a 0xc64339843f05ae 0x1734199896b125e 0x1fbc50788350286)) (q (w 0x10fe4628891123a 0x162445f8ae10a85 0x25143d5843f0a46 0x219c0c588c103ca) (w 0xeac70b887b03d6 0x46c0b1805700b6 0x55c12e8348887f 0x3ac1d58e17033e))))) (q (q (q (q (w 0x394c43d40eb81ce 0x6460c881870d9f 0xd2c50780eb1069 0x64448e896b0fde) (w 0x2407380ed13fa 0x23142e6811b087e 0x97406440eb9122 0x3ac092411b9516)) (q (w 0x3ae4648bbf0746 0x211c737891119c5 0x29a2092c101025a 0x10d425e88590b46) (w 0x2b9c2a8854f081e 0x40409688471cde 0x64654789f70fe6 0x34ba075c3a901d5))) (q (q (w 0x230212ec10115ce 0x3684367443f9caa 0xc7c19081e50756 0x27042834847861a) (w 0x352c45e48598a46 0x150a49dc8c71182 0x2b864a287ab164a 0x232a57dce511299)) (q (w 0xf1c3b740eb81d6 0x30ec5db8115021e 0x176032805c878f 0x231a032c4c71be5) (w 0x22325dfc8c5125a 0xf0469f840f1526 0x23ec5db8dfb078e 0x1e840228e7f11ca)))) (q (q (q (w 0x23962ac8557128a 0xf1e5c483c710f9 0x22cc4678dff1109 0x2edc1e08a91078e) (w 0x11f447283ab172a 0x295c6b685570ab2 0x11445f85230f66 0x22444a287a10df2)) (q (w 0x2332472c0eb0746 0x159c43d4a938f66 0x2fd608081351152 0x25343018c191179) (w 0x21ec13c85a31bfe 0xeac60cc8a9118e 0x2a3c3f989450df2 0x23144488d6d08fa))) (q (q (w 0x49609a8124999b 0x15f4671c4a51069 0x34be454887b1832 0x156c68d807d1cc5) (w 0x11f42528d6b108a 0x34ba40bc8171a83 0x2a3c3f989450df2 0x22141818afa9a5f)) (q (w 0x34bc74188b31cd6 0xfac40b86cb0706 0x13cc1d583bb077a 0x4944fe851709ba) (w 0x333429b852d0a66 0x1c4a286f911ca 0x23961d1889101d6 0x34fc2ed8bd51ce9)))))))) (q (q (q (q (q (q (q (w 0xeac60a8bb7078e 0x1e842ab855908fa 0x25143d98a571ada 0x148c44885a7008a) (w 0x338428943c7917e 0x11f460a8bf50bb7 0x2bee2d380071ada 0xeac50c8d411829)) (q (w 0x27f42ed84dd09e6 0x1be457d8537024a 0x169c00380eb128a 0xe8c47283c71122) (w 0x22321e3c3a901d6 0x3942472c9011576 0x2234731856701b2 0x1bec4a286f911ca))) (q (q (w 0x29ac4ac48e58e56 0x35b4407847d1432 0x3064462480f904a 0x1ed42ca847d0756) (w 0x1fcc4a286f9123a 0x29ae1d18891151e 0x5dc44387fb15dd 0x2a3c472855b15c2)) (q (w 0xefc269800891cb 0x8341764ae1972a 0x394688815902ba 0x213c30986390cc2) (w 0x2d3c654840509ba 0x145c1dd8b8d1826 0x112c1d588e515c2 0x22fc09289fd097a)))) (q (q (q (w 0x148c29b852d0a66 0x1eac3f988a914d6 0x3ac4a28a8f0df2 0x213e1d18891078e) (w 0x1a32472c5231525 0x29ae73a8a11054a 0x151c45d81771119 0xeac5f9840f14b6)) (q (w 0x1eac09289fd097a 0x239445f89450df2 0x2a4c29b85a714d6 0xe8c1e385a714d6) (w 0x29a1e3c0eb109e 0x2a4423983b908a2 0xf1e1d483c688a3 0x31f2427c3a91121))) (q (q (w 0xf1c46048e58c5e 0x28441528e74878f 0x1a7c5c386c09527 0x2bbe74488c695c3) (w 0x2a3c40789dd0fe6 0x22fa407c8c5104a 0x231c281843516de 0x12f45e585a30b5a)) (q (w 0x19d434f854f0aa2 0x25143d0891d101a 0x168c5bb88c68b5b 0x4b44fe84bd1796) (w 0x1c2445f884d0012 0x19d42d685230a6e 0x16b61e388c5119a 0xf1a191c32318b1))))) (q (q (q (q (w 0x203e07585ad101e 0x21bc1f58613169d 0x27f428b8d1909a2 0x231c00481910b46) (w 0x2a3c3f988c51152 0x224407585a714d6 0x148c45f83ab1206 0xe8c2d6880f0a6e)) (q (w 0x2bbc4624191878e 0x576202815c8b5b 0x22f20c8c3a90321 0xec206480f99b6) (w 0x2814239403b8bda 0x27f409288be8bdb 0x205a437c5230a6e 0xeec1de85db0756))) (q (q (w 0x3b426e88c1024a 0x148c29b886f117e 0x22444a286f91c0e 0xea40c880eb0746) (w 0x6640cd8008824b 0x23342b488668333 0x62c437ca57102f 0x240c3886e95df)) (q (w 0x219a577caef10df 0x22a446688c71d0a 0x240c58163109e 0x2bbc29188bf1206) (w 0x4960c881250332 0x4942d3874d0321 0x3b41d581a48333 0x6647038a0713fa)))) (q (q (q (w 0x21ba0ccc3a30322 0x22437c5a70e9a 0x21bc29188bf1206 0x64409281990e9a) (w 0x20a445e41258b4e 0x203c2814199918a 0x18c51f854b097a 0x25143d088bf0012)) (q (w 0xf1c0c8892708fa 0x231c13c8dfa90df 0xea444888c51152 0xf1c4378c5b081e) (w 0x16c372486f8746 0x5741f64a0780c6 0x231473488a882bb 0x1fcc4488aef918e))) (q (q (w 0x13445958613151e 0x2e541d48db114c6 0x2d3e192839e95f7 0x249c23e890315f5) (w 0xf1c43783a30322 0x2bba437c0eb024a 0x1fcc2688b2b0c26 0x224412e8a8f0a26)) (q (w 0x14dc45f83ab0752 0x6440b1886f0a46 0x97609283c70746 0x2ca43668187073d) (w 0x29ac3a68c7d0012 0xe8c1e3825d0c56 0x64407585a7024a 0x6460cc88c0824b)))))) (q (q (q (q (q (w 0x1144063840507d9 0x1bc0c884a5012a 0x7942c28cc30d9e 0x148c09280eb0756) (w 0x15e20ccc009117e 0x97646088cd0ab6 0x12942288c9307d9 0x47c07985230322)) (q (w 0x385c66186cf117e 0x3ac2c281990756 0x21ea0ccc12503ca 0x2a3c4bf882104ba) (w 0xe8c535825d904a 0x3ac0cc88bf0a46 0x66609283ab0b4e 0xf1e2c28b391985))) (q (q (w 0xe8c1ad88470691 0x254065811b078e 0x242ed806f094a 0x1b3c2c28cc303ca) (w 0x46e1d58e17025a 0xe0c46085711199 0x15c636781e50382 0x3cc096891b02b1)) (q (w 0x66408d80f30ae2 0xeac70b8cc30d9e 0x4940f280eb0b0a 0x101407181588237) (w 0x281c228800907da 0x40412e84a514d6 0x22fc42c85230322 0x330c70b85a703ca)))) (q (q (q (w 0x63c412897f0b0a 0x176c2528a3e81c7 0x4b42c28cc30012 0x38c0968a311c2e) (w 0x3ac08d83ab1c2e 0x12943be40e3824a 0x63e21585508237 0xf1a0c8c4db0a9d)) (q (w 0x17cc1a4866106b6 0x145c5ed89550486 0x38f40758191025a 0x1b3c0f28e1700de) (w 0x330c00483a3108e 0x4942c280e30756 0x169c53585ac8333 0x30405f8ae08487))) (q (q (w 0x55c0e081bf0706 0x233433a8a550696 0x20644ee87f30486 0x24744128a8f101a) (w 0x161466181e50e12 0x1b3c70b80f3023e 0x38c0cc83a30756 0x1b3c4b180eb024a)) (q (w 0x2fe09280e30756 0x38e43381f71069 0x11e205fc3a9017d 0x132c7274125894a) (w 0x7de05f88ca8333 0x3262121c4a51b69 0xf942d3425d85f2 0xc2178a0b17e6))))) (q (q (q (q (w 0x10160cd8550878f 0x562228c42b0a95 0x10ac202457189ea 0x15e604f8c1c880b) (w 0x152a228c45114c5 0x6822d6ca63086a 0x39c64245f389a2 0x1d744d14709800e)) (q (w 0x211e709887e8ebb 0x167a42cc3a51121 0x27c0f1486f83ca 0x240e0ca8b7690ff) (w 0x228443189db1125 0x25561e08b3e9237 0x177c2e1825913c1 0x8242cd42599ace))) (q (q (w 0x1a241b486b093b7 0x278655c8ab30bbe 0x2b862d483ad1929 0x282a577cae313f5) (w 0xc9c07f4afb87ca 0x182a07fc15902be 0x28d444a4b7788aa 0x9c011851697eb)) (q (w 0x10c0bb8542982b 0x307648887a71833 0x20b442a88511105 0x21340f3887a905b) (w 0x1e9c2bd41e790ce 0x8bc39f82c48af7 0x17ac1b0473f8086 0x214636c88c886c3)))) (q (q (q (w 0x29b242ac8751111 0x84c2cf4875882e 0x26be4d788c898b3 0x225263ec3df1295) (w 0x32160218bf51532 0x562367c6cf1185 0x2d42649c0f30242 0x1b844644ccd8c56)) (q (w 0x7e60fc88c299b7 0x338645e881f1191 0x22524d3c9a71199 0x344666988c50e7e) (w 0x15ee021857b03a9 0x172211cc2391c1d 0x233211ec3e7047a 0x16845f9485190a2))) (q (q (w 0x34fe59a884c9a5f 0x26ea3bac7750fcd 0x18ac36649bb8086 0x2d2c50488269a83) (w 0x74e02181d29413 0x140a0ebc04303ad 0x10c2ca45038086 0x164602185908b2b)) (q (w 0x7620eac04303a9 0x10c4a441d98086 0x151602185449293 0x15022a1c0430a85) (w 0x10c2c945418086 0x163e021858e8b27 0x142a284c0430a11 0x10c283450b8086))))))) (q (q (q (q (q (q (w 0x151e02185468a0f 0x119a282c0430a09 0x10c23444678086 0x1196021846488d3) (w 0x2742235c04308d5 0x10c53249d18086 0x295e0218a5694cb 0x2952523c043148d)) (q (w 0x10c5294a558086 0x2a660218a9894a7 0x247254dc0431535 0x10c490491d8086) (w 0x1cae021872a9243 0x2a3a412c0431049 0x10c4a24a8f8086 0x1b5602186d4928b))) (q (q (w 0x2d6a5a5c04316d9 0x10c54b4b5b8086 0x2b9e0218ae6952f 0x2d62579c04315e5) (w 0x10c3db4b598086 0x1e0602187808f6f 0x249a5b6c043181d 0x10c62349278086)) (q (w 0x2c460218b10981f 0x2f2a496c0431259 0x10c4924bcb8086 0x24be021892e924b) (w 0x1d025f2c04317c9 0x10c40e47418086 0x311e0218d64903b 0x2a3240dc0431035)))) (q (q (q (w 0x10c6bd4a8d8086 0x35960218d6c9a97 0x35d26b5c0431ad5 0x10c6de4d6d8086) (w 0x289e0218a269aeb 0x374a491c0431245 0x10c34b4d7b8086 0x36860218dc28d2f)) (q (w 0x32826d8c0431bf5 0x10c27f4ca18086 0x261e021898689ff 0x383268fc0431a3d) (w 0x10c71a4db58086 0x2c160218b049b7b 0x387a0a3c043028d 0x10c6224dc38086))) (q (q (w 0x2e460218b90988b 0x3a1a4f3c04313cd 0x10c41c4dd38086 0x331e0218cc69073) (w 0x21a24b5c04312d5 0x10c05f48698086 0x2efe0218bbe817f 0x3aa49dc0431275)) (q (w 0x10c73b40eb8086 0x260e02189829be7 0x38522b3c0430acd 0x10c45c4dfb8086) (w 0x10e02181f69173 0x25120fbce311289 0x1e842844e0d8f56 0x212442388769c1f))))) (q (q (q (q (w 0x384e1028866908f 0x1f2e1e487cb08d5 0x42444a83631099 0x20d270fc1171c2b) (w 0xe346894e3183da 0x233446388671152 0x26064c0850a9c6b 0x35be0e989111add)) (q (w 0x2242725c07f03ad 0x23d42344e4f85a2 0x394603781be91eb 0x14be29785350ef1) (w 0x14ba29ac32906d1 0x25423c4e5398a6 0x398609889c89cab 0x2ff2731c1371899))) (q (q (w 0x2ff635886ad0bd2 0x3392733c08f08d1 0x339635683490746 0x39a623f85590b25) (w 0x17c2735c9b108d1 0x5940ea4e6f9952 0x39de08186ee9ceb 0x39fe27280df0edd)) (q (w 0x1dba741c24d057d 0x29e2277c4ef01aa 0xac40e14a7989ae 0x31b631c8c6c9d0b) (w 0x8ec2f1835f04d9 0xd7e3428ab884db 0xab656782ad14e1 0x74a743c62f19fd)))) (q (q (q (w 0x356081814b01aa 0x148c4a287bb0b1d 0x24fc3954e898dbe 0x390a748c1d91d17) (w 0x6040df4e43812a 0x18c43074e9380de 0x3a5e13c8a969d2b 0x35e274ac4251d29)) (q (w 0x243a74cc7150dea 0x30ec460490f85b2 0x3a760f6884c9d37 0x11ea74fc48b1069) (w 0x2cb42a34ea193be 0x128438d4ea38ce2 0x3a9e33a88cc9d4b 0x26266c589891711))) (q (q (w 0x7625c4c4c71375 0x12ac6054ea99302 0x5943744eab8962 0x59c4ae4ead85fe) (w 0x11f4232495d82ee 0x3ac626385469d5f 0x1ab4759c3250d95 0x122c5744eb58d0e)) (q (w 0x1d763ae8c9e95d3 0x151a75bc2e51121 0x38a431447a78f4e 0x3ae67118a389c53) (w 0x3aee5228a2910a1 0x45c426820910f5 0x291275eca450216 0xb0c4484ebf8b2e)))))) (q (q (q (q (q (w 0x1e3c49f81d49d83 0x399c4d88dfa9d87 0x2254448887b1d7a 0x22fc1d183a5074e) (w 0x3afc23e8ebb117a 0x37ee522859b03ca 0x58c0ed81d310f5 0x12f426388c10a9e)) (q (w 0x29142cd81e50a16 0x1e244bf878f127e 0x23045fe8b189d8b 0x388c4a68e1f03aa) (w 0xea41d5889110f6 0x24fc7628ebd112a 0x3aec45f89a70f1e 0x214475f84a70966))) (q (q (w 0x22a4522859b03ca 0x3aec45e84691bf6 0x22526fdcebf08fa 0x8941a18e4b1d32) (w 0x38bc2e3834b1c3e 0x79445f89a70bbe 0x1fc6fd83c10b36 0x214475f84b3106a)) (q (w 0x231475d88bd148a 0x22fc03f8dfb0792 0x12cc41a8ebb117a 0xd0e52288511d7e) (w 0x38bc2e386891791 0xf2446285df1572 0x22f445f89a70782 0x214475f89ed1d76)))) (q (q (q (w 0x3ae46fd4bc9948a 0x21ec10483ab1792 0x3afc2598ebb0686 0xd0e522859b10a2) (w 0xf245e4cab51189 0x12842598eb89bf7 0x9fa70fc851148a 0x37418a83cd1932)) (q (w 0x16d4534804f0536 0x17f433586710b66 0x27dc40885471a9a 0x1e1c3c488210fe6) (w 0x21ea18ac4170b46 0xc54233807f1c3e 0x12cc41a847d082e 0x230425e88c5117a))) (q (q (w 0x13cc35485cb09a2 0x27b42508bb91552 0x269c1a18a4510a2 0xc5456488c6862b) (w 0x2aa426884f3152a 0x269c1a18bb90b4e 0x21444f684a1094e 0x39ac7254315948a)) (q (w 0x77443d4e1f80fe 0x143c08083c11c3e 0x79418a8ba50a26 0x20d423e89a70686) (w 0x214425088bd0966 0x776522859b148a 0xc561b183ab0429 0x77652281dd0b2d))))) (q (q (q (q (w 0x17ac6c0822318ce 0x7744d586b10d5a 0x214651489b68687 0x18e43548d810445) (w 0x77455f85e9134f 0x18dc6f882229357 0x28a413089ab077e 0x2916428834303ba)) (q (w 0x1a9c5228c6d0d91 0x26ac1df86370cb2 0x28140ee8a2904c2 0x37621a1c8510686) (w 0xd0c330865f0bd2 0xd0e0ee8851140a 0x6d4522ccdb1185 0x1b2a1a1c343036b))) (q (q (w 0x5441a28dd9995a 0x1a142cd8ca70d5a 0x7744d78a4517ee 0x88c31c86c69cd7) (w 0x1a143568269064a 0x7741a18e6b10a2 0x3a6436581dc9d33 0xd0c73588510d0a)) (q (w 0x21444d7434383ba 0x25de4bb8a4490a3 0xc9413482a50445 0x165c5224e6b8d5a) (w 0x3aee1d583689d33 0x77275ec3671c65 0x127424b83bf163a 0xefc3428a9510a2)))) (q (q (q (w 0x774428849d092e 0x18dc2f48af0893b 0x378432f8a710cc2 0x7746368b1295e3) (w 0x194c35386c8963b 0x36043544ebf95e2 0x3afc4d386589d8b 0x308c0ee8343163a)) (q (w 0x269e5148851093a 0x88a329c6530d61 0x7743668a1d18da 0x3b1e32c85eb1d7f) (w 0x127457889a70ca6 0x1276428834303ba 0x8246ec46539d32 0x2bc62078eb0934f))) (q (q (w 0x83c3428cad1459 0x301a6ecc1dd148a 0x37641ae822317aa 0x214434282690d5a) (w 0x12544bb81dd0b36 0x291422e86530936 0x259c3ca4dd9893a 0x59c3d38a2292cf)) (q (w 0x3a644d3887a9d33 0x7945228685112a 0x22fc2cd831503ba 0x376443388c10686) (w 0x29144bb86850d5a 0x21440ee845d093a 0x1b2a18ac653081e 0x269e0ee89d31626)))))))))) (q (q (q (q (q (q (w 0x1ab41348315180e 0xd0c45f88c1098e 0x25dc42881dd0d0a 0x194c24a845d0936) (w 0x2c4a18ac49d148a 0x127613486ad14c2 0x194e0ee86850d96 0x26ac4bbcc230d61)) (q (w 0x2e0c21183bf0bd2 0x6d43298a29140a 0xd9435941b58ca6 0x6d418a46539b02) (w 0x2c720dac34310a2 0x21ea18ac9b71846 0x2cc21a1ccc303aa 0x88a428c7130fe6))) (q (q (w 0x384c43d49ab943a 0x2302589c16d02ee 0xc543564b1d92de 0x18e41118d810d96) (w 0x26dc5228e111d7e 0xc560ee81b50b2e 0x6d425284a31489 0xc5645e81b5862a)) (q (w 0x133626683031d45 0x2cc613e82751c51 0x388a266c1790999 0x27644544dd9836a) (w 0x24fc37d8343032e 0x19cc2d1866b1006 0x231c25e81630706 0x152c2a886cd0d8e)))) (q (q (q (w 0x12dc22a8c8116d2 0xd0e0ee8a45036a 0x2a4c1bd8279118d 0xadc52281dd0706) (w 0x343c11149d99152 0x26dc0ee82e105ca 0x42c44a4c81948a 0x2c4c3e64d0f909a)) (q (w 0xa6c1bd47cd9152 0x1e6c2814e138542 0x38a6108859a8f37 0x24fc5278e051099) (w 0x38a44338c3b0f46 0x12fc2334ea3948a 0xf0c4bf878b0a0e 0x387c38a87170796))) (q (q (w 0x166a25fc07f03ae 0x122c25f8ec983ca 0x23245228ea3106a 0x3a8e4e988c6897f) (w 0x113c1078867150a 0xefc11185970b36 0x26244628dc91866 0x2324522848b00fe)) (q (w 0xd8c35686851c36 0x45c44a8109109a 0x26264d781dd097e 0x2624765ce051069) (w 0x291425f8109109a 0x1ab413489a6897f 0x3b36463840f1313 0x24ec2a3840f134d))))) (q (q (q (q (w 0x6d426386ad04d2 0x26bc0ee86850a76 0x3b3e263850a934f 0x293c3898821134d) (w 0x165c7028cf3109a 0x2914714886702ce 0x293e70d8222934f 0x203c2078c3313a6)) (q (w 0x2ba410a8a59118e 0x7740d38167150a 0x72446489af036a 0x7944d3883509f6) (w 0x150a52cca450b36 0x1dcc0b887b10ade 0x1e2c233841114ba 0x1c5c27e83cb1042))) (q (q (w 0x147c0eb8e1f0e26 0x83c42681090a52 0x166c0f28a5910ce 0x291466d81dd0d6a) (w 0x1fc464848b097e 0x225225fc9a7106a 0x2f940478529909e 0x15be3d6893f03aa)) (q (w 0x33ac23286851d99 0x1c5c41a878b19e6 0x4041e081d315d2 0x23240ee85130a1e) (w 0x11f44d784bf117e 0x29142cd81e50b2e 0x26244d747b182ce 0x33cc61982149313)))) (q (q (q (w 0x262434386850446 0x165c4d781dd13a6 0x2ba24c4ca450b36 0x2324679883512aa) (w 0x165c25f88bf0a76 0x26224d3c167148a 0x6d449d8547081e 0x84c426856f0a76)) (q (w 0x12f44d38d2b17ee 0x7740d381670f62 0x165c4d781c9036a 0x15be522859b03ca) (w 0x22fc29d89551365 0x7942cb847d097e 0x84441a81b514ce 0x29142cd856f10ce))) (q (q (w 0x1b3455783be8f63 0x299c3d8895d171a 0x22fc2cb856f10ce 0x77435a853b097e) (w 0x119a25fca45036a 0x40403f8e4b1362 0x13446798247106a 0x166c0f2859708fa)) (q (w 0x15be2a8840f0a9e 0x24fc7258c171c29 0x357403f84670f1e 0x26bc67983bf106a) (w 0x103c2cd81e508fa 0x1ec65228597089e 0x1ec4342849d1441 0x29144d7856f117e)))))) (q (q (q (q (w 0x77425f88c10aa2 0x12a44c48c06893b 0x26bc0ee8e29095e 0x136a257ca450b2e) (w 0x142c40784af1a56 0x12f42a480ed095f 0x22fc5228597036a 0x1b2c1098cac8adf)) (q (w 0x152c3d886851a56 0x7244d781b50ade 0x25fc45f85971182 0x166c0f281d30e2a) (w 0x58c52281dd097e 0x23c427456f893a 0x165c23e840f08ce 0x12f42574955948a))) (q (q (w 0x15bc4aa854b18b6 0x1c5438b897f0f16 0x23040e481b503a6 0x12fc2cd81e50b2e) (w 0x22fc24e8163148a 0x34ac3d88b82895f 0x12bc084884d1c0a 0x165c46081b5117e)) (q (w 0x852257ca45097e 0x4de09681370e96 0x22a436582ff185d 0x29142cd8d57036e) (w 0x15be0ee854b097a 0x19bc3a5c2ff1151 0x2433983bf080a 0x54409586ad1aba)))) (q (w 0x4dc44a856f042a 0x1c4c1e089f70a2e 0x33cc41a8ad11366 0x152c62d84bd09a2) (w 0x11f446081c9135e 0x12fc2cd81e50b2e 0x12bc24e8163148a 0x26f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1188999232510689289),(18,8523413693231168536719),(25,1008923428546789520),(29,596751179678757247349001887889),(33,9150620989088540393569),(35,4612122900030191558685),(46,114363102224523),(50,13651072556336153288754),(82,1040445326933483655),(83,9150670557827942711496),(95,74961887142613322904313953),(105,9335137998015349260457),(106,708186330525489717430808944659),(113,85771571437601),(117,74962256289190918019350625),(122,64383048328715367900954771),(127,64078972100324597892792456),(141,1085496716705276043),(146,1085481322938507406),(155,1080974969901015071),(157,963870386419859607),(159,13577312604388663763017),(163,1072082975572320985181528924174),(171,55616380669045303061651592),(174,569517102945257196904988704902),(190,27202970889757340920266758),(199,120410281820299),(200,986405980366651538),(201,8523328107792261324935),(203,120410080764063),(204,3210107309380807507974),(207,981886983952629915),(208,123709286916303),(209,13288783958),(217,8892123369431062618246),(218,1695873),(233,1288047087694594070),(234,1288047087694594062),(235,1288047087694561294),(236,1288046537603203086),(238,2064513),(243,86871888822305),(250,85768416796697),(251,4722776328030002585614),(252,123155504037921),(268,911232676960712175905661231149),(269,222104838832168),(277,13208413748962376736809),(284,1121523314097250473),(286,1040455773166362759),(289,1085487920612253835),(290,38219138714800128892264596842663231622),(291,1013428127887089814),(295,12765561280205473407007),(300,623997044324487282064853745838),(302,255033481630407241302280388618),(303,9150666051479267893455),(308,16712106153),(310,72846303851798961763590289),(319,17531121683048928624328710),(342,1121528813870252205),(343,623978908407807981102010941588),(346,8892389092256384262289),(356,100067437764751),(359,1914056233065988110),(374,833263249520951440),(376,1080963428250878096),(386,17531416866987303042629638),(388,837771247731761298),(394,1056846),(398,88521223381088),(401,16980025523),(417,37555234682956002344125157172977197070),(426,299606879753503323454850826265),(427,2103172047373022330904),(431,1139547611097522389),(432,136905372393641),(437,136351858475181),(446,8080583695185146691626),(475,220457719136328),(483,71032472508611137922777223),(493,1085481323139809415),(513,1121514518809747640),(517,1049431081818857606),(527,32039412254177976394047494),(543,119857237205085),(549,12765583798204147130397),(552,1053962723422486667),(553,62871706699349633019265160),(556,138554573168781),(562,1504246261309063238),(563,1504246261309063182),(564,1504246261309030414),(565,1504245711217672206),(566,8080619775119389679770),(567,120410080551071),(568,102261762416683),(590,1080948581621948447),(599,1080981566970781727),(607,1080934835176464415),(614,441402796227911699),(631,28110329535413350150782982),(632,112443752373287389384572978),(639,316941969902793790093026131999),(641,1540279456911474758),(642,12617969311018801217558),(643,1540279456911474710),(644,1540279456911376406),(645,1540278906820018198),(660,442414),(663,1837521980254421017),(666,1103483625746530456),(672,1558296054712647754),(673,1558296054712647706),(674,1558296054712582170),(675,1558295504352788506),(681,120410080493651),(682,1058466323049431179),(689,1837521980522823709),(691,4722776342873476685846),(693,29017651170518961222123548),(696,7859263322892843270280),(697,100949106403997718168330257),(698,67797402372312750923445173886997069834),(699,10551974491763392094230),(700,1058460275534192779),(701,264946977058585738679398121486),(702,86441553675605619815735313),(703,86441406191725022686732313),(704,26599578080272879938953242),(705,4722722284834474115089),(711,12987084341976316444752),(712,12987084341976316444704),(713,12987084341976316379168),(714,12987084341976047943712),(726,986403780941152395),(734,128106460790951),(747,626446022704158281875865084041),(749,69521278376644494559953030),(758,1085484072322023622),(759,76473745650164370754699433),(761,8302021239699354034383),(762,11585118260681968443421),(787,61147003124512628533347499552801423432),(794,1058458625931321514),(797,1121528812594897041),(798,76473708756678421285077164),(799,9298244509316563935374),(809,9187523506978356928641),(814,1085497266528452713),(838,1139547061341356205),(839,1117027412192166038),(843,7708187196958688130282974519984208),(853,1139547610493149365),(863,63140926257732844179407098236942032968),(871,123155906789409),(873,1616823056242884630),(874,3473536),(881,213856219643910),(882,8486466158039661658246),(883,216055242899462),(884,26296202859679909463449626),(885,213308745809960),(886,222652312666118),(887,224851335921670),(888,224853617901608),(889,15100797083),(890,3449143),(891,16712007797),(892,3514655),(893,3547451),(894,15704318051),(896,3350797),(898,3514641),(899,3547409),(900,70730241067229276640829587),(901,3547417),(902,14020088509750865256508),(903,162181455118376),(904,316941969755170267668999782422),(908,4427475311459307946008),(909,7261726632732959085979889155498082),(912,3318049),(913,216057524879400),(914,218256548134952),(915,220455571390504),(916,216059672625224),(917,3539072),(918,229255959691314),(919,203426094538802),(921,162179173138438),(922,3350823),(925,15705358435),(926,986406525961584774),(927,4722830383870988599310),(928,24181431311148993462222862),(929,3547439),(931,203421664428114),(932,75264192001658714507755542),(933,12482699315),(934,129207784136843),(936,3547447),(937,9298276032309361516649),(940,139104396075125),(941,3416379),(942,35062206468091818094813210),(944,14314948153214964662301),(945,13872496542762679066649),(949,130307833077937),(950,916110691831119367050493263912),(951,3099395317538511470598),(952,3187015),(953,218258695880776),(954,2990435),(955,222656742391880),(956,224306009833544),(957,3318099),(958,1058460275534078091),(960,6774587278111916776881606179225670),(962,3383631),(965,3481935),(966,3514703),(968,3187027),(970,10551929453568162258970),(972,3383639),(973,4280086026248449048646),(974,316941969902793790644660994070),(976,3514711),(978,124829265653040831970082903),(979,1292583126337929242),(981,3514715),(985,563003285842886688),(987,37782916796570231252451357),(988,13577312604388730871887),(989,3514721),(990,3579060201952221806617),(992,4722762847470307696671),(993,4612122917624390877215),(996,3837386691974779158578),(997,31435871780660140250316814),(998,4564002723179489224994332432891951),(999,2941275),(1005,14094090326),(1006,1433630),(1008,3481963),(1012,33853944816845430664527933),(1013,37480832969660159670714408),(1014,76171182131347190535864527),(1016,3481969),(1017,3416427),(1018,111526358554691710335696904),(1020,38690238436163497958539314),(1021,1135043456143368222),(1022,35062833747485956266975279),(1029,100949254004974105169363023),(1031,126458200178759),(1032,3449191),(1034,623996742093032377856596467912),(1035,138548934877277),(1037,68727597662268),(1038,576529479565672540),(1039,508960090381549647),(1040,3416411),(1041,15200693646216236204092),(1042,3440768),(1043,11585118278274758623261),(1044,4722830403664949731407),(1045,126455515504777),(1046,1008893188151312417),(1051,927828394320977935),(1052,708167595791243854139286085654),(1058,9298140877039728304144),(1059,963870386419859479),(1060,963870386016215063),(1063,1499182),(1064,1292592473864724554),(1066,8855491084563197567006),(1068,1531950),(1069,8855148809893817745441),(1070,1117015863091470423),(1072,711654509138894875),(1076,4178636939805184104210838994542614),(1078,1135030266030686301),(1079,15101198369),(1082,109412398870107956041179215),(1087,7637672709877644050571),(1095,6715398548333900587023),(1099,7600878300365559554063),(1100,1630414672786972714),(1109,7600896314764337471503),(1110,9150593984536695742522),(1116,12987016787981636984849),(1130,8043744286519219970071),(1131,129665559276916373820473366),(1133,9150666047630171045977),(1134,1117015867252736089),(1135,9298167937122211668057),(1138,9150670557278186627245),(1146,12323393359143632035854),(1153,129207314407563),(1155,95667176218673),(1156,12322934001327489499206),(1157,113813011112078),(1158,1499166),(1159,11142342353119804121105),(1160,10551947470165694996502),(1161,1058459725644046478),(1162,1058459725644292241),(1163,8264979067335235330075),(1164,13872496542763753201752),(1165,6369256027706776000641441565368346),(1166,3383424),(1167,36573880323514957748928556),(1168,576527280542253112),(1169,563012083009585200),(1170,576514084792041504),(1171,576514084523606048),(1172,8855148803293056737310),(1173,3481959),(1174,576519583088295974),(1175,544999334170386520),(1176,129207314825423),(1177,9150666051479267770566),(1178,118211460325511),(1179,118211594117258),(1180,132502963200105),(1181,12766200861180406939674),(1182,116562259992721),(1183,3547423),(1184,129758144512043),(1185,11142297321521979711530),(1186,3506304),(1187,114363101986887),(1188,12987016787981636935697),(1189,118210788794503),(1190,10551947470165694996494),(1191,11142315338119512449038),(1192,1013423728900579470),(1193,14020088512500382261301),(1195,10551974489564368805902),(1196,1139543212648366288),(1197,1139543212648317130),(1198,851248505401106459),(1199,132506252337312),(1200,7674750867052342616200),(1201,120407060603014),(1202,2892123),(1203,11621840609843316252698),(1204,3099395317540793450536),(1205,576527279736946744),(1206,1121530463741853896),(1207,120410416455834),(1208,3481903),(1209,1396217593001721878),(1210,1085491219147604166),(1211,1121528813937361065),(1212,17833685210871661313736710),(1213,136901547139241),(1214,120407194820742),(1215,3449175),(1216,1292580927314640918),(1217,26599578080260235488083990),(1218,2547999),(1219,4722830383871055749134),(1221,1396148323769171990),(1222,9150593984536427307062),(1223,2892119),(1224,3416445),(1225,213310893555784),(1226,188574029463602),(1227,120410416038027),(1228,120406859243667),(1229,111838994896593676959309922),(1230,120410952876179),(1231,932332543839166598),(1232,87420973473870),(1233,1414163272303042586),(1234,4219253764885110406635521900691482),(1236,9335174032310597918945),(1237,139104060014760),(1238,968388282987126926),(1239,16644964481),(1240,2744607),(1241,24181431293125797785845777),(1242,1139543210634641553),(1243,16644833409),(1244,62871780463815627174445190),(1245,576511335945879578),(1246,64685131804301781553561614),(1247,120410617798795),(1248,14630445139),(1249,13208413754460270542886),(1250,1053929181136314398),(1251,1053965465020031072),(1252,118211795402899),(1253,85770296074299),(1254,9150670557827942449320),(1255,8486340030308973068315),(1256,576478346570022926),(1257,139103993151661),(1258,1080987070167130256),(1259,1040445877024571527),(1260,777494657245019666799711871002),(1261,15100797081),(1262,3449203),(1263,70730204160228680669446282),(1264,75264524642109967161540760),(1265,1711436585998450748),(1266,986406530055766216),(1267,4722911480553876947000),(1268,118208171532426),(1269,113808983597127),(1270,132506252378321),(1271,1918659564040838266886),(1272,32340684347767820887670790),(1273,13208332681418425950255),(1274,936862532081139847),(1275,3416435),(1276,11142315338119445266446),(1277,1666400589724663858),(1278,945838393240854617),(1279,138555177107668),(1280,1396148323836420118),(1281,120410617634975),(1282,132505379938511),(1283,8486466158036507517062),(1284,4612231004014038630429),(1285,1058466322848465038),(1286,129207784038539),(1287,111225640025575111036100625),(1288,1139543212648317098),(1289,15100797079),(1290,16980541501),(1291,16979501117),(1292,139104597450987),(1293,120410617634963),(1294,16980476085),(1295,134704537428114),(1297,86441553801710807428620317),(1298,4280131072690821414986),(1299,4722848401019082522671),(1300,16175079631),(1301,1058466323049865370),(1302,139104932765884),(1303,968390482010407062),(1304,118207903088787),(1305,1302586),(1306,136349642858551),(1307,16712106089),(1308,1302574),(1309,13577366650333239574576),(1310,1040449725315760270),(1311,114363102093451),(1312,123709018071197),(1313,968390482010407111),(1314,16107962497),(1315,12987016787981636993041),(1316,932353984919879819),(1317,129207314784410),(1318,1058466322915647686),(1319,1139547606466494617),(1320,15235342503),(1321,10551803340134145040406),(1322,68727597629496),(1323,576514084792107040),(1325,563003285842837578),(1326,27506161805062804009533446),(1327,127007620407462),(1328,16980541613),(1329,1053962723422486732),(1330,16926990841650492131688462),(1331,1080987619922919581),(1332,916185040805901156987932467227),(1333,76473708761182573218447534),(1334,13356005721448725102666),(1335,62871485144761566481203340),(1336,1121528813870252208),(1337,316941969755201819257287737366),(1338,23879015370781403396653070),(1339,64987548258139110620332170),(1340,8523382168583599734931),(1341,900821639964467334),(1342,1139539913509396685),(1343,1139539913509298381),(1344,12987070831177098764368),(1345,1121528813870096557),(1347,1085494518957400233),(1348,12987052816778052313120),(1349,1035925232752582790),(1350,576493741612089370),(1351,3408000),(1352,8634058125577939419334),(1353,76473450479738993235148974),(1354,1121530463809020113),(1355,576493191252230170),(1356,576491542320398358),(1357,4722911466257004249113),(1358,14430126215),(1359,113813010128967),(1360,114363102478471),(1361,932356186828890247),(1362,1139544862251368652),(1363,1950088878576943126),(1364,1035946125889749192),(1365,8486466158589753508040),(1366,120410617421983),(1367,15906644173),(1368,13208413754460270772294),(1369,136904701657257),(1370,8560329705974331457736),(1371,1040455772629557383),(1372,136905574195431),(1373,94904624852840169098043423),(1374,129207314825421),(1375,1121528814205788361),(1376,100949475365906288218857546),(1377,891425031574052344718489616454),(1378,1612416766616289350),(1379,11437373169657520209951),(1380,8707921672962785788108),(1381,851282595832750218),(1382,127008023134415),(1383,1121528814205984976),(1384,10551893412126692425745),(1385,118211795427475),(1386,1842020078430904330),(1387,123623216985036756824997898),(1388,26297235985448724523532298),(1389,3911169165215450349574),(1390,123709018054801),(1391,720663361888641039),(1392,70730683811605592086405254),(1393,14698102867),(1394,14697521179),(1395,576478346570055702),(1397,184175983083602),(1398,4722722293080878473238),(1399,13651576987534247272498),(1400,1558357077608030234),(1401,940939013525417482114432458781),(1402,114852675792873177769017395),(1403,1121528813870399654),(1404,9298240006267967471818),(1405,8671010166567827783815),(1406,12618009843415447429145),(1407,27506272508047443628711954),(1408,203426094669906),(1409,297137346941367964621597106216),(1410,576493741612023834),(1411,76473450479738995181469900),(1412,129207314809039),(1413,123709488152735),(1414,968358042658816138),(1415,37783396502006285545832488),(1416,563012083009781840),(1417,1013398432951787547),(1418,30830486416546749686562822),(1419,9335174029561348923596),(1420,14698561563),(1421,14698496027),(1422,113813212053594),(1423,14697521227),(1424,76171182131347190535807180),(1425,75264524642109967228846280),(1426,14429634643),(1427,16711614581),(1428,139104396075189),(1429,139104865845460),(1430,3039579),(1431,7627077366491404415415201427030088),(1432,2515296122368783587787465577086982),(1433,179771359182854),(1434,118211594150041),(1435,203424885522482),(1436,132503232192657),(1437,113652604392412726822567977),(1438,14020088512500718198876),(1439,119861197570246),(1440,127008224501961),(1441,1085494518957662409),(1442,15089792453708613804042),(1443,203424885801010),(1444,14430126103),(1445,827043686533867342118183862342),(1446,1121523315976626377),(1447,851282596570955932),(1448,132506990485680),(1449,127008022667399),(1450,118210789040281),(1451,9335137999114055860430),(1452,1504253408134668358),(1453,123624987840968476690931730),(1454,139104865845459),(1455,1085497268139172013),(1456,1139547061341741268),(1457,1139514621117661341),(1458,37480131907821365445066780),(1459,222108463186019),(1460,1085496717980950733),(1461,986406529451401350),(1462,846849518089030855946956030024),(1463,986406530055225478),(1464,14429634631),(1465,1630361895557636173),(1466,198465338834984),(1467,1058470171273437386),(1468,127008761258150),(1469,132506990739537),(1470,127008022642823),(1471,9335137998014275797193),(1472,118207768879242),(1473,120410886275274),(1474,129207314858189),(1475,1085481871217631337),(1476,576511335945920538),(1477,13577366650333038387277),(1478,119861197545673),(1479,14429085719),(1480,576493741612130330),(1481,14698102859),(1482,139104865886413),(1483,8634062632476437233868),(1484,32038452888361113923944458),(1485,127008022716551),(1486,8560329705972183711912),(1487,139104597450957),(1488,127008023060630),(1489,16712106041),(1490,1135044011470151891),(1491,1121528813870399662),(1492,14698496083),(1493,1540278906014392339),(1494,1085496717980852429),(1495,132505379938449),(1496,71032730754029767500349595),(1497,1121523315976560841),(1498,127008022913159),(1499,1540281106246066246),(1500,138555177181385),(1501,1121498024121827481),(1502,120410617389203),(1503,1053968765232398374),(1504,139104597008565),(1505,139104932552885),(1506,138555176919241),(1507,56831271407087194713720835609845137439),(1508,8560307181378587918438),(1509,70376529608786),(1510,911193692718559914615343013959),(1511,1612416773058781222),(1512,13208990287230585585702),(1513,139104060022941),(1514,139103992914077),(1515,139104932921557),(1516,1139547611097555113),(1517,6752269527285920612497),(1518,1139547611365474472),(1519,8707921672962785788105),(1520,15101173963),(1521,139100905865373),(1523,130306826453197),(1524,2974049),(1525,53199119357155448965939336),(1526,138554908500148),(1527,100949475365906288218857486),(1528,120410886234317),(1529,8670987639222433071242),(1530,136351656902713),(1531,1139547611030405333),(1532,9335174029561080414408),(1533,1058459725174284427),(1534,1121528812528042168),(1535,932325396946477190),(1536,113809252556943),(1537,1139547611365736648),(1538,1103511116020621519),(1539,9335174029561348849864),(1540,626472924366164547869358022856),(1541,1139547610761756872),(1542,1666400588180938805),(1543,12765561280206010277917),(1544,1139547060938899656),(1545,119861197529289),(1546,14429577351),(1547,10551929453568162258958),(1548,12765561280206010277919),(1549,1612398074985767010),(1550,27808651527885493341773846),(1551,9298244509318241714379),(1552,1058460275534569670),(1553,1121528812326559913),(1554,86441553801713007995387935),(1555,130304208887976),(1556,15089576277628300705802),(1557,13355924648406880313355),(1558,1040449725315375251),(1560,136904768299161),(1561,136904701190297),(1562,932356186829086859),(1563,130306356682952),(1564,936862535436583047),(1565,1540281106246066198),(1566,5903674262249538740366),(1567,12322934001327489499150),(1568,111225898316026437949849648),(1569,139104932528309),(1570,16926990841650492131713038),(1571,86446239585456102966550542),(1572,116008611299462),(1573,116009685147786),(1574,118211392749703),(1575,579421832554398342737652990090),(1576,1116992771535577142),(1577,1842004685268148230),(1578,1824007878944710662),(1579,129206643695786),(1580,123709018022033),(1581,14698496147),(1582,139104596959389),(1583,1044962122311000233),(1584,71032730812578762820239498),(1585,123708950970513),(1586,846764701413171340),(1587,16979992749),(1588,108202698242195238399959087),(1589,13355929156954645700650),(1590,1139543210836074669),(1591,10551947455322220896270),(1592,1040448076048335047),(1593,8523382166934332694682),(1594,968388282986668167),(1595,113811198722191),(1596,4280113056093288677446),(1597,136904768422005),(1598,118210990121095),(1599,896344759033901351275193958474),(1600,1062972669241450625),(1601,114852675792886373519163437),(1602,9150404799263593086998),(1603,8523413684433464967302),(1604,1396148323836420134),(1605,6789122481387425939603),(1606,8892339564757392293904),(1607,1040445877024710791),(1608,1040455773166624934),(1609,7932820613957418115208),(1610,69823804979453883109982342),(1611,203423811911730),(1612,31131758528153741401669642),(1613,1666395640982986834),(1614,981870484633411611),(1615,13651113082135461191735),(1616,576487143736950822),(1617,8560325134194445836313),(1618,124808462950539),(1619,127008023109782),(1620,128107534688406),(1621,13060772240176380764199),(1623,120410080534685),(1624,963870386017198219),(1625,8486511180284925698087),(1626,11585118260682304167978),(1627,123709286899872),(1628,30829600828698431366184966),(1629,12617969311018801094687),(1630,129207784546474),(1631,4722776353871411855374),(1632,12987016787981905813536),(1633,123155906691105),(1634,8855274911783164182555),(1635,106390195055573522660458525),(1636,1085496717980573866),(1637,26296202859679909463449614),(1638,1139543212648112304),(1639,113257281757265),(1640,13577731441903123890273),(1641,113260301246479),(1642,164378196393990),(1643,119853948723275),(1644,8523413693231168536710),(1646,127008760971335),(1647,1139539913509036205),(1648,1080977166776893528),(1649,132505178595344),(1650,9187428909396083916950),(1651,8265123232005697019962),(1652,1139543212648366256),(1653,12322906976431257542726),(1654,76170812682995427789340716),(1655,1035927977034801206),(1656,7933045807683017572498),(1658,120410080518283),(1659,129207314391179),(1660,837756402579759239),(1661,13577348635934797389872),(1662,7416311777694326096017),(1663,1121528814205984944),(1664,1049465722005807314),(1665,7490215850328657715346),(1666,231453774987314),(1667,16175079636),(1668,139104932765865),(1669,139104932921525),(1670,1139544862318485692),(1671,100065759387671),(1672,69520835506141548071215146),(1673,11585037196439035723823),(1674,120410617634973),(1675,69521278376647797188968648),(1676,13355929156955920621615),(1677,9298140884736309698590),(1678,1121523315976298665),(1679,255041945181199821217651351566),(1680,1058466322915647630),(1681,1013423729169260689),(1682,14905478146905801613352),(1683,1049465171444646094),(1684,5829855740962542395422),(1685,1080981022584717456),(1686,134704805863570),(1687,8670879544034477555811),(1688,8892344068353730928655),(1689,139103993176252),(1690,8486430102296889712670),(1691,1139545409590984885),(1692,1612347497450889254),(1693,129207314800794),(1694,981899631557959818),(1695,118211594149912),(1696,139104396075196),(1697,8855450578560132645008),(1698,8707921672960638042284),(1699,9298240006267967209642),(1700,8671005660219421343883),(1701,10551803352778528759833),(1702,13355924648408021327914),(1703,3874072990348069928984),(1704,128103306305670),(1705,1666456664482209879),(1706,13872496542763753201720),(1707,120410080764061),(1708,111225787599529898527817745),(1709,12618117932005862875158),(1710,136903225057464),(1711,8855148803289835233310),(1712,13355924640160543039530),(1713,15052930516600733884422),(1714,544988887132012576),(1715,75264524642109965081100456),(1716,8633913996085943459883),(1717,544988887400448032),(1718,28455182449),(1719,86445058993852977741291542),(1720,7896044219949998620695),(1721,1085495067438088337),(1722,63145347830456800377835441619514777626),(1723,100949106358957323512569887),(1724,11437373169657520111647),(1725,316950431165883833704062992415),(1726,11437247068317056942099),(1727,1819518574713471015),(1728,134705208270977),(1729,131951059410991),(1730,747786514375139103323181146126),(1731,1080965627274182828),(1732,594274089419844137426158207116),(1733,12322888959833724805134),(1734,100949475365900790123339790),(1735,1824026575072108616),(1736,8671005660219421368459),(1737,9298240006267967193133),(1738,1837537373954220104),(1739,1058470171944239243),(1740,10847144907794660253719),(1741,15089702393262884872232),(1742,1842038771873669164),(1743,123617277286611945135743031),(1744,4722803382066648186909),(1745,833266548458487961),(1746,114363102445583),(1747,1040445877024596103),(1748,1914089222441812010),(1749,106390084321065885076029457),(1750,129207314800787),(1751,299610809242095478857383075846),(1752,576519583088328746),(1753,1058466322915647623),(1754,7600842271573506523158),(1755,1751932692720738310),(1756,127008760971369),(1757,1085496717511073962),(1758,4722803382066446860314),(1759,1751930493697449994),(1760,792729752825872427),(1761,38689205305893830237872153),(1762,1121530461124231337),(1763,891425031574052344718489354278),(1764,1121523314298642585),(1765,1058466322848104531),(1766,11437526291494759424041),(1767,6288294709540321106910483858055195),(1768,17833574498879822037737478),(1769,86446239585456102966550550),(1770,299598718729367594470465421318),(1771,1121528813869989997),(1772,79173494628367),(1773,9335174032310597722319),(1774,1000367381845491118793814278184),(1775,1823983689688825871),(1776,1139543212648169648),(1777,132506251952273),(1778,132506251927697),(1779,1085495068646301872),(1780,1058470171944501387),(1781,129206173704365),(1782,76171182140359338062487722),(1783,72845455256526777952116878),(1784,139104060121269),(1785,4722875442959758254112),(1786,626472924403067052012930293960),(1787,7416419864085382987921),(1788,139104932561077),(1789,574472490433358989129492848711),(1790,1010267275345448851108805279782),(1791,86441553765684210439553055),(1792,123708950945937),(1793,109415461452963107158966287),(1794,15100747921),(1795,1135026959375073312),(1796,9298276025712023183453),(1797,1085494517682217105),(1798,2842752),(1799,1932092624492609558),(1800,1121528812259319953),(1801,1414190210337841178),(1803,86871619936289),(1804,136901345615989),(1805,139104932503705),(1806,70126220951324129169359015),(1808,1062978719373934731),(1809,113259361722383),(1810,11142761241211866308646),(1811,9335137998015349203089),(1812,15100780689),(1813,9187523481139364069520),(1814,596758433823993266230007300240),(1815,136905372786872),(1816,79167052046361),(1817,1121498023584923801),(1818,94909975052706117683920943),(1819,9334831712004035788945),(1820,6863008500583537827867),(1821,7563885732483294199953),(1822,7859033637662647066764),(1823,55617266144289887205113992),(1824,139104597016685),(1825,62871780292669494613074056),(1826,7859141725703172726934),(1827,7859159740101682208908),(1828,13651032017342168522807),(1829,10551893412126692392977),(1830,1824007880823758854),(1831,792727004046802990),(1832,5903665253400882323595),(1833,240187269025021027455676391430),(1834,936862535235281035),(1835,1121528813870047385),(1836,11142761248908380553254),(1837,98967926169768),(1838,128105185681579),(1839,13208350699117684908079),(1840,118211795673235),(1841,118211393020039),(1842,123705595469969),(1843,12322785372643577421855),(1844,106390194929469433955590176),(1845,136905573769387),(1846,83569393541151),(1847,8855486620552029077654),(1848,139104932520117),(1849,71032730817082911062605962),(1850,10551803340134145040398),(1851,15089576277628300640262),(1852,9298140900131283918875),(1853,846763051541692443),(1854,986403780672331915),(1855,28110587807869520008265734),(1856,1035937327380496551),(1857,11142090152090762821673),(1858,8744535901645330137228),(1859,9187564045425672847533),(1860,544988887400505424),(1861,2351232),(1862,7896044216647773003834),(1863,435805674616520401644369838214),(1864,576477796478664718),(1865,5903674262249404506251),(1866,1139539912234213546),(1867,4722848400468722704410),(1868,225331384312115152915699851293),(1869,1540350925234429974),(1870,83565098557457),(1871,79172421165135),(1872,8634058125027579117706),(1873,139101778321514),(1874,7261726632733180496448369571192930),(1875,16912425077),(1876,26297162157915291007500302),(1877,9335174030111238922385),(1878,26296313544650700127199261),(1879,1504317179809054790),(1880,1558295504688332826),(1881,139104596992181),(1882,16980582581),(1883,132503030800430),(1884,113260369149967),(1885,833264898385633432),(1886,136901614207129),(1887,1085497266528387201),(1888,1360182748199043086),(1889,1508723469435748366),(1890,1121523865597943937),(1891,1121528814205796481),(1892,1843233),(1893,15100747792),(1895,1540281106178818070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc0318549126d 0x12fc460849d095e 0x10160da8e24826f 0x291409b86f310f5) (w 0x12be09b87dc893b 0x147c687880f1379 0x1bbc3bc83ab0b8e 0x11f445f84db01a2)) (q (w 0xfbc6958209109a 0x113c25c84070802 0x6d44488e230b2e 0x2c2c522859b0416) (w 0x894018806b00d2 0x1c1c20280b50166 0x388c233878f0e86 0x153c2578891120e))) (q (q (w 0x113c25c8401093a 0x11f446481b5081e 0x81443381e50b2e 0x82c41a8209109a) (w 0x4dc43d8a450b36 0x21ec522859b08de 0x33ac4634031826e 0xa943af860f0f16)) (q (w 0x1b341c1839f06f2 0x5b417f81dd143a 0x219c23e88c11152 0x2abc59f83c1040a) (w 0x34ac0188b8d077e 0x4dc43d859b0416 0x1a65228597036a 0x1ae0da8eb908d1)))) (q (q (q (w 0x4dc43d83a700d1 0x4dc43d83ab112a 0x202c2d18aea80d3 0x4dc48640d1898e) (w 0xe0c0b6875c88df 0x1b1c36688a90ce6 0x81443381dd074e 0x21ec44a8a450b36)) (q (w 0x11bc01888c1026e 0x171a237c069117e 0x1aa43438ebb04b6 0x8242f284011aba) (w 0x7742cb859b0972 0x4dc43d89af036a 0x192a24eca45155e 0x241c202866b0b5e))) (q (q (w 0x1d0c4fb87ef1122 0x1e3c3c38785075a 0x20d4245867300d6 0x192a202c613098e) (w 0x1e141d687ef120e 0x101435485cb00d6 0x184c24e88c5101e 0x21ec4d781b508de)) (q (w 0x22fc01888c1026e 0x232441a848b00d2 0x1ae105859a80d3 0x291409b887b00d2) (w 0xeac12d824080d3 0x10042e383ad1aba 0x1014564420b880e 0x2e3435488bf101e))))) (q (q (q (q (w 0x169c46288c11192 0x10dc21c80030416 0x113c1df84070062 0x1ac0da8d2b00d2) (w 0x29142cb813710f6 0x8142cd4031935e 0x16e41a586d280d3 0x2aa411785a30806)) (q (w 0x231c2d48ba7118a 0x143c1e08891036a 0xda209bc5130202 0x2aa455c8e2f0d0e) (w 0x26dc09b8b7f17b2 0x144c09a88951426 0x7741d688bf166a 0x131c25e8031036a))) (q (q (w 0x90669386a88417 0x2c4c51943699572 0x4da201c9b70b36 0x4de44a81dd16fe) (w 0x33fc5418baf05d9 0x4dc5548acf1c5e 0xda434283ad0d9a 0x144c09a81dd036a)) (q (w 0x2304556859a826b 0x2a543634137936e 0x165c237c685080b 0x4dc0ee849d9a0e) (w 0x12be01884bd0416 0x31b4154863b1c59 0x28743668685073e 0x2d5c0da81dd0d8e)))) (q (q (q (w 0x152c2a78a030306 0x1aca25cc1dd036a 0x12fe0ee8d811be2 0x4dc25784b91181) (w 0x82e01884bd0416 0x12be4db84b90061 0x231433985a31449 0xeec26d8b430d52)) (q (w 0x26dc2d488c70c26 0x18dc21d8007081e 0x10ee0da81dd0c56 0x18dc21d8bd7077d) (w 0x1aca25cc1dd136e 0x1a140cb86cb169e 0x77465789b7077e 0x15be35489b68a3f))) (q (q (w 0x231444a87fd1121 0x2d0c1b088a9075a 0x1a1c5cb8223032e 0x147c1dd856f0ce6) (w 0x26dc0da85a90972 0x231c31b86390c26 0x1f220cbc1dd0c56 0x22fc45483c905fe)) (q (w 0x13445e185a3112a 0xefc11188c50756 0x172c2f485eb0bbe 0x18dc31588c7032e) (w 0x26dc10580310c72 0x9720cbc4af03ba 0x16d430180dd00a2 0x24ac3f089d906ee)))))) (q (q (q (q (q (w 0x9e440187ff0df6 0xa5445488910cd6 0xe0c1cb83ad0b46 0x1b3433988c70446) (w 0x23145cf8b69143a 0x17ac2ef8c0b0b4e 0x7744db85cb0bd2 0x7745af86cc84bb)) (q (w 0x119c6ec8890852b 0x196c23e8baf1902 0x1ffc207878b0cb2 0x1a141cf866f195e) (w 0xbfc36386cd0ce6 0xa541118361112a 0x65c12e84bf1152 0x7744db80310416))) (q (q (w 0x2ebc7154197874e 0x1b1c36686850552 0x196432d8c8103ba 0x136212ec9b70062) (w 0x1b1c34284af9a2e 0x65c0da81dd0973 0xc412e85df0bd2 0xf34726425d936e)) (q (w 0x1eac40485b30a8e 0x1f7c3f186831022 0x22a42d185fd144a 0x2314270830f1786) (w 0x17ac2ef83bf0446 0x77435a85cb0bd2 0x105c4db86930062 0x1bdc51244bf918e)))) (q (q (q (w 0x147e4db84170b46 0x17041df83dd09b1 0x16a428f88c506be 0x18dc31588c7097e) (w 0x77412e86130c72 0x23044db820b0062 0xeb45d3425d832e 0x1b3226cc62b0b52)) (q (w 0x33fc13082230552 0x177c34386b109b2 0xc44db81dd1572 0x2c1c2278ec689b3) (w 0x26dc0da81dd0c16 0xaa432e8c788adf 0x22fc33982230792 0x4d436686c7143a))) (q (q (w 0x231c2d1820b03ba 0x136446285a70ade 0xc40cb89b704ba 0x22fc33980d08c97) (w 0x11f4068c1350d8e 0x231446081dd0c96 0x13642d3856f118e 0xc40cb89b704ba)) (q (w 0x230406881dc826b 0x169c2b788c7118a 0x65c4db825d09b2 0x4d42f58b7b0062) (w 0x22fa068c031136e 0x20442d983c906d2 0x17f42e586730fbe 0x105c2d1851f144a))))) (q (q (q (q (w 0x344309862b118e 0x230412e84d9118a 0x6d40ee89b7032e 0x165a068c20b0062) (w 0x341c01841358ca2 0x4d40cbcbd701a2 0x4d60ee803101a2 0x2b3a0cbc19703b9)) (q (w 0x1f3c2a3425d93da 0x26a436343698b66 0xc40688135032e 0x13ec55a413583ba) (w 0xe9c3e64197836a 0x3442cd83ad1122 0x231c3098383082e 0xc450c86c70d96))) (q (q (w 0x151a26cc8c103ba 0x19ac40087ab0806 0x2c1c46384170b46 0x82c0da85ab0b4e) (w 0x23040ee8031172a 0x147e26c8673026a 0x28ca201c1350805 0x1b341c184030eba)) (q (w 0x23041d588950ce6 0x65a201c1dd09b2 0x147c46284030ca2 0xc406884ad0b52) (w 0x147e50985128807 0x27b42798403117e 0x100e26c80d10062 0x22fc6878a011465)))) (q (q (q (w 0x19ac40187510a3e 0x100c2798b070b42 0x22545fa859713da 0x82410581b50756) (w 0x34409a8b950b36 0x136433981dd0062 0x24ac3ea8ac28413 0xff420987ff0e52)) (q (w 0x1e6c512866b0d36 0x100e2d183c918f2 0x16e42ff82bd1471 0x1e2c49587e11b16) (w 0x1a5446544d98792 0x100c26c879f0a06 0x82c32183c90b46 0x2312105c031026a))) (q (q (w 0x184c328820b032e 0x1b1c45f88c70b52 0x138427984d11432 0x165c683847d095a) (w 0x4d4104853b026e 0x34606881dd0062 0x298c4638cd708cd 0x1c5c279862b0f16)) (q (w 0x1fc72586cb0d9a 0x12cc10a88350732 0x22a42cb8d0708fa 0x7940da8b951402) (w 0x77401889b70b36 0x2254426810717ea 0x165a09ac0d110f6 0xc409bc8350966))))))) (q (q (q (q (q (q (w 0x1d3c37c8e4b136e 0x21ec4268107026a 0x26dc2cd81e501a2 0x13cc2874135912a) (w 0x105c0cbc8c71432 0x1c5c1e0878b08ce 0x23040b38c6f1366 0x1fc0ee859b03ca)) (q (w 0x11f468380d110f6 0x8264db80310b2e 0x58c23389b115a1 0x13442a5854f081e) (w 0x165c683847d0412 0x21ec41a886700fe 0x84c10781e501a2 0x8264db80310b36))) (q (q (w 0x11a420b83c1032d 0x253438b878b08ce 0x11f468381e510f6 0x166c06883a31152) (w 0x26dc10481350b2e 0x1b3209ac1dd0062 0x13442a78b57036e 0x20d403f81351182)) (q (w 0x165c68384b3042a 0x34443d81b50412 0x77401889b70b36 0x58c7618466826b) (w 0x65e2a5854f081e 0x6d40b18dfb1365 0x12cc41a8135117e 0x1b1c3288a190b52)))) (q (q (q (w 0x11f4256819709e6 0x27b4068887b03ca 0xc40ee89b70b36 0x266c2d18bc8836f) (w 0x119c3c387f313ee 0x19440db8551081e 0x286436385a9118e 0x21ec0da819709e6)) (q (w 0x11f409a81e501a2 0x27b40ee859b095a 0x219a0cbc9b70062 0x42442681b7841e) (w 0x7944db81d718de 0x2c1c3398d528413 0x119c20b88c71432 0x1c4c38b89f70f16))) (q (q (w 0x129c0cb88c10412 0x34443d81b508fa 0x77401889b70b36 0x26dc2cb8135117e) (w 0x65e1d288a8826b 0x21ec09a807f026d 0x4d60688031136e 0x25fc2a381d10a15)) (q (w 0x202c3c387891042 0xda209bc4170792 0x22a40bb84c70b46 0xf2411184171786) (w 0x172c2f58639118e 0x198432f8de1118a 0x4d401881dd14e2 0x4da104c0d110f6))))) (q (q (q (q (w 0x286446288c7098e 0x11f45d7868506be 0x224441a82e70412 0x21ec460808f00fe) (w 0x4d4068803103ba 0x8262378bae826f 0x82e018813503ba 0x18e431b84bd097d)) (q (w 0x197c6f08d270c26 0x6d40ee8a710cc2 0xb9c10581350062 0x23c03f8891106a) (w 0xc443d88c1117e 0x77424e813701a2 0x2ff209bc1350062 0xefc11184f31d66))) (q (q (w 0x17a42f5863916ae 0x26d40da86610cbe 0x224403f883505ce 0x4d409b887b011e) (w 0x8240ee803101a2 0x4d443d807f106a 0x4de0ee803101a2 0x4d401885e90cb5)) (q (w 0x88c6338ccc8413 0xeec2f486ab172e 0xd840ee81b50772 0xa52105c031026a) (w 0x77435582230c72 0xa56018813506c2 0x23142d38eab0685 0x82c14a85df0ca2)))) (q (q (q (w 0x4d401883a91122 0x2ae21b4c1dd026e 0x231462d854b143e 0x1e2c2338d8b081e) (w 0xda444a8c170e2e 0x4dc09a803108fa 0xda627d80d110f6 0x2b3c4ac8637172d)) (q (w 0x11aa201c35f0bbe 0x25fc3c5850b163e 0x305c08b87150e2e 0x129e3158df488df) (w 0x154449f816303a9 0x1f2c2d9840f0fa2 0x169c25388c70b46 0x225410582950b96))) (q (q (w 0x100c46283c908de 0xc40da84fb06d2 0x21ec0ee8137026a 0xd0c75f420b81a2) (w 0x287411182a9136a 0xefc2d386370d9a 0x177c69388c509a2 0xd8409b81b5052a)) (q (w 0x4d401883a91122 0xaa4104429583ba 0x1aac11186390d9a 0xc41b082950bd2) (w 0x82c45f81dd026a 0xf04207846a8413 0x4040b185170aa2 0x24fc3c581d703aa)))))) (q (q (q (q (q (w 0x88a14ac8030ffe 0xd0e0ee8a6104d2 0x23142d1895b118d 0xbfc45483a5174e) (w 0x774335866f0b42 0xd0a1b4c1350062 0x77436586ad064a 0x23145ec86fc8687)) (q (w 0xe941cb8ba70446 0x168409a803103ba 0x29945c7866e8807 0x12f450d8cf088df) (w 0x100c111866b06ce 0x11bc17f88a9072e 0xa5410488950696 0x19cc09b80d110f6))) (q (q (w 0x82c45f83430d0e 0x231a201c13503ba 0x169c25384bd1936 0x38bc2f48d27118a) (w 0xa5401881b50d62 0x19cc09b80d110f6 0x77410588bf0686 0x10ec1b4446f826a)) (q (w 0x18dc5ab83bf097a 0x11bc35384030d9a 0xa541a186730d0a 0x82c45f8209112a) (w 0x4dc09a8031036a 0x826068887b03ba 0x230a105c63917a5 0x17ac61842959c2e)))) (q (q (q (w 0x88c6c08c5c8687 0x1b3c10582950686 0x4d406880310412 0xc40ee849d03ba) (w 0x305c44a4209826a 0x34443d8361026e 0x231a1b4c1350062 0x11f44ac88c1082e)) (q (w 0x1c5c3c58d8b08d6 0x4dc0ee83c906d2 0x4d401885eb0412 0x2acc5ec85a886d3) (w 0x22fc1b488c48807 0x77401881350806 0x75c4d8846a86d3 0x22544638107082e))) (q (q (w 0x2cfc42683c11182 0x9a4358868506ce 0x82409b836917b2 0x17ac068887b06c2) (w 0xda60ee81350062 0x34401883430529 0x7942cd8369026a 0x82c111436986d2)) (q (w 0xa541058a4e8877 0xc40ee8ec90d9e 0x11be1b4813501a2 0x105c4a6861310a1) (w 0xe6c46388a90da2 0x88c6c08b291786 0x7742ef820b118a 0xda409b81350062))))) (q (q (q (q (w 0x2304068887b08de 0x3b1421d449d8412 0x4d401881dd093a 0x2dcc598443b86d2) (w 0xf3426685fd0c06 0x15ec53a85a30fe6 0x105c62381770e26 0x2ca45e188c71152)) (q (w 0x4dc32181dd0d6a 0x2304068887b08de 0x177c462843b0412 0x2aa224ec1350062) (w 0x168c3e588bf0972 0x169c2b788c7082e 0x231424e82230c72 0x7742e585e90bbe))) (q (q (w 0x4dc09a8031036a 0x6d610488c106d2 0x1276460816710cd 0x151c2638b3f117d) (w 0x20844608a750782 0x10ec24e81d50e26 0x21ec23781370412 0x105c751443b81a2)) (q (w 0x1aa4342843b081e 0x824460813503ba 0xbfc6224209836a 0x213444a88a90696) (w 0x194c3558bc30d66 0x6d410482231b02 0xda409b813503ba 0x346068887b08de)))) (q (q (q (w 0x4de36386851a0d 0x4d406881dd0c72 0x342c11141b58062 0x4de2cb81370ca2) (w 0x4da104c35f04b9 0x4d40688369036a 0xc618a81dd0062 0x1aa431c8c2317b9)) (q (w 0x88a068c6590d62 0x3442f581358c72 0x3442f58222826f 0x6d603e81d481a3) (w 0x361445989871125 0x34463686cc83bb 0x131c2a140d1826e 0x34675a80d0826f))) (q (q (w 0x22ba12ec91d0f69 0x101218acdd31ade 0x2b22068c0d11bb6 0x20921b4c60b089e) (w 0x22f2202c66d13ba 0x10042e0443b81a2 0x1fc436a446f956a 0x1dc42638b6c893b)) (q (w 0x14ac0848506894f 0x12e63d0850a895b 0x76225fc72d151d 0x118c28544cd811e) (w 0x197a26cc54703b2 0xc44a2451f894a 0x74c2b7c6f90a57 0x178e2f186608af7)))))))) (q (q (q (q (q (q (q (w 0x192e03c84ab019d 0x1aa2328c0f3037d 0x88417746538b76 0x14d435842ef843e) (w 0x1f8436a45358d52 0x1b6448e88228cbb 0xc041a046958c2a 0x1a9e04d8d208d37)) (q (w 0x11dc23c842318e1 0x3bc18546b3927a 0x1b46249859281df 0x151a369c4870b29) (w 0x83c2cd46698cd2 0x1c4e3c689448def 0xba38acd410b51 0xb2423c402f806a))) (q (q (w 0x26c23c42c98b8a 0x1c5e4e0893a8b8b 0x327a394c4170a8d 0x45c65d8a010d32) (w 0x27744bf87ad0ea2 0x1dba34cc4c70f52 0x93c06d84e3009a 0x3c3d58dbd181e)) (q (w 0x2b9c4a286f903aa 0x249452b83f702ca 0x1d3e55888c48e5b 0x12c007827513dd) (w 0x1be457381d506f6 0x1d76547875b128a 0x1d7e28d85210ef1 0x121624284810ef1)))) (q (q (q (w 0x1e1636d85691249 0xf243c3ce0f1289 0x1e3e33a881c8f13 0x1e6e2a58d030a9d) (w 0x2ec00d81550079 0x10342e3847904b6 0x17941ec859f0d62 0xf60188a8e8037)) (q (w 0x220205dc65d0c05 0x5565db850911aa 0x1caa206ce6d1185 0x18e44e6465d954e) (w 0xbfc54b479f843a 0x1ec636c89448f53 0x17415386070525 0xa94306429385a2))) (q (q (w 0x16f414942a58d9a 0x35cc28f847708f2 0x12941d482e7013a 0x147e30a88988527) (w 0x114a2dec42f1bd1 0x39c4cc4453889e 0x1f26083856681cf 0x12d23e5c20d19f9)) (q (w 0x9944ac47cd94ce 0x10bc48542659bc2 0x1f46107859c8f9f 0x11aa3eac1850379) (w 0x168c20247dd811e 0x1f7e2438922880b 0x23b23f1c9950a0d 0x2b8c28347fd938e))))) (q (q (q (q (w 0x3b3a3ffc82512fe 0x2fdc0d048038792 0x202e74d88be9013 0x183a40ecd2d0d59) (w 0x346c4414823885a 0x330c0c48e5090a3 0x330a44cc1e50d9e 0x28f2486c1e5018a)) (q (w 0x3a3a49bcc91194a 0x2532038c00300e2 0x156c27f494d9d16 0x2556245846889ff) (w 0x14224adc3630d61 0x281a4c4c5250216 0x113c23c49958006 0x27423c499988f6))) (q (q (w 0x269e25188349337 0x231445f80651181 0x101446249a9918e 0x2462202c031118e) (w 0x148c2c849198a46 0x26c62918594935f 0x26e24dac4d10a9d 0x7a441a49b79caa)) (q (w 0x6a4dec86710f6 0x50c206401b8936 0x271e1448cc89383 0x9b236dc6db198d) (w 0x80c749426d85d6 0x1b4637086d0939b 0x2fa369c6e10da5 0x26fc22840bf8dbe)))) (q (q (q (w 0x16b64df85ac88a3 0x1c24dfc21318c5 0x3a43844071843a 0x10e01880428e13) (w 0x370a4dbc003136d 0xeec01d41ef83de 0x55627d81548077 0x32123e6c3bb0f99)) (q (w 0x1a4c05f49d98062 0x1b7636e89e6817f 0x1e3a4f3c031177d 0x1b846f946d78dae) (w 0xee258803a8dc3 0x36d23c7c3bd0f99 0xc468847cd8062 0x280e5c9846693db))) (q (q (w 0x281e4858c3708ed 0x3aba50dc38b1905 0x1d1416e4a21881e 0x18543db42dd8e4a) (w 0x10de22784368f6f 0x16c512c05f0aa1 0x197c72e86589467 0xda665e862d06d2)) (q (w 0x6940cf8057038d 0x67e15781c080af 0x1ca2157c3511241 0x16c0d2462d82ee) (w 0x1ca642889248cb3 0x21ec45489111181 0x1b3a428c9450df2 0x2c1a522c1e50386)))))) (q (q (q (q (q (w 0x1be40ea436986d2 0x1ca6394888294b3 0x20d4454807f1299 0x21ec01888c1117a) (w 0x29d610b815e94cf 0x3c212ec03104b9 0x15c0e040f18242 0x2a161e4850280af)) (q (w 0x14c429c835306a9 0xd562188cf486a7 0x183a298c3ab1985 0x38c46145399596) (w 0x2a5666788c881c7 0x2a9e01a820702b1 0x1e0623284430f01 0x16442ca84831b29))) (q (q (w 0x46408889ee955b 0xb8c1114aaf869e 0x19d434a42e385be 0x15ae226856a8d2b) (w 0xf23eac0f30fa9 0xbfc5044ab59322 0x20416c8d1e9413 0x231462088ca9597)) (q (w 0x119a574c0311192 0xc9c0ac4aeb882e 0x2184432432782be 0x218664e88af02ce) (w 0x1c5e0188e0d0e2d 0x2c12585c4b318b1 0x285c64f4b1384f2 0x285e4fb875b1346)))) (q (q (q (w 0x226a58fc0e909bd 0xb94069489b9c72 0x79c58589bc81a7 0x22f42bf884c9617) (w 0x1b543f085fc8aff 0xc446088c7082e 0x20d46c18d589663 0x21c39f4b579192)) (q (w 0x4446be4b5f84ee 0x95c12685b496db 0xa9631982a496f7 0xff41ff87f50c9d) (w 0x21340fa88c287ff 0x22d42d188b283eb 0x2dfe67788a08feb 0x250a5c6c523124d))) (q (q (w 0x24440cb4b9784f2 0x2704018872b127e 0x213444a81070b0a 0x44024817c973f) (w 0x74c06a833f1402 0x24fc385875112ae 0x19d436d86a31026 0x165423e8959119a)) (q (w 0x16144e085370062 0x28040cb40d5820e 0x30020cbc1070ea2 0x10bc690883518b6) (w 0x3544648a951292 0x1654352847d0b96 0x23040cb87bf1026 0x232c29b8031173e))))) (q (q (q (q (w 0x16144e08bf5112a 0xc439540d5909a 0x20c1fd84ee832f 0x5340a5833f0022) (w 0x1c2c3a8895703a6 0x16442238197127e 0x270429b80310b2a 0x224412e81070b0a)) (q (w 0x2254465884d01aa 0x1e3423540d597ea 0x53639c82828297 0xfee25184a11b05) (w 0x102a235c5cd1cbd 0x3b24661426b84d6 0x20d437b8e9c8817 0x58c69d88c089df))) (q (q (w 0x45c0e989110d4b 0x35443d46db9152 0x1efe1c6881a8e17 0x2134409c5371ac9) (w 0x70a4a4c8cb024e 0x1c03780fd0656 0x14945f4859481fb 0x9e446182950c06)) (q (w 0x224423e84a3081e 0xea46d3847b1152 0x17242d080310746 0x213404c83e5047e) (w 0x27ac38841938326 0x385c29281090f7a 0x1ef643d8031109a 0x8344abc0f902b1)))) (q (q (q (w 0x230c3de8129006a 0x23040bb80991c02 0x1cb23dec87b1152 0x381446186cf087e) (w 0x219c460887b0062 0x79c08485668e5b 0x1cb443d8031109a 0x36c4462472d9182)) (q (w 0x231c207819304f2 0x33e43968d3b0aa2 0x22a41d588bf0062 0x1cb61d183a91122) (w 0x384c5e58ced1195 0x13cc2d9896d154a 0xf042528163097a 0x11ec23b85510a96))) (q (q (w 0x36c468c840f088a 0x24ac3f0875b0b46 0x9e436a8a8f118a 0x1ef41e388c70326) (w 0x22fc01883bb077a 0x224445483ab0132 0x64e39683a30752 0x109446382791b61)) (q (w 0x2a841df88c5081e 0x64c49e8c3913ae 0xe8c1d488a91122 0x64e00480310132) (w 0x11ec212c5cb1835 0x360c309840f0cb6 0x253c68c8db105a6 0x1cb601882790b46))))))) (q (q (q (q (q (q (w 0x103c26381770a8d 0xf1c5f987bd9182 0x22a445f872d118e 0x16ac2d3883500fa) (w 0x24ac4b889450f56 0x224401886d50fc2 0x2fcc21787bc8e5b 0x14044e847bd9152)) (q (w 0x230c29885b3124e 0x197c4ba85cb08fa 0x360c309840f0cb6 0x253c68c8db105a6) (w 0x1ef446382790b46 0x24ac3f0872d004e 0x251436a87ab12e2 0x22a445f80310b4e))) (q (q (w 0x21ec41a807d0746 0xea444885ab0756 0x75458d88c0804f 0x1be42058031129a) (w 0x224403e8031128a 0x22a41d5887b106a 0x1cb61d181930752 0x131c0bb8e0d0a8d)) (q (w 0x1cb4207842f1182 0xe8c45488bf0062 0x17242d483ab10f6 0x9c462823f07ca) (w 0x28ea013c1930012 0x193a0c9c8c91b06 0x1ff463f449d893a 0x2222327c8f111de)))) (q (q (q (w 0x235a396c84100fa 0x23b23dec945124e 0x1ff646c88f91362 0x235e0018005004d) (w 0xa5246cc7a10a0d 0x398c46b48f98756 0x25d601189f491af 0x38fa4a5c3e31295)) (q (w 0x255c49e435b86b6 0x88a4abc077018e 0xd6c4ab89b197b6 0x26401a83ab0d9e) (w 0x255e09481e50a62 0x230c41a8a471191 0x23e64ab88f893af 0x255e3658a61073d))) (q (q (w 0x1b3a4face810a2d 0x21bc3674a3b9d92 0x2a864de86cf0946 0x109c039805d00cd) (w 0xbc2039c095147e 0x37b430642f1843e 0x60404981e2884f 0x32540148c4c973f)) (q (w 0x17ac4bb4bbf9922 0x2f0e083891092ef 0x15025cfc203173d 0x194c287496592ca) (w 0x1bfe37386fe8ca7 0x380a5e4c5bd1ce5 0x2f4e36a89d10fc2 0x2f5e1cb86390d99))))) (q (q (q (q (w 0x249c2ab84830ef1 0x1eec734852f14ae 0x36c2a34bd9928a 0x25143d5817115ce) (w 0xf24291850895cf 0x2f961a8833e97bb 0xcc23c2c4870f09 0x43c26c433186ca)) (q (w 0x140423444c98992 0x11ba26cc6e1090e 0x14ba5f4c2ad0bbe 0x5dc0ec4bfd9cee) (w 0x306e54183a0981f 0x29a2611c16d10cd 0x13143384a69881e 0x1f9c371877305f6))) (q (q (w 0x191431487eb0fca 0x134009829f04aa 0x34e41628ca107ea 0x1b54495872b0e86) (w 0x2ec2228a8f13ee 0x1c4c67542fb8b46 0x16b40738008888b 0x18a62d18874898b)) (q (w 0x392a389c4f31549 0x2a32395c07f11ea 0x12fa36cc6d9071a 0xbfc40d8b910a7a) (w 0xb9c6b947e58cea 0x155c2ac89928fcf 0x3f607e89cc8fd7 0x171243ac07914dd)))) (q (q (q (w 0x23d649e83bf07ae 0x35ea547c5a11c91 0x30c617f8c2f84f2 0xbfc3d48ae5097d) (w 0x222c6b28882986f 0x1b7e36f85949873 0x11da620c1071099 0x168c6a64c458942)) (q (w 0xb261648660988f 0xde262cce1d0b85 0x303a633c38505f2 0x1fc6c64c0f811e) (w 0x2b2e2458aca98df 0x23224a2ca591289 0x296646688c70d2a 0x2a344dd881915e9))) (q (q (w 0x2cea57ac031123a 0x251259dc59908fa 0x12724a2c031011e 0x19d45e5449d8062) (w 0x151a638c031098e 0x132220cc1750832 0x1d3c46444c982e2 0x2bfe57f84668e9f)) (q (w 0x19723dbc1eb0f6d 0xc43d482ff057a 0x31e6694888a8cbb 0x16422cac0310b29) (w 0xc435145918062 0x1a7e018869e8d47 0x1932350c0310d41 0xc4323464d8062)))))) (q (q (q (q (q (w 0x1b1601886c48c8f 0x1b02324c0310c91 0xc42c946c18062 0x163e018858e8b27) (w 0x2742361c0310d85 0xc453949d18062 0x295e0188a5694e7 0x2a6a54cc0311531)) (q (w 0xc43884a9b8062 0x1f0601887c08e23 0x248248ec0311239 0xc459749218062) (w 0x20960188824965f 0x2a5a36ac0310da9 0xc45794a978062 0x20a6018882895e7))) (q (q (w 0x24b2493c031124d 0xc45e5492d8062 0x249601889249797 0x2a323fcc0310ff1) (w 0xc465f4a8d8062 0x32060188d7498ff 0x35ea513c031144d 0xc46d04c838062)) (q (w 0x8660188218990b 0x36c22c1c0310b05 0xc46504c9b8062 0x261e0188986993b) (w 0x2bb235fc0310d7d 0xc46de4aed8062 0x2c160188b049943 0x7ba3cec0310f39)))) (q (q (q (w 0xc45c841ef8062 0x25ae018896a9723 0x3aa434c03110d1 0xc42b340eb8062) (w 0x1cfe018873e8acf 0x39a24ddc0311375 0xc45c44ca58062 0x77601881dc9713)) (q (w 0x1d723d4c0310f51 0xc43e4475d8062 0x1e2601887888f93 0x2ea0fbc03103ed) (w 0xc44d740bb8062 0x1ffe01887fe935f 0x1e1a656c0311d21 0xc427f47878062))) (q (q (w 0x12fe01884be89ff 0x3a5a50dc0311435 0xc41574cbd8062 0x2536018894c855f) (w 0x2ab2428c03110a1 0xc43944aad8062 0xffe01883fe8e53 0x2c4a5afc03116bd)) (q (w 0xc43fe4b138062 0x2f660188bd88ffb 0x2f4a3dec0310f79 0xc45734bd38062) (w 0x2e360188b8c95cf 0x111217dc03105f5 0xc43f244458062 0x30be0188c2e8fcb))))) (q (q (q (q (w 0x30da618c0311861 0x241c76040318062 0x22a455d88c6920f 0xdea55dc8c110f6) (w 0x5b42af838d1902 0x30de0b187a88abf 0x34da640c1631721 0x32fe36686cb0c6e)) (q (w 0x331e36a85a31b51 0x23a6470852311d1 0x22ca664c6650d81 0x12fa667c8b5125a) (w 0x1bec17c8d130636 0x6940e14cdb832e 0x173469c41a598ca 0x22cc72f889299d7))) (q (q (w 0xbfc2024ced916a 0x397c44a4cef912a 0x1112678c8c5118e 0x2a62679c8bd152a) (w 0x7ac4434cf985fe 0xbfc65e4cfd90e2 0x342e04581d89a07 0x1efa688c6130d81)) (q (w 0x15ac36045698ad2 0x136a2b5c67513c6 0x25fc41247bf81ca 0x13475849e39876) (w 0x347e3da85949a2f 0x34a615483a70741 0x3140638baf1b0d 0x34de15483a09a57)))) (q (q (q (w 0x249269cc07b13a1 0x1adc4924d4d8ab6 0x154e0b185529aa7 0x22a417f8b910cde) (w 0x27743398c6d089e 0xe0c2f48c0b104a 0x29845eb86390d9a 0x18e436682a90cb6)) (q (w 0x1a34154879e8bd3 0xeb4367465b8bd2 0x22fa337c1e50b36 0x58c61689a312ce) (w 0x21ec2a7879b14c6 0x13cc448866f075a 0x231c1df8a2714c2 0xe5c1c18b9505fe))) (q (q (w 0x18e432d8b51073a 0x22a42f4868d0552 0x196e2f4868d072e 0x13cc4548c810a9d) (w 0x2d4432d8a19077e 0x1a341c183970552 0x17a631c85e9172a 0x359a32dc3970d99)) (q (w 0x19be10e8cff05c2 0x21e23cdc07d130d 0x22a23cfcd791912 0x33ba4b3c6390cb6) (w 0xe0c50886c90ce6 0x5b43d48b9104de 0x17a431c83331182 0x82c43389670b4e))))))))) (q (q (q (q (q (q (q (q (w 0x19cc5a3866e82db 0x1a3631c86c90d1a 0x268c4b3cc231181 0xccc17f868d0706) (w 0x65c37d816d0416 0x22a42f4882513ba 0x164a0b6c6390cb6 0x188c36245e98f76)) (q (w 0x163e246858e8c47 0x18e619e8d990675 0x196e1748077019d 0x22346c22f1189) (w 0x2de444249a38046 0x1b725a3c225045e 0x197465646dd8a46 0x2de63a8819696a3))) (q (q (w 0x23825ebca6f0a1d 0xb0a435c86b03d6 0x36fc375822705ae 0xa741604c23839e) (w 0x30b61b98317071e 0x31b62d28d7f0cd9 0x30b41bb8a2704e2 0x8b437687c50ed2)) (q (w 0x5cc0e6816f045e 0xbfc5a88a990682 0x65c37d87510e86 0x19b2616c82513ba) (w 0xc5c18d8c891956 0x9dc3768c230f8a 0x32f45c887a904e2 0x30b4089810d0396)))) (q (q (q (w 0x20943a1875113ba 0xd02616c2ff032e 0x171c4624c81845a 0x172c48389550b62) (w 0x14ac24e87430f1a 0x22443218d83032e 0x14ba483c8350916 0x13b45e5452f8dde)) (q (w 0x129c3f54cab8982 0x356637187ea894f 0x1ea24aac3c112a9 0x27744124d6f82f6) (w 0x35ee5bc83409aeb 0x1b7a2f4c5e91001 0xca41114801931e 0xb941708e2f1572))) (q (q (w 0xca6201853485c3 0x12fa479ce0911e5 0x29644654d7d898e 0x16943ba862494b3) (w 0x1dd65dc8b228c4b 0x12fa4e5c9cb1199 0x131c5c88b890d76 0x18546634b2385fe)) (q (w 0x36161c186949b03 0x1b526c6c29b0505 0x36140e14d998f16 0x1e6e16c879a9b0b) (w 0x164a6d0cbff1985 0x24f423a496592ca 0x2ffc23d4475812a 0x19325ffce6301d2))))) (q (q (q (q (w 0x32dc6614da988fa 0x2ffc08089d103ca 0x274265bc07b10f6 0x36c603d887b0202) (w 0x36d60f281bf1379 0x2ffc02d80551b62 0x2a265bccb709ea 0x2ffc7318cb70752)) (q (w 0x32de03e89d097ff 0x1e9a5ffcbff08f5 0x32dc41a47a782ee 0x36c4718884c9b63) (w 0x36c6080887b025a 0x213a3d3c7a71221 0x10c46149119b62 0x128c1a3881d126e))) (q (q (w 0xd1473180e908f2 0x2ffc2188911012a 0xd160748e630012 0x8c2e48a0b0b51) (w 0xd140748026868f 0x166c6d0847a9223 0x2ffe0f280030862 0x36c602d80551b69)) (q (w 0x16602c8063037d 0x22c2031cbff09bd 0x1625ffc8e10f4e 0xd1426f4db5841e) (w 0x2c6c2bd4dbd81d2 0x21ec03181011b87 0x3a44888dbd0862 0x12e42954063868a)))) (q (q (q (w 0x40458d81d2868b 0xd5455044b98862 0x142c3d1893f0972 0x21ec25e8101117e) (w 0x12e6031850d0782 0x137a106c20d1ca1 0x18c28680e90972 0x1e8e28684de8973)) (q (w 0x18c01584b90011 0xb4c574406381d2 0x12e648e87ef05a2 0x128423e83fb15d1) (w 0x22d2488c91d0fde 0x294c13788bb1b02 0x219c25c89cf198a 0x2a944888891074a))) (q (q (w 0x11f40f2820f03a6 0x166c29586f90942 0x25d44cc81a109e6 0x282c014813b0202) (w 0x3a40a080230056 0xa41a3887b00c6 0x18c07481410056 0x13cc0a886ac8973)) (q (w 0x12e42cb81a10b36 0x20fa25cc0630276 0x20c6418883d1cbe 0x20444e7ca3719e1) (w 0x205c2c94a37904a 0xcc40a8819f1186 0xe9473586ad0612 0x2244354865705a2)))))) (q (q (q (q (q (w 0xa409d8cc3146e 0x10ec23e81410046 0x152422e852b0f76 0x13d45058a1f08f6) (w 0x25d426d83bb0976 0xac01189990972 0xc2603180e90282 0xeec18484a512d9)) (q (w 0x5044ba84db143e 0x2412184c06301d2 0x2e34465433191be 0x272c45446579186) (w 0x11f432b88be91bf 0x18c074814112ea 0x241625c8cc30612 0x23bc29188010a0d))) (q (q (w 0x148c327480191fe 0x1b3c46581c10732 0x5841a58a01115a 0x193e4c688bf03ca) (w 0x168c5368aa50661 0x236c32788010ffa 0x1e843a887f30a0e 0x14ac0cb803d0f6a)) (q (w 0x24f427a84f3123a 0x4041848905094a 0x7409d88bf097a 0x11f44cc84b91416) (w 0x11ec2a4840f12ea 0x3a40a080230056 0xac014834700c6 0x7603180e90282)))) (q (q (q (w 0x4ee41d88450b25 0x11ec23e840f12c9 0xc26011802b12ea 0x76074801d09bd) (w 0xc22198c55b0611 0x12e644188811a36 0x230446683311185 0x20b449a89d51432)) (q (w 0x34b403184bd0272 0x742868b3f01d2 0x10cc69c847a8a93 0x11f46a6464f8012) (w 0x2421984730ffb 0x193c4418881111a 0x11e463b89b88c9f 0x330c3278a1913aa))) (q (q (w 0x34b408085490256 0x742868b3f01d2 0x740748b0c8a93 0xe040e288608c9f) (w 0x884185857b02c6 0x18346a3842708b2 0x394c45741c58b4e 0x39e4198856510a6)) (q (w 0x4042bd8925124e 0x11660808bff0016 0x1f0c2ac852f10bd 0xbdc10d452f924e) (w 0x31546e782d705aa 0x22744788cb31286 0x230457385410a5e 0x1eac3a187510092))))) (q (q (q (q (w 0x14ac0cb89d10af6 0x40422c83a51122 0xcc447644598016 0x9bc22c88e311f6) (w 0x2cfc27a8101038a 0x152463a84a508fa 0x1434011847b081e 0x18c32781390972)) (q (w 0x71625e801d01d2 0x15ec57380490a5d 0x404005830913a2 0x191a184c47d1186) (w 0x24745e587ef1aa6 0xc2447388e111d6 0x32442e385a10b96 0x312c25e84b9038a))) (q (q (w 0x152463a84a508fa 0x4e4011847b081e 0x143407480630c9e 0x181436341c5803a) (w 0x31e2184cbf71922 0xc24461892701aa 0x11f4252847b038a 0x193c09c8c750046)) (q (w 0x2cfc0748d2d00c6 0x312c2a4801d0a1a 0x354327829481ab 0x74286854917f6) (w 0x245198a0a81ab 0x3a406a8a0b0046 0x268a06ac01d0a1a 0x143423d81c581d2)))) (q (q (q (w 0x172c3a44309803a 0x12742d1822f1116 0x24a46af8885141e 0x221c41788831112) (w 0x31ec421433190ee 0x168c67585cb1796 0x20443cd883f1062 0x75a22cc22f104a)) (q (w 0x2104478872d03e2 0x8bc4b984588973 0x32da22cc1970ea2 0x7c641e88ed03e2) (w 0x2252297c88f13a1 0xcc425c81f108b2 0x247429587ef0df2 0x11d461a8891192a))) (q (q (w 0x4042f683090006 0x13442868063097a 0xc2606a801d0b52 0x4ac22c882d0a5d) (w 0x224400481f10972 0x1be407484bd0202 0xa6c13f41f18a56 0x9fe15b86030bfa)) (q (w 0x5f437785630da1 0x9fc41f88fd11de 0x1ed4338830105fe 0x1fcc41289dd123a) (w 0x328c500417d807a 0x168c42b83a50fea 0x15ec024817d118e 0x2c095882d13a2))))))) (q (q (q (q (q (q (w 0x32440cb87510202 0x101c44a80090b52 0x12f40e281f108f2 0x103c29d850d01d2) (w 0x134421183bf07de 0xc242188c4b1922 0x7403180d50b52 0x28144ba800882fb)) (q (w 0x10c426880e902fa 0x11e20bec01d0612 0x14340be893d038a 0x74184843109a2) (w 0x2154552888c82fb 0xf6c5e585fd0ce6 0xf401189c50fe6 0x5f44438009110a))) (q (q (w 0x10c41df8c4b1922 0x16a4184840f0846 0x7407484bd09a2 0x1e9c460417d81aa) (w 0x16436741f19152 0x103c0f8827f83ca 0x83418a429b986a 0x15423d43099072)) (q (w 0x339a02ac1bf00b2 0x21ac0ec85430cba 0x79444a805510c2 0x16c52440558612) (w 0x14ac37c87ab00aa 0xc09c829b1122 0x3a443d84bd0202 0x5f42868b3f09ea)))) (q (q (q (w 0x2202ac063003a 0x15414dc43d1546 0x143459f83bd01d2 0x15606a801d02fa) (w 0x2cfc1de80e90535 0x35400e817d0a1a 0x21b42a088c08537 0x2a42184c52b0f56)) (q (w 0x103c1848aa519c6 0x1ec23d89d100fa 0x83441a430993a2 0x27440b1807d0612) (w 0x4e444888990af6 0x15414d8003074a 0x2cfc69683bd09ea 0x18c07484bd0202))) (q (q (w 0x35400e817d0a1a 0x3a463b405590f6 0x5f62f9847881ab 0x143406a829b9d42) (w 0x2a206ac055003a 0xa6c0118139137e 0x143403180e901aa 0x2142011c055003a)) (q (w 0x35650583a51d92 0x11f41fd849d1191 0xa6e2e385cb0942 0x224414d896d1221) (w 0x68425084f301aa 0x8c0e284790936 0x7428681011896 0x3254488402380aa))))) (q (q (q (q (w 0x21ea06ac8910b52 0x10cc23d807b13a2 0xc2cd81e501aa 0x8c2868101136e) (w 0x35600e805500c6 0x74011850d136d 0x20740a8859a838b 0x3540e281a109a2)) (q (w 0xc09c8055003a 0x35607480630046 0x36c44de8db508f5 0x21ec1d281f082a3) (w 0x128c0d084f502a2 0x30d40be8479081e 0xc09c80d50142 0x7428680550046))) (q (q (w 0x3a425e810100c6 0x347a011ca13003b 0x263c28240558f32 0xeac00e40638b2a) (w 0x54601188c281ab 0x141c02ac47d00a9 0x22fc09e88dd12ea 0x8c07484bd0202)) (q (w 0x296c466417d81aa 0x11f446089490876 0x14344f484790862 0x26840a8840f097a) (w 0x71600e80e908ba 0x149457e805512e9 0x22540e288bf027a 0x35407484bd109a)))) (q (q (q (w 0x4cc624405582a2 0x3a440e41c5803a 0x40419f834b17ea 0x209437a88950d1a) (w 0x2b8400e80d51472 0x10cc00e813301aa 0x277a0e2c1c50862 0x740518029068e)) (q (w 0x35409e8cb10056 0x25b2015c1c501d2 0x5f426d8a1f0776 0x15401580e902a2) (w 0x10bc26f402b838a 0xae07481c50056 0x74015812709bd 0x10c4624405581d2))) (q (q (w 0x74015812300aa 0x740ef85508057 0x1e8a09ec02b00ab 0x11ea0a8c13d01d2) (w 0x54426f8133133e 0x74074802b027a 0x1e8457e88c28057 0x48c45f884d0a56)) (q (w 0x7425e8c490266 0x3a606a88950046 0x7d447a84f500b1 0x143423d899903f2) (w 0x79406a80231962 0x74074809f0056 0x8c0938b1e8047 0x10c402a401d803a)))))) (q (q (q (q (q (w 0x143c00ec0e9003a 0xae2f586b08047 0x1d8202ac48908d1 0x5a451386e3070a) (w 0x8b468182ff02d6 0x42c5f24059844e 0x3a657f846881ab 0x2cc0ea81ad00d9)) (q (w 0x1c0429587050df2 0x193430c86170ef2 0x1b616c83ff09d2 0x5406b86ff0019) (w 0xb0c0eb81d5016a 0x1d0c49f8707028e 0x291c2c9806d0fee 0x329a006c25d05b2))) (q (q (w 0x702036cacd003a 0x45c1a240b3830e 0x48e49586d4816b 0x15ea09ec8210079) (w 0x5d40ea414782c6 0x40c6144151810a 0x27440b88b4482d7 0x2f640a8816b03a6)) (q (w 0x21ec461884d052a 0x2e8a0b5c197127e 0x5f625f8a990ce6 0x6b62fb873b0175) (w 0x22fa0e2c279082e 0x12f428a41df8e2e 0x7c62d986710782 0x312c53b85e10b8d)))) (q (q (q (w 0x97654e83e716fa 0x2c842178b771b65 0x154462d819c8537 0xb6663e83be833b) (w 0x141a07ac4d301e9 0x7b443d43099cfe 0x22fa0f6c84d106a 0xc561e083e10f82)) (q (w 0x1b8a098c13114f1 0x30f2198c08d010e 0xc6c6be43478406 0x4c58a43db8626) (w 0xd14290804902e2 0x131c4f189d10af6 0x16cc1f9869e87c3 0x2d643b743ef8ba6))) (q (q (w 0x31fc2a085470092 0x131c293851d14ba 0x48e09185b487f7 0x88a1ffc5230dbd) (w 0x27fa132c2651652 0x36fc3f540338066 0x1be42418151080f 0x10ce295892714ae)) (q (w 0x161c3f583f30889 0xda6594836888b3 0x74e19e898503a5 0x56a19ecd991ccd) (w 0x3cc1078c9304ce 0x23c47028840841f 0x222442d81eb03d2 0x118449341e990e6))))) (q (q (q (q (w 0x45c4e844758f0e 0x81c04d81e28937 0x14ac3c680e8840f 0x137e25e8b368973) (w 0x167a06ac22f01a9 0x324c107803f0812 0x10260908512841f 0x2182149c3a50525)) (q (w 0x72455045058392 0x145625088088a1b 0x21a2293cb0b0d9d 0x1f4006452f8392) (w 0x20d4463887b1186 0x219c2b78e74801b 0x156643d85499152 0x249440b8ba51cf9))) (q (q (w 0x22fc29888c30cae 0x311423b8a3d08fa 0x1542298c2430862 0x10c4298856380b6) (w 0x13ec4ca85508a63 0x13bc4de45878862 0x10c42b144ef9986 0x2814268854a8ac7)) (q (w 0x161e2c388bf08ee 0x14c62b184310a62 0x184c23e82b90c99 0x1be43078d211cea) (w 0x2c4c29587f1118e 0x21ec4338d6d160a 0x224446488a9119a 0x237c29884310752)))) (q (q (q (w 0x65402d806102c6 0x2c12298c1951542 0x14c44cb456382ca 0x23221aac3a306aa) (w 0x281449e81a1001a 0x134451d8a3f08fa 0x28f42d38bc90a96 0xe8c1d58431008a)) (q (w 0x265c02d818b1122 0x57c42e8926801b 0x149c0d982171186 0x2a943b58243188a) (w 0xc941a485bf1792 0x255c10f831f1ce2 0xeac00186c70d96 0x13cc45f8bf10316))) (q (q (w 0x744ca847b1706 0xe8c00683550a96 0x11f44cb805b0862 0x361d48997147e) (w 0x281c50e82450d99 0x62c1d2854b09a2 0x10c451e800d00c2 0x22520d0c0a10006)) (q (w 0x58c0d9c8a91722 0xe940d0824591be 0x10c42a8818b001a 0xd5642e89828343) (w 0x6ca1d2ca751092 0x152c50f8aa511be 0x11dc0038c45092a 0x10c405081a1001a)))))))) (q (q (q (q (q (q (w 0x149e0c5819b02c6 0x9160cd818b0489 0x14c608b89810f29 0x3022122c00d0489) (w 0x284485824501a2 0xd52122c1a10862 0xfc1d24355908e 0x21ec1cf821d06d6)) (q (w 0x281c49e8a1d0d9a 0x22fc0a084771216 0xfc1de8712807f 0xdae4c18882807f) (w 0x56c423885d00c6 0x13d43658957064a 0x90c502821709e6 0xf042a584bd007e))) (q (q (w 0x28423b847d186a 0x5040cd81630862 0x6545508003000e 0x22fc12285270316) (w 0x56a01fc00d0342 0xd5427a857114f6 0x114410b88bf10f6 0xf044858243140a)) (q (w 0x10c40508477186a 0xc003814102c6 0x91429381951542 0x18e0c5800d0342) (w 0x227210bca7306d5 0x224c43188a70f6e 0x21ec46480b51142 0xfc031854b097a)))) (q (q (q (w 0x11f461a83c10a4e 0x22fc21880a108ee 0x6540cd800d0342 0x217410b403f8316) (w 0x348c061815b108e 0x255c27a832505e2 0x1aa4320854b0d96 0xb4460286551bd6)) (q (w 0x16ec5288455140e 0x2a8401f85bd0c1e 0x11dc23e8c350782 0x10c405086e5117e) (w 0x66c0c5806102c6 0xc00381950282 0x10c42a881a1001a 0x18e2d385bc807f))) (q (q (w 0x265c02d84310b0d 0x1e0c30b841c8143 0x224c3778d190176 0x2dfc45088a31ad2) (w 0xf43f98117021e 0x184c1c186cc8187 0x224c68c837b114e 0x2dfc4508d691236)) (q (w 0x65c37d818b02c6 0x265c0cd803d0fe6 0xfc4488063001a 0x173c6b1892c8283) (w 0x22cc676822f0dde 0x231c0d0cd03116e 0x3c0618141021a 0x15ec37c881103aa))))) (q (q (q (q (w 0x14ec22e852b104a 0xfc4488163008a 0x265c0cd80630142 0x340c43c40c3801a) (w 0x265a0a0c877110e 0x1a6c0d04217932a 0x22cc45a8089045e 0x65c3a88b51195a)) (q (w 0x308a121c8251022 0x22d443882d518ce 0x44c0e781a103ba 0x85c27d8243021a) (w 0x20943a186fb1022 0x30c44a81e9032e 0x117403180a10282 0xfc448800d008a))) (q (q (w 0x6540cd818b02c6 0x128c4584063932e 0x1f4432883303d6 0x66c0b18cad0cba) (w 0xfc448818b08ee 0x28f445f8895022e 0x265c02d843100c6 0x325c2a540a1801a)) (q (w 0x221c4ee85bd0b42 0x21e468182ff104a 0xfc44888950142 0x10c40ca819b02c6) (w 0x24c2050c00d132e 0x35d433880c3897a 0xbfc44385bd0b42 0x58c01f88911a06)))) (q (q (q (w 0x65443c800d10ee 0x2c120a0c9970336 0x14c46b48893142a 0x1c2a584bd143e) (w 0xf040b1803f1122 0x22fc0a080a108f6 0x16c2188063147a 0x6564cb819b001a)) (q (w 0x224c453838d1609 0x6864488d6910c6 0x6540d081170af5 0x66c0c58163007e) (w 0x28f445f81410142 0x265c02d843100c6 0x30c2984195801a 0x28423d83c102c6))) (q (q (w 0x65451e88bf0282 0x18c4cb805b0862 0x223c2b781d48187 0x1aa4452419b8946) (w 0x30c0cd889d171a 0x183c2dd8a07180a 0x2840a081950b7a 0x11ec23b88bf08fa)) (q (w 0x18402d8063147a 0x3401f899702c6 0x36b4004400d8862 0x1bba030c00d007f) (w 0x2dc42344063810a 0x30e3a681e28143 0x14045ad8b590ebd 0x199c46c41418222)))))) (q (q (q (q (q (w 0x42c1578a990a56 0x111c73f410b86a2 0x11d44e8419587e2 0x6861c18b908337) (w 0x232443d8c6f1069 0x106c61541dd918a 0xddc027837883d3 0xe2c70986c483d7)) (q (w 0x90e23888c6842f 0xd1a122c2e71191 0xe740e342af823a 0x1a2411142f180ee) (w 0x5621aacab90686 0x1e7208ec11d01e6 0xbec663436b8ab6 0x30ec2c48b8886f7))) (q (q (w 0x14aa1cec1cf039a 0xa2c710414b8296 0xe96097899c8517 0x74a20ec5af0cd9) (w 0xd4617f8351020e 0x1eec0a88a89080d 0x14cc3b744078df2 0x164c220804d0986)) (q (w 0x754127844b0b22 0x157437c87ab0f76 0xe6e1cd8cbe8863 0x11fc23384431249) (w 0x178a220c52b0f1a 0x40c376445185d6 0x23040bb88a88207 0x4c1f98d5888d3)))) (q (q (q (w 0x5c429f846508ce 0x156c36b446582a2 0x10cc296899288e3 0x14ac37c81511b7e) (w 0x13ee0838aec88eb 0xc9a16fc2df1985 0x3222193c12b006a 0x5141a0452796f2)) (q (w 0x27ba0a2c2ff1912 0x25e2298c27104ee 0xde4582827104ee 0x219a2aec1970df6) (w 0x22ac656456f9412 0xbc4111458796a2 0x8bc293459581e6 0x3fc2b885128a4f))) (q (q (w 0x16f65a48a0081ff 0x1db22dfccfd11dd 0xf741df45d39b9a 0x150c59689fa8bc7) (w 0x20d471180548a87 0x1e3428b83c11186 0x313445e80558a56 0x17ae09983ad1122)) (q (w 0x37ac29587ab1275 0xefc69580c508a6 0x12f42b881b90306 0x2cd4553815f01fe) (w 0x31f40f18163000a 0xeb44ed85eb006a 0x7940998c15189a 0x33422b80c481ff))))) (q (q (q (q (w 0x22a468188c6819b 0x58c1d383ab112a 0x30541d6889103c6 0x29020dcc1e50266) (w 0x115e00181831a7a 0x115c41a81f310cd 0x78c07f81f9109a 0xc0dc8bf3189a)) (q (w 0xe9c1d68b9b0b4e 0x7ce0f28133182a 0x145c69e88750871 0x7cc2cd81f50306) (w 0xe9c62681b917e6 0x169c60a81e3075a 0x3fc099800303ca 0xd6c11140ff9736))) (q (q (w 0x88c1ef89608373 0x7ce03c8077077e 0x79401a8c15018d 0x115e2cf8cc287bf) (w 0xf7e07f81e507be 0xf7c2f5c59f0529 0x17aa1efc0ff03ca 0x7ca2f5c0ff03ca)) (q (w 0xc9c0af815901f2 0x4ac2cc8cc3006a 0x3fc0f283df0bd6 0x7cc2cf86ce83e7) (w 0x7b20f9c0ff03ca 0xf7e14a81e71c52 0x79a205c0ff0815 0xd40f3c2951c52)))) (q (q (w 0x231a205c0ff0816 0x1b34466892318ae 0x396c169845508fa 0x57c13082230552) (w 0x31f41df80cd064e 0x3e45d788c9182a 0xa54205812b02b2 0x79466181f30d9e)) (w 0x231a066c0ff1d92 0x1bc67b818b1b0a 0x3fe66186cf03ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,14698537099),(13,1121523315909451977),(14,14161666199),(17,118211393142935),(18,8523413693231168536719),(19,963884131992879242),(21,136905372401833),(23,59847953079089831810809991),(24,986352094028423210),(25,76171514159228618242900112),(29,8892249488366194991249),(30,416),(31,1058466322847973510),(33,1117019163707097185),(35,4612122900030191558685),(42,67707778926194925165469743),(43,539798683504857145659517730962),(44,3947868974391583105053),(46,114363102224523),(48,129207314800774),(49,15089792453708613804038),(50,13651072556336153288754),(52,15100797085),(53,15100797073),(54,15503909071),(56,53199119357152700186869899),(57,936862535705043083),(80,12323393397626606575630),(82,1040445326933483655),(83,9150670557827942711496),(89,8080520668986196787347),(90,391858252256043039),(93,58830449360938),(95,1035928528602734689),(97,71032730551344142352498827),(102,14429511713),(104,139104932995279),(105,9335137998015349252265),(106,93696215596118192817561625),(113,123155772473377),(115,14698078355),(116,826971452515142071626267508750),(117,9150666050926625734753),(119,116010692018355),(120,64987511238522682488291475),(122,64987621918987124745617555),(126,524934939556557586977948573835),(127,554663332118271460470143459361),(129,14942002325038624227334),(133,544983939262373913),(141,1085496716705276043),(142,5903674262249740066952),(145,57181517660198),(146,1085481322938507406),(152,8523382168583600005267),(154,1139543212782157992),(155,1558296054712688666),(157,871585958248666644077842006032),(158,347),(159,13577312604388663763017),(160,6774564996098088503714114320130071),(162,11437247068317057032217),(163,85214298890262),(165,43435675926542),(166,14905446625006609326090),(168,10551947481160811274251),(170,103371201177208931308200006),(171,55616380669045303061651592),(174,569517102945257196904988704902),(181,1008893188150878287),(182,139104395567159),(190,1121441390883389462),(199,120410281820299),(200,986405980366651538),(201,111230030490288337657135151),(202,28110587830386968389304326),(203,432),(204,3210107309380807507974),(205,29319698144468330805977110),(206,8080583733674698309770),(207,76169189635252962353954964),(208,103907808698394),(209,13288783958),(210,539798683504857145659517665418),(214,126451018448938),(217,102266795687962),(218,10551749296938616569873),(219,123705863905308),(220,453138044387519280696312119432),(226,8485984209099603533871),(233,16926990841650492131721238),(234,1288047087694594062),(235,1288047087694561294),(236,1288046537603203086),(238,100954161410891702050938959),(239,1053962173935108122),(243,86871620329505),(244,13355924648407215857675),(245,1414163272303001611),(246,86871620321313),(247,436899197472727065),(248,916183835864812461557218558002),(250,123155772538913),(251,409845160357371918),(252,123155504037921),(259,7637668203529170501777),(260,9335174030111239102689),(261,139104395567261),(262,5792971277609987088523),(263,4564074523401344310263866176176262),(267,114859537981668596111482906),(268,111234457600773039487164461),(269,222104838832168),(277,13208413748962376736809),(284,1121523314097250473),(286,1040455773166362759),(288,9187577553474702426318),(289,128655343083563),(290,97318524297328),(291,1013428127887089814),(295,12765561280205473407007),(300,623997044324487282064853745838),(302,596756922334663842718372937863),(303,9150666051479267893455),(306,1139543212648169644),(308,16712106153),(309,128102769434758),(310,8892371075658583056529),(319,8265055662617587179553),(325,1062978719373975691),(329,132505044115601),(330,123155906756641),(333,76171182131347190535807111),(338,139103993348269),(342,1121528813870252205),(343,5866771764703640297614),(346,8892389092256384262289),(356,596757225156504630926211858614),(359,1914056233065988110),(364,968390481808662663),(366,4132304886632550826000),(367,8264938578374802260001),(368,1121528813869998255),(369,98967926202513),(374,833263249520951440),(375,131953543487662),(376,9334831712004035739793),(381,307042076919425948391274004518),(386,17531416866987303042629638),(388,56826383301802037027020098710056026118),(394,8523328116583991533599),(398,88521223381088),(401,16980025523),(404,76473745654669071705620632),(408,1751943688910684175),(414,360331405596942367),(417,136905372278937),(418,47834259308566),(419,5866771763054372855950),(424,36572183006858804033962009),(425,4464512927989814886425),(426,9187564043225441599641),(427,2103172047373022330904),(429,55315034689386229911437448),(431,1139547611097522389),(432,136905372393641),(436,9335137998015014060238),(437,37782510941183411803652118),(445,37480648475195075696345126),(446,8080583695185146691626),(461,1139543210299138205),(462,103366736655276491151761423),(466,120410952949907),(475,220457719136328),(483,71032472508611137922777223),(493,50033618034741),(495,10604445729),(496,252569087823042508302728814614),(503,113652235457531251960594505),(509,57495885442114227014381814801655545862),(511,12987052816778589241376),(513,1139547611097522345),(514,128658296438834),(515,71282305685716634040921000708099268631),(516,118211594100883),(518,123155503128607),(524,12765556771658379026443),(526,13651113089833116254247),(527,32039412254177976394047494),(530,1612416773058781282),(531,9298240006267967348906),(536,583944648177385704629927037331646856708102),(537,240187873930742777726315520023),(539,1053962173599563979),(541,139104932995150),(543,119857237205085),(544,436892599731879950),(546,481935193277063238),(549,12765583798204147130397),(552,1085494517749325969),(553,7564079388915934544008),(555,936836694027665441),(556,117269752542751101043810383),(562,454664764074847113837390175494599036100635),(563,1504246261309063182),(564,119859249930267),(565,108203325476540737525309487),(566,8080619775119389679770),(567,8560329705974331482318),(568,563016481123344475),(570,20106541055307373028807192243696033815),(578,1837530776011939919),(589,391843406298734606),(590,62129386946608),(595,6936836653536768132494457265832008),(598,12618117929806504124441),(599,8486484175187554713800),(604,27506272508047993652527118),(607,7785300018),(610,986403780806500486),(612,856757880895007686586643243027),(614,10551893420373029634070),(620,826978101976098343806891646990),(623,203424886579250),(631,86871082541087),(632,112443752373287389384572978),(637,2914833287466285522969),(639,37782510941182860168790047),(641,1540279456911474758),(642,981886983817388059),(643,1540279456911474710),(644,1540279456911376406),(645,1540278906820018198),(646,113809922727967),(650,9335174024063186772175),(655,13356357008817132494890),(659,463903200970727471),(660,442414),(661,428),(663,62266542601536204991356950),(664,17833574512392270791196678),(666,1121523862779265176),(668,71335294236808805858263178),(672,1558296054712647754),(673,37783396389404198421544986),(674,1558296054712582170),(675,1558295504352788506),(676,837755294745616398),(681,120410079911963),(682,1058466323049431179),(684,837756402578751502),(686,18136064257743956060880902),(687,940939013525403961419945697309),(689,270248416054075421),(691,409860003831472150),(692,563016480384835613),(693,7707625170971004329743515822555164),(695,5755947167477362286647),(696,7859263322892843270280),(697,100949106403997718168330257),(698,67797402372312750923445173886997069834),(699,10551974491763392094230),(700,1058460275534192779),(701,17594266632214),(702,86441553675605619815735313),(703,86445796845599329597259807),(704,26599578080272879938953242),(705,355801964828901393),(707,510087517065607604627390545942),(711,12987016787981905887309),(712,1585320401323098144),(713,1585320401323032608),(714,626452067739111748440538898577),(726,120410617774219),(734,11437949715072487456823),(735,8634085119684489592865),(738,936862535235395729),(745,503669413082284387587133374349276860506156),(747,626446022704158281875865084041),(749,69521278376644494559953030),(753,1040449725651321031),(756,1670888794243072032),(759,76473745650164370754699433),(762,11585118260681968443421),(785,14020088496555383291949),(786,33853944816855327812714540),(787,61147003124512628533347499552801423432),(788,109412398870107956376723535),(790,104576031409769848825667615),(794,1058458625931321514),(796,767611684168065468537604784168),(797,1121528812594897041),(798,76473708756678421285077164),(799,9298244509316563935374),(803,1657386792527921232),(804,1657386792527921200),(805,72845344589573134576918664),(806,1657386792527724592),(808,5903665253401217884300),(809,9187577554025263587538),(811,1117015858729320480),(812,8043618172539877081231),(813,72845455256526777952116872),(814,2176963524517500731407),(820,12765592805402864934938),(823,75264524664630714949877933),(839,1117027412192166038),(842,563016481458970684),(843,7708187196958688130282974519984208),(844,104878779373510317423648799),(845,1396146123604934675),(847,1693419988130267224),(848,1693419988130267192),(849,1693419988130136120),(850,129206508535835),(851,8670956117324985524369),(853,1139547610493149365),(857,8523382166934332252302),(863,7707625169460437423097580949741640),(864,1711436585663037500),(865,1711436585662906428),(866,1711436585126035516),(871,123155906789409),(872,12987016787981905428497),(873,12987016787981637378080),(874,424),(875,68727597793372),(876,4612194957624229470234),(877,708172734500929640585205383199),(878,4464621029226963460152),(880,508960090113040416),(881,213856219643910),(882,8486466158039661658246),(883,216055242899462),(884,26296202859679909463449626),(885,213308745809960),(886,222652312666118),(887,224851335921670),(888,224853617901608),(889,15100797083),(890,3449143),(891,15100780697),(892,3514655),(893,3547451),(894,15704318051),(900,8634062628077853401235),(901,9150643506538532241505),(902,14020088509750865256508),(903,162181455118376),(904,29319698112917294823981078),(906,139104396009660),(908,4427475311459307946008),(909,7261726632732959085979889155498082),(912,3318049),(913,216057524879400),(914,218256548134952),(915,220455571390504),(916,76170591758938245439946782),(917,827030392371196752716760342545),(919,203426094538802),(921,162179173138438),(922,3350823),(925,15705358435),(926,986406525961584774),(927,463901001343385614),(928,24181431311148993462222862),(929,3547439),(931,203421664428114),(932,75264192001658714507755542),(933,12482699315),(934,129207784136843),(935,13208949747138566045766),(936,3547447),(937,9298276032309361516649),(940,139104396075125),(941,3416379),(942,2170366398229017461856369264246802),(943,1837521980254511180),(945,13872496542762679066649),(952,3187015),(953,218258695880776),(954,76171514199764864320848078),(955,222656742391880),(956,224306009833544),(957,3318099),(958,1058460275534078091),(960,6774587279018832520536411041497158),(962,4612194978516896579613),(963,48384350666774),(964,463919145969901590),(965,3481935),(966,3514703),(967,1080981022584717469),(968,3187027),(970,10551929453568162258970),(973,4169428061659701960721),(975,93698613920545754631823398),(976,3514711),(978,124829265653040831970082903),(980,32439284351002),(981,3514715),(984,28723617905),(985,563003285842886688),(988,13577312604388730871887),(989,3514721),(990,67707889642654075285930006),(991,117661972979861),(992,396364600662482975),(996,3357573164031870754841),(997,7416298266895443984529),(998,927837191353401366),(999,1058466322848489614),(1000,123709018054809),(1002,56826413324833400894414988),(1005,14094090326),(1006,12322780866295170981919),(1007,4612194984015663063088),(1008,3481963),(1009,4280040989702083723286),(1010,4612231004014105813047),(1011,1085495067438080145),(1012,33853944816845430664527933),(1014,76171182131347190535864527),(1016,3481969),(1017,3416427),(1020,4612208495364367941682),(1021,1135043456143368222),(1022,941321048107474976),(1023,986372986695770134),(1025,12618036867212570648598),(1029,1540350933690155030),(1031,126458200178759),(1032,3449191),(1033,544988886594748441),(1034,623996742093032377856596467912),(1035,138548934877277),(1037,68727597662268),(1038,1121516168144158866),(1039,508960090381549647),(1040,3416411),(1041,1062978718434410635),(1042,420),(1043,11585118278274758623261),(1044,463920795304517711),(1045,126455515504777),(1051,927828394320977935),(1063,1499182),(1068,1531950),(1079,15101198369),(1087,7637672709877644050571),(1099,7600878300365559554063),(1100,8264983605023549251617),(1101,8043618185727237677083),(1116,12987016787981636984849),(1130,8043744286519219970071),(1131,13893034119),(1135,138550948626493),(1138,9150670557278186627245),(1140,9150593986729276547159),(1145,9298276029017134923869),(1146,7933054828629254725777),(1148,1008920128266493985),(1153,129207314407563),(1155,59848248285538505636569102),(1156,12322934001327489499206),(1158,67706339863979995392180257),(1159,11142342353119804121105),(1161,1058459725644046478),(1162,1058459725644292241),(1163,8264979067335235330075),(1164,113643491678320666228826199),(1166,413),(1167,36573880323514957748928556),(1168,66528238829624),(1170,53332488618016),(1171,53332220182560),(1173,3481959),(1174,58830784872486),(1175,544999334170386520),(1176,129207314825423),(1177,9150666051479267770566),(1179,8523364149784292212875),(1180,132502963200105),(1182,116562259992721),(1183,3547423),(1184,129758144512043),(1185,11142297321521979711530),(1186,355810211233259546),(1187,114363101986887),(1189,118211392774279),(1190,409860003831472142),(1191,11142315338119512449038),(1192,1013423728900579470),(1193,14020088512500382261301),(1194,12323321319691535917070),(1196,1139543212648366288),(1197,136904768413849),(1198,851248505401106459),(1199,132506252337312),(1201,120407060603014),(1203,119857236893723),(1204,3099395317540793450536),(1205,66527433523256),(1206,1121530463741853896),(1207,120410416455834),(1208,3481903),(1211,136905372598441),(1213,136901547139241),(1214,120407194820742),(1215,3449175),(1219,463901001410535438),(1220,12618009843414642122777),(1221,1396148323769171990),(1222,9150593984536427307062),(1224,3416445),(1225,213310893555784),(1228,113813212414094),(1229,936862535235526801),(1234,4219253764885110406635521900691482),(1235,123709085573136),(1236,13651644583316341571634),(1237,139104060014760),(1238,968388282987126926),(1239,12987052816778924843040),(1240,55314997849942927288221841),(1241,24181431293125797785845777),(1242,120410953392282),(1245,50583642456090),(1246,86871888756769),(1247,123708950913169),(1248,123147517157401),(1249,13208413754460270542886),(1250,1053929181136314398),(1251,1085496717980688557),(1252,118211795402899),(1254,716158662347989131),(1255,108208048433064985868288047),(1256,17594266599438),(1257,139103993151661),(1259,12987588814957059964960),(1260,1116992773346967574),(1261,15100797081),(1262,3449203),(1264,75264524642109967161540760),(1265,50033685356566),(1266,986406530055766216),(1267,128658296061990),(1268,118208171532426),(1269,113808983597127),(1270,8486430115495793778730),(1271,1918659564040838266886),(1272,32340684347767820887670790),(1273,13208332681418425950255),(1274,8486470643495065673878),(1275,3416435),(1276,11142315338119445266446),(1277,1666400589724663858),(1278,945838393240854617),(1279,138555177107668),(1280,1396148323836420118),(1281,12323411414224139313166),(1282,132505379938511),(1285,1058466322848465038),(1286,129207784038539),(1287,111225640025575111036100625),(1288,1139543212648317098),(1291,126039851157201787302633498),(1292,139104597450987),(1293,14020088509751536082989),(1294,16980476085),(1296,1504317188130594886),(1297,86441553801710807428620317),(1298,120406859178123),(1299,481918149437308975),(1300,16175079631),(1301,1058466323049865370),(1302,139104932765884),(1303,968390482010407062),(1304,118207903088787),(1306,136349642858551),(1308,1302574),(1309,10604478497),(1313,968390482010407111),(1314,8264988108623579283489),(1317,129207314784410),(1318,1058466322915647686),(1319,1139547606466494617),(1321,10551803340134145040406),(1322,68727597629496),(1323,53332488683552),(1324,1135043461647253564),(1325,563003285842837578),(1327,127007620407462),(1328,16980541613),(1329,1053962723422486732),(1330,16926990841650492131688462),(1331,8043708259925788590112),(1332,916185044347716560333442605083),(1333,76473708761182573218447534),(1334,13356005721448725102666),(1335,62871485144761566481203340),(1336,1121528813870252208),(1342,1139539913509396685),(1343,1139539913509298381),(1344,12987070831177098764368),(1345,1121528813870096557),(1346,12618036865563303231567),(1347,1085494518957400233),(1348,12987052816778052313120),(1349,1035925232752582790),(1350,32989308665882),(1351,13651612981694099316791),(1353,76473450479738993235148974),(1354,131955220553809),(1355,32438948806682),(1356,30790016974870),(1357,544983387359035417),(1358,14430126215),(1359,113813010128967),(1362,1139544862251368652),(1364,1035946125889749192),(1365,8486466158589753508040),(1366,123323420671523352985853984),(1367,299607785746815195682787483658),(1368,13208413754460270772294),(1369,136904701657257),(1370,381),(1371,1040455772629557383),(1372,136905574195431),(1373,94909310897861870236352559),(1374,129207314825421),(1375,1121528814205788361),(1376,100949475365906288218857546),(1377,891425031574052344718489616454),(1378,1612416766616289350),(1379,11437373169657520209951),(1380,8707921672962785788108),(1381,34155954825249060334985233),(1383,1121528814205984976),(1384,10551893412126692425745),(1385,118211795427475),(1386,1842020078430904330),(1387,123623216985036756824997898),(1388,26297235985448724523532298),(1389,3911169165215450349574),(1390,123709018054801),(1391,720663361888641039),(1393,14698102867),(1394,14697521179),(1395,409868250168680467),(1397,12322906976431257542670),(1398,355810211233259542),(1399,13651576987534247272498),(1400,1558357077608030234),(1401,114860719424487787185266717),(1402,4612100399624912068634),(1403,1121528813870399654),(1404,9298240006267967471818),(1405,8671010166567827783815),(1406,12618009843415447429145),(1408,203426094669906),(1409,297137346941367964621597106216),(1410,32989308600346),(1411,76473450479738995181469900),(1412,129207314809039),(1415,37783396502006285545832488),(1416,563012083009781840),(1417,481918149437284378),(1418,30830486416546749686562822),(1419,9335174029561348923596),(1420,14698561563),(1421,14698496027),(1422,113813212053594),(1424,76171182131347190535807180),(1425,4612095893826194300954),(1426,14429634643),(1427,16711614581),(1428,139104396075189),(1429,139104865845460),(1431,931039717331005828323848421448),(1432,1053962166820683855),(1433,179771359182854),(1436,132503232192657),(1437,931042139019765988246130925609),(1438,14020088512500718198876),(1439,119861197570246),(1440,127008224501961),(1441,1085494518957662409),(1443,68311725110943160459386910),(1444,14430126103),(1445,827043686533867342118183862342),(1446,1121523315976626377),(1447,851282596570955932),(1449,127008022667399),(1450,118210789040281),(1451,111230030490288337657126959),(1452,1504253408134668358),(1454,139104865845459),(1455,3800385095994014294027),(1456,1139547061341741268),(1457,1139514621117661341),(1458,37480131907821365445066780),(1459,222108463186019),(1460,1085496717980950733),(1461,986406529451401350),(1462,11437373171306787553299),(1463,986406530055225478),(1465,1630361895557636173),(1466,198465338834984),(1468,311),(1469,1612345298024603689),(1470,127008022642823),(1471,1053968768856514614),(1472,118207768879242),(1473,120410886275274),(1474,129207314858189),(1475,1085481871217631337),(1476,50583642497050),(1477,13577366650333038387277),(1478,544988887064903712),(1479,14429085719),(1480,32989308706842),(1481,14698102859),(1482,139104865886413),(1483,91277847448039477437923375),(1484,32038452888361113923944458),(1485,127008022716551),(1486,8560329705972183711912),(1487,716158662482206859),(1488,127008023060630),(1489,16712106041),(1490,1135044011470151891),(1491,1121528813870399662),(1492,14698496083),(1493,1540278906014392339),(1494,1085496717980852429),(1495,132505379938449),(1496,71032730754029767500349595),(1497,1121523315976560841),(1498,127008022913159),(1499,1540281106246066246),(1500,138555177181385),(1501,1121498024121827481),(1502,120410617389203),(1503,8523413693780991590574),(1504,139104597008565),(1505,86441553675610017862246425),(1506,138555176919241),(1507,56831271407087194713720835609845137439),(1508,8670987648569691291822),(1509,7785431122),(1510,911193692718559914615343013959),(1511,1612416773058781222),(1512,13208990287230585585702),(1513,515045622238861879591110434838),(1514,139103992914077),(1515,532377693172809480414463901836),(1517,6752269527285920612497),(1518,103367622153040725921095702),(1519,8707921672962785788105),(1520,15101173963),(1521,139100905865373),(1523,130306826453197),(1524,75264524642109967228846253),(1525,53199119357155448965939336),(1526,138554908500148),(1527,100949475365906288218857486),(1528,120410886234317),(1529,8670987639222433071242),(1530,136351656902713),(1531,1139547611030405333),(1532,9335174029561080414408),(1534,240187269024894923367306575878),(1536,113809252556943),(1537,1139547611365736648),(1539,9335174029561348849864),(1540,626472924366164547869358022856),(1541,1139547610761756872),(1542,1666400588180938805),(1543,86441553765684210439544854),(1544,1139547060938899656),(1545,119861197529289),(1547,10551929453568162258958),(1548,12765561280206010277919),(1549,76171514199764861837590708),(1550,27808651527885493341773846),(1551,9298244509318241714379),(1552,1058460275534569670),(1554,86441553801713007995387935),(1555,130304208887976),(1558,307043284074141945967138824220),(1559,37782879731931553494065183),(1560,4612167936026800939039),(1561,136904701190297),(1563,85216111026218),(1564,74961665669069155716038686),(1567,12322934001327489499150),(1568,83566574952471),(1569,139104932528309),(1570,1085491219147604110),(1571,13355924651156800397354),(1573,116009685147786),(1574,118211392749703),(1575,579421832554398342737652990090),(1576,1116992771535577142),(1577,1842004685268148230),(1578,1824007878944710662),(1579,129206643695786),(1580,8560329705972183736494),(1581,14698496147),(1582,139104596959389),(1583,1044962122311000233),(1584,71032730812578762820239498),(1585,123708950970513),(1586,846764701413171340),(1587,1414162722144362522),(1588,108202698242195238399959087),(1589,13355929156954645700650),(1590,8195009662498192237714924686901287),(1592,563016480452206679),(1593,8523382166934332694682),(1597,136904768422005),(1600,11437229051170372370439),(1601,37781108826483329887191071),(1602,436899197002973213),(1603,8523413684433464967302),(1604,1396148323836420134),(1605,6789122481387425939603),(1606,8892339564757392293904),(1607,1040445877024710791),(1609,7932820613957418115208),(1612,31131758528153741401669642),(1613,58830784905258),(1614,26391433527334),(1615,13651113082135461191735),(1616,436899196801646618),(1618,12986944727088460570656),(1619,127008023109782),(1620,128107534688406),(1621,53882311598165),(1622,17044175241230),(1623,120410080534685),(1626,11585118260682304167978),(1628,30829600828698431366184966),(1629,12617969311018801094687),(1630,481917599077490714),(1631,1139543210299195573),(1632,12987016787981905813536),(1633,123155906691105),(1635,59380809392170),(1636,14020088505352952709171),(1637,26296202859679909463449614),(1638,1139543212648112304),(1639,8634112156669644849190),(1640,13577731441903123890273),(1641,113260301246479),(1642,164378196393990),(1643,119853948723275),(1644,8523413693231168536710),(1645,481930244065239087),(1646,127008760971335),(1647,1139539913509036205),(1648,1080977166776893528),(1650,9187428909396083916950),(1652,1139543212648366256),(1655,1053968768856653883),(1656,13208922725544895512623),(1657,8855364955734205489222),(1658,120410080518283),(1659,129207314391179),(1660,32439351566358),(1661,13577348635934797389872),(1663,1121528814205984944),(1664,1049465722005807314),(1665,481917599413035034),(1666,231453774987314),(1667,16175079636),(1668,139104932765865),(1669,10551893411576601034759),(1670,1139544862318485692),(1671,100065759387671),(1672,1711498158918238268),(1673,11585037196439035723823),(1674,120410617634973),(1675,12765556774403601195019),(1676,13355929156955920621615),(1678,1121523315976298665),(1680,1058466322915647630),(1682,14905478146905801613352),(1683,1049465171444646094),(1684,1135011022027235487),(1686,134704805863570),(1687,8670879544034477555811),(1688,8892344068353730928655),(1689,139103993176252),(1690,8486430102296889712670),(1691,1135011022429913265),(1693,129207314800794),(1695,118211594149912),(1696,139104396075196),(1697,8855450578560132645008),(1698,8707921672960638042284),(1699,9298240006267967209642),(1700,8671005660219421343883),(1701,10551803352778528759833),(1702,563003285842821152),(1703,3874072990348069928984),(1704,128103306305670),(1705,4612212999513684181024),(1706,13872496542763753201720),(1707,120410080764061),(1709,12618117932005862875158),(1710,136903225057464),(1712,13355924640160543039530),(1714,544988887132012576),(1715,75264524642109965081100456),(1717,544988887400448032),(1718,28455182449),(1719,409860005375066123),(1720,7896044219949998620695),(1721,1085495067438088337),(1722,371),(1723,100949106358957323512569887),(1724,11437373169657520111647),(1725,30239925518358),(1726,63777782030386),(1727,1819518574713471015),(1728,563012083009773610),(1729,131951059410991),(1731,1080965627274182828),(1732,594274089419844137426158207116),(1733,12322888959833724805134),(1734,10994750418568285085706),(1735,1824026575072108616),(1736,8671005660219421368459),(1737,9298240006267967193133),(1738,1837537373954220104),(1739,1058470171944239243),(1741,15089702393262884872232),(1742,1842038771873669164),(1743,123617277286611945135743031),(1744,67707483562114764608946209),(1745,833266548458487961),(1746,114363102445583),(1747,1040445877024596103),(1748,1657439569421631536),(1749,106390084321065885076029457),(1750,129207314800787),(1751,299610809242095478857383075846),(1755,1751932692720738310),(1756,127008760971369),(1757,1085496717511073962),(1759,1751930493697449994),(1760,792729752825872427),(1761,986399371216281622),(1762,1121530461124231337),(1763,891425031574052344718489354278),(1764,1121523314298642585),(1765,1058466322848104531),(1766,11437526291494759424041),(1767,6288294709540321106910483858055195),(1768,17833574498879822037737478),(1770,299598718729367594470465421318),(1771,1121528813869989997),(1773,9335174032310597722319),(1774,1000367381845491118793814278184),(1775,1823983689688825871),(1776,1139543212648169648),(1777,132506251952273),(1778,132506251927697),(1779,1085495068646301872),(1783,72845455256526777952116878),(1787,7416419864085382987921),(1788,139104932561077),(1790,1010267275345448851108805279782),(1791,86441553765684210439553055),(1792,123708950945937),(1794,15100747921),(1795,1135026959375073312),(1797,1085494517682217105),(1800,1121528812259319953),(1801,1414190210337841178),(1804,136901345615989),(1805,139104932503705),(1809,113259361722383),(1811,9335137998015349203089),(1812,15100780689),(1815,136905372786872),(1817,1121498023584923801),(1818,94909975052706117683920943),(1819,9334831712004035788945),(1821,7563885732483294199953),(1822,7859033637662647066764),(1824,139104597016685),(1825,62871780292669494613074056),(1826,7859141725703172726934),(1827,7859159740101682208908),(1828,13651032017342168522807),(1830,1824007880823758854),(1831,792727004046802990),(1835,1121528813870047385),(1836,11142761248908380553254),(1837,98967926169768),(1839,13208350699117684908079),(1840,118211795673235),(1841,118211393020039),(1842,123705595469969),(1847,8855486620552029077654),(1850,10551803340134145040398),(1853,846763051541692443),(1855,28110587807869520008265734),(1857,11142090152090762821673),(1858,8744535901645330137228),(1859,9187564045425672847533),(1860,544988887400505424),(1862,7896044216647773003834),(1863,435805674616520401644369838214),(1866,1139539912234213546),(1868,225331384312115152915699851293),(1871,79172421165135),(1874,7261726632733180496448369571192930),(1875,16912425077),(1876,26297162157915291007500302),(1877,9335174030111238922385),(1878,26296313544650700127199261),(1880,1558295504688332826),(1882,16980582581),(1883,132503030800430),(1886,136901614207129),(1892,1843233),(1893,15100747792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c095c1870a99 0x1b3c0668b6a83e7 0x1b3c26b8bbc864f 0xbfc5a38d7a8817) (w 0x4b43a08895011e 0x22440af82790202 0x11f416982e304c2 0x88c01c80c7018a)) (q (w 0x38dc46385a9077e 0x10ac07b80f9117a 0x340c5843500be 0x2334004806f04fe) (w 0xa5406681e50816 0x103c4548cc30d9e 0x3dc69b427f864e 0x314037820d0386))) (q (q (w 0x10ac71e83bf0072 0xa540f2806f00be 0x17e35a8cc30d9e 0x3c40e0831f033d) (w 0x17c00480f309ae 0x1b3c14a80cd03ca 0xc9c13f89630d6a 0x17e76480cd0d9e)) (q (w 0x3c60938a2503c5 0x17c1d280cd0011 0x3c60f280f084ff 0x12fc1a58b271469) (w 0x40457182ff19f2 0xeac44a81f9173e 0x3b2413f80f11152 0x24c00440f180be)))) (q (q (q (w 0x7d4071812703c6 0x7941d280cd01e2 0x17c4be805f1d92 0x2c94225405f819a) (w 0x230429587ab10ce 0x49c454805f1186 0x24f423b40f183ea 0xa3c151807084ff)) (q (w 0x24c037812700ce 0x22033c181173e 0xa3e06689e91392 0x2074287878f14dd) (w 0x27641a588c51c5e 0x51417f8a01045e 0x65c3a8889503ca 0x404093884d1152))) (q (q (w 0x2e7c049806f1122 0x17c1478007075a 0x2312147c0f10756 0x514112822f126e) (w 0xeb444881970ea2 0x49c4f4884d1152 0xa3c04d83ab112a 0x2e7c1a380088547)) (q (w 0xa3c04d82a3064f 0xc9a147c0f1019a 0x23d2151c09b019a 0xa8c4f4893d00e6) (w 0x32c13180408547 0x60407e4041818e 0x79409389e901fb 0x1ec207814a84c7))))) (q (q (q (q (w 0x18dc67988c68297 0x116c15883a10c62 0x39428c83c10296 0x7840e181bf0656) (w 0x23040208009117a 0x98c5cf80cd03ca 0xee402f828f0546 0x1942020c0f100f2)) (q (w 0x58c0d0414b82fe 0x7940a580088343 0x52e03c8b9f019a 0x78617f8a27118d) (w 0xa3c131814b0081 0x784448404181e2 0x31941d683830a72 0x2254066800903ca))) (q (q (w 0x11544548b9f0756 0x98c03c8041089e 0x3412020c0f1051e 0x7845f988250b42) (w 0x39417f81c10706 0xeb42898891097a 0xeac44a81e502fe 0x52e5cf805f0872)) (q (w 0x52c02f84dd0a25 0xa3c13188a90546 0x106461804101e2 0x23120a5c18110fd) (w 0x786448898700da 0x2814330826b0239 0x1ec0f082d31b06 0x240bf81e315a6)))) (q (q (q (w 0x22440a583ab112a 0x49c06681e5075a 0x154448411d83f2 0x49c08e88bd075a) (w 0x3b24078804103f2 0x324c07685d68083 0x30451881be80ab 0x3cc09081e51926)) (q (w 0x3b2466186cf052a 0x9341a040f18082 0x111418b87511732 0x1ea467c8299032e) (w 0x22540d982ff0b0e 0x13742898101025a 0x10443d805f08d2 0xa5423e83c1023b))) (q (q (w 0x17c45e88c11152 0x3b240788009008a 0x17c59f80cd0082 0x144c09681b281e3) (w 0x22a414a8c19097a 0xbac486414b90f6 0x156c4668be3006e 0x6fc1c186590296)) (q (w 0x230414a81e500ae 0x21ec02f84691186 0x1b3c066800900de 0x2b4c09e80411986) (w 0x104367829501f2 0x3c41dd83bd096a 0xe0c02b40f19d92 0x2b4c466855b15ea)))))) (q (q (q (q (q (w 0x230445481e517ee 0x230c367829501f2 0x10443d805f08d2 0x71c0608c92827b) (w 0x3ac0d9838300ae 0x21ec4618469027a 0x129402f80cd03ca 0x1b4367893d01f2)) (q (w 0x10407882951986 0x7b437b89bc8183 0x10407880c10946 0x3ae0f284568183) (w 0x2242078c0c110dd 0xa4c448413d813a 0x2b4c03c83be83c3 0x17416380090196))) (q (q (w 0x27436780cd03ca 0x183437e405d81d6 0xb4416986490c26 0x2ac411285a100ba) (w 0xa4c46485cd1386 0x1fbc04e84790782 0x3ac4128811123a 0x3c446288cb0182)) (q (w 0x2dc0df405d8082 0x36840798c9301da 0x5dc2a3840f08ee 0x2fc2898883097a) (w 0x3340f283af025a 0x22a436780c101d6 0x174020805f1182 0x3c4465852b0f56)))) (q (q (q (w 0x390c649800880bb 0x3c4367805d0072 0x30407580cd03ca 0x10407581e70082) (w 0x1041ef405d8182 0x79e23888c281d7 0x10b40048b811915 0x79c309860b1592)) (q (w 0x3340f28d550696 0x230436785a701d6 0x231402f891d101a 0x3c4465867500ba) (w 0x2f7c05342638082 0x169c06082631192 0x17446681e70c26 0x3c402f88c11196))) (q (q (w 0x9e417f852884c7 0x231c2d18c470cda 0x19d401e89f70fe6 0x231446682631196) (w 0x17c460805d117a 0x19dc4b442639152 0xbfc115866d0cf2 0xf041e28b55112a)) (q (w 0x168c30b86191562 0x1442135c8251022 0x245c083eb00aa 0x182c564842d0772) (w 0x330c36780cd03ca 0x105c13585fc80ab 0x1ee4461426b8b46 0x9ac46380550c26))))) (q (q (q (q (w 0x232c46085a70b9a 0x27dc3f9891d0fde 0x98c45e88c5007a 0x17407580f11152) (w 0x156464805f0082 0x184c59583bb014d 0x231c2d184170bfa 0x23042d38b95160e)) (q (w 0x22f4462803d0fe6 0x30402f826300aa 0x261c448405580ba 0x31c16982e300f6) (w 0x1bc07b814f019e 0x29e67c889480bb 0xd2c40e8d270d61 0x404096889519f2))) (q (q (w 0x12ba063c0cd0bb6 0x3cc56985130f96 0x330c36780c70242 0x3b471d40c7852a) (w 0x3cc5698513077e 0x2b1435440eb8242 0x144c28b8d2d0782 0xcb45f18d3681db)) (q (w 0x54c0a786ad00ae 0x168c412881101da 0x390c06588c7006e 0x246d0806f0efa) (w 0x3340638c1301d6 0xa544628cc30d9e 0x1540f2859f1152 0x15602f80410182)))) (q (q (q (w 0x83469b86590195 0x3aa063c06f00ae 0x3cc09081e50f96 0x3ac1078cc281d7) (w 0x48402080cd03ca 0x472075c0411476 0xe0c1e081c701f2 0x1eac25e814b0a1e)) (q (w 0x22a40f2852b1376 0x1bc02288bd1182 0x1b3c06680eb0012 0x21ec02f84691986) (w 0x3c44618a950082 0x2242022c05500da 0x3dc61680cb05c6 0x29140e3855b0cb2))) (q (q (w 0x11a40d98383008a 0x3040f2887b1186 0x69c02f88c11152 0x334075800900de) (w 0x1040788cc30d9e 0x2f8c0634045912a 0x3e40ad8057064a 0x4b45ed851309ba)) (q (w 0x1b3c060805f03ca 0x3ac07880091986 0x2322063c0cd0082 0x3a12022c0c7008a) (w 0xba46f7865f0cb2 0x6fc0d080568197 0x3dc228822280af 0x79402280cb00ae))))))) (q (q (q (q (q (q (w 0x2403788a90182 0x330c36780cd01d6 0x15402f804101e2 0x2242022c0c7112a) (w 0x9840af405585ce 0xf7a02bc037019e 0x6f2020c041008a 0xe02022c0f70722)) (q (w 0x3061d1805f8616 0x1f540048189050e 0x7941108077072a 0x1b3c14a8041019a) (w 0x11406040779986 0x192a060c1e50082 0x2ad436040c785d6 0x1a5446388230c26))) (q (q (w 0x9a446540cb8cea 0xdc06388c90196 0x330c03b8223052a 0x2f6a063c1e50d9e) (w 0x1a4406340cb825a 0x2262063c8cd077a 0xe6414a869101f2 0x17446240cf8d9e)) (q (w 0x225420083dd00ae 0x32c44c80f9077e 0x3041c18399018e 0x330c00380770446) (w 0xa543678189008a 0x230a02bc1e50082 0x3fc40d88c10ab6 0xd9c6e2405d9192)))) (q (q (q (w 0x15c01d805d1196 0x33c44c80f9077e 0xe0c1cc88cd018e 0x88c0038cc30182) (w 0xa543678189008a 0xee03b81e50082 0x62401d837f1489 0x56201dc6cf0082)) (q (w 0x3cc0228223006e 0xec00481850242 0xa5402080cd03ca 0xee03b8cc30d9e) (w 0xefc111830701e9 0x48407987cb006e 0x1e40048c93030a 0x330c03b803b00de))) (q (q (w 0x3340f282950d9e 0xe9c0f2859b0082 0xcc4375403b8082 0x16e42078d2e8083) (w 0x145c25e83c10a8e 0x14ac3d58133153a 0x71446388251022 0x225445e88c1045e)) (q (w 0x22441d383ab0b56 0x60c0b18c4d075a 0x25c101813303c6 0x340c47b40458012) (w 0x78c0b188911736 0xeb409980970406 0x9bc6308bf280af 0x15c5be87a90b4e))))) (q (q (q (q (w 0x78c0b18183008a 0x4cc04b8c4d0406 0x15e1d383ad0012 0xeac02b8b9b113d) (w 0x10e2022c009008a 0x846678bf308a6 0x8bc28b85a70782 0x1144498b9b1166)) (q (w 0x4cc62681e30306 0xeac1018009012e 0x1161d68891074e 0x19846548e3b077d) (w 0x2a540504057975e 0x14ac3c688c3117a 0xd1c04d807b00bb 0x2e40df4077825e))) (q (q (w 0x134c072807700ae 0x4bc1a3817f0406 0xc7c0de4057808a 0x15c097851280ef) (w 0x99c29a4045808a 0x3f202bcd510d62 0x49c10189cd09ea 0xe8204bc045173e)) (q (w 0x24c1018d2900e2 0x286421b806680e3 0x70c27b80fb00e2 0x2ebc25289cd0a9e) (w 0xe9c101809717ae 0x1bc0c08093075a 0x19e0228b9f024e 0x2fd408080a71151)))) (q (q (q (w 0x1c61d58b9f024e 0x25e10f82ef1d1d 0xaa45f18d8712f5 0x1c402b80c51a6e) (w 0x49c03380970386 0x24c5cf818100de 0xe9c1d680450006 0x1b12022c2030756)) (q (w 0x192410d858b053a 0x2e2c58787770c8e 0x1adc32340578cfe 0x1a7c02b84911d12) (w 0x1fbc406834f069a 0xf448e896b1322 0xf9462740578a46 0x582001c0031b4e))) (q (q (w 0x2e3c4dd406781e6 0x373414040718af6 0x36fc37686eb0e72 0x2e44633804b0712) (w 0x594089810d0f52 0x24e17f85771cea 0x1ed42b38ca508e9 0x188c1db4097923a)) (q (w 0xd6438c87550716 0xc5c18c86c28143 0x146c3f140a18142 0xf4a053c4c10cf6) (w 0x314a05cc9930ee2 0x5c42bd40c18116 0x44009892c818b 0x13c02880ba818f)))))) (q (q (q (q (q (w 0x3361298e828197 0x2302067c2391121 0x1f12075c4691712 0x1c2c46140ed8eee) (w 0x124223830881e3 0x295c3d083f10026 0x14ac3c3857b13a2 0x3d64f187bd11c2)) (q (w 0x4c52b8195124d 0x141c2bd89d10092 0x3e63c3852b0f42 0x3ee457836b1175) (w 0x3f6263855b1839 0x1e845db83f1094d 0x3fe2958a57124e 0x476464824514e1))) (q (q (w 0x22ba090c7330469 0x2382096c2ff098e 0x107c0ea412f922e 0x1eac37c8ca11d62) (w 0x5cc65641338a56 0x8d439886e7010a 0xbfc5008341069e 0x202a0a5c1970ea2)) (q (w 0x177c3f3414f92fe 0x56608b898a82a7 0x121c1e48b59178d 0x2b543af415b9982) (w 0x58607f83e11942 0x249a0bfc7771afd 0x255448341818922 0x14ac3c688c9106a)))) (q (q (q (w 0x22446c182c3044a 0x25320c2c1970e86 0x224c44d81611a2e 0x62629587ab113a) (w 0x45c3ca83e1025d 0x22fc29586f90312 0x15e2e68056825f 0x22f20c4c7df1179)) (q (w 0x15120cac8c11bfe 0x10fc0d0c92508be 0x1be40ea88c31182 0x1b3c01e852b1042) (w 0x26aa0dec5050392 0x18ac06981c38416 0x10cc6df845881a7 0x1be40a888a511fe))) (q (q (w 0x11d444a41c58a56 0x32940d081c51512 0x14ac37c81d50f76 0x11a406988c30af6) (w 0x6f41d4803d1042 0x156c20388a6838b 0x7542bd81a111e6 0x11a4461852b0df2)) (q (w 0xea401e8821038a 0x384c31241c59182 0x34c46681e718e2 0x18b42a388c70822) (w 0x22a446584c702ee 0x71401d88bf1182 0x1d6c0de86430b56 0x2512069c03d1042))))) (q (q (q (q (w 0x6f6069889108d2 0x31c45e587591199 0x231c37787c70b4a 0x303c3168419022a) (w 0x22a446584c70992 0x16ac0de803b117e 0x1e8437c803d1042 0x230406988910a56)) (q (w 0x299c7028c4081a7 0x251444883a9112a 0x34c22e81c90ace 0x13ba0dec8a902ee) (w 0x7240de81e51bc6 0x22f4069c8c101a6 0x5846468476837b 0x329c45f8eb1081e))) (q (q (w 0x40403d808300fa 0xf42b3894d1042 0x22a40e2c1770b56 0x6f41d4889101a6) (w 0x3ac42078c44838f 0xf44a6882100f6 0x22a40bb806d117e 0x4ba0dec1bd038e)) (q (w 0x16ac45e806d1452 0x4ba0dec1bd01a6 0x1fa2097c5ab00da 0x1c341fb84490a5a) (w 0x71e6a687b308e2 0x1a3a0f3c06d117d 0x83e5a186cb0736 0x27e211cc9a508f1)))) (q (q (q (w 0x172423c822500f6 0x6f60de88c0848b 0x6920e1c62b0385 0x16541c1835b016e) (w 0x368404a8b13023e 0x70c29188c70472 0x166c70582951186 0x22442528da703ca)) (q (w 0xec45f84c70752 0x353a04ac8cb1152 0x1bec351869f042e 0x1eb4406881905f2) (w 0x148c09b87a50a86 0x131c4e088c30ab6 0x167433a803b117e 0x22a44658095119a))) (q (q (w 0x129446081e508d2 0x143419981c909de 0x2560de80d3117a 0x11cc03d83c11d51) (w 0x1a64758840f08ee 0x131c23488a91196 0x34c45e84a51182 0x225408b81c909de)) (q (w 0x6f401d88bf012a 0xea44a28890812b 0x4de6df86ea81a7 0x25e04b85330865) (w 0x20c6538161117d 0x159c1d488910202 0x5dc22e85ab129a 0x6f629181e682c3)))))))) (q (q (q (q (q (q (q (w 0x1b423b8af1117d 0x14ac4a687ab00f6 0x147405c421782ee 0x278c0ec83f30026) (w 0x65c49f84cd068a 0x14ac3d585470886 0x230a05ccb89098e 0x2f0c04b884d1c0a)) (q (w 0x34c533893f112a 0x72445e81970ace 0x25e45484691182 0x230c0b0845d025d) (w 0x4be04b88a91182 0x253410b807d134d 0x79a10bc8a9109e 0x22542b38239822e))) (q (q (w 0x230404b812f042e 0x155c07440979152 0xec45f8487073a 0x122c65580e8825f) (w 0x1c7c3e281ff0b4a 0x303c08a80010dda 0x4bc2638419011e 0x1eac0cb893f0992)) (q (w 0x1e343d0803b117e 0x342c0a540e98a56 0x3a44278895022e 0x1e843d584c9095a) (w 0x65c29580eb127e 0x16ac45e81df0bee 0x22fc26388a908d2 0x28ec0d388c10076)))) (q (q (q (w 0x19a074c1c9012e 0x3cc178835b1b46 0x11ec2398da1017a 0x156c5db88cd0782) (w 0x330c46188f90a46 0xec45f81e51196 0x3ac4426840f0b36 0x1e843d581010212)) (q (w 0x213c29580b901d6 0x28ec0f284690b56 0x25c01d88bf0392 0x25446480e91182) (w 0x148c4f140679196 0x166c01d88bf1186 0x22fc0338895022e 0x232c04b81e50076))) (q (q (w 0x1bc43af40679182 0x25e07b820c812b 0x2e623f85650b25 0xefc50c84f30a9d) (w 0xa0205ecb95199a 0x1e3439540e999aa 0x3de0cb852b127e 0x1ed462980b90ebd)) (q (w 0x66c48e857b0116 0x2c6c4a2412f93a2 0xb64004419b917a 0x219c1378cf71b76) (w 0x233433a804706fa 0x316c2a584d116c2 0x225417f88cb00ce 0x45c07c41df9152))))) (q (q (q (q (w 0x77c07cc8bf0a46 0x66c427889501e2 0x230c46580670392 0x19dc2608bca8337) (w 0x1dfc3bc85a507aa 0x1f7400b8c530f8e 0x14ac3da878d1512 0x25145768441123a)) (q (w 0x77e45e81c919a6 0x3e45c0825d0e79 0x77c427889501e2 0x66c2078429086a) (w 0x17dc03385ab0392 0x3c646188cb1152 0x213c5aa83c10679 0x144c5be8b6e81f3))) (q (q (w 0x24c4338cf71702 0x1bec42680f9112a 0x14dc37c86f5117e 0x14ac4128657032e) (w 0x22a42fb80670dc2 0x23244618a951196 0x3962049c8bd01e2 0x36b401340f1844a)) (q (w 0x19c049800d00da 0x1c4454f858081f3 0x148c08b855102c6 0x3e444a806d117e) (w 0x24c21788c31196 0x312c52f409380ce 0x153c1238c11086a 0x3e62cb89b50aa2)))) (q (q (q (w 0xf5408487d11099 0xfc400b8c530efe 0x103c23387dd08fa 0x14ac0b1878d0aa2) (w 0x334c57689450a92 0x24c03385ab0392 0x2132084c8bd1152 0x58c1a885831d96)) (q (w 0x220cdc8cb01f2 0x153c2d68187047a 0x12f443385a1157a 0x19d44fd85f50cda) (w 0x277437d819b119a 0x19c0498825032e 0x22a444a82ff1196 0x5bc045814a8127))) (q (q (w 0x22fc08b857b13a2 0x224442788950126 0x232c45485ab0212 0x45c6e14093917a) (w 0x316c45f8027112a 0x24c217800d00da 0x147456c409380ce 0x153c25e83450a0e)) (q (w 0x13340b1817302de 0x42629587a10df2 0x4240b184811405 0x14ac3c686f9099a) (w 0x77e01a85708337 0x24c40308b83003a 0x206435f41ff885e 0x159433a891d1d12)))))) (q (q (q (q (q (w 0xefa106c3b1076a 0x12c432d42479c8a 0x91c01c835b0446 0xd2c10681090202) (w 0x9b40e188cd14aa 0x330c14a81e5109e 0x22f445f88c30a46 0x232c0e48a3b170a)) (q (w 0xec03385f71152 0x88a0e1c6430126 0x82e594820b1c4e 0xf2c26581090295) (w 0x148c3e084bf041a 0x233433a82ff022e 0x190c0e188950416 0x330c01d88bf0b56))) (q (q (w 0x72451d88bd1186 0x17dc04988a91196 0x77c004410980ce 0x2e0c62d854b0387) (w 0x66c2338101081e 0x330c14a81e519a6 0x22f4295878d0392 0x52a0cdc03b117e)) (q (w 0x1f0465d83cb0996 0x66c4278895022e 0x232454a852b0f42 0x16ac45e8cf70212) (w 0x148c51d88a900ce 0x232c01d88bf1186 0x19c0ff80930392 0x330c14a803b03ca)))) (q (q (q (w 0x24a084c1c90126 0x4ba049c1091d92 0x5465c4109822e 0x1d7c55640158496) (w 0x2e544f28a62825f 0x3da0cdc5a91686 0x2f345ac40f78912 0x544fc41df889a)) (q (w 0x2bb40b9816f129e 0xccc42780d319a6 0x1d0c45e85ab0392 0x148c65d4015832e) (w 0x66c53188bf097a 0x14b455640d3972a 0x66e05c8a890ef2 0x1a8464482510c71))) (q (q (w 0x30bc0cd87351b3a 0x7fe17f86751436 0x14ac3d080d300cd 0x5444a81ff119a) (w 0x203440c88250dea 0x231c45e891d0f6a 0x16ac04988a91196 0x294c0428dbe81a7)) (q (w 0x77c5b289931cea 0x23243708cc10a5a 0x5444a81ff01a6 0x19c29d85ab1512) (w 0x231c46588a90b52 0x1fbc3da88bd1186 0x1be448e8819101a 0x209437a852b0f1a))))) (q (q (q (q (w 0x2fac0dc40d38126 0x336401281290042 0x27e416982250b92 0x213c5438cd3129e) (w 0x1d0c46388a90b52 0x2c646814021832e 0x12f426583cb0296 0x1e8408b8cbb0f82)) (q (w 0x9601d88bf0a56 0x66411b8cdb0e1d 0x104c20d83c30796 0x27e419e82d705aa) (w 0x232454a894f187e 0x2254427802119a6 0x1b3c6618523004a 0x79401d88bf052a))) (q (q (w 0x65c3c6874301a6 0x231c46188bd0a56 0x16ac0e488a91196 0x22010c09300ce) (w 0x9655b800d0262 0x34e35984e116c9 0xefc63985e10591 0x61c2a784d5140a)) (q (w 0x103c6b08cbc8263 0x9e42a7854b02c6 0x9141e08503097a 0x1d0c3d087f308fa) (w 0x14ac01e8b8d0a46 0x213c01288bf032e 0x52e46388a90b52 0x305c23e83151b49)))) (q (q (q (w 0x1b445f86570a46 0x232c0108197127e 0x4c20dcc8951186 0x52c0dc4131972a) (w 0x24c46580670042 0xe0c589414b9186 0x142405981cb0373 0x1d0c3d082450782)) (q (w 0x16a442781970a56 0x2ce01d88bf03ca 0x23341498c2f1121 0x2cc44a813105fe) (w 0x12946d3800901e6 0xa543678cc30a46 0x7240a5803b117e 0x19c010800d0b52))) (q (q (w 0x24c46388cb1152 0x5cc0ea41319186 0x140c08a81990106 0x123412283c10a12) (w 0x148c32b847d0922 0x14ac3d088cb1186 0x1354236414b909e 0x2cc24f893d1266)) (q (w 0xa5436780f3030e 0x340e480270296 0x24fc3a185a904be 0x148c45c8835032e) (w 0x232448e87b51196 0x1722059c8c3118e 0x225418a8159044a 0x65c29187510166))))))) (q (q (q (q (q (q (w 0x230c098825f117e 0x16a401088a91196 0x75a010c09300ce 0x58c3ff40678226) (w 0x3042bd40b38af6 0x43437740c193a2 0x20da060c0c10226 0x7240eb852f1c52)) (q (w 0x231a098c52b0df2 0x5604988a9002a 0x52e0f2859b0041 0x28a40104015802a) (w 0x128c2cb41cb802a 0x231c13c890f106a 0x23240cb87431152 0x841d488910396))) (q (q (w 0x276200ac0150126 0x84c41a41cb9882 0x5946a58ad1109a 0x72e0e5889483af) (w 0x1f6a0dbc1d7036d 0x280456381ff8202 0x72c0db859a8417 0x22f4454802105fe)) (q (w 0x5429586f9112a 0x8360108a29036f 0x1be437b8a5310cd 0x22fc29581cb022e) (w 0x6dc010820d04be 0x22a417f80930b52 0x560a58015112a 0x79437b8c6303d9)))) (q (q (q (w 0xc633980308043 0x29a20a5cdc11121 0x43c09941b7897a 0x14b42998626821f) (w 0x14b431341338fde 0x121c3708cc11512 0x169c1d48bc88397 0x247440c81c683db)) (q (w 0x9d430e85fe838f 0x84e09f8d94841b 0x2d8a11bcc411401 0x59405e886705ca) (w 0xe0c582816308d2 0x2844472826f1a82 0x5445485a714d6 0x15ec09b8356817b))) (q (q (w 0x331c02983730532 0x20944088b7b0bfa 0x15442344137862e 0x414081424582c6) (w 0xdcc14c857b0436 0x17f4663813700a6 0xc5c412881116f6 0x36417c875c80a7)) (q (w 0x153a081c57b151a 0x58c2348245036e 0x101433986ca826f 0x231c4628cc706de) (w 0x1b3446641b78706 0x6dc12ec613048f 0x2f400a88a90706 0x4dc45441b7919a))))) (q (q (q (q (w 0xf43f9882513ba 0x6cc589884e826f 0x1cec46381b7026e 0x233400a88a9017a) (w 0x1ec4a688c0817b 0x36ba0dbc479149a 0x35ac6b28647089a 0x640db847d0cae)) (q (w 0x17343a785b50782 0x1fbc46288cb1192 0x230c4128811123a 0x34ec2344019917a) (w 0x155c3b9426382c6 0x103c4608745049e 0xaec23b8d2105b6 0x92c13181d500f6))) (q (q (w 0x124c0db83c11386 0x191c14e847d091a 0x1734454813f19f6 0x11a43348a96827f) (w 0x103c217826f1182 0x1eac454860b0c1a 0xae4427424b8a56 0x98c58281d50366)) (q (w 0x92c3098cfb027e 0x230c0e588bd0032 0x232c46488a90b4e 0x24743f787b5118a) (w 0x204429587ab0df2 0x17dc00a80bd104a 0x20d410885488033 0x22f424584610b3e)))) (q (q (q (w 0x232445483c1036e 0x4fe23e8019017a 0x38141d48c411129 0xaec0578891106a) (w 0x14ac37c857b03aa 0x2b7474f88bc815f 0x5941228867085e 0x4fc4e180af08d2)) (q (w 0x22a467d864708fa 0x231446588c90b9a 0x2094408891d0fde 0x6600c8015017a) (w 0x58c2348b5d0a9d 0xe0c4a08b04815f 0x6430980af04ba 0x5446688a90b4e))) (q (q (w 0x2be207847a8033 0x346466382d30295 0x2dec350413f99f6 0x1b1c1c186730206) (w 0x1ec09f8613048e 0x16d4112813703aa 0x1fcc00c873b118e 0x1fbc40686f91022)) (q (w 0x14ac412803d0b9a 0x233405e88c9123a 0x5446288cb1152 0x2f65718bca8033) (w 0x2bba081c1630cea 0x58c33a86c106e2 0x2c0218894827f 0x22f40cd86ef0182)))))) (q (q (q (q (q (w 0x40c09f86130496 0x22a42d3817302de 0x20643da80191196 0x5441289dd123a) (w 0x22f40318aac8207 0xbfc44a81ed13fa 0x2f2c33684bd01b6 0x24743da86751152)) (q (w 0x3c080882513ba 0x16dc1e08b5480c7 0x86c6ce824d112a 0x22fc6c78d95109a) (w 0x1a7c29185330a6e 0x15841c5891f0d42 0x1b5c36089530aca 0x206440686751152))) (q (q (w 0x52e4128811123a 0x66c04283030ddd 0x92c13788bd152e 0x18c0a586130c1a) (w 0x40c2bd81d5001e 0x22a42d381c71182 0x232c00c8675118a 0x14ac37c891d0f6a)) (q (w 0x18e32185f7002a 0x1fc233847d0b2d 0x20d4207842f117a 0x5944338de50aa2) (w 0x1e34454816308d2 0x28a453341038a56 0x230457988671c52 0x247440c88a90392)))) (q (q (q (w 0x14ac0cb86fb0f56 0x197c46f8d10836f 0x20d425982e71bca 0x22f46698ad11122) (w 0x72e0ea86b50392 0x6dc0e584a11a41 0x230c08181d500f6 0x232c00c867500c6)) (q (w 0x14ac37c891d1032 0x36dc4a288bc80c7 0xea40058e631122 0x1de46ce8895017e) (w 0x14cc45f86211326 0x24640a58b8b0a5a 0x35542e687ef1152 0x2324497891d101a))) (q (q (w 0x6433a8015118a 0x2cec1ab41039196 0x213417f82f9063a 0x188425e835313f6) (w 0x219c09f854f0c3e 0x22a40b1846902ca 0x206440687ef0cea 0x230c41289dd123a)) (q (w 0x219c18e859a827f 0x206445488c115e6 0x65c37d87ab123a 0x3b2a0dbc52b1186) (w 0x34820e5c8bd15a2 0x6dc0e58b21092a 0x7540a4807b109a 0x40c461813f0af6))))) (q (q (q (q (w 0x18c464892f1aaa 0x19d435a88c50b4e 0x247440688cb0032 0x18e00a852b0df2) (w 0x5cc1b88e7f1035 0x1a7c2b0891e8207 0x15ec08089fd0b22 0x2fc30d800b0206)) (q (w 0x20343da88c50296 0x247440c86751436 0x2e25e88a905f2 0xdc440d84e50ad5) (w 0x224205fc17702ca 0x38a441a83a90afa 0x22a4460855f10ce 0x334c4274103918e))) (q (q (w 0x40c75281d50392 0x65c37d87ab0d6a 0x2fc0ea807b1186 0xfbc4638cef0016) (w 0x23144128811101a 0x18c202873b1796 0x6448e88190cea 0x14ac37c88a91196)) (q (w 0x1854029400b802a 0x2c4648a591aaa 0x1fcc031873b118e 0x22a448e803d101a) (w 0x19d435a8015118a 0x3302005c8cb0032 0xefa00cc48708ca 0x2c22029c93d135a)))) (q (q (q (w 0x3112031c3ff08fa 0x2fe250863f102a 0x682038c55b00e1 0x22f44a6852b0f56) (w 0x1b840998d6a8207 0x4541fd4133923a 0x20a41e484c91006 0x1eac3d0878d0df2)) (q (w 0x26fc27741158a56 0x28842a5413f8392 0x52e28584bd0b32 0x73c6c5847d0b31) (w 0x22fc0f283c90296 0x14ac3d0878d0076 0xec08a88be8297 0x230c47c80428343))) (q (q (w 0x72e08b814e836f 0x68445e81b7112a 0x5446288c1104a 0x22fc46588c30a46) (w 0x26c20d0c00b0076 0x2a5401a865b06b6 0x22546c5804308fa 0x1f043c68101039e)) (q (w 0x23140f2852b0f12 0x148c0e48cc3052a 0x22f445f88cb1186 0x5451d803b101e) (w 0x2a92021c00b0392 0x26644668a0b094a 0x19cc33a809d1336 0x16c4117869f1122))))))))) (q (q (q (q (q (q (q (q (w 0x330c46288a902b2 0x232c46185230392 0x6dc44a803b117e 0x1bd41e080150016) (w 0x247441287c1101a 0x22fc46588c30a46 0x6dc44a81a10076 0x10e00a800b0086)) (q (w 0x232c45f81151181 0x2c01d88bd118a 0x52c462409d802a 0x2c00a88bd013a) (w 0x8451d409d8086 0x27402181c9022b 0x1a145d7400b8016 0xbb2021c9590d52))) (q (q (w 0x2fa45388e2f05c2 0x359a04ec5df08de 0x114411182e70d56 0x52e2ef82ad14e2) (w 0x52e0a5835f175d 0x153a033c08b00cd 0x62c0c7408b974a 0x63e5498d408317)) (q (w 0x27420d0c4d11551 0x6de295878d09b2 0x177c02185a90295 0x18ac7558de08297) (w 0x89425e8748839f 0x2e842e3850f0202 0x2d3a0f6c5e507ba 0x13e431986ad0376)))) (q (q (q (w 0x1a1451689b509a2 0x2d340ddc3bf1816 0x12f4329424594fa 0x19b433882478ce6) (w 0x2f9c363424b8b42 0x19c433984bd154a 0x2a74262424f8cda 0xefa12ec4d10a26)) (q (w 0x97612e89ff0bca 0x1f72090c24d0241 0x178a133c3c11726 0x9ae289851709a2) (w 0xd02059c5230165 0xbfc500816f0242 0x9b61e089508243 0x1692140c1730241))) (q (q (w 0x2e9449840ed81da 0xa3e4a788c6850f 0xc645158531186d 0x8b411384bd0996) (w 0x27740ac86710cda 0xbfc4128a990dea 0x7c0af4293822e 0x7e2e48c870052)) (q (w 0x31b2014c75102b1 0x314c13886ed0f8e 0x344c0f5837702de 0x20944ee82ff1722) (w 0x8b611681970df6 0x27ba14ec22f02b1 0x7c406d831b0ba2 0x20441bc86710cda))))) (q (q (q (q (w 0x65c37d882513ba 0x139c26741f18202 0x7c2151c6710cda 0x1ea42d1829904fa) (w 0x15ec0898b9105fe 0xe3c21882a283e3 0x1d94402879309e2 0x19b46df80010636)) (q (w 0x1ea42d1829904fa 0x20944ee8b9105fe 0x43429586f90f2a 0x270a13ec57b0226) (w 0x44c11989d10026 0x3a2154c8251022 0x1ea4086804b0532 0x754074c00f1722))) (q (q (w 0x6062998180858f 0x15e01d8057117d 0xb2617c8387144d 0xf42168c4e514ad) (w 0x45c089810d1666 0xc0417b89f085b3 0x27441a0808905b7 0x532170c8250dea)) (q (w 0x261c02782970dda 0x43408981d10e7e 0x7540288c3e829b 0x11042104085810a) (w 0x1ed40e88019187e 0x1be43c68085123a 0x8c51740198a56 0x1c0a171c3bf07ae)))) (q (q (q (w 0x24600780910dce 0xb9608c8adb1c91 0xb9e5058dad1801 0x14ac3dd89af03cd) (w 0xbc617d89f285df 0x12fc30086731c81 0xf43f9853d0a7e 0x71e33a81c685f7)) (q (w 0x2d9a183c4c714b5 0xc265918e491c9a 0x121c66083c90f01 0x1b82185c5210a36) (w 0x9bc61b43158a46 0xe945cd80088637 0x1f1c6ce85bc863b 0xe2c25e88bf0b4a))) (q (q (w 0x1f944fd8d7d0cda 0x1d4417f85ab0cea 0xc7e41289dd032e 0x144a192c4d70811) (w 0x662073c4d701ce 0x22fc5f78521018e 0x19c433984bd0482 0x27140f48b730cda)) (q (w 0x222417f86e11982 0x1e3443c887d110a 0x20944ee852b0f76 0x34620ccc03d0fe6) (w 0x1044fc42f185e2 0x1641c2838902d2 0x1d0c17f8a271a06 0xb4c49c4041832e)))))) (q (q (q (q (q (w 0x9e45cb8e5f198e 0x322420e86a0864f 0x2242195c2ff0cea 0xadc0544285850a) (w 0xa3615b828c8153 0xeba148c2b70521 0xb2c448432d856e 0xb3616688908597)) (q (w 0x2e72176c2b705d9 0xadc5d84331856e 0xd4e48a889086a3 0x2fca1abc2b7174d) (w 0xadc643435f856e 0xdae15b8d8886cf 0x35121b7c2b71acd 0xadc3e64371856e))) (q (q (w 0xdf615b8a6a86f3 0xf1a1c2c2b71791 0xadc0c74387856e 0xe2615b8a8a831f) (w 0x9621cdc2b71055 0x34744484259856e 0x8f611e88908743 0x22421d4ccdf1121)) (q (w 0xadc5df43ad98be 0xed615b89f4875f 0x22421dbc2b718b1 0xadc0c2415382a6) (w 0x47608e8890830b 0x2242145c28b1121 0xadc29c42df85be 0x29605288908773)))) (q (q (q (w 0x22fa00fc2b7003d 0x2b416142b78076 0x27c6a440ad8162 0x5f6263817c813f) (w 0xeee1c284df1261 0x6ae0d881ab1519 0x174c138838b06ed 0x1d4437d89dd069a)) (q (w 0xbfc0cb882514aa 0x179460186ac8363 0x32f40d48a26878f 0x79e29281e68353) (w 0x206245808115d5 0xf4e36e82b70265 0x28e21eac00b10f5 0x270a1eec5a7070a))) (q (q (w 0x28e42e2822f0782 0x191c23e8493106a 0xf7e2e6860d0c26 0x283c39f80910681) (w 0x5ec0bc8a39045e 0x20441ef826f0f52 0x65c41287ef0ea2 0x232446082ff123a)) (q (w 0x2c45488c51186 0xf7422e85a707aa 0x2aba048c8cb07aa 0x2b045ee8bef009a) (w 0x1ee415b834d053e 0xf4c3f7878d0f42 0x14ac2e68133093a 0x232454a88bd123a))))) (q (q (q (q (w 0x1ad42fb88c51186 0x28e2048c8cb0122 0xf542d3809106fa 0x17143fe88c08123) (w 0x16dc41a83c105ce 0x24ac51c822f141e 0x23346b685cd0fe2 0x24446288c31192)) (q (w 0x367c195413387aa 0x1d444ee8d950c8e 0x6046b587f1101a 0x35b448e8197104a) (w 0x232454a88cd0b9a 0x24445488c51186 0x15c46641338266 0x24446288c31192))) (q (q (w 0x230202bc8cb0266 0x169c0e38133870a 0x190c1ea8a390bee 0x24446688c300ae) (w 0x71e51c83d480af 0x16dc39f85d51b35 0xbd437783cd001e 0x1d4419d833f01b2)) (q (w 0x8bc4128811032e 0xbf4377429f96be 0xe2c39f8377011a 0x2d7c14f8d9d04e2) (w 0x1ed437d819b038e 0x15c45e891d032e 0x22a446288c3119a 0x1ec39f40578122)))) (q (q (q (w 0x2360b1837503c6 0x1a5c38e848f03f5 0x1ae435d891f0e46 0x2342ae838b071a) (w 0x19fc34081010232 0x248419f833b0baa 0x8bc29181e512d6 0x35448e88190f6a)) (q (w 0x23615b81970ea2 0x22a42d387e50265 0x1aec48f869e8267 0x2b47448a810aca) (w 0xe34391871d03f6 0x1ed415b85230716 0x65c3a1891d101a 0x27bc1388376815b))) (q (q (w 0x1e245af8119066a 0xd340568133117a 0x3545b6808d069e 0x8bc0cb87510df6) (w 0x22a446288cd1472 0x148c04883d50016 0x232c4618057056e 0x149c4ed8bf480af)) (q (w 0x15c4548333118a 0xb8a02bc1c707aa 0x29fc56388bf17ee 0x1d4445485a705fe) (w 0xb1a046c057032e 0x280406087830032 0x23445e86e1010a 0x232446188a90bee))))))) (q (q (q (q (q (q (w 0x1e340cb8751127e 0x17bc11140198a56 0x169c1d48a7f1886 0x1cbc693408d80ae) (w 0x56a048c6b10d5a 0xbfc04888bf184a 0x641a5808d117a 0x231443d88a90bee)) (q (w 0xf44fb88c91186 0x65c49f891d0f6a 0x15c29587a10f1a 0xa6418b87188033) (w 0x98c12681b30f52 0x1a4c1998a0102b2 0x15c0cb87511152 0x152c075408d822e))) (q (q (w 0xd142078589097a 0x22f44078ac10f12 0xadc4e08117011a 0x14ac3c680190076) (w 0x21ec46288c31192 0x1f3c16686108033 0x2fdc1df8c13085e 0x62046c5a714fe)) (q (w 0x1b6c43d40199472 0x4ce199832c815b 0x304c5fc415b8032 0x1b8c402868284c7) (w 0x150427683190232 0xcec1a08b6d02f6 0x8bc50b84c7193e 0x22a446288c105fe)))) (q (q (q (w 0x65c3a8803d0d6a 0x20944ee852b0f56 0x22fc04f835f081e 0x169c1c28a7f04c6) (w 0x56c14fc0570d26 0x24445f415b8032 0xcec1a081410696 0xbfc11786e11982)) (q (w 0x230c46488bd152a 0x24743da88a9118a 0x14ac3c681970ea2 0x640ad882513ba) (w 0x36466a42c780ae 0x12c00782990506 0x250c644833b067e 0xd7a025c22f130e))) (q (q (w 0x1ec66981010186 0x2b045f78341081e 0x232445e82ff045e 0x1d4445488c51186) (w 0x169c295878d032e 0xadc0f280190187 0x2b200cc15b058e 0x56e0cb893f1472)) (q (w 0x23602b808d117e 0xd2c11b8e1b1775 0xea451c809110f6 0x11a211bc2ff0b4e) (w 0x45c3ca834515ca 0x21ea163c197127e 0x203c16382cd9472 0x22a411b82c7917e))))) (q (q (q (q (w 0x20944ee81970ea2 0x1caa046c08d00ae 0x446e842e78916 0xbd660b81590f2a) (w 0x23600c8ec90119 0x3b2c68741338266 0xd2c04888bf1596 0x22f41178c890682)) (q (w 0x1d4419988c51192 0xbfc41289dd032e 0x64099829f1152 0x31ea00cc057011a) (w 0x12f42db84bf0b96 0x40428b85130782 0x20440cb87510682 0xf5c4b6408d904a))) (q (q (w 0x12f425f86730a2e 0x40456388bf0a26 0x15c0cb87511402 0x354c3dc413385fe) (w 0x16bc09988bd152a 0x144c25e84bf0ce2 0x322450088bf0202 0x24743f782ff158e)) (q (w 0x20944ee81970ea2 0x6446688c9118a 0x159c352857a853f 0xbf419b808c85fb) (w 0x24fc17f80ad117e 0x21ec4628057032e 0x3042ba43178696 0x33040428d4d0ac2)))) (q (q (q (w 0xc5c45e8a950172 0x2324466887b053e 0x642fb88c51186 0x65c49f891d0f6a) (w 0xa7e454852b0f1a 0xa7a14dc29b00c1 0xd4004432b9472 0x2e7c1a3884d02be)) (q (w 0x4040a4809b0406 0xd0443388350696 0x8bc5798dab1912 0x23244668e071182) (w 0x641c282ff118a 0x20643da88a90b4e 0x65c37d8751123a 0x22fa0a4c52b0f56))) (q (q (w 0xc2c1a58203811a 0x8bc3708d4d1912 0x232446688bd152a 0x24743da82ff118a) (w 0x14ac3c681970ea2 0x230c454829f0292 0x6402b85f70656 0x2c8c0bb887a8293)) (q (w 0xa7e46682b71182 0x45c2078ba90689 0x230c464887b1212 0x22f41e4852b0f1a) (w 0xadc01d829f0fda 0x169c00c88c51152 0xcae51c830b8292 0x131c52d840f06bd)))))) (q (q (q (q (q (w 0x169c1c2809f1182 0x230c46680c3013f 0xadc01d81e50032 0x30e185832b0292) (w 0x21ec45483170265 0x38a417388348267 0x22fc71481dc8293 0x219c09988bd0292)) (q (w 0xbfc061887b0bea 0x1ec43c686f91152 0x1bec00c88cd1192 0x28e47648133832e) (w 0x1a443341dd8186 0xc2e460882705cf 0x343a18bc385119a 0x24445f832b93b6))) (q (q (w 0x32241a0834b062e 0xbfc09988c5045e 0x169c00c83331152 0x65c37d87510186) (w 0x15c0ee882513ba 0x231414e887a8267 0x65c3a888a9053b 0xcd609982b703ba)) (q (w 0x4640fe86e70e39 0x2db41a08b5f1596 0xc5c11788bd028a 0x16142d388c51192) (w 0xadc0cb86fb0ea2 0xcd445482ff0392 0x6406181dd0266 0x30e6a688c08033)))) (q (q (q (w 0x1c2099c8cd152a 0x1840a2c8c108d2 0x40462680d1119a 0x2b443d88bf05fa) (w 0x15c0cb893f0032 0x27c45f40ad9152 0x2334644834b011a 0x2b451c818f045e)) (q (w 0x22a446288c305fe 0x15c0cb87510032 0x9dc6b740ad8b4e 0x7f6302847683bb) (w 0x45c46180fd1181 0x28e466140fd90f6 0x22a218bc1e104ef 0xc1c4574335853e))) (q (q (w 0xada183c8b11176 0xcd4466803b013e 0xc5c2d380d1070a 0x230c02b8019015a) (w 0x343204fc0191452 0x3adc72d83830d0e 0x302c1378ccd06ee 0x2b65b4862b1422)) (q (w 0xc5e5dc81a1077d 0x22f443d81091199 0xc5c45f81099186 0x2da40cb86fb015a) (w 0x15c45482ff0b4e 0x282056c019013e 0x29c2c48521049a 0x45c3e08159158e))))) (q (q (q (q (w 0x50c15b88c310f6 0x1d4448e8819052a 0x2334053c2ff032e 0x22f41e48055039e) (w 0xadc46288a91986 0x6402b8693015a 0x156c0814055813e 0x21ec4608469119a)) (q (w 0x1541b488a91186 0xcd404f80190b4e 0x27c00c805506d2 0x4ba02aca390b4e) (w 0x2e45b681190dde 0xd04644834b0406 0x233417f822f16be 0x22a446288c3117a))) (q (q (w 0x65c3a8891d0f6a 0x169c0c78057013e 0x15d2056c0550032 0x7ec1d883b3104e) (w 0x43ec871f0bba 0x2db412b81190dde 0x7244c48c890682 0x8bc5af857318d2)) (q (w 0xa74466880f05fe 0x22a446288c3117a 0x1e340cb86fb0ea2 0x2094408852b0f42) (w 0x63c05682b70076 0x190c34985f70b4e 0x15c04f80550032 0x68451c8a668003)))) (q (q (q (w 0x2ee42cb8d070966 0x22a40008019046e 0x20944ee81970ea2 0x27c1638057013e) (w 0x22fc195829c8033 0x32241a0834b0122 0x419988c5045e 0x20944ee81970ea2)) (q (w 0x22a417f8057013e 0x259c59140198032 0x3b2400c40559182 0x148c07f40018002) (w 0x6646588c31182 0x15e00080930599 0x230c46483151179 0x1bcc07c40919196))) (q (q (w 0x2134093805c813f 0x275c0de85371c46 0x62056c8c3008a 0x148c04886e100c6) (w 0x18e46488c31196 0x1ec71183e7005d 0xeec481805d0012 0xbe41289dd074a)) (q (w 0x10fc64282ef1529 0x204a02ec8671182 0xbc1dd884d152a 0x2a646448101044a) (w 0x27740cb875105fe 0x1ed4056805d104a 0xbe00088c3123a 0x292c214831b0c1d)))))))) (q (q (q (q (w 0x2fd4093826b0c62 0x15a4466805d005e 0x18c45f80ad10ce 0x232c461891d0f6a) (w 0x15c43d85ab0666 0xbe45480010126 0x21ea02ec9030639 0x4049802f00d2)) (q (w 0xef40358d4280c7 0x27c5a0406b9822 0x2302035c06d00d6 0x15bc4fd86d915ca) (w 0xbfc43d806b119a 0x20944ee88cb005e 0x404988a91192 0x2132031c06310ce))) (q (q (w 0x1ae45f8a9b13b6 0x24c43d88cb00c6 0xbc45482ff0002 0x141c56f8c3e805f) (w 0x103c21784bd117a 0x18e0c18caf0a9e 0x202c08881dd05c9 0x27e15b803b1182)) (q (w 0x3a24670847d0d4d 0x148c43380e30356 0x6c207cc2b71186 0x44646681038cea) (w 0x148c04f806301f1 0x232415b85f71186 0x14ac3d0878d05fe 0x276c0f2882513ba)))) (q (q (w 0x232c17f8a9b109a 0x15c43d85ab1152 0xbc15b80010126 0x16843ac866c805f) (w 0x18e41289dd031e 0x27ec3b184bd1a7d 0xbfc03188cd0cea 0x2774454891d101a)) (q (w 0x5b413240f9904a 0x195c291847d0222 0x16ac2fb80f9117e 0x232c454802f00ae) (w 0x230c000809310f6 0x1f3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129208052826167),(1,70730683825116388485349511),(5,16644522015),(6,14698537099),(10,136354945515551),(12,74961665939292830409801760),(13,1121523315909451977),(14,14161666199),(15,571996609764393329138481700911),(16,1013423726216323105),(17,118211393142935),(18,8523413695980551921847),(19,963884131992879242),(20,15975272213439337250847),(21,136905372401833),(23,1117024664755322935),(24,1103502309188886570),(25,76171514159228618242900112),(29,1761313),(30,416),(31,1058466322847973510),(32,32341680525997594271612957),(33,9335174030111172001937),(34,1008924524702572689),(35,4612122900030191558685),(37,6288294724956080724926911553601583),(41,7933054828629254611086),(42,8043483046404549992503),(43,1117021912686845998),(44,3947868974391583105053),(46,1058472920723677343),(47,56826413423925238221193362),(48,129207314800774),(49,9335137998012328329263),(50,13651072556336153288754),(51,10551893424771143294983),(52,15100797085),(53,8301998690908850544690),(54,15503909071),(56,64984374927203939310100506),(57,936862535705043083),(59,54710497992602620552970380),(64,100949475383917387656323089),(66,827030388608137522873677111307),(69,9298280541963484356762),(70,75263565199681321209053222),(72,9150666047629633970208),(73,1117021915707818015),(74,29319735037954830299922472),(75,6678428504497019035787),(78,75264524642109967228846224),(79,61483731928910705419263794270295154721),(80,63140865398117378243453527212329074712),(82,1040445326933155886),(83,554644894781951629876747755553),(84,5829819724262903169071),(86,58490900164837180737229474585465184288),(87,113812742193227),(89,66193153172863779785138198),(90,391858252256043039),(92,12987070831176561827872),(93,58830449360938),(94,120406858956898),(95,623996742093032377857737351310),(96,123615579906902095955222538),(97,981853444753719328),(98,409845160357314579),(99,58830784421895),(101,58830448975883),(102,1360118426701742121),(103,1121523314097201198),(104,139104932995279),(105,314457298850149585800909224755894904487964),(106,93696215596118192817561625),(113,123155772473377),(115,14698602643),(116,262461122013688964794026221583),(117,981886979522879519),(118,3911169165219880075336),(119,116010692018355),(120,11142761253863632003114),(122,554663031952622188590629380118),(123,7932536844291819167761),(124,9150643529630154678304),(125,5111707018195979049429719476076566),(126,554663029886753485523184443424),(127,30831187478399294049468448),(129,309521583738557570428204146735),(132,623989487246500252725117640736),(133,544983939262373913),(135,17614238563213073692358602379220934662),(138,123708950954017),(141,1085496716705276043),(142,9187518994580220280878),(144,51509653788538611608340421009354080262),(145,57181517660198),(146,1085481322938507406),(149,986403780672331923),(150,8043618133502381711411),(152,68009678249576630774390806),(153,9298239996920775581728),(154,1139543212782157992),(155,837728361139920923),(157,871585958248666644077842006032),(158,113809185431598),(159,1013423725879762975),(160,6774564996098088503714114320130071),(162,65894390106687241806151711),(163,85214298890262),(164,6775032977332139319517479619002399),(165,1139547611097522321),(166,262474420308425731350280232983),(167,1896135304252424214),(168,10551947481160811274251),(169,9187564043225038725166),(170,103371201177208931308200006),(171,55616380669045303061651592),(172,11437373171306787553311),(173,71032029692123342906441760),(174,569517102945257196904988704902),(176,571990866812955974236476014623),(181,1008893188150878287),(182,139104395567159),(190,9186888424105894625302),(191,35364179619045444489150503),(192,544997683828957216),(194,1080943080708104206),(196,7600621570451344990256),(197,120410281844875),(199,9335137998015013797935),(200,986405980366651538),(201,111230030490288337657135151),(202,86446239810636085341716511),(203,432),(204,2776769487173891023051267997043539183388590110),(205,123323420671536547729367072),(206,8080583733674698309770),(207,76169189635252962353954964),(209,13288783958),(210,539798683504857145659517665418),(212,3947868971642803986461),(214,126451018448938),(217,102266795687962),(218,10551749296938616569873),(219,34155733464320174276730894),(220,851239157404917786),(221,626472924181629550938157547706),(222,1040445321497026649),(225,527426233476203905599208038538),(226,40047679164298737075769274345411837983),(227,16644522030),(229,127247486258674562610159647),(233,16926990841650492131721238),(234,1288047087694594062),(235,5801326268324235253167705597141021),(236,1288046537603203086),(239,7464753747913861870062463093432397),(240,132505043869742),(243,1040445319886348313),(244,13355924648407215857675),(245,1414163272303001611),(246,9187518998432268959799),(247,436899197472727065),(248,4360997871576553606803917551951898),(249,986406529451401363),(250,123155772538913),(251,409845160357371918),(252,123155504037921),(254,8744815161659289624718),(255,14093565975),(257,75262421136747835551006758),(259,7637668203529170501777),(260,9335174030111239102689),(261,93699498918387887083241503),(262,13356005718149585920045),(263,5132063720829662211350192033341590),(265,1010270297844469834767580012637),(267,571996307864988826552339005471),(268,111234457600773039487164461),(269,222104838832168),(277,13208413748962376736809),(278,252557904078484331633253343263),(284,1040445317067300887),(286,1040455773166034990),(288,9187577553474702426318),(289,128655343083563),(290,626472924181683600182006702266),(291,9187519005030278406227),(293,13651712137861111930930),(295,111834973447847063820451890),(300,623997044324487282064853745711),(302,9298280536465120878796),(303,9150666051479267893455),(305,626472924366146532921159835852),(307,100953386508026814415626271),(308,16712106153),(309,1040451924875903126),(310,1013423725343785031),(315,123154966364193),(318,2515283741154632993117905206108186),(319,954876934013198478),(320,6287799534733717237346242798993414),(322,129204227498030),(323,76171514199767063679688911),(325,1062978719373680686),(326,837764100167647279),(327,11142887295272188502030),(328,1053936882281431087),(329,4766908537160876664929123597410335),(330,123155906756641),(333,9298240006267967594703),(335,9298140884733759250465),(337,111838108754749273594544146),(338,139103993348269),(340,36574175471404191230189575),(342,1121528813870252205),(343,5866771764703640297614),(346,8892389092256384262289),(347,704545),(356,563008781253255215),(357,11476983854),(358,376862),(359,1914056233065988110),(360,436897548071493664),(364,23576710133417695275835402),(365,32340795046248860879224838),(366,4132304886632550826000),(367,8264938577274283081761),(368,2170354015201515107819704578990102),(369,118211728761036),(371,15100796956),(374,833263249386504239),(375,8523328073703642333216),(376,492788352769614011234948763533201547542566),(378,51513385821231534973635315593120055327),(381,626454483339946423240492400667),(382,8670901992204095709206),(386,17531416866987303042629638),(387,76170591758953639072841786),(388,7504801070401237167383316441522182),(389,94908978856453697842929714),(395,623997044324469261068536496332),(398,1040451924875534474),(399,69820078313757097362677815),(401,16980025523),(402,120410952900755),(403,886456350919525766647404486703),(404,76473745654669071705620632),(406,102266796490799),(408,8560329705972183662639),(414,360331405596942367),(417,136905372278937),(418,47834259308566),(424,71032730754029767500193839),(425,1058459725644046382),(426,9187564043225441599641),(427,1121528813870399535),(429,55315034689386229911437448),(431,8670987639222432776239),(432,136905372393641),(435,8523413684433464639535),(436,9335137998015014060238),(437,594274089346003109689253003311),(439,75264524642109965081051183),(440,8707921672960638025775),(444,927828387811295254),(445,37480648475195075696345126),(450,8670987648569691291695),(451,71032472508611135775236143),(452,1035925232282550319),(461,126455045496879),(462,103366736655276491151761423),(464,1121523315976249390),(466,120410952949907),(468,1139539913509019694),(470,1044962122310950958),(471,8523413693780991590447),(474,8486470640196463542319),(475,8560329705972183736367),(476,71335294236808805857968175),(483,9335174025712856826040),(490,16644522142),(493,50033618034741),(496,252569087823042508302728814614),(503,113652235457531251960594505),(513,1139547611097522345),(514,128658296438834),(518,123155503128607),(530,1612416773058781282),(531,9298240006267967348906),(541,139104932995150),(544,436892599731879950),(546,481935193277063238),(564,119859249930267),(565,108203325476540737525309487),(567,8560329705974331482318),(578,1837530776011939919),(589,391843406298734606),(604,27506272508047993652527118),(607,7785300018),(614,10551893420373029634070),(631,86871082541087),(632,112443752373287389384572978),(637,2914833287466285522969),(639,37782510941182860168790047),(643,1540279456911474710),(646,113809922727967),(650,9335174024063186772175),(655,13356357008817132494890),(661,428),(666,1121523862779265176),(672,1558296054712647754),(675,1558295504352788506),(681,120410079911963),(682,1058466323049431179),(684,837756402578751502),(689,270248416054075421),(692,563016480384835613),(700,1058460275534192779),(701,17594266632214),(703,86445796845599329597259807),(711,12987016787981905887309),(735,8634085119684489592865),(756,1670888794243072032),(762,11585118260681968443421),(788,109412398870107956376723535),(794,1058458625931321514),(797,1121528812594897041),(798,76473708756678421285077164),(799,9298244509316563935374),(803,1657386792527921232),(804,1657386792527921200),(806,1657386792527724592),(814,2176963524517500731407),(823,75264524664630714949877933),(845,1396146123604934675),(847,1693419988130267224),(848,1693419988130267192),(853,1139547610493149365),(864,1711436585663037500),(866,1711436585126035516),(871,123155906789409),(872,12987016787981905428497),(873,12987016787981637378080),(874,424),(880,508960090113040416),(881,213856219643910),(882,8486466158039661658246),(884,26296202859679909463449626),(885,213308745809960),(886,222652312666118),(887,224851335921670),(888,224853617901608),(890,3449143),(891,15100780697),(892,3514655),(893,3547451),(900,8634062628077853401235),(906,139104396009660),(908,4427475311459307946008),(909,7261726632732959085979889155498082),(912,3318049),(914,218256548134952),(915,220455571390504),(916,76170591758938245439946782),(922,3350823),(925,15705358435),(927,463901001343385614),(929,3547439),(931,203421664428114),(933,12482699315),(934,129207784136843),(936,3547447),(937,9298276032309361516649),(943,1837521980254511180),(954,76171514199764864320848078),(956,224306009833544),(957,3318099),(962,4612194978516896579613),(965,3481935),(966,3514703),(968,3187027),(970,10551929453568162258970),(973,4169428061659701960721),(975,93698613920545754631823398),(976,3514711),(980,32439284351002),(981,3514715),(988,13577312604388730871887),(989,3514721),(991,117661972979861),(996,3357573164031870754841),(1006,12322780866295170981919),(1007,4612194984015663063088),(1008,3481963),(1017,3416427),(1020,4612208495364367941682),(1021,1135043456143368222),(1022,941321048107474976),(1025,12618036867212570648598),(1029,1540350933690155030),(1031,126458200178759),(1032,3449191),(1035,138548934877277),(1037,68727597662268),(1039,508960090381549647),(1040,3416411),(1042,420),(1043,11585118278274758623261),(1051,927828394320977935),(1063,1499182),(1068,1531950),(1099,7600878300365559554063),(1100,8264983605023549251617),(1130,8043744286519219970071),(1131,13893034119),(1135,138550948626493),(1140,9150593986729276547159),(1153,129207314407563),(1156,12322934001327489499206),(1158,67706339863979995392180257),(1159,11142342353119804121105),(1161,1058459725644046478),(1164,113643491678320666228826199),(1166,413),(1170,53332488618016),(1171,53332220182560),(1173,3481959),(1174,58830784872486),(1175,544999334170386520),(1182,116562259992721),(1183,3547423),(1185,11142297321521979711530),(1186,355810211233259546),(1187,114363101986887),(1189,118211392774279),(1190,409860003831472142),(1196,1139543212648366288),(1197,136904768413849),(1198,851248505401106459),(1199,132506252337312),(1203,119857236893723),(1204,3099395317540793450536),(1205,66527433523256),(1206,1121530463741853896),(1207,120410416455834),(1208,3481903),(1211,136905372598441),(1214,120407194820742),(1219,463901001410535438),(1220,12618009843414642122777),(1222,9150593984536427307062),(1225,213310893555784),(1236,13651644583316341571634),(1239,12987052816778924843040),(1241,24181431293125797785845777),(1247,123708950913169),(1248,123147517157401),(1249,13208413754460270542886),(1250,1053929181136314398),(1251,1085496717980688557),(1255,108208048433064985868288047),(1256,17594266599438),(1257,139103993151661),(1259,12987588814957059964960),(1260,1116992773346967574),(1261,15100797081),(1262,3449203),(1264,75264524642109967161540760),(1265,50033685356566),(1267,128658296061990),(1269,113808983597127),(1270,8486430115495793778730),(1271,1918659564040838266886),(1272,32340684347767820887670790),(1273,13208332681418425950255),(1275,3416435),(1276,11142315338119445266446),(1277,1666400589724663858),(1279,138555177107668),(1280,1396148323836420118),(1282,132505379938511),(1286,129207784038539),(1288,1139543212648317098),(1293,14020088509751536082989),(1294,16980476085),(1297,86441553801710807428620317),(1299,481918149437308975),(1300,16175079631),(1302,139104932765884),(1308,1302574),(1309,10604478497),(1313,968390482010407111),(1317,129207314784410),(1319,1139547606466494617),(1322,68727597629496),(1323,53332488683552),(1327,127007620407462),(1328,16980541613),(1330,16926990841650492131688462),(1331,8043708259925788590112),(1334,13356005721448725102666),(1343,1139539913509298381),(1344,12987070831177098764368),(1345,1121528813870096557),(1346,12618036865563303231567),(1351,13651612981694099316791),(1354,131955220553809),(1356,30790016974870),(1357,544983387359035417),(1365,8486466158589753508040),(1366,123323420671523352985853984),(1368,13208413754460270772294),(1369,136904701657257),(1372,136905574195431),(1373,94909310897861870236352559),(1375,1121528814205788361),(1377,891425031574052344718489616454),(1379,11437373169657520209951),(1383,1121528814205984976),(1385,118211795427475),(1387,123623216985036756824997898),(1388,26297235985448724523532298),(1393,14698102867),(1395,409868250168680467),(1397,12322906976431257542670),(1398,355810211233259542),(1401,114860719424487787185266717),(1403,1121528813870399654),(1404,9298240006267967471818),(1405,8671010166567827783815),(1406,12618009843415447429145),(1408,203426094669906),(1409,297137346941367964621597106216),(1416,563012083009781840),(1417,481918149437284378),(1418,30830486416546749686562822),(1419,9335174029561348923596),(1420,14698561563),(1422,113813212053594),(1426,14429634643),(1427,16711614581),(1428,139104396075189),(1431,931039717331005828323848421448),(1432,1053962166820683855),(1436,132503232192657),(1438,14020088512500718198876),(1440,127008224501961),(1444,14430126103),(1445,827043686533867342118183862342),(1449,127008022667399),(1451,111230030490288337657126959),(1458,37480131907821365445066780),(1463,986406530055225478),(1466,198465338834984),(1468,311),(1469,1612345298024603689),(1471,1053968768856514614),(1474,129207314858189),(1475,1085481871217631337),(1481,14698102859),(1482,139104865886413),(1483,91277847448039477437923375),(1485,127008022716551),(1489,16712106041),(1490,1135044011470151891),(1493,1540278906014392339),(1494,1085496717980852429),(1497,1121523315976560841),(1498,127008022913159),(1499,1540281106246066246),(1500,138555177181385),(1504,139104597008565),(1506,138555176919241),(1509,7785431122),(1511,1612416773058781222),(1512,13208990287230585585702),(1513,515045622238861879591110434838),(1514,139103992914077),(1520,15101173963),(1523,130306826453197),(1526,138554908500148),(1528,120410886234317),(1530,136351656902713),(1534,240187269024894923367306575878),(1539,9335174029561348849864),(1540,626472924366164547869358022856),(1541,1139547610761756872),(1542,1666400588180938805),(1543,86441553765684210439544854),(1545,119861197529289),(1547,10551929453568162258958),(1548,12765561280206010277919),(1549,76171514199764861837590708),(1551,9298244509318241714379),(1552,1058460275534569670),(1555,130304208887976),(1560,4612167936026800939039),(1561,136904701190297),(1564,74961665669069155716038686),(1567,12322934001327489499150),(1568,83566574952471),(1569,139104932528309),(1570,1085491219147604110),(1571,13355924651156800397354),(1574,118211392749703),(1576,1116992771535577142),(1577,1842004685268148230),(1578,1824007878944710662),(1579,129206643695786),(1581,14698496147),(1582,139104596959389),(1589,13355929156954645700650),(1600,11437229051170372370439),(1601,37781108826483329887191071),(1604,1396148323836420134),(1605,6789122481387425939603),(1607,1040445877024710791),(1612,31131758528153741401669642),(1613,58830784905258),(1614,26391433527334),(1615,13651113082135461191735),(1619,127008023109782),(1622,17044175241230),(1623,120410080534685),(1626,11585118260682304167978),(1629,12617969311018801094687),(1630,481917599077490714),(1631,1139543210299195573),(1632,12987016787981905813536),(1633,123155906691105),(1635,59380809392170),(1636,14020088505352952709171),(1637,26296202859679909463449614),(1640,13577731441903123890273),(1641,113260301246479),(1642,164378196393990),(1643,119853948723275),(1644,8523413693231168536710),(1646,127008760971335),(1648,1080977166776893528),(1650,9187428909396083916950),(1652,1139543212648366256),(1655,1053968768856653883),(1656,13208922725544895512623),(1658,120410080518283),(1659,129207314391179),(1661,13577348635934797389872),(1663,1121528814205984944),(1664,1049465722005807314),(1665,481917599413035034),(1667,16175079636),(1668,139104932765865),(1670,1139544862318485692),(1671,100065759387671),(1674,120410617634973),(1676,13355929156955920621615),(1682,14905478146905801613352),(1688,8892344068353730928655),(1689,139103993176252),(1690,8486430102296889712670),(1693,129207314800794),(1696,139104396075196),(1699,9298240006267967209642),(1702,563003285842821152),(1704,128103306305670),(1705,4612212999513684181024),(1706,13872496542763753201720),(1707,120410080764061),(1709,12618117932005862875158),(1710,136903225057464),(1714,544988887132012576),(1720,7896044219949998620695),(1721,1085495067438088337),(1722,371),(1723,100949106358957323512569887),(1724,11437373169657520111647),(1726,63777782030386),(1727,1819518574713471015),(1728,563012083009773610),(1729,131951059410991),(1733,12322888959833724805134),(1734,10994750418568285085706),(1736,8671005660219421368459),(1737,9298240006267967193133),(1738,1837537373954220104),(1739,1058470171944239243),(1747,1040445877024596103),(1748,1657439569421631536),(1749,106390084321065885076029457),(1755,1751932692720738310),(1756,127008760971369),(1759,1751930493697449994),(1763,891425031574052344718489354278),(1764,1121523314298642585),(1765,1058466322848104531),(1766,11437526291494759424041),(1767,6288294709540321106910483858055195),(1770,299598718729367594470465421318),(1771,1121528813869989997),(1773,9335174032310597722319),(1774,1000367381845491118793814278184),(1775,1823983689688825871),(1779,1085495068646301872),(1787,7416419864085382987921),(1788,139104932561077),(1790,1010267275345448851108805279782),(1792,123708950945937),(1794,15100747921),(1795,1135026959375073312),(1797,1085494517682217105),(1800,1121528812259319953),(1804,136901345615989),(1805,139104932503705),(1812,15100780689),(1815,136905372786872),(1817,1121498023584923801),(1818,94909975052706117683920943),(1826,7859141725703172726934),(1827,7859159740101682208908),(1828,13651032017342168522807),(1830,1824007880823758854),(1831,792727004046802990),(1835,1121528813870047385),(1836,11142761248908380553254),(1839,13208350699117684908079),(1840,118211795673235),(1842,123705595469969),(1847,8855486620552029077654),(1850,10551803340134145040398),(1853,846763051541692443),(1855,28110587807869520008265734),(1859,9187564045425672847533),(1860,544988887400505424),(1862,7896044216647773003834),(1866,1139539912234213546),(1868,225331384312115152915699851293),(1875,16912425077),(1878,26296313544650700127199261),(1880,1558295504688332826),(1882,16980582581),(1886,136901614207129),(1892,1843233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233418f805d1181 0xbfc00085f700c6 0xbc02b806b1152 0x4049887b1196) (w 0x3e402ec8a905fe 0x1ae051838680c7 0x3772049c1191901 0x24c37688cb1b9a)) (q (w 0xe0c1bb81eb04e2 0x19b426586731a1a 0x1d4437d89dd0ce2 0x16ac2fb8197104a) (w 0x63c2d082ff056e 0xbc03188a900ae 0x148c081402f8002 0xadc2fb88c3119a))) (q (q (w 0x16ac454802f1196 0x17403180570002 0x3ab462e8866805f 0x22a40008245117e) (w 0x213202bc02f0d0e 0x11a40e981071c36 0x22a417f802f00ae 0x15c1a58c4280af)) (q (w 0xbc1d083a90446 0x2c6437440578002 0x19c412584bd117e 0xbfc000802f1aea) (w 0x253202ec5a11152 0x230423481d301d2 0x22a417f85f700ba 0x35d4593866c80bb)))) (q (q (q (w 0x168445482ff005e 0x21ec02b805d0696 0x6ea02bc333065a 0x176000802f03da) (w 0x2411183e7019d 0x28740ce81f313a6 0x17431884290516 0xccc0178001065a)) (q (w 0x18cc60540638b42 0xefc3428a608147 0x34241df40cf9682 0x3e61e386b081d3) (w 0x2b62081c24b0489 0x19740438b6502d2 0x148428d81df0282 0x1b846608909187e))) (q (q (w 0xd7c45e8a95081e 0x1ed429d86b5070a 0x14ac3c6891d0fde 0x20944ee8103117e) (w 0xbc45482ff1192 0x3ad411141118002 0x9a42f280a30233 0x168433686730d52)) (q (w 0x40c5c289030222 0x22a417f882513ba 0x28e01780011472 0x10a436689030771) (w 0x168402e41038c62 0x176000802f048a 0x462051c0a300ad 0x4088cab3054a))))) (q (q (q (q (w 0x91c45f412f805e 0x277454786710cda 0x22a446082ff104a 0x5062d0802f0002) (w 0x4ba074cb4101d1 0x28e46180a30282 0x33a402182ed1c5d 0x28e405185df02da)) (q (w 0x15e000802f00ae 0x28e1d48a4f0529 0x3344464412f9472 0x247460587ef0c26) (w 0xe1419885cb0bca 0xec5c28ab3025e 0x28e41d080a2825f 0x27c2c686468147))) (q (q (w 0x16ac2fb88a91192 0x1e8448e87ef0002 0x172c41289dd0a56 0xdc43098ab30662) (w 0xa9401780010666 0xbc199812f0146 0x7d204fc0570002 0x28e3438e1b18ba)) (q (w 0xbfc336867304d1 0x20944ee85a11152 0x19b2097c02f013e 0x179435486730e96) (w 0x4bc11186331816 0x168401d8b850146 0x15c04f882513ba 0x2302051c02f0002)))) (q (q (q (w 0xadc097c8a9151e 0x19b40968bca8283 0x502096c82513ba 0x27c41289dd0146) (w 0x4b204fc8c300ae 0xbb42d080f90206 0x19cc6ed8a39013a 0x256402186a91986)) (q (w 0x27c2ef816d19d2 0xbc02b803b056e 0x297c1df40438002 0x9a42cb825b0d0a) (w 0xe7a02bc5e70d62 0x292c69980630306 0x4441118057170a 0xbc00080431d6a))) (q (q (w 0x8945bc879e80af 0x22fc52f89db0696 0x17942cb85350d62 0x1a1421483bf00ba) (w 0x15c10e8a6113a6 0xccc000802f0086 0x176339812c80af 0x16840748269117e)) (q (w 0x401780570222 0x1b40348a6680c7 0x34cc1cf8e2900ae 0x10c08c8063043e) (w 0x22fa04ec001005e 0x19cc02b85a1025a 0x46403186310d8e 0x18e000802f0222)))))) (q (q (q (q (q (w 0x18e031803b0139 0x22fc2d0805d14c1 0x44402b8063019e 0x274a02bc001005e) (w 0x10c031805717c2 0x10c08488a88087 0x230c48488bc80af 0xf04021829b1192)) (q (w 0x103c2e4852b0f1a 0x19041b8860b0596 0x17600080431a8e 0x22c073874d0011) (w 0xa1c2e08775005a 0xbc02e85df15ee 0x22016c0010086 0x316c3a68351047a))) (q (q (w 0xb42148b850aa2 0x154c338402d8002 0x20944ee82ff0f52 0x12f468086ae80bb) (w 0x19b4338834b0ce6 0x1d442d082ff1402 0x18e41289dd032e 0x183c137805d1151)) (q (w 0x182402e409d885e 0x183a04fc5a104de 0x28e006842f051a 0x19cc6198e330d59) (w 0x15c17f82950cda 0x168404e8a391152 0xb412e88bf0c82 0x20944ee80010086)))) (q (q (q (w 0x159440f4057805e 0x242404384fd15b2 0x233446488bd187e 0x19c427384cb1186) (w 0x103c45482ff0cda 0x28c481828d0c1e 0x1e344ee8057065a 0x19042d0852b104a)) (q (w 0x10c016825d117e 0x15e1998001005e 0x21e3028ba50a95 0xefc11186891571) (w 0x33fc5e284b705d6 0x10c02b8287159e 0x15c0438001005e 0xb40008043005e))) (q (q (w 0x183c04f88a880af 0x21e02b8429005a 0x20944ee874b0ce1 0x16840438be7097a) (w 0xa7a016c057005a 0x10c0ad80579472 0x11ec09e84ba810f 0x1abc2f285bb08e6)) (q (w 0x168475e812d0ce6 0x103c57e860b1096 0x22c44578307098e 0xb429587a1010e) (w 0x1b445f80430c82 0x2332043c02f0002 0x4cc461409d81fa 0x18a051c043013f))))) (q (q (q (q (w 0x168433884bd1692 0x18e41289dd05fe 0x21e043802d0145 0x22a4021802d00ad) (w 0x5144664057810e 0x56c45f887b1186 0x2043c02d0086 0x28e404340cf80da)) (q (w 0x15c1a9808784ee 0x39e2ad80ea80af 0xa7a074c87b1186 0x28c4548a390086) (w 0x15e016805701d7 0x443d823905f9 0xabc00440fd9152 0x21342bc8c8f0136))) (q (q (w 0x79c433847d106a 0x381c4138d4d1b56 0x1bec46688c91182 0xbfc48e81970f6a) (w 0x446180fd1152 0xc2446041038086 0x1d444ee8093119a 0xbfc15b8197104a)) (q (w 0x40c088c8a90213 0x10c00085ab0bee 0x15c08880a30207 0x10c00085ab0bee) (w 0x30cc7194057805a 0x54c04341199c5e 0x21e01780570002 0x230453387fd0239)))) (q (q (q (w 0xbc00088c3119a 0x15c321802d0086 0xd544ff4087810e 0x28e4043411d8bbe) (w 0x28e408e8294810f 0x402b8043010e 0x2e942894087805e 0x4b602188cc823b)) (q (w 0x38bc11183650a69 0x23046a6847d12ee 0xccc09685df1186 0x15c016802f0002) (w 0xedc0fe8ace825b 0x7e46b984a50136 0x4ce2ef8119052a 0x4cc3ba8d75025d))) (q (q (w 0x21c096803b056e 0x4199802d00ae 0x219a016c043005e 0xbfc69d8047030e) (w 0x22a446188cd059a 0x10bc05280090086 0x27202bc00d0002 0x22a406788bf1472)) (q (w 0x372a02bc0570086 0x21ec338806b12fa 0x1684412829313ba 0x22fc035c2ff070a) (w 0x15c08188a900da 0x156c2f440578002 0x230c46688c1025e 0x1b423e866f117e))))))) (q (q (q (q (q (q (w 0x15c14382ad0c5e 0x10c000802f0666 0xfcc5a54057805a 0x302043c7830ef2) (w 0x1e340cb893f010a 0x148407640858a56 0xc7425e88bf0ce2 0x21443d81830a9e)) (q (w 0x27742b28cf7010e 0x249443384e90f1a 0x1e14370852b104a 0x233446488bd152a) (w 0x14ec2d585f71186 0x10c00088a905fe 0x21e02b80a300ae 0xab474382e90065))) (q (q (w 0x15c04380338bbe 0xb40218001005e 0x1ac052803e80af 0x3402b82b71152) (w 0x365201fc001085e 0x93411a80a10e6a 0x56456383cb0786 0xa5443d80a70286)) (q (w 0x233446182b71472 0x1d4448e881905fe 0xdcc116406b832e 0x320c0ac8ac7195a) (w 0xbfc43d8cd3022e 0x1efa043c1970ea2 0x60c2a7819f09ea 0xec0f2802d0442)))) (q (q (q (w 0x22a402188cd010e 0x16ac02b82b7007e 0x187c3af409d8002 0x1b1467081690dde) (w 0x205c43381b303d6 0x1ac049809d11be 0x20643a886fb1502 0xbfc48e81970f6a)) (q (w 0x233446488bd152a 0x16ac19988a91186 0xadc021802f0d26 0xcc01f800100ae) (w 0x10c000802f007e 0x894014403f805a 0x4f460c8e4f0f5a 0x131c66182df10f6))) (q (q (w 0x23344608a390ab6 0xadc02188a91186 0xb4142803f00ae 0x7e472380e28053) (w 0x2a0c50284a50556 0xa408182ad1d0e 0x7940168001005e 0x3aa014c03f00ae)) (q (w 0x17dc0888029007e 0x15c02180010b56 0xb40148033007e 0xa60218001005e) (w 0x1840ed832d0149 0xb621785510b36 0x3f403480551199 0x1b445f80431152))))) (q (q (q (q (w 0xccc0008029005a 0x4540848a388067 0x16ac2fb80331152 0x4014802d0086) (w 0xa043ca402d8666 0x52445f8087022e 0x1e3403385f510ce 0x14ac49f87510df6)) (q (w 0x22f443d82ff032e 0x16ac45488cd1192 0xb401480430002 0x2e6c6cb80088067) (w 0x19c201fc3a500c6 0x1bb43e285a515c6 0x9bc01f88bf0126 0xddc0f5816902c6))) (q (q (w 0x1a446f88670366 0x42d585f70666 0x22a417f80430052 0x27740cb86fb0ea2) (w 0x28e4185802f104a 0x233417f81970df6 0xcc01480431152 0x332c0ff8a648067)) (q (w 0x375c3fc403f80fe 0x278446f82610b42 0x21ec4ed82050a6a 0x22f441a82ff007e) (w 0xb419988a9119a 0x27fc5d28ab90ce6 0x12cc717834b0b36 0x42ef80430b2e)))) (q (q (q (w 0x60148033005e 0x60008ec90051 0x231c39d81370f29 0x40cb893f10f6) (w 0x220c0cc88868053 0x8a016c3d50002 0x143a011cc4d07c6 0x152a017cb171486)) (q (w 0x4aa017c02f0846 0x11c5368867081e 0x233416688c70e76 0xbc00488c91186) (w 0x8c45482ff16de 0xf54000803d0fe6 0xa445f4023801a 0x4dc13e40238046))) (q (q (w 0x231446188c70e76 0x22a401686b50002 0x2141098cc0805b 0x22f443d88c70c2a) (w 0x231446188cd1192 0xb448e87ef0f6a 0x8e00080231152 0x11a446381f11351)) (q (w 0x20944ee88c51192 0x22a401182ff0002 0x93438c402390f6 0x65c3a88159158e) (w 0x19f443d82ff056e 0xf43f98675041a 0x20944ee85a30cda 0x93c466402d85fe)))))) (q (q (q (q (q (w 0x50c72488c1005a 0x22a414a85a305fe 0x8c15b88c7118a 0x28e4000882513ba) (w 0x277439d824e8047 0x22a417f8001104a 0x15346208146805b 0x103c43384bd0dee)) (q (w 0x1cec53685f50ce2 0x233446482cd118e 0x20944ee81970df6 0x8c000803d0fe6) (w 0xb601688a905fe 0x19cc45f8c1312d9 0x1cec005866d00ca 0x231443d88c1118e))) (q (q (w 0x28e4000882513ba 0xbe45482ff005a 0x8ac33c83c512d1 0x139c12088cb1562) (w 0x19cc30c8617097a 0x33bc59889a90ce2 0x232445e88c70e76 0xbfc4088333118a)) (q (w 0xb4000882513ba 0x8a016c02f1152 0x452011c02d1d92 0x8cc4f7402d9472) (w 0x24b42d984cb04a2 0x8340f486710cfa 0x231c39d8cef101e 0xccc46288cd117a)))) (q (q (q (w 0xbfc01e87f31022 0x3462017c82513ba 0x1cec6788b970c8a 0xccc46288c9118e) (w 0x20440cb87431152 0x401e87f3104a 0x343c4ec40238046 0xce12f89db117e)) (q (w 0x48200ac0150599 0x305c3ca81730022 0x22fc1668159022e 0x24fc2d5806d0023) (w 0x230201fc1970ea2 0x103c2fd85f900ba 0xfcc3dc8909088a 0x1e3448e87ef07fa))) (q (q (w 0xb32021c8c90a56 0x77c0218779010a 0x2a543698cc109d2 0x1ed4461803f117a) (w 0x14ac3c6891d0fde 0x75c43340479192 0x24fc2cd82cd0292 0x22f4295878d032e)) (q (w 0x444648047007e 0x22a401185ab0b52 0x231c0cb8751127e 0x2fc407c40118002) (w 0x2b1c0be834b1182 0x65c3a8887b022e 0x5f201fc2b70076 0x28e401f40478202))))) (q (q (q (q (w 0x17e4484403f85fe 0x172c1e0824f0f72 0x5f42e185c91182 0x21ec0ac8117044a) (w 0x24743f782ff0b52 0x14ac3c681970ea2 0x2324463882513ba 0x22f451c88c3056e)) (q (w 0x4400a8ec9007e 0x5601180011152 0x1a4c1128cdd014d 0x16a443d800b02b2) (w 0x40cb8751056e 0x22a400a8023119a 0x172c588403f8022 0x842cf847d08de))) (q (q (w 0x233446488c71476 0x16a401f803b03ca 0x400880150046 0xc436540119472) (w 0x2aec4668383002b 0xbfc6188279144e 0x1bec45488c710f6 0xc60008011032e)) (q (w 0x6bc00c809b01a5 0x35944eb80ff088e 0x97c0de82ef117e 0x24743da85ab08ba) (w 0x232446188cb0302 0x22fc05688668033 0x6445e80910082 0x8c2d488cb1b9a)))) (q (q (q (w 0x65c3a8891d0f6a 0x231c5138d030062 0x4445482ff0002 0xfe4b78c068033) (w 0x213445f8047040d 0x1b440f3883500da 0xfc46082fb14ae 0x24743da85a91766)) (q (w 0x1560b188c71192 0x6bc5b2861718d5 0x330402184e905f6 0x15445e8a950da6) (w 0x1ed401188c30032 0xc401e87f3123a 0x340c13c88c90d6a 0x44638a270706))) (q (q (w 0x6600888a905fe 0x373445e804105cd 0x16a419988cb0066 0xbfc46381970ea2) (w 0x1a401f89668067 0x20d201fc1631766 0x23044b380811c52 0xcc01f88bd002a)) (q (w 0x340c51383830032 0x16a446488c704f2 0x44295878d0046 0x22a417f80310002) (w 0x665168190802b 0x232441a84930325 0x11f465780c2807f 0x252021c09b08ee)))))))) (q (q (q (q (q (q (q (w 0x62405c86d305ae 0x11445f8043117a 0x1fbc3da88c3007e 0x1bec71a8031123a) (w 0x289c1c582c9032e 0x1854300840f05fe 0x9e44648015119a 0x22a4463803d0fe6)) (q (w 0x2302021c0110002 0x27ec29f84bd0a9a 0x1162078163167a 0x1bec71a80690085) (w 0xc40008011032e 0x5600a88a905fe 0x70427a80f309b5 0xfc44c940438a9e))) (q (q (w 0x3a242c786e30cee 0xbec0bc8c9f176e 0x213402188c102f6 0x24743da85231536) (w 0x20944ee852b0f42 0xe3a02ac16305fe 0xf6c3b487d70432 0x3940e040579c9a)) (q (w 0x15c460854f0032 0xe0c0b186b51196 0xcc461401990ce 0x219c00c869300aa) (w 0x289c0d480930706 0xc417f82791a06 0x16ac45488c9118e 0x1d4448e87ef0046)))) (q (q (q (w 0x7940008011032e 0x6600a82b70076 0x86c4c4872103f5 0x104c54082551606) (w 0x22f454a8cd10fbe 0x2ac4648615056e 0x11c4604023807e 0x8c04d855103c6)) (q (w 0x24743f787b5007e 0xadc0f2852b0f42 0x8e465840f0392 0x114011859b1185) (w 0x18540b1838b0c02 0x340c51381a90592 0xc446682ff04f2 0x206445488c9118e))) (q (q (w 0x1fcc41289dd123a 0x7940008011007a 0x230a008c019002a 0x80402140159232) (w 0x6bc460886700da 0xc9c46282ef05f6 0x9e4005887b1196 0x209440881970e86)) (q (w 0x289c1c18d0302c6 0x71c454801105fe 0x83a00cc001118e 0xbec4604023824e) (w 0x58c45f8043135e 0x8c19388c48063 0x10443382010062 0x2c43d8019117a))))) (q (q (q (q (w 0x1d0c29587bb04f2 0x37342d488251022 0x340c46581970ea2 0x4417f8a270706) (w 0x446381c71152 0xfc420a87788033 0x150433b8e890dde 0xbec0bc817b176e)) (q (w 0x10c46084c7193e 0x6a4291809310ce 0x640f2803b056e 0x1eac3d082791196) (w 0x27740cb87510a56 0xe0c6818163104a 0x71c45482ff144e 0x231200cc001118e))) (q (q (w 0x894117896b1b72 0x2fd44268c890a6e 0x22a419985a90032 0x71c0cb87511196) (w 0x219a00cc8c30002 0x1d44644806900b2 0x276c5fa8023832e 0x231c43d81c70032)) (q (w 0x2c00083331152 0xc65ba85dc8033 0xbc2019c40306dd 0x231439d8279045e) (w 0xf43f98811118e 0x1a1c55c403f904a 0x16a401983ad0446 0x177c0b680010666)))) (q (q (q (w 0x22fa020c0110032 0x28e40148671164a 0x20944ee80010e76 0x1d44500810105fe) (w 0x401f88a9032e 0xdda014c8a90d6a 0x1c9c13a8cc70542 0xc642788b7b100e)) (q (w 0x231c20288c50e76 0x277440881970df6 0xbfc0148045904a 0x1a4c35a80011152) (w 0x46419440298032 0x5b419980290bbe 0x28e2014c0190022 0x21ec35a8001007e))) (q (q (w 0x1d4445482ff158e 0x11401482b7032e 0x1a4c35a88a905fe 0x6602080010032) (w 0xa64658ea70809 0x400c88a905fe 0x11617f820a8083 0x1dec2bd816f099d)) (q (w 0xbd410d81070f92 0x12f40228b7b0e32 0x19ec33e820d0ce2 0x231439d88cd10f6) (w 0x1d4449f88c7080a 0xf43f98811032e 0x20944ee82ff0d26 0x6445480459472)))))) (q (q (q (q (q (w 0x3462020c0410002 0x1cec01f8a270d72 0xf43f988c7080a 0x11e454803f85fe) (w 0xba020c0010082 0x4451c8cc303c2 0x6402082b70076 0x22a401f88a90002)) (q (w 0xbc45f403f8002 0xccc67786730482 0xbc0168044805f 0xbfc3388029097a) (w 0x277401f88a90e76 0xa60008019104a 0xa60148001008d 0x359434f83f9165d))) (q (q (w 0x1f640cd88bd037a 0x19d46e68a1b0de2 0x16ac008864305fe 0x206440687b50052) (w 0x9e465a8751123a 0x233445481970df6 0x1bdc71a402d8032 0xccc01182ff17ea)) (q (w 0x21ec45480010032 0xb446180238016 0x231c0cb86fb1196 0x3a22016c1c70002) (w 0xa3c0fd86bd0162 0x14402487210c02 0x24c50d89ef0436 0x42c06f8a271b9a)))) (q (q (q (w 0xbfc33a89fb0ad2 0x247440c800b1a06 0x20944ee87510e86 0x9e465a803d0fe6) (w 0x65c37d81c7118e 0x6446688a90002 0xadc46588c30a46 0x1bec4638023005a)) (q (w 0x2e0e38001032e 0x894644834b1c5d 0x65c3a885a915ee 0x4445480290016) (w 0x2e44a80018002 0x11a403884ff117d 0x4645488cd1182 0x230a00cc84f0015))) (q (q (w 0xef458b40238022 0xb628a85968053 0xbe5dc8e61077d 0xfe00583ab07a9) (w 0x62020c3ab0015 0x43c45f4045865a 0x8c0078a7f04c6 0x230c460857b129a)) (q (w 0xfc22e887b08d2 0x642d383850bee 0x584460400f9152 0x114454887b1186) (w 0x1261b180f8808f 0x11446b8061008d 0x235c030400f801e 0xb40074051808a))))) (q (q (q (q (w 0x38044334055807e 0x1f44108af3106a 0x253401e88190df6 0x2334460891d032e) (w 0x154454801910f6 0x3c00c85a7070a 0x21ec10b88c080ab 0x235c0308057808a)) (q (w 0x3e02a800f008a 0x57449e8c21077d 0x55c0798e450072 0x235c6c88009023e) (w 0x330c367803b03ca 0xa3201cc29506c6 0x3a5424c807317aa 0x15601f80190092))) (q (q (w 0xadc02a80e91199 0xe466186cf052a 0x144460803f008a 0x3e0078115001e) (w 0x75441a807b04fd 0x1d0c09b890f0052 0x1be40cb88cd081e 0x1cec2958d810176)) (q (w 0x231443d88c70486 0xfc4648019001e 0x377c16b821a8053 0x14664c89f9057e) (w 0x1854300840f18b5 0x346048027119a 0x16a40238bb3004a 0x231c4648029008a)))) (q (q (q (w 0x3c01e87f30486 0xb4012c03f0032 0x302402b4027807e 0xfc013806d0036) (w 0x219a00dc025001e 0x20d470088df0ac6 0x1d0c4548243121e 0x232400d8019032e)) (q (w 0x6e43d8025001e 0x20c39282290589 0xbe41c780510ece 0x4dc65e8b130606) (w 0x168c35a81970e86 0x6413c8cc70c32 0x231c28681a7118a 0x6c464800f1152))) (q (q (w 0x5dc0dc81a4804b 0x126403c88c100e6 0x945d980491812 0xec0f28019007e) (w 0x330c14a80450a1a 0x3c2d488c71152 0x2dc13f40258036 0x61c7228157037e)) (q (w 0x34004811f01e6 0xd8c66181e511ae 0x3a44604027852a 0x6c01288cd056e) (w 0x9c28f88c88053 0x1fcc01288cd0052 0x114286803f007a 0x6400788c704f2))))))) (q (q (q (q (q (q (w 0x1434010801b1152 0x8a007c87b0036 0x3c00c838501a2 0x3a00dc5a7007e) (w 0x1b92010c03f01a2 0x129424b80a9005e 0xb4c160402591ae 0x9438d865f00f6)) (q (w 0x24663840f0c26 0x235c462873b035a 0x20440cb8743001a 0x22a44638279104a) (w 0x6c01f800f008a 0x8401180210032 0xb4c6b988348037 0x90c4fc8c9d00fa))) (q (q (w 0x65c3a18019118e 0x22a42d48af7044a 0x344143803f0bbe 0x8601f800f0036) (w 0x22c46b88e8d01f5 0x7144604023917e 0x8472b802308ba 0x1b4022801901a2)) (q (w 0x6e01f800f0036 0x11da010cce50a25 0x6c43d4023983e 0x2aaa00dc00f1452) (w 0x326c309840f157e 0xe44638279198e 0x330c252803b118a 0xa5445483631c5e)))) (q (q (q (w 0xfc0078019008a 0x10400d81150036 0x4041e081a2801f 0x21ec1bc833d036e) (w 0x2a540078cd3117a 0x3c00c88c91186 0x61445e401b8082 0x960078019106e)) (q (w 0x219a00dc01b1c52 0x22a443d8cd31cea 0x14ac37c801b001e 0x65443d401b8032) (w 0x14ac37c800f1152 0xeac00d40278032 0x12a42cb401b8016 0x12a4384402984d6))) (q (q (w 0x381401481390b2e 0xe6c1c4890c8053 0x230425e8554805b 0x1e841e48803068a) (w 0x1da017c2b70a56 0x4041a4830d0642 0x1d34506802d005e 0x1b3c00788bd03ca)) (q (w 0x225414a8363118a 0xb600485a70002 0x326c460840f19e9 0xb44638279188e) (w 0x3c45e800900de 0x1b543f088a90d9e 0xd40af402d918a 0xd8c0f2802d0252))))) (q (q (q (q (w 0x400d8895052a 0x17c4358402d807e 0x3cc0ab8df7006e 0xd8c367802d023e) (w 0x400d8895052a 0x7942cd8019007e 0x58c5c9402d8036 0x303c2668c3f1182)) (q (w 0x22f443d88c319a6 0x1d1a017c8a9001e 0xde66c83490b42 0xdac111805b012d) (w 0x39641378c570c6a 0x131c01b82250476 0xefc216818b1182 0xd8c01d81e51c8a))) (q (q (w 0x277436a89710032 0x372400782b7104a 0xfc0168001112a 0x6c367806f052a) (w 0x4040174037804a 0x1e2c00c8009006e 0x232429586f90daa 0xbc08f8c8a805f)) (q (w 0x22541b186cf03ca 0x6c14a803f0002 0xd241ad830c805f 0x1411f8129006a) (w 0xd6000889503ca 0x16a413c80f10b91 0xd41f4802f118e 0xec36a89711b92)))) (q (q (q (w 0x22a43678025005a 0x225414a8363001e 0x6401f80010036 0x10400d81e50b36) (w 0xac1da80208037 0xb44542402186c6 0x2b5c241875f0ef2 0x5cc01088bf1b16)) (q (w 0x40449f878b0f42 0x1b5429589450882 0x231400d8aed032e 0x22f444a88c319a6) (w 0x8600780011152 0x1bdc0078cd30ab1 0x861ea80190042 0x13b40c7873b0cd5))) (q (q (w 0x15b42418e7f119a 0x249c52b8aad0b4e 0x314c4fb8bfd0f5e 0x4140b981651b6e) (w 0x5ac01e84410f76 0x6c2958379128a 0x334c46188bd1152 0x64010884d001e)) (q (w 0x6c2688d06804b 0x4c40808513004e 0x96012800f0032 0x14ac37c800f0afd) (w 0x22fc00c8021004f 0x22fa010c87b004a 0x3dc493833d0a02 0x3c45e848906f2)))))) (q (q (q (q (q (w 0x230c00d814b106a 0x961ea80210032 0x251400881630115 0x9400788bd0036) (w 0xf5401080191186 0xd8409a82088023 0x26ca012c5df0d56 0x306c1e080751cf6)) (q (w 0x143c41a82150012 0x398427b835d0446 0xd845d2847d0966 0x165c6838e2f1572) (w 0x177c4ad8bb50b36 0x6c008800b004a 0xf54010800f117a 0x4401388be8023))) (q (q (w 0x177c005895b0032 0x21ec1ea801b0042 0xadc07388c08017 0x2e1c2d940119186) (w 0xa3c2d18d1905a6 0x86454801b118e 0x23340088cf506bd 0x103c23e8021031e)) (q (w 0x23146bb83c91b16 0x14ac3c685a70d9e 0x1b54495803d0fe6 0x23c15b81970e86) (w 0x6400d800b117a 0x2c0f2859b001e 0x395c14a400f90f6 0x3c000800b112a)))) (q (q (q (w 0x7942cd83d50036 0x2132000c0410016 0x2005c8c11ab6 0x33ec465400f86da) (w 0xe4c00040119192 0x6e1c880008033 0x2010c2890001 0xe040004025831a)) (q (w 0xae1cc8000804f 0x2016c00f0505 0x2164000402f8746 0xde1d38000806b) (w 0x201cc37f0001 0xe54000403f872e 0x11668a80008083 0x2023c2b50001))) (q (q (w 0x226400040499aae 0x1564e3800080a3 0x363202bc00f0609 0x2f040004059801e) (w 0x602f800080b7 0x19c2007c00f0299 0x43406c80db16fe 0x229c628866a80bb)) (q (w 0x3ac446a405f96fe 0x22fc295857b0f56 0xb643e98ac280c7 0x109423c40659b7e) (w 0x2d2033c5a30046 0x554474898d098e 0x1a629587a1117e 0x1ae44a8a231181))))) (q (q (q (q (w 0x23ec48087531cbd 0x34ec4f6406f914e 0x148c0e54073806a 0x1d645f88cb112a) (w 0xf0423d86070d99 0x8bc39f89c300f6 0x2314465889513da 0xe436a892b04de)) (q (w 0x18f203bc8c9006a 0x1dc01c86cd054e 0x169c14d89ec80ef 0x3144f74079806a) (w 0x35541f9834d05b2 0x20c4e182d5125e 0x8bc4a186750552 0x225446688c10e7e))) (q (q (w 0x247440688c51196 0x232436a892b12e2 0x1fe43d89ed08ba 0x230c00589bf1069) (w 0x232c03a8117121e 0x14ac3d0882510f6 0xec01a86d512e2 0xd44f68895056e)) (q (w 0x92403c807f1192 0x9bc01a80210446 0x1bc6c088c480f3 0x1b5449588c71192) (w 0x1dc137803500f2 0x3e00781d480df 0x1ec2db89eb0c8d 0x225439f85cd045e)))) (q (q (q (w 0x24743f788c51196 0x184c46486d51256 0x1e64f6860d00ef 0x42007c00f13a1) (w 0x3c15c860d0c26 0x21ec2fb88c5112a 0x24743f7852b0df2 0xd42d380790023)) (q (w 0x11ac463406f80de 0x24ac46288cb112a 0xd403788c90daa 0x1994702801480df) (w 0xd0441a8123109a 0x1e6c11785cd01aa 0x21ec46288cb022e 0x209437a891d101a))) (q (q (w 0x225415b8015806a 0x1be03780799192 0xd62040c427004d 0x1d5c17b88c303de) (w 0x31541a082491c52 0x45c6bc822310ce 0x22fc1528a230f2a 0x34ec48982631182)) (q (w 0x3c03d8cd30112 0x1bc34985a70bee 0x209437a852b0df2 0x2254462822f10f6) (w 0x45c0d14085806a 0xf041bd82e10202 0x231c67889e70ba2 0x1e6c1178835010a))))))))) (q (q (q (q (q (q (q (w 0x1ad443d88c5112a 0x232401a86d51256 0xd2c0468062810b 0x86c17b833b1b9e) (w 0x25c464e82d705aa 0x8bc41286f50daa 0x9bc6c9802c80c7 0x2b9c6ef873900c6)) (q (w 0x244c4608af9081e 0x1ec66980830536 0x23143cd800f106a 0x14ac37c85f70b4e) (w 0x21e43d889500c7 0x18a417b87970545 0x45c16c89f10dde 0x9ec170805d0226))) (q (q (w 0x360449685cf0ba2 0x231c678873b045e 0x1b5449588c5119a 0x27dc3f988950117) (w 0x2324043887b007a 0x1be0378035010a 0x9bc39f839d1185 0x45c1a082f3004e)) (q (w 0x1bd429587a1056e 0x2304462822f104a 0xec367802b0086 0x21ec76481e5052a) (w 0x3492043c895010b 0x1cfc64e80cd1bbe 0x23611786d512e2 0xbdc046826f0101)))) (q (q (q (w 0x35e41a082f30602 0x1bd42d388c5045e 0x225415b8117104a 0x206464887b006a) (w 0x17441a083cf05b5 0x33c41178d81125a 0x45c46288cd118e 0x225415b8035011b)) (q (w 0x209437a86d51256 0xd4043808110f6 0x10a037c06f1192 0x3b2436782950056) (w 0x1b32015c03b03ca 0x169c508862b0072 0x19e4202404380de 0x17408989f105ee))) (q (q (w 0x1754496837b05c2 0x22544638cf1045e 0x24ac43d88c51196 0x21e41289dd0daa) (w 0x10e01a86b50086 0x28441b4826f00e5 0x36fc3e9409181a2 0x924170827b1b8e)) (q (w 0x5b44f9822306f6 0x2254463873b045e 0x1ad4321887b118a 0x215a049c6d51256) (w 0x24404940958686 0x169c01a80430d26 0x1be4007404380de 0x1c4461400f8a56))))) (q (q (q (q (w 0x16dc2e58de71182 0x4040e885170782 0x1c611786d51256 0xb8c569811b0011) (w 0x2465fa88351296 0xcfc03882eb1069 0x1f45d68d3b0122 0x1bd411785f7001e)) (q (w 0x230a038c035104a 0x2fd441a8523137e 0x22fc08b8d79029e 0x88c6698d3b00e2) (w 0x1bd42d3806f00aa 0x10c466822f104a 0xd42fb800f00fa 0x225443d88c51196))) (q (q (w 0xbdc1a6833a80e3 0x1bb4115821a8123 0x44c13d82730b46 0x274439f800f00ba) (w 0x2444ee86d51256 0x24e41286f5045e 0x95413d86ef1bf9 0x261c39f805d0226)) (q (w 0x16d441289dd13a2 0x17636a892b045e 0x1f5c3c88c55099d 0x138c1fe85d90fa6) (w 0xce452a86a1097e 0x24744068227066e 0x1a8204bc1130cea 0xb144f8834f04aa)))) (q (q (q (w 0x26e04b80910586 0x279c04ec4a5128d 0x1f466980a1906a 0x232c117809300f6) (w 0x27ba049c035118a 0x2ec063861d009a 0x30e2026c73f198e 0x379c34e866108fa)) (q (w 0x261c43e833f05a6 0x27c400983cd002e 0x2442e58301009a 0x397c11589f30cda) (w 0x221c44689c5045e 0x24c44287fb1116 0x277437a86d51256 0x39fa048c035104a))) (q (q (w 0xc4c40d86c1089a 0x24b2049c0e100ae 0x32c0498231002e 0x14ac37c89d103aa) (w 0x20944ee866d1032 0x203436a892b07de 0x365440d4017923a 0x15c377889d0626)) (q (w 0x2240418897017e 0xfbc070801700f6 0x229462888a10cda 0x21dc02f88a716fe) (w 0x24ac4ee8091113e 0x247436a8825101a 0x10c037803500e2 0xd2c08b8202802f)))))) (q (q (q (q (q (w 0x1bd4117833b0682 0x35e202bc035104a 0x371c1fa83d104ae 0x17e11789f30b6a) (w 0x145c5f683c117a1 0x40408b88bf0a26 0x4ea038c035045e 0x24e23e8d31094a)) (q (w 0x24ac2db85cb0d61 0x24c23c40a38daa 0x24e03d80351a76 0x1eec05183c119a6) (w 0x17dc007807d0a56 0x24ac038833f0696 0x8bc41286f50daa 0x41c04a40a5806a))) (q (q (w 0x384441e409593a2 0x29e047807d119e 0xd40528223012a 0x1bc00b80550086) (w 0x17202ac87b0b4e 0x28a02ec00f0b46 0x17c2d1883f013a 0x377c37787d70efe)) (q (w 0x15c19f83010696 0x24ac349864300e2 0x8bc41286f50daa 0x20c047808900f6) (w 0x132038c03500fa 0xc445bd804d93e2 0x15ec19f834101ba 0x397c49683f500ca)))) (q (q (q (w 0x1c446888d30b46 0x174044808f0106 0x24ac3498643045e 0xd441286f50daa) (w 0x144c5f689ce80cb 0x274460b8101117e 0x1b54495852b0df2 0xc9421e4071806a)) (q (w 0x140038d5107da 0x309c15980010192 0x8c32f83bd0562 0xba431d847708f2) (w 0x20f4111863f094a 0x23c03e80a7119e 0xd4032807100f6 0x95413980308003))) (q (q (w 0x2f2002c9870e7e 0x1ca444185fd1aa6 0x11ec23e8d31081e 0x1b543f0892b00ce) (w 0x27144468887006a 0x1ca2003c07b110a 0x198c2558d31062e 0x118445f85fd0c26)) (q (w 0x21f469a8b3908c6 0x30340028007106e 0x27cc2e583c107ea 0x221c44689c51cbe) (w 0x1f844ee8001110a 0x15436a88251256 0x1a4c0218643006a 0x19a000c06f002e))))) (q (q (q (q (w 0x444a4005894a 0x94c14b82dc8003 0x1a2003c9870e7e 0x4fc69d84790782) (w 0x1ec04788bd094a 0x13bc5fa80ab000e 0xbdc19f803b0c86 0x45c41286f50682)) (q (w 0x225401a822f056e 0xb43928736802f 0x7641298297009e 0xadc08b89870e7e) (w 0x49445e40238bee 0x23c05183c109de 0xbdc00b802300f6 0x1bd419f83410696))) (q (q (w 0x8bc29588250df2 0xadc44a8117006a 0x8e462806f0002 0x190c27780ab000d) (w 0x1f405088bc800f 0xbdc003807b011e 0x45c117833f0682 0x209437a82b7112a)) (q (w 0x1bc01188c5006a 0x1b22000c87b0002 0x29fc029868b00ee 0xd46c182b913da) (w 0x42011c07b0032 0x169c0118c9d04de 0x17dc007822f0002 0x544644011806a)))) (q (q (q (w 0x464628011117e 0x1aa419f81011cdd 0x1a1c10f8c430696 0x22fc5d18d78802b) (w 0x209437a822f002a 0x444628687006a 0x8846a340118002 0x327416b88c8802b)) (q (w 0x1cc03f4023844e 0x400a826f006a 0x18c46440318b4e 0x5413780230062) (w 0xd400085a70022 0xb62008c89510f6 0x37e4043401587ea 0x22a018c6b50032))) (q (q (w 0x1b5441289dd0fc2 0x225443d80311192 0x4600080350022 0x1b52018c22f1939) (w 0x33540164043859e 0x3324466402d809e 0xe0c3bf87d900be 0xbcc18080270dde)) (q (w 0x9bc306861300ae 0x247440c85a70062 0x209437a86d51256 0x3c041808f0112) (w 0x13e34980350bee 0x20d46b98bcf0125 0xb4c029c03519a6 0x8bc0088643009e))))))) (q (q (q (q (q (q (w 0x1b54495852b0f76 0x17dc462800f00fa 0x2b9c6ea404f806a 0x1b0446082990096) (w 0x232c66986751a76 0x1b544b8891d1032 0x20c04488250dea 0xc42fb88cd001e)) (q (w 0x1844309840f006a 0xd4018826f0c1a 0x1eec11780528097 0x1f436a892b0a56) (w 0x44027804b05a6 0x3c2d38001061e 0x3e01a85f7118a 0x21ea025c10d0d35))) (q (q (w 0x440008b29001e 0x12c6ef400f912a 0x1441a404f8576 0x1f403d8cd3118e) (w 0x1b54495864300ba 0x44048869310f6 0x1601a88c5001e 0x21ec02e808f0875)) (q (w 0x21c32180350d26 0x4446280050d6a 0x1644a8035001e 0x103c69d8eb11181) (w 0x23c3d58611117a 0x261c295826f039a 0x169c01a88c50062 0x1444a887b056e)))) (q (q (q (w 0x6c03385be801f 0x22f401384a50b3e 0x9bc03d808f05e6 0x8bc01889870682) (w 0x79408b84ef118a 0x1bd436a892b056e 0x3c43d8035104a 0x3e0008005112a)) (q (w 0x257c3ab89c106b1 0x94c003804f19a6 0x209434986f51af2 0xd4462822f002e) (w 0x79444a82b7061e 0x3c43d8001000a 0x1c009804c8023 0x1cec4f388c7119a))) (q (q (w 0x8bc6bc804b04a6 0x209437a82b7118a 0x3c008887b006a 0x1444a8001061e) (w 0x166c0288290800f 0xc8c02d8027065e 0xd400380191652 0x140f280010442)) (q (w 0x1c0408004800f 0x22540428034801f 0x232007c005001e 0x209437a86d51256) (w 0x3c0028895056e 0x1c464887b006a 0x646fc8078801f 0x40028007001e))))) (q (q (q (q (w 0xb8c56980088003 0x20d442689131296 0x15ec08381b50e9a 0x1e5445f81d500f6) (w 0xd40b1852b0df2 0x58c2d381d519a6 0xd429586f90002 0x24b2002c89510f6)) (q (w 0x24ac4638e5f002a 0x20c462822f0daa 0x58c2bd894503aa 0x21ec01a8197127e) (w 0x1644a80050002 0x40445f8ca71179 0x24fc047857b0f2a 0xfc1114007832e))) (q (q (w 0xb8401382490032 0x1d441a082f304de 0x349415f4009832e 0x377c18880090046) (w 0x1d440258341067e 0x2f4a004c1970e86 0x3e48e87ef1b52 0x232c6be8b1d01f1)) (q (w 0x2a641a5834d1afe 0x20c6ef89ef05ee 0x89c0e881630112 0xfcc0bf4011806a) (w 0x2a6428384bf09d6 0x4406e80df1756 0xaf400786190c2e 0x14ac3d080090576)))) (q (q (q (w 0x23240e88163006a 0x14003806d117e 0x23c45e4009806a 0x3c00488c6801f) (w 0xf6465f4009806a 0x129411184790032 0x1f403d88351c16 0x24007803502da)) (q (w 0x9a004c005006a 0x30cc0778223007e 0x335c3ee40118a26 0x145c01a83c104ce) (w 0x404295878d117a 0x65c49f81d502c6 0x329c4e88117117e 0x40408b88bf118e))) (q (q (w 0x21ec002800913a2 0x2bec0304009912a 0x5657688bc8027 0x350200bcb9504d5) (w 0x230445e894512ba 0x40408b88bf002e 0x1435a8035002a 0x315a00ac00910f6)) (q (w 0x1c546ae83bf0072 0x52c35482ed0d0a 0xcc67f8acf0bbe 0xd40b6862b002a) (w 0x9aa00ac0050012 0xbdc37540179496 0x6616b82d51bba 0x193433884c30909)))))) (q (q (q (q (q (w 0x10c16180590672 0x1f1439c85a50032 0x54462a8dbf0dde 0x27740b180171182) (w 0x24fc080810d0226 0x20944a287ef0e86 0xd448e819713a2 0x22f443d85f70b56)) (q (w 0x2446580151192 0x126c45f4015800a 0x3c43d80150033 0x88a00ac03510f6) (w 0x386c61980110042 0x13ec0808163109a 0x6401a89d1128a 0x21ec0028009117a))) (q (q (w 0x4601a8cd3002a 0xf841a2826d1185 0x4c41a88c1098e 0xd44e8807b00fa) (w 0x22fc08b845d0b56 0x21ec002800900da 0x5a004c8950022 0x22f4080894502c6)) (q (w 0x4600c803513a2 0x27c0fb814910cd 0x22fc45e88c91182 0x274449f878d022e) (w 0x2400881970a56 0x22fa008c87b000a 0x27440808117023a 0xb1414b802c8027)))) (q (q (q (w 0x44c04b87430586 0xde40cb80d7022e 0x232c46688bd128a 0x190c2fb85ab006a) (w 0x1400480110026 0x4e02381188023 0xd4007801110f5 0xa4460401190f6)) (q (w 0x1f7424384171186 0x2d4c28b83c1067a 0x231c464884d16ae 0x24743f7852b0f1a) (w 0x305c45f88cd006a 0x404083852b0df2 0x14004801113a2 0x5601a8cd3117a))) (q (q (w 0x232c46386750135 0x1d0c48e880d0ea2 0x2334089810d032e 0x75412c86430b56) (w 0x1be460b89d1006a 0x5400785a90a56 0x4401a8009000a 0x8e44e8400f90f6)) (q (w 0x14036800e8023 0x219c71488c2802b 0x20d4460806b07c2 0xd429586f900fa) (w 0x5445f845d002f 0x1c0b181d11a76 0x3c00885ab006a 0x95c3244015800a))))) (q (q (q (q (w 0xaf415c82e1067e 0x231c20786150c02 0x1d4422e80170aa2 0x1fcc48e87ef032e) (w 0x7444648035007a 0x1b400388bf02c6 0x16ac01a8011002a 0x14004800f119a)) (q (w 0xfcc0628b14800f 0x22fc07a806911d2 0xd5c5808ab88023 0x8444334017898e) (w 0x230441a84c71d32 0x232c05988c28033 0x16a41d788bf022e 0xd42d48259006a))) (q (q (w 0x1174008401b9452 0x22404188bf022e 0x257c20780188023 0x1f400d8011188a) (w 0x9642d589d100f6 0x22fc08b8009000e 0x3c00a85a9075e 0x225443d8035000a)) (q (w 0x943674005805e 0x30fa003cec90056 0x260b188c31726 0x32b4295878d0b36) (w 0x1415b811703ca 0x13ac24284b8801f 0x1bbc3e285a50cd6 0x27741a283cb0dda)))) (q (q (q (w 0x131c4f1817102ea 0x3c4608cad104a 0x45c01a88bd19a6 0x23242fb8005056e) (w 0x12007c5ab112a 0x2426640119d92 0x1be445e8cd31192 0x225408b852b0f1a)) (q (w 0x4401a8005056e 0xec03a88c28013 0x1e0038004802b 0x3b24461858d15d5) (w 0x334c46388c11016 0x225408b803b117a 0x3c29587a10f1a 0x2401a8005056e))) (w 0x13 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126456052301978),(1,70730683825116388485349511),(2,1294368),(3,16980336798),(4,8855477600156420128799),(5,12618554814707104669718),(6,14698537099),(8,1843358),(9,75264524660127110691758225),(10,127248593108426456087928863),(11,111834825878396415913943087),(14,14161666199),(15,571996609764393329138481700911),(16,15772000427),(18,14698127515),(19,103366039781530),(23,183),(26,46),(27,159),(29,1761313),(32,12684992669),(34,14698561693),(36,14698496157),(87,113812742193227),(190,9186888424105894625302),(225,527426233476203905599208038538),(330,123155906756641),(347,704545),(418,47834259308566),(435,8523413684433464639535),(518,123155503128607),(631,86871082541087),(661,428),(675,1558295504352788506),(871,123155906789409),(954,76171514199764864320848078),(976,3514711),(981,3514715),(1042,420),(1262,3449203),(1393,14698102867),(1561,136904701190297),(1622,17044175241230),(1629,12617969311018801094687),(1633,123155906691105),(1641,113260301246479),(1747,1040445877024596103),(1804,136901345615989),(1842,123705595469969),(1886,136901614207129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521676 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1b3c20680130b51 0xec0f2859b0eea 0x1e003800509de 0x230c2918ae31975) (w 0x58c00388cb0b36 0x334c2958cad0f42 0xadc08b81e5006a 0x277400b4007800a)) (q (w 0x2a007c2b7104a 0x3c46580151cca 0x20940b387a110ce 0x334c4608cad0a56) (w 0xadc08b803509de 0x1444a8009000e 0x45c6698cac800f 0xd400282b7112a))) (q (q (w 0xbc003800102c6 0x135400e81c2800f 0x340f283bf008a 0x2614a86cf1986) (w 0x369c01785a906cd 0x108c00483d9093e 0x1c01a8049085e 0x2600286cf1986)) (q (w 0x94004802f0001 0x2600880050d9e 0x2e0108041004d 0x16841118e190cd5) (w 0x3475e801e801b 0x30cc0be82f30016 0x225441289dd03ca 0xadc26383450782)))) (q (q (q (w 0x151c03d80ae8017 0x3629587ab195a 0x16a41b380990005 0xf0400681630016) (w 0x1c44a8117068a 0x131c14a86cf1986 0x1415b80351182 0x2092001c02f0012)) (q (w 0x14001802f002a 0x32001c0110012 0x45c0b183450782 0xc00388950002) (w 0xadc00488c1098e 0xdc43d802f000a 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h95 h96 h97 h108 h110
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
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
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3840,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z804,(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z310,Z3971,Z310,Z310⟩,(R Z1046 u17 17),Z2014,Z2978⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,(R u57 Z1251 57),Z2179,Z3380⟩,⟨Z646,(R Z1498 u125 125),(R u63 Z2401 63),Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z910 82),(R Z1877 u33 33),Z2768⟩,⟨⟨Z342,Z4045,Z342,Z342⟩,(R u18 Z1094 18),Z2045,(R Z3093 u59 59)⟩,⟨Z542,(R u82 Z1322 82),Z2228,Z3473⟩,⟨Z668,(R Z1548 u96 96),Z2488,Z3722⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3914,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z964 u81 81),(R u34 Z1906 34),(R Z2805 u114 114)⟩,⟨⟨Z392,(R (R Z4069 u32 32) u96 96),Z392,Z392⟩,(R (R Z1153 u31 31) u55 55),(R u57 Z2067 57),(R Z3199 u61 61)⟩,⟨Z564,(R (R Z1367 u31 31) u59 59),(R Z2297 u61 61),Z3542⟩,⟨(R Z720 u110 110),Z1746,(R (R Z2641 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3940,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1007 82),Z1965,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4124,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,Z2117,(R u63 Z3272 63)⟩,⟨(R Z617 u108 108),Z1429,Z2341,Z3595⟩,⟨(R u95 Z764 95),Z1789,Z2679,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3848,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z810,(R u98 Z1838 98),Z2745⟩,⟨⟨Z317,Z3977,Z317,Z317⟩,Z1058,Z2020,Z3007⟩,⟨Z519,(R Z1282 u81 81),(R Z2195 u59 59),Z3427⟩,⟨Z652,Z1508,Z2448,Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,Z924,Z1886,(R Z2779 u50 50)⟩,⟨⟨Z347,(R (R Z4050 u32 32) u96 96),Z347,Z347⟩,(R u82 Z1113 82),Z2052,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z546,(R u82 Z1329 82),Z2232,Z3493⟩,⟨Z674,(R u127 (R u95 Z1597 95) 127),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3737⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3923,(R u1 Z205 1),(R u1 Z205 1)⟩,Z970,(R u34 Z1917 34),(R Z2881 u55 55)⟩,⟨⟨Z402,(R (R Z4075 u32 32) u96 96),Z402,Z402⟩,Z1161,Z2077,(R (R Z3225 u125 125) u128 128)⟩,⟨Z575,(R Z1391 u123 123),Z2320,Z3574⟩,⟨Z724,Z1763,(R (R Z2646 u119 119) u123 123),Z3786⟩⟩,⟨⟨⟨Z249,Z3949,Z249,Z249⟩,(R u82 Z1011 82),(R Z1983 u55 55),(R u57 Z2932 57)⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1224,(R u34 Z2128 34),Z3321⟩,⟨Z624,(R Z1441 u96 96),Z2345,Z3603⟩,⟨Z779,(R Z1794 u97 97),Z2690,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,Z818,Z1854,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z322,(R (R Z4019 u32 32) u96 96),Z322,Z322⟩,(R Z1072 u81 81),Z2028,(R (R Z3016 u114 114) u121 121)⟩,⟨Z528,(R u18 Z1290 18),(R (R Z2218 u108 108) u111 111),Z3460⟩,⟨Z657,Z1532,Z2458,Z3697⟩⟩,⟨⟨⟨Z146,Z3901,Z146,Z146⟩,Z936,Z1893,Z2787⟩,⟨⟨Z373,Z4056,Z373,Z373⟩,(R u82 Z1120 82),Z2056,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z554,Z1337,Z2239,Z3500⟩,⟨Z687,(R u34 Z1719 34),Z2604,Z3745⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3929,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z974 18),(R u98 Z1937 98),Z2897⟩,⟨⟨Z406,Z4109,Z406,Z406⟩,(R Z1178 u119 119),Z2091,(R (R Z3229 u110 110) u128 128)⟩,⟨Z597,Z1404,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3579⟩,⟨Z735,(R Z1768 u33 33),Z2654,Z3792⟩⟩,⟨⟨⟨Z276,Z3956,Z276,Z276⟩,Z1025,Z1997,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,(R Z1234 u96 96),(R u34 Z2137 34),Z3328⟩,⟨Z631,Z1453,(R u63 Z2385 63),Z3633⟩,⟨Z786,(R u34 Z1800 34),(R Z2696 u114 114),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z890 18),Z1867,Z2757⟩,⟨⟨Z333,Z4039,Z333,Z333⟩,(R u18 Z1081 18),Z2041,Z3087⟩,⟨Z532,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3465⟩,⟨Z663,Z1536,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3716⟩⟩,⟨⟨⟨Z185,Z3908,Z185,Z185⟩,Z950,(R Z1900 u97 97),Z2794⟩,⟨⟨Z382,Z4063,Z382,Z382⟩,Z1132,Z2060,Z3195⟩,⟨Z559,Z1355,Z2243,Z3524⟩,⟨Z702,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3760⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3935,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z997 82),(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4118,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1192,(R (R Z2111 u97 97) u121 121),(R u63 Z3266 63)⟩,⟨(R Z613 u108 108),(R Z1420 u32 32),Z2331,Z3589⟩,⟨(R Z750 u31 31),Z1778,(R Z2670 u50 50),Z3800⟩⟩,⟨⟨⟨Z288,Z3965,Z288,Z288⟩,Z1038,(R (R Z2009 u111 111) u119 119),(R u57 Z2969 57)⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,(R u57 Z1242 57),(R (R Z2166 u108 108) u110 110),Z3337⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),(R u63 Z2394 63),Z3641⟩,⟨Z795,(R u34 Z1811 34),Z2706,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3841,(R u65 Z24 65),(R u65 Z24 65)⟩,Z805,(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z314,Z3972,Z314,Z314⟩,(R Z1048 u17 17),Z2016,(R Z2991 u50 50)⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,(R u57 Z1254 57),(R Z2191 u59 59),Z3384⟩,⟨Z648,Z1500,(R u63 Z2402 63),Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1880,Z2773⟩,⟨⟨Z344,Z4046,Z344,Z344⟩,(R u82 Z1103 82),Z2046,(R Z3094 u59 59)⟩,⟨Z543,(R u82 Z1323 82),Z2229,Z3488⟩,⟨Z669,(R u127 (R u95 Z1592 95) 127),(R u57 Z2499 57),Z3724⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3916,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z966 u81 81),(R u34 Z1910 34),Z2859⟩,⟨⟨Z399,(R (R Z4070 u32 32) u96 96),Z399,Z399⟩,(R (R Z1154 u31 31) u55 55),(R u57 Z2070 57),(R Z3200 u61 61)⟩,⟨Z565,(R u95 Z1372 95),(R Z2299 u61 61),Z3543⟩,⟨(R Z721 u110 110),Z1751,(R (R Z2642 u119 119) u123 123),Z3769⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3944,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1008 82),Z1971,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,(R u34 Z2119 34),Z3317⟩,⟨Z618,Z1430,Z2342,Z3596⟩,⟨(R Z772 u111 111),Z1790,Z2680,Z3808⟩⟩⟩,⟨⟨⟨⟨Z88,Z3854,Z88,Z88⟩,Z812,(R u98 Z1841 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z318,Z3979,Z318,Z318⟩,Z1065,Z2021,Z3010⟩,⟨Z522,(R (R Z1285 u81 81) u121 121),(R Z2196 u59 59),Z3439⟩,⟨Z653,Z1509,Z2450,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,Z1887,Z2781⟩,⟨⟨Z353,Z4053,Z353,Z353⟩,(R u82 Z1114 82),Z2053,(R (R Z3119 u123 123) u128 128)⟩,⟨Z547,(R u82 Z1331 82),Z2233,Z3495⟩,⟨Z675,(R u127 (R u95 Z1598 95) 127),Z2594,Z3739⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3924,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z971 18),(R u34 Z1918 34),(R Z2882 u55 55)⟩,⟨⟨Z403,(R (R Z4077 u32 32) u96 96),Z403,Z403⟩,(R u95 Z1166 95),(R u57 Z2080 57),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨Z588,Z1394,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3575⟩,⟨Z725,Z1764,Z2647,Z3787⟩⟩,⟨⟨⟨Z262,Z3951,Z262,Z262⟩,(R u82 Z1012 82),(R Z1984 u55 55),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4132,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1227,(R u34 Z2131 34),Z3323⟩,⟨Z626,(R Z1442 u96 96),Z2351,Z3613⟩,⟨Z781,(R Z1795 u97 97),Z2691,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3864,(R u1 Z101 1),(R u1 Z101 1)⟩,Z821,Z1855,Z2753⟩,⟨⟨Z328,Z4034,Z328,Z328⟩,(R Z1074 u81 81),Z2031,Z3071⟩,⟨Z529,(R u18 Z1293 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3462⟩,⟨Z658,Z1533,Z2459,Z3703⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3902,(R Z165 u2 2),(R Z165 u2 2)⟩,Z937,Z1894,Z2788⟩,⟨⟨Z377,Z4059,Z377,Z377⟩,(R u82 Z1121 82),Z2057,(R (R Z3123 u108 108) u128 128)⟩,⟨Z556,Z1341,Z2240,Z3505⟩,⟨Z694,(R u34 Z1720 34),(R (R Z2615 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3930,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z981 18),(R u98 Z1938 98),Z2898⟩,⟨⟨(R u1 Z408 1),Z4113,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,Z2094,(R u63 Z3235 63)⟩,⟨Z599,Z1410,(R (R Z2327 u110 110) u125 125),Z3582⟩,⟨(R Z747 u31 31),(R Z1769 u33 33),Z2655,Z3793⟩⟩,⟨⟨⟨Z277,Z3957,Z277,Z277⟩,Z1027,(R (R Z2005 u111 111) u119 119),Z2965⟩,⟨⟨Z486,Z4139,Z486,Z486⟩,Z1235,(R u98 Z2151 98),Z3331⟩,⟨Z632,Z1455,(R u63 Z2388 63),Z3635⟩,⟨Z788,(R u34 Z1801 34),(R Z2697 u114 114),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1868,Z2761⟩,⟨⟨Z335,Z4040,Z335,Z335⟩,(R u18 Z1083 18),Z2042,Z3088⟩,⟨Z536,(R u18 Z1306 18),Z2224,Z3467⟩,⟨Z664,Z1545,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3718⟩⟩,⟨⟨⟨Z186,Z3909,Z186,Z186⟩,Z952,(R Z1901 u97 97),Z2795⟩,⟨⟨Z384,Z4064,Z384,Z384⟩,Z1135,Z2063,Z3196⟩,⟨Z561,(R (R Z1363 u31 31) u59 59),Z2276,Z3536⟩,⟨Z703,(R u98 Z1736 98),Z2623,Z3762⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3936,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z998 82),(R Z1955 u110 110),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4120,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1203 u32 32),(R (R Z2114 u97 97) u121 121),(R u63 Z3267 63)⟩,⟨(R Z614 u108 108),Z1423,Z2332,Z3591⟩,⟨(R u95 Z753 95),Z1779,(R Z2671 u50 50),Z3801⟩⟩,⟨⟨⟨Z300,(R (R Z3966 u32 32) u96 96),Z300,Z300⟩,Z1039,(R (R Z2010 u111 111) u119 119),(R u57 Z2971 57)⟩,⟨⟨Z504,Z4157,Z504,Z504⟩,(R u57 Z1245 57),Z2170,Z3339⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),(R u63 Z2396 63),Z3642⟩,⟨(R Z798 u32 32),(R u34 Z1812 34),Z2710,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,Z807,(R u98 Z1829 98),Z2732⟩,⟨⟨Z315,Z3975,Z315,Z315⟩,Z1053,Z2017,Z3003⟩,⟨⟨Z517,Z4167,Z517,Z517⟩,(R Z1256 u17 17),Z2192,Z3397⟩,⟨Z650,Z1506,Z2435,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,Z917,Z1881,(R Z2776 u50 50)⟩,⟨⟨Z345,Z4048,Z345,Z345⟩,(R u82 Z1107 82),Z2047,(R Z3096 u59 59)⟩,⟨Z544,(R u82 Z1325 82),Z2230,Z3489⟩,⟨Z670,(R u127 (R u95 Z1594 95) 127),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩⟩,⟨⟨⟨Z194,Z3917,Z194,Z194⟩,(R Z967 u81 81),(R u34 Z1911 34),Z2872⟩,⟨⟨Z400,(R (R Z4073 u32 32) u96 96),Z400,Z400⟩,(R (R Z1155 u31 31) u55 55),(R u57 Z2074 57),(R Z3201 u61 61)⟩,⟨Z571,(R u95 Z1373 95),(R Z2300 u61 61),Z3547⟩,⟨(R Z722 u110 110),Z1752,(R Z2643 u119 119),Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3945,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1009 82),(R Z1979 u55 55),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z441 65),Z4128,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,(R u34 Z2122 34),Z3318⟩,⟨Z621,Z1436,Z2343,Z3598⟩,⟨Z777,Z1791,Z2681,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,Z814,(R Z1850 u108 108),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z319,Z3980,Z319,Z319⟩,(R Z1070 u81 81),Z2025,(R (R Z3013 u114 114) u121 121)⟩,⟨Z524,(R (R Z1286 u81 81) u121 121),Z2211,Z3445⟩,⟨Z654,Z1510,Z2453,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3895,(R u65 Z130 65),(R u65 Z130 65)⟩,Z934,Z1888,Z2782⟩,⟨⟨Z362,Z4054,Z362,Z362⟩,(R u82 Z1115 82),Z2054,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z548,(R u82 Z1332 82),Z2235,Z3496⟩,⟨Z680,(R u127 (R u95 Z1599 95) 127),Z2597,Z3741⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3925 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z972 18),(R u34 Z1922 34),(R Z2883 u55 55)⟩,⟨⟨Z404,(R (R Z4078 u32 32) u96 96),Z404,Z404⟩,(R u95 Z1169 95),(R u57 Z2083 57),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨Z590,Z1398,(R (R Z2324 u110 110) u111 111),Z3577⟩,⟨Z726,Z1765,Z2652,Z3789⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3952,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1021,Z1985,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4135,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1229 u96 96),(R u34 Z2134 34),Z3325⟩,⟨Z628,Z1447,Z2354,Z3620⟩,⟨Z782,(R Z1796 u97 97),Z2692,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z824 u96 96),Z1860,Z2755⟩,⟨⟨Z330,(R (R Z4035 u32 32) u96 96),Z330,Z330⟩,Z1076,Z2039,Z3083⟩,⟨Z530,(R u18 Z1297 18),(R (R Z2220 u108 108) u123 123),Z3463⟩,⟨Z659,Z1534,Z2460,Z3704⟩⟩,⟨⟨⟨Z172,(R (R Z3903 u32 32) u96 96),Z172,Z172⟩,(R Z940 u17 17),Z1898,Z2789⟩,⟨⟨Z378,Z4060,Z378,Z378⟩,Z1126,Z2058,Z3177⟩,⟨Z557,Z1344,Z2241,Z3506⟩,⟨Z695,(R u34 Z1723 34),(R (R Z2616 u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3931,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z983 18),(R u98 Z1943 98),Z2901⟩,⟨⟨(R u1 Z411 1),Z4114,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1186,Z2097,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z608,Z1414,(R (R Z2328 u111 111) u125 125),Z3585⟩,⟨(R Z748 u31 31),(R Z1770 u33 33),Z2656,Z3794⟩⟩,⟨⟨⟨Z281,Z3960,Z281,Z281⟩,Z1032,(R Z2006 u111 111),(R u57 Z2966 57)⟩,⟨⟨Z489,Z4140,Z489,Z489⟩,Z1236,(R u98 Z2152 98),Z3333⟩,⟨Z633,Z1464,(R u63 Z2390 63),Z3637⟩,⟨Z790,(R u34 Z1802 34),(R Z2699 u114 114),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z906 82),(R Z1874 u33 33),Z2762⟩,⟨⟨Z336,Z4041,Z336,Z336⟩,(R u18 Z1087 18),Z2043,Z3091⟩,⟨Z539,(R u82 Z1316 82),Z2226,Z3470⟩,⟨Z665,Z1546,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3719⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3912,(R Z188 u66 66),(R Z188 u66 66)⟩,Z962,(R Z1903 u97 97),(R Z2802 u114 114)⟩,⟨⟨Z386,(R (R Z4067 u32 32) u96 96),Z386,Z386⟩,Z1141,Z2064,Z3197⟩,⟨Z562,(R (R Z1364 u31 31) u59 59),Z2283,Z3538⟩,⟨Z718,(R u98 Z1739 98),Z2630,Z3763⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3938,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z999 82),Z1958,(R Z2908 u119 119)⟩,⟨⟨(R u1 Z423 1),Z4122,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1208 u32 32),(R (R Z2115 u97 97) u121 121),(R u63 Z3269 63)⟩,⟨(R Z615 u108 108),Z1424,Z2333,Z3593⟩,⟨(R u95 Z756 95),Z1780,(R Z2673 u50 50),Z3803⟩⟩,⟨⟨⟨Z308,Z3969,Z308,Z308⟩,Z1043,Z2011,(R u57 Z2972 57)⟩,⟨⟨(R Z509 u66 66),Z4158,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1247,Z2172,Z3341⟩,⟨Z643,(R (R Z1473 u31 31) u61 61),(R u63 Z2398 63),Z3644⟩,⟨(R Z802 u32 32),(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,Z808,(R u98 Z1837 98),Z2736⟩,⟨⟨Z316,Z3976,Z316,Z316⟩,Z1057,Z2019,Z3004⟩,⟨Z518,Z1267,(R Z2193 u59 59),Z3399⟩,⟨Z651,Z1507,Z2446,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,Z922,Z1882,(R Z2778 u50 50)⟩,⟨⟨Z346,Z4049,Z346,Z346⟩,(R u82 Z1109 82),Z2051,Z3112⟩,⟨Z545,(R u82 Z1328 82),Z2231,Z3491⟩,⟨Z671,(R u127 (R u95 Z1595 95) 127),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3735⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3919,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z969 u81 81),(R u34 Z1916 34),(R Z2880 u55 55)⟩,⟨⟨Z401,(R (R Z4074 u32 32) u96 96),Z401,Z401⟩,(R u95 Z1157 95),(R u57 Z2076 57),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨Z574,(R u95 Z1384 95),(R Z2302 u61 61),Z3559⟩,⟨(R Z723 u110 110),Z1754,(R (R Z2645 u119 119) u123 123),Z3774⟩⟩,⟨⟨⟨Z244,(R (R Z3946 u32 32) u96 96),Z244,Z244⟩,(R u82 Z1010 82),(R Z1982 u55 55),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z443 65),Z4129,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,(R u34 Z2125 34),Z3319⟩,⟨Z622,Z1440,Z2344,Z3601⟩,⟨Z778,Z1792,Z2682,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3860,(R u1 Z99 1),(R u1 Z99 1)⟩,Z816,Z1852,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z320,Z4017,Z320,Z320⟩,(R Z1071 u81 81),Z2026,(R (R Z3015 u114 114) u121 121)⟩,⟨Z525,Z1288,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3456⟩,⟨Z656,(R Z1526 u32 32),Z2456,Z3688⟩⟩,⟨⟨⟨Z139,Z3897,Z139,Z139⟩,Z935,Z1892,Z2783⟩,⟨⟨Z363,Z4055,Z363,Z363⟩,(R u82 Z1119 82),Z2055,(R (R Z3121 u108 108) u123 123)⟩,⟨Z551,(R u82 Z1334 82),Z2236,Z3498⟩,⟨Z681,(R (R u95 Z1600 95) u96 96),Z2598,Z3742⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3928,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z973 18),(R u98 Z1932 98),(R Z2884 u55 55)⟩,⟨⟨Z405,Z4108,Z405,Z405⟩,(R u95 Z1172 95),(R Z2086 u33 33),(R (R Z3228 u110 110) u125 125)⟩,⟨Z593,Z1403,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3578⟩,⟨Z729,Z1766,Z2653,Z3791⟩⟩,⟨⟨⟨Z275,Z3955,Z275,Z275⟩,Z1023,Z1988,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4136,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1230 u96 96),(R u34 Z2135 34),Z3327⟩,⟨Z630,Z1452,Z2355,Z3632⟩,⟨Z784,Z1799,Z2693,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z827 u96 96),Z1866,Z2756⟩,⟨⟨Z331,Z4038,Z331,Z331⟩,(R u18 Z1077 18),Z2040,Z3085⟩,⟨Z531,(R u18 Z1299 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3464⟩,⟨Z660,Z1535,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3706⟩⟩,⟨⟨⟨Z184,Z3906,Z184,Z184⟩,(R Z941 u17 17),(R Z1899 u97 97),Z2793⟩,⟨⟨Z380,Z4061,Z380,Z380⟩,Z1129,Z2059,Z3194⟩,⟨Z558,Z1349,Z2242,Z3521⟩,⟨Z700,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2619 u55 55) u59 59),Z3759⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3934,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z985 18),(R u98 Z1944 98),Z2904⟩,⟨⟨(R u1 Z417 1),Z4115,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1189,Z2103,(R u63 Z3265 63)⟩,⟨Z612,(R Z1415 u32 32),Z2330,Z3586⟩,⟨(R Z749 u31 31),Z1777,Z2665,Z3799⟩⟩,⟨⟨⟨Z287,Z3964,Z287,Z287⟩,Z1037,(R (R Z2008 u111 111) u119 119),(R u57 Z2968 57)⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,(R u57 Z1239 57),(R u98 Z2163 98),Z3335⟩,⟨Z634,(R (R Z1469 u31 31) u61 61),(R u63 Z2392 63),Z3639⟩,⟨Z792,(R u34 Z1810 34),Z2700,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z907 82),(R Z1875 u33 33),Z2767⟩,⟨⟨Z341,Z4044,Z341,Z341⟩,(R u18 Z1089 18),Z2044,(R Z3092 u59 59)⟩,⟨Z541,(R u82 Z1319 82),Z2227,Z3472⟩,⟨Z667,(R Z1547 u96 96),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3721⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3913,(R Z190 u66 66),(R Z190 u66 66)⟩,Z963,(R Z1904 u97 97),(R Z2804 u114 114)⟩,⟨⟨Z391,(R (R Z4068 u32 32) u96 96),Z391,Z391⟩,(R (R Z1151 u31 31) u55 55),Z2065,(R Z3198 u61 61)⟩,⟨Z563,(R (R Z1366 u31 31) u59 59),Z2285,Z3540⟩,⟨(R Z719 u110 110),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2636,Z3764⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3939,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1000 82),Z1962,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4123,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,(R (R Z2116 u97 97) u121 121),(R u63 Z3270 63)⟩,⟨(R Z616 u108 108),Z1428,Z2339,Z3594⟩,⟨(R u95 Z762 95),Z1781,Z2678,Z3805⟩⟩,⟨⟨⟨Z309,Z3970,Z309,Z309⟩,(R Z1044 u17 17),Z2013,Z2977⟩,⟨⟨(R Z510 u66 66),Z4160,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u57 Z1248 57),Z2174,Z3352⟩,⟨Z645,(R u95 Z1475 95),(R u63 Z2399 63),Z3651⟩,⟨(R Z803 u32 32),(R u34 Z1814 34),(R (R Z2722 u55 55) u61 61),Z3839⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
