import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603642910) (lf 155655) (lf 155655)) (lf 1368227) (lf 1876181) (lf 8855486620552901755048)) (node (node (lf 43432789811215) (lf 827446) (lf 43432789811215) (lf 43432789811215)) (lf 4094009387) (lf 4058707078566841466894) (lf 63228563054643)) (node (node (lf 47832447049751) (lf 133055269191766) (lf 47832447049751) (lf 47832447049751)) (lf 32439284424723) (lf 118211661586583) (lf 1007711)) (node (lf 121506572230797) (lf 549472143847866394) (lf 6510338079) (lf 3342709))) (node (node (node (lf 2582715319200744800263) (lf 11678277678) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 30239724216359) (lf 7047094345) (lf 1062978719843958954)) (node (node (lf 44531361882121) (lf 126456320278586) (lf 44531361882121) (lf 44531361882121)) (lf 1433647) (lf 132506252353681) (lf 68727597867061)) (node (node (lf 84122774184073) (lf 131956428636256) (lf 84122774184073) (lf 84122774184073)) (lf 4094107701) (lf 16711950489) (lf 3285391)) (node (lf 10671579287) (lf 68723570860077) (lf 15101206689) (lf 123154966773776))) (node (node (node (lf 900812294652502150) (lf 15704809578) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046897705) (lf 129206375243915) (lf 1080994217999302828)) (node (node (lf 7674638256168252850316) (lf 133053792796736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622125) (lf 133604958691475) (lf 136905641238713)) (node (node (lf 32437673615379) (lf 131956831289446) (lf 32437673615379) (lf 32437673615379)) (lf 30790016876566) (lf 120960977617098) (lf 3162407)) (node (lf 35736342732825) (lf 1581231) (lf 1908965) (lf 10201186328))) (node (node (node (lf 13624500363) (lf 123156980039726) (lf 13624500363) (lf 13624500363)) (lf 90068884478223274941366282) (lf 13758980237) (lf 4722875450107926216752)) (node (node (lf 7748434236364146507923) (lf 15033172046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 16443416787) (lf 68727732084797)) (node (lf 120409073868939) (lf 106115288703129) (lf 68725718556701) (lf 3342661)) (node (lf 123708011454623) (lf 12953559217) (lf 127558852591782) (lf 105563585773596)))) (node (node (node (node (lf 1138823) (lf 10603839518) (lf 1138823) (lf 1138823)) (lf 10773348927599370633250) (lf 56630687948871) (lf 61030211084331)) (node (node (lf 43433863536647) (lf 16107044918) (lf 43433863536647) (lf 43433863536647)) (lf 7315365933) (lf 53331750412361) (lf 549502383035138098)) (node (node (lf 118208171548823) (lf 14630559834) (lf 118208171548823) (lf 118208171548823)) (lf 102816485367955) (lf 14430150809) (lf 8658067569)) (node (lf 121508719730837) (lf 12550824091) (lf 6376054863) (lf 3219847))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (lf 88859811120682653817520134) (lf 15638012103) (lf 68727060930667)) (node (node (lf 97316511015053) (lf 136351925076026) (lf 97316511015053) (lf 97316511015053)) (lf 61026049810471) (lf 1728595) (lf 136905641320661)) (node (node (lf 10268893321) (lf 15435874405) (lf 10268893321) (lf 10268893321)) (lf 12685058227) (lf 1117010369560772760) (lf 3244301)) (node (lf 1318945) (lf 35738221912093) (lf 106993846205060452603936802) (lf 131951059927056))) (node (node (node (lf 2885902347) (lf 16241680498) (lf 2885902347) (lf 2885902347)) (lf 15637749927) (lf 128656552321162) (lf 7584210991)) (node (node (lf 5570224147) (lf 14362001475) (lf 5570224147) (lf 5570224147)) (lf 26941189333009) (lf 133605361344659) (lf 8389615731)) (node (node (lf 87421711769747) (lf 131957099724906) (lf 87421711769747) (lf 87421711769747)) (lf 31339772813337) (lf 120410617757850) (lf 3244331)) (node (lf 53330676293661) (lf 1433759) (lf 57731273252903) (lf 15369175064))) (node (node (node (lf 9887797121270329483274) (lf 128654538260526) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 129205167038635) (lf 15906611405) (lf 132507057856689)) (node (node (lf 86321931657363) (lf 15704342606) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849681) (lf 16443482325) (lf 70926889492541)) (node (lf 8043618171440365453450) (lf 136902151184553) (lf 121510733455517) (lf 3162451)) (node (lf 106113677893777) (lf 12953460897) (lf 108807456308923179341512744) (lf 119857237147676)))) (node (node (node (node (lf 1335435) (lf 10604027934) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 127007083520135) (lf 4501501009324950503466)) (node (node (lf 96216999387275) (lf 105565599039546) (lf 96216999387275) (lf 96216999387275)) (lf 15906218155) (lf 62128917192721) (lf 134156727894226)) (node (node (lf 711652314142883974) (lf 131956025983066) (lf 711652314142883974) (lf 711652314142883974)) (lf 837768498751226002) (lf 16711868617) (lf 8658034785)) (node (lf 8117414157133615939732) (lf 1548349) (lf 576514084926357584) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 1335374) (lf 11208417415) (lf 11208417415)) (lf 783718705347707014) (lf 1908937) (lf 110016824868412175078228012)) (node (node (lf 114910844559503) (lf 117660629778496) (lf 114910844559503) (lf 114910844559503)) (lf 495421800352890894) (lf 63228026216531) (lf 1103514964915290292)) (node (node (lf 12416393365) (lf 16108003440) (lf 12416393365) (lf 12416393365)) (lf 16443187381) (lf 67626072694859) (lf 3293461)) (node (lf 53328528793629) (lf 106115557187741) (lf 1053968771944571042) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 1335420) (lf 10403029131) (lf 10403029131)) (lf 15637881001) (lf 7315497035) (lf 7449927759)) (node (node (lf 12013707411) (lf 15435874371) (lf 12013707411) (lf 12013707411)) (lf 62125695688721) (lf 1089990970819895442) (lf 8255332459)) (node (node (lf 120407060603027) (lf 133057014022256) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023607) (lf 68725987057755) (lf 3277107)) (node (lf 53330676293649) (lf 35738222010401) (lf 495452590436827174) (lf 133051108442136))) (node (node (node (lf 112710479093899) (lf 11677958190) (lf 112710479093899) (lf 112710479093899)) (lf 129204361715851) (lf 44535523139655) (lf 1085497268139327664)) (node (node (lf 954862087250813074) (lf 1015886) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751733905) (lf 52232641470487) (lf 4722929499901061333052)) (node (lf 3394345040695296950284) (lf 1116998273120764072) (lf 1008927827197329612) (lf 3211625)) (node (lf 123705863905425) (lf 680003) (lf 132506789404873) (lf 128653330300956)))) (node (node (node (node (lf 2617319431) (lf 131951999451166) (lf 2617319431) (lf 2617319431)) (lf 1876141) (lf 126457260597382) (lf 130307900137643)) (node (node (lf 96217938911367) (lf 119859250413626) (lf 96217938911367) (lf 96217938911367)) (lf 12684992653) (lf 132505178579089) (lf 133605831098546)) (node (node (lf 1253401) (lf 15033213024) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 15101239449) (lf 8657838145)) (node (lf 1302559) (lf 68723839311931) (lf 576514084926259232) (lf 9664225296))) (node (node (node (lf 13745036271623) (lf 14631067738) (lf 13745036271623) (lf 13745036271623)) (lf 3288670247) (lf 58829979639883) (lf 130307900154029)) (node (node (lf 114910844690577) (lf 15369502784) (lf 114910844690577) (lf 114910844690577)) (lf 97318524477583) (lf 133605092925651) (lf 576527280542384184)) (node (node (lf 17044376608779) (lf 16644874360) (lf 17044376608779) (lf 17044376608779)) (lf 9002857885867424759956) (lf 4501428942383386017818) (lf 3227941)) (node (lf 35736342749201) (lf 106115557073053) (lf 860261) (lf 10200989720))) (node (node (node (lf 11476787339) (lf 11677491246) (lf 11476787339) (lf 11476787339)) (lf 32438747504683) (lf 7315628109) (lf 62129856946225)) (node (node (lf 14161207443) (lf 16643981379) (lf 14161207443) (lf 14161207443)) (lf 62126769446953) (lf 7852499029) (lf 8255266875)) (node (node (lf 120407194820755) (lf 16241361010) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 53332555767837) (lf 3195205)) (node (lf 123705863954589) (lf 576496490458316832) (lf 127008828350631) (lf 10940022812))) (node (node (node (lf 774704907479523466) (lf 639030) (lf 774704907479523466) (lf 774704907479523466)) (lf 8633859947400709554314) (lf 4058707078566841499718) (lf 1990771)) (node (node (lf 47830836387863) (lf 15369683030) (lf 47830836387863) (lf 47830836387863)) (lf 7084346957107568115856) (lf 423386199232135190) (lf 1056891)) (node (lf 121506840682651) (lf 33539064487963) (lf 1008927826794610844) (lf 3342701)) (node (lf 319523) (lf 1745097) (lf 136905372803273) (lf 10469998620))))) (node (node (node (node (node (lf 155659) (lf 102265185058846) (lf 155659) (lf 155659)) (lf 1400995) (lf 125358554317000) (lf 9150634525732254580904)) (node (node (lf 43433863553039) (lf 1876022) (lf 43433863553039) (lf 43433863553039)) (lf 7315234859) (lf 4058707078016750108686) (lf 549502933931933778)) (node (node (lf 87421443301523) (lf 136353804124246) (lf 87421443301523) (lf 87421443301523)) (lf 63225878470707) (lf 118211594469526) (lf 909407)) (node (lf 121508719730843) (lf 549472143847800858) (lf 6376087639) (lf 3252619))) (node (node (node (lf 9597689991) (lf 442403) (lf 9597689991) (lf 9597689991)) (lf 30239724199943) (lf 7047028745) (lf 129758144315562)) (node (node (lf 44533509398537) (lf 128655343566906) (lf 44533509398537) (lf 44533509398537)) (lf 26941189349415) (lf 1080987069898653896) (lf 112434528969722038816768052)) (node (node (lf 101715094462613) (lf 133055940280416) (lf 101715094462613) (lf 101715094462613)) (lf 7852204085) (lf 16711753881) (lf 3293443)) (node (lf 10671579279) (lf 68723570860061) (lf 123709823778976) (lf 15369109520))) (node (node (node (lf 900812294652559497) (lf 16107044899) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879653543) (lf 129207314768011) (lf 7584211051)) (node (node (lf 7674638256168252850312) (lf 136352327729216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189365777) (lf 133605361377491) (lf 16712114361)) (node (node (lf 32437673615371) (lf 133056342933606) (lf 32437673615371) (lf 32437673615371)) (lf 30239925518358) (lf 990912328639266970) (lf 3211559)) (node (lf 53328528777241) (lf 1581215) (lf 1941733) (lf 117657945423896))) (node (node (node (lf 7453250302387237781643) (lf 11677769774) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 90068884532266470469812234) (lf 14832771277) (lf 4722875450107926020144)) (node (node (lf 15944596496403) (lf 827470) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 1810645) (lf 68727732019261)) (node (lf 6862900449933387776138) (lf 136902151184565) (lf 123709890978005) (lf 3162443)) (node (lf 88521223381137) (lf 12953559201) (lf 127008761233574) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 117658348077086) (lf 1204359) (lf 1204359)) (lf 1384611) (lf 47834057990151) (lf 59930564976683)) (node (node (lf 43433863667727) (lf 16241279030) (lf 43433863667727) (lf 43433863667727)) (lf 11879686315) (lf 62128917192783) (lf 134706483716275)) (node (node (lf 118207768879239) (lf 15369715802) (lf 118207768879239) (lf 118207768879239)) (lf 133603213615283) (lf 15101255881) (lf 8658067553)) (node (lf 121508719730829) (lf 12550758555) (lf 6376054815) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 12885426211) (lf 10134610055) (lf 10134610055)) (lf 127005338443943) (lf 13490512009) (lf 68727060930637)) (node (node (lf 114908697059469) (lf 12483264570) (lf 114908697059469) (lf 114908697059469)) (lf 495422350444281894) (lf 50033618231379) (lf 136905641320629)) (node (node (lf 12416393367) (lf 15436914790) (lf 12416393367) (lf 12416393367)) (lf 12148170901) (lf 1117015867118911640) (lf 3211535)) (node (lf 18144022470681) (lf 68723839311917) (lf 106994141352965631956762658) (lf 133050571571216))) (node (node (node (lf 5033517067) (lf 16643981347) (lf 5033517067) (lf 5033517067)) (lf 12416589993) (lf 128657491845258) (lf 7449960551)) (node (node (lf 5570453523) (lf 14630469699) (lf 5570453523) (lf 5570453523)) (lf 62125695688745) (lf 1089990970954121427) (lf 8389615723)) (node (node (lf 87421711769739) (lf 133056611369066) (lf 87421711769739) (lf 87421711769739)) (lf 66524279136309) (lf 1810525) (lf 3211569)) (node (lf 35736342700049) (lf 105565599940766) (lf 495453140528414790) (lf 126454038577176))) (node (node (node (lf 9887797121271134789642) (lf 131953073193006) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129204227498123) (lf 14832738445) (lf 132506789224625)) (node (node (lf 117108525670547) (lf 16107044942) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 14832803989) (lf 70926889361469)) (node (lf 8043618172539877081226) (lf 136902151184537) (lf 121510733389981) (lf 3318163)) (node (lf 123705863938193) (lf 869298094524989600) (lf 108807751456828358694338600) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 15369224222) (lf 1335443) (lf 1335443)) (lf 1482921) (lf 127008023044231) (lf 4501501008774590709802)) (node (node (lf 87420906365063) (lf 12482797626) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 101553901350691461298487368) (lf 134156727894194)) (node (node (lf 963857191877664914) (lf 133055537627226) (lf 963857191877664914) (lf 963857191877664914)) (lf 1089973376486105250) (lf 14430052505) (lf 8658034753)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 436900847076114464) (lf 9664118800))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 1035923583082487970) (lf 1646729) (lf 110016824881924623227781164)) (node (node (lf 97316510998665) (lf 119859653066816) (lf 97316510998665) (lf 97316510998665)) (lf 97318524510375) (lf 50033618214931) (lf 1117027413064843444)) (node (node (lf 12416393353) (lf 16241279077) (lf 12416393353) (lf 12416393353)) (lf 12685058197) (lf 4501428942933745877066) (lf 3178785)) (node (lf 18144022437905) (lf 103916399665309) (lf 1089997568963535010) (lf 86871619387416))) (node (node (node (lf 11476770955) (lf 11677384750) (lf 11476770955) (lf 11476770955)) (lf 15637749897) (lf 6241787981) (lf 7449927727)) (node (node (lf 14161191059) (lf 15704342595) (lf 14161191059) (lf 14161191059)) (lf 35737416605713) (lf 1744981) (lf 8255332443)) (node (node (lf 102814874558603) (lf 136355548954736) (lf 102814874558603) (lf 102814874558603)) (lf 31339772715033) (lf 53332555816989) (lf 3309875)) (node (lf 87046201075363972785569808) (lf 35738221944865) (lf 128108608643271) (lf 136349643374616))) (node (node (node (lf 95118293082253) (lf 12482723894) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022219) (lf 61028331806795) (lf 132506990543024)) (node (node (lf 954862087519248530) (lf 119861129461846) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607913) (lf 51682885648454) (lf 4722929499901061201980)) (node (lf 3394471143134332141588) (lf 1116994424494424216) (lf 1008927827197329564) (lf 3309929)) (node (lf 123708011454617) (lf 811075) (lf 132506789404841) (lf 131951865233436)))) (node (node (node (node (lf 1543626759) (lf 133051511095326) (lf 1543626759) (lf 1543626759)) (lf 1876149) (lf 1646665) (lf 129207851638955)) (node (node (lf 783713206245908618) (lf 123157785346106) (lf 783713206245908618) (lf 783713206245908618)) (lf 15906349229) (lf 132506252353737) (lf 2007157)) (node (node (lf 144128933447761928) (lf 15369764960) (lf 144128933447761928) (lf 144128933447761928)) (lf 3825639475) (lf 16711852185) (lf 3162371)) (node (lf 18144022454287) (lf 33539064504349) (lf 15101305041) (lf 9664315408))) (node (node (node (lf 84122371432583) (lf 15033720928) (lf 84122371432583) (lf 84122371432583)) (lf 3825541159) (lf 99740291233316286277107722) (lf 132507057627309)) (node (node (lf 6493974569610265067656) (lf 126456722931776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745452199) (lf 118211795902611) (lf 70376865300536)) (node (node (lf 32437673631771) (lf 1015909) (lf 32437673631771) (lf 32437673631771)) (lf 31339772698647) (lf 121510733439179) (lf 3260709)) (node (lf 53328528793617) (lf 864795044787683500) (lf 893029) (lf 102264782405656))) (node (node (node (lf 13624270987) (lf 11677581358) (lf 13624270987) (lf 13624270987)) (lf 32438747488267) (lf 14027432139) (lf 62129856716849)) (node (node (lf 12013756563) (lf 1015875) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 7852433429) (lf 8255135803)) (node (node (lf 120407194820747) (lf 16644014200) (lf 120407194820747) (lf 120407194820747)) (lf 66524816023605) (lf 68725987057741) (lf 3227973)) (node (lf 88521357598865) (lf 576496490458251296) (lf 127558852821190) (lf 95667980976156))) (node (node (node (lf 918828891648401546) (lf 14362001462) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633913990596238000266) (lf 3468348217263261270030) (lf 67627817787443)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 8855301943827497320616) (lf 14430134471) (lf 1056879)) (node (lf 86322065875085) (lf 67624059232307) (lf 6510338139) (lf 3285391)) (node (lf 352291) (lf 1876169) (lf 136905372803241) (lf 10603487262))))) (node (node (node (node (node (lf 548875) (lf 105563719991326) (lf 548875) (lf 548875)) (lf 1466531) (lf 1630279) (lf 9150666052578913616040)) (node (node (lf 25840603750411) (lf 15435874358) (lf 25840603750411) (lf 25840603750411)) (lf 4094042157) (lf 1712209) (lf 549502933931933746)) (node (node (lf 118207768879251) (lf 14362312790) (lf 118207768879251) (lf 118207768879251)) (lf 92487031301390908245950482) (lf 15101255893) (lf 70376932360286)) (node (lf 103914654638221) (lf 549471593488007194) (lf 6376087631) (lf 3162491))) (node (node (node (lf 10134560903) (lf 1335350) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 14027399367) (lf 129207784521898)) (node (node (lf 2951695242168969052172) (lf 131953878499386) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 61026184060967) (lf 1008921229187940496) (lf 112434676543674628493180980)) (node (node (lf 10268893333) (lf 136354475212896) (lf 10268893333) (lf 10268893333)) (lf 7852236853) (lf 1117015867253227720) (lf 3326211)) (node (lf 10671546511) (lf 35738221977629) (lf 1859683) (lf 126453501706256))) (node (node (node (lf 2885804043) (lf 16107462768) (lf 2885804043) (lf 2885804043)) (lf 12416524455) (lf 128657491853515) (lf 7584211047)) (node (node (lf 7674638256168252833928) (lf 12885917760) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688749) (lf 120410953375891) (lf 16712016057)) (node (node (lf 50029859659787) (lf 136354877866086) (lf 50029859659787) (lf 50029859659787)) (lf 1515577) (lf 120960977617050) (lf 3326247)) (node (lf 35736342732817) (lf 1532079) (lf 2007269) (lf 119856968712216))) (node (node (node (lf 1155085) (lf 15369355310) (lf 1155085) (lf 1155085)) (lf 129204361732267) (lf 15906513101) (lf 4722875450107657584688)) (node (node (lf 46731190542357) (lf 1876046) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 2007253) (lf 68727731888189)) (node (lf 8043618172539944263826) (lf 136901614280857) (lf 123709890977997) (lf 3342667)) (node (lf 106113677893785) (lf 12953526449) (lf 1908841) (lf 10469621788)))) (node (node (node (node (lf 1335431) (lf 119857371365406) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 127008023060679) (lf 4501501009324950700106)) (node (node (lf 81605370651179753903570950) (lf 16643981366) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 12684992683) (lf 53331750412305) (lf 134706483585203)) (node (node (lf 118208171532435) (lf 126458467762266) (lf 118208171532435) (lf 118208171532435)) (lf 133602810945683) (lf 16711950551) (lf 8658067521)) (node (lf 6936696433977169445004) (lf 102816351084699) (lf 6375989279) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 1712329) (lf 68727060930605)) (node (node (lf 97316511015049) (lf 12885450816) (lf 97316511015049) (lf 97316511015049)) (lf 495422350444281870) (lf 63227757764691) (lf 134706483601589)) (node (node (lf 101715094446217) (lf 15705350250) (lf 101715094446217) (lf 101715094446217)) (lf 16443154611) (lf 1794139) (lf 3178773)) (node (lf 18144022470673) (lf 68723839311901) (lf 106994141370980030466244642) (lf 136349106503696))) (node (node (node (lf 2730307288387953983499) (lf 16644333688) (lf 2730307288387953983499) (lf 2730307288387953983499)) (lf 11879653513) (lf 1679437) (lf 7449960527)) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 981902380739747986) (lf 8389615707)) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 53332555817045) (lf 3244337)) (node (lf 53328528744465) (lf 1581121) (lf 495453140528414758) (lf 128653061865496))) (node (node (node (lf 86321394720907) (lf 133052584837166) (lf 86321394720907) (lf 86321394720907)) (lf 102816082649227) (lf 15906480269) (lf 132506990739664)) (node (node (lf 99516339658901) (lf 16241279054) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 16443416725) (lf 68727329235005)) (node (lf 1286173) (lf 136901614182553) (lf 123709890928797) (lf 3162467)) (node (lf 123708011454621) (lf 581699) (lf 108807751488355205353373736) (lf 15369207836)))) (node (node (node (node (lf 89070240874630) (lf 126454441230366) (lf 89070240874630) (lf 89070240874630)) (lf 1876137) (lf 126458200129735) (lf 130307900334283)) (node (node (lf 96216999387271) (lf 12482887738) (lf 96216999387271) (lf 96216999387271)) (lf 11879686285) (lf 132506252353741) (lf 134156727763122)) (node (node (lf 963857191877664902) (lf 136354072559706) (lf 963857191877664902) (lf 963857191877664902)) (lf 1089970077883973778) (lf 16711868569) (lf 8657969249)) (node (lf 8117414155484147122316) (lf 35738222026797) (lf 576514084926357536) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 1035923583015338118) (lf 15638012041) (lf 132507057873101)) (node (node (lf 97317584773261) (lf 123158187999296) (lf 97317584773261) (lf 97317584773261)) (lf 11879702699) (lf 102158438020455122562727954) (lf 2039929)) (node (node (lf 6789122479188201341064) (lf 16242221170) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16443220149) (lf 4501428942933745877018) (lf 3178789)) (node (lf 35736342749209) (lf 103916399599773) (lf 1089999767986790562) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 102266258800686) (lf 13624254603) (lf 13624254603)) (lf 8560118009301034123400) (lf 7315529805) (lf 7449731119)) (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 6241820755) (lf 8255332411)) (node (node (lf 120407060603019) (lf 16107143280) (lf 120407060603019) (lf 120407060603019)) (lf 66524279136297) (lf 68725718605853) (lf 3350935)) (node (lf 88521357631641) (lf 35737953509409) (lf 128108608643239) (lf 10201563160))) (node (node (node (lf 112710479126669) (lf 12885426230) (lf 112710479126669) (lf 112710479126669)) (lf 6862972516324592599178) (lf 61028331806791) (lf 132506722107568)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 51682885648406) (lf 4722929499900524331068)) (node (lf 3394471143134332141580) (lf 1531963) (lf 1008927827197264028) (lf 3342697)) (node (lf 123708011454609) (lf 11953940565911115726914) (lf 136904835915977) (lf 133051376877596)))) (node (node (node (node (lf 2617434119) (lf 136350046027806) (lf 2617434119) (lf 2617434119)) (lf 1026919682631073954) (lf 5436416071) (lf 129758144512202)) (node (node (lf 783713206245908614) (lf 12483076154) (lf 783713206245908614) (lf 783713206245908614)) (lf 15906218125) (lf 123709085524113) (lf 68727597867123)) (node (node (lf 252219172996694036) (lf 126458870415456) (lf 252219172996694036) (lf 252219172996694036)) (lf 4094074931) (lf 16711950537) (lf 3187075)) (node (lf 10805829787) (lf 68723570860085) (lf 15101304993) (lf 117657408552976))) (node (node (node (lf 92919001391241) (lf 1876131) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 129207314784459) (lf 1080994218402152620)) (node (node (lf 7674566190327676371080) (lf 128655746220096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 792729753094504590) (lf 133605361361107) (lf 70376865202232)) (node (node (lf 50029859676187) (lf 1876092) (lf 50029859676187) (lf 50029859676187)) (lf 30790016974886) (lf 121510733439131) (lf 3309861)) (node (lf 53330676293663) (lf 851282596235411612) (lf 958565) (lf 105563317338136))) (node (node (node (lf 11476885643) (lf 117659421818926) (lf 11476885643) (lf 11476885643)) (lf 58827831894059) (lf 14832738507) (lf 70926084186161)) (node (node (lf 14161240211) (lf 14362001486) (lf 14161240211) (lf 14161240211)) (lf 91882494582086001678942224) (lf 1745107) (lf 114248065300118170422165562)) (node (lf 120409073901723) (lf 66524816023593) (lf 53332555702301) (lf 3260741)) (node (lf 123705863954585) (lf 576496490189815840) (lf 127558852821158) (lf 10469425180))) (node (node (node (lf 1171471) (lf 14630469686) (lf 1171471) (lf 1171471)) (lf 1417261) (lf 4058644027621966921742) (lf 64329148424243)) (node (node (lf 47830836371475) (lf 128657222615126) (lf 47830836371475) (lf 47830836371475)) (lf 1466419) (lf 14430134423) (lf 1056863)) (node (lf 103914386186389) (lf 67623924949035) (lf 6510338135) (lf 3277173)) (node (lf 417827) (lf 1745101) (lf 132506789159081) (lf 10940039198))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603749406) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1859747) (lf 47834058006599) (lf 1925227)) (node (node (lf 25840603750407) (lf 15704342582) (lf 25840603750407) (lf 25840603750407)) (lf 7315267629) (lf 53331750412365) (lf 549502933931802674)) (node (node (lf 87421443301511) (lf 123159932829786) (lf 87421443301511) (lf 87421443301511)) (lf 92487031319405306755432466) (lf 16711868629) (lf 8658067577)) (node (lf 103914386137229) (lf 12550824107) (lf 6376087583) (lf 3187075))) (node (node (node (lf 11208302727) (lf 12482723875) (lf 11208302727) (lf 11208302727)) (lf 88859811084653856798556166) (lf 1646791) (lf 1941613)) (node (node (lf 79724190736521) (lf 133053390143546) (lf 79724190736521) (lf 79724190736521)) (lf 61026184060943) (lf 1080978823225868432) (lf 112434676557187076642734132)) (node (node (lf 101715094462601) (lf 15033401440) (lf 101715094462601) (lf 101715094462601)) (lf 12416622771) (lf 1008923978503880856) (lf 3350935)) (node (lf 720663361889681550) (lf 68723839311925) (lf 63229100089443) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 16241279011) (lf 5033287691) (lf 5033287691)) (lf 11342766217) (lf 119860459298954) (lf 7584211023)) (node (node (lf 3422724115) (lf 639043) (lf 3422724115) (lf 3422724115)) (lf 35737416622121) (lf 133605092909203) (lf 136905574121656)) (node (node (lf 50031738740763) (lf 15436054630) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558581) (lf 120960977551514) (lf 3162411)) (node (lf 53328528777233) (lf 1532063) (lf 1892455) (lf 123155503644696))) (node (node (node (lf 15944059559947) (lf 126455514972206) (lf 15944059559947) (lf 15944059559947)) (lf 102815948431499) (lf 14027432077) (lf 132507057856721)) (node (node (lf 10182981059645553156114) (lf 15435874382) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607919) (lf 1745045) (lf 70926889558077)) (node (lf 8043618172539944263818) (lf 106115288604825) (lf 123709890977949) (lf 3211601)) (node (lf 123705863938201) (lf 12953526433) (lf 66528037642343) (lf 117658213859356)))) (node (node (node (node (lf 1204363) (lf 123155906297886) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 118210990497927) (lf 4501501009324950700074)) (node (node (lf 87420906365067) (lf 1015862) (lf 87420906365067) (lf 87420906365067)) (lf 11611234445) (lf 62127843434513) (lf 133605898215603)) (node (node (lf 118208171532423) (lf 128657491050586) (lf 118208171532423) (lf 118208171532423)) (lf 133603213598867) (lf 15101255833) (lf 8658034801)) (node (lf 8117288054694580748428) (lf 846779546229620890) (lf 1843297) (lf 86871082516496))) (node (node (node (lf 13355835527) (lf 639011) (lf 13355835527) (lf 13355835527)) (lf 127005338427527) (lf 15638077641) (lf 110016382146554406048989228)) (node (node (lf 114908697059465) (lf 12885540928) (lf 114908697059465) (lf 114908697059465)) (lf 495422350444249102) (lf 63228026200147) (lf 1117027414004498644)) (node (node (lf 10268876937) (lf 16107044965) (lf 10268876937) (lf 10268876937)) (lf 12685090997) (lf 67626206978123) (lf 3277077)) (node (lf 35736342749213) (lf 106115557187757) (lf 133606435250403) (lf 9664692240))) (node (node (node (lf 9597722763) (lf 1015843) (lf 9597722763) (lf 9597722763)) (lf 15637815465) (lf 6241755211) (lf 7449960495)) (node (node (lf 10403094675) (lf 827459) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 1089988771796639890) (lf 8389615675)) (node (node (lf 102814874558611) (lf 15704490090) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 53332555817037) (lf 3162419)) (node (lf 53330676293657) (lf 35738222010417) (lf 495453140528185382) (lf 131951596797976))) (node (node (node (lf 95118293049483) (lf 136351119769646) (lf 95118293049483) (lf 95118293049483)) (lf 129205167055019) (lf 8707854109071898132620) (lf 132506990739632)) (node (node (lf 117108525703317) (lf 16643981390) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 1761367) (lf 4722929499901061333084)) (node (lf 2213753419977885646860) (lf 864792845361676440) (lf 123709890863261) (lf 3342691)) (node (lf 106113677861009) (lf 614467) (lf 136905372803303) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 128653464518686) (lf 1105927) (lf 1105927)) (lf 1482925) (lf 117661167575174) (lf 130307900334251)) (node (node (lf 96217938927759) (lf 117660227125306) (lf 96217938927759) (lf 96217938927759)) (lf 15906250925) (lf 123709085556881) (lf 1099011914909499570)) (node (node (lf 963857191810515078) (lf 14630748250) (lf 963857191810515078) (lf 963857191810515078)) (lf 1089973376418857106) (lf 16711950549) (lf 8657969217)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 4722803383716721328160) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 14630469667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384489) (lf 1663051) (lf 132507057873069)) (node (node (lf 114910844559501) (lf 12885729344) (lf 114910844559501) (lf 114910844559501)) (lf 11879702695) (lf 120410953392339) (lf 70376865300584)) (node (node (lf 1269787) (lf 16643981413) (lf 1269787) (lf 1269787)) (lf 16443154581) (lf 4501428942933745811482) (lf 3195173)) (node (lf 53328528793625) (lf 106115557138589) (lf 827491) (lf 95667712540696))) (node (node (node (lf 10403045515) (lf 105564793733166) (lf 10403045515) (lf 10403045515)) (lf 1400875) (lf 5436448781) (lf 1974385)) (node (node (lf 12013723795) (lf 16241279043) (lf 12013723795) (lf 12013723795)) (lf 35737416572945) (lf 7852433491) (lf 8255266907)) (node (node (lf 120409073885339) (lf 136355683172466) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 68725987057749) (lf 3178821)) (node (lf 88521357631633) (lf 576496490458316848) (lf 128108608413863) (lf 86871887822876))) (node (node (node (lf 112711552966797) (lf 548918) (lf 112711552966797) (lf 112711552966797)) (lf 8633913991695816810658) (lf 61028197556295) (lf 1085497268139327664)) (node (node (lf 30238650343447) (lf 14362124374) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607889) (lf 51682885550102) (lf 4612235521360850026556)) (node (lf 88521223397517) (lf 33539064487979) (lf 995415378645057692) (lf 3244397)) (node (lf 7084274890716363292816) (lf 1679561) (lf 136904835915945) (lf 136349911810076)))) (node (node (node (node (lf 4765048839) (lf 10604216350) (lf 4765048839) (lf 4765048839)) (lf 1368103) (lf 7047028807) (lf 129758144512170)) (node (node (lf 1187857) (lf 15369453626) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 132505178546321) (lf 68727597867093)) (node (node (lf 252219172996694024) (lf 128657893703776) (lf 252219172996694024) (lf 252219172996694024)) (lf 7852171315) (lf 15101141145) (lf 3195139)) (node (lf 10805829775) (lf 33539064438813) (lf 123709890896033) (lf 119856431841296))) (node (node (node (lf 110511187435657) (lf 15436374118) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 120410282221707) (lf 1067481769849749676)) (node (node (lf 7674638247921714299016) (lf 131954281152576) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 120410819158163) (lf 16712114409)) (node (node (lf 50031738724379) (lf 128658296356966) (lf 50031738724379) (lf 50031738724379)) (lf 30790016974870) (lf 120410684874907) (lf 3326245)) (node (lf 18143888220177) (lf 1581243) (lf 1876195) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 119858445107246) (lf 13624369291) (lf 13624369291)) (lf 58827831861259) (lf 15906480331) (lf 4722875450107926216784)) (node (node (lf 14161436819) (lf 14630469710) (lf 14161436819) (lf 14161436819)) (lf 91882494649641645356941328) (lf 14832804051) (lf 68727732084829)) (node (lf 120409073868947) (lf 66524816023577) (lf 68725987057693) (lf 3293509)) (node (lf 123705863954577) (lf 12953559225) (lf 1044962122311188646) (lf 102265050841116))) (node (node (node (lf 25840603766799) (lf 15033172022) (lf 25840603766799) (lf 25840603766799)) (lf 3288703019) (lf 4058707078566841499662) (lf 67627683307571)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 32439284441139) (lf 14430036119) (lf 1007727)) (node (lf 103914386186381) (lf 549472143847866410) (lf 6510338127) (lf 3309941)) (node (lf 811043) (lf 1876173) (lf 9150666052579048063176) (lf 95668115193886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215a318c5bb0c61 0x1e5a4aec2d105b6 0x25764ae8791059e 0x122c323857f08f1) (w 0x191432388e692bf 0x258e216840292c3 0x25964a0864910cd 0x2594322865310d5)) (q (w 0x259e03f82ac92cb 0x17424b4c2cd07b9 0x179c492496b844a 0xe5c1ed496d923a) (w 0x25c616d83dc92df 0x176a4b9c3510d71 0x144c20149758b5e 0x25e61af83dc92ef))) (q (q (w 0x6f44bdc5810b31 0x25fe36d870492fb 0x18124c0c3510679 0x116c4b149838492) (w 0x26160e8859892c7 0x16624c3c2250555 0xb3c1ee4989890a 0x26361cb87f29317)) (q (w 0x263e3ff826f1005 0x22624c8c5e50d6d 0xab24c9c6d70db2 0x6e43d0499584ba) (w 0xc3c00a4997837a 0x1e1c3a74999840a 0x82418287350e9f 0x266e1cc83d6860b)))) (q (q (q (w 0xaaa4cec3310d65 0x179c2e7499f859e 0x268e2f386bc9343 0xf624d2c3270621) (w 0x1c2c0de89a78732 0x7940f388b49353 0x26b626e89629357 0x26be2a385450b46)) (q (w 0x26c61e183c10ffd 0x524d9c1e7101d 0x16042cb49b5906a 0x26e62c1880c936f) (w 0x26ee44c86cd1155 0x7944d5870b1189 0x26f638689269357 0x26ae0f389ab0e32))) (q (q (w 0x5241cc8390029 0x20b400a49bf90a2 0x20ee41d80149383 0x1d82414c8290029) (w 0x270e39f83f50e4e 0x23ca4bbc50912ed 0x23d24e2c5850b12 0x5924e3c57f0b12)) (q (w 0x23720b2c167001e 0x202a0b3c8090b16 0x59e0b3858d0b12 0x20f6201883d0029) (w 0x27260ac815b0029 0xd0a4e5c2fd0701 0x209400a49cd8606 0x21ec1a88902904b))))) (q (q (q (q (w 0xd4449249cf9162 0x1bca4e8c87f116a 0x1c843a849d38d92 0x872390c73b060e) (w 0xfd241ac8f9106a 0x214410e49d58eae 0x191c4044851927a 0x191c45749d79032)) (q (w 0x1cfa4edc8bf13b3 0x1a4a393c2090e4e 0x21ca39fc5bf0b8a 0x15f444b49dd878e) (w 0x9bc31149df9136 0x278e02e801493c3 0x165a4f2c5af0c3d 0x1c1c40f49e78afa))) (q (q (w 0x1c3438388c293d3 0x251c2f7895493d7 0x27be258853493db 0x27c643882e712a9) (w 0x27ce47f85ef11f5 0x27d638587071249 0x27de43385ef10d5 0x1f3a4fcc71310ad)) (q (w 0x3ca4fdc7d50e12 0x3ce19984eb0312 0x21724fec48110b5 0x243a4ffc7ff0b16) (w 0x264e4c988a30db6 0x1ffa500c4f710b9 0x202a501c85b0b1a 0x161c47949b99372)))) (q (q (q (w 0x20224dcc9b90b16 0x205a502c8150ca2 0x1fe2503c8090c9a 0x1c12504c399072e) (w 0xeb44384a0b8d92 0xeb44a74a0d8fb6 0x19544574a0f8fe2 0x23ba509c8571423)) (q (w 0x5250ac81d0b1a 0x194447d4a179042 0x20c400a4a1991ba 0x286e2b5818e9063) (w 0x28762df85c50d21 0x19d250fc63b0cd9 0x180a510c2430492 0x288e339866f085e))) (q (q (w 0x28962e085c50d8d 0x289e21684310ce9 0x28a64a4864f10d5 0x28a4324864310d1) (w 0x17c31185b49453 0x28b6327891e9457 0x15544834a2f90c2 0x188a518c7eb124e)) (q (w 0x1902519c28d0536 0x1aea51ac5c308ca 0xeb41ec4a378d3a 0xe8c12e83829473) (w 0x84410b83729477 0x28fe37e8968947b 0x2906112807f0561 0x2ea521c3030701)))))) (q (q (q (q (q (w 0x183a522c05300b2 0x189c3374a478c52 0x84410b83709493 0x21f4112890c9497) (w 0x293e0e88a3e949b 0x2946087810d0029 0x1bd2529c5c30c7d 0x9741584a558746)) (q (w 0x16144834a578e06 0x1e1c38d4a5991c2 0x824003873514b7 0x297e34e881c94bb) (w 0xcfa530c0f70681 0x13c6380868709e2 0xaba531c2bf0ce5 0xd4445e4a65857e))) (q (q (w 0x297c40f4a67929a 0x1c0c16682ac94bf 0x1c7438d800694d3 0x1c761ab86ba8e37) (w 0x1bc2535c6290de9 0x1a743434a6d8d36 0x29be181837e8d0f 0xd02538c1591075)) (q (w 0xafc1ed4a73869e 0x29de37e89a694eb 0xf7253cc2fd067d 0xd443e94a7b857e) (w 0x8041194a7d869e 0x22a412e886e8467 0x214c1a8885694ff 0x248c2bf88ec9503)))) (q (q (q (w 0x21fc2bf88789507 0x24942bf88ee950b 0x23c42bf8926950f 0x2a2e0ae85449513) (w 0x29642bd857f11bd 0x2a36112834094b3 0x16ca547c2250561 0x18922d9c2070b7e)) (q (w 0x1892548c05d00be 0x13c2549c05900b6 0x15f446e44f18d3a 0xd441ee4a9591c2) (w 0x2a661a88a4e952f 0x202223ec48f08f9 0x203a54dc57f0b02 0x2a6e54d88e10b1a))) (q (q (w 0x1bf454ec39707b1 0x2a86181833c953f 0x1a22551c3511009 0x271c54a4aa58606) (w 0x57c2628548938f 0x2a9e11282ae952b 0xd5c554c0f7067d 0x2ab6181833e9557)) (q (w 0x1512557c22514ad 0x1c0c2e84ab182be 0x20ec2bf88309567 0x2ade17880ba956b) (w 0x28fa55cc5f10cd9 0x15fc4734abb86a2 0x1e1c3b44abd923a 0x1aea55fc7570ed3))))) (q (q (q (q (w 0x1e1c3b14ac18d36 0x2b0e34e88f08ec7 0x1af2562c159137d 0x10cc0624ac78bca) (w 0x2b2e37e89709593 0x2b3643582cd0f51 0x2b32567c2a1059e 0x16244574acd92ba)) (q (w 0x109c2014ad19162 0x2b562b1856515a7 0x100a56bc3571185 0x13742014ad98a0a) (w 0x2b76261854895b7 0x151a56fc6290cc5 0x15942014ae18aca 0x2b962b2854095c7))) (q (q (w 0x8d2573c3a30fc1 0xd42814ae98792 0x138c2014aeb8062 0x2bbe231842d15db) (w 0x201457589c90a91 0x22bc2c685851166 0x2b42578cad1105a 0x142c2014af38a0a)) (q (w 0x574550889095eb 0x100c1ab85650a8e 0x143428587bd1186 0x21d410f88b90a1e) (w 0x23042c6880515e6 0x22bc2c288b30986 0x22ba578cad115e2 0x2bde45a8af38afe)))) (q (q (q (w 0x16742a24af195e2 0x270421f840295f3 0x103457c84c5096e 0x22e40d383c9046a) (w 0x8d641680351392 0x103420185630a89 0x1404528843f15d2 0x22d445989c9046a)) (q (w 0x16342bf8585100a 0x2b4441688b9115e 0x106211ac03515e2 0x2bee01a8ae9884e) (w 0x77c45f847d0f2d 0x117422f85a30cda 0x175c28289630806 0x201445a8afb081a))) (q (q (w 0x1f4457858d0afe 0x22e43818405046a 0x8d6578843715a2 0x11f6402858d115d) (w 0x2b442628503021a 0x16144574235846a 0x8d457dc8b30baf 0x142c45a4235802a)) (q (w 0x8d6416823495fb 0x22bc568857f15f9 0x22cc21f8ad895fb 0x2bf456888b90b0a) (w 0x2bc411a8af3116a 0x20c52b4235915e 0x1e5c4488857117a 0x77c1e383c9087a))))))) (q (q (q (q (q (q (w 0x14fc28581a70806 0x87c45c8aeb096e 0xc40168af115a2 0x22d42c68805046a) (w 0x22bc2c288b30afe 0x19cc1278602846b 0x6742d14ad98cda 0x10f457d4af1916a)) (q (w 0x2bd62828af495e7 0x15fc2c488b51162 0x2bf657988b9115e 0x2bf457fc05f0891) (w 0x15fc578880495fb 0x116c22e88af0b1a 0x7642d14af195fa 0x2abc2f188ba95fb))) (q (q (w 0x100c57988bd0b6a 0x12dc041850b09f6 0x224442b88750986 0xf1c1e4879715f2) (w 0x22cc45881a703be 0x16142c48805116a 0x20b445c858d0afe 0x1512578caf1046a)) (q (w 0x100a579c40309c6 0x2bc44574af98a3a 0x298e3138a6295e3 0x14ec4b1819f0b45) (w 0x2bc445c850309ba 0x15fc45a858d100a 0x162445885851166 0x11742a2419f915e)))) (q (q (q (w 0x542628af51603 0x22e40cf802f1392 0x2014578805b105a 0x22cc2bf88b50b1a) (w 0x22bc2c488b10b0a 0x2bc631386ee833f 0x22f2581c8b915e9 0x22ec2d98aaf0c4a)) (q (w 0x8442f0808304ea 0x10c129885710ea 0x57401b88910792 0x20140d3815b1392) (w 0x22bc24b858d0f2e 0x67c11a882d0b42 0x6742a3423587ee 0x22bc2c68805033e))) (q (q (w 0x151a11ac2350b46 0x1634402819f0346 0x143c2618235115e 0x2bdc56885031606) (w 0x159457a423595f6 0x161445a88b3155f 0x8d445c88af0afe 0x67c2a0423595a2)) (q (w 0x22c411a88b309f6 0x2b8a581c8af0b12 0x103c5818ae38ac6 0x162440288b11392) (w 0x20b445c88af0b1a 0x2b524e4c8b3046a 0x151c45982351172 0x175c0cf88b31392))))) (q (q (q (q (w 0x8d604182ac833f 0x2aba0cfc19f15ed 0x11f22ebcaf71172 0x11f60cf882d14a2) (w 0x1502416c5d70a89 0x175c23e882d00be 0x11f427e819e88fb 0x11f6193836e833f)) (q (w 0x215a0cfc19f15f5 0x67c56845d78792 0x1ed63da8014833f 0x20b647285851215) (w 0xfd40038a5b0ead 0xbfc1808a5c8eaf 0x23bc2c289149393 0x82e105801494a3))) (q (q (w 0x21e252dc49b0805 0x1f1252ec87d0b0a 0x1a4a568c7c10b0a 0x160c46e4ad58b4a) (w 0x19924e2c9c511be 0x16244724af78bce 0x270c1044afb91f2 0x2c0e21685a29387)) (q (w 0x2c16474858911f9 0x2c1e3ce85890f35 0x2c2642d858910b9 0x2c2e47f858911d5) (w 0xf72586c2250685 0x160c42f4b0f8dfa 0x16fc2d84b1190ba 0x23a42bf891e8b63)))) (q (q (q (w 0x216c2bf88609627 0x1c2c38c88c4962b 0x2c662138416962f 0x15ce2b983fd0ae9) (w 0x1a422bac4910b31 0x12f42a28b1b89d2 0x219c204885a963b 0x159c2a24b1f8b5e)) (q (w 0x1c0437c85949643 0x2c9621385029647 0x2c9e429807f0f25 0x19ec390c7210411) (w 0x1c0427a4b29863e 0x2cb62a585949657 0xe02580cb010a91 0x125c2d14b2f8732))) (q (q (w 0x1c2c3824b3183ea 0x2cd62d786909667 0x150259bc13b0705 0x28e257fc54515fe) (w 0x1c4c1ec4a398e1a 0x18fe234863e9673 0x19ba59dc7170e09 0x122c23f4b3d85e6)) (q (w 0x18a43064b3f8c8e 0x1025a0c6cb0c86 0x19d2215c0290856 0x51c29b4b438bde) (w 0x12cc2558756968b 0x147c28c84028957 0xafc2f286748967 0x1d5e1af83dd0d7a)))))) (q (q (q (q (q (w 0x296a57cc51715f1 0x4f429b4a5b892a 0x18fa5a3c6d70872 0x2d2633a866d052e) (w 0x13da5a5c48d0b31 0x6b43d84b4d81f2 0x8c0204b4f8f16 0x14da5a8c0c50182)) (q (w 0x1c125a9c6cd0aa2 0xd7c35e4b558caa 0x130c42f4b578f6e 0x2d6636486cd10da) (w 0x1bba5adc48b0cbd 0x13da5aec5510d9a 0x11fa5afc7b701f6 0x1c1c4384b61891a))) (q (q (w 0x2d9608084f696c7 0x1c145b3c6cd10e1 0x2dae2f985dc96d3 0x16525b6c4890b31) (w 0x17942e54b6f8aa2 0xe440ca87da96e3 0x2dce37786f10aaa 0x16525bac40909ed)) (q (w 0x1ffc0d88b778abe 0x19443824b798fb6 0x21c25bec86716f7 0x1d841fa4b7f8aa2) (w 0x2e0636787048ec3 0x214a5c1c03b0269 0x8b45b54b8596ca 0x17725c3c21d0c82)))) (q (q (q (w 0x25945b44b89806a 0x2e362d285ca9717 0x2e2a5c7c9b110ad 0x12142cb4b8b8af6) (w 0x2e4e36687049723 0x21525cac5510b21 0x16625cbc8570732 0xd5c35e4b998376)) (q (w 0x2e762c287049737 0x26625cfc51710c1 0x3c13a4ba184e6 0x2dec42d4ba38622) (w 0x2dce3668b72974b 0x18545d3c4e50d21 0xe8c09f83809753 0x21842bd8b929757))) (q (q (w 0x2eb61fe886515ea 0x1c125d7c1cf0b29 0x2eb442f86cd1622 0x51c5974bad90be) (w 0x26c41e38b969763 0x194442d4b978ffe 0x21c44338bad1767 0xe245c08854975b)) (q (w 0x2eb42718540976b 0x4045004ba99752 0x2ede1c68274975b 0x2ea45d3c5af174d) (w 0x2ee657c88609753 0x21bc438870b173d 0x1c125cfcba916c6 0x25944358ba98e12))))) (q (q (q (q (w 0x198a5dec6cd1777 0x2ef44384bbf8916 0x18d442d8585177b 0x2f065cf88650806) (w 0x217a5dbc05d176d 0x11a422f8bc10a82 0x2f064328b9f0806 0x177401a8ba11745)) (q (w 0x87435985f70bb6 0x1a4434c8625065a 0x117c31c8bc10b5e 0x21944108b9f0806) (w 0x2e8e0a38534973f 0x2ef6430857b1779 0x13ca5adc71516b5 0x2f0e42d8bc18812))) (q (q (w 0x2ef45e2c63515b5 0x2eea5decb9f10ca 0x100c31a88710afa 0x130c42e8865097a) (w 0x21845cf8bbd10be 0x157c0d885969777 0x5740ab87ff0fb6 0x122c5dd86cf10aa)) (q (w 0x130c42e857d10b6 0x117c2a3863510d6 0x100c438870b08d2 0x2e7c5de885f097a) (w 0x2f025ddc86110ca 0x12a45dec85b1612 0x2e7c5dd850d10ba 0x18d457c4bbb90ce)))) (q (q (q (w 0x2f265cd8852978f 0x216a5e5c1f10f6d 0x2d645cec85f173a 0x197a5acc9650986) (w 0x2ef442e4bcd891e 0x12a44388b59177b 0x2eec4378b63173e 0x2e7c4328bc510ce)) (q (w 0x1d7c3b5877e96b3 0x16425ddc3f50d4a 0x10dc3124bcf8916 0xff432085330522) (w 0x100c31c821c97a3 0x18925e9c4e10d56 0x117c31c800f04ea 0x151a5eac403099a))) (q (q (w 0x2d7442f84c913c6 0x11a42ee8625045a 0x100c43885f708be 0x208434d84e117a6) (w 0x16bc5cf862710ca 0x13ec2ed49e396b2 0x191c245865f0bca 0x37c31384cd10b6)) (q (w 0x2d642d789e30d26 0x1b342a88bd1173e 0x12a4432852d0af6 0x21ac5ac85af173e) (w 0x18945db85468cbf 0x100c22f84690c72 0x217c5aec5af097a 0x16bc4f1865f0d26)))))))) (q (q (q (q (q (q (q (w 0x21945cf887116b2 0x10145d6465f9042 0xf1c2ed88530ffe 0x13845e98bd50bee) (w 0x14b45ac85af1042 0x2e7c286885d0b06 0x137426649e390ca 0x14b44f1869301be)) (q (w 0x21842868b590b5e 0x9d232fcb9f0cbe 0x18942a3805d0716 0x100c22f84690c72) (w 0x208432f885f097a 0x2d642d78b9f10ca 0x1d6e3ad83f48cbf 0x278e2ee8035082d))) (q (q (w 0x8443028bad8bb6 0x176c4c185e2976f 0x1a4c34d8b729307 0x37406f80d310e2) (w 0x100c266846908da 0x16bc5cf862710ca 0x2e7a5b9c52d16b2 0x260c5b98bd189f6)) (q (w 0x197c5ac88650b5e 0xff45db864096e7 0x16bc4c18bd116e6 0x2dce32f8b5910ca) (w 0x84c00a86051711 0x18942a386b300ba 0x2d7422f84690d26 0x217c25e84c90806)))) (q (q (q (w 0x208432f898316e6 0x2d642d78b9f10ca 0x197e5cf8865178a 0x1c2c4358bc710c1) (w 0x2d8c43788710e12 0x1eda32fc8650cbe 0x214c540835703e6 0x2d762bd8b9496b3)) (q (w 0x165a5b9c9651725 0x2c545e74b898aa2 0x10f42a0854b10b6 0x100c2c78b8b10be) (w 0x21825c5c86b10ca 0xe125c5cb8b0a1a 0x16425cfc855028e 0x1c244384bb78a96))) (q (q (w 0x21742be8b72978b 0x1ffc0d889e697a3 0x1c14367885502ba 0x15ac3ed885b0916) (w 0x2c0421e85410a96 0x100c2be8bd110be 0x21744b2886b10ca 0x2e2c5848b7297a3)) (q (w 0x2b925b9c86b178a 0x2dcc42f8ae5887a 0x21942018bd110c2 0x21c44358bc51716) (w 0x1d7e3af83f496e7 0x2e2e245870f0b21 0x217c5e8c43d0a81 0x2c545c5854b0aa2))))) (q (q (q (q (w 0x2194201886110b6 0x2e2e5b9886f10d6 0x1a4434c832d0d65 0x179c3878bc897a7) (w 0x1edc433886b10de 0x2e2e5b98b8b0a1e 0x259442d84090b95 0x219c435886f0bce)) (q (w 0x21945b98bd30b4a 0xf625b9cb8b10ba 0x1ada5c5c35f0382 0x21c25eac5e70e1e) (w 0x6dc2ca4b7396e6 0x6dc0e78b8e97af 0x19443668b32971f 0x2f6642d858510ce))) (q (q (w 0xe1c220828b04e9 0x2e3434c861d0c3e 0x1794286885d0812 0x218424a866d0ce6) (w 0x208442d865117b2 0x219420188670cbe 0x15ec5d24b8d96e6 0x21bc38386cd10c2)) (q (w 0x2b625eccb8d10ce 0x2e345ec8bdb892a 0x2dcc43284030cbe 0xa2c3394b8d90e2) (w 0xe2c02e846304ea 0x19b25eccb010a82 0x2042404b7196e2 0x188c4108bd897bb)))) (q (q (q (w 0x2afc1fa4821887a 0x2e34410885e957f 0x197c432840316e6 0x215c17b87909043) (w 0x2e925b9c1bd0376 0x14b458888670d9a 0x2e3643088710e16 0x2e325d2c101067d)) (q (w 0xff4432850715f2 0x5842a44b8d9042 0x2ed65da854497b3 0x1c2c5dc4bdf89c6) (w 0x216c3288b0917be 0xff443388650a0e 0x1a545c6885f10e2 0x2d125c6c8210d52))) (q (q (w 0x4fc29b4b458db6 0x13944104bb98db6 0x95c1c38b9e97bf 0x2ed442f4b9f85fa) (w 0x21545cb837e976b 0xbf412b8387173e 0x19445c94b9f8d9a 0x216c3288bb510ce)) (q (w 0x219c41084e310e2 0x2c225dacbdf0d2a 0x2a7a5efcb150a0a 0x2f7c5da4be18382) (w 0x95c1bf48219042 0x18740308446976b 0x4044294bdf8c3e 0x21bc5b1882097c7)))))) (q (q (q (q (q (w 0x138c2d14821971a 0x143435f8bac971b 0x2e9e5d3882097cb 0x10f442f8b9f10e1) (w 0x18744328ba70806 0x20844f285af0d32 0x17bc33648218cbe 0x2e9e3858870973f)) (q (w 0xd3c1ee4be790c2 0x16c610385b097d3 0x1aba118c2010461 0x171435846af8b8a) (w 0x16d610385b48d63 0x9d218ac2050629 0x80c13b42758406 0x9ee101827a84ef))) (q (q (w 0xc5a13cc20304f1 0x8141894317840a 0xc4610283108627 0x1aca4cec5c51339) (w 0x17042ff46b38b8a 0x18062e086008bff 0x1902302c5c10c09 0x170c31e46418b86)) (q (w 0x180e2e086028c7b 0x2b324d2c2051349 0x7ec1304acd879a 0x17a62dc85e884c3) (w 0x25f2352c5bd0d49 0xfbc21d497d8e32 0x98e0fd82628877 0x17b22f5c5b90bd5)))) (q (q (q (w 0x16f435345ed8b72 0x1a8e2de86a28d4f 0x18ca183c1fd060d 0x16ec31746338b76) (w 0x12d61f884b48c5f 0x89a114c1f90451 0x7fc2d5422783f2 0x16a60ff85a88b57)) (q (w 0x1c722d6c1ff0b59 0x15ec5a94beb8e22 0x15d638a857496a7 0x28ea182c1fd0609) (w 0x16f45944a3b8d9e 0x28ae1038a2a9653 0x14ca5f6c57d09ed 0x1c642ca4bef8d9a))) (q (q (w 0x2fce3678b2e97e3 0x2d2a5fac57f0b31 0x15ec5b74bf78b1a 0x2fe62c08b4c96df) (w 0x14d2255c3f10955 0x16345ee4bfb8af6 0x2ff63868a0a97bb 0x27f25ffc7111345)) (q (w 0x27fc50049fd9406 0x2e1e0068b869403 0x1a391c723000d 0x1c7c00347258e4a) (w 0x1c7e39a8208800f 0x82239ac7370411 0x1cec10447378e72 0x82639e82088e73))))) (q (q (q (q (w 0xfd239dc75907e9 0x1e1436e43f58eba 0x1cf63c3876c8dbb 0x1d1a3a0c7870e81) (w 0x1e1c36e47478f0e 0x1e3c480068dbb 0x1cea39ac7890e69 0x1e0c39b473b8f12)) (q (w 0x1d663c1875a8e6f 0xfd239cc77b0e71 0x1dac39843f58ef6 0x1c8e3b587228e63) (w 0x1d123adc76b0ebd 0x1d5439247458eaa 0x80610080148e4b 0x52107c20f0029))) (q (q (w 0x80c00a4207840e 0x81610280148407 0x52106c20d0029 0x20fc00a47558ffa) (w 0x1d7e42480148ebb 0x523b5c8450029 0x213400a476d8fb2 0x5642080148ef7)) (q (w 0x872006c00d0439 0x4c10e40118022 0x8761f985aa8027 0x16b22d4c3f30b51) (w 0x16dc10e45ab87e6 0x16a62db85a8843b 0x16d22d5c5b70b55 0x1c344cd45ad8b7e)))) (q (q (q (w 0x16de2bf8b3e8b6b 0x2d123c1c1fd1651 0x19244cf47858b0e 0x1e2602e8a2a8f0f) (w 0x2dba3ecc1bb17ed 0x162c5b247fd8e16 0x21062e18b86907f 0x21164328adb1041)) (q (w 0x2084424c4a909e5 0x2c4442e885b0812 0x2f6c435484d90ce 0x21bc3db8bc90bce) (w 0x219c432850d0a1e 0x219a4cdc8450cbe 0x1c3442b499f9766 0x2b62515c87107d2))) (q (q (w 0x21ac24a8b298a1a 0x2194426899b178a 0x2e5a426c8450cbe 0xe0c24087910102) (w 0xa3c2378485092e 0xe2c42a82750d9e 0x151c12b805d026e 0x21c421e86230aca)) (q (w 0x187458f8b0910b6 0x130c21e885d133e 0x2114410865f109a 0x9d410b8310908b) (w 0x2eb2426c0df070e 0x1ae24cdc86f1322 0x13ec2ed85e516b2 0x1a6c5f2886f1336))))))) (q (q (q (q (q (q (w 0x1842d1884d0d26 0x279456d845d08b6 0x16bc30e88651042 0x13324cdc8450cbe) (w 0x267e06f82050826 0x19cc43783e913f1 0x2f14349886b17ca 0x11742d1899b109a)) (q (w 0x20844328adb08b6 0x16bc30e89e500c2 0x19d2422c8450cbe 0x294c14b82110c06) (w 0x21142d886909337 0x1374432840309ca 0x8124fcc8650806 0x216a56dc011001a))) (q (q (w 0x2e7258fc85f0b0a 0x21a442f86d70c96 0x1b5c3824b3f908a 0x2cfe59f886696cb) (w 0x14ca5c3c35f1471 0x11a43394b9d8872 0x133406f86929767 0x2d8c437850d1793)) (q (w 0xff42d88b3f0d22 0x2f4a5edc84513f2 0xe641ed4bf790ca 0x300e5b1886e9803) (w 0xe0c29b860b0ded 0x4fc305c3a30dae 0x21a42a5856f0fb6 0x215443886fd0d36)))) (q (q (q (w 0x51c2aa860a8def 0x7840f687ff0fb6 0xefc42a86f70b46 0x1c344358857092a) (w 0x211443488710e12 0x2cfc37e869b13f2 0x1c12305c85f17b6 0x21c458486f78d96)) (q (w 0x192c2d88bf70a1a 0x2cfe1fe886910ce 0x14a25edc10109e9 0x2ef25fbc5a303ba) (w 0x219c59f84a90986 0x2cfe4fc860b108a 0x2f144354bbd9806 0xbcc0064c05892a))) (q (q (w 0x21ac42b867705da 0x21c41028bc50e1a 0x1aac35f843f08be 0x1a4434c854101b6) (w 0x2f0a603c8651602 0x143442e8c070952 0x2cfc37e8bbd180a 0x159442285b110ce)) (q (w 0x2c6a305c9f90c16 0x138434c49f989be 0x10e45a044e18d26 0x2cfe3268b649637) (w 0x2da25b2c64d0e09 0x21a457f885f0c9a 0x2114432840309c6 0x19d414b8a5296d3))))) (q (q (q (q (w 0xd7c1ec4bbd8cda 0x13745b4885a9787 0x2c425b4c8650806 0x2f82603c4bd0972) (w 0x215c3ed88551502 0x15141e1814d078e 0x2c444ff87b710de 0x301c282851915f2)) (q (w 0x219420184e316d2 0x2c461d5872693ff 0x2da64ae8a0d07b5 0x2f0a5f0cb6510d1) (w 0x15545a34c078732 0x1edc4ae89789813 0x125c0f585a292f3 0xeb41ed4c0b8ade))) (q (q (w 0x303e53d8672981b 0x1a52608c64d10b5 0x87c2f04c138952 0x12ae20384aa982b) (w 0x5a260bc35f0d75 0xbf456a4c198016 0x306e2f78b4895ab 0x29d62f78a750ce9)) (q (w 0x26c260ec6cb10e1 0x304437b4be397c6 0x3046422886910e2 0x215260fc3911671) (w 0x1502610c39902ae 0x2cac3824c2388b6 0x104c2814c2581f2 0x280c0ac8a17021e)))) (q (q (q (w 0x130c5808541087e 0x304458f85651612 0x300a4ffc60b13fe 0x27fc43284030a2e) (w 0x1c1c60d886e9407 0x21945e2887110d6 0x280c602860b108a 0x2f144ff484593fe)) (q (w 0x17bc5158674978b 0x2d8c4378bc510d6 0x280c602860b0b46 0x1c12422c84513fe) (w 0x1b4c4f749ff8da6 0x280e21c8bee93df 0x14d2515c6270ce5 0x3e427a4b63827e))) (q (q (w 0x1c125f7c7ff178b 0x3dc5564c038c8e 0x214c5ac8855180b 0x7cc4d883bf0f6e) (w 0x79c4bc885696b3 0xa44320497983da 0x2fba613c6251823 0x1dca5f7c7b703c2)) (q (w 0x2f044334c298eb6 0x1a7438e88529857 0x1464616c7b710e2 0x30c607d8852985f) (w 0x30ce39a87710bd1 0x21aa5e0c4b11781 0x7cc5f74c359806 0x21a43688b6497df)))))) (q (q (q (q (q (w 0x21946178402986f 0x30be422886d10de 0x11e261cc6290de1 0x270a61dc64d0872) (w 0x285a316c62d0c56 0x2ce24e1c15b02b2 0x30fe1af8c3d8732 0x30bc43285170805)) (q (w 0x4f42aa8534985f 0x310e3698c029883 0x25e60f581a912f1 0x65c0c980cf01e1) (w 0x311e0178502988b 0x21ac4c8c9910cd9 0x11a423189ff0c8e 0x125461a4c498d3a))) (q (q (w 0x216c62486d30b46 0x3126422886d185e 0x264634e86351321 0x217c4388c4910dd) (w 0x215c4be87fe9893 0x14cc23985909897 0x9042f44c4d8e0a 0x313e2588c4c8bd3)) (q (w 0x1de2628c5a50d11 0x1a743774c538e4e 0x274c144862e98ab 0x1ddc31742898dde) (w 0x315e2f885da8c5f 0x16943424c59881a 0x1d64257853298b7 0x122424382890eee)))) (q (q (q (w 0x164434e864d08e6 0x21bc42c886310e2 0x1a12144c9ff1886 0x2dfc14444af8b52) (w 0x1d662d78c588513 0x310e21484250cd9 0x2f4a62ec2f70ce9 0xfe45be8c5f8b5e)) (q (w 0xa2443688650cbe 0x120a630cc4d0952 0x318e20584f70036 0x219a630cc6117c1) (w 0xfdc5ef8b7b0b5e 0x12a4436852d1042 0xa246308be1189a 0x31362d7861c8513))) (q (q (w 0x1adc35e83230d49 0x318620685e08647 0x11e2144cb7f0511 0x1c925bfc453089e) (w 0x120423c80470036 0x13dc06484b488f3 0x17c44ba40c989e6 0x21245e944b58cbe)) (q (w 0x197c25a83f9080a 0x21a42d7885d10ca 0x2afc0644c658c9a 0x208255fc4750912) (w 0x319e4328403097a 0x1324634c411142d 0xfe42f88bd312ea 0x3134030843d18ce))))) (q (q (q (q (w 0x21942d78c6513ca 0x1512632c64d10d2 0x17a435d4c6b829a 0x1cec3b885e98d6e) (w 0x195c42c88630ee3 0x215a636c69d0ab6 0x5343ff81bd17c6 0x12a442e85990a8a)) (q (w 0x101c42e84f309ee 0x21742a58c6d0912 0x157c3ed886f10da 0x1c1442f8c6510e2) (w 0x2dee1448b7b10ce 0x30d45bd855710e1 0x2f8e34e877096f7 0x1d6626187591041))) (q (q (w 0x319631a843d0c39 0x285c2098aeb0bc1 0x15042a2844302a2 0x1e4424c867095d7) (w 0x1ffc13a87d90516 0x151c02e814d02ae 0x100c31a843d0c46 0x1adc2f28aeb096e)) (q (w 0x1a743ed8be30836 0x218c432855f0ab6 0x1d64436854b10b2 0x191c435864d10d2) (w 0x155c42f865110ce 0x2dec144886f10e2 0x31b61db801096f7 0x2f2637c10b0a05)))) (q (q (q (w 0x2dec3824c7188c2 0x2f8c25684f296f7 0x194423a8489090e 0x216443188710b22) (w 0x300c42e870510de 0x19443b84be396f6 0x1dd2639c4870912 0x212462f4c758e4e)) (q (w 0x134e23a8c7309a6 0x121c269869f157d 0x21bc42c886310ca 0x1934434887110ba) (w 0x219c5f1886d1806 0x319a269c2890ca2 0x12d42f88c4d087a 0x134c2c8486392ea))) (q (q (w 0x101442444d396f6 0x134e2698704957f 0x1aec2f28c5d1501 0x121424687910d6e) (w 0x21b42c8869d10d6 0x219c32688690eb2 0x21c442f886b0ca2 0x2dec601870510de)) (q (w 0xf62144c28909a6 0xfe441044d3837a 0x25d23acc86518be 0x2dee410840d0862) (w 0x2b725f1c28d04e9 0x1b244384c7382aa 0x31e6221854698ef 0x31ee1448c7710d9))))))))) (q (q (q (q (q (q (q (q (w 0x189432f827318d1 0x319a63ec5af189a 0x31f421e844318d2 0x1d6436784c910aa) (w 0x1902634c86310e2 0x189432f829107ee 0xc4263ec5af189a 0x1a4406d8c7f865a)) (q (w 0x32062d786990a8a 0x41c0a68093034d 0x7443db87db0f22 0x1ffc0d48b8f0392) (w 0x1664641c9b110ae 0x3204254885317b6 0x151c02e8624990b 0x13246428a170886))) (q (q (w 0x320624585af1902 0x32041df83c71895 0xa24634886b0916 0x31f2625cc7b10ba) (w 0x14ec55f8c4d096a 0x177255fc85d0eb2 0x312a634c5e30852 0x166255fcc7b157e)) (q (w 0x30744344c4b8916 0x21c255fc289157e 0x320642a8c1d8d9e 0x15140ae8b850ffd) (w 0x2afc64088670812 0x9e25c2c28910ba 0x12145fa4c8180c2 0x2a043ff81bd181e)))) (q (q (q (w 0x18541df83c710ae 0xfe4437886517a6 0x152c5e7886b1042 0xfe42bc81570a92) (w 0x1b2c434882107ee 0x21542c78b8518f6 0x2a0614488710d9e 0x2de25c2c3350d65)) (q (w 0x31725bcc15702ba 0x21245404bf58bca 0x217455f88670812 0x2a065b3885e9093) (w 0x2f7a424c2891092 0x2afe2d78c4d08ba 0x130c2a28b7910e1 0xa2463d8c1d10aa))) (q (q (w 0x10c43364b679092 0x55c56e8615085a 0xfdc1fc8bd30af2 0x21c436588691042) (w 0x2de6261858f10ca 0x144c3db835717fd 0x21a44108b7b10ce 0x21bc43886cb10a6)) (q (w 0x31ec5bc886b0986 0xa245b38c1d10aa 0xa261448a811092 0x133a424c0e901c1) (w 0x2b94540c54701ba 0x2d9e1fe8565087a 0x2de6437851f1859 0x30bc43784951321))))) (q (q (q (q (w 0x168a4c8c28910c2 0x109c4ba4b7b94b6 0x111c00784cc97ff 0x2f844c8886c983b) (w 0xa245bc88609323 0x2646438899110da 0x31a42088a210461 0x219a431c5af10c6)) (q (w 0x19b407d84b516ea 0x147c21384310f6e 0x217442988450936 0x2f8414488611322) (w 0x26465b48856896b 0x2da63ed8a0d1715 0x1f6c42b81c51321 0x2da45e549918f22))) (q (q (w 0x8724c8c8571322 0xb641eb4b698e7a 0x1a8434f862d06ba 0x26421aec6f50de6) (w 0x12d461a462d92f2 0x211428f8b5e896b 0x218c433840910a6 0x1b2c434885d0936)) (q (w 0x21b442286cd10be 0x218443884b50d92 0x14ec62f469f8512 0x2d5a350c86518fa) (w 0x1a8443385e70a3e 0x21141fc886f1606 0x1b3442f885710d6 0x1b2443686cb10d2)))) (q (q (q (w 0xa244308871096a 0x1b3c42a83bf0d3e 0x21ba350c871096a 0x21ac14488610c5a) (w 0x219a316c6a10d3e 0x27f425484090eb2 0x1e44040848f17de 0x18b40f081f50ffe)) (q (w 0x21a434f886b0d42 0x1bfc36486cb10da 0xa24430885d096a 0x14145bd44b590e2) (w 0x2d414580788c5b 0x19cc30e878902ee 0x18d42a3846f0c46 0x18b457a8495087a))) (q (q (w 0x218425a8c3510ca 0x21c443686c90512 0x21c443686c917c2 0x159c50689d280f3) (w 0xa2443080790a96 0x21c4436869d10ae 0x18d4607407990de 0x1edc326835f10d2)) (q (w 0x168457a850f1416 0x21c4432862d0352 0x21bc1448861096a 0x21b43648857186a) (w 0x142c62440b590e2 0x218425a81778b3a 0x1e603c80b50512 0x1e405ac50b1089)))))) (q (q (q (q (q (w 0x1e61448861096a 0x1a7e1fb85f11779 0x21b44328b590c59 0x218425a807910de) (w 0x15940bb40798512 0x218425a8c2f00f2 0x218425a850b0512 0x1b2460140798512)) (q (w 0x1e4435887110da 0xa2443084b5016a 0x2d628d840280f3 0x29d20bbc547087a) (w 0xa264d88857172e 0x13cc3ed84a918d5 0x12d620485950abe 0x12d443389890511))) (q (q (w 0xa2643880790ffe 0x218225ac3c710a9 0x5da144cc350512 0x320c3db89c30a46) (w 0x1ffc03c8865171e 0x279a0bbc8610512 0x215c5cb8a75090a 0x30d403c8b7d1362)) (q (w 0x15a429184028513 0x7243db87db0ad6 0x21944d88857171e 0x15ac2b484028d43) (w 0xa2435080788eb3 0x3042144c8710a96 0x1a8630e862508d2 0x5de430828902ed)))) (q (q (q (w 0x10f4144c5110805 0x2bac0a684b70a8e 0x29d242ac5ef10ca 0x1f6c2af88639722) (w 0x9823edc87110aa 0x2df2130c7370e92 0x26c442b8b970fb6 0x1f6e03c88710ffe)) (q (w 0x1f6e3ed8c4b10d5 0x2e3c42ac5150f6d 0x2df23edc0790fb6 0x26c45cb885710c6) (w 0x122c2cb497980f2 0x21c44bc886b1323 0x5dc42e87db0a96 0x73c42a47db90c2))) (q (q (w 0x21743ed89b110ae 0x217c430807902ee 0x1f6e61485ea82ef 0x8c20bbc17717c1) (w 0x21562ee85db006a 0x1ffc0bb86d50969 0x185442a417790da 0x308450644b58a8e)) (q (w 0xbd442b84b507b6 0x1e4415f8b7305ee 0x1214246866d0cea 0x191c43585ef10e2) (w 0x12d6328886700f2 0xd450b84c51631 0x19b24bcc5db0bba 0x110c4bc8615135a))))) (q (q (q (q (w 0x17bc43285450a8e 0x150421e840292f3 0x2c6421384fb0a0e 0x26b62ed85dd006a) (w 0x270e31a84990cd9 0x18543378b730b31 0x137414484ce93cf 0x270c4f3854101ba)) (q (w 0x25e44d687d90f22 0x219c43585ef096a 0x1e443286510c8e 0x17e4201428990c2) (w 0x14442838402896b 0x5dc144870492f3 0x17413a428990be 0x18e630e86250c72))) (q (q (w 0x2eb24d6c5570b21 0x2d24f3c5db084e 0x2dcc2ca40b58a46 0x17bc2a584850cea) (w 0x2df42a5859100f2 0x282e31a866c93fb 0x27f4435848b176d 0x5de0bb828910c2)) (q (w 0x1512144ca810a81 0x5dc5f049fd82a2 0x30da0bbc86d18ee 0x5dc57c850d16ce) (w 0x21b403c886510be 0x283619a86b082ef 0x30ba50bc28b05f1 0x27da53ac3f907fa)))) (q (q (q (w 0x18724fbc6510c8e 0x126462e4a818ba6 0x73c0e688570f22 0x25e428a87b70ffa) (w 0x313c435885d0bde 0x1b4c03c88651806 0x21c40bb855110da 0x5dc3698b7d10c2)) (q (w 0x27dc382479190da 0x21b403c86d315d7 0x296c5054b5782ee 0x29d43698c351417) (w 0x1e43c8886515f2 0x2f845ab817710da 0x5de43681770da6 0x109c4f384fb1041))) (q (q (w 0x218a3c8c9750b5e 0x10b434f4a758732 0x11a422f854096af 0x2d7e231840296b3) (w 0x1e25b9c54b0de9 0x2df2575c6cd15d6 0x2bac5f081770f22 0x1b2c5b24aeb8d9a)) (q (w 0x14444108b6590d2 0x2bac42f80790986 0x31346154b7982ee 0x197c63384a9087a) (w 0x21a232fc85f1042 0x10c44fb865f0dee 0x21740bb8aeb00f2 0x30c43db465f96f2))))))) (q (q (q (q (q (q (w 0x13dc25488210a46 0x1e44433840909e6 0x2de442e817700f2 0x1e64388b650cbe) (w 0x1a420bbc0730175 0x18d4201465f9792 0x1e603c885a8def 0x1d2a3c8c29104e9)) (q (w 0x151a16ec2dd0e6a 0x1b2462a474b8eb2 0x21a601682309043 0x1c9a4fbc69d13a5) (w 0xc1216ac2d505b2 0x11745764aeb8636 0x2de6354869096cb 0x14925bec45f0cd9))) (q (q (w 0x14925c5c3f707fa 0x117c4cd4b8f8862 0x2e4619483109337 0x2b625becb7d1779) (w 0x17cc59e499b9336 0x2ede34e86b6972f 0x27f25e4c4bf0a89 0x137426849fd8992)) (q (w 0x2f8612185e09797 0x2fbe2ed84311305 0xc8a608c2430461 0x25ea191c75b0efe) (w 0x12c427a4c21890a 0x30ae0a481a69853 0x632616c0f91851 0x15941444c31876e)))) (q (q (q (w 0x164a61acaf90a1a 0x2f0442e45938a96 0x21b4383886f0a1a 0x17bc2fc88670c16) (w 0x21bc384886b10b6 0x168a305c0790e0e 0x219457c846907d2 0x1c3442b870710de)) (q (w 0x217c305866d0cea 0x21c4384886b17ce 0x145c52d460b80f2 0x1c1c4378865186f) (w 0x1c244358be70c16 0x19b2305c07910e2 0x31262018be788d2 0x2bfa5d3cba700f1))) (q (q (w 0x31562018c4f89ba 0x102443385ef0bb5 0x1ffc07c8a01080a 0x1edc5bd85ad03c2) (w 0x21142b2885d16ce 0x2be428685210a2e 0x21ac43788570a3a 0x219438487070e1a)) (q (w 0x216c5d3886110e2 0x1ac203cc60b00f2 0x215e363860b89ca 0x1ea432c5a50b99) (w 0x16bc4c1486788c2 0x1acc10b864090e3 0x1c7c3a382629403 0x31765968546974f))))) (q (q (q (q (w 0x319e443864d10f1 0xab2635c1491049 0x15d44444c7784ae 0x31f62af8bf098f7) (w 0x1892641c35f1119 0xeb44474c858b5e 0x32263218ade990f 0x1662635c14b18d5)) (q (w 0xb6c1ed4c8b8afa 0x323e3678872991b 0xf6a535c6cb14d5 0x50c3924c91859e) (w 0xe9c1ec4c938282 0xb1c38f435b86b6 0x15b42014c958582 0x444124c978ade))) (q (q (w 0x1f7264cc8830026 0x2bc2643c56f190e 0x2be4446866d0d3a 0xfdc37f86fb1106) (w 0x194444289751116 0x191c444888f084e 0x10c4216864d110e 0x1644246879295e3)) (q (w 0x1c0c37d8a2705d2 0x2bc443f865510a6 0x2d2a578c6471112 0xba443a8793039e) (w 0x1ee443f8a2705ce 0x1bec44180b50a3a 0x191c44483f70e06 0x1dc25a5c65510a6)))) (q (q (q (w 0x194437d855b0aae 0x305c3dc47718c8e 0x21d43b8887f0a3e 0x1bec440887705ce) (w 0x2bc432a88530836 0x223c5a5888d0d3a 0x25d444586471112 0x1944442864d110e)) (q (w 0x222433a8431084e 0x1dc621684310c8e 0x15d2578c2b70bc1 0xae460845758376) (w 0x30b444542b9805a 0x1dc63b888789697 0x2eda608c00d1931 0x17944458c178df6))) (q (q (w 0x305e2f28c16985b 0x17bc578caf10ce9 0x223c60b8af09933 0x22144298c99111a) (w 0x222c43c86510caa 0x139426e869095e3 0x16bc6328403182f 0x221432888789933)) (q (w 0xacc32a88529937 0x18d433989e510f2 0x16bc2f18c170806 0x1dc44418af11936) (w 0x191c43c4af198ce 0x2002578caf11112 0x1bec3ec8c9b8792 0x125443f84990f26)))))) (q (q (q (q (q (w 0x214c57886471112 0x1bec5ca4c9d8caa 0x2bc444784850e06 0x2cd45a58800972b) (w 0x194444287030792 0x21ec3dc865510a6 0x20025a5caf50966 0xf041e4887512fa)) (q (w 0x121443f865510a6 0xf0443a4af195e2 0x1a7435d835f193f 0x145c259888d0f72) (w 0x3264445888f15e2 0x222432888850df6 0x100c32a88530c8e 0x2bc64418771193a))) (q (q (w 0x100c26e84e51695 0x21fa5a5c8830ee2 0x2bc443e8b4b172a 0x261443a4af1993a) (w 0x2e561668c009697 0x305a5cccb990f25 0x2bc443c4c998b5e 0x30044474af198ce)) (q (w 0x328615a8672993b 0x12cc43d8b4d0f71 0x1014381888315ea 0x2ddc4474ca395e2) (w 0x329e1978134994b 0x1502652c1b11949 0x2be2654c54701ba 0x1e4a655c5171416)))) (q (q (q (w 0x121424c82e71696 0x1bec31a8b9f0cde 0x21fc32a88530e06 0x194444285ef1956) (w 0x193444386471112 0x326a5a5c88310f2 0x25e43dc887b17f2 0x32ac43f8b4b016a)) (q (w 0x2bc420288830bde 0x1944442864d110e 0x195442986471112 0x12344c24b4b90f2) (w 0xb9c17488750f26 0x1c0c37d8675130b 0x195442986471112 0x12144be4bf990f2))) (q (q (w 0x214c5fc8c9f195b 0x214c64d88790caa 0x30b25fcc8790caa 0x22343288885166a) (w 0x223c5fc84dd1696 0x220c3b8840309ca 0x1dc643c864d110e 0x22245fcc6350ce5)) (q (w 0x261432688870c8e 0x195442987030df6 0x19ba616c6471112 0x30b422d89851502) (w 0x214c3b8863515e2 0x221432388890caa 0x21e432688870ca2 0x19ba3b8c6fb0e06))))) (q (q (q (q (w 0x187431185d3056a 0x1e4c0dc8c9c930b 0x222437d82bf05d2 0x21d41e488010c8e) (w 0x214c1e288730782 0x328a540c8790caa 0x2004540867308b6 0x21fc32a88530792)) (q (w 0x21e432388890ee2 0x222432a8853130a 0x221c32888850c8e 0x261657888790c9a) (w 0x21d443981b5187d 0xf241e083c51002 0x18d4259888f0f72 0x22343b8887f130a))) (q (q (w 0x221c44488531696 0x21e432686470caa 0x220c60847719106 0x2a0660584b2930b) (w 0x10aa578c7190e09 0x2d2e05e80c1049a 0x30461dc83b71309 0x33e0c980cf032d)) (q (w 0x314129843516a1 0x31342d78c26985b 0x30fe2188402984f 0x326e2d78c9913ce) (w 0x327618586ab0d25 0x261264fc4390a6d 0x1a92651c36106ce 0x1d4c3bf83070d9e)))) (q (q (q (w 0x11a431146a5863e 0x1dfe37e83d88ea7 0xd3c4e885150f8d 0x32c612e860e995f) (w 0x1992309c5a50c25 0xd5c5304cb385b6 0x29a612e8a68996b 0xf6265bc45b0949)) (q (w 0x32ee37e8cb9869e 0xd3c19f4cbd872e 0x151c26f8b5e997f 0x31fc3484b5f8a92) (w 0xe5c65c4c7f8d32 0x330657485029973 0x248c661c4c30d31 0x1a62662c2fd0606))) (q (q (w 0x331e2618691065a 0x130c66383110d31 0x56c0ac8ab4998f 0x2bca664ca591536) (w 0xb6c6004af39602 0x333610f83429997 0x2a6a667c6fd17d1 0x43441c4cd18792)) (q (w 0x9241184cd3821e 0x1f1266ac5db0bc6 0x70465e4cd7839e 0x25be0e2896e997b) (w 0x2b2a657ccaf10fd 0x56c5384cd98396 0x336e5928af294e3 0x24c047883b098a)))))))) (q (q (q (q (q (q (q (w 0x2a6c0d289c71236 0x32bc2da8a8899bb 0xf1c44d89c7079a 0x33743d082cd1536) (w 0x2a2652c8cd110c2 0x130c66ecaad1505 0xd3c07a83c71136 0x2a144e381090f8e)) (q (w 0x33745424cdf9536 0x337654d83c71136 0x97466e8613198d 0x152421b84431626) (w 0x1f1c55a834f19be 0x3d40878109021a 0x1c043818a89034e 0x271c668886114b2))) (q (q (w 0x2a6c1e3889b150a 0x2a261128ab28c27 0x2a242d28cc50701 0x140c2028413157a) (w 0x271c66888610e02 0x290c5414861950a 0x1fac1cb88610986 0x4dc0a68cc90342)) (q (w 0xf1c542889b0c26 0x271c52c8a9b0e02 0x18943c8861c8343 0x6841e188b48c27) (w 0x68c54d41a19536 0x100c21885e08f23 0x188c31284690b66 0x29f451f48618a8e)))) (q (q (q (w 0x218421e897712f2 0x130c12b825d1626 0x74416682ad096e 0xb4017879b0a06) (w 0x1f452c87030126 0x216c2be88dd11ca 0xf0c0cf8a8519a2 0x2a6c3c883c7112a)) (q (w 0x1f02430c1a10afe 0x2a1e5438a3f8a2a 0x23745278a99069e 0x15fc668885b0afa) (w 0x20c4047879b150a 0x67c4308cdb098a 0x239452c8a9b0786 0x6842be857f11ba))) (q (q (w 0x69654d81a50f22 0xf723c8c3c3033d 0xd445434861939e 0x1f940e48a9f069e) (w 0x6842bf8a85112a 0x29640d3814d078e 0x2a6c0d283c3033e 0x2a1e20285d0949f)) (q (w 0x2af2527ca4f138d 0xd0410f82250bc2 0x2c0427184030862 0x216c47280f50a8a) (w 0x67c1a7810f1992 0x4242bf87c10786 0x334452c81a1150a 0x216e5278a9b138e))))) (q (q (q (q (w 0x16c4274840d0805 0x1514580885b0886 0x130c56e8cc70d2a 0x32fc17e83031506) (w 0xf0c1e3819f112a 0x20c46648a850f82 0x271c084810f11ca 0x296454d8a4f01ea)) (q (w 0x241242dc1a10afe 0x1f0c0e78cbb0732 0x40c0cf89df10f6 0x69c1e183c7021a) (w 0x2a6c0d2885b02b2 0x6860d0857d14b2 0x188a0d2c2d10f29 0x1c7a42dc4370c4e))) (q (q (w 0xb3c5f449df8e8e 0x29662f285cc949f 0x17322e7c2250b9d 0x32bc0cf4a838b4e) (w 0x1bf41ee8a9b0786 0xf0c0cf81a10352 0x32e43f54a899536 0x1e840ed81d70f8e)) (q (w 0x1bf444d8a89059a 0xf1c6688b150352 0x6841e1819f150a 0x32e43f24a899536) (w 0x1e6c0ed81d70f82 0x1f920edc1a9059a 0xd3c1cb87c103aa 0x22540ed83dd07b6)))) (q (q (q (w 0x6a437e8a890afe 0x2a141e38cd1162a 0x2a6c0d083c3033e 0x75604182ae8343) (w 0x76e281802f15d1 0x2a16016802f0bc5 0x2a26281840d15e5 0x2a1a54ccc770c45)) (q (w 0x6844e34a87844a 0x13c618184f08343 0x2472267c4df099d 0xeb459c49c7844a) (w 0x2ace2f785dc9537 0xe7617f839d06fd 0x168a55ac1cb199d 0xb341ed4abd8ade))) (q (q (w 0x2c4e0e28a9e95d3 0x1bda58ac6fd146d 0x32e633986f7944e 0x1b1a65dc3510b69) (w 0xc444d2821b187e 0x92c33a8640987f 0x10c4363836f0422 0x170c05a840312c6)) (q (w 0x32741df861f0c4a 0x1a4406f8c3f070e 0x189261fcc170d26 0x255265fc61f08be) (w 0x331645288bf17e6 0x191c38b848f1965 0x1e74612878a9967 0x1c5c3238cb30f1e)))))) (q (q (q (q (q (w 0x1e6c66588f0984b 0x1c5c0b38c251993 0x333e2478bdc984b 0x22543ca88030c8e) (w 0x191c3848b8099a3 0x309466ec8af118a 0x4dc0d48cc519a2 0x59c2a380bf0b46)) (q (w 0x104c4cf842b0a4e 0x8bc1e485e3080a 0xbf41018275150a 0xc4410b82130952) (w 0x105a215c0df070e 0x241388cd509f6 0x1e7441f8792984b 0x33746648cb30f1e))) (q (q (w 0x6a466289ab19a2 0x269417e842b026a 0x59c01984050656 0xad401480bf0826) (w 0x151c0b18137150a 0x80c11785e3133e 0xc4410b82750792 0x9d41e080df070e)) (q (w 0x11b431a8601184a 0xfdc234846508be 0xe1c18882170426 0x10ae2f280df197e) (w 0xaec33985e30c01 0x197c13a84fb056a 0x187421e844108b6 0x84c10b86c70856)))) (q (q (q (w 0x32fc1c38311134a 0x1a4406f8c3f07ee 0x1e3a215cc170d26 0x1e6a4d5c0830116) (w 0x30964d5880900fe 0x30fe47887fd11bd 0x21fa662c48f0cc9 0x1c5462549c7938e)) (q (w 0x33261d68c909897 0xb3c1574cd18e12 0x337e03a80c499bb 0x22d440281bb0f2d) (w 0x2b8621e8ae099c3 0x1fca5adc64716b5 0x338e45288190276 0x2552672c6370c3d))) (q (q (w 0x22c4024ce78e2e 0x343af4ce9915e 0x20a2675c9350022 0x4c44f8011001a) (w 0x14f426f84d099db 0x34008875499df 0x33c640980131026 0x2702679c73d0b55)) (q (w 0x22e400680110026 0x1a4c270899c99eb 0x294e2328a5299ef 0x165a67cc66f0cea) (w 0x31a420b4cfb891a 0x33fe2d785e299fb 0x340645d84091161 0x1332681c5af0bb9))))) (q (q (q (q (w 0x154c3fc4d0589be 0x18dc51145538aa2 0x10c43014d078432 0x342e52d86749a13) (w 0x1122686c4c71981 0x245a224c5491602 0x154e2a987e90abe 0x1eaa561cac311d9)) (q (w 0x21e2687c7af0d3a 0x16942f14d118812 0x304e34d8c129a27 0x15da68ac0fb17d9) (w 0x28c268bc3f707f2 0x345c58145538aa6 0x34662d2860e9463 0x100a68dc629102d))) (q (q (w 0x128a68ec497093a 0x347e232842f0cce 0x188a690c29119e1 0x9946724d238c6e) (w 0x349e0aa85469a4b 0x19243324d298886 0x34b61fe84a49a57 0x207c3668ae31019)) (q (w 0x10945104d2f9026 0x34c62fe85dd0bb6 0x1a7e1fc8a5b0d3d 0x34ce122824307d5) (w 0x19ba69ac71907b9 0x16144ff4d378bde 0x34ee02f81629a73 0x20125b1c6db16c5)))) (q (q (q (w 0x12c43444d3d877e 0x350638c8be89a7f 0x100a6a1c3690d8d 0x55c2a24d45893e) (w 0x35262d7842a9a8f 0x2ffa6a5c5511019 0x204c5e94bff8862 0x184a6a6c5af1932)) (q (w 0x353e1158311001e 0x1a643558ba119e2 0x17726a8c5af0d22 0xe440ca4d538bee) (w 0x353c2ee4d558fae 0xa445d08cf10be6 0x16bc6268625184e 0x355e30288549a9f))) (q (q (w 0x2f4a6a6c0df1a99 0x267e22383fd133e 0x35662d780611026 0x12f434886ad0621) (w 0x10446ac843d0806 0x16bc4098d4d0eaa 0x2c742014d4d80c2 0x267c2d78813087a)) (q (w 0x35344cc838d0822 0xe3603085af1026 0x267e20b800b0999 0x353620984c70ea9) (w 0x3566201843d133d 0x10445ef84c90ea9 0x13846a68d5907ee 0x1864030838d0d32))))))) (q (q (q (q (q (q (w 0x1d521c6c5af1026 0x30746adc4c90886 0x10342088bd3183b 0xe3465f881307f2) (w 0x2a2420b44118b5e 0x2a2600580db01ae 0x2eb41088ce50c09 0x2a243aa84131082)) (q (w 0x110c25e86910d5a 0x104420184e10c3e 0x16bc409838d197e 0x1bc42aa8d549513) (w 0x13b438386cd0dde 0x12e4348881f0d36 0x2402a805f082e 0x27e4544880d088e))) (q (q (w 0x32fc31384110806 0x16bc409838d0c3e 0x1ab46a7438d903a 0xff427084b90d22) (w 0x84c6ab44118b5e 0x1acc188869289db 0x1044201863509da 0x3c1388273082e)) (q (w 0x189462688130012 0x2f4a276c5af071a 0x204c2098d4d0822 0x2f4a208c38d0b5e) (w 0x104464c85af133e 0x2102276c81309da 0xff425e86910d5a 0x2fc5e6878e9083)))) (q (q (q (w 0x275c302870f049e 0x319423684651032 0x2a1401488410806 0x204c5d684170bca) (w 0xa44313881d1012 0x16bc1c68625189a 0x174208402989da 0x1894276802915ba)) (q (w 0x2062014c5af071a 0x26ac240848f0cea 0xe3632a80bf0f1e 0x3482014c4270051) (w 0x2eb465f8c4d0bee 0x353421384031ab2 0x1aac35485af1026 0xd46a844118052))) (q (q (w 0xa4467885f70bba 0x11b601485af189a 0xd41158ba104e9 0x16bc67885f70bba) (w 0x257c40740358052 0x202420284170a1a 0x13b4005831089db 0x2e7c40c803504d2)) (q (w 0x11b421b845b08be 0x1aa44098403197e 0x16bc34c80290d56 0xc4201ac411084e) (w 0xd4215441181be 0x2b4a01ac0290b5e 0x1aac1888ba1197e 0x242d788130d52))))) (q (q (q (q (w 0x10ac0148035001e 0xe32236c0290b5e 0x28d43ff8243048e 0xa44138805319e2) (w 0x103460e42479012 0x204c3128cbf0806 0x138434c80350012 0x6821c6c5af08da)) (q (w 0x309c12383f717ca 0x1846268a93080a 0x9ac67885f70bba 0x1a4c3558035071a) (w 0x1bdc2d7802908da 0x33c42fb85dd0486 0xe34030826b189a 0x11b434984e10d56))) (q (q (w 0x16bc4098029006a 0x18d42f884028053 0x18141fb8c26806b 0x9c466a4247806a) (w 0x9ae01485af0012 0x9d406f822f0ea9 0x1aac64e86910d26 0x1d541178274871b)) (q (w 0x1a4434980df0616 0x10343568246881b 0xa4430c8cf1071a 0x16bc2f182491026) (w 0x91e135802912ea 0x9d41df89731009 0x1c1c34d89750bca 0x1034400881d103e)))) (q (q (q (w 0x178c1358217071a 0x642236c5af0052 0x152c2a887d71366 0x1b3c29c8533027e) (w 0x20344dc871d0f66 0x1d546ad84c701ba 0x11b4150822f131e 0x207c25487071002)) (q (w 0x1ab419a833717a6 0xe34206881d0d36 0x16bc2f18813042e 0x313421b826b0052) (w 0x2c66a4247848e 0x138435f86b284d7 0x33c413484110d26 0x16bc2f18249048e))) (q (q (w 0xc421c6c02912ea 0xe3434c426b84d6 0x33c4132826904d6 0x16bc2f18249048e) (w 0xc42123c02912ea 0x1982135c217078a 0x2a1405f878f05a2 0x9ac3ff864919aa)) (q (w 0x10bc21a86b30d26 0x9242f2860507f2 0x189c01489750bc6 0x85c40f88190e12) (w 0x32fc320829d052e 0x9ae2d782470c3e 0x17d420186a90855 0x91c65f802912ea)))))) (q (q (q (q (w 0x9ae13588130b5e 0x204c1358c990069 0x91c30f802912ea 0xc34270426b8b5e) (w 0x204c672803519e2 0xa44ba85e30492 0x9ac2d782470c3e 0xfe43548870853b)) (q (w 0x2f4c2fa8402871b 0x204c06f8691071a 0x91c65f802912ea 0x9ae14e826b0b5e) (w 0x138420185f51401 0x32fc14e826b0d26 0xa44ba82470c3e 0x207a014c8130b5e))) (q (q (w 0x256a123c8030d9e 0x9ae4fa89270e22 0xa7658b89bd1169 0x253a1c6c1cf1a81) (w 0x10fc2a1440d8872 0xedc67844118aca 0xfdc25944358772 0x13b62508c2488db)) (q (w 0x1bda3ffc0291035 0x1bde67c86c709ca 0xab2420c5fb19f1 0x15443b1843b0096) (w 0xfbc4d6859113aa 0x34ac33185b90c56 0x11fc24084070e2a 0x1f6a2c8c48b0afe)))) (q (q (w 0x18ae2dc83ed080e 0x265c3c781d1101d 0x192456f85908ec7 0x21e4045888f0916) (w 0xafc17b88890e2a 0xf0c40083c110a6 0x65c03280a48b23 0x21e2032c1bb0b26)) (q (w 0x21fc0d08065091a 0xbb44c240658a42 0x3b463d859385e6 0x2c9c3c981bb00ca) (w 0xf041f482bf0b22 0x21ec1e1880107c2 0x148443f81a10a2a 0xcb))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(20,1094503917570736158),(26,72846525446946367144231124),(50,9187347840752755613750),(60,11677712430),(90,136904500150425),(100,102158438038472819875676230),(103,8117414157133615882380),(121,121508719665298),(178,981886983952629915),(179,14362591327),(187,53199119357155448965939336),(207,12885680192),(208,1835103),(210,6862837375892594237487),(234,4058639506978097119249),(237,1035946125889290383),(256,91819019944070),(257,94018043199622),(258,98416089710726),(259,124804368777350),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(270,194621209362531),(275,10847144907794660253702),(276,10847144912192706764806),(280,95668787273862),(281,126455515512999),(282,4058639506978097152017),(291,102265185591326),(304,2150183021712667094620374800023562),(305,10994736881380184383498),(309,16644833409),(314,837765199746654346),(315,1053944579064430763),(316,1053937981860438154),(317,1053944578930204810),(324,8929215044004330766538),(334,15033958529),(348,11879637135),(362,123616834470152191827386402),(366,2271877479334687806636249575604240),(386,282280554095039643588122443794),(387,11289920815357093109778),(392,102266662445202),(393,133053390684339),(394,133052988022930),(395,133053390676114),(401,21270163250965454503887699359625183298),(429,4722929499347882516512),(430,1427417854162601737376701989169079187713523746),(454,436884901674221593),(462,4612235490021211545642),(506,14794739153262386675778),(518,1053910488633172043),(520,8302021236950171861131),(533,1121530463943221474),(538,7121294485151041167390),(541,12175328519691929477130),(548,1053962723422060682),(566,125359426707609),(572,67959012582317134502898406325194252306),(574,864792845294567576),(597,16617195862012035674647215093927985158),(599,106994436563929452900040754),(601,125359426732185),(602,9187564044325960188108),(615,1089992620221554834),(617,4722803367771655045151),(624,133605831123122),(630,8892344068353730928655),(632,309521584070567438007828676663),(681,123159933321309),(697,123160135155868),(698,508960090515300369),(712,7121240429307034787894),(713,1085473625149415478),(724,194620672491619),(725,194621209395299),(726,16242262243),(728,15705358563),(729,16242229475),(730,562985691509096496),(731,508960089509019662),(743,4058752127206894788655),(747,105563787100206),(756,108808046676798829472038984),(757,13282196222757367775272),(758,13282196226605859799080),(767,1117024664621465800),(768,1080992019110232232),(769,1117020816129196200),(770,1117024664621220008),(773,16443654324),(777,8670987639222433071242),(789,2434149150677268892719072896671784),(790,8892357587952868188320),(791,14610325769466728251436),(792,13429788191944845393964),(793,13429788193594314162220),(796,71032730754029767500349595),(798,131957302050988),(799,1067481769849888940),(800,131957301805228),(815,9003105606939157643476),(835,4612235524110098776114),(847,8892384612849704247497),(848,1080993118353596618),(849,13724918087124272185396),(850,122106046207103513397714962),(851,13724936103172250435636),(855,136355885498580),(856,134706416484532),(857,136355885252788),(878,117572611304058400652607546),(891,616566986089552809716092371116),(909,14351864145614343323654),(910,576527280541982745),(911,14315123789751604543522),(912,2312442300355490579888528234397714),(913,14942159955973048975366),(914,15089733908562725388294),(915,15089887040847405711394),(920,3318037),(922,14499591230488700059682),(923,14647165183078376472610),(924,14794739135668052885538),(925,14499591248083033849922),(926,3187043),(927,16309330098),(928,3186983),(930,3350823),(931,3186987),(933,8412701696994047139994),(935,3186995),(937,1058467422225907882),(938,711649014735487006),(939,72845455053843348068761625),(940,1026942225773822109),(941,14942313105852063088706),(942,1035908187906162790),(943,1089951383434608754),(944,15052993570294320398402),(945,1008893187613794337),(948,3187027),(949,1080944184179867760),(950,702641815480746012),(952,909366),(957,1116972981198831736),(959,427877702755090464),(961,37178785752499914044407826),(962,414381198463688735),(963,508942495175229478),(964,8929287106547042967691),(968,10671087680),(986,684627416971264024),(1004,576514083919224849),(1022,68725987041312),(1023,1058472916629209118),(1040,4722929499351238410332),(1042,80273610948662),(1044,837749804301860922),(1046,15369715807),(1048,80273610948686),(1050,963869287847886934),(1052,981864992377716826),(1053,1008886590141939808),(1054,7822338331537795268742),(1055,47833453879327),(1056,9187564044872226013353),(1058,1094498417932353582),(1060,63475173277808086433841299),(1062,950357939344203914),(1064,98967590600828),(1066,1044962122310992040),(1067,1121529363692978356),(1069,129204025663563),(1072,614082944101024231350946103328),(1073,41377110001486973951868260422294929440),(1074,1022377595532795942),(1075,914325292021031050),(1076,95668787273871),(1080,614091710584585833374241325254),(1198,864786795631353905),(1199,508960089509019718),(1200,15435964527),(1201,125358554357963),(1202,131956831797359),(1203,4058499894839557218321),(1204,4722659247634904252433),(1205,4058747620858488348719),(1206,9150621011627119288416),(1207,4722659249284238778385),(1208,4722875425365424341009),(1210,1094503917638443206),(1211,125358755643545),(1212,136904500240588),(1213,576514083986341919),(1214,53331683188767),(1215,576521231751929915),(1216,544971292731129894),(1217,74962256293719262832951494),(1218,98967590600758),(1219,4058747597217511890986),(1220,941322697374941216),(1221,4722875425365424463904),(1222,8855139778499468304443),(1224,38689795628729639025369120),(1225,128657491705979),(1226,4058765613815044628494),(1228,1094477525801844870),(1229,614091105900292577526392905928),(1230,136355885252793),(1231,8043744303020015943879),(1232,4464621033075656671270),(1233,576527280341049400),(1234,102266997989522),(1235,4722929468561154310176),(1236,4612122903329330626591),(1237,711647911263723535),(1239,8412728728488691105946),(1240,12952387614),(1242,963850593868234838),(1243,4722803382616404000799),(1245,119859250683962),(1247,80273610948732),(1248,864771402066083904),(1249,1085496718383489169),(1250,14631485535),(1251,1035951066040360999),(1252,16616688732438838669006218255830958086),(1253,806211407535628314),(1254,517946396431925270),(1255,1117010368217661497),(1256,1117015865775882297),(1257,4722929496602459209788),(1258,14315123807345938333762),(1259,131951999442974),(1260,105560700477504),(1261,131954281144384),(1262,10670784566),(1263,11031603344631304355874),(1264,1062978718233223343),(1265,8560329705974331408583),(1266,1094504467595583658),(1267,127558852821206),(1268,86870076629022),(1269,136352327803005),(1270,1121524408642306150),(1271,4243174525901812195354),(1272,869292043183980590),(1273,9187528005075795230806),(1275,4722929499351238279228),(1276,133605831188693),(1277,131951596937240),(1278,1094495670428213395),(1279,576523981604765787),(1281,37782879889577884168896591),(1282,126454441304094),(1283,128653464559646),(1284,85766269542459),(1285,72846451646456524242059469),(1286,134706416484541),(1287,1053928081825734717),(1288,105560565874735),(1289,105564794118208),(1290,136350046027871),(1291,7084346957107501006992),(1292,126458199400534),(1293,66196252509633430609363084),(1294,16309330130),(1295,1085495067505434797),(1296,132505111175335),(1297,74962293209726508034556072),(1298,16711983288),(1299,16174882992),(1300,131957100232815),(1301,132505111232621),(1302,1053965465556877359),(1303,1053965469784858720),(1304,1013429776415981724),(1305,129206173802669),(1306,131957301846188),(1307,576529479901274168),(1308,562985691307573277),(1309,4612167936026263920666),(1310,136351858401432),(1311,136903626702872),(1312,33249260316405307319509009),(1313,4501523500931586908186),(1314,6494024117452704669832),(1315,37783433377478385054007338),(1316,132506721845357),(1317,136352328261805),(1318,1035947767102824487),(1319,38689795484593007452487705),(1320,136354072559711),(1321,130307833077932),(1322,38690238463185095320100893),(1323,3948031106177191690254),(1324,1049399193229869094),(1325,1085492869623087313),(1326,14630510646),(1327,1116979576859156510),(1328,252231818252902425),(1329,132505110683697),(1330,797197610338533390),(1331,9150639008432972570679),(1332,32342270848831749764554766),(1333,4722929494952654897212),(1334,9039481125597648617532),(1335,4501523500931586908202),(1336,8265127720761850642528),(1337,292764214899187734),(1338,338961285132181299076296216168329539706912),(1339,4612113896130075885600),(1340,98410049232918),(1341,797207507151290400),(1342,1116976274834137143),(1343,9150422825756194070571),(1344,1026944420635943057),(1345,4243246591743059877926),(1346,127008760782983),(1347,7342299593926838247471),(1349,990912328639144095),(1350,463901551636111382),(1351,4058747597217444741134),(1352,129207784136843),(1354,986406529451647123),(1355,4722911454162376327200),(1356,71335294236765365886902286),(1357,4612230989720185995293),(1358,4722659249284775673885),(1359,3505174140419945267229),(1360,517946396499173414),(1361,7084261359569871495198),(1362,4501523521823851372599),(1363,4058747597217511890958),(1364,252231819058208793),(1365,544965794837291033),(1366,517946396499173398),(1367,1026944424931451095),(1368,990912328639144083),(1369,1121528813870399654),(1370,3505174138220385083409),(1371,58336906516558436010918024),(1372,1085497268072218825),(1373,36573511217480752852893713),(1374,1013424279126278301),(1375,8966180598543021744346),(1376,134698765328440),(1377,133049028091982),(1378,8080390061846948790396),(1379,128101695561784),(1380,7674750854956036792460),(1381,4169392038360845123601),(1382,1080959577744744497),(1383,1080943079768596527),(1384,119856968753176),(1386,134156726853683),(1387,9150449786876590481433),(1388,74962293209726508034818248),(1389,8412526043962317013138),(1390,1094495120404332698),(1392,1058469622188712090),(1393,1026944424931451080),(1394,1058469622188753101),(1395,7084252354570109820987),(1396,4722659249833927507985),(1397,282280554205729115229634494482),(1398,125359158296776),(1399,15302631633),(1400,549499634189058113),(1401,1026941125658214554),(1402,125359426822348),(1403,38690090848701209247350832),(1404,136904500322508),(1405,15369683039),(1406,1013430876397363357),(1407,1053963273782313164),(1408,120410617782426),(1409,123709823721632),(1410,128657222615135),(1411,117657408626704),(1412,117659421892654),(1413,131955757547615),(1414,463901001544753174),(1415,427877702486589472),(1416,1012672734756945604285477224482),(1417,3505174140419945242641),(1418,563016481593090104),(1420,14362927238),(1421,4612194984015730270287),(1422,1094498968963555482),(1423,119858445148206),(1424,1013430326775750810),(1425,67626475421728),(1426,118211594494102),(1427,783705503623798799),(1428,596758434045439773953607991496),(1429,67625804251158),(1430,995365892903387168),(1431,4612235493320014839834),(1432,1013430876196315281),(1433,563017031013376094),(1434,1099011915513651410),(1435,4501275802401184669725),(1436,544971293066723360),(1437,549501284328915009),(1438,1085497268139204777),(1439,576519582484488271),(1440,563012083009732682),(1441,1121528813870252208),(1442,3468402267055859392543),(1443,32342234076958386618097693),(1444,8892384613399460028624),(1445,62871485144761566481203340),(1446,423386198426509337),(1447,5756068777307792465944),(1448,515043509127709532471063355532),(1449,563003285842771994),(1450,576527828821598255),(1451,132506856513737),(1452,130306826453197),(1453,508966138500882511),(1454,576529478290464848),(1455,8412701700842472407194),(1456,33249039131134402605752334),(1457,3468402267056396263453),(1458,125359158288584),(1459,8929282601297611768013),(1460,213862662848611),(1461,1085494518957285542),(1462,4722803383715848855584),(1463,576529478290464800),(1464,72846488431793401230016582),(1465,8154037410059590139964),(1466,463922444504784918),(1467,4722929486155688968221),(1468,1121529913046376658),(1469,8892357587952868163744),(1470,1085496168627699915),(1471,4058707085713667104838),(1472,576529479162904635),(1473,55616491349509745386070151),(1474,136355885252797),(1475,4612230989718575357977),(1476,38690238350587407987507232),(1477,136354475983053),(1478,123709354016928),(1479,1117020815726657748),(1480,103916332540050),(1481,576529479162904667),(1482,38690238206452975504982033),(1483,1085497268072095913),(1484,43526052309510366205231135),(1485,576527279736676377),(1486,36876185524866912287866959),(1487,1121528814205984976),(1489,36875705900513246224801823),(1490,391843957598208031),(1491,2150183023526277184971203076702218),(1492,563017031214809182),(1493,4612235507613666000925),(1494,1044962122311319752),(1495,4722803383716721205273),(1496,37783433278374451018612767),(1497,1085489020191482032),(1498,770182610516664370),(1499,576529479901274216),(1500,3468402267055859392541),(1501,2515308503280075497729613917339700),(1502,1085496168627699916),(1503,38689795687284131098124336),(1504,4243215059397970157647),(1505,4722911454162711740441),(1506,423386199231815705),(1507,9187564046525453336801),(1508,990912328840200339),(1509,133055538421906),(1511,4722875442960161013839),(1512,1058466873409683661),(1513,9150679560628882538706),(1514,66528239034471),(1515,4722803383716720926745),(1516,986403780672577675),(1517,423386199232012319),(1518,4058644027621698166801),(1519,1062978719844090060),(1520,1044962120431968425),(1521,851282595832750218),(1523,1085495068377874637),(1524,4722659247085215547417),(1525,544999333096251417),(1526,53332152991766),(1527,9150666051479402201286),(1528,436900847075991584),(1529,562985691509047322),(1530,1085481872358776937),(1531,614086269680433218555695661215),(1532,1085496716772876464),(1533,4501442453732627988506),(1534,563013182722654273),(1535,133606435250377),(1536,4722929468561154244640),(1537,576527830096789583),(1538,4243016880121228550169),(1539,38690238458657853977919513),(1540,37782879889577333607358493),(1541,123708816728209),(1542,4722929468560415916061),(1543,72846488431803294284185632),(1544,869298643206905910),(1545,133602609111123),(1546,127558852591655),(1547,16309305557),(1548,8043618171440365387911),(1549,75264524655623515829674192),(1551,851246854389039136),(1552,941322697374433311),(1553,990912328639324365),(1554,86871082655759),(1555,8966198612941531087050),(1556,517965640301731862),(1557,5903674262249538740366),(1558,70427603630808318149271692),(1559,8301953677456122576942),(1560,58337349238422802915295372),(1561,2271889873848535090615370251567138),(1562,75264561522086766345617610),(1563,1121528813669064913),(1564,38690238463189494776291388),(1565,3948026620171965292614),(1566,4612230989720387518496),(1567,119853277626400),(1568,37783433291899545095233565),(1569,132506990485703),(1570,544757697290793403921059741836),(1571,968389378673074311),(1572,72846340947973834312122568),(1573,508960090515693600),(1574,1094504467595583690),(1575,1053963273782337740),(1576,1022384193340588082),(1577,13466573562360965169186),(1578,8634103168172088197320),(1579,1085494518957547718),(1580,1085494518957662409),(1581,1022384193407967282),(1582,66196141802131443843579936),(1583,74962366992199753001500882),(1584,1044962121573015718),(1585,4058707082415132196871),(1586,1085496717980950733),(1587,15704383542),(1588,127008761258150),(1589,716158662817660982),(1590,68915893012521213693763723),(1591,968389381894381703),(1592,62871706699349633019265160),(1593,8966104026352293486731),(1594,13318999609771288756258),(1595,770176012641493006),(1596,1058466873409224843),(1598,4612122919272651685917),(1599,1094498968359354514),(1600,1053953924913266859),(1601,1116928445541433369),(1602,1094503917571096746),(1603,8302030241391251529782),(1604,4722929494952654798896),(1605,576514084456497184),(1606,4722875425365692776465),(1607,102262970998838),(1608,4722875425365692899360),(1609,123615100291544634567647238),(1610,117269494144196338226946082),(1611,1026944424931295389),(1612,133606435250389),(1613,8966176092744169734348),(1614,1121529913046163637),(1615,36876185524866912287842330),(1616,1085497266528444587),(1617,869296444452053046),(1618,4722803383714170789917),(1619,57128423418805974448898184),(1620,120960977551507),(1621,9187564045425740382433),(1622,114905475194911),(1623,8265109724501323030585),(1624,36876296268389996135145519),(1625,508963937799643153),(1626,544965794031984665),(1627,1008921229120831632),(1628,8892389114798990295216),(1629,4612230989720387510320),(1630,3505174140419878133785),(1631,129207784546474),(1632,1035946125889290374),(1633,1094498968963571890),(1634,38689795687281930866655249),(1635,8966135553749580988562),(1636,38690238422629056153649181),(1637,38690238422629056958955537),(1638,91812912316438),(1639,4169459600052776591377),(1640,4612194960922563051549),(1641,8043748777478558138458),(1642,1040455772025503878),(1643,8043465016613079097377),(1644,4169392038360845066257),(1645,8412701704141543784598),(1646,4169459592354651750414),(1647,62871706577752443885592712),(1648,8265006123021417054241),(1649,8855274911783164182555),(1650,1085496717980573866),(1651,131950053392449),(1652,864777994169081871),(1653,8929034874177625145458),(1654,8412553066109837049914),(1655,1089992620019769490),(1656,810742502202261534),(1657,213862662881379),(1658,864790096045736000),(1659,1117026313418776754),(1660,1085496168627437740),(1661,38689205319407381053177873),(1662,8523413693230698774662),(1663,1094503917571063974),(1664,8486466149785069477952),(1665,1094503917638443174),(1666,995415378779332754),(1667,74962293205222904917500072),(1668,136355080093864),(1669,8892375604000980631728),(1670,8966153565944704819334),(1671,1089950282781990928),(1672,56630687883318),(1673,127006881923171),(1674,436896997308817433),(1675,121510666248348),(1676,8375371309099063795754),(1677,8633787863964255625246),(1678,1026944424327389329),(1679,130307766091985),(1681,1085496716369961130),(1682,1085496717980590253),(1683,990912328102027403),(1684,1058466873409249419),(1685,4722875446807511826479),(1686,1008923428546740368),(1687,8302030238648714092574),(1688,1085494518957547689),(1689,869298093518282912),(1690,436884901741330464),(1691,1121528814205984944),(1692,576523981604741199),(1693,7490215850328657715346),(1694,102814940921886),(1695,4501523521824455581746),(1697,1121530463204679849),(1698,8892357580805304320145),(1699,990912328639144093),(1700,1121530463943221479),(1701,8043492053604476100638),(1705,1121523315976249510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214c3edc08b10f1 0x263e385888e92e7 0x21fc03287dd194a 0xf0c40085210342) (w 0x21fc5a9888e80cb 0x117421e85a310fa 0x221c31a8623086e 0x2c9c156825704ba)) (q (w 0x214c1f482bf05ee 0x21cc09d87710782 0x265e1e18801077e 0xf0c40083c112e5) (w 0x26b638a8ca492e7 0x21fc2d18b650ea5 0x95c12e8887135a 0x220c4cb8889055a))) (q (q (w 0xf0442983e9057e 0xefc43983c31002 0x1d4e4b983f70ee2 0x265e444848b10f1) (w 0x26b621e86230c6a 0x16544d6855110f9 0x221c447870b0b32 0x1dc4156825704ba)) (q (w 0x1f7455e887f036e 0xfa415f89730ea6 0xf0c40083c110a6 0x1943dc83bf10e6) (w 0x1d4e3858b8080cb 0x2be443f8771111e 0x1941df88731106 0x162c286887a80cb)))) (q (q (q (w 0x95c31149738342 0x1c2464482ad110e 0x116c2328889111e 0x2be45988c25092a) (w 0xf0c3b883c110a6 0x26b64418aef090a 0x223c38585911731 0x21ec24283c31002)) (q (w 0x25cc03289ad10fe 0x164615f83c31002 0x6dc447870b0b31 0x145428687b910fe) (w 0x25cc03284850b22 0x2612032c3c31002 0x26ba2c8c2eb05e2 0x119431149738ace))) (q (q (w 0x168c25989ad88b6 0x26e62b784b29367 0x2e024dec58d10f1 0x21cc44789f58e0e) (w 0x26f4032888d077e 0x1963b883c31002 0x1c12500c13b1475 0x4ec1c04a898e0e)) (q (w 0x2b4e36783a31527 0x1c1256fc88315dd 0x193c4ca4b178c9e 0xe5c0e483da932b) (w 0x2974557887a96a7 0x2e660d088830b12 0x2e8608181071049 0x149a5e6c1df0b45))))) (q (q (q (q (w 0x27125f2c3f707fa 0x13a45064c1d89de 0x31ee06e8cee941b 0x18fa433c05510cd) (w 0x1d8c670463f8b86 0x30063868c008ec7 0x2b6a644c7091911 0x19ec3524adb8026)) (q (w 0xe76367839c8d4b 0x29aa4fbc70713ed 0x162c5ed4a6b8e12 0x30a62c18c2897b7) (w 0x2d1a3c4c5bf0f11 0x161c6204b478b0a 0x2eae3668baa9883 0x2f02652c5851811))) (q (q (w 0x68403c4bc18b0a 0xd6e383835a99c3 0x2bc2657c3cd195d 0x1c544c84cef8b02) (w 0xd62e180349323 0x32c2662c6471989 0x28745e94cb18db2 0x160e2c189ee97a7)) (q (w 0x332a4f7c707146d 0x72463e4ccb8e2e 0x341e1088d0698fb 0x18aa420c2111081) (w 0x86c05a462b8812 0x318e2c48c629a43 0x2f126a0c7151805 0x1c343794bc58b16)))) (q (q (q (w 0x2f0e3888bc29a9b 0x13ca2c5c58b1699 0x1c442cc4b4d8b12 0x2dd62c48b749a9f) (w 0x303a61ac5171869 0x1c4c3ab4c0f8e26 0x26c004809c8eaf 0x44c00581148137)) (q (w 0x44e3668c40813b 0x32c208ac57f1321 0x15fc62549918c9e 0x2e563868b949883) (w 0x2a22527c717149d 0x15fc6a04c4b8d92 0x2cfe2c28b3e9963 0x2e025e1c1cf1785))) (q (q (w 0x1c5c4c54d418e1a 0x29d638c8a749aa3 0x1fe2431c71910c5 0x33b26aac9270362) (w 0x1acc3494ced913e 0xac6234d5789c2 0x240058162988f 0x35661d68d4c82c7)) (q (w 0x15126adc55513ed 0x16bc4f14d5d8a96 0x2460c49e392ea 0x357e1d189f69833) (w 0x2f7a6b0c45b088d 0x16fc1ff8d638b86 0x17042e1866e9acb 0x35a62048b4c9acf)))))) (q (q (q (q (q (w 0x35ae4788409128d 0x18126b6c1c30fc1 0x1d726b7c5dd18d2 0x35c63bd876b1346) (w 0x35ce4a385e712b5 0x9d26bac55514d5 0x35de30f861d00c2 0x3134030828b04e9)) (q (w 0x31d42f54d7993ca 0x1c7c5b4860e8bd7 0x31d619a86c696d3 0x35ee30f8cbf0c81) (w 0x35f649f85e71299 0x2bde45d8af71185 0x3400880130ef5 0x33f42f1477b9272))) (q (q (w 0x16b4347854899fb 0x240434e89049aff 0x360e57785449b03 0x160a6c2c56f15e9) (w 0x32222c1c13d0aaa 0x4c1034d87891e 0x36262df800d0022 0x2542100c0130401)) (q (w 0x29aa6c5c9550d3a 0x130c3484d8d8aa2 0x36460ab85469b1f 0x2f626c9c3ad14d5) (w 0x109c5764bd98886 0x113457c4d958a06 0x366631d86729b2f 0x366e6bd82970c3d)))) (q (q (q (w 0x1bca6aec4a91ab9 0x1bc229ac5351826 0x27dc40e4a2b9456 0x367620488089827) (w 0x206c6cfc029102d 0x368e36486cb1b43 0x18a4384869d0de1 0x350c1b18d889b4b)) (q (w 0x18456e4d438d8e 0xeb46464da780ba 0x36a61d68ae8991b 0x32326d5c50d0341) (w 0x2aba646c6fd038a 0x1f042c487c30f92 0xd726d6c1a115a2 0x4c3da435d8e0e))) (q (q (w 0x1f2400687c90022 0x151c09b83848f6b 0x4400680149b5f 0x80a6d8c92d0026) (w 0x20c26d9c013001a 0x23940098011001a 0x239c11288789b6b 0x194c327893e9b6f)) (q (w 0x36ee09d87e89b73 0x21524c8c5a71321 0x1fc1574dbd8bde 0x97432786109b7f) (w 0x10e448346118db2 0x1b545214dc191c2 0x36ee0a38dba9487 0x23b26e1c3e50cdd))))) (q (q (q (q (w 0x3dc3e14dc58106 0x1c443824dc78202 0x4c006883a9b93 0x14403d4dcb8022) (w 0x1f5a03dc1970322 0x20226e6c13f028e 0x21ea2c3c5850b0e 0x373e6e387b901f2)) (q (w 0x37460d981b70f41 0x1d726e5c91b1b95 0x24ac0088013001a 0x33ae0098cea8ebb) (w 0x374e44682251289 0x336a6eac1a10e09 0x10c45b24dd78986 0x3766261854515ba))) (q (q (w 0xd026edc58d0905 0x1a6c56a4ddd8202 0x2b5635c89810b9a 0xf626efc2570555) (w 0x23826f0c34f036a 0x22c1574de38116 0x13943574de58caa 0x2b3c4ae88be9bcf)) (q (w 0x16d467383d6959f 0x195432788e89bd3 0xbee12582fa9bd7 0x20526f6c00f0621) (w 0x36d26f7c7cb036a 0x12021b6c36506da 0x202a6f8c4090ca2 0x155c3ad4df380fe)))) (q (q (q (w 0x37d650c87048eb7 0x2c426fbc6e10d71 0x1141314b11874e 0x156c2ab87609bf3) (w 0x37f622186249bf7 0x37e61558df9055d 0xf622adc55b0eb5 0x74113475b939e)) (q (w 0xd541a58726803b 0x380632187049bff 0x632701c14f1369 0x122c46e4e0580da) (w 0x2ac62648ab09c0f 0x2daa704c2171aad 0x87c11288fb0b5e 0x382e0a1871a96d7))) (q (q (w 0x6a451182bf1801 0x23e42a389af0c32 0x51c4798567026e 0x95c1cc86cf0706) (w 0x383e3228d409c1b 0x16d2708c5ef0d8d 0x383c47f4e13857e 0x84c45888f91446)) (q (w 0x26243394a2391f6 0x288c36384310c02 0x22c43868581037a 0x360435d49898426) (w 0x22c43868903139e 0x360653789009447 0x26a41a282b51311 0x1a4c2d786171162))))))) (q (q (q (q (q (q (w 0x381c2cc498991fa 0x1b1c2fd88ff1c0f 0x20d44d48345139e 0x23f4132870d1312) (w 0x262645881bd0b02 0xe6448189cf1671 0x354a70ac8b1037a 0x385e2d78d538456)) (q (w 0x38661cc870d07b1 0x386e3678a1919dd 0x385435588351c2e 0x23f413288b11312) (w 0x18be39b862e9313 0x1b3c43d89891b01 0x262612b88b10732 0x387643d8de10f85))) (q (q (w 0x1a4c2d781671be9 0x23f4458870d0d9e 0x383459b87e69c3f 0x1b3c47d8e0f11fe) (w 0x383647e82570732 0x35bc52d80350ce5 0x16bc15d82b50bba 0x59c47e88f91c1a)) (q (w 0x22c410986ab0d5a 0x385c6ab4e0d9016 0x13943594e218b5e 0x1c343678df49c47) (w 0x383441a8e211162 0x23d470f816704ca 0x360447e880b1312 0x22c41cc86cf10f6)))) (q (q (q (w 0x298c1ed426584ae 0xa4467c49898dea 0x171c47f89f31a6e 0x1b3c3218a4694c7) (w 0x149c1b28834948f 0xb8c1708b5709ba 0x291c47f8a631c22 0x181c12b858f1c2a)) (q (w 0x383625086729beb 0x183c0dc86270f3a 0xad446e864d07b2 0x291c47f85a504ae) (w 0x95c1cc870d0d9e 0x38444e74e1f8b4a 0x291c70f88ff068a 0x202c4588df511ea))) (q (q (w 0x181c2d885a504ae 0x225c13286930d2a 0xb8c1708834948f 0x386c70088ff14c6) (w 0x1b3c2c08e150d56 0x298e30388b10e1a 0x13342a3854b1a99 0x9ec007806100ba)) (q (w 0x138434c8d57042e 0x387c44b83990d9e 0x1a6c30388b1139e 0x9945238a6311ea) (w 0x28aa13dc8971016 0xe6438686cf056a 0x23fa515c8f914b6 0x1c343678a2b1872))))) (q (q (q (q (w 0x23d413d86a90732 0x99440588b114c6 0x3604523869b112e 0xe64367887b04ae) (w 0x100a132c8971162 0x11b43f384df0ade 0x1f0c0d481af1366 0x23d447c8de107b2)) (q (w 0x1c341cc880b09a6 0x1794524427b8d2a 0xafc35c86f11457 0x1b3c13d869b0b6a) (w 0x9ee48183990e1a 0x383a523ce091af5 0x291c2d788fb02ce 0x21ec4e7827b11fe))) (q (q (w 0x14843e1427b9162 0x134c47a8de1148f 0x292638683991016 0x1ff4311843d11e5) (w 0x2d447a8635037a 0xd3c3e188f90a42 0x381a531c80b1492 0x14840d088f5037a)) (q (w 0x29241a787c30e1a 0x23f44058a6311fe 0x23f4458887b04f6 0x26a465588f484f7) (w 0x292647e88f90bde 0x6a432c8b731365 0x37841ec85b50f86 0x292447f89a911ea)))) (q (q (q (w 0xe6438686cf11f2 0x188a4d9c8fd1432 0x23cc524c635087a 0x23e44318551016a) (w 0xf6c32d897c94c7 0x1c340de8a6311fe 0x23d2381c7030732 0xd3c3e187030a42)) (q (w 0x22c450c8a231366 0x288a381c87b11fa 0x23d46f087c30a42 0x22c41cc870d09a6) (w 0x37524d9c87b1016 0x1484511c70d0d9e 0x26cc4e7834f0f86 0x202c45887031367))) (q (q (w 0x20d213dc27b10f6 0x2e7c33a863b05c6 0x1e7454087e694c7 0x1f0c0dc81af16e7) (w 0x23d46f083d91873 0xe6438688f909a6 0x386c47a4d4d9016 0x273c1a787c30a42)) (q (w 0x202c458887b1a9a 0x1c3426988f49a9b 0x38640da8c3889a7 0x202c1cc84d311f2) (w 0x30842f78a6289a7 0x23e470886ab016a 0x2372531c1bd0e1a 0x29b436385e516b6)))))) (q (q (q (q (q (w 0x23d453188ff0c52 0xd141cc870d0d9e 0x1f0c290834f0f86 0x353426989cf069e) (w 0x9ec40588b110f6 0x298e32688dc89a7 0x99413d84d31366 0x99644b88b110f6)) (q (w 0x6e40d78b7311e9 0x6d43e188f9037a 0x1a6427084cc84f7 0x26ce1a88e1889a7) (w 0x26ba132c3c904c9 0x4ec3f3856703da 0xe02536c8f9026e 0x30860a38b738d9e))) (q (q (w 0x23ca61cca930fcd 0x35d2536c14714da 0xf041324d4d8746 0x16bc6328c9a84cb) (w 0x191c47e88ff1aeb 0x23e446e8a190c9a 0x22c41cc8c2111e6 0x225c13282fd1016)) (q (w 0x51c4b988f29433 0x2fce47c8bf3026e 0x28645318bb50e05 0xe6413282fd0d9e) (w 0x1c0e40588971162 0x286644b81e71445 0x288e1cc870d1c39 0x1b3c5118a191871)))) (q (q (q (w 0x22c41cc826505fa 0x286644b87031016 0x225c2c08d411161 0x202a381c80b0e06) (w 0x1c0c47a8c3917e6 0xe6413282fd0d9e 0x286444b880b1162 0x16045c442658792)) (q (w 0xf0413245818e16 0x1c0e3898a9684cb 0x237250cc71907b5 0xdec19f4a23822a) (w 0x2e2638b83dc94c7 0x1a9a5a9c71916a5 0x1d0438f44d789ae 0x1d0636a83808d4f))) (q (q (w 0x342a549c3971525 0x9944824bb58bf2 0x2fce28b8b7a84cb 0x30862d185191a39) (w 0x184261cc2cf1801 0x37563148d818872 0x23fc4f985171a15 0x9941e54df591f2)) (q (w 0x217432a88dc9c03 0x1b3c13287051c0f 0x225c458870d1c13 0x17b2707c1a1120a) (w 0x107e2e685d1083e 0x174631a8499173d 0x77c2508b8d1971 0xb3c16688ff0f3a))))) (q (q (q (q (w 0x21742da88f9057e 0x24144588e011c1e 0x17b64e7889704ca 0x289c65cc4690805) (w 0x2e345bd8a278ce6 0xb343ce81df0942 0x1e1c47f85b5057e 0x97448288f9044a)) (q (w 0x32e45bd4e1591fa 0x77c2508673171a 0xb3447f879d0d3e 0x23ec2da82bf059e) (w 0x23e44e785ed1c2a 0x3804707885d10f6 0x225c13289051162 0x16d41a78a468bdb))) (q (q (w 0x11ac6168676948f 0x168c57c852108d2 0x23fc3ce81df0942 0x23e415f82cf059a) (w 0x380470785ed148e 0x99442e887b1162 0x21522f6c897120a 0x16bc6bc8a478cd2)) (q (w 0x32e61328e06971b 0x684482875311e9 0x382a3a9ccb9112e 0x2ffc2014cb98282) (w 0x382e09d8a429c03 0x1c1c7044e0f8746 0x59c44b89051206 0xafc1128df49c13)))) (q (q (q (w 0x1c1438482ad0562 0x302c57c4e1590f6 0x385403f879d1c37 0x23e41c183a30fce) (w 0x38564058a6d0d9e 0x385270ec56515f1 0x16ac20f4e1582ce 0x1c9c3b787751c3f)) (q (w 0xabc15f82c91bea 0x1ad433c883311ee 0x88c11089c89c43 0x19ca712c25904b6) (w 0x38843ce84a1178e 0x23fc71282af057e 0x232417f87050e12 0x21ec41988f911ee))) (q (q (w 0x97447e82590d9e 0x20cc5368b729067 0x23de2908dce9067 0x23ec6fa8b6b1719) (w 0xd0c384822511fe 0x20cc1bb88f70e0a 0x23f440586cf10f6 0x381c7048e1504ba)) (q (w 0x225c48285ed0ea6 0x2be2419c26510ba 0x22c46e48f7997e 0x2dac0b3883296d7) (w 0x20ce132880b10ba 0x24143678a6d0709 0x240443d83031016 0x59c4fa890496d7)))))))) (q (q (q (q (q (q (q (w 0x2e365c0890493eb 0x1b9c34285a511ed 0x23e45c68a6d0702 0x240418189050d9e) (w 0x21ec12b89f51206 0x381c5b5825d11fa 0x20cc0b3885d1016 0x17b413288970ea6)) (q (w 0x168c2b78af884cb 0x17b41e182648dcf 0x1a1426b868884cb 0x1c9c39e87810b52) (w 0x21439144d78e3e 0x12842d14085810e 0x202a2d4c1df010f 0x138c51345ed9b9e))) (q (q (w 0xdee1bd89808d13 0x1b3c2a881470a69 0x1d4e2d78cfc8e47 0x1b3c0a389cb0e45) (w 0xa2c14b86228e47 0x19d431d84b48f03 0x12646a244b58ce6 0x20d244bc4b51067)) (q (w 0x2ae247bc2f505de 0x314c31949cb893e 0x18ce228863293eb 0x289e2f8849f0ce9) (w 0x29da536c4270bc1 0x17f42014ab986be 0x2dae56386748bfb 0x30825c6c6271b01)))) (q (q (q (w 0x5344d74bc783e2 0x296c3734c2183b2 0x1bdc3374c538ada 0x35161a883d88def) (w 0x360636586cd121d 0x244a6fac3510fb9 0x154448a4e078d92 0x1ff448a4e0992b6)) (q (w 0xd445634e1592b6 0x38863fe887c958f 0x178254bc2cd152d 0x1b3429a4e27880a) (w 0x38a62548bda8a6b 0x38ae1f683f109f1 0x38b61a682d707b9 0x2f6a717c2cd12cd))) (q (q (w 0x1b347034e318962 0x1b2c364894a9c0f 0x38d6204896a9c67 0x38de50380291409) (w 0x38e6346868f0855 0x38ee14d82931a6d 0x2caa71ec40717d9 0x19544704b2b8952)) (q (w 0x193432188ea9c7f 0x22142f788889c83 0x245c36989589c87 0x194c4734e079c0e) (w 0x247a723c6551c8b 0x17dc2f04e498d96 0x33be3268cee9c97 0x2482726c6cb111d))))) (q (q (q (q (w 0x2d547224e4f8e12 0xbd433a4e458e0a 0x394e52789509ca3 0x1ee23edc7db1001) (w 0x1ef2641ca7d1906 0x1eca56bca7d15ae 0x39562778dcf01f6 0x395e3e0864d0f99)) (q (w 0x36ca72cc26919c9 0x194c5534db38022 0x39761a88ba49cb7 0x33aa72fc3511315) (w 0xb3c5df4ceb926a 0x195432488ea977f 0x22bc04187969cc3 0x399659f88169cc7))) (q (q (w 0x25526a5cd4b103d 0x2402733c7f3075a 0x15643b04e698d92 0x351440e455d8aba) (w 0xeb44fb4d459002 0x39b615483849cd7 0x10242e74e6f8686 0x1e0e06587829ce3)) (q (w 0x245a739cda11029 0x16e435b4e758d9e 0x40443e45bd8b7a 0x6f469a4e7791e6) (w 0x39e63728b389a6b 0x380a152c2a50681 0xf405d4e0382a6 0x39f665680c49cf7)))) (q (q (q (w 0x2b6a73fc55f0fe9 0xeb44ad4e81865a 0x16bc5144e838fee 0x1b3c4524e8592ca) (w 0x1d40c74e8792aa 0x3a2e07681349d13 0x253273ac6db1ce9 0x8946f24a7f94fe)) (q (w 0x3a3e2f986749d1b 0x376a748cdd31bc9 0x397a749c3ed07de 0x1b405e4e5f8e26) (w 0x3a5e38b8c909d2b 0x4d274ccdc1123d 0x7443c64e9b807a 0x1b2c4a44e9d8392))) (q (q (w 0x1b5c4a74e9f92aa 0x1af26c0cd81122e 0x3a8e38c8ea186a2 0x3a964aa86cd1221) (w 0x23aa64ac73d1929 0x63a753c8e90c52 0xecc41a4ea995de 0x37d66fa87f69d57)) (q (w 0x3ab643c835111dd 0x3abe4c283510ef5 0x4400680130ed9 0x34009876a9d63) (w 0x7243f24eb38022 0x34fe1818d3e9d6b 0x3ade337829b19f1 0x3ae64a78551121d)))))) (q (q (q (q (q (w 0x3aee1dd8299031d 0x2e7a75eccbf0805 0x1aac3634ebf996e 0x3b0e0d887e09d83) (w 0x36ca762c6d51121 0x3b261278ec78516 0x253a765c1b10fbd 0x102441f46d18da2)) (q (w 0x2b6c00984d29d9b 0x3b462048bec9d9f 0x2532769c2ed1b11 0x35ba76ac8a90db2) (w 0x2b6c2694ed78462 0x1fdc500881c89a7 0x228a500c8a912b6 0x1b2c4554ed98d9e))) (q (q (w 0x1c2c4aa4edb8db2 0x13742924edd8e2a 0x35566aa881e9dbf 0x3b8643986d9110d) (w 0x3b8e452825d1291 0x3b9640b86cb103d 0x200a773c48b1911 0x2292774c8950116)) (q (w 0x1b5440d41a5834a 0x26ee73a89ba9dd7 0x1b6c4064e758e0a 0x170c6bb4eed9006) (w 0x33b436788509ddf 0x1b5436789589de3 0x22ac36488a69de7 0x1b343cf4ef59de6)))) (q (q (q (w 0x3be6366890c9def 0x160277bcef70f5d 0x73c45f45818376 0x1b6c4534efb8f9e) (w 0x6dc3de4efd8da6 0x1b544894eff837a 0x1eca77ecefd1132 0x1eea780c1bd039e)) (q (w 0x21ca781c7c50db6 0x134a782c87d0db6 0x20e2269c0131b12 0x3c1e0098011001a) (w 0x3c260db81b10f61 0x3c243d981c30fad 0x3ace4988eb28387 0x327a784c4091281))) (q (q (w 0x242c7834c9f8dae 0x32141488c4c9e0f 0xbac17b8eb29e17 0x6ec0e687b29e1b) (w 0x1e3c0db878a9e1f 0x3a9c37a4f0f9e1e 0xbac1f54ea791e2 0xedc6754f1183d2)) (q (w 0x3b6676d8ed89e27 0x3c561dc83b71e0d 0x256278bc4090b15 0x253a368ce330da2) (w 0x2f4a719cedb1db2 0x14443004edb982e 0x3c461dc8f109e33 0x2532636c3b918d9))))) (q (q (q (q (w 0x312c4a84a019402 0x9744a74f1b92aa 0x17042ed4f1d9156 0x3c6e78d89529e3f) (w 0x3c861d881e907d5 0x802791c2730c49 0x237a100c011001a 0x642792c8950db6)) (q (w 0x17cc67c4f2783d2 0x2c62794c21105e6 0xfaa58cc03309fe 0x1fca795c1e518da) (w 0x1b244284f2d95a6 0x3ac63f68eb09e5f 0xa22798c6c91209 0x3cce1fe843d0d42))) (q (q (w 0x3cd61d881e507d5 0x375a79bca6b1221 0x3ce6261815b143a 0x3cee3d6808311dd) (w 0x2b3a6e2cdc50f55 0x17046ec4acf8542 0x3c361788f0c9bb3 0x37c234fc3fb0d3d)) (q (w 0x161461d4df18b12 0x282e1ff8a0a9877 0x38d22bfc57f16d9 0x1b3c52a4b6d8ca2) (w 0x17ae2dc85ea94ab 0x18ba58bc6d9162d 0xfe45da462f8b76 0x38960fe8e24976b)))) (q (q (q (w 0x2ba25dfc655177d 0x6e44b44ae98372 0x39c63288e709c6b 0x27d2369c6d31a7d) (w 0x1c4435d49f58b76 0x3cf632a82ac9a7f 0x12d24e4c1fd1391 0x86444b44b58432)) (q (w 0x2d562c68b54912f 0x300a79fc57d0b29 0x1bec2ca4c038b1a 0x1bde6b386f69e83) (w 0xc8a6d7c6d51b5d 0x15ec39143238b7a 0x11b61fd846c8af7 0x327a2bfc7110afd))) (q (q (w 0x1c5c5df47238b0a 0x2a5e3898a968e2f 0x225a344cd670d11 0x1b2c6d2489785de) (w 0x15f62be8f40977f 0x15ea64fcc651e65 0xfe4696457b8e16 0x36965e58c469a5b)) (q (w 0x2d82148c2911b65 0x2d863ca88950106 0xdfa799c629123d 0x35ac2c54f418506) (w 0x20527a1c81f0faa 0x102444a4d9d9b3a 0xb446c34f459142 0x1e5436d879e9b0f))))))) (q (q (q (q (q (q (w 0x356e1d18d5a9e8f 0x1f127a4c13f0ff1 0x3d2e406879f0366 0x1eca7a6c1b30f19) (w 0x6ac3fc4b4f969e 0x6ac3f94f4f903e 0x258c1444f519032 0xedc6e54f538b46)) (q (w 0x3d5e1db83ea9eab 0x3d365a781ab1e99 0x37c27acc51916f5 0x38ac4644f5b891e) (w 0x2b265648b509c57 0x24925a8c29b1af5 0x19444754e159c2a 0x1f524b0c9611282))) (q (q (w 0x19444704f5d8d3a 0x19444784f5f923a 0x3d0e7a189049ec3 0x25527a8cf510f9d) (w 0x1b244ad4f638d92 0x3d9e0d587ea9ecb 0x2bd27b4c6c916a9 0x3db62618f6b95ca)) (q (w 0x1fd27b7c4c30a81 0x2bd27b8c7d10356 0xe441c14f73892e 0x3dde4fc8bd29eeb) (w 0xc143a180010451 0x239a000c1fd0e6a 0x3d844a343058c9a 0x1f5c0df878e8e6b)))) (q (q (q (w 0x22825a7cf4d169e 0x200a7a6c8a50c8a 0x1b544524eeb9dd6 0x226c36c891e9ec3) (w 0x4fe09f87229ef3 0xfaa7bdc2f107d5 0x80c6bd4f7d9b36 0x3e061af8d509eff)) (q (w 0x3e0e77f8f011009 0x2fa0e6c1cd0f2d 0x1eea05fc0c3030a 0x2fc20c2c891039e) (w 0x78c7024bf18dbe 0x7360e687bc9c0b 0x3e1641486db1071 0x3e1e07481e30269))) (q (q (w 0x37f2761cec31009 0x78c0c64dfd84e2 0x166432d83dc9f13 0x224436d88b28cb7) (w 0x196e32d87049f17 0x3b0c0e481bd0fad 0x22bc0de88089d87 0x22ec0de88149f1b)) (q (w 0x27040de87549f1f 0x3e460de8f8a8eab 0x3e4e45286db1221 0x256a7cacc3912b5) (w 0x2d327cbc8a90d9e 0x355a5a6c8af1a02 0x3e66103820f040a 0x22527cdc7fd1155))))) (q (q (q (q (w 0x22ba7cec8a10ca2 0x13a44ce4d019a02 0xc16182893e933b 0x3d12734ce691209) (w 0x1f827a2cd6b0d9e 0x23a27cfc8c50abe 0xc16182864b0ca2 0x3e8606d80dd0d31)) (q (w 0x22c7d1c6cf11e1 0x1e2a7d2c2471dd2 0x3bb27d3c1d1039e 0x7243b64eed9f22) (w 0x3ea64fc85709f23 0x3a743f081c70f2d 0x3a761cc857a838f 0x161c406858d11bd))) (q (q (w 0x1f9458988948b0f 0x2c4e0cf82650b12 0x3eae409858d11c9 0x23aa7d6c1b50f81) (w 0x19da7d7c8190b1a 0x16343e04a6594ca 0x2a7c3fc4fb18f66 0x2b345874fb39156)) (q (w 0x188c3c08274961f 0x36960058da49f6b 0x3ede488858511d5 0x3bba3cfc5850f3d) (w 0x23c2777c5bf0432 0x23b27dcc81f0b1a 0x16344744fbb8b1a 0x3eec40d458d902e)))) (q (q (q (w 0x2f260ac8bc89f77 0x3ef61fe845f0511 0x3efe481858911dd 0x266e4cd85c116f9) (w 0x19b27e0c19503ed 0x19ca7e1c5c10b86 0x16144784fc58c7e 0x2a7c44a4fc7922e)) (q (w 0x3c7c5f74fc98fca 0x1e7e3cf879a97df 0x16163f285850fd1 0x200278fc1a91801) (w 0x28dc7dc49bd937a 0x3ec41ab8fbb0dfa 0x6842868a150a1e 0x1aea51bc9bd02ce))) (q (q (w 0x308c57f4fbb8dfa 0x3f2e1688aa69847 0x67a7e6c63515e9 0x6a43398c0f07d2) (w 0xd5c5a08faf0c5a 0x28740d0850f1f62 0x28dc2618541086e 0x2d645e985a5137a)) (q (w 0x28547dc8aff07fa 0x308c51b84c30b1a 0x16360b38a370986 0x59a2f6ce550bd9) (w 0x3daa2c6c58d1b56 0x28dc0d084c3143a 0x16362c381670b1a 0x6842b28fab15e9)))))) (q (q (q (q (q (w 0x24e4201458d8b1a 0x2bd24dec50d0a16 0x166c0d04a15943a 0x59e2c68166946f) (w 0x161a2c6c2ed1b65 0x56466d416782ce 0x19cc2f982f9041a 0x150422f843f16fa)) (q (w 0x77c66a84ff09f6 0x16b40b385a303c2 0x59a2c3c1a115ea 0xd7c6074e55833a) (w 0x295a7b5c88d0f72 0x6840b381df1e76 0x303c43788a9129a 0xf1c22f8f6b15ae))) (q (q (w 0x178c10f8e550a8e 0x6a428785870826 0x59c2d181e1033e 0x161e0d08af50b5a) (w 0x151a437ca6910e5 0x21bc4294a579caa 0x67c0ef88870f26 0x21be0d0816703c2)) (q (w 0x168c2c3899b14ad 0x161e0b383c90342 0x1e4c429808310dd 0x6840b381df10f2) (w 0x161e7e1858690df 0x67c0ef81a9161d 0x2b5c0d0816703c2 0x6840b381e110de)))) (q (q (q (w 0x6842878167078e 0x22a2437c1670792 0x161c4374a57953e 0x2bca2c3c1a10b46) (w 0x161c2618a1d1caa 0x3f1a2c3c1a10b46 0x29440cf81a91536 0x297456b81d90b0a)) (q (w 0x59c2d181e10a1e 0x2ce22c3c1a10b0e 0xf1c455486f8382 0x29a60b38a09075a) (w 0x21ba54dc1c50f15 0x3f34607486f875a 0x227a54fc1a11f86 0x2bd4441893d1976))) (q (q (w 0xf240ce8acd15c2 0x6840b381df078e 0x2a7c0b383c3033e 0x6a40b383c3033e) (w 0x295a566c1a10b46 0x26f43fb8ae102ba 0x168c0d481d9159a 0xf0c0cf8c830a0a)) (q (w 0x68428781670b0e 0x2a7c66c8fb694af 0x77c0f0879f033e 0x161c0b385a30352) (w 0x6842878ad106ae 0x161e52b8a5114ba 0xd5c52bc1c11471 0x2b365cc8878953f))))) (q (q (q (q (w 0x21be49e886f0fd9 0x1e440d0856715c6 0x143c6d6835702ce 0x6842828565137a) (w 0x2bce1e18166937b 0x2bd42b78a570b09 0x20b47e38af3033e 0x36b44de8a5106ae)) (q (w 0x161c56681a10a1e 0x161e66c87ae8b0b 0x1fcc3c68cd90f61 0xff425e8afe937b) (w 0x2b8c5fb816695e7 0x6842c28afb138a 0x320c0ae8b12961f 0x12f4583819f0a8a))) (q (q (w 0x7640ee81df03c2 0x2b8c0b385a3161e 0x16144e281a115f6 0x2e6665e88949627) (w 0x313a5fbc58911e1 0x27145718b0f07fa 0x2c3e0d0858515f6 0x320c13285891f91)) (q (w 0x7842a2819f02ba 0x12cc26e81a903b2 0x2bec0b381a10b46 0x2c3c5b38403138a) (w 0x2bec4e28ae31626 0x1e322c2c1a10b0a 0x28e2587c1c10396 0x6840d481dd1906)))) (q (q (q (w 0xf240b34b1382ce 0x2a6e54d87b0981f 0x313e3d481cb0f9d 0x343c3d78d590f19) (w 0x8347bf4cbb8e02 0x343e1e38264997b 0x2c7a72ac3c702cd 0x142c2c24abb9576)) (q (w 0x59c6878b1f8342 0x6a45654f6b983a 0x32ee65d87ac9597 0x31e265ec2071979) (w 0x2b2c5834c7982b6 0x7840cf8c8303be 0x2b2e0d0816703ba 0x1f925fbcbf71209))) (q (q (w 0x1f027bfc7e70b12 0x16241668879156a 0xf1c1e482651612 0x77c0f08b07033e) (w 0x2c7c0b381a103ba 0x24042c488ec956b 0x16245cc8f7e9f57 0x9946d68acd0ace)) (q (w 0xf1c28f8b03033e 0x16140b381a10786 0x161655a8b1f1ed6 0xf724decb131379) (w 0x36a45844ab59906 0x14347bf8b0717ee 0x6a42c286fd0792 0x7840cf81df03b2))))))))) (q (q (q (q (q (q (q (q (w 0x21e2566c1a102ce 0x1f0a584c87b0b12 0x343a58fc7c10b12 0x6840b38c1d0a1a) (w 0xdbc5124c1d8b0a 0x279a6d4c21b042a 0x16245cc4f6b8bde 0x21025cccb0904ca)) (q (w 0x36f42f785dd0486 0x2b8c1e18da89f5f 0x148428e85a302ce 0x30742c281a1159a) (w 0x1c063808d588b0b 0x2aea51bca370b09 0x6a40f0819f181e 0x684250862d0f3e))) (q (q (w 0x20b44e2858502ce 0x1e7a55dca5114ba 0x16140d08cd91ee6 0x29741ab882d138a) (w 0x3edc52881670f22 0x2b423cfca371576 0x27140d0879f0a1e 0x294628781a0905b)) (q (w 0x27140d0850d1059 0x296c25b8c22905b 0x68441685850b3e 0x167c58987f28b3f) (w 0x167e0d0816703b2 0x7642cf8b130fd9 0x308a2cfc1670342 0x68421684c315c6)))) (q (q (q (w 0x18b252ec82d0b0a 0x16140d0849b15c6 0x159c38087f29577 0x64a380c1a10a96) (w 0x2ce41c88e67029a 0x2bd468e8467189e 0x362c380850f0a0a 0x2aec444895306a2)) (q (w 0x29742c281670342 0x227a2cfc59f105a 0x1f240e58ab91caa 0x24c425087a314a2) (w 0x16140d0859f1272 0x255424a8af48b3f 0x16140d0859f127a 0x26f22cfc1670f22))) (q (q (w 0x77c0ee81d91906 0x167c32b81a102ce 0x1eac66c87d08e03 0x320c66c8cba937b) (w 0x159c68e89771b5a 0x6842a584630ac6 0x29742cf882d0b0a 0xd4452889bc9577)) (q (w 0x320a4dec88b12ae 0x682566cb1514a2 0x332a589c82d135e 0x22a43fb8b15838a) (w 0x5740a68acd0f5a 0x12dc68e89bd1626 0x59c0d08abb1846 0x2974380882d0b0a))))) (q (q (q (q (w 0x1c060b387910b3e 0x1f542828d1d0b0d 0xd442c281a114a2 0x167c380888f12b6) (w 0x24aa2c3c1670f22 0x227c617899110aa 0x33ac31483c70792 0x1704496893d1b1e)) (q (w 0x8542e2821907fe 0x161c10d85bf07f6 0x59c0d086fd0b3e 0x161e0d0850d105a) (w 0x296c5858d930f21 0x2c145fb856315f6 0x152c2b385871efe 0x16140d0882d02ce))) (q (q (w 0x1bf649884028b3f 0x308a380c4f11129 0x16140d08a5b09ba 0x161c57d859f105a) (w 0x347458a8b069323 0xd442788fab15e6 0x2c2441685850342 0x22543c8858715f6)) (q (w 0x5341328f7f0b12 0x59c5658b1302ba 0x2bec7df859f105a 0x2fdc2c389911616) (w 0x3ec55644f18b0e 0x26465718af28b3f 0x6a40a685671625 0xe645cc877f0fca)))) (q (q (q (w 0x2c7c5fb8895069e 0x59c0d08b0915f6 0x161c1328589105a 0x1dfe1cc8a6a8b0f) (w 0x39540b385870f21 0x13c60d084f10a42 0x3eac2c483570e01 0x2c245fb82651f7e)) (q (w 0x14343cf8ad08b0f 0x28522c4c1a1138a 0x6847b784c3087a 0x2a7c584470189e2) (w 0x30840d0479f9f7e 0x1e424decafb02ce 0x26f47bf81670f3e 0x28dc2c4870117ee))) (q (q (w 0x162451b8701163e 0x6a46418a768e03 0x1e7c51c87de8f3f 0x59c0ec81a91906) (w 0x6a40ec8fb30342 0x1e7e64181670342 0x22a43ef8a691671 0x34745878fb314ee)) (q (w 0x1e7c4d7814d0a0a 0x16242c281670342 0x320c3808587146e 0x1e7e0d48ab88b0f) (w 0x6442a280d301e1 0xeec3cf886f029a 0x100449c893d113e 0x320c2c3821b0432)))))) (q (q (q (q (q (w 0x28dc2c48167079a 0x3eea069c1670f22 0x1e443e9869d1906 0x1c0406987d50fa2) (w 0xd3c52b40d382ce 0x2c240b383c3033e 0x2c7c6d589bd1efe 0x162451b8dab17ee)) (q (w 0x34e0b383c701a6 0x1254259458794a2 0x16160d085850b13 0x28dc5e38c8d160d) (w 0x2fdc0d0814d1efe 0x2c2c0b383c3033e 0x161c0698afb0b0a 0x2b842594167905a))) (q (q (w 0x13c40d080d302ce 0x34e416858715f6 0x1f7a0b3cb0f1535 0x1c120cfc7bb0382) (w 0x2b5c43a41a181a6 0x1c3c383895489e3 0x23c439189168b0b 0x3d2448b4587929e)) (q (w 0x22f409f88ae8e03 0x1e4644888b30fc2 0x1e7e72086471291 0x243a416c7031151) (w 0x32943ef486f9e6e 0x226444a88a31156 0x1c042c349399006 0x22f46a688c48b0f)))) (q (q (q (w 0x1c0645f87e11166 0x2626504870d1311 0x254a4decdcd0e45 0x1e324e2c7070e12) (w 0x1c123c6c1b9035e 0x39944044a15860a 0x34c5d14a37901a 0x29763c2880e94a3)) (q (w 0x3c3c3e38dd1101d 0x29de1a889a894d3 0x22f254dcf8d11c1 0x22ca54fc91f037a) (w 0xe647534ab9837a 0x2b2e14e8abb915e 0x238445781d10f35 0x24843bf891e959b))) (q (q (w 0x34c2cb477f916a 0x2ae655c880c95a3 0x207a57dca9f102d 0x301c3e04b058f0a) (w 0x1434287870d11de 0x2c1e47088f1115e 0x3004447870312b5 0x245c4c488b29613)) (q (w 0x253c4c488bc9617 0x3f0c64b8b0b137a 0x26262a5859b0a16 0x325c3e081c10fc9) (w 0x2394457850f0a16 0xb3c4ca4b0b91c2 0x20340d787e8961f 0x201258ac9bd1627))))) (q (q (q (q (w 0x2c7e3f087bd0356 0x2c5440b81af0fe1 0x142c7e18c97163e 0x2c562a5859b0a1e) (w 0x247c6e08b45101d 0x2c2c2a58b15120e 0x6d43d84b1581a6 0x23c454488ee968b)) (q (w 0x2ee2544c0d31bd6 0x2e6c3ee4b9981a6 0x21f25d1c7f70f62 0x4fc48a87c51736) (w 0x4fc3fb4bb99746 0x2ee65dc8707122a 0x2fde06989c50e09 0x22ca5d4c0d31751))) (q (q (w 0x73c3e64c0799ae 0x34c2ca4c0f917a 0x22cc1cc886e983b 0x2cb60698b2c90df) (w 0x2e4a610c1bd0229 0x27e42bb4b9381a6 0x308e55f85af08d2 0x26f44a687071725)) (q (w 0x30be2df8d62937b 0x313e1fb83f90ae1 0x1e82646c0d319f5 0x32967d387c70396) (w 0x32ee457864d1179 0x332e487864d11bd 0x247a66bce9d11c1 0x32ec66b864d1d3a)))) (q (q (q (w 0x2ae44834cd79c6e 0x16bc2348fa899b3 0x118c5d94cfb957e 0x22bc32888ba9767) (w 0x237c328890c9a9b 0x358e2d28f769ab3 0xdd46d5c9bb0341 0x37461e080789b5b)) (q (w 0x3956231846915b1 0x37460698deb1ba1 0x15c2733c3751ce9 0xbdc5d94ea79caa) (w 0x2cce0698b329e1f 0x23a2501c0d31405 0x355a3cfce410f3e 0x396a720c21b0b7e))) (q (q (w 0x23c00a4f3785a2 0x252409f87f29e93 0x22fc5e788b4827f 0x3dde0698399115e) (w 0x3dfe384870d117d 0x30b6231846b1859 0x20627c6c1b70229 0x16144ad4d1b9a36)) (q (w 0x3ea664687ae9f4f 0x384a583cb0b160d 0x152c34487911906 0x37a23c8cc2306ea) (w 0x4fc1cc82cf1906 0xf2403c87910e02 0x1434287859b0a96 0x34c2c78c23160e))))))) (q (q (q (q (q (q (w 0x2c1c58a8988827f 0x1c061ba89bb0b1e 0x4fc380879f1725 0x4fe611850d13d6) (w 0x22cc3f4835f14ad 0x143409f89150f8a 0x280c496413f8a1e 0x239450e8abf0952)) (q (w 0x4fc6c285c31216 0x142c594413f8a96 0x1e460d78b448e03 0x27ac38089611725) (w 0x7044d347018a1a 0x1f1445987e906be 0xffc2348701122a 0x143c2cd84e30aee))) (q (q (w 0x4fe09f850d13d6 0x239459f8c2f1259 0x4fc6c2856f1216 0x2a2209fc50d13d6) (w 0x26f2380c3751376 0x17945a4490b8786 0x242c4878bf71772 0x15dc6f583ff0e02)) (q (w 0x138c4dd854b1846 0x1e4287850d0b36 0x34c1ba813f0782 0x39042638310827f) (w 0x2582380c21b143a 0x26265c9890b95b2 0x26264c48ad91389 0xd5c4d18ad91221)))) (q (q (q (w 0x1f14486870710fa 0x4fc2348989122a 0x142c3808d8515ea 0xdd42cd850d0a1e) (w 0x179475686bc827f 0x2aec47788af0cda 0x118c1ba89bb0a96 0xa74271857108d2)) (q (w 0x399a380c13f19f6 0x262609f80d3053a 0x195466b83c900f1 0x1c0409f8cfb1312) (w 0x3a8443e470181a6 0x22cc48a866d0bca 0x118c2a5870110de 0xa74271857108d2))) (q (q (w 0x2482380c13f19f6 0x29ac77d486f9e66 0x2f3c4a44989983a 0x2b2c7bb877f1312) (w 0x33ec38085151836 0xffc1ba89bb0a96 0xa74271857108c6 0x2e4a380c0d3027e)) (q (w 0xa740d0477f853a 0x118c1ff8ad912c2 0x313c1ba89bb08d2 0x1c0409f84e30ae2) (w 0x22bc5d787c09313 0xc143bf49bd91c2 0x241a3bfc13f0e02 0x1dfc3e288b3175e))))) (q (q (q (q (w 0x145409f829d0a96 0x16523bfc0d31312 0x34c4de4a579f06 0x1a2415a8078937b) (w 0x34c4b086550c46 0xa7428a89bd0342 0x26243bf854b1376 0x118c234845d0e02)) (q (w 0xdd4271813f0ae2 0x152c1e18a5c8e03 0x241c470891f0872 0x1dfc3858dac8eff) (w 0x1c046e8813f0e02 0x1f045eb88088eff 0x3c3c53485949313 0x6824dec0d30a96))) (q (q (w 0xdd44dd826b1216 0x1e412b89669217 0xf043d08623057e 0x1c244908f0f0d12) (w 0x3d7c1e1880f0342 0x33ec22e83751376 0x15c423184690efe 0x34c38084e3027e)) (q (w 0x2626069898894bb 0x32c43e781b71031 0x26244de80d30b2a 0xf0c2a585150e16) (w 0x33ec4858a5d1376 0x15c41ff846308d2 0x1dfc271813f189e 0x223a09fc3750e02)))) (q (q (q (w 0x16144aa89a306ae 0x161c6118e55128e 0x361457a895b0faa 0x152c286850f0a16) (w 0x223a2c2c13f127a 0x161e4ad866d158e 0x161c380ccb112a9 0xa7447883751376)) (q (w 0x24f45778927118a 0x4fc271857108d2 0x2ebc3ea45878b0a 0x231414e85870a2a) (w 0x161409f89270a96 0xf0c582458781a6 0x245c4a784390a96 0x19440d0477f91e2))) (q (q (w 0x31da4c4c8f11217 0x188c15f89f10106 0x1c5478786890f5e 0x249c57789891dba) (w 0x1944234893d16ca 0x1dfc67d894711e2 0x161462785710b0e 0xdd44dd84e3027e)) (q (w 0x20240dc879a827f 0x170442a4585915e 0x247a2c3c5bf042a 0x6bc407477f981e) (w 0x262676188b50fd6 0x26f6470864d123d 0x25fa4f8c2e9144d 0x1b6c528497f81a6)))))) (q (q (q (q (q (w 0x1d5252ec4a914a3 0x73445a4a898122 0x3ad445741cd994a 0x26364c688be9577) (w 0x2312565cf010b29 0x27ae4f5895b0e26 0x22f43f08b471009 0x1c0c7414b05915e)) (q (w 0xafc58283db190e 0x2c164f5854b1766 0x2e1a583c0d31429 0x22a444887bb033e) (w 0x1eca0cfc8ab0fbe 0x2c7c3c88ba30382 0xf1c5a48b050bca 0x15dc0cf83ff13d6))) (q (q (w 0x4fc271859b0a1e 0x27ac382419f8ae6 0x1f5a585c0d3160b 0x2c2a58ac7b30382) (w 0x1e4458a4b298f3e 0x36045944791963e 0x364c40c419f833e 0x359472a8af4962b)) (q (w 0x25844f58daa963f 0x15cc0cf8c23163e 0x25843824b299a2e 0x34c4b08b04968b) (w 0x15cc0cf8c23163e 0x3e043ea4b059a2e 0x3a944ad88c50a1e 0x211458f8b050d9a)))) (q (q (q (w 0x11a422e8b2913c2 0x67c61185050aee 0x23120cfcd170ae6 0x1e42582c7f9035e) (w 0x67c1e38b478a1e 0x2c2a0cfc5731652 0x243c3268b0b9b02 0x2032594c19f11be)) (q (w 0x211464881af078e 0x15dc234845d13c2 0x308c58f85051222 0x1fa445983ad1652) (w 0x27ac0cf89171132 0x67e2b98d17027e 0x67c09f83c31271 0x27164e28fa69273))) (q (q (w 0x67e0cf83bf1271 0x34c4e289611ce9 0x34c4e28b449273 0x2c7c1e389389653) (w 0x345c2b9819f1846 0x143c65a87d4968b 0x256c4a3888f044a 0x2d1459486cd1a5e)) (q (w 0x11a449c89e1108a 0x2c7c282857708ba 0x67c61185731a2e 0x143c5cd87c49273) (w 0x2434488887d0bce 0x2c7c4e28939122a 0x15cc68b819f1846 0x245c38688b2833f))))) (q (q (q (q (w 0x1f9408988089273 0x1fc40898816963f 0x34c2998b1f0872 0x1f3c1a788888a67) (w 0x25246048818963f 0x8943c94b2981a6 0x2a3c43a4b458f4a 0x67a5c3cce91176)) (q (w 0x306a0cfc5730a1a 0x138c295857107fe 0xf1444c4573989e 0x100c1e2889e9737) (w 0x2e8e2b6856f0d3e 0x36041e48cef1005 0x228c5d1889b1122 0x2e8e09f819f112a))) (q (q (w 0x23845d7cb3f123d 0x2f3e7e18c1a9773 0x100a5d1c3c51745 0x15b42b7869f0b0e) (w 0x2f5e7d488f08adb 0x302644a8b3f1145 0x34c03c8deb0e09 0xa7460e8bb8981f)) (q (w 0x152c0cf8ba30ada 0x15c423185729837 0x6822b9c4e30a2a 0x24e44878c238c9a) (w 0x306e6c08c1b11be 0x2ee2604c29d1811 0x2a6a5dcc56d053a 0x6f47324c77878e)))) (q (q (q (w 0x321c59f88bc990f 0x31dc14e8bb9078e 0x306c09f856d1812 0x2ae25dcc19f1746) (w 0x2ee444c8907078e 0x4fc5d18c1b0ada 0x36045834ba3833e 0x27ac6074b0793d6)) (q (w 0x2c1e5d18b069773 0x3604069829d1429 0x21e41c687c0942b 0x203a1c6c8e1115e) (w 0x302648e887f1d1a 0x33a445d8e5b10e9 0x2c1c2868a14981f 0x2cfc54f4a159746))) (q (q (w 0x2cfa51bca9b146e 0x228c45588a90e0e 0x2c1e1df813f112a 0x15b42b94ba3942a) (w 0x15c47878b608adb 0x193421c850d1136 0x34c44a88a300f2 0x238438588f08ae7)) (q (w 0x27e41df857296c3 0x4fc1e0856d0b62 0x15b650a819f1746 0x15b42b9c3bf1131) (w 0x2c6a2b6ca15027e 0x229450184a91ac6 0x152c44a88a31156 0x2e8e0a78206942b)))))))) (q (q (q (q (q (q (q (w 0x15b45dc83c51429 0x322250ac13f1b02 0x2d0410e876f05aa 0x10e4535848b074e) (w 0x22ac44888a51136 0x209c44a88a3113a 0x8ac7254b418b8e 0x104c11785e28457)) (q (w 0x152c1e28b409773 0x14342b6813f0cf2 0x73c5274b41942a 0x2e8e0a98ba29837) (w 0x3b9a437c86f124d 0x229444d8079059e 0x225445188ab1122 0x32bc4c54c8781a6))) (q (q (w 0x1f1c0da88b51242 0x262e52b88b5101e 0x145414e8079078e 0x14345a08c8701a6) (w 0x15b409f854b142a 0xf1438b885e94af 0x18a4585850d120e 0x2264459890f1222)) (q (w 0x4fc52b88df122e 0x2c1c52bc56d0f3e 0x2c1e52b813f0ae6 0xf0c44a8ee90b6d) (w 0x226c21c83c119c2 0xefc44a88a3114a 0x295c58385730a1a 0x22aa2b9c56d027e)))) (q (q (q (w 0x152c44a88a31406 0x295c1df8a1494af 0x16c44fc8bd30952 0x3cd250ac13f0ae6) (w 0x396c43e4a5786ce 0x203442f808b059e 0xefc45983c7078a 0x237c44c890d1222)) (q (w 0x15cc2b6813f142a 0x228c3848b3e942b 0x2c1e45588a5112a 0x231250ac50d1429) (w 0x1652585cf7f19ce 0x34c58588e118ee 0xf1c51b8594967f 0x2cfc0698b0b175e))) (q (q (w 0x285409f8b070a96 0x4fc58383bf0ada 0x4fc5cd85958ada 0x396c045880c942b) (w 0x22cc167887d078e 0x243409f889911be 0x244450a885f077e 0x15b42b985951132)) (q (w 0x227c6c2456d827e 0x22a43838e748ae7 0x15b467d8f9d1156 0x67c2b980d3027e) (w 0x11744f04573827e 0x308440f459588d2 0x36124f0c8c5124e 0x67c2b7856d185e))))) (q (q (q (q (w 0x28560dc8814833f 0x391251bc35115a9 0x138c7534ad581a6 0x15b40cf8cfb189e) (w 0x25841358704960f 0x27844784b3f81a6 0xf1c59f86cd1d4a 0x15b467d85730a96)) (q (w 0x15cc1df819f160e 0xffc20085708ae7 0x1434200c19f0ae6 0x188c15f8dde8ae7) (w 0x278622e84691766 0x4fc4dd8f9d0e09 0x15cc14e856d19f6 0x2b2c604470581a6))) (q (q (w 0xa745c38515071a 0xf1c12b80d31c8e 0x152c5d98623057e 0x165403c845d08d2) (w 0x22221c6c0d30ae2 0x262a565c941044a 0xa742a583c70a2a 0x10041c680d300f2)) (q (w 0x138c2b887050b2a 0xe362b6857319f6 0x26ec7ce8b331135 0x15cc67d813f1156) (w 0x393c49344018ada 0xefc20045739dba 0x1b8c1ed438d871a 0xb3c1e38ab90e2e)))) (q (q (q (w 0x278448844019166 0x217c11281a10802 0x100632888990b2a 0x243420084e30ae1) (w 0x24e40cf8cfb120e 0x4fc48b88df0ada 0x22641df838d10fa 0x63209fc13f071a)) (q (w 0x6ec646419f8246 0x10060698dc8871b 0x7563cb8acf03a9 0x15b63eb81c50f1d) (w 0x20722cacabb11c1 0x2002371c925037a 0x2982382c87f037a 0x333c3c94717844a))) (q (q (w 0x1636179858c90bf 0x1b5e06986d71739 0x23ba2b6c78d0ad9 0x19344a6478d9586) (w 0x19344a7498b91de 0x11cc2cb49e191e2 0x11ce069853701a6 0x1662279c0d309e5)) (q (w 0x34c27b453781a6 0x13e606984f889ef 0x14e227ac0d309e9 0x34c23f453981a6) (w 0x1206069848088ff 0x120a23dc0d308f5 0x34c5fe448381a6 0x16660698c4a8b2f)))))) (q (q (q (q (q (w 0x32223cc0d308f1 0x34c4ff40c981a6 0x2aee0698b7e93ff 0x218a53ac0d314e9) (w 0x34c03c486381a6 0x2b0e0698d4080f3 0x2d8a583c0d318f9 0x34c6a74b3381a6)) (q (w 0x2c5e0698b16967f 0x2e0229ac0d30a69 0x34c5784b4181a6 0x2cee0698b3a95e3) (w 0x2dda5b1c0d31e35 0x34c7154b7781a6 0x2e060698bf096ff 0x317232dc0d30cb5))) (q (q (w 0x34c2ba4b8781a6 0x15d63058e1081a7 0x17bc2ed8cab0b59 0x162c5ba84051286) (w 0x1f4407c88ed126a 0x23040f0881b03e6 0x2402305c9590e1a 0x182e3058b9b8a1a)) (q (w 0x162c5cec3c31035 0x1f445cf89430812 0x168c57c852108d2 0x1c3446088ed126a) (w 0x182e3058b9b12b2 0x182e3058935186d 0x84c2fd836910ad 0x350c125847c86d3)))) (q (q (q (w 0x16c42f78e110cea 0x22ea23ec63b0c6a 0x172e37d8d010b96 0x35ac44785cf128d) (w 0x1bec2e5870d120a 0x1c341e48f4290af 0x143442b80790b96 0x188a2e5c5a50a42)) (q (w 0x81c220846f00a6 0xf0c04d809d006e 0x10c56d830d0466 0x172c17b82e705da) (w 0x16c42f285fb082a 0x11f43398b9f0cda 0x1a543488a5b15f2 0x148428e850d143a))) (q (q (w 0x373c2f688008087 0x21ec55389f280a7 0x2114612805309ea 0x1bec17b82e70786) (w 0x148428e850d0cae 0x1c34458409d857e 0x35ac2794233920a 0xb9c3868b4c85cf)) (q (w 0x18d4339809d0466 0x296c28685b11956 0x13d204ec5bf15f2 0x1ef443a82e781f6) (w 0x1f54173888e882b 0x350c11984150e1a 0x2745cf85ef0c76 0x14342df8a5b15f2))))) (q (q (q (q (w 0x27602184a90a42 0xf2a173c50d1ed5 0x2b6c17c830b03be 0xf1c0fb441587d2) (w 0xbbc18880f1032a 0x3f020fbc2170526 0xca419582e90792 0xfa40fb8adb082a)) (q (w 0x2df429f86730bf6 0x37c290845f08c2 0x7de7e18af90b46 0x674132805309e9) (w 0x31940fb85470712 0x14847e185a315f2 0x197c02186930952 0x36a2021c50d013a))) (q (q (w 0x296c6b38a2507ca 0x21d2021c5210086 0x1f5204ec88f0e1a 0x22ea0cec7bd0e1a) (w 0x22e20fbc9470e1a 0x13ca195c93d0e1a 0x15545cc44158952 0x11f607d84f688c3)) (q (w 0x2722e5c4a909e9 0x1784202809d88fa 0x8cc3ea88510486 0x17b667c83cd0e1a) (w 0x1014422c47d10e9 0xbcc2f082330f7a 0x362417348578486 0x148428685ed10ae)))) (q (q (q (w 0x10c35f8cf90d56 0x171452d8af9143e 0x2112173c0430d7e 0xbcc11987bd1a02) (w 0x102423e88248bdb 0x1ed400980111b6a 0x17b441a800d0eba 0x35ac23e888e8bdb)) (q (w 0xf3438682330faa 0x342c336863b0bda 0x14842868a5b15f2 0x18ee21c84608bdb) (w 0x1c3447880830f5d 0xb9c2f647b59cc6 0x10c35f86ab0b8a 0x10c2e286bf1956))) (q (q (w 0xb9e17684b48087 0x17b632f86ab1d9d 0x2116478870d115d 0x215e40f870d1009) (w 0x10e30585170085 0x2114204809d0339 0x14845cf823303ee 0x10c1958af908d2)) (q (w 0x276021859b0a1a 0x2a620fbcbb30805 0x2e7c2f685b1184a 0x11a415f82f705e6) (w 0x2d9417384030d12 0xf0403c8fc30786 0x145c305809d0df6 0x10c2cd851d0a1a))))))) (q (q (q (q (q (q (w 0x166c7e18ae28bdb 0x10e021851d0bda 0x14342cdcae31ea5 0xf841f18bb50a2e) (w 0x3ef420145ed944a 0xfac2d0859d0ce6 0x182c1f4859a8c17 0x17b428b850d0a3a)) (q (w 0x166e0218679144a 0x359c5da8ae317e5 0xf962cd83e707ca 0x24fa1f3c43708fd) (w 0x2cca2cdc8a1132a 0x207c40184b10aaa 0x21f22f6c80d0fae 0x1fa448b83a31486))) (q (q (w 0x7b402185ed1b76 0x10a305c3e503c2 0x182c44c4a1f9852 0x44c3ea460b87ca) (w 0x12c450f80f90f62 0x7b40f085ed0c16 0x17b61f2804303e6 0x1e2305c50d04c9)) (q (w 0x17b43054a1f8782 0x182e6f9879c8bdb 0x21422f6c3bf0bd9 0x23fa553ceb30e12) (w 0x24443f988190b06 0xd4c1a045838e12 0x2df62a88958969b 0x229a5ccc3c91035)))) (q (q (q (w 0xf2403c4b9b878e 0x2ed62a58ad0975f 0x1e25f8c06d031d 0xf044604bfd878a) (w 0x30be1e188c09813 0x2562625ca390fe9 0x116c2514c5d934e 0x2e7c14b8b428947)) (q (w 0x31de31b8d36852f 0x682120c2410bd5 0x23b432a83c71dea 0x206c38c83c910da) (w 0x20cc05e45eb837a 0x321e32481a098fb 0x31f609080ef18f9 0xedc0bf8ab719d5))) (q (q (w 0x1c546434ab78772 0x30be2f58c2e8e2b 0x2ec78882f119d5 0x3246090812301da) (w 0x230417b871512a1 0xf40938f2a8e2b 0x302443687150176 0x15c0a981551dfa)) (q (w 0x1f44460893500da 0xd8467547158f56 0x2f457781969813 0x23b2657c9351922) (w 0xefc0b54ccf9962 0x379c19c4cd78a5a 0x335c4898157062e 0xbc467583611a42))))) (q (q (q (q (w 0x5ec03a8073156e 0xd9c6044cd78fea 0x1cc66b83eb1813 0xac0128ab7195e) (w 0x230406a87150ebe 0x1c563fa87ab0fa2 0x2ade2a28b5d1225 0x2d4216852509ba)) (q (w 0x9408580c3090a 0x96385858f126a 0x30c06c8485156d 0x1c2c012803d0ebe) (w 0xedc0c58ceb12b2 0x302403a806d07d6 0xefc18b402580e6 0x138c357833901ae))) (q (q (w 0x3b41db8d211e4e 0x302401282f119d6 0x963fa807300ea 0xedc67582f11cf5) (w 0x94648818d0772 0x375448940258fea 0x23b431185471296 0x16c4a88a3510da)) (q (w 0x1d7c419809100b2 0x3aa406680ef01e6 0x25640158935018a 0x13dc23b88ec819b) (w 0x244c2a887850342 0x36408285451202 0x334027818b0ebe 0x33ac4ac803d0e16)))) (q (q (q (w 0xfac45383b71de6 0x302401580f51e42 0x33ac0768c30809f 0x13e02780a905e2) (w 0x1cc1dc819f1e21 0x1fd438a8025009e 0x6ec0d887d10f56 0x6a4617881b036e)) (q (w 0x1002012c5eb1182 0x254447686471dea 0x255c0628833077e 0x6341b584eb025a) (w 0x1cc1dc8f110326 0x2542027c93505d6 0x3144198ef5199e 0x33ac1788a57007a))) (q (q (w 0x13c49a80ef01da 0x63401e8f12819b 0x13c60480cd026a 0x61c7bd8cea819b) (w 0x33aa0cfcc0901da 0x4d401e80b31eae 0x13c60480cd033e 0x6ec0d887ab0fea)) (q (w 0x23040d483c31036 0x4d2027c0250bd6 0x5fc0bd83eb0166 0x67e57780c4819b) (w 0x67a357cc8710d9 0x4c449a81970266 0xbac03983b91e22 0x5f474d8cea8e2b)))))) (q (q (q (q (w 0x333a3afcc09076e 0x65c01f87591c0e 0x254467580ed026a 0x1d7c1f582f705e2) (w 0x1fd438a8c09019a 0x24d40dd81b10f56 0x942f588c10352 0x17ac4608b9d009e)) (q (w 0x1f440db8b9c804b 0x962f588c1004a 0x65a027c1810179 0x1a242d140cd816e) (w 0x17ae17b84a10303 0x159c70383c10d5d 0x1c3c0d047158b46 0x381a3afc95712a2))) (q (q (w 0x191c3af8ef51a8e 0x347457784dd11da 0x944918c0b15f2 0x1c3c38a8951126a) (w 0x2be44ab85eb12a2 0x248c0d489351816 0x19540d045eb804a 0x1eac0d98b9c8e2b)) (q (w 0x250a2f5c7d10bd6 0x120410f85c90bc2 0xb446e282af198a 0x172647686470f56) (w 0x17ae2f58f711739 0x2e723afce25055d 0x1a2417b87ab035a 0x24d42d18c970fea)))) (q (q (q (w 0x9449181a908da 0x248c49a85890bd6 0x6822c4c5eb004a 0x3bd45d445eb8c8e) (w 0x21b432483bf12b2 0x16262c489510782 0x23044ac870d0341 0x7144dc87f48f0b)) (q (w 0x23040128923126a 0x1aba4a5c7ab0b12 0x206c1e383c91dea 0x24d454087f5035e) (w 0x256438680251246 0x1abe4a585891182 0x11a43368ac71115 0x128429089570966))) (q (q (w 0x1abc4a889590e1a 0x230449a80251246 0x381a357c94b0b12 0x3124a5c6d116ce) (w 0x1d451ac18f025e 0x248c49a8bc6956f 0x1722563c6af004a 0x32cc24085e5080a)) (q (w 0x254473088ed1b8a 0x12cc4ab84950e26 0x24d42d184850a42 0x21b435780251246) (w 0x6e440d81a90792 0x16244608ac70f56 0xb93 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(14,10847144907794660253719),(18,133048558166049),(20,1094503917570736158),(26,8892398125847945208020),(33,1121528813466951794),(39,547232367410423296172934414472),(41,117658348617751),(50,12953460790),(60,1425454),(61,544755279439118145865691332752),(66,122406174417886809864421391),(67,1085491220019675281),(77,95668115996815),(78,9187564039925497077874),(90,136904500150425),(95,62871116281940435107168392),(100,12470512453669039538246),(102,544756790596415182150296567953),(103,8117414157133615882380),(105,62128916783121),(121,121508719665298),(137,562999986703556637),(138,508960090381475872),(159,133605495619799),(177,837756402579759239),(178,981886983952629915),(179,702645114417717281),(187,53199119357155448965939336),(192,1085491219214500000),(194,7084387477404552478753),(206,105563317870616),(207,68916925971635947659427976),(208,8590934126),(210,8855274904080005603375),(225,711654513232846881),(227,864776900026572833),(230,1008911879848984609),(234,594269252609481766774331793446),(237,1035946125889290383),(251,8892357585753307938992),(256,1026919682631073959),(257,94018043199622),(258,98416089710726),(259,124804368777350),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(270,194621209362531),(275,10847144907794660253702),(276,10847144912192706764806),(277,1121523314097250473),(280,95668787273862),(281,117660630130774),(282,4058639506978097152017),(288,297137347494716231541116469282),(291,102265185591326),(304,2150183021712667094620374800023562),(305,10994736881380184383498),(306,14362820694),(309,16644833409),(314,837765199746654346),(315,1053944579064430763),(316,1053937981860438154),(317,963817603619627039),(324,8929215044004330766538),(328,1067478468093370536),(331,1121528813870252205),(334,15033958529),(338,4095429416182511689750),(348,11879637135),(362,123616834470152191827386402),(366,2271877479334687806636249575604240),(371,9187564032779745763501),(381,8855301948225745174700),(386,15705358447),(387,11289920815357093109778),(392,102266662445202),(393,133053390684339),(394,133052988022930),(395,133053390676114),(401,2596455474971368957985307295809602),(405,15369502849),(429,563016478237302816),(430,170161456641856318416019719584051330777122),(436,1121529364297031849),(438,1121498023584800846),(445,37178933357983199677308966),(454,4722803382616336883729),(462,562982392705753130),(498,9187564039927309541505),(499,914291202865094670),(506,14794739153262386675778),(512,67078330368097),(518,1053910488633172043),(520,8302021236950171861131),(522,14160683078),(527,891353100192628361903986769958),(533,1121530463943221474),(538,7121294485151041167390),(541,12175328519691929477130),(548,1053962723422060682),(560,562999986166915101),(566,15101141145),(569,2596450520188270024089781601042458),(572,8295777898883607280199393268129810),(573,360331405865566222),(574,47833453879321),(575,495439944778072078),(576,495439944778039310),(577,495439394686681102),(593,1080987069898645704),(597,16617195862012035674647215093927985158),(599,106994436563929452900040754),(601,125359426732185),(602,9187564032779745624237),(615,1089992620221554834),(617,73450656238788712510881960),(619,1382812280044708729097662321852305690207780898),(624,133605831123122),(630,8892344068353730928655),(632,1116998270905221177),(633,5839142982),(634,5839142934),(635,5839044630),(636,47834259308566),(665,579403696711379914532376502354),(666,601692661014597148005957599258),(667,70375254392864),(668,549489187821797402),(681,123159933321309),(685,122408351372412926619615298),(686,123314123386407213708361757),(694,711654512695713825),(697,16107962497),(698,9187568552323835166900),(701,73446855664506345412321311),(702,499952891126800416),(703,544988886527975456),(704,4612122917624390869009),(705,594277113210069647300978778227),(706,864777999538044961),(707,15504023726),(708,133053859905569),(709,47833453682713),(710,8892357570357997478059),(712,869293696008462390),(713,1085473625149415478),(714,1008911880116879393),(715,68727195156545),(716,68727597850734),(717,70730646787455322119593998),(719,4243142982560129671193),(724,1085491220019667089),(725,194621209395299),(726,16242262243),(728,15705358563),(729,16242229475),(730,562985691509096496),(731,508960089509019662),(734,8590925925),(740,133051175551009),(741,14160683030),(743,4058752127206894788655),(744,9187564045425673085073),(747,105563787100206),(756,108808046676798829472038984),(757,70376932384847),(758,9187564039925564448897),(766,8892380107599735521449),(767,1117024664621465800),(768,1080992019110232232),(769,1117020816129196200),(770,1117024664621220008),(773,7895918111459421577231),(776,486447588594638895),(777,8670987639222433071242),(789,297137346941367964621597106216),(790,8892357587952868188320),(791,277331515939561726010775109666),(792,13429788191944845393964),(793,13429788193594314154028),(796,71032730754029767500349595),(797,4612167953620597694493),(798,131957302050988),(799,130307833176236),(800,131957301805228),(813,38690127742182207290540064),(815,9003105606939157643476),(835,4612235524110098776114),(836,132505983910064),(847,1085496168560730313),(848,1080993118353596618),(849,13724918087124272185396),(850,14905523218638552064018),(851,10884029392041627942946),(856,134706416484532),(857,136355885252788),(872,16242262139),(873,4243192539750297198647),(875,481935743771099215),(878,117572611304058400652607546),(881,9150593953745940783137),(883,9187505493131415257245),(891,9187564043773251289260),(894,1080980472493310064),(896,1080932088477917263),(897,544971292731113504),(898,1008893182312103969),(906,70376932106287),(907,3800281511003024515097),(909,14351864145614343323654),(910,576527280541982745),(911,14315123789751604543522),(912,2312442300355490579888528234397714),(913,481935743771074586),(914,15089733908562725388294),(915,15089887040847405711394),(920,3318037),(922,15436054639),(923,14647165183078376472610),(924,14794739135668052885538),(925,14499591248083033849922),(926,3187043),(927,16309330098),(928,517946946456272922),(930,3350823),(931,3186987),(933,8412701696994047139994),(935,3186995),(937,8966176092743229816966),(938,58034269170230913495998497),(939,8892267458775312760857),(940,1026942225773822109),(941,614082944101024231350946201632),(942,1035926881885814886),(943,18278913346428877290350811951474761742),(944,15052993570294320398402),(945,1008911880251637793),(948,3187027),(949,1080944184179867760),(950,702641815480746012),(952,909366),(957,1116991675178483832),(959,8634085138375918829601),(960,129206173704365),(961,37178785865093753489162280),(962,1089976671128141934),(963,508942495175229478),(964,1090000867430719627),(966,136355683147854),(968,864778000343957537),(975,16108044399),(986,864770301949763599),(1004,576514083919224849),(1005,86865042857999),(1022,68725987041312),(1023,1058472916629209118),(1040,4722929499351238410332),(1042,80273610948662),(1044,837749804301860922),(1046,74960263297668294092652576),(1048,80273610948686),(1049,1085492868750647441),(1050,963869287847886934),(1052,981864992377716826),(1053,1008886590141939808),(1054,7822338331537795268742),(1055,47833453879327),(1056,1121528814071316649),(1058,12885958734),(1060,63475173277808086433841299),(1062,950357939344203914),(1064,98967590600828),(1066,1044962122310992040),(1067,105563720523806),(1069,129204025663563),(1071,43525498965726703066202143),(1072,614082944101024231350946103328),(1073,616566985867583820107105140768),(1074,1022377595532795942),(1075,111611974123661),(1076,95668787273871),(1079,1080992568462647392),(1080,614091710584585833374241325254),(1099,1121528812594897041),(1147,8892294512816187121750),(1157,70376932302927),(1180,119859653386330),(1189,1089994819244761211),(1198,864786795631353905),(1199,508960089509019718),(1200,16108011631),(1201,125358554357963),(1202,131956831797359),(1203,4058499894839557218321),(1204,4722659247634904252433),(1205,4058747620858488348719),(1206,9150621011627119288416),(1207,4722659249284238778385),(1208,4722875425365424341009),(1209,8412728727934975844506),(1210,1094503917638443206),(1211,125358755643545),(1212,136904500240588),(1213,576514083986341919),(1214,53331683188767),(1215,70376126898235),(1216,544971292731129894),(1217,74962256293719262832951494),(1218,98967590600758),(1219,4058747597217511890986),(1220,1008911880251736097),(1221,136355146301551),(1222,8855301932278463569979),(1223,8657838134),(1224,73450877644759643230740680),(1225,128657491705979),(1226,481917598943272974),(1227,131947905556534),(1228,1094477525801844870),(1229,74962293200719307437859016),(1230,136355885326521),(1231,8043744303020015943879),(1232,4464621033075656671270),(1233,576527280341049400),(1234,102266997989522),(1235,4722929468561154310176),(1236,4612122903329330626591),(1237,711647911263723535),(1238,129206643695786),(1239,8412728728488691105946),(1240,12952387614),(1241,4612230989720387510304),(1242,963850593868234838),(1243,4722803382616404000799),(1244,1026944424930943129),(1245,14631256187),(1246,128657893744736),(1247,80273610948732),(1248,864771402066083904),(1249,1085496718383489169),(1250,16644964481),(1251,1035951066040360999),(1252,2028404386284037923462673126735878),(1253,1085497268072161425),(1254,517946396431925270),(1255,1117010368217661497),(1256,1117015865775882297),(1257,4722929496602459209788),(1258,14315123807345938333762),(1259,131951999442974),(1260,105560700477504),(1261,131954281144384),(1262,10670784566),(1263,11031603344631304355874),(1264,15704490095),(1265,8966176093294126874824),(1266,1094504467595583658),(1267,127558852821206),(1268,86870076629022),(1269,16644571265),(1270,1121524408642306150),(1271,68727597850680),(1272,1085494517279613073),(1273,9187528005075795230806),(1274,307042983687456028022492430370),(1275,563016481593065532),(1276,133605831188693),(1277,131951596937240),(1278,1094495670428213395),(1279,70376462598235),(1280,74962034730089907481411631),(1281,4612167954171159003215),(1282,126454441304094),(1283,128653464559646),(1284,85766269542459),(1285,8892389116998885998797),(1286,134706416558269),(1287,1053928081825734717),(1288,105560565874735),(1289,105564794118208),(1290,8486213898726973644817),(1291,7084346957107501006992),(1292,436884902009765920),(1293,66196252509633430609363084),(1294,16309330130),(1295,1581102),(1296,132505111175335),(1297,7895715423638069624864),(1298,16711983288),(1299,1085494517279621265),(1300,131957100232815),(1301,132502963200105),(1302,1053965465556877359),(1303,1053965469784858720),(1304,1013429776415981724),(1305,129206173802669),(1306,4462645149058349939759838223540364),(1307,4928942482911477765839295332409382),(1308,562985691307573277),(1309,4612167936026263920666),(1310,136351858401432),(1311,136903626702872),(1312,33249260316405307319509009),(1313,517946946456313882),(1314,6494024117452704669832),(1315,72846525428928116719730856),(1316,1085496717511073962),(1317,136352328261805),(1318,1035947767102824487),(1319,4169256924873861890073),(1320,414381199000559647),(1321,130307833077932),(1322,4722929492202868924445),(1323,7121285482350571135129),(1324,1049399193229869094),(1325,1085492869623087313),(1326,950310105017442335),(1327,1116979576859156510),(1328,252231818252902425),(1329,4538173794149170864150),(1330,596758434119136615022704508942),(1331,9150639008432972570679),(1332,1008893188151312417),(1333,563012083009683516),(1334,127558852616358),(1335,4501523500931586908202),(1336,8265127720761850642528),(1337,292764214899187734),(1338,5050916748228279694518374927654944),(1339,37783396411907901363773471),(1340,98410049232918),(1341,797207507151290400),(1342,1116976274834137143),(1343,9150639005139001606187),(1344,1026944420635943057),(1345,4243246591743059877926),(1346,127008760782983),(1347,7342299593926838247471),(1348,3894655970672827581642032573849633),(1349,990912328639144095),(1350,463901551636111382),(1351,4058747597217444741134),(1352,129207784136843),(1353,4501298320399858393117),(1354,986406529451647123),(1355,4464404830053214715921),(1356,71335294236765365886902286),(1357,1008911880251097121),(1358,4722659249284775673885),(1359,8634085138372831223839),(1360,517946396499173414),(1361,7084261359569871495198),(1362,4501523521823851372599),(1363,1080962878159519873),(1364,252231819058208793),(1365,544965794837291033),(1366,517946396499173398),(1367,1026944424931451095),(1368,1094495670428459155),(1369,1121528813870399654),(1370,9150269678076404564000),(1371,4462645157823652441288706662539409),(1372,8043645194133748531233),(1373,495447091603677254),(1374,1013424279126278301),(1375,8966180598543021744346),(1376,134698765328440),(1377,68726859243579),(1378,8080390061846948790396),(1380,62870636630567371377090700),(1381,1080990361922691111),(1382,1008911879311573025),(1383,1080969473349263407),(1384,576514084792041504),(1385,562982392370028573),(1386,126452428128303),(1387,1116998270905163831),(1388,74962293209726508034818248),(1389,1026919683100868776),(1390,1094495120404332698),(1391,14832771126),(1392,1058469622188712090),(1393,1026944424931451080),(1394,1058469622188753101),(1395,7084252354570109820987),(1396,4722659249833927499793),(1397,282280554205729115229634494482),(1398,125359158296776),(1399,15302631633),(1400,67077592064065),(1401,1094503367077224661),(1402,125359426822348),(1403,5030607092156847757017678348812336),(1404,136904500322508),(1405,8634085138376321482785),(1406,1013430876397363357),(1407,1053963273782313164),(1408,120410617782426),(1409,123709823721632),(1410,864776898683871263),(1411,68725986828317),(1412,1116928445675601952),(1413,16107700353),(1414,463901001544753174),(1415,4169446081556575019022),(1416,123617277192009961460531234),(1417,8043492070646436339745),(1418,594258976039025263973394268189),(1419,70375925309487),(1420,1630359),(1421,4612194984015730270287),(1422,1094498968963555482),(1423,1080947480969355321),(1424,1013430326775750810),(1425,67626475421728),(1426,118211594494102),(1427,783705503623798799),(1428,594281946847164126582698270749),(1429,116006731833366),(1430,121504625598496),(1431,4612235493320014839834),(1432,1013430876196315281),(1433,414381199000559645),(1434,1099011915513651410),(1435,4501275802401184669725),(1436,544971293066723360),(1437,67077793497153),(1438,1085497268139204777),(1439,66526963695648),(1440,70377133686843),(1441,1121528813870252208),(1442,1035907082286850064),(1443,8302003212652903628833),(1444,8892384613399460028624),(1445,62871485144761566481203340),(1446,247720522044088342),(1447,711654513233231905),(1448,8855504637700055998634),(1449,436884901942657053),(1450,576527827814703135),(1451,132506856513737),(1452,130306826453197),(1453,508966138500882511),(1455,8412701700842472407194),(1456,15033442382),(1457,1117025764601888878),(1458,125359158288584),(1459,8929282601297611768013),(1460,1360500644148759666802805451340250307138748450),(1461,8892267489016111112248),(1462,3800470679781707800623),(1463,576529478290464800),(1464,72846488431793401230016582),(1465,562982942729977882),(1466,56630687948822),(1467,576529478289981469),(1468,1121529913046376658),(1469,8892357587952868163744),(1470,1089933788496765019),(1471,14361845782),(1472,4612240025509494792224),(1473,55616491349509745386070151),(1474,136355885252797),(1475,8080583716080498516000),(1476,508942495779258400),(1477,136354475983053),(1478,8744238626131537256495),(1479,1117020815726657748),(1480,103916332540050),(1481,70377133686875),(1482,4611978784841914384401),(1483,1085497268072095913),(1484,133052651946014),(1485,133051578204218),(1487,1121528814205984976),(1488,716156463526002742),(1489,1022419930287661190),(1490,391843957598208031),(1491,2150183023526277184971203076702218),(1493,562999985160208413),(1494,1044962122311319752),(1495,1302574),(1496,37783433278374451018612767),(1497,132505983885488),(1498,995365892903272480),(1499,576529479901274216),(1500,1040455773166362759),(1501,2515308503280075497729613917339700),(1502,1085496168627699916),(1503,4612231017211802509372),(1504,517970588104056911),(1505,544988885588344857),(1506,47834258989081),(1507,1026944424863801489),(1508,990912328840241299),(1509,133055538421906),(1510,1013430876397363345),(1511,9187564044875917402320),(1512,1058466873409683661),(1513,1117026313418997970),(1514,66528239034471),(1515,5313238822156885524512),(1516,1058466323049701515),(1517,47834259185695),(1518,4058644027621698166801),(1519,1062978719844090060),(1520,1044962120431968425),(1521,851282595832750218),(1522,123159665287320),(1523,1085495068377874637),(1524,4722659247085215547417),(1525,544999333096251417),(1526,53332152991766),(1527,1117024664487215302),(1528,66496823744058005491163275),(1529,9187564041576979857568),(1530,1085481872358776937),(1531,1117024657372823662),(1532,1085496716772876464),(1533,4501442453732627988506),(1534,1531950),(1535,133606435250377),(1536,562985691509030944),(1537,576527830096666655),(1538,4243016880121228550169),(1539,8043645190835213647905),(1541,123708816728209),(1542,4722929468560415916061),(1543,8486367051900562833455),(1544,869298643206905910),(1545,74959230550247482564509726),(1546,127558852591655),(1547,16309305557),(1548,981886983818403975),(1549,4169401045560032878617),(1550,70375254491168),(1551,851246854389039136),(1552,4169401060405050613791),(1553,70376932335695),(1554,86871082655759),(1555,8966198612941531087050),(1556,63228026216470),(1557,5903674262249538740366),(1558,70428083376767420421308561),(1561,2271889873848535090615370251567138),(1562,9187568545176607219914),(1563,1121528813669064913),(1564,4612194960923368480800),(1565,481935193277063238),(1566,4612230989720387518496),(1567,119853277626400),(1568,62128917176352),(1569,132506990485703),(1570,544757697290793403921059741836),(1571,118211594018951),(1572,72846340947973834312122568),(1573,73145768033848692396458016),(1574,1094504467595583690),(1575,123160135155913),(1576,1022384193340588082),(1577,75264524628598619060306077),(1578,8634103168172088197320),(1579,1085494518957547718),(1580,1085494518957662409),(1581,1022384193407967282),(1582,73144734966614030322958368),(1583,74962366992199753001500882),(1584,1044962121573015718),(1585,495443793068769287),(1586,1085496717980950733),(1587,15704383542),(1588,127008761258150),(1589,716158662817660982),(1590,8412584596254762442891),(1591,968389381894381703),(1592,62871706699349633019265160),(1593,8966104026352293486731),(1594,1121523863249158325),(1595,9187564045425672847533),(1596,1058466873409265803),(1597,133055739748507),(1598,40047618158598491807209221849269518476),(1599,1094498968359354514),(1600,1053953924913266859),(1601,136349642924089),(1602,1094503917571096746),(1604,563012083009585200),(1605,576514084456497184),(1606,4722803382616336891921),(1607,102262970998838),(1609,123615100291544634567647238),(1610,107295856132375647535620130),(1611,1026944424931295389),(1612,133606435250389),(1613,8966176092744169734348),(1614,1121529913046163637),(1615,8929282601847367581901),(1616,1085497266528444587),(1617,869296444452053046),(1618,1008889889078911009),(1619,57128423418805974448898184),(1620,120960977551507),(1621,9187564045425740382433),(1622,114905475194911),(1624,67077793390671),(1626,544965794031984665),(1627,1008921229120831632),(1628,117570471193471488694116358),(1629,128655746261056),(1630,1080993112984207494),(1631,129207784546474),(1632,1035946125889290374),(1633,1094498968963571890),(1634,4722875446807444717585),(1635,8966135553749580988562),(1636,38690238422629056153649181),(1637,128657491091546),(1638,91812912316438),(1640,4612194960922563051549),(1641,8043748777478558138458),(1642,1040455772025503878),(1644,8265123235304366096417),(1645,8412701704141543784598),(1646,4169459592354651750414),(1647,62871706577752443885592712),(1649,8855274911783164182555),(1650,1085496717980573866),(1652,864777994169081871),(1654,837768498281513018),(1656,810742502202261534),(1657,213862662881379),(1658,864790096045736000),(1659,1117026313418776754),(1660,1085496168627437740),(1662,1040455773099180166),(1663,1094503917571063974),(1664,1035945574924869696),(1665,1094503917638443174),(1666,995415378779332754),(1667,9150670557278186635437),(1668,136355080093864),(1669,8892375604000980631728),(1670,8966153565944704819334),(1671,14362599510),(1672,56630687883318),(1673,127006881923171),(1674,436896997308817433),(1676,8375371309099063795754),(1677,8855491084563197567006),(1678,1026944424327389329),(1679,130307766091985),(1680,136902889349273),(1681,1085496716369961130),(1682,1085496717980590253),(1683,990912328102027403),(1684,1058466873409249419),(1685,4722875446807511826479),(1686,123159598211216),(1687,8302030238648714092574),(1688,1085494518957547689),(1689,869298093518282912),(1690,436884901741330463),(1691,1121528814205984944),(1692,576523981604741199),(1693,7490215850328657715346),(1694,102814940921886),(1695,66528238903352),(1697,9187577554575019221164),(1698,74959230563730791508213790),(1699,990912328639144093),(1700,1121530463943221479),(1701,981871586695684126),(1702,126456723005504),(1704,508942495779250208),(1705,1121523315976298665),(1706,1008893188419584033),(1707,1117026313418735794),(1708,126458467835994),(1709,4612231017210325721117),(1710,120406858768467),(1711,4612231017210392829981),(1712,119860794843274),(1715,16175112368),(1716,56630687973455),(1717,126452159406151),(1718,7084252339176946802713),(1719,9150666051479267508390),(1720,614090803520885369427733774392),(1721,1117019159747502185),(1722,73451135930705171694969046),(1723,8707921672960638042284),(1724,73450951463264431780536494),(1725,1080993118353195178),(1726,9150639029324163661929),(1727,8634098664021563957402),(1728,15705260155),(1729,1026941125658288282),(1730,1026944424931418269),(1731,4612194984014454841361),(1732,124806650757288),(1733,1090003059340124272),(1734,4612194984015663161404),(1735,1099011914909573335),(1736,990912328102273181),(1738,8412710711340798935190),(1739,136904500322381),(1740,1085481873164337325),(1741,1080993118353236138),(1742,1035914781552861214),(1743,1094501713648107550),(1744,1040418382992457758),(1745,1040418383730794526),(1746,1089990971020664967),(1747,1094495120404078731),(1751,66499000662499239999717418),(1752,1053941280395296874),(1753,1026919682631098536),(1754,98967590600782),(1755,126449072070695),(1756,128658296397871),(1757,981870484633411611),(1758,9187564043226314031272),(1759,4058499894839288782865),(1760,1008926170479853643),(1761,1085497268139204793),(1763,963853886832238615),(1765,1008905284121591904),(1766,711654509138894875),(1767,117657944973335),(1768,15705055343),(1769,1117019159478525991),(1771,8966144560948835467414),(1772,1094502817254269082),(1773,4058639521273291726862),(1774,391843957598109727),(1776,4722659249834464370713),(1777,1008859096243494927),(1778,355810761995763743),(1779,16645005554),(1781,15704383535),(1782,102266662445195),(1783,8486213926217247629345),(1784,463918595744325646),(1786,1116978473857392668),(1787,38690238467695842578374712),(1788,737845512785097024938428432422),(1789,123315045737123898500644930),(1790,1058470171944280203),(1791,123617129618052973334986786),(1792,8966176092744169717964),(1793,7896048723000072126550),(1794,56825306493165181198278795),(1795,16242131067),(1796,1117012562409168989),(1797,4243021385370123362333),(1798,1085497267669303441),(1799,4612203964823819771933),(1800,1121530463808970936),(1802,1117015867520909344),(1803,9187573052624927580329),(1804,562985691509096480),(1805,1121521666641600657),(1806,1121521666642125019),(1807,59822440080460974918917804697818824742),(1808,981853444753506336),(1809,16645005492),(1810,247607957310063223079140941863),(1811,127558852329543),(1812,116004315652127),(1814,4722659247084745785361),(1815,4058576456033222516753),(1816,517963990765592607),(1817,15704998011),(1818,4722659247634904244241),(1819,133601266884638),(1820,1121529913650340019),(1821,1121528813870096557),(1822,436896997912944662),(1823,123152752181295),(1825,1121524407836917814),(1827,15435948079),(1828,1053965466496622688),(1830,8255266870),(1832,1085495067505139857),(1833,599235518769451343822939488281),(1834,74962293182703810289180872),(1835,128653061906456),(1836,1085496717980688557),(1837,463901001410535438),(1838,4464503914743112024095),(1839,4464621008333423632416),(1840,16107036719),(1844,133055269265494),(1845,4612231017210392879133),(1846,36876332941170422308986906),(1847,302090919454090619203161899030),(1848,3837386685927263756335),(1849,711631420401696798),(1851,981902372550991895),(1852,37783470306985980824322080),(1854,435803256211424802028382593055),(1855,8928926761944420720733),(1856,1103507265045233832),(1858,1094506666081501295),(1859,131953878589552),(1860,66498483964537087903039633),(1861,55617266144289887205113992),(1863,1085494517749383337),(1864,74961886858856304440893471),(1865,495439394216599566),(1866,62870046285209169762017416),(1867,508942496047685664),(1868,1053965472737525835),(1870,73446855664506345747865631),(1871,131957099815024),(1873,544992736026566711),(1874,131956026073200),(1876,68916483177718935928864908),(1877,64684505060910222651138134),(1878,136344676868153),(1879,9150395803062139101241),(1880,810742502202245148),(1881,1080962878159519856),(1883,1085496168627544240),(1884,1053962166686457949),(1885,4462605538907061055616509398958228),(1886,8670996659617572389034),(1887,616566986052654815771297906832),(1888,1121529913448792245),(1889,864778000343506977),(1890,864793391291850816),(1891,1026919682966642856),(1892,1049464069583937707),(1893,6862891410292029530143),(1894,463918595677020191),(1896,463924093772226582),(1897,8892353066758370107560),(1898,1117021362931589240),(1899,74962256293718159831400582),(1900,128655343722619),(1901,136355751149778),(1903,1117015867253219528),(1904,128655343706166),(1905,8855491099955487432747),(1906,128653464657950),(1908,837756396002205711),(1909,1089973375009251358),(1910,65893541556477994853998625),(1911,129207985717422),(1912,837768498281513083),(1913,16241352763),(1914,16241868923),(1915,119856432111632),(1916,1035947769452257382),(1919,864774697848676383),(1920,711652310518341665),(1921,981886983549706264),(1922,119859250683958),(1923,981883686357368922),(1924,8855473044873370263623),(1925,1094503917571096749),(1926,869293696008462448),(1928,869295894763380881),(1930,8043649714780571410522),(1931,463918595676823577),(1932,9187559540726467059880),(1934,1053944575707963435),(1935,725148263845945392),(1936,7121285486749087408273),(1937,1058470170803527819),(1938,119859250683982),(1939,66498041368780108440174737),(1940,1085496168560468137),(1941,564558995374124356240726499467),(1942,72541305124040277894774815),(1943,810742502201974899),(1944,117655999504470),(1947,4169428061659701846030),(1948,8966104026349407748235),(1949,1116971880478531599),(1950,355810761995796494),(1951,576514084792098848),(1952,4501496479333822644269),(1954,1035930177131700295),(1955,981886983012835344),(1956,70728027169676516144496746),(1957,8043492068451037167649),(1958,1080990366889271354),(1959,711654511353274393),(1960,8855148809893817745441),(1962,67706967192906584519057504),(1964,8892357587952867737753),(1965,4169428079254035374094),(1966,684613671666475032),(1967,126458870489184),(1968,1080966173405634672),(1969,131949650665584),(1970,136347697217651),(1971,8264843959342521901081),(1972,4722929496050287108127),(1973,1121528813870399702),(1974,8966176091094701007063),(1975,1094495670428688586),(1977,1026944424528715921),(1978,851247403742085146),(1980,1053965470590263392),(1982,594282251587682510826835886240),(1985,864778000075071521),(1986,8043618165941666365563),(1987,55616380669045303061651592),(1988,56825306493165181198278796),(1989,981890284366291008),(1990,4169401060405050335257),(1991,8486367051903113371681),(1992,47153494035810483368894497),(1993,1080983769819603056),(1994,74957828543627195104747552),(1995,136351925100664),(1996,1117026308049682566),(1997,837722863112241184),(1998,126456320352314),(1999,864776896872423488),(2000,133605830647955),(2001,8255029307),(2002,837756400364281871),(2006,684590028676145183),(2007,9187564044875917443246),(2010,71335294236807155986841738),(2014,8929291605748087439565),(2017,16175112400),(2018,8892384607350803529900),(2021,34156213151710491629985806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17243e881b51731 0x16a2357c5891182 0xb3c4a884a10d12 0x206c15f86af10da) (w 0x1eac0128923036a 0x23042e487d10396 0x16d45cd46af8b12 0x17243e881b51036)) (q (w 0x255c1af85891182 0x248c605893515f2 0x1fd40e587ab004a 0x23042e487d10382) (w 0x9635789590b12 0x1626036814b031d 0x376a2e4c2130c09 0x2b1e21b86af8116))) (q (q (w 0x275242dc25710b5 0x192459d46dd8dba 0x2d760ae85469677 0x12025ccc1b30f79) (w 0x155429a4b9b891e 0x2ea625e8a8a973b 0x2702604c4370905 0x2e92617c10f021a)) (q (w 0xa640624c318606 0x17bc6554c878526 0x32ac2d689e69923 0x30d449c4caf8bde) (w 0x27433c89471782 0x27ac422850d0466 0x32bc14e8b0b0656 0x2c2c04e86790656)))) (q (q (q (w 0x32be14e89eb0a1a 0x2dc2659cbc11271 0x27437d894f0b4e 0x117c5cf8d6b128e) (w 0xcac57c8495195e 0x27ac28682331616 0x2d9c6594b71853a 0x117c5cf894716e2)) (q (w 0x27433c8845195e 0x2be424a850d0466 0xa74585832b13d6 0x22ec5e0884496e3) (w 0x2d9c65589390bde 0x1434119809d0cf2 0x2c2c19589eb15f2 0x2f065b8870d053a))) (q (q (w 0x67461480fb10e9 0x8cc5b8870d0a42 0x27ac585809d0a1a 0x34042c54cab853a) (w 0x12545b8870d173e 0x14341198521033a 0x2c2c19589eb15f2 0x19e42868fbd053a)) (q (w 0x32ac49c8ae3013a 0xcac4f58af90a3a 0x175a0cec29d1616 0x67442b85a90f6a) (w 0x1474655893915c6 0x2c2c5b8870d0656 0x30220cec29d13d6 0x19e461a42338df6))))) (q (q (q (q (w 0x211404e82330b53 0xcac65589391616 0x27ac2868d01033a 0x3dac5b8870d053a) (w 0x19e45e085ad0a1a 0xa744f58b0b013a 0x67622e8446813b 0x2f72119c2af00f1)) (q (w 0x320c278429d8df6 0x13c61cb8a428657 0x77e0ef8d1d0b45 0x14e22ebc4090539) (w 0x2740d047b5828e 0x187422d8bde908b 0x24e60da8be890af 0x176a4f5cef9128d))) (q (q (w 0x3772212cbad084a 0x3ab44574b0b86a2 0x2eb638488f096e3 0x2f063cf85af12c1) (w 0x2b425eec1af0fc9 0x12141e3880b037a 0x7245684c098e32 0x152c47c87590fce)) (q (w 0x30a61ac71907f2 0x202a655c0950076 0x9ee13d8265078e 0x22c4657c3bf04c9) (w 0x15bc744427b84f6 0x11b464b8f589967 0x218605a8860999f 0x1e7447f89cf12e1)))) (q (q (q (w 0x23d45408ccf0a42 0x27413d88f916de 0x23dc06249719162 0x25c44824b6f91fe) (w 0xefc132815711e6 0xed4755497184ca 0x338647c8a8099af 0x3aa2673c1e312e1)) (q (w 0x2adc43040ab8156 0x122c2a588ff11ee 0x23e429b8c1d090a 0x338447a81e304f6) (w 0xefc458809d0426 0x312675cce704ca 0x20ca677c0750932 0x2dac0f180ab01de))) (q (q (w 0x33bc05a8903139e 0x27401e81e311f2 0x2dae6738265077e 0x196c35d8b811209) (w 0x2d448189cf04f6 0x338447a88f900ea 0x9941df88b1013a 0x78c73e8b6b11fe)) (q (w 0x22c401e8ce111ea 0x2dae4058265077e 0x23725c0c0e9031d 0x2dae5b582bf19d6) (w 0x121405e807510c1 0x78c13d88f90a6e 0x27401e8ce111ea 0x2dac13283bf1162)))))) (q (q (q (q (q (w 0x32b40614861857e 0x338447a81e310c2 0x9941df88b1007a 0x21866878b6b1016) (w 0x23fa5b5c3c504c9 0x2f4511c8331446 0x18c22e8403007e 0x3a42a589b504ce)) (q (w 0x1cc0c6819301de 0x335c47a827b11f2 0x33844b8826510c2 0x3024061445d83c6) (w 0x34844e783dd057e 0x11ac2a588f504f6 0xefc458809d0322 0x25c441a80ed031a))) (q (q (w 0x218466b81e319c2 0x382604c45d04ca 0x13a426f8339024e 0xc24604803f0806) (w 0x634235806d136a 0x117441a80ed0322 0x9944308cd711f2 0x2cb2184c1e312e2)) (q (w 0x288a22ec9030e22 0x1cc0c980bd0a96 0x23e407780ed106a 0x1172388c1e304f6) (w 0x6440c6846b016a 0x23e4184803b0e22 0x218466b88f504f6 0x78c670897104ca)))) (q (q (q (w 0x117604e8c1c8613 0x3a40c8854b077e 0x9ec0158e03022e 0x343c67088f503c6) (w 0xc24132886119ae 0x4d41b0845c8e23 0x152c03980a7106a 0x78c13d8191031a)) (q (w 0x218466b8ce111ea 0x1c46388830904ca 0x25c6242848b16dd 0x7da4dac27b15a1) (w 0x25c447f80ad007e 0x27446e89b50916 0x1cc0c9854b077e 0x1c4407780ed106a))) (q (q (w 0x218466b830919ce 0x23e40f18ce111ea 0xcbc63a41f784ca 0x1c460fb87c28613) (w 0x2b42430ca4f0f85 0xd8c76044918922 0x26d636581a092e3 0x2182511cb9311e5)) (q (w 0x2fa43e1486184f6 0x2cb636481a0949f 0x1c463f3834f0e21 0x32bc458886110f5) (w 0x33243f3486190ba 0x27413d886103ee 0x218642e8caf1162 0x293e43d827b149d))))) (q (q (q (q (w 0xc52430c8611209 0x30343f3431581be 0x241436688f30ace 0x1e742a5849111ea) (w 0x22c416788610342 0x27442e864904f6 0x9ec6644491995e 0x79c0ab89ae96df)) (q (w 0x1b344798b6f0fce 0x293c132890511f2 0x192445882cf0342 0x1244657809d10ba) (w 0x124406988f48923 0x343c40588610f3a 0x12461df88b081a7 0x682430c6430341))) (q (q (w 0xf1406948f38c8a 0x8fc61940d384ca 0x22c44e78a38949f 0x333a5b7c6b504f6) (w 0xd4459c4be983ce 0x7dc54b879c9813 0xf741d6871083ef 0x1c4643d827b07b6)) (q (w 0x237432a8e690341 0x68246ecb6b10ba 0xefc04e4a978c9e 0x237613288dd181b) (w 0x1a3634683890a89 0x30ce1c78c810a8d 0x137c29e80dd0999 0x9ec2fd875a8a7b)))) (q (q (q (w 0x99406988ff181a 0x9ec51c475b9162 0x335c3f388b1120a 0x14845bb88f498eb) (w 0x31d44e7834f0f86 0x22c43ad8cd70fce 0x2414606887b04f6 0x1d6e657839104ca)) (q (w 0x1f9a5b7cb6f1209 0x21ec13d8b6f03ee 0x9941e2885d1162 0x37dc15281a083ef) (w 0x7dc02983d9156a 0x9ec1e383c510ba 0x9944828c0d10f6 0x273c45889030bca))) (q (q (w 0x23f42d78e5883ef 0x1f9e329864f11f6 0x10aa0fbccaf03ed 0x119c14f490390ca) (w 0x100c1348637096a 0x23e435586a9106a 0x179413288dd1206 0x23fc2fc85fb0eb6)) (q (w 0x27cc43d82250ca6 0x23f225ac0d303ee 0x194c25a875b936a 0x27cc1328905181a) (w 0x9945fe80d303ee 0x194c4328c9c896b 0x89432988649207 0x2194672875a90cb))))))) (q (q (q (q (q (q (w 0x89448188351d8e 0x27cc1e2885d0ca6 0x303446e88f910f6 0x93c2f28265120a) (w 0x12d606988ff096a 0x7da41ac653130d 0x193c4da41f7896a 0x9946068b6b10ba)) (q (w 0x215225ac8fd120a 0x7dc46e88fb0b5e 0xbe2432c4b516d6 0x303410982170e22) (w 0x2dac15f8265120a 0xaba458ccaf1162 0x194c11283c70c16 0x23de47f88f7057e))) (q (q (w 0x21942d782430bb9 0x12d40fb88dd11f6 0x34c45888f6896b 0x217443d84b504ca) (w 0x343c30544b596d6 0x24146068e5b0e22 0x2ea2305c87b04ca 0x128447a8a23186a)) (q (w 0x23e433a84851066 0x25f447a4711981a 0x1c4424284a11016 0x182c166879d0cea) (w 0x237406988ff04ca 0x194c25a81f7120a 0x1d6a248c2650922 0x241460687e70c6e)))) (q (q (q (w 0x23fc33788dd04ca 0x182e25a81f701a6 0x182c67c85af0849 0x12d424888fb0cea) (w 0x34c47f88dd03ee 0x34c1e2885c81a7 0x27a440e40d384ca 0x10962c5880083ef)) (q (w 0x223438789a31109 0x223c3858b768923 0x182e1e68844896b 0x1c4621c864d08fd) (w 0x1bd23adc467031d 0x2b8a3cec3990d9e 0xf0c04e47e78936 0x22c1e0886a90bb))) (q (q (w 0x217440c88eb013a 0x2b8c28e89c490cb 0x14344e2487b9262 0x102455f89409163) (w 0x160c594858b12a2 0x2be448887cf08d2 0x25542d1887b0a42 0x23ac0cc89310fe6)) (q (w 0x1b9c4e284ef090a 0x160e2428931138a 0x23fc2c183c31031 0x160e490809d1162) (w 0xab4051c0a3023d 0x3dc55583411c4a 0x222443588a506ae 0x24bc46a83c1077e))))) (q (q (q (q (w 0x34ec2a2486b9032 0x21ac4a9487b8a82 0x7840d488650df6 0x7cc3e781f50f52) (w 0x21ae04e89210b06 0xe8c458c3bf1149 0x6a447ac17511bb 0x23de04e81ed0fe6)) (q (w 0x2b944a4825f1161 0x244457c84f50952 0x4e449888f70aaa 0x1fcc03381e11032) (w 0x2740fa87a903da 0x1f3c28688ff01f2 0x2740f0881903e6 0x4e4033804d12aa))) (q (q (w 0x1ea40f0881910ca 0x160c0f687f303ea 0x4e64358921013a 0x46a12fc41d0b15) (w 0x23740b9411b81f2 0x7b43f9856101ca 0x2740d481f30f9e 0x5ce28688fe81cb)) (q (w 0x5ba2b0c92110d6 0x46c05081710dd6 0x1584205871b01c6 0x27543b384931bb6) (w 0x24bc42188d50e76 0x1fcc0fa87a90df6 0x4e40f987cf03da 0x78440c88650352)))) (q (q (q (w 0x160c4aa80e5013a 0x97c0b940a19242 0x114c22b88f481c7 0x6a44aa80e30142) (w 0x7b43f981e11032 0x24842c181f30f9e 0x338a050c86b013a 0x7b40f080a1077e)) (q (w 0x286490809d0b06 0x11c4286858b11fd 0x21ac0f987cf11d6 0x160c05081e11032) (w 0x2a72050c921013a 0x11444fa40e3835e 0x46e58988b281cb 0x4e63f881af1179))) (q (q (w 0x5be45483511121 0x2f1c0b8c51f15c5 0x24440a388a482e7 0x114677f88b484bf) (w 0x18fa22bc4590c5d 0x1f472d44598536 0x124e38488f288e3 0x1e22b0c07f1e6d)) (q (w 0x206a2c1c3c90e2a 0x2542317c58316aa 0x14dc242848b1686 0xafc3e885211246) (w 0x242c4a18c011bc2 0xf04460888b0732 0x160c40d862f10da 0x9462e4583804a)))))) (q (q (q (q (q (w 0xd4404e83c7114e 0x18be1e188c11116 0x1e7437884d90d45 0x146c41944d98732) (w 0x1df426c86270ce6 0xd3c1a387d10e72 0xb1c16687ab134e 0x24cc60082bf0582)) (q (w 0x1e40128935108e 0x274453888b0792 0x18bc4ab83c31182 0x13661e38ef512b2) (w 0x13644a88c3912b1 0x1e41e388a7004a 0x13661e188c10792 0x255a317c10109f1))) (q (q (w 0x944d383510b06 0x222c4ac83cd013a 0x255a2c1c8a711da 0x1c2438389510086) (w 0x206c3858b548d47 0x25641e0807909b2 0x248c3518b548dd7 0x136440d89590dd6)) (q (w 0x230447683c100f2 0x3bcc45345838b06 0x941ee45838b06 0x1bae07b8a728d47) (w 0x160a39dc45b18e1 0x136440d4767877e 0x1df60f38b0289b3 0x11fa3cec3f712ed)))) (q (q (q (w 0x1bfc37c8ad10a5e 0x211e1a78aa88a5f 0x219609a843315d9 0x13a2e7c5e70b9d) (w 0x2e4066404f82f2 0x33637c89688173 0x23c20bcc1ef0189 0x1a22435c9270b6e)) (q (w 0x6d4228468995de 0x11467c187c7101e 0x248c4708f69124d 0x357427a48a7901e) (w 0xb3c64448b1983a 0x1f5436487d091bb 0x23d670381a091e7 0x1fbc3d283ad15d1))) (q (q (w 0x23de04e88bb128e 0x23e64aa82cf1189 0x2fc247dcd4b101d 0x6a44c4876302a6) (w 0x128e21784a291fb 0x2112481c6491241 0x1b3c4a349059bd6 0x1b6c48349879142)) (q (w 0x273e385881e934f 0x27a624e88e50805 0x1aa4708851b06dd 0x27ce1088217112e) (w 0x27d610c8c37052d 0x23aa511c4210481 0x1c1c4284a73975a 0x1c1c4774ab58ef6))))) (q (q (q (q (w 0x2bb67d6880895a3 0x31a22fec5fd1a15 0x2ba43d34b13845e 0x17ee2fd86749653) (w 0xa425b5c3bf1179 0x2b0434a42918b86 0xbc41b383ea9583 0x20140d6879696df)) (q (w 0x38ca5d4c56d0fc2 0x1b2c4df4bad877e 0x6f44934c35802a 0x2a7e54f86cb118a) (w 0x272505c3fd1415 0x125c4f445ed8bda 0x7be0f78b6e93d3 0x16221f2c3e50139))) (q (q (w 0x7ac659458983ae 0x30de32a86ae96df 0x26825cdc6471735 0x6e406649a18c8a) (w 0x1a266b38688819b 0x2b625a4cfc31691 0x194c5474ad99f86 0x31c61fb8e5498bb)) (q (w 0x293a130c1fb04c1 0x78c55b4a4f8b72 0x196e38c865a956f 0x31f2239c6fb08e5) (w 0x1c4c51b471983c6 0xf3404e83da8e27 0x1a1e3648686946f 0x268a3cec3fb0f39)))) (q (q (q (w 0xffc63849a38e1e 0x15d610b857487ff 0x752410c7071041 0x147c3c841d58caa) (w 0x1cfc4d7897315c6 0x3b9454f81a90da2 0x36045d68e33078e 0x2c14365813898e3)) (q (w 0xf1c7728c7102ae 0x31c67198bad1b02 0x37843e6892d02e1 0x2f1c5944171910e) (w 0x37843e6892d02e2 0x2ddc48f4171910e 0xeb41e2807902e2 0x22f44a781570fe2))) (q (q (w 0x36047198c710df2 0x2ca66b584f882e3 0x1b442d886990952 0x5c4365888f0202) (w 0x1ebc4f98cf896ef 0xb3c16688f913da 0x2ddc2e383c500f2 0x1b2c4628e33057e)) (q (w 0x15725bbc6d102e2 0x249c60e897b083a 0xd34393852109ee 0xf6c1ee83a9074a) (w 0x1454069810116ee 0x236c4628c710df2 0x24ec42781570ff2 0x38cc0b886cb111e)))))))) (q (q (q (q (q (q (q (w 0x31c08e43a99b02 0x8e439c8751060e 0xcfc1ee8285074a 0xd3c6f086eb01ee) (w 0x19e437c83a90faa 0x23141ba8c710da2 0x24ec42781570ff2 0x38cc0b886cb111e)) (q (w 0x130c56043a99b02 0xc1c0658bda87b7 0x2e9411c87390ea2 0xe941ed80d31bba) (w 0xd441ee83d9050a 0x213c49d83a912b6 0x1b2c46287f9111e 0x1b4433c86f902e2))) (q (q (w 0x38cc0ab837518e2 0x1e0c35d41719b02 0x321d2c6f909ea 0x5c21d4c36706c2) (w 0x221a1edce33077e 0x307c4ad455d9c9a 0x1acc10b82788dd7 0x15142a484e900c2)) (q (w 0xd44375838f078a 0x1b4434a83bf118a 0x15746c08e3318e2 0x15741ed8e2912b6) (w 0x1524030844884f3 0x28da224cd8107b6 0x2ba43d789cb11f2 0x11241c7839108b2)))) (q (q (q (w 0x15142d886a90806 0x1be434c86951602 0x24f41ed8d8118e2 0xf1403c86d104f2) (w 0x112671983bf118a 0xafc47c88331685 0x24f43178a371ad6 0x1be457487af118a)) (q (w 0xefc46283c500f2 0x3f1461946eb9c66 0xafc47c88971066 0x22c4784739927a) (w 0x38bc3d78739055a 0x1bac1c8838f04ae 0x231422484a9097a 0x9e41e283bf00f2))) (q (q (w 0x38cc63886d10dfe 0x9e62ae83db1b02 0x95c156808b11d1 0xe4451b44498dfe) (w 0x38cc6388449071e 0x112613c86cb07b6 0x34dc5a189f314a5 0xd441d28ba48dd7)) (q (w 0xdd436886eb129a 0x22f42ae81011c66 0x1a621d2ce9f0d96 0x1b441d285b11c52) (w 0xb0416382bf0aba 0x1b2c45e8449059e 0xe9671983bf04f2 0x38cc37f8e2f16d5))))) (q (q (q (q (w 0x9e436583a50f4e 0xefc57488bc8893 0x112412b838f0722 0x38cc37c83a50f4e) (w 0x2ff413c86cb07b6 0x34fc48f42799c66 0x25e457a894d15ae 0x2eb40b88b0112ee)) (q (w 0x1a5434d873f0aba 0x9e40698d810986 0x34fc49343a58da2 0x25e457a895b15ae) (w 0x15740b88b0112ee 0x130c34a869b0e7e 0x1b4413c80d31b02 0x1c720b8c3a50d96))) (q (q (w 0xefc0b842798df2 0x392449341719c66 0x2534365895a874b 0x5c41e38ee487b7) (w 0x1b6444941719c66 0x2a8c400444991a6 0x1c7609b83828dd7 0x245a39ccb3703ed)) (q (w 0x1eb23a8c9150e0e 0x26823c1c7af0e0e 0x207440c88151b3a 0x1c1c45549a19016) (w 0x1c243f949cb9152 0x20c7ad49f38ff2 0x249c367889a94a7 0x2b0615f89949547)))) (q (q (q (w 0x22d2222c45b0889 0x2b5e46288b30ffa 0x1f1a0c2c1851135 0x11ca5b5c1c31ece) (w 0x2f7a5bbc6ff027a 0x3b243364c1f8c82 0x32fc31a88570ce6 0x31c6366888e9867)) (q (w 0x31d63e280f710f9 0x5ac0b28051032d 0x59675d819080a3 0x202446f81471129) (w 0x22cc36688c498fb 0x32b66f682749903 0x32be263830f0d31 0x245a659c05702d5))) (q (q (w 0x1c2c74c440d881a 0x203a664cb61081a 0x103443549cf939e 0x2622206c8f112aa) (w 0x230a435c1a90326 0x1bac40e46e38dc6 0x5be0b78872999f 0x222445f835112a5)) (q (w 0x33867c581a099af 0x3e1a672caa90f9d 0x2e4c40f4ce7820a 0x333c5c44ceb901a) (w 0x2746704b89900a 0x33ee6f1880e99c3 0x23c25c4c2cf1711 0x22c4754d0f8aa2)))))) (q (q (q (q (q (w 0x1b344934d179032 0x4140704d21920e 0x1f7c1d688aa9a77 0x31c45264a099412) (w 0x207a638c9eb044a 0x6426a0c80d0d9a 0x343c46f405180a2 0x23bc32889449a1f)) (q (w 0x132418786949a97 0x151c2678548861f 0x18741488624899f 0x18762858ad88523) (w 0x18960ad81591381 0x205256ccf0911d5 0x188a6a7c8850202 0xfdc57c4be397c6))) (q (q (w 0x323c4474d5d87f6 0x358e36788c4991f 0x2f5a652cca5030a 0x39447784bd78df2) (w 0x17e41fc8897093e 0x1e5464688949acb 0x2f5e37c8bd70d9e 0xfdc5eb80b51949)) (q (w 0x32366b28aa307f6 0xf0c05a8a6917ad 0x35745518d65191a 0xfee1fd83f70a96) (w 0x1a5420acf450829 0x3524288832704ca 0x38cc1fd86ab0d8e 0x15e21fdcef50bf2)))) (q (q (q (w 0x1d6457784e317ce 0x1e025ebc21b15c6 0x92c778821916ca 0x38cc5eb86c70d12) (w 0x2bbc6244bd79376 0x2f5c2e28be789c6 0x31267a284f297af 0x17458084a904ca)) (q (w 0x292415a82751b4e 0x1a245b284030f02 0x2f5c2e085ef09c6 0xfec77a89bb1c66) (w 0x22d40e287a087f7 0x1eea0e3c1c70fd6 0x22725b2c7d50d9e 0x22ba5ebc93b0d9e))) (q (q (w 0x992646c8bf0916 0x10144ba8f450a22 0x31ca652ce331dea 0x3e8c44a4c738886) (w 0x359668a8b649abb 0x2d945518d1504c9 0x3294291851d0a22 0x2d4a6c9cc8f0862)) (q (w 0x4525a9c8c511f2 0x3a1c5a983c31aaa 0x1b3c3fc8d5d1546 0x91c4c489b696a7) (w 0x2d4c03c83c90782 0x2a8c743848b0df2 0x1b3c49e87591aba 0xfec6c989bb0a96))))) (q (q (q (q (w 0x2a8c08a8e8696a7 0xf0c1234da79aba 0x369c0e481b11122 0x2d4c44f87590fbe) (w 0x26ec1fd854b1546 0x26ec57183fb9b26 0x24f66c986cf127a 0x24f444f8e1d07f5)) (q (w 0x122c45243fb9376 0x85410c8ef0927b 0x10542a04b538436 0x145413283fb082b) (w 0x2d421e8ef51e16 0x364e71989bb16a6 0x26ec1fd843d0829 0x10567198ef51c2e))) (q (q (w 0x9922fdc2e30bf5 0x312220acef1082a 0x2413a8da7990a 0x26ec719843d04ca) (w 0x82c02e8da69b53 0x32a41328ef51b52 0x10f42a084a90a8e 0x10544dd83fb1c66)) (q (w 0x2d428a8d931de2 0x16bc624441596a6 0x12a46b489869893 0x38cc21e85411ad3) (w 0x364e6ae89bb07f6 0x364c2d78e390d25 0x10542a08ef50d56 0x2d421e851504ca)))) (q (q (q (w 0x26ec1fd8e3316a6 0x364e355842a882b 0x149c57284a91892 0x105427783f707fa) (w 0x312677a89bb1c66 0x13bc64d8f451ac9 0x312457c8aa3082a 0x323c77a8e3316a6)) (q (w 0x2be46b48ae49893 0x26ec7198b531aba 0x18e46a982909acb 0x2b8421e8d650b5e) (w 0x38cc4dd8ef515f2 0xc42570cc4916a6 0x261c78b82471792 0x12f42728c990d2a))) (q (q (w 0x31245b28ae10a4e 0x38cc20a84ef1aba 0x149e77a83fb1376 0x10c46528d15191d) (w 0x2d94293851d1546 0x1b3c3d74415882a 0x10f44bc45278f2a 0x3bd420a82651ede)) (q (w 0x2d4c71989bb07f6 0x105636787f887f7 0x364c1484ae18fbe 0x73c4d381849793) (w 0x353a624cf8b1e06 0x13d42798bdb1a22 0x37ea279c4f31b3a 0x329660e85370912))))))) (q (q (q (q (q (q (w 0xdfc024827f04c1 0xd7c40e40498702 0xf042284d118f66 0x353e0ab89729a2b) (w 0x354e40d854b1825 0x359628f8ae30b45 0x2bd26b4c6d10341 0xafc72d4da79816)) (q (w 0x36ae02181f69b53 0x1f5c40f854b1629 0x2c564028813192e 0x20126d6c5ef17cd) (w 0x38342b64dc59cd6 0xf5c1ec8627057e 0x38421ebc09d0dea 0xd1466786f30d36))) (q (q (w 0x1c341d68b1507ae 0x207c697854b079a 0x367c4098c970fae 0x2e4c32789b087af) (w 0x207c571880d1b56 0x20146cf86791026 0xefc401456d87ae 0x206468d870914aa)) (q (w 0xa41eb88050ada 0x325c3eb881f0a96 0x2cec03c40299026 0xf5e1df83c5100a) (w 0xf5c2588b331005 0xf5e3eb850d1016 0x356c40183bf1b89 0x34bc2a583d7103a)))) (q (q (q (w 0x325c3eb8ae3101a 0x204c40f80291036 0x36b46a943d79032 0x204c40f83d70052) (w 0x15b41d68d3c8adb 0x36b440e8d5b1006 0x2034014881b07ae 0x325c3eb881f15c6)) (q (w 0x373452140299026 0xefc40183a307af 0x1f5c40f8ae3101a 0x200440d8813192e) (w 0x165c3298bfc8adb 0xa440a881b103e 0x200a2cbc56d100a 0x20141d6859707ae))) (q (q (w 0x203440d88010ada 0x325c3eb881f15c6 0x28140d043d79026 0xf5c33c8dab1a5e) (w 0x124c40a43d78052 0x207c40c8d2f0052 0x19443e0402987ae 0x1e946f8879a8927)) (q (w 0x12461a284908adb 0x165e45286431145 0x1c3604e8af7117d 0x1a8e460809d0d45) (w 0x226409e8dcd0fbd 0x12a45e2413d9b76 0x206e56c883e9017 0x14e629c847709f1))))) (q (q (q (q (w 0x1fca52ac64d1b61 0x27ca57bc819035e 0x282c57a4b158bda 0x2bb657688ae9667) (w 0x25f627b847512f9 0x343268dcadd027d 0x11945a14d0d8016 0x16bc7d04d2f9a6e)) (q (w 0x30ce6328c329a7b 0x1ef26a9cf291da5 0x367e3d887c70392 0x23126d5c1c10fd5) (w 0x230c3de8beb0d3a 0x194c4b54dbb90ea 0x2bf664b8afc9b8b 0x284a6e4c6550b31))) (q (q (w 0x358c0d04dcd8792 0x377e6a681a09bab 0x23126b1cd631121 0x378e459809d1726) (w 0x27429b4de99a9a 0x37ce2618c469bdb 0x37526fbc62f10e9 0x34046fb4dd5813a)) (q (w 0x37544484df7900a 0x377e04e8dde9c07 0x2acc69b82431b79 0x1ea40dc88189c27) (w 0x2fa45cc4e2b917e 0x2fa25ccc8b90f2e 0x6d40dc878b0f46 0x1b344224b999732)))) (q (q (q (w 0x380664c8e009c5f 0x129465b84630a81 0x100271cc42d0986 0x154436b4e418d9a) (w 0x24c08381a68daf 0x3c41998192820f 0x1fba078c00f00da 0x2082199c947075a)) (q (w 0x321c1dd4e458aa2 0x248461c8926990f 0x2b0c4aa4e499136 0xa7c23481929c97) (w 0x269c44d429f80ee 0x1f1436687d4934f 0x393e385894e9c9b 0x394623184690ced))) (q (q (w 0x26223f6c1af0fd9 0x1fb44094b47968e 0x195442247ed9172 0x1fe2409c6cd0fca) (w 0x9446b748b993ee 0x1b6c3f44d6f8bba 0x398e32387e49cab 0x187a732c5990fed)) (q (w 0x398c7324b5196a2 0x1c2c32c86f49ccb 0x52c04781a68cb3 0x95c6348ebc9ccf) (w 0x140463f4e69843e 0xcac51c4e6b99aa 0x8046c48ab29ceb 0x39f628887589cf7)))))) (q (q (q (q (q (w 0x399a741c51501a5 0xee40094e6783ae 0x35c2814e89876e 0x1afc34886950ba6) (w 0x3b5432b8bf69d1b 0x160a321c94d0c86 0x2cc457c4583878a 0x3a6617985fc97ef)) (q (w 0x3a6e2368ae31eb1 0x259a70ece1d17e5 0x1b844ac475f8ebe 0x19543c28d3f1786) (w 0x1f44436835f11da 0x11721afc7671182 0x1f443b388c1039e 0x21b438a88ec88bb))) (q (q (w 0x39fa5e1c767013a 0x34dc30a89591b22 0x87c11289431566 0x298426c49438a96) (w 0x39fc53d89429cff 0xd3c0e7809d10da 0x1b444ab87671182 0x11745e1888b07f6)) (q (w 0x394c3e8835f12ae 0x1f440e7886d1116 0x1e121afc7671182 0x2df460e445d8ece) (w 0x23043e881cf013a 0xd7e1af89130ece 0x23043c2c34f1115 0x72c436809d12d2)))) (q (q (q (w 0x1d9c46087d10f56 0x1a8e3b386a28f57 0x248a489c1eb1895 0x2564489835f0302) (w 0x9425086a3057e 0x1d9c460835f1246 0x35444a8435f8f56 0x2304012886d06be)) (q (w 0x23043e887850ece 0x1954476435f8ece 0x143c4a546a390da 0xd7c351845d0966) (w 0x78c51a4785926a 0xd4473c8c1c8f57 0x94491809d12b2 0x222c3b388c10f0a))) (q (q (w 0x15023e8c6a308ba 0x230623f8437176a 0x235c2af85590db9 0x14b436886071266) (w 0x55c3fa8c1d1c0e 0x1e140128923013a 0xfec1ba8e070ece 0x1a8c22e87d112ae)) (q (w 0x156458080b48ab3 0x22c46084870912 0x248c04e886d126a 0x11747038767004a) (w 0x255c1af87850d46 0x2402012c8ed0fa2 0x222c5ed89570a2a 0x9425487d106be))))) (q (q (q (q (w 0x2f82012c58309b2 0x2746f0424f849e 0x1214388435f879a 0xc74165800088bb) (w 0xe0c1c289950562 0x504003400184ba 0x8a400087430286 0xab415882cb058a)) (q (w 0x38ec1dd400184ba 0x1f0432387ce8283 0x8a67ae8bd48287 0x1f4c162c7070fa9) (w 0x194472681a0890f 0x1f0428687d30e1e 0x13663e587c91eda 0x13643e982290049))) (q (q (w 0x1872114c50d0f96 0x8a43e78a5b0c6a 0x14143e48af50a1a 0x1ef438187b88453) (w 0x18b40d482bf07d2 0x18d4339850d0fa6 0x1f242828a5b15ea 0x1c1c5db802489b3)) (q (w 0x136457187d5027e 0x2bd42858a0b0bca 0x136628687d30f92 0x14343e985990049) (w 0x1f0426c87cf0c8e 0x21c427d8c5e8ab3 0x142c28687c90ab2 0x1f5426c82290a0a)))) (q (q (q (w 0x19344da87d48453 0xb143e082290f9a 0x2b8a114c50d0fa6 0x2d940d042c5885a) (w 0x986130838289b3 0x1f02162c2c5027d 0xf243db85598caa 0x187667f80248b07)) (q (w 0x3c2351c0f10b11 0x3c60a5858909ce 0x1f1c78083c71891 0x160c57846dd879a) (w 0x14b436e87c71e02 0x1c3e03a8b4a8dbb 0xf1c5b28af10f8d 0x160e3e38f010b06))) (q (q (w 0x1f5438583bf09b1 0x13661e087b70ab2 0x1f1a2acccc30049 0x13662c187bd09b2) (w 0x1f52249c4930f95 0x15ec01247118e16 0x1e4c04088788af7 0x1c4638887c68e87)) (q (w 0x1d9e3e780fb1111 0x8846ee823d055d 0x2fa456987f08f0b 0x247c42e8817125a) (w 0x3ec06947b79c9e 0x24fc112850d0686 0x16b43db8faf0f9a 0x10c4a786790606))))))))) (q (q (q (q (q (q (q (q (w 0x393c48f88870542 0x1c1c78e40fb9292 0xa8445180fb14fe 0x253a07dc09d077e) (w 0x3c7207dc0fb0e12 0x3ec12e889b0e16 0x44c25880d28f6f 0x226462987df0a1a)) (q (w 0x229470e8bf30086 0x227c78e89cb0e12 0x9743db83c31006 0x44e04e83bf01f6) (w 0x1f2610d82151569 0x1ea23e8cad111e1 0x22223fac7af0e12 0x2142436c88f0e12))) (q (q (w 0x24ea445cdcb0e16 0x206244fc92f0e12 0x251a46bc81f0e12 0x23b603f89551f96) (w 0x303477187091e39 0x1edc2f689ca9203 0x240408980fb04ba 0x2474385894681f7)) (q (w 0x9ac0f984868227 0xefc07d425d813a 0x1c2c3d040fb813a 0x393c48f47a18f5e) (w 0x24064c7887e8f6f 0x27408083c3139d 0x20d448049139202 0xd8c1968e110226)))) (q (q (q (w 0xbcc15f826b1116 0x248e07d809d05da 0x1d722e2c5c51d01 0x362455a8faf106a) (w 0x3ec15083270b26 0x27417682f3057e 0x223c383888c8b27 0x7dc4b387829267)) (q (w 0x1bec0f085ed126b 0x1bec49a4943813a 0x259c5a2493581f6 0x14c2d1834307ae) (w 0x1b1c286851d0cd6 0x19449a8e110a42 0x17142c989430786 0xbcc17b82ed1246))) (q (q (w 0xbf407d809d0df6 0x1c243ea43d7857e 0x27cc46b81ab1ea2 0x248e0458a728b27) (w 0x1bec1e188d7055a 0x8a249ac2bf013a 0x1bec4b3495181ee 0x24d607d893492af)) (q (w 0x4f41c243d787ae 0xf0c1df89598df2 0x189c68c498f813a 0x255c1688ce4932b) (w 0x974554893292af 0x26d604e81e103ee 0x21b446b89570fe9 0x7840fa89b50bda))))) (q (q (q (q (w 0x24024abc09d03e6 0xd141b587111552 0xf0c4e7826b05fa 0x1a2c2d649b5813a) (w 0x1c42345cfaf1c22 0x2c3407b81011d06 0xa844da868b0226 0x2404135857305fa)) (q (w 0x274345c3c3139e 0x17b436283ea936b 0x22c3e846c5813a 0x13b433a86c503ee) (w 0x1b1449188d68d8b 0x282e0fa81808d8b 0x2b8c51acc97131d 0x37c7b7831694e7))) (q (q (w 0xff45ac845f0a52 0x7cc0f6898f18aa 0xbf434f8a730b46 0x272c1e181f71ace) (w 0x29ee339809d077e 0x263c1098ca90621 0x10c40f686031336 0xf0c0fb82fd0b46)) (q (w 0x266e04e83bf1396 0xc4c18880df17a5 0x18fc539821707f2 0x19d453d85b11336) (w 0x7dc6b382fd0ce6 0x2741df89cb0786 0x7dc3f38a348c7f 0x2741df89cb0786)))) (q (q (q (w 0x139c03d449b8936 0x7b45f483eb147a 0x37c18b407b813a 0x1ec4c78aff15e6) (w 0x12542508a5b0936 0xbf40fb89cb0c7e 0x359c04e83c3077e 0x19e419383128937)) (q (w 0x126c2f6804307d6 0x255224dc09d077e 0xab416881a515a6 0x7d458a863f8fea) (w 0x271404e86fb03da 0x2e9406947e791ae 0x1f9c1f583450a1a 0x126c4e2886d11ae))) (q (q (w 0xefc1e189b50d8a 0xbf407d809d07ae 0x325c3ad840287af 0x18fa24dc6e7085a) (w 0x1484564463f8df6 0x1fc31f475b9a3a 0x84414c875b0fea 0x145c24d89f3077a)) (q (w 0xf0c1df89c511ae 0x34450e809d07c6 0x2e4418980db01be 0xbf407d809d077e) (w 0x250224dc3d70652 0x126a3adc9470e12 0xf861eb809d07c2 0x10c33c83bf0625)))))) (q (q (q (q (q (w 0xf841eb8329013a 0xebc1bf89ca8937 0x3ec04e86f9156a 0xf5c194839105fa) (w 0x37c76d437f8936 0x27479485b11722 0x2741bf83d7077e 0x7da06fc49b07c2)) (q (w 0x3034189437f8786 0x37e1eb832901be 0xf5e44d870b1155 0x37e04e80df0d15) (w 0x17bc7d789710b59 0x2a0c515860e87c3 0x1bec37c80250b4e 0x240411287b701f6))) (q (q (w 0x34c6618cc88937 0x1fc5b08df108fe 0x225c17387a1090a 0x138442086ab1116) (w 0x37c04e86fb0d26 0x16c442e89cf04d6 0x20d206fc49b0b8e 0x240407d80df057e)) (q (w 0x354c4ca866e81bf 0x1be42f78faf07c2 0x44a1f0c09d0df6 0x1edc13583e101be) (w 0x7da06fc2a101f6 0xf8649987831482 0x27437d85ed03c2 0x3ec37d83e08937)))) (q (q (q (w 0x169e37d8a8e87c3 0x1a2e6b3868917e5 0x126c04e83c307c2 0x25121f0c0fb01be) (w 0x2212385c9470e0e 0x16b47d788a114de 0x3ec37c80430cf2 0x37c1f08c0d0722)) (q (w 0xf0c50047a18542 0x1ede04e8ab5076e 0x18ec3a8856318a9 0x19cc3fb849514b6) (w 0x1f443db829b0772 0x2747948c0d1396 0x1c2c6b380df0d3e 0x1e84383894d07c2))) (q (q (w 0x78439c87f88c77 0x1ce604e86f903da 0x1be43fc8b3706fd 0x2ad23dbc9cb013a) (w 0x18ec3db83b70772 0x30343d0870b1e52 0xe4407d809d07c2 0x168c22c8e0c87c3)) (q (w 0xf84250809d03ea 0x2da44a743e181be 0x280418187071276 0x3ec37d86f91396) (w 0x13222cc1fd1266 0xc74033845901ca 0x1fe44ab89c906f2 0xd5c49d88db0e72))))) (q (q (q (q (w 0x7e41118a010e0e 0x272c16182c90562 0x250c3c1849b1266 0x7b40fa85ed04ba) (w 0xefc32b80fb0df6 0xf0c1f080df0d8a 0x18cc02640e5813a 0x1cdc033877708b2)) (q (w 0xa141cd83851392 0x1fe43db813b12ce 0x2804383893b11b6 0x195c07d86fb0df2) (w 0x272c1f080df0d8a 0x2741e181f7077e 0x24cc110822303f2 0x325c03d404d8f06))) (q (q (w 0x296c24a83e1009a 0x1a7c6b380e50302 0x1bec15880df0e16 0xf0c1f086c501f6) (w 0x3940c084a1013a 0x3ec49985a701be 0xf841e180df0d8a 0x37c072868b013a)) (q (w 0x205403f859a809b 0x3ebc02682bf0786 0x37c02186790b5a 0x2d141df82a1013a) (w 0x10c33c85ad1f5e 0x13417b82a101be 0x8940324067813a 0xaac04e804d00ce)))) (q (q (q (w 0x3ec02682bf0df6 0x1ee6f880d280cf 0x8d206fc6990049 0x1e0c07d82bf0df6) (w 0x19c04e804d05ee 0x3832026c0670fa2 0x92033c09d05ee 0x1c244a440e59322)) (q (w 0x1a0406f4235929e 0x235a12ec4a90b4a 0x2002142c7f500fe 0x28ec452431d8786) (w 0xde60cc895519c6 0x86c10a8219154d 0xf8602689348737 0x1974165822516d1))) (q (q (w 0xe7c36282ad0562 0xe0c18182ff0722 0x213c455813b070a 0x1bec37c83790e12) (w 0x8d444f886d01f6 0x2741e188d7077e 0x27141cd8e1b13e6 0xb2e1f0804d0ae6)) (q (w 0x1ba4181821d0c1d 0x1dbc65c8383070a 0x88c1ce87270e3e 0x210c46a8955044a) (w 0xb4416181a50562 0x1fd414289670592 0xefc1e188d70596 0x134436889f046a))))))) (q (q (q (q (q (q (w 0x27437d86f901f6 0x35243608d02809b 0xc0c07dc3eb004a 0x32e41c183850722) (w 0x87c1118acb0e3e 0x1bec37c82b1073a 0x2354421804d013a 0x16bc20f875a843b)) (q (w 0x1dbc3ba8b510b56 0xd14012872707d6 0xd0c1a0830305fe 0x255410e82570546) (w 0xb4416181a51086 0x181c37d82bf0592 0x21b41df86b5009a 0x235c14287f5113e))) (q (q (w 0x1aa10ec09d0786 0x10b439484a7089a 0x27cc1a486e70e6e 0x38940528ad3067e) (w 0x163c38488d50142 0xefc02682a11dde 0xabc11081fb113e 0x259c12d8259050a)) (q (w 0x235c07b81b3043a 0x21b437d809d0786 0xe447be406b8fea 0x32e401283810b5e) (w 0xd141a4871f09ae 0x1ac46d8e25067e 0x13430386f904b2 0x95c0fd889f0d6a)))) (q (q (q (w 0x1d6c111822112ce 0xa1410e82af044a 0xf0c46b87f501ee 0x1ae43686fb013a) (w 0x28645287091155 0x1d3404282df055d 0xd041a987370412 0xc0417f8e2504b2)) (q (w 0x2b4c42188d50706 0x1bec37c87090746 0x4ec07b809d079a 0x1ca46cb8068810b) (w 0xddc17f81750e6e 0x2fdc2a5809f0686 0x16bc6cd4069813a 0xe4426b83eb004a))) (q (q (w 0xcfc1c083450692 0x1a41128e250eb6 0x3dc35a86070df2 0x21446d884f0276) (w 0xa847778e1b13e6 0x235c035809f009a 0x95c436889f0786 0xefc050825b04b2)) (q (w 0x8845a64069813a 0xc0c07d875a810b 0xafc10f82250722 0xab41588383070a) (w 0x4ec37d86f900d2 0x1ac70d89f3010a 0x28402682a11dde 0xf0c46b80f7077e))))) (q (q (q (q (w 0x164c491886d013a 0x235c050806b1c36 0xa8477783c313f6 0x1a604e83bf009a) (w 0xb9c2bb86351aed 0x145c1df8eef14b6 0x19e45188dad0b66 0x10c1f28bf318a6)) (q (w 0x1341508eef00d2 0x27ea021c09d077e 0x135a034c0430bda 0x290c4278349073e) (w 0x1be41818e0f1862 0x39a41a1406b8276 0xa8402685870c7e 0x96c00b89c8814b))) (q (q (w 0xe8c202838319aa 0xb0c254895509f2 0xbf43af869905a2 0x16bc21586a9014a) (w 0x2dfc09d806b004a 0xefc28680a101a6 0x27cc46b80f7010a 0x171c44f87f5050a)) (q (w 0x181c15086fb0df2 0x7b40fa86b5009a 0x10c2f6809d03c2 0xefc050406b80d2) (w 0x1dd420f85ab0606 0xd0418d87270ede 0x210c16482c30686 0x23b41128709055e)))) (q (q (q (w 0xa1446b875b01ee 0x27437d889f0fea 0x1ad4035804d0c0e 0x17b404e81e103ea) (w 0x17b443680690086 0x36fc3c140438086 0x27437d82bf05ee 0x12e40694069938a)) (q (w 0x2724012840b0d2a 0xd0c19483350606 0xfb412d893707d6 0xa741588cb5068a) (w 0x36fc16482c314c2 0x296c27687d10f06 0x1a40c084850942 0xf0c4e581f701ee))) (q (q (w 0x86c04e86fb077e 0x10c4e284871266 0x1c2c2028cfe80d7 0xe42e682310042) (w 0x272401285ab002e 0x30344e5825b0606 0x1dbc2d086750bca 0xd5c46c89370e4e)) (q (w 0xac40fd83430682 0x3dc03482c90586 0x1e0c0fb8dbf00fe 0x121c03581f503c2) (w 0x27437d89c51266 0x10c02686070542 0x30140fb40178632 0x2741df83c31396)))))) (q (q (q (q (q (w 0xe601280219266 0x121c49983570041 0xd5c01c40698086 0x1ae02184871266) (w 0x2161df85af1aed 0x24cc112870b00d6 0xa8402682170086 0xefc4e5406b813a)) (q (w 0x1c2c70080388143 0x121c4998357044a 0x13403586350086 0x19a40c040398436) (w 0x29b45f3406b8cce 0xe601c8016814b 0x137461485410ea1 0x3ee5bd862d01a6))) (q (q (w 0x7da052c21b0149 0x29407d417595a6 0x215430a80210676 0x121c10f821b0542) (w 0x5c49982250e16 0x282052c04d0086 0x7843fb81f71c1e 0x27405280a183da)) (q (w 0x10c01c895b1266 0x294050806a814b 0xe44ad8933013a 0x305c01a40a18086) (w 0x2840128d030b5e 0x894385821f009a 0x28602180171266 0x1fda052c3bf1aed)))) (q (q (q (w 0x2740f681e102ea 0x19ac2d140fb92b6 0xd141db8c9707d6 0x2747078aa90fee) (w 0xdfc181821b0086 0x256c2438933013a 0x272c18180fb0086 0x21401285f1077e)) (q (w 0x85c49982250e16 0x10c026809d0542 0x1bec713848082eb 0x24cc112870b043e) (w 0x19b479d87d1090a 0x284033801702ea 0x188a00bc0390086 0x5c4e2403987ce))) (q (q (w 0x1a407d40178086 0x10dc78580250606 0x24cc37d83eb08fe 0xdcc1df89cb1a0e) (w 0x19cc3e88083090a 0x19c3c1809d05da 0x13400b8ab50c6e 0x28ca034c043138a)) (q (w 0x19cc24286fb07ce 0x2714026863705da 0x1a404e87830106 0x2ad431b80670fa2) (w 0x10c0268017138a 0xac412b8038802f 0x30943858485044a 0x2e5c03386730fa2))))) (q (q (q (q (w 0x2714179804d0df6 0x10c4998017013a 0x12c1818ba68073 0xd2449b884b0586) (w 0x32d46df82b10686 0x13430386fb14c2 0x1284505406781ee 0x1c1c49b4069813a)) (q (w 0x87c03340839276 0x11fc4ba85e1004a 0xa742eb84050e16 0x121431687d101a6) (w 0x604344807f00d6 0xf0c1f181f70072 0x24cc11b82150df6 0xbcc0348783090e))) (q (q (w 0x1344e28017013a 0x16bc67b406b8086 0x175c01282fd0e16 0xd143e880211552) (w 0x2740c083eb090a 0x1e0c42e81f71266 0x19a010c9c500d2 0x11fc0128405182a)) (q (w 0x12143e889e3053a 0x8dc37d8e8f0be6 0xe431a85fd07f2 0x7dc03f8933042a) (w 0xbcc034878310ba 0x10c2438017138a 0x387a033c09d009a 0x272c39e87751c1e)))) (q (q (q (w 0x1c7c393895b0fee 0xb0c1a48357077e 0x126c6df834103f6 0x7b4033870b044a) (w 0x181c37d80d30042 0x3dc0418657046e 0x1ac42e81f71266 0xbcc0348783090e)) (q (w 0x1344e28017013a 0x18d42fe85050086 0x2714179885d0072 0x8540268043013a) (w 0x7cc7ac4017802e 0x271400b809d0043 0x1b4c28780d28073 0x29404285a5004a))) (q (q (w 0x30344e589330542 0x2740f98e9b0ea2 0x10e02689c5002e 0xe402182ed0d11) (w 0x1f2201cc9c5013a 0x18d425940438432 0x13400b80430072 0xffc2594039938a)) (q (w 0xa841df8eef0042 0x1344e2809d002e 0x5e00b85210072 0x65c4ac40218ae6) (w 0x9414482570606 0xa841f58d79135a 0x18d404e83c3077e 0xcdc1848467009a)))))))) (q (q (q (q (q (q (q (w 0x240410b80a51a86 0x273c15083bf07ae 0x17bc00b809d0786 0xe60268635173e) (w 0x34dc01c858d1359 0x17bc5cf8be712c6 0x18d45b08b750226 0x273c48080b50202)) (q (w 0x145428d80d30042 0x3bbc1e180170a46 0xdac02682a1077e 0x10240894039813a) (w 0x34bc021c4f716c2 0x3bbc00b8913016a 0xfa402682a1077e 0x27428a80d30072))) (q (q (w 0x2d8201cc0170ae6 0x44a033c0170116 0x222c1b18e11161a 0xf5c01283690606) (w 0x24041e189cf01ee 0x18dc00b80390e22 0x27402683bf0042 0x1a4700804280d3)) (q (w 0x3bbc31a897901a6 0x3dc1df82a1009a 0x8448083c3139e 0x5c01c8711013a) (w 0x169437d8a588087 0x10ac2d78113044a 0x1a600b8901009a 0x1ae04e8dc30d8d)))) (q (q (q (w 0x44c01283031619 0x10c03585ef00d2 0x273c07b83bf07ae 0x27401089010786) (w 0xe600b80390e22 0xafc4b180671531 0x3bbc37d866f0cda 0x273c02682a1077e)) (q (w 0x10e00b809d0786 0x87c11285e10225 0xbdc2138c25055e 0x18d437b8403057e) (w 0x139435f80430c6e 0x8448080390d86 0x1bec1df83c31dde 0x5c02682a1013a))) (q (q (w 0xe62fa8a6c8043 0x5e00b802104d5 0x287a010c9511b8d 0x68400bc09d002e) (w 0x5c44cc86d08087 0x353a026c00f0016 0x5c611406783da 0x1ae686802480d3)) (q (w 0x1fe45f89d90341 0x284c041c2e90301 0x37544ec88bf0942 0x2764c48ba90352) (w 0x22ba050c0171681 0xa45e340a597ba 0x147c5d487ed01f7 0x5d63c889890227))))) (q (q (q (q (w 0x6bc57b8e630341 0x1b3403f80170d9a 0x34745828d650236 0x1fb40d4851902ea) (w 0x5c4c487911752 0x3ee23680fa80ff 0x120a089c1130f21 0x66c0a28c630956)) (q (w 0x4e429987230872 0x1e209cc6cd014a 0x11a433982e91026 0x1fe408d8bc70966) (w 0x6a40ba81af1d36 0x1fc25087910fda 0xffa0bacba91312 0xba45098139157e))) (q (q (w 0x12cc22684690ce6 0x20ac2508bc70a42 0x1554287827b116e 0x1fc0d48e9b0236) (w 0x2ea43f68b050fc2 0x5d440289890f22 0x4e600b8b9280ff 0x1f520bac0170e29)) (q (w 0x23a20cdc7cd0d96 0x24fa0d0c8f10d96 0x17ec03c41e18d96 0x8762c187bc83ef) (w 0x199204ec09d1121 0x17aa110c0170c8e 0x6d43c54235802e 0x6e43d942378f1e)))) (q (q (q (w 0x290a11bc2370396 0x7e41a142598732 0x5c5aa41fd83fa 0x317c3568b3484b7) (w 0xc0c1a3804884d7 0x3e44be4049847a 0xa164f2802481f3 0x364a14ec6cd11e1)) (q (w 0x32c443f42a38b5e 0x2cb2164c8791112 0x5c56a42cb802e 0xb9e261802485bf) (w 0x9217fc30b0049 0x1aac0124301861a 0xc3634980248617 0x9218cc6910049))) (q (q (w 0x1a5c012431b8d2a 0xcee2d78024866f 0x921b9c6790d61 0x19e42d643779332) (w 0xdfe347802486f3 0x13421c0c01707b9 0x5c29b439b8cf2 0xe7e00b8c1c873b)) (q (w 0x1af21ebc0170d75 0x5c35b43dd802e 0xf8e00b86b887c3 0x921f2c4b90049) (w 0x1304012441f897a 0x121e33c84ca88b3 0x9224dc4c90049 0x5c33144ab898e)))))) (q (q (q (q (q (w 0x12f600b86ee8973 0x1982260c0170de9 0x5c37844c3802e 0x132600b86f2898f) (w 0xc4a18bc679062d 0x1aa401243138cf2 0xf6600b83d88997 0x274a268c017136d)) (q (w 0x19e43c444d7802e 0x146e56e802489db 0x9228fc6790b65 0x2f4c0124533963a) (w 0x155600b87d88a6f 0x922b9c01712f5 0x25d4012457798be 0x163600b85e88b0f))) (q (q (w 0x922c9c9f90049 0x5c4ff44e189c2 0x168662680248b37 0x92144c6790511) (w 0x19e45b345a78cbe 0x16be43880248b5b 0x922d9cc170049 0x27f401245d79932)) (q (w 0x17ae66380248bd3 0x92215c42b0049 0x327401245ed984e 0xc8e00b83228bf7) (w 0x28322fec01712dd 0x326c012460f8cf2 0x18ee33c8c7a8c67 0x34aa31fc01712fd)))) (q (q (q (w 0x5c662465d802e 0x19865ff80248cbf 0x92331cd570049 0x363c012466593c6) (w 0x19ae33c8d8a8ccf 0x92340cc7f0049 0x375c012468b9bb2 0x1a4600b8d388d1f)) (q (w 0x92349c017162d 0x14d401246959af2 0x32140124535802e 0x1a6655880248d2f) (w 0x92354c0171805 0x38dc01246ab9c2e 0x1ac600b8d448d5b 0x25a22dec0170b79))) (q (q (w 0x5c71646b7802e 0x1aee74280248d73 0x2ba235ec0171e7d 0x5c71a46c1802e) (w 0x1b1633c8b628d87 0x35c2374cb350049 0x19e477a46ef802e 0x1bce7b680248de3)) (q (w 0x9237ac679193d 0x5c5c346f99e72 0x1c1e33c8da48df7 0x3baa384cf990049) (w 0x3e84012470b8cf2 0xe3600b838c8e23 0x9209fc13f0049 0x3dbc012471595e6))))) (q (q (q (q (w 0x1c4e38980248e47 0xda2394c6790f19 0x19e42ba43698cf2 0x1ce633c894a8aeb) (w 0x24e2269c4d30049 0x5c071473d802e 0x1d3600b8a9c81c7 0x322a3a8cd030049)) (q (w 0x5c485475b802e 0x1dd64b880248ebf 0x22c2346c68d0049 0x19e44534783802e) (w 0x19e46f34789802e 0x9400b8b9c8f17 0x1e8633c8bca8f1b 0x1b423dbc6791c0d))) (q (q (w 0x19e447946d18cf2 0x1cfe39f80248f93 0x133a3e8cb790049 0x346c01244cf8cf2) (w 0x1f9e00b8a968fb3 0x33aa3f6c0171949 0x31cc01247f5802e 0x20d665780249027)) (q (w 0x92187c30f0049 0x2f2401248419d3a 0x217669e80249097 0x2182436ce010049) (w 0x39ac0124861802e 0x222e71c802490e3 0x9218ac6790629 0x19e447a48979db6)))) (q (q (q (w 0x3a34012489f802e 0x22c66f98024914f 0x92460c0171181 0x5c6b447538ea6) (w 0xb1401240178cf2 0x19e66ba8024858b 0x92042c0850049 0x2f04012407f80fe)) (q (w 0x9ae135802491af 0x8ca012c2a30049 0x2634452423392ba 0x236672488b48547) (w 0x10a476c1e31435 0x1e7c02148f392c2 0x240634d84c891eb 0xf72485c6270981))) (q (q (w 0x8a46cf491386a2 0x225432688a29247 0x24d624582209267 0x1e249ccdeb0085) (w 0x5ac0c9493f8c9e 0x288c2614943819e 0x152c1cf494b8972 0x1b760e786dc92a3)) (q (w 0x205e3f881b1102d 0x10a4abc7710085 0xe7c43f49599452 0x22343b8859892bb) (w 0x157c6af4969911e 0x25c60d8831c92df 0x21d24bac75f1109 0xa224bdc8010786))))))) (q (q (q (w 0x223a4bfc54109ba 0xfaa4c6c7710596 0x5344b9498f80ca 0x2f20ecc1d91323) (w 0xdac4c74995825e 0x6dc0de87b910ea 0xefc1fd89569333 0x6dc0e7897a9337)) (q (w 0x2f40368ba0935b 0x3c1402149b5834e 0x1b345ae887c936f 0x223a4e2c88f191e) (w 0x25c443f49c98272 0x21fc5e3879292e3 0x6ac0d881ad0f72 0x1f7444183c31002))) (w 0x1397 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,747943139193203493313626833524281784881847930743523753990),(3,14499438098204019736582),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(11,15704416366),(14,10847144907794660253719),(16,1013393482733314071),(18,1121525515335147634),(20,1013431425616298014),(26,8892398125847945208020),(28,136904701452454),(33,999534),(36,166076904860040403977992385416869901115438),(38,128655411011707),(39,66800826086393288456257672),(40,4462669911486872350414054800654482),(41,117658348617751),(50,12953460790),(51,8412728727937190682781),(52,8188158031),(53,1035946121862733938),(60,1425454),(61,963826950475472910),(63,864778000343646241),(65,8892344067805116891281),(66,71335294367415393269940338),(67,1085491220019675281),(77,95668115996815),(78,7084387480707046834209),(80,8389509179),(81,24482814103226471862681617),(82,864776895596863519),(85,564563830191873523129261367439),(90,136904500150425),(92,66498631664601462463430801),(95,62871116281940435107168392),(100,12470512453669039538246),(102,4538191806897808728081),(103,8117414157133615882380),(105,1753174),(111,124258908258418),(113,292766415130451997),(114,70730573176183745253277810),(120,66496823753066854281781387),(121,121508719665298),(124,33551270554512861903970329),(125,8412728694399401336862),(131,5903674260600472608903),(137,8301899611169641209886),(138,508960090381475872),(141,8043645194137707954209),(156,8389509211),(158,8043618172539943247899),(159,121510666362994),(160,75264524642091273853288628),(161,131951596789784),(177,837756402579759239),(178,544751652587908354480348020884),(179,702645114417717281),(183,1116998273186873401),(184,15704932475),(185,1026944424796692625),(186,8187928623),(187,53199119357155448965939336),(188,62871263855890825760309384),(192,1085491219214500000),(194,8265006138415116664865),(205,128653062004760),(206,121510666264714),(207,68916925971635947659427976),(208,15704481870),(210,8855274904080005603375),(225,711654513232846881),(227,1008911880117420065),(230,1008911879848984609),(234,72542633375163836296192038),(236,1026944424796741789),(237,1035946125889290383),(239,8412728728488221335697),(240,1053968765031506022),(247,869298093518168209),(251,1121528812326428718),(254,3691274262),(256,1026919682631073959),(257,94018043199622),(258,98416089710726),(259,124804368777350),(260,14905419600110310195234),(261,92918531571846),(262,95117554827398),(263,99515601338502),(270,1008911879848075288),(272,508963937866866736),(275,10847144907794660253702),(276,123709487775768),(277,1121523314097250473),(280,95668787273862),(281,58034859457020327440465934),(282,8188207183),(283,711652313672458273),(288,297137347494716231541116469282),(291,102265185591326),(295,127006882013353),(300,4612203968122623287322),(301,67075511279647),(302,97863179329587),(303,8855419042361449373723),(304,166075409356751651308898579787185544970250),(305,10994736881380184383498),(306,14362820694),(309,74962071826278524663537778),(314,837765199746654346),(315,1053944579064430763),(316,554009282405130265),(317,14362001441),(322,1062978720179241074),(324,8117553798412569755763),(328,1058470170803470504),(331,1121528813870252205),(334,8255135822),(335,507612242114560930430376452250),(337,8855301948774091194429),(338,4095429416182511689750),(348,11879637135),(354,8412728729038178885746),(356,131956428718134),(357,8389550190),(362,123616834470152191827386402),(366,2271877479334687806636249575604240),(367,15436038191),(371,120410953375858),(381,8855301948225745174700),(383,102816485367922),(384,99517816004722),(386,15705358447),(387,11289920815357093109778),(388,136904768463029),(389,136905640812658),(390,134155586650226),(391,1098998718152204402),(392,102266662445202),(393,102266662445171),(394,116010557792371),(395,102266595065971),(396,134155586912370),(397,134154512908402),(398,12952453150),(401,307045703955143720059131199554),(405,136352327991353),(409,1035913683047817277),(411,1099002567986659442),(413,129208120270962),(429,563016478237302816),(430,170161456641856318416019719584051330777122),(431,292766964819157017),(436,1121528811319795827),(438,1121498023584800846),(441,134704402956403),(443,842271545871089778),(444,15705333875),(445,37178933357983199677308966),(447,124808731189362),(448,35737886392352),(454,436899746691670033),(461,981901281160478835),(462,6510215200),(463,6510313504),(466,128657893843040),(468,8412584594056007590023),(491,8121122872),(492,35738154893344),(493,136355146326136),(494,8121024568),(496,8121122920),(497,66528238960696),(498,118211795902578),(499,914291202865094670),(506,14794739153262386675778),(509,16711630971),(511,1117025214175879373),(512,67078330368097),(518,8855491120853322530830),(520,8302021236950171861131),(522,85770161840156),(527,120410819158130),(530,711616574578409497),(533,1121530463406276722),(538,7121294485151041167390),(541,12175328519691929477130),(546,128657491894475),(548,128655343706179),(552,1008911880251703329),(555,277331515939638287204440408098),(556,117112149532786),(558,941311152100073486),(560,562999986166915101),(566,15101141145),(568,644071375254192175),(569,302090920856209824533436432410),(572,8295777898883607280199393268129810),(573,360331405865566222),(574,47833453879321),(575,495439944778072078),(576,495439944778039310),(577,495439394686681102),(579,981902380739747955),(584,1117019163841142838),(585,126454038650904),(589,120410684416114),(593,1080992018707652811),(597,118211661160562),(599,106994436563929452900040754),(601,125359426732185),(602,53329938087965),(604,508967238280806448),(606,563017031416119388),(608,563017030879117372),(609,508967238281003056),(611,563017031416119356),(612,563017031415988284),(613,136905641074802),(615,8080637785666051260531),(616,436899746758787103),(617,68916815462319288170643570),(619,563013732813996092),(620,123155503128600),(624,124259109585010),(630,1062974317032202355),(632,4243043903368260198426),(633,126454441107538),(634,5839142934),(635,5839044630),(636,47834259308566),(653,986406529451376754),(655,15436898419),(659,102264246067216),(663,37178048031371698632917006),(665,1017933926604423282),(666,53801811172330366824841242),(667,1117016966630621298),(668,302090920634826372702982586390),(670,121510397894811),(681,123159933321309),(682,53331615801361),(684,1017933926738837618),(685,122408351372412926619615298),(686,15704481846),(688,4169428061659701960721),(694,8486150840086859743246),(697,53331682918431),(698,9187564043223495450739),(699,74962071826278524797993074),(701,37783138157505163148353567),(702,499952891126800416),(703,544988886527975456),(704,4612122917624390869009),(705,1008889883777048600),(706,864777999538044961),(707,1058473471284658290),(708,8117283551094550700171),(709,47833453682713),(710,13282200732404980432968),(712,869293696008462390),(713,124259646742642),(714,1008911880116879393),(715,1080992565912526906),(716,68727597850734),(717,7718420571),(719,4243142982560129671193),(720,1062978720179503218),(723,9003029041347177382002),(724,9187505493132153798771),(725,194621209395299),(726,8670983144970533838963),(727,614090803705735665615608791154),(728,15705358563),(729,15168348274),(730,562985691509096496),(731,508960089509019662),(734,991333),(738,134702188298408),(740,1117024664621220021),(741,14160683030),(743,36574175502955779451183151),(744,9187564045425673085073),(747,129208120156274),(756,990912325082046578),(757,8338914727845094899826),(758,8855495628300301713522),(765,1121520564580032626),(766,292766414593564689),(767,1117024664621465800),(768,1080992019110232232),(769,1117020816129196200),(770,1117024664621220008),(773,8188182593),(775,134705007009907),(776,486447588594638895),(777,8670987639222433071242),(782,1058472919313989746),(786,8080538682834816122944),(789,297137346941367964621597106216),(790,8892357587952868188320),(791,391858252256043039),(792,13429788191944845393964),(793,8671010171516100378738),(796,71032730754029767500349595),(797,121510196109427),(798,131957302050988),(799,7382720571),(800,131957301805228),(801,9150639005135713271921),(812,309521886228307428464094838833),(813,4501514514073699942432),(814,508963937866612783),(815,508963937799503889),(816,129208120057970),(817,1117016964482875506),(818,8671014676764995158130),(819,1099002568590942322),(821,1080930438875078768),(828,72846451641952924212052082),(832,1017928976990093426),(835,563016481592983602),(836,16175046832),(837,1049459124130234482),(838,9039895508444775866482),(839,8412701704137785655410),(840,63229301317711),(841,7181131823),(842,71335294367411545180586098),(843,1058472919582457970),(844,990912327095312498),(847,1085496168560730313),(848,1080993118353596618),(849,4462655047742924050855373231497355),(850,14905523218638552064018),(851,10884029392041627942946),(852,67077793243167),(853,9187537021625127215218),(854,86869069914142),(855,4058639521273291857951),(856,9150296665039216836638),(857,136355885252788),(859,292764765259038737),(860,292764215100571665),(861,1080988716816547951),(862,53332488675360),(864,292766964282286097),(865,292764765259030545),(866,1117024656701653102),(872,15704481907),(873,4243192539750297198647),(875,4612167956919938072655),(878,8264825945497660825633),(881,9150593972440189042721),(883,9187505493131415257245),(884,1099007517198532722),(885,864777997994369054),(887,74962256289170577322721336),(888,12483256435),(889,8670996659068286460018),(890,8670987648570161209459),(891,9187564043773251289260),(892,8080642265625910141042),(893,986399379404103712),(894,1080980472493310064),(896,1080932088477917263),(897,544971292731113504),(898,1008893182312103969),(899,981902925864427635),(900,1116972981198831730),(901,837756400364838942),(902,614090803521092519613805625392),(903,515045021133498247701884706958),(904,124255217016946),(905,299615947951673170663626432550),(906,1053963273782337650),(907,3800281511003024515097),(908,4888625262593950509262858871750796),(909,14351864145614343323654),(910,698125016478736426),(911,14315123789751604543522),(912,2312442300355490579888528234397714),(913,990912328974811250),(914,15089733908562725388294),(915,15089887040847405711394),(916,136347294523470),(920,3318037),(922,15436054639),(923,14647165183078376472610),(924,1013427577660858483),(925,7564079388915934544008),(926,292764215570325529),(927,15369388146),(928,517946946456272922),(929,79168461332495),(930,3350823),(931,3186987),(933,8412701696994047139994),(934,292766415130460189),(935,3186995),(936,1058473471284396146),(937,8671010163816297185394),(938,58034269170230913495998497),(939,8892267458775312760857),(940,1026942225773822109),(941,53332153073696),(942,1035926881885814886),(943,8188125263),(944,15052993570294320398402),(945,1008911880251637793),(947,1080947480969535511),(948,3187027),(949,1080944184179867760),(950,702641815480746012),(952,909366),(954,1121523863517569138),(957,1116991675178483832),(958,1013430875927584921),(959,8634085138375918829601),(960,129206173704365),(961,8080367511959551344662),(962,33248670020594948546748430),(963,508942495175229478),(964,1008893185667891247),(965,16645005427),(966,53801811172329814988398618),(968,864778000343957537),(974,14430052505),(975,16108044399),(976,119860928594035),(981,544756487922148345432622899340),(986,4501415426636164587551),(987,14630740083),(996,83571139043352),(1000,1121520566325100658),(1004,995413728706117746),(1005,86865042857999),(1011,8188157999),(1014,123315045737123897561071648),(1018,119857371529246),(1022,68725987041312),(1023,1058472916629209118),(1029,116004315455513),(1033,8670956121169920614514),(1035,8633787881006215995425),(1037,8855473044873370066975),(1040,563016481593196636),(1042,80273610948662),(1044,837749804301860922),(1046,74960263297668294092652576),(1048,80273610948686),(1049,1085492868750647441),(1050,1017931725836279922),(1052,981864992377716826),(1053,1008886590141939808),(1054,7822338331537795268742),(1055,47833453879327),(1056,37783138157505163483897887),(1058,12885901422),(1059,292764215704543257),(1060,63475173277808086433841299),(1061,9187537018878160076914),(1062,950357939344203914),(1064,98967590600828),(1066,1044962122310992040),(1067,1062978719844090065),(1069,129199931744299),(1070,1058472916428152946),(1071,43525498965726703066202143),(1072,8188207211),(1073,616566985867583820107105140768),(1074,564567458592767445992035500180),(1075,111611974123661),(1076,95668787273871),(1077,554663635604325655665584472097),(1078,1058472921327566962),(1079,1080992568462647392),(1080,4685796232327918636607165634232434),(1085,66499000698567076326113426),(1093,8265127751551800180850),(1099,136354610167922),(1103,14630674542),(1107,75264229494198740293148786),(1112,986406525491798130),(1116,5755929149780385038364),(1120,542281209871246917803211751438),(1131,131956629979247),(1132,72543814183016161840848928),(1134,4612194984014522097711),(1142,542279700448223087761007190156),(1145,16108011642),(1146,16108044410),(1147,69520318880206195565912095),(1148,1080969472007086127),(1149,1008926173902381086),(1150,554663635604321152065554440225),(1152,1103450636370542652),(1153,1080987063321100335),(1154,128655746351151),(1157,1067421839351578684),(1161,66527433334839),(1169,7932964728595670114328),(1177,128655343607866),(1178,508963939007717424),(1180,15704473647),(1182,8855274878243026100282),(1183,11677851755),(1185,4462669911486872350414054800588938),(1189,19940712121438404135620792215157440546),(1192,14831853600),(1195,999478),(1196,131957100232826),(1198,123151476768800),(1199,508960089509019718),(1200,16108011631),(1201,125358554357963),(1202,131956831797359),(1203,4058499894839557218321),(1204,16643940406),(1205,4058747620858488348719),(1206,9150621011627119288416),(1207,4612231017210728374301),(1208,1008912423027220509),(1209,8412728727934975844506),(1210,126452025122870),(1211,125358755643545),(1212,136904500240588),(1213,4295409694),(1214,33551270554512861903970326),(1215,990912328907702387),(1216,544971292731129894),(1217,74962256293719262832951494),(1218,98967590600758),(1219,126456320450662),(1220,1008911880251736097),(1221,136355146301551),(1222,942134),(1223,869298094524858422),(1224,8412728727934975860893),(1225,128657491705979),(1226,62870046267196970477142156),(1227,131947905556534),(1228,75262568967411651234242591),(1229,16711688246),(1230,136355885326521),(1231,8043744303020015943879),(1232,74962256289207962059456542),(1233,66528037625912),(1234,102266997989522),(1235,1008926175781675104),(1236,4612122903329330626591),(1237,711647911263723535),(1238,53329938096153),(1239,8412728728488691105946),(1240,12952387614),(1241,4612230989720387510304),(1242,34563173469656785476223921910176612406),(1243,119859250577462),(1244,1026944424930943129),(1245,14631256187),(1246,128657893744736),(1247,80273610948732),(1248,864771402066083904),(1249,1085496718383489169),(1250,990902979367231542),(1251,1035951066040360999),(1252,7382720566),(1253,990898031363014689),(1254,517946396431925270),(1256,1117015865775882297),(1258,14315123807345938333762),(1259,131951999442974),(1261,131954281144384),(1262,10670784566),(1263,11031603344631304355874),(1264,15704490095),(1267,127558852821206),(1268,1013426478417846350),(1269,126458467934310),(1270,1121524408642306150),(1271,68727597850680),(1272,1085494517279613073),(1274,1121528813870391469),(1275,563016481593065532),(1281,4612167954171159003215),(1282,126454441304094),(1283,128653464559646),(1284,102265050898493),(1287,1053928081825734717),(1288,105560565874735),(1289,105564794118208),(1290,8486213898726973644817),(1291,7084346957107501006992),(1292,436884902009765920),(1293,66196252509633430609363084),(1295,1581102),(1296,132505111175335),(1298,16711983288),(1299,1085494517279621265),(1300,131957100232815),(1302,1053965465556877359),(1303,1053965469784858720),(1305,129206173802669),(1307,35738154827808),(1308,562985691307573277),(1309,4612167936026263920666),(1310,136351858401432),(1311,136903626702872),(1313,517946946456313882),(1314,6494024117452704669832),(1315,72846525428928116719730856),(1316,1085496717511073962),(1317,136352328261805),(1318,1035947767102824487),(1319,277330306866150144393750085666),(1320,414381199000559647),(1321,4169428079254035619857),(1322,8633886968998272032847),(1323,7121285482350571135129),(1325,1085492869623087313),(1326,950310105017442335),(1327,1116979576859156510),(1328,252231818252902425),(1329,4538173794149170864150),(1330,596758434119136615022704508942),(1331,9150639008432972570679),(1332,1008893188151312417),(1333,563012083009683516),(1336,8265127720761850642528),(1338,5050916748228279694518374927654944),(1339,37783396411907901363773471),(1340,98410049232918),(1342,1116976274834137143),(1344,1026944420635943057),(1346,127008760782983),(1347,7342299593926838247471),(1348,3894655970672827581642032573849633),(1349,990912328639144095),(1350,463901551636111382),(1352,129207784136843),(1353,4501298320399858393117),(1354,986406529451647123),(1357,1008911880251097121),(1359,8634085138373972074527),(1360,517946396499173414),(1361,123157785567328),(1362,4501523521823851372599),(1364,252231819058208793),(1365,544965794837291033),(1366,517946396499173398),(1367,1026944424931451095),(1369,1121528813870399654),(1371,544756488992145071750031548561),(1372,8043645194133748531233),(1373,495447091603677254),(1374,1013424279126278301),(1376,797195961876471822),(1377,68726859243579),(1378,8080390061846948790396),(1379,7489873533320496013343),(1381,1080990361922691111),(1382,1008911879311573025),(1383,1080969473349263407),(1385,562982392370028573),(1387,1008926176183844896),(1388,1080990361923018823),(1389,1026919683100868776),(1391,14832771126),(1392,102265051373596),(1393,1026944424931451080),(1394,1058469622188753101),(1395,7084252354570109820987),(1397,282280554205729115229634494482),(1398,864778000074915873),(1399,15302631633),(1402,125359426822348),(1403,8855148809891133005857),(1404,136904500322508),(1405,8634085138376321482785),(1406,8412728721890346262685),(1407,1053963273782313164),(1408,120410617782426),(1409,123709823721632),(1410,864776898683871263),(1411,68725986828317),(1412,1116928445675601952),(1413,4464503914743111925791),(1414,463901001544753174),(1415,4169446081556575019022),(1416,123617277192009961460531234),(1417,1040455772226838663),(1420,1630359),(1421,4612194984015730270287),(1423,1080947480969355321),(1424,1013430326775750810),(1425,67626475421728),(1426,118211594494102),(1427,783705503623798799),(1428,1035896089855279126),(1429,116006731833366),(1431,4612235493320014839834),(1432,1013430876196315281),(1433,8892389116999087431895),(1436,544971293066723360),(1437,67077793128495),(1438,1085497268139204777),(1439,66526963695648),(1441,1121528813870252208),(1442,1035907082286850064),(1443,968379483605401633),(1444,1085496168627806416),(1447,711654513233231905),(1448,1080993118353334442),(1449,15369453691),(1451,132506856513737),(1452,130306826453197),(1453,508966138500882511),(1454,990912328102273183),(1455,8412701700842472407194),(1458,102264782938136),(1461,8264852999535111446559),(1462,3800470679781707800623),(1463,8301958157414907936913),(1464,136352327385145),(1465,562982942729977882),(1466,56630687948822),(1467,274852008567090856346597449757),(1469,8892357587952868163744),(1471,14361845782),(1472,66496823744058005826723980),(1473,55616491349509745386070151),(1474,136355885252797),(1476,614076293754570188337744969758),(1477,136354475983053),(1478,8744238626131537256495),(1479,1117020815726657748),(1480,103916332540050),(1482,4611978784841914384401),(1484,72846082531392026856136735),(1485,508950193299922958),(1487,1121528814205984976),(1488,716156463526002742),(1489,1022419930287661190),(1490,391843957598208031),(1492,864778000343892001),(1493,562999985160208413),(1494,15705055355),(1495,1302574),(1496,37783433278374451018612767),(1497,132505983885488),(1500,1040455773166362759),(1501,2515308503280075497729613917339700),(1502,1085496168627699916),(1503,4612231017211802509372),(1506,47834258989081),(1507,1026944424863801489),(1510,1013430876397363345),(1511,9187564044875917402320),(1512,1058466873409683661),(1515,12483256421),(1516,1058466323049701515),(1517,47834259185695),(1519,1062978719844090060),(1521,71335294236808805858263178),(1522,123159665287320),(1523,1085495068847743176),(1524,1085492869622636697),(1525,544999333096251417),(1526,53332152991766),(1527,1117024664487215302),(1528,66496823744058005491163275),(1529,9187564041576979857568),(1530,1085481872358776937),(1531,9187505493132220833937),(1532,1085496716772876464),(1533,4501442453732627988506),(1534,1531950),(1536,562985691509030944),(1538,4243016880121228550169),(1539,8043645190835213647905),(1540,544971293066715168),(1541,123708816728209),(1543,8486367051900562833455),(1544,869298643206905910),(1545,74959230550247482564509726),(1548,981886983818403975),(1549,4169401045560032878617),(1551,8855495625552462184620),(1552,4169401060405050613791),(1554,86871082655759),(1556,63228026216470),(1557,5903674262249538740366),(1558,70428083376767420421308561),(1559,7932964730244871307328),(1560,4243142982560129671199),(1561,8892389114799929794740),(1562,1053922586415644795),(1563,355825057190502431),(1564,4612194960923368480800),(1565,481935193277063238),(1566,4612230989720387518496),(1567,119853277626400),(1568,62128917176352),(1569,132506990485703),(1570,544757697290793403921059741836),(1571,118211594018951),(1572,67707889543628764386123809),(1575,123160135155913),(1576,1022384193340588082),(1577,75264524628598619060306077),(1579,1085494518957547718),(1580,1085494518957662409),(1581,1022384193407967282),(1582,463901001343385614),(1584,1044962121573015718),(1586,1085496717980950733),(1587,15704383542),(1588,127008761258150),(1589,716158662817660982),(1590,8412584596254762442891),(1591,968389381894381703),(1592,1035947769317416999),(1594,981868287690530839),(1595,9187564045425672847533),(1596,1058466873409265803),(1598,981886983951990811),(1600,119859653337152),(1601,136349642924089),(1603,515041091755766724918108102792),(1604,563012083009585200),(1606,1080969470195408960),(1607,12483256374),(1608,9187564045425673273569),(1609,123615100291544634567647238),(1610,107295856132375647535620130),(1611,1026944424931295389),(1616,1085497266528444587),(1617,869296444452053046),(1619,57128423418805974448898184),(1620,120960977551507),(1621,62870636662092568835793031),(1622,6862999541770848927915),(1624,67077793390671),(1625,8043618172539877081231),(1626,544965794031984665),(1627,1008921229120831632),(1629,128655746261056),(1630,1080993112984207494),(1631,129207784546474),(1632,1035946125889290374),(1637,128657491091546),(1638,91812912316438),(1639,1116998271307816990),(1640,4612194960922563051549),(1641,8043748777478558138458),(1642,1040455772025503878),(1643,1117024661869035577),(1644,8265123235304366096417),(1645,8412701704141543784598),(1646,4169459592354651750414),(1647,62871706577752443885592712),(1648,981890284366184512),(1651,64986551913254707258335368),(1652,864777994169081871),(1654,837768498281513018),(1655,72845344589573134576918664),(1656,810742502202261534),(1657,213862662881379),(1658,864790096045736000),(1660,1085496168627437740),(1661,1008893184392421391),(1662,1040455773099180166),(1664,1035945574924869696),(1666,995415378779332754),(1668,136355080093864),(1669,8892375604000980631728),(1671,119853277749326),(1672,9150296712868308394014),(1673,127006881923171),(1674,1008902534402867233),(1675,1080950779504091151),(1678,1026944424327389329),(1679,130307766091985),(1680,123159933050976),(1681,1085496716369961130),(1682,1085496717980590253),(1683,990912328102027403),(1684,1058466873409249419),(1686,123159598211216),(1687,1121528813870227632),(1688,1085494518957547689),(1689,869298093518282912),(1690,436884901741330463),(1691,1121528814205984944),(1693,64987511238522682488291475),(1695,66528238903352),(1696,119857371635742),(1699,990912328639144093),(1701,136354877866095),(1702,126456723005504),(1703,8412728727936787808413),(1704,508942495779250208),(1706,1008893188419584033),(1708,126458467835994),(1709,4612231017210325721117),(1710,12483256398),(1711,4612231017210392829981),(1712,119860794843274),(1713,105565599522880),(1714,8412728727938197094553),(1715,16175112368),(1717,126452159406151),(1718,7084252339176946802713),(1719,9150666051479267647654),(1721,1117019159747502185),(1723,8707921672960638042284),(1725,1080993118353195178),(1726,9150639029324163661929),(1727,8634098664021563957402),(1728,15705260155),(1729,1026941125658288282),(1730,1026944424931418269),(1731,4612194984014454841361),(1732,124806650757288),(1734,4612194984015663161404),(1736,990912328102273181),(1738,8412710711340798935190),(1740,1085481873164337325),(1742,1035914781552861214),(1744,1040418382992457758),(1745,1040418383730794526),(1747,1026944424528289937),(1748,797193762584780814),(1749,8264843959344669401113),(1750,9187564043226448634056),(1751,66499000662499239999717418),(1752,1053941280395296874),(1753,1026919682631098536),(1754,98967590600782),(1755,126449072070695),(1756,128658296397871),(1757,9150449835258994761792),(1758,9187564043226314031272),(1760,1008926170479853643),(1762,463924642386993199),(1764,563016481592959023),(1765,1008905284121591904),(1766,105563787485248),(1767,117657944973335),(1768,15705055343),(1769,1117019159478525991),(1770,105560498765883),(1773,4058639521273291726862),(1774,391843957598109727),(1775,126456723095616),(1777,119859653230656),(1778,355810761995763743),(1780,126458468499520),(1781,15704383535),(1782,105559626481696),(1783,8486213926217247629345),(1784,463918595744325646),(1786,1116978473857392668),(1787,69521130699082720946569280),(1788,737845512785097024938428432422),(1789,123315045737123898500644930),(1790,1058470171944280203),(1791,123617129618052973334986786),(1793,105565599416384),(1794,56825306493165181198278795),(1796,1117012562409168989),(1797,4243021385370123362333),(1800,1121530463808970936),(1801,9187564045975429071022),(1802,1117015867520909344),(1804,562985691509096480),(1805,1121521666641600657),(1806,9187564041576979849376),(1808,981853444753506336),(1809,16645005492),(1812,116004315652127),(1813,8855301933380123099169),(1815,105561505775707),(1816,517963990765592607),(1817,15704998011),(1821,1121528813870096557),(1822,436896997912944662),(1823,123152752181295),(1824,563016481257562203),(1825,1121524407836917814),(1826,4612231017211466883163),(1827,15435948079),(1829,1080925490602582075),(1830,119856968982552),(1832,1085495068377850032),(1834,981870488928608284),(1835,128653061906456),(1836,1085496717980688557),(1837,463901001410535438),(1838,4464503914743112024095),(1839,4464621008333423632416),(1840,16107036719),(1841,85769491177500),(1842,9150287690829002579996),(1843,716158662482206859),(1846,36876332941170422308986906),(1847,302090919454090619203161899030),(1848,3837386685927263756335),(1849,711631420401696798),(1850,74960485050447180498993181),(1851,981902372550991895),(1853,75264524642111064458494120),(1854,9187505490933130649757),(1859,131953878589552),(1860,8412584596254762442899),(1861,55617266144289887205113992),(1863,1085494517749383337),(1864,74961886858856304440893471),(1865,495439394216599566),(1866,62870046285209169762017416),(1867,508942496047685664),(1868,72846193360505497414279337),(1869,8892357587952800628889),(1871,131957099815024),(1873,544992736026566711),(1874,131956026073200),(1876,68916483177718935928864908),(1879,9150395803062139101241),(1880,810742502202245148),(1881,1080962878159519856),(1883,1085496168627544240),(1884,1053962166686457949),(1887,616566986052654815771297906832),(1889,864778000343506977),(1890,864793391291850816),(1893,6862891410292029530143),(1894,463918595677020191),(1896,463924093772226582),(1898,1117021362931589240),(1899,74962256293718159831400582),(1900,128655343722619),(1903,1117015867253219528),(1904,128655343706166),(1906,128653464657950),(1908,837756396002205711),(1910,65893541556477994853998625),(1915,119856432111632),(1922,119859250683958),(1923,981883686357368922),(1926,869293696008462448),(1928,869295894763380881),(1930,8043649714780571410522),(1931,463918595676823577),(1932,9187559540726467059880),(1935,725148263845945392),(1936,7121285486749087408273),(1937,1058470170803527819),(1938,119859250683982),(1939,66498041368780108440174737),(1941,564558995374124356240726499467),(1942,72541305124040277894774815),(1943,810742502201974899),(1944,117655999504470),(1950,355810761995796494),(1952,4501496479333822644269),(1954,1035930177131700295),(1955,981886983012835344),(1956,70728027169676516144496746),(1957,8043492068451037167649),(1958,1080990366889271354),(1959,711654511353274393),(1960,8855148809893817745441),(1962,67706967192906584519057504),(1965,4169428079254035374094),(1967,126458870489184),(1968,1080966173405634672),(1969,131949650665584),(1970,136347697217651),(1973,1121528813870399702),(1977,1026944424528715921),(1978,851247403742085146),(1980,1053965470590263392),(1986,8043618165941666365563),(1987,55616380669045303061651592),(1988,56825306493165181198278796),(1989,981890284366291008),(1990,4169401060405050335257),(1991,8486367051903113371681),(1992,47153494035810483368894497),(1993,1080983769819603056),(1994,74957828543627195104747552),(1995,136351925100664),(1997,837722863112241184),(1998,126456320352314),(1999,864776896872423488),(2002,837756400364281871),(2007,9187564044875917443246),(2010,71335294236807155986841738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22124b8c9710fb9 0x1b344ab49cf8b42 0x2b7c6b289d390fa 0x6ac3dc88831396) (w 0x25c43ee83c31002 0x21924b8c1a9111e 0x4e2275c3fd09d6 0xf2442989cb8caa)) (q (w 0x276643c887d111e 0x20040e087b902e6 0x21fc0e28793035e 0x1f744b888750392) (w 0x19443a41c59106 0x6a409a8ba10e0a 0x26d4382887480cb 0x194076817b0b22))) (q (q (w 0x30c03a806d0966 0x7140d48883017a 0x21d4083870480cb 0x5ec07483eb104a) (w 0x71403681a9030e 0xfac0bf8d8282f7 0x390426e887510fa 0x2e8444684030e0a)) (q (w 0x4d43b880b5085a 0x6a4441887f02f6 0x7140368467111e 0x220c23384b3016e) (w 0x25c61db8590816f 0x21d438285891741 0x4d457780b912e2 0x16260e281a91106)))) (q (q (q (w 0x26d614983c70775 0x6a44418aef0325 0x11947da49e3838a 0x10b45358403110e) (w 0x21f46b083c90aa2 0xe644f1814b029a 0x1c144da83c710e6 0x20cc2c8888910ea)) (q (w 0x21fc2c480ef01da 0x19405b80bb1502 0x71444781a91106 0x23c049882480cb) (w 0x12a436b88868b13 0x1c8c28185af10fa 0x128c5c789690bfe 0xbc0158255085e))) (q (q (w 0x21fc4478883005a 0xfac0e28c1110f2 0x9560d4870510ea 0x16c2a3813910f9) (w 0x6240be8255104a 0x1c1443a83eb1336 0x21e444486470b12 0x223c07780e91066)) (q (w 0x71454080650162 0x2092058c8830352 0x4d402b80d50056 0x220c05b80b11d52) (w 0x2c603281c50352 0x3e2205bcb6f0965 0x7140d480c512e2 0x223c4b4857a8313))))) (q (q (q (q (w 0x151443e899b1002 0x3c841c8818b10e6 0x21d40c480a907d6 0x35405b887f0e0a) (w 0x220c5d0882501b2 0x4d401580b1038a 0x1f6205bc0650352 0x15c08b818f131a)) (q (w 0x3c047806d00b6 0x6a409a802b016e 0x1c1205bc065038a 0x164443a81899502) (w 0x5ea12ac1c51106 0x220c06280750966 0x2dc05881c50352 0x71407682548163))) (q (q (w 0x2dc07485890162 0x65a032c1c500ca 0xd9c2c88c11033e 0x7140d4888306c2) (w 0x20cc17d40b18262 0x321a05bc0bb017a 0x69c7c480ab065e 0x4c409583c70292)) (q (w 0x5ee06d831a8257 0x6a4441812b0311 0x4ae43a8065038a 0x65c125832f1309) (w 0x34742b78a4b018a 0x7140d488831c36 0xa4c05c418987fa 0x2ec05e80b715de)))) (q (q (q (w 0x62438283c90b12 0x6a444183fd0256 0x21d40328131038a 0x4ae6478042816f) (w 0x6262598705078e 0x21d43b88883016e 0x2dc03a8188816f 0x1dc40e2888310ea)) (q (w 0x328c03980b0816f 0x19603281c5016e 0x11ba058c2930775 0xa6c2018825087e) (w 0x64c43e80ef01d2 0x220c2a58551031e 0x2de0e2888f0352 0x1a3c074813f031d))) (q (q (w 0x21d438281090b12 0x220c1c88c1113ee 0x6260e2888f0352 0x100c4128059053d) (w 0x220c0c680ef01d2 0x2e2a125c1c50352 0x63c0c4c8650312 0x1c142c4810301d2)) (q (w 0x92c608887506e2 0x6a44418217016e 0x2de446887f038a 0x1c142c481030311) (w 0xcbc1db854b10ea 0x26140768f89031e 0x7140d48883016e 0x4cc1f540b7911a)))))) (q (q (q (q (q (w 0x31ac38288751822 0xfc0e281a9016e 0x2b4057803d0076 0x222205bc065014e) (w 0x28cc3398887161e 0x280c44341898536 0x121c25486010b42 0x1454070868908d2)) (q (w 0xc24194886509d6 0x21f40c4898506ca 0x63c2a58759033a 0x214c4ee88791f12) (w 0x23c635810301d2 0x21d43828589012e 0x6a444180b71336 0xec01f81c5111e))) (q (q (w 0x2b4057807d007a 0x220c5408065014e 0xcbc1b84097838a 0x220c54081c4815f) (w 0x62603a84b2816f 0x1c146358129034d 0x7140d48c1110ea 0x25c032803d0076)) (q (w 0x38145d0424b816e 0x6a463581a70242 0x25c032803b038a 0x49c4c741218496) (w 0x2dc090870510ea 0x49e032824b0352 0xc6c5d180db1349 0x118c20184e90b26)))) (q (q (q (w 0x220c65182eb0182 0x149212ac1c50352 0x220c29e825509d6 0x4fc0d481c5031a) (w 0x266404b803b131a 0x92c0d4887f1002 0x2dc090870510ea 0xfc44181c50eb2)) (q (w 0x219204bc12700ca 0x25c03a80731946 0x21d40e281a91106 0x49c05b81210e0a) (w 0x4b42c883ea812f 0x49e0e281a901da 0x1cc0598ca307d5 0x21d40938097032e))) (q (q (w 0x2dc12581210e0a 0x25e0e281a900ca 0x221444385e50cc9 0x34c6f88d870442) (w 0x143c43c848505a2 0x168c3be8889131a 0x6ec593887f17d2 0xf0442983c31002)) (q (w 0x71444781a91106 0x273a05bc0970f26 0x322411088870bce 0x21e416d8465111a) (w 0x14644b18521090a 0x168c444898d0966 0x21d40e8887f17d2 0x223c0d48883016e))))) (q (q (q (q (w 0x2de04b8793038a 0x21fa090c5b513b9 0x220c43a81d11372 0x2dc04b8793038a) (w 0x21fc0dd831c824f 0x220c05b81271372 0x25e04b8793038a 0x10a05bc1a90b45)) (q (w 0x3c40ec8447138a 0x1ee443a81b51002 0x6a424b8771012e 0x21f2078c1c51106) (w 0x255c64786cd00ce 0x714447888301e2 0x48444740f1816e 0x25c3dc81b51002))) (q (q (w 0x222431386768243 0xafc1e9835d0982 0x220443a832b0242 0x25c44788771046) (w 0x17842484121911a 0x3a644c78d331112 0x314039818b130a 0x21f436681210b22)) (q (w 0x10c428e84270866 0x159c2718aef0836 0x3c42a58c970ade 0x71444781a91106) (w 0x6cc0e5897a81e3 0x25c3dc80f10f26 0x486324804281e3 0x1ee407889ad10fd)))) (q (q (q (w 0x26b43dc40f1812e 0x223a093c87f012e 0x220c4c8824b93a6 0x95609381c50352) (w 0x369c18d880b01a5 0x1e4c093898d1106 0x263c19883270366 0x21d40d481c5076e)) (q (w 0x1ee412a8801036a 0xe0204bc0f1012e 0x272443e40f1868a 0x2bbc3b88d47024f) (w 0x7164418d1d09ba 0x2c6c20285a51305 0x39443e42559876 0x25d4436888704aa))) (q (q (w 0x2634441888f191e 0x34740e288791112 0x302c242842d0942 0x92a072c8831c36) (w 0x7ac07285a30ace 0x71635b885281cb 0x95631f83c510e5 0xa7e1df863f10e5)) (q (w 0x71217dc42501a5 0xa7c12a88750656 0x1e4c3b8809710fa 0x2b9443641c581ca) (w 0x2f1420484a9110a 0x263444180d305f6 0x10f439142559002 0x2634441825515ea))))))) (q (q (q (q (q (q (w 0x351c770804284ab 0x26342b3877105ce 0xfdc2548afe853f 0xa7c0698529178a) (w 0x21e43dc82550e2a 0x764400898d0ace 0x27620e2c883038a 0x12f212ac88303b2)) (q (w 0x25c600429f8c4e 0x3943c9888f05b6 0x214c000888685b7 0x22042fb822b0cca) (w 0x644288771046 0xd8c4c280771889 0x102c0008c11131e 0x34c7ad8b9b080a))) (q (q (w 0x14742868af90a2e 0x1e4c4c688830a42 0x1d0c16d887503da 0x21e412a880101ca) (w 0x159c31f887c8003 0x21cc44487710002 0x3c443a400187f6 0x261418587751c22)) (q (w 0x178468582bf0486 0x2214721851713ea 0x25c44184050812 0x1ee203bc0d30cae) (w 0x1dc06985210b16 0x9544c688791002 0x712000c50d0002 0x1b3c354888917d2)))) (q (q (q (w 0x21cc12a88011106 0x644788790002 0x44418d4f0495 0x1b0c1e2885281e3) (w 0xcac43a87930002 0x39407881e703da 0x36420e2c2551002 0x10dc298887d0ace)) (q (w 0x437f848309f2 0xf140ba88528457 0x79c029822b0002 0x143403b80d301e2) (w 0x3943a1898d038a 0x1de43c82551002 0x36420e2c6cd10f9 0x1d0c000812707ce))) (q (q (w 0x21e424786471002 0x3943c980771112 0x6078859d04aa 0x10a03bc43d1b21) (w 0x4dc52140e587f6 0x8ae34d83e281e3 0x92e1e4893900f1 0x165212ac5e507b9)) (q (w 0x7447a342db82ea 0x10a17dcf8b134e 0x72444d431d8ca6 0x36f21aec8910fbe) (w 0xb861088d3705c2 0x23ba1b8cc4318ad 0xcf21e9cb7107c6 0x4200ec33f003a))))) (q (q (q (q (w 0x2f219ec36106ce 0x73c6d543e78866 0x102c6b688b48817 0x70c407440b843a) (w 0x106e73080428387 0x10be1e4842580f2 0x120e3f481b1120d 0x1a3a248c6d50241)) (q (w 0x17ac2ac871101ae 0xb9c28685368947 0x1a3433344bd8b66 0x13ae44184a30ab2) (w 0x152c04b84bd12b9 0x122c26844eb89d6 0x2e7c44788890abe 0x200404b858f0a56))) (q (q (w 0xefc73a887489a3 0x21fc286888f012e 0x104c281810b09a2 0x10f422d88790b62) (w 0x13ac1fb83fd16b2 0x2a2c6a387dd0e46 0x12142b944d185ce 0x1f7404b84b48a33)) (q (w 0x2bd443f82e71a8e 0x4aa25ac88309a2 0xb2225ac4b50ee2 0xcac3a642c98a1a) (w 0xb24620887f0a1e 0xf0433688751112 0x376c2e987db10a6 0x10f443c84191dc2)))) (q (q (q (w 0x13944b1840316b2 0xc6c20284270ee2 0x21cc40085030fba 0x56406a85e901b6) (w 0x17c25a88250d32 0x25c3918545086e 0xb2627582e71106 0x25c4418aaf12b9)) (q (w 0x217a164c2c90a96 0x45220cc88302e6 0x11c3b2843b089e 0x208c4af848108f2) (w 0x181c296809710ee 0x19e2023c48b0c8e 0x4aa213c2c91106 0x222421388850ca2))) (q (q (w 0xb2406980fd008e 0x223c5758ad2808f 0x17f416982d701c6 0x5cc0f9879310ea) (w 0x14c44188811d36 0xb2406980fd0332 0x3f643980010fba 0x3f444486470831)) (q (w 0x664029804710fe 0x191c09540478592 0x349466a40fd9112 0x1ba434085c50016) (w 0x17c4201841f09c2 0x161c12480fd18ca 0x1024442833b0c3a 0x34c4418047080a)))))) (q (q (q (q (q (w 0x1dcc2c640478592 0x10661748d2e81fb 0xc4a213c4dd090d 0x191c45243138652) (w 0x113e245865c8877 0x255223cc1d10701 0x3e444e044818ffa 0x13463238ac2896b)) (q (w 0x13964708921124e 0x36d2275ce091249 0xb8e3cf82e314aa 0x14960ac815b1051) (w 0x14a65048ae71189 0x98a295c34507b9 0x194447245318506 0x359c25082f88a7b))) (q (q (w 0x170410c82150cda 0x2894757456f8b86 0x51c5214589868a 0x14f42ee892a8b1b) (w 0x24c229ec5c10b7e 0x15be03c856f0c92 0x24c42c8c64711c9 0xacc30f82e28b2b)) (q (w 0x14f42b785951ace 0x170c10c85bf0436 0x14f61c3861e85c7 0x1cfc49685c30b7e) (w 0x10c7978b530d96 0x86c10a885105c6 0x86c79742e38432 0x24b22b7c219042a)))) (q (q (q (w 0x21445a986cb0a7a 0x170c2df856f0e7e 0x14f610c821b042a 0x1e442a831d0eb9) (w 0x86c10a85c10b7e 0x10a2b7c53d0432 0x11e43d1453d8a7a 0x85467a82bf05d2)) (q (w 0xb8c48d82190436 0x85467a85891ace 0x8562b782190436 0x85449885910a79) (w 0x20ea10ac56f0782 0xb3c26142198eaa 0xb8e1cc89548437 0x15602a805f031d))) (q (q (w 0x22fa0f1c1e317e1 0x38cc0214479837a 0x15be77280428a7b 0x22d22c4c6cb0085) (w 0x282444845919bda 0x3de402145298a52 0x167674f80428b2b 0x63a2dac9bb0085)) (q (w 0x259402145bf83ca 0x26222e1c3c50b83 0x28a202ac1a900aa 0x2e2440245c5878a) (w 0x14ec68245eb9032 0x17fe1e48cd48a77 0x251a300c6b11009 0x247448687a50b02))))) (q (q (q (q (w 0x2e1418d4581902a 0x187e09f80511722 0x1edc333c41b143d 0x7940a981550c3e) (w 0x199a30fc5090a2a 0x6341d88a1b1376 0x8544bb807103ca 0x45c27e81250c3e)) (q (w 0x31b2092c0090222 0x9dc03144fd842a 0x4fa13bcd29087e 0x187e0918051113e) (w 0x369a333ce61143d 0x18d44bb466d842a 0xbcc1f58b3d1d6e 0x1a3610a81e506ce))) (q (q (w 0x160234cc21512ed 0x121412b89b718ba 0x1104694846f0c46 0xffe03883ff0c6a) (w 0x198c44f815504ed 0x30941ff8bb30b62 0x1a640388cef0136 0x1a342f982531c8e)) (q (w 0xbcc1df83110a2a 0x1e40f282130422 0x26e10a83c117d2 0x65c2768155027d) (w 0x180c0388cd5031a 0x2c6428a89770a26 0x85407680090cd2 0x2f9c038819684a7)))) (q (q (q (w 0x144c10a80ed12ee 0x3cac176801104a6 0x85427e83c103ca 0x348c6f5861e80e3) (w 0x63402f815500ba 0x48c19e83bf00de 0x1e404d84fd00e2 0x4440f281250782)) (q (w 0x17610a8009022e 0x33ba02fc6f10085 0x30ca037c1e905ee 0xbb46cc4071842a) (w 0x21fc710888e8137 0xff421e82888247 0x1e432a8690824b 0x94e10a840283cb))) (q (q (w 0x26ba13bc21512c5 0x85457a42ed842a 0xffe10a8a5a85e7 0x12ca201c21515f1) (w 0x8542bb44b3842a 0x4e10a801289db 0x32008c2150021 0x8544bc400d842a)) (q (w 0x15de10a862c89fb 0x2bba2c0c21516f5 0x8543ac4603842a 0x2d610a80b48c3f) (w 0x16a22d7c2150b5d 0x85466d45a9842a 0x19a610a8b5e8c5b 0x18ca346c21515b5)))))))) (q (q (q (q (q (q (q (w 0x85468e4633842a 0x1aa610a8d0a8d23 0x1a3a358c2151b29 0x8545e3468f842a) (w 0x1b5e10a86e68d6f 0x36ca373c2151501 0x8547b94705842a 0x1bce10a86f28e23)) (q (w 0x2b8a38ac2150e95 0x8546c2473f842a 0x1d2e10a8c968e87 0x67a3a6c2151065) (w 0x854269419f842a 0x1c6610a871889a7 0x77a3acc2151d51 0x8545f441df842a))) (q (q (w 0x1d9610a88648ebb 0x386a055c2150155 0x8541004773842a 0x1df610a89728403) (w 0x353a1d4c2150751 0x8545f347a3842a 0x1fa610a8c908fb3 0x36b2405c2151665)) (q (w 0x8544364825842a 0x214e10a8e7a9067 0x2bf242fc2151d11 0x85474d4865842a) (w 0x220e10a8e1c90db 0x2fca472c21517ed 0x8540b9490d842a 0x246e10a8e7c82e7)))) (q (q (q (w 0xb1207dc21501f5 0x85413542c5842a 0x19e10a806684d7 0x19e2495c21518a5) (w 0x8540ec4679842a 0x62610a818883b3 0x128a19ec2150679 0x85455744a3842a)) (q (w 0x24b62318b48842b 0xff41fb874b0b01 0x24c6705889a8b03 0x1e449f86531ce5) (w 0x23240808b7e92af 0xf1422480429193 0x231a4aec64d0c0e 0x30dc403495f80d2))) (q (q (w 0x11241e383ef07da 0x231c4ae807912be 0x5440c844498c0e 0x7ac041495d8c3e) (w 0xd3c051495f8942 0x11ec1e088ad0e7a 0x257c3cc80810366 0xfb43ae87bf0042)) (q (w 0xd1c13040a387de 0x1ae4071839705a6 0xf0437f88ad0bfa 0xf14449813b1d26) (w 0x144678081035a 0xeb41af40058542 0x7c446d88ad0f7e 0x1284174818103ea))))) (q (q (q (q (w 0x28c3f180050f32 0x154452840058892 0xfc419d84a31196 0x1b3c55283c51126) (w 0xf1444983f107e6 0x11244698005119a 0x1646388c911b6 0xfc41f986d51549)) (q (w 0x28e36788da8103 0x38e19d8c651065 0x231c1f783ed186d 0x201a002c00510b2) (w 0x1f8a0f8c005078e 0x14cc0ca88cb08c2 0xc4406880db0b26 0x1c433188db04a6))) (q (q (w 0x35dc10b828d051e 0xfbc14283711c26 0xf240f888930676 0x14403844911a6) (w 0x34431a883281a3 0x206040844911a6 0x201c04083c71125 0x192c2c44005800a)) (q (w 0xf1405188928103 0x231a0cac04301a3 0x1446881950ca2 0x7c62f2822a832b) (w 0xfb40ca8dc510b1 0x1600288d107e6 0xfbc1f686af118d 0x201c00288d50c92)))) (q (q (q (w 0x21620cac3c710b2 0x28c00288d50242 0x28e06881951126 0x28c0218647118d) (w 0x184a002c00511aa 0x1443b40a3887a 0xa4465f8446800b 0x37c340832d070e)) (q (w 0x242c382490632 0x34630e833b0016 0xf4a0cac6ff0555 0x1a6c0ca80430caa) (w 0x213415f83e9061a 0x15dc01a867304ae 0x94c2d78cbf092a 0x175c266813f0cc2))) (q (q (w 0x161c2f2821f01a2 0x1e4004800b0676 0x10aa068c61d045e 0xcec06881958d7e) (w 0x32fc41940d18b0e 0x335430e82bb03eb 0x7d2068c0d10676 0x13ec4cf41f58676)) (q (w 0x143435f86648457 0xcec115831909da 0x2f7c1fb822b81a2 0x92619d85b30676) (w 0xc4419d821310a9 0x8ae2eb822a84c3 0x1aa412182b310a9 0xfdc63484290bda)))))) (q (q (q (q (q (w 0x92430c80d10676 0x34611585d703ea 0xe3a0fac74d0ce5 0x190410b8a33062a) (w 0x1b4431184690de2 0x90e1df88c48457 0x207a124c3c70de1 0xb1c393428f878e)) (q (w 0xaae21e82528523 0x9e2159c6990fa9 0x3d9413ccaab0cf6 0x223c34c84fd0f92) (w 0x207c3688315887a 0x1b243db86f1078e 0xcb6262862c8633 0x1edc0ae8279103d))) (q (q (w 0x8aa0aec6f10d92 0x180c46281cf0eae 0x5742a48547077e 0x13f449387c91eca) (w 0x1b2444782f30d32 0x8ae3db86f10632 0xdc64938d551881 0x5741c3c50f0fa9)) (q (w 0x23c41b8850d1eca 0x3d8c03b854716ba 0x1b244478a4908d2 0x1bc418c86d10c46) (w 0x1f220aec22b0f6e 0x12dc129879d04f2 0x207c44787b70a92 0x3d92115c6c90492)))) (q (q (q (w 0x12dc129822b0a22 0x1bc41c587b70a92 0x20942a3422b82ba 0x1edc632851f0716) (w 0x9261fb86f10da2 0x223c1df8c1b1189 0x1b44378826f00f2 0x1b243db85a9124e)) (q (w 0x9247b185150f92 0x1de2115c15d0456 0x197414386311bfe 0x1bc2124c48b16b6) (w 0x1bfc1584279877e 0xc64045828e8633 0x574137807904ae 0xc6636486d10de2))) (q (q (w 0x251c20982550bc1 0x1e418c821f044a 0x1edc54a820304de 0x57436886f104e6) (w 0x223c13c88c506a2 0x23c41158f650d92 0x1b443db83150d92 0x19c462415d8d92)) (q (w 0x19e0cc81b51e9e 0x1b24378815d051d 0x8ae5b88d5082bb 0x1ac212ac79d04a5) (w 0x2012137c57109be 0x8dc3de87970366 0x153c2a68bba846f 0x20fc0694279800a))))) (q (q (q (q (w 0xc5619d8662851f 0x26ea18ccb3105e5 0x5343be4371878e 0x6d43fc8927103e) (w 0xe5e0d481c1039e 0xd5c4aa8d7307b9 0x168c4ad86330942 0x1dcc59886f11c66)) (q (w 0x249c3d780670ace 0xf0c40f81b70366 0x19e1cb88c50352 0x231403383c31e9d) (w 0x19b43d74067872e 0x3d3c0db81b3124e 0xe5e1e181b3903e 0x7043fc814d1641))) (q (q (w 0x6cc1738397118a 0x73c1e188c4872f 0x5740d98397124e 0xdc61b8806780ce) (w 0xdc440f81b50485 0x23c2033c0671376 0x3446c042438caa 0x1d440f8830c86e3)) (q (w 0xbf410f81710676 0x38ca0f8c33f0682 0x36c209820502c2 0x5c4173868f0a06) (w 0xf7449242059b02 0x244c462439793a2 0xe7c2a884eb111e 0x22cc489887c87a7)))) (q (q (q (w 0xe5e1cb83d3122a 0x21631a809b0109 0x6a439d8a170ce5 0x168442b8085072e) (w 0xcec65f85af0c6a 0x65406885870bca 0x140c013822d05ce 0x198441985870c3a)) (q (w 0xcec2098a851772 0x12ac2d984ec804f 0x26cc45240858676 0x255445f888912a6) (w 0xc442e482608137 0x198c1098ed6832b 0xfdc65f8271032a 0x21465e833b1066))) (q (q (w 0x32f422f8f23004e 0x214419833b0c6a 0x80c03085a1004e 0x20cc65f8027010a) (w 0x13ec34040618676 0x3c138827319aa 0xcec4198cbf004e 0x8c41088cac810b)) (q (w 0x37c3a883010576 0x80c2558835114e 0x32fc0138061010a 0x23aa030c33b1066) (w 0xa842e040858456 0x8ae1528380832b 0x31820ebc1d71855 0x104c30e422d8862))))))) (q (q (q (q (q (q (w 0x1202013c0270062 0x293a018c819037a 0xc2130c2c1064a 0x22fc4908911078e) (w 0x57c0b0876a8063 0x22fc151835e8603 0x22fa151c8190782 0x56440c83c11526)) (q (w 0xc0c7b081510fe6 0xc96444815f114a 0x10a1cbce870085 0x57c1cb43d39ec2) (w 0x24840b987a8872f 0x20647a881b1035a 0xf0445f41ad8fe6 0xfb64b0839687d3))) (q (q (w 0xe8c26386090705 0x252418d869b12aa 0x37406d813710ba 0x5443f9815f114a) (w 0x1e206ec6ff07da 0xe5c06e83251cc2 0x254c5f5892081bb 0x24820afc511042a)) (q (w 0x20640d681b70ace 0x13a40af8252864b 0x35c3e7831b0d36 0x1514580868f020a) (w 0x2eba1cbc49b01ba 0x1d9c3c143ed9cc2 0x22241cb88ff01ba 0xfc672588a487df)))) (q (q (q (w 0xfba1f9cb010169 0x3745808921016a 0x240418d43ef8936 0x10a61d18ad305fa) (w 0x374580840307dd 0xfc445f43ef8936 0x1f3a1f8c3ed0786 0xfc41928431816a)) (q (w 0x3742a28b0107de 0x1cc0cf43ef8936 0xd841b38f0d1d66 0x388c18d444983d2) (w 0xb9435d840088bf 0x117c1db83eb0a6e 0xfc224876501ae 0x7a60f4895301d2))) (q (q (w 0x206408083250f05 0x1ea40dd86bc864b 0x3a1c19287cf03d2 0x152c58085690c3e) (w 0x206424d80dd0a8a 0x7a61cb892111fe 0x24840f481ad073d 0x126c06e85450a96)) (q (w 0x25547438428835b 0x22942a585670fe6 0xb8c60441e99032 0x24840d688bf037a) (w 0x3742a2881903d2 0xfc44a988a50936 0x10c20d6c88907de 0xe445c288bf06be))))) (q (q (q (q (w 0x13a440c838f077e 0x2c0418783c70c36 0xddc06f88890a8a 0x126c2a481ad0016) (w 0x16720f4c00f01ba 0x37c0f483c50d76 0x3c0d683770936 0xf1c40c41ad8016)) (q (w 0x2062171c1bd03d3 0x335c1ec430f9e5a 0x3d8c0d64325917e 0xe5e32a8bfc871f) (w 0x30121f7c66b12a5 0x41435843f1869e 0x1e41c7841a8853 0x6b41e9838f878a))) (q (q (w 0x624433854687a7 0x159c0c8818f0532 0x25520c4c0e903ce 0x229406e8189061e) (w 0x211c45f4189871e 0x2224181877d03da 0x96c151807883cf 0xc0c0c487cf03ce)) (q (w 0x229447580dd1112 0x20640d6838f1ec2 0x49425f82528313 0x25f20f3c61f0a8a) (w 0x11d427b42998202 0x1126080839d0863 0x2064475829907d1 0x1e40c4892111fe)))) (q (q (q (w 0x62644483d31cc2 0x187c28883ef02bd 0x10a43e788890546 0x398403c85451602) (w 0x3740c484c507a6 0xf4a06ec38f035a 0x259206ec0dd07da 0x10a0afca2901a2)) (q (w 0x1e473083c71f26 0x1820c4c3c901ba 0x3443cf4299821a 0x143c01042a392c2) (w 0xf4e2408910871f 0x1ff418f842104f1 0xcfc1eb83dd073e 0x12ac69d42798ae6))) (q (q (w 0xfbe002872487d3 0x27521fac00507e9 0x143b04421800a 0x1186002871a88bf) (w 0x324a003c005000d 0x141914475800a 0x11ee002855a8647 0x1fb2240c0051bf5)) (q (w 0xc043474005800a 0xb9c4a885448603 0x2c1c4aa4495837a 0x22fc24a81570fe6) (w 0x7a60f48921077e 0x1e7c2d881f10085 0x2224379895314fa 0x22fc28784bd0a1a)))))) (q (q (q (q (q (w 0x125607a81e9077e 0x12f420986f30b61 0x7a424a83010a06 0x1842e141e985ce) (w 0x10a180c1e91d4a 0xc040f48ea50b8a 0x248417188be8603 0x258446b8bee85c7)) (q (w 0xc428684ff0086 0xc040f48ea5077e 0x7a60cc8b6a8063 0x17209ec1990279) (w 0x7a40e1405d801e 0x7a62c786dc8387 0x2432180c1b116ed 0x6dc3ad44959256))) (q (q (w 0x12fe32285ce897b 0x2ea2266c64d0c19 0x273226fc7631732 0x33443eb44e98202) (w 0x253227fc805103e 0x221c45e88a31366 0x15942594549929e 0x156e17385448a9b)) (q (w 0x26fc28781511aa9 0x6cc3ea8057188e 0xb9c3478057158a 0x17446245659162) (w 0x207c2c781bd1aaa 0x161e01d873a8ae7 0x5443d78723137e 0x249c6aa81bb0c3e)))) (q (q (q (w 0x1a3c59286990a1e 0x207c0d482e70aca 0x3a2a2b2c1b30faa 0xbc417588510752) (w 0x231401d80750176 0x35540dd81bd0f5e 0x143c40f81a9124e 0x14244df879d04a6)) (q (w 0x5ea2cec1b30faa 0x3a40cb85bf170a 0x1ebc4628075027e 0x249c6aa81bb037a) (w 0x2c94129850f0a2a 0x6a42ce817b8956 0x6cc3ea8509103e 0x6a40bd459d8aca))) (q (q (w 0x6cc3ea8509103e 0x35cc12489a282f7 0x10343038027128e 0x1e4478888f12aa) (w 0x1ebc462809500de 0x35544ad81bb037a 0x143c28a844d124e 0x5ec4df80230d32)) (q (w 0x1f542b2859d00fa 0x207c427893b0366 0x126417b8bf88047 0x5ee0d9838680df) (w 0x6f4462806f0e01 0x207c49381bb0f5e 0x1be011815d02f6 0x23c403789e1002d))))) (q (q (q (q (w 0x6cc15940178046 0x1cd40214017802e 0x1be0aa87148047 0x5ee1eb867d067d) (w 0xb0449a424986a2 0x1d1439389ed044e 0x101c315845f0bc2 0x24ec4788d6b0812)) (q (w 0x101435a84ad109e 0x1484493801f043e 0xd1c3ea80b5089a 0xd0c19f823b069e) (w 0x1b442a58124803f 0x13bc4be8043073e 0x148405a8927037a 0x10a113c4b1122e))) (q (q (w 0x2f9439c8ae513c2 0x12c448b84a909de 0x19fc00f888e8477 0x3e42c5804309ea) (w 0x191c4aa401f91e2 0x100c11d84f481f3 0x7e3ea801f124e 0x23c400f822709e9)) (q (w 0x7760ee886c803f 0x10a113cf9d0085 0x1b9c3e7423b9d8a 0x38ac0de81b51242) (w 0xe1e45f881915ee 0x97e12f8a431149 0x5142a7867d17f5 0x11841fa86a5060e)))) (q (q (q (w 0x1cb439787310e9e 0x6406384db01ce 0x6dc08f811d0846 0x2fac1ee8341063e) (w 0x1f0200cc0f71552 0x287a063c8ef06ae 0xf2468a40e78caa 0x202208ec1190b1e)) (q (w 0xf0c08fc0790caa 0x284c0db811d028b 0x51208ec11d039e 0x291c34a41458782) (w 0x6ec3cd431f8676 0xf0403c8655028a 0xfd61e48762828b 0x101e2d286d30675))) (q (q (w 0xfd403c86550f35 0x1d8a1fac58f028a 0x194c03c440d9b9a 0x74420644238792) (w 0xfd62c7814507ea 0x17fc4348d31082d 0x103619d82990ea6 0x19cc05780ad19cd)) (q (w 0x1d431a85ef1f12 0x14243a682531386 0x382056c0e9045a 0x79c2438f890626) (w 0x3a41fb83fd00ea 0xcbc0a080ae845b 0x2be7c4818f0eca 0xc9c0f3842701c1))))))))) (q (q (q (q (q (q (q (q (w 0x29c0098a27026a 0x8b405780730152 0x29e0748231015a 0x29c17a80ab1d1d) (w 0x52407481d7081a 0x1e432a83c70fca 0x2eba053c1030792 0x2ae41880a98caa)) (q (w 0xdb2056cb711559 0x183c0568e111c76 0x8c43a68a20815b 0x2b419d87530b26) (w 0xf1c07a8109112a 0x399c38c818d031e 0x19543f2814b00da 0x6a41e48079012e))) (q (q (w 0x6a405380ab011e 0xe643a040a7843a 0xc7c055c30311e2 0x1a5a056c89505ea) (w 0x5dc6b082750156 0x1f940a680ad0186 0xf1c09b8655112a 0xf24083806500f2)) (q (w 0x29c00480930076 0x47410e8dcd0392 0x1960d483f50b1e 0xfb2053c33b0d01) (w 0x11e440c406580ca 0x2b604a8a888157 0x2244203850901a5 0x25c08e821d037a)))) (q (q (q (w 0x1bc55c83c50e9a 0xaf42ea866f0c2a 0x1b4060849f04e2 0xba476180ad0352) (w 0x195403c86470156 0x1941fa858f1536 0x207c1818b2e80df 0x4dc03788051006)) (q (w 0x1754337861500c6 0xaf41e286ff0676 0x3b0c0368271012e 0x195403c82e9015a) (w 0x2a6c32380ab07ea 0x176a037c0650b1e 0x1bc6fe88571a3e 0x6a4761806d0182))) (q (q (w 0x191c05582e9015a 0x163c54d865500f2 0x15ca037c3f500ca 0x152c13783910982) (w 0x215c0f1818d0c4e 0x105c2ec8dfd1522 0x127c3a680ef00de 0x1b415e80c10932)) (q (w 0x1bfc0d4875504e2 0x2b4761811d043a 0xfd432380ab05d2 0x163c54d865500f2) (w 0x14ac09a406f80ca 0x177401986e30bca 0x3bc01d85e31566 0x8740d48cab0e9a))))) (q (q (q (q (w 0x1bc1178ec3023a 0xfd432380ab05d2 0x163c54d865500f2 0x172c2a0403380ca) (w 0x30a455c40af8c3e 0xdc13d80f5015e 0x185c33785d30d32 0xaf4019833b0c36)) (q (w 0x32ac1178cef093e 0xba4056806f0076 0x195432380790156 0x8741fa81a91536) (w 0x194761858f023a 0x22440de88028067 0x207c0de88c4806f 0x2b60ba883080df))) (q (q (w 0x1bda057c48b1181 0x22ba081c5ef0aea 0x5061cc814708e6 0x8b646f86471221) (w 0x8be4aa864711e1 0x8b42a880f91a1d 0x22bc5b8838081f3 0x9c61818aaa84df)) (q (w 0x9d645981471121 0x25a15ec63504a5 0x3b2c401431f9486 0x10c1df8246865f) (w 0x6de0db811d06db 0x6da1f6c11d0085 0xdd402f41b78786 0x311448d813e881b)))) (q (q (q (w 0x6dc26c44178a0e 0x28f478841b78b1e 0xcc4193831a884f 0xcc60738042864f) (w 0x22aa226c2290f8d 0x1fe2230c8a90b32 0x1eb223cc7af037e 0x1fc2243c7f7037e)) (q (w 0x88224cc7a7037e 0x2a8c02144d98bce 0x13be71f807889b7 0x10c19382e7134d) (w 0xedc1f584ef081a 0xefc44d84271b96 0x372c0398416864f 0x226c1b183df081a))) (q (q (w 0xc9e2778327077e 0xd8e1f58f111ea9 0x6dc1e081a9064e 0x28bc1df8594864f) (w 0x105e3f3891e87bf 0xf7e1e081b707bd 0x2a8c213c4ef0085 0xf040db8f210a57)) (q (w 0x15964e383408a9f 0x15ce71f840d0ea2 0x9142b983bf1135 0xf7c2a7834504a2) (w 0x25c40780f7064e 0x1e41e181b7089a 0x1e2122c66d0782 0x3de43f342518aca)))))) (q (q (q (q (q (w 0x9440138327923e 0x2484324889b081a 0x3c621efc2f700f2 0x105c2488775004e) (w 0xf7c1ab892507f6 0x372c40780f71242 0xbac33683bf1136 0x1e412282f705e2)) (q (w 0x6dc22683c30782 0x9478c43df812e 0x105c248854f8eea 0x25c1ab892507f6) (w 0xf0403c8921089a 0x130a2b9c1b71136 0x1dd42a785e510de 0x130e03c89210c92))) (q (q (w 0x9ac03085010c39 0x10342618251064e 0x226c1ef82310ae6 0x372c07b8649077e) (w 0xbac336880f1242 0x91415f82f705e2 0xf0c0db844d012e 0x2152122c3c100f2)) (q (w 0x105402142518676 0xefc3ef43278c92 0x6dc22681ab064e 0x6ae1e08079048a) (w 0x142c17980291661 0xf0c12281c30356 0x6ae6c080428053 0xbdc1798c2d1ca1)))) (q (q (q (w 0x70c18c80291ea2 0xa61e181a9048a 0x2d3a0e1c15d05bd 0xf0c0148a690e86) (w 0x1b343918f4a848b 0x116c20d81b302ba 0x9142d1857705e6 0xf0403c802914d2)) (q (w 0x6a40db844d0786 0x1fe473287f28053 0x6de28780288367 0x176085805d0415) (w 0x1c1c10580910849 0x2ec062845b0cd2 0x144c34c807519de 0x10a122c6f1007a))) (q (q (w 0x388c4dd830d11ae 0x116c3a68669048a 0x1eac28a85130d32 0x5f407780f3030e) (w 0x339c188805d026a 0x7bc01e836714ae 0x6a4014821305e2 0x1d4216883c80bb)) (q (w 0x2ec061833d0752 0x144077812d02ee 0x1cc42840f387d6 0x5de1f5819306c2) (w 0x5f61db83b910a1 0x15c122c105002d 0x33c079430d9966 0xd84428830d00e6))))) (q (q (q (q (w 0x1740be83eb02ee 0x3ca0bbc1a90052 0x64c4a180cf00ae 0xd84783805780e6) (w 0x15a079cf1507d6 0xd8c1b08dcb0772 0x6dc0bb80f30aa2 0x152c02e81a90052)) (q (w 0x1cc098819680af 0x1d346b786ee81e7 0x65c077812d018a 0x1d434c4177868a) (w 0x36241d4820102ee 0xfac1b0836b01e6 0x1a620bbc15502a2 0x1740bb42019492))) (q (q (w 0xa40d480570a96 0x5dc0988f2682ef 0x152c0d4802907d6 0xc0c343877a82ef) (w 0x1512186c4a90a2a 0x33b4251830d01e2 0xedc1dc817d1b12 0x152c02b81770722)) (q (w 0x15e02e8029012e 0x128c28a89f70ef5 0xedc1dc817d1b12 0x15c02e80290722) (w 0x1e40ba8db481e3 0x362425186f10782 0x3c41f5836100ba 0x3ca0bbc0290352)))) (q (q (q (w 0xa40bb879d0c3e 0x3c60d480f107d6 0x1cc4a18133033d 0x337a009c00f0026) (w 0x14434c81330c06 0xfac1b080130262 0x3c402e81a90052 0x51c2c685348027)) (q (w 0x2944676405199da 0x2e44028817c81e7 0xee421a885f1e2a 0x3c40098391076e) (w 0xefc02e809700ae 0x1460858b828027 0x36c19c878b027d 0x14544ae80cf031a))) (q (q (w 0x3b4673803f0166 0xc5c3c5833880af 0x65c28a8155027e 0x15c107806d031a) (w 0x1461b080ed00a2 0x362467684910945 0x154452e80de80af 0x12443468d8910a2)) (q (w 0x33c46e580571e0e 0xefc0288ced1e1a 0x1740d48029036e 0x4c172807905d6) (w 0x3cc25480de80a3 0x15c78385510922 0x33b47868d891b96 0x10d442f8b9102fa))))))) (q (q (q (q (q (q (w 0x1e402883b1076e 0x17400982e505d6 0x6c46e54013836e 0x10a028ceb119e2) (w 0x12ac18d405782ba 0x1acc5b982fd0606 0x1424493813b0746 0xbac1f5836b012e)) (q (w 0xefc44d80290352 0x267418d405d8362 0x4e448382e710f6 0xe8c5b9830309de) (w 0x4ec02e89a51aaa 0x6c41e083bf1136 0xbac1f5836b012e 0x6dc00981ef00a2))) (q (q (w 0x1f7a028c0290352 0x14400983bf0142 0x17602880130ff2 0x1e402e86550fc9) (w 0x14600980510782 0x1441b683c1023d 0x17628a8c1280a3 0x1a3a059c3c112ad)) (q (w 0xc6c5c880db020a 0x203426482e70d36 0x2cc078c3910272 0x3554123855f00ba) (w 0x1441c88029075e 0x4c3eb81b7101e 0x2ce1df83bc80bb 0x176028801300ba)))) (q (q (q (w 0x2ce00980b300a1 0x1f92079c817123d 0x1faa08fc1b100d2 0x3cc08f81779262) (w 0xcc43f2411f812e 0x1741c881770362 0x4c0db83af012e 0x2ce02880b302ba)) (q (w 0x5de02880130779 0x35543f58a3b01e5 0x10f427e896c82fb 0x271c09c89070b9a) (w 0x2d4414285a5123a 0xa6c6aa817d1466 0x1e43248177051a 0x248444d813b0782))) (q (q (w 0x1440db80130fd6 0x1fda0bbc0b300ba 0x16942e685e70a2a 0x8942bd84830946) (w 0xf044b287ef00f2 0x1fcc0148097050a 0x2184079417d8362 0xa6c6aa8ae102fa)) (q (w 0xcbc1c881b7051a 0x5dc1de81b10fe6 0x2cc02e80510026 0x14243a6405d877e) (w 0xbdc028829b0ce6 0xefc1de802900ba 0x19ca028c01300a2 0x154c4dd874d1216))))) (q (q (q (q (w 0x17618d82e707ca 0x1f5c40e855f1041 0x342401a811f101e 0x1d3433986750c4e) (w 0x355428a805d02ba 0x84c1c883350652 0xbdc1f581b70026 0x1440d4802906c2)) (q (w 0x120a02ec0290a12 0x6cc18d82e70af6 0x2ce6aa81b1065e 0x20742af896f01e1) (w 0x3c640787d71006 0x1e3418d82e7120d 0x1fac44d813b1486 0xa404b80f10166))) (q (q (w 0x2ce0db8d550722 0x3c640c81b10fe5 0x1e4059864909de 0xcd419483c10a2a) (w 0x4c0db81a907d6 0x174014805106c2 0x48407889208053 0xa4172807900ba)) (q (w 0x91a014c013036e 0xa45708aa30362 0x4e1df81b70026 0xa60db83bf0a55) (w 0x10c29381bb048d 0x4c1df8029028a 0x144c30f40138782 0x4e1e180128053)))) (q (q (q (w 0x2112028c1751599 0x2b3432a805d85f6 0x1bc442240b38026 0x2b3432a80b30d1e) (w 0x24c0d183c70a1e 0xf2403c810f0026 0x3c63d085028167 0x71c32a814d00b9)) (q (w 0xf2403c8013159a 0x43c05981a7078e 0xb7c03c405d8352 0x30c23380ba81e7) (w 0x11947da8e328187 0x1c8c60c411f8012 0x47c05e807508d6 0x1cec06180f30de2))) (q (q (w 0x69c1e383c90d32 0x2cc287805d0076 0x81202ec1a9021e 0x47e37880f380c2) (w 0x1e400980611209 0x17408f81778792 0x290a0bec10f078e 0x3c40a6835d0a52)) (q (w 0x143c02e841302fa 0x69c04b83c7026e 0x2c00981a90166 0x166423c405d821e) (w 0x77c2bb84871cc2 0x1e420589230a1a 0x69c1e4863b029a 0x2ce26e80130352)))))) (q (q (q (q (q (w 0xf7446181cb0f59 0x8a428685e50656 0x24c01681cd0bc2 0x140c02e80130166) (w 0x2c087841301e2 0x3ca059c10f02ee 0x2ce08780b302ba 0x2cc04c81c300f1)) (q (w 0x35cc46e8d7c8133 0x2b3c362865d0e1a 0x21942bb84850a1a 0x4c0d481cd0e96) (w 0x1b443f3877e82ef 0x5a410a85a282fb 0x2c004866d0e22 0x1b443f3849882d3))) (q (q (w 0x5dc20780f0833f 0x8a40b4819f029a 0x174005801302fa 0x1e472381a7078e) (w 0x6a408780990792 0x103c43241778166 0x240a680f11ac2 0x1f820bec10f0016)) (q (w 0x67e0b38797037e 0x4c0e6822902fa 0x5dc30981a700ba 0xf24059851f0012) (w 0x6a40878099078e 0x3584387844682fb 0x5a4205814d01e2 0xf1c0bb861302fa)))) (q (q (q (w 0x147c04c81a70792 0x2c00480130352 0x266059805d021e 0x102c0a68c490085) (w 0x69c0b4805d0026 0x43c0498e47078e 0x2cc0d483c900f2 0x3d1c0e58f8a8127)) (q (w 0x3c405988f281e3 0x129c22d8723078e 0xb142bb8229085a 0x4c02e81cd0132) (w 0x168a078c0930352 0x73404c810f827e 0x3c4009805d0126 0x16c429b40f18352))) (q (q (w 0xb9c379850d0a0a 0x26404981cd01e2 0x176009805d0166 0x1fc0d48abd05e5) (w 0x1a62049c05d0026 0x24c22887630b0e 0x17400981a90e46 0x144c22840939162)) (q (w 0x24c3a180998c3e 0x24e02e801300fe 0x4c22880291311 0x2dc059c21500ba) (w 0x24c0ab805e81e3 0x2a6c04a80790caa 0x262434c8075017a 0x1d8c228803b0352))))) (q (q (q (q (w 0x5a602e80f10026 0xb8c57d8bbf002d 0x42c4c4800900ee 0xe44009805d08a2) (w 0xa4c00682f500be 0x5a4476819301da 0x25403c8a9b0caa 0x1b8c03a80bd018a)) (q (w 0x24c0d485150d32 0x1d8c01d89890166 0x4c02e80f108a2 0x2ce7c7891c8127) (w 0x10a01bc0371135 0x11c405980f181e6 0x42c0498707012e 0x1e432a80c5057e))) (q (q (w 0xec05e8a9b012a 0x262434c80750352 0x17428780130ec6 0x25633682368127) (w 0x5de22881698f22 0x24e02e80130126 0x8dc0bec50f0ec5 0x1e420d1c05d0026)) (q (w 0x68c01d84510cda 0x5a201dc05d0026 0x68e287805d0026 0x13620d9c9930085) (w 0x104c06180b3057e 0xec24281a9005e 0x2a6c34c85150dc6 0x1144284874d070e)))) (q (q (q (w 0x17404981a30ec6 0x31bc228402f8026 0x6de009805d0346 0x268c11083d51169) (w 0x26ea0ddc5e71962 0x12140dd86f105ce 0xe1c54d85150dc6 0x1d8c22885090e9a)) (q (w 0x4c02e80930346 0x370421c8ab88377 0x18142ef85a5099a 0xeec0618211005a) (w 0x2bec07686290162 0xe6c0b58061031e 0x10b44c4803b0352 0xe1c54d84670a2a))) (q (q (w 0x5c3b185090e9a 0x6ec059811f0012 0x6dc00580930c06 0x11440858699005e) (w 0xb6009805d0346 0x1a7434185a517dd 0x2cc08f802d0e46 0x6dc25480170376)) (q (w 0x180c0858009005e 0x1d3413b85150dc6 0x24c3b184510a12 0xb602e81a30026) (w 0xe1a017ceed134d 0x1d8c54d874d046a 0x1144049803b8a12 0x1b3402e80130346)))))))) (q (q (q (q (q (q (w 0xb46c8801719b2 0x180c08589890012 0x68c228850904ee 0xb6009805d0126) (w 0x364400b813919b1 0x191c13b810b0012 0x142454d874d070e 0x262404986030ec6)) (q (w 0x4c02e81a308a2 0x1c8c2cc80168187 0x191c01680c31286 0x9dc2338a9b070e) (w 0x142434c86e30e9a 0x1d8c08586030a2a 0x24c0d184511312 0x4c0d4800900ba))) (q (q (w 0x13140a88542802f 0xb46938218805b 0x2640098989002e 0x912016c0131312) (w 0x1760098451001e 0x2c2037c06f124d 0x1b40f1819301da 0x114421f86988127)) (q (w 0xca40b240998026 0x131469d80290322 0x6a404c821901d2 0x4c4c48451002e) (w 0x5540a882188053 0x4c4c4802d0052 0x2542878029802e 0x2ea2016c0290026)))) (q (q (q (w 0x4c04ac79102e6 0xcb2014c029005a 0x2702016c10d02b2 0x8540ef841102ce) (w 0xb400b850505e6 0x4c31681091642 0x25c27884a28133 0x189429282070eda)) (q (w 0x26409b815b029a 0x26601680170026 0x14943b684f1012d 0x4dc0ad814d0c4a) (w 0xb9c01680170026 0x8545e640b18132 0x143c0b380c38d22 0x6fc0618796821b))) (q (q (w 0x4343f0850f0452 0x12dc058877d0026 0x1e204cc1a90132 0xb400b83c9015a) (w 0x399c02840ad8052 0xf2403c80130212 0x103408e8e3e80a3 0x2c61e48079043a)) (q (w 0x156c30f842d07cd 0x614047806d0162 0x4c0568051039a 0x14601480990352) (w 0x69c04784b51075 0x14420581c70212 0x6a401680170026 0x29c2028c0290132))))) (q (q (q (q (w 0x56c056c14d096a 0xa4016809900a2 0x1e2014c0170026 0x14600983c905b6) (w 0x30ba058c3c9084d 0x4c0848cd303d2 0xa6418981908187 0x3ac07081db0d62)) (q (w 0x27040eb81490976 0x92c2848c0703d2 0x5c00981a90186 0x2c41fe80510052) (w 0x3ae1f6821c81c3 0x4c0708e670212 0x1e2070c0b100a2 0x934020410d863a))) (q (q (w 0x1a8a020c0bd0182 0x118c020411d8296 0x1b408e8571189e 0x6a408480c3011e) (w 0x4c0754041802e 0x30e0a48b80811f 0x112c00a8b8d08dd 0x80c4148831197e)) (q (w 0x6a40618839040e 0x1d47338029002e 0x52075c3c900f2 0x80c41486210d26) (w 0x2f8c49c4015840e 0x540a480e91f12 0x1e4075819d08d2 0x399c00b808f0792)))) (q (q (q (w 0x1d401480e10082 0x30c0c2401580a2 0x1e2047c1a91052 0x18846d883c90d26) (w 0x80c107820d0416 0x3ae7338017040e 0x7a43bf8d8d1189 0xf241c88be3180e)) (q (w 0x3ac06780c30312 0x116c3a68465011e 0x6a403a801508c6 0x10473380170026) (w 0x56028802901c2 0xc0c49c8c510c25 0x2c9403c84a90956 0x111c04b82530792))) (q (q (w 0x94a047ce670052 0x1a640f440c3964a 0x4c04788391382 0x23e7338029002e) (w 0x4c04786990309 0x14401480e10082 0x1e200ac0b1002a 0x4c56683c902ea)) (q (w 0x160420d4015802a 0x6a42878229033e 0xf2403c80150026 0x43a020c01505e6) (w 0x357c46240518352 0x23e44887e11186 0x23c0e088b90fed 0x2dc2a587430a52)))))) (q (q (q (q (w 0x8a4028850d0026 0x8d437e40518a1e 0x125c24e850513d2 0x14601480510942) (w 0x207a00ac041002a 0x190c4ad4041960a 0x1442878236811f 0x166a028c013002a)) (q (w 0x191c02f40b18c8e 0x33e0558920816f 0x54028803b08a1 0xcc65d403b8026) (w 0x14600981768067 0xe6445a40e1802a 0x3ae34e8e45098e 0x2ca035c10500d5))) (q (q (w 0x5454d80130ebe 0x386070850f0026 0xba433b85e507c1 0x1a7454d8235070e) (w 0x43e00986e300de 0x1b8c0878dc900f1 0x11a454d813f0a2a 0x4c3a5825300de)) (q (w 0x142401d80150052 0x21740348afa823b 0xe4401b831f1536 0x63c0cb850f026e) (w 0x144c129811d00ea 0x142400a80130352 0x4c0be80e901c2 0x540098b47002a)))) (w 0x23b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15100780598),(2,15053106169082507026464),(3,1769933346462318598),(6,98967590600839),(8,98967590600843),(9,14429986849),(10,968376185137348641),(11,14429511713),(12,164713282907300581937537245383196120678425),(14,88859811129698100147765288),(15,75260207581502736360005654),(16,1013393482733314071),(17,15436054650),(18,1121525515335147634),(19,1058472920454586482),(20,986406528377372705),(22,120410952949907),(23,67707889543628764788776993),(24,1080982120619196528),(25,69822550290055714308620321),(26,8892398125847945208020),(27,8265006138415519318049),(28,136904701452454),(29,968388831333007393),(32,864778000343728161),(33,999534),(35,581898014015454879361710415895),(36,166076904860040403977992385416869901115438),(38,128655411011707),(39,66800826086393288456257672),(40,118208104431649),(41,117658348617751),(42,554663636010172039685301428257),(43,14429347950),(46,8265109705813048393761),(47,12483190894),(48,1058472920454709362),(50,71032915162900064906256417),(51,558513977450307609),(52,8188158031),(53,1035946122064060530),(55,1008911880251473953),(56,1085496717980836020),(59,8670960626971792859293),(60,1425454),(61,963826950475472910),(63,864778000343646241),(64,8389484647),(65,8892344067805116891281),(66,74962256117996403187638304),(67,1085491220019675281),(71,1117021362931564657),(73,36557664567296283110920755034629218443),(74,8302021227051413110817),(75,442401),(76,8302021239697675903009),(77,9150666030036105953312),(78,7084387480707046834209),(80,8389509179),(81,71032730817081811550978186),(82,864776895596863519),(83,8671010161618616205426),(84,10671218767),(85,8855301933377975492641),(86,4543802026989487275780445981163553),(87,542281209981985938386473713678),(88,63229502644303),(89,8486511185786645037089),(90,16711778457),(91,102262299828303),(92,66498631664601462463430801),(95,62871116281940435107168392),(97,968390482211733654),(99,1116976275706552375),(100,12470512453669039538246),(102,4538191806897808728081),(103,8855446067260836151329),(104,1058472921126355058),(105,1753174),(110,131956093378672),(111,124258908258418),(112,1035946124278448161),(113,1085496718316494962),(114,16711630958),(115,12952920143),(117,4543735157976493174499676470861883),(120,1040449721489834094),(121,1040449721489907826),(124,1080983764786225245),(125,1013396787845799966),(126,14905514210891420975176),(129,9187564043223495475315),(131,5903674260600472608903),(134,11677941863),(135,337599324755238739079384853397962580975649),(137,8301899611169641209886),(138,508960090381475872),(141,8043645194137707954209),(142,7932937705348303634465),(144,8188207151),(145,123159932485664),(146,8670960626972396986483),(147,14630633526),(149,12483149878),(156,8389509211),(158,981886983817388059),(159,121510666362994),(160,261357629457443702904456703060932328423455),(161,131951596789784),(162,869273900369584161),(174,14429413491),(175,8855450585155188441199),(177,837756402579759239),(178,544751652587908354480348020884),(180,8302003212652903596065),(183,1116998273186873401),(184,15704932475),(185,123709756219537),(186,8187928623),(187,968379483605368865),(188,62871263855890825760309384),(189,4464630025428350197782),(192,1085491219214500000),(194,8265006138415116664865),(202,131956831371311),(205,128653062004760),(208,15704481870),(210,8855274904080005603375),(213,15705260142),(214,1080984316958097520),(217,128657491705966),(226,119855157043254),(227,1008911880117420065),(230,1008911879848984609),(234,72542633375163836296192038),(236,123709756268701),(238,1085491219952558233),(240,1053968765031506022),(241,66496713050082214595928203),(242,95665229881423),(243,581898015048859899945064489075),(247,869298093518168209),(248,69820004526785198222139414),(250,1085497266796888209),(251,1121528812326428718),(254,3691274262),(256,8892389109851388985497),(257,94018043199622),(260,14905419600110310195234),(268,67706930159792552986853409),(269,4169459615997977174063),(270,1008911879848075288),(275,126456320442426),(276,123709487775768),(277,33550089823267360696696854),(278,131956025974874),(279,16107143279),(280,95668787273862),(281,58034859457020327440465934),(282,8188207183),(283,864778000075456545),(285,864793390754938944),(288,297137347494716231541116469282),(289,8322408495),(291,102265185591326),(292,4464630025428954177558),(293,15704776826),(295,127006882013353),(296,8671014676762310541426),(297,14228750536),(298,118211728736409),(300,4612203968122623287322),(301,67075511279647),(302,97863179329587),(303,594277112176858300195380060191),(304,19442231328228242143259605249863049250),(305,10994736881380184383498),(306,14362820694),(309,9150643533480057020530),(311,1116998265939034144),(312,4464630012234143359001),(314,8043645209524696244251),(316,20106885878558996533859774743686930454),(317,14362001441),(322,1062978720179241074),(324,8117553798412569755763),(327,117652442243103),(328,1012665177679242374300905603106),(331,1121528813870252205),(332,8671010164365583343730),(334,8255135822),(335,1067421839351775324),(337,1080987620257710191),(338,4095429416182511689750),(341,1058466323184050376),(345,118211191210008),(348,11879637135),(350,1085497818096500936),(356,120410952581174),(357,8389550190),(362,123616834470152191827386402),(366,2271877479334687806636249575604240),(367,15436038191),(368,9187564045975429071021),(369,8855446067262782308385),(371,120410953375858),(374,1013430877135569050),(377,15101255884),(381,67707889543628763849252897),(383,102816485367922),(384,33551270577037458050113565),(386,15705358447),(387,11289920815357093109778),(388,136904768463029),(389,136905640812658),(391,72541379050635311563890738),(392,102266662445202),(394,9150643533478043730034),(397,134154512908402),(398,8188125231),(401,37481165033586879890030664),(402,9150666030031139471392),(405,136352327991353),(409,1035913683047817277),(411,1099002567986659442),(413,129208120270962),(429,563016478237302816),(430,8265006138415385100321),(431,292766964819157017),(436,1121528811319795827),(440,1040455223611449458),(441,134704402956403),(443,842271545871089778),(444,15705333875),(445,37178933357983199677308966),(447,124808731189362),(448,35737886392352),(451,1080969474289303585),(454,436899746691670033),(455,1013428117349589015),(459,12550266959),(462,6510215200),(463,6510313504),(466,128657893843040),(489,1080983764853334048),(491,8121122872),(492,35738154893344),(493,136355146326136),(497,66528238960696),(500,64986330538815023928729714),(502,67076719124505),(503,1841990940500246534),(504,4243043903368260214809),(505,1121516717832618137),(506,79172287078433),(509,16711630971),(511,132506252378321),(512,67078330368097),(513,16711950540),(515,71032915320488666857955383),(517,1008911880117485601),(518,7718420539),(523,1053965466295074863),(524,9187564043224904753297),(525,16107126831),(527,120410819158130),(528,1747451636638908488),(529,10671218791),(532,8154429269961918849171),(533,1121530463406276722),(535,16107430010),(536,499947392830398486),(541,1080966172600033338),(546,128657491894475),(548,33551270554512861232889887),(550,118207701319704),(551,4169432588351221137455),(552,1008911880251703329),(555,277331515939638287204440408098),(556,117112149532786),(558,941311152100073486),(559,1837523629186318408),(560,1116994969887686714),(566,15101141145),(569,302090920856209824533436432410),(570,15089702383366206349318),(573,14942425704640249831496),(574,47833453879321),(575,495439944778072078),(576,15053106169082507141192),(585,126454038650904),(586,1121528813467205789),(589,120410684416114),(593,1017933926738903154),(599,106994436563929452900040754),(601,15101165721),(604,508967238280806448),(606,436896997979709465),(607,4464621029225151258671),(608,563017030879117372),(611,563017031416119356),(613,136905641074802),(615,8080637785666051260531),(616,563012081130414139),(617,8043744285425212391538),(619,563013732813996092),(621,123157785460832),(623,8892195421527541555231),(624,124259109585010),(626,1080987062314213435),(628,4243142982560062423071),(629,1117015867520909405),(630,9150643533480191475826),(633,126454441107538),(634,5839142934),(635,5839044630),(636,47834259308566),(638,16711868620),(639,58034269215253160035352606),(652,114905474924575),(653,986406529451376754),(655,15436898419),(659,102264246067216),(660,105565599793213),(663,37178048031371698632917006),(664,10994750418568285085706),(665,1017933926604423282),(667,1117016966630621298),(668,302090920634826372702982586390),(669,995413179554685074),(670,15704997998),(676,9150639008438341681184),(678,123709890977945),(682,53331615801361),(684,1017933926738837618),(685,990912328974418034),(686,15704481846),(688,4169428061659701960721),(690,69521499201562553669246998),(694,8486150840086859743246),(695,128653464551454),(702,499952891126800416),(703,544988886527975456),(705,1008889883777048600),(706,864777999538044961),(708,8389509227),(712,1008911875016491040),(715,1080992565912526906),(716,68727597850734),(717,7718420571),(719,4243142982560129671193),(723,9003029041347177382002),(725,194621209395299),(726,8670983144970533838963),(728,15705358563),(730,14631256174),(731,508960089509019662),(734,991333),(736,131956831797370),(741,14160683030),(744,9187564045425673085073),(756,990912325082046578),(757,74962256118040382444666910),(765,1121520564580032626),(768,9150449838553838125086),(769,1810641),(773,8188182593),(776,486447588594638895),(777,8670987639222433071242),(783,121510733349021),(791,391858252256043039),(792,13429788191944845393964),(793,1058472920388042866),(796,71032730754029767500349595),(798,131957302050988),(799,7382720571),(800,131957301805228),(812,309521886228307428464094838833),(813,4501514514073699942432),(815,508963937799503889),(816,129208120057970),(818,8671014676764995158130),(819,16107708527),(820,986403230916870298),(828,8892389116448727548018),(832,1017928976990093426),(836,16175046832),(837,1049459124130234482),(838,98968060395688),(839,986406526230118514),(840,123709286916241),(843,1058472919582457970),(844,14430077081),(847,1085496168560730313),(848,1080993118353596618),(851,10884029392041627942946),(853,9187537021625127215218),(854,86869069914142),(859,123709823328401),(864,292766964282286097),(865,292764765259030545),(872,15704481907),(873,4243192539750297198647),(875,1121520016233332893),(881,9150593972440189042721),(883,123705595469969),(884,1099007517198532722),(885,864777997994369054),(888,12483256435),(889,1058469622188793970),(890,8670987648570161209459),(892,8080642265625910141042),(893,986399379404103712),(897,544971292731113504),(898,98967590625448),(900,1116972981198831730),(901,837756400364838942),(905,299615947951673170663626432550),(907,3800281511003024515097),(908,596734554919356978718689050764),(910,698125016478736426),(911,14315123789751604543522),(912,2312442300355490579888528234397714),(913,990912328974811250),(915,15089887040847405711394),(916,136347294523470),(922,15436054639),(923,14647165183078376472610),(926,292764215570325529),(927,123709890977992),(931,3186987),(933,123709890822301),(934,132505379938449),(935,3186995),(936,1058473471284396146),(940,7711459685072970612876),(942,132506251927705),(943,8188125263),(945,1008911880251637793),(948,3187027),(952,909366),(953,136904298438801),(960,129206173704365),(962,33248670020594948546748430),(963,508942495175229478),(964,1008893185667891247),(966,53801811172329814988398618),(975,16108044399),(977,1013430325232271517),(986,4501415426636164587551),(987,14630740083),(996,83571139043352),(1000,1121520566325100658),(1004,132506722214088),(1005,86865042857999),(1012,1121528814138876129),(1018,119857371529246),(1023,1058472916629209118),(1029,1085496718383653079),(1033,8670956121169920614514),(1035,8633787881006215995425),(1037,8855473044873370066975),(1042,1121528813870358728),(1044,837749804301860922),(1046,74960263297668294092652576),(1049,129208120082546),(1050,1017931725836279922),(1056,37783138157505163483897887),(1058,12885901422),(1059,292764215704543257),(1060,63475173277808086433841299),(1061,9187537018878160076914),(1065,9187564043223227007144),(1066,1044962122310992040),(1069,129199931744299),(1070,1058472916428152946),(1072,8188207211),(1073,616566985867583820107105140768),(1077,554663635604325655665584472097),(1078,1085491219952566425),(1080,4685796232327918636607165634232434),(1085,66499000698567076326113426),(1089,1121528813467689120),(1093,8265127751551800180850),(1099,136354610167922),(1103,14630674542),(1132,72543814183016161840848928),(1138,1121520017038909585),(1145,16108011642),(1146,16108044410),(1147,69520318880206195565912095),(1148,1080969472007086127),(1149,1008926173902381086),(1150,554663635604321152065554440225),(1153,1080987063321100335),(1154,128655746351151),(1174,1085496168627806413),(1177,128655343607866),(1180,15704473647),(1182,8855274878243026100282),(1183,11677851755),(1189,19940712121438404135620792215157440546),(1192,14831853600),(1195,783713204232380446),(1196,131957100232826),(1200,16108011631),(1202,131956831797359),(1203,4058499894839557218321),(1205,4058747620858488348719),(1207,4612231017210728374301),(1214,33551270554512861903970326),(1215,990912328907702387),(1216,544971292731129894),(1219,126456320450662),(1220,1008911880251736097),(1221,136355146301551),(1222,942134),(1225,128657491705979),(1226,62870046267196970477142156),(1227,131947905556534),(1232,74962256289207962059456542),(1233,66528037625912),(1235,1008926175781675104),(1236,4612122903329330626591),(1237,711647911263723535),(1240,12952387614),(1241,4612230989720387510304),(1245,14631256187),(1246,128657893744736),(1247,80273610948732),(1249,1085496718383489169),(1251,1035951066040360999),(1253,68725584289839),(1256,1117015865775882297),(1259,131951999442974),(1261,131954281144384),(1263,11031603344631304355874),(1264,15704490095),(1267,127558852821206),(1269,126458467934310),(1271,68727597850680),(1272,1085494517279613073),(1274,1121528813870391469),(1275,563016481593065532),(1282,126454441304094),(1283,128653464559646),(1287,1053928081825734717),(1288,105560565874735),(1289,105564794118208),(1290,8486213898726973644817),(1291,7084346957107501006992),(1292,436884902009765920),(1295,1581102),(1296,132505111175335),(1299,1085494517279621265),(1300,131957100232815),(1302,1053965465556877359),(1303,1053965469784858720),(1307,35738154827808),(1308,562985691307573277),(1311,136903626702872),(1313,517946946456313882),(1314,6494024117452704669832),(1316,1085496717511073962),(1318,1035947767102824487),(1321,4169428079254035619857),(1327,1116979576859156510),(1328,252231818252902425),(1329,4538173794149170864150),(1330,596758434119136615022704508942),(1331,9150639008432972570679),(1333,563012083009683516),(1338,5050916748228279694518374927654944),(1339,37783396411907901363773471),(1340,98410049232918),(1347,7342299593926838247471),(1350,463901551636111382),(1352,129207784136843),(1357,1008911880251097121),(1359,8634085138373972074527),(1360,517946396499173414),(1361,123157785567328),(1366,517946396499173398),(1371,544756488992145071750031548561),(1373,495447091603677254),(1376,797195961876471822),(1377,68726859243579),(1379,7489873533320496013343),(1381,1080990361922691111),(1383,1080969473349263407),(1385,562982392370028573),(1387,1008926176183844896),(1388,1080990361923018823),(1392,102265051373596),(1394,1058469622188753101),(1398,864778000074915873),(1405,8634085138376321482785),(1408,120410617782426),(1409,123709823721632),(1411,68725986828317),(1412,1116928445675601952),(1413,4464503914743111925791),(1414,463901001544753174),(1416,123617277192009961460531234),(1417,1040455772226838663),(1423,1080947480969355321),(1425,67626475421728),(1426,118211594494102),(1428,1035896089855279126),(1429,116006731833366),(1436,544971293066723360),(1437,67077793128495),(1439,66526963695648),(1441,1121528813870252208),(1442,1035907082286850064),(1447,711654513233231905),(1451,132506856513737),(1452,130306826453197),(1458,102264782938136),(1462,3800470679781707800623),(1464,136352327385145),(1466,56630687948822),(1477,136354475983053),(1480,103916332540050),(1482,4611978784841914384401),(1487,1121528814205984976),(1490,391843957598208031),(1493,562999985160208413),(1494,15705055355),(1495,1302574),(1496,37783433278374451018612767),(1500,1040455773166362759),(1502,1085496168627699916),(1511,9187564044875917402320),(1512,1058466873409683661),(1515,12483256421),(1516,1058466323049701515),(1517,47834259185695),(1522,123159665287320),(1526,53332152991766),(1530,1085481872358776937),(1534,1531950),(1536,562985691509030944),(1540,544971293066715168),(1543,8486367051900562833455),(1551,8855495625552462184620),(1552,4169401060405050613791),(1554,86871082655759),(1556,63228026216470),(1560,4243142982560129671199),(1562,1053922586415644795),(1563,355825057190502431),(1564,4612194960923368480800),(1566,4612230989720387518496),(1567,119853277626400),(1568,62128917176352),(1580,1085494518957662409),(1581,1022384193407967282),(1586,1085496717980950733),(1587,15704383542),(1588,127008761258150),(1592,1035947769317416999),(1594,981868287690530839),(1595,9187564045425672847533),(1596,1058466873409265803),(1598,981886983951990811),(1600,119859653337152),(1601,136349642924089),(1606,1080969470195408960),(1607,12483256374),(1610,107295856132375647535620130),(1616,1085497266528444587),(1619,57128423418805974448898184),(1620,120960977551507),(1624,67077793390671),(1625,8043618172539877081231),(1626,544965794031984665),(1627,1008921229120831632),(1629,128655746261056),(1630,1080993112984207494),(1631,129207784546474),(1632,1035946125889290374),(1637,128657491091546),(1638,91812912316438),(1639,1116998271307816990),(1640,4612194960922563051549),(1642,1040455772025503878),(1643,1117024661869035577),(1644,8265123235304366096417),(1646,4169459592354651750414),(1648,981890284366184512),(1652,864777994169081871),(1657,213862662881379),(1660,1085496168627437740),(1661,1008893184392421391),(1662,1040455773099180166),(1664,1035945574924869696),(1668,136355080093864),(1672,9150296712868308394014),(1673,127006881923171),(1675,1080950779504091151),(1680,123159933050976),(1682,1085496717980590253),(1686,123159598211216),(1687,1121528813870227632),(1688,1085494518957547689),(1690,436884901741330463),(1691,1121528814205984944),(1695,66528238903352),(1696,119857371635742),(1701,136354877866095),(1702,126456723005504),(1704,508942495779250208),(1708,126458467835994),(1709,4612231017210325721117),(1710,12483256398),(1713,105565599522880),(1717,126452159406151),(1723,8707921672960638042284),(1725,1080993118353195178),(1727,8634098664021563957402),(1728,15705260155),(1732,124806650757288),(1736,990912328102273181),(1742,1035914781552861214),(1744,1040418382992457758),(1745,1040418383730794526),(1748,797193762584780814),(1751,66499000662499239999717418),(1752,1053941280395296874),(1755,126449072070695),(1756,128658296397871),(1757,9150449835258994761792),(1767,117657944973335),(1768,15705055343),(1769,1117019159478525991),(1770,105560498765883),(1774,391843957598109727),(1775,126456723095616),(1777,119859653230656),(1778,355810761995763743),(1780,126458468499520),(1781,15704383535),(1783,8486213926217247629345),(1784,463918595744325646),(1786,1116978473857392668),(1787,69521130699082720946569280),(1788,737845512785097024938428432422),(1790,1058470171944280203),(1791,123617129618052973334986786),(1793,105565599416384),(1800,1121530463808970936),(1802,1117015867520909344),(1804,562985691509096480),(1809,16645005492),(1812,116004315652127),(1813,8855301933380123099169),(1815,105561505775707),(1816,517963990765592607),(1817,15704998011),(1821,1121528813870096557),(1822,436896997912944662),(1827,15435948079),(1830,119856968982552),(1834,981870488928608284),(1835,128653061906456),(1836,1085496717980688557),(1837,463901001410535438),(1838,4464503914743112024095),(1839,4464621008333423632416),(1840,16107036719),(1841,85769491177500),(1843,716158662482206859),(1846,36876332941170422308986906),(1847,302090919454090619203161899030),(1848,3837386685927263756335),(1851,981902372550991895),(1859,131953878589552),(1864,74961886858856304440893471),(1866,62870046285209169762017416),(1867,508942496047685664),(1871,131957099815024),(1873,544992736026566711),(1874,131956026073200),(1884,1053962166686457949),(1887,616566986052654815771297906832),(1890,864793391291850816),(1894,463918595677020191),(1896,463924093772226582),(1898,1117021362931589240),(1900,128655343722619),(1903,1117015867253219528),(1904,128655343706166),(1906,128653464657950),(1908,837756396002205711),(1915,119856432111632),(1922,119859250683958),(1931,463918595676823577),(1935,725148263845945392),(1937,1058470170803527819),(1938,119859250683982),(1944,117655999504470),(1950,355810761995796494),(1952,4501496479333822644269),(1954,1035930177131700295),(1956,70728027169676516144496746),(1958,1080990366889271354),(1967,126458870489184),(1969,131949650665584),(1970,136347697217651),(1973,1121528813870399702),(1978,851247403742085146),(1986,8043618165941666365563),(1987,55616380669045303061651592),(1989,981890284366291008),(1990,4169401060405050335257),(1993,1080983769819603056),(1994,74957828543627195104747552),(1995,136351925100664),(1997,837722863112241184),(1998,126456320352314),(1999,864776896872423488),(2002,837756400364281871),(2007,9187564044875917443246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184408fc2e900f1 0x65c65989948293 0x1d8c4c481a910d6 0x1d8c08781e48297) (w 0x2a6c284825308d2 0x4c28785150a26 0x336401d814b027e 0x47410c806d0052)) (q (w 0x143c3b18989002e 0x1ba087c013002a 0x2ada0a5c54b13ee 0x26240d4814b0126) (w 0x2b0457d40938ec6 0x24c09f8697156e 0x1640488cb300f2 0x38401d807d00b6))) (q (q (w 0x144c1298029006e 0x86428a86e30a12 0x1d8c4c48017023a 0xe4400980150a1e) (w 0x52431e4059821e 0x2bec23784390c4e 0x336409f806100aa 0x2a6c3b1898900da)) (q (w 0x189c07541498026 0x15423740eb8026 0x1563b1898900da 0x3ac02a81830125) (w 0x4bc149806f0292 0x16405e80c10252 0x1b8c036810f0722 0xdc66c821904a6)))) (q (q (q (w 0x144c28a89890ec6 0x6a408e850f0a12 0x5401480170026 0x540bb80e10076) (w 0x2644dd40158026 0xee02880150053 0x6143678067012d 0x54009803b043a)) (q (w 0x1a3c37c80ac8077 0xb600b8013005a 0x3e147338e5506b9 0x269c0e482fb00d6) (w 0x4c079802d1f16 0xec0848015002e 0x5401480150de2 0xb6287803a8053))) (q (q (w 0x17457d88130431 0xdc01786cf0db2 0xa4378807f005a 0x5600b8013002a) (w 0xfc216805b1d29 0x2c04214861f0432 0x55c173855b0a36 0x262422880170352)) (q (w 0xa600a80130ec6 0x1b4016c13f0325 0xbe00a81a902a6 0xddc0a780e907d1) (w 0x114400a80170432 0x114200bc0131312 0x31201dc0130d32 0x119403e80b31b52))))) (q (q (q (q (w 0x110431180630d2e 0x6a41e280790076 0x54c04b827300da 0xed41d98011007a) (w 0x26240148017005e 0x4c3b18451002a 0x4fc2378698805f 0x262400b806d0052)) (q (w 0x1174009876308a2 0xbc57d8cd90c7a 0x21ac1da8a9b00fa 0x54c0148063027e) (w 0x543b1801700da 0x31201dc0131312 0xf401d874d05ea 0xed41d980ef0022))) (q (q (w 0x6a409f886b11fa 0x540a9802908a2 0x1d8c4c4801700da 0xecc0c6403b8026) (w 0x29ac037405181da 0x21ac045839111f6 0xb8c54d813f1e7a 0xf452282bf05ea)) (q (w 0x99c13680790022 0xbc57d802904ae 0x54c3b1806d00a2 0x4c2288989002e) (w 0x2f202ac1a9002a 0xb202cc03d088a 0x16c02c8011076a 0xbc02880550076)))) (q (q (q (w 0xa400b815300da 0x262422880150352 0x166200bc0130ec6 0x14543718a9b072e) (w 0x540378451002e 0x4640b440178026 0x8a2009c013002e 0xf1c00b80130a1e)) (q (w 0xf1c7194013802a 0x562c78bad15f6 0x163c57d80178496 0x3e1c06a87588053) (w 0x3d2408b402d81d2 0x32c44a4402b8056 0xee3a6802f91d2 0xb4015813501de))) (q (q (w 0x4c00a80bb018a 0x36c41b382f1007a 0x6a401483b9076e 0xc6c614890e805b) (w 0x94c26e80518a8a 0x2e4401580bf085a 0xbc41d8801304f6 0xa41dc83b71b62)) (q (w 0x364028402b81ea 0x3d4711802b01ae 0x5fc03a8135016a 0xf4016818b030e) (w 0xedc1dc8db106ce 0xa4009827b0352 0xb9417b89588057 0x1cc6d8836107d6)))))) (q (q (q (q (q (w 0xac0f780150352 0xbdc017402d8052 0xac00a81a907d6 0x4cc0bc402f8052) (w 0xb40d481970c06 0xbc1b08db105d6 0xf6014802b03de 0x3bc096803b0189)) (q (w 0xd846d882eb007a 0x7bc00a81a9005e 0xa601680290056 0x5401483ed0f99) (w 0xa41fa80428053 0x5c40b4015802a 0xf040864015802a 0x38cc6e88042802f))) (q (q (w 0x264a015c3bf0053 0x10741ce402d877e 0x10a017c48109ee 0x1a7469f402d805a) (w 0x1ed423b862e8077 0x1edc48a88ef0962 0xd0c17e825c807b 0x22d2028c22516da)) (q (w 0x1b8469f40559b76 0x16e2de827880b3 0x27ba02ecd9d17d9 0x166440f40639a22) (w 0x1d612484f480e7 0x108203ec41f0fa1 0x155c24480c90ed2 0x24e1cf839d1576)))) (q (q (q (w 0x2242024c3cf0091 0x266080889512fa 0x1d2056c431167d 0x196450c40758202) (w 0x2f67cd88988177 0x2fe60080491c31 0x7e415840c19872 0xf445440c583f6)) (q (w 0x290c00087dc807b 0x226a064c3991ab6 0x194444240bd817a 0x319c4d9893281ab) (w 0x21e206bccbb1316 0x24a023c101008e 0x2cfa049c8791102 0x1a9c00e40e1891a))) (q (q (w 0x16ac1f7876e803b 0x3b614e88de81d7 0x249a077c3d51bb9 0x43643f81099366) (w 0x230c446825912b5 0x45e3ae8020821f 0x1d2a08ec0d10365 0x4a625085a316ae)) (q (w 0x46c0da875d0f89 0x11ca08dc8b30332 0x4b637f892509d6 0x4be4de8eb908e5) (w 0x22a40b7803b1155 0x8e400e403b9136 0xe541c983811542 0x223c18183511486))))) (q (q (q (q (w 0x11cc2a8884f1276 0x760a386550dfe 0x74493825910fd 0x1544239401d828e) (w 0x4d645a88c50267 0xec0a3812d003a 0x762da86ff0b8e 0x51c04b81010a71)) (q (w 0x4c13d80370962 0x16d437f8199003a 0x5bc4f788aa803b 0x51c08741499152) (w 0xd44064888e821f 0x14a41ec40c9828e 0xc0c08b833e8297 0x43c064814b0002))) (q (q (w 0x1ef43ae87e08193 0x21d446282711ab6 0x740a4810f0192 0x137c25080828193) (w 0x66400e80c90352 0x762da865500f2 0x20e44d809904c9 0x2440f1806d0e31)) (q (w 0x4141c687090f2a 0x20c09f8061004e 0x4dc09e80190f76 0x22ac2a884730602) (w 0x22a4451887302de 0x1bfc44d889d104e 0x195400e80790c9a 0x4cc44740198b6a)))) (q (q (q (w 0x249a036c6ff10fe 0x992041c93b04f2 0x24607a810100c2 0xd440488e190105) (w 0x193437f812e8107 0x26404181348133 0x640a3812d00da 0x662da801d0dfe)) (q (w 0x193400c80d10a91 0x9aa00cc01d0b6a 0x19942f984d31dbe 0x2bec19d8d250cc2) (w 0x344094406d8026 0x6a426f807f00da 0x19340cc801d0032 0x662da865500f2))) (q (q (w 0x226443e89b3122d 0x46c66c401d922a 0x64459801d0332 0x21e44d988f08033) (w 0x76457889511de 0x23c41cc8a4310f1 0x20e1818e5c80db 0x99204cc0190039)) (q (w 0x1d7405240c9974a 0x2960cc8aed1536 0x229200cc0190132 0x229204cc8950162) (w 0x2552082c895046a 0x2640a3888904b2 0x51c03680b10032 0x10a036c0190132))))))) (q (q (q (q (q (q (w 0x1edc00c806d045a 0xc0c010833e80db 0x274461840998a1e 0x9ec0cc8037012e) (w 0x22ba058c013037a 0x22fc3db810f846a 0x1b600c806d022f 0x18fc3cf809100b5)) (q (w 0x2294490888919ae 0x1b400c89531222 0x16c151804280b7 0x16e03680191f26) (w 0x2464c9809103e1 0x22a4439816f046a 0x16c323863f00da 0x3c945b8865a8237))) (q (q (w 0x16e02d811b11c2 0x21f41a880910085 0x6402d822d122a 0xa8c0d9405b80da) (w 0x1b400c805b01a2 0x22bc3238ce080b7 0x6402d8091917e 0x2294323811c80b7)) (q (w 0x66400c8895006e 0x248208dc05b00da 0x6640688a9b046a 0x46c36d88f5037a) (w 0x46e02d806d0032 0x46c116811d19b1 0x16c03681990032 0x16c00c809080b7)))) (q (q (q (w 0x16e23e87bc8033 0xd64036c7270009 0x1e6c5ca88f08123 0x135c1ad84568237) (w 0x1b54024411d898e 0x24dc446895b1352 0x4a62aa87ae8093 0x1e4c16982d70239)) (q (w 0x1b5432b86071046 0x29dc34e803b0732 0xec58480490252 0x2fc47840498c0e) (w 0x181c02488e310f2 0x2492024c03b0daa 0x1b540ba411d821a 0x474024811b025b))) (q (q (w 0x8fc1f1403b8076 0x227404f865705ba 0x22ac1d583a7104e 0x20b42308b390caa) (w 0x21cc0b788ab0d3a 0x12601d88951152 0x24dc36a8607017d 0x23bc12d888d12b6)) (q (w 0xa1c263411b8daa 0x300470c823d05ba 0x223c1cc869d06b6 0x4be36a88811046) (w 0xe4c16e82391541 0xd4404f8657072a 0x1c0c604893b109e 0x4b409783511352))))) (q (q (q (q (w 0xec04f80490236 0x12408e801d0cae 0x12637881048077 0x191c305411b8076) (w 0x254a08ec6d512a6 0x3044ad412d9f2a 0x1b5449b888d12a6 0x335c61e8954825f)) (q (w 0xec11a8607025e 0xee00e811b0daa 0xe7c36f847b01f9 0x38c00c40fd8afe) (w 0x3104452411b8076 0x29a097c89b0236 0x128c13280dd0b96 0x11c62080190676))) (q (q (w 0x6408d84a304ca 0x4ba01dc03b0676 0xee01d8925021a 0x22544788b711c31) (w 0x5d4457403b8076 0x187c62d8c5881bb 0x231434e8ad30fc2 0x224443a83031d8a)) (q (w 0x95c5248254821b 0x4342a084b71b5e 0x21d418188c30032 0x1124021410d9122) (w 0x21d402a810d04ca 0xec76288af116a 0x4040568042821b 0x21d402a869904ca)))) (q (q (q (w 0x64762810d087a 0xec45788b51186 0x164202ac01901c6 0xec45a8055191a) (w 0xd46508a488077 0x14141ff880b05e6 0x1d743fb40358796 0x256c1f88ad30fa6)) (q (w 0x156454888d0606 0x21ca056c5291811 0xd402a826500ea 0x15600c803b0332) (w 0x4363ee8df51861 0x43409d8a431319 0xcac618410d8a52 0x4343ae898d0237))) (q (q (w 0xec01a826500aa 0x22a202ac1990032 0x122086c8ef023a 0x8d4444411d80aa) (w 0x26341a88098825f 0x154086811d0076 0x20c36a812e8133 0x43404c82650092)) (q (w 0x2dc4618408380aa 0x994024808310f2 0x13b2024c0550132 0xcec2b186a10a76) (w 0x107c42e80a680ab 0x19e2041c33b0a66 0x21ca04cc33b0946 0x13444ad40a797b6)))))) (q (q (q (q (q (w 0x3024095410d92a6 0x4743238324823b 0x182a08ec10d0a52 0x26a097c35103e2) (w 0x474000812f0c8e 0x13b425480a7021a 0x99402380830132 0x64024833b0946)) (q (w 0x22fa024c01d0076 0xec01a809b846a 0x12476281990032 0x231456987e0806b) (w 0x43608d8874814f 0x21d4181875d014d 0x994086809b1122 0x224401d8ec5006a))) (q (q (w 0x28201ac049115e 0x22fc01dc8c50c8e 0x6445780350132 0x2c401ac0491122) (w 0x248432384da8093 0x66400c8a9b0cf2 0x12401a8013037a 0x66404384de8093)) (q (w 0x2dc71540878352 0x2dc3e740998b0a 0x29e2b386b68137 0x264053809b15d9) (w 0x2542b38087036a 0x12400c80350332 0x38ac29382348133 0x159c04381b90b0a)))) (q (q (q (w 0x66401a8049012a 0x1a442d1409b8032 0x159c0d480830136 0x66401a8049012a) (w 0x19c2024c0990032 0x100450982e9053e 0x2ac34e85f1093e 0x152c30f8cb1118a)) (q (w 0x22bc45a81990ec6 0x36401f8ca6812b 0x15140f381650322 0x10c019815101d2) (w 0x1d8c22880130352 0x2743788095116a 0xd402488c30332 0xcc021403f8032))) (q (q (w 0x13b4462849b0d9e 0xcc6ea40958ad2 0x224445a80950bd2 0x6401f8049013a) (w 0x22fa019c199006a 0xec457403f821e 0x159c04388bf1122 0xd4024809d0066)) (q (w 0x226a019c0190332 0x95c38e4035873e 0x1264a887228077 0x278204ac0330a79) (w 0x256019809501ae 0x2bec54d86d900d1 0xcc0cc8095006e 0x7e43c3884280d3))))) (q (q (q (q (w 0x21c34f873e8133 0x27671988f48137 0x23a053c59708c1 0x22fa047ccd706a2) (w 0x2ab405340ab90c2 0x4c13d8101011e 0x1a404a809b012e 0x22f2047c0190066)) (q (w 0x1b4404d808f0156 0x25403480330032 0x159c043809c811f 0x254047819900fe) (w 0x66019801900d2 0xe643288c091109 0x3e7439a8d4b003a 0x1f2a00ec01900be))) (q (q (w 0x3e72034c7ef0eba 0x7411d40878032 0x7600c801d1a9a 0xf62047c437186d) (w 0xd44064409594c6 0x5c477084a305fa 0x12204dc5b11daa 0x143c34c8927087a)) (q (w 0x40407b82650faa 0x256c4478351012a 0x16d4021809b1156 0xf5a00ec01d0032) (w 0x7402183d90dc2 0x74050816f1152 0x2dc2024c087003b 0x72043c35101aa)))) (q (q (q (w 0x386204ac0190e6a 0x7400c8d4b010e 0x18fa00ec049012a 0x7470140499a9a) (w 0x7600c801d1a9a 0x2584052865100d1 0x2a8a043c1b5035e 0x25600e8043037a)) (q (w 0x1fc29386e716c9 0x10c0cc80950de2 0x25600e81b9036a 0x6f404a80871ebd) (w 0x22ea00ec01d0032 0x7470140879da2 0x6600c801d1a9a 0x23c200ec63509f9))) (q (q (w 0x6204ac9270252 0xadc17c409b81ca 0x27614b8b431442 0xcec038c0711065) (w 0xd9436340a7804a 0xb641c040ab8616 0x226409c88aa8163 0x32649e8894816f)) (q (w 0x2c206ac35f0f81 0x11d422f40b1869a 0x7600e867281af 0x40a06cc2e90e9a) (w 0x300470c82bf068a 0x40e350854681d3 0x3afa086c5f504a5 0xf2c5ac87230832)))))))) (q (q (q (q (q (q (q (w 0xb9c2f784fd125a 0x43e251833b0a22 0x46e340885d0a89 0xb644f80d10059) (w 0x17c251833b0a79 0x11b43ea411d805a 0x1cfc7cb81f106ae 0x217406d81708253)) (q (w 0x12142d181ed10f6 0x15142a0843708fe 0x22c0948bdb0952 0x4041e080790332) (w 0x38a429b40db84ca 0x3b6419d80830253 0x9940218d5d01b6 0xb6016805f023a))) (q (q (w 0xb443c8c8f02e9 0xb607283c100f2 0x3d408080f104c9 0x96c03c40db80be) (w 0xdf41a140f18782 0x24051411d8562 0x87c6348cfd04a6 0xcec04184a3023a)) (q (w 0x38ca004c0790056 0xc8a051c4a30676 0x32426a80fd17ea 0x31042298795090a) (w 0xd40708b3f09ea 0x226c2bf80a304ca 0x22c004889d1152 0x171c07883c100f2)))) (q (q (q (w 0x36c2da805f005a 0x246ae80428013 0xe12004c12b01ca 0x88c20e845301ae) (w 0x13dc59f839f0552 0x1bfc27a84ad09d2 0x21e447783030202 0x287c32a88e3105e)) (q (w 0x21ca016c2650012 0x2401688950892 0x7cc436402d84ca 0xd413887c0806b) (w 0x195473088ef11c2 0x238432389208147 0x1dc40518a1e8193 0x4040bd84f48147))) (q (q (w 0xd43dd80d786ae 0x21cc44d8647114a 0xb405188a9112a 0x942016c2650012) (w 0x94c051c5f11a62 0x36e19d808318ca 0x199c1e080791bd6 0x3c6333800881c3)) (q (w 0x37fc1d08f41098d 0x10ec44a40fd867e 0x10f412b8dae825f 0x1f942b58dd11492) (w 0x1f0434c88f112de 0x21e418188ef01ee 0x3f43b784ae826b 0x1ca447880fd8606))))) (q (q (q (q (w 0x20bc47186ff0b8e 0x3c409a887911de 0x2449f80e1005a 0x2407388950782) (w 0xd4138844c826b 0x199c43c88ef11c2 0x24070802d026a 0x2252016c00901ce)) (q (w 0x2401680e181ce 0x4d65c58832805b 0x31f444a86ff1cdd 0x30fa09dc1990caa) (w 0x2403c8655005a 0x1a7407e413d8782 0x39c47040fd922e 0x52609e8009027f))) (q (q (w 0x52e00480e710f1 0x242446f864d01f9 0x40401e8e31106e 0xb400486ff0b8e) (w 0xe3c09d403d8296 0xc0c01e8265143e 0xb400481490296 0x32201ec00901c2)) (q (w 0x3446e840e18546 0xb409e803d027e 0x1f64092402d8012 0x32da01ec0b50a46) (w 0x2e7c69b842d05ee 0x1bb41cf40fd8c2a 0x1bec09b8a430d0a 0x23c42d288e101fa)))) (q (q (q (w 0x220a07ec8790606 0x2b4c3f280fd03da 0xda42f788550dfe 0xb407888f11bd6) (w 0x195444a88790606 0x3f61e0800900f2 0x40407b8a3f04c9 0x225443c83030276)) (q (w 0x2407e8a1f0caa 0x29c6f540fd805a 0x3f407883c100f2 0x9ea004c009005a) (w 0xb604b80131c62 0x3c650f86f10835 0x3f6472851d0e7d 0x4ee2d18b03094d))) (q (q (w 0x4f649f8015145d 0xfaa09fc4dd0a89 0x13a41a282a91eea 0x4fc09b8149955a) (w 0x289c30f812504a6 0x5140d882f70fca 0x9ec08081a911c2 0x195404b86d50026)) (q (w 0x3c4206813d00f2 0x6a40a4413f8012 0x1b54009827b0202 0x87c6894145812e) (w 0x18bc27486d3080a 0x9ec1fa89070962 0x2420680970026 0x31f40a24149827e)))))) (q (q (q (q (q (w 0x195409f814905ee 0x3c4206819900f2 0x225209fc3c10012 0xf0403c805f0caa) (w 0xf5a09fc13f00bf 0xd44778729018e 0x31e04b81a91106 0xc0c36a8e6d09d1)) (q (w 0x39c0638c7d143e 0x9ec04b8199081a 0x4fc07880090026 0x5448f405f80be) (w 0x31e21e8632802b 0x4c13d8129012d 0x10c1fd805f0012 0x17c015833b0106))) (q (q (w 0x3c633380e78b6a 0x94a051c33b0145 0x4a619d808318ca 0x4c09e80a70269) (w 0x39c078805f0012 0x36c06840098782 0x17c07880290782 0x3b446ae40098012)) (q (w 0x7fc0754029930e 0x241e085c080bf 0x187c5e882b281b7 0x58c66040e785ce) (w 0x472073cb2501ce 0xb7a075c2251f4a 0x3c61e080790012 0x39da09fc5f90579)))) (q (q (q (w 0x39a0a2c265008e 0x1a3c16482e701ee 0x26ec07a80090332 0x1b540a286d50d9e) (w 0x3ac4c340e78db6 0x2416486ff0332 0x3ae07880790daa 0x3c94526808b0239)) (q (w 0x47636d86ff1e0a 0x474075802904c9 0xf0403c80e70012 0x3c2014c0f10056) (w 0x2252014c0291546 0x5c450402b82ea 0x225200bc0290012 0xa4452889b1882))) (q (q (w 0x2284768889481cf 0x4c13d81010012 0xa444d80e710e6 0x95c10089ba81cf) (w 0x1e41128ee90562 0x3dc13287bb0782 0x2445081990202 0x39c00b86ff10e6)) (q (w 0xc18340e78052 0x1d1c3a7834304c6 0x9fc1a583550e3e 0x3ba46f283410562) (w 0x1bc41e08079044a 0x22740cc889501ce 0x21cc00488a1104e 0x5c1fd88a90dfe))))) (q (q (q (q (w 0x5c71986070052 0x1eec0b989ba802f 0x8946f28cb5034a 0x22a444a83c100f2) (w 0x21cc7a6804307f6 0xa600b80091142 0x5c02386f304c9 0x39dc2878c74808f)) (q (w 0x1bca023c017008e 0x5c06d80290daa 0x4ec5958ae481cf 0x5c0f981730a9a) (w 0x1b6c02380e704ca 0x3ae06d80290daa 0x3ac7a2847d16c9 0x36c00480e704ca))) (q (q (w 0xb245ba826481cf 0x24073888510f2 0xa436a86db008e 0xa606d89bb01b6) (w 0x992023c6f101e1 0x3d145b28c8f08fa 0x2401a86f304ca 0x11c0788029002e)) (q (w 0x14f400bc0f11376 0x241e080791b72 0x1c3954009802e 0x133a003c01b011a) (w 0x3e007815b0886 0x26c200bc0c90085 0xf0c385880902ea 0x1d7c40a401b8012)))) (q (q (q (w 0x1ab402140299012 0x91c00483c3006b 0x2600d80090786 0xa200dcad912d5) (w 0xa841184029848e 0x23615082f8808f 0x1e206dc2a10795 0xa844b240e78576)) (q (w 0x3c615a807881d7 0x215208ec2a11451 0xa8431c41458542 0x52e15086128293) (w 0x35da0a7c2a119a9 0x1aac03c41518542 0x5566fe807882a7 0x1e20acc2a11f5d))) (q (q (w 0x27c403c415b9772 0x5961508a1682c7 0x21c20b3cb1300f1 0xa8411941698542) (w 0x5be20c807882d7 0x57a0bbc2a112ad 0xa84128415f8542 0x4f6150813c82f3)) (q (w 0x1e2051c2a10145 0x4c13d407981b2 0x1ccc67985cc81b3 0x2400c802882f7) (w 0x3a1a0becbaf0053 0x24701417f9aa2 0x2445d80290846 0x89c4d980228307))))))) (q (q (q (q (q (q (w 0xeac14840238306 0x30241c0835b000a 0xa441388ab175e 0x35745eb818306a2) (w 0xdec60441878046 0x261c0c38baf044a 0x61e0c180290046 0x60c0c381091135)) (q (w 0x62618e8bae830f 0x62e01482df175d 0x26fc0c6c49b1091 0xd0417e80f51cce) (w 0x63e0a683511302 0x1b3c733818d1051 0xd040c782fd01ea 0x8940a681071302))) (q (q (w 0x261c4dd8ae10a4e 0x160c5d7818b0de2 0xd440e481d1039e 0x61c0d480290306) (w 0x247455181888307 0x5f20c1c0290306 0x60c7cb8945063a 0x16e680805a8307)) (q (w 0x2b20c3c0091ac5 0x8c4dd818703b2 0x8e01481830012 0x377a056c19502f9) (w 0x3d1425f41898012 0x36405689871d0e 0x1e92056c17d0046 0xafc16681810942)))) (q (q (q (w 0x2d940e08ae082fb 0x26ec0c381dd03b2 0xa401180ad0316 0x352c02140238306) (w 0x8e0118f970046 0xd3c2cf402981ca 0x6e00d8940815b 0x23ca0c0c59b19b1)) (q (w 0x100a0c1c02307f6 0x62e00981878b5a 0x300432c82d5005d 0x200c7ce809a805f) (w 0x2d43e0418d8012 0xfc4080897d031f 0x353450284fd01a6 0x240c680431ebe))) (q (q (w 0x147c632802307f6 0x12445941918306 0x2ec439a40498012 0x1240218a051ab2) (w 0x8c1fd818d0606 0xfec11340498322 0x2ebc024418d8046 0x19cc09b86688093)) (q (w 0x10f412b80f10706 0x4de1fb8a490c6a 0x1cd41cc83fb016a 0x246a680230306) (w 0x13f20c8c0291f3a 0x222c00e80f11492 0x35200ec50700f2 0x74069805312fa))))) (q (q (q (q (w 0x3d7c39a83990322 0x28147ce80091a9a 0x60c0248baf0052 0x210439a401d8046) (w 0x3e74502801d1ab2 0x240148f5f1a9a 0xfec16f8049175e 0x391c014401d8046)) (q (w 0x7d409f86748093 0xfec0c440798e9a 0x1d743e040d58046 0x1a603486510fca) (w 0x1a40ee8ad31409 0x2eac034413f8926 0x34c056813f1ab2 0x3e7418187350a1a))) (q (q (w 0x60c01180d50052 0x2d424940ad803a 0xe6409b83d9069e 0x1e3403440d58e6a) (w 0x2ec40a382fd06be 0x1cd41cc80d51ab2 0x2ebc0148d4d0d5a 0x7405683fb0012)) (q (w 0x1240c680230306 0x1fc0248bae8053 0xa40d480ad092a 0x240118183003a) (w 0x22fc62088ae803b 0x1940644023916a 0x1bac52f83d68053 0x2400e8033103a)))) (q (q (q (w 0x1a634d8d3e8093 0x240a024cbaf0091 0x103423040ad80ca 0x4de203890681ab) (w 0x28441a889ef11e1 0x35432a88ef0caa 0x5a2024c0490012 0xcec01380610532)) (q (w 0x13dc202814e81ab 0x8e0048022827f 0x8c1a8817f0085 0x1243ff8baf1cc2) (w 0x8e004801d0066 0x8c454812d1185 0x12401987ff175e 0xc52011c009003a))) (q (q (w 0x126c0a282130622 0x20c09484ed0be2 0xcc3ff8baf0676 0x2456b41298012) (w 0x4a405e412d8252 0x84c22c8310828f 0x179434d81450dd2 0x13841a88ea307ae)) (q (w 0x2ebc024801d0676 0x7402480330ffe 0x1a42d341458012 0x4a406a833b028a) (w 0x12401987ff175e 0x4241a88009003a 0x124011812d028e 0x8c0948e15003a)))))) (q (q (q (q (q (w 0x52a011c01d0092 0x126c02a8c79018e 0x344041812909da 0x1ffc5d780d50046) (w 0x7419d80090066 0x17943a840238092 0x4c09a4069843e 0x35600e80490046)) (q (w 0x31e40a5853f05d9 0x4a4276849b00aa 0x2ebc06a80d10106 0xcec01181a90026) (w 0x2401980490ffe 0xce0728023803a 0x22ca024c5f713cd 0x740048891080e))) (q (q (w 0x275c27e828e80ab 0x39c2f184050066 0x35ec3208151175e 0x3daa06ac01d0046) (w 0x7401180d509fa 0x5240ad820281ab 0x40c3508ca91522 0x319421e8cbf0dea)) (q (w 0x200a06ac01d01aa 0x50a072c0090136 0x276c4eb83f1016a 0x8c0048baf025e) (w 0x39e0198e610066 0x34dc216811f0949 0x27401c4109973e 0x25fc3ec860302c6)))) (q (q (q (w 0x13f42f781090c2a 0x10c51b8a10813b 0x139c05c85290816 0x94c6c48309016a) (w 0x129415f82f5104a 0xfec5cf8d37085a 0x354073809d0bde 0x2e6004801d0046)) (q (w 0x11c027800b099d 0x288404682b90af2 0x1a2427180390866 0x18544bf87d90c06) (w 0x17bc27e809d0172 0x74011800901ce 0x14540a1400b81aa 0x276c027c9d707e2))) (q (q (w 0x240198baf025e 0x398c187408d8046 0x4bc4eb830315a6 0x15ac5d78033045e) (w 0x236005808d024a 0xca04ecbaf01c9 0x23604680b99cc2 0x2f4414484fb049d)) (q (w 0x270c41280f102ca 0x2342f78a491a5e 0x2c1fb83fd087a 0x2e00e80230012) (w 0x97a046c12f016d 0x275c07c81410176 0x8b4064822f13b6 0x8c1fd80090066))))) (q (q (q (q (w 0x272046cbaf011a 0x2fc48b409d825e 0x276c6f140b79212 0x2fe00481168177) (w 0x60406481bd13ad 0x10a05fc009017e 0x234014c0bf0052 0x8c1fd801d0012)) (q (w 0x19241e9408d8016 0xfec00488d90086 0x192406740bf8046 0x10a06ac0090302) (w 0x2405f80d5015a 0x23401183fb003a 0x2c05e408d8016 0x22bc13a8132815b))) (q (q (w 0x201445a88c51166 0x5bc04a40bd8012 0x207c42387d5016a 0x2b4181801d011a) (w 0xfec0058033017a 0x39dc4be40958046 0xfc43e2851501a6 0x2fe406890711be)) (q (w 0x203a06ac55114e9 0x25405f80d51762 0x2c1fd8033017a 0xc0c011801d011a) (w 0x2d204acbaf015a 0x2ebc3b1845102de 0x740468009012a 0x195430540958046)))) (q (q (q (w 0xfec00488c511e2 0x4e2056c0950046 0xaa05ec8b31422 0x2b405e80e907f6) (w 0x2c011801d0012 0x1e52015c095011a 0x6140e880b50ba2 0x2a6a056c0091136)) (q (w 0x4dc021865500ca 0x3647b58055015a 0x23404a802b0026 0xfec00e80090016) (w 0x8bc021400b8046 0x10c5d7804e8057 0xfec082841b007e 0x2482027c0090046))) (q (q (w 0x19648c89270182 0x191c471882f005d 0xe641ec83470202 0xb7423d838c805f) (w 0x23ac60082091c7a 0xd340178843125e 0xe6408083d9068e 0xbc5d789d6805f)) (q (w 0x13c069827d0086 0xfc30380650056 0x8c1fd800b020a 0x8c1fd841b0012) (w 0x34c1c080548057 0x38441a2836f0a2a 0x12946968a4906e6 0xb8415f82ef0516))))))))) (q (q (q (q (q (q (q (q (w 0xa5c31b8c77085a 0x7401180090056 0xae0058211042e 0xfa017c6271295) (w 0xfe01183fb0012 0x11c414803903cd 0x3c0a68795020e 0x6141ae809d03a2)) (q (w 0x844004889b006e 0x2b0a007c0130352 0x6f45d7806f13ae 0xfc00784e50836) (w 0x2c01183fb0012 0x1e02007c01d0056 0x31dc21682ef196e 0x74011800f052e))) (q (q (w 0x24014400f8016 0xac00e802307f6 0x4c4708400f801e 0x71c696819706e6) (w 0xbbc14a8825039a 0xa5c63b8e3b085a 0x85c01581a9001e 0x7401180090016)) (q (w 0x3e1fd81048017 0x2c011850d030d 0x3e00780228053 0x10c1178bb113ad) (w 0x181c0078303016e 0xa401f802307f6 0x10ba007c00901b6 0x1fa4007802307f6)))) (q (q (q (w 0x3e011800b003a 0xcc116802d13ad 0x3c011800b0316 0x8c1fd841b175e) (w 0x74011800b0fd2 0x24097809a8017 0x23144ed80a0801f 0x32fc01d81028053)) (q (w 0x19640d6402b887a 0x126c08d854b1802 0xac1298167197a 0xcc064822f0732) (w 0xcec1fd808302aa 0x181c6d0800f0052 0x2400e800b0046 0x8b4420822e8057))) (q (q (w 0xa4015809b01c2 0x181c6d0800f0012 0x2ebc05c801d0016 0x3e01183fb0836) (w 0xa602480c71095 0xcec00780d10a1a 0x3e005801d0046 0x368401f81bd002d)) (q (w 0x8c00583fb0c0e 0x5e5d7800f003a 0x10f42b387730275 0x3445d7884b00fe) (w 0xcec0048153002e 0x8c005800f0352 0x8c1fd841b003a 0x3c0128070801f))))) (q (q (q (q (w 0x74011800b0676 0x1e7c007c53d0017 0x2c18240178016 0x2ebc503401d801e) (w 0x2c00780090032 0x66007800b1bd6 0x2f92011c55f10c5 0x7dc5de88530156)) (q (w 0x395a012c5ef052e 0xde41f88f6b0a2a 0x281c00b801d0032 0x2c49980091976) (w 0x1464012402b801e 0x354665802b021e 0x281c65d89bd1266 0x5c005800913c2))) (q (q (w 0x2ebc00c800f003a 0x19345d78a9a804b 0x2c0048025002a 0x3c0058deb001e) (w 0x2f3c78f85a2802b 0x145c67c83ff057e 0x278465d893313ea 0x3c00c85ef002a)) (q (w 0x240058017003a 0x26004809a8017 0x1dc2007cf9f0229 0x2c40080090016) (w 0x2c05488788013 0x223c2048092802b 0x54005812a802f 0x2e1ba80098012)))) (q (q (q (w 0x2200ac3bf0011 0x9a4004401985fe 0x961bb8008803b 0x22015c1610011) (w 0x2c131402d82ae 0xde5fe80088067 0x2201cc3c70011 0xe2c004403b8712)) (q (w 0x11e2fd8008807f 0x37e2027cbd90011 0x364400440558016 0x1c6791800880cb) (w 0x22041c00b0e41 0x1e8c004408d9cb2 0x25641a80088127 0x14c2026c04d0011))) (q (q (w 0x1dc004400b8016 0x26018800880ef 0xc621b854b00c9 0x19636583511189) (w 0x268a04dc2e7112d 0x206440a881d199e 0x2861d68a36813b 0x22ea054c9610fe9)) (q (w 0x2ae43a88af1d9a 0x2b648a86cd12b5 0x43ee80a1111d 0x1b2c46240a190ea) (w 0x1960328a66816f 0x2d3a05cc50d00a5 0x24c03f80fd0a42 0x37dc06940938352)))))) (q (q (q (q (q (w 0x12e025847e817b 0x23ba05fce5f006d 0x2fe05f8dd31bca 0x15614089df00a9) (w 0x2e14189df0015 0x30634e835107ad 0xda063c31d1029 0x1cc40e40c9863a)) (q (w 0x1043ae87c880e7 0x106364806700de 0x19e0218e47006d 0x3dc1a782a50e79) (w 0x14602884f881ab 0x8941a1867f1651 0x251c40f888f0202 0x19c364815d1e62))) (q (q (w 0x15474b40db806e 0x15616780b10f0e 0x2660fd80991055 0x2c601b8e6100ad) (w 0x10c36480151189 0x12a070c0371cc2 0x1ddc005863108aa 0xd1c14087371296)) (q (w 0x23e46a88e97055a 0x1b247b1893b11e2 0x40402181fd0f0a 0x34a025c3cd1cc2) (w 0x1ad4070804b00ae 0xdc73086070b8e 0x23c462087888097 0x11fc42d84b881cb)))) (q (q (q (w 0x39e168848f12ce 0x1ebc0b980d70fa9 0x3d9447880e501ce 0x34c02186c91ec6) (w 0x12c01b8e610162 0xdc730889f01b6 0x2c66d180428097 0x398402580d7903e)) (q (w 0x2312025c0db006e 0x28fa072ca110596 0xdc02b865501aa 0x10c364801e81cf) (w 0xf62f7803c803f 0x1f0401e8c2911bd 0x40400f865501aa 0x5407280e701a6))) (q (q (w 0x54072401f806e 0x1d47b2403d806e 0x7c02b80d30086 0x23c406088ee80af) (w 0x7c01e80570caa 0x7e02580db006e 0x36a01ec9c30169 0x7c404865501ae)) (q (w 0x368c0ba401f806e 0x106a025c81f1012 0xb2c47840578d92 0x1d601b801f0116) (w 0x1d4153873d031d 0x22bc02b85ef1386 0x23c461280db002a 0x15e00f80370116))))) (q (q (q (q (w 0x1d4153801504dd 0xdc00f808b00ae 0x7e06d80370096 0x7c3688939006d) (w 0x22f4533822a803f 0x12e08080430c9e 0xdc40c86490161 0x263202bc0db103e)) (q (w 0x2c441ec401f803e 0x1416082c70122 0x16ec10d892e800b 0x5cc3d740758b72) (w 0x5cc3d640918faa 0x24403740b18fa6 0xdc20d801f0d92 0x3840da81b9079a))) (q (q (w 0xdc730889f003e 0x35601e83788183 0x2844020c0410085 0x30400a801f006e) (w 0x3daa06bc01f012e 0x25a06ac5ef01aa 0xf3405286550082 0xdc060801f01ae)) (q (w 0x104364881e8083 0x15e02080568183 0x202432a80d500e5 0x1d8c22880370026) (w 0x31c020801f00ae 0x1ce06080370082 0x1d7440f80631039 0x1cc02b8113092a)))) (q (q (q (w 0x10400f81a9100a 0x56401b401f802a 0x15e20480508083 0x22ec3cb8a53117d) (w 0xe400f4063915e 0x18404a8110803f 0xcec09f40738676 0x306069801f006e)) (q (w 0x22ea039c02700e5 0x1ef440288750e2e 0x1ef464684bc818f 0x141c040d5916a) (w 0x1f3c497884312aa 0x35e6a8892111d6 0xa04190802f0509 0xab451b81f904ae))) (q (q (w 0x171c00f808b1bca 0x21e2017c037059e 0x2c7a06dc7c1069e 0x35406b80db005e) (w 0x34c3ff80371cc2 0x3dac228801f00e6 0x7c039833b0d6a 0x34c06b80d481c3)) (q (w 0x7c406e40d588a2 0x7c01b88751186 0x342f9866481af 0x23429b826b07f2) (w 0x354006c5cb0676 0xdc070832b0182 0x1cc02980d30ffe 0x17d415540d5803e))))))) (q (q (q (q (q (q (w 0x37602481791096 0x7c068833b0051 0x254c0f888888053 0xdc12d8381059e) (w 0xdc06b8085003e 0x20ca042c01f0ffe 0x34403f856700ee 0x6434640d7803e)) (q (w 0x199412985f309c2 0x2140468c650146 0x344014832b01ae 0xcec039805301aa) (w 0x31a00cc01f006e 0x114401b80191aa2 0x156a014c01f0012 0x152c7cf80bb005a))) (q (q (w 0x22d445787bd1f1a 0x1ce00f8009100a 0xdc6f28c41138d 0x7c0048037059e) (w 0xd3c40040a381b6 0x1cc05180d58f66 0xa622880190052 0x303c158827f00d9)) (q (w 0x31c1a98349044a 0x1ef44628ce91176 0x22dc45a8875115e 0x1b62288e471056) (w 0x1f2c4948005128d 0xe041a089c7044a 0x1ee4002888e80e7 0x314039888110fe)))) (q (q (q (w 0x1ec2039c08b0702 0x3934347802d160e 0x3dc3e387d50086 0x31d2016c0f5003e) (w 0xb444782c90272 0xb601b8073003e 0xafc16680790f25 0x391c0164079806e)) (q (w 0x36dc530402d806e 0xdc01687c110f2 0x20443fd8004805b 0x203c1c08037103e) (w 0x1601687b31012 0x144412b8a4904a5 0x1f2c72682250562 0x712016c037069e))) (q (q (w 0x96c016888f0592 0xdc0458c83003e 0x30c01f8a48805b 0x352051c2e70d1e) (w 0x320c06d8507005a 0x11447238029000a 0x1601b801900da 0xf64014c6e51645)) (q (w 0x1cc47088f10c16 0x2052016c0371c8e 0xdc0168801151a 0xd3c02b87ca805b) (w 0x3c5c4424073806e 0x36c06a80730f72 0x140698053005a 0x6401b845100da))))) (q (q (q (q (w 0x20c0018032800b 0x9fc39b83430e92 0xd241128c0f0562 0x22ec06383530042) (w 0x22dc43a87bd19d2 0x391c00f88051056 0x28e43ee4003806e 0x5f2016c88f0002)) (q (w 0x8945a2833303d6 0xf6401683411596 0xb66a886c30702 0xb24019c9cb10f9) (w 0xb40108dcf111e 0xd02016c01f006e 0xb443c8db70042 0x640028003006e))) (q (q (w 0x1bcc3fa40218c0e 0x2054112834100a6 0x391c00f80211002 0x8600c8005006e) (w 0xd3c03982290f85 0x222428b8078805b 0xdc01680a1059e 0xcc447402d9906)) (q (w 0x320c05c802c8067 0x64001802101b6 0x37ba001c0050c0e 0x1dcc195805b151a) (w 0x1fc04b823700a6 0x14001801301b2 0xe00f80370032 0x22f46f585891189)))) (q (q (q (w 0x6601b8003000b 0x5c40cd82fd108d 0x182a010c25b0aba 0xdc6f580210342) (w 0x15ba00cc0190006 0x64010c0371bd6 0x1992001c0390006 0x307c38283f70bee)) (q (w 0x6619d8047003a 0x1f7200ec3a51675 0x2224000888f19a2 0x11e0028036805b) (w 0x4e2029c1770fe9 0x221443e888f0ca6 0x1b60f883da80b7 0x2ba01ac01f0069))) (q (q (w 0x2054473891d0116 0xcc43c4073806e 0x15e02b80368067 0xa03cc1e1128d) (w 0x28628a8003802a 0xcec01b807d01ba 0x13c012407d803e 0xcec1738559004e)) (q (w 0x7c0714025803e 0x1f401281348173 0x13fc40c40c3803e 0x337449040c58202) (w 0x3ac45a89c719f6 0x3e00788ae818f 0x23c200dc0eb0035 0x3c62087e5160e)))))) (q (q (q (q (q (w 0x16ac1a38c94801f 0x24bc00d8ddd055e 0x22fc68b88431596 0x31401b401b9032) (w 0x174007881a818b 0x34c01b80c5018e 0x308202ec0c30142 0x223c44488790abe)) (q (w 0x200443a87dd10fe 0x12a4057405d80ba 0xdc67488af017a 0x3ac00f801a815f) (w 0x15ac03b401b806e 0x174062c0b500ef 0x3404028405d8006 0x40401b88af1176))) (q (q (w 0x2c0425484f280a3 0xc05a8a49007e 0x17401fc0a101a6 0x2a1c281405d8186) (w 0x26c38485a50216 0x24035804f00e6 0x174001801f05ce 0x1ce061803701d6)) (q (w 0x34d45b883511d21 0x3ac06380af059e 0x34c00d809d006e 0x174061860700e6) (w 0x1f6c4cb807a80e7 0x21fc1648879110a 0x30c00f803700e6 0x1ee4e88ddc80e7)))) (q (q (q (w 0x1c2408585090145 0x7c173806b009e 0x21c457404f8006 0x34d413083d680d7) (w 0x25141a88c091d46 0x2dd408081fd1c7a 0x21e0698101006e 0xf5c27b86e11ad5)) (q (w 0x21c5b888ef07b2 0x404033865700d6 0x174039804f01a6 0x27442b2406b8186) (w 0x34c01b810100d6 0x30c02e8073009e 0x10c02c860080d7 0x333c407881d103e))) (q (q (w 0x17401b8e4700d6 0x5c44240598186 0x34c02c887f10f2 0x7c01b8e47009e) (w 0x1cc02e80c30a5a 0x37c41408240802f 0x113c0fe8a37055a 0x404045848b1c7a)) (q (w 0x3a5a02cc347059e 0x34d402c88f10052 0x1440638067059e 0xdc73086070036) (w 0x302014c0d30d6a 0x36069801f001a 0x12465f810d02f1 0x132c05080370032))))) (q (q (q (q (w 0x5c00f833b0856 0x484245852e8033 0x12648b88f10116 0x96c08a86e5146d) (w 0x3b40334051859e 0x378c01b804900a2 0x7c004803701d6 0x14669081208093)) (q (w 0xdc00f80090092 0xa409340098152 0x3ac00b80a90012 0x32f2004c0370032) (w 0x7c19d8027012a 0xd1c04c80548033 0x3a941678d3500ea 0xdc0758d2118e2))) (q (q (w 0xa601b80eb108a 0x3b2024c0170175 0x106c0388405158e 0x9c00c8e61029e) (w 0x6600f833b006e 0x2cec01b8e5f0159 0x5c0048049006e 0x212024c0170246)) (q (w 0x1244448cd70202 0x2400b801901a6 0x2fa00cc01f0ffe 0x2b40644049859e) (w 0xa46f44055928a 0x17ac01b80eb024e 0x181c01b80090032 0x7c0534009802e)))) (q (q (q (w 0xa67238de28033 0x19c4f58b7501d9 0x6405080d30202 0x6402d80170012) (w 0x14c01b80170012 0x14e00b801f006e 0xbf42f98ccd0ea1 0x140413580df0022)) (q (w 0x25407a814f0e12 0x23401b8061004e 0x22008c01f0676 0x34c0808053001a) (w 0xcc02980090022 0xa006c017006e 0x179438940118d32 0x7c00886350ce2))) (q (q (w 0x14243a689eb05ea 0xd440668ef70006 0x2992013c03718e2 0x342400880370c6a) (w 0x3bdc284874d004e 0x31c407680cd0116 0x391c02a83510006 0xdc7238845006e)) (q (w 0x21f4717888e8023 0x27ac76880ec804f 0x34c08080671a42 0x391c01480270022) (w 0x340048017006e 0x350401a400980a6 0x342004c0170012 0xa006c01f00fa)))))))) (q (q (q (q (q (q (w 0x5e00480118a42 0x6e01b80490035 0x2b3c0b580690cbd 0x22fc00f80370f2e) (w 0x2844457800302e6 0x2e401b8ce9006e 0xbc66b40278012 0x404042835116e2)) (q (w 0xb401b8e61002e 0x9406980b9004e 0x752012c009006e 0x22ec112800302e6) (w 0x20a013c03710ea 0x1e141a582c30196 0x4046ee8c0f0686 0x5cc06980bd0f2e))) (q (q (w 0x22bc6748027009e 0x20ac0048003003e 0x194c00b88c3116e 0x21d401288bb044a) (w 0x143c0014027806e 0xabc16680b08053 0x309447b82251616 0x46400d875d02e6)) (q (w 0x6e01b8e470006 0xeb40b986c10f25 0x6c44780010fba 0xa40698003006e) (w 0x243038025004e 0x3446f44001802e 0x6e004801f0002 0x19c6388b0b0159)))) (q (q (q (w 0x34401b802901a6 0x5c004801f0002 0x401b80330036 0xeb43ae87d68003) (w 0x20245298a371032 0xdc3c782cd0006 0x207c01480d301f6 0x205440280090006)) (q (w 0x6000801f0ffe 0xe1c03e8c810241 0x2600c8001006e 0x24009801f0269) (w 0x2ac06c40098002 0x142004c0090002 0x6f401b838700fa 0x4d400c80010012))) (q (q (w 0x5e000801f0026 0xdc3298cfb055d 0x240de89c7059e 0xdc00080170166) (w 0x34843af80a48033 0x6f400c80cf007e 0x400b80b30012 0x6f400b89c700f6)) (q (w 0x36404b80370012 0x31400140098002 0x5e000801f00fe 0x2db404480ff00bd) (w 0x6600f803700ae 0xd1c1e8800b0981 0x3fc003400b869a 0x11400c800b0682))))) (q (q (q (q (w 0x36416787871cb6 0xf2003c037044a 0xc01b8e710bca 0x202400f87ff102a) (w 0x350447d80071032 0x1d8c04f8607002e 0x403780d9012e 0x205440288110ff6)) (q (w 0x1e00f80090ffe 0x1a6c25485a5066d 0xdc1eb84f316da 0x2a6c4c082fd003e) (w 0x1ffc40a8225100a 0x333c01b8097003e 0x406c80070dc6 0x37c450a40078012))) (q (q (w 0x26ac03184850ada 0x343b986d70b0a 0x1d7406c81a9006e 0x403f8003000e) (w 0x1dc2594009803e 0x403f8003000e 0x5ec0e9400b803e 0x230c2b082250bce)) (q (w 0x7c01b88bf1176 0x10a006c0030232 0x34401b815f13d6 0x1c001875d0016) (w 0x5e000801f00fe 0x36404580ef1cb5 0x1b9c2c24019844a 0x57c00680170032)))) (q (q (q (w 0x2400580d1006e 0x1c2c780030eba 0x7c03f816d012e 0x2682005c6070002) (w 0x2c3ff8815044a 0x25c003875d0012 0xdc000801300fe 0x14000c003003e)) (q (w 0x3c74f4005806e 0x1e01b811d0086 0x1c004c01d1241 0xec1f94007806e) (w 0x2e00f800306fe 0x90c3f88a0f0045 0x5c401b860b0c9e 0x5c420b80410016))) (q (q (w 0xdc00380410016 0x45401885b6800f 0xdc74f81a10116 0x2401b811d0c16) (w 0x182a003c007006e 0x10400581711bd6 0x682003c037000e 0x34c03380791d9a)) (q (w 0x400280070142 0x15740ba8878800b 0x401b8005000f 0x28b475c857c800b) (w 0x28406981ab0c9e 0x160028001006e 0x401b8db90355 0x400280208013)))))) (q (q (q (q (w 0xf6c72f8e9e800b 0x10140478d7e8017 0xd0c10f85e10bba 0x684015868b05fa) (w 0x3cc07a810b186a 0x5c400f8003006e 0x1941ed400d809a 0x340698ba5001f)) (q (w 0x2412006c17105fa 0x1400680370002 0x401b80070002 0x36044828036800f) (w 0x29e2003c001000e 0x182c0808171001e 0x3601b8db9008e 0x221c44780811109))) (q (q (w 0x7c04d80d3001a 0x1400380010b62 0x140038008800b 0x1e0008020800b) (w 0x454f4005800a 0xdc09e8845000a 0x4f42b780050002 0x160028001006e)) (q (w 0x283a004c0b71179 0x1b0c3ae80910d96 0x4400783d90016 0x140018119006e) (w 0x4004855d1b02 0x12004c0011dca 0x12c443400b8022 0xa406980430c9e)))) (q (q (q (w 0x240028001006e 0x10a003c0070016 0x1d7408e809306e2 0xdc002800300fe) (w 0x2600f80070002 0x10c00f800f00d9 0x1fc3ae811d012e 0x14001801f000e)) (q (w 0x4040048001006e 0x26003809701b2 0x5c403c82fd1619 0x25c0808001006e) (w 0x10c004800701b2 0x7c03f875d023a 0x1c00080050006 0x1d7408e856f006e))) (q (w 0x7c01b800700fe 0xe400280010006 0x2a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h91 h95 h97 h103 h108 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u131 := (R Z3343 u209 209)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3964 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1742 98),Z2696⟩,⟨⟨Z309,(R Z4042 u91 91),Z309,Z309⟩,(R u18 Z1081 18),(R Z1983 u167 167),Z2932⟩,⟨⟨Z531,Z4121,Z531,Z531⟩,Z1247,Z2211,(R u63 Z3239 63)⟩,⟨Z706,(R (R Z1470 u31 31) u157 157),(R u63 Z2392 63),Z3849⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3982,(R Z113 u131 131),(R Z113 u131 131)⟩,Z922,(R u34 Z1811 34),(R Z2749 u119 119)⟩,⟨⟨Z366,Z4059,Z366,Z366⟩,Z1129,Z2057,Z2978⟩,⟨⟨Z593,Z4137,Z593,Z593⟩,(R u18 Z1299 18),(R u108 Z2268 108),Z3324⟩,⟨(R u95 Z762 95),Z1509,(R u108 Z2479 108),Z3909⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4008,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z985 18),Z1888,(R Z2805 u126 126)⟩,⟨⟨Z403,Z4076,Z403,Z403⟩,Z1184,Z2100,Z3112⟩,⟨⟨Z630,Z4154,Z630,Z630⟩,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2323 u111 111) u125 125),Z3498⟩,⟨Z789,(R u127 (R u95 Z1588 95) 127),(R u98 (R u82 Z2583 82) 98),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4025,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1046,(R u98 Z1938 98),(R Z2881 u184 184)⟩,⟨⟨Z455,(R Z4105 u103 103),Z455,Z455⟩,Z1212,(R u98 Z2151 98),Z3184⟩,⟨Z664,Z1432,Z2348,Z3641⟩,⟨Z813,(R u95 Z1634 95),(R (R Z2645 u119 119) u123 123),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3969 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R Z900 u2 2) 18),Z1763,Z2704⟩,⟨⟨Z319,(R Z4046 u91 91),Z319,Z319⟩,(R u18 Z1094 18),Z2016,(R (R Z2938 u59 59) u185 185)⟩,⟨⟨Z545,Z4125,Z545,Z545⟩,Z1267,(R u108 Z2253 108),(R u63 Z3266 63)⟩,⟨Z716,(R u95 Z1485 95),(R u63 Z2399 63),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,Z941,(R u98 Z1828 98),Z2755⟩,⟨⟨Z382,Z4063,Z382,Z382⟩,Z1142,Z2064,Z2994⟩,⟨⟨(R u108 Z600 108),Z4141,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u82 Z1319 82),(R u108 Z2273 108),Z3375⟩,⟨Z777,Z1514,Z2511,Z3914⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4012,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1000 82),(R (R Z1901 u97 97) u103 103),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z421 1),Z4081,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1188,Z2109,(R u63 Z3125 63)⟩,⟨⟨Z645,Z4158,Z645,Z645⟩,Z1397,(R (R Z2328 u111 111) u125 125),Z3521⟩,⟨Z793,(R u127 (R u95 Z1599 95) 127),Z2604,Z3933⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4029,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1058,(R u98 Z1948 98),Z2898⟩,⟨⟨Z486,(R Z4109 u103 103),Z486,Z486⟩,Z1218,(R u98 Z2160 98),Z3192⟩,⟨Z669,Z1438,Z2362,Z3697⟩,⟨Z817,(R u95 Z1640 95),Z2670,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3973,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),Z1782,(R Z2724 u181 181)⟩,⟨⟨Z329,Z4050,Z329,Z329⟩,(R u82 Z1109 82),Z2031,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z559 u91 91),Z4129,(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1282 u91 91),(R u108 Z2257 108),(R u63 Z3270 63)⟩,⟨Z720,Z1500,(R (R Z2456 u44 44) u176 176),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3994 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z964 u91 91),(R u108 (R u98 Z1839 98) 108),Z2778⟩,⟨⟨Z389,Z4068,Z389,Z389⟩,(R (R Z1155 u31 31) u151 151),Z2076,(R Z3016 u126 126)⟩,⟨⟨(R u108 Z607 108),Z4146,(R u108 Z607 108),(R u108 Z607 108)⟩,(R u82 Z1329 82),Z2293,Z3418⟩,⟨Z781,Z1529,(R Z2537 u97 97),Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4016 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1011 82),(R u34 Z1911 34),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z440 65),Z4091,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1192,(R Z2115 u97 97),(R u63 Z3135 63)⟩,⟨⟨Z651,Z4162,Z651,Z651⟩,Z1401,Z2332,Z3559⟩,⟨Z797,Z1618,(R (R Z2620 u59 59) u179 179),Z3937⟩⟩,⟨⟨⟨Z282,(R Z4033 u126 126),Z282,Z282⟩,Z1065,Z1959,(R Z2908 u119 119)⟩,⟨⟨(R Z509 u66 66),(R (R Z4113 u103 103) u126 126),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1225,Z2183,(R Z3199 u190 190)⟩,⟨(R Z693 u142 142),(R Z1442 u91 91),(R Z2376 u126 126),Z3794⟩,⟨Z821,(R u34 (R u1 Z1668 1) 34),Z2679,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3977,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z912 82),(R (R Z1795 u97 97) u103 103),Z2736⟩,⟨⟨Z343,Z4055,Z343,Z343⟩,(R u82 Z1119 82),Z2053,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z565,Z4133,Z565,Z565⟩,Z1288,(R u108 Z2262 108),(R u63 Z3274 63)⟩,⟨Z724,Z1504,(R (R Z2460 u44 44) u176 176),Z3904⟩⟩,⟨⟨⟨Z146,Z3998,Z146,Z146⟩,(R u18 Z971 18),Z1866,Z2789⟩,⟨⟨Z399,Z4072,Z399,Z399⟩,Z1161,Z2093,(R (R Z3093 u59 59) u188 188)⟩,⟨⟨Z620,Z4150,Z620,Z620⟩,Z1337,(R Z2302 u173 173),Z3491⟩,⟨Z785,Z1540,(R u34 (R u18 Z2557 18) 34),(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4020,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1025,(R u34 Z1922 34),Z2863⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1200,(R u34 Z2134 34),(R u63 Z3139 63)⟩,⟨⟨Z657,(R Z4166 u126 126),Z657,Z657⟩,Z1406,Z2342,Z3633⟩,⟨Z807,(R (R Z1629 u31 31) u160 160),Z2636,Z3942⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4038 u91 91) u103 103),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1072,(R Z1979 u167 167),Z2912⟩,⟨⟨Z519,Z4117,Z519,Z519⟩,Z1229,(R (R Z2196 u59 59) u171 171),(R u63 Z3232 63)⟩,⟨Z701,Z1453,(R Z2381 u126 126),Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),Z2690,(R Z3960 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3965,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697⟩,⟨⟨Z310,(R Z4043 u91 91),Z310,Z310⟩,(R u18 Z1083 18),(R Z1984 u167 167),(R (R Z2933 u59 59) u185 185)⟩,⟨⟨Z539,Z4122,Z539,Z539⟩,Z1248,(R (R Z2222 u111 111) u123 123),(R u63 Z3244 63)⟩,⟨Z707,(R (R Z1471 u31 31) u157 157),(R u63 Z2394 63),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3983 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,Z934,(R u34 Z1815 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z372,Z4060,Z372,Z372⟩,Z1130,(R Z2058 u103 103),Z2989⟩,⟨⟨Z594,Z4138,Z594,Z594⟩,(R u18 Z1303 18),(R u108 Z2269 108),Z3325⟩,⟨(R u95 Z764 95),Z1510,(R (R Z2485 u111 111) u128 128),Z3911⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4009,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z997 82),Z1898,(R u63 Z2808 63)⟩,⟨⟨Z404,Z4077,Z404,Z404⟩,Z1185,Z2102,(R u108 Z3113 108)⟩,⟨⟨Z632,Z4155,Z632,Z632⟩,(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2324 u111 111),Z3500⟩,⟨Z790,(R u127 (R u95 Z1589 95) 127),(R u98 (R u82 Z2586 82) 98),Z3929⟩⟩,⟨⟨⟨Z244,Z4026,Z244,Z244⟩,Z1048,(R u98 Z1942 98),(R Z2883 u184 184)⟩,⟨⟨Z460,(R Z4106 u103 103),Z460,Z460⟩,Z1215,(R u108 (R u98 Z2154 98) 108),Z3186⟩,⟨Z665,Z1433,Z2356,Z3661⟩,⟨Z814,(R u95 Z1635 95),(R (R Z2646 u119 119) u123 123),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z901 82),Z1764,Z2710⟩,⟨⟨Z320,(R Z4047 u91 91),Z320,Z320⟩,(R u82 Z1103 82),Z2019,Z2947⟩,⟨⟨Z547,Z4126,Z547,Z547⟩,Z1268,(R u108 Z2254 108),(R u63 Z3267 63)⟩,⟨Z717,(R u95 Z1487 95),(R u63 Z2401 63),Z3895⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3987,(R u65 Z125 65),(R u65 Z125 65)⟩,Z950,(R u98 Z1829 98),Z2767⟩,⟨⟨Z383,(R Z4064 u126 126),Z383,Z383⟩,(R (R Z1151 u31 31) u151 151),Z2065,Z2995⟩,⟨⟨(R u108 Z601 108),Z4142,(R u108 Z601 108),(R u108 Z601 108)⟩,(R u82 Z1322 82),(R u108 Z2275 108),Z3384⟩,⟨Z778,Z1515,Z2512,Z3915⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4013,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1007 82),(R (R Z1904 u97 97) u103 103),(R u63 Z2817 63)⟩,⟨⟨(R u1 Z426 1),Z4083,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1189,(R Z2111 u97 97),(R u63 Z3126 63)⟩,⟨⟨Z646,Z4159,Z646,Z646⟩,Z1398,Z2329,Z3546⟩,⟨Z794,(R u95 (R Z1600 u91 91) 95),(R (R Z2615 u59 59) u179 179),Z3934⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4030,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1059,(R u98 Z1949 98),Z2904⟩,⟨⟨Z492,(R Z4110 u103 103),Z492,Z492⟩,Z1222,(R u98 Z2161 98),Z3193⟩,⟨Z670,Z1439,Z2364,Z3756⟩,⟨Z818,(R Z1658 u128 128),Z2671,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z907 82),Z1792,(R Z2726 u181 181)⟩,⟨⟨Z331,Z4051,Z331,Z331⟩,(R u82 Z1113 82),Z2032,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z561 u91 91),Z4130,(R Z561 u91 91),(R Z561 u91 91)⟩,(R Z1283 u91 91),(R u108 Z2258 108),(R u63 Z3271 63)⟩,⟨Z721,Z1501,(R (R Z2457 u44 44) u176 176),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3995,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z965 u91 91),(R u108 (R u98 Z1840 98) 108),Z2779⟩,⟨⟨Z391,Z4069,Z391,Z391⟩,Z1156,Z2077,(R Z3017 u126 126)⟩,⟨⟨(R u108 Z611 108),Z4147,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u82 Z1331 82),(R Z2297 u173 173),Z3469⟩,⟨Z782,Z1532,(R Z2538 u97 97),Z3919⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4017 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1012 82),(R u34 Z1916 34),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z441 65),Z4093,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1196,Z2117,(R u63 Z3136 63)⟩,⟨⟨Z652,Z4163,Z652,Z652⟩,Z1402,Z2333,Z3560⟩,⟨Z803,Z1620,Z2623,Z3938⟩⟩,⟨⟨⟨Z287,(R Z4034 u91 91),Z287,Z287⟩,Z1069,Z1961,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4114,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1226,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3200 u190 190)⟩,⟨(R Z694 u142 142),(R Z1444 u91 91),(R Z2378 u126 126),Z3799⟩,⟨Z822,(R u34 (R u1 Z1669 1) 34),Z2680,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3978,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z914 82),Z1799,Z2745⟩,⟨⟨(R Z350 u103 103),Z4056,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u82 Z1120 82),Z2054,Z2965⟩,⟨⟨(R (R Z587 u44 44) u140 140),Z4134,(R (R Z587 u44 44) u140 140),(R (R Z587 u44 44) u140 140)⟩,(R u18 Z1290 18),(R u108 Z2265 108),Z3317⟩,⟨Z726,Z1506,(R u108 Z2472 108),(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z172,Z4000,Z172,Z172⟩,(R u18 Z972 18),Z1877,Z2795⟩,⟨⟨Z400,Z4073,Z400,Z400⟩,(R u95 Z1166 95),Z2094,(R (R (R Z3094 u44 44) u59 59) u188 188)⟩,⟨⟨Z621,(R Z4151 u126 126),Z621,Z621⟩,Z1349,Z2307,Z3493⟩,⟨Z786,(R Z1548 u126 126),(R u34 (R u18 Z2560 18) 34),Z3924⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4022 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1037,(R u98 Z1932 98),Z2869⟩,⟨⟨(R u65 Z449 65),(R Z4101 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1202,(R u34 Z2137 34),(R u63 Z3140 63)⟩,⟨⟨Z659,(R Z4167 u126 126),Z659,Z659⟩,Z1407,Z2343,Z3635⟩,⟨Z808,(R (R Z1630 u31 31) u160 160),(R (R Z2641 u119 119) u123 123),Z3943⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4039 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1074,(R Z1980 u167 167),Z2919⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1230,(R u108 Z2198 108),(R u63 Z3234 63)⟩,⟨Z702,Z1454,(R u63 Z2385 63),Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),Z2691,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3966,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 (R u65 Z864 65) 82),Z1746,Z2699⟩,⟨⟨Z314,(R Z4044 u91 91),Z314,Z314⟩,(R u18 Z1087 18),Z2011,(R (R Z2934 u59 59) u185 185)⟩,⟨⟨Z542,(R Z4123 u126 126),Z542,Z542⟩,Z1259,(R u108 Z2250 108),(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191)⟩,⟨Z711,(R (R Z1473 u31 31) u157 157),(R u63 Z2396 63),Z3865⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3984 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,Z935,(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R Z377 u136 136),Z4061,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1136,(R Z2059 u103 103),Z2990⟩,⟨⟨(R u108 Z595 108),Z4139,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u18 Z1306 18),(R u108 Z2270 108),Z3327⟩,⟨(R u95 Z767 95),Z1512,Z2488,Z3912⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4010,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z998 82),(R (R Z1899 u97 97) u103 103),(R u63 Z2811 63)⟩,⟨⟨Z405,(R Z4078 u126 126),Z405,Z405⟩,Z1186,Z2103,(R u108 Z3117 108)⟩,⟨⟨Z633,Z4156,Z633,Z633⟩,Z1394,(R (R Z2325 u111 111) u125 125),Z3506⟩,⟨Z791,(R u127 (R u95 Z1594 95) 127),(R u98 (R u82 Z2587 82) 98),Z3930⟩⟩,⟨⟨⟨Z247,Z4027,Z247,Z247⟩,Z1053,(R u98 Z1943 98),(R Z2884 u184 184)⟩,⟨⟨Z472,(R Z4107 u103 103),Z472,Z472⟩,Z1216,(R u108 (R u98 Z2157 98) 108),Z3187⟩,⟨Z667,Z1436,Z2357,Z3670⟩,⟨Z815,(R u95 Z1637 95),Z2647,(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3971,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z902 82),Z1780,(R Z2721 u181 181)⟩,⟨⟨Z322,(R Z4048 u91 91),Z322,Z322⟩,(R u82 Z1107 82),Z2020,Z2948⟩,⟨⟨Z551,Z4127,Z551,Z551⟩,Z1271,(R u108 Z2255 108),(R u63 Z3268 63)⟩,⟨Z718,Z1490,(R u63 Z2402 63),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3988,(R u65 Z126 65),(R u65 Z126 65)⟩,Z953,(R u108 (R u98 Z1836 98) 108),Z2768⟩,⟨⟨Z385,Z4065,Z385,Z385⟩,(R (R Z1153 u31 31) u151 151),Z2067,Z3001⟩,⟨⟨Z605,Z4144,Z605,Z605⟩,(R u82 Z1323 82),Z2276,Z3412⟩,⟨Z779,Z1516,Z2513,Z3916⟩⟩,⟨⟨⟨(R Z218 u133 133),Z4014,(R Z218 u133 133),(R Z218 u133 133)⟩,(R u82 Z1008 82),Z1905,(R u63 Z2820 63)⟩,⟨⟨(R u65 Z434 65),Z4085,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,(R Z2112 u97 97),(R u63 Z3127 63)⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,Z1399,Z2330,Z3547⟩,⟨Z795,Z1606,(R (R Z2616 u59 59) u179 179),Z3935⟩⟩,⟨⟨⟨Z275,Z4031,Z275,Z275⟩,Z1063,(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z497,(R Z4111 u103 103),Z497,Z497⟩,Z1223,(R u98 Z2163 98),Z3196⟩,⟨Z671,Z1440,Z2368,Z3765⟩,⟨Z819,(R u34 (R u1 Z1663 1) 34),Z2673,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3975,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z909 82),(R (R Z1793 u97 97) u103 103),Z2732⟩,⟨⟨Z332,(R Z4053 u103 103),Z332,Z332⟩,(R u82 Z1114 82),Z2051,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z563 u91 91),Z4131,(R Z563 u91 91),(R Z563 u91 91)⟩,(R Z1285 u91 91),(R u108 Z2259 108),(R u63 Z3272 63)⟩,⟨Z722,Z1502,(R (R Z2458 u44 44) u176 176),Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z969 u91 91),(R u98 Z1841 98),Z2782⟩,⟨⟨Z393,Z4070,Z393,Z393⟩,(R u95 Z1157 95),Z2089,Z3071⟩,⟨⟨Z612,Z4148,Z612,Z612⟩,(R u82 Z1332 82),(R Z2299 u173 173),Z3488⟩,⟨Z783,Z1534,(R Z2539 u97 97),Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4018,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1021,(R u34 Z1917 34),(R u63 Z2826 63)⟩,⟨⟨(R u65 Z443 65),Z4095,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1197,(R u34 Z2122 34),(R u63 Z3137 63)⟩,⟨⟨Z653,(R Z4164 u126 126),Z653,Z653⟩,Z1403,Z2339,Z3613⟩,⟨Z804,Z1623,Z2624,(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z288,(R Z4035 u91 91),Z288,Z288⟩,Z1070,Z1964,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,Z1227,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3201 u190 190)⟩,⟨(R Z695 u142 142),Z1447,(R Z2379 u126 126),Z3800⟩,⟨Z823,(R u34 (R Z1729 u2 2) 34),Z2681,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3979,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1800 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R Z351 u103 103),Z4057,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u82 Z1121 82),Z2055,Z2966⟩,⟨⟨(R (R Z588 u44 44) u140 140),Z4135,(R (R Z588 u44 44) u140 140),(R (R Z588 u44 44) u140 140)⟩,(R u18 Z1293 18),(R u108 Z2266 108),Z3318⟩,⟨(R u95 Z753 95),Z1507,(R u108 Z2474 108),Z3907⟩⟩,⟨⟨⟨Z184,Z4004,Z184,Z184⟩,(R u18 Z981 18),Z1886,(R Z2801 u126 126)⟩,⟨⟨Z401,Z4074,Z401,Z401⟩,(R Z1178 u119 119),Z2096,(R (R (R Z3096 u44 44) u59 59) u188 188)⟩,⟨⟨Z622,(R Z4152 u126 126),Z622,Z622⟩,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2309,Z3495⟩,⟨Z787,(R Z1551 u126 126),(R u34 (R u18 Z2561 18) 34),Z3925⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4023,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1038,(R u98 Z1936 98),Z2874⟩,⟨⟨(R u65 Z450 65),(R Z4103 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1205,(R u108 (R u98 Z2145 98) 108),Z3149⟩,⟨Z660,Z1412,Z2344,Z3637⟩,⟨Z810,(R (R Z1631 u31 31) u160 160),(R (R Z2642 u119 119) u123 123),(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z300,(R Z4040 u91 91),Z300,Z300⟩,Z1076,(R Z1981 u167 167),Z2922⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,Z1235,(R u108 Z2200 108),(R u63 Z3235 63)⟩,⟨Z703,Z1465,(R u63 Z2388 63),Z3847⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),Z2692,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3967,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z866 65) 82),Z1751,Z2700⟩,⟨⟨Z317,(R Z4045 u91 91),Z317,Z317⟩,(R u18 Z1089 18),Z2013,(R (R Z2935 u59 59) u185 185)⟩,⟨⟨Z543,Z4124,Z543,Z543⟩,Z1260,(R u108 Z2252 108),(R u63 Z3265 63)⟩,⟨Z714,(R u95 Z1484 95),(R u63 Z2398 63),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3985,(R u65 Z117 65),(R u65 Z117 65)⟩,Z940,(R u108 (R u98 Z1827 98) 108),Z2753⟩,⟨⟨Z380,Z4062,Z380,Z380⟩,Z1139,(R Z2060 u103 103),Z2991⟩,⟨⟨Z599,(R Z4140 u126 126),Z599,Z599⟩,(R u82 Z1316 82),(R u108 Z2271 108),Z3328⟩,⟨(R Z772 u111 111),Z1513,Z2499,Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4011,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z999 82),(R (R Z1900 u97 97) u103 103),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z414 1),(R Z4079 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1187,Z2106,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z634,(R Z4157 u126 126),Z634,Z634⟩,Z1395,(R (R Z2326 u111 111) u125 125),Z3517⟩,⟨Z792,(R u127 (R u95 Z1595 95) 127),Z2594,Z3931⟩⟩,⟨⟨⟨Z249,Z4028,Z249,Z249⟩,Z1057,(R u98 Z1944 98),Z2897⟩,⟨⟨(R Z484 u2 2),(R Z4108 u103 103),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1217,(R u108 (R u98 Z2158 98) 108),Z3190⟩,⟨Z668,Z1437,Z2359,Z3690⟩,⟨Z816,(R u95 Z1638 95),Z2652,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3972,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),Z1781,(R Z2722 u181 181)⟩,⟨⟨Z328,(R (R Z4049 u91 91) u126 126),Z328,Z328⟩,(R u82 Z1108 82),Z2021,Z2958⟩,⟨⟨Z556,Z4128,Z556,Z556⟩,Z1280,(R u108 Z2256 108),(R u63 Z3269 63)⟩,⟨Z719,(R Z1498 u125 125),Z2435,Z3897⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3993 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,Z962,(R u98 Z1837 98),Z2776⟩,⟨⟨Z386,(R Z4067 u103 103),Z386,Z386⟩,(R (R Z1154 u31 31) u151 151),Z2070,(R Z3012 u126 126)⟩,⟨⟨(R u108 Z606 108),Z4145,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u82 Z1325 82),Z2284,Z3417⟩,⟨Z780,Z1528,Z2525,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4015 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1009 82),(R u34 Z1910 34),(R u63 Z2821 63)⟩,⟨⟨(R u65 Z437 65),Z4087,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,(R Z2114 u97 97),(R u63 Z3128 63)⟩,⟨⟨Z650,(R Z4161 u126 126),Z650,Z650⟩,Z1400,Z2331,Z3553⟩,⟨Z796,Z1617,(R (R Z2619 u59 59) u179 179),Z3936⟩⟩,⟨⟨⟨Z281,Z4032,Z281,Z281⟩,Z1064,Z1955,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z498,(R Z4112 u103 103),Z498,Z498⟩,Z1224,Z2170,(R Z3198 u190 190)⟩,⟨(R Z692 u142 142),(R Z1441 u91 91),Z2370,Z3774⟩,⟨Z820,(R u34 (R u1 Z1666 1) 34),Z2678,Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z3976,Z88,Z88⟩,(R u82 Z910 82),(R (R Z1794 u97 97) u103 103),Z2733⟩,⟨⟨Z334,Z4054,Z334,Z334⟩,(R u82 Z1115 82),Z2052,(R Z2963 u125 125)⟩,⟨⟨(R Z564 u91 91),(R Z4132 u126 126),(R Z564 u91 91),(R Z564 u91 91)⟩,(R Z1287 u91 91),(R u108 Z2261 108),(R u63 Z3273 63)⟩,⟨Z723,Z1503,(R Z2459 u176 176),Z3903⟩⟩,⟨⟨⟨Z139,Z3997,Z139,Z139⟩,Z970,Z1852,Z2783⟩,⟨⟨Z395,Z4071,Z395,Z395⟩,(R u95 Z1160 95),Z2091,(R (R (R Z3092 u44 44) u59 59) u188 188)⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,(R u82 Z1334 82),(R Z2300 u173 173),Z3489⟩,⟨Z784,Z1538,(R u34 (R u18 Z2551 18) 34),Z3922⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4019,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1023,(R u34 Z1918 34),Z2859⟩,⟨⟨(R u65 Z446 65),Z4097,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1199,(R u34 Z2125 34),(R u63 Z3138 63)⟩,⟨⟨Z654,Z4165,Z654,Z654⟩,Z1404,Z2341,Z3632⟩,⟨Z805,(R (R Z1628 u31 31) u160 160),Z2630,Z3940⟩⟩,⟨⟨⟨Z293,(R Z4036 u91 91),Z293,Z293⟩,Z1071,Z1970,(R Z2911 u128 128)⟩,⟨⟨Z518,Z4116,Z518,Z518⟩,Z1228,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3202 u190 190)⟩,⟨Z699,Z1452,(R Z2380 u126 126),Z3813⟩,⟨Z824,(R u98 Z1735 98),Z2682,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3980 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,Z917,(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z353,Z4058,Z353,Z353⟩,Z1126,Z2056,Z2977⟩,⟨⟨(R (R Z590 u44 44) u140 140),Z4136,(R (R Z590 u44 44) u140 140),(R (R Z590 u44 44) u140 140)⟩,(R u18 Z1297 18),(R u108 Z2267 108),Z3319⟩,⟨(R u95 Z758 95),Z1508,Z2476,Z3908⟩⟩,⟨⟨⟨Z185,Z4006,Z185,Z185⟩,(R u18 Z983 18),Z1887,(R Z2804 u126 126)⟩,⟨⟨Z402,Z4075,Z402,Z402⟩,Z1182,Z2097,(R u108 Z3111 108)⟩,⟨⟨Z628,Z4153,Z628,Z628⟩,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2320,Z3496⟩,⟨Z788,(R u127 (R u95 Z1583 95) 127),(R u98 (R u82 Z2577 82) 98),Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4024,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1043,(R u98 Z1937 98),(R Z2880 u184 184)⟩,⟨⟨(R u65 Z452 65),(R Z4104 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1208,(R u98 Z2148 98),Z3183⟩,⟨Z663,Z1413,Z2345,Z3639⟩,⟨Z812,(R u95 Z1633 95),(R Z2644 u123 123),Z3945⟩⟩,⟨⟨⟨Z308,(R Z4041 u91 91),Z308,Z308⟩,(R u18 Z1077 18),(R Z1982 u167 167),Z2931⟩,⟨⟨Z528,Z4120,Z528,Z528⟩,Z1236,(R u108 Z2205 108),(R u63 Z3238 63)⟩,⟨Z705,(R (R Z1469 u31 31) u157 157),(R u63 Z2390 63),Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),Z2694,Z3963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
