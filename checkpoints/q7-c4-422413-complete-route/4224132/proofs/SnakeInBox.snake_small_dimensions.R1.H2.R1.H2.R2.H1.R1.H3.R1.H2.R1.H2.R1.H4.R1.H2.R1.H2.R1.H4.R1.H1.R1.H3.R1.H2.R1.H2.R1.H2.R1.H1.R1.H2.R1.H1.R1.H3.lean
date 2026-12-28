import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2400128 : Store4 := (node (node (node (node (node (lf 155655) (lf 178126521466952) (lf 3375457) (lf 155655)) (node (lf 2080595979) (lf 123709622509721) (lf 1294366) (lf 2080595979)) (node (lf 15637749927) (lf 139104396091627) (lf 131957099724906) (lf 15637749927)) (node (lf 7852171285) (lf 1139548161054572732) (lf 7852171285) (lf 7852171285))) (node (node (lf 25840603750411) (lf 5436465223) (lf 3449251) (lf 25840603750411)) (node (lf 1288047087694594062) (lf 68725987057693) (lf 131953073193006) (lf 1288047087694594062)) (node (lf 7315365933) (lf 647215) (lf 7315365933) (lf 7315365933)) (node (lf 66524816023593) (lf 3424537) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 1543675923) (lf 62128917192721) (lf 119856431841296) (lf 1543675923)) (node (lf 53330676293663) (lf 8265145767599913156766) (lf 2031736) (lf 53330676293663)) (node (lf 792729753094504590) (lf 1999026) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 136902151184553) (lf 3162419) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 14429659287) (lf 1540279456911474758) (lf 128653061865496) (lf 14429659287)) (node (lf 123708011454609) (lf 1908841) (lf 138552827412566) (lf 123708011454609)) (node (lf 106114751766673) (lf 136905574121656) (lf 106114751766673) (lf 106114751766673)) (node (lf 139101174472877) (lf 3260741) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 4764852231) (lf 5973352521) (lf 3514795) (lf 4764852231)) (node (lf 1286173) (lf 1558296054712647706) (lf 123155906297886) (lf 1286173)) (node (lf 8560118009301034123400) (lf 131957302050988) (lf 138554572243056) (lf 8560118009301034123400)) (node (lf 16443154611) (lf 3162371) (lf 16443154611) (lf 16443154611))) (node (node (lf 113810124972175) (lf 122609573945487) (lf 3391869) (lf 113810124972175)) (node (lf 122606352326799) (lf 138553297944732) (lf 123158187999296) (lf 122606352326799)) (node (lf 15906218155) (lf 7583965233) (lf 15906218155) (lf 15906218155)) (node (lf 12416622745) (lf 3522845) (lf 12416622745) (lf 12416622745))) (node (node (lf 3422773267) (lf 132506252353681) (lf 131951059927056) (lf 3422773267)) (node (lf 35736342700049) (lf 1585320401054597152) (lf 123159127523406) (lf 35736342700049)) (node (lf 1450033) (lf 1675407238955171892) (lf 1450033) (lf 1450033)) (node (lf 172627352502298) (lf 3391803) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 84628054252200188107210772) (lf 14899937495) (lf 86871887822876) (lf 84628054252200188107210772)) (node (lf 1482921) (lf 136904835915945) (lf 131956025983066) (lf 1482921)) (node (lf 132504104607913) (lf 16980599019) (lf 132504104607913) (lf 132504104607913)) (node (lf 864795044384964764) (lf 3211591) (lf 864795044384964764) (lf 864795044384964764)))) (node (node (node (lf 11275534473) (lf 5436448843) (lf 3309933) (lf 11275534473)) (node (lf 121508719763613) (lf 1810525) (lf 136350046027806) (lf 121508719763613)) (node (lf 7181033515) (lf 925799) (lf 7181033515) (lf 7181033515)) (node (lf 12416606359) (lf 3326211) (lf 12416606359) (lf 12416606359))) (node (node (lf 113260302041231) (lf 122059751022734) (lf 3383707) (lf 113260302041231)) (node (lf 18144022470673) (lf 15101321423) (lf 136352327729216) (lf 18144022470673)) (node (lf 15906349229) (lf 132507057660081) (lf 15906349229) (lf 15906349229)) (node (lf 16711688377) (lf 3473695) (lf 16711688377) (lf 16711688377))) (node (node (lf 12080873621) (lf 50033618231379) (lf 86871619387416) (lf 12080873621)) (node (lf 106113677910173) (lf 123710025113761) (lf 136353267253326) (lf 106113677910173)) (node (lf 62126769446959) (lf 139104933028021) (lf 62126769446959) (lf 62126769446959)) (node (lf 4362575925) (lf 3375425) (lf 4362575925) (lf 4362575925))) (node (node (lf 7969822186296669536392) (lf 1777753) (lf 119857237147676) (lf 7969822186296669536392)) (node (lf 127005338443943) (lf 136355549880488) (lf 128657893703776) (lf 127005338443943)) (node (lf 1466419) (lf 1711436585663037532) (lf 1466419) (lf 1466419)) (node (lf 35738222010417) (lf 3359063) (lf 35738222010417) (lf 35738222010417)))) (node (node (node (lf 1171471) (lf 6241755149) (lf 3342709) (lf 1171471)) (node (lf 1302559) (lf 53332555816989) (lf 117659421818926) (lf 1302559)) (node (lf 15704899755) (lf 876623) (lf 15704899755) (lf 15704899755)) (node (lf 12349489302) (lf 3244301) (lf 12349489302) (lf 12349489302))) (node (node (lf 97317584773263) (lf 53331750412305) (lf 105562780467216) (lf 97317584773263)) (node (lf 35736342749209) (lf 14967070879) (lf 1835104) (lf 35736342749209)) (node (lf 3288719375) (lf 132506722107568) (lf 3288719375) (lf 3288719375)) (node (lf 106115288703129) (lf 3227941) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 47830836387863) (lf 7852433491) (lf 117657945423896) (lf 47830836387863)) (node (lf 106113677893777) (lf 1900775) (lf 126458199326806) (lf 106113677893777)) (node (lf 97318524493969) (lf 1693419988130136120) (lf 97318524493969) (lf 97318524493969)) (node (lf 8389107741) (lf 3547567) (lf 8389107741) (lf 8389107741))) (node (node (lf 50029859676187) (lf 66526426882073) (lf 131951865233436) (lf 50029859676187)) (node (lf 3288670217) (lf 16779141290) (lf 128658296356966) (lf 3288670217)) (node (lf 3825639475) (lf 139104664527037) (lf 3825639475) (lf 3825639475)) (node (lf 106115490054320) (lf 3391835) (lf 106115490054320) (lf 106115490054320))))) (node (node (node (node (lf 141838208024582) (lf 56630687948871) (lf 3408225) (lf 141838208024582)) (node (lf 6107160603) (lf 136904298930329) (lf 113260301500446) (lf 6107160603)) (node (lf 12416589993) (lf 132507057873069) (lf 136355146301546) (lf 12416589993)) (node (lf 12416622771) (lf 1139548160517701820) (lf 12416622771) (lf 12416622771))) (node (node (lf 25840603750407) (lf 5436465167) (lf 3187075) (lf 25840603750407)) (node (lf 1288047087694561294) (lf 139103322218653) (lf 138550143057966) (lf 1288047087694561294)) (node (lf 7315234829) (lf 1974385) (lf 7315234829) (lf 7315234829)) (node (lf 66524816023577) (lf 3522841) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 1812111379) (lf 101553901283135817486237712) (lf 123154966773776) (lf 1812111379)) (node (lf 18143888220177) (lf 1843297) (lf 2064508) (lf 18143888220177)) (node (lf 96768768688294) (lf 2048178) (lf 96768768688294) (lf 96768768688294)) (node (lf 136902151184537) (lf 3277107) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 14429708439) (lf 1540279456911474710) (lf 131951596797976) (lf 14429708439)) (node (lf 8264866511433774596240) (lf 13282160193960348811304) (lf 123159932829786) (lf 8264866511433774596240)) (node (lf 132504104607917) (lf 136905573990584) (lf 132504104607917) (lf 132504104607917)) (node (lf 139101174472861) (lf 3293509) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 13745036271623) (lf 5436416009) (lf 3539297) (lf 13745036271623)) (node (lf 85837127663781805736280084) (lf 1558296054712582170) (lf 126454441230366) (lf 85837127663781805736280084)) (node (lf 1400875) (lf 138554371817644) (lf 138555109113976) (lf 1400875)) (node (lf 12685090997) (lf 3187075) (lf 12685090997) (lf 12685090997))) (node (node (lf 113811198713999) (lf 14899871951) (lf 3416479) (lf 113811198713999)) (node (lf 122606218043535) (lf 138553499295900) (lf 126456722931776) (lf 122606218043535)) (node (lf 12685025453) (lf 62129454063665) (lf 12685025453) (lf 12685025453)) (node (lf 16711622837) (lf 3359007) (lf 16711622837) (lf 16711622837))) (node (node (lf 15944596496403) (lf 123159329751184) (lf 136349106503696) (lf 15944596496403)) (node (lf 53328528744465) (lf 123710025212113) (lf 126457662455886) (lf 53328528744465)) (node (lf 35737416622125) (lf 16980582645) (lf 35737416622125) (lf 35737416622125)) (node (lf 172627352436762) (lf 3506491) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 84628054252200188107210760) (lf 14497276054) (lf 1277980) (lf 84628054252200188107210760)) (node (lf 12081004712) (lf 136905372803241) (lf 136354072559706) (lf 12081004712)) (node (lf 132503030800529) (lf 2056427) (lf 132503030800529) (lf 132503030800529)) (node (lf 1135012671898681516) (lf 3244369) (lf 1135012671898681516) (lf 1135012671898681516)))) (node (node (node (lf 1006739467) (lf 6241787981) (lf 3285391) (lf 1006739467)) (node (lf 121506572181645) (lf 53332555817045) (lf 138549069316126) (lf 121506572181645)) (node (lf 129204361732267) (lf 925775) (lf 129204361732267) (lf 129204361732267)) (node (lf 12416508055) (lf 3350935) (lf 12416508055) (lf 12416508055))) (node (node (lf 1187857) (lf 14899863694) (lf 83572547584016) (lf 1187857)) (node (lf 35736342749213) (lf 15101321375) (lf 1687630) (lf 35736342749213)) (node (lf 15906218125) (lf 132506990739664) (lf 15906218125) (lf 15906218125)) (node (lf 12416524441) (lf 3490079) (lf 12416524441) (lf 12416524441))) (node (node (lf 1237015) (lf 1522266157712302098) (lf 105563317338136) (lf 1237015)) (node (lf 106113677910161) (lf 123709890961569) (lf 138552290541646) (lf 106113677910161)) (node (lf 106114751783085) (lf 138555110105268) (lf 106114751783085) (lf 106114751783085)) (node (lf 4362575917) (lf 3440961) (lf 4362575917) (lf 4362575917))) (node (node (lf 7969822190145161560200) (lf 53332287348821) (lf 123155772080156) (lf 7969822190145161560200)) (node (lf 15503532199) (lf 16779149547) (lf 131956428636256) (lf 15503532199)) (node (lf 168228769128466) (lf 1711436585662906428) (lf 168228769128466) (lf 168228769128466)) (node (lf 1441187618913452064) (lf 3424599) (lf 1441187618913452064) (lf 1441187618913452064)))) (node (node (node (lf 25840603766799) (lf 7315496973) (lf 3252619) (lf 25840603766799)) (node (lf 17044242358287) (lf 68725718605853) (lf 123156980039726) (lf 17044242358287)) (node (lf 4094042157) (lf 876591) (lf 4094042157) (lf 4094042157)) (node (lf 12349390998) (lf 3457297) (lf 12349390998) (lf 12349390998))) (node (node (lf 114909770817679) (lf 62128917192781) (lf 1179664) (lf 114909770817679)) (node (lf 53328528793625) (lf 14967038159) (lf 1884262) (lf 53328528793625)) (node (lf 3154468879) (lf 16846332083) (lf 3154468879) (lf 3154468879)) (node (lf 136902151184565) (lf 3309861) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 47830836371475) (lf 6241820693) (lf 119856968712216) (lf 47830836371475)) (node (lf 123708011454621) (lf 15571148966) (lf 128657222615126) (lf 123708011454621)) (node (lf 132503030849705) (lf 1693419987324829752) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115557138589) (lf 3178821) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 50029725442067) (lf 53332287332377) (lf 136349911810076) (lf 50029725442067)) (node (lf 3825541129) (lf 1941613) (lf 131956831289446) (lf 3825541129)) (node (lf 7852171315) (lf 139104664395965) (lf 7852171315) (lf 7852171315)) (node (lf 106115490054304) (lf 3490139) (lf 106115490054304) (lf 106115490054304))))) (node (node (node (node (lf 1006706695) (lf 12027736546106405347334) (lf 3440993) (lf 1006706695)) (node (lf 10604478619) (lf 123159866687640) (lf 117658348077086) (lf 10604478619)) (node (lf 15637815465) (lf 139104127639725) (lf 138554169589866) (lf 15637815465)) (node (lf 12685058227) (lf 2056415) (lf 12685058227) (lf 12685058227))) (node (node (lf 43433863667727) (lf 5302214671) (lf 3219847) (lf 43433863667727)) (node (lf 88521357582479) (lf 138553499295962) (lf 1572928) (lf 88521357582479)) (node (lf 11879686315) (lf 7584161873) (lf 11879686315) (lf 11879686315)) (node (lf 66524279021593) (lf 3391773) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 3422740499) (lf 132506252353743) (lf 126453501706256) (lf 3422740499)) (node (lf 53328528777241) (lf 1585320401323098144) (lf 117661569302606) (lf 53328528777241)) (node (lf 96768768688270) (lf 2007157) (lf 96768768688270) (lf 96768768688270)) (node (lf 136901614182553) (lf 3326259) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 117658348617879) (lf 1540279456911376406) (lf 136349643374616) (lf 117658348617879)) (node (lf 160532187676712) (lf 136905372803303) (lf 126458467762266) (lf 160532187676712)) (node (lf 132503030833297) (lf 136904768684216) (lf 132503030833297) (lf 132503030833297)) (node (lf 139100905971869) (lf 3342661) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 22541666230281) (lf 5973286921) (lf 3211625) (lf 22541666230281)) (node (lf 85837127663781805736280076) (lf 122060556427418) (lf 128653464518686) (lf 85837127663781805736280076)) (node (lf 3154485291) (lf 138554573168812) (lf 3154485291) (lf 3154485291)) (node (lf 16443220149) (lf 3227907) (lf 16443220149) (lf 16443220149))) (node (node (lf 113811198828687) (lf 13960339598) (lf 3506557) (lf 113811198828687)) (node (lf 1318945) (lf 15101321435) (lf 128655746220096) (lf 1318945)) (node (lf 15906250925) (lf 132507057856721) (lf 15906250925) (lf 15906250925)) (node (lf 12953526441) (lf 3408159) (lf 12953526441) (lf 12953526441))) (node (node (lf 10182981059645553156114) (lf 131955422773392) (lf 138548129792016) (lf 10182981059645553156114)) (node (lf 53330676293657) (lf 123710025212065) (lf 128656685744206) (lf 53330676293657)) (node (lf 35737416622121) (lf 16712114357) (lf 35737416622121) (lf 35737416622121)) (node (lf 172626681348122) (lf 3522875) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 88520954929289) (lf 122060287959190) (lf 113260167282716) (lf 88520954929289)) (node (lf 1368103) (lf 131957033582760) (lf 138553095848026) (lf 1368103)) (node (lf 132504104607889) (lf 2056411) (lf 132504104607889) (lf 132504104607889)) (node (lf 1135011022027194524) (lf 3277139) (lf 1135011022027194524) (lf 1135011022027194524)))) (node (node (node (lf 2885787659) (lf 7315529805) (lf 3482023) (lf 2885787659)) (node (lf 8117288054694580748428) (lf 53332555817037) (lf 105564793733166) (lf 8117288054694580748428)) (node (lf 11678351531) (lf 925743) (lf 11678351531) (lf 11678351531)) (node (lf 12013854871) (lf 3514795) (lf 12013854871) (lf 12013854871))) (node (node (lf 82209907429036952849072140) (lf 1712209) (lf 85771570872336) (lf 82209907429036952849072140)) (node (lf 53328528793629) (lf 14967070935) (lf 1753174) (lf 53328528793629)) (node (lf 1433647) (lf 132506990739632) (lf 1433647) (lf 1433647)) (node (lf 16711622825) (lf 3522847) (lf 16711622825) (lf 16711622825))) (node (node (lf 17044108140563) (lf 5973385299) (lf 1245208) (lf 17044108140563)) (node (lf 123708011454623) (lf 123709622460577) (lf 119861129461846) (lf 123708011454623)) (node (lf 132503030849709) (lf 2039929) (lf 132503030849709) (lf 132503030849709)) (node (lf 4362575901) (lf 3506497) (lf 4362575901) (lf 4362575901))) (node (node (lf 1269787) (lf 66526963769431) (lf 126454307012636) (lf 1269787)) (node (lf 15503581351) (lf 137454793089194) (lf 136354475212896) (lf 15503581351)) (node (lf 1482931) (lf 1711436585126035516) (lf 1482931) (lf 1482931)) (node (lf 1441187618913386528) (lf 3539287) (lf 1441187618913386528) (lf 1441187618913386528)))) (node (node (node (lf 43432789811215) (lf 1695823) (lf 3375481) (lf 43432789811215)) (node (lf 10551681742394114621454) (lf 68725987057749) (lf 126455514972206) (lf 10551681742394114621454)) (node (lf 7315267629) (lf 843855) (lf 7315267629) (lf 7315267629)) (node (lf 1515577) (lf 3326229) (lf 1515577) (lf 1515577))) (node (node (lf 114910844690577) (lf 53331750395921) (lf 113259361976336) (lf 114910844690577)) (node (lf 35736342749201) (lf 14967038111) (lf 1917034) (lf 35736342749201)) (node (lf 11142049619144025096206) (lf 2048244) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 136901614280857) (lf 3326245) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 47830836371463) (lf 7852433429) (lf 123155503644696) (lf 47830836371463)) (node (lf 106113677861009) (lf 15571148966) (lf 131955757547606) (lf 106113677861009)) (node (lf 106114751783057) (lf 136905641238713) (lf 106114751783057) (lf 106114751783057)) (node (lf 139101174472885) (lf 3195205) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 6107144219) (lf 66526963769369) (lf 138548935098396) (lf 6107144219)) (node (lf 11879653543) (lf 68727060930667) (lf 136354877866086) (lf 11879653543)) (node (lf 7852204085) (lf 1139548161054703836) (lf 7852204085) (lf 7852204085)) (node (lf 106115489988768) (lf 3539291) (lf 106115489988768) (lf 106115489988768))))) (node (node (node (node (lf 1543626759) (lf 5436416071) (lf 3490145) (lf 1543626759)) (node (lf 14631026843) (lf 1794139) (lf 119857371365406) (lf 14631026843)) (node (lf 15637749897) (lf 139104396091565) (lf 136355548954736) (lf 15637749897)) (node (lf 12148170901) (lf 2048222) (lf 12148170901) (lf 12148170901))) (node (node (lf 96217938927759) (lf 5302181903) (lf 3375485) (lf 96217938927759)) (node (lf 122606352326807) (lf 123160135155868) (lf 113262583201856) (lf 122606352326807)) (node (lf 12684992683) (lf 7584161841) (lf 12684992683) (lf 12684992683)) (node (lf 12953526453) (lf 3490077) (lf 12953526453) (lf 12953526453))) (node (node (lf 5570224147) (lf 132505178595473) (lf 128652524994576) (lf 5570224147)) (node (lf 53328528777233) (lf 1585320401323032608) (lf 119860592590926) (lf 53328528777233)) (node (lf 96768768655502) (lf 1675405039931916340) (lf 96768768655502) (lf 96768768655502)) (node (lf 172627352502314) (lf 3359035) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 84628054144109948558278664) (lf 122610110881943) (lf 138548666662936) (lf 84628054144109948558278664)) (node (lf 1417385) (lf 132506789404841) (lf 128657491050586) (lf 1417385)) (node (lf 106114751733905) (lf 2072827) (lf 106114751733905) (lf 106114751733905)) (node (lf 139100905906333) (lf 3162439) (lf 139100905906333) (lf 139100905906333)))) (node (node (node (lf 11275468937) (lf 58829979639883) (lf 3260781) (lf 11275468937)) (node (lf 103914654638235) (lf 137453719216282) (lf 131951999451166) (lf 103914654638235)) (node (lf 3154468875) (lf 925803) (lf 3154468875) (lf 3154468875)) (node (lf 12416606375) (lf 3293443) (lf 12416606375) (lf 12416606375))) (node (node (lf 95668115996815) (lf 122059751022734) (lf 3539325) (lf 95668115996815)) (node (lf 18144022470681) (lf 15101321431) (lf 131954281152576) (lf 18144022470681)) (node (lf 12684992653) (lf 132507057856689) (lf 12684992653) (lf 12684992653)) (node (lf 12953526425) (lf 3440927) (lf 12953526425) (lf 12953526425))) (node (node (lf 12080840853) (lf 131956429430928) (lf 85772107743256) (lf 12080840853)) (node (lf 53330676293649) (lf 123710025179345) (lf 131955220676686) (lf 53330676293649)) (node (lf 35737416622097) (lf 16980549813) (lf 35737416622097) (lf 35737416622097)) (node (lf 1548349) (lf 3350935) (lf 1548349) (lf 1548349))) (node (node (lf 119307817394327) (lf 14899929238) (lf 117658213859356) (lf 119307817394327)) (node (lf 11745435815) (lf 136355080093864) (lf 126458870415456) (lf 11745435815)) (node (lf 8855234388183685070992) (lf 16846250203) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1581121) (lf 3342675) (lf 1581121) (lf 1581121)))) (node (node (node (lf 9887797121270329483274) (lf 5436448781) (lf 3309941) (lf 9887797121270329483274)) (node (lf 8117414157133615939732) (lf 68725987057755) (lf 1425454) (lf 8117414157133615939732)) (node (lf 15704883371) (lf 876647) (lf 15704883371) (lf 15704883371)) (node (lf 12349489318) (lf 3547567) (lf 12349489318) (lf 12349489318))) (node (node (lf 82209907429036952849072136) (lf 62128917192783) (lf 86871082516496) (lf 82209907429036952849072136)) (node (lf 18144022437905) (lf 14967070927) (lf 1785946) (lf 18144022437905)) (node (lf 3288719403) (lf 132506990543024) (lf 3288719403) (lf 3288719403)) (node (lf 16711622809) (lf 3178789) (lf 16711622809) (lf 16711622809))) (node (node (lf 17044108140551) (lf 6241820755) (lf 113259898847256) (lf 17044108140551)) (node (lf 106113677893785) (lf 1013430876934635680) (lf 123159664394326) (lf 106113677893785)) (node (lf 106114751783081) (lf 1693419988130267224) (lf 106114751783081) (lf 106114751783081)) (node (lf 8389140541) (lf 3522881) (lf 8389140541) (lf 8389140541))) (node (node (lf 2080612379) (lf 53332287348761) (lf 128653330300956) (lf 2080612379)) (node (lf 126455515512999) (lf 137454793089194) (lf 138553498501216) (lf 126455515512999)) (node (lf 1482805) (lf 139104664527069) (lf 1482805) (lf 1482805)) (node (lf 1441187618644951072) (lf 3359067) (lf 1441187618644951072) (lf 1441187618644951072)))) (node (node (node (lf 43433863553039) (lf 5436465227) (lf 3424633) (lf 43433863553039)) (node (lf 1288047087694594070) (lf 68725987057741) (lf 128654538260526) (lf 1288047087694594070)) (node (lf 4094009357) (lf 843823) (lf 4094009357) (lf 4094009357)) (node (lf 66524816023605) (lf 3375385) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 7674638256168252833928) (lf 53331750363153) (lf 117657408552976) (lf 7674638256168252833928)) (node (lf 53328528793617) (lf 14966972575) (lf 1966192) (lf 53328528793617)) (node (lf 97318524510375) (lf 16779215026) (lf 97318524510375) (lf 97318524510375)) (node (lf 106115288604825) (lf 3457327) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 10671562903) (lf 1761367) (lf 126454038577176) (lf 10671562903)) (node (lf 123708011454617) (lf 1892518) (lf 136353804124246) (lf 123708011454617)) (node (lf 132504104607919) (lf 136905574121688) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115557073053) (lf 3227973) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 2080595987) (lf 136904298930391) (lf 105563719991326) (lf 2080595987)) (node (lf 12416524455) (lf 13429734148749316948012) (lf 138553901154406) (lf 12416524455)) (node (lf 4094074901) (lf 1139548161054703804) (lf 4094074901) (lf 4094074901)) (node (lf 106115221553312) (lf 3318163) (lf 106115221553312) (lf 106115221553312))))))
set_option maxRecDepth 65536 in
private def p2400128 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143618883130995 0x127627d83150939 0x1274188831f0941 0xeae21883aa893b) (w 0x9f4231450f87a2 0x27a288c50709e6 0xe5c1eb45138106 0x1456210841e87af)) (q (w 0x1084202451787a6 0x304164441f883e 0x146e1d584008a33 0xbc21e3c431078d) (w 0xe5c1da451d8202 0x147e0a881f6876b 0xefe1df84150761 0x13ea290c0530331))) (q (q (w 0x282291c30f062e 0x149e06085258106 0x5cc1db84230781 0x4a41bf43c181ca) (w 0xf1c1e84529824e 0x14b618083328a57 0x14be0fa850f0145 0x14c6214842b0805)) (q (w 0xf54203c409080d 0x14d60b481fe8a67 0xfda29bc51b058d 0x14e620083f78862) (w 0xf2229dc3950795 0x14f61d683c98856 0x7b229dc53b07f5 0x14fe0fd81ff0256)))) (q (q (q (w 0xef4100839307c9 0xef607a81428727 0xfca2a0c1710391 0x150e1d783f38842) (w 0x10c41f8454584ca 0x10c60a981fc87e3 0x10a22a3c3f10801 0xe541d944298856)) (q (w 0xece08080ea872b 0x5122a4c15301d5 0x151404e454b805a 0x15161ed8200813b) (w 0xb8a2a6c1e103f9 0x1522171c315063e 0xd341d9454982ae 0x7d21d9c36306ca))) (q (q (w 0x57c0fc454f8a66 0x154e21583f88aa3 0x155627f82e50a11 0x3c416ec2e705b9) (w 0x3ac2a4854c81e3 0x63408280ea8a9b 0x155e095836306ca 0x155a2acc16303f9)) (q (w 0x37c0fd81ff0506 0xc4425f4557835e 0xc74241455b8976 0xc84253455d8916) (w 0xc7426c455f892a 0x61c02844d9898a 0x11cc03c84e2830f 0x158e08083388ac3))))) (q (q (q (q (w 0x14022b2c2ef0669 0x51a2b3c3170622 0x12822b4c0ef02ae 0x127a250c5010636) (w 0x127e2508315061e 0x126c250c31b09e1 0x13dc14d84e28ad7 0x4c417b456d88e6)) (q (w 0x4440e542f7824e 0x53c0fb456f83b2 0x15ce0c581ec8ae3 0xedc2bac4230711) (w 0xa2bbc0e50006 0x72a1c4c38b0712 0x7b40fc438b8a56 0x14ae07380e902d2))) (q (q (w 0xbd21cbc3970799 0xc041be43cd8602 0xa441a283808af3 0xe0c0c6837c8af7) (w 0x49c09581448afb 0x160609581e88aff 0xd922c1c27906b1 0xb41194585820a)) (q (w 0x1626122822a8b0f 0x7f22c5c06304dd 0xf6a0c5c1ff0316 0xf6e10080030aea) (w 0x65a2bac27f04d1 0xe4c072458d81ee 0x153e2a782c48727 0xb122c7c2410591)))) (q (q (q (w 0x164e04f85918a36 0x72a2cac059013d 0x10ac1d6459783b2 0x340d2806a8b33) (w 0xb841a28356801b 0x16261588588834b 0xb222cdc2e50671 0x7ea2a3c2650a8e)) (q (w 0x16641fc459d81ae 0xfe6041828b0a26 0xd6c0a482e10671 0xb222ccc1a303ee) (w 0x1dc04f459f8a36 0x10cc058844e8b43 0xdf61b3837c8b47 0x9ba008c011007d))) (q (q (w 0x14e416245a58576 0x98c2a180a28a73 0x167e2cf809e8a87 0x80216ec0f305b9) (w 0x78c2ce43e587ca 0x169e11a82c683c7 0x2822d4c1d90391 0xd922d5c2c70a36)) (q (w 0x3cc16d40ff81fe 0x5d419f45ad85d2 0xf7c10045af869a 0xb6428e82de87bf) (w 0xd7e172835e8a3b 0xbb22d8c34b06f9 0x20c14545b38202 0xf8e1f182008b6b)))))) (q (q (q (q (q (w 0xcf41a1818906a5 0xfee20483fa86a7 0xcca014c029049d 0x74050424f85ca) (w 0x16e60d883628b6f 0x161a2ddc2bb0455 0xdac17a4587857e 0xe3e1c780028b7b)) (q (w 0xa1c8c3910005 0xedc0724003871a 0xede1dc80e4871b 0x802072c3bb01c9) (w 0xf8410043b987ba 0xe9621583a48403 0xe6a1d0c4210741 0x10241d3439b882a))) (q (q (w 0xe8e1ec83a2874f 0xf9a1d4c3d90751 0x10941dc43bb8846 0xe20d80028773) (w 0xf7a1dbc41b076d 0x104c20743d98836 0x806209820087bb 0xf8a1c7c3ff071d)) (q (w 0xf3c1ce43df87fe 0xf161e783c4873b 0x16a21c8c3cf0721 0x7b40fd43cf80fa) (w 0xf8e28a835a87c3 0xf9e0fb851706b5 0xcda1ffc0fd032d 0x2dc2a144098606)))) (q (q (q (w 0x1042207c27900b2 0x484208c2ff07be 0x80c00e809c8243 0x14541e88598813b) (w 0xcd2101c3af0756 0x6341c144138606 0x106e0d7859c882b 0xd4a210c16d03f9)) (q (w 0x5f41a4442386d6 0x9b20bec35706b6 0xd3c19f406180c2 0xd26079819a84db) (w 0x984132804704a5 0xdcc29882c4808f 0x7cc29982c484c3 0x10ae1a2833e884b))) (q (q (w 0x7fa028c05100e5 0x6c40fc451782da 0xb1c29883748a87 0xcda298c2a103b2) (w 0x9c41b145a982da 0xc1417b83828b7f 0x70e0e183648b83 0x7d22e1c1d703e5)) (q (w 0x6ac1b045c583ae 0x6ac1b1435186a2 0x79e0f383828b8f 0xd922e4c369060a) (w 0x172e17481b5836a 0x153a026c04d00cd 0xd342e3406783ae 0x1736183837e8b8f))))) (q (q (q (q (w 0x4522e7c10505d9 0xb9407b45d18252 0x59419b40f785d6 0xc9c0fb41658606) (w 0x107c162432786b6 0x5e60bc83c0883f 0xce21e0c1b103f5 0xf7c20b45d38206)) (q (w 0x105e29d81ca87bf 0xe0229dc0590145 0xdac1c345d5869e 0x6140c6833e8baf) (w 0x176603e8288867f 0x19a2edc2bb04d1 0x7641ba4067852e 0x9f40d184248bbb))) (q (q (w 0x1fc0408390884b 0x52c0a6838c8bbf 0x75c1c585c48bc3 0x178e0aa81448717) (w 0x50a2f2c1850701 0xf7c0be45e7822e 0x59c0df81fe82fb 0x17a60ed81fa87bf)) (q (w 0x15ba069c0d303fd 0x1e405045eb80fa 0x17be06384688bdb 0x17c607381550ac9) (w 0x11021b7c36f070d 0x5440a784e9048e 0xbe42e882f282a3 0x17ce1b383868ba3)))) (q (q (q (w 0x5a2fac369070d 0x22a001c0030732 0x10da00bc07b0096 0x10f200fc01f004a) (w 0x7e00f84830036 0x12e241807708d9 0x1ee247807708f1 0x45a17ac30305e9)) (q (w 0xc2c19a4399824e 0x107e20f83588617 0x133a2fbc3070be1 0x11f22fcc2390482) (w 0x113a2fdc2970532 0x116a2fec47b04fa 0x162a2ffc4eb04fa 0x9c21d4601857a))) (q (q (w 0x181611c82c88c07 0x17ec23882a109d9 0x7040ff456d8ada 0x125c07a848a8c0f) (w 0xbd2304c31b062e 0x16cc1b042f58226 0x4a409681428c17 0x183e11b82c68c1b)) (q (w 0x105618084150af1 0x121a2bcc20f0515 0xba416d4611852e 0x8be015822e8c27) (w 0x1592300c6010969 0x6c41b246158262 0x9d413c845c8c2f 0x119413b84f48c33))))))) (q (q (q (q (q (q (w 0x9f422c44658c32 0x6b40ff44d789ae 0x135c26f461982ae 0x9dc26244d788ca) (w 0x354240461b88ae 0x187e1b683868c3b 0x1886278827708c1 0x188e0a981e103f1)) (q (w 0x4c40a180f50ac9 0x120a312c0e7024e 0x92400f46278642 0x4040a34629848a) (w 0xbac185462b820a 0x18be1b582f28c5b 0x10521b7c2b706dd 0xda42e0441586d2))) (q (q (w 0x18b6073862c8b83 0x502212c0cd0849 0x3bc2f341418732 0x69c0ee81f88733) (w 0x1132319c0eb0c63 0x45a31ac4d30472 0x66231bc1430252 0x3d416f4639830a)) (q (w 0x18f61a2833c8c77 0x18fe1ac83450681 0x190607a80ef0ac9 0xb6a305c0f50c15) (w 0x77c07542db85e2 0x17a2321c1db05e3 0x5d40cc464581a2 0x19261a583608c8f)))) (q (q (q (w 0x9b2325c175032d 0x914071464d86ce 0x99c142464f848e 0x194e0ab81f88ca3) (w 0x184a184c2f90611 0xa0c032461381de 0xbbc185465584fe 0x195e07982de85df)) (q (w 0xe1a215c42b06e5 0xaec1c34659856a 0x197617282d88cb7 0x3ec10682730725) (w 0x14641638219023e 0xd401b81f503ee 0xeac1cd83d10802 0xaec26340358762))) (q (q (w 0x5a40fc4037856a 0x47e197835081f7 0xdfc1b4831b0979 0x47e0758497023e) (w 0x83618f831b09f1 0x149410cc07708e1 0x154408f42738142 0x3ee0fc816301f6)) (q (w 0x3ea08fc3690799 0x78407540fb8696 0x3ec1a8c1dd065f 0x132410784e281f7) (w 0x86604182188737 0x3ee07d82eb0c91 0x3ea1d8c20f07f1 0x31421940fb8362))))) (q (q (q (q (w 0x20c23440c7818e 0x2ec22143cd80fa 0x7740fd43f9816e 0x198612383388cbf) (w 0x1062331c1b1032d 0x5ec0b98347078a 0xb141a285be82f7 0xc6c266434786e6)) (q (w 0x5740fe43c58642 0x16fe0b081fc8833 0x183220bc4170515 0x6c050460d81ea) (w 0xa741f246658106 0x5d4075429f853e 0x19a614b82c68ccf 0x282335c2a108dd))) (q (q (w 0x474208466d804a 0xdd412a82110412 0x109c14482c7058a 0xf2c1e383fb080e) (w 0x20c1c581cb082e 0x47606081d7052e 0xd82108c0810711 0xa0c1b1425585ca)) (q (w 0x104603b846e87f7 0x1672215c4290855 0x15ca0dcc1db0372 0xc6426d466f8afe) (w 0x19a612086688ce3 0x104003820907b5 0xdcc10b801304ba 0x28404f82c5058e)))) (q (q (q (w 0x101c213808d0116 0xf2c1e383a7072a 0x76403b82a10392 0x6140c18550800f) (w 0xd9c1a583808027 0x60e2d383368083 0x72210bc36b05f1 0x1fc108425d8106)) (q (w 0xe9e0b184088423 0xe3a204c29706e5 0xcda1c7c0230042 0x5a419c44278602) (w 0x10ae14b842a8b4f 0x5e22a0c0830a82 0x1260e581c70092 0x9b20bcc6410285))) (q (q (w 0x173c32441c782ea 0x173e0ba864c84db 0x1992324c0250a49 0xa2c8c2970b22) (w 0x15c10d80150246 0x2340e5837500aa 0xea41cb84290b42 0x7642058403076a)) (q (w 0x57c2c6400380ee 0x13e200ac1b105ca 0x13a202bc5230ace 0x48e24f84cf06de) (w 0xb1c13a823909a1 0xce4284436f858a 0x7dc170832b0292 0x8d428a83d106b6)))))) (q (q (q (q (q (w 0x27c2cf83af0756 0x148e1c283528657 0x10041d68429068d 0xadc22043478756) (w 0xce22b3c01b003e 0x64116433985d6 0x8fc14f46738a5e 0x11c233ac2c50592)) (q (w 0x17ec15084690572 0xc6418784ce8cef 0x10f411b84488cf3 0x4040cd45f98bf2) (w 0xc8418f84ca8cf7 0x164e03c85928cfb 0xdbc13a82b709d5 0xa141b1436f858a))) (q (q (w 0xbac174849c8cff 0xc8418a81228d03 0x16401280a28247 0x1a1607781468d07) (w 0xd2c19e468782b2 0xb12345c3850d13 0x101c1acc3590af6 0x15ee1e983d50a2a)) (q (w 0xc6c091830109cd 0x1a3e15b84b68d1b 0x164a348c3850685 0xa9c1c145938532) (w 0xc8418a84ce8d27 0x1a5e1c2833c8d2b 0x13a234cc3210965 0x110234dc509052e)))) (q (q (q (w 0x124a34ec44d052e 0x1e427446118c22 0x158c0cd469f88f2 0x11320b5c1b302d6) (w 0x6c2b3813b023a 0xd922b1c31b062a 0x7d2350c1c50d02 0xf241e881cb026e)) (q (w 0x1202351c3ad0756 0xc0c17946a5857e 0x1aa635180a08d4f 0xd1c0b885210b41) (w 0x1aae34c84968a43 0xe4a356c3010c5d 0xb140d086af8526 0x100411f823d0ae2))) (q (q (w 0x14941d5803507a2 0x142c276844d04ea 0xd60eb81d103a6 0x4dc226811d0881) (w 0x47618d8315029e 0x13b42ef82750ce9 0x149c05084eb0882 0xf441ea83ab080e)) (q (w 0xd429781f500ba 0xd604c8563023a 0xadc09186ad09cd 0x4ec0e5411d8636) (w 0x54419b414f878e 0x52415b81230d1a 0x11e103804682a3 0x149409c813b0715))))) (q (q (q (q (w 0x8f60eb80830d46 0x4821e3c2bb0d31 0x4861b88373042a 0x3aa10ac315097d) (w 0xaac14743718312 0x48c11e85088a5f 0x130a2b1c3150182 0xadc06084b7047a)) (q (w 0x15c634584b3092e 0x15c4346c321092d 0x13ac11e850a8ae3 0x75c33944eb8182) (w 0x90a339c0c109da 0xb141f58207052a 0x10040e983b704ca 0x1a8c0cf81a107e6))) (q (q (w 0x167c19583af0756 0x19cc041823d0a26 0xc5415b821d0182 0xe2a0cfc2750066) (w 0xa7a04dc13b0136 0x2842ef83ef008e 0xfc420385190136 0xf441ea829d0756)) (q (w 0x13b40eb85c50a9e 0x11e02e82750182 0x3aa04dc1a90c8d 0x8f4282809b02ca) (w 0x67c029816b008e 0x13ac123831b0182 0x7c40244047856e 0xebc1e4851506b6)))) (q (q (q (w 0x9d406080a3075a 0x59606086a88137 0x8442f0817701d5 0x139c0eb830302ca) (w 0x67e09c831b09da 0x5941d781f107c5 0x5ac0cf80830a4e 0xb8404d805300ba)) (q (w 0x4e409b8661066e 0x11c0a4814b029a 0xd412384eb04ea 0xadc06084970ac6) (w 0x68414a8392806b 0x7dc1628257040e 0x74c0e8826304ca 0x1a8c1f983d10802))) (q (q (w 0x144c2cf83af0756 0x11e04182750182 0x26e1c2857b03ed 0x43c29383bf0279) (w 0x3940768389071e 0x6740d0819b071a 0x73c0e981d10136 0x53c1e8409b8182)) (q (w 0x39606081f502ca 0x14c02e805b0135 0x20c0728275008e 0xf641f58242808f) (w 0xb1412b8207052a 0xfcc200826304ca 0x144c2cf83af0756 0x47202dc08304ea)))))))) (q (q (q (q (q (q (q (w 0xd42608497008e 0xd62023c4b50ae2 0x145420084c104ea 0xebc1d581cf03e2) (w 0x544041852702ca 0xe1401a80470272 0x15c425a80c1092e 0xd624b83c70d56)) (q (w 0x12e2023c1b30691 0xafc2434035806a 0xae4263405d856e 0x1a6204dc05d0906) (w 0xd341b140e5857e 0xa5435740ed837a 0x125c0728480821f 0x139a01ac03501cb))) (q (q (w 0x25208ec505052e 0xbca04ac1eb025e 0x4be25e8301070a 0x129209cc34d06c1) (w 0x4c419a4035806a 0x53e094862e827b 0x10da092c12501d5 0x2820a8c4830472)) (q (w 0x5ae05a816580ee 0x67e24186650879 0x123423b802502d5 0x2d4139416b899a) (w 0x131c2438471004a 0xa6429b85ec8343 0x2d405f84348367 0x7460b180ea837b)))) (q (q (q (w 0xe1419f41d382d2 0x7d6088850083e3 0x66a103c5250925 0x1b4084421180be) (w 0x1b6079804705ce 0x3ac079c385038d 0x71e06e85168213 0x10da121c1f101d5)) (q (w 0x66a0dec1bd0bde 0xf1424b429581fa 0xa7e05a85a08533 0x11ca181c0dd07bd) (w 0xe142e840b18162 0x6c0d9432b8532 0x58c08442418482 0xd40d7835103f2))) (q (q (w 0xe141a886928213 0x5bc09681af03c6 0x7ec06e810903f2 0x6bc19582b706a2) (w 0x90421f4109806a 0x11bc24284d509ba 0x8d40d9416f8932 0x111423a84270036)) (q (w 0xc7c106848b09ca 0xadc0d781e3037a 0x125c0ff806d057e 0xc0c0d7832b02d2) (w 0x9ca036c0350212 0x1a8428342418a36 0x14c2c9827104ea 0x48c2478479008e))))) (q (q (q (q (w 0xc0c0de8315093a 0xd40d781e30212 0x125c19582bf00da 0xc0c0de806d02de) (w 0xafc15b82bb0212 0xd40d781e30656 0xbc42ce40478972 0xd1a036c1af0372)) (q (w 0x138421f866503b2 0x1744223410988de 0x174423b416f870a 0xd1409041b9870a) (w 0x9c40e183630aaa 0x100414482c504a2 0xeb41d585530852 0x1e40d985ed047e))) (q (q (w 0xc6c0b7801b0372 0xc8c15d8109063e 0x6bc15f81c7037a 0x7641a3827280f3) (w 0x1e423884ed0ace 0x6bc0e381bd056e 0xeb203cc06d057e 0x76433281710856)) (q (w 0x11bc270843f000e 0x1c0b886908213 0x5be21a844d0243 0x11f423d82750b21) (w 0x142c0ec85408373 0xf2420082c504ea 0x6e42f683ad0756 0x5be1c2816f0036)))) (q (q (q (w 0xdba084c3850212 0x135422085670482 0x1e4084c1bd0212 0x15b407281af038e) (w 0xd415d82bf00da 0x1e619582b7008e 0x7fc0fd81610485 0xafc03680ad037a)) (q (w 0x6e61958035035e 0x70e00381d90a41 0x13b20e3c50908f2 0x71a0e1c4710386) (w 0x3940d781b9062a 0x11c01a806d0ada 0x6e603c832b056e 0x78e05a831508f1))) (q (q (w 0x16c07580530c71 0x7fc0fd850702c2 0x5bc01980dd062a 0x16e091806d035e) (w 0x16c237812109c1 0x15b4072821d03c6 0x11c01a82bb00da 0x6e403c832b056e)) (q (w 0x1b605f859080b7 0x97203cc3150891 0x6c05183ad0792 0x12040918079017e) (w 0x66c0cb805302e2 0x7fc0e7816901fa 0xafc0d780d70b3a 0x1bc1f0401b8606)))))) (q (q (q (q (q (w 0x41407e86170336 0x1e607380e9035e 0x3a403c81ed0a85 0x15b4352810901ce) (w 0xaec02d83030036 0xafc0238035056e 0x58c0fc401b8656 0x125c00d84b8806b)) (q (w 0x30405d84528037 0x3040668450808f 0x116c324845080b7 0xed4292407988ae) (w 0x120405d845481bb 0x2ec05a844e81cb 0x114406284688213 0x1642c940c58212))) (q (q (w 0x48c23184dd08f2 0xc5416181350036 0x7e40b680e28213 0x4bc10a412183f6) (w 0xde434b412f8636 0x65e208866c82df 0x6e622b827d09a1 0x6e20f1c0d90b7d)) (q (w 0x1302120c5ff0c92 0x10ca121c45504fa 0x6e411c844b04fa 0xa52128c2c5058e) (w 0x6b40fd81f9014e 0x113c065843484bb 0x53c10b40c7818e 0xed43248480829f)))) (q (q (q (w 0x78c07542178816 0xb2416282390d3a 0x10fa144c217050e 0xaec35282958cca) (w 0xaec2704303833e 0x1004162829709a6 0x3ac0f183030756 0x165422a41e38512)) (q (w 0xe9c07542898106 0x8d414b811d0a12 0xb24162831b062a 0xcae14383ab0802) (w 0x97c16086a50512 0xb0c09a801b03c6 0x9f428541e3850e 0x6c4121428988ce))) (q (q (w 0xb0c09a801b03c6 0x85c25941e3834e 0x19940014243858a 0x1a9422c84e108de) (w 0x15b409a801b0576 0x102c1da82870586 0xb0c2b682c50486 0x9042404243850e)) (q (w 0x7641ba842f076a 0x1442120c5fd050e 0x183c17d82350b52 0x85c1208251058e) (w 0x6c26b82bb0372 0x6c14482c3026a 0xa1c161856d026a 0x113c2cb84668483))))) (q (q (q (q (w 0xf3429285950276 0xe5c16086a50277 0x90c205825f076a 0x78c2b68241058a) (w 0xb0c09a801b050e 0xdc26241e38362 0x1a6219fc321006f 0x17fa0f1c1e30d1e)) (q (w 0xd2616184d7056a 0x68415a81970909 0x19ac2704197806e 0x686161856d056a) (w 0x65c15b82bb09a9 0xb1420583b5032f 0x12c2ca41a18342 0x16414f404b88ae))) (q (q (w 0x12c15b845b08e2 0x102c1da83210136 0x4d400d83490342 0xa8426943518586) (w 0x78a150c32108da 0xb0c09a801b01ca 0xed4190830283c7 0xaec31a43038816)) (q (w 0xb24162829709c2 0x165421943598606 0xb8a1adc0830cca 0xee40be800d081a) (w 0x119c285823f00b2 0x84c14982970d3a 0xe8420082c9058a 0xd6c1d783ab0a2a)))) (q (q (q (w 0xd6412f82c10d4a 0xa1c16181350036 0xc0c14b8250801b 0x135c23282890576) (w 0xb0c09a801b001a 0x7c06e8480801b 0xa5424240dd8816 0x5f41ad848082fb)) (q (w 0xed406e82bb02fb 0xb0c09a801b0816 0xb1414b863481bb 0xdc400a42898592) (w 0x562dc861702c6 0xa4e14482710d2a 0x19a4138801509b9 0x1214270843f00da))) (q (q (w 0xa562d780ea80db 0x1a742c7850902c6 0xb8e14382c5052e 0x118c23386690865) (w 0xb8c1388277002a 0x37414982bb00da 0x4d400d8385001a 0x14ec22b406d8586)) (q (w 0x7c19f83210136 0x14ea04dc40b076a 0x1a9422d84d50ace 0x6c04d82b70576) (w 0x102c1da82c3026a 0x164190845681bb 0x10fa149c3b50146 0xdc11c8441056a))))))) (q (q (q (q (q (q (w 0x81400082528473 0x9941f483ed063e 0x8fc1dc80590402 0x10f42688457081e) (w 0x2b414983f50642 0xb0c09a801b0692 0x36411c829d0426 0xb2431a815103f6)) (q (w 0x4d400d834904a2 0x36400f80ad0586 0xad4274415183f6 0xc54138801509ba) (w 0x13200ac2390592 0x99410280010016 0xebc1d08001863e 0x1641ce83bb0146))) (q (q (w 0x115c33a823f0a8a 0x3ac0bb8321087a 0x17e431a8163053a 0xfd416482c50426) (w 0xb0c09a801b0526 0x2c190861a8017 0x97c16181350036 0x120c13b86048017)) (q (w 0x540058451086e 0x4d400d801f02a2 0x1b406e80890586 0x7e40fd80ad01b2) (w 0x5dc000400b83c6 0xe841f980eb0776 0xa741d781630a8a 0x13a41ce8213047e)))) (q (q (q (w 0x19d416482c50146 0x159c13b80590b1e 0x13b422d844109aa 0x87415b82bb00ba) (w 0x36403680dd0016 0xb0c09a801b0112 0x78c0fc81fb015a 0x123c33b860e8003)) (q (w 0x70a005c4930906 0x4d409140158ada 0x7641a38512809b 0x2c190846d09a6) (w 0x664029822d0bf6 0x9042dc80eb0312 0x1b62fd82c504e2 0x1924236800309a5))) (q (q (w 0x1e4240840b076a 0x102c1da82870bf6 0x4240e385108007 0xb0c09a801b062a) (w 0xaec24085fb00f3 0xf4026806d0006 0x38c01981610072 0x7e405680010242)) (q (w 0x4d400d81e303f6 0x163c34d40018586 0xb142fc82b70d3a 0xaec03240038592) (w 0x5a407e819b0d2a 0x6c00081ad03f2 0x1382000c2c3026a 0x662019c46704ee))))) (q (q (q (q (w 0x16401b403980ca 0x28404f802508ae 0x66432885b8804b 0x14ba01bc185031a) (w 0xf61618385010a 0xf400ac2c30029 0x2c33b8182807b 0x113a01ec03d0926)) (q (w 0x94025868300ee 0x102c1da81970c4e 0xb0c09a801b007a 0x4098812b03be) (w 0x8c0228390807b 0x1c14f83e50042 0x11b41a3827b0a4a 0x183c11d84d308ae))) (q (q (w 0x82419b800b038e 0x6c16282c7046a 0x1e2fd82c3026a 0x72c08882f702d5) (w 0x102c1da8397079a 0x4ac098803d000e 0xe1401b80eb03be 0x73c16181350036)) (q (w 0x97c03240078002 0x4d400d83490342 0x904162400b8586 0x120a005c00b0bf6) (w 0xd441da8513042e 0x664029800b0816 0x2e00081db030a 0xd441a482a10589)))) (q (q (q (w 0x8616181350036 0x904160825f0485 0x3ac0ef8021050e 0xb0c003800b0043) (w 0x5402e40078002 0x61401c400b856e 0x416181350036 0x121200ac0070576)) (q (w 0xcdc03c845104ee 0x6c16282c7046a 0xcda011c2c3026a 0x9640bd40378c9e) (w 0xdcc2ec83cf002e 0x1e4249845108d2 0xe5c1fb8429006e 0x102c20084030752))) (q (q (w 0x15b400581ff0046 0x3ac0ef812b0262 0xb0c09a801b06aa 0xadc15d8001039e) (w 0x422005c015000e 0x4ac09881ff006e 0x1a9426b864303da 0x1c15d80150016)) (q (w 0x416181350036 0x2e1618020800f 0x102c19583970275 0x190c2fd8243058a) (w 0xaec35284d7096e 0x4d400d800b056e 0x1c0d381b10586 0x4d400d80e50002)))))) (q (q (q (q (q (w 0x5a419c40078586 0x59c06c86068017 0xc11a800a802b 0xe14147400b8592) (w 0x181c04884b70043 0x1d4029819b01fa 0x4d400d80250146 0x5400f81ad0586)) (q (w 0x2c20583b50902 0x8e00380150002 0x84263831309d1 0xbac3038091011e) (w 0x8c1388617020a 0x19ea010c0070002 0x6b42dc836104ce 0x10a420482068047))) (q (q (w 0x962058403076a 0xa2413886810c2d 0xb040118345004a 0x5400f8021050e) (w 0x1c0e782c3026a 0x23c14740218002 0x6b41c2816903fe 0xb141488001000e)) (q (w 0x4d400d80210692 0x3640ff40238586 0x8c001402582ce 0xd2400381ad004a) (w 0xb0c09a801b0042 0xb0c09a801b0136 0xe00381ad004a 0x340018321098d)))) (q (q (q (w 0x1c0d680250042 0xcc14b83468007 0x5f41d584010016 0xb0c09a801b0d1e) (w 0xb74272400b8576 0x3409a831f0246 0x9400182b70016 0x1c0d68001039e)) (q (w 0x1c07380e903da 0x8dc28840018002 0xb0c16282c70372 0x2fc06584508007) (w 0x10dc05d84328017 0x314012800b8016 0x6c00381ad0002 0xbc2000c2c3026a))) (q (q (w 0x1e06881fb0c8a 0x34432181d103f9 0x1e0008007034e 0x1c006c1ad0a69) (w 0xafc34a800101a2 0x199c0cc40078002 0x7ec0fc80a702c6 0x49c2de83c48043)) (q (w 0x840f881ed0262 0x860008007057e 0x415f814f0789 0x8601081a701d6) (w 0x1a52011c3850b5d 0x8600082bf0042 0x3a407381ed04b9 0x129400080070042))))) (q (q (q (q (w 0x5d43484001825e 0x861b38688800f 0x960b1813d03f1 0x140a019c2470b75) (w 0x78401a40378636 0x5a4173830a806b 0xd341a0403d81ce 0x77c0fd404582ea)) (q (w 0x118c13b84dc8097 0x1b631084da809b 0x12f203ac5d7093d 0x403cc31b0bae) (w 0x77c2ac408983de 0x24615884b2811f 0x196204dc2b70465 0xdac19e40a786da))) (q (q (w 0x2d605a81b2817f 0x197a06ec12901d5 0x175c2b540e5834e 0x17ac24340fd826a) (w 0x2dc21a410986da 0x4862d18450816f 0x2da091c0af0b41 0xb6a057c121015e)) (q (w 0xc7426740b781ea 0x9ca090c50d09f6 0x1824246412f876a 0x141418b84fe8277) (w 0x13bc18e84c8827b 0x58618e84d282a3 0x6f422180b10911 0x57c0c580ea8163)))) (q (q (q (w 0x15a006c00d092e 0xa5c16241678bae 0x125c31d816682d7 0x77c218416780f2) (w 0x14ac30a82ee82ef 0x179a0bdc15f0aa2 0x40618582ef0202 0x5f623a831708ed)) (q (w 0xb1409d802d02a1 0x10b41da840704e6 0x135c2b685dd085e 0xb60be813d0032) (w 0x60e272831709cd 0x177409d812f085d 0x5f4016829b01aa 0x60c056813d0032))) (q (q (w 0x18fc0b584f4805b 0xebc1d585150802 0x36c09d84d70a4a 0x63c0c1802d01a2) (w 0x7f42a880ad033a 0x51400c8131027a 0x17c417d81290c6e 0x125c0af861f0202)) (q (w 0xb60b385d700f2 0xb4094c63b092d 0x77c080402d80f2 0x125c0af855102f6) (w 0x6bc094812f8bae 0xb603c8167005a 0x9ba03cc29709c9 0x16dc224413b8326))))))))) (q (q (q (q (q (q (q (q (w 0x354070848f00f6 0x108c02b4145815a 0x77c0a981f882f7 0x76403b81c882fb) (w 0x5ec31d807480ef 0x3f606d80fc80eb 0x13da030c28100c1 0x110a0bdc4a30112)) (q (w 0x69c2f4418b8cca 0x18a4118801e831f 0x4cc2b9401f8032 0x9240ff8011066e) (w 0x125a008c42102da 0x3aa099c5d7041a 0xe6a047c08f031e 0x76403e84170b4a))) (q (q (w 0x13c4271856d0222 0x354068817b08e6 0x1f624b808900c6 0xe6c1ca80330315) (w 0x7642f584170796 0x138c2b685610222 0x5ec244847309e2 0x1f405684970112)) (q (w 0x83c2c4819e81a3 0xa6c1e58417072a 0x4440ec8109079a 0x11a4249848d090e) (w 0xbfc1ee83c28213 0x43410d818102e6 0x22c00b837506e6 0x1dc14d81cb011a)))) (q (q (q (w 0x141423b846103b2 0x15bc23840178636 0x86400b84ed09ce 0xeb41d283c90852) (w 0x7c084801784e6 0xc8c06880df01c2 0x175c03e80ad092e 0x1f624b808901fa)) (q (w 0xcc22180b10cc9 0x105c1e5839b072a 0x15840ec85eb0222 0x11cc27884e30ada) (w 0x125c044817b0912 0x10dc06181088067 0x5a045c46908a2 0x4400f808b015e))) (q (q (w 0xf4191803300c2 0x187c03e84970bae 0x1f42c5808f070e 0x4cc1c3803d0c3e) (w 0x4603a802d0bae 0x13fa00bc3190995 0x4ec31b401f82c2 0x175c09781010be2)) (q (w 0x440af8135005a 0x46008863b00ea 0x1632016c02f0465 0x22425c402f87fe) (w 0x13cc18884ee8067 0x462f98010807b 0x3aa030c15703fd 0x188c07540758c32))))) (q (q (q (q (w 0x22e06d814480fb 0x11fa046c033092d 0x10e202dc04700b6 0x33c301408f8196) (w 0x33422a40af894a 0x129406084808163 0x23e04784528187 0x10141eb8515064d)) (q (w 0xc941f340cb8816 0x32e06582c90652 0x34625580c10915 0x3f625d83170979) (w 0x3f2080c36b0ba1 0x50a084c5f30846 0x1792086c15b01de 0x5c27c41118312))) (q (q (w 0xc5c18e84cc802f 0xc5c2464017802e 0x334219412f8916 0xc4c2804133819e) (w 0xec425b413b8cf2 0x14c24084bd0966 0x11741fc8488828b 0x2e4252400b8016)) (q (w 0x18c0088481028a 0xa9413f828108aa 0xd9c1b5826904de 0xd7a031c291070a) (w 0x3242214161869a 0x122064c13308ba 0xc742554049872e 0xbac0da4133894e)))) (q (q (q (w 0x19e409d84cc82db 0xeb41e4854082e7 0x7042c2860682f7 0x6260df80608303) (w 0x30606085390b69 0x23e064808f0951 0xc05684190015 0xf240ea81c88007)) (q (w 0x48c0fd83ad094a 0xb4c029819108aa 0xabc134826f0502 0xaa4153846b06f6) (w 0x1804240808302e2 0x15d2005c4b704be 0x3261a982a5055e 0x51413582710181))) (q (q (w 0x180424084a50186 0x12f410784b904be 0x5e2060c4b3096e 0x125c085800302be) (w 0x1004044841b039a 0xff41fb80c1072e 0x12e417984bd0af2 0xddc1bd834b0546)) (q (w 0x1204041800b0192 0xd0c19e860102e2 0xa4412f84b70966 0x40c136400380c6) (w 0x18e18c85028017 0x87c2d540c189a2 0x88c16340c9844a 0xfdc1da84010142)))))) (q (q (q (q (q (w 0x286064828b07fa 0x150c16a8131066d 0x3260d8816303fe 0xbac06486670681) (w 0xbca064c1b106c2 0x740514103865a 0x96c02183da8217 0x93c096859a8247)) (q (w 0x1a4021809e825b 0x4254404380aa 0x1560d481988003 0xbca0a2c1e50ba9) (w 0x10ea0bcc4bd06d2 0xc1c0f3401d803a 0x63e18b84f08317 0x64613c805904c5))) (q (q (w 0x194a025c0db0095 0xc42b44193835a 0x113c02c810a832f 0x2b407080df086a) (w 0x4e60dd81388217 0x67e1e8841d0b31 0x1408d817f0aed 0x7dc021806901f2)) (q (w 0x160f980a300d6 0x12a2021c08309d1 0x14f403b4047808e 0x109c082852c8343) (w 0x9fc1fd80648353 0xc5c1808178835b 0x5e625d855b01fa 0x6ce1c2830d05e5)))) (q (q (q (w 0x122c27780bb08bd 0x122405c80468373 0x13ca023c05b08ba 0x6b41b1404d809a) (w 0x6b6308848880b7 0x6ee1c2834f06fd 0xe14053865b0005 0x6741a2841e8007)) (q (w 0x2b42a640a780fa 0x6bc00184d7014e 0xe0c14881bb00fa 0xe1c2819306fe) (w 0x3bc0a182f3022d 0x3ac03ec38502ae 0xe00181e103ba 0xc22053c1a70c95))) (q (q (w 0x1544053813f070a 0x64c07581a70c62 0x15a053c00302de 0x29c3068307060a) (w 0x6f2001c4c10006 0x5740c2805500be 0x6bc0fd81ff0a7e 0x19bc0694055815a)) (q (w 0x3140ae80270832 0x1560568055018e 0x125c001c0030a45 0x7e4054857e80af) (w 0x15202fc15303fe 0x130a02ac0ad02ee 0x5f415b856d068e 0x6c43118055039e))))) (q (q (q (q (w 0x5a053c1530a86 0x50c07a838505ee 0x29c0a98543024e 0x59424940a78006) (w 0x59424040a988fa 0x3162bf801900be 0x31423a831d08d9 0x3c03840c582fa)) (q (w 0x9840c3819504e2 0xcdc30583450d22 0xac114856d01c6 0x3d405480c5056e) (w 0x15fc02a81430032 0x17c0e781270262 0x150c311817d03fe 0x29c0a980e70362))) (q (q (w 0x135429d845a801f 0xae15b82bb00ba 0x3e25c800f0005 0x8c001c0030971) (w 0x15400780ea80ab 0x3c02a807480bb 0x7b400a819680bf 0x3ac0c9807d02de)) (q (w 0x4d402b82bb057a 0x5602a84b9001e 0x66c05580d700c9 0x15a403e816f03da) (w 0x6c402e819301de 0x15402f80150006 0x2242504003801e 0x56001808c801f)))) (q (q (q (w 0x95202ac22b0965 0xd9202bc1ab069a 0x7fa02ec1b70506 0x12fa02fc0e102ba) (w 0xe6407540658cba 0x1d606a865480e3 0x5c402981a10b41 0x14e0d886630336)) (q (w 0x5d409c85b30cc5 0x226122805480fb 0x16e42eb80c9001d 0x198c00883870676) (w 0xba007c1670022 0x6c4191817500ca 0x63412a858c814f 0x6c40538543030a))) (q (q (w 0x3ac07b8024814f 0x3c00880a70362 0x18b2007c167092e 0x3c0b480110bae) (w 0x42007c5f302ce 0x188c31940258362 0x193c11780e2814f 0x6642c385b900de)) (q (w 0x1544009818d03b6 0x440af802503fe 0x12dc05a846a8027 0x12e40428481051a) (w 0x6419b82350556 0x49c2bf81310a96 0x29c00980eb02fa 0x4e0af80250aa2))))))) (q (q (q (q (q (q (w 0x3a407385d700e1 0x12cc044815f0026 0x1052007c167001e 0x4e00a80e5059a) (w 0x3e00780910029 0x422012c21d0275 0x9d420f406f86aa 0x21600a801080e3)) (q (w 0x22604282ad0021 0x11ba053c61d0109 0x17b415780db0216 0x148c00840a9815a) (w 0xe0c0d4832e8157 0x17d416682d10026 0x2d61b484dd0602 0x4e00981d3084d))) (q (q (w 0x1752062c313001d 0x69416c40c783ba 0x27428a84fb017e 0x2a413c8059075e) (w 0x13a434f84630892 0x38406d80df015a 0x130406280b50026 0xabc0538089001e)) (q (w 0x44055808505a2 0xd42d380ea8027 0x160c1ab819d05c2 0xc64230403584f2) (w 0x3c1d78515006a 0x2a402c845a806b 0x27606f80ad0146 0xd141be816f0701)))) (q (q (q (w 0x224007809d006a 0xb3416880a701be 0x441c280ab010a 0xabc00786710026) (w 0x31c00980850022 0xb341c280ab004a 0x214008801300c6 0x29c007801d001e)) (q (w 0x7f2008c08501c2 0x1a3400881630c4a 0xc840064013801e 0x3600780110026) (w 0x2da009c321001d 0x4840088619001a 0x125c006800f043a 0xc44284400d8026))) (q (q (w 0x1422009c4ff0023 0x84006401d8626 0x4ac02280ea8043 0x341e081b103fe) (w 0xd618e84ba804b 0x3401285ad001e 0x3c10e8120804b 0x340d8803880c7)) (q (w 0xe415785d68073 0x1dc0e5817103ea 0xeb407a83c9092e 0x123c03d81d900a6) (w 0x3c23c808b0a12 0x354056800d0aae 0xc4c031802501b6 0x23401cc021001e))))) (q (q (q (q (w 0x340a0854280a7 0xc406c846a80c7 0x18c05680a50a62 0x8dc17e854903fe) (w 0x12e426184bf097a 0x8740cd807d0bae 0x8400681b1001e 0x14c01c80030c76)) (q (w 0x8dc17e853080c7 0x130c25f84bd08d6 0x5f429f80ad0972 0x6c4007807d01d6) (w 0x18c0778021001a 0x175c02980390c76 0xe01c80530006 0xba00ac0150bad))) (q (q (w 0x3ac00681b100ae 0x86001816302d2 0xc0b181690ccd 0xe6022800c805f) (w 0x4c419b803b0495 0xe4075857f03fe 0x154407d80150c5a 0x3c10e800d0362)) (q (w 0xc019849702be 0x7fc06a8030802b 0x3c10e815f00be 0x340d880150006) (w 0xc0af80208063 0xc42f14021805e 0x842a181270006 0x7b4346802f801a)))) (q (q (q (w 0x9406d80fb001e 0x150c0c28003002a 0x185a007c00d0042 0x66400a802500ea) (w 0xc600681b1001e 0xbac075818d00b5 0x9406a80030062 0x6640108543002a)) (q (w 0x5600681b1001e 0x54073802f0b19 0x6c4001800f0cba 0x362528003801a) (w 0x6e2007c11101d5 0x13bc05680d10312 0x861a78422802b 0xe1417a80f101d5))) (q (q (w 0xbe18984be804b 0x1a5c01a8021004a 0x282010c321092e 0x13fc00a82970106) (w 0x1a5c1a6834b01d6 0x48427284ef05ea 0xad41c2802100ca 0xaf415d8481055e)) (q (w 0xc8424b831d0626 0x149a00ac319097a 0x12ca010c1d702f6 0x25a00ac2bb002a) (w 0x16c2012c087012a 0xcca018c0410262 0x134a019c337020a 0x21c04b4039852e)))))) (q (q (q (q (q (w 0xe601c84c68077 0x106268831d09f9 0x11617980dd05f1 0x14e25783110955) (w 0x11202bc15b0671 0x2cc252405b8b5e 0xcdc0aa829880bf 0x3ac16582b1060e)) (q (w 0xbca031c2b102e6 0xe140758063060a 0x196158817280c7 0x19401983770679) (w 0xce03182cb070a 0xe1434b837705e5 0x7a2019c0f30066 0x18e01981f10b82))) (q (q (w 0x5ca02fc05f08d5 0x5ca031c2b100c6 0x18c1c182b1060a 0x156a032c3850066) (w 0xd3c03280eb0cae 0xe1401980630702 0x5c078849680c7 0xc6425e4065878a)) (q (w 0xc0403bc4b300eb 0x3a407381e90706 0x18c1c280330562 0x3ac007864c80f7) (w 0x18c1c28033060e 0x190424b400f80f6 0x159408182df078a 0x15f42c08337066a)))) (q (q (q (w 0x1ec00783830b62 0xe1401982b100c6 0x18e13c819e801f 0x242007c003001d) (w 0x1ee356802f805e 0x1ec032c06502e5 0x17240b9407b8562 0x51403d80eb0316)) (q (w 0x3c1c280330562 0xce02f8480801f 0xfcc13282210a31 0x17e1d58401075e) (w 0x48a03dc65d06a5 0x2f421d407d8416 0x21e29985c2810b 0x22617585d306c9))) (q (q (w 0x3aa045c5890965 0x1312046c12d02c2 0x1ec0b940918ce2 0x3c1588385002e) (w 0xe14007835280f7 0xac401a84b2812b 0x134c11e84c6806b 0xcc09480978642)) (q (w 0xab4158800f094a 0x125a019c0350902 0x39c0d9403580ae 0x924007838500b6) (w 0x12cc179807480b7 0xac41c2833100eb 0x286158824c813b 0x28403ac32d00e9))))) (q (q (q (q (w 0x286158838500ba 0x1d6158838500e9 0x2860508249005d 0x104a02dc05b00f5) (w 0x276158824d013a 0xd7404e81b501d5 0x1ec02d82cf0d2e 0x1d41b2405b8356)) (q (w 0xea03ac2cf00b6 0x60401981eb009e 0xacc17680e901ce 0xb44165800f055a) (w 0x16c16783650142 0x284027403b80ea 0xb3c02d8363069a 0x3c0258024809f))) (q (q (w 0x3ac16882cb0566 0xec174834d055a 0xb3c02d836306ca 0x14fc0194025809e) (w 0x3c159834d004a 0xb3c02d836305a2 0x151a012c00f0a46 0x17c05182270446)) (q (w 0x5a019c05904ee 0x125a01dc17305ca 0x2c425c404b8636 0x16e14180ec809f) (w 0x12e202fc0c30971 0x33c2524075815e 0x13ba03dc43b0972 0x1f4035409d831e)))) (q (q (q (w 0x109a03ec21300d2 0xb742e7811f024a 0xb7c07a81008143 0x29e00a82c0814b) (w 0x2a604f850f03e5 0x1202030c1c100c1 0xacc055c4a50172 0x2ac22a40af88aa)) (q (w 0x2ce00180ae8157 0x2d624d80cd0929 0x115405a804f0001 0xa12000c0030166) (w 0x13e00180af002a 0x9c31580ff028d 0x2bc023808f02b2 0x60018001009e))) (q (q (w 0x6c0a3807500bd 0x129401f8084808f 0x9416b84810126 0x1cc02880470566) (w 0xecc1b28107020a 0x2b407380e90302 0x1a1a01fc001038a 0x6c030805f004e)) (q (w 0x401f8283015a 0x2b400d806100f6 0x6000803f0506 0x6c0e280ef0421) (w 0xfe342801a804f 0x120402980210025 0x184c25b803d070a 0x8a402b80190006)))))))) (q (q (q (q (q (q (w 0x6c01380a7007e 0x4a013c3850d12 0x9c401e805300ce 0x55c082800b06ca) (w 0x184c013814902b6 0x71400084b70036 0xa0c044802e8003 0x192000c001004a)) (q (w 0xd4090400b8562 0xac400580a50cfa 0x4142400b804a 0x156a000c00b002a) (w 0x600085cb02da 0xdca009c63b0095 0x10a414b83850c7a 0x9e00681d70806))) (q (q (w 0x4046830f0099 0x9c403684d7046a 0x2c401382c5058e 0xb0c1438015001a) (w 0xe143534027852e 0xd615c8480805f 0xb2201ec63b0035 0x2940b9403f84ee)) (q (w 0x2ec01940478242 0xeac021809e8067 0x13614380bb073e 0x10e1438043091d) (w 0xb1408d80f9021d 0x5fc1e8840103ee 0x27c054820b0756 0x1ac03480430b3e)))) (q (q (q (w 0x9f424780bb009a 0x452021c003095e 0x18ec026c119029e 0xd4c02b8370809f) (w 0x175c1148343067a 0xdac2ad81790966 0x13402780fd0226 0x12dc010800c80a3)) (q (w 0xdac2c384810136 0x3f40bc84c300a2 0x156c2c484b9009a 0xdc2010c4b3009e) (w 0xd0c19e83530002 0x8400c82330136 0x5e407e836b0226 0xc74259804d009e))) (q (q (w 0x1e200cc04f0976 0x8601c801f063a 0x12d2026c2350405 0x9dc25a404f802a) (w 0x14625c801508aa 0x10606080a50081 0x14e04880a509b1 0x125c17a85c701d5)) (q (w 0x2c046867d002e 0x9c41c282790082 0xac40298047004a 0x294230400b802a) (w 0x115c18e831908be 0x2e02882b10016 0xf5c1da83a30009 0xfc2cf840b0102))))) (q (q (q (q (w 0x960eb8424800b 0x124200fc021003e 0x8625884d10066 0x1201fc08702d5) (w 0x68c2408513009a 0x12d4005848100b2 0x1640214041802a 0x12d40208043891e)) (q (w 0x68c00580cb002a 0x28400984e68083 0x13a402c8005046a 0x5425a8041090e) (w 0x4e0d1800b0196 0x20c10182350b3d 0x4bc02c80418a26 0x5425a80430d5a))) (q (q (w 0x60a026c1a30196 0x4c02684e90d5a 0x4e0d1800b0196 0x1360d680250925) (w 0x16402640418082 0x104021404d896a 0x1340d180cb096a 0x2c260800d0026)) (q (w 0x2403e4041802a 0xe84040802b04ca 0x1094054820307e2 0x75c11a83d107a6) (w 0x13b427480050b86 0x4c0268041090e 0x12d400681a30196 0x29c00584c1002a)))) (q (q (q (w 0xafc35680468027 0x92015c2bf00ee 0x7a012c4d30072 0x9419084970c76) (w 0x4c00682bf0056 0x8426f40138982 0x95c12c8070803f 0x241c883ef04a6)) (q (w 0x20403f819104ca 0x18c2ca80a307e2 0x133c00282350406 0x32c02780590066) (w 0x34240801f0346 0x4c14382b70572 0x12e4001800b002a 0x3406684b8800b))) (q (q (w 0x115404a80050013 0x125a009c023000b 0x1a2c002401f8a3e 0x141c282948043) (w 0xae32e8004804b 0xe624b80970abd 0x1412020c31109d1 0x12c2b584e7004e)) (q (w 0x3ac0a780210c76 0x8600280010046 0x4f427f802f0021 0x5ac16282910062) (w 0x13ca008c0050016 0x274277802f0622 0x144c28d80108087 0xbc020401180b2)))))) (q (q (q (q (q (w 0x10c008818309ca 0x14000802301d6 0x4600a84b50042 0xe432e82f5002d) (w 0x4400782b1008e 0xe14000802301d6 0x16b4022400f800a 0xec16c4011870a)) (q (w 0x4c15b80050022 0xcc2594011801e 0x4426c81510266 0x5400782b7055a) (w 0x1a32008c481001f 0xf5c0fb8149077a 0x19fc162819d0816 0xd2c01885290522))) (q (q (w 0x140058015070a 0x9c015801c8043 0x4c0758021029e 0xacc00680050002) (w 0x4415984b90022 0xef400f84ce803b 0x7dc0e781490b9a 0x67420583d703e6)) (q (w 0x14a4148867f058a 0x541c2834b0062 0x2e26480050016 0x2c269814f004d) (w 0x4c075801d0992 0xacc00680050002 0x3c01a84b70022 0x417a80248017)))) (q (q (q (w 0x48433e82b9092e 0xe14005855d002e 0x3c352800f000a 0x22005c0ab000b) (w 0xc00580050566 0x6417c400588aa 0xf40024009870a 0x3600c810c8017)) (q (w 0x3407585f706a5 0x6c003855b070a 0x3f2003c00b000a 0x8c075855b005e) (w 0x1e00580070002 0x1c15b8009002d 0x2604a80078016 0x174075802f0075))) (q (q (w 0x14004800100b6 0x1c15682b1008e 0x12cc19081288003 0x8ac123802c800b) (w 0x1404c863b0002 0x9d42ed84b4800b 0x1428e400784e2 0x26000806e800b)) (q (w 0x1302005c0010be5 0x1600280098012 0x411580290465 0x3e00085d6801b) (w 0x1202000c00100a9 0x3c07e4005800a 0x12009c1290023 0x1ab42114005801a))))) (q (q (q (w 0x14740044005800a 0xdb40058352801b 0x5e18d84ac802b 0x52c0a681370091) (w 0x75c033803f0816 0x139c08e8505058a 0xc0098007002e 0x14009800b0636)) (q (w 0x4c2508037002a 0x22c0064005800a 0x16002821d000f 0x1ec28e82470001) (w 0x240028007043a 0x4a000c21d0006 0x19740084003842a 0x1da000c0010006))) (w 0x1001e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2400128 : (runProg 5 (evenMask 217) (s2400128,get4 s2400128 0) p2400128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h29 h31 h55 h57 h61 h95 h97 h105 h113 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u91 := (R u97 (R Z4037 u27 27) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u121 := (R u97 (R Z4098 u57 57) 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have good : Claims4 f s2400128 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3758,(R u1 Z9 1)⟩,⟨(R u29 Z632 29),Z2256,(R u97 Z3968 97),(R u29 Z632 29)⟩,⟨(R u82 Z1000 82),Z2781,Z4158,(R u82 Z1000 82)⟩,⟨(R u18 Z1308 18),(R Z3226 u128 128),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨Z314,(R u55 Z1964 55),Z3861,Z314⟩,⟨(R (R Z748 u31 31) u47 47),Z2345,Z4030,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R u63 (R u55 Z2826 55) 63),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1412,Z3434,Z1412,Z1412⟩⟩,⟨⟨(R u1 Z408 1),Z2031,Z3908,(R u1 Z408 1)⟩,⟨Z787,Z2430,(R u97 Z4100 97),Z787⟩,⟨(R Z1176 u95 95),(R (R u121 (R (R Z2962 u105 105) u113 113) 121) u123 123),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1438,Z3553,Z1438,Z1438⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z2191 u47 47) u59 59),Z3935,(R u91 Z548 91)⟩,⟨Z823,Z2647,Z4123,Z823⟩,⟨Z1222,(R (R Z3119 u123 123) u128 128),Z1222,Z1222⟩,⟨Z1541,Z3637,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 Z1810 34),Z3763,(R u1 Z101 1)⟩,⟨Z671,(R (R Z2299 u47 47) u61 61),Z3972,Z671⟩,⟨Z1021,(R (R Z2802 u102 102) u114 114),Z4164,Z1021⟩,⟨(R u82 Z1323 82),Z3317,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z335,Z1993,Z3874,Z335⟩,⟨Z759,(R (R Z2380 u102 102) u106 106),Z4070,Z759⟩,⟨(R u82 Z1109 82),(R u55 Z2869 55),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u91 Z1423 91),Z3458,(R u91 Z1423 91),(R u91 Z1423 91)⟩⟩,⟨⟨(R u1 Z423 1),Z2057,Z3914,(R u1 Z423 1)⟩,⟨Z794,(R (R Z2460 u47 47) u64 64),Z4105,Z794⟩,⟨Z1182,(R (R Z2990 u50 50) u57 57),Z1182,Z1182⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z3591,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨Z588,(R (R (R Z2217 u99 99) u105 105) u123 123),Z3940,Z588⟩,⟨(R u82 Z907 82),Z2682,Z4129,(R u82 Z907 82)⟩,⟨Z1226,(R u127 Z3152 127),Z1226,Z1226⟩,⟨(R Z1547 u93 93),Z3644,(R Z1547 u93 93),(R Z1547 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u34 Z1906 34),Z3816,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z713,Z2329,Z3979,Z713⟩,⟨(R u29 Z1038 29),(R u63 (R u55 Z2811 55) 63),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u91 Z1370 91),Z3327,(R u91 Z1370 91),(R u91 Z1370 91)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z2009 u99 99) u119 119),Z3881,(R (R Z348 u67 67) u69 69)⟩,⟨Z779,(R u127 Z2416 127),Z4077,Z779⟩,⟨(R u82 Z1120 82),Z2901,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u91 Z1427 91),Z3464,(R u91 Z1427 91),(R u91 Z1427 91)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z2065,Z3919,(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z806,Z2470,Z4112,Z806⟩,⟨Z1191,Z3004,Z1191,Z1191⟩,⟨(R u29 Z1501 29),Z3614,(R u29 Z1501 29),(R u29 Z1501 29)⟩⟩,⟨⟨Z615,Z2223,Z3951,Z615⟩,⟨Z950,(R (R Z2699 u100 100) u114 114),Z4136,Z950⟩,⟨Z1235,(R (R Z3198 u61 61) u64 64),Z1235,Z1235⟩,⟨Z1617,Z3716,Z1617,Z1617⟩⟩⟩,⟨⟨⟨Z300,(R u34 Z1923 34),Z3849,Z300⟩,⟨Z724,Z2333,Z4023,Z724⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),(R u63 (R u55 Z2820 55) 63),(R (R (R Z1075 u69 69) u81 81) u93 93),(R (R (R Z1075 u69 69) u81 81) u93 93)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z3375,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩⟩,⟨⟨Z387,Z2020,Z3903,Z387⟩,⟨Z783,(R u127 Z2424 127),(R u97 Z4086 97),Z783⟩,⟨(R u55 Z1139 55),(R (R Z2910 u119 119) u128 128),(R u55 Z1139 55),(R u55 Z1139 55)⟩,⟨Z1432,Z3491,Z1432,Z1432⟩⟩,⟨⟨Z519,(R u34 Z2125 34),Z3929,Z519⟩,⟨Z817,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z4118,Z817⟩,⟨Z1214,(R (R Z3094 u59 59) u64 64),Z1214,Z1214⟩,⟨(R u29 Z1510 29),Z3620,(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨Z622,Z2233,Z3957,Z622⟩,⟨(R u18 Z982 18),(R (R (R Z2752 u101 101) u113 113) u119 119),Z4153,(R u18 Z982 18)⟩,⟨(R u18 Z1290 18),Z3221,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3735,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1763,Z3759,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u29 Z634 29),Z2268,Z3969,(R u29 Z634 29)⟩,⟨(R u82 Z1007 82),Z2783,Z4160,(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R Z3227 u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z317,(R u55 Z1968 55),Z3866,Z317⟩,⟨(R (R Z749 u31 31) u47 47),Z2371,Z4033,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z1095 18),Z2859,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1413,Z3439,Z1413,Z1413⟩⟩,⟨⟨(R u1 Z411 1),Z2034,Z3909,(R u1 Z411 1)⟩,⟨Z788,Z2435,(R u97 Z4102 97),Z788⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R u121 (R (R Z2964 u105 105) u113 113) 121) u123 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1439,Z3559,Z1439,Z1439⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z2193 u47 47) u59 59),Z3936,(R u91 Z557 91)⟩,⟨Z825,(R Z2670 u50 50),Z4124,Z825⟩,⟨Z1223,(R (R Z3120 u123 123) u128 128),Z1223,Z1223⟩,⟨Z1542,Z3639,Z1542,Z1542⟩⟩⟩,⟨⟨⟨Z146,(R u34 Z1812 34),Z3764,Z146⟩,⟨Z694,(R (R Z2300 u47 47) u61 61),Z3975,Z694⟩,⟨Z1023,(R (R Z2804 u102 102) u114 114),Z4167,Z1023⟩,⟨(R u82 Z1325 82),Z3318,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z336,(R (R (R Z2005 u99 99) u101 101) u119 119),Z3875,Z336⟩,⟨Z768,(R (R Z2381 u102 102) u106 106),Z4073,Z768⟩,⟨(R u82 Z1113 82),Z2878,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u91 Z1424 91),Z3460,(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨Z460,(R (R Z2059 u100 100) u102 102),Z3916,Z460⟩,⟨Z795,Z2463,Z4108,Z795⟩,⟨Z1184,(R u121 Z2992 121),Z1184,Z1184⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z3595,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨Z590,(R (R (R Z2220 u99 99) u105 105) u123 123),(R u97 Z3948 97),Z590⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2691,Z4131,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1227,(R u127 (R u121 Z3161 121) 127),Z1227,Z1227⟩,⟨(R Z1548 u93 93),Z3691,(R Z1548 u93 93),(R Z1548 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u34 Z1916 34),Z3823,(R u1 Z195 1)⟩,⟨Z715,Z2330,Z3980,Z715⟩,⟨Z1053,(R u63 (R u55 Z2814 55) 63),Z1053,Z1053⟩,⟨(R u91 Z1375 91),Z3328,(R u91 Z1375 91),(R u91 Z1375 91)⟩⟩,⟨⟨Z353,(R (R (R Z2010 u99 99) u101 101) u119 119),Z3895,Z353⟩,⟨Z780,(R u127 Z2418 127),(R u97 Z4080 97),Z780⟩,⟨(R u82 Z1121 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u91 Z1428 91),Z3465,(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨Z512,(R (R Z2089 u33 33) u57 57),Z3925,Z512⟩,⟨Z811,Z2474,Z4113,Z811⟩,⟨Z1210,(R (R Z3017 u106 106) u114 114),Z1210,Z1210⟩,⟨(R u29 Z1502 29),Z3616,(R u29 Z1502 29),(R u29 Z1502 29)⟩⟩,⟨⟨Z617,Z2224,Z3952,Z617⟩,⟨(R u91 Z952 91),(R (R (R Z2747 u101 101) u113 113) u119 119),Z4137,(R u91 Z952 91)⟩,⟨(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R Z3200 u61 61) u64 64),(R (R (R Z1259 u17 17) u27 27) u57 57),(R (R (R Z1259 u17 17) u27 27) u57 57)⟩,⟨(R (R Z1629 u31 31) u64 64),Z3719,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z308,(R u34 Z1924 34),Z3854,Z308⟩,⟨Z735,Z2339,Z4025,Z735⟩,⟨(R u18 Z1087 18),(R u63 (R u55 Z2821 55) 63),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),Z3395,(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩⟩,⟨⟨Z388,Z2025,(R u97 Z3905 97),Z388⟩,⟨Z784,(R u127 Z2425 127),(R u97 Z4092 97),Z784⟩,⟨(R u55 Z1145 55),(R u121 Z2945 121),(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨Z1433,Z3495,Z1433,Z1433⟩⟩,⟨⟨Z525,(R u34 Z2135 34),Z3930,Z525⟩,⟨Z819,(R (R (R Z2642 u113 113) u119 119) u123 123),Z4119,Z819⟩,⟨Z1215,(R (R Z3096 u59 59) u64 64),Z1215,Z1215⟩,⟨Z1538,Z3632,Z1538,Z1538⟩⟩,⟨⟨Z625,Z2236,Z3959,Z625⟩,⟨(R u18 Z984 18),Z2753,Z4154,(R u18 Z984 18)⟩,⟨(R u18 Z1297 18),Z3222,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3739,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z1769 u33 33),Z3760,(R u1 Z89 1)⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R (R Z2271 u100 100) u106 106),Z3970,(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R u82 Z1009 82),Z2788,Z4161,(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),(R u127 Z3255 127),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z320,(R u55 Z1974 55),Z3868,Z320⟩,⟨Z755,(R (R Z2376 u102 102) u106 106),(R u97 Z4066 97),Z755⟩,⟨(R u82 Z1103 82),(R u55 Z2865 55),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1414,Z3452,Z1414,Z1414⟩⟩,⟨⟨(R u1 Z420 1),Z2045,Z3912,(R u1 Z420 1)⟩,⟨Z790,(R (R Z2458 u47 47) u64 64),Z4103,Z790⟩,⟨(R (R Z1179 u95 95) u119 119),Z2965,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1440,Z3561,Z1440,Z1440⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z2195 u47 47) u59 59),Z3938,(R (R Z560 u67 67) u73 73)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2678,Z4127,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1224,(R (R Z3122 u123 123) u128 128),Z1224,Z1224⟩,⟨Z1545,Z3641,Z1545,Z1545⟩⟩⟩,⟨⟨⟨Z158,(R u34 Z1814 34),Z3794,Z158⟩,⟨Z695,(R (R Z2324 u101 101) u105 105),Z3976,Z695⟩,⟨(R u29 Z1025 29),(R (R Z2805 u102 102) u114 114),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u82 Z1332 82),Z3321,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z346,(R (R (R Z2007 u99 99) u101 101) u119 119),Z3878,Z346⟩,⟨Z777,(R u127 Z2411 127),Z4074,Z777⟩,⟨(R u82 Z1115 82),Z2897,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u91 Z1425 91),Z3462,(R u91 Z1425 91),(R u91 Z1425 91)⟩⟩,⟨⟨(R Z484 u2 2),(R (R Z2060 u100 100) u102 102),Z3917,(R Z484 u2 2)⟩,⟨Z796,Z2465,Z4109,Z796⟩,⟨Z1187,(R u121 Z2995 121),Z1187,Z1187⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z3596,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨Z596,(R (R Z2221 u99 99) u123 123),Z3949,Z596⟩,⟨Z917,(R (R Z2696 u100 100) u114 114),Z4132,Z917⟩,⟨Z1228,(R u127 (R u121 Z3162 121) 127),Z1228,Z1228⟩,⟨(R Z1551 u93 93),Z3703,(R Z1551 u93 93),(R Z1551 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u34 Z1917 34),Z3830,(R u1 Z200 1)⟩,⟨Z719,Z2331,Z4019,Z719⟩,⟨(R (R (R Z1070 u69 69) u81 81) u93 93),(R u63 (R u55 Z2815 55) 63),(R (R (R Z1070 u69 69) u81 81) u93 93),(R (R (R Z1070 u69 69) u81 81) u93 93)⟩,⟨(R u91 Z1381 91),Z3337,(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨Z377,Z2011,Z3896,Z377⟩,⟨Z781,(R u127 Z2420 127),(R u97 Z4082 97),Z781⟩,⟨Z1129,(R (R Z2907 u119 119) u128 128),Z1129,Z1129⟩,⟨(R u91 Z1429 91),Z3467,(R u91 Z1429 91),(R u91 Z1429 91)⟩⟩,⟨⟨Z513,(R u34 Z2119 34),(R u97 Z3927 97),Z513⟩,⟨Z813,Z2479,Z4114,Z813⟩,⟨Z1212,Z3071,Z1212,Z1212⟩,⟨(R u29 Z1503 29),Z3618,(R u29 Z1503 29),(R u29 Z1503 29)⟩⟩,⟨⟨Z618,Z2229,Z3955,Z618⟩,⟨(R u91 Z961 91),(R (R Z2748 u113 113) u119 119),Z4139,(R u91 Z961 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z3201 u61 61) u64 64),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z1630 u31 31) u64 64),Z3724,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z309,Z1958,Z3858,Z309⟩,⟨(R Z746 u47 47),Z2341,Z4028,(R Z746 u47 47)⟩,⟨(R u18 Z1089 18),(R u63 (R u55 Z2823 55) 63),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1394,Z3420,Z1394,Z1394⟩⟩,⟨⟨Z399,Z2026,Z3906,Z399⟩,⟨Z785,(R u127 Z2427 127),(R u97 Z4094 97),Z785⟩,⟨(R Z1150 u31 31),(R (R u121 (R (R Z2959 u105 105) u113 113) 121) u123 123),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1436,Z3496,Z1436,Z1436⟩⟩,⟨⟨Z530,(R u34 Z2137 34),Z3931,Z530⟩,⟨Z820,(R (R (R Z2645 u99 99) u119 119) u123 123),Z4120,Z820⟩,⟨Z1216,Z3112,Z1216,Z1216⟩,⟨Z1539,Z3633,Z1539,Z1539⟩⟩,⟨⟨(R u29 Z628 29),Z2242,Z3960,(R u29 Z628 29)⟩,⟨(R u82 Z997 82),Z2755,Z4156,(R u82 Z997 82)⟩,⟨(R u18 Z1303 18),(R Z3224 u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3741,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u34 Z1800 34),Z3762,(R u1 Z99 1)⟩,⟨(R (R (R Z670 u69 69) u73 73) u93 93),Z2276,Z3971,(R (R (R Z670 u69 69) u73 73) u93 93)⟩,⟨(R u82 Z1012 82),Z2794,Z4163,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z334,(R u55 Z1977 55),Z3873,Z334⟩,⟨Z757,(R (R Z2377 u102 102) u106 106),Z4067,Z757⟩,⟨(R u82 Z1107 82),(R u55 Z2866 55),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u91 Z1421 91),Z3456,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R u1 Z421 1),Z2047,Z3913,(R u1 Z421 1)⟩,⟨Z792,(R (R Z2459 u47 47) u64 64),Z4104,Z792⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2989 u50 50) u57 57),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z3589,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨Z587,Z2203,Z3939,Z587⟩,⟨(R u82 Z906 82),Z2680,Z4128,(R u82 Z906 82)⟩,⟨Z1225,(R u127 (R u121 Z3151 121) 127),Z1225,Z1225⟩,⟨Z1546,Z3642,Z1546,Z1546⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1866,Z3814,(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z700,(R (R Z2327 u101 101) u105 105),Z3977,Z700⟩,⟨(R u29 Z1037 29),(R u63 (R u55 Z2808 55) 63),(R u29 Z1037 29),(R u29 Z1037 29)⟩,⟨(R u91 Z1369 91),Z3325,(R u91 Z1369 91),(R u91 Z1369 91)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z2008 u101 101) u119 119),Z3879,(R (R Z347 u67 67) u69 69)⟩,⟨Z778,(R u127 Z2414 127),Z4075,Z778⟩,⟨(R u82 Z1119 82),Z2898,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u91 Z1426 91),Z3463,(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),(R (R Z2063 u100 100) u102 102),Z3918,(R (R (R Z509 u66 66) u73 73) u106 106)⟩,⟨Z797,Z2466,Z4110,Z797⟩,⟨Z1190,(R u121 Z2998 121),Z1190,Z1190⟩,⟨Z1500,Z3613,Z1500,Z1500⟩⟩,⟨⟨Z598,(R (R (R Z2222 u99 99) u105 105) u123 123),Z3950,Z598⟩,⟨(R u91 Z948 91),(R (R Z2697 u100 100) u114 114),Z4135,(R u91 Z948 91)⟩,⟨Z1231,(R u127 Z3164 127),Z1231,Z1231⟩,⟨Z1606,Z3706,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),(R u34 Z1918 34),Z3848,(R Z270 u2 2)⟩,⟨Z720,Z2332,(R u97 Z4021 97),Z720⟩,⟨(R (R (R Z1074 u69 69) u81 81) u93 93),(R u63 (R u55 Z2817 55) 63),(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z3339,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨Z378,Z2019,Z3897,Z378⟩,⟨Z782,(R u127 Z2422 127),(R u97 Z4084 97),Z782⟩,⟨(R u55 Z1133 55),(R (R Z2909 u119 119) u128 128),(R u55 Z1133 55),(R u55 Z1133 55)⟩,⟨(R u91 Z1430 91),Z3488,(R u91 Z1430 91),(R u91 Z1430 91)⟩⟩,⟨⟨Z517,(R u34 Z2122 34),Z3928,Z517⟩,⟨Z815,(R Z2487 u128 128),Z4115,Z815⟩,⟨Z1213,(R (R Z3092 u59 59) u64 64),Z1213,Z1213⟩,⟨(R u29 Z1504 29),Z3619,(R u29 Z1504 29),(R u29 Z1504 29)⟩⟩,⟨⟨(R u29 Z621 29),Z2230,Z3956,(R u29 Z621 29)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2750 u101 101) u119 119),Z4140,(R (R Z966 u67 67) u81 81)⟩,⟨Z1288,Z3220,Z1288,Z1288⟩,⟨(R (R Z1631 u31 31) u64 64),Z3733,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z310,(R u55 Z1961 55),Z3860,Z310⟩,⟨(R (R Z747 u31 31) u47 47),Z2343,Z4029,(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z1093 18),(R u63 (R u55 Z2824 55) 63),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1407,Z3432,Z1407,Z1407⟩⟩,⟨⟨Z405,Z2029,Z3907,Z405⟩,⟨Z786,(R u127 Z2428 127),(R u97 Z4096 97),Z786⟩,⟨Z1156,(R (R u121 (R Z2960 u113 113) 121) u123 123),Z1156,Z1156⟩,⟨Z1437,Z3540,Z1437,Z1437⟩⟩,⟨⟨(R u91 Z544 91),Z2170,Z3934,(R u91 Z544 91)⟩,⟨Z822,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z4122,Z822⟩,⟨Z1217,(R (R Z3118 u123 123) u128 128),Z1217,Z1217⟩,⟨Z1540,Z3635,Z1540,Z1540⟩⟩,⟨⟨(R u29 Z630 29),Z2255,Z3966,(R u29 Z630 29)⟩,⟨(R u82 Z998 82),(R Z2776 u50 50),Z4157,(R u82 Z998 82)⟩,⟨(R u18 Z1305 18),(R Z3225 u128 128),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3756,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2400128 ok2400128)
