import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2456442 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1441187618913386528) (lf 85772107743256) (lf 9518817198302440800262)) (node (lf 10268893331) (lf 14966907031) (lf 16912449600) (lf 10268893331)) (node (lf 1482925) (lf 139104127639725) (lf 1482925) (lf 1482925)) (node (lf 102816485367955) (lf 3449251) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 92919001391241) (lf 5973286921) (lf 123155772080156) (lf 92919001391241)) (node (lf 6107389979) (lf 123709890863261) (lf 138553498501216) (lf 6107389979)) (node (lf 12416589993) (lf 1666395090623021106) (lf 12416589993) (lf 12416589993)) (node (lf 16443187381) (lf 3211569) (lf 16443187381) (lf 16443187381))) (node (node (lf 1171471) (lf 14832738445) (lf 12483674170) (lf 1171471)) (node (lf 157232310435854) (lf 1089999767986790562) (lf 157232310435854) (lf 157232310435854)) (node (lf 6862972516324592599178) (lf 16980549813) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12416639145) (lf 3359067) (lf 12416639145) (lf 12416639145))) (node (node (lf 10403094675) (lf 1080978823225868432) (lf 12482773050) (lf 10403094675)) (node (lf 123705863938201) (lf 16175145129) (lf 123705863938201) (lf 123705863938201)) (node (lf 96768768655502) (lf 1711436585663037532) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548349) (lf 3252619) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1204363) (lf 680003) (lf 10201096216) (lf 1204363)) (node (lf 12282159239) (lf 14899789974) (lf 1916995) (lf 12282159239)) (node (lf 96218610196615) (lf 9298226494919463764140) (lf 96218610196615) (lf 96218610196615)) (node (lf 133602945163411) (lf 3359007) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 2885902347) (lf 15638012041) (lf 133051376877596) (lf 2885902347)) (node (lf 102265051635858) (lf 1008927826794610844) (lf 16241279077) (lf 102265051635858)) (node (lf 15637749897) (lf 1126034063570518194) (lf 15637749897) (lf 15637749897)) (node (lf 101717107957911) (lf 3391803) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 96216999387275) (lf 1504246260973486094) (lf 15033811040) (lf 96216999387275)) (node (lf 2214830097) (lf 1908965) (lf 2214830097) (lf 2214830097)) (node (lf 11879686315) (lf 1999080) (lf 11879686315) (lf 11879686315)) (node (lf 833265998702641304) (lf 3375457) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 12013756563) (lf 14295916691) (lf 15369453626) (lf 12013756563)) (node (lf 123156108083344) (lf 16175145129) (lf 123156108083344) (lf 123156108083344)) (node (lf 97318524526737) (lf 139105067245789) (lf 97318524526737) (lf 97318524526737)) (node (lf 68723839311925) (lf 3391869) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1543626759) (lf 1745097) (lf 15704719384) (lf 1543626759)) (node (lf 828750302635278484) (lf 1558295504352788506) (lf 1917018) (lf 828750302635278484)) (node (lf 12282355879) (lf 132506990739664) (lf 12282355879) (lf 12282355879)) (node (lf 8929061900174174208146) (lf 3490079) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 11476787339) (lf 6241755149) (lf 12483584058) (lf 11476787339)) (node (lf 8117288054694580748428) (lf 1585320401323032608) (lf 16913350780) (lf 8117288054694580748428)) (node (lf 96218878664843) (lf 2007157) (lf 96218878664843) (lf 96218878664843)) (node (lf 100617260679318) (lf 3350935) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 82209907429036952849072136) (lf 123709085556881) (lf 16241770610) (lf 82209907429036952849072136)) (node (lf 4362346521) (lf 15638225063) (lf 4362346521) (lf 4362346521)) (node (lf 15906250925) (lf 1900728) (lf 15906250925) (lf 15906250925)) (node (lf 1414163272302936090) (lf 3539297) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 86321931657363) (lf 6241853525) (lf 138550948364346) (lf 86321931657363)) (node (lf 1400995) (lf 1126029664987136170) (lf 1400995) (lf 1400995)) (node (lf 132503030849681) (lf 1139548161054572732) (lf 132503030849681) (lf 132503030849681)) (node (lf 103916399599773) (lf 83572547584016) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 13355835527) (lf 1876181) (lf 102265050841116) (lf 13355835527)) (node (lf 3959660571) (lf 68725718605853) (lf 15369764960) (lf 3959660571)) (node (lf 3825606697) (lf 1990771) (lf 3825606697) (lf 3825606697)) (node (lf 12685058227) (lf 3227941) (lf 12685058227) (lf 12685058227))) (node (node (lf 13624500363) (lf 14832771277) (lf 1966115) (lf 13624500363)) (node (lf 8117414157133615890572) (lf 123709958095008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 102816082649227) (lf 16443662517) (lf 102816082649227) (lf 102816082649227)) (node (lf 35737953558553) (lf 3522881) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 7674638256168252850316) (lf 132505178546321) (lf 12214362166) (lf 7674638256168252850316)) (node (lf 6510092321) (lf 15570878630) (lf 6510092321) (lf 6510092321)) (node (lf 792729753094504590) (lf 16846315755) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1126003273486450858) (lf 3424627) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 1237015) (lf 16443416725) (lf 1876032) (lf 1237015)) (node (lf 1384611) (lf 1941613) (lf 1384611) (lf 1384611)) (node (lf 63225878470707) (lf 3162371) (lf 63225878470707) (lf 63225878470707)) (node (lf 139100905906333) (lf 9664225296) (lf 139100905906333) (lf 139100905906333))))) (node (node (node (node (lf 1138823) (lf 1441187618644951072) (lf 11678187544) (lf 1138823)) (node (lf 10268893319) (lf 14899888326) (lf 737347) (lf 10268893319)) (node (lf 1876141) (lf 130307900154029) (lf 1876141) (lf 1876141)) (node (lf 133603213615283) (lf 3514795) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 110511187435657) (lf 14027399367) (lf 15369207836) (lf 110511187435657)) (node (lf 102814874558611) (lf 139103053717661) (lf 1917157) (lf 102814874558611)) (node (lf 15637815465) (lf 134706483716307) (lf 15637815465) (lf 15637815465)) (node (lf 16443220149) (lf 3359031) (lf 16443220149) (lf 16443220149))) (node (node (lf 1140973579) (lf 663627) (lf 1425472) (lf 1140973579)) (node (lf 157231907782670) (lf 827491) (lf 157231907782670) (lf 157231907782670)) (node (lf 8633913990596238000266) (lf 16443416757) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12416639129) (lf 3391835) (lf 12416639129) (lf 12416639129))) (node (node (lf 10403111059) (lf 1728595) (lf 12482797626) (lf 10403111059)) (node (lf 123705863938193) (lf 1908937) (lf 123705863938193) (lf 123705863938193)) (node (lf 96218677297294) (lf 1711436585663037500) (lf 96218677297294) (lf 96218677297294)) (node (lf 35738222026781) (lf 3449251) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 1335435) (lf 811075) (lf 10201284632) (lf 1335435)) (node (lf 84122774184073) (lf 1558296054712647754) (lf 1966147) (lf 84122774184073)) (node (lf 11745435815) (lf 9298240007367613317292) (lf 11745435815) (lf 11745435815)) (node (lf 133603213598867) (lf 3408159) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 9597722763) (lf 1663051) (lf 138548935098396) (lf 9597722763)) (node (lf 102265051635850) (lf 1135028616360984732) (lf 16242221170) (lf 102265051635850)) (node (lf 1400875) (lf 1126034063570387122) (lf 1400875) (lf 1400875)) (node (lf 101717107859607) (lf 3440955) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 96216999387271) (lf 1712209) (lf 1876142) (lf 96216999387271)) (node (lf 4362346525) (lf 1941733) (lf 4362346525) (lf 4362346525)) (node (lf 12684992683) (lf 16376463544) (lf 12684992683) (lf 12684992683)) (node (lf 1531963) (lf 3408225) (lf 1531963) (lf 1531963))) (node (node (lf 14161240211) (lf 16309182611) (lf 15704997946) (lf 14161240211)) (node (lf 352291) (lf 15638012073) (lf 352291) (lf 352291)) (node (lf 132503030849709) (lf 139104664395965) (lf 132503030849709) (lf 132503030849709)) (node (lf 68723839311901) (lf 3416479) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 9597689991) (lf 1876169) (lf 16107372568) (lf 9597689991)) (node (lf 828750302635278472) (lf 1810525) (lf 1966170) (lf 828750302635278472)) (node (lf 11745419399) (lf 132506990739632) (lf 11745419399) (lf 11745419399)) (node (lf 1482805) (lf 3522847) (lf 1482805) (lf 1482805))) (node (node (lf 13624270987) (lf 14027432139) (lf 1335360) (lf 13624270987)) (node (lf 8117414157133615939732) (lf 1585320401054597152) (lf 16242311282) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 13724936101521842143284) (lf 129204361732267) (lf 129204361732267)) (node (lf 1515577) (lf 3375425) (lf 1515577) (lf 1515577))) (node (node (lf 114909770817677) (lf 132505178579089) (lf 16912859260) (lf 114909770817677)) (node (lf 6509830169) (lf 15637995687) (lf 6509830169) (lf 6509830169)) (node (lf 15906349229) (lf 16980599027) (lf 15906349229) (lf 15906349229)) (node (lf 1414162721943142426) (lf 3342691) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 117108257235091) (lf 14832804051) (lf 548928) (lf 117108257235091)) (node (lf 1466531) (lf 1062978719843958954) (lf 1466531) (lf 1466531)) (node (lf 132503030833297) (lf 1139548160517701820) (lf 132503030833297) (lf 132503030833297)) (node (lf 139100906021037) (lf 85771570872336) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 11208417415) (lf 125358554317000) (lf 10469507100) (lf 11208417415)) (node (lf 6107144219) (lf 139103322218709) (lf 15705309280) (lf 6107144219)) (node (lf 3825541129) (lf 64329148424243) (lf 3825541129) (lf 3825541129)) (node (lf 16443154611) (lf 3260709) (lf 16443154611) (lf 16443154611))) (node (node (lf 86321394720907) (lf 15906513101) (lf 1966243) (lf 86321394720907)) (node (lf 1812127759) (lf 123709957996704) (lf 1812127759) (lf 1812127759)) (node (lf 129205167055019) (lf 139104664576213) (lf 129205167055019) (lf 129205167055019)) (node (lf 101717107974297) (lf 3342661) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 7674638256168252850312) (lf 132506252353681) (lf 15369420854) (lf 7674638256168252850312)) (node (lf 35736342700049) (lf 15168225446) (lf 35736342700049) (lf 35736342700049)) (node (lf 96768768688294) (lf 16846315707) (lf 96768768688294) (lf 96768768688294)) (node (lf 1126003273486450842) (lf 3506547) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 3691192343) (lf 14967005383) (lf 1916992) (lf 3691192343)) (node (lf 1417379) (lf 139104396091627) (lf 1417379) (lf 1417379)) (node (lf 102816619602099) (lf 3187075) (lf 102816619602099) (lf 102816619602099)) (node (lf 851282596235411612) (lf 123154966773776) (lf 851282596235411612) (lf 851282596235411612))))) (node (node (node (node (lf 1204359) (lf 581699) (lf 102264782405656) (lf 1204359)) (node (lf 12282175639) (lf 14899888278) (lf 15033172035) (lf 12282175639)) (node (lf 1026919682631073954) (lf 139104396091597) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 102816619585683) (lf 3547567) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 900812294115631238) (lf 15638077641) (lf 15704752156) (lf 900812294115631238)) (node (lf 102814874558603) (lf 139103053652125) (lf 1966181) (lf 102814874558603)) (node (lf 12416524425) (lf 138005018599635) (lf 12416524425) (lf 12416524425)) (node (lf 1499191) (lf 3424567) (lf 1499191) (lf 1499191))) (node (node (lf 139279) (lf 663567) (lf 1425475) (lf 139279)) (node (lf 1318945) (lf 958565) (lf 1318945) (lf 1318945)) (node (lf 3288703019) (lf 139104664330421) (lf 3288703019) (lf 3288703019)) (node (lf 12416622745) (lf 3490139) (lf 12416622745) (lf 12416622745))) (node (node (lf 12013723795) (lf 12470512450370236071954) (lf 12482986042) (lf 12013723795)) (node (lf 88521156264080) (lf 1908905) (lf 88521156264080) (lf 88521156264080)) (node (lf 1450033) (lf 1711436585662906428) (lf 1450033) (lf 1450033)) (node (lf 68723839311931) (lf 3219847) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1335443) (lf 11953940565911115726914) (lf 123155503644696) (lf 1335443)) (node (lf 101715631349911) (lf 1558296054712647706) (lf 16241279043) (lf 101715631349911)) (node (lf 12282306727) (lf 132507057856689) (lf 12282306727) (lf 12282306727)) (node (lf 6863008549520194945170) (lf 3440927) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 10403029131) (lf 129206375243915) (lf 1425571) (lf 10403029131)) (node (lf 102264984453258) (lf 1843423) (lf 1966314) (lf 102264984453258)) (node (lf 1342096881098178570) (lf 1099011914909499570) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 101167352135846) (lf 3506491) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 79174434898054) (lf 6510223377) (lf 1917102) (lf 79174434898054)) (node (lf 6509830173) (lf 2007269) (lf 6509830173) (lf 6509830173)) (node (lf 15906218155) (lf 1999032) (lf 15906218155) (lf 15906218155)) (node (lf 1414163272303001642) (lf 3490145) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 14161436819) (lf 133055135768722) (lf 16107651130) (lf 14161436819)) (node (lf 811043) (lf 130307900334251) (lf 811043) (lf 811043)) (node (lf 97318524493969) (lf 1139548161054703836) (lf 97318524493969) (lf 97318524493969)) (node (lf 103916399665309) (lf 3506557) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 10134610055) (lf 1745101) (lf 133051108442136) (lf 10134610055)) (node (lf 828750302635262088) (lf 68725987057755) (lf 16241279066) (lf 828750302635262088)) (node (lf 12282290311) (lf 132506990543024) (lf 12282290311) (lf 12282290311)) (node (lf 7852204085) (lf 3178789) (lf 7852204085) (lf 7852204085))) (node (node (lf 11476885643) (lf 14832738507) (lf 15033720928) (lf 11476885643)) (node (lf 8117414157133615939724) (lf 123709890896033) (lf 16913399932) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 16980549875) (lf 102815948431499) (lf 102815948431499)) (node (lf 35737953558581) (lf 3408193) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 6493974569610265067656) (lf 132506252353737) (lf 102266795671606) (lf 6493974569610265067656)) (node (lf 4362346513) (lf 15571108038) (lf 4362346513) (lf 4362346513)) (node (lf 97318524510375) (lf 16980599019) (lf 97318524510375) (lf 97318524510375)) (node (lf 103916399648939) (lf 3285391) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 99516339658901) (lf 16443416787) (lf 737344) (lf 99516339658901)) (node (lf 1859747) (lf 1126029664986939562) (lf 1859747) (lf 1859747)) (node (lf 1080961228892078224) (lf 2056415) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 139100906021021) (lf 11678122000) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 13356032135) (lf 1646791) (lf 10469531676) (lf 13356032135)) (node (lf 50031738724379) (lf 123709890928797) (lf 16107962464) (lf 50031738724379)) (node (lf 11879653543) (lf 1666395641519816786) (lf 11879653543) (lf 11879653543)) (node (lf 12685090997) (lf 3326245) (lf 12685090997) (lf 12685090997))) (node (node (lf 95118293082253) (lf 14027432077) (lf 16241279011) (lf 95118293082253)) (node (lf 157232310468630) (lf 1594329250314862626) (lf 157232310468630) (lf 157232310468630)) (node (lf 129204361715851) (lf 139104664576181) (lf 129204361715851) (lf 129204361715851)) (node (lf 12416639157) (lf 3359055) (lf 12416639157) (lf 12416639157))) (node (node (lf 7674638256168252833928) (lf 1080987069898653896) (lf 16107618358) (lf 7674638256168252833928)) (node (lf 53330676293649) (lf 1974505) (lf 53330676293649) (lf 53330676293649)) (node (lf 792729753094504590) (lf 16846250171) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1126003273486385306) (lf 3539315) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 3691175955) (lf 14967005335) (lf 1966144) (lf 3691175955)) (node (lf 1417385) (lf 132507057873101) (lf 1417385) (lf 1417385)) (node (lf 100617462112403) (lf 3326211) (lf 100617462112403) (lf 100617462112403)) (node (lf 1135011022429913260) (lf 16107307024) (lf 1135011022429913260) (lf 1135011022429913260))))) (node (node (node (node (lf 1335431) (lf 614467) (lf 10201071640) (lf 1335431)) (node (lf 12282159251) (lf 14094483606) (lf 827459) (lf 12282159251)) (node (lf 100617059377319) (lf 139104396091565) (lf 100617059377319) (lf 100617059377319)) (node (lf 133603213631667) (lf 3457297) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 900812294652502150) (lf 14027399305) (lf 16107405340) (lf 900812294652502150)) (node (lf 85772310036618) (lf 1135030266232471756) (lf 1966309) (lf 85772310036618)) (node (lf 15637881001) (lf 1126034063570518226) (lf 15637881001) (lf 15637881001)) (node (lf 1396146674501828630) (lf 3359035) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 122891) (lf 614415) (lf 1425498) (lf 122891)) (node (lf 2214830105) (lf 1876195) (lf 2214830105) (lf 2214830105)) (node (lf 4094009357) (lf 9298262528114529304756) (lf 4094009357) (lf 4094009357)) (node (lf 12416524441) (lf 3539291) (lf 12416524441) (lf 12416524441))) (node (node (lf 14161207443) (lf 16309199059) (lf 123157785346106) (lf 14161207443)) (node (lf 123156108116120) (lf 16175145161) (lf 123156108116120) (lf 123156108116120)) (node (lf 1369121227708629008) (lf 1711436585126035516) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 68723570860061) (lf 3375485) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 89070240874630) (lf 1679561) (lf 15369175064) (lf 89070240874630)) (node (lf 720660063086346376) (lf 1558296054712582170) (lf 16912449603) (lf 720660063086346376)) (node (lf 100617059360903) (lf 132506789224625) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929043885775664726162) (lf 3473695) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 10403045515) (lf 13691871370) (lf 12215148598) (lf 10403045515)) (node (lf 6936696433977169445004) (lf 1843297) (lf 16242262130) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 1126033512673722546) (lf 102816082665643) (lf 102816082665643)) (node (lf 101167352037526) (lf 3522875) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 82209907429036952849072140) (lf 132506252353741) (lf 1966254) (lf 82209907429036952849072140)) (node (lf 2214797329) (lf 15638225095) (lf 2214797329) (lf 2214797329)) (node (lf 12685025453) (lf 16376463544) (lf 12685025453) (lf 12685025453)) (node (lf 1414163272303001626) (lf 3514795) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 7748434236364146507923) (lf 7852433491) (lf 133053390143546) (lf 7748434236364146507923)) (node (lf 1368227) (lf 1126029664987136202) (lf 1368227) (lf 1368227)) (node (lf 132503030849705) (lf 1139548161054703804) (lf 132503030849705) (lf 132503030849705)) (node (lf 139100906021045) (lf 3383707) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 11208351879) (lf 1876173) (lf 138548666662936) (lf 11208351879)) (node (lf 1269787) (lf 53332555816989) (lf 16912449626) (lf 1269787)) (node (lf 6715398561535624495238) (lf 132506722107568) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12416622771) (lf 3195173) (lf 12416622771) (lf 12416622771))) (node (node (lf 13624369291) (lf 15906480331) (lf 1917091) (lf 13624369291)) (node (lf 8117414155484147122316) (lf 123709958095056) (lf 138554706460786) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 16443662549) (lf 129205167038635) (lf 129205167038635)) (node (lf 35737953558569) (lf 3506497) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 7674566190327676371080) (lf 123709085524113) (lf 12214337590) (lf 7674566190327676371080)) (node (lf 6509830161) (lf 15571108006) (lf 6509830161) (lf 6509830161)) (node (lf 96218744414351) (lf 16980598971) (lf 96218744414351) (lf 96218744414351)) (node (lf 846779546229620890) (lf 3482023) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 117108525703317) (lf 16443482325) (lf 15033172032) (lf 117108525703317)) (node (lf 10773348927599370633250) (lf 1126029114627145898) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1466419) (lf 2048222) (lf 1466419) (lf 1466419)) (node (lf 139100905971869) (lf 9664200720) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 84122371432583) (lf 1630343) (lf 10469720092) (lf 84122371432583)) (node (lf 6107127819) (lf 139103322218701) (lf 133055940280416) (lf 6107127819)) (node (lf 12416524455) (lf 1666395641519816754) (lf 12416524455) (lf 12416524455)) (node (lf 12416622741) (lf 3244331) (lf 12416622741) (lf 12416622741))) (node (node (lf 112710479126669) (lf 15906611405) (lf 16241680498) (lf 112710479126669)) (node (lf 157232310468622) (lf 16309379299) (lf 157232310468622) (lf 157232310468622)) (node (lf 129205167022219) (lf 16980549845) (lf 129205167022219) (lf 129205167022219)) (node (lf 101717107875993) (lf 3277139) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 5570453523) (lf 1008921229187940496) (lf 138550679928886) (lf 5570453523)) (node (lf 88521223381137) (lf 16175145161) (lf 88521223381137) (lf 88521223381137)) (node (lf 96768768688270) (lf 2072701) (lf 96768768688270) (lf 96768768688270)) (node (lf 1126002723126591642) (lf 3342709) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 3691175943) (lf 14161600663) (lf 16241279040) (lf 3691175943)) (node (lf 1482921) (lf 132507057873069) (lf 1482921) (lf 1482921)) (node (lf 133602945179827) (lf 3350935) (lf 133602945179827) (lf 133602945179827)) (node (lf 1441187618913452064) (lf 133050571571216) (lf 1441187618913452064) (lf 1441187618913452064))))))
set_option maxRecDepth 65536 in
private def p2456442 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc1c4c3ef0711 0xee61c283b88973 0xf2225dc2bf05a9 0xfbc1d344bd8712) (w 0xe4e1c28392874f 0xfea25fc0a1017d 0x3a1fdc0d901aa 0x6320c5c0f30316)) (q (w 0x5341b744c1832e 0xe9c1d944c38296 0x131e17d8310898b 0xcaa264c11105ad) (w 0xf3c1e644cb866a 0xaea267c3b7099b 0xe041d244d184aa 0xe9625e82b08703))) (q (q (w 0x134e1f483eb0769 0xeb21e0c3ef0781 0xfac1d444d58706 0x135626a83c48753) (w 0x3a219c433001d 0x10c40074435886a 0x8341bf83ba8863 0xa6c10d420d873a)) (q (w 0x24054429b853e 0xfbc1d140a98156 0xb341b640ab8766 0xe041c6429f8596) (w 0xe06217800e86ff 0xfa21c6c1110361 0xe0c1c8439d87d6 0xe0c1e682b08723)))) (q (q (q (w 0xb2c166836e8707 0xeee01781628747 0x56a1e6c3350699 0xafc17843e98276) (w 0xef61f783bc885f 0xd221f7c3eb0785 0xb8416c44d7866a 0xb7422744d98216)) (q (w 0x137608882d889b7 0x10aa26fc11102c5 0x11ba215c1e503c6 0x7720f1c42903c6) (w 0xeee1ba81390776 0xa12270c42d001d 0xbd416044e384d2 0xf8c1ec44e5806e))) (q (q (w 0xf8e26981fe87b3 0x73a273c2cb0611 0x2262c1ff098a 0xeba1bcc37b06f2) (w 0xe9c1f3437b870a 0xd401b82f6870b 0xc401982f6875f 0x13a6095816287cf)) (q (w 0x57a275c2fb06d9 0x73a276c14b029e 0xb7c18844ef82f2 0x13ce0f3841a89e3) (w 0xd241a881a1068d 0x13de091835089eb 0x13e614282730571 0x86a07cc0f9001d))))) (q (q (q (q (w 0xb3427a44fb84aa 0x61c0d844fd8692 0xaec11c82b889ff 0x83610680f68a03) (w 0xd22281c277064d 0x49c1a6450585d6 0xfac1c545078692 0x89411182d887d7)) (q (w 0xae407182608a13 0x98610a8211056e 0xc5a184c23f0611 0x28405e450b85ba) (w 0xf0e1f583c28a1b 0xc22127c24f09f5 0xc2618b831102a2 0xfae0cd81a303b1))) (q (q (w 0x93405f84bd0565 0x26405e42b3808a 0xdb61a9836c89f7 0x17402c8013004d) (w 0x9e14a828e8027 0xf1418e83cf07b5 0xf6e0c38328863b 0xafc287c337064d)) (q (w 0x134c1b3451186b2 0x134e09f818a86cf 0x144e0c680090281 0x2fa28ac1e7039d) (w 0x144a25ec2b1097a 0xb5c00e810d09a6 0x66c08282e505aa 0xafc193832f05ee)))) (q (q (q (w 0x144410d82370606 0x134e1ac844b085a 0x144e16b811f06a1 0xc0c082451785ca) (w 0x146613a83390436 0x146e15f8517069a 0x41418182670435 0x1462181c329032e)) (q (w 0x112c26982bf0a2e 0xd641bb4519885a 0x145c181851a8a3b 0x134c15f83590a32) (w 0xd22181c42d0896 0xcd41b644d385ba 0x1466050828e86db 0xf1228dc2530629))) (q (q (w 0xe411743c5879e 0x5021e7c2f105de 0xada0a0c1d50296 0x8d411981d5855a) (w 0xbbc225850f0436 0x143e1818359057e 0x7940e6838506c9 0x41409b84410886)) (q (w 0x4ac225842d05ca 0x4de0cd81770662 0x3c28b8189022d 0x4dc16a82d7003a) (w 0xc9c1b98453052a 0x10bc19780390282 0x8d42878449085a 0x112c288821b088e)))))) (q (q (q (q (q (w 0xd6418182bf05de 0x4de16e83108073 0x6420a0c045017d 0x3bc08b419181e6) (w 0xd1e1668346822f 0x63a160c0f50581 0x3c40a1418f81e6 0x636079818c8287)) (q (w 0x1302185c2cb0615 0xd64217438581e6 0x4b6075812c885b 0x992199c2c50665) (w 0x3b415e42658412 0xaf604084e281db 0x1392130c29d04c1 0xdf4000442f81ea))) (q (q (w 0xdf61ca80f68003 0x3da1cac39701ed 0xe6c07b43978732 0xe1e1eb838681ef) (w 0xe5a1cac3e50729 0xf5407b439787c2 0x61d8800081ef 0x3a077c0ef001d)) (q (w 0x3c400740f581ea 0x3ce079800e81e3 0x3a07dc0fb001d 0x10ec0074399887e) (w 0x3e21b800e8737 0x412003c0070209 0x34082400b8016 0xb0c10580ec801b)))) (q (q (q (w 0x41616382c081db 0xa12160c035085d 0x35c15942c3855a 0xec604e85148567) (w 0x3ca1eac1a90709 0x140a1ebc00b000e 0x54427343e184e6 0x134a1f2c311062e)) (q (w 0xd9c100442f866e 0x10de156837686cf 0x2c006800709c1 0x10fe16e83088877) (w 0xc5c17c816506cd 0xd821b3c2dd0622 0xc6c14644c185f2 0x113a18dc3650762))) (q (q (w 0x112c10d827709a6 0x139600b80ee8763 0x502281c2ad0571 0x7fc1d983890142) (w 0x6cc221850f83ca 0x110406282dd06a2 0x96c1fa82b906ba 0x10dc1ba82b7089e)) (q (w 0x11321d8c44d0762 0x10dc1d8845306aa 0xa6404e831a8763 0xa661d88446813b) (w 0xa2a18dc1a306e5 0x112c21d428b863a 0xa8c152821a863b 0xa960b9831c8547))))) (q (q (q (q (w 0xa24141806704d9 0x87416f82d480cf 0xec610e82d485bf 0xc4a21dc2bf05bd) (w 0xc0a112c315044a 0x45416d43038876 0x8b413584e1043e 0x10ec17783cf0072)) (q (w 0x110a01cc359057e 0xe2116c1650406 0xafc17740398606 0xcec13383268607) (w 0x8d41e7444186a6 0xa22181c2bf0606 0x6640c744e1843e 0x772288c1df03ba))) (q (q (w 0x88c0334515814a 0x874033451f8422 0xcc41a540678422 0xe740ff83650366) (w 0xac41e883cb0772 0x4b21b3c3670496 0xd9a096c397073e 0x7408b436785ba)) (q (w 0x64200ec2d705aa 0xb560d881af032e 0xc4409082a504bd 0xb9c10d42a58626) (w 0xe7e17183b0872f 0x134c1d8c27709e9 0xb9c27a452185ba 0x48418e45238422)))) (q (q (q (w 0xc4c1a08351029e 0xbec27582dd06e6 0x6cc11682248a4b 0x149e0f281fe845b) (w 0xc72294c1e50401 0xd0c15281c705fe 0x134c29184f506a2 0x14ae225844f05ba)) (q (w 0x113c10a82dd09e9 0xa92295c44b0a56 0xcc41a182150982 0xb7426984f506a2) (w 0x142a260c4530896 0xc7415881210496 0xa941f682ff099a 0xd441a184c1042a))) (q (q (w 0x134c29180d309ea 0x14ac227840305ba 0xd3218ec4490896 0x68c1a343ed837a) (w 0x114c14a831c8807 0xdca18ec4470892 0x111e1aa830103f2 0x37415884cf0459)) (q (w 0xa9412c83f50886 0xd441a0824b0472 0xb7426983110526 0xd5422482fb0a4a) (w 0xb940e0835081bb 0xc7406e844e845b 0xc4c090835081bb 0x24a152c2fb05d2))))))) (q (q (q (q (q (q (w 0x85414c431d8042 0x136c27a42998422 0xa6606e82990896 0x37414c8355086d) (w 0xd741bb40dd889a 0xfd6050828c8533 0xfb221bc35506ed 0xf8c1b243ed8672)) (q (w 0x112628b801c87c7 0x76a225c1e506cd 0x60c1954453830e 0xe422444c18672) (w 0x136c227844d057e 0xf402a403981ba 0x112615f839e81bb 0x113619a82e30691))) (q (q (w 0xe8204ec1e70139 0x1ba0b3c167072a 0x844154407380e6 0xb940e3835083cf) (w 0xe861a98376872b 0xdba227c4d503a1 0xcfc26944cd867a 0x133e0898160867f)) (q (w 0x77a26dc13903b9 0xafc17b44f58276 0x7fc0ca83648a4b 0xa7410d419583d2) (w 0x6640ef41e98542 0x3400583808a57 0x5821c0c00708b6 0x4ec0ee452d8096)))) (q (q (q (w 0x14c60b5815e8a5f 0x13aa299c19906e1 0x42c16b453586aa 0xbc411b822e8a6f) (w 0x116c1c0453985ee 0x2d403080b88703 0x4a4114801280c3 0x5441b9401380ba)) (q (w 0x42c0ad405d829e 0x77403481d88253 0x8a61d8834880d3 0x6321d8c06501e5) (w 0x63619783270336 0x6ba197c1390a21 0x8fc154445b8222 0x100a288c37106de))) (q (q (w 0x54c185436b86d6 0x5c00c82da8807 0x14f616e82d68a77 0xf6e1ab833507b5) (w 0xf5c18081f306dd 0xd241c281970592 0xc9c036834d0a0e 0xbda29fc3350652)) (q (w 0xfda11bc2f1046e 0xbde1fd847701ae 0x8dc178840303b9 0x2c003839887f7) (w 0x1c21843998956 0x56a201c4690016 0x2c00380f101de 0x56c01784e48863))))) (q (q (q (q (w 0x3420144e582be 0x75c1ad818e8807 0x1a4272454183ba 0x10c600684308a87) (w 0x4bc2a1c54303b9 0x2c00684328a8b 0x139a2a3c479000e 0x139e18983170476)) (q (w 0x7622a4c2bf05ad 0x47c0ad454b833a 0x65c2a5454d8242 0xc5e12783168a97) (w 0x6c22a7c2fb0625 0xd7429c4551821e 0xae428082aa8aa7 0x155619a836e8a03))) (q (q (w 0x155e0eb80650a81 0x15322a9c13b0aa5 0x14ec26745598276 0x426084852c899f) (w 0xd741ad810505ad 0x94412b821a8ab7 0x5400d816084a3 0xa6c154401b8762)) (q (w 0x95e13b82a30472 0x23a12fc21504bd 0xc6c275455d8046 0x95c1b9431b85f6) (w 0xb74189425786de 0xada2afc14f09d7 0x47c16b4561849e 0xa941a881050ac7)))) (q (q (q (w 0xa96283833505d2 0x86a1b7c2fb06dd 0x9dc280456584b2 0xb5a2b3c3750572) (w 0xbf41cb42d785ca 0x15a60cd81ac872f 0x6422b5c03102b5 0x15b60d781ad00ca)) (q (w 0x139a2b5c56b02c1 0xd4c2aa456f85d2 0xdae13b836a8aab 0x14fa1ebc00d07ad) (w 0xd5418d453f86a6 0x154604485508637 0x148a160c2c70581 0xb2c1cb42138426))) (q (q (w 0x148e07e856e872f 0xcba181c3590605 0x11a4201432f8012 0x15ac0a681428807) (w 0x8cc117414382b6 0x15be16583ce845f 0x15ce1638571842e 0x15d616482cb0625)) (q (w 0xd422bbc015035d 0xb741a5457985ba 0x15ee08881ac8697 0x6242a3813101f5) (w 0xd427240fb82fe 0xbc411b830a8263 0xc2e03180a68313 0xc4a2bec13302b5)))))) (q (q (q (q (q (w 0xd6c0ec457f85da 0x2c00680f483b3 0xf5a2c0c2c7000e 0x34077458382f6) (w 0x161613a834681df 0x161e1ae813b0a85 0x7622c4c04b02c5 0x5c2bb41d9830e)) (q (w 0x43e0878162802f 0x6260c4815105e1 0x16022bbc179034d 0xd322c5c1bd0382) (w 0x46c106458d8392 0x2c003800e8237 0x1a2007c4a3001a 0x1c078420d825e))) (q (q (w 0x26420f458f801a 0x164605f84bf0133 0x7204cc0a10131 0x1c21a401d85ba) (w 0x126624c800b001a 0xd221ccc00d0731 0x159a166c2cd0592 0x159e1ba82b906d2)) (q (w 0xa3a2c9c1870655 0x4f40af444f889e 0xafc08582d68b2b 0x13ac0a684e685af) (w 0xae414e8250829b 0x10bc12745978576 0x1fe03f83788b33 0xa8a1bcc2e10a9d)))) (q (q (q (w 0x153e1838373044a 0xd42199c26f0665 0xdc22cdc1c705d2 0x13ba2cec353066a) (w 0x14922cfc3b3074e 0x1f403f452586b2 0xc7c199832080ff 0x14fa076c3df01da)) (q (w 0x1424278431f857e 0x3b61e980ec8667 0xbd21e9c2fb0629 0x15921efc14902a2) (w 0x15ac00d425384a6 0x44400dc45b035a 0x6640ce81ac8a13 0x1596083856c8a7f))) (q (q (w 0x14561ba81390a29 0x157a2b6c13b0b11 0x9341fe455f82a6 0xb6617282d88b13) (w 0xd32172c00b0b1d 0x29a2c7c341038a 0xe62053c00d0016 0xb9417843998956)) (q (w 0xa7a2d0c3750b02 0xdd410b82190552 0xb9405381de842f 0x6cc2bc40a786ea) (w 0x86601e80b483bf 0x132a053c3d7014d 0xfc058429f86ea 0x8660fc82188997))))) (q (q (q (q (w 0x15520dfc1bf0639 0xa8a180c30103f2 0x49c2b1431d85c6 0x14e61ba85388ac7) (w 0xd3217ec2fd0a35 0x341cd451b8346 0x12422d1c00b000e 0xe122d2c4b1052a)) (q (w 0xdd4193832900da 0x16a6066841a8b4f 0xb922d5c0a50865 0x15c417245ad8292) (w 0x14e62c083750a72 0x34e06c80d3080d 0x125a2b8c4a70b45 0xffa24bc4710142))) (q (q (w 0x1c07745a3849a 0x143420f40ef8016 0xd6c2c9441f89f6 0x13061ad84c089f7) (w 0xfea2c9c0df0b2d 0x40c2a743fb86ba 0xafc1ac83268a9f 0x153e0fc854e8b5f)) (q (w 0x109a12fc21104bd 0x15922d8c413018e 0x13e412840ff81fe 0x13e609782e484a3) (w 0x16aa2b2c0490b29 0x1656066841b0146 0x7740ed818501e1 0x2cc0fb800c8b57)))) (q (q (q (w 0x8401182a30432 0x99c195421980e2 0x16a606c85a88657 0x10ca2cac0d90b29) (w 0x41c0ad45b381b2 0x136c2d545b582de 0x66e0cd853289b7 0xa9a299c0d90a8d)) (q (w 0x48427c45ab87c2 0xcaa27cc16102c6 0xb2c188432b8676 0x36c20942c98592) (w 0xcc41f140db87fa 0xc461a883490366 0x99c1a683850659 0x474291433b866e))) (q (q (w 0xd0c0e48350823b 0xe16269851705ba 0xcb613982770659 0x113a1f1c1e90571) (w 0x57c01c444f83ca 0x12422dcc1650b6f 0x16ee1f7828d851a 0xd642dec2c9087d)) (q (w 0x170615a85bf86a6 0xb141df811901ed 0x9942948195028a 0x17c0ff836504de) (w 0x7442dd81cf01d6 0xecc1ce83a90856 0x164402fc38b0712 0x4ac2dc40f78132)))))))) (q (q (q (q (q (q (q (w 0xea41d981d10a52 0xa320cac38b0712 0x13a40e883ad078a 0xa14144826305a6) (w 0x65420f803900f2 0x10ac188842b0132 0x3141a983750526 0x11f407b804106b2)) (q (w 0xd641a983190526 0xd641a984b1018a 0xd6c1ac85c108d6 0x35406583f281ef) (w 0x107c02f847c832b 0xcb202fc4b10132 0xd24167833b00ca 0x9cc142828306b6))) (q (q (w 0x3dc280856706ea 0x17a04cc37506a6 0x264042842f0b62 0x9cc142807908d6) (w 0xc6414980f70a02 0xd6c1ac835306ea 0xc2417381e880bf 0xe7a04cc2b50592)) (q (w 0x7a410e8283064a 0xd6402f83750946 0x3de16681e880bf 0xaea132c4a3049d) (w 0x26614e82650132 0x9be24d80d908f5 0x8e4153827709a5 0x17e02f83530b7e)))) (q (q (q (w 0x17e02f83590959 0x31e20d80c7080d 0xaaa146c0d10801 0xc0c15f823f07c2) (w 0x10bc132843e853b 0x99602f829d059a 0x15ba04cc2ad0131 0x10ec0f442ab858e)) (q (w 0x17c15080990556 0x10bc153409984ca 0x99604c85bd0472 0xc0c15f823f0b55) (w 0x9341d281408543 0x17c15082648557 0x7a204cc4ad0132 0x112414e82a10596))) (q (q (w 0x26602f80990606 0x4a032c06507a9 0xc9a009c2390482 0xa32120c349059e) (w 0x32c21042658196 0x23a146c5a908ee 0x89214ec0710102 0x1104154422585f6)) (q (w 0xa8618182bf047e 0x16ca0f3c20f03cd 0x17c1bb420f8092 0x9f4032829e856b) (w 0x9f60ad803880cb 0x6740fd814f0986 0xb3c14382730a22 0xa7e15685a705a2))))) (q (q (q (q (w 0x11d2120c241050d 0xee41e081ff07ea 0x162415883d10792 0x7840fd814f0026) (w 0x98c13982a90a22 0xfb40e180e70482 0xa4c16e849d053e 0x6cc19a834900be)) (q (w 0xa340e583cd00ca 0xd24166831d055a 0x4e15a8099066a 0x31a032c2ad0541) (w 0x4bc1eb40c784ca 0x20c27040e78306 0x77407381da8307 0x7ee089852c81cf))) (q (q (w 0x45608a808909fd 0xb6a120c10b05b1 0x6b2132c21f0226 0x4360c3858b021a) (w 0x7fc0b281e10a85 0x1304283858c830f 0x11aa13bc27304ee 0x26418f82878026)) (q (w 0x61e0c38202853f 0x7bc0f98507014d 0xcd402f82770a22 0x150a13bc2ad042e) (w 0x7cc097855502a2 0x163c01c8507014e 0xad4156821704ee 0x26419a829f00be)))) (q (q (q (w 0xe8c22682a2814f 0x17c14f80a703ea 0xd40ec40a78132 0x1474143403588a6) (w 0x14141f6840283b3 0x11a419a83010546 0x85c03281d8842f 0x2640538013050e)) (q (w 0x7cc08685808027 0x45407a803503de 0xcd427d826b07b6 0x17c04c80a70026) (w 0xd603381e88027 0x17e12382430979 0xf2405f82450561 0xa3c1e383c10726))) (q (q (w 0x21c078405f80be 0x1312032c1b10aa2 0x116c0d881b302ee 0x5408740998222) (w 0x29e17f84ea802b 0x10a2078c0cf07ed 0xab415d40f58b26 0x15e40d08584821b)) (q (w 0xa5424a410f89a6 0x2c20d8c2b1022b 0xd5c1bb41d98076 0x7260d081c883d3) (w 0xb741ae811d0ab5 0x6f42b4834c823b 0x7ce04384e283df 0xd2a10bc12101fd)))))) (q (q (q (q (q (w 0x12da13bc1bd0ad2 0xf240d84115822a 0x4dc0a8850a8363 0xa7e06c847e850f) (w 0xbd2150c0a10929 0x3541ff42a98476 0x32c07a42b588fe 0x11fc14f849f0956)) (q (w 0x2409840f5856a 0x3d406884148263 0x22421940f588fe 0xb161ae84f4856b) (w 0x68c163c19d0699 0xd340ce83708347 0xf0c14842c98682 0x141c0a582e48597))) (q (q (w 0x11b2169c34d033a 0x18c21942d982f2 0xc06264803885cf 0xc0e06980d108ed) (w 0xb2e05082cb097d 0x95a184c33f0ac1 0x8cc1e7425785f6 0x152c1a642ef85de)) (q (w 0x704083801a8623 0xe409d81868037 0xb440ad410786ba 0x7c02d4187861e) (w 0x13441f1405b8096 0xc7603880b0861f 0x7261a481c906a1 0x7740cc806d031d)))) (q (q (q (w 0x63e070830e80db 0x6660f881ed0861 0x164a187c0d908f9 0x32c213431f86ea) (w 0x28c052839a864b 0x15340a78570864f 0x444196c19d02b6 0x12b219ac45b0272)) (q (w 0x58c01784db06ba 0x44409c83350006 0x41429d84de8273 0x7042b8812f09fe) (w 0x6141cd817b08b6 0x50219ac1110272 0x36c04b81070972 0x15b4196852f07fa))) (q (q (w 0x15c4097833506ba 0x116c0d981c30382 0x6140bd839b08fa 0x36e1c681390222) (w 0x15ac0b1804902e9 0x6f40e08570820f 0xc9c017830a8273 0x13e4196801503ae)) (q (w 0x36c0d481ab094e 0x5609c812f0202 0x36c04380890735 0x160c0a785088113) (w 0x540d684a7045a 0xeec14c84ac802b 0x560888089002a 0x11b2044c09b0849))))) (q (q (q (q (w 0x4a206dc4930142 0x2ac293413982de 0x37c2ae40ab8aee 0x616130825c8283) (w 0x6ae09d816d0251 0x520e1c0a3015d 0xf5a00ac1a90af2 0x5ec2da815b02d6)) (q (w 0x34c181840c82f7 0x75e11982a88353 0xe2119c27504d9 0x2940ec4015802a) (w 0x986062828d05ee 0x9d6062805505ed 0xaa60818599050d 0x560d68015035d))) (q (q (w 0x65420d80c907ed 0x6b61ae852e832b 0xcaa0d7c35506dd 0xd6c073430386a6) (w 0x4761ab811c81cf 0xaaa114c2cd0451 0x3ac09640d781ae 0x4b6156825081d7)) (q (w 0xbca0c2c2110309 0x14c4019831305a2 0x5ac099815b05fe 0xaae09d815e84a3) (w 0x95a169c2cd05a5 0x8540c2425786aa 0xc2e1918282830b 0xdd429c85730015)))) (q (q (q (w 0xc9e08880388647 0x226248808900bd 0x8da195c09b00bd 0xb5c10d83230266) (w 0xdd42b98449057e 0xf5a11bc3370672 0xe5c0a881890336 0x4f41f3842d02be)) (q (w 0x12ec16d80f30216 0x9ec133832904ca 0x4c2d782bf04d6 0x3ce11b83750ae6) (w 0x5ac18a822f05e9 0x62617f813304a2 0x1512079c0f30071 0x224050846b03e2))) (q (q (w 0xe40b5849100be 0x153c212419b895a 0x9bc0cd85a5052e 0x1244256803902d6) (w 0xc0c10d419b8936 0x50c2b583050316 0xc4c291821d043e 0xb840b784d90216)) (q (w 0x87614b832a8287 0xdc40fb842504de 0x7b407341f7867a 0x22404b80a108d6) (w 0x128c248803900be 0x3c0fb85a504de 0x128c24d819b0286 0xe407984ad0922))))))) (q (q (q (q (q (q (w 0x22600982ad06ea 0x2e2073c1390645 0xb605680a9005a 0x132054c02f0159) (w 0xa32026c0050012 0xe205cc0c5016a 0x54c1b640f3825e 0x5b4084412f8b3a)) (q (w 0x1be040806e8213 0x10ac20c81eb08e1 0xac05480b68287 0xb601680b28153) (w 0x3aa083c13d020d 0x73c0e68029028a 0x86c18283728053 0x1c40e140eb8546))) (q (q (w 0x12c00f80dc82a7 0x24c0cf808e81bb 0x70e02085b68127 0xbc2007c323001d) (w 0xdd41898315030e 0x73618c8212830f 0x7ae275823b0a15 0x7de04080830865)) (q (w 0x84e23e80d507f9 0x143210fc257098d 0x108a11bc5270972 0xaec09684790196) (w 0xa341568195018a 0x88c18582de8197 0x112404483e50436 0x10bc26984d70436)))) (q (q (q (w 0x4b616e857503d6 0x7ae07785810a79 0x11fa128c2ad093d 0xfaa13dc1650402) (w 0x12ca16bc13b06ba 0xe9c1d981ff03be 0xb6e23f81e503a2 0xecc23f81df03fd)) (q (w 0x95a0e8c1d1074e 0x12ac2578225844a 0xb7c1e984ae85bf 0xe0c24f42df83c2) (w 0x77c1018255076e 0x12bc12b831b0526 0x11fc0b284ab0496 0x11440b7816b0732))) (q (q (w 0x13c41a280ea84af 0x12bc17d8355035e 0xe640f182570956 0xb7c0b5816f08fe) (w 0x72c22881d103c2 0x11ba075c2db096e 0x66423741cb8542 0x12ac04d80a10852)) (q (w 0x7740e541d188a2 0x25c1ba8149029e 0x12cc17f81868293 0x61e22884af0266) (w 0x2840e8854508dd 0x114407e8149092a 0x4a40e8414986ea 0x11bc25781ad0276))))) (q (q (q (q (w 0x125404b84510142 0x7b40d684ae83a3 0x26c050842908de 0xe6424a809708a2) (w 0x7440a4845102de 0x3ac237409b8966 0xde418d85a08293 0xa4c14a84b705f6)) (q (w 0x12ac14f849500be 0x12cc0c384af0136 0xc6c08a418784a2 0xffc04d80d70526) (w 0x5ac0b7839902e2 0xab424f818708a2 0x53204dc4b3095e 0x8941e9411585ba))) (q (q (w 0x3ae15080ea829b 0x2f402082ab0395 0x114404d80f50182 0x4ac0a440c1895e) (w 0x2ec0a4c15f0556 0x26c07a84510082 0xd7403682c48177 0x2fc150846f0276)) (q (w 0x30403c82850176 0x26c07a84510966 0x6642c3406d895e 0x168c214846f0356) (w 0x17c158832b0142 0x10dc25b8495052a 0x12ac03683890792 0x12bc04d80f508a2)))) (q (q (q (w 0x26c07a80ea80db 0x56c09d846f0256 0x1144257806d0222 0x9c24a406d8966) (w 0x91405f838b07de 0x1b404b80f50486 0x12bc04d8437096e 0x3d40a48450804f)) (q (w 0xe240d840bb8136 0x9c05d8041017e 0x12bc2598437096e 0x26c07a806d012e) (w 0x51c110811a804f 0x13c02882710462 0x10f42d180d70566 0x5c41ff84a9091a))) (q (q (w 0x5ac0b783990326 0x80c13d838f070e 0x11fc05f83890766 0x59404d80f508a2) (w 0x5c41ff8045004e 0x13e259802708a2 0x14ac0d640518542 0x144237813b06ba)) (q (w 0x12cc0b7816b0732 0x9c228804f012e 0x6842bc4027895e 0x10dc257404f89a6) (w 0x77c28740518136 0xd74237849508fe 0xddc02884b701ea 0x26c15b825b07fe)))))) (q (q (q (q (q (w 0x14842578027093e 0x9e25980510956 0x151a028c55f03f9 0x4e40b5857b0a96) (w 0x4440ad847902f6 0x1b609d835d08fa 0xdda017c02f05cd 0x5d418684dd0502)) (q (w 0x56c1c682f507be 0x1242bd854d0222 0x3a204dc4df0066 0x67c05780a9006a) (w 0x44423c81bb0a7e 0xae01580490af6 0xac2a3816b08f9 0xfbc1ce809d0836))) (q (q (w 0x284061838b0752 0xdd41aa848108ea 0xcc29280270136 0x1e403684610866) (w 0x56c020857b0a9a 0xe3426f802f0222 0x192015c38d010e 0x1544088802b027a)) (q (w 0x133c09380fa8057 0xbe088850902b6 0x16b42a381510859 0xafc0bf802f0246) (w 0xac08884790a92 0xec413b8106805f 0x5f40cb82d5002e 0xac088847907ae)))) (q (q (q (w 0x64200bc06d005e 0x5c0808169009a 0xbc10b802b09be 0xad416a401780da) (w 0x5c09e85ad02fa 0x1b40888479042e 0xf5a00bc02f0056 0x56c0cb81330382)) (q (w 0x11e401580170a12 0x11ec00bc4430222 0xadc00985208057 0x15ea017c2ad081e) (w 0xa64202403582ee 0x96c1f884070a1e 0xae40628417005e 0x14840d98411055a))) (q (q (w 0x10bc205840f0af2 0xbe207802f049e 0x19601782ad0741 0xab4033829b0611) (w 0x104c032802f081e 0x19614a844e805f 0x1482033c0890741 0xd6c013406d8632)) (q (w 0x26e1a984cc810f 0x142a04ec2cd0861 0x5b429940bb82e2 0x3441f840c182d2) (w 0x7940e740c381aa 0x6d401440d58142 0x15f2014c11902f2 0xd6401340e982d6))))) (q (q (q (q (w 0x3d615f802681d7 0x9a07dc319068d 0xc6408241078316 0x46618c826c820b) (w 0x9a08dc353004d 0x9ac013412384ce 0x4ce18c82c0824f 0x9a09cc31909f9)) (q (w 0xc6428f413d8a3a 0x52618c832e828f 0xdaa0a8c3190451 0x1554013415b8632) (w 0x5d60c6802682db 0x3fa0bbc525004d 0x4c01340ff8632 0x43e18c810e8027))) (q (q (w 0x9a0bdc3190b09 0xc64119417d8552 0x4be097802682ff 0x9a044c089004d) (w 0x19c013412d825a 0x9e04d802680cf 0x26e14282690271 0x45629e81550229)) (q (w 0x18603080ad0169 0xd8a056c14f03f9 0x4ba0aac3b5073a 0x5ac00e412f8026) (w 0x41400ec0fd09d6 0x5b40d28447030f 0x8ba0c5c1f9060e 0xccc1ef81170006)))) (q (q (q (w 0xa8c0b58369020a 0xa1c27584d3003a 0x5b408180fd034a 0xe0c581f9060e) (w 0x69408d8355030d 0x9540f34117860e 0x157c082821f06e6 0x40c00e82dd026e)) (q (w 0x45c00181a5060e 0x6cc2934003825e 0x134c0d081ea803b 0x40e0b7816b0af2) (w 0x45e10882e30271 0x46e0a184f30901 0xba097c5b30869 0xbe17b80c301e2))) (q (q (w 0x1182061c0df03b1 0xa4206fc11b0286 0x3c605084ef09aa 0x3208dc2cd0435) (w 0xb34005400d859a 0x1e16680068017 0xa8a036c2cd00d9 0xb3418b4137859a)) (q (w 0x5b616685928287 0xb920c3c2cd0b41 0xb34129418b859a 0x6461668198831b) (w 0xc7a0c7c2cd031d 0xb342d64193859a 0x3be16680ee832f 0x7aa0ccc2cd0b2d))))))))) (q (q (q (q (q (q (q (w 0xb340a6419f859a 0x6ae1668218829b 0xdda081c2cd0205 0x120a043c0870112) (w 0x36423941b18596 0x4a42bf85368377 0x6442c341cb85c2 0xa4c14584828323)) (q (w 0xcc40c38373004e 0x5340d782fb02de 0x82410582070006 0xef4124402786ea) (w 0xfe41d98045049a 0x8140b281710402 0x81c0d84165840e 0x28403241878412))) (q (q (w 0x61c0e1812b0906 0x6ec10381e502ca 0x1224013848f08e6 0x35c14a848282cb) (w 0x6b40b8809707f2 0x123c0b284630b0e 0x39a013c489004e 0xdd40c4813b03da)) (q (w 0x35c078846281af 0x122410482070112 0x120c242802703c2 0x33410e8482804f) (w 0x11142428027083a 0x38c15d4027855a 0x6c423140d784b6 0x11406780e38532)))) (q (q (q (w 0x63c20480d707f2 0x9c2448209040e 0x11406480e2819f 0x1162448209040e) (w 0x1141fc825b0175 0x11601380cf083a 0x79429380290a51 0xf741dc837b08e6)) (q (w 0x82c09e81790642 0xa642318209090e 0x123a014c0270912 0x9c2448029086e) (w 0x111402284850376 0x162c1a840278916 0x122c29e80e905ba 0x9c22c81110912))) (q (q (w 0x22409e4027888a 0x11c04f80be8053 0x11e1a1811a808b 0xa12039c26900e5) (w 0x4e204fc2a704e6 0x32628580bb84be 0xdd42a983af0291 0x69c1bf80bc819f)) (q (w 0x3640c9849c81af 0x242071c47d0426 0x1c4070829d024a 0x3d401b83fa81c3) (w 0x2aa01bc13f02ee 0x2ae0dc807b01a2 0x38401282270219 0xab40cc4025853a))))) (q (q (q (q (w 0x39e192847c81c3 0x2037c12700dd 0x9c03f4001804e 0x1fe066832a804f) (w 0x1202054c0090151 0x9da066c4a101b2 0x45c02340f18222 0x322023c1c5069a)) (q (w 0x104a064c2dd0206 0x364068849d02da 0x34623e83250426 0x1272088c59f0401) (w 0x3b413180650586 0x11412380010522 0x1e405f801102f2 0x10e40a280bd00fa))) (q (q (w 0xeac1ec83c50926 0xe9c1d981ff036a 0x44427783ad0722 0x9a000c0db08da) (w 0x41be81670086 0x2f40ff81b7036a 0xe9c1c883b3017e 0x12942778111075a)) (q (w 0x606d846d0872 0x5d2008c2af05ed 0x12c107402781ea 0x5c42b285b28087) (w 0x11601c8011061e 0x13aa025c03904ca 0x44c0ae804b05da 0xc3c0b88043008a)))) (q (q (q (w 0x252008c0110072 0xec2d94045838e 0x31402c805b0097 0xbdc02185a901a6) (w 0xd0c0cf4059855e 0x15202dc4d30b36 0x23c02180830096 0x34c0108077053a)) (q (w 0xabc17b816f0b52 0x63402c4043818a 0x10c14e82af05ee 0xbdc06985a90042) (w 0x10e15780c502de 0x17a025c2d908b9 0x19623680558142 0xb441f4407d8b0e))) (q (q (w 0x14241a88065019e 0x2242bc84ad0072 0x2542bc8492812b 0x67c0e58038812b) (w 0xc1c07740bd814e 0x414258853d0ac6 0xf2c1ce8361017a 0xbe419881a10562)) (q (w 0x142c27584d30496 0x35a05ec089012a 0x67403e407b80f6 0x36a03ec039095a) (w 0x1fc02f84270322 0xe424984ad01fa 0x3c2ac806480ff 0x124c01c807d00fe)))))) (q (q (q (q (q (w 0x19604a80bd095a 0xe2c1d4804b03a5 0x58400d8041097e 0x224094810b0256) (w 0x6e249846d0142 0xa4c1ba82c90969 0x6a020c493052a 0x10400781290276)) (q (w 0x14da00dc065095a 0x12e17481cb020a 0x6c025804f001d 0x6240cd401b8112) (w 0xa5425a404b8072 0x111c213407d8926 0x12b4249829700fa 0xa4c01c801b0096))) (q (q (w 0x6e156837500ca 0x3a025c12109ed 0xa4c020807d00ba 0x6b2020c04b06ea) (w 0x1464147846d012e 0x8ac15883c90782 0x53c0b483df0b12 0x17601c84ad06ea)) (q (w 0xdd416b813b0621 0x10402e800f095a 0x6c01c804b0926 0x124c020805508da) (w 0x40c01c400f8036 0x3e00d800f0083 0x40c02781cb0931 0x126c24e80390312)))) (q (q (q (w 0x3e1568375001e 0x6e23a80a108c1 0x20424c819d0121 0x10d40c481cb00e2) (w 0x126c2b281fb093a 0xa3401c80c506ea 0xab400781a905ee 0x534023800c8097)) (q (w 0x127421a82fd0396 0xe424d856503f6 0x3c04481a905ee 0x1272023c04b055a) (w 0xdd4023849b0312 0x24a023c2ad0072 0x5c424e401f803e 0xab401c804705ee))) (q (q (w 0x16540ed4047801e 0x1600283750302 0xbdc025c0210539 0x834002818b051a) (w 0x3c062837500d2 0x161568039008e 0x30408480dd000d 0x31414682f70b66)) (q (w 0x20c00f40078072 0x31400382f70b66 0x141568047001e 0x1428a828c800b) (w 0x161568039001e 0xe417b8171061d 0x7e0078047055a 0x1d406281c50121))))) (q (q (q (q (w 0x36415681f7051a 0x27202ec00f008e 0xa34062803d0096 0x174003801f05ee) (w 0xab400780470072 0x224036830e8097 0x2040478023026e 0x12c03082f700e2)) (q (w 0x17400380c5000a 0xab40078047051a 0x8c03b811a800b 0x9d405780b90472) (w 0xec024813100b2 0xbdc00f80050012 0x11c00780c5051a 0x57a002c2ad0072))) (q (q (w 0x224002815b05a6 0xe400782f70092 0xb1c060401f855a 0x11c00782f7003e) (w 0x224002815b0072 0x1d40c5401f855a 0x9d40af80b10042 0xec02480c50262)) (q (w 0x302011c28d05ee 0x13b4011804b8346 0x11c00782f70092 0x7c00282ad0072) (w 0xbdc0258038803f 0x3c1568047000a 0x12628d80048047 0x1c04080710121)))) (q (q (q (w 0xa3400f80c50092 0x1e00782ad008e 0x9bc02181890139 0x8c003819d061e) (w 0xab41ba8039000a 0x3c0d48047001e 0x6640174005855a 0x1e0628005018e)) (q (w 0x5840b18121032d 0x140c18006801f 0x20c00284e0800f 0x2b2003c0070352) (w 0xec06180b500ea 0x4c0a380f6803f 0x31407040238572 0x8a017c25b01ce))) (q (q (w 0xbc0028195018a 0x8f418e8118805f 0x4ba021c2150472 0x27c0f980770186) (w 0x31400280430236 0x21417b828d000e 0x43c12e40478352 0x11c0358119042a)) (q (w 0x88c1af826f0052 0x14d412e4047805e 0x12608c817f042a 0x12e14e806b0355) (w 0x12c13780490051 0x31402380cd026e 0x6a411182f7051a 0x140428285005e))))))) (q (q (q (q (q (q (w 0x9a023c02f0352 0xbfc02d402781d6 0x12e11d811b04ba 0x63403680770185) (w 0xc4045827480b3 0x8e40eb80c3003e 0xbbc099805904ba 0xa3401d81a9018a)) (q (w 0x2b4275401f85ee 0x1dc0c281a1005a 0x4e41a881510692 0xa340d480c5000a) (w 0xb74071402d805e 0x4bc013801f005a 0x11c025808104fe 0x6a41468223000e))) (q (q (w 0x1ac08c401f805e 0x43c12e82150086 0x1400f82850052 0x88c14681a9018a) (w 0x7e017826f005e 0x111c1ca858105dd 0xd5409b858f0096 0x7c146826f0352)) (q (w 0x43a00fc02f0446 0x96409182730092 0x44141849d031a 0xbdc00f800504de) (w 0x56401c4011805e 0x440408288804f 0xbc0d48005003e 0x46c03584ca8023)))) (q (q (q (w 0x20403882bd050a 0xb3c04d401f800a 0x340a5826f05e6 0x8403580af033a) (w 0xa7414282890122 0x1c404080c5000a 0xfc11f82350026 0xaf407b81370236)) (q (w 0x3140a0801f000a 0xbda00fc0710102 0x1c062801f004a 0x7e04080cb0102) (w 0x44012c0c50219 0xbe00280d0805b 0x166c2bc81a10015 0x4401784d3050e))) (q (q (w 0xb4003801f025e 0x7c08681a8803f 0x2d2008c0c50022 0x314052803b0026) (w 0x1c4037401f8022 0x1c09781070146 0xb614681a90022 0xcc02b818d006d)) (q (w 0x7b4005802102ee 0x31400f81f503e2 0x4fc17b803b0352 0x7e008828d005a) (w 0x7c03b801304c1 0xa3401680110352 0x1d40f680ae8027 0x4e009826e803f))))) (q (q (q (q (w 0x150404281190509 0x29409a80af00ee 0xf40f88153025e 0x1c06280050202) (w 0xbdc14681a90022 0x2140df402d8026 0x314008801f0a82 0xb4283800a805f)) (q (w 0xc6009821501f6 0x56c07d807704c1 0xce14681f50352 0x6a401080c50089) (w 0xbac1a7403785ee 0xdc03b811b038e 0xbc0fa80310066 0x2c004801305ee))) (q (q (w 0x6a414680a5003e 0x2601680c50022 0x44004813f04dd 0x34010808e8013) (w 0x28c0408071003e 0x1c0628009025e 0xbdc14681a90022 0x6040394009805a)) (q (w 0x504010811b001a 0xa74051808100e2 0x2401d803f025e 0x6a414682f7005a) (w 0x1e0088007018a 0x96c0684009804a 0x2600380050012 0x65400280230575)))) (q (q (q (w 0x1e06280070012 0xe2004c16b0071 0x67c2b8400b8482 0x4603c8098801b) (w 0x8dc06a81b30069 0x4e286838b0752 0x4a00fc29500bd 0xe405081e50022)) (q (w 0xbe40aa81fe8023 0x8600284368027 0x1421b81050991 0x9600283768047) (w 0x14269817b0509 0xbe0e080fe805b 0x71427583070701 0xa942bc81030392))) (q (q (w 0x4c275403185ba 0x40c0f281b30662 0x4e22f857909a6 0x7a2019c0050531) (w 0x55c01c4005800a 0xde2728038806b 0xe201dc0e90071 0x32401c403d822a)) (q (w 0x10e0788038807f 0xe2007c00f0071 0xbc01c40238046 0xc60188038805f) (w 0x1ea009c0130071 0x1f402a40398372 0x842368493093a 0x2ca023c007008b)))))) (q (q (q (q (q (w 0x142c13c80b700a6 0x46c02084d3007e 0x4e201fc1cd00da 0x78416e803f042a) (w 0x25c14a836701be 0xa54230804700be 0x1194010847108ce 0x11d400d801e807f)) (q (w 0x4e200dc4770902 0x105c00fc2dd00b6 0x5e402384970072 0xe6010801b007e) (w 0x7e055801f0815 0xd42024c2950895 0x3541d383b3003a 0x8400d8039003e))) (q (q (w 0xfc0bc804705ba 0x7140cf401b800e 0x2ea00ec579072a 0xb7414380a702e6) (w 0x1c00d8021008a 0x12d40f280008037 0x623e802108da 0x64054804d01f1)) (q (w 0x2c07282ed004e 0x3400e8517023e 0x14402080a709d6 0x4e413c81d504b6) (w 0x140c26985790342 0xb7400d802102a2 0x601480070002 0xd04269400b895a)))) (q (q (q (w 0x40828513033e 0x19c00582dd0006 0xe14046802c8007 0xb742bc8143009e) (w 0x1242006c5030082 0x11ec24d846b0092 0xc00580010962 0x1b40064019800e)) (q (w 0x104273400d820a 0x64006817d0037 0x4005800305ba 0xe22e8001834a) (w 0x44249400b802e 0xc00584b508da 0xe00384ad0042 0x11ac005c03b0b01))) (q (q (w 0xc040218327005e 0xc16e800108aa 0x40158456801b 0x401180308023) (w 0x41200bc00305ba 0x10c193802f0016 0x4400b80130602 0xc16e8001001a)) (q (w 0x4b402080028003 0x600380010006 0x155c000400381e6 0x2e0198000800f) (w 0x2002c0050001 0x21c000400d823a 0x600a80008023 0xc01a81ef0315))))) (q (q (w 0x2c2564003845a 0x1c03180368027 0x67c2af8009005a 0x44082803d001a) (w 0x1e0058025000a 0x2c00381010035 0x16002801305ba 0x9f40098009033d)) (w 0x40de800f0006 0x28327045a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2456442 : (runProg 5 (evenMask 217) (s2456442,get4 s2456442 0) p2456442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h39 h55 h79 h95 h96 h97 h107 h108 h109 h115 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u53 := (R u63 (R u55 (R u39 Z2820 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have good : Claims4 f s2456442 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1630 u31 31) u64 64),Z3918,(R (R u1 Z18 1) u2 2)⟩,⟨(R u107 Z542 107),(R u107 Z2214 107),(R Z4078 u96 96),(R u107 Z542 107)⟩,⟨(R u82 Z910 82),Z2788,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1267,Z3333,Z1267,Z1267⟩⟩,⟨⟨Z184,(R u34 Z1814 34),Z3952,Z184⟩,⟨(R u15 Z634 15),Z2370,Z4140,(R u15 Z634 15)⟩,⟨(R u82 Z1007 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),Z3546,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z300,(R u98 Z1949 98),(R Z4018 u23 23),Z300⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z2539 u97 97),(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1070,(R u124 Z3004 124),Z1070,Z1070⟩,⟨(R u124 Z1429 124),Z3733,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z2060 u103 103),(R Z4050 u96 96),(R u65 Z437 65)⟩,⟨Z816,(R u115 Z2680 115),Z816,Z816⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3198 u61 61) u64 64),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,Z3854,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1668 1) 34),Z3926,(R u65 Z28 65)⟩,⟨(R u107 Z558 107),(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z4093 u53 53),(R u107 Z558 107)⟩,⟨Z949,Z2804,Z949,Z949⟩,⟨Z1277,Z3460,Z1277,Z1277⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1841 98),Z3958,(R u1 Z211 1)⟩,⟨(R (R Z667 u79 79) u109 109),(R Z2377 u109 109),Z4147,(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1012 82),(R Z2960 u123 123),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1370,Z3591,Z1370,Z1370⟩⟩,⟨⟨Z329,(R (R u39 Z1980 39) u47 47),(R Z4025 u23 23),Z329⟩,⟨(R u15 Z779 15),(R u98 (R u82 Z2583 82) 98),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R u82 Z1103 82),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1441 u96 96),Z3758,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u107 Z2094 107),Z4058,(R u65 Z449 65)⟩,⟨(R (R Z828 u79 79) u96 96),(R u124 Z2691 124),(R (R Z828 u79 79) u96 96),(R (R Z828 u79 79) u96 96)⟩,⟨Z1211,Z3209,Z1211,Z1211⟩,⟨Z1513,Z3874,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1736 98),(R Z3935 u53 53),(R u1 Z99 1)⟩,⟨(R Z614 u108 108),(R (R Z2302 u47 47) u61 61),(R (R Z4128 u53 53) u109 109),(R Z614 u108 108)⟩,⟨(R u115 Z961 115),(R (R Z2906 u119 119) u128 128),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1286,Z3465,Z1286,Z1286⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1923 34),Z3986,(R u65 Z232 65)⟩,⟨Z719,(R (R Z2459 u47 47) u64 64),(R Z4161 u53 53),Z719⟩,⟨Z1052,Z2965,Z1052,Z1052⟩,⟨(R (R Z1393 u95 95) u123 123),Z3613,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z378,Z2052,(R Z4031 u23 23),Z378⟩,⟨(R u15 Z783 15),(R u115 Z2624 115),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u82 Z1115 82),(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3764,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z486,(R u34 Z2128 34),Z4064,Z486⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2748 u119 119),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1218,(R Z3226 u128 128),Z1218,Z1218⟩,⟨Z1534,Z3895,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1742 98),Z3945,(R u65 Z127 65)⟩,⟨(R u15 Z621 15),Z2339,Z4134,(R u15 Z621 15)⟩,⟨(R u18 Z981 18),Z2912,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u82 Z1319 82),Z3491,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1942 98),(R Z4009 u56 56),(R u65 Z239 65)⟩,⟨Z723,(R (R Z2484 u108 108) u128 128),Z723,Z723⟩,⟨Z1063,(R u124 Z2995 124),Z1063,Z1063⟩,⟨Z1400,Z3619,Z1400,Z1400⟩⟩,⟨⟨Z403,Z2056,Z4036,Z403⟩,⟨(R u15 Z787 15),(R (R (R u115 Z2645 115) u119 119) u123 123),(R u15 Z787 15),(R u15 Z787 15)⟩,⟨(R Z1176 u95 95),(R u127 Z3161 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1495 u95 95),Z3837,(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨Z512,(R u98 Z2163 98),(R Z4072 u96 96),Z512⟩,⟨(R u82 Z901 82),Z2753,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1248,Z3317,Z1248,Z1248⟩,⟨Z1546,Z3904,Z1546,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1631 u31 31) u64 64),(R Z3922 u23 23),(R u65 Z24 65)⟩,⟨(R u107 Z547 107),(R (R (R u107 Z2217 107) u108 108) u123 123),(R Z4083 u109 109),(R u107 Z547 107)⟩,⟨(R u82 Z912 82),Z2789,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1268,Z3337,Z1268,Z1268⟩⟩,⟨⟨Z185,(R u98 Z1826 98),Z3954,Z185⟩,⟨Z650,Z2374,(R Z4144 u53 53),Z650⟩,⟨(R u82 Z1009 82),Z2946,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),Z3572,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u15 Z302 15),(R u55 (R u39 Z1961 39) 55),(R (R Z4019 u23 23) u96 96),(R u15 Z302 15)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 (R u18 Z2551 18) 34),(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1074,(R u124 Z3007 124),Z1074,Z1074⟩,⟨(R u124 Z1430 124),Z3735,(R u124 Z1430 124),(R u124 Z1430 124)⟩⟩,⟨⟨(R u65 Z443 65),Z2064,Z4051,(R u65 Z443 65)⟩,⟨Z818,(R u124 (R u115 Z2681 115) 124),Z818,Z818⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z3199 u61 61) u64 64),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1503,Z3861,Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1669 1) 34),(R Z3930 u109 109),(R u65 Z29 65)⟩,⟨Z593,(R (R Z2297 u47 47) u61 61),(R Z4095 u56 56),Z593⟩,⟨(R u115 Z950 115),Z2805,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1280,Z3462,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z221 65),Z1852,Z3960,(R u65 Z221 65)⟩,⟨(R (R Z668 u79 79) u109 109),(R Z2380 u109 109),Z4148,(R (R Z668 u79 79) u109 109)⟩,⟨Z1023,(R Z2961 u123 123),Z1023,Z1023⟩,⟨Z1375,Z3593,Z1375,Z1375⟩⟩,⟨⟨Z332,Z2011,(R Z4027 u23 23),Z332⟩,⟨(R u15 Z780 15),(R u98 (R u82 Z2586 82) 98),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R u82 Z1107 82),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1447,Z3759,Z1447,Z1447⟩⟩,⟨⟨(R u65 Z450 65),(R u107 Z2106 107),(R Z4060 u53 53),(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u124 Z2693 124),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1212,Z3222,Z1212,Z1212⟩,⟨Z1516,Z3875,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1737 98),(R Z3936 u56 56),(R u65 Z115 65)⟩,⟨(R Z616 u108 108),Z2329,(R (R Z4129 u56 56) u109 109),(R Z616 u108 108)⟩,⟨(R u115 Z962 115),(R (R Z2907 u119 119) u128 128),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨Z1288,Z3467,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1932 98),(R Z3988 u96 96),(R u65 Z233 65)⟩,⟨Z720,(R (R Z2460 u47 47) u64 64),(R Z4162 u56 56),Z720⟩,⟨Z1053,(R Z2991 u60 60),Z1053,Z1053⟩,⟨Z1394,Z3614,Z1394,Z1394⟩⟩,⟨⟨Z394,Z2053,(R Z4033 u23 23),Z394⟩,⟨(R u15 Z784 15),(R u115 Z2630 115),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u82 Z1120 82),(R u127 Z3151 127),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3774,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z489,(R u98 Z2148 98),(R Z4065 u96 96),Z489⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2749 u119 119),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1224,(R Z3227 u128 128),Z1224,Z1224⟩,⟨Z1535,Z3896,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3946 u96 96),(R u65 Z128 65)⟩,⟨(R u15 Z622 15),Z2367,(R Z4136 u53 53),(R u15 Z622 15)⟩,⟨(R u18 Z984 18),Z2922,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u82 Z1323 82),Z3493,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z275,(R u98 Z1943 98),(R Z4010 u56 56),Z275⟩,⟨(R u15 Z735 15),(R (R Z2486 u108 108) u128 128),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1064,Z2997,Z1064,Z1064⟩,⟨Z1423,Z3641,Z1423,Z1423⟩⟩,⟨⟨Z404,Z2057,Z4043,Z404⟩,⟨Z794,(R (R (R u115 Z2646 115) u119 119) u123 123),Z794,Z794⟩,⟨(R (R Z1177 u95 95) u119 119),(R u127 Z3163 127),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1496 u95 95),Z3840,(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨(R u15 Z518 15),(R u107 Z2207 107),(R (R Z4074 u53 53) u96 96),(R u15 Z518 15)⟩,⟨(R u82 Z902 82),Z2781,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1262,Z3318,Z1262,Z1262⟩,⟨(R Z1547 u96 96),Z3909,(R Z1547 u96 96),(R Z1547 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1663 1) 34),Z3924,(R u65 Z25 65)⟩,⟨(R u107 Z548 107),(R (R (R u107 Z2219 107) u108 108) u123 123),Z4085,(R u107 Z548 107)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2793,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1273,Z3339,Z1273,Z1273⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1837 98),(R Z3956 u53 53),(R Z190 u66 66)⟩,⟨Z652,Z2375,(R Z4145 u56 56),Z652⟩,⟨(R u82 Z1010 82),Z2955,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1341,Z3575,Z1341,Z1341⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u55 (R u39 Z1968 39) 55),(R Z4020 u23 23),(R u39 (R u15 Z309 15) 39)⟩,⟨Z777,(R u34 (R u18 Z2561 18) 34),Z777,Z777⟩,⟨(R u18 Z1077 18),Z3010,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u124 Z1436 124),Z3739,(R u124 Z1436 124),(R u124 Z1436 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z2088 u43 43),(R Z4055 u109 109),(R u65 Z446 65)⟩,⟨(R (R Z824 u79 79) u96 96),(R u124 (R u115 Z2682 115) 124),(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨Z1182,(R (R Z3200 u61 61) u64 64),Z1182,Z1182⟩,⟨Z1504,Z3868,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R Z1729 u2 2) 34),Z3931,(R u65 Z31 65)⟩,⟨Z597,(R (R Z2299 u47 47) u61 61),Z4097,Z597⟩,⟨(R u115 Z952 115),Z2898,(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1282,Z3463,Z1282,Z1282⟩⟩,⟨⟨(R u65 Z225 65),Z1888,(R Z3982 u23 23),(R u65 Z225 65)⟩,⟨(R (R Z670 u79 79) u109 109),(R u127 (R u107 Z2414 107) 127),(R (R Z4158 u53 53) u56 56),(R (R Z670 u79 79) u109 109)⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z2962 u123 123),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3595,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u39 Z2020 39),(R (R Z4029 u23 23) u53 53),(R (R Z348 u79 79) u103 103)⟩,⟨(R u15 Z781 15),(R u98 (R u82 Z2587 82) 98),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u82 Z1109 82),(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3762,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2115 u97 97) u109 109),(R Z4061 u56 56),(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2733,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1214,(R Z3224 u128 128),Z1214,Z1214⟩,⟨Z1532,Z3878,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1739 98),Z3937,(R u65 Z125 65)⟩,⟨(R Z617 u108 108),Z2332,(R Z4130 u109 109),(R Z617 u108 108)⟩,⟨(R u115 Z963 115),(R (R Z2909 u119 119) u128 128),(R u115 Z963 115),(R u115 Z963 115)⟩,⟨(R u18 Z1303 18),Z3488,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1936 98),Z4000,(R u65 Z237 65)⟩,⟨Z721,Z2476,(R Z4164 u56 56),Z721⟩,⟨Z1057,(R u124 Z2992 124),Z1057,Z1057⟩,⟨Z1395,Z3615,Z1395,Z1395⟩⟩,⟨⟨Z400,Z2054,Z4034,Z400⟩,⟨(R u15 Z785 15),(R (R (R u115 Z2641 115) u119 119) u123 123),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1156,(R u127 Z3152 127),Z1156,Z1156⟩,⟨Z1478,Z3823,Z1478,Z1478⟩⟩,⟨⟨Z497,(R u98 Z2151 98),(R (R Z4069 u96 96) u109 109),Z497⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2750 u119 119),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1234 u96 96),(R u127 Z3255 127),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1536,(R Z3900 u23 23),Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u115 (R u107 Z1780 107) 115),Z3947,(R u65 Z130 65)⟩,⟨Z628,Z2368,(R Z4137 u56 56),Z628⟩,⟨(R u82 Z997 82),(R (R Z2933 u59 59) u61 61),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),Z3496,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z287,(R u98 Z1944 98),Z4011,Z287⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z2511 u51 51) u53 53),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1065,Z2998,Z1065,Z1065⟩,⟨(R u124 Z1424 124),Z3680,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨Z405,(R Z2058 u103 103),(R Z4046 u56 56),Z405⟩,⟨Z797,(R u124 (R u115 Z2678 115) 124),Z797,Z797⟩,⟨(R Z1178 u119 119),(R u127 Z3165 127),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R Z1497 u95 95),Z3841,(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨(R u15 Z524 15),(R u107 Z2209 107),(R (R Z4075 u56 56) u96 96),(R u15 Z524 15)⟩,⟨(R u82 Z906 82),Z2782,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1264,Z3327,Z1264,Z1264⟩,⟨(R Z1548 u96 96),(R Z3914 u56 56),(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1666 1) 34),(R Z3925 u96 96),(R u65 Z26 65)⟩,⟨(R u107 Z554 107),(R (R (R u107 Z2220 107) u108 108) u123 123),Z4087,(R u107 Z554 107)⟩,⟨Z948,Z2794,Z948,Z948⟩,⟨Z1274,Z3395,Z1274,Z1274⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1838 98),(R Z3957 u56 56),(R Z191 u66 66)⟩,⟨(R (R Z666 u79 79) u109 109),(R Z2376 u109 109),(R Z4146 u56 56),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1011 82),(R Z2959 u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3589,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u55 (R u39 Z1974 39) 55),(R (R Z4024 u23 23) u109 109),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u15 Z778 15),(R u98 (R u82 Z2577 82) 98),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u18 Z1093 18),Z3016,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u124 Z1440 124),Z3741,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨(R u65 Z447 65),(R u107 Z2093 107),Z4056,(R u65 Z447 65)⟩,⟨(R (R Z826 u79 79) u96 96),(R u124 Z2690 124),(R (R Z826 u79 79) u96 96),(R (R Z826 u79 79) u96 96)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R Z3201 u61 61) u64 64),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z1510,Z3873,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1735 98),Z3933,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z613 u108 108),(R (R Z2300 u47 47) u61 61),Z4101,(R Z613 u108 108)⟩,⟨Z960,Z2904,Z960,Z960⟩,⟨Z1285,Z3464,Z1285,Z1285⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3984,(R u65 Z231 65)⟩,⟨Z718,Z2435,(R Z4159 u53 53),Z718⟩,⟨Z1051,(R Z2964 u123 123),Z1051,Z1051⟩,⟨(R (R Z1392 u95 95) u123 123),Z3596,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z377,Z2051,(R (R Z4030 u23 23) u56 56),Z377⟩,⟨(R u15 Z782 15),(R u115 Z2623 115),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u82 Z1113 82),(R u124 (R (R Z3121 u108 108) u123 123) 124),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3763,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z455,(R u34 Z2125 34),Z4062,Z455⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2747 u119 119),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1215,(R Z3225 u128 128),Z1215,Z1215⟩,⟨Z1533,Z3881,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1740 98),Z3939,(R u65 Z126 65)⟩,⟨Z618,Z2333,(R Z4132 u109 109),Z618⟩,⟨Z964,(R (R Z2910 u119 119) u128 128),Z964,Z964⟩,⟨(R u82 Z1316 82),Z3489,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1937 98),(R Z4008 u53 53),(R u65 Z238 65)⟩,⟨Z722,(R (R Z2482 u108 108) u128 128),Z4166,Z722⟩,⟨Z1058,(R u124 Z2994 124),Z1058,Z1058⟩,⟨Z1399,Z3618,Z1399,Z1399⟩⟩,⟨⟨Z401,Z2055,(R Z4035 u96 96),Z401⟩,⟨(R u15 Z786 15),(R (R (R u115 Z2642 115) u119 119) u123 123),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨Z1167,(R u127 Z3154 127),Z1167,Z1167⟩,⟨(R Z1494 u95 95),Z3830,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z498,(R u98 Z2160 98),(R Z4070 u96 96),Z498⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2752 u119 119),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1235,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1235,Z1235⟩,⟨Z1545,(R Z3903 u96 96),Z1545,Z1545⟩⟩⟩,⟨⟨⟨Z172,(R u115 (R u107 Z1792 107) 115),(R Z3951 u109 109),Z172⟩,⟨(R u15 Z633 15),Z2369,Z4138,(R u15 Z633 15)⟩,⟨(R u82 Z998 82),(R (R Z2934 u59 59) u61 61),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),Z3521,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z288,(R u98 Z1948 98),Z4012,Z288⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u115 Z2525 115),(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1069,(R u124 Z3003 124),Z1069,Z1069⟩,⟨Z1428,Z3703,Z1428,Z1428⟩⟩,⟨⟨(R u1 Z426 1),(R Z2059 u103 103),Z4049,(R u1 Z426 1)⟩,⟨Z814,(R u115 Z2679 115),Z814,Z814⟩,⟨(R (R Z1179 u95 95) u119 119),Z3177,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R Z1499 u95 95),Z3849,(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨(R u15 Z529 15),(R u107 Z2211 107),(R Z4076 u96 96),(R u15 Z529 15)⟩,⟨(R u82 Z907 82),Z2783,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1265,Z3328,Z1265,Z1265⟩,⟨(R (R Z1629 u31 31) u64 64),Z3915,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456442 ok2456442)
