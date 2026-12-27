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
private def s2563735 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12214337590) (lf 548871) (lf 548871)) (lf 102815948431499) (lf 8781650092016033906830) (lf 8389615707)) (node (node (lf 113809185431691) (lf 138554706460786) (lf 113809185431691) (lf 113809185431691)) (lf 1080961229026295952) (lf 1549287205720621080) (lf 3457297)) (node (lf 48932092846103) (lf 35737953542169) (lf 15235342503) (lf 3375457)) (node (lf 123705863905425) (lf 11953940565911115726914) (lf 16040714415) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 131953878499386) (lf 11208302727) (lf 11208302727)) (lf 12684992683) (lf 132505178595473) (lf 68727732084845)) (node (lf 114909770817679) (lf 133602945163411) (lf 123709890928797) (lf 3326245)) (node (lf 6107144219) (lf 11585104749883086422042) (lf 16175145129) (lf 3506539)) (node (lf 1417379) (lf 1646665) (lf 1085498367919390896) (lf 138548666662936))) (node (node (node (lf 2885804043) (lf 15034073184) (lf 2885804043) (lf 2885804043)) (lf 11142328842871013457958) (lf 63228026183699) (lf 1056887)) (node (lf 5570453523) (lf 12685090997) (lf 15101321423) (lf 3506491)) (node (lf 121506840682651) (lf 35738222026781) (lf 9224444022773874507946) (lf 3162487)) (node (lf 11342766215) (lf 113813212455051) (lf 133605898215603) (lf 11678277678))) (node (node (node (lf 86321394720907) (lf 128657893703776) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446959) (lf 14295916693) (lf 8657969249)) (node (lf 1237015) (lf 11437512781245968695334) (lf 1089999767986790562) (lf 3162443)) (node (lf 1318945) (lf 139100905906333) (lf 8855504637150434525356) (lf 3473791)) (node (lf 12416524455) (lf 14832738507) (lf 16980549813) (lf 16241279011)))) (node (node (node (node (lf 1335431) (lf 15369420854) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 62128917192777) (lf 8255332411)) (node (lf 113811198697611) (lf 32439284424723) (lf 104576584825607806998102042) (lf 3490077)) (node (lf 101715631349909) (lf 12416639145) (lf 1071984269831225510) (lf 3514795)) (node (lf 123156108083344) (lf 1745101) (lf 62129856716849) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 737344) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 132506252353737) (lf 114852675792889672658288700)) (node (lf 114910844690577) (lf 8929061900174174208146) (lf 139103053717661) (lf 3309867)) (node (lf 3959644171) (lf 138001394393259) (lf 61030076604459) (lf 3375473)) (node (lf 1482925) (lf 14027399367) (lf 65428794531923) (lf 100066027552796))) (node (node (node (lf 5033517067) (lf 16107815024) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 16309182611) (lf 1007727)) (node (lf 10403111059) (lf 9002857885867424759956) (lf 106390194929471084095471648) (lf 3350935)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 68727060930637) (lf 3309943)) (node (lf 12282290311) (lf 113263389532298) (lf 1099011914909499570) (lf 524323))) (node (node (node (lf 112711552835723) (lf 15705350250) (lf 112711552835723) (lf 112711552835723)) (lf 62126769446953) (lf 1098999269653364884) (lf 3187075)) (node (lf 3691175955) (lf 101717107957927) (lf 958565) (lf 3162451)) (node (lf 6509830173) (lf 1135011022429847708) (lf 7584211051) (lf 85771570872336)) (node (lf 11879653513) (lf 15906513101) (lf 7986896951) (lf 100067235512366)))) (node (node (node (node (lf 89070240874630) (lf 138550679928886) (lf 89070240874630) (lf 89070240874630)) (lf 8633913990596238000266) (lf 123709085573325) (lf 16980599027)) (node (lf 927837190414786698) (lf 102816619602099) (lf 68725987057755) (lf 3440927)) (node (lf 828750302635278484) (lf 833265998702641304) (lf 1908841) (lf 3342691)) (node (lf 811043) (lf 13893181639) (lf 111225898279995991998988336) (lf 13825671192))) (node (node (node (lf 84122371432583) (lf 16107044928) (lf 84122371432583) (lf 84122371432583)) (lf 15906218125) (lf 8855446076609906966728) (lf 139104664527037)) (node (lf 7674638256168252850316) (lf 4094107701) (lf 1135030266232471708) (lf 3522863)) (node (lf 102814874558603) (lf 1126003273486450858) (lf 130307900334251) (lf 3506545)) (node (lf 1368103) (lf 14027399305) (lf 111830139851395719213367346) (lf 10469720092))) (node (node (node (lf 13624254603) (lf 827482) (lf 13624254603) (lf 13624254603)) (lf 1071953480082866342) (lf 7852433491) (lf 14093889000144529899614)) (node (lf 14161240211) (lf 31339772698647) (lf 123709958095056) (lf 3506497)) (node (lf 8117414155484147122316) (lf 68723839311901) (lf 132507057873101) (lf 3375485)) (node (lf 3825541159) (lf 5436448843) (lf 13724904574675183108148) (lf 737315))) (node (node (node (lf 112711552966797) (lf 16242221170) (lf 112711552966797) (lf 112711552966797)) (lf 97318524493969) (lf 14966907031) (lf 3326211)) (node (lf 10268893331) (lf 101167352135846) (lf 2007269) (lf 3277145)) (node (lf 4362346513) (lf 11806492703664571351072) (lf 1974511) (lf 9664200720)) (node (lf 1400875) (lf 15906480269) (lf 16376463544) (lf 11677679662)))) (node (node (node (node (lf 2617368583) (lf 123157785346106) (lf 2617368583) (lf 2617368583)) (lf 3020251149) (lf 132505178595529) (lf 16846315707)) (node (lf 82209907429036952849072136) (lf 133603213615283) (lf 68725987057749) (lf 3178789)) (node (lf 1269787) (lf 11584825526706189451290) (lf 16175145129) (lf 3342697)) (node (lf 1859747) (lf 1695943) (lf 132507057660081) (lf 15369175064))) (node (node (node (lf 900812294115631238) (lf 737347) (lf 900812294115631238) (lf 900812294115631238)) (lf 61026184060971) (lf 8855446076609906933904) (lf 1139548161054703804)) (node (lf 1543675923) (lf 12416622771) (lf 6510338139) (lf 3506487)) (node (lf 102264984453258) (lf 1126002723126591642) (lf 9224444023324234498250) (lf 3506547)) (node (lf 10846928731713944436742) (lf 58829979607051) (lf 134706483716275) (lf 128653330300956))) (node (node (node (lf 11476885643) (lf 16241279066) (lf 11476885643) (lf 11476885643)) (lf 1450033) (lf 7852499029) (lf 16779165918)) (node (lf 99516339658901) (lf 65424633258023) (lf 1859683) (lf 3195205)) (node (lf 1288081172622163990) (lf 103916399599773) (lf 139104396091597) (lf 3359103)) (node (lf 3825541129) (lf 7315529805) (lf 16443662517) (lf 1876131))) (node (node (node (lf 3154239499) (lf 133056611369066) (lf 3154239499) (lf 3154239499)) (lf 132503030800529) (lf 14899789974) (lf 3514795)) (node (lf 12282159239) (lf 1515577) (lf 16040927431) (lf 3473755)) (node (lf 53330676293649) (lf 680003) (lf 16040943823) (lf 128652524994576)) (node (lf 90068884532266470469812234) (lf 8191291231262545068174) (lf 16376463544) (lf 131953073193006))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825916982) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 1712209) (lf 8389615675)) (node (lf 96216999387271) (lf 1080961228892078224) (lf 104576584825608357357961290) (lf 3522833)) (node (lf 101715094462613) (lf 35737953443865) (lf 16040648871) (lf 3408225)) (node (lf 88521156264080) (lf 1679561) (lf 1974385) (lf 10200834072))) (node (node (node (lf 13355786375) (lf 133053390143546) (lf 13355786375) (lf 13355786375)) (lf 11611234445) (lf 132506252353741) (lf 68727329366109)) (node (lf 114910844559503) (lf 133603213598867) (lf 139103322218701) (lf 3162407)) (node (lf 50031738724379) (lf 103916399648939) (lf 1925227) (lf 3539307)) (node (lf 1417385) (lf 5973352521) (lf 1085498367650955440) (lf 10469269532))) (node (node (node (lf 5033287691) (lf 1687653) (lf 5033287691) (lf 5033287691)) (lf 11142328842871013457934) (lf 12470512450370236071954) (lf 1056879)) (node (lf 10134659219) (lf 16443187381) (lf 1827023) (lf 3522875)) (node (lf 121508719730843) (lf 68723839311931) (lf 1941613) (lf 3211639)) (node (lf 100617059360903) (lf 129206375243915) (lf 1126034063570518226) (lf 12215148598))) (node (node (node (lf 95117487743115) (lf 131956428636256) (lf 95117487743115) (lf 95117487743115)) (lf 62125695688721) (lf 16443482325) (lf 8657969217)) (node (lf 1677910035) (lf 11437512781245968695318) (lf 827491) (lf 3293515)) (node (lf 2214830105) (lf 851282596235411612) (lf 9298226494919463764140) (lf 3506559)) (node (lf 11342766217) (lf 15906480331) (lf 16443416757) (lf 16241680498)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 53331750363153) (lf 8255266907)) (node (lf 113811198697607) (lf 63225878470707) (lf 1810525) (lf 3522845)) (node (lf 101715631349897) (lf 12416639129) (lf 127558517047462) (lf 3539297)) (node (lf 319523) (lf 1876173) (lf 62129722499121) (lf 102264782405656))) (node (node (node (lf 11208417415) (lf 15033172032) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 123709085524113) (lf 114852675792889672121417788)) (node (lf 6493974569610265067656) (lf 1482805) (lf 139103053652125) (lf 3326251)) (node (lf 6107127819) (lf 102816351084699) (lf 109412288176133265261609002) (lf 3408241)) (node (lf 1876141) (lf 15638012103) (lf 64329148424243) (lf 102265050841116))) (node (node (node (lf 9597722763) (lf 16242032754) (lf 9597722763) (lf 9597722763)) (lf 97318524477583) (lf 133055135768722) (lf 974959)) (node (lf 12013723795) (lf 1499191) (lf 106390194929471083827036192) (lf 3375425)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 110016382146554406048989228) (lf 3449251)) (node (lf 6715398561535624495238) (lf 128656552321162) (lf 1126033512673722546) (lf 1335360))) (node (node (node (lf 95118293082253) (lf 16107044965) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 14967005383) (lf 3195139)) (node (lf 3691175943) (lf 101717107957911) (lf 1876195) (lf 3277139)) (node (lf 2214797329) (lf 1135011022027194524) (lf 7584210991) (lf 95667175669776)) (node (lf 15637815465) (lf 14027432077) (lf 205616661282870) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 12482773050) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 132505178595533) (lf 16980599019)) (node (lf 927837190414786694) (lf 100617462112403) (lf 53332555816989) (lf 3473695)) (node (lf 828746454143238280) (lf 1531963) (lf 1621353596925313064) (lf 3178857)) (node (lf 1368227) (lf 13893181639) (lf 111225898279995991730552880) (lf 10201284632))) (node (node (node (lf 110511187370119) (lf 16241279040) (lf 110511187370119) (lf 110511187370119)) (lf 8707709976289488486540) (lf 8265082710607389065360) (lf 139104664395965)) (node (lf 7674638256168252850312) (lf 7852204085) (lf 1135030266232406172) (lf 3162419)) (node (lf 85772310036618) (lf 1126003273486450842) (lf 131407411962027) (lf 3539313)) (node (lf 30239724216359) (lf 15638012041) (lf 111830139851395719213236274) (lf 123155772080156))) (node (node (node (lf 10403045515) (lf 1876058) (lf 10403045515) (lf 10403045515)) (lf 1071953480082866318) (lf 6241853525) (lf 2056431)) (node (lf 14161436819) (lf 65424767508519) (lf 123709958095008) (lf 3522881)) (node (lf 8117414157133615890572) (lf 95509714816837451367415836) (lf 132507057873069) (lf 3391869)) (node (lf 7046766631) (lf 6241755211) (lf 13724936101521842143284) (lf 1335386))) (node (node (node (lf 1171471) (lf 16912449637) (lf 1171471) (lf 1171471)) (lf 132503030849705) (lf 14899888326) (lf 3350935)) (node (lf 10268893319) (lf 101167352135830) (lf 16040927459) (lf 3342681)) (node (lf 6509830161) (lf 11806492703664571285536) (lf 16175194319) (lf 13825605648)) (node (lf 32438747488267) (lf 8707854109071898132620) (lf 1999032) (lf 123156980039726)))) (node (node (node (node (lf 2617434119) (lf 12483076154) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 114912858284177) (lf 16846250171)) (node (lf 82209907429036952849055752) (lf 133602810945683) (lf 68725987057741) (lf 3227941)) (node (lf 1946378259) (lf 11585104750433446281258) (lf 1908937) (lf 3359083)) (node (lf 368681) (lf 13893165191) (lf 132506789224625) (lf 128653061865496))) (node (node (node (lf 900812294652502150) (lf 16241279043) (lf 900812294652502150) (lf 900812294652502150)) (lf 26941189316623) (lf 8855446076609772716176) (lf 1139548161054572732)) (node (lf 1812127763) (lf 12685058227) (lf 794719) (lf 3522871)) (node (lf 1286173) (lf 1548349) (lf 9224444023324234498218) (lf 3539315)) (node (lf 100617059377319) (lf 12175256454401242972170) (lf 134706483585203) (lf 131951865233436))) (node (node (node (lf 13624369291) (lf 16912449626) (lf 13624369291) (lf 13624369291)) (lf 35737416622125) (lf 7852433429) (lf 8658067569)) (node (lf 810733705035423890) (lf 65424633258007) (lf 13060772240729089523746) (lf 3260741)) (node (lf 1288081172622163982) (lf 139100906021037) (lf 139104396091565) (lf 3383707)) (node (lf 7046897705) (lf 5436448781) (lf 139104664576213) (lf 15704342563))) (node (node (node (lf 3154239495) (lf 138554169589866) (lf 3154239495) (lf 3154239495)) (lf 797232803100295312) (lf 122059885166742) (lf 3547567)) (node (lf 819738705199775878) (lf 35737953558581) (lf 15637995687) (lf 3490139)) (node (lf 88521223381137) (lf 811075) (lf 16040943791) (lf 131951059927056)) (node (lf 102816082665643) (lf 8781587041621250719886) (lf 2056315) (lf 133052584837166))))) (node (node (node (node (node (lf 1138823) (lf 12214550582) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 62128917192781) (lf 8255332459)) (node (lf 113809185431687) (lf 1466419) (lf 104576584825608357357961242) (lf 3211543)) (node (lf 101715631349911) (lf 12416639157) (lf 130857454813382) (lf 3473761)) (node (lf 123156108116120) (lf 1745097) (lf 62129856946257) (lf 10939990040))) (node (node (node (lf 10134610055) (lf 138550948364346) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 123709085556881) (lf 114852675792889672658419804)) (node (lf 114909770817677) (lf 6863008549520194945170) (lf 123709890863261) (lf 3309863)) (node (lf 3959644179) (lf 103916399648923) (lf 61030211084363) (lf 3309933)) (node (lf 1482921) (lf 7047094345) (lf 1085497268139327664) (lf 10940022812))) (node (node (node (lf 2885902347) (lf 1876174) (lf 2885902347) (lf 2885902347)) (lf 11142328842871013425166) (lf 16309199059) (lf 1056863)) (node (lf 10403094675) (lf 16443220149) (lf 53332555800657) (lf 3277117)) (node (lf 121508719763613) (lf 68723570860085) (lf 68727060930667) (lf 3252619)) (node (lf 12282355879) (lf 129206509461643) (lf 1126034063570518194) (lf 12482723875))) (node (node (node (lf 95118293049483) (lf 133055940280416) (lf 95118293049483) (lf 95118293049483)) (lf 62126769446957) (lf 14832803989) (lf 8657838145)) (node (lf 1677910023) (lf 11437512781245968597014) (lf 860261) (lf 3342667)) (node (lf 2214830097) (lf 1135011022429913260) (lf 9298240007367613317292) (lf 3539327)) (node (lf 15637749927) (lf 13758980237) (lf 139104664330421) (lf 16912449571)))) (node (node (node (node (lf 1335435) (lf 131953610063926) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 62128917192721) (lf 8255266875)) (node (lf 783705509597364358) (lf 63225878437907) (lf 53332555817045) (lf 3359007)) (node (lf 6789122479188201341064) (lf 12416622745) (lf 130857454583974) (lf 3162467)) (node (lf 352291) (lf 1876181) (lf 111225898279995991999184976) (lf 10201071640))) (node (node (node (lf 13355901063) (lf 1876032) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 132505178546321) (lf 139105067245789)) (node (lf 7674566190327676371080) (lf 3825639475) (lf 1135030266232471756) (lf 3359023)) (node (lf 6107389979) (lf 138001260044443) (lf 109412288176133265261412394) (lf 3457393)) (node (lf 1876149) (lf 13490512009) (lf 65428660052019) (lf 10469507100))) (node (node (node (lf 10403029131) (lf 16913121404) (lf 10403029131) (lf 10403029131)) (lf 96218744414351) (lf 1744981) (lf 974943)) (node (lf 14161207443) (lf 31339772796951) (lf 123710025212065) (lf 3408193)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 110016824868412175078228012) (lf 3187075)) (node (lf 1384489) (lf 128656686538890) (lf 2007157) (lf 1687587))) (node (node (node (lf 112710479126669) (lf 16108003440) (lf 112710479126669) (lf 112710479126669)) (lf 97318524526737) (lf 14967005335) (lf 3227907)) (node (lf 10256632912558071889926) (lf 101717107859607) (lf 1908965) (lf 3178841)) (node (lf 4362346521) (lf 35738222010417) (lf 7449960495) (lf 100065222246416)) (node (lf 15637881001) (lf 15906611405) (lf 16443580601) (lf 11677466670)))) (node (node (node (node (lf 1543577607) (lf 13825949754) (lf 1543577607) (lf 1543577607)) (lf 3288703019) (lf 114912858316945) (lf 16980598971)) (node (lf 927837190347636870) (lf 133602945179827) (lf 51133398229021) (lf 3490079)) (node (lf 828750302635278472) (lf 33539064487979) (lf 1974505) (lf 3211625)) (node (lf 1400995) (lf 113812943986823) (lf 111225898279994892218925104) (lf 123155503644696))) (node (node (node (lf 110511187435657) (lf 16912449600) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 8855378520966094717072) (lf 139104127525053)) (node (lf 7674638256168252833928) (lf 7852236853) (lf 1135028616360984732) (lf 3359031)) (node (lf 102265051635858) (lf 1126003273486385306) (lf 138004481728715) (lf 3391859)) (node (lf 30239724199943) (lf 1044949476249747592) (lf 111830139851395168316571698) (lf 10469810204))) (node (node (node (lf 11476787339) (lf 15704342618) (lf 11476787339) (lf 11476787339)) (lf 1071953480082833550) (lf 7852466261) (lf 2056415)) (node (lf 7748434236364146507923) (lf 65424767508503) (lf 123709957996704) (lf 3547567)) (node (lf 1812127759) (lf 103916399665309) (lf 139104127639757) (lf 3416479)) (node (lf 3825606697) (lf 7315497035) (lf 16980549875) (lf 15033172003))) (node (node (node (lf 1140973575) (lf 16913309820) (lf 1140973575) (lf 1140973575)) (lf 132503030849681) (lf 14899888278) (lf 3449251)) (node (lf 12282175639) (lf 101167352037526) (lf 15638225095) (lf 3359067)) (node (lf 6510092321) (lf 11806492703664302850080) (lf 16175194287) (lf 9664413712)) (node (lf 58827831894059) (lf 114912858300559) (lf 16376463544) (lf 15369355310)))) (node (node (node (node (lf 9597689991) (lf 15369453626) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 132506252353743) (lf 1135045111048913082)) (node (lf 79724190736521) (lf 102816619585683) (lf 68725987057693) (lf 3260709)) (node (lf 1946378251) (lf 11585104750433446281242) (lf 1908905) (lf 3391851)) (node (lf 10773348927599370633250) (lf 13893165191) (lf 1085498367919587536) (lf 131951596797976))) (node (node (node (lf 1138699) (lf 16912449603) (lf 1138699) (lf 1138699)) (lf 61026184060943) (lf 1728595) (lf 1139548160517701820)) (node (lf 3422740499) (lf 12148170901) (lf 778331) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 35738222026805) (lf 8781713157805590528170) (lf 3309941)) (node (lf 11745435815) (lf 12175328511995280900106) (lf 138005018599635) (lf 133051376877596))) (node (node (node (lf 13624500363) (lf 15033213024) (lf 13624500363) (lf 13624500363)) (lf 35737416622121) (lf 14832804051) (lf 8658067553)) (node (lf 954862087250813074) (lf 65424633159703) (lf 13060808269526108487714) (lf 3293509)) (node (lf 1288081172622131214) (lf 139100906021021) (lf 132507057627309) (lf 3408255)) (node (lf 7046766601) (lf 7315628109) (lf 139104664576181) (lf 16107044899))) (node (node (node (lf 9961448974183116652550) (lf 133057014022256) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1080961229026328744) (lf 53332287332377) (lf 3383707)) (node (lf 1253401) (lf 35737953558569) (lf 16040878279) (lf 3539291)) (node (lf 123705863938201) (lf 630857) (lf 1958095) (lf 133050571571216)) (node (lf 96218878664843) (lf 8781650092566125297806) (lf 8389615731) (lf 138550143057966))))) (node (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 53331750395921) (lf 8255332443)) (node (lf 113811198713999) (lf 32439284441139) (lf 104576584825608357357895706) (lf 3391773)) (node (lf 101715094462601) (lf 101717107875993) (lf 130857454813350) (lf 3490145)) (node (lf 123156108116112) (lf 1876169) (lf 62129856946225) (lf 95667712540696))) (node (node (node (lf 11208351879) (lf 1687616) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 132505178579089) (lf 114852675792889672658419772)) (node (lf 114910844559501) (lf 8929043885775664726162) (lf 139103322218653) (lf 3244331)) (node (lf 6107127827) (lf 138001394393267) (lf 59930564976683) (lf 3285391)) (node (lf 1876137) (lf 7047159881) (lf 1990771) (lf 95667980976156))) (node (node (node (lf 5033385995) (lf 15705161834) (lf 5033385995) (lf 5033385995)) (lf 11142328842320922066958) (lf 14295916691) (lf 1007735)) (node (lf 12013707411) (lf 16443154581) (lf 106390194929471084095537184) (lf 3309885)) (node (lf 121508719730837) (lf 68723570860077) (lf 62129722712141) (lf 3277175)) (node (lf 11745419399) (lf 128656686547147) (lf 1126034063570387122) (lf 12483584058))) (node (node (node (lf 112710479093899) (lf 138553498501216) (lf 112710479093899) (lf 112710479093899)) (lf 62125695672337) (lf 16443416725) (lf 3162371)) (node (lf 3691192343) (lf 11437512780695877238806) (lf 893029) (lf 3342673)) (node (lf 4362346525) (lf 1135011022429913244) (lf 1957999) (lf 83572547584016)) (node (lf 12416589993) (lf 14832771277) (lf 9298262528114529304756) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 133053121708086) (lf 1335443) (lf 1335443)) (lf 8633859947400709554314) (lf 12396716465226405969936) (lf 8255135803)) (node (lf 927820697673220230) (lf 92487031301390908245950482) (lf 53332555817037) (lf 3408159)) (node (lf 720660063086346376) (lf 12416524441) (lf 130857051930790) (lf 3195235)) (node (lf 417827) (lf 125358554317000) (lf 111225898279995991999184944) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 15704342592) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 132506252353681) (lf 139104664527069)) (node (lf 7674638247921714299016) (lf 3557187605) (lf 1008927826794610844) (lf 3457327)) (node (lf 102814874558611) (lf 846779546229620890) (lf 130307900334283) (lf 3482023)) (node (lf 1026919682631073954) (lf 15638077641) (lf 111830139851395719213367378) (lf 13825703964))) (node (node (node (lf 11476770955) (lf 15033172058) (lf 11476770955) (lf 11476770955)) (lf 792729753094504590) (lf 5973385299) (lf 909407)) (node (lf 12013756563) (lf 65424767508531) (lf 123709890896033) (lf 3473729)) (node (lf 8117414157133615939724) (lf 68723839311917) (lf 139104396091627) (lf 3219847)) (node (lf 3288670247) (lf 1679437) (lf 68727329415253) (lf 1687715))) (node (node (node (lf 112711552868493) (lf 16241279077) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849709) (lf 14161600663) (lf 3293443)) (node (lf 100615582834835) (lf 100617327796375) (lf 1941733) (lf 3211609)) (node (lf 6509830169) (lf 11806492703664571351088) (lf 16175194347) (lf 102264245534736)) (node (lf 15637749897) (lf 14832738445) (lf 1999080) (lf 13825851438)))) (node (node (node (node (lf 1543626759) (lf 12482986042) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 123709085573321) (lf 16846315755)) (node (lf 1187857) (lf 102816485367955) (lf 68725718605853) (lf 3522847)) (node (lf 828750302635262088) (lf 33539064487963) (lf 16175145161) (lf 3309929)) (node (lf 1466531) (lf 1646791) (lf 132507057856721) (lf 10201374744))) (node (node (node (lf 756688309946753158) (lf 1687619) (lf 756688309946753158) (lf 756688309946753158)) (lf 26941189349391) (lf 8855446076609906966672) (lf 1139548161054703836)) (node (lf 1204243) (lf 7852171285) (lf 1826911) (lf 3424567)) (node (lf 102265051635850) (lf 9224218816401005428890) (lf 129207851638955) (lf 3424627)) (node (lf 10846892702916925472774) (lf 1663051) (lf 134706483716307) (lf 15369207836))) (node (node (node (lf 13624270987) (lf 16107044954) (lf 13624270987) (lf 13624270987)) (lf 1071952929991475342) (lf 5973385237) (lf 1958111)) (node (lf 86321931657363) (lf 30239992635415) (lf 123709823778976) (lf 3178821)) (node (lf 1288047087359016974) (lf 139100906021045) (lf 139104127639725) (lf 3539325)) (node (lf 7046832169) (lf 5167996941) (lf 16443662549) (lf 15033720928))) (node (node (node (lf 3154255887) (lf 131957099724906) (lf 3154255887) (lf 3154255887)) (lf 132503030833297) (lf 14094483606) (lf 3482023)) (node (lf 12282159251) (lf 100617260679318) (lf 15638225063) (lf 3391835)) (node (lf 53330676293657) (lf 614467) (lf 1958123) (lf 123154966773776)) (node (lf 90068884478223274941366282) (lf 8781650092566125297862) (lf 1900728) (lf 128654538260526)))) (node (node (node (node (lf 10134560903) (lf 128655343566906) (lf 10134560903) (lf 10134560903)) (lf 11879686315) (lf 123709085573265) (lf 2072701)) (node (lf 88520417992841) (lf 133603213631667) (lf 139103322218709) (lf 3309861)) (node (lf 3959660571) (lf 11585104750433446215706) (lf 16175145161) (lf 3457387)) (node (lf 1384611) (lf 1630343) (lf 1085498367919587504) (lf 133051108442136))) (node (node (node (lf 1812062219) (lf 1687642) (lf 1812062219) (lf 1812062219)) (lf 61026049810447) (lf 63228026200147) (lf 1139544861982818492)) (node (lf 5570224147) (lf 16443154611) (lf 1843423) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 35738222026797) (lf 9224444023324234301610) (lf 3342709)) (node (lf 12282306727) (lf 129206509478091) (lf 138005018468531) (lf 138548935098396))) (node (node (node (lf 7453250302387237781643) (lf 15369764960) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35737416622097) (lf 16443416787) (lf 8658067521)) (node (lf 954862087519248530) (lf 11437233557518980268054) (lf 16309379299) (lf 3342661)) (node (lf 1288081172219478030) (lf 139100905971869) (lf 139104127393965) (lf 3441023)) (node (lf 11879653543) (lf 14027432139) (lf 16980549845) (lf 16107462768))) (node (node (node (lf 96216999387275) (lf 138554572243056) (lf 96216999387275) (lf 96216999387275)) (lf 1080961229026328720) (lf 53332287234073) (lf 3244303)) (node (lf 48929945346057) (lf 35737953558553) (lf 16040878247) (lf 3318163)) (node (lf 123705863938193) (lf 696397) (lf 1958063) (lf 138548129792016)) (node (lf 129204361732267) (lf 8781650092566125265038) (lf 8389615723) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fb22a6c4e70a99 0x1dc2441c26304d6 0x220e441876b04c2 0x1b2c442c75b0d19) (w 0x1b2a444c159110f 0x221c1b9488b8eb6 0x223e02a808c911b 0x2246043841507f9)) (q (w 0x1b42369c67b0da5 0x224e34a83750cf2 0x141244ac12d1031 0x1d6c356489789be) (w 0x226e25d84ca9133 0x2214380489d82ea 0x19f43ac8650913f 0x1c043ad87589143))) (q (q (w 0x132c452c6511147 0x1af63ad86bc914f 0xffa454c2f905e5 0x1d6c39448ab804a) (w 0x106c1c748ad8eb2 0xf041c74415882a 0x22be33d86968837 0x81c12b48b182b6)) (q (w 0x4640f883349167 0x1a34356815b0486 0x9841ba46ad8cfa 0x1d8e3b18650916b) (w 0x1a5c328867b0ec9 0x1abc39786928d2f 0x22e607082f2916f 0x22ee305860d102d)))) (q (q (q (w 0x5d445ec12d02b5 0x12ec25e884e917f 0x5d40b887769183 0x65c15180109187) (w 0x1a643a686b2918b 0xea147c19d051e 0x9bc2cf46b38042 0x232645b815a918f)) (q (w 0x232e0b780e702b9 0x18e2466c2b90549 0x1b2a467c221044a 0x153c2ce48d18d7a) (w 0x23560e2850691a7 0x171a46bc5710a2a 0x221c0ae48d98baa 0x1d5438148db86e6))) (q (q (w 0x107426a48dd8ea6 0x19f633e875091bf 0x1b44470c7090e0d 0x1352472c4c911c7) (w 0x19d435b48e78852 0x19f633e868c8ceb 0x1b32346c89f0991 0x1bd235bc7530eaa)) (q (w 0x227e38086f58eb6 0x23a640b86011049 0x1a3c35fc7550d7d 0x23b632f886691d7) (w 0x23be42786651051 0x1d423e9c7d30021 0x1f9c00848f18dea 0x1f2e3e580108fcf))))) (q (q (q (q (w 0x423ebc7d70021 0x19cc36f47c78f8e 0xe3a479c6a10702 0x1354251849f082e) (w 0xe641fb48f589a6 0x1d7e3af865091ef 0xe3a47ac4c111e9 0x942251c4a3093e)) (q (w 0x19dc35748f9838a 0x23ee36782450d5f 0x4d609b800b0269 0x4209bc411071d) (w 0x1ad23ecc38f0fb2 0xc7235ac6cb0eb6 0x13c431b48fd850a 0x19d434848ff89de))) (q (q (w 0x1a463e180108ceb 0xbda358c67b0d61 0x1d543a947c3838a 0x1a5633c86949203) (w 0x19e633c87070991 0x18e2481c6d70701 0x1a82482c4ef09e2 0x95a339c19d0ce6)) (q (w 0xba400886a180a6 0x7ec19a8331019e 0x24262ea85f2920f 0x13ac485c4f10b89) (w 0xccc02c8330921b 0x244644c8700921f 0xbda489c8e306e5 0x94248ac193032e)))) (q (q (q (w 0x81c29f4917840e 0x17542e249198c36 0x247626f853a9237 0x95248fc8fb06e5) (w 0x1d5437b4921838a 0x24961cc83fe9247 0x1432493c5d50bdd 0x232494c1bd0a32)) (q (w 0x24ae1ff83f700ae 0x22ec40f860f10a9 0xf8409a805e9177 0x24be0e28256925b) (w 0x24c61a183410f7d 0x19441b9888b0eb1 0x1ef41a088229117 0x224e449815c9267))) (q (q (w 0x195410286a10669 0x1f0400846a18cae 0x245648a8010926b 0x37a3e7c7cf0021) (w 0x13c42e142bd857a 0x814129493789d6 0x91445b815c9273 0x12ac1b081509277)) (q (w 0x24fe2238474927b 0x17c234bc69702b9 0xbca4a0c4ed09e2 0x1cb2077c0ef053a) (w 0x15b43fc49438cee 0x15a43fb494590ee 0x13824a2c9450ad6 0x21824a3c05b0a7e)))))) (q (q (q (q (q (w 0x213a4a4c7f30ada 0x252e3d98867092e 0x25361c283890875 0xffa38dc75b0e35) (w 0x7d418f439d873a 0x97c1ba494f8692 0x254e47d837492a3 0x9ea39bc74b0e6d)) (q (w 0x1adc1b8474b83ce 0x255e277856292ab 0x256615c82c10665 0xc724adc6cb06e1) (w 0x199a4aec37111a2 0xc34c895f8e9a 0xcec1994961833a 0x1cd63aa873492c7))) (q (q (w 0x199e33486670005 0x842334c02d07fd 0x234418f4965843e 0x25a620c838e92cf) (w 0x209a33dc67b0d85 0x1af43a846c38686 0x16402d854092d7 0x15402b854092db)) (q (w 0x25c62a7853a92df 0x95a33bc6770d9d 0x19dc396497383e2 0x1cb62a786368cef) (w 0x94a38fc72f0e3d 0xc724bac221044e 0x1d5438e49778516 0x16662cc85608e3b)))) (q (q (q (w 0x16724bcc5430c79 0x1d34374497b8a2e 0x1d3437046e98dae 0xeee1c083bb0dae) (w 0x1dea370c41d09a1 0x9843bdc7f904be 0x220c3bd497d846a 0x25fe2a2862a8ef7)) (q (w 0x11ea4c0c4bd1051 0x15142c849838732 0x15f41cc8400930b 0x23de2be88f6930f) (w 0xfda4c4c3490f59 0x17342f7498b8722 0x263e0d48282931b 0xe3a4c8c22706c5))) (q (q (w 0xb0c2f3499388ba 0x9fa4cac5ef0bee 0x263213fc2810346 0x14442fb42818a22) (w 0xc424cbc2f9131b 0x7ac2fb49998572 0x4de20b81369337 0x26762b9841d07ed)) (q (w 0x1b5a3c2c7850021 0x1b5e1c0800312be 0xa26143828912c1 0xe3a0cfc19f0021) (w 0x13c44ca44298852 0xa7c17b495f8bde 0x13541f384d2933f 0x268e14f83389343))))) (q (q (q (q (w 0x1fba479c8f30339 0x1dec2b9877304be 0x19743328834934b 0x244e48984c6934f) (w 0x12c625883890965 0x1cc2259c40d0995 0x118c2e149a98e12 0x17bc0f685f29357)) (q (w 0xf9c1f780ae935b 0x24762bb891c935f 0x26c630c829f0b95 0x131a4d9c7550d1d) (w 0x248c3ae48a5914a 0x12443288483136b 0x14324dbc4b90cba 0x5724dcc3af0752))) (q (q (w 0xdc24ddc2e30cea 0x10d24dec65f06a2 0xe1426884d302fe 0xfb42b149bf8712) (w 0x2676260899c8ac7 0x8e01183ad0075 0x195c1d6c5150b45 0x270e09681589383)) (q (w 0x10a237bc9b30ded 0x8ac2b144238846 0xcc2214c5a30b3a 0x5622b1c2bf058a) (w 0x186432c49b3823e 0x271e3088636938b 0x2d4058801d0075 0x260e26189829393)))) (q (q (q (w 0x272e3008491090d 0x273602d805307f9 0x1bec2d787090e71 0x19c436486e4939f) (w 0x1c1a4e8c003077a 0xa7c2e247079352 0x274e2eb838e9353 0x27562e682850b8d)) (q (w 0x275e0df85190a0d 0x19424ecc16f0f0d 0x175c2e149db8eba 0x277e24888a493bb) (w 0x19443a987550eb9 0x1b7c1c047538c4a 0x1d763a886268dbf 0x18aa4efc60113bd))) (q (q (w 0x5dc1b889e18d6e 0x82c46249e38686 0x279e33d876493cb 0x1aea4f4c6510642) (w 0xb8c3b286bb8daa 0xb423a49eb8ca2 0xae42f949ed88e6 0x27c61a4831c93df)) (q (w 0x13424f9c89f0991 0xe3c4fac3ed07d2 0x22b6456865093ef 0x17da4fcc1e705e9) (w 0x27ee28e850703c2 0x27f62ec82950b89 0x15dc4ffc6170cb1 0x280e25f87f29403))))))) (q (q (q (q (q (q (w 0x271a502c5150bdd 0x3c44ec49c78baa 0xc823e0c7c10022 0x5d43f64a07825a) (w 0x1d643ad87010992 0x1d6624886010ca2 0x18a23adc0310159 0x4b42434a098b9a)) (q (w 0x1b7636e83809417 0x283630084bd0ca1 0x1682507c9ef0b8d 0x1ba41c04a11843e) (w 0x1bee38486fa8dd3 0xf224f3c9e70ca1 0x284e29d853900ba 0x13224f3c9e70639))) (q (q (w 0x228e2488a0d1146 0x26d632889b50909 0x1342370c4c10dc1 0xe642394a0d897e) (w 0x285e28a859c942b 0xbc250cc2ff06e9 0x1aca50dc2f30056 0x31c15e41e383c6)) (q (w 0xaa60cb82a8857b 0x179a0e5c1930395 0x66427045e789e2 0xa9e0cb82a689c3) (w 0x842106c1950419 0x6541074211832a 0xa960cb82a4841f 0x15922b0c4ef0ac1)))) (q (q (q (w 0x65c466456589de 0x233626188f68d67 0x247247bc19512c9 0x6340fb491d8c2e) (w 0x2276332889c83ef 0x7e21dec3770779 0x139428941f9831a 0x174e27485d28a27)) (q (w 0x152a2e8c4e90ba1 0xde4221454b89ce 0x6e60c581b88887 0x13720dbc18b036d) (w 0x64426d44dd8322 0x232e25d88ca89b7 0x24f24b2c0f1127d 0x13bc2cc493d80e2))) (q (q (w 0x270e25e89c28b33 0x272a448c5811121 0x198425949cb8972 0x22fe25d88be8967) (w 0x253a147c18f051d 0x18044db494f8c06 0x26fe25089be936f 0x24b21bbc37713a1)) (q (w 0x6644a3492d894a 0x244e3328912928f 0x241a4e8c4b913bd 0x12ec45149078342) (w 0x277e0b589c29147 0xa337c66f0005 0x19ac00146718ce2 0xe33680028cd7))))) (q (q (q (q (w 0x672336c6990339 0x1a740ce46998d36 0x67634f819c8d37 0xe0234ec6d90701) (w 0x1d1c2f543818db6 0x1b663a185ea8d3f 0x17aa36dc7490bd5 0x1d9432845eb8e82)) (q (w 0x19463b086508e83 0x1a02343c7550d0d 0x1c2434446818e5e 0x1a0e36a86828d13) (w 0x1c32345c6d50d15 0x1d3435146d58e9a 0x17ae3a685ea8d47 0x19aa384c74f0e1d))) (q (q (w 0x1d3c34e466b8e9e 0xe3a280028d3b 0x1a6a34cc7450d31 0x1c9c1c0469b8e4e) (w 0x1b8e37f86e28703 0x1b72337c6ff0cdd 0x1b2435546dd8dfe 0x19c636486708d57)) (q (w 0x420c9c1930021 0x65400841998332 0x65e0cb8010832b 0x420d0c1a10021) (w 0x1f7c00846c98fc6 0x463d280108dff 0x6ba004c009035d 0x3c0d7400d801a)))) (q (q (q (w 0x6be1bd84dc801f 0x6ba1bdc37b09b5 0x138c1bd41af89c6 0x136e27584e086f7) (w 0x24b226ec3e90b31 0x1644a344e187de 0x1c3625f84748b33 0x228a387c65d13a1)) (q (w 0x180c4f147278cba 0x1d0e1f084d08e5f 0x1aca3a2c12313e1 0x240cb474785d6) (w 0xd041b84749801a 0x1d3e02c820e8e9b 0xce41998221041d 0x1d8600580d10eab))) (q (q (w 0x16423b2c8a10d95 0x19dc2c847a5915a 0x1f8e22e89aa8fbf 0xf2a451c5710cb1) (w 0x22b61ff83f700ae 0x24b623984f50bdd 0x1f8a4a3ca150fdd 0x26ae22e8463125a)) (q (w 0x13f623984fd0cb1 0x16742d1822b12ad 0xe3c27e89dc93a3 0x18ec117856089fb) (w 0x27c62228a1493c7 0x100c20f88830b21 0x287e1a78672943b 0x18aa510c5d71409)))))) (q (q (q (q (q (w 0x19dc1b94a238cfa 0x27c43f74a258686 0x27c625f87f5071e 0x1344513c3e11199) (w 0x27841b94a298822 0x27c451487ee9457 0x1f7c1b949f1897e 0x28a63b283748fbf)) (q (w 0x3400780091269 0x28be21e85c6945b 0x14542144a31850a 0x22a614288a89467) (w 0x168c2a182591455 0x1e9251ac5150b3a 0x3e449a47a58a8a 0x12f43f84a3781ee))) (q (q (w 0x28ce2b88a329473 0x28ee3b1869502b1 0x18a251ec6d306e1 0x13e432c4a3f8ea2) (w 0x11742f784bf08e6 0x29063fa838f08c6 0x18a43a285ab0909 0x117432a89468e8b)) (q (w 0x251e3fa838f1482 0x64a520c0e108f1 0xa1445c4a43804e 0x152c36e87249173) (w 0x15c49a454b843a 0x291e25f84d2948b 0x292626085790cb1 0x1304525c57d0cb1)))) (q (q (q (w 0x293e2bb8658949b 0x18ec2ab82c11459 0x177c4d685f30c6e 0x10f450a4a2d8fea) (w 0x19642be87ee94a3 0x18da529c7ef0982 0x11d24f1c5df13c6 0x154c2cf4a55887a)) (q (w 0x29662e685f294af 0x296e2f9845f1429 0x1d1624b81230e89 0x1e1c4ef83991481) (w 0x24043a287a702fa 0x1b3444286bd0dea 0x220c1a183730d96 0x1dac3fc81610fda))) (q (q (w 0xdd417c8a5a8e8b 0x220c50e87330da6 0x1fdc4a285450fda 0x19543a287eb0c36) (w 0x1fe420f81610bf6 0xdd433b85928e8b 0x14443f688830ed7 0x25142f985ef05f2)) (q (w 0x1d143fe86130bbe 0x1fbc370841f0ff2 0x134c0b089f10ff6 0x294c32a84d10806) (w 0x1fc43fa838f128e 0x125c24247459472 0xb1431e47eb8242 0x181c4e78482928f))))) (q (q (q (q (w 0x53c06280dc939f 0xf8429c49df82a6 0x1ba63748442943b 0x290625484ab071d) (w 0x112a529c5450c49 0x296e23c8473019a 0xe5c2b885170a09 0xac07a81ca94bb)) (q (w 0x29861cb850494bf 0x167a531c4df14b9 0x225a532c5a1075e 0x137c29c48978aee) (w 0x170a534c57714cf 0x29ae30885db088a 0x234a536c5dd0b89 0x3cc4ec48d38ade))) (q (q (w 0x19cc38c47c18f82 0x29be1cb84728e33 0x141a538c8e3098d 0x284a539c50f0756) (w 0x299e26f8a6707c2 0xa9a53ac39f08f1 0xce419a8a778576 0x29ee346815894f3)) (q (w 0xcd253ec6cb06e9 0x2a061058a7f8262 0x2a0e07980f11269 0x1d82542c3431115) (w 0x80c19a476181a6 0xe141d48a5a950f 0xe141cb8a5a9513 0x15c428b89d09517)))) (q (q (q (w 0x38452a45178706 0x2a3e14f82f0951b 0x45408b80c301bd 0xbe42e685f081bf) (w 0x1b4c48083710c52 0x100c264870b0e06 0x1a9c0fb4a35946a 0x145451a46998d32)) (q (w 0x19e633c87628d4f 0x141c282802f0395 0xbd415c82a8946b 0xbe42f94a9185ee) (w 0x14e254ac3711527 0x147c1c74a978aa2 0x2a6e28d85049533 0x29d2530c51b14c1))) (q (q (w 0x118c4ca4a9d81f2 0x2a8628a8a05153f 0xdc2551c5510b39 0x13ec17a4aa58686) (w 0xc2c07a85f708f2 0x2aa61a18372954f 0xac0f082ed0395 0x17c2285c4790a16)) (q (w 0x18ea555c5e1060a 0xa9a556c5e106ae 0xcc4557c335019e 0xe141d789949563) (w 0x2ad62c5862a9567 0x16be3af87370b5d 0x11da55bc29d05ed 0xbd422f8ab989f6)))))))) (q (q (q (q (q (q (q (w 0xc2c07a85f70be6 0x1894140858c9577 0x1c0c48087051286 0x2af621e84768503) (w 0xcca55fc3050be5 0x179a560c3550522 0xd8431e4ac3858a 0x2b1e3098557158b)) (q (w 0x17da564c5df0bdd 0x2b3628e8acb8612 0x14842cf81e70bed 0x2b462a7856f159f) (w 0x2b4e1c283890e89 0x1962512ca250b25 0x4b42424ad58c36 0x2b66309865895af))) (q (q (w 0x108c5514adb8aee 0x2afe2ec8abe9547 0x28d24aac9550c51 0x9dc2d24add93f6) (w 0x2b7e1a186a68b4b 0x562570c22f0c75 0xa7c1994ae381ce 0x176414c85c695cb)) (q (w 0x2ba62ad863895cf 0x2bae26f857714c1 0x2bb62ea851b0bdd 0x2512577c3bf1199) (w 0xe642824af18a2a 0x2044a64af38afa 0x136c1e283f70802 0x17cc50282ed0a1e)))) (q (q (q (w 0x296c23c845f146e 0x1fa42be8a150732 0x120a3f4c7fb0bd2 0x294646683b714a2) (w 0x945418a3701f5 0xe3c23c83ff088e 0x1fd450a8a8b0732 0xe6c4558478946f)) (q (w 0x28de1e28a369157 0x2942254c4a91459 0x1d8c37d87ef0c0e 0x2332528c7fb0c0e) (w 0x28de2b38aef146e 0x2a0e26d8af115e5 0x28de3f78a51146e 0xe3a528c0810801))) (q (q (w 0x1d643fe4aef88be 0x1fcc3f48a370806 0x117451647598fde 0x184c50a839914b6) (w 0x11e452f850e945b 0x297e1cc8af30a3a 0x5bc3c38a2d09b6 0x13243ac857d0fde)) (q (w 0x1fec30388a10e02 0x1fbc3f48a370806 0x20449a47598fe6 0x1f044f94a2d810a) (w 0x10041db83c50906 0x111c502894d145a 0x10f452d847908be 0x181c3f98a150732))))) (q (q (q (q (w 0x159c54184030ff6 0x1fbc3f48a370eb2 0x1d662ef838e888f 0x2b72254c6130951) (w 0xe3a3e0c5f70616 0x111c3f847e993c6 0x22ac52283fe888f 0xcca4f1c399119a)) (q (w 0x33423c49f38196 0x278e50a839913c6 0x28de1c2839114b5 0xefe2bc83bf152d) (w 0x291613282690ce5 0x1742541c11902b5 0x292a39ec6dd0e7a 0x278a54bc7ef0c22))) (q (q (w 0x1fbc2be82810806 0x185c3fb85450bf6 0x297c4ec84c88503 0x28544f185bd0806) (w 0x185c4a282810afa 0x1fbc52587ef0ff2 0x115439e42818ffa 0x189420282b5856a)) (q (w 0xf141fe47f78c56 0x24d62bc8a2d126a 0x276622480f708e9 0x18924eec44513b9) (w 0x1fca15ac62b056a 0x111c54b84470502 0x278e1f1859c8503 0x104c2b98515119a)))) (q (q (q (w 0x104e20989689497 0x281450a85b715e5 0x10644c549698a2a 0xa044b484469317) (w 0x79c2d142818fde 0x25a62ea8a04888f 0x22b252fc3991159 0x278c4e84a978722)) (q (w 0x121c37b815e93c7 0xa6c2e34add825a 0x264e1f089928537 0x195c3e0c5150f81) (w 0x195c26f87c095e3 0x1fbc26182808f83 0x2bd638384ca8503 0x1fc257bc51515e5))) (q (q (w 0xa043f987fd0922 0x11e40668a1495f3 0x2bda57dc3990986 0x28b41ce4afd89b6) (w 0x24d62bc84c3126a 0x130c1cc84a914b5 0x1fcc3f884930f4e 0x17ca140c7ef0502)) (q (w 0xac0e584a985da 0x296c23c845f03ca 0xe6450a850f0a0a 0xa0426d84c30afa) (w 0x17da140caf90fde 0x2a6a3d3c51d061e 0x72a3f8c57d0726 0x184432c4a2d83be)))))) (q (q (q (q (q (w 0x130c57c82811537 0xa063f7857d0fde 0x2b4c09b84c109a9 0xa040bf87f50fde) (w 0xe44224847295f3 0x2c06462833295ff 0x2b4c09b84c109a1 0x2c0e3fa87ef0502)) (q (w 0x24ae1c888ab1255 0x130458184a50e8a 0x1fbc1408ad3026e 0x12d23a2caf90fea) (w 0x4dc2688745144e 0x1fbc26087f515a6 0x1d163f7857d0502 0x4dc2688a370945))) (q (q (w 0x1fbc26087f515a6 0x24aa3a2c7450502 0x1d144f88aff126a 0x13043fa8ad3026e) (w 0xe0c54b82810fde 0x2b4c09b874513e2 0xa043f784c10fea 0x17ca140c7ef0afa)) (q (w 0x118c1c747458bc2 0x1fcc33287ec9257 0xa0432f87ec8fe7 0x198c3f647fd8ffa) (w 0x146c25149358502 0x2a5e49a87f8944f 0x28124ddc0e71375 0x128c28f859d0c5e)))) (q (q (q (w 0xa043f987f509a2 0x2812569ca970ffa 0x2bfe2118af98bbe 0x1ff454b8ad30fea) (w 0x1fe23f9c2810fe6 0x1fce3f989350ae2 0x280a3fac67b063d 0x1fcc14087ed0cca)) (q (w 0x1fce30d8a4e8503 0x24043fcca590c51 0x24d626186588ffb 0x48c2424a038af2) (w 0x2a5e2888592949f 0x2b4e01580cd0325 0x11e2581c1c704a9 0x81c19c4b058736))) (q (q (w 0x12444728aa8960f 0x2c2e26f85409613 0x2aa24c2c5691309 0x17fc4bf49e193c2) (w 0x19de33b898492ff 0xd2c1b882b30c51 0x96c12e866c961b 0x180c4b38aa8961f)) (q (w 0x3942404b118686 0x282e3078a0a9627 0x2c56093812b0cdd 0x2c5e25284a1071d) (w 0xc041b84b1989a2 0x9740ce4b1b867a 0x343484b1d84b6 0x28b2348c809001e))))) (q (q (q (q (w 0x1a42516c0270496 0x20c12a46918012 0x2c861038334963f 0x1002591c26f04a5) (w 0xaec31d4b258112 0x95447b8256964f 0x2ca6309872c91ef 0xf2a595c1bd0a0d)) (q (w 0xf8c1e44b2d87be 0x2a12597c5410a76 0x20243484a858c06 0x2cc615183328d23) (w 0x8a599c6650ec5 0x8e05680b103d2 0x3160a780c502a5 0x2d40f783b31391))) (q (q (w 0x89c115863c966b 0xa642ec85c4966f 0x2cee0de82509673 0x2cf619a80cf0661) (w 0x2cfe09084bd02b5 0x25fa5a0c33b06e5 0x253e1a4894f12d6 0x25ae1cd808507fd)) (q (w 0x16c254fca9f0bdd 0xafc1534b438516 0x11cc5698478968b 0x2d261ef8432968f) (w 0xdaa4b3c96706e5 0x65a5a5c2270576 0xafc1524b4d8196 0xffa5a7c5cb0b86)))) (q (q (q (w 0x85c4b04b2d965a 0x2d461028a7892c3 0x19de13586771551 0x95a5a9c1c505e9) (w 0x24925aac1950326 0x7940e54b578b02 0x1dda5acc5050a1e 0x98412f88630842)) (q (w 0xe762be839c96b7 0x2d625aec3990a1d 0xfb42574b5f8732 0x2d8e31d863916c3) (w 0x2b525b2c2630edd 0x1cd42d94b678af2 0x2da635882408b67 0xb825b5c57915b1))) (q (q (w 0x13b45794b6d8516 0x98450c4b6f89d6 0x2dc61cc84789433 0xc425b9c3990a19) (w 0x2dd62f989ad0582 0x143a319c6331585 0x141a561c0270052 0x6c41204b778a2a)) (q (w 0xa1c1a2831a96f3 0x13542508136850f 0x2df629a83ca96f7 0x128a5bfc55f0c79) (w 0x184c5244b818726 0x18542ea89a89493 0x2e0e2b9897a9353 0x1d242ab835b0c71))))))) (q (q (q (q (q (q (w 0x17bc35982b909da 0x170c06985f3135a 0x15025c2c5d50b8a 0x1dca5c3c53b07c6) (w 0xd443d94b8980ee 0x20ac0b987709717 0x2e3608f87ae82e7 0x14ea5c7c1e70be1)) (q (w 0xe3a5c8c56f0aa6 0x1acc1018b8713ba 0x26b42f982b90e92 0x170c06985ef09da) (w 0x230c0b94b938b8a 0x230e331887e82e7 0x2e4e2f7851b1725 0x209a5cac65b0b19))) (q (q (w 0x2e662c78b9784c2 0x1b225c9c5771725 0x2e6e438800d0012 0x9425cec57f04a5) (w 0x3400481950326 0x9440298a42973f 0x18641534a4384a6 0x290a5d0c335065e)) (q (w 0x3c5cf4ba3967a 0x2e8e5d18334973f 0x11742254ba583f6 0x3400787ca974f) (w 0x9425d4c82d0012 0xfa44ab4bab8aea 0xcca4abc59f0b46 0x143a5d6c3390442)))) (q (q (q (w 0x137c2834baf89be 0x2ece16083309763 0x2ed60f381e104a1 0x14ea5dbc35b1561) (w 0x184c2bd81ff0aae 0x2ece15c8bb29773 0x1efa5ddc40d1091 0x168a5dec4910926)) (q (w 0x124c3d54bbf8846 0x153c2cf4bc19032 0x2f160e182f69787 0x2f1e2bd861b165d) (w 0x2cc25e4c5770a19 0x127442d4b318c32 0x12d25decbbd0f62 0x18e24d0c4d31342))) (q (q (w 0x32c5d04bcb8baa 0xfb42b04bcd865e 0x2f1e1038bc6979f 0x28ba459c57b1165) (w 0xe1425a4a2f8b9a 0x2ef44a54bd18706 0x2ef61038bb49297 0x2f3e31c8bcf0c75)) (q (w 0x2f4e23a89ed01f5 0x141a581cac31605 0x2f5630d861909b6 0x2f5e212842b071d) (w 0xfa41d785970861 0x9401582548b2f 0xbc45a6865717b3 0x128c2574bdb85ea))))) (q (q (q (q (w 0x2f762318a4107ce 0x10e25efc56b0b25 0x10ca1c1c4370706 0x16419944378712) (w 0x195415f82c50ac6 0x89411582508873 0x1541084be18cae 0x68c5da8be384aa)) (q (w 0x145a5f2c1e703c2 0x1cb228bc3850846 0x25ea396c54f128e 0x2f7431e49478ae2) (w 0x15c42cf4bdd8c72 0x2fa61138be78a2a 0x11ca50bc571142d 0x183c5274beb89ea))) (q (q (w 0x2fb62b885a2949f 0x141a5f7c42309a1 0x78426d8bf18ae2 0x2fce4d685f70baa) (w 0x136c5fac1e10a0d 0x17542908ad10bee 0x17c25fbc571135a 0x2fe62f0863f0582)) (q (w 0x26825fdc42d071d 0x2ff632a84d308c6 0xc7a5ffc35f0c75 0x226435e8243007e) (w 0x30060fa856d0c1a 0x1942601c51d0a0d 0x233c48e4c058c06 0x12dc26888c0980f)))) (q (q (q (w 0x302e2a88a989813 0x4e2606c51b071d 0x195c1fd4c0f80b6 0x15cc2d143f987f2) (w 0xd9c0d4836887f7 0x269c476882a86cf 0x29041b0863e86d3 0x246e308891a91db)) (q (w 0x5dc33282ff1451 0xbe0178b46934f 0xafc2dd80d30551 0xe141c484349453) (w 0x2a7c4ca8c1189a2 0x304e15f82f0932b 0xaa260ac05504a1 0x305e17a82f10196))) (q (q (w 0x18fa60cc40309a1 0x306e1c4849f0ac2 0x2d4a60ec57b15b1 0x2245ab4c1f81ea) (w 0x305660a825496af 0x9525c9c6171725 0x255a610c1eb03ca 0x58c5714c238a42)) (q (w 0x11cc1d585f695c7 0x2f2e3088bca8757 0xccc19a82051699 0x309e2bf8658984b) (w 0x6e2355c6ab0dc9 0x1c54351869d0002 0x13940e985130e26 0x122c4bc85908003)))))) (q (q (q (q (q (w 0x2b763078adc8e2b 0xe3a06cc0d9022d 0x8ac26e45e58bca 0x18ce231863289bb) (w 0x2ab2534c61714d1 0x15ec48c4aad8c2a 0x261e26189869233 0x2852614c6150cb1)) (q (w 0x186c5404a158986 0x2aa632f8aa89503 0x24a2505c4bd1415 0x196c4c249298ae2) (w 0x262e261898a930b 0x25aa56cc56f15b1 0x3c3a4496b8986 0x2ce630c8b388e93))) (q (q (w 0x2e12143c603050d 0x10645c14b858c22 0x30ae2618b049707 0x2cea4bfc65b12fd) (w 0x15bc5e14b3b8afe 0x1cb6309872c9787 0x2d725eac65317a9 0x3e45e24b5d8afa)) (q (w 0x16662758598978b 0x22f23f5c4bd0fd5 0x130c45548bd897a 0x28de2618a369157) (w 0x302a599c4bb1665 0x19743974c0b89de 0xde61bc86e88e5f 0x1cf2374c4c314bd)))) (q (q (q (w 0x1f04500473d89d2 0x253e32d894e8f83 0x2dc233bc6630ced 0x15f45af4a5f8986) (w 0x23b60d588ec96bf 0x299a5b8c1a31845 0x197c4aa4a678c2e 0x2a8e2b78aa292ab)) (q (w 0x2c22512c65b1449 0x197c5864b098972 0x2e663308b98961b 0x24a353c5710d4d) (w 0x262a048c091000a 0x18043f540938ae6 0x1ba62be86e88fd7 0x2d5a4c5c65f1621))) (q (q (w 0x2c5a84b118986 0x28663318a1896a3 0x299a56ec4bd15b9 0x19945844a678aee) (w 0x2d5e2b58b989613 0x2b7a542c65f1509 0x19943534adf8cca 0x2e6611285608d4f)) (q (w 0xe001867f00f9 0x23ca03ec57f125d 0x894108467f843a 0xf22108c251182a) (w 0x13bc50948f387be 0x13ac611c38b125f 0x13b4277859e985b 0x30c601282f4985f))))) (q (q (q (q (w 0x305a619c5150bed 0x14542f84c35838a 0x30e60e282f0986f 0xa845d481fd0341) (w 0x1645214c3b852a 0x117421a84d0987b 0x83261fc3850712 0x83629d853900ba)) (q (w 0x141238cc7190a25 0x13fc2e24c4189b6 0x17c415f82f29887 0x14ec5c38564988b) (w 0x311e0078b548acb 0x4ca536c61114d9 0x940474c498192 0x2eaa625c255182a))) (q (q (w 0x23c43144c4d83fe 0xecc01d4c4f8fd6 0x314e029808e98a3 0x167a62ac0f505e5) (w 0x18641984c578a62 0x316e2ad863c98b3 0x66262ec2250661 0x13ac004800d001e)) (q (w 0x3186148874898bf 0x34631c00f0325 0x319e22f85e698cb 0x31a63de849710b1) (w 0x309a362c69b0d89 0x15ec5d14c6b897e 0x2d1a636c61b040e 0x46c3384c6f89f6)))) (q (q (q (w 0x394338411d823a 0x31ce0df8c6098e3 0x1c1463ac94317bd 0xcd41ac8c6098ef) (w 0x15dc29f4c798672 0x31f628e85f098f7 0xcba62cc29f18b1 0x3dc1794c7f825e)) (q (w 0x320e30a86389903 0x1432642c33b0661 0x17ca643c57f073e 0x146c2fb4c898bbe) (w 0x9c6184c8b8946 0x32361d785f69863 0x179e14f82910bcd 0x323e19c805312e9))) (q (q (w 0xcc2648c1c304ad 0x89c60a4c8f991e 0x320614e8c809927 0x32562b2822b0a75) (w 0x31ce1798c7305e9 0x28be2428a2f0c51 0x1d8c45086fb0ea2 0x228451f4c978c02)) (q (w 0x14742fb4a3f8c02 0x326e14582e29933 0xb0c0f082ed0621 0x11c42fb8a050a1a) (w 0x317a64ec5150ae2 0x317a64fcbb3176a 0x27b2650c3050612 0xcca651ca5b08be))))))))) (q (q (q (q (q (q (q (q (w 0x17ca652c61506ae 0x3c3c24ca78622 0x1e640048799001a 0x32ae0fd8b3c9953) (w 0x32b600780090329 0x1f3a657c4c3107d 0x2114007800d0012 0x32ce08f87b09963)) (q (w 0x25c265ac15b117a 0x145451a49718c26 0x32e6306831e996f 0x28d2659c12d1965) (w 0x15bc4b84a358ae2 0x28d628a8a3492e3 0x181440f4cbb846a 0x243eb4cbd8c12))) (q (q (w 0xba65fc00d001e 0x1eaa017c655000a 0x22dc45e4cc18242 0x217c65f4cc38486) (w 0x24464888242997f 0x330a5cdc00f1735 0x2da43a04cc580ee 0x331e21083fa96d3)) (q (w 0x2582602c65b1809 0x332612282410082 0xdc2665c26106e5 0x144a666c2ff02da) (w 0x3cc0ca41d383a6 0xc1407d4ccf81e2 0x33460058005061a 0x2102669c5e106d1)))) (q (q (q (w 0x1bdc3f54cd58986 0x336603c866e99af 0x336e12f80771125 0x337627884ed0bdd) (w 0x220e4be88831061 0x1954269862d17f9 0x2ff62b688468c5b 0x2c405681e904f9)) (q (w 0x125c32f8c4e99bf 0x32c2627c3510c02 0x171a670c30d061e 0x14cc1074ce3853e) (w 0x7145f045338afe 0x8c411580b099cb 0x33a6245814e99cf 0x33ae096807702b5))) (q (q (w 0x33162b681f51989 0x1cfa50fc34b143d 0x1040fc4ced948a 0x2ad655a867883f3) (w 0xace1598ced0ba1 0x7e612081f90489 0x6e2676c5a7182d 0x6e612082430032)) (q (w 0x10242c683a70995 0x6da265c64d0c96 0x12641dd464d8036 0x323a1ddc4910936) (w 0x132c1dd4c8f840a 0x24044a188e112fe 0xdcc36686cf0da2 0xedc50543bb8a8a))))) (q (q (q (q (w 0x33c6539838e99df 0x33ce33686a30371 0x66267ac0850739 0x1fc49c4cf78262) (w 0x33e638f852a9273 0x1e9267dc4910991 0x22412947a58ad2 0x1e962ff87a499fb)) (q (w 0x300a67fc1290ccd 0x15ec26f8c03837a 0x2f9c11289569a03 0x151467c8c049a07) (w 0x1d02602c6030ad2 0x107c26a4cf98fea 0x12845eb4d058982 0x1742683c4d509a6))) (q (q (w 0xe8c1bc4d098e7e 0x342e510842286f3 0x28be4808923145d 0x1cf2686c07304a9) (w 0x18a41ec83a308b6 0x131c31584c9027a 0x10741d6445b893a 0xc7c475815e8e7b)) (q (w 0x196c2068cfa82bf 0x343e075866699f7 0x109c2168a21071d 0xe8c36b49c19382) (w 0x4b42488a7a9a23 0x2f0a689c65d0976 0x23941ba4d158a32 0x18f45328a4091cb)))) (q (q (q (w 0xb6c18e4d178ab6 0x134268cc6bd1142 0x124c5274d1b826e 0x174e22885d29a3b) (w 0x17da351c6a30cd9 0x2efa68fc30f0a42 0x18244bb4d218a3e 0x18442ea863a92ef)) (q (w 0xdc4167831c9a47 0x1b2c35e8976859f 0x349e2ab8bca9a4b 0x34a62a18403142d) (w 0x2a563a086d31529 0x2c2a695c3ed071d 0xb440ae4b0b8c2e 0x91c0aa82e69a5b))) (q (q (w 0x33fe0928cfe9a5f 0x6d40d98d318cda 0xc6c1438d2f068e 0x19ec35d86b113d2) (w 0x343a0d9c6030e82 0x130446f41b581d2 0xd1e21784d4850f 0x16d246fc559071d)) (q (w 0x1cfc1bd85b10ba6 0xdee33686730daa 0x33622e9c4df1709 0x34c15246d580f6) (w 0x163c1d28512970b 0x86e10d821d0b22 0x33662a7856f0b41 0x15dc26f85db19e1)))))) (q (q (q (q (q (w 0x343e25184d299e3 0x28ba697c8b70485 0x23f43018491025a 0x1a7a699c603025a) (w 0x1bbc240469f8702 0x8ac29f469d8d3a 0xeec29646ef843e 0x180c0fa85451802)) (q (w 0x9841b986cb0e36 0x2a621ddc6650686 0x2a662d085a30aba 0x2a645fdc42717f5) (w 0x34d603580b09803 0xbc460a8bd91699 0xc7269bc1c516a6 0x221435e89c31172))) (q (q (w 0x34e609683730d96 0x29b25edcc1517b5 0x33c2536c4df052a 0x5ec0a745558aaa) (w 0xaec16082f099e3 0x15ac1308a849a77 0x34fe0dd8c169a7b 0x2de60fa8b790a0d)) (q (w 0x134a475c8eb1179 0x15c3774d418302 0x17fc30088549a87 0x29fe1028a7e9a8b) (w 0x24006819305ed 0x331a6a3cc61001e 0x8841b54cc78a32 0xcd26a4c3330672)))) (q (q (q (w 0x28ba6a5c22f044a 0x1ff43474a2f8c02 0x8ec12a82808ffb 0x353612c80730362) (w 0x18a2362c6c506a5 0x236a6a7c4910c02 0x137c5c34d5180ee 0x355617d8b1c9aa7)) (q (w 0x355e2ff85fd10f1 0x19b26acc3510f5d 0x1a9c4244d5b85f6 0x1d445044d5d8ad6) (w 0x2122504c8a1152a 0x8bc5f44a958a2a 0x357e045825697d3 0x215a6a8c25f1aa1))) (q (q (w 0x15a44244d618ad2 0xece1d980389ac7 0x255a6b2cbbb0ee5 0x10e40064d678a2a) (w 0x243e32a890e8873 0x2c526b4c51d0a19 0x5041994d6b80f6 0x179a0a2c655028a)) (q (w 0x18cc2f94d6d88c6 0x35be32d88628c67 0x94a51fc491147d 0x9526b8c1fb04da) (w 0x222a4fcc1bb13f2 0x346564d7384c2 0x13c42778c82995b 0x35de18685f29aeb))))) (q (q (q (q (w 0x2d845e54d798bc2 0x26b462f4b619a46 0x4ca6bdc5d51236 0x21e26bec00f001a) (w 0x9126bfc6070c16 0x360e4a88d8185a6 0x1c2c39386d30d62 0x19942b58cfb081a)) (q (w 0x240a6c2c07704be 0x113c1e88079036a 0x22bc2428487167e 0x1d0445289230746) (w 0x124c51d89db0cf2 0x19ac3424d878242 0xd6c62e40ed81da 0x894557466b8caa))) (q (q (w 0x83a342c6550352 0x2abe32a8331121e 0x14ea5cdc8711735 0x195c32a8c5f195a) (w 0x19541ad8a8698bb 0x15ac2a78848950f 0x182c4234d8997fa 0x24442644d8b907e)) (q (w 0x19541ad8c5a9223 0x36362b5884898b7 0x23fa6c7c19305e1 0x19541c5838d095e) (w 0x32c413c8d149b23 0x361a68acbfd1b1a 0x210c3d7884b0bd2 0x32bc40188370f9a)))) (q (q (q (w 0x1ff416a81589b27 0xd444aa8d5d147e 0x200c41387af0c02 0x11da3feccaf109a) (w 0x361454a4d9589ea 0x213440188270ee6 0x12443ba4a95995e 0x2a541404d978efe)) (q (w 0x130c0b085f71082 0x1ebc09087fc9b33 0x119c15e47fd995e 0x352e32a8d4a9b37) (w 0x173414081610ff9 0x252c420817b0be6 0x130c6cc817b06d2 0x189469484c88ffb))) (q (q (w 0x281448088e10b9a 0x254442486cd0da2 0x1dcc30084911b0a 0x32bc4268803104e) (w 0x359444189109a53 0xda469449118502 0x130c0b088410502 0x116a6c2c7fd05f2)) (q (w 0x23842d3813d056e 0x1b446c986871202 0x26f44aa8d5d0d9a 0x1ebc300812106a2) (w 0x32bc4268827106e 0x1eec1a8887e856f 0x3576029813288b7 0xada6ccc27717cd))))))) (q (q (q (q (q (q (w 0xda414081611296 0xbe46c2817b1082 0x239215bc4c30ffa 0x1ff61408d651106) (w 0x23963a48cad0671 0x22bc4a88d2d0489 0x34b612f86d30d62 0x1c2c19a88af1505)) (q (w 0x359448884c903e2 0x2a1c13d49118caa 0x18f45f38ad10282 0x19545fe8d891b1a) (w 0x25a4425427b86ba 0x2f2a4b4c7410bd2 0x181c6c5884b0a9e 0x1c54488496992d2))) (q (q (w 0x1ccc4b48d651092 0x1dcc12f827b1a5a 0x19546578803104e 0xd741408b8902c2) (w 0x9ee15b84c3030e 0x130c13d8665104d 0x1ab4365427b99aa 0x36346cc8d148d5b)) (q (w 0x1a1433547159b12 0x17bc2fb85d519c2 0x24462a1858f0a22 0x32bc42586071b25) (w 0x1f8c2228d9492d3 0x17bc32a8b611a46 0x414670835b0baa 0x58438a89691212)))) (q (q (q (w 0x12ba4b4cd7902f6 0x9dc2ef85a1084e 0x195462d8ae90ab6 0x35f419c44278cae) (w 0x109a541c655195a 0x347c6bc8ba906b6 0x25a433286611062 0xdd2213c84102f6)) (q (w 0x9ea356c6550d5a 0x130c14082b7084e 0x2aec2258ab884f7 0x3d42fb829f05ea) (w 0x9ec18580ef18aa 0xade2ec8c5e84f7 0x109e096860f1475 0x1b2c18f823906e5))) (q (q (w 0x192434788850d7e 0x25a617c8c328473 0x212a543c28513cd 0x180c42d49c19382) (w 0x8f411f898a9577 0xd0c0968239117a 0x1a5411b88bc8473 0x8e43b18a8519f2)) (q (w 0x8f6307812d0686 0x2d0a11fc4c31029 0x1a3c2e6884b0e6a 0x22fc50287c109b2) (w 0x1e9c4018caf196e 0x19243258bfd1b1a 0x360a39ac4c30cae 0x1a4c44286af0d96))))) (q (q (q (q (w 0x183c45f825f0e82 0x200c65787731a5a 0x1f0633284c31712 0x1f025a1c7491af5) (w 0x1cd62618b890e6a 0x17cc17a8a291571 0x3d41858c550bee 0x1cd614087351573)) (q (w 0x210413d8161047e 0x178438a4b618986 0x32bc11c8a05109a 0xc7a11cc4c31b1a) (w 0x1b443608373046e 0x2e41ed8d10846f 0x270c26484c708ae 0x1a54470813d027e))) (q (q (w 0xd0424982370d12 0x32bc5c687af0c1e 0x1e441b87cd1086 0x2e633284c300f6) (w 0x3041ed85ad06f1 0xc7426484c7089e 0x124c68e8b33027e 0x2e343d7860f0682)) (q (w 0x19942618843195e 0x1a1c34a86650472 0x1c0434789230d7e 0xa0405c8cb5110a) (w 0x130c13d8161102a 0x130c4208b6102f6 0x2cfa05cc4c3104e 0x764336427b8d2a)))) (q (q (q (w 0xf642a541d98cce 0x32b21bcc6250c52 0xf6e32a83310cd6 0x35d41ed86850e91) (w 0x336413b8c5c87b7 0x80c55844578a9e 0x19542e983db18ba 0x152e13b8d3487b7)) (q (w 0x87c0ca80310155 0x1ac19a8b310402 0x22d2018c65506b2 0x1a4c35782611b02) (w 0x121a342c8850d96 0x276c33c892307a2 0x181442c4687891e 0xcd2344cd7f10aa))) (q (q (w 0x195456047158402 0x1400381329583 0xdc445a845a96c3 0x346308ca498b7) (w 0x2a0e3a48a8298bb 0x195463c82011961 0x1c52560cac1108a 0x236238ac65506b2)) (q (w 0xafc3a448d98caa 0x14003813899f3 0x195c62f8cb69a23 0x195c13b8a56996f) (w 0x3456036814a94af 0xd8432a84ab16fd 0x24240f28c168957 0x65c6c74b7f8bee)))))) (q (q (q (q (q (w 0x2aee3078aba9a3b 0x167c694822707b5 0xc34670855314ae 0x1e9c2fb82f90616) (w 0x36345fe86570a2a 0x19942618281108a 0x11c1de43db82ea 0x103c4db84850a8a)) (q (w 0x1d4c24083d9089e 0x1b9437386f3012e 0x17cc50f8a950b9a 0xdd417c82fd0bee) (w 0x1c9c37d86d30746 0x3f459987410e1e 0x210c3e681750cca 0x130c42684911006))) (q (q (w 0x1d6c3e74047995e 0xc453d81310806 0x32c458a80b700da 0x1cc03d86d5071e) (w 0x2a5428d85d70bb2 0x17dc2f9819d1276 0xbe417e82d305aa 0x20dc66e81750cca)) (q (w 0x213424888430f9a 0x1e9c2f4884b195e 0x32c2018c4c31006 0x137c48e8b390406) (w 0xad42a18545108e 0x212c4218837080a 0x152c15b40978746 0x25c4248a0515e2)))) (q (q (q (w 0x238426384c90806 0x1b3436880731202 0xc41ba8d290d5a 0x11c2f4884b0f4e) (w 0xd441a7834b0f5e 0x1994140884d0922 0x130c4018caf02ea 0x148442440318676)) (q (w 0x84c10e8cb116ae 0xbec2fb86c50a22 0x1ca41ba82f905fa 0x1d044508d870da6) (w 0x20dc65781750cca 0x11e26188430f9a 0x1ff405880730d59 0x8c42cb822b05f2))) (q (q (w 0x32c450285ef0916 0x17546918bcb1212 0x11c2f4884b0f4e 0xcec018861f1af2) (w 0x5d433282810172 0x130c40183db0626 0x132404b88488063 0x240424886a71226)) (q (w 0xdcc36888e10d9a 0x24445e540478cca 0x32c4502835b1092 0x11c4268d790baa) (w 0x1b3c42589430f4e 0xc444583730bd2 0x32bc1ed81750cca 0x349a018c4c31006))))) (q (q (q (q (w 0x212c4848ce106b6 0x362c3008607109a 0x12041bf840e808f 0x1b9c38787270746) (w 0x17a44e040978de6 0x282450f8096816f 0x25e0ba86650922 0x347c1ae8d171961)) (q (w 0x1ebc04b884d1af2 0x21243b980b71b0e 0x964130825f04ba 0x195c32a88030062) (w 0x5d4332828101fa 0x1f3441b8cdd07b6 0x130c65780471086 0x1f3c0988ac08063))) (q (q (w 0x7940108d9b008f 0x44407785f70be6 0xc2c17a82f3022a 0x130c05c803101ea) (w 0x205411c87348063 0x130c0ba86650502 0x19b417e8374812f 0x28ec36981b5161e)) (q (w 0x2de0ba86650e82 0x32c42f7859719cd 0x212c3d385d51796 0x1cc03c80b70bd2) (w 0x35e442187cd106e 0x17545748cb6816f 0x1a1442588490f4e 0x22fc34a8b330bd2)))) (q (q (q (w 0xd0c4268d79016e 0x195419d833f067a 0x200c0ba86650502 0xdc205bc12d0c1e) (w 0x1b2c36a83731aaa 0x1a544e18d1901d2 0x183c0ba8665046e 0xb3c59940ef825a)) (q (w 0x221434a86bf0d96 0x2dc07788bf0d1e 0x1f04401860f025a 0x205441b87cd1086) (w 0x130c0ba86650502 0x3be5688456816f 0x221435f86cb059d 0x2dc65741158d1e))) (q (q (w 0x2ae405c8031012e 0x9e466340318062 0x243c50d8194812f 0x8f205bc6550662) (w 0x198c6b940b98cbe 0x8f61cf84768473 0x1ac10185530465 0xb3e28d8a40856f)) (q (w 0xf662ab83c90a7d 0x195c32a84ab0406 0x7b45fa43db8986 0xa2c4f3440f8cae) (w 0xc466a44578bd2 0x195c32a8b2e8063 0x216c305887a8a97 0x151442446859a8a)))))))) (q (q (q (q (q (q (q (w 0xd5465846ad908e 0x3c00846e58f5e 0x31f2373c00d0012 0x3c37f46f3861e) (w 0x52a39ac00d0012 0x1aca3adc365045a 0x19542e185c501a6 0x1ff62ec8c368f83)) (q (w 0xc62618031104d 0x17c2488c9e5170d 0x5a43d645f18b72 0x26de0fa8a069227) (w 0x12224e0c559142d 0x2796305812b0772 0x32b2503c1310f95 0x286e0f58a09843e))) (q (q (w 0x3400785e90d91 0x21e252bc6910012 0x2a5665e88230c1a 0x1dca302c60510f5) (w 0x1a3459f4ab999d6 0x180c40f468d8926 0x18342ff88249583 0x198432e887e8c1b)) (q (w 0x20840fa887695a3 0x2bc645e882495d3 0x115a597cb651041 0x2aec47444578c12) (w 0x1824301888091d3 0x20942fe88229577 0x180465745fd9576 0x308c6564abb909a)))) (q (q (q (w 0x317c32b86550a96 0xccc48781329667 0x181c307882296af 0x5d40b7878c96cb) (w 0x205c304885897eb 0x195c4fd4b6596ca 0x5bc0b487809847 0x1cd6436873498fb)) (q (w 0x209a436c3050e89 0x8945344cb78986 0x130c6584a699616 0x1ebc24e884c998f) (w 0x33ae356884c99cf 0x346642686ad0c55 0x5240a7846501b9 0x2b063068ac088cb))) (q (q (w 0x18166ab86051101 0x18363068ac110f5 0x216a560c4f908e5 0x11bc2874af195e2) (w 0x4b442d4d2785da 0x4b43b74d29904a 0x5740ac80770eea 0x3dc07c81989a5b)) (q (w 0x205455c883e9a6b 0x29461e28a509573 0x35163d78121107d 0x296a6aac4fb14b5) (w 0x355e1cc8a1508be 0x318e006800918c5 0x35ce40a812d107d 0x183c41f4d7582b2))))) (q (q (q (q (w 0x4b44114d7b902a 0x2f065e088169aff 0x36063d58121102d 0x360e4d989c30f61) (w 0x141a6c2c45f1429 0x90a6c3c1bf03d6 0x1edc37348c99192 0x1ede4bf88568dcf)) (q (w 0x2ac05883b10075 0x2c62b78ad48157 0xc21d8c1ef18a1 0x18646714031896e) (w 0x220e11a888298a3 0x2c2a4ebc57113ad 0x4c438a4b0b8aee 0x2aee2618aba8e2b))) (q (q (w 0x145a534c57714d1 0x15fc46a4517870e 0x2db62f48b6c91ab 0x10e2573c61915cd) (w 0x16046af443989e2 0x27e632b89f899c7 0x2a8a4f2c4bd13c9 0xc146224aa38716)) (q (w 0x326e2f48c9a988b 0x327a45ac6631169 0x15f439e4c9f8afe 0x34de2bf8d368e7b) (w 0x2f6a67dc4b919f5 0x1c541ed4bdb8cae 0xade13b82b687b7 0x1c621c3c3871565)))) (q (q (q (w 0x1984265471989ca 0x2ace1c28d208997 0x341a2aac4f10aa9 0xc245bf4d2182f6) (w 0x35460b88d5096ff 0x26da66dc17119b5 0x130c6ab49b78c16 0x12ee25d8a7a9aaf)) (q (w 0xa220cdc19b0435 0x6ac54c418f831e 0xa260d58c008437 0x1a3251fc65d147d) (w 0x6ac68b468d8972 0x2a663018ade94f7 0x34ca1ddc56d0775 0x185c2e14adf8972))) (q (q (w 0x19746a74c0189be 0xade1ac82b69a2f 0x1e925bfc1a516fd 0x9dc14447a58cb6) (w 0x12e625c8a3e8513 0x29ea346c1690d19 0x15c454c436186c2 0x29ee32e8ade947f)) (q (w 0x1da221bc385086d 0x32b254cc7750926 0x19ec18e4adf844a 0x18243c54d338dfa) (w 0x98c3bc4d4f8f3e 0x15923bcc1f515d2 0x15ec48b4d5f845e 0xa740cb4d898376)))))) (q (q (q (q (q (w 0x364e2bd8ad49b1f 0x1bd418e8a31149d 0x69469f4a318d7a 0xd2408f831c9a7f) (w 0x310e3298c429b33 0x2cfa537ca6f071d 0x205c3d5876f00ee 0x2f8e5f182509b3b)) (q (w 0x15926cfc1fb1959 0x1846784565832a 0xbdc0698a9099e3 0xcd41ad8c5c9b43) (w 0x80462e4da38c2a 0x4bc5034c5d9b46 0x20fa503c1690f5a 0x2f7a6d1c84b0c0e))) (q (q (w 0x15e41fe4af595ea 0x4326d2c081078a 0x1002086c0d702f6 0x11142e34da78b02) (w 0x36ae07b8ab69b53 0x209a489c1751225 0x5d45034dad82ea 0x36be01a80ac940f)) (q (w 0x2ad24d1c6191345 0x1d4454283430922 0x119c0a84ab59142 0x1d963b289509b63) (w 0x9426d9c187021d 0x36d62ba82730376 0xfda593c2bf164d 0x3442e54db78826)))) (q (q (q (w 0xfd41e44db9819e 0x36962108da487eb 0xc726ddc7e30959 0x1b4436083711152) (w 0x36f625b8a9c9153 0x367a6dfc4bd107d 0x367e12a825703ce 0x214a4c0c76b1301)) (q (w 0x12f442b4dc1897a 0x36a62ed8da89b87 0x1dd26e2c05707fd 0x12f66e18263097a) (w 0x16726e3c3870869 0x23ea6e4c4ed09de 0x2d7247dc8b504c2 0xe6457d8b470332))) (q (q (w 0x37361ff80571b97 0x12dc2be88cd0732 0x20526e7cdbf1b7a 0x36fa6e8c7af1b32) (w 0x374e6e788c1083a 0x28542be8d270be5 0x144417c89809a4f 0x28e425e85ef0be6)) (q (w 0x349c26d8535164a 0x372c269847902c2 0x12dc1cc8dc31aae 0x100c6de864f0c8a) (w 0x36fc20f857d1ba6 0x196225ec8c11b9e 0x12f46df857d096e 0x2bec5d38a14897b))))) (q (q (q (q (w 0x2b6c26d46459b7e 0x12f632284bc8c9f 0x191609b84451429 0x23046e78dbf16de) (w 0x41407d44bd897a 0x2d7423c85f30056 0x12dc1cc8d5715f6 0x136c4c0cdbf097a)) (q (w 0x261c29a8a4c9473 0x17cc08280fb004a 0x355c57d898108f2 0x230425e84b70732) (w 0x12dc2698a391b7e 0x321431344bd9182 0xf046e5453583e2 0x3022374c8cd0dd2))) (q (q (w 0x37046df88c10c8a 0xf146e544bd897a 0x26062bc88ab119a 0x12dc6df88ab0dd1) (w 0x36fc4c08dbf0afa 0x117450a44b7896e 0x370425b86e9826e 0x12de46084bd1b7e)) (q (w 0x12f60cc81a10ac9 0x168c1da81e9006d 0x15961a8897e83d3 0x17bc17c85cd12a9) (w 0x1acc2e448c18bee 0x25562eb84450be6 0x17cc4d689990b89 0x28e60ef8b709333)))) (q (q (q (w 0x293651a851517e2 0x14542f183110bed 0x2bee2b88a0513f6 0x2e9e22e84630b91) (w 0x1dca5f8c54f1425 0x964129828104be 0x253c4064c09896e 0x202e408880b0f52)) (q (w 0xdc21e3c3e1078d 0x1af4365884d0cbe 0x1edc42a494f863e 0x2134642c4850f6f) (w 0x36f625b89011246 0x194c6dfcdc91465 0x133c6e0c6110c2e 0x1bac0ea869a9b87))) (q (q (w 0x2aa4586821509d2 0xdc431484510886 0xa401284788887 0x1a6e2fd88c088a3) (w 0x262c375c1f5108d 0x2ba417f894e9b9f 0x25f413081810f3a 0x1fbc659880b1b9e)) (q (w 0x195434d8c6f11ee 0x24c40b086530bf6 0x185c3088827109a 0x304221494f8c32) (w 0xc7c6de831d031a 0x240435f89310cbe 0x30634788850d96 0x110e25b8cb3196a))))))) (q (q (q (q (q (q (w 0x253c0398827109a 0x185c30885fb0b4e 0x122c6e1881502c2 0x7c4604494f8c32) (w 0x1afc365831f1552 0x12d24bec68f110a 0x3212270c1f109c2 0x1b0435e86fb0ea2)) (q (w 0x25cc604c4b7063e 0x11d423c843d09f6 0x2e246c1828101c2 0x12dc4988cb312fa) (w 0x11742708c0892fb 0x6045e984e1887a 0x24c4221869b12fa 0x17ec32a85a70916))) (q (q (w 0x18640b086110ca6 0x1cc30b8cb30016 0x169c24588270886 0x58430b86110bf6) (w 0x370c40a8611109a 0x1f3a34dc619129e 0xbc17b494f81f2 0x253c23a89150b7e)) (q (w 0x11d2017c65513b2 0x3046c180e109c2 0x122c498844300e6 0x18442fd86550b4e) (w 0x12dc30b8cb30c32 0x21340b0802f104e 0x205434d86111b86 0x59c3b4402f8c32)))) (q (q (q (w 0x304413444382e2 0x213425b8cb31b06 0x13860b187908183 0x13d44aa80cb174d) (w 0x11d423986190bde 0x2684316865508ba 0x16fe32a8611005e 0x288406084e10f5d)) (q (w 0x38440a85bf01ea 0xbc4d0845d08ea 0x17ec32a85a70916 0xbe30c86170c22) (w 0x3724214851f162d 0x16f453040c1899e 0x211458b839708e6 0xbe01786530caa))) (q (q (w 0x2c5a214c4b715ad 0x145c58b44e199ba 0x270c37b84288a2f 0x16fe42284228b7b) (w 0x12842df80c109a9 0x18b66d688408183 0xf9c25684631409 0x1a6e01786111b82)) (q (w 0x210441381790ee5 0x2f605e828e922b 0x75413282ad05aa 0x2aa41b889c3063a) (w 0x1d5c36988af0cf6 0x2ad409683431a32 0x212441f88271ac6 0xda44208843108e))))) (q (q (q (q (w 0x17ec2d38265896e 0x122c31686170c22 0x1844426802f0d36 0x1e32017c619102a) (w 0x1e020b1c7ad02c6 0xd0c3db428f82da 0x18b413242ad9052 0x2a1c64b4265909a)) (q (w 0x1f8c25a469b896e 0x1ede53384df07da 0x28ca4a7c5750cb1 0x1edc66e8a210b7e) (w 0x26944c54955805e 0x211c413812d03ea 0x25f63f7884d107e 0x262e45e86f71415))) (q (q (w 0x13540b0817f12f9 0x12fc06085bf0aea 0x39c44440c18942 0x24ba2dfc4b7199a) (w 0x23f4517488989d6 0x22245318b16925f 0xbc25280c10ade 0x176450240c192aa)) (q (w 0xf9c51084ac9113 0x15c40608dbf12ab 0x137c1f68dba92fb 0x1af449749a594ce) (w 0x1fe2497c6cb0d9a 0x26944be47f985f2 0x28ca060c0c1005e 0x2b2a4aaccdd12aa)))) (q (q (q (w 0xd0c68c497d8a42 0x24dc5374a87904e 0x1a6e361869a94df 0x24ba55acd63108d) (w 0x75405e492f896e 0x2b2e5528aa91386 0x17ba56bc57b0cb1 0x12842528cdd181a)) (q (w 0x2ad4096869a974f 0xc4c474802f0916 0x13bc58b469b8182 0x299c57587b7134a) (w 0x1a6e017869b1813 0xb5415782191595 0x4f409f8dd11972 0x1a2c33d8d83137a))) (q (q (w 0x1ebc3ab8167115e 0x23a44218847150e 0x12dc1a1812d0626 0x4b44138343125e) (w 0xbc2d3848b0f6e 0x1a6c060831311d2 0x14142bf850a827b 0x146c1cb85b70bee)) (q (w 0x12945d38b1714de 0x12fc66e813d0942 0x2694132413d805e 0xbc2d3848b027a) (w 0x4f6060831311d2 0x17a09fc0cb0e8d 0xc2c62a42198122 0x196c32f883084cb)))))) (q (q (q (q (q (w 0x306060813d055f 0x29ea09ec7f50ead 0x1a6e347868b8d7e 0x1d1e1f383ef1669) (w 0x1fd62f784f50b85 0x12fc4d5492f88e6 0x306060883e934b 0x17dc285857f14c1)) (q (w 0x306060884c8a17 0x1352147c167051d 0x1eca4d5c42b0302 0x244e489882b02ce) (w 0x13b449b846b0a09 0x12ba49bc65709d6 0x299c26f83ed14d6 0x29ae307842894cf))) (q (q (w 0x218c489866306e1 0xd0451886cb0a2a 0x213c41587b30246 0x12dc18988bb0baa) (w 0x17bc66e8a268247 0x8640d04a7b8baa 0xc4454e8c270e8e 0x12ea10cc3ef030a)) (q (w 0x35942de88ef1966 0x3840838105016a 0x1acc48d84f508f2 0x89c46782190616) (w 0xf9c1f782c106c6 0x112422e84af16c6 0x26b428a892f087a 0xbe409183c71176)))) (q (q (q (w 0x122c2ea85ef1212 0xbc0608a7b026a 0x30453d89130626 0x17542f78cdd059e) (w 0x199441840b58182 0x183c2de41078cc2 0x30456d80b48247 0x28c4331895a816b)) (q (w 0x1ecc431812d0682 0x12dc489884f1056 0x11b409f88d88433 0x233c1288030878f) (w 0xb041b18311044e 0x13d423b845d16c6 0x12fc32b87c109ee 0x1ace3fa84768b7b))) (q (q (w 0x1bd41b884291051 0x132438587010da6 0xd8c11387471aca 0x11742578b630676) (w 0xc2c0c286b3087a 0x86408385bd157e 0x17bc017848b0a2a 0xf1c17c85d5135a)) (q (w 0x244c18988bb1212 0x337416784b7097e 0x2d406085d50bde 0xb3c25f8a668433) (w 0x33742f780b50432 0x58a05ac0c10baa 0x356442640c1851e 0x216c32f882882c7))))) (q (q (q (q (w 0x1eac66b8d9c8433 0x1eba147c817104a 0x2cfc3d742cf8fd6 0x28842118a32878f) (w 0xf1a2dec4b119ba 0x209c35681631446 0x1d1e4268b89055e 0x200c0b181210b7d)) (q (w 0xabc41387af0f22 0x89c62c47b3909a 0x35f40298059135e 0x2a746a4803b0266) (w 0x2b3455f829f13b2 0x20543a381810f66 0x2d42458c2713e2 0x1a1466e84bf17a2))) (q (q (w 0x269425a81610b7a 0x332a099c02f0962 0x15944f884b58d6e 0x215c10c8c2706a2) (w 0x216c3d8882910aa 0x2f44017848b0266 0x5842de84b1097e 0x212432d86248267)) (q (w 0x4cc4d042198d5a 0x12c425f802f134a 0x1d22099c02f0f6e 0x2dc2258c29903f6) (w 0x2f6453a45658ae2 0x1d1e53f8b008b7b 0xcca3d9c0f314e9 0x2c7a258c3350962)))) (q (q (q (w 0x12fc4e247b7838e 0x145c4aa47c18ae2 0x145e09980b5103a 0x267a3f5c8c50ea9) (w 0x6523fac1c901f2 0x31645728059025e 0x145c3e0895491b3 0x1f0609781988a2f)) (q (w 0x142a477ca7f0e8e 0x16dc58b851b072e 0x12945d38a6f19ba 0x317a250c4bf0942) (w 0x9428e825703f6 0xe7c0e384770a1a 0x3540cc44a58afe 0x16e45da8471040a))) (q (q (w 0x14744d685f70a1a 0x51c1ac8c5f037a 0x2b9c25288ef0286 0x1ab429540d58afe) (w 0x51e55a884d108e 0x7c424286f90e3e 0x136419983310232 0xd6462f44a5896e)) (q (w 0x16dc4d684a506aa 0x122c06a843d0b82 0x15fc0de8d6881ab 0x205406a8c26894b) (w 0xe7c0e3850e81ab 0x654198450b8afe 0x1d1c295c8c5025e 0x15fc60146f994fe)))))))))) (q (q (q (q (q (q (w 0x50c1ac88e50e8f 0x12b41c5850b0df2 0x205406a87e31672 0x128428b8685016a) (w 0xcda06ac02f0266 0x2f4c005812f041e 0x522472cc5f0f4e 0x41408180f119ee)) (q (w 0xfbc47281a30622 0x17dc23185b9095a 0x11cc46c84f5125e 0x2054573847513da) (w 0xbc09984a101aa 0x29c450c48e5816a 0x2124401879102ee 0x23be25b8841104e))) (q (q (w 0x11e23e0c1310f81 0x17cc27a8c5f19a2 0xcdc10085ef135a 0xad227ac7c10332) (w 0x286423f86cd1202 0x200c3c888ef0c5a 0x213441386ad1092 0xda44208843106e)) (q (w 0x5cc5c488b091df 0x50424280ad0dfa 0x22c625b848b0232 0x26b42f981a90621) (w 0x22c419b820f12ab 0x29d422880f3003e 0x1fd425b8281000a 0x12b41f383ef09ea)))) (q (q (q (w 0x112422e85c10b6e 0x205434288e5087a 0xbc09984a101aa 0x16e4359420f816a) (w 0x2cc419980fb0b82 0x232219bc8d90f82 0x7c444181731712 0xf9c1f780ad0232)) (q (w 0x12b40a287550662 0xc442f984630b72 0x94015850d0a3a 0xbc5738477003e) (w 0xe7c0028657156a 0xa0405a88150fea 0x2aba0a2c4b70062 0x5142e085b712aa))) (q (q (w 0x2d440a87f50062 0x20541078031066e 0xbc09984a101aa 0x332a0a2c0b50a2e) (w 0x34643ab86d30c5a 0xda441388490fde 0xcde2458685041f 0xa7c65081bf05e1)) (q (w 0x51419d833689eb 0x145c01781330942 0x4bc3e7414581aa 0x173410c43378262) (w 0x1c6c28e85f50ea2 0x8040a38cad19c2 0x2cc419a87cf03e2 0x12d44bf45f5909a))))) (q (q (q (q (w 0x32b40e68a1e896b 0x1f3c0d782010e22 0xcdc59883350bea 0x21343e688430b4e) (w 0x23bc31684b50f66 0x213459c83690b4e 0x1fbc4248847104e 0x17d43fa88d88beb)) (q (w 0x17d419d820e8beb 0x14aa107c4a10916 0xe2c107452b8262 0x32107c815079e) (w 0x14ac3f545f58e2a 0x16ec45887548a57 0xac0108477087a 0x1fd4561850f1332))) (q (q (w 0x12dc1408815073e 0x1fac0a1852a8d67 0xc461185f50d66 0xf9c1c5820f0cae) (w 0x128440a8b3907de 0x3540a287e3095a 0x4cc05a802f0942 0x35641f85170d0a)) (q (w 0x4ce15788c31069 0x2e8a0a1c2050329 0x5161b882590676 0x83e5688d6f10cd) (w 0x118c57389ad194d 0x82469a42af88ba 0x3540178c088717 0x2d605a881481ab)))) (q (q (q (w 0x201a0a2c14506e9 0x12dc4da43ef82ea 0x12862ea89ac88c7 0x12841ad83571961) (w 0x175405a82af16c6 0x145e01780d514f6 0x11745b1835b1685 0x24244d6830d125e)) (q (w 0xbc53d851719ba 0x145e06a85d5016a 0xd5c1ad89ad1505 0x175401782af16c6) (w 0x2e8a157c4bf1b22 0xd6c0fd8bcb0456 0x35e401889ad1506 0x195c25f8d91055e))) (q (q (w 0x175405a802f0a2e 0x2bb452042af81aa 0x2d4157835d120a 0x3162157c0d5005e) (w 0x317a02ccae500b2 0x1641ab835b09ea 0x11244d487f50332 0xabc05a85d518a2)) (q (w 0x2c5a017c02f01aa 0x3dc0ca40b59516 0x2572157c2f7178a 0x2d4c17b82f9050a) (w 0x12dc0ac44f5838a 0x57625b815c82b3 0x56a263c4b7098d 0x12dc243415b896e)))))) (q (q (q (q (w 0x121625b8484890f 0x1322241c4b70905 0x12dc24444c9896e 0x145e25b88da8913) (w 0x24ea295c4b70d2d 0x12dc4494697896e 0x1c4625b88a48d67 0x26ca259c4b70965)) (q (w 0x12dc4f54755896e 0x1fae25b88a08f67 0x1d7a3a0c4b70e81 0x12dc4ed475f896e) (w 0x1d8e25b87629127 0x273a328c4b70ca1 0x12dc4f448a1896e 0x22c625b8a3a914b))) (q (q (w 0x1a9a461c4b7147d 0x12dc14046a7896e 0x236625b8a848503 0x293a453c4b7114d) (w 0x12dc2d748db896e 0x239625b89a68b5f 0x2b8a33cc4b70cf1 0x12dc3a948ef896e)) (q (w 0x24be25b8cb48ea7 0x301249dc4b713cd 0x12dc3d24955896e 0x256e25b8d3c8f4b) (w 0x28ba445c4b71115 0x12dc0d94999896e 0x57e25b815e8367 0x35324cfc4b716d1)))) (q (q (q (w 0x12dc34349a1896e 0x269625b8d508d0f 0x2e24d3c4b719b5 0x12dc4dd40b9896e) (w 0x8e625b82389353 0x232222bc4b708ad 0x12dc55c48c9896e 0x26ce25b8d82935f)) (q (w 0x35d24dac4b71a59 0x12dc57a49bb896e 0x1d9625b8764939f 0xbca213c4b7084d) (w 0x19546a38c611766 0x6ec5da82f4896f 0x324225bc657096e 0x324c35049db804a))) (q (w 0x9ec3b146a18cae 0x279e457815884f7 0x17dc2f081e71735 0x25ec28f822b0bde) (w 0x28324bdc8711566 0x25ee438897b0946 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3874194599633979097127),(1,163421989087055435124835434502),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,702641815480746012),(17,62871485144761566481203340),(23,16309264590),(24,123160269013145),(35,552183524100896290676201898118),(44,9224466514930870706315),(62,100617059385486),(72,113261375783055),(73,132505044336841),(75,132505044066449),(85,435805674616520401644369838214),(88,132506923548859),(90,8929251076100421558429),(91,67404551261561588951695506),(92,37783285704421861342175264),(94,282280554095039643588122443799),(96,10470228001),(98,8117414157133615882380),(106,138554774364366),(108,6789217058629136621704),(111,64079857652130375701569672),(118,163424406938721689829441093638),(119,626470506330030858474769252497),(131,16107184225),(134,55616380669045303061651592),(138,47688650799306461881351643828224000026),(142,15089733908563463725062),(145,3394610782212584636438),(153,16913399937),(154,12483526811),(155,1026944424327389391),(158,14056968456310526132250),(159,102266997989527),(161,842269349062525062),(162,53174191023113530272792372098038693920),(163,896344759624742151616247644202),(172,157232310468630),(173,157232310468622),(174,157232310435854),(175,36874451373270504478785550),(177,1135020366264541245),(185,15033565217),(199,2028404386284037923462673126735878),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,111234457636801837042999341),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(215,23757471843),(217,1427417853497764600781885775894221886650138658),(218,14351864157160289263626),(219,1324083581899038726),(220,747804643834638278270824824872),(229,819750800968704134),(233,197919140020263),(236,16616688727486171559200521059907477510),(241,109962371203209),(244,4888650044064124701697681803837574),(251,10994736874783114616842),(252,6126025545815589565057008316809254),(262,619041959436878880846095171756),(263,138554573062273),(264,71939831077705953421156518),(268,940906974040069923420790227036),(269,8892402616801510686893),(283,71116294224999283458244494836470333455),(284,302093037066771010991564382240),(286,14094090375),(287,14966800442),(306,12282380441),(317,316949526648482643948396060686),(319,131953275027600),(320,1425454),(323,132506252337312),(324,1085498366308491409),(327,623978000606476453233373339680),(333,9224471048768611328147),(338,837769598330101906),(339,1089971177462849682),(340,1089973376486105234),(342,114856808354456190638047291),(343,6752310067930112245898),(345,2373324208112046637570628149190690),(346,4237315833064344087779009381475393138711920706),(347,8892389092256384262289),(350,116560246309013),(359,12766074726300544360530),(411,927844338112880774),(419,1085491220153893009),(432,76473782548160513968545949),(435,138551150198940),(436,16913268865),(443,32039338462675541940060166),(444,34712091304463106807660369394347935324742397526082),(445,4125806662055278611473432932578596793771950114),(448,14794739153262386675778),(449,1080987069898670224),(451,138554707157193),(453,8670992132375961755799),(462,999913480378237063),(469,122059885191352),(470,132507124760752),(472,128103306305670),(473,1049431081818857606),(477,170160958019083766963067033120116098588704),(478,1486246156249423882),(479,9224457533572756660429),(483,10552465437453115981838),(492,5132068671683272472034868557332618),(493,9335110969817562456221),(503,1008906376451637281),(506,941364485930737802),(508,936862535504150670),(509,1085495067505451184),(519,124259780731049),(521,1085492868750647503),(522,1026937277300465809),(525,8412670174545636294795),(529,1085492869623087313),(531,38689980154715519794282518),(532,12765696388745191374907),(539,1008923428546789520),(540,9039909001650465210507),(545,85771571175457),(547,8892402627796627038377),(552,14899339399),(555,38689869474234035106930714),(557,9298239962829606625341),(561,316949526648482644502111731738),(562,465519862336850895076083253388),(577,12765696388745191374922),(578,12765696388745191374874),(579,12765696388745191309338),(580,12765696388194831515674),(592,16980533417),(593,1139536065151606984),(594,13288988841),(596,134152700878999),(597,1139533315029967005),(600,619043470298793803329509327002),(601,12987016787981636993041),(602,2596457948433337581045924848066592),(603,564568062428483459448483168406),(604,37783285817036593588559932),(605,38689205310393581574504470),(606,623997346519066714166891987078),(611,12987084341976316444704),(612,12987084341976316379168),(613,911230258777000025374033780768),(621,16242262243),(622,130307833077937),(624,123709890822301),(634,30409640196681291548138848826433994778),(638,75566829870476921186910408),(645,15168036999),(649,197919140020264),(651,38688024574640083901267982),(661,38690127764707350038102030),(665,1076485117055426698),(666,63143400865227793495171395887746089003),(677,8670987650768647307402),(678,13429788191944845393964),(682,9335156016812308390054),(688,1080994218401956012),(689,1126034609567867050),(690,1135039612953428137),(715,1067481219825541326),(716,75566793022032467763355787),(722,8892393620597372199057),(727,316949526648509678745534873682),(729,126035018231867612016033842),(734,1071978768917454983),(735,38688024574643932191997977),(744,1675403390463148084),(745,139104530292918),(754,9335156008563756302517),(755,9298262511619103187123),(757,213862998491190),(760,1094502268035072179),(762,68916999808162835058630795),(766,138554706968699),(770,138554707361915),(774,138554170097787),(790,15034073121),(793,133055739568312),(802,1094500068877803727),(806,1324083581899038743),(807,139104463118558),(808,1909596618937516142),(819,14351864145614343323654),(820,71939277558301695017074823),(821,9335119977016817238189),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,2547999),(827,309519165923712737481087778833),(828,316949526648482647250957893664),(829,3547451),(830,3121439),(831,18112759891526742782501747786997104674),(832,3481873),(833,3547409),(834,16913350779),(835,2596450522304369846279297107755034),(836,16242262139),(837,1032517559593413686697973481531),(838,4722803382066648162318),(840,819754099772031030),(842,3514655),(843,33247231138523453776379918),(844,2150183021712667094620374800023562),(845,710653149379214815224201183291),(846,30226429389155004641198104),(847,294664187425506681254354370614),(848,8228090126223656927371),(849,10884029392041627942946),(851,596724882368858703393970421792),(853,2711851),(854,1080992567254818925),(855,3481903),(856,3547439),(857,38688024556625685391785998),(858,2629943),(859,3121473),(861,3547447),(862,3383611),(863,3416379),(865,113258086768699),(866,2515266397298923014271456770277404),(868,1089951383434608754),(873,3547457),(874,14942159963120948363279),(875,2028448957264014187361744988487686),(876,215512265932854),(877,222109335699510),(878,14942313105852063088706),(879,15052993570294320398402),(880,132506252443855),(881,3318091),(882,7600909841513789587484),(883,810742502202245148),(884,1026944424931369167),(885,1053955566462165035),(887,9224444022772263690413),(889,16375947417),(890,3383643),(891,2842911),(892,75566829690313692289409158),(893,3514715),(895,1080944184179867760),(899,3023201),(900,3219811),(902,15101214870),(903,37783285790007848596078624),(904,316949526648482647250957959200),(906,1004405532851937419),(908,3874140543242431954978),(909,3383659),(910,3416427),(911,3481963),(915,37783285790007848596013088),(918,1139543212648267957),(919,309517654397557380915957006361),(922,1080962878159519856),(923,3449203),(926,132506252337328),(928,1945625415956480110),(929,1013431975909368011),(930,16980050101),(931,15168037033),(932,1026919683100868776),(933,833263249520951440),(934,96718788228419618752167965),(935,1053937981860438171),(937,316950433490457350056102953052),(938,1288061931168702486),(940,1139545411201630408),(941,5111711970866114490478215791067284),(942,124524082349806706056069180),(943,1891582220428034158),(944,9224425995178608017555),(945,1927611017446998126),(946,2596450522304369702144865565147153),(949,2596428236965589632700717333872672),(956,594281947880267333963476230187),(957,1080959577744744497),(962,684627416971264024),(978,4612217505313005895728),(979,1384601),(985,316949526648482624708486250518),(987,1071953480082661511),(992,1022419930287661190),(993,100617260753046),(995,837749804301860922),(997,80273610948672),(999,113259496685702),(1001,80273610948698),(1003,1008886590141939808),(1004,7822338331537795268742),(1007,2596428236965737206653307278721056),(1009,1126033512673812693),(1011,1134987379708313724),(1012,626473226597619456474856653000),(1013,1860057023036440686),(1016,15168299209),(1017,15772401851),(1018,133603213631623),(1019,284361451966161770636067034493633311269756935076380738),(1020,114852675792889671047413817),(1022,133606837518517),(1029,41875550224940676663520618621694238746),(1078,16980041909),(1089,131951059410991),(1090,3383583),(1091,2629919),(1092,16309428405),(1093,316949526648482629656624103456),(1094,10589007594799740878880),(1095,783720353071489158),(1096,8191286726563405881489),(1097,1873567821918552174),(1098,1008908577555570715),(1099,133606435258566),(1100,3383599),(1101,12987084341976047943712),(1102,1585320401054597185),(1103,2892123),(1104,292188912363311109422581432394),(1105,16779190494),(1106,316949526648482626357418082330),(1107,316949526648482647250689458208),(1108,71117409826871169369181331625529835546),(1109,130855844044935),(1110,71939720343210412343918790),(1111,3547423),(1112,38690127764707350038134806),(1113,1058448728514674830),(1114,11806425149669892284448),(1115,2482463),(1116,101167351095319),(1117,15704998011),(1118,1288079525166710798),(1119,10551974509357860085774),(1120,70122309773156655957508128),(1121,72842392754699580916326432),(1122,1094477525801844870),(1123,8892402629997260824749),(1124,33247231138525652799668238),(1125,1288082823433101326),(1126,13960339658),(1127,1139548161054187691),(1128,2629947),(1129,1139543212648366288),(1130,127558516924591),(1131,132506319249583),(1132,37783285789990254262222880),(1133,12765561280206010277917),(1134,3121505),(1135,9335137999114659856584),(1136,3514721),(1137,2892097),(1138,302093036956031999753815719961),(1139,1085491220154228896),(1140,16912957563),(1141,1418683914360455182),(1142,9335151509361906786461),(1143,1288059731944095769),(1144,3121499),(1145,114912791191690),(1146,1139536065151492256),(1147,71939720181062681064751242),(1148,1071957328440713386),(1149,279807696736864301431954604046),(1150,11585361489697134043162),(1151,139105000005852),(1152,3416445),(1153,14315123807345938333762),(1154,139105000005820),(1155,5071191717198030884435351511081094),(1156,16980533432),(1157,1126033512875180210),(1158,137455262802098),(1159,1004406083547447435),(1160,5071204111711767555511721458557062),(1161,15033663521),(1162,123159127916577),(1163,8781708627814328426662),(1164,1062978718233223343),(1165,139104530219186),(1166,133606502391978),(1167,2596420795723314992150918394544142),(1168,1071957328440713358),(1169,3416411),(1170,1071978771065200782),(1171,16980533480),(1172,132504440135849),(1173,1103507267864068296),(1174,134155654119634),(1175,1288115259294613518),(1176,1134992872366907451),(1177,8929061886975671803965),(1178,16779165903),(1179,137455262802143),(1180,8781492448984833335435),(1181,316949526648482626907777941530),(1182,9334975834338937225364),(1183,122060086100115),(1184,1876152),(1185,3481969),(1186,131957100232815),(1187,132506990543049),(1188,1053965469784858720),(1189,138553498763357),(1190,1080987070167130256),(1191,137455128527023),(1192,96718788228417968880746513),(1193,2596420795723167418198328718131214),(1194,37783285803524145505853482),(1195,76171219038350535755694252),(1196,1126002723596443802),(1197,37783285803501053144326176),(1198,2596450506284257890822060482232346),(1199,138554707345620),(1200,16616688737389691836617105506075492358),(1201,1126002723126460477),(1202,122060086124691),(1203,2596450506284257890817661898850330),(1204,1974329),(1205,1071971074416189575),(1206,9224444022773874122891),(1207,9224444022773874024587),(1208,1139543212648317098),(1209,1071952929722843179),(1210,1071960626908471438),(1211,11585073225236054728730),(1212,1139548159443697773),(1213,76473487400255337904341106),(1214,16174735529),(1215,14020088508102268911676),(1216,129207516135631),(1217,14094557334),(1218,13577366650333239574576),(1219,13893189774),(1220,702630265642000443),(1221,3394610777814538125326),(1222,1507433),(1223,1080963428250878096),(1224,851282596235452572),(1225,1026942225236975816),(1226,5111766455643344563960135212974224),(1227,860217),(1228,69291080484382313807314077835892064282),(1229,12349481129),(1230,1085491219147604166),(1231,316949526648482620309902802982),(1232,130845172359183),(1233,1094477526070542490),(1234,4722659249833927426065),(1235,4722659247634904170513),(1236,35665377961693285567373326),(1237,1013431975439179921),(1238,1999017),(1239,10552465453949347291168),(1240,1094498968359362743),(1241,1288115259294613526),(1242,10552375358860546015254),(1243,11585037213481465954351),(1244,130855911104678),(1245,1288142755608133654),(1246,11806479192865420607517),(1247,8855450587356829696157),(1248,139104395854029),(1249,1288079525166710806),(1250,133606636503227),(1251,139104530301148),(1252,515043509127709532471063355532),(1253,12765709902292852490266),(1254,8781650092566124912779),(1255,2596428235151942684898784457383968),(1256,76171219038350535755956428),(1257,1103515514671038664),(1258,1126033511599218739),(1259,132506319249577),(1260,133605562441875),(1261,8781474434036232544391),(1262,137455262777557),(1263,544757697290793403921059741836),(1264,21270183535849124402519964961644871712),(1265,76171219038350535755956427),(1266,1558304301049856011),(1267,238046415110166),(1270,14899888263),(1271,16376045747),(1273,9224218816399394660499),(1274,130307229204685),(1275,8744783635363325968584),(1276,8228072111824878878862),(1277,15973761193),(1278,1126033512673501365),(1279,133606636609758),(1280,16309379294),(1281,16779141327),(1282,1999089),(1283,842258351462817825),(1284,1026919682966642856),(1285,1558296054712582203),(1286,15101296848),(1287,1126034063570387125),(1288,8892402629995650195627),(1289,75566645439072129009696972),(1290,1720527),(1291,16175169744),(1292,96718234826095207838384153),(1293,1049464069583937707),(1294,75566645439072129009819853),(1295,123617277192009961460531234),(1296,16309428437),(1298,2535581008154634621428875781341216),(1299,1139538814132035805),(1300,134704335896755),(1301,2596457951153457568666987910266912),(1302,100067437764751),(1305,9298244509317973385424),(1306,1085491767225467048),(1307,16242041033),(1308,9298244511517398868135),(1310,15975456864322930016288),(1312,1139536064882999453),(1313,8781442908838840983698),(1314,123616834470152191827386402),(1315,15101296800),(1316,139103993340111),(1317,16174932173),(1318,76171219038350535353090222),(1320,71939757236698009402744971),(1321,940873120095352198418110701660),(1322,14899396691),(1323,73148424621736776397291639),(1324,1507445),(1325,133055806865606),(1326,16175087817),(1327,1695894),(1328,15973761225),(1329,133606837936329),(1330,1085498367919333552),(1332,133606435012781),(1333,1558296054712647739),(1334,1139544312159592629),(1337,130857051955366),(1338,14899396743),(1339,1089975025887764626),(1340,75566792792319196128297106),(1341,139104530211037),(1342,15200693613226860347424),(1343,9224218816400803995787),(1344,1058449279075721355),(1348,133055806841033),(1349,16242163913),(1350,14898847767),(1351,1094477526137757862),(1352,8929061901822569136274),(1353,1998905),(1354,133056611958907),(1355,111229772163807114817044528),(1356,702640713217318928),(1357,139104530317534),(1358,14899667079),(1359,1135040162575450333),(1360,1135040163179430109),(1361,8892389116998885998797),(1362,96718788498638895130804256),(1363,14899667097),(1364,11806479192865622065184),(1365,139103791669429),(1366,139102986395829),(1368,75566792796825545340256426),(1370,131957100494959),(1371,842273746773524627),(1373,16913260667),(1374,13288783955),(1375,16308953269),(1376,131407277703378),(1377,130857051480199),(1378,9335178530961013186717),(1379,1139539913106366621),(1380,16980443349),(1382,1499305),(1383,132507124990121),(1384,138554572284001),(1385,116009685147786),(1386,130857656107195),(1387,137454725873839),(1388,139104396075230),(1389,16980467934),(1390,3394610777814538043406),(1391,1067478468093370536),(1392,9335178535360200933549),(1394,9224466514930870706330),(1395,133604757168309),(1396,8855491099955487432747),(1397,16309379273),(1398,16980533449),(1399,1103507267192979656),(1400,10552672619530864033806),(1401,15571108047),(1403,16175087823),(1404,16980517077),(1405,1085491769305907352),(1406,133057082114255),(1407,1139543212178546897),(1409,1071980967940710535),(1410,122059683446919),(1411,9224430485583491883162),(1412,309514329630138468605683433504),(1413,133606435012778),(1414,940931148534693687421135396896),(1415,117269494144196338226946082),(1416,114363102257291),(1417,12691760789263327879175),(1418,14942272563556993163270),(1419,1026944424931295389),(1420,8412728729587464863901),(1421,96718788228419618550841369),(1422,122105197422654854925770786),(1424,9224430486133851676826),(1425,8892402596458196713614),(1426,71939277553795349765021835),(1427,1139548159443640499),(1428,1139544862318485724),(1429,1071984269831037097),(1430,589330189051575192122328989834),(1431,8855274904080005603375),(1433,71032620078056829302931594),(1435,1139548159443607725),(1437,96768768688297),(1438,1126003273486385299),(1439,1288079523354746894),(1440,11806767457876792705056),(1441,9335147001362890719400),(1442,1103514961828012178),(1443,122059079606410),(1444,8265082710607321956496),(1445,1135011021960126620),(1446,98416425255046),(1447,75566829861463123251609746),(1448,75566792792319196463841419),(1449,101167352111254),(1450,8781438389294415822982),(1451,75566091820550744108662930),(1452,8781668101465398689926),(1453,67707557569739948162424879),(1454,15168299174),(1455,1017927327454445702),(1456,10470252679),(1457,76473782561663618685304988),(1458,16241868923),(1459,129207516127419),(1461,139103993315535),(1462,11437499272096421175334),(1463,1876175),(1465,130857454657702),(1466,134153103655064),(1467,132507124908198),(1468,6125877029887540270467517564452911),(1469,68917073752787659460444317),(1470,1130528314731618442),(1471,139100704661673),(1472,9335079445721964470471),(1473,132506990534857),(1474,950361788171845811),(1475,9224444022773874532522),(1476,113259361722383),(1477,8264843975289668640829),(1478,113260167127067),(1479,134155989295273),(1480,9224457533572756381866),(1481,1099011915513610422),(1482,111225787599531549741875280),(1483,113257281364015),(1484,1080994218401956011),(1485,1089970077414260850),(1486,96768768688270),(1487,71939498793112749145948328),(1488,56826413423925238221193362),(1490,75566645222872955261149357),(1492,98967590600768),(1493,1085464278964977830),(1494,1126002723126616218),(1495,1094505567106941094),(1496,1094505567107219622),(1497,1126002723596443818),(1499,626473226671194738295756398762),(1500,1139539913509036205),(1501,1080977166776803345),(1502,8781708627814932406441),(1503,72846562326920966499369136),(1504,1008908581582118970),(1505,1139543212648366256),(1506,100617260753031),(1507,8670987641421523443850),(1508,129208187142310),(1509,139104530301116),(1510,56826413423925238221193367),(1511,76473782561672416254722220),(1512,138553297805468),(1513,999914578212225170),(1514,138004280074406),(1515,1026944424327389329),(1516,1071953480082710663),(1517,8228076619823022727334),(1518,76473782525637020488368316),(1519,111225898279992691584794671),(1520,1067475718978773158),(1521,71939720181063231424790694),(1522,8781704123665549222057),(1523,16175169712),(1524,16174784685),(1525,128108340166866),(1526,132506722107568),(1527,8892357587953002447060),(1528,626473226634530962869478605004),(1529,1139543212581257385),(1530,10201341985),(1531,16980517033),(1532,1139540463667871925),(1533,1085492868750647441),(1534,128656685785135),(1535,9335178535359059763357),(1536,134156727967954),(1539,76473782561674065656766637),(1541,1085497818096672980),(1542,128108407193804),(1543,111612913737874),(1544,72543851211630997631778960),(1545,1103483076057931942),(1546,1071953480082833547),(1547,8929061902373466046630),(1548,123709958094929),(1549,626471413208890032881357258924),(1550,139103993315503),(1551,101167352111257),(1552,1071984816164249742),(1553,15168430249),(1554,75564800543955386132258950),(1555,16779034799),(1556,139104194642107),(1557,13892763783),(1558,1126030764498788558),(1559,132507124932784),(1560,101167351849095),(1561,1974456),(1562,8929061902373466046639),(1563,16376537272),(1564,101167352135855),(1565,601694174053664785228046057536),(1566,8781442908837834277003),(1567,72543851211627149206864016),(1568,1090001967412740294),(1569,1099011915781652647),(1570,127555631227030),(1571,4827778040735130712100415426609286),(1572,85772310077578),(1573,71938687118358557056229520),(1574,8892389086209204658342),(1575,4612208486017445404701),(1577,927826745054322822),(1579,72846562340433964538658987),(1580,1094478076094898346),(1581,6490995067489639504846907622416416),(1582,76472970648196653763477643),(1583,124806650757288),(1584,8412557571359201657000),(1585,1026919682631073959),(1586,8412526040113757872262),(1587,1135041812513841332),(1588,1089956880120168541),(1589,16779059375),(1590,1058449279075877039),(1592,123615100178949695544115210),(1593,8412557571909225906326),(1594,128453091209501157324357679),(1595,106692426456437832179646511),(1596,619038935314314707081465405594),(1597,1126029664986939562),(1598,85772108308513),(1599,6936818042713054355603),(1600,102816686727315),(1601,1139544861982556347),(1603,127555094233223),(1604,16980287672),(1605,1139536065151606968),(1606,14027399352),(1607,75566645218364407764328587),(1610,623997346519066714172261015722),(1612,1507497),(1613,11437499272096421175318),(1614,132506117669015),(1615,75566239389998634444882090),(1616,124806986391724),(1617,1103514964512522375),(1618,1139513522210095258),(1619,1098978376717500568),(1620,810742502202212376),(1621,9224218816400804126867),(1622,1026919682631098536),(1623,1826906),(1624,113261778665640),(1625,10469466139),(1627,1826880),(1629,1085491767225417775),(1630,128655343706227),(1631,1008905284121591904),(1632,837755298705260571),(1633,272374313882111892612714856462),(1634,32342123247851515010088977),(1635,122607627501736),(1636,27587070081730625902063692719007721929571882385414),(1637,96718788444595699669393440),(1638,11806492703664571342873),(1639,94018513068170),(1640,101716973510795),(1641,134705208270977),(1642,15034212448),(1643,1292601818639646749),(1644,1139543212648169648),(1646,229),(1647,594274089419844137426158207116),(1648,113262114209945),(1649,932341341542989959),(1650,1067475719515660461),(1651,1135020366264803421),(1652,6936696433977169379421),(1653,1135039063197859949),(1654,6863017558368784269427),(1655,1558357077675171899),(1656,66497856761726133561598091),(1657,411079378153810380064225570703699037454370),(1658,999913480378261639),(1660,1103507265045233832),(1661,106390084321065885076029457),(1662,8781582520977380950155),(1663,14351864159359312551942),(1664,133606434791593),(1665,76171219038350535755694251),(1666,123708950970513),(1667,8412728729584243286161),(1668,1837532977048485940),(1669,1094507215904841937),(1670,1071953480082833423),(1671,9335079445722031521952),(1672,12483518599),(1673,37782510941179011878092822),(1674,66498483964537087903039633),(1675,14020088509750865256508),(1676,7707939643711617773674651370356796),(1677,8412728729588270268623),(1678,828762946549137542),(1679,16174620825),(1680,8412728729584041926801),(1681,139104530170044),(1682,11843327642267988451354),(1683,1099002567785373847),(1684,138550948364315),(1685,1067478470845169864),(1687,10588926520659726909454),(1688,2028404386283927211470834052063238),(1689,12802589859298276687898),(1690,124806851911818),(1691,101167352119471),(1692,30575955900960058984630929677663731744),(1693,103916131229862),(1695,8929061902373466005673),(1696,1013431976714248337),(1697,75566645434536639987835019),(1698,13825703963),(1700,76171550850030591093735578),(1701,1067475719784079514),(1703,1089973374606598168),(1705,9224466542421882806442),(1706,1089999217828200615),(1707,16443654351),(1709,960671696029278924051612762146),(1710,85772310036623),(1711,5111786262684194531511312586350762),(1712,131948845293658),(1713,131955220668523),(1714,1080977169931051089),(1715,9298244511517398925484),(1717,122407096840666035289022479),(1718,9298262516566905512115),(1720,8781492448434943303822),(1721,13825949723),(1723,16376045721),(1724,16980025497),(1725,13825949819),(1727,1089973372056199195),(1728,102265050841115),(1730,16443416783),(1731,1071980968410489001),(1732,8670811988390934077609),(1733,15705161851),(1734,131955220668463),(1735,842273747645841542),(1737,129207515963567),(1738,128108340068502),(1739,1134986277444886544),(1740,11585118295317188853789),(1741,134702188167317),(1743,589328374371474593181169139854),(1744,8929174493463661822102),(1745,16242032763),(1746,8892389111500119351435),(1747,8191286724913870004366),(1748,1139548160987406514),(1749,102816619479187),(1751,62871558931738411075223692),(1752,74054823978158554413744268),(1753,67705601971703447456710792),(1754,1085468127255675049),(1755,596759038434535576228230414534),(1756,1126033512673271955),(1761,9261360032217898393761),(1762,71939277558301698507194507),(1763,76171255940832136789590160),(1764,132507124932816),(1765,122059683348614),(1766,71939277558301698507194502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563735,get4 s2563735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ec4388aa11419 0x27a6129828092f7 0x25ee4bd887115fd 0x20ca4f5c55317cd) (w 0x15c44bd88810cbe 0x21d432f882c92f7 0x33742118a0c90eb 0x213432f882693e3)) (q (w 0x5ae0b587709447 0x27c64bd8a2113e1 0x17bc2ce85d71a55 0x147c1c881e8945f) (w 0x15cc58b817f02fa 0x2f4428a8a2e83d3 0x13542b988ab03d2 0x21d44f8897b01aa))) (q (q (w 0x21d44bd8d0b097e 0x17bc28f84a281ab 0x25ea0f4c5d519ba 0xba517c9f11b86) (w 0x27c45178287850e 0x133432c4a2f92f6 0x27c44bd8a2f050e 0x270c66042878ae2)) (q (w 0x1dc0ae44cd82b2 0x130c0408dca92f7 0x2df432c49f1930e 0xac1ff850f07be) (w 0x15f42618c2b004a 0x2e72517c0050732 0x2a4c3b54a3184b2 0x17432586411462)))) (q (q (q (w 0x2bcc2888b5900ae 0x355c502887d09b6 0x372c1e288ad0806 0x130c52d8389145e) (w 0x28c6165857d0732 0x5840b3814b0f79 0x372c028805b1462 0x28dc4388993145e)) (q (w 0xe642618a5b08c2 0x130c6e54a2f942a 0x28be51788329463 0x11e40708a93134d) (w 0x1fec3be88331aae 0x130c3208b250102 0x28bc4c383990afa 0x130c2288dca9477))) (q (q (w 0x28bc4c38a3b147f 0x28ee1308832945f 0x212a527cd210f79 0x12fc26a4a2f945e) (w 0x29be249885894cf 0x452538c1fb0465 0x220208ac6470c82 0x18545db4a838c2a)) (q (w 0x30cc1618c66950b 0x124442c4a87940a 0x52a559c4c9155f 0x2abc25d4ab980c2) (w 0x11f423f86de955f 0x2b8e16183109597 0x2f52537ca6f0f79 0x14542b8861b1472))))) (q (q (q (q (w 0x2bd6370884a9473 0x285a57fc8711542 0x177c5cd84230ab6 0x2bfc5558a0512fa) (w 0x28bc40788710a2a 0x20407a818295ff 0x203c1cc8a3f08f2 0x60a580c4c1145e)) (q (w 0x297c1ff80f5083e 0x28bc407857d0732 0x2c62580cb010982 0x2c662608871146e) (w 0x17bc17c85110ed5 0x4dc50a845f0be6 0x1df41358b190806 0x584580817f1066))) (q (q (w 0x21f4325864110e2 0x1ba426a4aff95fe 0x13044388aff09a6 0x96469b82808dd3) (w 0xdcc665837105f2 0x1ba6374884a95ff 0x2c061828c130be5 0x56a58cc4db0a1d)) (q (w 0x19044a94b1f910e 0x249442549538c96 0x3dc49f4b3180e6 0x2bc0358184927f) (w 0x250c4c68592815f 0x192c32081590d26 0x13241ee8590966b 0x2ce620287010e52)))) (q (q (q (w 0x3f424085eb0dd9 0x3e458240fd945e 0x297c42544818986 0x132424788588bd7) (w 0x1014320873111c2 0x21e2376c6e910ca 0x15242a3888116d6 0x190420286ed0b22)) (q (w 0x130c37488650c96 0x199c09388588a8f 0x3840ac85471206 0x20ec43788850bd6) (w 0x219441981750fc2 0x212c03c807b0dd2 0x8744c6858e8a8f 0xbe41808303033a))) (q (q (w 0x2ce445a8ccb0dba 0x20ec43786cb0e52 0x1904419864b0fc2 0x31d22a4c6e910ca) (w 0x240c36781d3080a 0x11433383750e26 0x90c07180e50202 0x151c0ae824502b6)) (q (w 0x1e7c2a488851132 0x1f8441d886f01fa 0x190441981750c96 0x2bba07ec6e910ca) (w 0x74e2fb85f30a3e 0x123c24183d10991 0x1bd447088590a8f 0xbe41ba86cb0da2)))))) (q (q (q (q (q (w 0x191c43883cf03a6 0x2194320883302ea 0x1a7c23a843d0dd2 0x20ec51780fd10fa) (w 0x10841d6454990de 0x1df413b884b0ae6 0xbe418289a71736 0x28bc40786411066)) (q (w 0x25f42a48c3301c2 0x28bc40780fd10fa 0x1526261884a81fb 0x25a41ba40fd81fa) (w 0x2c4c33346ed8c82 0x151c1c089030de2 0x2b5443c885913ca 0x19043f0883b10de))) (q (q (w 0x10f437488650c8e 0x21621c0c0e108ea 0x15d41c08823117e 0x5d40ad815d0176) (w 0x15241c0c6e910ca 0x1b4444286f511c2 0x21940ba86ed0d96 0x20cc07e82810dd2)) (q (w 0x1bb620680988a8f 0x1ef41ac806b14e1 0x1b7c67f811d1046 0x16442a183dd1206) (w 0x1f8441d886f0992 0x1ba4432864b0c82 0x35c4411411d84da 0x240c2c0808719fe)))) (q (q (q (w 0x1df408e84051096 0x1a04470815b0dda 0x39407f88851286 0x1e7c36586cf0da2) (w 0xc2c1ba86b31736 0x20ec43782f9060a 0x28bc40786410fc2 0x3fe374886502ea)) (q (w 0x20ec43784050d3d 0x1ba4432887d145e 0x2ce433f8590823b 0x221418083031286) (w 0x57435985170d26 0x26343b5467f82ea 0x20ec437867f0202 0x5d432586410fc2))) (q (q (w 0x21f407f86e910ca 0x47407e82810a8e 0x307c3cf411d8a8e 0x28bc40780ff023a) (w 0x3f4140854710fa 0x47607b86c881ff 0x10c22a3c0891095 0x3e408e467f87be)) (q (w 0x1a06517880f023b 0x1f41028b010551 0x2c0e282f10a8e 0x1a06517880f0d02) (w 0x1a7e44083510f79 0x28bc407868116a5 0x36842a484748d03 0x203c34082eb05d2))))) (q (q (q (q (w 0x156c5f346ed945e 0x203c08e82f68de3 0x9ac3be4731945e 0x1cc60e28730931b) (w 0x1bb6517880f0dda 0xba43648ce31095 0xd6c30a83311956 0xc145cd86ed03f6)) (q (w 0x28bc40786810612 0x28bc03e880e8ddb 0x1bb40fe854713cb 0x1a0418483051736) (w 0x56a376ca2f101e 0x7f403e4a71823e 0x1a0418483051736 0x151e2a38a2f101e))) (q (q (w 0x212a56ac0e30ce1 0x9ac43e4aef8116 0x11f407f8381160b 0x20cc374886508fe) (w 0x1a04185879f0612 0x1bd44428a2f101e 0x3fe36888e10d96 0x21f4137893f0435)) (q (w 0x3fc44e84b30806 0x2e6c04785810986 0x1e7c0bb8309060a 0x28bc40786810616) (w 0x1cc41986e910ca 0x1df436486d111c2 0x3fc043884a81ff 0x31fa07fc54715de)))) (q (q (q (w 0x2c143be421b853a 0x1b2401380831756 0x208c19d81fb0436 0x2a941b882590f7a) (w 0x190407f8375137a 0xc241828b9b05f2 0x1a04185879f02ee 0x1ba44328a2f101e)) (q (w 0x151c37688811066 0x15d4591402793ca 0xc6c142873081ff 0xd0c55286cb0d7a) (w 0x9c0f881fb1046 0x190437688810a8e 0xc145cd82f90c8e 0xc2c3cf81770612))) (q (q (w 0x2194517880f0d02 0x34fa013c8330dd2 0x34bc0ae421b83ce 0x30da259c0770703) (w 0x21922a3c3051826 0x1a0641986e902ea 0x2cd2376c1d10481 0x2d7417686db162a)) (q (w 0x261c1e2885909b6 0x1a0407087e11076 0x1cc517880f023a 0x21f451d884b00f6) (w 0x100c21080270ff6 0x11f407e46db9096 0x1fec374886508fe 0x15f45984731804e))))))) (q (q (q (q (q (q (w 0x1b6e42584c30db6 0x226c43e8a3b0e61 0xe641ff84030842 0x190426180810afa) (w 0x9c3fd86e910ca 0x203c07a879f023a 0x5744428701145e 0x47634080e10db6)) (q (w 0x212a36dc48d10b1 0x1b6c36f411d823a 0x1cc444d84c70816 0x203c41d80f50f3e) (w 0x19cc3748865145e 0x269c34b81d10562 0x97c25982170fc2 0x190441989a50c96))) (q (q (w 0x574442870110de 0x1fec08e877d00ee 0x102e34080e1004e 0xdfc20380fd1135) (w 0x2214380840b06fa 0x1df412f807702ba 0x19040708681023a 0x1fec41986e910ca)) (q (w 0x540ec4027804e 0x6c0e88960802b 0x91412180bb008a 0x22bc358815d02b6) (w 0x15c41d6401b8562 0x3f208ec40301fb 0x156c5cd41d984b2 0x2be05780b286ff)))) (q (q (q (w 0xeb650b822b01f9 0x18f2203c1db0e31 0x1bb4679440b8c2a 0x9e01385ea8967) (w 0x1b4c1ba801b06e5 0x1a060ba88328037 0x1d02053c0a702a5 0x4b442c46db915e)) (q (w 0x1bb6682884a8dd3 0x1c6641981710ef9 0x21944388167149d 0x1a0638c88330d02) (w 0x30f238cc9011125 0x5b43cf47318016 0x2292340c8330d02 0xc43cf489b83ea))) (q (q (w 0xd44665496182ee 0xfd61ef83f4937b 0x21924f2c56b0471 0x23c4ba496192c2) (w 0x293e03f8d709477 0x2bbe6718089032d 0x2c1614e80c90671 0x95a589cb2d1b4d)) (q (w 0xbbc63082511a86 0x2c8e2bd861b040a 0x64a596c0f90f95 0xbd417981c3053a) (w 0x2c1e30d8b069663 0x143a59ac57f0a1d 0x9bc0184b69838a 0x32340f38ba90622))))) (q (q (q (q (w 0x20b432b8bdd14ca 0x285c32a86390bc2 0x2dc61b4882b020e 0x2f741d783a91881) (w 0x19544168369142e 0x2e8e32b882b020e 0x143445082ed1579 0x1bbc26c8829076e)) (q (w 0x2ea410f8ba312e2 0x29941d78c8d12fa 0x2dc450b8bdd0752 0x20cc41686570c82) (w 0x17842e6882b020e 0xda431e848b0c72 0x22861b48bcb0caa 0xb144b8c2c10be5))) (q (q (w 0x2b3e32b8ace94cb 0x41a5b8c82b020e 0x2e8e450882b17d2 0x29945d18b711751) (w 0x285c43148a19142 0x2dc645086650cc6 0x19546698a650c71 0x2b3c4314ba386d2)) (q (w 0x2102567c6650cc6 0x218c42f85df0826 0x19941b48b710cc6 0x2fa431c485f9142) (w 0x2e8c5678cbf10be 0x2284332866310c6 0x168a42fc3690caa 0x228632b8521171e)))) (q (q (q (w 0x334c66a8a05020d 0x2ea42908bf2959f 0x19942ad854f159e 0xda442f8cd5020e) (w 0x17cc160863a90bf 0x1bdc2444acf8bc2 0x217e25f885e8def 0x311a1e4c3e10791)) (q (w 0x288a1f0c00d0012 0x288e1b48133083a 0x169c5118aa109a1 0xda4099887501aa) (w 0x199465f40d590be 0x28dc25141339752 0x7a666e86e103d2 0x156c2f78cd30265))) (q (q (w 0x4ce06a8b830a3e 0x79c0998a4b071d 0x30cc66e80d503d2 0x168428f88de8267) (w 0x3374209813307f6 0x20aa099c0d50ae6 0x41e08388630cc6 0x4dc2688a7b14b5)) (q (w 0x354083885f19ba 0x41c09b84d11702 0x217c06a813319ba 0x2dd40d48c1a8267) (w 0x26b426d8d270622 0x17cc0828a15088a 0xe3408388f50bbe 0x3545b580d514be)))))) (q (q (q (q (q (w 0x3540998af910be 0x92c54d8b18820f 0xc3c1868cac8267 0x92e30885c283d3) (w 0x41c41386651081 0x209c331884886d3 0x5fc269438d820e 0x199646a828087f7)) (q (w 0x343a370c5ed182d 0x13c4211487591ce 0x251c25148df942e 0x2b12473c4d10c5e) (w 0x5b441549478ab6 0x177c1444a2397ea 0x156c4a388ed0ca6 0x4b437b88bc928f))) (q (q (w 0x281457c88de946f 0x211457c8bee91bf 0x3541c68369020e 0x239c5024a4b90be) (w 0xe3443a8a4b099e 0x354083884506d2 0x2de442340d590be 0x184c40a8bfd09b6)) (q (w 0x1324245863d0c2a 0x1b2c368889911c2 0x96413787ef12a2 0x100c3b98841122a) (w 0xa245f488df17ce 0x209c658855b075a 0x14542b88af901aa 0x28142ea85e117ee)))) (q (q (q (w 0x1f62083cc3305f2 0x3400485590fe2 0xeb450b8c5f001e 0x13c42f081070826) (w 0x265028af917ee 0x205a083c7eb14f9 0x2f72144c9b3099a 0xf7c50943698a9e)) (q (w 0x9bc5d2438d8a72 0x2ecc2f944cd8aea 0x16fe0b685be8a73 0x1f6618481bb17b5) (w 0x1fbe6c682610ed5 0x222a3f8c9430ca1 0x217e6bd88150682 0xf4c1de86ab03ed))) (q (q (w 0x10a424482170092 0x19ec37d8321063a 0x4b42da873b0e72 0xf4e32d884c8093) (w 0x1ab224bc4971331 0x354a2dac543123a 0x51a355c6570caa 0x1ab439187570a6a)) (q (w 0x59c3d74535909a 0x1ce632a8bac8e47 0x23ba2d9c5b31125 0x15cc2d0473b8242) (w 0x186457248758842 0x23be51e874091cf 0x131a4d9c4f704a1 0x14645f64a3d8922))))) (q (q (q (q (w 0xb5416e89529497 0x29f617c85f694f7 0xcec0ac81190961 0x22bc1ba837305aa) (w 0x2b1630c86410da6 0x2b8e2f78ae30bed 0x1d72572cbe90999 0x17fc2a2865b0fd6)) (q (w 0xa9e06982a68ebb 0x128a58cc40d0991 0x5124d5cd411356 0x338a5b5c2070af6) (w 0x17845e74b71838e 0x158c64145e18352 0xffa5bac61506ae 0x1d3c1984a2d945a))) (q (q (w 0x1484493474f8666 0xd641aa8b9e96f3 0x1c6638c862a9703 0x9141238779165d) (w 0x113c02186d6965f 0x1a1c46d8a0b017e 0x1a540ad80170df6 0xe8c08f88b10ec6)) (q (w 0x1faa227c6790e22 0x180c38c46d78c12 0x181c13d47198686 0x152e26f854a84f7) (w 0xda303c4031419 0x78404f801d0216 0x17dc1da850d07fe 0x130428d839309aa)))) (q (q (q (w 0x2954242401d8afa 0x59c3a640378bf6 0x95c04488488217 0xe4e0e282050afe) (w 0x1cd40fd8ce31091 0xa4437f8b530612 0x1f0c1c981c5053a 0x95c03f82828e6b)) (q (w 0x236e102874d982a 0x1cd407b80f90dfd 0x1cd606a88928dff 0x1d8a1c9c3930dfd) (w 0x67c13e46ff8ad2 0x282c3d5427d8342 0x4b441047b18f62 0xa2c4524a5590ae))) (q (q (w 0x98412048a58bd2 0x2e3e66b873a9707 0x2a925d1c2731675 0x174235acc9b0d6a) (w 0xd0c38c862708b2 0x267a2e8c7eb0ea2 0x9c43c8a9503ea 0x38452f499f9046)) (q (w 0xcfc698815a952b 0x22bc07582fb05fa 0x1d0429581071116 0xcf43364ba781aa) (w 0x6d60aa81b5063a 0x22c43d98cff1ab5 0x1d0433d818f036a 0xa1c43e418f81aa)))))))) (q (q (q (q (q (q (q (w 0x3244f941b58cb6 0x1ece0738426850f 0x234a4f3c0e713cd 0x22ca4f9ccd903d6) (w 0x81c2bd825303be 0x2d942618b66975b 0x2b6a5b2c6891b46 0x23842644bb58986)) (q (w 0x81c1388b3a976f 0x2f460678d5c979f 0x26a617f816d1351 0x27e089809f0221) (w 0x522088c05707e9 0x2a4053412f825e 0x5260b8897a814f 0x128a1fac4bf1355))) (q (q (w 0x3594420497b9516 0x1a4c4a185931357 0x2f5455a851102ba 0x8ac1c98c251232) (w 0x30cc46d8259044e 0x1cc070857f1a6e 0x2240298057004a 0x2b3403f817301aa)) (q (w 0x1d2248cc2ef05d6 0xa446da8bab04de 0x35b460885e697ab 0xa443a486a10be6) (w 0x814175894117aa 0x22448c8acd05de 0x5040c2491980fe 0x8a419a840b015a)))) (q (q (q (w 0xd6c0578a090456 0x288c3ca41418522 0x1adc68b4a2397ea 0x9844c24bdb86e6) (w 0xfee58b83fa97db 0x2f525f9c0f91b1d 0x15c45bb4bd5840a 0x300e1758c3296ef)) (q (w 0x179a5c8c61b1721 0x1d8a602cd6d1b62 0x8e43fd4c0981aa 0x8e6340887d1066) (w 0x2fcc608c20500f9 0x24643a38c5c9827 0x2fcc26d8c1300a6 0x246614f82eb1282))) (q (q (w 0x364c59184710949 0x2464175894117e6 0x304e22f844a9233 0x30248cc9190501) (w 0x31740988c1b81ea 0x3096175894117e6 0x177c2fb81ef01bd 0x37e0b080c10be6)) (q (w 0x53c19a83f11731 0x2a0425381310816 0xa4430a8c2501be 0xbac0b08c0317e6) (w 0x1846e384d681bf 0x4c458b814f00ce 0x37c2fb851b1836 0x300c4a08bf3053e))))) (q (q (q (q (w 0x288a033c2eb02c2 0x3172033c06701ea 0x250409880df959a 0x157c566874887e3) (w 0x303417589410522 0x25042fb85f30bbe 0x50226bc40b05d6 0xa443a486150762)) (q (w 0x1d24119827f01ea 0x13425783e7159a 0x177c002833500a6 0x25042f9862f0bee) (w 0x246411a83f109ae 0x185414882eb1806 0xcac06f414197e6 0xbac4a08bf30282))) (q (q (w 0x8ce10082328283 0x3262195cc050be5 0x11c428743f185d6 0x19f40ac44af8cae) (w 0x1ebc42681210432 0x17cc2e6894b107e 0xcaa26bc60501c2 0x1d2426b813100ca)) (q (w 0x2fcc148829f07e2 0x19c17589411806 0x163c43f40658282 0x1a4c48089430c4a) (w 0x17340ab832b8d1e 0x2bc2f988831712 0x1d2401886ef0762 0x38428e87f30aee)))) (q (q (q (w 0x83c6c682351282 0x165c4a5861b0a22 0x16c63d8b650a86 0x2a0419a811900a6) (w 0x17dc032861b0416 0x14148829f0282 0x300c48c82eb17e6 0x116c1b9406580ce)) (q (w 0x35140ac41419062 0x21344de882682af 0x2f7a105c8490f5e 0x250c36581410c0e) (w 0x3840ab8693110a 0x55e5cb88488283 0x5062fb85110282 0x35b40338c031232))) (q (q (w 0x35417580650be6 0x1954027833480cf 0x119c4df813102a2 0x17cc2f38d6d00ce) (w 0x1946018bf305d6 0x12fc1d589f6809f 0x18ec20585df1826 0xbac4a0829d053e)) (q (w 0x322c027861500ca 0xbac4a08065009e 0x19660985f2809f 0xc9c32c85f71582) (w 0xbac14f829d009e 0x2e2428b8cb680cf 0x8b40c289c91106 0x10c45668749044e)))))) (q (q (q (q (q (w 0x83c2f383850712 0x19c0188a2301be 0xcec4a080e10be6 0x246411a804f064a) (w 0xa441758bf31806 0x19c64c8c7880cf 0xc8c19283271282 0x291a033c2eb009e)) (q (w 0x19c027863302c2 0x502116c2eb053e 0x147463c414181aa 0x8b42fb89410282) (w 0x2464191863300ce 0xc9c14f82eb1806 0xc9406f804f064a 0x2fcc1758941009e))) (q (q (w 0x20fc1308bda809f 0x21244268841104e 0x37e5c5882a80cf 0x136a0a0c3af0cfd) (w 0x8b65ae8987078a 0xa7c26d82ef16b9 0x13c261804f16ce 0x1403180aa809f)) (q (w 0xbae1a8876880c7 0xa444be8be90e91 0x195402a8053066a 0x30bc0518dc88757) (w 0x130c32b80910756 0x28e27685068123 0x141a1d5c65709d6 0x8ac2cd83350b32)))) (q (q (q (w 0x80432b8655044e 0x17c192823287e3 0x10cc5a4855d00d2 0xfc425f818500c6) (w 0x1d241008091070e 0x130c17483ab0bea 0xa7c4be8c330616 0xeac3a483ad0522)) (q (w 0xa444be8c3305d2 0x33740e28bd480bf 0x714350405f80be 0x250417488da8123) (w 0x81404884b7034e 0x1d22048c657009e 0xbd41848ca10146 0x31ca051c04f0522))) (q (q (w 0x13c05182e91282 0xa7403284768147 0x17dc27d829f009e 0x316c65b41a785d2) (w 0x16a416742918182 0x21340b18caf00ce 0x1fac0138cb7097e 0xa4436586f516ca)) (q (w 0x35406082811b1a 0x69c17a82f90616 0x17c04880a30e2a 0x195c027829f0986) (w 0x195449a802e80bf 0x1c1c26440918cae 0x100c2d08d648147 0xa46314884c834f))))) (q (q (q (q (w 0xe3a167c6db1179 0xc96215841f108a 0x15fc3e18c8f1891 0x6ac68583ac870f) (w 0xe961d284068757 0xfc60f089591959 0x17da203c3050ff9 0x28c4c244318616)) (q (w 0xffa051c84d19ce 0x2122219c40107be 0xd2442d43d387a6 0x248c18e84870f62) (w 0x32cc497868f0d7e 0x6d60da888088b7 0x10a425bc5ab1a2d 0x1afc4918901063a))) (q (q (w 0x124445e812d0d1e 0x1cc201868c8853 0x157e3d785a109af 0x165e45888b91275) (w 0xbd22d5c08707fd 0x8942d045e7809e 0x181e30c88a28c0b 0x11ea314c9990d99)) (q (w 0x18be1cc844901ee 0xa1a319c1c905ed 0x20fa33ecb050442 0x1f3441b8159162a) (w 0x317c485467f81c2 0x18644d1822107e2 0xfc616081e1053e 0x20d40ad84970d1d)))) (q (q (q (w 0x2c7c1b887ad1052 0xa1c0ca46db81aa 0x26c2143c61918b2 0x2c14066867d0a66) (w 0x239a299c00b0c32 0xa7c17982f707e2 0xfc427f8db887e3 0xa7c30c853305ee)) (q (w 0xbdc27f89c48a67 0xa7c31944ff853e 0x213462787ae8c67 0x15f41ad883f104e) (w 0x64c63280590262 0xfc44e285330c66 0x26c421e82f703c2 0x171416184f10b9a))) (q (q (w 0xa7c179861909fe 0x1a3c24b883e8327 0x1ebc426816702b2 0x46419d80d5104e) (w 0xd6c14f83591a92 0x3842be86190352 0xb146218d3a87e3 0x19fc35281b8858b)) (q (w 0x1ec08c89a303e2 0x221444c851702b2 0xdbc3c886cb02da 0x6fc54782f9060e) (w 0x209c6588261039a 0x15fc2be82811092 0xa7c06a82cb058a 0xfc419d80e10ace))))))) (q (q (q (q (q (q (w 0x6e630389c50326 0x6e402c80f9050d 0x2a1202cc6190326 0x15d42d141938352) (w 0x7362f382f08373 0x36da0dcc5210371 0x13bc56f42878ae6 0xbc61128bca858b)) (q (w 0x110c3d681650ee1 0xc1e2f48a2e82cb 0x24da1b7c3891545 0x186c59043f18caa) (w 0x92e2ea824a8887 0x2ec200ec4170039 0x80c5c844178aee 0xc962128324892f))) (q (q (w 0x36a2277c6031b31 0x160459244ff8c22 0x14ce32f8aa48a2f 0x1eda2d1c6631995) (w 0x258434045e78afe 0x18ce3308b188c0f 0x2caa33ec65d1479 0x186437c467f8afe)) (q (w 0x1c5618987788df3 0x2ce2258c6190961 0x185451c47698cc2 0x1ec63078a368ef3) (w 0x2a7a031c1a300c5 0x24145ee47b799ba 0x198633089ce8ffb 0x16f225ac65b0969)))) (q (q (q (w 0x184c5f845bd8afe 0x22e62c08b129147 0x1ad234cc18d0d31 0xf4c68c46b58cbe) (w 0x1dae331876a91b7 0x82a473c66315fd 0x1824214420b87a6 0xeee1dd895a8853)) (q (w 0x2daa331c6630fdd 0x183c69c47ef8c36 0x19e1e98066920b 0x15c2cf84f70a79) (w 0x15d4128855301fe 0xdca07fc26f03fe 0x221436583d381aa 0x15ac5c1453d82ba))) (q (q (w 0x246626189809217 0x1c62451c56f1145 0x15a43ae465f8cbe 0x1d762b588fa8e33) (w 0xda247dc5711499 0x15fc09943698c26 0x97c446815a8267 0xd5c62f488d80ee)) (q (w 0x61c08b493786b6 0x18ec1f68bca9283 0x147428d8937071e 0x100c25d49618baa) (w 0x24de49b863a9303 0x249a4ccc2591a19 0x13fc45d891b12c2 0x1a242fd890d0d0a))))) (q (q (q (q (w 0x25862db8472921b 0x26c65998c2d0019 0x1224241811919d1 0x195432b89b0937b) (w 0x26fe0d881cc9363 0x18a4e2c1c50501 0x3dc0d049c980a6 0x160467e49cf81f2)) (q (w 0x28be4b78bac93ef 0x8ac64a8b270e91 0x25bc48e8b9d1816 0x2cd40cb81bd0412) (w 0x11142e2850b112e 0x300426f844908d6 0x130c32b8c2d0122 0x28bc5e34a378caa))) (q (q (w 0x1684479853e945f 0x154c0ff80ff04de 0x231427f838e81ff 0xe7c1088c150ab2) (w 0x6f42cf8565072e 0x195c28c82731252 0x48437284b08423 0x1b32258c8450232)) (q (w 0x195c6b344ff8d16 0x2aa22cfc4c3156a 0xdca27fc34309fe 0x145464346298c52) (w 0x58c19886f90492 0xa6425886290676 0x167c12c84ff102a 0x19544268491104e)))) (q (q (q (w 0x18b4420883f0c86 0xa0442282111962 0x130c25f8ab517fa 0x18ec16089088b3f) (w 0x32c42cf89298bba 0x211410880910caa 0x130c5fe8281156a 0x168426b89748423)) (q (w 0xd842ad87af0c7a 0x181412944d784de 0x22f426480730806 0x9bc32b868f0e06) (w 0xc844ea86248b3f 0x282c21e85290a4a 0x1afc491890114d6 0x190c32a812d0b3e))) (q (q (w 0x157a292c4910c92 0x2e941298359045e 0x1492294c26f03f6 0x213429488150c5a) (w 0x211c140821109ae 0x195c32a8ab517fa 0x210441f86430122 0xc7a108c4bf0986)) (q (w 0xcec0f8891511d6 0x176c31e853f17f6 0x4b44228b290a9e 0xd0c34d88be89af) (w 0x2134294c8270a4b 0x210441f811109ae 0x44603986550cae 0x19544208529107d)))))) (q (q (q (q (q (w 0x1cb44f989b089af 0x1cc08884d7109a 0x44632a865701fe 0x135e13981bd04a9) (w 0x195432b80ff1362 0x192410888150222 0x14a626184bf0122 0x1c0c2afc6c30d15)) (q (w 0xd0c09e862a8b3f 0x100c2d08543104e 0x94c0f8859f0992 0x209a09ec491025a) (w 0x213409e825909fe 0x444294872d0c5a 0x24432b8655102a 0x210441f86490c86))) (q (q (w 0x44610884bf0986 0x209c52182590c51 0x171c248833b0892 0x12c44268b070662) (w 0x1cb431682990ac6 0x20fc3218091034a 0x130c07f84bf1082 0x44410386550cae)) (q (w 0x2e8c4d8413d8422 0x444103813d0963 0x130c32b865501fe 0x340465641118422) (w 0x130c422854b03fe 0x3254129413d8422 0x195409e820912de 0x84408884df0cae)))) (q (q (q (w 0x39c08987908223 0xcec0f8815f018e 0x1cc40185cb169e 0x11c4235863d123a) (w 0x7bc0f58d37025a 0x205428785551842 0x28bc0de867f081e 0x19540888bb91362)) (q (w 0x20fc32480910cae 0x8442618a3709be 0x4461088a370bb2 0xa6444b8c0b0419) (w 0x30042e2846b088a 0x195c32a81a90bb2 0x44414084df1b1a 0x284209ec2110986))) (q (q (w 0x302c5c38cb1071a 0x111444b838f0a32 0x211432b865508d6 0x36341088a6309be) (w 0x4f426181110502 0x168450d859c82bf 0x8365c38551071a 0x4f40af85c313a6)) (q (w 0xa046c684df14c6 0x195442282110222 0x302088c4c30cae 0x201209ec161029a) (w 0x54a0afc79301ce 0x4d609c8135009a 0x11da0a9c75b0299 0x8461cf850f0056))))) (q (q (q (q (w 0x24421c6c65513b9 0x17ca294c6570caa 0xc442a8c4770b76 0xa8c14f80fb1846) (w 0x150c195815a8aab 0x27241198b891106 0x100c05142338232 0x96413f80ad108e)) (q (w 0x80419a8bd10466 0x212456886851296 0x28e0c28c7d0502 0xa04051833b00cd) (w 0x145427d86a118fa 0x2b8c2e686550a22 0x155423585c30496 0xe3c2fa852900d2))) (q (q (w 0x29843a4803b118a 0x130c32b86551846 0xfc41c68111097e 0xe46d94069853e) (w 0x17d46cd8a4f0147 0xc428288c508e2 0x1d2432b8a61097e 0x2502100c3f11846)) (q (w 0x17d45278d9b0072 0x1f3c3a480310cae 0x130c2e182010bda 0x308c32b8a610546) (w 0x195425f806907e2 0x293c15e80a28073 0xe423688c50bea 0x195c6118a610e92)))) (q (q (q (w 0x1a401883f1071a 0x7ac59d4039897e 0xe466a40698cfe 0xbe42a84039897e) (w 0x542051c28505be 0x1ebc08c806b06b2 0x232c39d81591712 0x20fc05186b90d2a)) (q (w 0x6c404884c301ce 0x200c0b786570a1e 0x3743c8829f0986 0x210401582a3071a) (w 0x143c1f881c10e92 0xc41408657073e 0x130c25f80390a16 0x121447882188073))) (q (q (w 0x145441f884d0922 0x17142e6891b0147 0x11ac28287390232 0x19542e5843d0cae) (w 0x102a0b7c90d0986 0x152a0e0c35b0cd6 0x195c32a896d0406 0x8040b788408403)) (q (w 0x143c0f28c630e72 0xe42e5846b0a0a 0x12fc26186570caa 0xe0c1f9403987e2) (w 0x134521826d0456 0x303c09c8b5903fa 0x2c243ba416f9a22 0x7f63b787710efe))))))))) (q (q (q (q (q (q (q (q (w 0x28a100c6771051 0x10f46b9891b11d2 0x11ac28285c50b9a 0x130c01c86550b96) (w 0x330c14740a38cae 0x5443bd8b89107e 0x3745fa8827015e 0xc41408ac30042)) (q (w 0x7fc10f8221032a 0xf7c1f283c303e2 0x4440518a690d56 0xbcc0b7891b087a) (w 0xe3c23685c50bda 0x318c28a838d14c2 0x143c1f8850503ca 0x19542e5844908d6))) (q (q (w 0x130c25f80910072 0x12fc26188410cae 0x210427f88148043 0xba42f940a3907e) (w 0x1124152850f1452 0x195c01c802108d6 0x5be570863681bb 0x143c2f6847105e9)) (q (w 0x17da119c6570a0e 0xba423b828f89f6 0x19542e1823305de 0x170a119c0dd0042) (w 0xa8e06e86550baa 0xc6c4208bb70d81 0xa9610788e9102a 0x32cc413893112b9)))) (q (q (q (w 0x83c4748913102a 0x5440bd8a3a857b 0xc4415e807102a6 0x24425f84c30cae) (w 0x152a16fc2f90396 0x1574463432b83fe 0x72c27d828f05be 0x24c441341cb8cae)) (q (w 0x4f44a582a5102a 0x2840f882210296 0x27c1f982510806 0x23dc047806f04da) (w 0x24425f865717c2 0x1e42037c4c3079a 0x202c15e882705fe 0x130c4a588151966))) (q (q (w 0x584033413d897e 0x1c40a581510676 0x1bc0188281027a 0x1be04884bf0986) (w 0x2e24464845b1b01 0x244c057894b1106 0xa0404a81510076 0x7c410f82210062)) (q (w 0xcac1db814107ca 0x17b40378a690a96 0x11dc0e585070a2a 0x308c5308749071e) (w 0x31c06582a311d2 0x2d3c003800b1b72 0x3742e185cd0466 0xfc401c8021050a))))) (q (q (q (q (w 0x12fc26186570caa 0x861c681110122 0xe64978d8102b5 0x213431683bb1091) (w 0x20dc4218841108e 0x14c09c403b902a 0x1f2c29287c680df 0x1fc3eb87e70fa6)) (q (w 0x2404148407180e6 0x2c04740dd8d1e 0x124c2274139800e 0x50630782ce827b) (w 0x2d5a0e5c20d1145 0x2b1439942338caa 0x212441387270b22 0x20fc401884d0b6a))) (q (q (w 0xa7c27588411aca 0x9b40b980d504b2 0x195c5d284cd18be 0x317c08884bf0986) (w 0x24401085b9126e 0x137c01042918caa 0x1c0415a867c8547 0x101434788851202)) (q (w 0x39c25d81590812 0x16d442487910922 0x20fc4218803109a 0x83c34285a7106e) (w 0x21045fa84c3097e 0xa8c50284bf0986 0xcd408c82910062 0x16e449b829f097e)))) (q (q (q (w 0xa4632a80910042 0x1a14449871d028d 0x132c3fb42a5841e 0x1ca43a884c90cfa) (w 0x1244390871b11c2 0x213442486ad028e 0xa9441b883f1086 0x1a1408884c30b4e)) (q (w 0x21045fa84bf041e 0x894504803117ce 0xa440f8820303f6 0x13ac26c84bf0986) (w 0x842dc893718be 0x17ba107c6550122 0x329c018825109ee 0x2d2c191829f0cae))) (q (q (w 0x195404885b9126e 0x12fc62f820f06b2 0x220c464420f8042 0x88c50480ab1712) (w 0x243c198809503e2 0x17cc2e680670676 0xc41408311030a 0x13ac08884c30caa)) (q (w 0x12fc04881c10232 0x317c107873916c2 0x3740ad40678042 0x112403985c70b9a) (w 0xcc40cc833b12ea 0x195403381fb191e 0x1a1408c84c30cae 0x7044a580d50546)))))) (q (q (q (q (q (w 0x1ce45b084bf0122 0x19e0108c5f041e 0x1454572803115c5 0x22bc29a40958caa) (w 0x16dc23b80e102b2 0x136432a85f30b9a 0xc4426180d50d0a 0xcc41cf81fb0062)) (q (w 0x25403383590f82 0x1ce408c84bf0caa 0x24462f820f0382 0x35c2033c0210546) (w 0x2fd40b980310106 0x19c39c8657140e 0x8462f820f097e 0x25625f8cd480cf))) (q (q (w 0x1a9c424406780ce 0x211c4268163096a 0xe1c1408cb71082 0x1fd43e0894b1226) (w 0x12fc261865500ce 0x83c0e086850e72 0x84151809118be 0x348c11789c680cf)) (q (w 0x2440108c5f0157 0x2134051882681bb 0x28e12c826d02e6 0x1dd433b8be710ad) (w 0x70642a88171052 0x1c0c107c55f1029 0x3540e084910992 0x69e42081a7109a)))) (q (q (q (w 0x3140a787310331 0x14ca035c17b00d6 0x1a3c39a875505aa 0x209c10787af0d9a) (w 0x20fc4268803102a 0x179c03588bb1082 0x1aa062c0a3034e 0x1ae0b989130bce)) (q (w 0x1c422480f108ed 0x3145f081c70a02 0x24408880a300d6 0xc432a86570986) (w 0x18ac4264071897e 0x2054498868f1202 0x3544a588270072 0x4242fb41a79176))) (q (q (w 0x290c0d38151029e 0x13dc03980710272 0xb141188be104a6 0x195c03580c50a86) (w 0xc406e80a30122 0x4440108c5f00ce 0x1ae32a84c3097e 0x4140818a4302a5)) (q (w 0x17bc2db847701e2 0x8404886570bee 0x140425f803100ce 0x8841b3825109ee) (w 0x195406e80a300d6 0x8462f84c30cae 0x1ae25f803100ce 0x1c63bb8d6503f9))))) (q (q (q (q (w 0x1ae01084df00d5 0x209c3c883430b7d 0x3544018d73102a 0x19c035884d018b) (w 0x317c04880ab0986 0x244055406b8042 0xec490828081bb 0x13fc292825900e6)) (q (w 0x1d5c36988e68207 0x230c08182ad10ae 0x209c32b86550686 0x40c248883e8207) (w 0x130c40a84bf0986 0x288c261884d09be 0x130c06e8841097e 0x8f40cb40dd897e))) (q (q (w 0xa8431b80a3182a 0x7143e185b90b82 0x130c32b865519ca 0x3d425f80310122) (w 0x317c033806b01ba 0x3c408640678042 0x28e566806680d7 0x19c28e89270075)) (q (w 0x209c26184bf0546 0x2f9464c403b8986 0x19c32b803b0502 0x58c36d403b8546) (w 0x19546a488270232 0x147449382f90986 0x1cc25f830f1446 0x195c0de8c991b3e)))) (q (q (q (w 0x26b42dc803b09d6 0x14d206ec02100ce 0xdc441341038da6 0x37437c833b0206) (w 0xbe406a84d90caa 0x1a1425f830f1446 0x26b42dc85cd124e 0x321c01d8c990986)) (q (w 0xa8c03381bd0a3a 0x7c40a340dd8042 0x2132081cd23066a 0xd7446d81098922) (w 0x1ebc08c81030676 0x1c6c480873b02b2 0x39c36586cd110a 0x200c6c587911432))) (q (q (w 0x288c0488655107e 0x130c25f8841104e 0x37401882811092 0x136425f84c30076) (w 0x8605182a30042 0x159401dc1e71865 0x19c5bc80208147 0x19c15180210146)) (q (w 0x24432a89288043 0x35dc01040678042 0xa6a051c0210bb2 0x37601086550892) (w 0xe40af81550909 0x1b2c44286f50512 0xbe416083710466 0x19542e3843d0be6))))))) (q (q (q (q (q (q (w 0x374051891301aa 0x19c4a580210bb2 0x842ec89ef097e 0x1eac1a888248207) (w 0xa64119410d9262 0x19c081833b021a 0x40e01085d901ba 0x20d45c7843d141d)) (q (w 0x2004414878d0f5a 0x25c411941118bb2 0x44408188e90532 0x28c2ec806701ba) (w 0x2ffa033c0210caa 0x19c55d80dd8bba 0x40e32a80910042 0x84088c2bf13dd))) (q (q (w 0x12c0378150829f 0x4d609a814c80df 0x1e42084c109107d 0x121437e880313ce) (w 0x424573843d107e 0x17cc18683330232 0x424242414d8bb2 0x53c1aa814c832f)) (q (w 0x195404880dd0206 0x130c010809500ce 0x31467085f2812b 0x24406e81a9109a) (w 0x130c01080670caa 0x19e01085d9012a 0x12fc03380a31445 0x19c55f802080cf)))) (q (q (q (w 0x214c305886880cf 0x2d944e386848123 0x25431889ac812b 0xa64342835b0e92) (w 0x24445d8b65121a 0x2465b286851a46 0x30a204acaef04ad 0x243414c86850042)) (q (w 0xba010cb651176 0x845b280910afa 0x291418183748043 0x1a7436e86df033a) (w 0x28e675858e8123 0x226a062c34313c1 0x24ac26840dd8ada 0x10741b78a05003a))) (q (q (w 0x2202081c5150982 0x183c40e414d98d2 0x29b42e9414f90a6 0x53c5208362834f) (w 0x301c5b288bb034e 0x2d942fd85d51176 0x117460041c18c6a 0x290425181c116c6)) (q (w 0x17ec2ea88bb029e 0x2bb45b2414f96ca 0x6e20a7c8e9029e 0x27f45c941b984e6) (w 0x19c5b241c18bb2 0x2d9425088e883fb 0x83c0d38b42841f 0x23a405588ff1176))))) (q (q (q (q (w 0x53e2fd8b65029e 0x23020d3c2090e99 0x1a62107c3430c06 0xc7418d8045042a) (w 0x104c6e28092808b 0x18ba049c5730722 0x3714466422180ce 0xe6450a845d026e)) (q (w 0x4dc46642238afa 0xd8a117c45d1326 0x195430a828307f6 0x17b431f86370582) (w 0xa0a118c1eb09da 0x28340f584ed17ae 0x13b425182311912 0x217a118c51b0a2a))) (q (q (w 0x209c40187af060e 0x307a119c0d5156a 0x9640c182330616 0x8f6054827f02c2) (w 0x136c0e286e111a9 0x2f4a148c27f0352 0x355412b81391826 0x8f40be829115c6)) (q (w 0x10441c4821f0346 0x194c20580a904fe 0x1344308863f09a6 0x8ac31e86130caa) (w 0xebc3ac423d844e 0x15a440f42918356 0xa4456442999042 0x18f432a84d1047a)))) (q (q (q (w 0xa6e113822b0c7e 0x17dc188817d0465 0x6a412c829b026e 0x184420581ab0346) (w 0xa4426981610c26 0x18f432a84d1047a 0x8ce113822b0c7e 0xa4411988d504fd)) (q (w 0x184c26d863f047a 0x134426980a90c22 0x89c115863d0caa 0x2fbc2cd8ac88153) (w 0x195426881ab0152 0x2a6113822b0c7a 0x12fc52d83970945 0x89c11581ab1796))) (q (q (w 0x2e52054c0a9093e 0x15c1e442338a8a 0xa466598d80847b 0x209a14dc3c90a7d) (w 0x1db214fc7af0682 0x11d2151c80102e2 0x13c59e816f1826 0xd6c31e82250662)) (q (w 0x16420b7c615097e 0x12fc4bd422584c2 0x31620b7c16f0356 0x5be1ad816f05e2) (w 0x2b611480ad04fd 0x233213fc1750171 0x3f2152c8ab1b9a 0x2d0a156cbe707d2)))))) (q (q (q (q (q (w 0x24242508cdd0582 0x19743a942bd9a46 0xb7e2bb8bae859f 0x228a15ec0ab0579) (w 0x15bc309854f143a 0xc460f783b285e3 0x28c41cc83c50a2d 0x15ac3f88bde8637)) (q (w 0xcae03b801a8647 0xcaa1aac83b0efa 0x7b4630432b84be 0xd8e27682f505ee) (w 0x270a1b3c32b0e81 0x341a1b7c533110e 0x94334438382fe 0xe5401983b4870f))) (q (q (w 0xe3613086608067 0xe463c986010f41 0x53c5b2806700b1 0x19e42c5865e872b) (w 0x17fc37f439791b2 0x9842b581068767 0x6960d2898e876b 0xf0e19d83350219)) (q (w 0x13221e4cd5f0a75 0x161c2c4862b11ba 0x28344d543cd8cba 0x258452e43df8806) (w 0x19c4e8838f0752 0x249c1c78aeb0ae2 0x30bc1568a21140a 0x2dda1d4c5150ae2)))) (q (q (q (w 0x28b21f2cc6318be 0xe645798b5d0b36 0xd0c08a43e98ae2 0xfc6219838e822b) (w 0xbc1cc80670549 0x17cc09f85c887e7 0xfee22285d708ea 0x104e29084470bed)) (q (w 0xdd443f826b0efd 0xfc2223c6410a66 0x120a1f8c39916de 0x11141f8444f913e) (w 0xfea22dc067142a 0x19c2228beb00ce 0x11ae03384fc87f7 0x22e2236c57f16d1))) (q (q (w 0x11c65ae8399049a 0x174224fcc770991 0x33fa250ca450e7e 0x1d60ae815900ea) (w 0x1df4201826b0f49 0x9c4388d0709aa 0x5fc4c68832899b 0xf2464a8c6c82ff)) (q (w 0xf2630d82070af6 0x13561038b711095 0xd442a181671455 0x6643de814d0b32) (w 0x220432d84d50f82 0x2cf45b2861b0af6 0x135630d8207066a 0x1a2443c856d0e81))))) (q (q (q (q (w 0x12fc34044eb804e 0x13f654a88b089db 0x212c04b837f10e9 0x96c12e86c50556) (w 0x15b447288ef04b2 0xd7431e854f10f2 0x21bc3f083130c2a 0x220424987bd0916)) (q (w 0xbfc1da887d0922 0x20cc0bb80270ff6 0x15b43d9409781aa 0x21f42108cd910f2) (w 0x9c3fd82ff076a 0x21e21bfc0d51066 0x23945cd856d0e5a 0xdfc12c827904ee))) (q (q (w 0x220404b88231096 0xed443e848b0922 0x5dc01387fb05fe 0x342204bc0d51066) (w 0x150c50f82cf0696 0x97400488751102 0x2394477847d04b2 0x21f443787e10e22)) (q (w 0x9c3fd82ff076a 0x212c06a883302ee 0x2d943cf8859012e 0x15b448c8878812f) (w 0x21f44258421012e 0x1fec01382ff076a 0x20cc3cf817701aa 0x1894440409796ca)))) (q (q (q (w 0x30dc46985430b9a 0xdd417c8515142e 0x1c0c369890103b2 0x5dc06a84c70e16) (w 0x2b621a5cb651066 0x1244440872d01de 0x2164438834b0916 0xeb45558b9a81df)) (q (w 0x15b438788810a2a 0x3bc26d887913ae 0x20cc0bb87fb004e 0x242a077c42110b2) (w 0xcfc10b8823137e 0x102436f86730697 0xc04246848f0d5e 0x194445382f90606))) (q (q (w 0x15ac1da89e50e22 0x20ec3f080ef10fa 0x3543fd802710de 0x21645b2883302ee) (w 0x1da41a5809081df 0xbe418086af0d96 0xed44f286510fd6 0x20ec3f0856b04c2)) (q (w 0x3543fd802710de 0x11fc23e883302ee 0xc141d68b9a8697 0x15cc21084131866) (w 0x1e7c077834b10fa 0x25e04b880f16ca 0x85c41189bf0481 0x222c41987fb067e)))))))) (q (q (q (q (q (q (w 0x1abc41987fb04b6 0x3be01380d50ca2 0xdfe12e8303020d 0x203a04bc0971095) (w 0x2d9447288a70696 0x354013856b081a 0x1df412f879f02ee 0xd2e3fd8833012e)) (q (w 0xeb427fc74b1865 0x25c201850581fa 0x2202292c34b10fa 0x25a44a845299566) (w 0x24294870b0da6 0x5dc06a87fb0a4a 0x25c3be88330f3e 0x21f204bc34b10fa))) (q (q (w 0x2e4411434b8a0a 0x13045248b671102 0x1fec01388591096 0x1e7c04b886502da) (w 0x76444545059066 0x130434480270472 0xcac3be884b083e 0x13ac3f0883b10de)) (q (w 0x20cc3cf816d01aa 0x1fec28288790ada 0x1ef20ecc09710ca 0x38c458811b0706) (w 0x1e403d866d0cce 0xdb4407801b01de 0x21c417c82ff0602 0x1df4013868906fe)))) (q (q (q (w 0x1f8441d886f0656 0x1e7c0b680d509d6 0x141443c856d1066 0x219442584c10ff6) (w 0x2a0a077c1d9012e 0x19643de893306a2 0xed443e85730706 0x212c26081d901de)) (q (w 0x13ac2b6832b0efa 0x5b4282868910f2 0x1f843cf809710ca 0x9c438886f1076) (w 0x25e41980d50ff6 0x21c41fa8d210d3d 0x222c1aa80971066 0x20cc3fd886f0fc2))) (q (q (w 0x13b406a80270e82 0x1df40c0834681df 0x3bc130825f10fa 0x12fc04b88330ff6) (w 0x15b4081887881df 0x1fec2b5887d1096 0x2d94077410390e2 0xb4405e40ef8206)) (q (w 0x21e44cf89b703a2 0x208c21387fb10de 0x9c41980ef0c0e 0x102411240bd81aa) (w 0x199c39289030a9a 0x122424680bf0daa 0x15e41fe83b71416 0x109c09680bd0a46))))) (q (q (q (q (w 0x25c0188823067e 0x19444a187630df6 0x1fac3b488930d7e 0xed44f282b110ca) (w 0x212c03d807900e6 0x20ec01387410036 0x1f84077860704c2 0x15ac41980d510de)) (q (w 0x7440fc40bd8ff6 0x1222081c6a9033a 0x19bc05fc8b1017e 0xff41db8103162a) (w 0x1d8c37d85230af2 0x13f2081c6510d5e 0x181c06a8027024e 0x46e42c80ef1066))) (q (q (w 0x9042c78527090d 0x7440ed84930242 0x40c43c819d06a6 0x1bec04b803110ca) (w 0x194435789430ec6 0x1cc1da89e50562 0x6c425807b00f2 0x98441d80270e82)) (q (w 0x21bc3f080ef0c0e 0x1fec2b5883301aa 0x2f605e83130d8e 0x2cc01980d704f9) (w 0x11341c78035022e 0x337c36f806d00c2 0x163c0bd84090a22 0xd3410e87bd044a)))) (q (q (q (w 0x21c4437883b0426 0x250c4f28583012e 0x15ac3f587690ca2 0xed417c886504c2) (w 0x3bc30380270ff6 0x294a019c0d51066 0x7e41d1809108aa 0x19f413f84910e4e)) (q (w 0xcc0ce80bd03a2 0x1944357876311c2 0x1da436588931202 0x279415888650fd6) (w 0x1e43388859076a 0x46c36a86a900f6 0x1d0400d80731096 0x98441d802716ca))) (q (q (w 0x35443780ef0c0e 0x1f843fd856b1066 0x11341d389028067 0x100c20a8323114e) (w 0x212c08d86670066 0x1da400d807900f6 0x9845b287eb0e82 0x21bc41d87e10ad6)) (q (w 0x3543fd802710e2 0x20cc077860710ca 0x1bec09380be8067 0xc449240358ec6) (w 0x21f42108573012e 0x23ba030c0ef0066 0x27417c812f0676 0x5ec06b810f013e)))))) (q (q (q (q (w 0x22fc59f88230f7a 0x1d8c34a8865012e 0x38404080850d92 0x181c03080730a56) (w 0x9c06a883301de 0x297a030c84b10b2 0x108467a86c901e2 0x15b443c884b1b4a)) (q (w 0x25c07780310ff6 0x182019c03310fa 0xd9a019c03316ca 0x1f8434488790ada) (w 0x1fec013886f1076 0x20cc077860701aa 0xd2a030c0330efa 0x1df45b283670ad6))) (q (q (w 0x20cc07786070066 0x20ec437802701aa 0x52036c7fb0fc2 0x2c341a780bb0256) (w 0xdcc0ae815b0132 0x22bc341890112a2 0x132438587030da6 0x5603b825f0922)) (q (w 0xcec1ae8d7f1119 0x1ef400a888106d2 0x1b420184190d1a 0xd9c2b5887d1096) (w 0x1dc0308b6510b2 0x20ec3f080330efa 0x1fec013887110de 0x3bc303886501aa)))) (w 0x339066 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3874194599633979097127),(1,163421989087055435124835434502),(4,2072817),(6,1026919682631073931),(7,1026919682631073939),(8,702641815480746012),(10,11693407061296543884560167084974036297842730205201),(13,589390329386310641731746420243551037423630),(14,15101190345),(16,1917051),(17,62871485144761566481203340),(19,16241320050),(23,16309264590),(24,123160269013145),(25,16241770610),(26,316949526648482643951214657555),(27,104581344662072012630089754),(28,1288131758478589966),(29,16174686377),(34,427414925729817454208058675220165660360744),(35,552183524100896290676201898118),(36,20273120544811447144722045441954693166),(39,102816619585687),(44,133605562474679),(47,9298163418683137220747),(49,53199119357152700186869899),(50,133055068438674),(51,1990879),(52,124256559382697),(53,6789108968389117878408),(55,544750443661985150461935739019),(56,5111761499046524724092959772114960),(58,963203791195364248659031146513),(62,100617059385486),(73,72846193346994698733559947),(74,71938724025357503626002578),(79,6789090952341408063631),(81,61149599567608198992587028488948351024),(83,66498631664601462463430801),(84,139103321858221),(85,139104530170029),(86,594274089530533616215502471304),(87,554660008236503444125805297800),(88,132506923548859),(90,8929251076100421558429),(91,67404551261561588951695506),(92,37783285704421861342175264),(96,10470228001),(98,2596457951153457568666987843158048),(106,129),(108,6789217058629136621704),(110,316949526648469115558536011802),(111,1008892086827352125),(118,163424406938721689829441093638),(126,16174940336),(127,75566756128543769179316397),(131,316949526648482629656355668000),(132,138552290320477),(133,11806492703664504242205),(134,1135009371148263485),(136,1482931),(138,710615365872289090911743508506),(142,16174678097),(145,3394610782212584636438),(153,76473192166759772177424527),(154,66497856892333821558685842),(155,1026944424327389391),(156,113259563843727),(158,1427413770109361549529694571142111341777780765),(159,102266997989527),(160,38689980154715519794282510),(161,842269349062525062),(162,53174191023113530272792372098038693920),(163,896344759624742151616247644202),(164,1288065230710161425),(166,1135040157474242653),(167,1523835),(169,623988277582909994478114914452),(171,131955220160559),(172,157232310468630),(173,157232310468622),(174,157232310435854),(175,100065759412247),(177,1135020366264541245),(178,10470162465),(181,79169132437529),(183,1139534413333717165),(185,15033565217),(191,73148313846684093688717361),(199,747946132074413630464809678271474394627033466932473970694),(201,9335142475223409205418),(202,94018043199622),(203,856730677112726922723496443930),(204,124804368777350),(205,111234457636801837042999341),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(210,131953543487632),(211,594283158614007541535029379211),(215,23757471843),(217,1427417853497764600781885775894221886650138658),(218,1135040162104877170),(219,1324083581899038726),(220,132505111224489),(224,1126033513277833397),(229,5132068672590077647827869586014388),(230,102816686727334),(233,1085492868683497656),(241,109962371203209),(244,1026922431410167961),(251,10994736874783114616842),(254,1826939),(256,309519165923757781723698692113),(261,96723363809160654326456352),(262,5071199159951610423009367264174260),(263,8559852250736550699040),(264,130857052029063),(268,940906974040069923420790227036),(269,8929061901823307538601),(272,133604555808915),(273,8412728729588337336459),(274,911162558709727166455712587823),(278,1089984920418369675),(279,8412728729037910433992),(280,9335115478917298135212),(281,111225787599531549674766416),(283,71116294224999283458244494836470333455),(286,121509860958351),(287,14966800442),(293,139104530219218),(306,12282380441),(317,316948317611982564876964044814),(320,1425454),(323,72846193346994698733568198),(324,1288131758478589974),(327,13356171431),(328,12483526683),(332,1080992565912526906),(333,619041959436878878098658246794),(335,113260167143483),(337,100065222246433),(338,1071978771065200838),(339,1089987120515678387),(340,1089973376486105234),(342,16174915760),(343,6752310067930112245898),(345,2373324208112046637570628149190690),(346,4237315833064344087779009381475393138711920706),(347,8892389092256384262289),(350,16980533468),(354,130304208887976),(359,309521886412797394347226832988),(367,133606434980006),(373,5756032738067560767504),(376,9335137998015014084814),(387,16241319991),(392,128102769434758),(397,1058467972115718278),(401,316949526648496161897325133871),(402,123709286916241),(405,71947061692664873258269826139258355729),(411,927844338112880774),(432,76473782548160513968545949),(433,8597025012095827361942),(435,174244844984052923525430229092263671365649),(439,37782289463144991978422294),(443,32039338462675541940060166),(444,34712091304463106807660369394347935324742397526082),(445,4125806662055278611473432932578596793771950114),(447,2596450522304369702139917360168985),(448,33247231138525652799635470),(449,1026944424998051985),(451,8781650092566124880007),(453,8670992132375961755799),(454,279805884528870633537433624608),(456,138548666654744),(457,1080966727188471920),(458,1499259),(459,174245343525700792254750187166059094040608),(462,999913480378237063),(466,3874181078388394262562),(468,16309428400),(469,133606837854381),(470,16174940333),(472,128103306305670),(473,15790989456575076114539),(474,316949526648496140455237771296),(477,20771479611373918284407259527203119136),(478,1486246156249423882),(479,9224457533572756660429),(481,76171550773456201677545533),(483,10552465437453115981838),(484,9298240006267967332527),(486,2535603291982294453977864919719968),(489,1441187618913386528),(492,5132068671683272472034868557332618),(493,9335110969817562456221),(495,1080984870673580113),(496,71939498793112199188775054),(498,1085492866602860712),(500,8892348579103473320113),(503,1008906376451637281),(504,8781650094765148536974),(505,133606636495056),(506,1139536065151049873),(508,936862535504150670),(509,133606300885178),(515,133606837510325),(517,1139540462862303419),(519,124259780731049),(521,132507124760745),(522,1026937277300465809),(523,133606435258534),(525,8412670174545636294795),(529,1085492869623087313),(531,38689980154715519794282518),(532,309519770017737200168606105614),(536,15570755737),(537,8781650092016235233422),(539,1008923428546789520),(540,9039909001650465210507),(545,1058449279075868826),(547,6490995067489196742456742148243488),(551,13023950805777125097546),(552,14899339399),(555,38689869474234035106930714),(557,1094505565227909262),(561,316949526648482644502111731738),(562,465519862336850895076083253388),(565,9224466536922646937800),(566,124258102993071),(568,70730499375690051912818826),(576,13893034119),(577,12765696388745191374922),(578,12765696388745191374874),(579,12765696388745191309338),(580,12765696388194831515674),(587,1085496717980688557),(591,2596428235151942702913182966865952),(592,95792390646165790657790974672800604575513374257192994),(593,1139536065151606984),(594,13288988841),(596,134152700878999),(597,1139533315029967005),(599,124259780575383),(600,596758131555631349330882166954),(601,411079378153817808309071771250501725012002),(602,309519165923766780676683456544),(603,940872213031940002235445379123),(604,37783285817036593588559932),(605,38689205310393581574504470),(606,623997346519066714166891987078),(611,12987084341976316444704),(612,12987084341976316379168),(613,911230258777000025374033780768),(614,40213710964348267049519630705186660417),(618,343044839770106803338628449090957212131376),(619,1085498363825430670),(621,16242262243),(622,130307833077937),(624,123709890822301),(631,1414199006430904349),(634,30409640196681291548138848826433994778),(639,1085464828653699216),(645,15168036999),(649,197919140020264),(651,8191286724913870004363),(661,38690127764707350038102030),(665,11806479192865622130720),(668,1126034059812053162),(670,2398346971950310670350),(675,132503433552038),(676,16242172018),(688,1080994218401956012),(689,1126034609567867050),(715,30575955900960059980957771641211060250),(716,75566793022032467763355787),(721,11806425149670160719904),(722,8892393620597372199057),(725,71939277558301698171461777),(727,316949526648509678745534873682),(729,316949526648509678745534742578),(734,122057603276935),(735,4722659249834464329753),(752,9335178533160976089269),(754,9335156008563756302517),(755,96768768483463),(757,16241574002),(760,1094502268035072179),(762,68916999808162835058630795),(766,138554706968699),(774,138554170097787),(790,15034073121),(793,12987016787981905428497),(802,1094500068877803727),(806,1324083581899038743),(807,139104463118558),(808,1909596618937516142),(817,4868288370328578165624912596033568),(818,127558516924462),(819,14351864145614343323654),(822,14315123789751604543522),(823,14942159955973048975366),(824,15089733908562725388294),(825,15089887040847405711394),(826,2547999),(827,309519165923712737481087778833),(828,316949526648482647250957893664),(829,3547451),(830,12987070831177367224352),(831,127558516859049),(832,133055806062625),(833,3547409),(834,16913350779),(835,2596450522304369846279297107755034),(836,16242262139),(837,1032517559593413686697973481531),(838,4722803382066648162318),(840,819754099772031030),(842,3514655),(843,33247231138523453776379918),(846,30226429389155004641198104),(848,8228090126223656927371),(849,10884029392041627942946),(851,596724882368858703393970421792),(854,1080992567254818925),(855,3481903),(856,3547439),(857,38688024556625685391785998),(858,309519768837001462063827255318),(859,3121473),(861,3547447),(862,3383611),(863,3416379),(865,113258086768699),(866,2515266397298923014271456770277404),(868,1089951383434608754),(873,3547457),(874,14942159963120948363279),(875,15237587130515297517627),(876,215512265932854),(879,15052993570294320398402),(881,3318091),(882,7600909841513789587484),(883,810742502202245148),(884,133048557854747),(885,1053955566462165035),(886,1089994815620391026),(887,9224444022772263690413),(888,139104395591853),(889,16375947417),(890,3383643),(891,10588980587497104424986),(893,3514715),(899,3023201),(900,3219811),(902,15101214870),(903,37783285790007848596078624),(904,316949526648482647250957959200),(906,72544182901655031775617067),(908,4612217506962676211772),(909,3383659),(911,3481963),(913,113260167176225),(915,37783285790007848596013088),(918,1139543212648267957),(919,309517654397557380915957006361),(920,1071953480082743435),(922,228706606825582),(923,3449203),(926,132506252337328),(928,1945625415956480110),(929,1013431975909368011),(930,16980050101),(931,15168037033),(932,1026919683100868776),(935,75566497648920365718945964),(938,1288061931168702486),(942,34154552733070276633559054),(943,1891582220428034158),(944,9224425995178608017555),(946,2596450522304369702144865565147153),(948,124523528879916753845878816),(949,279807698175818435469169262624),(956,138004884054185),(957,1080959577744744497),(962,684627416971264024),(978,4612217505313005895728),(979,1384601),(984,3357676757270472687630),(985,316948317427429538156305973273),(987,138554707345629),(993,100617260753046),(995,837749804301860922),(997,80273610948672),(999,113259496685702),(1001,80273610948698),(1003,1008886590141939808),(1004,1004403334030155945),(1007,2596428236965737206653307278721056),(1009,1126033512673812693),(1011,1134987379708313724),(1012,626473226597619456474856653000),(1013,1860057023036440686),(1015,792352656434416219274722344992),(1017,15772401851),(1020,114852675792889671047413817),(1022,9335178530960275210428),(1078,16980041909),(1089,131951059410991),(1090,3383583),(1091,2629919),(1092,16309428405),(1093,316949526648482629656624103456),(1095,783720353071489158),(1096,8191286726563405881489),(1097,1873567821918552174),(1098,1008908577555570715),(1100,3383599),(1102,1585320401054597185),(1104,1099010815196528809),(1106,316949526537802161915496316954),(1107,316949526648482647250689458208),(1108,71117409826871169369181331625529835546),(1110,71939720343210412343918790),(1111,3547423),(1112,38690127764707350038134806),(1113,1058448728514674830),(1114,11806425149669892284448),(1115,2482463),(1116,70730351734178520023285898),(1118,1288079525166710798),(1121,72842392754699580916326432),(1124,33247231138525652799668238),(1125,1288082823433101326),(1127,1139548161054187691),(1128,2629947),(1129,1139543212648366288),(1130,127558516924591),(1131,132506319249583),(1132,37783285789990254262222880),(1133,940910601039015841512616067132),(1135,139104396083425),(1136,3514721),(1137,2892097),(1138,302093036956031999753815719961),(1139,11806740428032691372064),(1140,16912957563),(1142,9335151509361906786461),(1143,316949526648482629656624168992),(1145,114912791191690),(1146,1139536065151492256),(1147,71939720181062681064751242),(1148,1071957328440713386),(1149,9298244509317838848174),(1150,11585361489697134043162),(1152,3416445),(1153,14315123807345938333762),(1154,3732416491815269635043421132816416),(1155,5071191717198030884435351511081094),(1157,11142342363015744405542),(1161,15033663521),(1163,8781708627814328426662),(1164,15772287183),(1165,139104530219186),(1166,133606502391978),(1167,2596420795723314992150918394544142),(1169,3416411),(1171,16980533480),(1174,134155654119634),(1178,16779165903),(1180,8781492448984833335435),(1181,316949526648482626907777941530),(1182,9334975834338937225364),(1183,122060086370451),(1185,3481969),(1186,131957100232815),(1187,76473450412170704099451025),(1188,1053965469784858720),(1189,138553498763357),(1190,1080987070167130256),(1191,137455128527023),(1193,294649376460740778028737757198),(1194,37783285803524145505853482),(1195,76171219038350535755694252),(1196,1126002723596443802),(1197,37783285803501053144326176),(1199,138554707345620),(1201,1126002723126460477),(1202,122060086124691),(1203,2596450506284257890817661898850330),(1204,1974329),(1205,1071971074416189575),(1206,9224444022773874122891),(1209,1071952929722843179),(1210,1071960626908471438),(1211,11585073225236054728730),(1212,1139548159443697773),(1214,16174735529),(1215,14020088508102268911676),(1216,63171096878246987561123862),(1217,14094557334),(1218,13577366650333239574576),(1219,13893189774),(1220,702630265642000443),(1221,3394610777814538125326),(1224,851282596235452572),(1226,5111766455643344563960135212974224),(1227,860217),(1228,1071952929722081295),(1229,12349481129),(1230,1085491219147604166),(1232,130845172359183),(1233,1094477526070542490),(1234,4722659249833927426065),(1235,4722659247634904170513),(1236,4353724365611158675470),(1237,1080987069696835665),(1239,10552465453949347291168),(1240,8670974130622171545768),(1241,8781699642605306241194),(1242,10552375358860546015254),(1243,11585037213481465954351),(1244,130855911104678),(1245,1288142755608133654),(1246,7018179236681074962464446951866442),(1248,139104395854029),(1249,1288079525166710806),(1250,12282290222),(1253,12765709902292852490266),(1254,8781650092566124912779),(1255,100616925012106),(1260,133605562441875),(1261,8781474434036232544391),(1263,544757697290793403921059741836),(1265,76171219038350535755956427),(1266,36876591438790081330405408),(1268,1071953479747092526),(1269,132506923172013),(1270,14899888263),(1272,113813010653318),(1274,130307229204685),(1275,932341891634380939),(1276,8228072111824878878862),(1277,15973761193),(1279,133606636609758),(1280,16309379294),(1281,16779141327),(1282,1999089),(1284,1026919682966642856),(1285,1558296054712582203),(1286,15101296848),(1289,75566645439072129009696972),(1290,1720527),(1292,96718234826095207838384153),(1296,16309428437),(1297,15033630753),(1298,2535581008154634621428875781341216),(1299,1139538814132035805),(1300,134704335896755),(1304,13892665478),(1305,9298244509317973385424),(1306,1085491767225467048),(1311,13892706442),(1312,1139536064882999453),(1313,8781442908838840983698),(1315,15101296800),(1317,132505111232681),(1319,8781492448434943303819),(1320,71939757236698009402744971),(1321,940873120095352198418110701660),(1322,131953878499355),(1323,73148424621736776397291639),(1324,1507445),(1325,133055806865606),(1326,16175087817),(1327,1695894),(1328,15973761225),(1330,1548469),(1331,15101198496),(1333,1558296054712647739),(1335,1089956879381831773),(1336,1288061931168702478),(1337,130857051955366),(1338,14899396743),(1339,1089975025887764626),(1340,75566792792319196128297106),(1341,294649376423847289880915927054),(1342,1900601),(1343,9224218816400803995787),(1347,138554707419347),(1348,133055806841033),(1349,16242163913),(1350,14898847767),(1352,8929061901822569136274),(1353,1998905),(1354,1695767),(1355,111229772163807114817044528),(1356,702640713217318928),(1357,139104530317534),(1358,14899667079),(1360,1135040163179430109),(1363,14899667097),(1364,11806479192865622065184),(1365,139103791669429),(1366,139102986395829),(1367,4908660074516899457444722942099478),(1368,75566792796825545340256426),(1370,131957100494959),(1371,842273746773524627),(1372,66496823744058005491163275),(1374,13288783955),(1375,16308953269),(1377,130857051480199),(1379,1139539913106366621),(1381,123314123386405014953541657),(1382,1499305),(1383,139104999932085),(1385,116009685147786),(1386,123615100178949695544049670),(1387,137454725873839),(1389,16980467934),(1390,3394610777814538043406),(1393,127555564011672),(1394,1126032410544562349),(1396,8855491099955487432747),(1400,10552672619530864033806),(1401,15571108047),(1402,1090003616076103794),(1403,16175087823),(1404,16980517077),(1405,1085491769305907352),(1406,133057082114255),(1408,12282405030),(1409,1071980967940710535),(1411,1058448728716075162),(1413,133606435012778),(1415,117269494144196338226946082),(1416,114363102257291),(1418,14942272563556993163270),(1421,96718788228419618550841369),(1422,122105197422654854925770786),(1425,4766930814040091064588401508540555),(1428,1139544862318485724),(1430,824241754735722560),(1431,6125881982250684735394070776823822),(1432,6899911046515867697290),(1435,1139548159443607725),(1437,96768768688297),(1440,11806767457876792705056),(1441,9335147001362890719400),(1442,1103514961828012178),(1443,122059079606410),(1445,1135011021960126620),(1446,98416425255046),(1448,75566792792319196463841419),(1449,101167352111254),(1450,8781438389294415822982),(1452,8781668101465398689926),(1453,67707557569739948162424879),(1454,15168299174),(1455,1017927327454445702),(1458,1982587),(1459,129207516127419),(1460,1071980969417171119),(1462,11437499272096421175334),(1464,113811198918791),(1465,130857454657702),(1466,1139540460647653546),(1467,16175087782),(1469,68917073752787659460444317),(1470,1130528314731618442),(1471,139100704661673),(1472,589328374445270574476238848157),(1474,950361788171845811),(1476,113259361722383),(1478,113260167127067),(1485,1089970077414260850),(1487,71939498793112749145948328),(1488,56826413423925238221193362),(1489,132502896591017),(1491,1360506088666468041019124354118458729010823182),(1492,98967590600768),(1493,1085464278964977830),(1494,1058448728514699406),(1497,1126002723596443818),(1498,16980467919),(1500,1139539913509036205),(1501,1080977166776803345),(1502,8781708627814932406441),(1503,72846562326920966499369136),(1504,1008908581582118970),(1505,1139543212648366256),(1506,100617260753031),(1507,8670987641421523443850),(1508,129208187142310),(1509,139104530301116),(1510,56826413423925238221193367),(1511,1058448728514699409),(1515,1026944424327389329),(1516,1071953480082710663),(1519,111225898279992691584794671),(1520,1067475718978773158),(1521,71939720181063231424790694),(1523,16175169712),(1524,16174784685),(1526,111225787599529898595065903),(1531,16980517033),(1532,1139540463667871925),(1533,1085492868750647441),(1534,128656685785135),(1540,235303676592238),(1544,842273747377438859),(1545,134706416476306),(1546,1071953480082833547),(1547,8929061902373466046630),(1548,123709958094929),(1550,139103993315503),(1552,1071984816164249742),(1555,16779034799),(1556,139104194642107),(1557,13892763783),(1560,101167351849095),(1561,1974456),(1562,8929061902373466046639),(1563,16376537272),(1564,101167352135855),(1565,601694174053664785228046057536),(1567,72543851211627149206864016),(1570,127555631227030),(1573,71938687118358557056229520),(1574,8892389086209204658342),(1577,927826745054322822),(1579,72846562340433964538658987),(1582,76472970648196653763477643),(1583,124806650757288),(1584,8412557571359201657000),(1585,1026919682631073959),(1587,1135041812513841332),(1589,16779059375),(1590,1058449279075877039),(1592,123615100178949695544115210),(1596,619038935314314707081465405594),(1597,1126029664986939562),(1600,102816686727315),(1604,16980287672),(1610,623997346519066714172261015722),(1613,11437499272096421175318),(1614,132506117669015),(1615,75566239389998634444882090),(1616,124806986391724),(1617,1103514964512522375),(1618,1139513522210095258),(1620,810742502202212376),(1622,1026919682631098536),(1623,1826906),(1624,113261778665640),(1625,10469466139),(1627,1826880),(1629,1085491767225417775),(1630,128655343706227),(1631,1008905284121591904),(1634,32342123247851515010088977),(1635,122607627501736),(1636,27587070081730625902063692719007721929571882385414),(1638,11806492703664571342873),(1639,94018513068170),(1640,101716973510795),(1646,229),(1648,113262114209945),(1653,1135039063197859949),(1654,6863017558368784269427),(1655,1558357077675171899),(1656,66497856761726133561598091),(1660,1103507265045233832),(1661,106390084321065885076029457),(1665,76171219038350535755694251),(1666,123708950970513),(1667,8412728729584243286161),(1673,37782510941179011878092822),(1674,66498483964537087903039633),(1677,8412728729588270268623),(1678,828762946549137542),(1679,16174620825),(1682,11843327642267988451354),(1684,138550948364315),(1689,12802589859298276687898),(1690,124806851911818),(1691,101167352119471),(1695,8929061902373466005673),(1696,1013431976714248337),(1701,1067475719784079514),(1703,1089973374606598168),(1707,16443654351),(1712,131948845293658),(1713,131955220668523),(1714,1080977169931051089),(1715,9298244511517398925484),(1717,122407096840666035289022479),(1721,13825949723),(1723,16376045721),(1724,16980025497),(1730,16443416783),(1731,1071980968410489001),(1732,8670811988390934077609),(1734,131955220668463),(1735,842273747645841542),(1737,129207515963567),(1738,128108340068502),(1739,1134986277444886544),(1744,8929174493463661822102),(1747,8191286724913870004366),(1749,102816619479187),(1751,62871558931738411075223692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c458831705c5 0x14f2030c7410d76 0x3624419807304b2 0x29e419d8b23175a) (w 0x3844388443160e 0x186c01982050016 0x140428b884a80db 0x25b402d80531166)) (q (w 0xcc2bd861b00da 0x26044e6406d8d02 0x1ef42b3884b0926 0x46409888b110b2) (w 0x1a2406a8681004e 0x1f41f4887c810b 0x21e426d80330ad2 0x21f42018a968123))) (q (q (w 0x136c1f48b1115e6 0x2443f5872904b2 0xcc10289f70112 0x1b4344802701aa) (w 0x20cc5a0832e812f 0x1b2c04b82ef0133 0x96412b80910fd6 0x1a0401389f70112)) (q (w 0x1a24019820501aa 0x212c070806d010a 0x29da036c0330afe 0xcd45a680cb01f2) (w 0x159c45881190672 0x35407080270ca6 0x25e1b98832810b 0x9640158b4d0131)))) (q (q (q (w 0x464039825304ae 0x1fac458852b0d96 0x2660708033004e 0x216441984910d4d) (w 0xcbc30a833b1102 0x1b245a680c90672 0x212c2b48b7110fa 0x35401980850132)) (q (w 0x212a042c8790d12 0x21404ec4db08e2 0x21603680330d02 0xe1c284859b10f9) (w 0x21e426d884b0ad2 0xcc5ec802b005a 0xac01288b28167 0x2d340648b068177))) (q (q (w 0x1b404280bb0d92 0x364c019406d8066 0x22c4048884a810b 0x1cc432c8615036a) (w 0x1a240368865004e 0x14c0198205010a 0x2f607086810232 0x159c05fc0d51161)) (q (w 0x1a040138119017a 0x2f6042868901c2 0x212a065c57f0065 0x3be019820513ee) (w 0xa1417782e7101d 0x3e60d880e1004e 0xcbc19d888b1065 0x14ac039825701f2))))) (q (q (q (q (w 0x1d0435d80ef04b2 0xcc10280e1004e 0x22404840ef8196 0x814042884b13ee) (w 0x35407740918066 0x1a2434080bd0122 0x194c04c4091810a 0x278a04cc615036a)) (q (w 0x95c45c83fd09f6 0x150c0a6862a817b 0x96448085a11702 0x1cc0ae853d0d1e) (w 0x21f420e8833017a 0x264425856900d2 0x185419d8881036a 0x21c419c832f0ca6))) (q (q (w 0x219407086810066 0x21e426d868900da 0x1b240648b4d010a 0x21404e40998122) (w 0x24601980990122 0x24404285670165 0x185406586588133 0x1e7c0be80d8813b)) (q (w 0xbe40e6880f05fe 0x21f40be84cc8167 0x2e6c17f82730f3e 0x1ef40e680b3101e) (w 0x222c083835105f2 0x2f6412b825903f6 0x21943408033004e 0x21443c868900da)))) (q (q (q (w 0x244012801f0056 0x220441980d50132 0x7e019857f013a 0x212a036c61b1561) (w 0x1a54042c755152a 0x94c0f8831f0d82 0xd240b080330afe 0x1ef444085fd023e)) (q (w 0x236441940919046 0x1b2c44280848133 0x20cc12c834906e6 0x35444081610122) (w 0x25a042c8230f7a 0xd2406a816104b2 0x21f2048c8810f7a 0x1df40c3826b0e7a))) (q (q (w 0x20cc1b9884b010e 0x29c444286cb0122 0x584019808500e6 0x208c3de834901aa) (w 0x186c2b140859102 0x8bc50a4091840e 0x2ce2a48ada812f 0x22e205ec2b90f85)) (q (w 0x109a065cda700ba 0x15243408027152a 0x30a441140d981aa 0xcc425858101b2) (w 0x9c33c84911102 0x36606a85490d02 0x2162077cad51595 0x14cc41140d981b2)))))) (q (q (q (q (q (w 0x152434080330fde 0x40e28a8d0281f3 0x44c188839b1945 0xbcc40788e50f3e) (w 0x17cc2fb82bf058e 0x9bc139884b1736 0x41c17c803304ea 0x1b2c5548823003e)) (q (w 0x1a0401380d50fd6 0x13541e4410f8a92 0x1da415a854510f2 0xcc437883b10fa) (w 0x208c445833b0ea2 0x1fac36588811552 0x1524340802701aa 0x44e06c84c50746))) (q (q (w 0x16842e68543059d 0xbe4201810f0be6 0x1a0401380d5020e 0x15d406c84c50a92) (w 0x43e44081130066 0x2204087870f10b1 0x43e2a48681004e 0xcc17e8b31101d)) (q (w 0x44e2a4801f05f2 0xf8c42588910ef9 0x21f456d8561081a 0x2ab42058b9b0372) (w 0xcec20185490066 0x29fc08986c50426 0xcc43787e10276 0x222c158833b01b2)))) (q (q (q (w 0x1a0401380d5020e 0x43c30a83130c3e 0x1c442458a6f0a92 0x35401385490d02) (w 0x45e5a980328227 0x9c340842710b1 0xbe408b80e10a92 0x9c0898823020e)) (q (w 0x45e2a4868101aa 0x17dc58884fb11ed 0x212c2c083ff0166 0x45c4078ba700e6) (w 0xcc437883b0fc2 0x41c17c80d90806 0x9c0898823021e 0x2ce2a4868101aa))) (q (q (w 0xbe4019886d1869 0x354013810f020e 0x2162089c5490d02 0x16041fe83b71416) (w 0x203c5d380731096 0x20ec3f088230226 0x224c491803310de 0x1a0401380d50806)) (q (w 0x36405984c50a92 0x2cc04e810e8167 0x16042d5409d8a92 0xcc206884b0efa) (w 0x362059c4030a92 0x21e2087c259023a 0x7c41db852d15b6 0x1604043825307fa))))) (q (q (q (q (w 0x10342c5884b0efa 0x1524019810f10fa 0x9c06a86510e3e 0x27412c80d90806) (w 0x43e087809c8227 0x208a08bc1c5156d 0xf2440782fb0942 0x14b443c81c501f2)) (q (w 0x94c1db850103e2 0x160404383fd04aa 0x162c059884b0efa 0x2204087887d081a) (w 0x1f8404e82590226 0x1b2c2a4803310de 0x354328871f0fd6 0x20cc06c8403004e))) (q (q (w 0x2bf4425408796ca 0x21c43c856910fa 0x16f418d884a813b 0x274059c5490066) (w 0x212c2018918813b 0x3543408aae81b3 0x3642a48adb1102 0x208a06cc84b152a)) (q (w 0x3642a486e916ce 0x2da41f440d99096 0x212c2b4887d0732 0x27406c84db10f2) (w 0x152401980870ace 0x28141618c32810f 0x9cc1378b9b013b 0x77c5e440d98066)))) (q (q (q (w 0x2dc418d40f983d6 0xe640d280f91412 0x152401988711096 0x21c41c180f981b2) (w 0x43e04388650a92 0x43c04286ed01f1 0x26207cc08710ca 0x208c07c88790ad2)) (q (w 0x9642a48681004e 0x26644080d910fa 0x26406cc01f0bd5 0x137411840998a92) (w 0x2bcc09983ff0152 0x212c26d857f0732 0x21942a48099183a 0x194204cc033010e))) (q (q (w 0x17428b40f981aa 0x212c1cc8a3113ee 0x152460e84db1606 0x43e04c80330afe) (w 0x2a840438af510c9 0x2ca089c10f10e2 0x140412840b38132 0x46e23c83c9040e)) (q (w 0x4760198549184d 0x7c42c8121006d 0x2d43de83491046 0x1bec480897f023a) (w 0x21e42b483b31126 0x21c424580b30d12 0x21c4328549004e 0x21f408780d51102))))))) (q (q (q (q (q (q (w 0x36404240378226 0x21c432854909a6 0x21e2042c10f006e 0x21f42b4884b0636) (w 0x2642a485bd0226 0x5fc4c240b38066 0x152450684cd0806 0x19444a1808710ca)) (q (w 0x35444080270bfe 0xdc089887d021e 0x46a06cc0850166 0x7e2a48033003e) (w 0x208c46c817f09a5 0x9c06c8879003e 0x21c43285490d02 0x220404c80330afe))) (q (q (w 0xdc089887d021e 0x7e41980850166 0xd92013c227193d 0x9c198403397d2) (w 0x15fc0e282511872 0x15fc04a8826804f 0xde10381c5053a 0x3244ed896d0f95)) (q (w 0xdc3e18b07004e 0x9e2bf82070c36 0x1f43e58089104d 0xaba01bc7c301ee) (w 0x2f140e280370412 0x2c0c0f68c3a806f 0x15fc0e28d3704a2 0x2ea4115891c810b)))) (q (q (q (w 0xa5404281eb1412 0x714416841709be 0x151c0d34085806e 0xae45488c31169a) (w 0x71441687490526 0x9c04280370afe 0x34c4c1808e810f 0xaa409f80070016)) (q (w 0x21c0d4826d182e 0x86c01b81c500fa 0x2a42003c027010a 0x8245048293165a) (w 0x714416821b000e 0x1e0428037004e 0xae40ff83090e91 0xdc0038d3704a2))) (q (q (w 0x1fb42bf81c5105a 0x7145ae8826800f 0x9e3f6800709b6 0x22c04482210f95) (w 0xde41380270fda 0x7ac0f385f11871 0x87c01382831b0e 0x71401b825500fa)) (q (w 0x2ea2042c7ed0afe 0x87c0428273080e 0x71401b807d04aa 0xde01387ed0afe) (w 0x2ea414a83051871 0x9c3f6826d04e2 0xa841574085806e 0x94460a85e70f96))))) (q (q (q (q (w 0x15fc0138037010a 0x2dca013c7ed038a 0xe0c3b340378afa 0x21e1c28092810b) (w 0x1074045c3990549 0x30e2049c571097e 0x24c3c84099850a 0xaf451389268127)) (q (w 0xa0418d87908167 0x34e2b4856b0f36 0x3661c1811f0f01 0xdcc13587670b2e) (w 0x24c3ce84bf0f32 0x3062087c78d01aa 0xdb43c08593094e 0x24c3ce84bf0682))) (q (q (w 0x115a089c78d01aa 0x9ac3c4876701b2 0x14440898373021e 0x12fc3cc82f90bee) (w 0x1b2c3c680930f3a 0x36606a86d70e52 0x41c3c0826b0109 0x1e7425f87990216)) (q (w 0x3643c680d50126 0x21606a86d70d96 0x58406084a709a5 0x133c6ab863681b3) (w 0xe744c388f50a5e 0x1e4422886130a16 0x15ac069879b0502 0x1e6406c80850ad2)))) (q (q (q (w 0x7c049879d097e 0x1e4c1458048810b 0x142c21e878909b2 0x34c14089ed153a) (w 0x134a024c5690ad6 0x1e640b080c1016a 0x5c446c4113897e 0x43c3c4411b84d6)) (q (w 0x42c08f82f908ae 0x1d9c1c187810182 0x12436b86cb0236 0x1e6404287a10686) (w 0x354049879d097e 0x3b2024c01f0f1a 0xc7c00b8041051a 0x1d5453884ef010b))) (q (q (w 0x36144ca40ed823e 0x2894288895f0bde 0x1d9c268826b0806 0x3b43c08383016a) (w 0x239c36588850d7a 0x1e3c3c187a10686 0x24c3ce84bf0f32 0x17a43c4864b0f1a)) (q (w 0x3b600f80490226 0x23543c38cc50f25 0x9ac06a85930a22 0x43e3c680930f3a) (w 0xdd414082f91a6d 0x43c39986d30656 0x9ac201879b09b6 0x129c3b384d1158e)))))) (q (q (q (q (q (w 0x1e5c3c787830706 0x24c3ce84bf0f32 0x2a4089878d01aa 0x2a6566886d1952) (w 0x1d5453880850639 0x239c36588850d7a 0x2a43c08341023e 0x17a43c4811301da)) (q (w 0x1e3c3c180490c96 0x7c3c680930f3a 0x1d9a024c78b1a9e 0x58406081711a0e) (w 0x2163c684bf0f32 0x1e6c14084df0a15 0x2a62b4856b01a6 0x146c1c783e707e5))) (q (q (w 0x3b6245820f07f6 0x17bc2eb8d1b0f21 0x43e25f80490f32 0x28945eb826b0ecd) (w 0x100c087851107f6 0x2cc3d080ed09a2 0x2143c5878d0f32 0x24c3ce80490152)) (q (w 0x2ca054c57f097e 0x12602480ed8f32 0x297c07089c30f25 0x2aa436588850f22) (w 0x1e1c13080490f42 0x2143c5878d0152 0x14ca024c0930f3a 0x116a042c3430ff2)))) (q (q (q (w 0x88c2be8a3f003a 0x7625f8799005e 0x1e6454580970f21 0x158200ec01d097e) (w 0xd7431e89f50fe6 0x24c3cc8bd70306 0x7426984d10c2a 0x25e024816f097e)) (q (w 0x185404987990fd1 0xe241c28049003a 0x12fc02487f3012e 0x2a620f8790812f) (w 0x43e25f801d09a2 0x1fac1408c1d0d11 0x164439987290656 0x2ec615411384d6))) (q (q (w 0x34c3cd82810f22 0x25e2069c5690ad6 0x100c183811306ba 0x134c3c487670306) (w 0x25c08780d909a2 0x1e3c3c1861501da 0x743c680d50f2e 0x24c3ce804901a6)) (q (w 0x364c3cd4097897e 0x9ac1b387a50502 0x3663cb878f0f06 0x35406c80a90ecd) (w 0x1e7402480d30f1a 0x100c04b87a10126 0x74269816109a2 0x19143c840a9897e))))) (q (q (q (q (w 0x7425f84d10f32 0xbe40e281cc81b3 0x1b4c19583750502 0x3b613589850e66) (w 0x1f7c1308c110501 0x1e0449f83510f0a 0x1d9c1c18bd70142 0x1fcc3cd854501da)) (q (w 0x3641838789153a 0x134c20181610152 0x1e5c3c7878309a2 0x34c3c680d50f32) (w 0x12fc049879d0092 0x7404b83910f42 0x12fc5448434803b 0x15f4045404987ce))) (q (q (w 0x24e16f801e8117 0x25e246848f1205 0x6ca050c1750f29 0x7a054c56d03ea) (w 0x19c54d40d38d16 0x3b62d38aa081b3 0x7a087c619003d 0x13c467c40b38166)) (q (w 0x46e073801c8227 0x70208eca2908e9 0x15fc140412b89be 0x4c666e8b9e825f) (w 0x341425f802f1a81 0x22241f24133803e 0x1c8c413413f875a 0x20fc05c8814829b)))) (q (q (q (w 0x17fc4234175909a 0x195c47c417f909a 0x5c40b68766830f 0x4b41a1831c8367) (w 0xa2c17d8044836b 0x9bc626404583aa 0x4ae30b812a8373 0x7a0e0c5a70551)) (q (w 0x137c00f41d58c2e 0x76e2d384da83b3 0xdd20f5c5b7003d 0x169c22541ed81aa) (w 0x83e06a84c683f3 0x7a10ec611003d 0x111400f42218baa 0x8be224801e8447))) (q (q (w 0x1652118c0d50b21 0x3542c6423981aa 0x9fe06a862484fb 0x189a149c0d50b1d) (w 0x354264429581aa 0xa862d3861c853b 0xdc2154c5d7003d 0x3542c942cf81aa)) (q (w 0xbbe06a852a85bf 0x1662183c0d50d65 0x169c4af43118b4e 0xc7e2d38a5a862f) (w 0x1faa19cca21003d 0x3543a0434781aa 0xd2e06a875e8693 0x7a1a9c7e3003d)))))))) (q (q (q (q (q (q (q (w 0x169c54543559402 0xad606a82b486cb 0x7a1b3c5a71511 0x2afc00f436993b2) (w 0xdce06a8b1a86e3 0x229a1bac5a71521 0x169c5a8439181aa 0xe762d387b68737)) (q (w 0x16ba1d9c0d517bd 0x246c00f43e381aa 0xfce06a867887d3 0x7a1fdc0d50975) (w 0x27fc00f43fd9796 0x102e06a893a880f 0x241220cc0d51999 0x354445441f81aa))) (q (q (w 0x66e06a819a886b 0x8da222cb0b003d 0x3541bc423781aa 0x112606a868686f3) (w 0x269a225c0d51349 0x35448f444d81aa 0x11562d38a5688a3 0x115a238c0d50d19)) (q (w 0x169c69f445781aa 0x128606a8764891b 0x109a253c0d51151 0x169c6d0442781aa) (w 0x131606a85be8977 0x7a263c0d509e9 0x3540a2402f805e 0x118e06a8462828b)))) (q (q (q (w 0x2a1a264c5a70c9d 0x35400d44cd8b4e 0x133e4d1801e8037 0x2ac210dc5a70435) (w 0x35408344d18b4e 0x92e125801e820f 0x2d1226ac927003d 0x169c63344db8b4e)) (q (w 0x42e06a810a89bb 0x1eca26fc0d51149 0x105c00f44eb81aa 0x9ee06a827a882f) (w 0x7a09ec0d50279 0x169c032405980b2 0x13b606a859680cb 0x29e21d5c3ab003d))) (q (q (w 0x169c5b244ef8b4e 0x13d62d3868889e3 0x8b227ec0d50b65 0x169c609422d8b4e) (w 0x64e2d381928a0b 0x7a055c0ab003d 0x35447745099686 0x31606a80c48a4b)) (q (w 0x294a06ec0d501b9 0x3540a0452781aa 0x19e033801e8283 0xdfa051c0d50145) (w 0x35400a437f81aa 0xed606a83b4802b 0xe5a24fc0d5093d 0x11ac00f439781aa))))) (q (q (q (q (w 0x1b62d3806c88d7 0x7a191c0d50645 0xaf400f445b88b6 0xcae06a832a857b) (w 0xa9a112c0d50449 0xea400f42a78b4e 0x18606a80608753 0x259a01ac0d50069)) (q (w 0x169c05a452981aa 0x21606a8084816b 0x2a2024c5a70091 0x36400f40a981aa) (w 0x36609f801e81ab 0xf4a00fc12b003d 0x19b419f8319042a 0x1b4c17e82fb059a))) (q (q (w 0x26dc417412b8cf6 0x47209fc8291026 0xc2c2f9826501ea 0x30fc0fc411d8caa) (w 0x99617f8524842b 0x179218cc4030539 0x6b431e863b0ab2 0x2ddc1248102835b)) (q (w 0x15b414041038ca6 0x14b66b088548a57 0x8c611883a50525 0x2ea465f81770141) (w 0x37614580dc8143 0x20020bbc4bf1a81 0x20020b3c7a902ce 0x341c1f743a587de)))) (q (q (q (w 0x59c0b088091002 0x12fc1d241678546 0x88c09b416782ce 0x15f42608473054a) (w 0xe9645783488547 0xa521f7cb7b148d 0xc1a260c6cd1202 0x188c1f9453585f2)) (q (w 0x124c3d7453b8c42 0x10b42d24549907e 0x29044a3442d8a3e 0x6ae2ad81ab085a) (w 0x68c5f3826f1469 0xb8c32682e08347 0x1f5c0b48010885b 0x147e3388aca8023))) (q (q (w 0xf822a5c2f90a65 0xb0c1f243e19842 0x9cc1378c33140a 0x4344c488348a9b) (w 0x25fc48087348aa3 0xbe427645558ad2 0x157647181ec89db 0xa8e66e83990545)) (q (w 0x8b22afc4c30115 0x113c14e44a98952 0x21c20d8286889f 0x1352043ccdd0986) (w 0x10541fc43af875e 0x12044f8441b8102 0x273c14182508ac3 0x2245698195033e)))))) (q (q (q (q (q (w 0x159624080cd0b02 0x15b601b851105bd 0x1a4c0d88ae91286 0x25140ae86970702) (w 0x22c2228a230806 0x3d407080590546 0x220c240888f00e6 0xa1c2b085650502)) (q (w 0x130c18f8cdd0986 0x43430d83c2850f 0x11c44a442a39652 0xe0629588550f72) (w 0xa7441582a30a79 0x52c1c08b291296 0x221438081890876 0xc1a151c40302ba))) (q (q (w 0x267441883c39526 0x159c2b583f70546 0xa0407a84c301c2 0xf0e07083c28547) (w 0x26741e1856d1061 0x6c40ae86931286 0x12c15182810d2e 0x130c28b805300aa)) (q (w 0xe24230845f08ba 0x3840398561070a 0x11c43d64055850e 0x74a151c8291056) (w 0x52c151830705f2 0x100c02a81890876 0x1174029804b01ea 0xa1c1c2838908c2)))) (q (q (q (w 0x337403980e10ac2 0x59202ac4c30116 0xa720e9c1610296 0xa8c5ad825f1532) (w 0xfdc0c484030296 0x220c3808573133a 0x74c0ae8055110a 0x145c029804b0502)) (q (w 0x158407a84c301c2 0xa1c22e846100e6 0x14e12c83068097 0x159468e8bab05f2) (w 0x6543e5808d0366 0x384039804b15a6 0x158407a8481019a 0x4b437b404b930e))) (q (q (w 0x1dd43b789b500ab 0x6cc0b5801c8297 0x1414254416b82e6 0x1dc3d8881300b2) (w 0xedc21e87711052 0x3d4261816b1462 0x74e0258481019a 0x8b611689b908b5)) (q (w 0x21540c489bd0701 0x1a5c4a2841d0a56 0x112c347833b1246 0x100c0a4825f00ee) (w 0x19402c4077846a 0x6c403b82ed0296 0xf1402881d3045a 0xedc1ca843d1462))))) (q (q (q (q (w 0x12c2be83ff02d6 0x384066848101ea 0x1544e140778986 0x2d5402e807c80ab) (w 0x12c2be80770502 0x94202ec0cd0902 0x23468e82f900a6 0x15c56981950f96)) (q (w 0x15f40b5805d00e6 0x3d424080cd01c2 0x117c254404b8096 0x130c1ff84150446) (w 0x15f466e804b0102 0x2062025c4811462 0x106a02ec84f00aa 0x5ec55c407799ba))) (q (q (w 0x12e237804a811b 0x3d62a8810d1025 0x100420183b7089d 0xb6012802d070e) (w 0x130c18d81d916b1 0x11bc02580f30af2 0x1804248802c821b 0x205c03a89028293)) (q (w 0x126c41c87d110a2 0x365c34a8d290922 0x302405f839108a6 0x24a0a5c8e907e6) (w 0x33408680fb0056 0xfea049c46f0096 0x2062086c05d0522 0x2812091c29d0246)))) (q (q (q (w 0x2534045416b8a0a 0x334261831f02d6 0x28c20b5c46f0126 0x21cc28f41d381e6) (w 0x123c3d0883d0fca 0xd401f83910e4e 0xa042b582ef017e 0x204441285e90176)) (q (w 0x15e40a4802d10fe 0x4e07080550026 0xa041918b5b1055 0x218c02e85e90176) (w 0x13c40708013100e 0x14ec13e40138806 0xb61a383e30e52 0x15ac01ac2570501))) (q (q (w 0x213c42d85e9005a 0x1444009880510ae 0x2d745e484d90a6e 0x2b4c04984f1087a) (w 0x5ac4b584210806 0x3ec0128401076e 0x11bc066804b03a6 0x18da009c4c30af2)) (q (w 0x4c3098b5d0a5e 0x74c07d80250802 0x33428285790096 0x11bc049831f08ba) (w 0x2b72009cad30986 0xedc1ff87c700e6 0x12f42a084210162 0x34ca012c1990af2))))))) (q (q (q (q (q (q (w 0x4b41458a6b0676 0x9430d87c7026a 0x1f4c00887e70922 0x3840798ccf0fae) (w 0x58423084f1087a 0x5ac0098bb502ce 0x130c237831f08ba 0x288c066804b0126)) (q (w 0x130c0b58a510026 0xfc2008c57908de 0xa945698a3f1372 0x4e261857d08de) (w 0x9640280550ffd 0x14b2016c1db15ed 0x17a45e080bf00aa 0x961488025021a))) (q (q (w 0x293c0068cd10be5 0xac5af857d037a 0x244c012403f99ba 0xedc02d808d007e) (w 0xb44a680810802 0x3ec2be88ad0806 0x10f40708b470056 0x33428280210096)) (q (w 0x11841c4801103b6 0x130c237831f08ba 0x9600881db16ba 0x942be810f1269) (w 0xe3c1d784ac8057 0x130c2be82a507ce 0x145a016ccdd0446 0x26d42418281076e)))) (q (q (q (w 0x1c2c38088af0dea 0xd14336403f8246 0x25fc03a81d704ce 0x250c4808233130a) (w 0x1c143818d29115e 0xa741fd82bd0e16 0x213c3ba881710ae 0x20e43e8885110aa)) (q (w 0xa942018415007e 0x84261843d0afa 0x33743258223010e 0x216c1008d96807f) (w 0x15f415282bd082a 0x2154427881710ae 0xfc11180870986 0x44012802b005a))) (q (q (w 0x16e66e80e108de 0x98c19082d90ed9 0x1d632582df0e2a 0x203443b82d9136d) (w 0x6c401b851100ea 0x192c4c38073165e 0x1abc28b8281025a 0x1a4c1db86bf1286)) (q (w 0x130c4e180550d1e 0x124415e8824806f 0xedc03b40759032 0x16c03a8055006e) (w 0x88c0438021087a 0x94015802d007e 0x384025846f0022 0xdc201808a806f))))) (q (q (q (q (w 0xaf40a540378986 0x14b40968298807f 0x15414c403f807e 0x17401f80bf0a5a) (w 0x145c1f883b70742 0x10542be843d0112 0x8411180870806 0x26d201fccdd0986)) (q (w 0xfc1408945074a 0xb401b855f082a 0x4401080e10056 0x11bc0128223010e) (w 0x36bc1c7401199ba 0x20403b83c100a2 0x5840b98cdd082a 0x33400280fb0022))) (q (q (w 0x94111846f0096 0x4601282230026 0x4e1fc87430795 0x4c20883cb130d) (w 0x442378a3f0986 0x2d745be8a028027 0x15e451f84010866 0x11bc2618ad30026)) (q (w 0x1940828a468027 0x157c09b822308ba 0x4c00280fb0022 0x1666e80cd0096) (w 0x10344c2870719f5 0x1ffc68988108023 0x4e0b38807100a 0xe0a002c0051429)))) (q (q (q (w 0x3374106402599ba 0x33741c7402b877e 0xde66e84a2805b 0x28ca01fccdd0845) (w 0x3374007404b99ba 0x3666e800c801f 0x2902028ccdd01d9 0x33743a4405599ba)) (q (w 0x17666e8bbe80b7 0x31e2032ccdd18c1 0x3374656407599ba 0x20666e845480ef) (w 0x17d2043ccdd18b9 0x33740f4408999ba 0x23666e8bfa8117 0xfd2049ccdd1701))) (q (q (w 0x337450440bb99ba 0x3b666e8c62819b 0x341a07dccdd0a11 0x33740e5410d99ba) (w 0x4de66e846a8247 0x2ca0a4ccdd07c9 0x337405a40b399ba 0x36666e80d8816b)) (q (w 0xf820a5ccdd07dd 0x33742a6416799ba 0x15bc0ea802a82d7 0x43c0338c268057) (w 0x160028a5e82e7 0x149421a84590565 0x6662b487190aaa 0x72e2b18bb30bf1)))))) (q (q (q (q (q (w 0x74e16e82d1020d 0x19fa0ebc005106d 0x15c428c8b3b18ae 0x80610e8c6a83d3) (w 0x572106c339007d 0x1b4c45781ed1332 0x8ce0338354845b 0x31c2133c067080d)) (q (w 0x76a13ec1d701c6 0x135a143c10f0c36 0xbc15e42998afe 0xa9600288268547) (w 0xace0ac8887059d 0x5c61358171020d 0xaf60ad888703d9 0x2c3c336834d08a1))) (q (q (w 0xc0c18080e50cce 0x195c5de40e583ae 0xb6632b891685a3 0x5e60bc855d0c65) (w 0x75c0ae8d6b02b1 0xbc6178872c85bb 0xc5a18dc4ed0a49 0xd3607e8345886e)) (q (w 0x19545e3896d0735 0xbc409143558cae 0xb8c33a81588247 0xd64101806c85c7) (w 0x2eb45e7813885e3 0x39c0b686b48703 0x7c426f416d85fe 0xe160be814a8707)))) (q (q (q (w 0x4321c3c0051091 0x19c1b4410d897e 0xe3e0eb866e86d3 0x240a1c8c1d70ce1) (w 0x75c36f439583ae 0xe860eb86668737 0x2c5215ac1d70569 0x75c66443a583ae)) (q (w 0xeee0eb83ba875f 0xde21dfc1d70da9 0x75c00d437983ae 0xf060eb8aca8037) (w 0x1a720c7c1d7031d 0x75c09e43c383ae 0xe0eb8002827b 0xcaa00ac1d70029))) (q (q (w 0x75c04b432b83ae 0x3be0eb80ee812f 0x12e2054c1d70151 0x183c09e41d78676) (w 0x9625f8024827b 0x37205ac4bf0169 0x6a417840dd8bd2 0xf162c1866285e3)) (q (w 0x48a04ac5810129 0x5a409e41238c26 0x1be005806e827b 0x3fa0b4c57b034d) (w 0x123c1e040ff8aea 0x17da0d3c89d053a 0xe841ca43cb860a 0xf860e28546872b))))) (q (q (q (q (w 0xd3202cc06700b1 0x9421a6c51502d6 0x2fa1f1c57b192a 0xf4a1f2c40b059a) (w 0x297c42443ef9a4a 0x1b0434a815901c2 0xfc652a882112ee 0x281468f85e30291)) (q (w 0xa2c157880287eb 0xfde2618067050a 0xcec63686c3047d 0xfe66c68281156a) (w 0xb661aa84f705b1 0x200c1e683ef104d 0xb6411f812d1092 0xa0469b85f707f2))) (q (q (w 0x19c6198ab51b1a 0x130c41f81fd0986 0x7fc4d98bb885b3 0x1d142fb851d198e) (w 0x2ad416c8657109a 0x130c6198d8d0502 0x14545e1884c85b3 0x103c2ad80ec86ab)) (q (w 0xd540ed884d16ee 0xa74381890104fe 0x100c2a185cd0586 0xb6407e8be7140a) (w 0xd56261806703fa 0x209c3c883f71351 0x95411f80731006 0x2cec0de82d10412)))) (q (q (q (w 0x192c32b8309061e 0x36341408ab505b2 0xb8a187c4c306aa 0x1e4414582e381ce) (w 0x8fc09683f99006 0xc14160830d18da 0xa0455a82f90c96 0xc3c65842c19b1a)) (q (w 0xb641aa883f0582 0x8fa187c4c300ce 0x31ec1db81931316 0x1cc42686550aae) (w 0xc3c0ff818704a6 0x20fc55a80670cae 0x130c1aa8d8d0502 0xf3409082bc861f))) (q (q (w 0xbc419d87af104e 0x7fc129807318da 0x22f433a8b6c87ff 0x212440183ff047e) (w 0x61c12981b100e6 0x2ad432b81ff04a2 0xffe6c68281107e 0x8fc03986c30851)) (q (w 0x32c40de82d104aa 0xa04160830f07fe 0xd5455a8d8d107e 0x19c32b82d905f2) (w 0xc82160c1fd0986 0x22f434786bf07ee 0x7c4104825500e6 0x7f432b8b3b037a))))))))) (q (q (q (q (q (q (q (q (w 0x20fc11f812d156a 0x2b3c08441bd8986 0x82624584c30caa 0x32c459d82070379) (w 0xb042618ab50412 0x7a40ed867e837b 0x27465841e98a42 0x130c03381bd03d2)) (q (w 0x36340048108837b 0x15241b0810883d3 0x42456387ae85a3 0xb4455a883f0926) (w 0x122c0f48281037a 0x130c32b86550582 0x7a60f3899a837b 0x8240848b371961))) (q (q (w 0x130c0f486550916 0x8fc08c84428583 0x1c0437a8a0b090e 0x1bbc6b283b7053a) (w 0x195c32a822704da 0xb466c68281156a 0x195404882070a71 0xb041688cb1156a)) (q (w 0xa040f481fd107e 0xb660de84c31b1a 0x8e404d81dd0a25 0x1c4c1be83d507ae) (w 0xc1d083771776 0x121400b80430882 0x250c0ad81591416 0x1c1445786830dea)))) (q (q (q (w 0x2124096870b0e02 0xbe41fc409b8f9a 0x21343a2886d1af2 0xa742c28827018a) (w 0x192c09688490136 0x26e6c68d6304b2 0x32c404d82d9047d 0x20fc0f482c105a2)) (q (w 0x6f40fe84c300ce 0x3160de816b0137 0x100c2ce85310395 0x28d440180e707f6) (w 0x195c32a8cb1188a 0x72e140851517fa 0xeb419a831111e5 0x89c11586ef092e))) (q (q (w 0x327401d81cb043e 0xa040188bfd0f22 0x19c32b8655018a 0x26c0de84bf0986) (w 0x87c11383348397 0x1a9c42641dd8caa 0x1ebc19d835d104e 0xccc0898c36843f)) (q (w 0x32c44ac81fd043e 0x774261809b0076 0x4640908655037a 0x5ac14041138396) (w 0x5d60ba88268397 0x130c06282810012 0x316089809b0c96 0x8243d78ac71961))))) (q (q (q (q (w 0x122c2618bfd0212 0x32bc06284930396 0x21040de809b0076 0x2d4a01dc4bf0986) (w 0x714257809b817a 0x31603982bc817b 0x33b406682f900fa 0x44e0e2821b04b2)) (q (w 0xcca0b4c1691a69 0x6f637287af066e 0xaba0a2c145104d 0x7140fd820500ca) (w 0x5ac6b34209830e 0x2432b865515ca 0x110c08c84628437 0x12e41bc833b087e))) (q (q (w 0x87e1a387510a46 0x22842f98bb31361 0x100c1d1821f0b9a 0x213408487270e1e) (w 0x3fc10385831086 0x2dd4258421f8caa 0x195407f82070a9e 0x200c0b582088473)) (q (w 0x8e410f85e91746 0x7f4033821b040e 0x130c4208caf0076 0xf840984209897e) (w 0x17a4401816b0fb2 0x4c626180670cae 0x137c0f8816b04a5 0x19c32b809b1006)))) (q (q (q (w 0x5040398d7303fa 0x3fc098842701c2 0x2054657803b0caa 0xa644d884c30412) (w 0x3fc098814100e6 0x2054657803b0caa 0x6b207fc4c30412 0x32c452e835f00aa)) (q (w 0x3fc03381db0caa 0x2104421813d0f5e 0x32bc01d87cd097e 0x1562618209102a) (w 0x27e412983831005 0xe52098c65704e6 0xe8c1dc843f0882 0x1c9c38789cb08c6))) (q (q (w 0x1f34421884d0212 0x6b660486fb0892 0x6b402a826f06c1 0x1cc07080170262) (w 0x4f40a084270f5e 0x7f403386570caa 0x1f344218caf0076 0x35cc40a84bf1082)) (q (w 0x130c07f88470412 0x17a446b880280ab 0x19c07f81db00aa 0xd6c4c840558986) (w 0x233c4768639030e 0x3fe0e28be10caa 0x1cbc11f86a11b1d 0x3fc42681090d5a)))))) (q (q (q (q (q (w 0xbe418585ed0f22 0x12bc6638b530f86 0x29843a388d5017a 0x210432b81db0a16) (w 0x17a44018cb7038a 0x4c625f84c300ce 0x26c45dc81ff07c5 0x130c32a8747017a)) (q (w 0xbe40bc413d838a 0x18f43b98b530212 0x964113826d1a6a 0x61c29f823d00ae) (w 0x19540ff8be100fa 0x71426188410cae 0x5a202bc4bf196e 0x328469b8b5303d2))) (q (q (w 0x4c409e805702d3 0x19c2f48803038a 0x76a098c4c31092 0x15c03381c502d2) (w 0x154424806703b6 0xe5c40a40578986 0x3fc483884d0212 0x2d4c20785ed1962)) (q (w 0x29cc19d80bd095e 0x714473850b11aa 0x12fc42086570caa 0x4c41a386cb1092) (w 0x209c0fe803b00aa 0x51202bc0570986 0x39c3c88ce103f6 0xbe45b682e5047e)))) (q (q (q (w 0x6c440186570caa 0x13440eb884c817b 0x3fe0d481fb0326 0xa2c0708abd09f9) (w 0x173407f8815084e 0x19542fb85f309f6 0x15c05e8803195e 0xd1c36583490d76)) (q (w 0x15409881fd0076 0x130c25f80671082 0x51617f8826827b 0xd2435d80e705ca) (w 0x2134084821882d3 0x17340768d790122 0x1e442fb85f303ca 0x6c4401875102d2))) (q (q (w 0xd2435d8057017a 0x7f401d83470d96 0x19c42080550262 0x24609e84c3097e) (w 0x1041d0812b104d 0x109c26f801701d2 0x20546b98b6d117a 0x302434a87cd1086)) (q (w 0xa05ec3490d76 0xe31984870086 0x200c0d880910179 0x32bc02a813100ae) (w 0x130c03381fd0076 0x124c09080028087 0xe3e687af078e 0x59c09c81ef00d5))))) (q (q (q (q (w 0xafc26d80ff198e 0xbe42fb85f30b9a 0x32bc03386570caa 0x1ae25f84c31082) (w 0x56c1d286a5036d 0xb8408389a104d2 0x1f3432b828500d6 0xc41383490d76)) (q (w 0x15c40180eb01d2 0x1c0460486950df6 0x212401d8131068e 0x12fc420823500aa) (w 0x24626181fd195e 0x9541998083066d 0x14943b982590676 0x6f2041c171020e))) (q (q (w 0x16c426c850b0f4e 0xb342f985cd01fe 0x209c048808305f2 0x3ac07480030276) (w 0x32bc03386570caa 0x212411a84bf1082 0x1bec34a83470e02 0x4c41a587371812)) (q (w 0x200c0fe803b00aa 0xe02184c300ae 0x8b421a806b12c5 0x9543d78259104e) (w 0x2fc03981190242 0x195c32a800305de 0x4c41a484c3195e 0x15c0fe803b00aa)))) (q (q (q (w 0x239441340038086 0x1cc12a825900d7 0x195c00187911196 0x302434a84bf1082) (w 0xec0fe80550262 0x10c26180571006 0x137c03989728007 0xc40a8d73117a)) (q (w 0x1a5402b88030086 0x195c02a81311812 0x32bc01d81fd00ce 0xdfc0ce40038986) (w 0x32dc18d8373067e 0x1e40718803071e 0x109c27586cb00f6 0x1f3442183470282))) (q (q (w 0x211c0f883d88087 0x26dc1908cc7127a 0xae400580cf018e 0xbdc17a8375050a) (w 0x205465786570caa 0x2b1c005829a80ab 0x1d1407681c10aae 0x19c32b865505d2)) (q (w 0x122c67740578986 0x3b42ab8ac70a7e 0x211c02b82f3060a 0x6c412081f103ea) (w 0x226435e86f500aa 0x2dfc18181ed0d96 0xcf44268b1d033a 0x195414f8343067e))))))) (q (q (q (q (q (q (w 0x32dc3e688430cae 0x35cc02185e91006 0x32bc0188791102a 0xa0403381fd0076) (w 0x15e25f84c30006 0x21245358409012d 0x3b418e83ad0b5a 0x107c36583050d7a)) (q (w 0x6fc201884307a6 0x2122041c5e91006 0x24612c826101fa 0x1b2c17b86bd11f9) (w 0x100c04883d30106 0x129c37d88e1034e 0x9f41df83a100ae 0x1f3442180e101c6))) (q (q (w 0x10c2f48803196e 0xc43c888151ae6 0x19c0fe803b195e 0x1ec25f84c31082) (w 0x20e001828100f2 0x212467682f91169 0x1afc02a8c9d1602 0xa7c44286cb0d1e)) (q (w 0x8dc1a1884d16fe 0x32dc04181590d2a 0x35cc02185e91006 0xa040188791102a) (w 0x7f401d8caf0006 0x15625f84c300ce 0x177c28d84ab0059 0x21b42f985f701da)))) (q (q (q (w 0x123c1de40bd85da 0xa345358489136e 0x15c37183bf0882 0x21345bf8055017a) (w 0x248c11b829f0686 0x56434786950d7e 0x32dc3e680790106 0x35cc02185e91006)) (q (w 0x32bc0188791102a 0xa0403381fd0076 0x12fc26188410006 0x19cc20181a680ab) (w 0x210c12e825b0122 0x1d1467640578f9a 0x7b40d8884d05f2 0xdcc02b82451552))) (q (q (w 0x221435786cb0e02 0x32dc02a88bd0d26 0x35cc02185e91006 0xec0fe8067102a) (w 0x1e441408841195e 0x130c25f80030062 0x187c07286c48087 0xf402f80e30426)) (q (w 0x1f3c05b869700ca 0x32040d881c9037e 0xbe41808303039a 0xec1e981ed0676) (w 0xc43c887cd1086 0xa0465b80430626 0xf625f84c30006 0x11dc03a839f066d))))) (q (q (q (q (w 0x117c18482c50f5e 0x30cc5f38a0508e2 0x100c0468c9d013a 0x98404887731092) (w 0x32bc32a825904be 0x12fc2618841196e 0x734184807480ab 0x90c08c81b103e2)) (q (w 0x22640ad83c7048a 0x15401e86cb110a 0x130c657803b0caa 0x12fc00180310502) (w 0x10f40cb403d8086 0x14340ed8d9507b6 0xcdc174839f0a1e 0x195403a83310232))) (q (q (w 0x32bc0fe80670cae 0x273c1ac84bf1082 0xc2466384c30112 0xe7c0ca4055860a) (w 0x76c0d8850f1b56 0x1540f882030482 0xa0403386570112 0xc2466386f51132)) (q (w 0xf44077405f860a 0x83c14e848702b2 0x1bd444284930242 0x20e36888e10d96) (w 0x90419b81f100e9 0x7340d881c9037e 0xa04261865500be 0xb1402a405f9132)))) (q (q (q (w 0xaac6198be70612 0x96413080571092 0x238404187af00be 0x7f436586d10dea) (w 0x1f344218caf0076 0x32dc02180310f22 0x1ec25f84c31082 0xc140803d00f2)) (q (w 0x352c108833680ab 0x2f9c50281db09ba 0x96442482b70356 0xc140f688b5198e) (w 0x19c32b82f90612 0xf45c48cb70086 0x15400182810986 0x7240df804680af))) (q (q (w 0x130c02b81cd1902 0x1ff405640478086 0x82c1888a6103c6 0x89c115827703ba) (w 0x19c32b865500c6 0x61402182810986 0x15e25f80030062 0x1f3c02b84390be5)) (q (w 0x73464081c9037e 0xf45c480730086 0x15400182810986 0x1bc4424403d808e) (w 0x22d4663825902c6 0xc2418281ed059e 0x154023803d05f2 0x130c0018281196e)))))) (q (q (q (q (q (w 0xb9411d806a807b 0xbbc0a283490d76 0xf440185e901ce 0xc14080310f22) (w 0x12fc26180671082 0x292a001c03b03fa 0x130c316403184f2 0x2102001c003097e)) (q (w 0x15ec133403b800a 0x95c0f380cc807b 0xc53a404384aa 0xd9c270404781e6) (w 0x1560a584d3005e 0x15e0a681610219 0xc0b2816100a9 0xa0202ac62d00ae))) (q (q (w 0x1402a4057849e 0xb40688d1480ab 0x3c406b896508ea 0x584533405f8006) (w 0x156002862d00aa 0xd22031c003154d 0x15ac13080678036 0x2fc546846280d7)) (q (w 0x9bc14040838006 0x2460fd82808113 0xa02056cbad0501 0xd0c13240b7894a) (w 0x31e19f84b2817b 0xa02066c25917c5 0x1a92067c64b02ea 0x213a06bc1b7071e)))) (q (q (q (w 0xdb402240e5912a 0xd1c36588d90a66 0x91a022c7350d7e 0x2d4a075c18d0316) (w 0xd0c0cc40f38086 0x436351842c81ff 0x26e0e2809b01e5 0x2fc0ad80e100e6)) (q (w 0x131a079cc090d2a 0x4e41ba412181c2 0x6d417c80988257 0x270c34786bf06de) (w 0x26609683430242 0x2e605c81218502 0x4c614880f50565 0x1f2079c0f30501))) (q (q (w 0x4d203ec09b0716 0xd9402f81f908c2 0xcec001817b08ea 0x4d624a837680bf) (w 0xa4a04dc57f0135 0x26a09dc4e509ce 0x1aa204dc1c50256 0x12ea095c1f7071e)) (q (w 0xf94085413d88de 0xd1c365811f0682 0x62c48587dc8217 0x21244ad884c823f) (w 0x48e2b781228283 0xe6a0a2c2590869 0x12dc535414b891e 0x1af437a8901036a))))) (q (q (q (q (w 0x5361a186cb0d9a 0x5862a184c1059d 0x596206826b0ed5 0xa520b3c4910105) (w 0x20920b4c4e909ce 0x2ee3b7878b0176 0xeb407e834d09fd 0xc264812282eb)) (q (w 0x48c1a281748247 0x177c04641238a2a 0x5220bac8d30bde 0x5e61d68031013a) (w 0x25f405389eb0291 0x119c00981310066 0x281407082f90586 0x14426684751866))) (q (q (w 0x17a40bc8403011a 0x4e001851502ea 0x4640a980a502a1 0x119c05f82890066) (w 0x30cc50280e10586 0x302434a84cd08ea 0xc028808d029e 0x48c0ba801302f2)) (q (w 0x2be401640138a2a 0x91445b8038814b 0xa040c48b8913be 0x68c5f4826f0862) (w 0x9640ef8bf901da 0x27042ac83e707d6 0x29840528389055a 0x2ddc0d885150ae2)))) (q (q (q (w 0x29e1508658814b 0x4c0ed8571014a 0x2aac51a40a58006 0x3f4018814904ea) (w 0x232018c515075a 0x294053803115f2 0xc2b8801303b6 0x27ec2a980ec8027)) (q (w 0x75420b802b1426 0x14542b8801f03b2 0x15c420980d8803f 0x1b2c44289ae8057) (w 0x9640b581ed0502 0x4c61982f90752 0x296009802a8063 0xc405283390119))) (q (q (w 0xc56d40138026 0x2962f488028063 0x9ac3b940a787e6 0x3661a3872905be) (w 0x3642f48ced1005 0x14440a7831f09f6 0x17cc3a285df0006 0x21b40e2804281b3)) (q (w 0x5943b940ed8afe 0x212428880d905f2 0x38409e847481b3 0x2e243ae83070362) (w 0xbe446a82810ef6 0x5c43b940fd8006 0xc7c07e88030bd2 0xc17c81db029e)))))))) (q (q (q (q (q (q (w 0x3642fb85ef0bbe 0x26ac01888411092 0x3ac00d40d98026 0x1dac52a401b8d62) (w 0x694676811305f2 0x71404d8c4b04b2 0x1f74435801481d7 0x127a00ac85710fe)) (q (w 0x1dec03880150212 0x4c4d5814f0502 0x3ac08480a681fb 0x4c4d5814f01fa) (w 0x3f2053c51101b2 0x210428880a70afe 0x14d467640a781b2 0x1f412c81a500e6))) (q (q (w 0x26c46a80e11896 0xfca03ec577038a 0x40434b40eb8212 0x114c00083c312a6) (w 0x227414e83dd074e 0x543858733044a 0x2e2403884e50036 0x3ac140877b01fa)) (q (w 0x53c00989ab1082 0x1c60ed88d4802b 0x17a4401801500fa 0x36442080a701d6) (w 0x560a780131356 0x1fc23a89cf1961 0x33b423680ed027a 0x21b460e81c503b6)))) (q (q (q (w 0x122c02f407d8006 0x17e07087af0f22 0x42c275808308ae 0x17a440a8d73084e) (w 0x13ec6764083907e 0x23b42ef85ed063e 0x1cc14f80af0456 0x211c0fa88c90a52)) (q (w 0x98440a8d731962 0xc4140851b0806 0x147403e8a9d0762 0x20c401886d00c6) (w 0x2124001814f002a 0x25c10740a78026 0x270c07180ef0742 0x1e403d888511c2))) (q (q (w 0x1e4415e86cb0da2 0x210c40a87cd1ae6 0x21242048261116a 0x18c41f807d0502) (w 0x3074038407d959a 0x1f442040718006 0x17dc17c80150026 0x177c1b2802d079e)) (q (w 0x1f600180a70bde 0x53c03e80831005 0x334183407d802a 0x1fc23a80e1139e) (w 0x143c09e82f900e6 0x7140ed8ced0086 0x20e001857f183a 0xc0424f86730295))))) (q (q (q (q (w 0x84c23f847d0606 0x32c41c683c504c2 0x210c42487cd0f22 0x18c4368acd107e) (w 0x26ec077889c812f 0x1e403d888511c2 0x22d415e86cb0da2 0x1f346b9879104c2)) (q (w 0x177c01683cf1092 0x14442fb85ef05f2 0x18c1b2809709ca 0x20c14088410006) (w 0x17c05f409790da 0x42c275845707e6 0x20546b988030bd2 0x1f404b814f107e))) (q (q (w 0x564208013002a 0x4241a1814d11cd 0x20fc4248815109a 0x1f613481ec80bf) (w 0x17e0a7805f1081 0x2054426828b0369 0x20fc2f483490cf6 0x53c00a805f1006)) (q (w 0xc61340158026 0x211c0ea80d280bf 0xa0447383bb0d9a 0x210c42680990686) (w 0x210441f88151092 0x4c00a82a3029e 0x236c35b8532812f 0x4544e1823305aa)))) (q (q (q (w 0xe5c4268343025a 0x2054424884d0212 0x1f204cc803107e 0xa8c04c407d85fa) (w 0x25c0098015029e 0x270c08a84268133 0x14cc46881b4814f 0x218407f82d505b6)) (q (w 0x218c40380a70466 0x217442780e510ce 0x25c04c88190faa 0x53c00980150546) (w 0x560018c1c8027 0xc50284dd08e9 0x2664b48532812f 0x1a42053c3090919))) (q (q (w 0x2b8c1868be70ab6 0x14545fb8c3302d6 0x17340b08be6815f 0x28140b5834305f2) (w 0x24b2066c8111866 0xcfc0c740d38006 0x1ac4f2812900f6 0xd1c365807d01ba)) (q (w 0x1f6c4aa87e481b3 0x35a072c18d0322 0x20fa06bc1d10316 0x35c17340eb8cfa) (w 0x17a41458c9b024a 0x7e00f8bfc81af 0x63402082170255 0x5c22b84df01d2)))))) (q (q (q (q (w 0x461318010802f 0x1061f48b850495 0x11ea076c00308f1 0xc23940ef8006) (w 0x406001865881fb 0xc7a089c00308e9 0xc61441238006 0x4ae0018364824b)) (q (w 0x2d1a098c0031539 0xc058413d8006 0x52e00187f28163 0x32a0a6c003129d) (w 0xc10a40cb8006 0x54e0018ad682a3 0xa02001c0030709 0x81c14041618376))) (q (q (w 0x5ae0e1828082cb 0xa020b8c1c70501 0x954140417584a2 0x5ee102828082f3) (w 0xa020c3c24d0501 0x9c4140407f80fe 0x6461368280831f 0x25120c9c2490501)) (q (w 0x25d41404195846a 0x66611a8760832f 0xa020d1cb3b0501 0x17c14041a79486) (w 0x6ae11a88fa80bf 0xa020a6c14d0501 0x142c14041ad8e8e 0x6ee2218280836f)))) (q (q (w 0xa020decb070501 0x8d43a740938126 0x7061c98280837f 0xa020b9c1730501) (w 0x5414041c39272 0x25604a8280802b 0xa02034c0690501 0xf414041c58792)) (q (w 0x45e08b8280807b 0xa02065c0cb0501 0x50c14041b98372 0x40e08182808287) (w 0xa020e3c2010501 0x54c14041c98702 0x7561f0828082a7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3874194599633979097127),(1,123708950945945),(2,207),(3,129204897710126),(4,2072817),(6,98967590600843),(7,98967590600851),(8,309519165923789312967598931985),(9,8265069188807081336864),(10,16980467758),(11,20273059685203234357848783721855115279),(13,1072089323170820295474068848654),(14,15100739608),(15,1085480767545270319),(16,1917051),(17,62871485144761566481203340),(18,15100780689),(19,12281446446),(21,16174940274),(22,14228750536),(23,14832746610),(24,2072811),(25,1135039609933611188),(26,1071950180943773742),(27,139103322218696),(28,1288131758478589966),(29,1835104),(30,15771516974),(31,132506252378321),(32,9335070417079615520882),(33,8781483443984602022030),(34,1393962652311667051626930452923886677954773024),(35,1253511),(36,72543851207121350220185715),(37,1135039612953796816),(39,102816619585687),(40,138554640146547),(41,6530440166857433595918),(42,33),(43,792727004046802990),(44,12550856818),(45,98968060395688),(46,8892402627797768110256),(47,2048046),(48,2474746158742485949388903751614489),(49,1499289),(50,842273747646120104),(51,20273120532430232145460037857262698510),(52,124256223830062),(53,2474746159650619187154273530281998),(54,71031328720404376762794099),(55,66497856892332171687223435),(56,1139538261355913331),(58,75564763632450092364177562),(59,98967590625448),(62,11806425149669825126432),(63,79724190720046),(64,6715425585332478730355),(65,5131910198733484642166394331865120),(66,940931148534693687421135446048),(67,9334894775043940892811),(68,132503030833198),(69,101716369694873),(70,132505379938449),(72,102815948431406),(73,71938059978600196722630702),(74,7637758284318683316270),(75,1135039609329336435),(76,11807001643408148619296),(77,62266542723203771594309747),(78,1974453),(79,6789090952341408063631),(80,8264952087524081336353),(81,7464550728467797728579037212508208),(82,113261912449139),(83,837770147750289523),(84,2535593386648185441986972878233634),(85,139102986281074),(86,1058448728111824942),(87,1139543209091129398),(88,16175161531),(89,16980385906),(90,123709890470003),(91,13288939566),(92,453123837811849166548090970144),(93,8301872570873602572304),(94,2535603293493414690874673615601689),(95,4501537039216447537174),(96,10470228001),(98,5276061569846257909786),(99,27587070081730459748581553485415006876179471089698),(101,8634008580482063777838),(102,5111763962231738202493527121117216),(103,9298086856939111571488),(105,16376422610),(106,16980492402),(107,6287831721174738657231190817325062),(108,11145265885163514418470608382331480822500578050080),(110,36876480731300742438445082),(111,1008892086827352125),(114,9298212920341188534307),(117,12987435638140749676576),(118,1622166),(119,14094483606),(121,589314771557625419354113048602),(122,138550948626493),(124,233104653336686),(125,1139509673315336306),(126,1720518),(127,170161456581011569414705721242754887204896),(128,2048238),(129,76171587986742808426143790),(131,36876591425279282179866656),(132,138552290320477),(133,302093036955887881267204849693),(134,421969743123281148477925555645135582461986),(135,16845856882),(136,1482931),(137,1720470),(138,710615365872289090911743508506),(139,842273745699758126),(141,123705259122711),(142,138001193033881),(143,11142914320168420458531),(144,453123837811727555064098045984),(145,14228701299),(146,16980492475),(149,1646707),(151,1957934),(152,1499271),(153,1013397887357427826),(154,2150165702340213706651741487972358),(155,1126015369255387250),(156,113259563843727),(157,1657386792662114352),(158,13288923274),(159,11585609222861279871023),(160,623994322949598555162093674528),(161,842267148361449518),(162,53499469054986559643156512),(163,896344759624742151616247644202),(164,132503232151720),(165,1925307),(166,16779190318),(167,1523835),(168,72543851162083700652507251),(169,16779141166),(171,131955220160559),(172,157232310468630),(173,157232310468622),(174,157232310435854),(175,100065759412247),(176,100616656707630),(177,1135020366264541245),(178,129205167022126),(179,309521886412770365601495646234),(180,1711436586065633340),(181,100616522227758),(182,4612203968122623287321),(183,1139534413333717165),(184,11208286254),(185,12550291502),(186,1071953479747289134),(187,123709823328401),(188,1071953479478657070),(189,102815813951534),(191,138554170261627),(195,94019452526638),(199,97318121644078),(200,97318390079534),(201,97318256042030),(202,131957099716655),(203,1071960626773999662),(204,9224425995178607796271),(205,13578424996245872812077),(206,14905419600110310195234),(207,92918531571846),(208,95117554827398),(209,96768433135662),(210,131953543487632),(211,8781442906089055207470),(213,9298244509317838848047),(214,15167987758),(215,23757471843),(217,83572547919905),(218,94905289075256004283162674),(219,15167709230),(220,1085496714423746606),(221,1058449279075696686),(222,1058448728715903022),(223,75566497648920365718929455),(224,1080966727187955758),(225,8781492448982820020270),(226,9298240006267967332398),(227,139103321341998),(228,8670897558982407381038),(229,16174686254),(230,102816686727334),(233,302090617443996643330334392343),(234,132503433551918),(237,15705333875),(245,134705409843314),(262,132506252353650),(270,16980598898),(272,16980549746),(273,14295916658),(274,111225344864161880439529519),(279,14161174642),(280,7464206541842138004810708526923810),(281,1925234),(317,35667554925214502788243470),(319,14020088513050675347548),(320,1425454),(323,16846184635),(327,13356171431),(329,13577312605488510992432),(335,113260167143483),(337,16980230258),(338,64),(339,950359589014364275),(340,16443416690),(346,63140865403075788378172763244100943944),(350,2398328957551801221134),(359,1441187618913452064),(366,122414291183444772698456086),(369,35665377961693285567381529),(373,5756032738067560767504),(375,4501537039216447504398),(376,8670811987840976789619),(387,2398328957551801188366),(395,138554036093043),(396,1585381974309830688),(401,36876591438811523149332527),(402,123709286916241),(405,1072089323170820294923440619537),(411,927844338112880774),(412,16174981234),(418,76170886933893068560138355),(419,227057339383918),(420,237502699847790),(421,230905630081134),(425,1126024166489366642),(433,8597025012095827361942),(436,12282126450),(440,12282404978),(445,4125806662055278611473432932578596793771950114),(447,302093036955887874669195558937),(451,1966192),(455,1823976541990764550),(456,1841990940500246534),(462,138554036166771),(468,16174678130),(469,132506252058738),(470,16174940333),(471,3367562265836156610353361436879653547649679366),(473,13577312602188096602159),(474,36876591438790081061969952),(480,15052993577442018426905),(485,15570755765),(486,2535603291982294453977864919719968),(495,1080984870673580113),(500,139103388975218),(503,284745856294081232413839851546),(504,72542411883648704261316640),(506,132505446744217),(510,139104060145778),(524,1441187618913443865),(536,15570755737),(538,36876591425279282448302112),(547,6490995067489196742456742148243488),(550,292764765258956817),(552,272366455901177885670229934094),(562,465519862336850895076083253388),(578,12765696388745191374874),(580,12765696388194831515674),(592,302093036955887879617400537105),(602,309519165923766780676683456544),(610,292766964819116057),(613,911230258777000025374033780768),(614,138554640064627),(615,842273747041992818),(618,16980443250),(631,75564763627946491797192819),(632,1007731),(634,15704481907),(638,36876591452328371358941234),(642,134704335569011),(658,36876591425279282448367648),(659,114852565098911132782780508),(660,302077016844076552413734240282),(670,2398346971950310670350),(677,11806749441829015871520),(721,11806425149670160719904),(752,9335178533160976089269),(774,138554170097787),(818,127558516924462),(827,309519165923712737481087778833),(829,3547451),(834,16913350779),(842,3514655),(843,33247231138523453776379918),(855,3481903),(856,3547439),(861,3547447),(862,3383611),(865,113258086768699),(873,3547457),(876,215512265932854),(883,810742502202245148),(885,1053955566462165035),(889,16375947417),(890,3383643),(900,3219811),(902,15101214870),(909,3383659),(923,3449203),(942,34154552733070276633559054),(949,279807698175818435469169262624),(956,138004884054185),(979,1384601),(997,80273610948672),(999,113259496685702),(1078,16980041909),(1089,131951059410991),(1090,3383583),(1111,3547423),(1114,11806425149669892284448),(1121,72842392754699580916326432),(1125,1288082823433101326),(1128,2629947),(1132,37783285789990254262222880),(1133,940910601039015841512616067132),(1135,139104396083425),(1136,3514721),(1138,302093036956031999753815719961),(1139,11806740428032691372064),(1152,3416445),(1185,3481969),(1189,138553498763357),(1193,294649376460740778028737757198),(1195,76171219038350535755694252),(1197,37783285803501053144326176),(1214,16174735529),(1218,13577366650333239574576),(1227,860217),(1237,1080987069696835665),(1239,10552465453949347291168),(1250,12282290222),(1266,36876591438790081330405408),(1268,1071953479747092526),(1269,132506923172013),(1282,1999089),(1286,15101296848),(1292,96718234826095207838384153),(1297,15033630753),(1315,15101296800),(1322,131953878499355),(1324,1507445),(1327,1695894),(1330,1548469),(1331,15101198496),(1333,1558296054712647739),(1341,294649376423847289880915927054),(1342,1900601),(1365,139103791669429),(1370,131957100494959),(1371,842273746773524627),(1377,130857051480199),(1382,1499305),(1393,127555564011672),(1400,10552672619530864033806),(1405,1085491769305907352),(1408,12282405030),(1445,1135011021960126620),(1454,15168299174),(1462,11437499272096421175334),(1467,16175087782),(1476,113259361722383),(1478,113260167127067),(1488,56826413423925238221193362),(1510,56826413423925238221193367),(1523,16175169712),(1524,16174784685),(1526,111225787599529898595065903),(1531,16980517033),(1534,128656685785135),(1540,235303676592238),(1561,1974456),(1573,71938687118358557056229520),(1577,927826745054322822),(1583,124806650757288),(1600,102816686727315),(1604,16980287672),(1618,1139513522210095258),(1624,113261778665640),(1625,10469466139),(1629,1085491767225417775),(1630,128655343706227),(1639,94018513068170),(1653,1135039063197859949),(1654,6863017558368784269427),(1656,66497856761726133561598091),(1684,138550948364315),(1721,13825949723),(1723,16376045721),(1734,131955220668463),(1735,842273747645841542),(1749,102816619479187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563735 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x33a021c0430501 0x1c414040cf846a 0x20e041828080e3 0xa0204dc09b0501) (w 0x312c14040a7814e 0x2be057828083af 0x16c2066c0cd0501 0xfba0ecc4e909c6)) (q (w 0x5c05f41dd879a 0x7640228af11a52 0xd241a588af0e6e 0xbc52340178516) (w 0x77e17f82e2808b 0x1e8417f80610831 0x432030c3470d96 0xcfc19e81cf0316))) (q (q (w 0x1aec292810716da 0xd2c39b81d90692 0x34a086c6090516 0x98414940d388ba) (w 0x148c00b88268317 0xc440a85e9029e 0xfc409681dc802f 0x213441381090d86)) (q (w 0x53c00b883f1082 0x44a00bc031102a 0x1400b41cf81c2 0x50441341dd80aa) (w 0x17a40028031102a 0x7760ee805503c7 0xc5a0f2c0051029 0x1e840f3c51507ea)))) (q (q (q (w 0x7742f48d2903be 0x1441381e50516 0x79c3c941df8062 0x124446141e782da) (w 0x1b2c2a585f683d3 0x77c0f381b50d7a 0x1454018814f104e 0x794145800503ba)) (q (w 0xc340a441dd80aa 0x2620efcc330f4e 0x5a04cc3470d96 0xd1200bc00503c6) (w 0x14541d689eb04ee 0x7740188005002e 0x122c0bb401780aa 0x1d4413580850ee6))) (q (q (w 0x1e4435e83ef0d96 0xfc40b681b5025a 0xa2c41f884d0686 0x5c018814f03ca) (w 0x67a042c2a5000a 0x15c014806f0272 0x78405b81830a62 0x2f9c65881df035a)) (q (w 0x10bc01981cb13d6 0xb0c18b8467141a 0xe745238a051866 0x21428a80170062) (w 0x12843bf4029800a 0x205401480cf0132 0xbe400285e9029e 0x30cc1ce8a0d085e))))) (q (q (q (q (w 0xc404280170a2a 0x5e1198055054a 0x66094801901ad 0x4a014c0051569) (w 0x15e1528033800a 0xb9c1778019017d 0x17a41a486bb0516 0x13f421e870d01c2)) (q (w 0xbe414585f30b9a 0xa9402b85e9021a 0xa400b8cbd03ca 0x4fa00cc055002e) (w 0xd2433d88130516 0x32f42f48019032a 0x654019406f802e 0x21600b801900de))) (q (q (w 0x26643b8a5501b9 0x3944ad80d910f5 0xd2c39b828b03b2 0x2a443b40b78bd2) (w 0x286405d40a990fe 0x1f1440d88210656 0x6541a386cb0692 0x5c65e85e90032)) (q (w 0x47a042c08500de 0x3641bd40bb831a 0x22d44f282fb067e 0x187c1a386cb00fa) (w 0xd2c39b828b03b2 0x187c04280990bd2 0xd24358806f0176 0x5c65e85e9032a)))) (q (q (q (w 0x2dc05440858032 0x2140f2828b03b2 0xd24358806f0176 0x640ca834b0e6e) (w 0x662f48017197a 0x1be2a2834f0461 0x178200cc0550031 0xb2c1f480410576)) (q (w 0x10600c821d002e 0xbec1a787290461 0x9841da89e5068e 0x26655a8012810b) (w 0x10406a84f309a9 0x1404c40418032 0x26602a82a5002e 0xe001817d0089))) (q (q (w 0x1eec3da87a301fd 0x42c00187bf0f72 0xa9404c81e50032 0xe00b80410c1a) (w 0x1e6c3ce878301fd 0x1841a180bd02d2 0x18341a387510006 0x640f282a50082)) (q (w 0xe00b8029002e 0xb5418e88d1088d 0x213408a815905b6 0x5dc0be80f51966) (w 0x5c020860d054a 0x794002802f148e 0xe00c80990006 0xc00e8d730989)))))) (q (q (q (q (q (w 0x264002884d0686 0x15415281e50082 0x665fb8cba8007 0x2832014c0090005) (w 0x10619c803f0096 0x25a022c05500ad 0x17404e8afb020a 0x72c28a85711866)) (q (w 0x1440d5804b948e 0xa402282cb03b6 0xa40208003002e 0x1060228003002e) (w 0x210440a81e9107d 0xc002884d104e 0x12a022c0550052 0x255a025c1db00a2))) (q (q (w 0x12c1d5805d8396 0x1454022800517fa 0xc01485710082 0x31a001c2cb002e) (w 0x27941da86b1067a 0x1ba00bc2610692 0xc40140298562 0x1e0038041800a)) (q (w 0x2e441f40458066 0x114325884d102a 0x54020814f000e 0x4c1524007800a) (w 0x140038d8d0027 0x1c55a8012800f 0x265c1914007800a 0x2052009c261076a)))) (q (q (q (w 0x14a2022c0050dd6 0x20545c68045053e 0x19dc423404b800a 0x322419240618ee6) (w 0xed407a82f914ce 0x1be012814f13ca 0x3d406a8b010105 0x9c4e2812f004a)) (q (w 0xbe46764083800e 0x75c12c81a5020e 0x271409780050136 0x213204cc041004e) (w 0x2640e381e50686 0xd1c36588e70106 0x1040138007000a 0x4844264099829e))) (q (q (w 0x2ad440a8015107e 0x10401380050132 0x29540794099829e 0x2640a78041025e) (w 0x21fc0908856813b 0x208404e8ab5002a 0x1402080270132 0x6043c04015829e)) (q (w 0x9145c4802500de 0x1abc002837f03a2 0x53c1da826101f2 0xdec1fe814080df) (w 0xc54118854300de 0xcf41a0833f03ea 0x236409d80170676 0x79405d89e5076a))))) (q (q (q (q (w 0x1c00182a504c2 0x1cdc07c86af1286 0x546c6814f0696 0xe200ac387000a) (w 0x20c47386cb110a 0x10c0398027004a 0x2714580812f19da 0x75a00bc0070082)) (q (w 0x5c04d80e100a6 0x1cc17c8027000a 0x2c040978ced0086 0x11a200bc041138a) (w 0x36c19282230552 0xda408e8371141a 0x17c0128005005e 0x14e0038041002e))) (q (q (w 0xf7c426806103c9 0xf40138005005e 0x1c0208017038e 0x4d4244401780a6) (w 0x1ec41f87af14d6 0xa342d680050072 0x221435e86f5063a 0x14a4365818d03e6)) (q (w 0x148c13086470b46 0x155c31e40399966 0x21b430980370dce 0xe419d834101ea) (w 0x94566812b03ca 0x9840258041054a 0x5c3238025054a 0x291a01bc007002a)))) (q (q (q (w 0xeca01cca670092 0x1b2c39488b5132e 0x221400289ae807b 0x60c05a83df007a) (w 0xdc44182a50072 0x5c020800500c6 0x1140a34037800e 0x984201803d0e36)) (q (w 0x1c244138a0d035e 0x1b640598233005e 0x5432380050006 0x212401b8007002e) (w 0x317a003c055000a 0x9c40040158372 0x1c405740178006 0xde00385150006))) (q (q (w 0x2714053801503b5 0xdc066866503aa 0x53c00181e5002e 0x1a001c0070a2a) (w 0x33c01940158012 0x1400182a5002a 0xea40e58006802b 0x7c02b4017800e)) (q (w 0x1c0028015002e 0x237c2ad8148802b 0x5e28a8aab12fa 0x1c34070844d0ee5) (w 0x30cc266842f05f2 0xc0028051141a 0x1c00a8041002e 0xfc0154003854a))))))) (q (q (q (q (q (q (w 0x1c00a80030672 0x1e092800380aa 0xa00ac2970005 0x186c001401786ae) (w 0xce0b28002803f 0xa01bc32d0005 0xcbc001403d8c2a 0x1060878002807f)) (q (w 0xa022c3290005 0x5ec00140498122 0x14619380028097 0xa029c35b0005) (w 0x664001405786b2 0x1be5e6800280c3 0xa038cab70005 0x1d4001406580ca))) (q (q (w 0x20e652800280eb 0xa048c0b10005 0x21c00140998296 0x26e6408002810f) (w 0xa04ec3370005 0x133c00140a79b56 0x2be0dd80028153 0xa058c1bd0005)) (q (w 0x24c00140b58ef2 0x2de0df80028127 0xa05cc1c10005 0x16400140ad815a) (w 0x2ee0b9800280b3 0xa05ec1cd0005 0x13bc001404f809e 0x3360e18002818f)))) (q (q (q (w 0xa067c16f0005 0xd8c001406d80da 0x35e0e2800281ab 0xa06cc1170005) (w 0x363c00140db8286 0x396143800281bb 0xa079c2f10005 0x2e8400140f58392)) (q (w 0xc240b080bc8007 0x3fe020814c81f3 0x1240c38b0100ed 0x9ec0af410581f2) (w 0x13c4604869502ba 0x42c08d87a88217 0x13c4604869502ba 0x43606885048217))) (q (q (w 0xa0a087c1510225 0x19208ac09300ae 0x37208bc18f0322 0x45c066817502d6) (w 0x2d740c380ca819b 0x2b2065c0330732 0x2b60d1818f18a6 0x34606480d101dd)) (q (w 0x32e01981db0195 0x48a06ec28f01d9 0x76c0d680770bc6 0xb2414780490066) (w 0x11400a80dd0186 0x6b403b812f0202 0x116019804903b6 0x22c09e84fb15c5))))) (q (q (q (q (w 0x76c0d6804b008a 0x1e42022c0490066 0x210434a88031196 0x30e0198ab51812) (w 0x13d406ec025014a 0x42c06140ed8066 0x2940198ab509ea 0x27c076c0ed0187)) (q (w 0x6b403b85f3058e 0x1cc024803303b6 0x27c66780ec813f 0x30a04fc0730096) (w 0x23c04f808b01ba 0x32c022817900e6 0x36c27a804b025e 0x2122022c0490066))) (q (q (w 0x13d41a387290146 0x2940198ab504b2 0x64c2838511000a 0x36c00a8083008a) (w 0x76c0d68077025e 0x17a00ac0490066 0x76c0db4045807a 0x15400a40338066)) (q (w 0xdc02f40158066 0x3d402d4015802a 0x7c05880f3018e 0x2040a287ca8067) (w 0xcec02b8093001a 0xa9c08940038006 0x15c006c03f00de 0x2ad40348003001e)))) (q (q (q (w 0x54097803303b6 0x54a001c00509e2 0xcec46d4033803e 0x252c55a83470ea2) (w 0x54001800d008a 0x3627880050066 0x1cc0a881cf05dd 0xdac0d0819700fe)) (q (w 0x2ad42788045025e 0x4f417c828e806f 0x89c4138175059e 0xcec01b800b001e) (w 0x1b4c0ed8069025e 0x2e2788ab50692 0xfc03782a70e19 0x1400a800d0016))) (q (q (w 0x1405280330006 0x2994088803e8007 0x342001c0150006 0x89c0ba81a70a02) (w 0x35c03680ad18be 0xc0028045025e 0x58c21a400b802a 0x1cc4f48259104e)) (q (w 0x2ad4604869502b6 0x4bc005809d014a 0x13c40028119008a 0x20fa005c0150006) (w 0x2ad4426884102ce 0x740868d76801b 0x384073800d0e1a 0x2ad42788119017e)))))) (q (q (q (q (q (w 0x2c04c80a51006 0xe0228003000a 0x2b0c072815303b5 0x2e0978171006a) (w 0x5400580550005 0x3240d340038176 0x2fa4044809700de 0x40c05a812f0292)) (q (w 0x53402280ff03b6 0x6a402e400b8132 0xc28a80990016 0x2d2a001c045025e) (w 0x7c05880af00ea 0x119408781888017 0x33402880950452 0xc2c06c82f701aa))) (q (q (w 0x2c0ed86650202 0x2a402280f902ea 0x2f41828043020a 0x36001812f138a) (w 0x45401280a10a79 0x13c01f833b00ae 0xc2c013800d01c2 0x3e40ba825900e6)) (q (w 0x2f41828043020a 0x36001812f138a 0x2ad43b580391355 0xbdc06680950306) (w 0x30418380e101b2 0x76c3328511001a 0x9c02280a90016 0x1cc18582f901f2)))) (q (q (q (w 0x10c082817504b2 0x4bc4e280bd060a 0x6ca005c0030172 0x9c0628a23004a) (w 0x5d412c830b05f2 0x10c0058119020a 0x271405e8305025e 0x30415e400d8006)) (q (w 0x9c0058119001a 0x964039830b05f2 0xc14021810502ea 0x4bc00189c5017a) (w 0x2c04481488017 0xc14021810502ea 0xc4e280f9017a 0x47c3e44003825e))) (q (q (w 0xbec1d7400b831a 0x22d44f2807d03a6 0x210c413884902ae 0x2fc07080e914be) (w 0x2c1a386cb00f6 0x672006c3490d62 0x20fa007c7170336 0x1f417d800f05ba)) (q (w 0x209c42488b513ca 0xd1c39486cb1086 0xd24358800b115e 0x140aa84f50bd2) (w 0x13d42f48003001a 0x2e0ed80030032 0xc00580190329 0x55c122400b83b6))))) (q (q (q (q (w 0xc2f483490d62 0x209c0ab801a801b 0x1cdc00682d703b2 0xbbc00283490696) (w 0x13d42f48003032a 0x76c001800b0032 0x3600288028017 0x209a005c0310016)) (q (w 0x1f344268ceb010a 0xc5fe800b1092 0x6ac04c84f50bd2 0x26400181db0016) (w 0x2e0028803000a 0x26c0d882f912a5 0x18ea00ac0f700e2 0x3f4091850508ba))) (q (q (w 0x13e453e401d807a 0x14c08c801d057a 0x21b43e78cb1010e 0x1ac00a80070262) (w 0xc566826109ea 0x8a00ac7cd1086 0x1ebc0c284930632 0x134029809d003a)) (q (w 0x21b43e78cb1010e 0x18c41f88410262 0x3ba00ec00b159a 0x3dc03080a70a06) (w 0xe3c07182dc803f 0x22d41588303001e 0x1b4c457894311ce 0x7c00e870b0e0a)))) (q (q (q (w 0x2e2403c807b107e 0x1f343c8801500e6 0xf46c680631086 0xc0058007104e) (w 0x1d72003c8490132 0x3e13084510052 0x42e7849904fd 0x894265800f080a)) (q (w 0x1c2c39987570146 0x13d46c680670036 0x279439480288003 0x1212007c347076a) (w 0x149c1c885a9024e 0x20fc07581090782 0x144420284310f22 0x1ccc3ab80a3044a))) (q (q (w 0x1ec03c86fd0e16 0x210c4208ceb0002 0x55c423800f0596 0x13d43e6884d104e) (w 0x296429340019b1a 0xa439589010212 0x1b4c47388b505f2 0x1f3427a8d8d0002)) (q (w 0xc0ab8827109a 0x26400588471082 0x32c2000c849000e 0x33c03280b7002e) (w 0xe745064007807a 0x2fb40c584030a22 0x1dcc0128162801f 0x1ccc369832b11ce)))))))) (q (q (q (q (q (w 0x209c4238ceb001e 0x1c42187cd109a 0x2640018d8d159a 0x6424800b0002) (w 0x25a003c0170bc1 0x2ddc1e585f705da 0x2440ed80090a2a 0x15400280010016)) (q (w 0x12741a884b48003 0xc00c81aa8017 0x1494175877e801f 0x402c40158942) (w 0x1e4417f8802802f 0x6e00082a28033 0x1e44401817f11c9 0x760018bfd1082))) (q (q (w 0x96413083a9070d 0x760018001003a 0x101408482b501d5 0x250c47089850996) (w 0x1b3436786d11202 0xe1c0ab8ceb1432 0x209c51180010006 0x213442088430c8e)) (q (w 0x200c3c88099108e 0x145413c8ae2803f 0x11343b9801f0752 0x1e44401801901ce) (w 0x209c04c8003003a 0x2ca00dc01b0002 0x88c09b401d8002 0x2834192842b084a)))) (q (q (q (w 0x46c226802f0ee6 0x10441388030032 0x5c00d80030002 0xb4c1834019800a) (w 0x3c4089401b8d2e 0x7e0008019045e 0x146c01680d306a5 0x14c1fe83ed09aa)) (q (w 0x88437980fb0156 0x400c8041000e 0x1ebc0058846800f 0xc0028387109a) (w 0x218a005c099000e 0x219c06f8861096a 0xa94001894b0016 0x33c2005c099000e))) (q (q (w 0x4425a87730676 0x27441f88470f9e 0x11c017884d0212 0x64002801f070e) (w 0x26400380030002 0x1e152800b0076 0x44c5c480e10035 0xbe40f5808d020e)) (q (w 0x28140158bfd04b2 0x141d485f70672 0xa9428a80010006 0x1c00780090d0a) (w 0x29ec00d40078132 0x5c003800c8013 0x2e00e800780aa 0x4ca006c0990041))))) (q (q (w 0x1c00c80010302 0xbe46198386801f 0x4600180150026 0x83444180091005) (w 0x291c201817d0022 0x2ff45c4802f141a 0x2640008003000a 0x1c00c800b001a)) (w 0x5c02a82a5001e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h31 h39 h79 h95 h96 h97 h107 h108 h109 h115 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563735 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4035 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1057,Z2010,(R u63 Z3127 63)⟩,⟨⟨Z330,Z4166,Z330,Z330⟩,(R Z1233 u96 96),(R (R Z2247 u43 43) u60 60),Z3395⟩,⟨Z575,Z1406,(R u115 Z2636 115),Z3758⟩,⟨Z821,(R u34 (R Z1729 u2 2) 34),(R u127 Z2852 127),Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1107 82),Z2047,Z3182⟩,⟨Z388,Z1277,Z2368,Z3496⟩,⟨(R u15 Z622 15),(R Z1473 u31 31),(R u124 Z2691 124),Z3808⟩,⟨(R u82 Z902 82),Z1799,(R Z2909 u128 128),Z3939⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4105 u39 39),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1151 u31 31),Z2083,(R u63 Z3233 63)⟩,⟨(R u1 Z426 1),(R u82 Z1325 82),(R u127 Z2416 127),Z3595⟩,⟨Z701,Z1503,Z2752,Z3850⟩,⟨(R u115 Z953 115),Z1882,Z2958,Z3982⟩⟩,⟨⟨⟨Z275,Z4136,Z275,Z275⟩,Z1191,(R u98 Z2152 98),(R u63 Z3272 63)⟩,⟨Z512,(R Z1363 u31 31),(R Z2539 u97 97),Z3661⟩,⟨Z777,Z1546,Z2802,Z3884⟩,⟨(R u82 Z998 82),(R u98 Z1936 98),(R u124 Z3004 124),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,Z2028,(R u63 Z3137 63)⟩,⟨Z342,Z1247,Z2302,Z3456⟩,⟨Z603,(R u124 Z1429 124),(R u115 Z2643 115),Z3763⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1739 98),Z2869,Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4069 u96 96) u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),Z2054,Z3200⟩,⟨Z399,Z1286,Z2374,Z3524⟩,⟨(R u15 Z632 15),Z1482,Z2716,Z3826⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2915,Z3944⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4110 u39 39),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,(R u107 Z2106 107),(R u63 Z3238 63)⟩,⟨(R u65 Z443 65),Z1337,Z2459,Z3613⟩,⟨Z718,Z1510,Z2767,Z3856⟩,⟨(R u115 Z963 115),(R (R Z1900 u97 97) u109 109),(R Z2962 u123 123),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z283,Z4144,Z283,Z283⟩,Z1200,(R Z2166 u108 108),Z3318⟩,⟨(R u15 Z524 15),Z1369,(R u34 (R u18 Z2561 18) 34),Z3697⟩,⟨(R u15 Z781 15),(R Z1550 u96 96),(R u63 Z2808 63),Z3896⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),(R u63 Z3031 63),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4049,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1074,Z2039,(R u127 Z3151 127)⟩,⟨(R Z350 u79 79),Z1262,Z2332,Z3463⟩,⟨(R Z614 u108 108),(R Z1441 u96 96),Z2647,Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z1777 107),Z2883,(R Z3928 u39 39)⟩⟩,⟨⟨⟨Z172,(R Z4075 u96 96),Z172,Z172⟩,(R u82 Z1121 82),Z2058,Z3221⟩,⟨Z403,(R u18 Z1299 18),(R Z2378 u109 109),Z3543⟩,⟨Z652,(R Z1495 u95 95),Z2733,Z3831⟩,⟨Z917,(R u98 Z1838 98),Z2934,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4125 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1177 u95 95),(R u34 Z2125 34),(R u63 (R Z3247 u31 31) 63)⟩,⟨(R u65 Z450 65),Z1349,(R (R Z2482 u108 108) u128 128),Z3618⟩,⟨Z722,Z1516,Z2782,Z3873⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R Z2989 u60 60),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z293,Z4148,Z293,Z293⟩,Z1214,(R u107 Z2214 107),Z3327⟩,⟨(R u107 Z542 107),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3729⟩,⟨(R u15 Z785 15),(R Z1629 u31 31),(R u127 (R u115 Z2837 115) 127),(R Z3903 u96 96)⟩,⟨Z1023,(R u98 Z1950 98),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4056,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1082 18),Z2043,(R u127 Z3163 127)⟩,⟨Z378,Z1268,Z2341,Z3488⟩,⟨Z618,(R Z1468 u31 31),(R u115 Z2680 115),Z3800⟩,⟨(R u82 (R u65 Z866 65) 82),(R u115 (R u107 Z1789 107) 115),Z2901,Z3933⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4083 u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1133,Z2062,(R Z3225 u128 128)⟩,⟨(R u1 Z408 1),(R u82 Z1316 82),(R u63 Z2385 63),Z3578⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1499 u95 95),Z2747,Z3840⟩,⟨(R Z941 u51 51),Z1872,Z2947,Z3956⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4130 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1182,(R u34 Z2134 34),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128)⟩,⟨Z497,Z1356,Z2488,Z3633⟩,⟨(R (R u15 Z747 15) u31 31),Z1534,Z2793,Z3880⟩,⟨(R u18 Z984 18),(R u34 Z1917 34),(R u124 Z2995 124),Z4004⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4159,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1227,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3337⟩,⟨(R u107 Z558 107),Z1394,(R u115 Z2626 115),Z3738⟩,⟨Z797,(R u34 (R u1 Z1668 1) 34),(R u127 Z2846 127),Z3913⟩,⟨Z1048,Z2006,(R (R u124 (R Z3123 u108 108) 124) u128 128),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4038 u39 39),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z2011,(R u63 Z3128 63)⟩,⟨Z332,(R Z1234 u96 96),Z2297,Z3399⟩,⟨Z594,Z1411,(R u115 Z2639 115),Z3759⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1735 98),Z2859,Z3920⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1108 82),Z2051,Z3194⟩,⟨Z389,Z1280,Z2369,Z3498⟩,⟨Z628,Z1478,Z2700,Z3809⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R Z2910 u128 128),Z3941⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4106 u39 39),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1153 u31 31),(R Z2088 u43 43),(R u63 Z3234 63)⟩,⟨(R u65 Z434 65),(R u82 Z1329 82),(R u127 (R u107 Z2425 107) 127),Z3596⟩,⟨Z707,Z1504,Z2753,Z3852⟩,⟨Z960,Z1888,(R Z2959 u123 123),Z3984⟩⟩,⟨⟨⟨Z276,Z4137,Z276,Z276⟩,Z1192,(R u98 Z2160 98),(R u63 Z3273 63)⟩,⟨(R u15 Z513 15),(R Z1364 u31 31),(R u34 (R u18 Z2551 18) 34),Z3668⟩,⟨(R u15 Z778 15),(R Z1547 u96 96),Z2804,Z3885⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R u124 Z3007 124),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,Z2029,(R u63 Z3138 63)⟩,⟨Z345,Z1248,Z2329,Z3458⟩,⟨Z608,(R u124 Z1430 124),(R (R u115 Z2644 115) u123 123),Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2875,Z3924⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4070 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z2055,Z3201⟩,⟨Z400,Z1288,Z2375,Z3525⟩,⟨(R u15 Z633 15),Z1490,Z2722,Z3827⟩,⟨(R u82 Z912 82),(R u98 Z1828 98),Z2922,Z3945⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4111 u39 39),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1161,(R (R Z2115 u97 97) u109 109),(R u63 Z3241 63)⟩,⟨(R u65 Z446 65),Z1341,Z2460,Z3614⟩,⟨Z719,Z1513,Z2776,Z3861⟩,⟨Z964,(R (R Z1903 u97 97) u109 109),(R Z2964 u123 123),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z287,Z4145,Z287,Z287⟩,Z1202,(R u107 Z2207 107),Z3319⟩,⟨(R u15 Z529 15),Z1370,(R u98 (R u82 Z2577 82) 98),Z3703⟩,⟨(R u15 Z782 15),(R Z1552 u96 96),(R u63 Z2815 63),Z3900⟩,⟨(R u82 Z1009 82),(R u98 Z1944 98),(R (R (R Z3042 u43 43) u51 51) u60 60),Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4050 u96 96),Z88,Z88⟩,Z1076,Z2040,(R u127 Z3152 127)⟩,⟨(R Z351 u79 79),Z1264,Z2333,Z3464⟩,⟨(R Z615 u108 108),Z1447,(R (R Z2671 u51 51) u60 60),Z3793⟩,⟨(R u82 (R u65 Z859 65) 82),(R u115 Z1778 115),Z2884,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z176,(R Z4076 u96 96),Z176,Z176⟩,Z1126,Z2059,Z3222⟩,⟨Z404,(R u18 Z1303 18),(R Z2379 u109 109),Z3553⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1496 u95 95),Z2739,Z3832⟩,⟨Z922,(R u98 Z1841 98),Z2935,Z3952⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4126 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1179 u95 95),(R u34 Z2128 34),(R u127 Z3254 127)⟩,⟨(R u65 Z452 65),Z1350,(R (R Z2484 u108 108) u128 128),Z3619⟩,⟨Z723,Z1525,Z2783,Z3874⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),(R Z2991 u60 60),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z300,Z4151,Z300,Z300⟩,Z1215,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3328⟩,⟨(R u107 Z547 107),(R (R Z1390 u95 95) u123 123),(R u115 Z2621 115),Z3732⟩,⟨(R u15 Z786 15),(R Z1630 u31 31),(R u127 Z2840 127),(R Z3906 u39 39)⟩,⟨Z1037,Z1955,(R (R u124 (R (R Z3120 u108 108) u123 123) 124) u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),Z2044,(R u127 Z3165 127)⟩,⟨Z379,Z1271,Z2343,Z3491⟩,⟨(R u15 Z619 15),(R Z1469 u31 31),(R u124 (R u115 Z2681 115) 124),Z3801⟩,⟨(R u18 Z890 18),(R u107 Z1790 107),Z2904,Z3935⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4097,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1135,Z2063,(R Z3226 u128 128)⟩,⟨(R u1 Z417 1),(R u82 Z1319 82),(R u63 (R u15 Z2392 15) 63),Z3579⟩,⟨Z671,Z1500,Z2748,Z3841⟩,⟨Z948,(R Z1874 u39 39),Z2948,Z3957⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4132 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1184,(R u34 Z2137 34),(R u63 Z3266 63)⟩,⟨(R Z506 u66 66),Z1357,(R Z2511 u51 51),Z3637⟩,⟨(R (R u15 Z748 15) u31 31),Z1535,Z2794,Z3881⟩,⟨(R u18 Z985 18),(R u34 Z1918 34),Z2997,Z4007⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4161,(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1229 u96 96),(R (R u107 Z2222 107) u123 123),Z3339⟩,⟨(R Z559 u79 79),Z1395,(R u115 Z2630 115),Z3739⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),(R u127 Z2847 127),Z3914⟩,⟨Z1051,Z2007,Z3124,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4040 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,Z2025,(R u63 Z3135 63)⟩,⟨Z333,Z1235,Z2299,Z3424⟩,⟨Z597,(R u124 Z1424 124),(R (R u115 Z2641 115) u123 123),Z3761⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1736 98),Z2862,Z3921⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4064,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),Z2052,Z3198⟩,⟨Z394,Z1282,Z2370,Z3505⟩,⟨(R u15 Z630 15),Z1479,Z2703,Z3816⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R Z2911 u128 128),Z3942⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4107 u39 39),(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1154 u31 31),(R u107 Z2093 107),(R u63 Z3235 63)⟩,⟨(R u65 Z437 65),(R u82 Z1332 82),Z2446,Z3602⟩,⟨Z713,Z1507,Z2755,Z3854⟩,⟨(R u115 Z961 115),Z1894,(R Z2960 u123 123),Z3985⟩⟩,⟨⟨⟨Z281,Z4138,Z281,Z281⟩,Z1197,(R u98 Z2161 98),(R u63 Z3274 63)⟩,⟨(R u15 Z517 15),(R Z1366 u31 31),(R u34 (R u18 Z2557 18) 34),Z3670⟩,⟨(R u15 Z779 15),(R Z1548 u96 96),Z2805,Z3886⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),Z3010,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4046,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,Z2031,(R u63 Z3139 63)⟩,⟨(R Z347 u79 79),Z1254,Z2330,Z3460⟩,⟨Z612,(R u124 Z1436 124),(R (R u115 Z2645 115) u123 123),Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),Z2880,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4072 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1119 82),Z2056,Z3209⟩,⟨Z401,(R u18 Z1290 18),(R Z2376 u109 109),Z3536⟩,⟨(R u15 Z634 15),Z1493,Z2724,Z3829⟩,⟨(R u82 Z914 82),(R u98 Z1829 98),Z2928,(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4113 u39 39),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1167,Z2117,(R u63 Z3242 63)⟩,⟨(R u65 Z447 65),Z1344,Z2465,Z3615⟩,⟨Z720,Z1514,Z2778,Z3866⟩,⟨Z970,(R (R Z1904 u97 97) u109 109),Z2965,(R Z3993 u39 39)⟩⟩,⟨⟨⟨Z288,Z4146,Z288,Z288⟩,Z1211,(R u107 Z2209 107),Z3321⟩,⟨(R Z536 u43 43),Z1375,(R u98 (R u82 Z2583 82) 98),Z3725⟩,⟨(R u15 Z783 15),Z1617,(R u63 Z2821 63),Z3901⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R u124 Z3112 124),(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4053 u39 39),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1077 18),Z2041,(R u127 Z3154 127)⟩,⟨(R Z352 u79 79),Z1265,Z2338,Z3465⟩,⟨(R Z616 u108 108),Z1452,(R u124 (R u115 Z2678 115) 124),Z3794⟩,⟨(R u82 (R u65 Z862 65) 82),Z1779,Z2885,Z3931⟩⟩,⟨⟨⟨Z185,(R Z4078 u96 96),Z185,Z185⟩,Z1129,Z2060,Z3223⟩,⟨Z405,(R u18 Z1306 18),(R Z2380 u109 109),Z3572⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1497 u95 95),Z2743,Z3835⟩,⟨Z934,(R Z1850 u108 108),Z2938,Z3953⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4128 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1180 u95 95),(R u34 Z2131 34),(R u127 Z3255 127)⟩,⟨Z455,Z1351,(R (R Z2486 u108 108) u128 128),Z3620⟩,⟨(R u15 Z735 15),Z1532,Z2787,Z3875⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R u124 Z2992 124),Z3999⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4152,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1218,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3333⟩,⟨(R u107 Z548 107),(R (R Z1392 u95 95) u123 123),(R u115 Z2623 115),Z3733⟩,⟨(R u15 Z787 15),(R Z1631 u31 31),(R u127 Z2841 127),(R Z3908 u109 109)⟩,⟨Z1038,Z1988,(R u124 (R (R Z3121 u108 108) u123 123) 124),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1094 18),Z2045,(R Z3175 u109 109)⟩,⟨Z380,Z1273,Z2345,Z3493⟩,⟨(R u15 Z620 15),(R Z1470 u31 31),(R u124 (R u115 Z2682 115) 124),Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),(R u115 Z1791 115),(R Z2906 u128 128),Z3936⟩⟩,⟨⟨⟨Z194,Z4101,Z194,Z194⟩,Z1139,Z2064,(R Z3227 u128 128)⟩,⟨(R u1 Z420 1),(R u82 Z1322 82),(R u63 (R u15 Z2398 15) 63),Z3589⟩,⟨Z694,Z1501,Z2749,Z3848⟩,⟨(R u115 Z950 115),(R Z1875 u39 39),Z2955,Z3958⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4133,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1187,(R u98 Z2148 98),(R u63 Z3267 63)⟩,⟨(R Z509 u66 66),Z1361,(R Z2512 u51 51),Z3639⟩,⟨(R (R u15 Z749 15) u31 31),Z1536,Z2795,Z3882⟩,⟨(R u18 Z986 18),(R u34 Z1922 34),Z2998,Z4009⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4162,(R Z323 u39 39),(R Z323 u39 39)⟩,(R Z1230 u96 96),Z2236,Z3341⟩,⟨Z565,Z1399,(R u115 Z2632 115),Z3741⟩,⟨Z816,(R u34 Z1719 34),(R u127 (R u115 Z2849 115) 127),Z3915⟩,⟨Z1052,Z2008,(R u63 Z3125 63),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z2026,(R u63 Z3136 63)⟩,⟨Z336,Z1236,Z2300,Z3452⟩,⟨Z599,Z1428,(R (R u115 Z2642 115) u123 123),Z3762⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1737 98),Z2863,Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4067 u39 39) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),Z2053,Z3199⟩,⟨Z395,Z1285,Z2371,Z3521⟩,⟨(R u15 Z631 15),Z1480,Z2710,Z3823⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z2912,Z3943⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4109 u39 39),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1155 u31 31),(R u107 Z2094 107),(R u63 Z3237 63)⟩,⟨(R u65 Z440 65),(R u82 Z1334 82),Z2458,Z3603⟩,⟨Z716,Z1509,Z2756,Z3855⟩,⟨(R u115 Z962 115),(R (R Z1899 u97 97) u109 109),(R Z2961 u123 123),Z3986⟩⟩,⟨⟨⟨Z282,Z4140,Z282,Z282⟩,Z1198,(R u98 Z2163 98),Z3317⟩,⟨(R u15 Z518 15),(R Z1367 u31 31),(R u34 (R u18 Z2560 18) 34),Z3696⟩,⟨(R u15 Z780 15),(R Z1549 u96 96),Z2806,Z3895⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),Z3016,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1072,(R Z2034 u39 39),(R u63 Z3140 63)⟩,⟨(R Z348 u79 79),Z1259,Z2331,Z3462⟩,⟨(R Z613 u108 108),(R u124 Z1440 124),(R (R u115 Z2646 115) u123 123),Z3767⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2881,Z3926⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4074 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1120 82),Z2057,Z3220⟩,⟨Z402,(R u18 Z1296 18),(R Z2377 u109 109),Z3540⟩,⟨Z650,(R Z1494 u95 95),Z2732,Z3830⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),Z2933,(R Z3949 u39 39)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4124 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1176 u95 95),(R u34 Z2119 34),(R u63 Z3244 63)⟩,⟨(R u65 Z449 65),Z1345,Z2476,Z3617⟩,⟨Z721,Z1515,Z2781,Z3868⟩,⟨(R u18 Z971 18),Z1905,Z2971,(R Z3994 u39 39)⟩⟩,⟨⟨⟨Z289,Z4147,Z289,Z289⟩,Z1212,(R u107 Z2211 107),Z3325⟩,⟨Z541,Z1381,(R u98 (R u82 Z2586 82) 98),Z3726⟩,⟨(R u15 Z784 15),(R Z1628 u31 31),(R u127 Z2834 127),Z3902⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R (R u124 (R (R Z3118 u108 108) u123 123) 124) u128 128),(R Z4022 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4055 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),Z2042,(R u127 Z3161 127)⟩,⟨Z353,Z1267,Z2339,Z3467⟩,⟨(R Z617 u108 108),Z1453,(R u115 Z2679 115),Z3799⟩,⟨(R u82 (R u65 Z864 65) 82),(R u115 (R u107 Z1780 107) 115),Z2897,Z3932⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4079 u39 39),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1132,Z2061,(R Z3224 u128 128)⟩,⟨Z406,(R u18 Z1308 18),Z2382,Z3575⟩,⟨(R (R Z668 u79 79) u109 109),Z1498,Z2745,Z3837⟩,⟨(R Z940 u51 51),Z1852,Z2946,Z3954⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4129 u109 109),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1181 u95 95),(R u34 Z2132 34),(R u127 Z3260 127)⟩,⟨Z486,Z1355,(R (R Z2487 u108 108) u128 128),Z3632⟩,⟨(R (R u15 Z745 15) u31 31),Z1533,Z2788,Z3879⟩,⟨(R u18 Z983 18),(R u34 Z1912 34),(R u124 Z2994 124),Z4000⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4158,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1224,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3335⟩,⟨(R u107 Z554 107),(R (R Z1393 u95 95) u123 123),(R u115 Z2624 115),Z3735⟩,⟨Z796,(R u34 (R u1 Z1666 1) 34),(R u127 (R u115 Z2843 115) 127),Z3909⟩,⟨Z1046,Z2005,(R (R u124 (R (R Z3122 u108 108) u123 123) 124) u128 128),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1103 82),Z2046,Z3177⟩,⟨Z384,Z1274,Z2367,Z3495⟩,⟨(R u15 Z621 15),(R Z1471 u31 31),(R u124 Z2690 124),Z3806⟩,⟨(R u82 Z901 82),(R u115 (R u107 Z1792 107) 115),(R Z2907 u128 128),Z3937⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4104 u39 39) u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1145,Z2070,(R Z3229 u128 128)⟩,⟨(R u1 Z421 1),(R u82 Z1323 82),(R u127 (R u107 Z2414 107) 127),Z3591⟩,⟨Z695,Z1502,Z2750,Z3849⟩,⟨(R u115 Z952 115),Z1881,Z2957,Z3960⟩⟩,⟨⟨⟨Z244,Z4134,Z244,Z244⟩,Z1190,(R u98 Z2151 98),(R u63 Z3268 63)⟩,⟨(R Z510 u66 66),(R Z1362 u31 31),(R u115 Z2525 115),Z3641⟩,⟨(R (R u15 Z750 15) u31 31),Z1545,Z2799,Z3883⟩,⟨(R u82 Z997 82),(R u98 Z1932 98),(R u124 Z3003 124),Z4010⟩⟩,⟨⟨⟨Z329,Z4164,Z329,Z329⟩,(R Z1232 u96 96),Z2241,Z3385⟩,⟨Z574,Z1400,(R u115 Z2633 115),Z3756⟩,⟨Z818,(R u34 Z1723 34),(R u127 (R u115 Z2850 115) 127),Z3917⟩,⟨Z1053,Z2009,(R u63 Z3126 63),Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
