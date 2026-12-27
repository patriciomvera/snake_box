import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2550710 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3211609) (lf 155655) (lf 155655)) (lf 8117288054694580748428) (lf 94300641405253634983526424) (lf 14832853205)) (node (node (lf 15944059559947) (lf 100065759117336) (lf 15944059559947) (lf 15944059559947)) (lf 1466531) (lf 1876173) (lf 1071986469458690250)) (node (node (lf 1204243) (lf 15704342563) (lf 1204243) (lf 1204243)) (lf 3020251149) (lf 15906513101) (lf 16443416757)) (node (node (lf 84628054144109948558278664) (lf 16643981379) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132504104607913) (lf 16443416787) (lf 3375389))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (lf 720663361889681550) (lf 102816283967642) (lf 12986944727638820388896)) (node (node (lf 17043571204107) (lf 95667980976156) (lf 17043571204107) (lf 17043571204107)) (lf 1368103) (lf 7047094345) (lf 16175177901)) (node (node (lf 14161240211) (lf 11677777966) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488486540) (lf 8781650092566125297862) (lf 16712106216)) (node (node (lf 17044376608779) (lf 133055537627226) (lf 17044376608779) (lf 17044376608779)) (lf 100617462112403) (lf 14161600663) (lf 3162407))) (node (node (node (lf 9740205152083657170950) (lf 3482023) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 53330676293663) (lf 12685107373) (lf 2007269)) (node (node (lf 113809185431687) (lf 10940039198) (lf 113809185431687) (lf 113809185431687)) (lf 3288670217) (lf 50033081294923) (lf 132507192107241)) (node (node (lf 954862087519248530) (lf 133053121708086) (lf 954862087519248530) (lf 954862087519248530)) (lf 131403384971407) (lf 53331750363153) (lf 3187075)) (node (node (lf 102815008792731) (lf 16643981413) (lf 102815008792731) (lf 102815008792731)) (lf 3825639445) (lf 14564368537) (lf 3522875))) (node (node (node (lf 5033287691) (lf 100065222246416) (lf 5033287691) (lf 5033287691)) (lf 106113677910161) (lf 106115489988768) (lf 132506789159081)) (node (node (lf 7600842271574514024582) (lf 11678277678) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 102816082665643) (lf 1053962173398221003) (lf 134706483716275)) (node (node (lf 10268893319) (lf 119859653066816) (lf 10268893319) (lf 10268893319)) (lf 35737416572945) (lf 12470512450370236071954) (lf 3293453)) (node (lf 8043618172539944263826) (lf 100617327796375) (lf 121510733439131) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (lf 8117414157133615890572) (lf 1414163272303001642) (lf 14832853149)) (node (node (lf 86321394720907) (lf 113259898847256) (lf 86321394720907) (lf 86321394720907)) (lf 368681) (lf 56630151028807) (lf 1071985919098699946)) (node (node (lf 1812127763) (lf 16241279011) (lf 1812127763) (lf 1812127763)) (lf 7315267629) (lf 15906480269) (lf 991287)) (node (node (lf 88520954929301) (lf 15369617486) (lf 88520954929301) (lf 88520954929301)) (lf 8855301943827497320616) (lf 14564368533) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (lf 999887088878010510) (lf 35738222026781) (lf 12986944727638820388896)) (node (node (lf 43433863553039) (lf 10469531676) (lf 43433863553039) (lf 43433863553039)) (lf 100617059377319) (lf 14027399367) (lf 16175194347)) (node (node (lf 15944596496403) (lf 136351119769646) (lf 15944596496403) (lf 15944596496403)) (lf 1360113478899417126) (lf 8781650092566125265038) (lf 16443613405)) (node (node (lf 32437539397643) (lf 835680) (lf 32437539397643) (lf 32437539397643)) (lf 102816619585683) (lf 122060287918230) (lf 3440943))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (lf 35736342732817) (lf 106115557073053) (lf 6913024071)) (node (node (lf 96217938911371) (lf 105563719991326) (lf 96217938911371) (lf 96217938911371)) (lf 11342766217) (lf 99739700883462732043010058) (lf 132506789224625)) (node (node (lf 17044108140551) (lf 113262180548666) (lf 17044108140551) (lf 17044108140551)) (lf 1071953480082866318) (lf 114912858316945) (lf 3293443)) (node (node (lf 102814874558603) (lf 16241279078) (lf 102814874558603) (lf 102814874558603)) (lf 12148170901) (lf 136903762026649) (lf 3375425))) (node (node (node (lf 9597722763) (lf 119856431841296) (lf 9597722763) (lf 9597722763)) (lf 106113677861009) (lf 12953452704) (lf 1925227)) (node (node (lf 82209907429036952849072136) (lf 12483584058) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 129205167038635) (lf 1679437) (lf 134156727763122)) (node (node (lf 12282159251) (lf 12885737536) (lf 12282159251) (lf 12282159251)) (lf 97318524526737) (lf 16309248211) (lf 3490065)) (node (lf 1286173) (lf 100617260679318) (lf 8191345281055680184474) (lf 3162443)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 1288047087694561294) (lf 103916399648939) (lf 1827035)) (node (node (lf 95118293082253) (lf 10201382936) (lf 95118293082253) (lf 95118293082253)) (lf 1482915) (lf 13893181639) (lf 13429720636300764741676)) (node (node (lf 10134659219) (lf 100067235512366) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 1504246261309063238) (lf 2039929)) (node (node (lf 720660063086346376) (lf 133054732320846) (lf 720660063086346376) (lf 720660063086346376)) (lf 8855301943827363070096) (lf 9003002018649834406036) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3457387) (lf 11208351879) (lf 11208351879)) (lf 18144022470673) (lf 11658617006051033448476) (lf 133056209641634)) (node (node (lf 43432789794823) (lf 10469810204) (lf 43432789794823) (lf 43432789794823)) (lf 783718705347707014) (lf 14564335817) (lf 16040943791)) (node (node (lf 46731190542357) (lf 113261912113206) (lf 46731190542357) (lf 46731190542357)) (lf 97318524510375) (lf 53331750412361) (lf 16376496348)) (node (node (lf 32437673615371) (lf 16643981408) (lf 32437673615371) (lf 32437673615371)) (lf 6863008549520194945170) (lf 1777753) (lf 3162419))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (lf 53328528744465) (lf 12684992669) (lf 1908841)) (node (node (lf 113810124955783) (lf 10603986974) (lf 113810124955783) (lf 113810124955783)) (lf 15637749897) (lf 113813212455051) (lf 1085498367650955440)) (node (node (lf 10256632912558071889926) (lf 15369453626) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 35737416622125) (lf 132505178579089) (lf 3514795)) (node (node (lf 120407194820755) (lf 136355146301546) (lf 120407194820755) (lf 120407194820755)) (lf 16443154581) (lf 51133398212635) (lf 3522881))) (node (node (node (lf 10403045515) (lf 128652524994576) (lf 10403045515) (lf 10403045515)) (lf 864779649745617040) (lf 811075) (lf 1630362445917470762)) (node (node (lf 114910844559497) (lf 13825761358) (lf 114910844559497) (lf 114910844559497)) (lf 129205167022219) (lf 5436448781) (lf 16712114419)) (node (node (lf 12282159239) (lf 136352327729216) (lf 12282159239) (lf 12282159239)) (lf 132503030849705) (lf 1089990970819895442) (lf 3162391)) (node (lf 85837127663781805736280084) (lf 35737953558569) (lf 999919527894007962) (lf 3408207)))) (node (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (lf 122606352326811) (lf 846779546229620890) (lf 1826975)) (node (node (lf 918828891648401546) (lf 136349643374616) (lf 918828891648401546) (lf 918828891648401546)) (lf 1482925) (lf 1646665) (lf 132507057873069)) (node (node (lf 10403111059) (lf 113261375242286) (lf 10403111059) (lf 10403111059)) (lf 11879686285) (lf 131405666967751) (lf 66527500640313)) (node (node (lf 972865490711134344) (lf 15369715802) (lf 972865490711134344) (lf 972865490711134344)) (lf 63225878470707) (lf 14967054487) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (lf 35736342749209) (lf 12953559227) (lf 958565)) (node (node (lf 96216999387275) (lf 131951865233436) (lf 96216999387275) (lf 96216999387275)) (lf 3825541159) (lf 14564270217) (lf 1657386792527921232)) (node (node (lf 117108257235091) (lf 15369420854) (lf 117108257235091) (lf 117108257235091)) (lf 131403519221927) (lf 62127843434513) (lf 134156258083004)) (node (node (lf 50031738707979) (lf 16107044965) (lf 50031738707979) (lf 50031738707979)) (lf 3825639475) (lf 53332287234073) (lf 3359035))) (node (node (node (lf 1138699) (lf 85771570872336) (lf 1138699) (lf 1138699)) (lf 88521357631633) (lf 1441187618913452064) (lf 66528037642313)) (node (node (lf 7600770206283894702214) (lf 128653464518686) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 58827026571307) (lf 129207314800843) (lf 7718330419)) (node (node (lf 87421443301511) (lf 133053390143546) (lf 87421443301511) (lf 87421443301511)) (lf 62126769446959) (lf 1080978823225868432) (lf 3211529)) (node (lf 120409073868947) (lf 31339772698647) (lf 1558295504352788506) (lf 3227973))) (node (node (node (lf 13624369291) (lf 85772107743256) (lf 13624369291) (lf 13624369291)) (lf 417827) (lf 1679561) (lf 130307900334251)) (node (node (lf 7674638247921714299016) (lf 1335392) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8633913990596238000266) (lf 14832738507) (lf 16443662517)) (node (node (lf 48932092846103) (lf 835651) (lf 48932092846103) (lf 48932092846103)) (lf 106114751766673) (lf 5973385237) (lf 3424537)) (node (lf 121506572230805) (lf 66524816023605) (lf 53332555816989) (lf 3211601))))) (node (node (node (node (node (lf 286727) (lf 3277145) (lf 286727) (lf 286727)) (lf 8117414157133615939732) (lf 1531963) (lf 121510733455517)) (node (node (lf 24740957921293) (lf 102264782405656) (lf 24740957921293) (lf 24740957921293)) (lf 1859747) (lf 1876181) (lf 1071986469458690218)) (node (node (lf 1543675923) (lf 15704809578) (lf 1543675923) (lf 1543675923)) (lf 7315234859) (lf 14027432077) (lf 9150688575524852891828)) (node (node (lf 84628054252200188107210772) (lf 119860592590926) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132503030800529) (lf 14295916693) (lf 3391773))) (node (node (node (lf 2617434119) (lf 3359079) (lf 2617434119) (lf 2617434119)) (lf 8191075032088930599054) (lf 1548349) (lf 1585320401323098144)) (node (node (lf 25839664226315) (lf 100066027552796) (lf 25839664226315) (lf 25839664226315)) (lf 56628003282983) (lf 7047159881) (lf 132507057627309)) (node (node (lf 14161436819) (lf 128654538260526) (lf 14161436819) (lf 14161436819)) (lf 1433647) (lf 8191291231262545068174) (lf 16712106200)) (node (node (lf 32437673631771) (lf 136354072559706) (lf 32437673631771) (lf 32437673631771)) (lf 133602945179827) (lf 14966907031) (lf 3211559))) (node (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (lf 18143888220177) (lf 12685107357) (lf 7047274595)) (node (node (lf 96217938927759) (lf 95668115193886) (lf 96217938927759) (lf 96217938927759)) (lf 3825541129) (lf 58829174317131) (lf 132507192107185)) (node (node (lf 954862087519273109) (lf 136351656640566) (lf 954862087519273109) (lf 954862087519273109)) (lf 131403384938639) (lf 62128917192721) (lf 3195139)) (node (node (lf 120407194837147) (lf 16644874360) (lf 120407194837147) (lf 120407194837147)) (lf 4094074901) (lf 16711885001) (lf 3277117))) (node (node (node (lf 2885902347) (lf 102264245534736) (lf 2885902347) (lf 2885902347)) (lf 88521223381137) (lf 12953551024) (lf 136904835670185)) (node (node (lf 1187857) (lf 12214255651) (lf 1187857) (lf 1187857)) (lf 96218878664843) (lf 981897982156300426) (lf 134706483585203)) (node (node (lf 12282175639) (lf 12885688384) (lf 12282175639) (lf 12282175639)) (lf 62126769446953) (lf 14698586323) (lf 3162383)) (node (lf 8043618172539944263818) (lf 100617260679318) (lf 121510733373595) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (lf 1302559) (lf 1414163272303001626) (lf 14832803997)) (node (node (lf 95117487743115) (lf 119856968712216) (lf 95117487743115) (lf 95117487743115)) (lf 10773348927599370633250) (lf 56630151012359) (lf 1941613)) (node (node (lf 5570224147) (lf 16241680498) (lf 5570224147) (lf 5570224147)) (lf 4094009357) (lf 8707854109071898132620) (lf 942183)) (node (node (lf 119307817394327) (lf 13825261646) (lf 119307817394327) (lf 119307817394327)) (lf 8855234388183685070992) (lf 16443482325) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (lf 999886538786652302) (lf 33539064504349) (lf 1859683)) (node (node (lf 25840603750411) (lf 113260167282716) (lf 25840603750411) (lf 25840603750411)) (lf 96218610196615) (lf 14564270279) (lf 16175194319)) (node (node (lf 29138736029715) (lf 102266795671606) (lf 29138736029715) (lf 29138736029715)) (lf 1360113478899417102) (lf 8781650092016033906830) (lf 16443613373)) (node (node (lf 50031738724379) (lf 15704342624) (lf 50031738724379) (lf 50031738724379)) (lf 133603213631667) (lf 118761350283414) (lf 3457327))) (node (node (node (lf 110512261111943) (lf 3424633) (lf 110512261111943) (lf 110512261111943)) (lf 53328528777233) (lf 12953559213) (lf 6913024039)) (node (node (lf 113810124955787) (lf 10603749406) (lf 113810124955787) (lf 113810124955787)) (lf 15637749927) (lf 99740291233316286277107722) (lf 1085498367919587536)) (node (node (lf 30238650343447) (lf 119859250413626) (lf 30238650343447) (lf 30238650343447)) (lf 1071953480082833550) (lf 132505178595529) (lf 3326211)) (node (node (lf 120407060603019) (lf 16643981414) (lf 120407060603019) (lf 120407060603019)) (lf 16443154611) (lf 136903761928345) (lf 3440961))) (node (node (node (lf 10403029131) (lf 9664462864) (lf 10403029131) (lf 10403029131)) (lf 725166411895472272) (lf 581699) (lf 59930565173291)) (node (node (lf 114908697059469) (lf 12886237248) (lf 114908697059469) (lf 114908697059469)) (lf 102816082649227) (lf 6241755211) (lf 133605831098546)) (node (node (lf 100615985488007) (lf 128655746220096) (lf 100615985488007) (lf 100615985488007)) (lf 132503030849709) (lf 14698569875) (lf 3522833)) (node (lf 51131384569883) (lf 12282282134) (lf 999920078253867162) (lf 3293515)))) (node (node (node (node (lf 89070240874630) (lf 3375457) (lf 89070240874630) (lf 89070240874630)) (lf 1288046537603203086) (lf 103916399648923) (lf 14967070927)) (node (node (lf 112710479126669) (lf 128653061865496) (lf 112710479126669) (lf 112710479126669)) (lf 1417385) (lf 13490512007) (lf 13429734148748914294828)) (node (node (lf 10403094675) (lf 102266258800686) (lf 10403094675) (lf 10403094675)) (lf 11611234445) (lf 1504246261309063182) (lf 8121032793)) (node (node (lf 7969714099905612644488) (lf 136353267253326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1466419) (lf 14967054547) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3506539) (lf 13355835527) (lf 13355835527)) (lf 35736342749213) (lf 106115557187765) (lf 827491)) (node (node (lf 43433863667727) (lf 15369207836) (lf 43433863667727) (lf 43433863667727)) (lf 819750800901554310) (lf 15638077641) (lf 16040714415)) (node (node (lf 46732801155093) (lf 119858981978166) (lf 46732801155093) (lf 46732801155093)) (lf 97318524510351) (lf 62127843434569) (lf 16376496316)) (node (node (lf 50029859659787) (lf 835685) (lf 50029859659787) (lf 50029859659787)) (lf 8929043885775664726162) (lf 66526963769429) (lf 3277107))) (node (node (node (lf 900803498022609030) (lf 3416479) (lf 900803498022609030) (lf 900803498022609030)) (lf 53330676293657) (lf 7084401006900703232156) (lf 66528037642343)) (node (node (lf 113811198697607) (lf 10604027934) (lf 113811198697607) (lf 113811198697607)) (lf 1044931881915957384) (lf 129207314784459) (lf 1085497268139327664)) (node (node (lf 87421443301523) (lf 12483084346) (lf 87421443301523) (lf 87421443301523)) (lf 26941189365777) (lf 132505178546321) (lf 3547567)) (node (node (lf 102815008776331) (lf 133057014022256) (lf 102815008776331) (lf 102815008776331)) (lf 1098981675319574676) (lf 1558296054712647754) (lf 3547567))) (node (node (node (lf 11476787339) (lf 131951059927056) (lf 11476787339) (lf 11476787339)) (lf 864779649611399312) (lf 630857) (lf 1630362445917274154)) (node (node (lf 114910844690577) (lf 14630469667) (lf 114910844690577) (lf 114910844690577)) (lf 6862972516324592599178) (lf 7315628109) (lf 136905641320661)) (node (node (lf 6715326495144419672198) (lf 13825065027) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751783057) (lf 1744981) (lf 3211543)) (node (lf 85837127663781805736280076) (lf 35737953558553) (lf 1810525) (lf 3457359)))) (node (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (lf 88521357582479) (lf 103366643826858) (lf 14966972575)) (node (node (lf 918828892453707914) (lf 86871887822876) (lf 918828892453707914) (lf 918828892453707914)) (lf 1876141) (lf 5973286983) (lf 15906726093)) (node (node (lf 12013723795) (lf 119858445107246) (lf 12013723795) (lf 12013723795)) (lf 15906250925) (lf 114912858267791) (lf 13872496542763149099064)) (node (node (lf 972865490711117960) (lf 14630568026) (lf 972865490711117960) (lf 972865490711117960)) (lf 63225878437907) (lf 14564253847) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 53328528793625) (lf 103916399665309) (lf 1876195)) (node (node (lf 113809185431691) (lf 133051376877596) (lf 113809185431691) (lf 113809185431691)) (lf 2751782921) (lf 15638012041) (lf 1657386792527921200)) (node (node (lf 99516339658901) (lf 12214648886) (lf 99516339658901) (lf 99516339658901)) (lf 131403519221903) (lf 62128917192781) (lf 1958111)) (node (node (lf 85232590957988797898440714) (lf 16108003440) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 4094074931) (lf 66526963769369) (lf 3391803))) (node (node (node (lf 1812045835) (lf 86871082516496) (lf 1812045835) (lf 1812045835)) (lf 106113677910173) (lf 1441187618913386528) (lf 108807751456828358694338600)) (node (node (lf 7600842263877932630150) (lf 131951999451166) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 32438747488267) (lf 120410416439435) (lf 7718199347)) (node (node (lf 100615985504407) (lf 136351925076026) (lf 100615985504407) (lf 100615985504407)) (lf 62125695688721) (lf 1728595) (lf 3227913)) (node (lf 120409073868939) (lf 3825655847) (lf 122610379350219) (lf 3260741))) (node (node (node (lf 13624500363) (lf 86871619387416) (lf 13624500363) (lf 13624500363)) (lf 811043) (lf 1745097) (lf 130307900137643)) (node (node (lf 7674638256168252850316) (lf 1876131) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1417261) (lf 15906480331) (lf 16712114389)) (node (node (lf 31337759285257) (lf 15704342595) (lf 31337759285257) (lf 31337759285257)) (lf 132504104607917) (lf 6241820693) (lf 3522841)) (node (lf 103914654638229) (lf 35737953443865) (lf 53332555767837) (lf 3162451))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3359067) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8117414157133615939724) (lf 33539064422427) (lf 14832853197)) (node (node (lf 9887797121270329483274) (lf 105563317338136) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 368675) (lf 125358554317000) (lf 1071986469458493610)) (node (node (lf 1812111379) (lf 16107044899) (lf 1812111379) (lf 1812111379)) (lf 4094042157) (lf 15906611405) (lf 991347)) (node (node (lf 84628054252200188107210760) (lf 13825212494) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132504104607889) (lf 14832836821) (lf 3490077))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (lf 999887088878043286) (lf 35738222026805) (lf 1585320401323032608)) (node (node (lf 25840603766799) (lf 102265050841116) (lf 25840603766799) (lf 25840603766799)) (lf 56628540203047) (lf 5973286921) (lf 15906480301)) (node (node (lf 7748434236364146507923) (lf 131953073193006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941189349391) (lf 8781587041621250719886) (lf 136905574121688)) (node (node (lf 50029859676187) (lf 827488) (lf 50029859676187) (lf 50029859676187)) (lf 102816485367955) (lf 122060287918278) (lf 3359023))) (node (node (node (lf 92918464454791) (lf 3539313) (lf 92918464454791) (lf 92918464454791)) (lf 35736342732825) (lf 106115557138589) (lf 7047274567)) (node (node (lf 113810124972175) (lf 100066161770526) (lf 113810124972175) (lf 113810124972175)) (lf 7046897705) (lf 58829979639883) (lf 132507057856721)) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (lf 792729753094504590) (lf 101553901283135817486237712) (lf 3227907)) (node (node (lf 102814874558611) (lf 15704342630) (lf 102814874558611) (lf 102814874558611)) (lf 93091568025198314593337364) (lf 14564270233) (lf 3326269))) (node (node (node (lf 5033385995) (lf 105562780467216) (lf 5033385995) (lf 5033385995)) (lf 106113677893785) (lf 12953551008) (lf 1080992018976014504)) (node (node (lf 26939175854093) (lf 12215148598) (lf 26939175854093) (lf 26939175854093)) (lf 129204361732267) (lf 1053955576194228362) (lf 134156727894226)) (node (node (lf 100615985488019) (lf 12885729344) (lf 100615985488019) (lf 100615985488019)) (lf 62126769446929) (lf 16309199059) (lf 3375377)) (node (lf 8043618171440365453450) (lf 12282380454) (lf 122610245001371) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (lf 1288047087694594070) (lf 1414163272302936090) (lf 14832738461)) (node (node (lf 112709673787531) (lf 10201333784) (lf 112709673787531) (lf 112709673787531)) (lf 1384611) (lf 12027628456416746422278) (lf 62129722712141)) (node (node (lf 5570453523) (lf 16643981347) (lf 5570453523) (lf 5570453523)) (lf 7315365933) (lf 1695823) (lf 942135)) (node (node (lf 119307280507017) (lf 128656685744206) (lf 119307280507017) (lf 119307280507017)) (lf 8855301943827497320592) (lf 14832803989) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3359083) (lf 13355786375) (lf 13355786375)) (lf 1318945) (lf 35738221977629) (lf 106994141352965631956762658)) (node (node (lf 43432789794827) (lf 119857237147676) (lf 43432789794827) (lf 43432789794827)) (lf 100616656707719) (lf 15638012103) (lf 16175194287)) (node (node (lf 46730922074131) (lf 105565330604086) (lf 46730922074131) (lf 46730922074131)) (lf 1360113478899384334) (lf 1712209) (lf 16443482301)) (node (node (lf 32437673615379) (lf 16107044960) (lf 32437673615379) (lf 32437673615379)) (lf 133602945163411) (lf 122060287819926) (lf 3506479))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (lf 53330676293661) (lf 12953559197) (lf 6912794663)) (node (node (lf 113811198697611) (lf 113260301500446) (lf 113811198697611) (lf 113811198697611)) (lf 11879653513) (lf 120410416455883) (lf 1085498367919587504)) (node (node (lf 30238650327059) (lf 12483035194) (lf 30238650327059) (lf 30238650327059)) (lf 1071952929991475342) (lf 114912858284177) (lf 3350935)) (node (node (lf 120409073885339) (lf 131957099724906) (lf 120409073885339) (lf 120409073885339)) (lf 12685058197) (lf 1117012018828214424) (lf 3473729))) (node (node (node (lf 11476770955) (lf 15369109520) (lf 11476770955) (lf 11476770955)) (lf 864779649745649816) (lf 614467) (lf 59930564976683)) (node (node (lf 97316510998665) (lf 1335363) (lf 97316510998665) (lf 97316510998665)) (lf 129205167055019) (lf 5167996941) (lf 2007157)) (node (node (lf 10671546503) (lf 131954281152576) (lf 10671546503) (lf 10671546503)) (lf 106114751783081) (lf 16309182611) (lf 3424531)) (node (lf 51131384569877) (lf 100617260679318) (lf 999920078253801626) (lf 3342667)))) (node (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (lf 88521357615255) (lf 103916399583387) (lf 14967070879)) (node (node (lf 112711552868493) (lf 131951596797976) (lf 112711552868493) (lf 112711552868493)) (lf 1482921) (lf 13893165191) (lf 16175177963)) (node (node (lf 12013707411) (lf 105564793733166) (lf 12013707411) (lf 12013707411)) (lf 15906218155) (lf 1504246261309030414) (lf 8121032761)) (node (node (lf 972865490711134356) (lf 14630518874) (lf 972865490711134356) (lf 972865490711134356)) (lf 63225878454323) (lf 14564352199) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3539307) (lf 11208417415) (lf 11208417415)) (lf 53328528793629) (lf 106115557187757) (lf 860261)) (node (node (lf 81605370723237347941498886) (lf 10469818396) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1384489) (lf 14027399305) (lf 1080995317913600174)) (node (node (lf 10182981059645284720658) (lf 12214599734) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 131403519221931) (lf 62128917192783) (lf 16376365244)) (node (node (lf 50031738740763) (lf 1876070) (lf 50031738740763) (lf 50031738740763)) (lf 8929061900174174208146) (lf 53332287332377) (lf 3473717))) (node (node (node (lf 900812294115631238) (lf 3383707) (lf 900812294115631238) (lf 900812294115631238)) (lf 53330676293649) (lf 1581121) (lf 62129454243913)) (node (node (lf 113811198828687) (lf 15369224222) (lf 113811198828687) (lf 113811198828687)) (lf 1400875) (lf 120410282221707) (lf 1990771)) (node (node (lf 100615582834835) (lf 128655343566906) (lf 100615582834835) (lf 100615582834835)) (lf 35737416622121) (lf 1080978823360118984) (lf 3383707)) (node (node (lf 120407194820747) (lf 136355548954736) (lf 120407194820747) (lf 120407194820747)) (lf 1499191) (lf 1558296054712647706) (lf 3178821))) (node (node (node (lf 13624270987) (lf 133050571571216) (lf 13624270987) (lf 13624270987)) (lf 319523) (lf 696397) (lf 1630361895557480490)) (node (node (lf 6493974569610265067656) (lf 14631067738) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8633913991695816810658) (lf 6241755149) (lf 136905641320629)) (node (node (lf 1253401) (lf 14630469699) (lf 1253401) (lf 1253401)) (lf 132504104607919) (lf 5973385299) (lf 3277079)) (node (lf 121506840682651) (lf 66524816023607) (lf 53332555817045) (lf 3490127)))) (node (node (node (node (lf 1543626759) (lf 3514795) (lf 1543626759) (lf 1543626759)) (lf 122606352326807) (lf 103366643826842) (lf 53332555800657)) (node (node (lf 918828892453732493) (lf 10469269532) (lf 918828892453732493) (lf 918828892453732493)) (lf 1876149) (lf 4899528713) (lf 15906726061)) (node (node (lf 14161207443) (lf 11677728814) (lf 14161207443) (lf 14161207443)) (lf 15906349229) (lf 113813078204559) (lf 136905641238745)) (node (node (lf 1269787) (lf 128657491050586) (lf 1269787) (lf 1269787)) (lf 92487031301390908245950482) (lf 14967005383) (lf 3309861))) (node (node (node (lf 13745036271623) (lf 3375473) (lf 13745036271623) (lf 13745036271623)) (lf 35736342749201) (lf 12685107381) (lf 1908965)) (node (node (lf 87420906365063) (lf 136349911810076) (lf 87420906365063) (lf 87420906365063)) (lf 7046766631) (lf 8560262142083443769480) (lf 1657386792527724592)) (node (node (lf 117108525703317) (lf 128655075131446) (lf 117108525703317) (lf 117108525703317)) (lf 96218744414351) (lf 53331750395921) (lf 1949918)) (node (node (lf 87421711769747) (lf 16241279077) (lf 87421711769747) (lf 87421711769747)) (lf 3557187605) (lf 12691900403601361141784) (lf 3473723))) (node (node (node (lf 1812062219) (lf 10939924496) (lf 1812062219) (lf 1812062219)) (lf 88521357598865) (lf 1441187618644951072) (lf 136905372803273)) (node (node (lf 7600842271574581174410) (lf 133051511095326) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 58827831894059) (lf 129206509461643) (lf 63228563054643)) (node (node (lf 10671562903) (lf 12885450816) (lf 10671562903) (lf 10671562903)) (lf 35737416605713) (lf 63228026200147) (lf 3293449)) (node (lf 6862900449933387776138) (lf 3825655831) (lf 122610379350171) (lf 3293509))) (node (node (node (lf 7453250302387237781643) (lf 10939990040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1368227) (lf 1876169) (lf 131407411962059)) (node (node (lf 7674638256168252850312) (lf 835619) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288703019) (lf 13758980237) (lf 16712114357)) (node (node (lf 48932092846101) (lf 16107044931) (lf 48932092846101) (lf 48932092846101)) (lf 132503030833297) (lf 14564368595) (lf 3244315)) (node (lf 121506840682645) (lf 66524816023593) (lf 53332555702301) (lf 3342675))))) (node (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (lf 8117414155484147122316) (lf 11584825526706189451290) (lf 121510733389981)) (node (node (lf 9887797121271134789642) (lf 10201096216) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 434211) (lf 1630279) (lf 1062978719843958954)) (node (node (lf 5570207763) (lf 16107462768) (lf 5570207763) (lf 5570207763)) (lf 3288702989) (lf 14832738445) (lf 991335)) (node (node (lf 84628054252200188107194376) (lf 13825253454) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7084346957107568115856) (lf 16443449557) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (lf 999887088878043278) (lf 35738222026797) (lf 1585320401054597152)) (node (node (lf 43432789811215) (lf 105563585773596) (lf 43432789811215) (lf 43432789811215)) (lf 88859811120682653817520134) (lf 99135754527527676485877768) (lf 8855504637150434525356)) (node (node (lf 1220629) (lf 133052584837166) (lf 1220629) (lf 1220629)) (lf 11142049619144025096206) (lf 8781650092566125297806) (lf 16712007896)) (node (node (lf 32437539397651) (lf 1876064) (lf 32437539397651) (lf 32437539397651)) (lf 133603213615283) (lf 999917878626533526) (lf 3408175))) (node (node (node (lf 92919001325703) (lf 3178869) (lf 92919001325703) (lf 92919001325703)) (lf 53328528777241) (lf 12953559221) (lf 7047274535)) (node (node (lf 113811198713999) (lf 102265185058846) (lf 113811198713999) (lf 113811198713999)) (lf 11879653543) (lf 50033081278475) (lf 132507057856689)) (node (node (lf 17044108140563) (lf 12482797626) (lf 17044108140563) (lf 17044108140563)) (lf 1071953480082866342) (lf 132505178595533) (lf 3260675)) (node (node (lf 120407060603027) (lf 16107044966) (lf 120407060603027) (lf 120407060603027)) (lf 12685058227) (lf 16711884953) (lf 3350935))) (node (node (node (lf 5033517067) (lf 113259361976336) (lf 5033517067) (lf 5033517067)) (lf 106113677893777) (lf 106115489988768) (lf 1117020815994978472)) (node (node (lf 82209907429036952849072140) (lf 12482723875) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 102815948431499) (lf 1053962173263995018) (lf 134156727894194)) (node (node (lf 10671546515) (lf 15369502784) (lf 10671546515) (lf 10671546515)) (lf 106114751783085) (lf 14295916691) (lf 3457297)) (node (lf 8043618172539877081226) (lf 12282380438) (lf 999920078253867210) (lf 3375433)))) (node (node (node (node (lf 1335435) (lf 3244381) (lf 1335435) (lf 1335435)) (lf 1288047087694594062) (lf 1414162721943142426) (lf 995415378645057692)) (node (node (lf 112710479093899) (lf 15369175064) (lf 112710479093899) (lf 112710479093899)) (lf 1417379) (lf 12027736542807803314182) (lf 62129722712109)) (node (node (lf 82814444134824463330082835) (lf 16644333688) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686315) (lf 43435743043599) (lf 843831)) (node (node (lf 119307817394325) (lf 131955220676686) (lf 119307817394325) (lf 119307817394325)) (lf 8855301943827497287824) (lf 16443416725) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3391851) (lf 10134610055) (lf 10134610055)) (lf 18144022470681) (lf 35738221912093) (lf 128658163130530)) (node (node (lf 25840603750407) (lf 10469769244) (lf 25840603750407) (lf 25840603750407)) (lf 100617059360903) (lf 13490512009) (lf 16040943823)) (node (node (lf 29139004497941) (lf 12214362166) (lf 29139004497941) (lf 29139004497941)) (lf 1360112928808026126) (lf 53331750412365) (lf 15906611389)) (node (node (lf 50029859659795) (lf 16241279072) (lf 50029859659795) (lf 50029859659795)) (lf 133603213598867) (lf 122059885166742) (lf 3522863))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (lf 35736342700049) (lf 12685058205) (lf 13208337187768711561254)) (node (node (lf 96217938911367) (lf 119857371365406) (lf 96217938911367) (lf 96217938911367)) (lf 15637815465) (lf 129206509478091) (lf 1085498367919390896)) (node (node (lf 30238650327047) (lf 12483076154) (lf 30238650327047) (lf 30238650327047)) (lf 1450033) (lf 132505178595473) (lf 3482023)) (node (node (lf 102815008776339) (lf 133056611369066) (lf 102815008776339) (lf 102815008776339)) (lf 16443220149) (lf 1794139) (lf 3506497))) (node (node (node (lf 13624254603) (lf 9664512016) (lf 13624254603) (lf 13624254603)) (lf 864779649745649808) (lf 680003) (lf 1630362445917470794)) (node (node (lf 114910844559501) (lf 13825064995) (lf 114910844559501) (lf 114910844559501)) (lf 129204361715851) (lf 6241787981) (lf 13724904574675183108148)) (node (node (lf 12282224791) (lf 133053792796736) (lf 12282224791) (lf 12282224791)) (lf 97318524493969) (lf 133605361344659) (lf 3277077)) (node (lf 85835946946058649289785356) (lf 35737953558581) (lf 990912328639266970) (lf 3359055)))) (node (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (lf 88521357615247) (lf 102816351084699) (lf 1827023)) (node (node (lf 112711552966797) (lf 133051108442136) (lf 112711552966797) (lf 112711552966797)) (lf 1876137) (lf 113263121064070) (lf 132507057873101)) (node (node (lf 14161191059) (lf 11677491246) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 1504245711217672206) (lf 8120901689)) (node (node (lf 972861642219094152) (lf 14630559834) (lf 972861642219094152) (lf 972861642219094152)) (lf 63225475784723) (lf 14564352151) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (lf 18144022437905) (lf 106115557187741) (lf 893029)) (node (node (lf 87420906365067) (lf 128653330300956) (lf 87420906365067) (lf 87420906365067)) (lf 3288670247) (lf 15638143177) (lf 1974385)) (node (node (lf 86321931657363) (lf 12214640694) (lf 86321931657363) (lf 86321931657363)) (lf 97318524477583) (lf 53331750412305) (lf 15839494332)) (node (node (lf 50031738707987) (lf 15705350250) (lf 50031738707987) (lf 50031738707987)) (lf 1482805) (lf 66526963769417) (lf 3211577))) (node (node (node (lf 900812294652502150) (lf 83572547584016) (lf 900812294652502150) (lf 900812294652502150)) (lf 88521357631641) (lf 1441187618913452080) (lf 62129454243881)) (node (node (lf 6420178585566483398790) (lf 10604036126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 32438747504683) (lf 129206375243915) (lf 7718330451)) (node (node (lf 10268893331) (lf 131953878499386) (lf 10268893331) (lf 10268893331)) (lf 35737416622097) (lf 941365585509941392) (lf 3178761)) (node (node (lf 120409073901723) (lf 136355683172466) (lf 120409073901723) (lf 120409073901723)) (lf 3825655859) (lf 1558296054712582170) (lf 3195205))) (node (node (node (lf 11476885643) (lf 136349106503696) (lf 11476885643) (lf 11476885643)) (lf 352291) (lf 11953940565911115726914) (lf 131407546245347)) (node (node (lf 7674566190327676371080) (lf 786467) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8633859947400709554314) (lf 14027432139) (lf 16443662549)) (node (node (lf 48929945346069) (lf 786499) (lf 48929945346069) (lf 48929945346069)) (lf 132503030849681) (lf 6241853525) (lf 3375385)) (node (lf 86322065875085) (lf 35737953542169) (lf 53332555817037) (lf 3539279)))) (node (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (lf 122606218076311) (lf 103366643761306) (lf 1585320401323098192)) (node (node (lf 1171471) (lf 10940022812) (lf 1171471) (lf 1171471)) (lf 1026919682631073954) (lf 5973352521) (lf 16175177933)) (node (node (lf 12013756563) (lf 15369355310) (lf 12013756563) (lf 12013756563)) (lf 15906218125) (lf 131405532684431) (lf 136905574121688)) (node (node (lf 17044376608787) (lf 131956025983066) (lf 17044376608787) (lf 17044376608787)) (lf 102816619602099) (lf 14967005335) (lf 3326245))) (node (node (node (lf 9740205152083120300038) (lf 3457393) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 53328528793617) (lf 103916399599773) (lf 1941733)) (node (node (lf 96216999387271) (lf 10603487262) (lf 96216999387271) (lf 96216999387271)) (lf 3825606697) (lf 1663051) (lf 1657386792259289136)) (node (node (lf 954862087250813074) (lf 131953610063926) (lf 954862087250813074) (lf 954862087250813074)) (lf 131403384971431) (lf 62128917192777) (lf 3162371)) (node (node (lf 87421711769739) (lf 16242221170) (lf 87421711769739) (lf 87421711769739)) (lf 4094107701) (lf 16711885013) (lf 3506491))) (node (node (node (lf 2885804043) (lf 95667175669776) (lf 2885804043) (lf 2885804043)) (lf 106113677910169) (lf 106115557105825) (lf 136905372803241)) (node (node (lf 7600842271574581174406) (lf 136350046027806) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 58827026554891) (lf 129207314768011) (lf 134706483716307)) (node (node (lf 100615582834823) (lf 113262583201856) (lf 100615582834823) (lf 100615582834823)) (lf 62126769446957) (lf 63228026183699) (lf 3244301)) (node (lf 8043492070650799079562) (lf 3691307031) (lf 121510733439179) (lf 3342661))) (node (node (node (lf 1155085) (lf 95667712540696) (lf 1155085) (lf 1155085)) (lf 1400995) (lf 1745101) (lf 131407411962027)) (node (node (lf 7674638256168252833928) (lf 1335398) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094009387) (lf 14832771277) (lf 136905641074869)) (node (node (lf 48932092846089) (lf 16241279043) (lf 48932092846089) (lf 48932092846089)) (lf 106114751733905) (lf 14832804051) (lf 3277083)) (node (lf 6936696433977169445004) (lf 66524816023577) (lf 12839352759550854397980) (lf 3178841))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24724ecc5690b49 0x1a424edc86b06b6 0xd9448a49dd8c6e 0xd6443249df86b6) (w 0x14424efc9df10be 0x26c44c989e18a6a 0x1c1c4e349e393aa 0x12124f3c9d513cb)) (q (w 0x12a429349e98962 0x277c35f49eb8a56 0x27be387894293db 0x1e22411c8551045) (w 0x27ce3e489f190aa 0x194c4d849f5841a 0x16ec44849f79352 0x27ee42a87c893f3))) (q (q (w 0x22524fec9f308b5 0x27fe4ea89ad0b76 0x904500c1b50419 0x280e4d188df12b6) (w 0x26c2502c7071121 0x35a503c9a90e0e 0x46420e4a0980e6 0x28362a485269417)) (q (w 0x26a23e8c7530fa1 0x1f3a4fcc9cb13f2 0x283e3c8845d0ea2 0x1732425c84d1095) (w 0x17142424a118962 0x285642a87a49427 0x254a50bc2410c4d 0x204a50cc99b036a)))) (q (q (q (w 0x28761088a1b93e2 0x27524f7c70713dd 0x1c1c46f4a1f8e0e 0x272c384893a9443) (w 0x21543dc49ef93de 0x21ba511c8130f73 0x216a512c9c70a86 0x1e72513c8db0a86)) (q (w 0x28a614587dd1022 0x1c3c49f4a2b88ee 0x27ee4fd87a4945b 0x179a517c4d90bcd) (w 0xbc2944a318ad2 0x14a427b89e89467 0x28de42a883c946b 0x28e62a4854d0909))) (q (q (w 0x1e4a51dc4d10909 0x212441c47938ea6 0x1a4623b86910fb2 0xd323b4c81d0ed1) (w 0xb5420f4a3d85da 0x83c195819d147f 0x29063aa87890f4a 0x57c521c2af07d5)) (q (w 0x291e36f8680948b 0x106a524ca151079 0xd6422e4a4b8756 0x267c2fc88b8949b) (w 0x1eac420878e949f 0x294e21488b894a3 0x29564a9870712b5 0x189a52bc14507cd))))) (q (q (q (q (w 0x25a252cc54304a2 0x5842d64a5b8e0e 0x297e0da820e94bb 0x28d42954a618482) (w 0x27b632989ec946b 0x231c531c2dd0655 0x8f44354a659186 0x1c6435f4a678482)) (q (w 0x204c41e845d0c4e 0xebc00947198f92 0x213c3d84a698502 0x1ec6145839d0f2a) (w 0x15a535c16f0455 0x12c42d64a6d8056 0xe41584a6f8952 0x125c2a3848494e3))) (q (q (w 0x1d43424a738952 0x29441074a758692 0x8ec0a5821094ef 0xc4418a873294f3) (w 0x29f63dc87c894f7 0x1a1253fc6950d95 0x171c3934a818d2a 0x2a1637886e89507)) (q (w 0x842543c6950d01 0x2512544c45b13e6 0x8a2545c44d0886 0x5741124a8d82ba) (w 0x207440d4a8f9186 0x1894549c7cf1523 0x1fca54bc45b152b 0xe0423447f39082)))) (q (q (q (w 0x2a6e40e87f49533 0xcb428a8a9d8f5a 0x2a8650d8624953f 0x204c402c8551009) (w 0x2a963a887be9547 0x1e2c553c8530f75 0x2a96552880a9553 0x4a47ac8f50025)) (q (w 0x23e400948eb91d6 0x23a6474801291f3 0xa2c3b7883b0f35 0xc6c2334135826a) (w 0x17b23b7c44b0e6e 0x284a555c605099a 0x2a4c22d4a138b82 0x2abe3a787aa955b))) (q (q (w 0x1cca558c7cd065a 0xa7431f864108a6 0x1e941964ab38536 0x340f047558eaa) (w 0x23ec00941e183c6 0x18fc320873083c7 0x1e2651b87888f4b 0x264c47dc7091261)) (q (w 0x23964728012956b 0x119a3d7c7530f5d 0x2ae62258ab786ce 0x1e4255dc6050909) (w 0x2a5c46847918ea2 0xfd44d84abd9192 0x1e5a55fc93512c6 0x2b0614587b710a2)))))) (q (q (q (q (q (w 0x11da561c0cb044d 0x19043994ac58faa 0x1c2446f4ac78c7e 0x1d343cf4ac9918a) (w 0xf04514474d8516 0x324113479f88ee 0x2b2e37887229453 0x10d4231830f0835)) (q (w 0x107403b841a959b 0x2b460398420959f 0xcb4569ca151025 0x2b5e2b585a895ab) (w 0xfb256cc0cb11d5 0x8aa56dc27d0502 0x2b7e0e98add8192 0x1a1256ccad912bd))) (q (q (w 0x186c1154ae185da 0x1c144b74ae381aa 0x25c2573c97115cb 0x26c2574c92d0e12) (w 0x1cf2575c9350e12 0xdd42314aed8d66 0x2bc637886e695df 0x892579cab108b5)) (q (w 0x21543f74af583a2 0x145457cc81315ef 0x2bf6429880695f7 0x1c7a57fc4910a51) (w 0x14544664b018de2 0x2c163f9878e9607 0x8445814b078a2a 0x1d3c3a8878f0fea)))) (q (q (q (w 0x35a3a8c7ab0f5a 0x1eae294852100ea 0x22d23fac4db0bcd 0x2562581c9530852) (w 0x842584c8bb0852 0x2b042004b0b941e 0x4a586c9c11583 0x2b6c0094b0f91c2)) (q (w 0x23c6478801295b7 0x2652588c3c90281 0x1b92589c8af034a 0xd2258ac63b0c82) (w 0x2c660668b1785d6 0x2c6e1968a510421 0x199a158c27d0561 0x2c7636786cd0966))) (q (q (w 0x254c46b81a31169 0x10cc1cf841a963f 0x18f432087209643 0x2c961d483e69647) (w 0x12dc3684b2782aa 0x13dc2ac4b298962 0x2cae294852b0962 0x1afc596c74f107d)) (q (w 0xc4418e8684965f 0x11ec23f85589663 0x215642a882c9667 0x117259ac35708b9) (w 0x28dc4164b379562 0x892416c6710d76 0x2cee0ae8b3984ae 0x17ac2f884f909c9))))) (q (q (q (q (w 0x5b40b38012967b 0x2d06427873e967f 0x2d0e14580050f2a 0x1525a2c2dd065d) (w 0x27ec22d4b478972 0x1cfc0024b498656 0x16ec314473f8e82 0x1d060e888f88c53)) (q (w 0x1e9a5a5ca7d08b5 0x1eee3dd8b4d90a6 0x2d3e1f983f51131 0x10325a8ca7d08b1) (w 0xb744944a7d94fa 0x152c2424b5392b6 0x1d4e3a987c096ab 0x18c6141863b0c61))) (q (q (w 0x1a223e0c0d10451 0x155a5abc07700f2 0x2d6636686cf0966 0x2d6e03980750d11) (w 0x1a0a5aec3f508b9 0x28dc3f74b5f8d2a 0x1d3e3a787cc8fdf 0x20fa51bc58b0c1d)) (q (w 0x1a54398474f8e9e 0x2aee3008aba907f 0x161c3814b618bce 0x284c0ab85a696c7) (w 0x2d961e587348b4f 0xd225b3c8411061 0xd225b4c311062e 0xe642054b6b858e)))) (q (q (q (w 0x2db616e86728733 0x1cda5b7c853105d 0x2dce2118b718d16 0xcaa5bac7530811) (w 0x2d344174a499492 0x2d362c58736905f 0x1fee3ea884f0ff5 0x2c3a3f4c84f0fd1)) (q (w 0x25b25bbc0d101aa 0xd5c4394b798da2 0x2dee1918359124a 0x16ba5bec5690be1) (w 0x12125bfc0350072 0x1acc2934b818b0a 0xe42914b8381aa 0x12442904b858062))) (q (q (w 0x257c0688ad8970f 0x2e2603b834895b3 0x1b2c36782cf0ccd 0x161c25c84849717) (w 0x2e3e18b8452971b 0x12125c8c4950b5d 0xa4c1c64b938afe 0x1944393438d871e)) (q (w 0x2e56177834c871f 0xf9a524ca490d79 0x5941128b97823e 0x21f643e80129733) (w 0x11dc0028b410fa9 0x2d061e384648fab 0x4a5cdc6b10c5d 0x2dc113428d851a))))))) (q (q (q (q (q (q (w 0x2e7e1d583ec973b 0x107a5d0c3ab0841 0x108c39b4ba3886a 0x2e9e2c38730974b) (w 0x1c7a5d4c7530815 0x18ec3174bab8cc6 0xa5c02884848c5f 0x2ab6556862280a3)) (q (w 0x210a5d6c5430c4d 0x15a42d44baf903a 0x181426985ec9763 0x29765098a5c9767) (w 0x1c7a5dac58b0dc9 0x3e25dbc6630b86 0x188a5dcc4ff0a0e 0x2ef61068bbb9436))) (q (q (w 0x2df42f3819d0be6 0x17aa5dfc5690c22 0x1baa5e0c5f109f2 0xe841f34bc38756) (w 0x2f1e429878a978b 0x1f525e4caa9041d 0x1032263c4c1098e 0x1e42724bcb9552)) (q (w 0x1c0a5e6c5eb0bce 0x1b325e7c3cb0dc6 0x2be430f4bd18702 0x15a5e9c5350a26) (w 0x11925eac02d095e 0x2f1c4034bd784ca 0x6d42eb8a01100f 0x13140d285d6978f)))) (q (q (q (w 0x20c4420880897b3 0xf2c1e7841a9063 0x2f7650d862697b7 0x29c29b8bdf841e) (w 0x2f8e0d1820c97c3 0x3fc07d802700ad 0x1acc5b5834c97cb 0x1e4038852696d7)) (q (w 0x2fa6551862297cf 0x1a6c3404beb8baa 0x2fbe12e822897db 0x1b9a40dcbaf1035) (w 0x9741104baf8756 0x2be42884bf1816e 0x108c20f4bf38c4e 0x2fde226846497eb))) (q (q (w 0x1c8a5eecbdd0419 0x1ae25fcc6f30b7e 0x6fc4504bfb8a6a 0x2ff611d82471186) (w 0x24825ffc2f11741 0x300e4948c018e0e 0x14c43134c0597f2 0x30261bf8468980f)) (q (w 0x302e05b82610441 0x21fa606c2c70561 0x20543114c0f8476 0x17e422188a0902b) (w 0xab41f54c118e6a 0x30462f98c109827 0x11da60ac43717ad 0x10c0c847df8fbe))))) (q (q (q (q (w 0x30662268bd6982f 0x189260dc7071251 0x149c4098c1d8a5a 0x3086362871e983f) (w 0x16a2611c26908d1 0x148201bc5a5006e 0x118a612c5270066 0x125c2d24c278702)) (q (w 0x6d45ee4c29806e 0x5bc43f88c30476 0x16bc2d885c7028a 0x1af2615c9130b4a) (w 0x16c43114c2d8a6a 0xf9c01a82b0985f 0x1a6c2424c3187ca 0x301648f8c051867))) (q (q (w 0xf9a61acaa30c49 0xe8c3734c37823a 0x1f6423b4c398dea 0x30ee37886e48fb3) (w 0x6745fe8bdd1185 0x16bc5ff814502de 0x238424b80131856 0x30a42e3887f0b62)) (q (w 0x30ae490870f1222 0x2dfc61ec17107d5 0x248438789111856 0x1abc49289190a6a) (w 0x2f740da89129857 0x46446184210476 0x16bc0a2811b02ce 0x21fc6158009092e)))) (q (q (q (w 0x30a429a85b10b8e 0x2494357867f1232 0x4342ea4c2b9876 0x31063788730987f) (w 0x55c607cc0f1185 0x2cfe4708013167e 0x310e16a84bf0d09 0x2d82615cc2b0e79)) (q (w 0x1214615891b09a6 0x103a615c91d123e 0xe42d54c45836a 0xb545118408988f) (w 0x16c434289130c3e 0x13e421183930756 0x1ccc37487230be6 0x1c3c48886f11882))) (q (q (w 0x14d439d8921180a 0x249448e86171232 0x249648f84851856 0x1ba2511c2cb0cc9) (w 0xfaa615c6f50746 0x6d42eb4c499446 0x16bc0b185cc9897 0x1f7423b4c4d8b4a)) (q (w 0x24844928c1a8fbb 0x1b2c32f829e924b 0x13e427f83c71662 0x1bc462086e90e66) (w 0x1aa439e4c4f8d52 0x144c57c862498a3 0x313a62ac0a718a7 0x247c2428c0511c2)))))) (q (q (q (q (q (w 0x23864908c1b124a 0x189a3fdc7fb08ed 0x1614620492595f6 0x2bee3798c050e46) (w 0x2382405c81d1015 0x16142f348e195f6 0x30160ed85f095f7 0x2e2a627c5850e45)) (q (w 0x23846014c578d52 0x164609e859091c3 0x138a62cc6af0e79 0x316e341868100f6) (w 0x145262ec5f30e61 0x13e439b4c5f9536 0x894038822898c3 0x29c1074c638e76))) (q (q (w 0x319e1f9845c98cb 0x31a61f3803507c9 0x29c635cb07041d 0x29b61648a6c98db) (w 0x18ba588c1151621 0xa041da462f8506 0xace13e82b2876b 0xeca381c6410e05)) (q (w 0x9fc17943b38502 0xbd613f82f485e7 0xbda17cc27f05f1 0xa041d842f784fe) (w 0x1a9e31f86a68763 0x199a332c63d0cc9 0x184c55546678c7a 0x2df63088b7c9557)))) (q (q (q (w 0x2dda5c1c61b1705 0x19045c64b778196 0x2d8e3208b62971b 0x2f3a5cdc2831735) (w 0x9f45384bcf8c82 0x18e631c86ee94e3 0x132a247c46b091d 0x11b426444cb88da)) (q (w 0x196e31a865a8993 0x1a4a1cec2790739 0x11bc2b046938c6e 0xa9e13a82a68ac3) (w 0x18b2246c46b0919 0x1acc58c462d84f6 0x1fd630987f48ddf 0x304a58cc6171721))) (q (q (w 0x184c5174b9182be 0x1ec613c87b0945f 0x131a586c90d1619 0x1d2400244c788da) (w 0x1d2e3a580048e93 0x123a1c7430009 0x1d1c00247458e8a 0x43e3b6810e800b)) (q (w 0xa2a3a3c7950515 0x1e64145476d8f2e 0x1e5e3cd828a8f2b 0xf12145c79d0515) (w 0x1f5c23b43c58f6a 0x11de3ed84768f33 0x1e0a253c7e7094d 0x21343bc478390a6))))) (q (q (q (q (w 0x43e426810e8ef3 0x1e123b3c8410ecd 0x1f4c3b54785903a 0x1dee3e9877a8ed7) (w 0x20823c3c7d30f0d 0x213c3f0479b909e 0x1d8e42787628f3b 0x1e823b8c84f0ee1)) (q (w 0x21443a147a1909e 0x1db6428876c8e87 0x1d6a3ccc8510f31 0x21243a2475b9092) (w 0x1e5642487948e8b 0x123dac8490fb1 0x20ec3cb40059076 0x11de41d84768f2f))) (q (q (w 0x1d823aec8110eb9 0x20443f547619022 0x1d2640887488fa7 0x1f123ebc8110fb9) (w 0x1f1c3a547c58f8e 0x9f613e80128e97 0x4a148c2910025 0x9fc00942838506)) (q (w 0xa06140801284ff 0x4a147c28f0025 0x230400947c791da 0x1f6e47f80128fb3) (w 0x4a3eec90b0025 0x227c00947e1920e 0x1fae48780128fcf 0x4a408c9030025)))) (q (q (q (w 0x2c14f401390ba 0x3e007829e8017 0x18b2008c011053d 0x2e6a14fc63308e2) (w 0x16045e7462d8c76 0x208611f8be0903b 0xac241dcafd0fe1 0x2c14048418056)) (q (w 0x10a422c4849801e 0x213e28286ce909b 0xbda428c07705ed 0x214e210841d0622) (w 0xfaa42ec00d0242 0x1a7c5c5489f8542 0x23b62bf8bb49183 0x23fe37385810dd5))) (q (q (w 0x145c481cb05041d 0x242e40385d8920f 0x243e39a831d0d4d 0x1af25cdc44908cd) (w 0x18ac3754bb5965a 0x2f265e4840c979f 0x2f861c9855b0dd1 0x144a609c2d517b5)) (q (w 0x240f249039206 0x29c29c890298df 0xe4c2ad8bce98e3 0xeb40b283e6979f) (w 0x31d61c983e698e7 0x2c3a63bc4390e6d 0xf9263cc16902e2 0x157c2634c7b858e)))))))) (q (q (q (q (q (q (q (w 0x31f63f98516898f 0x1cd263fc9f308b1 0x5142d64c818886 0x3216018827c9907) (w 0x316a52bc39314ad 0x2f41144c878d2a 0x46403c8b0e9913 0x16a401b85e70bd6)) (q (w 0x32361a786be9917 0x11a423283170715 0xdec21a8466991f 0x243e48787309923) (w 0x1bec3984c938df6 0x11743a786be992b 0x30de0918c36992f 0x1c0a64cc3cf0e6d))) (q (q (w 0xcc2d74c9b879e 0x1cc464d8736993b 0x327e27c86809937 0xc0e33783030d25) (w 0x1582349c24d1559 0x18bc37247fb8ff6 0x328e26285d29943 0x842474ca58ab6)) (q (w 0x32a630c873c994f 0x32ae010874b0fc9 0x32b630c815d0b51 0x32be305860d0909) (w 0x164637b85650b21 0x2e9a658c2d10331 0x164c39e4ba78b0a 0x32d612984589967)))) (q (q (q (w 0x15c265bc44d08cd 0x32e62d685a5023a 0x119a65dc55b0ba9 0x217c450844d070a) (w 0x94c1288247122a 0x12a43654915845a 0x12cc3664cbd895a 0x5742d64cbf8d9e)) (q (w 0x144c65385109983 0x330e1d183e6994f 0x331637b85650dc9 0x331e1d186f90dcd) (w 0x332627784eb0a21 0x1392665c3fd0515 0x203c2ff4ccd89f6 0x111400745ff8f6a))) (q (q (w 0x144403084ca901f 0x1aa453f4ccf8a2a 0x5b40b08c0e94ff 0x13ac3374b3f967e) (w 0x15a46454c0f89e6 0x1d344154c8b8c22 0x334654986229057 0x72c5be4cd388b2)) (q (w 0x76c26f85ec99ab 0x3366588819699af 0x107a66dc4bf0a25 0x10a43494cdd8872) (w 0x1a54523883e8d27 0xf1c1d94a478d52 0x169266fc421083e 0x2a841064ce1997a))))) (q (q (q (q (w 0x12c425b8a7e99c7 0x1aa434a8ce119cb 0x1be41d386e699c3 0x33a636f873299cf) (w 0xbc4675c1c9083d 0x33be09b812499db 0x2172674cce918b5 0xba420f485d8246)) (q (w 0xf92679c43519e3 0x180c2424cf58756 0xe1423446038c0e 0x2dc128885e8c0f) (w 0x2a3c1138b3f10fe 0x2a3e11688c3044a 0x248267bc4930b59 0x1a7c3984cf98e16))) (q (q (w 0x33f632e848499f7 0x33fe2e185bf0909 0x17262e585c90909 0x27a62c284ff13d1) (w 0x340634e8b310e6d 0x2fb2681c6fd0e41 0x110439b4bed89a6 0x10f439a4d058d3a)) (q (w 0x10543434d078dfa 0x134c5d9869b0e6e 0x3426308873c9767 0x342e20f811f0765) (w 0x2ece5f6873b1765 0x10725f6c6ff0e45 0x1cda686c43b073e 0x1c9a687c69d08a2)))) (q (q (q (w 0x1340cc4d118cbe 0xe1e18783869a27 0x1cda68acaa50ba9 0x15742634d178d4a) (w 0x157667c8926898f 0x165c65986a91891 0x33e6490870f1222 0x169268cc52d0d9d)) (q (w 0x1bd43914d1b895a 0x347e2b786ea9a3b 0x247c25b8cf911c1 0x1bc439186f10e42) (w 0x33e655d8c4091c3 0x238660188e10ab9 0x1a8c690c37d0da5 0x2bf448a88149a47))) (q (q (w 0x16c465985d30d6a 0x1ad439e48158ab6 0x205462e869f122b 0x143431786e50b26) (w 0x189a40ac923098a 0x205443f49239526 0x1bc448f8cff0b8e 0x2474470855d1806)) (q (w 0x238618e8734902b 0x300c62ecacb0ab9 0x52c1064815902a 0x141427d85e69967) (w 0x34943028c409a4b 0x349e2b4861119fe 0x246c2ae8c03123e 0x13fc2424d29902a)))))) (q (q (q (q (q (w 0x34b61d5841c9a57 0x15a43088d1b1575 0x1bc438f891f1916 0x157440a891b1a52) (w 0x75c20f48159806 0x34a604880f49a37 0x310439984430c1d 0x1a843994d2f8de2)) (q (w 0x121434f8c409a63 0x34d621a84629a67 0x89a69bc3ab1861 0x199269cc0c504b2) (w 0x2cfc1144d3b859e 0x2a3c42f8bfd018a 0x8b411d82511186 0x205462c891890bf))) (q (q (w 0x2cfe18a82f2951f 0x28ce24a8a330b59 0x12125fec6fb0e45 0x197c1584d3d8b02) (w 0x350637d84849a7f 0x1d326a1c69d0e65 0x28743124d4586c2 0x162c2c08a2e9a8f)) (q (w 0x324e64984849a93 0x12126a5c7290e3d 0x1af264acabb192a 0x180c2f64d4d9036) (w 0x11ec2488cb89a9f 0x354e03985269aa3 0x183a09cc1390249 0xd8c3a64d5588f6)))) (q (q (q (w 0x356622e8d5786be 0x83a6adc4390835 0x12fc2934d5d833a 0x5bc5bb822a9abf) (w 0x3586133846496ef 0x244c0da8b771185 0x1c3c0ce89110756 0x15a42b6891b0baa)) (q (w 0x18bc37286e70ab6 0x246440988051242 0x24a454786f1102a 0x171c39149138aba) (w 0x244c311885f10fe 0x24a437888151232 0x2e02489c91d0aba 0x217c5df4a8f89f2))) (q (q (w 0x5bc43f84db1186 0x205448c816318f2 0x1c24488485f828a 0x10e4232485f90be) (w 0x244e600891290ff 0x16a25bbc4ad0a41 0x1b925dfc56d02d2 0x317263cc5650de6)) (q (w 0x244e49489130b62 0x244a506c4cf1419 0x151c5aa49139802 0x2e1e2a58b8696ab) (w 0x1212600c56d0b51 0x2e9e34a8ce5174e 0x121262ec3c70761 0x1cf2672c62f198a))))) (q (q (q (q (w 0x13e45c94d638d56 0x35966a087229727 0x244c40a86171231 0x1ae440d86269227) (w 0x16bc28e85e89acf 0x15f42b8451d8c26 0x11fc34f8c9a9ad3 0x35ae28084849937)) (q (w 0x1cf2601c6f11805 0x205448c8d6d8c2e 0x165c62487209adf 0x1a9c23c8c1b0e46) (w 0x113c228856d0762 0x1cd460886e50dce 0x15742f9891f0e62 0x247448985f91142))) (q (q (w 0x1572450c9210c5e 0x11fc35349219806 0x1aac49088a09807 0x205448c8d6f0d5e) (w 0x217c2d748a19236 0x18bc66285cd0922 0x28bc49484cd1426 0x15a42d88d270bce)) (q (w 0x17cc48e891f1916 0x2284309855d1226 0x1afa2aec8151232 0x150c5d688159036) (w 0x22865098cc090bf 0x1032489c1650449 0x12442d2491b954a 0xe4c1f2491d8ad2)))) (q (q (q (w 0x1ce638e8738923f 0x1cd2490c6fd0e45 0x27a438f4c118dfa 0x1be439a4c1b8e62) (w 0x322e54d88329893 0x2eb2660c34f08c5 0x189a6b7c5431a9a 0x56c1144d71902a)) (q (w 0x35d606282289ae7 0x1afa6bbc1ab0ba9 0x47413e4d798ca2 0x5b41154d7b806a) (w 0x35fe24a85ac9afb 0x36062fc84431145 0x4d26c1c2eb083d 0x5f42bc83c1020e))) (q (q (w 0x7c42ea82bf060e 0x201422c845b03e6 0x207c40987d10f0e 0x15e43cf41358852) (w 0x7c415f830709e2 0x6f4472417d83e6 0x1e7e1268934860f 0x18926c2c70b1275)) (q (w 0xbb42104d87903e 0x362e03b827e9b13 0x12542d6857d1469 0x6fc1834d8d9632) (w 0x363e1258934860f 0x334e2dd83ff19a5 0x28aa6c8c9fb0655 0x6c43a54d938b66))))))) (q (q (q (q (q (q (w 0xd543a34d95835a 0x5242de4d9786a2 0x6bc0d987489b33 0x36762fc86929b37) (w 0x367e21283f708b1 0x36861a883550515 0x368e20f83c70841 0x24e4008800f11c9)) (q (w 0x369e1fe874c9b4b 0x35126d4c1cd083d 0x2faa1aec7df06ba 0x2c6d24d458bf2) (w 0x161c2be86e49b4b 0x1cda6d6c4851b57 0x110c20f4daf8886 0x36ce05f834a9b63))) (q (q (w 0x1cd26dac10d0f61 0x2e9422d4db7889e 0x188c55185d2974b 0x74c0e788e49b73) (w 0x1a0c27d84e29b77 0x2be42894dbd8d12 0x369649c8da495f3 0x36fe462823b1269)) (q (w 0x10725cdc3791735 0x11142324dc1875e 0x3ec1668bd49b87 0x44c1044dc581ee) (w 0x12ec5f24dc7840a 0x1b9a5f2c0ff05a2 0x11a26e4c3a70dea 0x47c20d4dcb84c2)))) (q (q (q (w 0xc5c3674dcd883e 0x374640986229b9f 0x374e08c8be711c9 0x22326eac1a5041d) (w 0x2afe1f98abf0b8e 0x10326ebc24b1135 0x3042914dd98846 0x3042944ddb892a)) (q (w 0x2aec2f54ddd892a 0x3786150832c9bbf 0x1a2c35e4de38f5e 0x16946bd85ac9bcb) (w 0x46c01782809bcf 0xa4c1b58b1c9bd3 0x37b63d7832a9bd7 0x377a6f7c4f70aad))) (q (q (w 0x37c62d785a90956 0x108253eca7d08b5 0x35a42d64df387c2 0x37de08d82809beb) (w 0x17c42f6857f1a55 0xec26fdc4a91bf3 0x37f637586e50796 0x125a57ac16715e9)) (q (w 0x16bc2d48dff8956 0x1baa701c56b1c03 0xf2c3754e058ad2 0x2d0a703c5690dca) (w 0xec43754e0985fe 0x337a705c5691c0e 0x1ab41a44cdf85d6 0x9fc13e834c9c1b))))) (q (q (q (q (w 0x38463dd840c9c1f 0x33ba709cc591355 0x2afc49a4cef8ada 0x2c642be85ac957f) (w 0x7543a04e15892a 0x385e3dd84088e83 0x2cfe3448b3f0d01 0x892417c82f0ce5)) (q (w 0x59c43e4e1982ce 0x14ac6fd85269c37 0x38760ea82269bf7 0xf9a70fcb670ce9) (w 0xfac1588295076a 0x388e282860e9c43 0x104c712c7350e66 0x2c8c4e14e278dce))) (q (q (w 0x156627f85589c53 0x1cca715c7af0651 0xd646334e2d8796 0x27ee4fd832898cf) (w 0x38be23886331685 0x16b2718c37b1a69 0x2bea719c4b7095a 0xf1c5b2467d8cfa)) (q (w 0x16a40198dfe95f7 0xc41f54b658b5e 0x385c1974dff9c42 0x38d62118b489c2f) (w 0x70c71bc6090bd9 0x357e2968d5e9c73 0x37da48fc2a1123d 0x38ee1f583e502d6)))) (q (q (q (w 0x267271ec2a51351 0x20c5a14e3f8d0a 0x1bc45d740818102 0x1a1c20883b08107) (w 0x1cc439984f9078e 0x10443434e418d36 0x177e39887330bbe 0x390424284b70e41)) (q (w 0x1bc437386e50246 0x177c6974e439b56 0x390c14e863f0762 0x1b940918e411b56) (w 0x1bc439186f10dce 0x1a0c27d86888bbf 0x2a4059885a9a5f 0x233405288669c83))) (q (q (w 0x14e435f4e419c82 0x359e29a8d669c87 0x189a722ce3d1269 0x392629a8e4795f2) (w 0x258c464823f10c9 0x23340d188aa9c97 0x68c45c4e4d9292 0x144a727c95711b6)) (q (w 0x12cc3924e518a6a 0x2cc4644e538962 0x1ac45ca4e5592be 0x21d41b9896e972b) (w 0x3c00587dc9caf 0xd9c0054e59937e 0xd9c72c4e5b86da 0xd9c4244e5d86da)))))) (q (q (q (q (q (w 0x2c4744e5f86da 0xd1a730c951001e 0x3c005827f04fa 0xd1c0388c849cc7) (w 0x447304c858692 0x39962f987369cc3 0x107a3e0c61b0f81 0x37346424e6783a6)) (q (w 0x398e0088e629cd3 0xb84734ce69083d 0x17842bf85709cd7 0x2c00787d89cdb) (w 0x39be46a801111aa 0x39c6399858b0e05 0x444754e738e6e 0x39d64b3800b001e))) (q (q (w 0x39de157815f07d9 0xa4273cc0cf11d5 0x39e273dc0c9019e 0x74c4754e798192) (w 0xc4420e4e7d839e 0x39c46824e7f8842 0x3222738c4410d3a 0x2d343814e8184ba)) (q (w 0x1260248192969b 0xbdc28286ad0d4d 0x29ee53d87350e66 0xc5435386ad05ed) (w 0x29ec23f858b0e6e 0x2386470873094f7 0x120c31f860f0e61 0x37aa741c6410902)))) (q (q (q (w 0x263a6f5c6a10d5a 0x23e2742c5370a86 0x3a1e4a681d3039e 0x21e2744c62d0dcd) (w 0x222a745c8bd0b76 0x199a746c9a30b76 0x17e44524e8f9c66 0x1a2c7324e91929a)) (q (w 0x3a4e57b85129ccb 0x144274ac6950d99 0x13142894e97898a 0x3a6e0de8e189d33) (w 0x386274ec56d1c01 0x4a70cc619039e 0x3a7e06780c30192 0x3a865bf80391be9))) (q (q (w 0x3a8e0b680cf0455 0x174c2438c7d1011 0x3a960b78ada98fb 0x1082753c2af07d9) (w 0x2f456d4ea98246 0x81a755c16f016e 0xcc1154ead8c06 0x37dc06d822a9d5f)) (q (w 0x18640b68eae9d63 0x3ace173841e9d5f 0x74c1138073083d 0x3ade354862e9d6b) (w 0x37a61138de90839 0x37a275cc6f10e65 0x1d45be4de99d6a 0x3aee21984649d6b))))) (q (q (q (q (w 0x64275ec5050d4d 0x1ac451e4ebf859a 0x3b061768688947b 0x3af63998ebd0e69) (w 0x3b0e2d4803702e5 0xd126d9c2ab1b65 0xdbc1558ec5817e 0x12cc36285549d8f)) (q (w 0xd41a54ec98a02 0xf946fb873b005e 0x162c6954ecb87d6 0x3b36220841a9a57) (w 0x1c8439184b71445 0x129400d80409d9f 0x6c3ae828a8037 0x10607380e90602))) (q (q (w 0x155a252c6f10ae1 0x1dc20e4ed188fe 0x3b4e1e583cf17b6 0x237a76ac5350c49) (w 0x1c2c38388dd1d72 0xd2c03982f89daf 0x3b6e37086309db3 0x36a276ec04f0325)) (q (w 0x10e42314da98886 0x1a5464c883e9dbf 0xc5c32e86d29933 0x235c3838ed711be) (w 0x1bc460d4ee18d42 0x1c1c38588df11ba 0x3b8425988d711aa 0x34ac39b4c1b8d42)))) (q (q (q (w 0x1b6c3d84d2b8e66 0xafc1e0810707ae 0x2fac22c81f10816 0x4d43e887870ea6) (w 0x6ac3128abd103e 0x93446988bf0bf2 0x1212083c8c911a2 0x15a437b85e709ee)) (q (w 0x1c2c46b42bf8c22 0x41e08388ce957b 0x108c296872d057e 0x41a15fc8d51a56) (w 0x237415f87311576 0x112c463889b157a 0x34ac211844108a2 0x1a8417d88d50a5a))) (q (q (w 0x10240d58d14820f 0x2aec2ad8393119e 0x310437286e70be6 0x236433382dd0de2) (w 0x3adc35488dd1186 0x1b3c3698abd0d5a 0x114418b88c71136 0xa4c46a84230882)) (q (w 0x235a083c1070d42 0x306c35081071dae 0x77603c81dc820f 0xafe37e843d0e65) (w 0x3724333c70b11b9 0xafc34a88d70c5e 0x372638788d69837 0x197c3904ed7918a))))))))) (q (q (q (q (q (q (q (q (w 0x3b8e55e88dc9dc3 0x3b867378ee10de2 0x1a543994c1b9836 0x34444908e6e9dcb) (w 0x3ba634f8cfe9dcf 0x3bae38e88d50e62 0x3adc38586e511b9 0xd3c5f586cf0ab6)) (q (w 0x111c4648d9d049a 0x12140d5869f0e66 0x27a42c288cf1136 0x3bac2f98abb195e) (w 0x1c7473788d711a2 0x231c46a865f0cba 0x306e77385b11836 0x306e60d8d031dc1))) (q (q (w 0x1212770c4c50bad 0x2424b4ee78aa6 0x19c2775c5711972 0x1ebc4064eed85ba) (w 0x148c39d85249ddf 0x149635586d08a47 0xea778c6ab0cc9 0x3bce067816b055e)) (q (w 0x11a277ac5bb10f5 0x48c1da4ef786da 0x3bee1e586e31df3 0x12cc33286c91c19) (w 0x3bf61e583e49c1b 0x30a277fc1690fb1 0x1baa780c5a5095a 0x3c13e4f038c5e)))) (q (q (q (w 0x3c1e22584629e0b 0x1cc1a34f0986ce 0xf9408d83b49e17 0x1ac439e4f0d87d6) (w 0x156c4058d769e1f 0x11242228e6e9e23 0x29d61778a749e27 0x262785cf0b0695)) (q (w 0x1cdc0358f158a12 0x236278bc2030412 0x299419585131886 0x216c4668e410a6e) (w 0xdec73748c39186 0x1c1c46b4a658702 0xb3c165834a9887 0x74c0e78ada9e33))) (q (q (w 0x32ca78dc16f14d6 0x12b43934cb3845e 0x5945924f1d8b4a 0x2c5e0648b169e3f) (w 0x107420f82eb1bed 0x3c8e25780549e43 0x299c42d825511a1 0x3c965b886bc94cf)) (q (w 0x3c9e1c0837b1b49 0x3692794c6ff0909 0x228a795c37906fe 0x1c042424f2d8c12) (w 0x10a41268a969e5f 0x54c0ac88e4952f 0x39b60908e6c82a7 0x2762511c63d1445))))) (q (q (q (q (w 0x1ac457049d98c22 0x29ae30c8a6a95c3 0x38e2533ca671c95 0xaec00d4e398c2a) (w 0x54e0ad81528037 0x34e2691c5511a45 0x185c5c34d398c36 0x2bd630c8af4970f)) (q (w 0x376a6eec6171bb9 0x444244ddb8c2e 0x392e3098c589093 0x3a0270ac6171c29) (w 0xa6c6f54e8182b2 0x3a563548e949bd7 0x1642753c1711d4d 0x185c51945918b82))) (q (q (w 0x354630b8d509467 0x2afa48ec6171239 0x9ec7174abf88aa 0x38be39d8e0084f7) (w 0x29d2738c2991ce1 0x170c78e4a758d62 0x1fee23787fa9e3b 0x3b3a450c6191141)) (q (w 0x184c6fd4ecf9646 0x37400380de9bf7 0x37e3558b8681bb 0x35422c8c60b0b21) (w 0x1acc7174b878b86 0x2ece3028bb29c5f 0x3c6a66fc00d19bd 0x94c6694f1b8c32)))) (q (q (q (w 0x363630b8d8c99a7 0x1a9a09ac1ab0269 0x178c2734f31862a 0x25447304f3380f2) (w 0x32760178c9c9cc3 0x24fa79ac44708c9 0x14042ab4f378d2a 0x28aa79cc6d10d9a)) (q (w 0x1c6374f3b861a 0x188a79ec22b18df 0x111c2314f3f9522 0x3c2c18a82f89e83) (w 0x5945e24f43868e 0x3d1e31f8c5a9e8b 0x3d2e31d8f498902 0x38027a6c11f0769))) (q (q (w 0x241584f4f8ab6 0x18fc3664f51876a 0x125c2d64f538c7a 0x3d5e01783ea9eab) (w 0x3b3a7acc6f10e41 0x6f44894f5b8de2 0xf9c1e58f4c9ebb 0x3b3c1f54f4d8456)) (q (w 0x3d8612388a69ebf 0x23427b1c0771909 0x6fc1134f658a6a 0x3da629a89a89ecf) (w 0xbca7b5c15b0449 0x3db6341868100f6 0x196a7b7c25b17ed 0x163c09f482b9056)))))) (q (q (q (q (q (w 0x3dce12d8dc29ee3 0x3dd671d82af04f9 0x3dde0b2816b1c1d 0x3de643585391309) (w 0x3dee39083cb07cd 0x1944329872111bd 0x3dfe0088e0e9efb 0x396c00780110fb5)) (q (w 0x1faa7c0c36d06ce 0x3e0e005800f0022 0x5945cb4f859386 0x3dd47bb8ae3172f) (w 0x13142ec4f7781aa 0x3e2626286749f0f 0x77a7c5c5810b51 0x12ec02b4f8d8232))) (q (q (w 0x26e284809a9f1f 0x33727c8c0c701f1 0x214420e4f9380e2 0x10cc14c8b2110a3) (w 0x46415883e29643 0x1a5463b4f958012 0x3e660b183e69f2f 0x1cda418c8310ce9)) (q (w 0x2d346984f9b8d42 0xc5420d4f9d8d42 0x34dc1638cf49f3f 0x3c00882829a6f) (w 0x21227d0c63b0016 0x4413e4fa3873e 0x3e9e1b38d349f4b 0x118a7d4c7970f85)))) (q (q (q (w 0x1e40ef4fab86da 0x2dda7d6cdcd083e 0x17c25bbc6650966 0x4bc0404faf8c26) (w 0x2060f981f10252 0xda7d8c5690dc9 0x67c3a54fb38ad2 0x5243a54fb58342)) (q (w 0x17b27dcc7df1f6f 0x137c6024fbb839a 0x1ab41bb83489f7b 0x107c21f8fa29f7f) (w 0xe7c20c4fc18842 0x18c434344198876 0xde41bf8fa29f87 0x33d401a83e69f8b))) (q (q (w 0x3e8c1f34fc78756 0x1f7a7e4c035055a 0x12ac5c04fcb9aae 0x39c25c0c5a90b5e) (w 0x39c621a82e91496 0x1c0a77fcea71dfd 0x300e75e8e731806 0x3eb2692cd250d4d)) (q (w 0x1bec6274fcd8bc6 0x3d5e0188f569f9f 0x12ce25984b10e4d 0x1a2220cc1c90831) (w 0x1ac45ad4fd18d62 0xc6c7394a3d947a 0x5a41f34fd39806 0x3f5e20884629fab))))) (q (q (q (q (w 0xfaa7ecc2c71dbd 0xb1c3938fdb8b32 0x10742318fa3059e 0x3f7e21e841c9fbb) (w 0x3f8603b807b16f9 0x21f270dc16d1c35 0x21f27f1c16502d6 0x2c447800f0022)) (q (w 0x2c4084fe5911e 0x20464db8011001e 0x390a7f3c2a907d5 0x1e3c6368b2d0c8a) (w 0x29c29c8a5f036a 0x3fa61708dcc8a73 0x3fae008800b04fd 0x3fb630886171305))) (q (q (w 0x44007800b11e1 0xaac1a34fef9312 0x2f227f8c3810d5a 0x25244668e4d014a) (w 0x262c15289309fe7 0x2d0a71dc2a11c76 0x3940f7812f0252 0x2abc3c2832f0146)) (q (w 0xd4c20687bd0f7e 0x1a7c27b86d28147 0x1b4a072ce9509ca 0x1cbc55d872d1ca6) (w 0x6ac4c186150bda 0x222471d80a3033a 0x219c7f9846904be 0x25cc4c388ef1312)))) (q (q (q (w 0xad422688ab0846 0x246416e801501ca 0x3a544c682f91fe2 0x111c7f783810cbe) (w 0x28e21c89490896 0x396498870f1315 0x6747084129855a 0x1cec71d822b0652)) (q (w 0x11340518f391fe6 0x219c02580270052 0xb7409482d3008a 0xbe47f889191292) (w 0x108c21c8e95131a 0x3fbc478865f0702 0x219c121844b088e 0xb4c02380451112))) (q (q (w 0x113445588f10252 0x111c7f783810cbe 0x1cac36640278896 0x2be431040298e42) (w 0xf92025c0a9098a 0x68c45640a38742 0x7be1078a5f0253 0xbe616e882f14c5)) (q (w 0x118c39986c70e41 0x1c341f28f2686a7 0x3c0058e5904fa 0x1bc437e88490022) (w 0xdec61383530c82 0x1c3472c435388c6 0x447d0884915e2 0x111c22587111c52))))))) (q (q (q (q (q (q (w 0xf946d244e586a6 0x44005827d09ca 0x1c44714800f1092 0x13961a984470896) (w 0x59c1698f4d0565 0xace004826b00a6 0x2564310c70b12a5 0x36c2e382b28d8f)) (q (w 0x1ab425984850aa2 0x2f443698b550e76 0x1c9c39586f10df6 0x10e4004800d0e42) (w 0x197c2348297089a 0xace272838106a6 0x197c2348a8304d5 0xd4c22684e50702))) (q (q (w 0x197c3558028905f 0xa6272838106a6 0x218c4a485f90095 0x2554452894d1296) (w 0x261426289948097 0x1f410d8e009233 0x3abc2d7421b800e 0x15c410d828d02da)) (q (w 0x380210dc2971bf2 0x2be62b881e5000e 0x2a9c206870b12b1 0x394e32685149c77) (w 0x38ec3d387f1065e 0x2a438588749c77 0x1c344e44e3b9c76 0x1b1a71dce3b1276)))) (q (q (q (w 0x2712363ce3b05ba 0x3c9e4e78e3b8e16 0x2be40ea80270d8e 0x67410a82171e9a) (w 0x15742ab85030436 0x14b42598def05ea 0x2f44369873b0d5a 0xa4390872b0df6)) (q (w 0x112c21c8423105e 0xd4c2348e95089a 0x197c7ac82b30702 0x1544242402789ca) (w 0x1cac37d86d30966 0x197c1c0829706a6 0x197c013872109ca 0x6d4094402789ca))) (q (q (w 0x4a62628bc68053 0x1f6a10ac6a916bd 0x10e4399421b8e1e 0xd4e05489908567) (w 0x1396386870f1391 0x13942abcd851281 0x20be0a285a88d8f 0x3c008800b11f1)) (q (w 0x92c123885695f3 0x80c035809896bf 0x6d444d4bd18412 0x6944524ff18356) (w 0x24f474c89309fe7 0x8dc11d886a9feb 0xcac5288a5e9fef 0x3fee00780129ff3))))) (q (q (q (q (w 0xcaa57cc9a715f1 0x2c3ed4ad395a6 0x26d47fec00f0022 0x39660088e589fff) (w 0x2a761958a9d0a25 0x12a800c0a51ff1 0x218c12589490a6e 0x15a46f8404b914a)) (q (w 0x12dc4ec4df18c22 0x12c44ec5003895a 0x136c78050058952 0x3ecc374811b0502) (w 0x400c2428a8f0b16 0x17ac5e08df116fa 0x2872803c5690c22 0x2f9a804ced50166))) (q (q (w 0x17c704500b8d66 0x119a02fc32d0652 0xba4525500d84c2 0x40461ac845aa01f) (w 0x404e1f9823908b1 0xaf632382bd0cb5 0xf3c7698a0b04f9 0xf2c1f283e7006a)) (q (w 0xf2c14a8c30806b 0x405e0598984a02b 0x26c280cc0b31635 0x1c3438489af0dea) (w 0x2c2a37ad015126a 0x1c7a80ac357014a 0x25b280dc6410c7a 0x271280ecb7b13be)))) (q (q (q (w 0xcb4531893d054a 0x3dc1668388a03f 0x8e446b502181f6 0xdcc23350239122) (w 0x10d41738a4aa04b 0x40a61d586e8a04f 0x2c5e58b8f1f1ee9 0x3c7e316867f05ed)) (q (w 0x175a815c37908cd 0x17cc102491b9236 0x40be052820ea05b 0xb748005031836a) (w 0x40d61ff8cb4a067 0x37a60e08de90449 0x301a81bc4df0d11 0x7c1534c078b6e))) (q (q (w 0x1f5a00fc3290656 0x1e8400f50398b66 0x13cc348401f8e8e 0x1e8617783488d23) (w 0x123a734c4411cd1 0x2e723f2c74b0fca 0x136c293503b837e 0x6c439f503d8176)) (q (w 0x1a5c2678684a07f 0x410e0ce8ae2a083 0x1fea822c3651c85 0x1ab439e47fb893e) (w 0x41262228bd6a08f 0x84e2068aa90425 0x2bba554c49f0fa9 0x32fc657504b878e)))))) (q (q (q (q (q (w 0x1892826c6a10e6e 0x2cb454886bd1cca 0x1f7a732c7cd0f9e 0xac5a3504f8b66) (w 0x2d1e1e681950322 0x1992828c80717b1 0x35da829c723096e 0x172439350558bf2)) (q (w 0x102a82bc69f0cbe 0x2ea440f50598346 0x41762fc8a96a0b7 0x102a82fc6f10e69) (w 0x149a830c45907ae 0x11a22acc9eb0ab2 0x17e479f506384be 0x14142424f3f8f7e))) (q (q (w 0x842832c6cf1652 0x6b481f506787b2 0x41a63288f58a07f 0xcb2835c6fb16a9) (w 0x2aec39a506d869e 0x2bc0558748a0df 0x41ce09183b0a0e3 0x1af435d84a10cb5)) (q (w 0x1b3a250c305061a 0x419283ac6950d52 0x2cc10950658b0a 0x41e6528832aa0ef) (w 0x1a245ad80771bf5 0x41ee2628c4a96b7 0x41f63cc88010b79 0x41fe187831b0d09)))) (q (q (q (w 0x1b3c36886a319f9 0x33f62a88ee68d47 0x37841f54ee78d46 0x420616e84089bc3) (w 0x102a841c1451401 0x1ee45008a5794ae 0x6d422d87c913e2 0x332e665845ca10b)) (q (w 0x34aa765cf0b1d95 0x12dc69d5087997e 0x32ba69dcacb1eb2 0x2b2c7ac905f096e) (w 0x340c37e9052a113 0x422e2d8838ea0a7 0xa6437e83c71d79 0x423e38b8622a11b))) (q (q (w 0x2b2a848c4c51539 0x1bf475e50938b62 0x41a68348bfaa12b 0x1a1284bc3c707c9) (w 0x2cc52f4cdb99b6 0x347e1d68d1ea133 0x2db284dc5f31895 0xaa47864b6d898a)) (q (w 0x427e32186baa13b 0x844150814507d5 0x298a851c32f2143 0xf8a708c2dd1c22) (w 0xf8e1e38295168e 0x81a5a3c02b032d 0xd5c5ae4f159e2a 0x287650e862696bb))))) (q (q (q (q (w 0xfac16a82a1064d 0x108c0ce8145083e 0x1e4c22d820f0422 0x33aa193c7d10f5e) (w 0x1df40dd4ceb85d6 0x294419747458e8a 0xc5420f477d8422 0x197c49f4a51863a)) (q (w 0x16c46e850a59b4a 0x429e29e87de9ba3 0xd861f8836108b9 0x10c2854c5b11559) (w 0x3345b54fa99f52 0x42ae0528a8896d7 0x1c8a856c4e90909 0x198c39350af8b92))) (q (q (w 0x18c19750b1890a 0xd5c85550b38542 0x42de25d8054a16b 0x3a14433853510e5) (w 0x34d41878ba29d0b 0x2ef60d28bbc9747 0x42e632f83830da1 0xda41a450bb8a9e)) (q (w 0x42fe1fd828aa17b 0xd2a860c0b30421 0x3faa861c36f0552 0x417c1d94feb801e) (w 0x110c0e281f51a0e 0x81c34d8098a18b 0xc54006813705ee 0x26682f87370766)))) (q (q (q (w 0xecc588811b032d 0x1343918acb0df6 0x406c49088491242 0x43263318484a18f) (w 0x77a865c04d032d 0x65a866c011001e 0x2b3c13f50cf8282 0x1cda868cc690836)) (q (w 0x434e65784850d3e 0x4356220843d15f1 0x2cd486bc3db0659 0x436e3a786baa1b3) (w 0x1dce0a887430ee5 0x274286ec357064d 0x274a86fc9d50d2a 0x3e7a870c8751ade))) (q (q (w 0xd43994f9f8882 0x17e45de4035887a 0x438e1ac89ac977b 0x342a04cc0990839) (w 0x106a685c299062a 0x177420e485190a2 0xe0c36650e58e6e 0x3962873c73b0cbe)) (q (w 0x3fac3414e59937e 0x33c2874c73b1f42 0x2b4c3124cf18882 0x107c2f982d521d7) (w 0x2a45a450ed8e6e 0x421c35150ef86ae 0x107c698830f0df6 0x421e39d844114a2)))))))) (q (q (q (q (q (q (q (w 0x439a878c4411f35 0x19ec17b5057a0ae 0x207452885ef00f6 0x73439a841d0e6e) (w 0x17be6d486090886 0x29325dacbb50f1d 0x439e1ac85351cca 0x3332879c6610da1)) (q (w 0x30b233dc07b0cf6 0x422c3134c2d86b2 0x1f3c5968a910d7e 0x9f41f24ccd8f9a) (w 0x43d6005800f2117 0x3ce423d8b29219d 0x43de38289aea19f 0x433a87cc70b0fb5))) (q (q (w 0x206c76a50cf8e76 0x1314483481b985a 0x24c43868990a1f7 0x14d440a8ed4a1fb) (w 0xecc3708688902b 0x1cec20d8dcd1f5a 0x44061ac8814a1ff 0x43aa2c7c58f1621)) (q (w 0x43ae2ae8e85203a 0x2a52881c5f3040d 0x6944cf4a958a6e 0x2a4c52651059172) (w 0x2cd4833832ca20f 0xd5c3e887af0f26 0x442624b85aaa0cf 0x207c20f87931ab9)))) (q (q (q (w 0x3a14875862505aa 0x10b42978d929abb 0x14dc8338d869b27 0x43ae387886e9b0f) (w 0xae47d4510b9b0e 0xcac19683bf05fe 0x1f443d78b3508b6 0x14dc1ab8625103e)) (q (w 0x443649b88e310c2 0x3ea2885d10b0ab9 0xcac1f7910f85fe 0x1ebc59a836108b6) (w 0xd5c312881f0fa2 0x22fc469885b0a6e 0x3904201910d2216 0x344473a43618aba))) (q (q (w 0x1e4c107819d210e 0x357429b8625103e 0x406c1b088c910ca 0x26f21b0c55d1c82) (w 0x16f440184770e1a 0x11b427585770936 0x207c28985150c4e 0x357629b90670fee)) (q (w 0x2662218099083d 0x3fac34d90c91505 0x43147cf841b10a2 0x1cd439b86fb0132) (w 0x110c07283610be6 0x248480d826f03d2 0x185c11685c70c32 0xd8638488768133))))) (q (q (q (q (w 0x7a4201910d1b0e 0x2d72843c55d15d2 0x231446f885b152a 0x2ad472090871192) (w 0x265c2ff4a958aba 0x131438490dea10f 0x13ac2bb849b210e 0x14543138c2d08da)) (q (w 0x1fdc40f88450a26 0xd84345853720ce 0x3cda862c5f30e6e 0x1fdc4228ff5185a) (w 0xfe48874f378d16 0x2cd422d832b07fa 0x3cdc7fac7d10f5e 0x24cc4a1853706ae))) (q (q (w 0x431449b88e310c2 0x2b2457485f30e6e 0x110c2f78ab5152a 0x8b41378e4103d2) (w 0x26430c855d0806 0x1c3c4d440998c2e 0x26454ac9350bdf 0x290652087c88133)) (q (w 0x53c1ec87af00bd 0x1894804881f029a 0x1a2c5da414d8a6a 0x17cc0f58737041e) (w 0xfbc1f8845b029a 0x14d405990e71cca 0x342c7cf414d86b2 0x171c56590fc829f)))) (q (q (q (w 0xba487f873287df 0x44c86543f18d3a 0x10740ef8feb02ae 0x18448638acf0836) (w 0x1cda732c5c71242 0x194488085f3029e 0x53e2e38a831596 0x2cc10785f920a1)) (q (w 0x236c882899f139a 0x154430750c59172 0xdf437d90fd8d9e 0x1cec8788d310d42) (w 0x41468288dd4a1ff 0x25844b591018bf2 0x53c45388c91caa 0x39941f890ff218a))) (q (q (w 0x171c49086111d06 0xfc61c786be829f 0x116c3e6910b965a 0x274a886c53506b2) (w 0x1082887c93f0e1a 0x25ba888cfeb219a 0x443c886892d0e1a 0x2b2c8888a830cbe)) (q (w 0x53c2118441218e 0x171c741892107de 0x974131822d0c22 0xd6486b8a4c829f) (w 0x269c73290ff135a 0x1f243c78aaf126a 0x1844589820f13e2 0x415c87143ef91a2)))))) (q (q (q (q (q (w 0xfbc21190d508b6 0x83c4f887c9134e 0x2cc46886111626 0x53c4b1898511a2) (w 0x53e12e8263045a 0x413a1f7ca4108b9 0x188c7da8a418a5e 0x2a441078c070c4a)) (q (w 0x39963e487cf13e2 0x17f62fe85fb0fbd 0x29063128a410c45 0x2704486814d1179) (w 0x53687383f51302 0x250c6ea89f10e31 0xd640a689331146 0x188a0a6c0b30a6a))) (q (q (w 0x116460386251b26 0x1f24409835106aa 0x17e41fa89f107de 0x24144dc89d5041e) (w 0x24fc4be9105133e 0x43f26c9c0b31172 0x34c435090f10b16 0x154451b4d318e76)) (q (w 0x1a5483a87370e66 0x431e38488bca09f 0x3e12698c37d1a61 0xd3c1c1832b1826) (w 0x274486f904f0e66 0x1e3c57e8aaf17b2 0x268c2fc8dd50f16 0x431c3848d310166)))) (q (q (q (w 0x3692609c6110aba 0x413c39983830df2 0x2bf45ec893d0d2a 0x3754382878b1282) (w 0x24cc45189430bf2 0x5346c98d311826 0x2b242ae86110166 0x19b471f414d95d2)) (q (w 0x3b5425f85d10d16 0x2a441078e51185a 0xb544f88af7165a 0x2d243e487cd0f9e) (w 0x2cc39d835908b6 0x83c1fa8c7e8cdb 0x304e49f910513aa 0x14c463fc52f1455))) (q (q (w 0x188c1e0857906a2 0x7c422c845b0c4a 0x27c43c187c91026 0x6946ea82b50f16) (w 0x22f44d18f850bf2 0x2cc4c089c1121a 0x15e41a88c7e9a63 0x301c31286230782)) (q (w 0x204c0f8845908b6 0x1e2c4f887830f92 0x17e46ea81a5056a 0x24bc49988a31b4a) (w 0x34c4384893711c6 0x10f45748ac90166 0x18440a684230882 0x53c55a8aeb0aba))))) (q (q (q (q (w 0x157404c826304ba 0xac204cc617045a 0xb2c2e3813d168e 0x536541816307d6) (w 0x16aa0a7c5f30c49 0x5342b883c194e2 0x9bc1d583eb0596 0x3e642e381631506)) (q (w 0x26459386190c22 0x65c02182b0829b 0x1c8c1f582cb0b1e 0x3e642e381631506) (w 0x53604c814d04c6 0x29025a3cde307d5 0xc9c3a6881f180e 0x10b421783ef07fa))) (q (q (w 0xcb2520c0b30846 0x1f247328a150046 0x2cc520845b1512 0x204c60385fc9483) (w 0x83c1fe89f10e9a 0x10b421781eb07de 0x17f263fc0b30846 0x4240d080230e96)) (q (w 0x2a44107832d180e 0x1f243e789f1142a 0x2cc63f845b1512 0x34c61d58f9898ff) (w 0x364e4c987051322 0x126c27585f520f9 0x145428986250c4e 0x14dc86e87f7103e)))) (q (q (q (w 0x26c443b88df1346 0x423a6f1c9811382 0xc9e1f78327103e 0xc9c1ab870510e9) (w 0x157430c8e411a62 0x11ec01c8496864f 0x20745b187030b56 0x58c7cc83eb073e)) (q (w 0x34c419385f30e6a 0xd5c7fa43278886 0x18641938c4287df 0xc9c69890f6864f) (w 0x8b40ba8d931bc6 0x9bc308814d0132 0x157430b86191c82 0x317e2438c5e864f))) (q (q (w 0x25c41f383ab15c9 0x58c0a6832715cb 0x1e4c6ea43278132 0xdf41c18f849bc7) (w 0x275486f86cf006a 0x2f643128ed50a5a 0x1e2c4f88afd1026 0x268c45e85f91baa)) (q (w 0x1574059873b1362 0x38fe38289a0806b 0x413a732c7051175 0x274c4e78a41069e) (w 0x3b54484897f137a 0x2bf4409870517b2 0x39946ea878b13e2 0x3a544e74a418166))))))) (q (q (q (q (q (q (w 0x2bf43828bd913a6 0xb1c7328dd50f16 0xf9c7d183eb0596 0x290421184410cda) (w 0x29060598e831c7e 0x121424b85830b55 0x1b445098553032e 0x1345c883eb0596)) (q (w 0x43c464d83e71f46 0x31fc1a78359133e 0x265c4798975115a 0x34c452085f30e76) (w 0x31fe30881631d06 0x290463f85f91cc9 0x43dc3088d3102c6 0x157430880351a62))) (q (q (w 0x290638288dc806b 0x364c01a88df1a62 0x18640a68617045a 0xd619382630132) (w 0x2b92193c3ab07cd 0x2640a68163006a 0x2c6c1528952806b 0x41e0838c1a8133)) (q (w 0x10b421782b91581 0x1f3c22d845d065a 0x2c8c844414d8f5a 0x10b62288f9a854b) (w 0x10be4c181ab1155 0x102a572c5c91241 0x207a3ddc32d0f76 0x14dc0f48a1707de)))) (q (q (q (w 0x82c116886304de 0x31fe059894f11ce 0x116458683b90815 0x41d465f8dee961b) (w 0x326e39d86950d0a 0x35766c38acb1ab9 0x1eb26c9c71102ea 0x3bec19685ab18be)) (q (w 0xfac1f387230542 0x171c6c9892b02c6 0x185c4a4853706ae 0x291c35f895698bf) (w 0x17cc2d589550e26 0x256424384bf098a 0x1c1428a85130c4a 0x16c43fb881f108a))) (q (q (w 0x24ac0b18c7f07de 0x14dc62f895b0e12 0x25244a5886306ae 0x184411688e7129e) (w 0x9bc0f486171c82 0x1f2486c43ef8c32 0xd5c3c789f1155e 0x24c47f6886714c2)) (q (w 0x291e30c86171c82 0x336a62fc7111ab9 0x24f416a87f31e6e 0x40cc7fc878f0f26) (w 0x14dc62f89332132 0x317e0ba873b06ae 0x291c62f90eb10c1 0x186430b8e410c22))))) (q (q (q (q (w 0xb2c1e04a478b8e 0x2a0c39183eb1df6 0x291c1e0c1631f32 0x2982523c55d0b8e) (w 0x3fb44338b5d13e6 0x185c72089311326 0x16cc8434b5d8c32 0x301c50b84eb18bf)) (q (w 0x419c3fb881f0a26 0x268c49989751b0e 0x1d6c3af4c7f8a6e 0x189427a80870036) (w 0x204c07480e7065a 0xb6c16b8767155e 0x3fe4410878f13e2 0x14dc63f81b52132))) (q (q (w 0xd84430401b86ae 0x39043088b5d0036 0x378200dc6190c2e 0xd5c16bc78f155e) (w 0x39047f6886714c2 0x317a1b0c6190c2e 0x301c3128a1709ea 0x1d9c40984f581ce)) (q (w 0x25d429b878f13e2 0x1da454884f48eb7 0xcaa27ac9750a6e 0x1f3c3d6845b080a) (w 0x268c3ad820f09ea 0xb5c84c44f586ae 0x21ba27ac35709ea 0x13d43adc8770e0e)))) (q (q (q (w 0x291c00d816306c2 0x1844116817507de 0xd42ae86171c82 0x6e30c826f03d2) (w 0x3914137c16307d5 0x1e3c557832d0542 0x2654435909906ae 0x390400d894d130a)) (q (w 0x186401a855d045a 0x26200dc6110c2e 0x266196845d07b2 0x2641b0c34f20e9) (w 0x14b43e4878f155e 0x37544f888130c4a 0x2641b0814c8133 0x253c47381750e22))) (q (q (w 0x204c312852d0f22 0x369a04ccdd513e2 0x117422d82ff077e 0x1f7c83a834f0656) (w 0x255c04c895b0b66 0x2554296852f0a62 0x2f6431286231daa 0x2bf455787c91026)) (q (w 0x37543c5878f13e2 0x252c45280b31d22 0x239c4a3894f1292 0x116c192840c8133) (w 0x2aa20a6c7cf0f7e 0x188c2bc810309e2 0x7c40f98a010c4a 0x5343c287911522)))))) (q (q (q (q (q (w 0x10bc45584290bf2 0x25cc47789871fda 0x185c05780b30156 0x1b6c3fd41038c22) (w 0x188c2ba810d09e2 0x41540f9840b0c4a 0x10bc45584290bf2 0x184430b89871fda)) (q (w 0xe6456589a0864b 0x34fc021819686c3 0x58c7cc83eb0b1e 0x2a0c39183611266) (w 0x10a40d1866d133e 0x204c2e38325115a 0x1e0c5538afd13e2 0x184408181ef0f16))) (q (q (w 0x228c38788b486c3 0xf5c49b87b08733 0xd441aa83bd0db6 0x116420581f1021a) (w 0x10a42fc905508b6 0x2bf455387830732 0x4364f887c90f16 0x16ac0278043092d)) (q (w 0x1c8c2c78efb032e 0x6d408681631f32 0x7bc30b85c706c2 0x436308855d0206) (w 0x7cc16d852f0109 0x1d842fe84070c4a 0x3e646d0874d0726 0x24cc1a8835507f2)))) (q (q (q (w 0x68c384845b08b2 0x25d44568c070852 0x268c7f6899711e6 0x1f243c58aa70f06) (w 0x40c0f789f11026 0x1e0c19240858c22 0x204c3c58afd154e 0x184408181ef13e2)) (q (w 0xb6e86388a283e7 0xf5c29690751279 0x18945ec8c13069e 0x19b422d84590816) (w 0x2a9c16d84290bf2 0x204c3e4878b15fa 0xc960f781b513e2 0x312c31184c12071))) (q (q (w 0x17d43eb4361980e 0xd8660383610bee 0x36841fc842508b1 0x22c444e88bd06c2) (w 0xe4c7cc43bd9152 0xef421483d98816 0x7cc19281631bc2 0x204c0868085036a)) (q (w 0x2a9c57e8aaf0f92 0x7bc3c5878f13e2 0x157411680990206 0x38c3088617006a) (w 0x24d2042c01b04c6 0xe4c22c83d71f32 0x27c455387c90816 0x2c4c84c84290f16))))) (q (q (q (q (w 0x25344c28995115e 0x8b400d8263010a 0x184430b80350aba 0x37241e088c48037) (w 0x237a042c6190b8e 0x6c04280999886 0x16f200dc619006a 0x21623b880314b6)) (q (w 0x2084312849b0bea 0x14dc636895d12ca 0x219429b85130982 0x23244b1822d02ea) (w 0x258430b895f0c32 0x15d404241038c22 0x259431286230a62 0x312c26085f912ba))) (q (q (w 0x98c45385f920aa 0x2bf43f988130206 0x6d43c5878f13e2 0x257c72a896114be) (w 0x6c4b189451192 0x157430c86170c22 0x6e0ba822d006a 0x1d1a01ac9371581)) (q (w 0x3faa042c73f0586 0x2122081c41b1f3e 0x40e56381031a16 0x4362d8861d07e1) (w 0x40e82f81030e6d 0x3aca0f9c3a710a1 0x3e8c61842c38882 0xef60488204864b)))) (q (q (q (w 0x77a1e0cda11995 0x1a0a1ebc0070012 0xfbe39d8a5105d2 0x6640c885891621) (w 0x3c7d18fde87e3 0x126e4249110880f 0x26247e082e71fdd 0x76447844f19a1a)) (q (w 0x10fc75944f583b6 0x40e68381028aeb 0x15e600580111ff5 0xfc2336c3cb1091) (w 0x57c63483eb0056 0x1c00481e687e3 0x1da679487228ebf 0x3b723c2c1b51255))) (q (q (w 0x371c3068caf0b92 0x244228829b026e 0xef622883bc8ff7 0x642433c13d0401) (w 0xf840cc489d8276 0x1bec24284bb1862 0x2c8c2e487270e46 0x11443068d168b93)) (q (w 0x239e1ab90329163 0x1c9c56582cb1e19 0x259642490f4929f 0x261e09d844f0405) (w 0x3d2523c2812115 0x2d4c4e84aa98112 0xfac85987489583 0x2c4e30b80e49623)))))))))) (q (q (q (q (q (q (w 0x163c47881c909e1 0x2a0c39182cb0056 0xf9c0cc8195164e 0x6c589816307d6) (w 0x4062278c5c70c2e 0x1d521edc3db07ba 0x117458587c907be 0xf6e059824107b6)) (q (w 0xf6c1eecacb0aad 0x266a2abc55d0b8e 0x18443aac9330e1e 0x197c4908ffc96a7) (w 0x1cec36786d114a2 0x41d44e24b5da036 0x18942eb852d098a 0x27c4409878b15fa))) (q (q (w 0x2a0c32f81029827 0x14b40ce8b5c8207 0x40c2f986251826 0x204c2e3870f138e) (w 0x317e2e383dd13e2 0x2d74081852d029d 0xcbc3d68a91138e 0x171c2ae870f07be)) (q (w 0x3ff2081c41f05aa 0xecc38587fb20ae 0x248439186f11282 0x40c49f88611146) (w 0x37540a2819d083a 0x406c62f8211041e 0x40e2ae80b30b8e 0x1c3c3868acb1391)))) (q (q (q (w 0xecc22090a48767 0x171c5418723079e 0xd3c1208b530206 0x13c42ab835706b2) (w 0x125a081c55d0036 0xb2c42043df800e 0x13c61f58a830332 0x171c081855782c6)) (q (w 0x1fee4f781038036 0x2d764eb870b1395 0x8c3b94c5f9a62 0x40c62f87fa8ee7) (w 0x317e38489328207 0x6bc3b94c6d8c22 0x2854107832d0366 0x116c54487c913e2))) (q (q (w 0x1c1438389c88ee7 0xcba665cd3118ff 0x1fea13ac27704ea 0x2d4a081c1031996) (w 0x18444d185c70aae 0x2a9c3e490608aaf 0x271a3fdc78b13e2 0x272482f85f31826)) (q (w 0xd644a981b52132 0xf6c387870d069e 0xf7421182410aba 0x40c2ab8b130b8e) (w 0x42621edc9ef0036 0x1c3c4a981b50ff6 0xd21eec2410aba 0x1f2420584590772))))) (q (q (q (q (w 0xd543c589f1154e 0x1dcc0da909906a2 0x2cc471892f1256 0x9040ba83db07ba) (w 0x6c08185571626 0x114475c40358aba 0x171c27843db8d3a 0xe8c7cc43dd82c6)) (q (w 0x3e0c09d819489e3 0x2e2a3fdc9c31a26 0x284c2e2869f0aa2 0x10a445e904d0ff6) (w 0x270c0b1873b0846 0xd544ea8877161a 0xd3c1ac835106ae 0x27c416b8aa70f92))) (q (q (w 0x6d484c80b30f16 0x58c1ee895b1326 0x5d42ab803507aa 0x185c120855d0036) (w 0x185c47d40358206 0x1fee384892a8aaf 0x238c49783610781 0x1f244098709126e)) (q (w 0x10943c589f115fa 0x155c3fd9099084e 0x36821e0cc6d0482 0x102c22c83610772) (w 0x2a9c57e87c91026 0x6d484c878b13e2 0x238c497892b0ee6 0x23ec0598709126e)))) (q (q (q (w 0x185c1208c6d0782 0x266a1dcc55d02ea 0x155e30883c18e0e 0x262a3b9c70712a5) (w 0x23ee30b87fb8e0e 0x1e2c57e83611b41 0x90484c89f11026 0x11ac236890686c3)) (q (w 0x2c3413a8360961b 0xb5c55787071366 0x23ec05990990f1e 0x9043b981b5084a) (w 0xd41dc855702c6 0xf6216bc55d0206 0x23ec84c878b154e 0x155c16b8773036a))) (q (q (w 0xd41dc82410aba 0x22407b40358206 0x102448f832e8207 0xd8638589a885af) (w 0x426c39b43b9935e 0xf7450343d995fa 0xd601a801b152a 0x22da1eeced5127d)) (q (w 0x1cec6de4773898a 0x93412a885891f7 0x2c4e0aa87d8923f 0x17525a9c6191dad) (w 0x39ba263c5d7098e 0x163c16485c91162 0x6547cc819907d6 0x18642e389210e46)))))) (q (w 0x18645a9809902c6 0x17267d088fa8b1f 0x17225a9c83d1af1 0x185430d8feb001e) (w 0xb93 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,1004408281698148505),(15,411078048925814595148352666896638757109794),(19,16712081601),(20,981870484633411611),(26,8228112643670694961183),(27,122060287918215),(32,203543699398976242476939802418115188018589915515330574),(36,65289410570967669760229511),(37,38884340952089902338810253204984905775),(40,954875282531164297),(47,3367548648892260790728930442054176270729756678),(64,25942769225118331704186684376394212782683042488326),(65,1121529913046163639),(66,16616688727486171559200521059907477510),(76,16644292638),(77,1067447680156934282),(81,100617462005907),(110,927837191354318991),(111,132505044336841),(114,13825917006),(129,62870046285209169762017416),(131,136905372188702),(134,111230362392054681878339632),(135,127242468005662085500534803),(148,264946977058585753522872246294),(154,58654213782778251633642296189116481565),(156,64383048328715367900954771),(166,1059696320886729280101571313679),(167,1585388571379499040),(169,716156463526002742),(190,212523165492200682788326650029407069528578917757329434),(238,7490215850328657715346),(240,981886983952629915),(241,125903880405126),(247,86446239585456102966550542),(249,73450877464594764864536748),(265,18136064199188363872485390),(266,132506923581610),(269,80273610948663),(311,12282282137),(314,166029410197518),(317,29922832695026112912244742),(318,91819019944070),(319,94018043199622),(320,98416089710726),(321,124804368777350),(325,14905419600110310195234),(326,92918531571846),(327,95117554827398),(328,99515601338502),(335,194621209362531),(338,136905506652317),(339,10847144912192706764806),(344,95668787273862),(345,134156257861819),(350,1621361843598065703),(351,136905036882101),(353,102815948292235),(363,777517625322378296533425930254),(365,136351656935452),(377,837765199746654346),(378,1053944579064430763),(379,1053937981860438154),(380,32644945066125572801159182),(385,901329760518984575619112189995),(387,6715331001493094449206),(402,8412557571358866112680),(403,133603213631638),(425,8929151935873978343439),(430,16617053857906804223007045228454756369),(432,942176),(451,7084346957107501006992),(454,1080969475564880016),(455,16711876713),(460,12215091228),(462,11289920813158069854226),(472,837769598330101906),(473,16711876663),(474,1089973376486105234),(476,1982560),(478,8117346603139205382289),(480,14630723674),(482,128150416794022560659816468),(491,981871590655615111),(492,126039224404754645062737951),(493,1121529913650028701),(494,871582329921136333856434470944),(495,113263121064075),(497,57128497300361709953925264),(503,8670987650767372263578),(504,824246703209259143),(515,68915671624570731414896779),(524,6899906541816393212043),(534,132505916514461),(535,8043708243427744768027),(571,14794739153262386675778),(582,1468216364308684806),(583,1468229558448218118),(589,564566551271195428713596698780),(592,911232676665532739478851264552),(594,9187582050477058711698),(595,124523196739434889154707464),(601,16711819465),(611,57491443542417847953778846112267059206),(612,12175256455500821782538),(613,12175328519691929477130),(626,1982519),(632,133602945179801),(634,8080601748622762098766),(654,66499000698578620929720463),(657,936862535504150670),(658,1085495067505451184),(668,2292167328366708793777896890294289),(683,14966267994),(684,594283158134599380445175087246),(686,1425454),(688,1522279351851835410),(698,842268248611438731),(700,8412526040113757683728),(711,1004398385153908766),(712,133604958249113),(723,68916963018270675221815443),(740,71032804622058760063746207),(751,1121529913650462902),(759,786487),(766,123314123386407213708361757),(767,247616118703174372530829410332),(769,1026942225773822109),(771,132504104468625),(784,12483190842),(788,106389936675052951844421657),(790,16040878255),(791,1917155),(792,1982691),(796,1675403390463148084),(813,13282196222757367775272),(818,131957033337000),(819,133051511005214),(822,1103507265045233832),(829,130305953980587),(830,591806371546135859858295660754),(840,269902968788200383292715319340),(841,29319845722916825340444701),(849,616566986126428274670519582893),(851,1080994218401956012),(867,1982646),(887,932347939015483531),(890,134702322532448),(897,1117027414004367540),(908,1020099166546597742856454406176),(924,9187541526327286505660),(927,14351864145614343323654),(928,986375739971518560),(929,14499438098204019736582),(930,1825580289944514897476308764278790),(931,14315123789751604543522),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(935,3023169),(936,750253929316182053738829234190),(937,3547451),(938,14631223386),(941,16644177936),(942,3318025),(943,981886983952621703),(944,3318029),(945,3186959),(947,3481873),(948,9187505488183344824501),(949,3547409),(950,14499591230488700059682),(951,120959232483488),(952,3186967),(953,8633778838071021232156),(956,3449113),(957,3547417),(958,14206428078128464511811598),(961,3416349),(962,6863008500583537827867),(963,3547421),(964,3023135),(968,3514655),(969,3547423),(970,14647165183078376472610),(971,14794739135668052885538),(972,14499591248083033849922),(973,3187043),(974,3187015),(975,819690869933482013),(976,8781708621766947094667),(978,1876188),(981,4827763193918320733557128191672454),(983,3547439),(984,282280554095039643588122443794),(986,14647165200672710262850),(988,3383611),(989,148570638214975554762364370958),(992,932333094467453063),(994,3350845),(995,80273610948675),(1000,3547457),(1001,3318091),(1002,2028448957264014187361744988487686),(1003,14942313105852063088706),(1004,711649014735487006),(1005,80273610948710),(1006,1089951383434608754),(1007,15052993570294320398402),(1008,1080944184179867760),(1010,252561531298705554139634548742),(1011,702641815480746012),(1012,3187019),(1013,1116972981198831736),(1015,3023183),(1017,3481935),(1018,990912328639307915),(1021,13825417294),(1026,3383643),(1027,2842911),(1029,3514715),(1031,68915893012521213693763723),(1032,1053941280395296874),(1034,34155991763780352463994912),(1037,279807093454708262015361998880),(1038,136355885244595),(1040,3579064710499651502097),(1041,3383655),(1045,2434149150677748454006948261855266),(1046,34156139382775536758947882),(1047,122060287918103),(1048,1562807901146923050),(1053,2842959),(1055,134156593750236),(1056,95668787273865),(1060,1026919683100868776),(1061,3449209),(1062,11806208973589243494429),(1063,8892402621749313249456),(1064,8633923006042299809964),(1065,8633918497494601515146),(1066,3383659),(1070,1053958323832209555),(1071,34155991763778151360233489),(1075,66498779112442267255906444),(1086,684627416971264024),(1087,12953542816),(1102,6678442016945168629896),(1103,12282150951),(1104,1026932878515363993),(1112,13758734493),(1120,74962293218732606435729608),(1121,3724635548803174591655555377533704620600590366),(1136,16376365229),(1138,819735405792378934),(1139,264946673867810079443064709137),(1140,837749804301860922),(1141,864771402066083904),(1142,133605831188693),(1144,927821796849270862),(1146,981864992377716826),(1148,80273610948704),(1149,71032730835103358228185226),(1151,133605831123122),(1153,24181431311140196295327758),(1155,23879015370781403396653070),(1157,1292583126337929242),(1159,1099010266179010764),(1161,8191178615430451511443),(1162,1080992568329224366),(1164,981897975645864011),(1165,27808651491857247890653210),(1166,1094495120471482569),(1167,702640713217089569),(1168,16711876789),(1169,1445708812606111776),(1170,29319698112943135964528654),(1191,9187451428493732511913),(1202,8412539555310954938514),(1219,8117382631936224346265),(1260,133605361385670),(1261,783705507583754289),(1262,1639370194860736556),(1263,864786795631353905),(1264,12322934001327489499206),(1265,100954456603859264345817158),(1266,16107118704),(1267,16644964464),(1268,125359158403281),(1269,8781650092016033931406),(1270,911181903773496907051444265040),(1271,2031798),(1272,3383583),(1273,2629919),(1274,1445673074652561430),(1275,136347026006112),(1276,136349643227225),(1277,1445681871819456550),(1278,1292568831210160160),(1279,1117024659184681049),(1280,10551947470165694996502),(1281,5801383230797183359292692140400662),(1282,10201538584),(1283,2031712),(1284,6420237140058287759494),(1285,846779546229465235),(1286,71939757236698009872507022),(1287,1292568830941724704),(1288,1117012018828288152),(1289,125358889861273),(1290,3383599),(1291,12986944725439260139551),(1292,981886980193509403),(1293,2892063),(1294,29319698112917294823948302),(1295,136355548889191),(1296,136350045888542),(1297,131957033336999),(1298,1080943082252017745),(1299,8855148803293056737310),(1300,8191142586633432547467),(1301,2028448957264014187371642338213922),(1302,131953610063975),(1303,1058466873409683663),(1304,1094496770007457994),(1305,1071975472530317447),(1306,589328375662890811123247399054),(1307,1103503419372044444),(1308,1026937277300465809),(1309,8412670174545636294795),(1310,8670987630975357599883),(1311,103366643630123),(1312,133051511152670),(1313,100617059221639),(1314,100617059246215),(1315,100615112966278),(1316,34156139261147557071765518),(1317,1094478076094898346),(1318,11806425149669892284448),(1319,8855419025868775497821),(1320,130304678666394),(1321,8855139778499468304443),(1322,16644522042),(1323,11585379470010715684887),(1324,12987016787981636935697),(1325,12885893184),(1326,8412715208892306628743),(1327,10551947470165694996494),(1328,86441775180659589822799886),(1329,11142315338119512449038),(1330,8892199937224012447774),(1331,105563720646689),(1332,1094477525801844870),(1333,100615985512590),(1334,109962371203209),(1335,122059818082454),(1336,109413085282471),(1337,8892357580805304279174),(1338,1062978716488294539),(1339,1364608281359892494),(1340,10551974489564368805902),(1341,8818597626656576594058),(1342,19647258443765338347929626),(1343,132506923630800),(1344,1085498367852232874),(1345,16712007833),(1346,136905506832562),(1347,1085498367852429514),(1348,19647258394216945615552526),(1349,103914385440826),(1350,999887088878035086),(1351,1026942225639629000),(1352,3514721),(1353,2892097),(1354,1491040),(1355,29319845686888028321480733),(1356,132504104542368),(1357,3514703),(1358,24181431311148993462222862),(1359,24181431293134594952708110),(1360,1292586425543950368),(1361,2892123),(1362,2842939),(1363,3416379),(1364,53198639728292136364368008),(1365,120410416455834),(1366,29319845722916825407553568),(1367,3481903),(1368,1445681871819423758),(1369,125906967806108),(1370,136353267761230),(1371,869298093920985248),(1372,106114617548960),(1373,125359158419656),(1374,10604142622),(1375,977381181140508729),(1376,9150639005139001606187),(1377,8191286701821508403339),(1378,14315123807345938333762),(1379,1876156),(1380,136351656951838),(1381,16712098008),(1382,106115422896301),(1383,103366643826827),(1384,842270997189091467),(1385,1589797059895312398),(1386,1589797059895279630),(1387,999919528296235155),(1388,7084265876919165763648),(1389,824241204979908742),(1390,8191142586083341156491),(1391,8191196638075298168971),(1392,1062978718233223343),(1393,932341340804694166),(1394,1121521665232511129),(1395,136355683762240),(1396,136352328237120),(1397,16644489312),(1398,14899863727),(1399,132504104698031),(1400,136905506963634),(1401,19647258394225192422604814),(1402,120407261962387),(1403,3383631),(1404,98967590600800),(1405,14765433011),(1406,3416411),(1407,8781650092566125289614),(1408,136905507012824),(1409,837755299443515453),(1410,2744607),(1411,1292577078822617102),(1412,8929061886975671803965),(1413,19647110820264355939139598),(1414,2914887322415409610766),(1415,783706608773414958),(1416,551307616480813550813920455142348834324486),(1417,55314186107630342338822174),(1418,16309330130),(1419,8781492452833191387295),(1420,115462613680263),(1421,14508844000472858901004302),(1422,74962293218737005824180392),(1423,837756402579324955),(1424,70729281732942006387622062),(1425,2040037),(1426,102816619348115),(1427,102816619372691),(1428,1085498366644265136),(1429,594283158134581366046397169806),(1430,3481969),(1431,1914091971019407408),(1432,1071985917487980717),(1433,131955691233424),(1434,11806208971939372072977),(1435,19647110820272602746191886),(1436,8191070527389791625366),(1437,999886538988011673),(1438,70730351788228314701971594),(1439,71939757254709658328088714),(1440,106115020251296),(1441,2028404384168011861222355525255174),(1442,11142315338119445266446),(1443,15975704609030874193934),(1444,19647258394225192691040270),(1445,1418669620776534048),(1446,9150688575525389566132),(1447,1116976274834137143),(1448,1418669620776599584),(1449,1855611147165237296),(1450,1085492868750647503),(1451,1071985919098314891),(1452,72846562344923268971364496),(1453,589330491504476601853754818699),(1454,16644980856),(1455,684626314707345437),(1456,8412715217139449544904),(1457,1117027414004408500),(1458,999914579822821519),(1459,3481963),(1460,1071960626908471438),(1461,932341341543014539),(1462,109411771653779054783848495),(1463,3416427),(1464,14765490285),(1465,14764843069),(1466,1950091627960090666),(1467,72544330876517609090138280),(1468,71939646493174924548374592),(1469,1080943079768596527),(1470,133605361270938),(1471,122059884912775),(1472,8412715218238961189014),(1473,936862535503962271),(1474,8191291231262544814215),(1475,1121529362753642697),(1476,8781442908837834244235),(1477,74962293218737005824442568),(1478,134704738697353),(1479,7084401006900703273116),(1480,100616656593031),(1481,1026942225236975816),(1482,1058442130840731787),(1483,100615985520787),(1484,999899733328912531),(1485,869289846577012881),(1486,8191075032088930558091),(1487,1094477526070509718),(1488,1094477526070542490),(1489,106115422855322),(1490,11806979177636813996064),(1491,1085496718115152076),(1492,1950091627960090650),(1493,1121530462131003561),(1494,12987016787981636993041),(1495,1099011914909311159),(1496,1094496769940324502),(1497,1058470171944526011),(1498,1292595222710714416),(1499,136905573867689),(1500,8154384215269987958920),(1501,1292586425544015904),(1502,29319808829410534100279318),(1503,1094496769738727571),(1504,999919527894032538),(1505,1094498968359362743),(1506,100617461874835),(1507,27808651491856696322809878),(1508,18136064199188913963876366),(1509,1292566082363932698),(1510,70730351792736862400528588),(1511,133597307232307),(1512,544755279439118145865691332752),(1513,34155733486843123370377230),(1514,109412682498185),(1515,106115489833113),(1516,104576031414278396255133725),(1517,134702725243050),(1518,29319698112917294823981078),(1519,29319698112917294823981070),(1520,134156726722611),(1521,10551803340134145040406),(1522,70427603630808318149271692),(1523,8781650092566124912779),(1524,1562802403186245664),(1525,29319845736440270149648410),(1526,136903694917813),(1527,8191070525190499868814),(1528,5866758253904959512715),(1529,29319698112943136233275424),(1530,102815746965565),(1531,12953321629),(1532,16712098005),(1533,13577312604388730871887),(1534,16711876821),(1535,8966176068551893532811),(1536,1094496769738457235),(1537,74962330121231250302075052),(1538,8191340772507713495179),(1539,12987052816778052313120),(1540,106114214789265),(1541,7121159369465101688971),(1542,97318457368710),(1543,1630361895557636173),(1544,136903963148469),(1546,106115422724249),(1547,5903647236803349586055),(1548,12953297049),(1549,1121528809910419486),(1550,1585381974309830688),(1551,8356942083266208906140751028256800),(1552,9187577559523492823249),(1553,106114684493969),(1554,8781650092566125297799),(1555,132504104698025),(1556,999917878626599112),(1557,1121529911972389045),(1558,111225344855148633803726895),(1559,1585386372356341792),(1560,100617260744872),(1561,1067482319605629128),(1562,1562802403186180128),(1563,14161469587),(1564,1121529913046130869),(1565,136905506963666),(1566,12282282119),(1567,12765561280203929632787),(1568,136905507045596),(1569,10604191774),(1570,11584965138294637936671),(1571,972892979441352839),(1572,133605428265141),(1573,12765561280205473407007),(1574,74961592125354319019557047),(1575,136905574031573),(1576,16175161566),(1577,29319845686895725909377038),(1578,240188175867049786649616834577),(1579,74962293209729256813887688),(1580,15772401871),(1581,71939794188743398680805580),(1582,851282596369686674),(1583,119858982232154),(1584,129756131057852),(1585,1076448282543308939),(1586,10551893412126692425745),(1587,96718234826095207838384153),(1588,12282380423),(1589,24181431293125797785845774),(1591,981886983818403975),(1592,34155069322960886986653713),(1593,133602944999571),(1594,12282150963),(1595,129757137608891),(1596,136905506963669),(1597,100617260769449),(1598,60147454136610015368790030),(1599,1982585),(1600,134155184070813),(1601,122060287819799),(1602,8781442908838840983698),(1603,72846562340430665400041676),(1604,8191075032088662122631),(1605,2974031),(1606,1657421977235554384),(1607,8855306445777454497936),(1608,1085473625619144864),(1609,75264487762133718606119112),(1610,9187541523578440220872),(1611,34155991687204313848217632),(1612,132506923532469),(1613,72846451605912029679141008),(1614,122059884716167),(1615,8781713157805590683853),(1616,134156727959762),(1617,12765628834750780817487),(1618,12766097217358431739983),(1619,100957333674368742474727496),(1620,1949855),(1621,98832305488410670100766730),(1622,118761349963929),(1623,125359158263965),(1624,8597155608787634299030),(1625,10551785325185745502233),(1626,11806353092076122865689),(1627,106114684551325),(1628,8929224050653963911366),(1629,1558361475721682970),(1630,1085498367919333575),(1631,1085498367919333552),(1632,12953550897),(1633,133602945179798),(1634,16309305557),(1635,133605830877365),(1636,1504253408134668358),(1638,97025484011582788202790944),(1639,827043686533867342118183862342),(1640,1445708812874612768),(1641,4464548965583463874585),(1642,1094495119531548811),(1643,8670969634721742938251),(1644,65289816484907333759189128),(1646,106115422830746),(1647,8929066404873044705419),(1648,1085496717712441545),(1649,29319845686869884500394006),(1650,1094503367613972680),(1651,133605830910133),(1652,4929214864481350062908529912152252),(1653,846779546028187787),(1654,1058449279075721355),(1655,73448811289628777125167251),(1656,129205167038618),(1657,1058452027854921882),(1658,133603213631654),(1659,999917878022160519),(1660,9187573053174482428104),(1661,134156593627341),(1662,1085492868750647441),(1663,136904500256972),(1664,1071985918696046765),(1665,16712007861),(1666,129207381745837),(1668,1949915),(1670,842273747780214938),(1671,129207381631133),(1672,136905372663977),(1673,7969754636150751019153),(1674,1418684466264162330),(1676,1085498367919128657),(1677,986391685037899935),(1678,136905506881717),(1679,1094498968963309715),(1680,8892393620597372199057),(1681,1085495067303846033),(1682,72544293987533062103777452),(1683,1121529913180643545),(1684,53199119357155448965939336),(1685,1062974870412394684),(1686,1094478076094898330),(1687,1071985919098724522),(1689,75264598474123358255087816),(1690,106115422879917),(1691,1094477526070599854),(1692,932332544577454225),(1693,136905507078321),(1694,1103507267192979656),(1696,1121531012692148424),(1697,134156190711981),(1698,29319808829438021958082586),(1699,29319845686869884500361230),(1700,1103511116020621519),(1701,1121526614914212056),(1702,1589832798117167152),(1703,68916963058801972490772634),(1704,1089990971088298185),(1705,71939277558301698439864459),(1706,995415378108162204),(1707,123616834470152191827386402),(1708,8296297843674519892463142905856032),(1709,106115422896298),(1711,8781650092012006416459),(1712,106115489833105),(1713,16175055055),(1714,1121521666038005960),(1715,34156139369260888915304480),(1716,1089990971155439762),(1717,1067478470241165512),(1718,1949903),(1719,34156139337730741036646417),(1720,34155991763778153507848224),(1721,8191178615430451503246),(1722,8191286701821508370577),(1723,12765561280206010277917),(1725,116009685147786),(1726,999886538786586759),(1727,999917878424813703),(1728,57128644878783260614418486),(1729,846779546028163211),(1730,12214755382),(1732,1058448728716075162),(1733,94018647244934),(1734,8781677113610308010119),(1735,819684821210210321),(1736,1445681871819456526),(1738,123615100291544634567647238),(1739,117269494144196338226946082),(1740,851739018086828855079337123847),(1741,122407096840658888262115334),(1742,29319808829428677921341469),(1743,11806208973589042167833),(1744,122105197422654854925770786),(1745,102816485294234),(1746,819754099772031030),(1748,120409073991837),(1749,133605831155925),(1750,8966144564797260792008),(1751,129757137559709),(1752,102815746990234),(1753,8781442908838773792903),(1754,282280555164959807612756787240),(1755,134155184021661),(1756,29319845736440270149992480),(1757,6899902026121131114550),(1759,819741997224173593),(1760,1094478076094660755),(1761,106115020095645),(1762,62871485144761566481203340),(1763,8117414157133615882380),(1765,106114684543121),(1766,103366643761299),(1767,8892402629995650326701),(1768,1855602349998571552),(1769,4827763193918320661489088323436598),(1770,10551947455322220896270),(1771,5829873742162616893457),(1772,1414234190802927642),(1773,936862535503716487),(1774,1071971074416189575),(1775,8412715217139449528474),(1777,15975290212992829071374),(1778,1657454962584191024),(1779,999917877820973194),(1780,8191201148272062488733),(1781,136355616514221),(1782,1950085030084952078),(1784,1094500068474699926),(1785,6899906535768877908119),(1786,73148203422954522642923666),(1787,98416425255046),(1788,68916963058805820916039834),(1789,71939498968770178855420046),(1790,8966135548799832473746),(1791,73146875099734884410867855),(1792,999914579822821510),(1793,8191340770305200251014),(1794,133605831172274),(1795,133605831172277),(1796,16616688737389691836617105506075492358),(1797,8966135553747634798738),(1798,8597124086889448800398),(1799,8781438389294415822982),(1800,32340979549718945017839630),(1801,122059683086432),(1802,117111881121927),(1803,18136064235225958058344462),(1804,102815075917971),(1805,716155913770188824),(1806,8191340745017036750987),(1807,1914088672081821738),(1808,73146875099734884410867846),(1809,1067474622353146012),(1810,1098998170074448028),(1811,604188189753717385469403299995),(1812,1876088),(1813,1950085030084952102),(1814,129754990026931),(1815,1076475771407745158),(1816,132504104689837),(1817,128108004450454),(1818,57124143269719434202447886),(1819,999919527356768410),(1820,120410080534685),(1821,15704416362),(1822,52780249505831),(1824,927828394320977935),(1825,13577312602188029493265),(1827,29319698112943136232964110),(1828,34155733468823776722681870),(1829,15772377295),(1830,7600896314770914394139),(1831,8855274911783164182555),(1832,12322934001327489499150),(1833,12322888955985366671374),(1834,7600923336362504347663),(1835,8929021365024385925136),(1836,1089970077414260850),(1837,8412584591307564245127),(1838,73147133340642768407642226),(1839,68915892971992665942253714),(1840,837768498281513018),(1841,71939498793112749145948328),(1843,846779545692659851),(1844,8781492448984833564842),(1845,8781496958631842013357),(1846,133055739748507),(1847,810742502202261534),(1848,9150643512587792605357),(1849,1117025764334076084),(1850,864790096045736000),(1851,824256600088977543),(1852,7084337941660231131200),(1853,815247750492995727),(1854,7084391984856363483200),(1855,102816283992218),(1856,999886538719502471),(1857,15369715868),(1858,1080977169931051089),(1859,716157561896435770),(1860,1099011915781652655),(1861,9150287705671201398812),(1862,9150566928848098377817),(1863,1117020815592063126),(1864,837755298839748666),(1865,1860030631871332366),(1866,132506923630768),(1867,12322906976431257542726),(1868,12322906976431257542670),(1869,999887088878067859),(1870,8966117532199883530374),(1871,788217355763310608),(1872,73148203422930330165854343),(1873,999895335215251591),(1874,824246152782233734),(1875,100617260753031),(1876,950362337122140307),(1877,824246152782291087),(1878,564566853982301698837080866956),(1879,109412078534791),(1880,4503205017412707021638867528794246),(1882,1094495116310208651),(1883,16175194339),(1884,136905507045564),(1885,106115422920864),(1886,1099010266178748588),(1887,6530908598401405993108),(1888,8781708649256550097071),(1889,67103352927907749632868498),(1890,6494042137350181625991),(1891,788223404620783751),(1892,130307765969102),(1893,8781654582419776725158),(1894,102816283992234),(1895,136905574187175),(1896,959381633421082768),(1897,134702725243019),(1898,12987016787981905813536),(1899,12215107614),(1900,589330187723269991831885406374),(1901,16443531443),(1902,65289410570967669760229521),(1903,12953542832),(1904,12765628834750780792858),(1905,16241639454),(1906,134156593750204),(1907,616566986126428274668372074641),(1908,1121528814273069273),(1909,599230082440865975189643051208),(1910,13355929156955920621615),(1911,2842927),(1912,1076488417939357864),(1913,7305734908138730094727),(1914,5829855740962542395422),(1915,106114617516192),(1916,1089987120784113843),(1917,134704335896755),(1918,134702456807590),(1919,55314924076476331686182942),(1920,1049460773465243854),(1921,133606367969458),(1922,68915413320611904489668742),(1923,12953452717),(1924,12953444525),(1925,1071953480082833547),(1926,1089973376687440038),(1927,15772401839),(1928,15828256725347812728861),(1929,7121294485151041167390),(1930,4807475826508591366795195292188810),(1931,66497856829283426775498896),(1932,1071984816164249742),(1933,842273746303697030),(1934,136904097546441),(1935,1076485117055426698),(1936,6936818041062713122950),(1937,896308694488260742),(1938,13577794533529928466480),(1939,16242262122),(1941,7121262966551994310710),(1942,995415926386376732),(1943,1103507266723184821),(1944,1080994218401956011),(1945,1053963822531436699),(1946,12953493664),(1948,72846562326908870193447056),(1949,18112759891526742782501747786997104674),(1950,549711270762782792877912211591),(1951,11621885665634557362205),(1952,12953493680),(1953,71939831077705953421156518),(1954,100617461948563),(1955,71939757268233653497479372),(1956,8781708650907428405454),(1957,1071985919300157646),(1958,606663767453115158639357902990),(1959,999912377041338451),(1960,73146875086226835918618791),(1961,132507124932784),(1962,8191327259509673607302),(1963,12282093703),(1964,16712098024),(1965,136905507078311),(1966,8191178615430451536019),(1967,1121530463741468822),(1968,7084252339176946802713),(1969,8781442908837834277003),(1970,711630868967972894),(1971,8191075032089131860107),(1972,62129252737103),(1973,8191178615430451511449),(1974,71939794188743396533059756),(1975,12953313437),(1976,1103480874954039442),(1977,106115020087453),(1978,824254949747736714),(1979,8781582524825671557258),(1980,927820695659610193),(1981,1121523862846480534),(1982,9002722738840839970846),(1983,4827778040735130712100415426609286),(1984,8412584591307564245094),(1986,1116991675178483832),(1987,12765628834200420999194),(1988,13355924648408021327914),(1989,1103503968993714326),(1990,8043492070650799120522),(1991,1049431082355728518),(1992,62871780364736984255660168),(1993,869297543829381259),(1994,6752310067380155015315),(1995,1085496717578084539),(1996,12282380441),(1998,9150675064173530349741),(1999,130304678707373),(2000,124806650757288),(2001,8412557571359201657000),(2002,68915413320611904489603206),(2003,106115422871725),(2004,247606446115881701997610811420),(2005,106115489980585),(2006,65893947393870761792094364),(2007,986403781008244890),(2008,134156727894235),(2009,1094496769940324487),(2010,123615100178952994481725446),(2011,1012654900665982928595003260938),(2012,136126905203972540193729921790144319471626),(2013,8191345281055143190685),(2014,8670969634171383144587),(2015,1085463728873414798),(2016,68915671624569631903293594),(2017,1090000867967975594),(2018,68915893003520062491336849),(2019,133603213631623),(2020,8412557571358731853959),(2021,18777373889419200718953653516160606242),(2022,547230857286301562250231775387),(2023,16711917781),(2024,1058470170803429546),(2025,74962330121231250302075057),(2026,12282380435),(2027,869297544433631403),(2028,106115422822567),(2029,122610110619814),(2030,5050884559371915802475794512838810),(2031,102816485359770),(2032,133605361016971),(2033,6752224486891466080280),(2034,810742502202212376),(2035,100617059377302),(2036,846779546028318867),(2037,1026919682631098536),(2038,14966014030),(2039,927840490828922958),(2040,711654509138894875),(2041,6862891406993494630427),(2043,79167052046361),(2044,225322920576877649162462814222),(2047,98967590600806),(2048,225322920576877649162462814225),(2049,133606300934345),(2050,133605361328329),(2051,1094502817858281626),(2052,279803768724178316658479456278),(2053,8191291231260732776587),(2054,869298093987979409),(2055,8966176069101918019757),(2056,11806425149670160719904),(2057,11806208974138932191257),(2058,19647110815760756311769105),(2059,927794302950825999),(2060,23878056036510077672480790),(2062,8855301942176215605295),(2063,91282533276818569756532750),(2064,4868293345967603203088656224075916),(2065,711652310853885985),(2066,869298093920878737),(2067,8965986917367544127627),(2068,1099011913835569335),(2069,869298093786661009),(2070,6936696433977169379421),(2071,10551749296938616569873),(2072,86441553675605619815735313),(2073,264946673646399610962649014289),(2074,11806461196059701379097),(2075,8781708649257690808459),(2077,8191075032089131884683),(2078,71939277607841844432085131),(2079,117570471193471488694116358),(2080,8892402629445827535018),(2081,932341340804661275),(2082,13577312602188029632529),(2083,16175055023),(2084,106115020071065),(2085,1085473625216540847),(2086,72846562308884574468677789),(2088,264946977058585738679398146062),(2089,136905305268392),(2090,12765583798204147130397),(2092,11584825526706189361181),(2093,1589803657770450970),(2094,29319808793399880902377501),(2095,136905506914492),(2097,106114684543129),(2098,72846562308902719162286256),(2100,111230362977531430536224847),(2101,9187582063122516156623),(2102,1360184397399375886),(2103,1099003668102447292),(2104,122406174417886809864421391),(2105,950361788171845811),(2106,132506923434160),(2107,195612662271311795843720495126),(2108,1292559484488859662),(2109,104576031414278396255363103),(2110,297135835857880420980431011864),(2111,1071985917487882413),(2112,11585037196439035723823),(2113,10552217703737335218207),(2114,453113559839192391425502478367),(2115,539769967974524117407022727196),(2116,1121529913180389533),(2118,1121528264315543731),(2120,264946674421302474197661204494),(2121,16712097881),(2122,9187559541273404022956),(2123,103916131229862),(2124,86441553765684210439553055),(2126,8929061901823508865193),(2127,13577312604388663779376),(2128,10552361790336296804366),(2129,747802228676192155277136748558),(2131,1010189298781407367250458460177),(2132,65587804796810836253736992),(2133,160950340765492773027376709649),(2134,125358554284109),(2135,1121530462936334489),(2136,9187505488183881728169),(2138,19647258389713345988182033),(2139,1049431081818857606),(2140,9187564047073396727953),(2141,9187564047073329619089),(2142,8781438404139701903502),(2143,1000285777286411091199117246489),(2144,10551893420373096783894),(2145,8781474434036165386382),(2146,39881586497184346132182600660891852832),(2148,9187528012779088347305),(2149,7969754632302258978961),(2150,564566551012904980684949651611),(2151,2687555615515851724043642899664006042361135240),(2152,846779546565230738),(2153,8892357580804700209309),(2157,1445717610041507888),(2159,1117023007769755754),(2160,4908937378828097075344734433968160),(2162,8707867625916953223346),(2164,71335294353921087464898728),(2166,39216039431696626680518061058286682126),(2167,23878683284360327426474001),(2168,132505916629165),(2169,8892402614602017669289),(2172,80273610948723),(2173,264946674384368444856428871694),(2176,264948488215860256965866528782),(2177,6936682921528617173085),(2178,8855419025868774957083),(2179,13023910258534722691104),(2180,7969939309027394764934),(2181,15680853977715173883952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2550710,get4 s2550710 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2550710 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c00580110fcd 0x3f4034809a9827 0x2fc204dc6cf01fe 0x182439b4bf1837e) (w 0x332e16e840c98db 0x3c00580110fc1 0x341e12688aa99b7 0x2102685c5f50fbd)) (q (w 0x1a6c85748418592 0x3db268bcb230e56 0x34c639d86830622 0x34fe37290730dcd) (w 0x2b2c68b86311a61 0x1a2c40d4d178b8e 0x6c2c7481b8be6 0x3184340401b806a))) (q (q (w 0x1cec62d873b1a62 0x163e5fe90b0806b 0x14dc367837d10c9 0x25a2630c73b0a5a) (w 0x25826aec92d0e1e 0x171c5654d798c22 0x6c4b4870b12de 0x361c38389709b0f)) (q (w 0x25ba00dc01b12d2 0x1c826c3c9690e16 0x176c39b4d938dc2 0x1cec3408d310bb7) (w 0x36f652d89709b4f 0x31126e4c235114d 0x17e44534c4585ba 0x37be11a8bbc9bc3)))) (q (q (q (w 0x14d44b686a118c1 0x2f662fc8bd898c3 0x20c616e88311895 0x23aa01acda70069) (w 0x97c2324da78392 0xc3c7f54e3f8872 0x1f72732c2cf1c8b 0x1c346c24eb38e1a)) (q (w 0x3ca62258f9c9b0b 0x107421084351fd5 0x3e0e0d1820e9e6f 0x378c4064f9b846a) (w 0x2cc6f1cbd9046a 0x2a9655285d89feb 0x3fee26281a518e1 0x172c69f82950cc9))) (q (q (w 0x9c56586f11eb2 0x6c363862f13de 0x236481888708b97 0x2cc7cd4ffd92aa) (w 0x25544c688d9116e 0x2cc11a81ee9f37 0x252c4c188cf115a 0x112c2238fa0a037)) (q (w 0x413e3848f84a073 0x119423483812071 0x17e45508dd4a0af 0x317e62f89a2a0c3) (w 0x419e11a823f10b1 0x41ce22584471f09 0x422e14c84471d79 0xe041bd884910a1))))) (q (q (q (q (w 0x3b7c1bd81f3211f 0x27ba0f9c439158e 0x3b7c36381f31a76 0x1b9a0f9c5cb0036) (w 0x375480d45cb879e 0x3c4076850aa137 0x255c16e89cc81e3 0x42be7418848a14b)) (q (w 0x39bc4b281a31165 0xe4c1f3815b02aa 0xfaa858c40d0812 0x2cc1508e6f02b6) (w 0x1ef4557832b0652 0x204473082dd2162 0x108c79a8c191fde 0x11a41a784650896))) (q (q (w 0x2044163826e9023 0x18444ce426f88d2 0x21c445b853720c2 0x2592858c98d11b2) (w 0x33647cc49658022 0x11ec5948cd982c6 0x3c3416582c91e72 0x30642ae826f04d2)) (q (w 0x118c225844712ca 0x7cc00d873b1ea6 0xb2c16490ce9653 0x58c7cc83eb075a) (w 0x259460c82691652 0x3d4c231844b088e 0x6c2ae826f0e76 0x311c1484b2983e6)))) (q (q (q (w 0x183c03e85850afe 0x1ccc282809d09c2 0xfac1d083cb0e6a 0x18440b18f9903c2) (w 0xbd43088f99215e 0x2ca422f837b0702 0x9a412f80dd1832 0x6c2ae81f304de)) (q (w 0x37672090b0813b 0x12c40f82dd16e9 0x33141da4b298c4e 0x16c40cb8cd9022a) (w 0x2594164862f1652 0x3e6474183eb0726 0x374742861102c6 0x8b4134825f013a))) (q (q (w 0x15740f98c1904de 0x6c223844b0846 0xa5414c838a81bb 0x2dd60a787369653) (w 0xe2c3d6831b1522 0xfac15082c7065a 0x97c720822d02c6 0x9bc134809d1d0a)) (q (w 0x374231834f0aba 0x181a04ec01b03e6 0x375c42d40dd84d2 0x2cc463426fa0ce) (w 0xb1c1f546079292 0x56c2348c8f188f 0xb7416b4dd784be 0x1e3c557878b154e)))))) (q (q (q (q (q (w 0x385e16e8e1685af 0xdec847839f10a1 0x3ce621c8edf158e 0x423e04e801b03e6) (w 0x37dc0ed82c31fb9 0x10e48688ac702be 0xeac7e9415f964e 0x10e459390d102be)) (q (w 0x3b5446d415f9dbe 0x31dc10785f3119a 0xc6c3c88a91033a 0xcb47d187ad1746) (w 0xf9c1f582a1058e 0x9a412f8e4102c6 0x2b1c232834f045a 0x7cc2ae84391dbe))) (q (q (w 0x276847809d0036 0x104c7e28c0b03c5 0x119423483f107ce 0x2c9c12f815b1bae) (w 0x330453141e3982a 0x1e3c16b8aaf0846 0x23440d18c648587 0x8b4132825f115e)) (q (w 0x56c0d188d087e3 0x2be482483e3115e 0xc5c1a783811c22 0xfc423284690846) (w 0x37443580a90586 0xf8c79c894c87c7 0xf8e4d5801b0aba 0x21ac72082d707e1)))) (q (q (q (w 0x118c134825f0846 0x204216bc98508d2 0x3762408c2691812 0x22bc2328aa70346) (w 0x298c60c83f10f4e 0x375c05488d10586 0xb5c1a7881110d6 0x26ac00d894d05ba)) (q (w 0x15740f9898507c6 0x3b7c00d42c3813a 0xde475d8af885af 0x31da408c2691812) (w 0x2be45d1831b0bba 0x26540af83eb058e 0x21ac59482311ff6 0x22bc46882d71022))) (q (q (w 0x26b41618c1503c6 0x2744c289ab07c6 0x34c204ec01b03e6 0x17247d0815f8c7e) (w 0x1a5482b803483c7 0x3aca0f9c01b013a 0x2c008800f1a7e 0x40e4698863f0e56)) (q (w 0x11a418b8c091e56 0xb0e00d8465088e 0x11a41678a8305b5 0x1894180869085af) (w 0x16cc35e80e70656 0x1d9c55788130b6e 0x1e3c4f88821165a 0x267c4cb88691346))))) (q (q (q (q (w 0x68c83081ef161a 0xb5c3088a831592 0x9bc742834f0cd2 0xb3c30c8e411832) (w 0x18444a542d788d2 0xb5c45288c720c2 0x390460c826f1d0a 0x41847f642d78c32)) (q (w 0x390416b88cd1156 0xb0c6478e8504de 0x15740f9809d0c32 0xcb20f9c01b1832) (w 0x1e3c55782c39c7a 0x23440d18231041e 0x302443580a90c32 0x24d44a68af9115e))) (q (q (w 0x306422381f3130a 0x11a41a78465062e 0x41820f9c01b0aba 0x1be431842d78a6a) (w 0x27ba1f1c7331f42 0x177600d85b7804e 0x216416d835b0219 0x418468b8c5e821b)) (q (w 0x18943138a4f021a 0x1e3c4f88b2d1026 0x2292086c6110aba 0x434408c1ef2136) (w 0x994116809d1dae 0x3a142ae825f1c82 0x184400d81f304d2 0x43600d84630bba)))) (q (q (q (w 0x18942f98f25149d 0x1e3c4f88b2d1026 0x184476b8811161b 0x97c7208265045a) (w 0xd3c1348e850aba 0x1774086801b08be 0x12fc638410d83e6 0xb546ec445f8346)) (q (w 0xb0a2eecc9b08c6 0x253449a85dd069e 0x26b44ed82c28bbb 0x1e3c5538aaf0bba) (w 0x23441f881a30f16 0x24d44a688af10d6 0x97c720810d130a 0x2740f9826504d2))) (q (q (w 0x4a086c01b0aba 0x304c34487e108be 0x3fac0058011001e 0x39bc7d08f6d0c7e) (w 0x7ce39d8e611fde 0xb0e39984f9146d 0x126c34485e51e6d 0x10dc2e48feb1092)) (q (w 0x32442338f531f42 0x9a41c28c091d76 0x3e847a443f18e76 0x97c30a8ebb0b92) (w 0x207c311445f8e76 0x1540cb85b11bda 0x183c0ef84791416 0xb5420e90e507ae))))))) (q (q (q (q (q (q (w 0x1c041e883cb045a 0x17cc37a8bdb1da6 0x1ccc2328ac721d2 0xd3c21c86950e6e) (w 0xe041bd845f1c82 0x43460a83f11dbe 0x15600d809d0aba 0x3e8439d8f490935)) (q (w 0x23ec7a48fea87e3 0x11922e4cfa10e76 0x117e12f845f086a 0xba483f85e51f59) (w 0x118c134838b19e6 0x305422f843908ca 0x43400d809d0e76 0x38fc08645dd80aa))) (q (q (w 0x9a460446898036 0x6c21c810c946f 0xb543458a489817 0x6748828cdd21da) (w 0x3a145648b0d041e 0x27dc7214a499c82 0x26546ea878f165a 0x23444d688af10d6)) (q (w 0x30545418a49130a 0xd3c232822d1c82 0x118c167861108c6 0x17743448a371816) (w 0x6c2ae810d00aa 0xc5c1e381e280ab 0x56c234846507ce 0x40e401a410d84be)))) (q (q (q (w 0x57c42441e38d2a 0x8c4457415f9f42 0x6c0f1809c8bbb 0x3e641e3815e83c7) (w 0x57e02a809d062e 0x3e641e3844b03e5 0x11a4116826504d2 0x15408681e302be)) (q (w 0x1cca086c01b013a 0xdec34a8e830cda 0x41fc161873682bf 0x3e640af838b0636) (w 0x9a45eb809d0e76 0x154086846308ca 0xf8c01a415f8036 0x434231837b0d2a))) (q (q (w 0x41fa0f1c01b013a 0x78c1c5831b0bb6 0x1194231826902be 0x6c04e873b021a) (w 0x1a0c2088c30821b 0x10d44b28fa10c7e 0x41fa0afc73b0866 0xe7c1f882e91f5a)) (q (w 0x1f620f1c73b1f32 0xa8427a8b0f2032 0x31a420e8acf028a 0x3e8a0f9c3e707ca) (w 0x179483f42c3958e 0x78c0f982c319e6 0x1194231822d069e 0x2c9c60a845f02be))))) (q (q (q (q (w 0x15404e873b021a 0xe046eb410d8036 0x21a20afca3720c6 0x267a0f1c85920c2) (w 0x18920f9c8b920c2 0x2a4480d81ef1d22 0xd6c19687ad0f22 0x3a1404c81e303e6)) (q (w 0x276c29c41f39c82 0x26b443589951352 0x7cc4c2894d11a2 0x2a0c11682651d2a) (w 0xa8416382cb08d2 0x28dc04e816307d6 0x1542ae810d02be 0x137c146409d8036))) (q (q (w 0x276308809c82bf 0x7ce0b18fd907d5 0x6c02a810d013a 0x1567fe899c8037) (w 0x27614c86f91d79 0x2592086c3811dbd 0xfaa161c44b088e 0x185c00d43e38316)) (q (w 0xfc678984648037 0x25b222fc37b08c5 0x221227ac89504a6 0x21ea2edc2410476) (w 0x21ea2f2c24104a6 0x222444588832132 0x24fc38489d48d13 0x220438788909493)))) (q (q (q (w 0x302e2268d60964f 0x44007800b11e9 0x326e1168464982b 0x33064d18bbd1179) (w 0x10745678f8d07cd 0x118c232826b1f8a 0x8ec11a88789a2f 0x21ec123889a9ac3)) (q (w 0xe141354dd79ac2 0x25926ecc46508c6 0x26ec66d4ded958e 0x22242dd899299b7) (w 0x14d48308e8c9c7b 0x3a2c4ff8e3d0166 0x406c2628f9a9c7f 0x3924313881f0f26))) (q (q (w 0x330a759d0c50a6a 0x1c145de8991028a 0x330e45589931fda 0x204c29a8a4f0c45) (w 0x2cc40889f1161a 0xb5a586c6111986 0x38fc58642d78166 0xd3c1bc837f12ca)) (q (w 0x11942318d1704d6 0x3a0c191801b1bb2 0x1fec4c94b0d8c22 0x18bc2cf86e49987) (w 0x1cac16583eb1e1a 0xe0436786d120ea 0x189c2968535149e 0x20444f888130c46)))))) (q (q (q (q (q (w 0x10e439d8cc30166 0x3a0c58682c3088e 0x16ec44948118c22 0xe04367907521be) (w 0x4184296853513fe 0x38f474680b32202 0x2c3416188111d16 0x3a0c191801b0e76)) (q (w 0x16fc71148118c22 0x1bf439187350e66 0x9ac1bc837f12ca 0x1844741846508c6) (w 0x262c3858990961b 0x345c0598eb29a2f 0x3d643958edb006a 0xf9c1f582cb1d9e))) (q (q (w 0xb0c4a785b10b32 0x9c5868439088e 0x6c3088e831022 0x1be452040358646) (w 0x2cb435e868b0e66 0x21ec2dd86271032 0x2c3446f48118036 0xde41bf8e6f1022)) (q (w 0x236c135834f1eca 0x6c6ec846508c6 0x290601a80989023 0x23747ac82cb1fb5) (w 0x29044a788d70e16 0x204421c84470586 0xc8c01a88d5119a 0xd6191801b1bae)))) (q (q (q (w 0x3052161c2672055 0xdec5ac48119332 0x1cec45882c30d42 0x16ec4ad42c3889a) (w 0x38f434490991483 0x7d439b4b0d9d1a 0x259418d8ba316b3 0x11342318465158e)) (q (w 0x1e4c850832c982b 0x3a145ba4e238f5e 0xb0e22682c30636 0x30c25bac44d1bd9) (w 0x215a6f6c7350796 0x38f429b88770b76 0x37b271fc6230c4a 0x9c5ba8e3f0be6))) (q (q (w 0xb0c191801b0716 0x118c2328267103e 0x37944ff4b75889a 0x16c42f987270e6e) (w 0xb3c74286270c4a 0x207c4228b750702 0x99c1a78e411c46 0xc8c00d846508c6)) (q (w 0x113464d8035089a 0x2bdc4614b75806a 0xb0c40f88130f5e 0x1cec4b28c150636) (w 0xd3c232826711aa 0x217a161c44d08c6 0x235c2dd88c38ca6 0xfac2cc872711be))))) (q (q (q (q (w 0x2dc65b88d6e982b 0xb0c16382cf1829 0x6c43d8a6511b6 0x99c42d8463069e) (w 0xa2a161c44d08ca 0xaec27680870ec2 0x39c28980670602 0x2bdc196832b01d2)) (q (w 0x207c40987af0ed6 0x9c46f85bb0c4e 0x14dc16183b71652 0x99c1a78e4110b6) (w 0x11340f4846508c6 0xc8c00d887b006a 0x2dd446688d3117e 0xd601a844d1936))) (q (q (w 0x13144a28cf112d5 0x674308896114be 0x1e4c57b820f0a26 0x25a2033c81f1026) (w 0x14d45bc40878e16 0x251215dc73b0a5a 0x1bc46c342c394be 0x17cc2dd873512e2)) (q (w 0x114403386250c4e 0x3954442895f18c2 0x185c01a88c90bb6 0x2582033c3230036) (w 0x6743088d0d0586 0x1be457342c3841e 0x188c2f987350dfa 0x16ec49089708603)))) (q (q (q (w 0x204c18084ed8b62 0x221422782c313e2 0xd446485db1caa 0xb0e191801b0c2e) (w 0xcbc4a28a8b147d 0xfac4b082a114be 0x83c0a2819d0c22 0x1d863d787930422)) (q (w 0xe0c15d865f1b79 0x14d429b896d10ca 0x23242ed895f0c4e 0x2b2c6c348d38036) (w 0x234c2d885bb12e2 0xb0c73a8761103e 0x176c72a888500ce 0x6c30b80351192))) (q (q (w 0x41846bc40678646 0x6c2ed8c610587 0x37546bc47618646 0x25ac0d18cca91a7) (w 0x10f44b68c99128a 0xc0429a85f30846 0x1e2c55386270c46 0x229c46989f11026)) (q (w 0x6c72a85db00ce 0xd4464895f0646 0xd444284ed0c2e 0xc06191801b0c2e) (w 0xe0c15d82d10135 0x14d429b896d10ca 0x39d4161873b0a5a 0x229c13687610602)))))))) (q (q (q (q (q (q (q (w 0x257c72a85db00ce 0x6c30b80351192 0xde480640358646 0x26e7f58d5a80cf) (w 0x311a15dcac71f46 0xb0e2328463043a 0x2162180c86d0af1 0x13b65af887904a2)) (q (w 0x1d867f282471825 0xd2469c44b00cd 0x290444140358c32 0x29063088e8c947f) (w 0x29961bf826708d1 0x27fa545c03f0301 0x2d7e71e8ae78a6a 0x21ea5bac6230c4a))) (q (q (w 0x215a5bcc23f04a2 0x30565bc885b0476 0x31864c180a910d1 0x326e44482471155) (w 0x332e44a82471171 0x1d847f282471165 0x33c684b8f0c8ec3 0x7fc102858d027d)) (q (w 0x35e671488488b1b 0x37967208e851439 0x40e46f6c84915e1 0x1bc482f88e1088e) (w 0xc6c636826a9c7f 0x31b6232846306f2 0x3db2759c2991e51 0x403a769c6a90d2a)))) (q (q (q (w 0x3f146184edb886a 0x2b1c63683249e4b 0x7d46ec4f298872 0x3fac5908c9908ca) (w 0x3acc7d1841b083a 0x376621c8ac7004e 0x9ac3048d250e6d 0x118c75e837f1df6)) (q (w 0x3802692c29308ca 0x3ace1f585af0072 0x17cc1068a1b16e9 0x286e2f885e7033a) (w 0x84410680b31c99 0x27c46e889d89c9b 0x17cc78e820d092e 0x2df42f38a1b033a))) (q (q (w 0x5140b8816902be 0x37da6e8c5691d66 0x170c3324f1d8fea 0x3ce63918f378e42) (w 0x1f27a4c7071369 0x3bec3904f6589f2 0xf9c1f58eb30596 0x2eb450f8a249edb)) (q (w 0x99c5cd4a1f8c4e 0x15246d685ac9737 0x218a6d6c5190a9a 0x8340528869036a) (w 0x11fc2e64f8d8422 0x5a40b882829f37 0x3f6622284629f5b 0x2eea7eecc511e71))))) (q (q (q (q (w 0x11244074bbb8be6 0x3fb63838876901f 0x204c3138a1f144a 0x14dc43a4ffd93e2) (w 0x2cc724500d9322 0xfac01c8e20a01f 0x16a42d69057986e 0x426e63f8b5ca11f)) (q (w 0x287605985351439 0x34d2590c39f1641 0x3c12850cfa31f8a 0x3c1685083e5159a) (w 0x10dc3d7906d08c5 0x323c313826b103e 0x41b61918e411d0a 0x274c850c70b138d))) (q (q (w 0x204c29b8e92a15f 0x8445dd87369d27 0x264c7c280b30d42 0x117a5ddc02720e6) (w 0x3d24424445f8896 0x2eec1918c3108be 0x1aac75b8cc7028a 0x2eee22a80350e7a)) (q (w 0xdec3698a6f1a55 0x21241f3437b8d42 0x42c4225837aa163 0x9c7478eb7198e) (w 0x1134307437b8e7a 0x18fc3d28fb10e66 0x33141bd86410902 0xd439e8eb71776)))) (q (q (q (w 0x68c2064bbb88aa 0x3a3e4ad8ac1117a 0x262c58f82dd20ed 0x3a3c3838953138a) (w 0x514726878b154e 0x2cc70b50778646 0x256c4e889932167 0x2714859898aa18b)) (q (w 0xe4c862870712a6 0x42ce1f582a107ce 0x42ca862c5691d65 0x118c211844d20ee) (w 0x31440138bbb0702 0x115401a873d0d56 0x7d42f083d69777 0x32443508c7707af))) (q (q (w 0x30dc03b827f05ee 0x10e45e18d5b083a 0x1cf475b8bbb0756 0x115401a8c510646) (w 0x3c0058fa49777 0x3e96013909a9923 0x37625ddc23b1776 0x514109410d821a)) (q (w 0x113474590b30346 0x3e141c084630846 0xc8c5608a3f08be 0x2cc75b8cc718a2) (w 0xd439e86ab1c7a 0x9c84d802708aa 0x83c262890a8703 0x2cc0ce8e8d0ab6)))))) (q (q (q (q (q (w 0x38f420e8e050dd6 0x1cf46b183ab1d6e 0x27441c08439021a 0x9c5dd85bb18a2) (w 0x5d422a80350646 0x1e46fb43818476 0x22aa50dca1b0bd6 0x293c29a8983177a)) (q (w 0x181c0da89829777 0x3766108820d0166 0x38fc2b48a1b1861 0x1cf435a81451ba2) (w 0x2eec50dc7a502e2 0x204c31186270be6 0x37946058e4d13e2 0x51422a80350646))) (q (q (w 0x38fe2258c6c9ba3 0x2124692872d1e39 0x38147d88b151c7e 0x3e32692cc590ad2) (w 0x165c3724e3f9ffa 0x266a78ec6f11596 0x1c1c83bc8b5177a 0x3c7471f8c0b1982)) (q (w 0x18bc66381711a4a 0x115401a8dd118b2 0x1c1c3ed4cc1828a 0x8ec0ba8cc09ba3) (w 0xd48624e3f8702 0x112c6a150b388aa 0x42c47a48d789a87 0xb5c45e50c787ce)))) (q (q (q (w 0xb5e4c989d51346 0x393c5278beb133d 0x1fee29a87fa949f 0x254c4c590991335) (w 0x189c40f87070f26 0x113416b8a4f0ff6 0x350c86382c708c6 0x3acc2ad8efb1d9e)) (q (w 0x8ec19186b52166 0x115401a873d0702 0x38fc1f383a307d6 0x16bc25585cc8ff7) (w 0x33143788a4f8b52 0x393e3178fb10ad2 0x284423c84e71709 0x1c24a8de70b9a))) (q (q (w 0x12142488522970b 0x2ec07c808d00de 0x11341354dad9b5a 0xb1c2348dad08c6) (w 0x2b6c15882970592 0x393c6628f5b170a 0xeb43fd8c590c5e 0x5d419183e707d6)) (q (w 0x115401a873d0702 0x323423142979c7e 0xb5c28a844d0c8a 0x1e3c50d8b2d0fe6) (w 0x14d480482110be6 0x27fc4e58e3d0166 0x115401a83231596 0x118a3fdc1450b62))))) (q (q (q (q (w 0x108c1f28c31058e 0x2a9c622840d0726 0x3a340da8a010f16 0x2b044e881711a4a) (w 0x16c41918acb147e 0x31643178cc7028a 0x1fee22a80350ff6 0x15a42438b071619)) (q (w 0x3acc2d680b30a6a 0x16c456589ff1c7a 0x40c46d688769437 0x1fac1588791058e) (w 0x124424a87bf14da 0x3a342d68cc5188a 0x28fc4e88393075a 0x38a41f383eb1c9e))) (q (q (w 0x16c439e83231596 0xd450d8c590c5e 0xa5c2dd87fb08aa 0xa5e1c0823b02ea) (w 0x204c3118bbb0c4d 0x37946ec8c0b13e2 0x3f741e583b48ff7 0x165c3934a1b9862)) (q (w 0x57c78685e70596 0x188c2f98a1b052a 0x302c72689f11026 0x5c40b48de50ff6) (w 0x115401a8323028a 0x3acc61b8a1a82bf 0xd4191815f1eda 0xd4191891508aa)))) (q (q (q (w 0xed20afd09b08aa 0xb2c1588c310012 0x1c9c39186fd1e1a 0x286e2d8909b0ff7) (w 0xe0411d832302be 0x1bf41da415f852e 0x9f2583cc311e72 0x2ef445d4b0d8fea)) (q (w 0x2c3483b870b1342 0xb1c231844d0e5a 0x2c1c14a8f0d1d9e 0x5140b881690b2e) (w 0x3cfc8404b078ff6 0x25644d088bb161b 0x22d4586899a9777 0x3c9c5dd870b12a6))) (q (q (w 0xb1c2318423089a 0x2c6408f82b11556 0x33fc37e8efb076a 0xf9c1f583931d9e) (w 0x2c8c3fd8c59160e 0xc8c11d8455006a 0x2c36748894a960f 0xc8c50d8b072135)) (q (w 0x2d8c7c587029437 0xa5c50d815e8e07 0x3f1c13f415f8702 0x1ad433f8bc3186e) (w 0x292c1d5841d00ee 0x1cf419182978872 0x9fa50dc455006a 0xf5e63b846707ae))))))) (q (q (q (q (q (q (w 0x2f0c18a830f186e 0x286c62c862f05ee 0xeac525841d00ee 0xe0422a80350646) (w 0x31da50dc15f0872 0xc3c18d8fc103ea 0x3b7a583cfa304d6 0xb1c8364b639fa6)) (q (w 0xf9c1f58fc50542 0x37941bf8f249777 0xc8c76f8bbb028a 0x33ca5ddc439158e) (w 0x3e8c1358d0503ea 0x1c9c1678c311f8a 0x10e4563846308ca 0xfac1638fa2977b))) (q (q (w 0x10e45638edf07ce 0x1ad45de909a991b 0xc8c5dd85b10e7a 0x8ec0ba8455006a) (w 0x2eee50d815f0702 0x2b1c6188f05160d 0x2c1e21c846508c6 0x35bc5dec70b10dd)) (q (w 0x32ba679d0af21c2 0x33ca692c439158e 0x170c6928c770d16 0xdfc167826b0e4e) (w 0x2c840b88169160e 0x118c1a7846518b2 0x32bc63b4b078872 0x31b418d826b170e)))) (q (q (q (w 0x2c1c1f38c8d1f8a 0x10e4563846308ca 0xc8c22a80352136 0x19947948b86960f) (w 0x10e42318727059e 0x286c58385b10646 0x57c0ba823b0702 0x31645908b631776)) (q (w 0x57c21c8a1b1776 0x115401a83230702 0x1afc322851482bf 0x11945328f128703) (w 0x2de442d82671437 0x3fc42054b079bae 0x33e43a988cf16c7 0x359c313868b103e))) (q (q (w 0x2de646388d50a6a 0x31645ddc62f1e39 0x11341c98b79119a 0x118c1f583e50846) (w 0x3d6c7be85b1096e 0x1bc47ac8acb1a76 0x235c01388db160e 0x115401a88d70cce)) (q (w 0x57c04c815f02ea 0xf9c08c8d8a8ccf 0x3f1c21c841d0836 0x57c583cee30756) (w 0x4841eb415f8cce 0x2f0c20e830f062a 0x10e41d590271496 0x21b4824857887af))))) (q (q (q (q (w 0x2b522bcc23f20ce 0x199e0528bad06b6 0x252a436c31b0715 0x2f125bcc8a5034a) (w 0x2948514bc582aa 0x394c1964c6d847e 0x211441e87af15ee 0x34961ad8e4319e7)) (q (w 0x194c2a1835b0d7d 0xfac24a82b09adf 0x362e0b18eb30b5e 0xfac2b282c919b1) (w 0x3c32164c1630b52 0x226266ccc311ea2 0x57c0138a05940a 0x223c8448a049b5b))) (q (q (w 0x37662268bd702be 0x16c450a8b530e4d 0x3c341508667065a 0x2262333c543014a) (w 0x376444b86670e0a 0x8b41a788571652 0xc8c23284631816 0x2f5c6d6889510f6)) (q (w 0xfaa333c15f089a 0x1bc42d88ecf1982 0x57c43d8d611596 0x57c5028dad0cce) (w 0x3306385889096a7 0x57c5a98d61912e 0x3d6c1f1846896a7 0x43121f1cacb1a76)))) (q (q (q (w 0x31641f182d702c6 0x36b622a803518a2 0x3e146ecc5b10591 0x21dc66381a31042) (w 0x1aac4ad88bd1326 0x9c06e845f1d6e 0xd3c6114de58e7a 0x1e44636832910ee)) (q (w 0x103c3de87bf155e 0x3e641f583930542 0xc8c6d68ac102c6 0xf8c4ad88bd0346) (w 0x8d422a80351bca 0xd46f283e3117a 0x16c44ec4dad88aa 0x204c28a8627090e))) (q (q (w 0x83c3c789f10fe6 0x264c16b80b30a6a 0x22f411a89d518b2 0x2d4c3338dac9bcb) (w 0x20846ec837a9b5b 0x2c7c4c5886f02c6 0x1aac06e8707136a 0xd45a986670e7a)) (q (w 0x266a06ecdad08aa 0x3acc8308dd98ad2 0x262c0b180b30a6a 0xd462c88b5138e) (w 0x21ba71ec70708aa 0xca4636834f1846 0x1ef43df8aaf0f22 0xfac1c9840f0542)))))) (q (q (q (q (q (w 0x27140b18f9905ba 0x199c71e8953163e 0x36b438380dd16a6 0x37411a88b481bb) (w 0x3766d686670e0e 0x22b2333c35b10bd 0x1fea611cbe31402 0xc8c3fdd09b0b8e)) (q (w 0xf8a06ec0dd16a6 0x235c5a98a21004e 0xc8c5a987fb01ba 0xf8e53b832a81bb) (w 0x16b23fdc8b31825 0x34dc76f48b394e2 0x31dc0fa8cdc9443 0x4341c5886d061e))) (q (q (w 0x11941358edf1442 0x33d46b0410d8872 0x57c191810d058e 0xc92086c0dd1dbe) (w 0xc9621c8ac71c62 0x31dc66e8e6d1b15 0xc941c5886d061e 0x115401a83231442)) (q (w 0xc9606e810d1dbe 0x37419281f30219 0x77c7258888821b 0x6741f18f950166) (w 0x107459082d505e2 0xdfc7e28fe51ab6 0x434605826906f2 0x3b7c232834f045a)))) (q (q (q (w 0x10e4563815f0646 0x62c646410d81ba 0x57e21c84650e4e 0x37606e810d160d) (w 0x1c7ab81e514d5 0x3acc1f585690562 0x291a086cc7302de 0x6fc56141f389b6)) (q (w 0xe2e05b8e1c864b 0x8a2510c16b1911 0x22aa53bceab02de 0x2b0e45688b716da) (w 0x36aa583c70713a1 0x15a47d98a4f0cfa 0x22f438388b48cfb 0x3ec25a805696a7))) (q (q (w 0x2a44c944b581ea 0xd4c43a4b6d90ee 0x302e065822a86a7 0x3e3a609c4f91e65) (w 0x18447d94c6d85a2 0x362e191901c9ac3 0x3f8a6d5c15d1c35 0x18f48034dad82b6)) (q (w 0x15d60e485749c37 0x283270ec9b51f01 0x1abc8204a0d8d5e 0x38f635590ba9c63) (w 0xe2a71fc2592075 0x46c505438b8c2a 0x390e0b78efe9417 0x29da725c73b1d95))))) (q (q (q (q (w 0x3d4c58e4a778c32 0x39363598f76963b 0x3e7231ac6351055 0x18dc348482b8532) (w 0x393e4ba90868d23 0x4052729c23d2169 0x8c47fd4e91847a 0x128614484a08463)) (q (w 0x3b9a351c29b0d45 0x3f3420f4ecb8536 0x3bfe14d904c9dcf 0x102040c2430101) (w 0x1864546404184ee 0x253e14a894e8487 0x3b2a546cf5320c9 0x8d48304ecb86fa))) (q (q (w 0x3bfe2288efe9e0b 0x3b42789c5370a25 0x3a8478d4ed188f6 0x3a860b7821703ae) (w 0xea456d80d10d69 0x107c39e841d00e6 0x37d2792ca6b02de 0x21626facc9d0066)) (q (w 0x3faa794c8690bf2 0x212404d4f33862a 0x35160d58d448137 0x256c431835b1185) (w 0x118a461c95712a6 0x3ce62238b299652 0x2e0279fc1f30bd9 0x1cd42828f251cda)))) (q (q (q (w 0x3ce40b787031ce6 0x1ad2381c439158e 0x75c0e78adb170a 0x292c20e807714f6) (w 0x1cf438183ab173e 0x97c130816f0872 0x41545518b748e07 0x188a53dce8d0bf2)) (q (w 0x1efc5488a1f1e52 0x32c115819d0816 0x108c1f58b8515b6 0xf9c1c986e31c4a) (w 0x331452785690ada 0x5bc31788c30d6a 0x97c130825b045a 0x1cf419180dd0e06))) (q (q (w 0x287e22a80352136 0x204c31285430eb5 0x3a3482a85f9100a 0x27fc2d4855b0ad2) (w 0x287c2d88e8b147e 0xd419187032136 0x96c116816f08aa 0x287e06e825f04c2)) (q (w 0x267a5c2ce711919 0x266c43489a31ade 0x15a433e8e00973f 0x2d9479e8e008cfb) (w 0x2d4c82a8b9e9adf 0x204c40c8805165a 0x230e74288c30c4e 0x230c7458a7b147d))))))))) (q (q (q (q (q (q (q (q (w 0x426c33e8d6f0ab6 0x287c62c873d170a 0x8b40b78455006a 0x37412f826104b6) (w 0xa4c1bd882a8cfb 0xdee21c8ac7191a 0x230e1f38ef91d65 0x118c1f386c31c59)) (q (w 0x1cf46b188c3088e 0x35145a946c386f6 0x26746308e16943f 0x2032025c04b143e) (w 0x3a3482a81ab1752 0x108c0258e8b147e 0xe4c37182a11c4a 0x18bc66283e707d6))) (q (q (w 0x358c52785690ab6 0x8b431786c3198a 0x314412f826104b6 0x3740b7867d06f6) (w 0x2e8a025c455006a 0xf9c64683a91d42 0x1cf233ec16f07d6 0x29ac75885af0a3e)) (q (w 0x24006811f0246 0x5bc1f3867d076a 0x3d6c13080271e72 0xc8c025802707d6) (w 0x3740b78455006a 0x2e647ab8ada8097 0x5bc112822900e2 0xd406e804b0cfb)))) (q (q (q (w 0xeb40ee404b88aa 0x77637585eb0bce 0x1f02361ce3f11f1 0x10d40334a1f82d6) (w 0x119c18782ba80cf 0x28fe79a84391496 0x29ee45a81ab1335 0x23425a9c3a90501)) (q (w 0x1776137886b0bba 0x26b2224c449156d 0x21ba55bc26113b6 0xd125c2c9c706b6) (w 0x121c6414b9f8172 0x195c32a8a2a9753 0x28ae1518a2a98c3 0x149a641ce8b115d))) (q (q (w 0xcce35886850666 0x20142058be11aed 0xa5484e4e178f72 0x39c62248ffe9c5b) (w 0x3a2e1128c6303c9 0xa9a746c7932105 0x1db43d887a30002 0x18dc776400184f2)) (q (w 0xeec15b80010c66 0x3114206832f060a 0x2abc000c2dd14c6 0x1e2c3c78aa716de) (w 0x1c0c1eb4279836a 0x18bc17b8293147e 0xa5c20e807718b2 0x426c39e83ab1496))))) (q (q (q (q (w 0x13e430742a78872 0x1ccc34087010bc6 0x3e5c354869503ea 0x3e8c79a8fdf1642) (w 0x2b1c318882b0576 0xdea15bc439184e 0x30dc13f83d702d6 0x1074375807705ee)) (q (w 0x31441d58a4b0c5e 0xa9e21c82a7056e 0xeac525833f07c9 0x10e4153909b0e7a) (w 0xade63d8c30854f 0x157415dc04b140d 0xf5e1c98c4486f7 0x102a319ced9068d))) (q (q (w 0x108c226816f163e 0xf9423183eb0726 0x3c247ff46378552 0x189c40f87530c6e) (w 0x331c4c58e1d0a6a 0x426c39e86b30c5e 0x29541bd8f0f045a 0x35144d14637854e)) (q (w 0x293c45e855b0ad2 0x8b40b7825b04be 0x15a41348a4e8e03 0x20844d1814510ee) (w 0x8b40d18bd917c6 0x5146f889a28e07 0x31941088a5f033a 0x22f41338877014e)))) (q (q (q (w 0x201438088df0e06 0x189c40f88130f26 0x270c4e889930a6a 0x18bc66286370e0e) (w 0x8b484d873d0d66 0xa9c52a837b1e1e 0x3e1231bc9e7140e 0x2ae477b8fff0e0e)) (q (w 0xdec31b87019e6a 0x1c0e78488488c6f 0x27e41328f990592 0x2122164c5b1136a) (w 0x400c2578e5f05a6 0x16a41f084971e12 0x38146b089d9162a 0x1e8e5df8cc70ad2))) (q (q (w 0x3b543d8caa31dc1 0x31c2415c1ab0bf2 0x96c43b88df036a 0x131441588bd04ce) (w 0x27444d889931346 0xb243d18a550e0e 0x426c39e8cc70d66 0xdec787862f054e)) (q (w 0xa9e11686370b62 0x1c2c66d8cc713a5 0x58c78483eb0552 0xb2631789c713fe) (w 0x18dc16482a70e01 0x3b82153c37b1e1e 0x2f8c45a42c98356 0x44cd463791ae)))))) (q (q (q (q (q (w 0x411c1bd4001938a 0x9e484c42a7854e 0x112c81542798166 0x1c061d48fd486f7) (w 0x3e8c1f283310835 0x27fe1548f0a8f47 0x3ad251fc3ad1fa9 0x2ae67f08349190a)) (q (w 0x293a3d0c0b90f41 0xeb40b486e90b0e 0x2322590c56d177e 0x9b2638c5db0bca) (w 0x31ee07e80f90112 0x3a7a70ec25110c9 0x244a73cce7904aa 0x39e41144e9f84b2))) (q (q (w 0x2fba73cc22d02b6 0x235c0ad8bef8186 0x14d474b4eb190de 0x3b6639685ec9d6b) (w 0x3bb620f8441080d 0x33d277cc0c304e5 0x76c8668f258552 0x292c210843d0882)) (q (w 0x148a794c3ab05d6 0x168455d8f3d8a9a 0x2ec26d8faf0bda 0x3bb417384069ea3) (w 0x229c0e28da6880f 0x369e73e88c9046a 0x426a73ec2a714b5 0x3db60b78eed864e)))) (q (q (q (w 0x21bc46b83ff1d21 0x8427bbc7071122 0x14d4059871913e2 0x49c881471986b2) (w 0x188c2218089024f 0x1de454890770306 0x262c3e587cf1ea2 0x235c1ff8719149a)) (q (w 0x3ddc38389b51122 0x15747b68eed028a 0x1c046e84f6d9cfa 0x235a7b6cf6d1ba3) (w 0x31fa7bec70720ee 0x76c7be8145064e 0x3db46e881d30392 0x1cc6d882729ba3))) (q (q (w 0x36c61158225016e 0x3db62488aab0909 0x37447bec70713f1 0x37a62218de89ba3) (w 0x9341298c7110f2 0x39f41538dd1045a 0x107416a8e349ba3 0x58c6e84e358842)) (q (w 0xea413f4dd19dda 0x2c4a776c41f083a 0x7043f34b1382b6 0x27ec22d4f81839e) (w 0x37466e889e493f7 0xffc50089f31499 0x1c1c04c88911336 0x1c644c54f8b94aa))))) (q (q (q (q (w 0x1c1c4da88d71ea2 0x5bc52d8f8b1eee 0x5146e8855d054e 0x194c692471982c6) (w 0x27c4b48ad910ca 0x3e3e3e88a4c9eef 0x189c7cac3ff220d 0x3e5e38389f91122)) (q (w 0x254c4cd905d1169 0x3ddc7cb82570e0e 0x116a7bbc9df0aba 0x2cb44f689691606) (w 0x189440f88190fa2 0x3ddc71c85ed0be6 0x32c03a89df1d0a 0xa9c112822b016e))) (q (q (w 0x14fc68549df801a 0x51c31386230e96 0x285c29d89ed8b76 0x52452687cf1522) (w 0x224446b899b07fe 0x23f44bc89b313f2 0x1642ae8f8b0e0e 0x137435785269a17)) (q (w 0x32bc1de4f778176 0x3e2e07b9021009e 0x289405d82630112 0x3e3a7cbc9b50a5a) (w 0x189c6b8881f0e2a 0x3e5c4c54f8f86b2 0x367445a8f8f0a6a 0x38427cec55d06b2)))) (q (q (q (w 0x2c0c4e2880b029a 0x28947cb8f770baa 0x3e5e4a9852d0c3a 0x1c5c35f874f1499) (w 0x262a7d9c3590e26 0x156c7d985351f2e 0x6d47ce85b10b52 0x1c1c4a988d71336)) (q (w 0xa9c52d83591a16 0x374438c89df0aba 0x18245818aac9f2f 0x403c4c54f9d8be6) (w 0x3e742f684bf09b6 0x14d47d94fcd86b2 0x16b42b18f6d1316 0x235c7e685b10b52))) (q (q (w 0x3e5c52d8707136a 0x1574153871913be 0x219c24247199ba2 0x3e2c2a68549195e) (w 0x215a433c0890176 0x94c6218f6b173a 0x8b452d82550482 0x3e2e70e888493bf)) (q (w 0x3e5e1168f6b173a 0x1c6615389df0e31 0x6424efc16315ad 0x2cfa56bc13704c6) (w 0x33ba59fc4d90d5e 0x31fc0b48b21075a 0x31fc2d88bbe99df 0x266c67788b51b3a))))))) (q (q (q (q (q (q (w 0x426a677c95306b2 0xd647ce85eb0ade 0x16c44ef89f88adf 0x1c1c3ed8cef0ade) (w 0x157473e87191ba2 0x1f6458982248adf 0x244c62149df90fa 0x8b4120825313be)) (q (w 0x15be38c8e7d0ade 0x229c0ad82471109 0x1c411681bf0452 0x2c4e6e488c88e33) (w 0x32bc242831b01e1 0x124407d80f72042 0x28944c582630a46 0x3e3c2c8852d0a6a))) (q (q (w 0x22d40df8d0b18fe 0x1e41ac899b1b3a 0x254c4da807100d6 0xa9c2b78a5b0e0e) (w 0x31fa078cdd10aba 0x3c47ce85e70ad2 0x296c383807906b2 0x15741538dd10ade)) (q (w 0x103c68a899a81e3 0xb741c9881d1f62 0x18bc4e283e71c42 0x16a44c5855b1eee) (w 0x14b429a8a250c3a 0x16c44fc8fb302c6 0x1574383895301e2 0x37442b78a5b033a)))) (q (q (q (w 0x16a2078c00d054e 0x4641f34cef8b62 0x1c1c3ed8d0b823e 0x3a92078c0f10ade) (w 0x56c43c41d183a2 0x310e6218d15837e 0x8b462182290131 0x3c41298241049a)) (q (w 0x15bc03882a714b6 0x1f6c0de88b49887 0x310c04c824d0e0e 0x15bc52d80f10482) (w 0x98c43340f1854e 0x3c607889e48adf 0x3c4064c0c914d5 0x10841d5909a90cf))) (q (q (w 0x1d8c5624c4385d6 0x188c21181269b93 0x204c04484590306 0x3ff41ff87790f92) (w 0x834448878d13e2 0x49e0a2816320ee 0x5442b98175149d 0x143fe87750ac2)) (q (w 0x297c00e810b0e96 0x207c2ad87931402 0x42e0da862317d6 0x1f243ef8d9f1ab1) (w 0x8345ee89f10a7e 0x367c31c871a8ac3 0x2b143e8884b0cb2 0x1cfc40f8817108e))))) (q (q (q (q (w 0x15840a3814913da 0x3a2b0c1b507fe 0xef407b8639809a 0x14b405c808904c6) (w 0x19661068bdd1ffa 0x21bc7ff82630779 0x1c541f5885f0552 0x31fc278870708ba)) (q (w 0xef431c80f48e37 0xd94437808904c6 0x2d231cc9b5069e 0x2eb429a853f1b92) (w 0x1c6c3e78a910c4e 0xc8c04f801d0c72 0x1c1c4d9897900b2 0x1c6a3fecc7f09e2))) (q (q (w 0x3ff43e480b90c72 0x19643fe8a5f13e2 0x22d42b0889109e2 0x17cc2fb85f90bea) (w 0x266c0da81270216 0x1c1463f805907aa 0x26d44d9897911fa 0x2c0c66941278e0e)) (q (w 0x58c2f986091122 0x26d42b48df10bd6 0x2d43b187468ac3 0xd8c1af8425003a) (w 0x280452f8ed506ca 0x1e4c409845d08b2 0x175440688050fa2 0x2e4437401d836a)))) (q (q (q (w 0x22d464b83650c72 0x742f9861d0bf2 0x58c2788cef0ab6 0x49c389871713f2) (w 0x23f44d985611336 0x31fc52a87070132 0x16419182a714b6 0xbbc81b401d9886)) (q (w 0x219c00e40b58d62 0x3ac4448401d81e2 0x36742fc836519a6 0x1c1c45a8b031336) (w 0x49e1538a5b14aa 0x17e451281350c49 0x27e445a899b04ba 0x1c1c47e89b312a6))) (q (q (w 0x49c0b7822914b6 0x82c0e981bf03aa 0x262a093c071054e 0x4d629685352016) (w 0x1c1c4da8f292135 0x1acc295425d8392 0x1764287898b0c73 0x143e24385af0ab6)) (q (w 0x196622e87150d7d 0x27146ec850f1d69 0x1acc3588e2f1316 0x83c32c834f190a) (w 0x1e4c57b8805165a 0x204c40c81450fa2 0x189c5ee8c7f103e 0x29bc07d450f833a)))))) (q (q (q (q (q (w 0x21bc3598263092e 0x7841a78365190a 0x1c4c38b8569192e 0x58c2d485ad18fe) (w 0x4d428785b113f2 0x97452d870711ae 0x3407882a7024e 0x1dc038806b00f2)) (q (w 0x1594374401d803a 0x1f6c51f8c7e824f 0x258200ec01d0e0e 0x90444d41359bc2) (w 0x233212ecb13049a 0x17aa287c95f0482 0x90446b47138c12 0x1d8e383871b92d2))) (q (q (w 0x277a3fec22d1452 0x23ac120881784a6 0x1d8a3fec22d0ffa 0x3c415387fd1226) (w 0x21e23fec01d045a 0x1c640df824d04a6 0x211e3b1800d1cf2 0x1f6c1268f5d1169)) (q (w 0x211c116870712d2 0xa9c078801d0ffa 0x1ff612087d881e3 0x211e12e8da7038a) (w 0x1d8a3fec7fd11d5 0x3c600e82a701e2 0x334a425c04f01ed 0x3c44f2485f8852)))) (q (q (q (w 0x148c2fc8c1c81e3 0x2df445e89a305ae 0x168422d87cf1522 0x27c03d84230886) (w 0x108420e88df1786 0xeac0b7862f1c6a 0xd6484d832717fe 0x1faa16bc9d51252)) (q (w 0xb5e16b88678e02 0x1ee47bb8ac10819 0x14d43e488771326 0x2a5c22d852d0a86) (w 0xd6421485f90356 0x2a7a4efc95b1252 0x34944f2c6450c8e 0x27c06585431326))) (q (q (w 0xd6471f8a6b10ee 0x20324f6c2a712e2 0x20c42eb864b1c56 0x12442a68523097e) (w 0x4fc10385f3195e 0x21dc04f80890ade 0x331466390331ff2 0x270c31789d11582)) (q (w 0x275449483591396 0x6d484d800d12e2 0x27b446f8c5912b6 0xa9c4b889df117a) (w 0x15be4ea89cb1252 0x1e3c59687f30701 0xe0629a90990166 0x27c43dc8a571405))))) (q (q (q (q (w 0x15bc211845b0f92 0x237c0da83811326 0x24a44ad835913da 0x268c4ef88bd1396) (w 0x2754153897105ae 0x2cc54e456f81e2 0x264c56088df0a6a 0x12fc26d84df02de)) (q (w 0x426c2b78b7d1be2 0x275449483591386 0x3c4153897105ae 0x15be51f909a85af) (w 0x3c416b89ed8fd6 0x3c44338c4305af 0x207c3c98a0290cf 0x24340858623028a))) (q (q (w 0x237c4d1895b1302 0x20142688c1e9453 0x159424885d5090a 0x28fe2d485ad0ab6) (w 0x5145e38d5f19c5 0x270c51485b1147e 0x256c46f81b500b2 0x10946304a3f9346)) (q (w 0x2cb422d86bf084e 0x207c40c87d114af 0x13446724a5b8c4e 0x2bb416b4a9f8922) (w 0x201465d8e009627 0x3b546718813028a 0xbbc4e84c1d8a6a 0x176425f84c500fa)))) (q (q (q (w 0x201470080890ab6 0x2084409814510ee 0x307e4c9862717ba 0x27c43e48a570f1d) (w 0x16e46cf8fca94af 0x3ec25484969887 0x22640b182630b5a 0xd9443b80891886)) (q (w 0x27c43e48a57069e 0x272c4e08981121a 0x310e2d889930a6a 0x20043a581470b79) (w 0x125c24c87990fbe 0x297c0a280b10b5a 0x307c2d88c431406 0x25c44e08981121a))) (q (q (w 0x17dc29a8059054e 0x30742fc88bd0bea 0x237c5898993036a 0x219c4ad82d70192) (w 0x200607889a313aa 0x297c43b836514ad 0x17d4400809f0172 0x14d40da8c1d0bee)) (q (w 0x24344d18b131326 0x272c4ea89c11302 0x219c4ad82a712e2 0x3c416b80c911be) (w 0x68c30488bc9003 0x17cc4c9853519c6 0x2df42f5814509b6 0x237c40085691be2)))))))) (q (q (q (q (q (w 0x27544e1909b0192 0x3c4433895b05ae 0x1e8216bc0f113da 0x1f4480847a18d62) (w 0x1754794880d1252 0x108c4e18bc30ab6 0x30744c948019496 0x20043178c5910cf)) (q (w 0x22f44d185f92136 0x74c0e481db11be 0x3c44ea82a712e2 0x200616b8077033a) (w 0x14b41a4834f152d 0x20ac4c98b830d66 0x25c40df88bd13be 0x1dc0388079054e))) (q (q (w 0x30fc62249ed92b6 0x280c3c58aa715fa 0x16d43ef874b028e 0x1a9481082631132) (w 0x124465784850a16 0x14b429d853f0a46 0x270c4e08981121a 0x268c4ad897113aa)) (q (w 0xf5a589c92911be 0x51440f83e70ea6 0x264c5898ce30c4a 0xe0466280af10ee) (w 0x2b041ac8ff92002 0x1c403580791252 0x78446f862f2136 0x1c2c4e889ed1452)))) (q (q (q (w 0x272c0ce895b1346 0x200402c89d505ae 0xf5407882a712e2 0x219c3598a3e8703) (w 0x27444f688df0702 0x268c385909b00e2 0x20041ea82a712e2 0x272c4ea82d7033a)) (q (w 0x3c3c4ef438181e2 0x25c44ea81bf117a 0x1abc51f49df854e 0xe044ef88df10ce) (w 0x6744e5909b0e16 0x25c416b880100e2 0x268c1ea89d5054e 0x1094515438181e2))) (q (q (w 0x53429f8329084e 0x1e3c3c88a57155e 0x227c194486786b2 0x31143de8aaf13bf) (w 0x5141ac83e70726 0xd647fc88671406 0x260448689291582 0x256c0ce89cb1382)) (q (w 0x6fc46f85f70bea 0xe044e885f9117a 0x25c416b88011346 0x1ef607889d5054e) (w 0x121c2ec883b1d2d 0x5142d485ad0ab6 0x295c52d8a030b62 0x256c4e08981121a))))) (q (q (q (q (w 0x20ee4d184c50a6a 0x256c5018c4317b9 0x219e4c9853511be 0x514700881d07cd) (w 0x3e14228873510ce 0x20ec1a783450552 0x331c3de8aed1326 0x6744e5862f13a2)) (q (w 0x25c4400807700e2 0x17d42f989d5054e 0x17e445e81bf0bee 0x268c1c0909b05ae) (w 0x16c441747bd81e2 0x295c52d85651406 0x27ac34d852d090a 0x2434357868517ce))) (q (q (w 0x1e44e189c11302 0x20764ad807700e2 0x264c29a8a572131 0x26044868359103a) (w 0x237c4d1895b1382 0x16e40a38fb8905f 0x13c429a889914b6 0x20747d0899310ce)) (q (w 0xd341a7907f0552 0x24a43588fd10692 0x237c84d87bd105e 0x17e42fb88bd037e) (w 0x24344d183810bea 0x6744e589c11302 0x1dc038807900b2 0x25c416b880112b6)))) (q (q (q (w 0xe0607889d5054e 0x24a474783591695 0x1ef64ad88bd0852 0x1acc0b18a9116e9) (w 0x102c39e8b810f7e 0x7741c985f30c0a 0x1ef484d85691c0a 0x237c4ea89c30c5e)) (q (w 0x25c44ad88bd0852 0x379484d41dd854e 0x1ef478789288f7b 0x7540e588df03ba) (w 0x67407888010702 0x342c3f541dd85ae 0x77616b80f103ba 0x237c7ae8e3f0fd5))) (q (q (w 0x95412088bd10ee 0x25c40ee822d049a 0x3daa078c2a701e2 0x15f47aa41dd84ae) (w 0x2d9416bc57108f6 0x29ac0b780cb064e 0x15f604c8381801a 0x1ef616a868b0ce5)) (q (w 0x3efa400c07b1aa5 0x27e483b481d8172 0xc9c0a281630e0e 0x426c1d5841d0886) (w 0xea4429457d8afa 0x411c62882f6905f 0xeac20e84210622 0x15f62be80f12136))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,33069976172707831413409537855820249563701056847886),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,14966702233),(14,5030631860026606348162644895866912),(15,411078048925814595148352666896638757109794),(19,16712081601),(20,981870484633411611),(26,1004403328727646255),(27,122060287918215),(32,24846642993039092099235815724867576661325478240270),(36,65289410570967669760229511),(37,106115153797167),(40,954875282531164297),(42,5801348568476083368658189708288032),(47,3367548648892260790728930442054176270729756678),(51,869297544030838929),(64,3166841946425577600608726120151796729356886022),(65,1121529913046163639),(66,16616688727486171559200521059907477510),(67,12885844032),(76,16644292638),(77,8412584595156056244392),(78,1094506666551378101),(81,100617462005907),(90,1058470171944280203),(100,824254949747802251),(110,869295344000442415),(111,132505044336841),(114,13825917006),(120,9150666046528579223649),(129,62870046285209169762017416),(131,136905372188702),(133,1520401710363916451739152391437367101396589274457142714378),(134,4929175241331341345064460320235676),(135,127242468005662085500534803),(147,134156727787698),(148,264946977058585753522872246294),(154,8043645193034236928064),(156,64383048328715367900954771),(166,1059696320886729280101571313679),(167,1585388571379499040),(169,716156463526002742),(175,75264192429558412059443353),(190,212523165492200682788326650029407069528578917757329434),(232,8080498150438169821318),(238,8191178614880561479833),(240,981886983952629915),(241,4421951574413229725848783705735182),(247,86446239585456102966550542),(249,8080606261020361638022),(265,18136064199188363872485390),(266,132506923581610),(269,80273610948663),(280,34156102417216046910119953),(289,87971601784974),(302,864778000343506977),(311,711654512695975969),(314,166029410197518),(316,18943669410329915909079727572120764447),(317,29922832695026112912244742),(318,91819019944070),(319,94018043199622),(320,98416089710726),(321,124804368777350),(325,14905419600110310195234),(326,92918531571846),(327,95117554827398),(328,99515601338502),(331,601711403460343206223283675310),(335,194621209362531),(338,136905506652317),(339,136354341593271),(344,95668787273862),(345,134156257861819),(347,100617260769454),(349,136352395354159),(350,1621361843598065703),(351,136905036882101),(353,8228117154968917844127),(356,104576031414278396255363101),(363,599230082440843453888877183110),(365,136351656935452),(377,837765199746654346),(378,1053944579064430763),(379,1053937981860438154),(380,32644945066125572801159182),(384,810742502202146832),(385,901329760518984575619112189995),(387,6715331001493094449206),(402,8191286701821508427915),(403,133603213631638),(409,584378731125893080478945517743),(425,8929151952371149299727),(430,16617053857906804223007045228454756369),(432,942176),(445,106114483224721),(448,549711270799784369065924059270),(451,7084346957107501006992),(453,986376289995858059),(454,1080969475564880016),(455,16711876713),(460,12215091228),(462,11289920813158069854226),(472,837769598330101906),(473,16711876663),(474,1089973376486105234),(476,1982560),(478,8117346603139205382289),(480,14630723674),(482,128150416794022560659816468),(491,94907281256061970101428255),(492,126039224404754645062737951),(493,1121529913650028701),(494,871582329921136333856434470944),(495,113263121064075),(497,14508844018487257410519054),(503,8670987650767372263578),(504,7121199905160819875870),(515,8412557571358463312011),(524,6899906541816393212043),(534,132505916514461),(535,8043708243427744768027),(548,869290946961080477),(559,16174817453),(571,14794739153262386675778),(582,1468216364308684806),(583,1468229558448218118),(589,564566551271195428713596698780),(592,111234457600773039487164461),(594,9187582050477058711698),(595,124523196739434889154707464),(601,16711819465),(602,435805674616520401644369838214),(611,57491443542417847953778846112267059206),(612,12175256455500821782538),(613,12175328519691929477130),(626,1982519),(630,702645114417979425),(632,133602945179801),(634,8855301930079440609313),(647,7600923336364719194145),(654,66499000698578620929720463),(657,936862535504150670),(658,1085495067505451184),(668,2292167328366708793777896890294289),(683,14966267994),(684,594283158134599380445175087246),(686,1425454),(688,40379803609172789320097848255851536449),(695,16644497555),(698,102815948316811),(700,477896845173195353846318374943),(702,41210571104062783893546877924122828832),(710,465519862336850895076083253388),(711,1121521666038005929),(712,133604958249113),(723,68916963018270675221815443),(731,16174817462),(740,581899224122280501407271682186),(741,1094498966950027442),(749,864774697848676383),(750,86871888756769),(751,1121529913650462902),(754,711652310518341665),(759,786487),(766,123314123386407213708361757),(767,247616118703174372530829410332),(769,1026942225773822109),(771,7600896314764337471503),(784,12483190842),(788,106389936675052951844421657),(790,16040878255),(791,1917155),(792,1982691),(793,71939720181063231424790694),(794,297137347494716228791800496162),(795,86444025976190899132301334),(796,8191286724913870004366),(812,911220587444230069240163860512),(813,13282196222757367775272),(818,131957033337000),(819,34155991763778151293124625),(822,1103507265045233832),(829,130305953980587),(830,122058072916127),(836,5801308950768048777649899499159576),(840,32947139713123221101887532),(841,29319845722916825340444701),(849,75264524673627467636146349),(851,1080994218401956012),(865,67101249760372774411485280),(867,1982646),(887,932347939015483531),(890,134702322532448),(896,12550856851),(897,8412584591307698462888),(905,999919527893639322),(908,4503170356299979430260940240060449),(909,864777996719628321),(924,9187541526327286505660),(927,14351864145614343323654),(928,986375739971518560),(929,14499438098204019736582),(930,1825580289944514897476308764278790),(931,14315123789751604543522),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(935,3023169),(936,750253929316182053738829234190),(937,3547451),(938,14631223386),(941,16644177936),(942,3318025),(943,981886983952621703),(944,54408008319310178454085665),(945,864777997994696737),(947,3481873),(948,9187505488183344824501),(949,3547409),(950,14499591230488700059682),(951,120959232483488),(952,3186967),(953,8633778838071021232156),(956,3449113),(957,3547417),(958,14206428078128464511811598),(961,3416349),(962,6863008500583537827867),(963,3547421),(964,3023135),(968,3514655),(969,3547423),(970,14647165183078376472610),(971,14794739135668052885538),(972,14499591248083033849922),(973,3187043),(974,3187015),(975,819690869933482013),(976,1058442681200550027),(977,564557484327561832542917460136),(978,1876188),(981,4827763193918320733557128191672454),(983,3547439),(984,13023883251782714515482),(986,14647165200672710262850),(988,3383611),(989,148570638214975554762364370958),(990,1630433368712503370),(992,932333094467453063),(994,3350845),(995,80273610948675),(1000,3547457),(1001,3318091),(1002,2028448957264014187361744988487686),(1003,14942313105852063088706),(1004,711649014735487006),(1005,80273610948710),(1006,1089951383434608754),(1007,15052993570294320398402),(1008,1080944184179867760),(1010,252561531298705554139634548742),(1011,702641815480746012),(1012,3187019),(1013,1116972981198831736),(1015,3023183),(1017,3481935),(1018,990912328639307915),(1021,810742502202245148),(1022,58034269170230913495998497),(1024,8781650092566125043851),(1026,3383643),(1027,2842911),(1029,3514715),(1031,8412584596254762442891),(1032,981883686357368922),(1034,34155991763780352463994912),(1035,302201151161763801753320811776132677640222),(1037,586850375942205011821372760096),(1038,1085463728873414795),(1040,3579064710499651502097),(1041,3383655),(1045,279806791223248854758038175773),(1046,34156139382775536758947882),(1047,70729060353993773749002378),(1048,264948790484262715057731133471),(1055,134156593750236),(1056,11678310537),(1059,475425498197522270584937652257),(1060,1026919683100868776),(1061,62871558931738411075223692),(1062,11806208973589243494429),(1063,8892402621749313249456),(1064,8633923006042299809964),(1065,8633918497494601515146),(1066,3383659),(1070,1053958323832209555),(1071,36573585126059735993524249),(1078,8855504605810728960144),(1086,684627416971264024),(1087,12953542816),(1102,6678442016945168629896),(1103,12282150951),(1104,1026932878515363993),(1112,13758734493),(1113,8191327241915340218518),(1120,74962293218732606435729608),(1121,73148203368897582212743318),(1129,106114483216529),(1136,16376365229),(1138,819735405792378934),(1139,264946673867810079443064709137),(1140,837749804301860922),(1141,864771402066083904),(1142,133605831188693),(1144,927821796849270862),(1146,981864992377716826),(1148,80273610948704),(1149,71032730835103358228185226),(1151,133605831123122),(1153,24181431311140196295327758),(1155,23879015370781403396653070),(1157,1292583126337929242),(1159,1099010266179010764),(1161,8191178615430451511443),(1162,1080992568329224366),(1164,981897975645864011),(1165,27808651491857247890653210),(1166,1094495120471482569),(1167,702640713217089569),(1168,16711876789),(1169,1445708812606111776),(1170,29319698112943135964528654),(1191,1121515066954801321),(1202,1026921332435419304),(1219,8117382631936224346265),(1260,133605361385670),(1261,783705507583754289),(1262,1639370194860736556),(1263,11142657661718971670570),(1264,12322934001327489499206),(1265,100954456603859264345817158),(1266,31738103154494604124217358),(1267,16644964464),(1268,125359158403281),(1269,8781650092016033931406),(1271,2031798),(1272,3383583),(1273,2629919),(1274,1445673074652561430),(1275,136347026006112),(1276,136349643227225),(1277,19647258394225192691089440),(1278,1292568831210160160),(1279,8781474434586324050059),(1280,10551947470165694996502),(1281,5801383230797183359292692140400662),(1282,16644243480),(1283,2031712),(1284,6420237140058287759494),(1285,103366643605651),(1286,8670969627573977489550),(1287,1292568830941724704),(1288,1117012018828288152),(1289,125358889861273),(1290,3383599),(1291,12986944725439260139551),(1292,981886980193509403),(1293,7121163875264222076958),(1294,279803768576604364068803043350),(1295,932345738918355079),(1296,8191178615430451437703),(1297,131957033336999),(1298,1080943082252017745),(1299,8855148803293056737310),(1302,131953610063975),(1303,1058466873409683663),(1304,1094496770007457994),(1305,1071975472530317447),(1306,589328375662890811123247399054),(1307,106114214731921),(1308,1026937277300465809),(1309,8412670174545636294795),(1310,8670987630975357599883),(1312,9150589446846235230297),(1313,100617059221639),(1314,100617059246215),(1315,100615112966278),(1316,136355549462640),(1317,1094478076094898346),(1318,11806425149669892284448),(1319,9150584976239540502678),(1320,130304678666394),(1321,8855139778499468304443),(1322,16644522042),(1323,26216945751939740300780551935304179265296927047712),(1324,12987016787981636935697),(1326,8412715208892306628743),(1327,10551947470165694996494),(1328,86441775180659589822799886),(1329,11142315338119512449038),(1330,106114214764689),(1331,105563720646689),(1332,1094477525801844870),(1333,100615985512590),(1334,109962371203209),(1335,122059818082454),(1336,109413085282471),(1337,8892357580805304279174),(1338,1062978716488294539),(1339,824246703410528401),(1340,10551974489564368805902),(1341,981870487519322139),(1342,19647258443765338347929626),(1343,132506923630800),(1344,1085498367852232874),(1345,16712007833),(1346,136905506832562),(1347,1085498367852429514),(1348,19647258394216945615552526),(1349,381160117260342301880228378392609048100870),(1350,8892402621749917253808),(1351,1026942225639629000),(1352,3514721),(1353,2892097),(1354,1491040),(1355,29319845686888028321480733),(1356,132504104542368),(1357,3514703),(1358,24181431311148993462222862),(1359,73450877644749746552234123),(1360,1292586425543950368),(1361,2892123),(1362,1418683915904303130),(1363,3416379),(1364,53198639728292136364368008),(1365,120410416455834),(1366,29319845722916825407553568),(1367,3481903),(1368,1445681871819423758),(1369,125906967806108),(1370,136353267761230),(1371,72542670403805058888892465),(1372,73451025178152895272599691),(1373,125359158419656),(1374,10604142622),(1375,977381181140508729),(1376,9150639005139001606187),(1377,7342811698354348181614135569932316),(1378,14315123807345938333762),(1379,1876156),(1380,136351656951838),(1381,16712098008),(1382,106115422896301),(1383,103366643826827),(1384,842270997189091467),(1385,1589797059895312398),(1386,1589797059895279630),(1387,5792966772361025167496),(1388,7084265876919165763648),(1389,824241204979908742),(1390,8191142586083341156491),(1391,8191196638075298168971),(1392,1062978718233223343),(1393,932341340804694166),(1394,1121521665232511129),(1395,74962255937862865064173647),(1396,136352328237120),(1397,16644489312),(1398,14899863727),(1399,132504104698031),(1400,136905506963634),(1401,19647258394225192422604814),(1402,120407261962387),(1403,3383631),(1404,98967590600800),(1405,14765433011),(1406,3416411),(1407,8781650092566125289614),(1408,136905507012824),(1409,837755299443515453),(1410,2744607),(1411,136355146186855),(1412,8929061886975671803965),(1413,19647110820264355939139598),(1414,981886983817895994),(1415,783706608773414958),(1416,551307616480813550813920455142348834324486),(1418,16309330130),(1419,8781492452833191387295),(1420,115462613680263),(1421,14508844000472858901004302),(1422,9150670558927856730280),(1423,837756402579324955),(1424,9150679557327461482643),(1425,2040037),(1426,102816619348115),(1427,12215058456),(1428,8855306453474908422288),(1429,594283158134581366046397169806),(1430,3481969),(1431,1914091971019407408),(1432,1071985917487980717),(1433,131955691233424),(1434,11806208971939372072977),(1435,19647110820272602746191886),(1436,8191070527389791625366),(1437,999886538988011673),(1438,70730351788228314701971594),(1439,71032730817082911062605962),(1440,106115020251296),(1441,2028404384168011861222355525255174),(1442,11142315338119445266446),(1443,15975704609030874193934),(1444,19647258394225192691040270),(1446,9150688575525389566132),(1447,1116976274834137143),(1448,1418669620776599584),(1449,842273747645841542),(1450,1085492868750647503),(1451,1071985919098314891),(1452,1062952876958261403),(1453,589330491504476601853754818699),(1454,16644980856),(1455,74962256181087482048880721),(1456,8412715217139449544904),(1457,94906506713487256108621874),(1458,999914579822821519),(1459,3481963),(1460,1071960626908471438),(1461,932341341543014539),(1462,9150512881256066572303),(1463,3416427),(1464,544750440968490266730772561937),(1465,14764843069),(1466,871584749913088801011032358944),(1467,72544330876517609090138280),(1468,8043618171433854951451),(1469,1080943079768596527),(1470,133605361270938),(1471,122059884912775),(1472,8412715218238961189014),(1474,1080943082251624495),(1475,1121529362753642697),(1476,8781442908837834244235),(1477,74962293218737005824442568),(1478,134704738697353),(1479,7084401006900703273116),(1480,100616656593031),(1481,1026942225236975816),(1482,1058442130840731787),(1483,100615985520787),(1484,999899733328912531),(1485,106114483200145),(1486,8191075032088930558091),(1487,6494042137350181625995),(1488,1094477526070542490),(1489,106115422855322),(1490,11806979177636813996064),(1491,1085496718115152076),(1492,122060286779415),(1493,1121530462131003561),(1494,12987016787981636993041),(1495,1099011914909311159),(1496,1094496769940324502),(1497,1058470171944526011),(1498,1292595222710714416),(1499,136905573867689),(1500,8154384215269987958920),(1501,136905507029143),(1502,9664618512),(1503,1094496769738727571),(1504,999919527894032538),(1505,1094498968359362743),(1506,100617461899411),(1507,27808651491856696322809878),(1508,18136064199188913963876366),(1509,1292566082363932698),(1510,70730351792736862400528588),(1511,133597307232307),(1512,544755279439118145865691332752),(1513,34155733486843123370377230),(1514,109412682498185),(1515,106115489833113),(1516,104576031436796394391986205),(1517,134702725243050),(1518,29319698112917294823981078),(1519,29319698112917294823981070),(1520,134156726722611),(1521,10551803340134145040406),(1522,70427603630808318149271692),(1523,8781650092566124912779),(1524,1562802403186245664),(1525,29319845736440270149648410),(1526,136903694917813),(1527,8191142586083274047633),(1528,5866771764703841624203),(1529,29319698112943136233275424),(1530,102815746965565),(1531,12953321629),(1532,16712098005),(1533,13577312604388730871887),(1534,16711876821),(1535,8966176068551893532811),(1536,1094496769738457235),(1537,74962330121231250302075052),(1538,8191340772507713495179),(1539,12987052816778052313120),(1540,106114214789265),(1541,8191286701271417012363),(1542,97318457368710),(1543,1630361895557636173),(1544,136903963148469),(1545,128657693171867),(1546,711652313672720417),(1547,5903647236803349586055),(1548,12953297049),(1549,1121528809910419486),(1552,9187577559523492823249),(1553,86446239585456102966550550),(1554,8781650092566125297799),(1555,132504104698025),(1556,999917878626599112),(1557,1121529911972389045),(1558,111225344855148633803726895),(1559,1585386372356341792),(1560,100617260744872),(1561,1067482319605629128),(1562,1562802403186180128),(1563,14161469587),(1564,1121529913046130869),(1565,136905506963666),(1566,12282282119),(1568,136905507045596),(1570,94904624852840169098043423),(1571,100617193595030),(1572,133605428265141),(1573,12765561280205473407007),(1574,74961592125354319019557047),(1575,136905574031573),(1576,16175161566),(1577,29319845686895725909377038),(1578,240188175867049786649616834577),(1579,74962293209729256813887688),(1580,15772401871),(1581,71939794188743398680805580),(1582,851282596369686674),(1583,136354073067610),(1585,1076448282543308939),(1586,10551893412126692425745),(1587,96718234826095207838384153),(1588,12282380423),(1589,24181431293125797785845774),(1590,128103306305670),(1591,981886983818403975),(1592,864778000075071521),(1593,133602944999571),(1594,12282150963),(1595,129757137608891),(1596,136905506963669),(1597,4219216619733198953004432920502408),(1598,60147454136610015368790030),(1599,1982585),(1600,134155184070813),(1601,1116978479696125980),(1602,8781442908838840983698),(1603,72846562340430665400041676),(1604,8191075032088662122631),(1605,2974031),(1606,869297544702034070),(1607,8855306445777454497936),(1608,1026919682631073959),(1609,75264487762133718606119112),(1610,9187541523578440220872),(1611,34155991687204313848217632),(1612,132506923532469),(1613,7600761203479598972961),(1614,122059884716167),(1615,8781713157805590683853),(1616,134156727959762),(1617,12765628834750780817487),(1618,12766097217358431739983),(1619,100957333674368742474727496),(1620,1949855),(1621,98832305488410670100766730),(1622,118761349963929),(1623,125359158263965),(1624,8597155608787634299030),(1625,10551785325185745502233),(1626,11806353092076122865689),(1627,106114684551325),(1628,8929224050653963911366),(1630,1085498367919333575),(1631,1085498367919333552),(1632,10201489432),(1633,16644685902),(1634,16309305557),(1635,133605830877365),(1636,1504253408134668358),(1637,8855139800492855271457),(1638,97025484011582788202790944),(1639,827043686533867342118183862342),(1640,1445708812874612768),(1641,4464548965583463874585),(1642,1094495119531548811),(1643,8670969634721742938251),(1644,8929061901823508857000),(1645,1080962878159519856),(1646,106115422830746),(1647,8929066404873044705419),(1648,1085496717712441545),(1649,29319845686869884500394006),(1651,133605830910133),(1652,4929214864481350062908529912152252),(1653,846779546028187787),(1654,1058449279075721355),(1656,1089975026156232870),(1657,111527207249060129654824974),(1658,133603213631654),(1659,999917878022160519),(1660,9187573053174482428104),(1661,134156593627341),(1662,1085492868750647441),(1663,136904500256972),(1664,1071985918696046765),(1665,16712007861),(1666,129207381745837),(1667,7600761173241754034209),(1668,1949915),(1669,12282192019),(1670,842273747780214938),(1671,129207381631133),(1672,136905372663977),(1673,7969754636150751019153),(1674,55314223010125689078906904),(1675,16242032718),(1676,1085498367919128657),(1677,986391685037899935),(1678,136905506881717),(1679,1094498968963309715),(1680,8892393620597372199057),(1681,1085495067303846033),(1683,1121529913180643545),(1684,53199119357155448965939336),(1685,1062974870412394684),(1686,1094478076094898330),(1687,1071985919098724522),(1688,71335294344913888814252206),(1689,75264598474123358255087816),(1690,106115422879917),(1691,1094477526070599854),(1692,932332544577454225),(1693,136905507078321),(1694,1103507267192979656),(1695,9003105606937009897652),(1696,1121531012692148424),(1697,134156190752941),(1698,29319808829438023770046493),(1699,29319845686869884500361230),(1700,1103511116020621519),(1701,1121526614914212056),(1702,1589832798117167152),(1703,68916963058801972490772634),(1704,1089990971088298185),(1706,995415378108162204),(1707,123616834470152191827386402),(1709,106115422896298),(1710,12886392896),(1712,133605361385607),(1713,16175055055),(1714,1121521666038005960),(1715,34156139369260888915304480),(1716,1089990971155439762),(1717,1067478470241165512),(1718,1949903),(1719,549711271648438194091735613590),(1720,34155991763778153507848224),(1721,8191178615430451503246),(1722,8191286701821508370577),(1723,12765561280206010277917),(1724,810746350761476216),(1725,116009685147786),(1726,999886538786586759),(1727,999917878424813703),(1728,57128644878783260614418486),(1729,846779546028163211),(1730,1491059),(1731,16241918016),(1732,1058448728716075162),(1733,1080969473349263407),(1734,8781677113610308010119),(1735,819684821210210321),(1736,1445681871819456526),(1737,1121529913449144499),(1738,123615100291544634567647238),(1739,117269494144196338226946082),(1740,851739018086828855079337123847),(1741,122407096840658888262115334),(1742,29319808829428677921341469),(1743,11806208973589042167833),(1744,122105197422654854925770786),(1745,102816485294234),(1746,819754099772031030),(1747,58035339121917383789772833),(1748,120409073991837),(1749,87421308977176),(1750,824246153117777944),(1751,129757137559709),(1752,549703412781848784836318380171),(1753,8781442908838773792903),(1754,282280555164959807612756787240),(1755,134155184021661),(1756,29319845736440270149992480),(1757,6899902026121131114550),(1758,16644571200),(1759,819741997224173593),(1760,1094478076094660755),(1761,106115020095645),(1762,62871485144761566481203340),(1763,8117414157133615882380),(1765,106114684543121),(1766,103366643761299),(1767,8892402629995650326701),(1769,4827763193918320661489088323436598),(1770,10551947455322220896270),(1771,711654513232846881),(1773,936862535503716487),(1774,1071971074416189575),(1775,8412715217139449528474),(1777,32342344752912628957028366),(1779,999917877820973194),(1780,999901932352168093),(1781,136355616514221),(1782,75264598415575460902961320),(1783,3579078226246335963158),(1784,1094500068474699926),(1785,6899906535768877908119),(1786,73148203422920984048558215),(1787,98416425255046),(1788,68916963058805820916039834),(1789,71939498968770178855420046),(1790,8966135548799832473746),(1791,73146875099734884410867855),(1792,999914579822821510),(1793,8191340770305200251014),(1794,133605831172274),(1795,133605831172277),(1796,16616688737389691836617105506075492358),(1797,8966135553747634798738),(1798,8597124086889448800398),(1799,8781438389294415822982),(1800,32340979549718945017839630),(1801,122059683086432),(1802,117111881121927),(1803,8377239354492949303023205873852442),(1804,102815075917971),(1805,133606300934298),(1806,7084198295981418356761),(1807,1914088672081821738),(1808,73146875099734884410867846),(1809,130872971697813208642609166),(1810,1098998170074448028),(1811,604188189753717385469403299995),(1812,1876088),(1814,1089973376687399081),(1815,1076475771407745158),(1816,1085496716705767594),(1817,128108004450454),(1819,999919527356768410),(1820,120410080534685),(1821,15704416362),(1822,1121528812259319953),(1823,999886538987937931),(1824,927828394320977935),(1825,6752310067928769839134),(1826,1026919682966642856),(1827,29319698112943136232964110),(1828,34155733468823776722681870),(1829,1004403334030155942),(1830,932345739924988042),(1831,65889888668765151050661916),(1832,12322934001327489499150),(1833,2398346971400487747601),(1834,7600923336362504347663),(1835,8929021365024385925136),(1836,1089970077414260850),(1837,8412584591307564245127),(1838,73147133340642768407642226),(1839,68915892971992665942253714),(1840,837768498281513018),(1841,71939498793112749145948328),(1842,1049464069583937707),(1843,846779545692659851),(1844,8781492448984833564842),(1845,8781496958631842013357),(1846,133055739748507),(1847,810742502202261534),(1848,58337312412494697623429222),(1849,1117025764334076084),(1850,864790096045736000),(1851,824256600088977543),(1853,815247750492995727),(1855,102816283992218),(1856,999886538719502471),(1857,15369715868),(1858,1080977169931051089),(1859,716157561896435770),(1860,1099011915781652655),(1861,4848045606543512018621520267100306),(1862,15975560461407943393311),(1864,2398328957001978265617),(1865,13023838208638473871374),(1866,132506923630768),(1867,12322906976431257542726),(1868,12322906976431257542670),(1869,999887088878067859),(1870,8966117532199883530374),(1871,67102135213101559642742929),(1872,4908892825985181278941840764264594),(1873,999895335215251591),(1874,824246152782233734),(1875,100617260753031),(1876,950362337122140307),(1877,824246152782291087),(1878,564566853982301698837080866956),(1879,109412078534791),(1881,999914579823091862),(1883,16175194339),(1884,136905507045564),(1885,106115422920864),(1886,1099010266178748588),(1887,6530908598401405993108),(1888,8781708649256550097071),(1889,67103352927907749632868498),(1890,6494042137350181625991),(1891,788223404620783751),(1892,130307765969102),(1893,9187564047073665196177),(1894,102816283992234),(1895,136905574187175),(1896,117112015798416),(1897,8892389113697733558444),(1898,12987016787981905813536),(1899,12215107614),(1900,9039904515645037322394),(1901,8966176071850697089197),(1902,65289410570967669760229521),(1903,12953542832),(1904,12765628834750780792858),(1905,16241639454),(1906,134156593750204),(1907,66800641758581733673123996),(1908,1121528814273069273),(1909,599230082440865975189643051208),(1910,6936818045460759527558),(1911,2842927),(1912,1076488417939357864),(1913,7305734908138730094727),(1914,5829855740962542395422),(1915,106114617516192),(1916,58034896427094960380248207),(1917,134704335896755),(1918,134702456807590),(1919,1085498363892572317),(1920,1049460773465243854),(1921,133606367969458),(1922,3579078221848289452046),(1923,12953452717),(1924,12953444525),(1925,1071953480082833547),(1926,1089973376687440038),(1927,15772401839),(1928,15828256725347812728861),(1929,12322861933837510909966),(1930,4807475826508591366795195292188810),(1931,66497856829283426775498896),(1932,1071984816164249742),(1933,842273746303697030),(1934,136905506963607),(1935,1076485117055426698),(1936,6936818041062713122950),(1937,896308694488260742),(1938,1094477526070583465),(1939,16242262122),(1940,601707774764319385980985639051),(1941,7121262966551994310710),(1942,995415926386376732),(1943,1103507266723184821),(1944,1080994218401956011),(1945,1067478468093370536),(1946,12953493664),(1947,1121530463741747368),(1948,1080970025589129360),(1949,18112759891526742782501747786997104674),(1950,7637861884154690543758),(1951,549711876443393896683119198342),(1952,12953493680),(1953,71939831077705953421156518),(1954,100617461948563),(1955,71939757268233653497479372),(1956,1876089),(1957,1071985919300157646),(1958,606663767453115158639357902990),(1959,999912377041338451),(1960,564567761377728251353376104587),(1961,132507124932784),(1963,12282093703),(1964,16712098024),(1965,136905507078311),(1966,8191178615430451536019),(1967,1121530463741468822),(1968,7084252339176946802713),(1969,8781442908837834277003),(1970,66800715464475091397607563),(1971,8191075032089131860107),(1972,62129252737103),(1973,8191178615430451511449),(1974,8412701702492075384986),(1975,12953313437),(1976,1103480874954039442),(1977,106115020087453),(1978,824254949747736714),(1979,8670969628123867521163),(1980,927820695659610193),(1981,1121523862846480534),(1982,136349643382873),(1983,4827778040735130712100415426609286),(1984,6899798441129537486876),(1985,10551803340134145040398),(1986,1116991675178483832),(1987,12765628834200420999194),(1988,13355924648408021327914),(1989,7084234350619175419937),(1990,708167595791243854139286085654),(1991,299615645240530850851462701088),(1992,62871780364736984255660168),(1993,869297543829381259),(1994,106692168201999357554458649),(1995,4503170356299979425757340612689953),(1996,12282380441),(1997,1117012018358452376),(1999,130304678707373),(2000,124806650757288),(2001,8412557571359201657000),(2002,16242319553),(2003,106115422871725),(2004,247606446115881701997610811420),(2005,106115489980585),(2006,124806851911818),(2007,986403781008244890),(2008,134156727894235),(2009,36574175408367542557073440),(2010,123615100178952994481725446),(2011,1012654900665982928595003260938),(2013,8191345281055143190685),(2014,8670969634171383144587),(2015,1085463728873414798),(2016,68915671624569631903293594),(2017,1090000867967975594),(2018,68915893003520062491336849),(2019,133603213631623),(2020,8412557571358731853959),(2021,18777373889419200718953653516160606242),(2023,16711917781),(2024,1058470170803429546),(2026,12282380435),(2027,869297544433631403),(2028,106115020226717),(2029,122610110619814),(2031,102816485359770),(2032,133605361016971),(2034,810742502202212376),(2035,100617059377302),(2036,846779546028318867),(2037,1026919682631098536),(2038,136349106364432),(2039,927840490828922958),(2040,711654509138894875),(2041,6862891406993494630427),(2042,32342344752912630030786589),(2043,79167052046361),(2044,225322920576877649162462814222),(2047,98967590600806),(2050,133605361328329),(2054,8929151952371149709393),(2056,11806425149670160719904),(2057,11806208974138932191257),(2059,927794302950825999),(2060,23878056036510077672480790),(2061,5801308950768048777652101878333487),(2063,91282533276818569756532750),(2065,711652310853885985),(2066,869298093920878737),(2068,1099011913835569335),(2070,6936696433977169379421),(2071,10551749296938616569873),(2073,264946673646399610962649014289),(2074,11806461196059701379097),(2076,124807523311784),(2078,71939277607841844432085131),(2079,117570471193471488694116358),(2081,932341340804661275),(2082,13577312602188029632529),(2083,16175055023),(2084,106115020071065),(2085,1085473625216540847),(2087,1116991675178483767),(2088,264946977058585738679398146062),(2089,136905305268392),(2090,12765583798204147130397),(2091,73147797509002763210965142),(2092,11584825526706189361181),(2093,1589803657770450970),(2094,29319808793399880902377501),(2095,136905506914492),(2097,106114684543129),(2100,111230362977531430536224847),(2101,9187582063122516156623),(2103,1099003668102447292),(2104,122406174417886809864421391),(2105,1116998823144915064),(2106,132506923434160),(2108,1292559484488859662),(2109,104576031414278396255363103),(2110,297135835857880420980431011864),(2111,1071985917487882413),(2112,11585037196439035723823),(2114,453113559839192391425502478367),(2116,1121529913180389533),(2117,1099010266178789557),(2118,1121528264315543731),(2119,73148203413933578486399126),(2120,264946674421302474197661204494),(2121,16712097881),(2122,9187559541273404022956),(2123,103916131229862),(2124,86441553765684210439553055),(2125,2031858),(2127,13577312604388663779376),(2128,16107069552),(2130,8855491099955487432747),(2131,1010189298781407367250458460177),(2132,65587804796810836253736992),(2133,160950340765492773027376709649),(2134,125358554284109),(2135,16242311280),(2136,8412539555310954938518),(2139,1049431081818857606),(2140,9187564047073396727953),(2142,8781438404139701903502),(2143,1000285777286411091199117246489),(2144,10551893420373096783894),(2145,8781474434036165386382),(2148,9187528012779088347305),(2149,7969754632302258978961),(2150,564566551012904980684949651611),(2153,8892357580804700209309),(2157,1445717610041507888),(2167,23878683284360327426474001),(2168,132505916629165),(2169,8892402614602017669289),(2172,80273610948723),(2173,264946674384368444856428871694),(2178,8855419025868774957083),(2180,7969939309027394764934),(2181,15680853977715173883952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2550710 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x380241dc6ab0a55 0x230424242d785ae 0x9e46b1898a90cf 0x1b541ea816f0132) (w 0x14dc1ab8a9c9183 0x29ac71f809f10de 0x9e46a288d7116a 0x38044c5855b098a)) (q (w 0xf54460873d0d56 0xa9c4b486d501e2 0x17e448d49ed85ba 0x77445a8b0314f6) (w 0x262c262827911ae 0x1cf44f686ab13f2 0x1c1c4b489c505ba 0xa9c1ea855d14aa))) (q (q (w 0x426c36a857d01e2 0x3c22bec0f1208e 0x15f62be89ed98a2 0x188c0858e8d103d) (w 0x27fe1b889fe8217 0x28a61d68c370dd5 0x15f4317909b148e 0x3b4a2bec3c113da)) (q (w 0x3bb2515c2150622 0xa044294a3f9b06 0x31447f0885294b7 0x25a2429c3ab1742) (w 0x3c442987070ac2 0x411c153857d2136 0x14425e456181e2 0x2d5429040518cc2)))) (q (q (q (w 0x15f61388bd0897b 0x1b4a0e8c1d503a1 0x142c24286611a6e 0x3df45ee80988cc3) (w 0x5140b186610a5a 0x110439583e7219a 0x292c5ed872d1e52 0x1ac03b81d30392)) (q (w 0x4843208a4700f2 0xeac5e18baf11fe 0x426c2b0819d01e2 0x156c55246618c5e) (w 0x262c700840f098a 0x1cf41f386ab0726 0x1c1c4e288c105ba 0x15840ce80f114aa))) (q (q (w 0x198484d83c10aba 0x1baa330c0f1208e 0x262460c11f0242 0x188c40f8793041a) (w 0x2e040a281631efa 0x1e42f385f30c0a 0x38140e88b150502 0x1984460819d0ad2)) (q (w 0x27b42b0909b0c5e 0x95412988568ac3 0x3e5c0ad8b9d0cc3 0x3b8446649ed845a) (w 0x205c4754a7b91b2 0x82c489822513da 0x90473a4817845a 0x74c1268f809227))))) (q (q (q (q (w 0x94c68a49ed9b4e 0x1c438c8229049a 0x7244234719845a 0x153c7bb484784ba) (w 0x219c7198a7e954b 0x205c3b148678d52 0x291a40bc561054e 0x8b415387191732)) (q (w 0xa9c3b185608e33 0x15862b088170e32 0x219238cc24d0fcd 0x1d8e48f88a70496) (w 0x205e46a824112cd 0x264c5b685372121 0x314435589d11582 0x21dc1ab83810e7a))) (q (q (w 0x24a43f589a301e2 0xe06153856112e2 0x1fac1c080b714d5 0x15843f580c90ac2) (w 0xe04639909a8703 0x346c0398a6a8703 0x426c0b78df0923f 0xe062b083811386)) (q (w 0x2c4e355854f2079 0x110c4c98ff51179 0x1cf44e8841d0d56 0x2d2e3f58bff0756) (w 0x274416a84dd1501 0x2941ab903307c6 0x1aac46f81b50482 0x149c54f85289503)))) (q (q (q (w 0x21dc2a780bb154a 0x268c4e186ab1502 0xeec6da4a8192b6 0x31142ec830506aa) (w 0x2b042628a63081a 0x256c0da89c113a2 0x241a1ddc9290166 0xb543268685097e)) (q (w 0x2a7e059832b065a 0x2bf45578c510775 0x42643c5878f154e 0x2d2c4ad8a811326) (w 0x90407883d51346 0xa9c4b8838111be 0x1b542b089290fd6 0x68c48343bba136))) (q (q (w 0x1c4c3be88bd0c9a 0x51456089930166 0x37c425f84df09b6 0x24a44e1856916fa) (w 0xeec429895b1396 0x237c12080f12136 0x1fac15389710702 0x15bc07890470ac2)) (q (w 0xeee0b48df08703 0x15be3df8c750815 0x2470a85711631 0x24a60048df490a7) (w 0x2a0635980d51c1d 0x49a552c2eb0841 0x1d429441278dee 0x2e0e09f82069697)))))) (q (q (q (q (q (w 0x179a5ccc56d0dd5 0x1d456d4bd189aa 0x380411585ed0ad6 0x1b2a5edc16f03a2) (w 0x380a31ec63d0c7e 0x76c2f64c1d82d2 0x12b424b4c1f89aa 0x29341ac8ab0987f)) (q (w 0x2f465e88bcc9563 0x3c6c1d581d315a1 0x19ae335832895a3 0x1cfa621c16d1911) (w 0x30020d3c1a70352 0x5643e041a982ce 0x2d065a083b082b3 0x1212254c4a90b49))) (q (q (w 0x45c09f4c019376 0xcc01785ac822f 0x31ce0da85d498c3 0x125a63aca01100e) (w 0x5bc53585ad18c2 0x32ee16e8ff89913 0x30544468ff711a1 0x143e2878984982b)) (q (w 0x339649e870913a1 0x514677c80b0add 0x221411788c89a4b 0x8e443c4d45914e) (w 0x2c9c1298d5c9aa7 0x267c83d88da9ab3 0x404c0a589f49abf 0x360e31d8f4693eb)))) (q (q (q (w 0x369e43482dd21dd 0x420433a8bcf0ba5 0x20143dc84c505ba 0x3a4c3124bcf90aa) (w 0x21aa6dac5370152 0x1986330888d049e 0x297a6e4c8071dc1 0x20344058793029a)) (q (w 0x9fa6e8c1b518e6 0x31926ecc0bf075a 0x213a550c5371542 0x3494770484f89fe) (w 0x6d44d58aeb0252 0x3b8440390989a4b 0x13fc2828c56900f 0x13e483f884e9bc3))) (q (q (w 0x2408d91089bcb 0x7d463082289beb 0x15b41d84e03892e 0x222411d8b749c57) (w 0x21ba71ac985119a 0x39e611682671542 0x39e46e18ef71ce1 0x3764d480dd0aba)) (q (w 0x39c64e2870f1279 0x5bc6448e030b59 0xd944374e038c32 0x1d4c1eb86e69cf3) (w 0x3b84418880d0c56 0x15721ebc1b5098a 0x28b44e348318166 0x90461a8c4a945b))))) (q (q (q (q (w 0x354a73ec4c5186b 0xbcc3424d538466 0x35645148a769d1f 0x2362749c22d0cc2) (w 0x3d7453b4ca39946 0x29ac0fa82289d63 0x14d44cf4eb582de 0x2e6c7ff4f479306)) (q (w 0x3d564378f7314ca 0x23426afcd5f1399 0x312a7bec9952132 0x10325f4c24117d2) (w 0x9141ff82dd16a2 0x22ac444898d0852 0x2d464af8993085e 0x6a42d4816f1bf9))) (q (q (w 0x1b4c5c787329897 0x10a438388bc971f 0x100c2b78f819606 0x411c2ae4f9793de) (w 0x23625a8cb511f3b 0x3ee67f88ee12132 0x1c1c4d18ee113a1 0x2bf45b78aaf0002)) (q (w 0x7bc3c5878f154e 0x411c014855d0166 0x64f7809907aa 0x202c7e6c1451f2d) (w 0x3f762ea8c751fa7 0x4a2583cb071389 0x29727e9cee11fa6 0xb246724fe38926)))) (q (q (q (w 0xb264028c5f05b6 0x2bac574824d05b5 0x7941ef85ac95d3 0xf7e4f78c8902de) (w 0x18bc662860f08f2 0x31f2644c4030352 0x3ad426285ad013e 0x17cc4f78b0702de)) (q (w 0xf061e089a298fb 0x312c2ad8cc318fa 0x312e2018c890c5e 0xb6c672882b15d5) (w 0x10a42b74a499492 0x31f6214891a95d7 0x22bc48c82dd0356 0x3ecc7c749199356))) (q (q (w 0x229c415896c9913 0x41544554ce592d6 0x37427c7c9851306 0x58c2ae85a90ab6) (w 0x10a45a88ab5208e 0x257c45588cd0a1e 0x258c48c8f9c8a1f 0xf04287800104ba)) (q (w 0x662586d50be6 0x22bc46884291a49 0x217c449450f92c6 0x201477088b713a2) (w 0x116242fcb751026 0x22e44ea84290e2e 0x20143e888131daa 0x156c2ea8beb101a))))))) (q (q (q (q (q (q (w 0x339442f81630b52 0x143e7f88a490a1e 0x258c457823311a1 0x143c661471784ba) (w 0x15bc62f450f8e2e 0x3b546718a91028a 0x267c21480290a6a 0x25844568995119e)) (q (w 0x438b850f1306 0x1baa000cc4b0be6 0x143e2d48dfd0236 0x26458381b5100d) (w 0x330c2f990470aba 0x7e41c048079896 0x16b402784930326 0x27bc40b8163195e))) (q (q (w 0x8b45338a0718e2 0xf040008c4b100e 0x7e66398ca28003 0x1c1c4d489e1138d) (w 0x16b43f9848713c6 0x4a477081451012 0x26458381b5098a 0x281a403c5f31986)) (q (w 0x217e04c8dbd0482 0xf040008c4b100e 0x21ec0b1856e8003 0x10a47708cd31016) (w 0x232446f88d91592 0x330a403cff11136 0x2646de8b071fa6 0x278e30c85f31fe2)))) (q (q (q (w 0x156c40f8e8d0b55 0x29260da8beb0c46 0x37ac007800b1c1d 0x3f9c4f3873b0c7a) (w 0x426452f855d013e 0x203429685350f26 0x4a47708c35028a 0x331c51481b5098a)) (q (w 0x27bc04c8dbd160e 0x17cc6618a070c5e 0x64a094c0010c32 0x36f25a8c13702ae) (w 0x4a2625c0990482 0xf04000861910be 0x16b40a28c748003 0x100c7c041298ab6))) (q (q (w 0x1a543548cbe98bf 0x328e23c8d5498eb 0x100c1efc1a907bd 0x3f7404c4ce59946) (w 0x33941e08ff11b7a 0x17cc6518c290ab6 0x19041d886e699cb 0x380c657829d0c76)) (q (w 0x219c63080f09a4b 0x182c0b78eb514de 0x3494433c9ef08fa 0x281c00084030352) (w 0x3d244e14d5599ca 0x338465e81289387 0x33da094c6950d52 0x4a44d14cf782e2))))) (q (q (q (q (w 0x32bc67b80f10ac2 0x35544f780991386 0x281c00085f319ca 0x108c1c9905a8253) (w 0x14b469581270c4a 0x1a546f08c570c1e 0x3e5a672cca30be6 0x224476a81631522)) (q (w 0x27bc3838cd3138e 0x2a447e64d5598be 0x275429a8ed519c6 0x2640148ce51aaa) (w 0x17cc7418dbd1986 0xbbc2ae4ce58c32 0x12fc5578685153e 0x28045e389f90f1e))) (q (q (w 0x27bc0a281631f5a 0x108c6774a9f836a 0x16ac2ad8ce918e6 0x316c1a78a49153e) (w 0x27bc34a8c75197a 0x2b9c5244a9f836a 0x5142d1816319c6 0x1be47d045a3836a)) (q (w 0x316c342873305ca 0x1ba41d18fa09493 0x292434e87290dca 0x15742ad8fe71493) (w 0x15bc84c8c730846 0x2a4425f8793100a 0x3b5461a881f1026 0x2a7c2d189e70a6a)))) (q (q (q (w 0x27bc6de8099036a 0x121430c85f31986 0x183439d8d830c16 0x4503812919ca) (w 0x328c1ef41298782 0x281c201812904ba 0x205c0d48d2484bb 0x9742018867195e)) (q (w 0x312c0008129140e 0x217a000c129140e 0x609480010c32 0x258c4d68f79192d) (w 0x19847c589628253 0x26141eb88d08353 0x212ec9ab132a 0xb7420740019596))) (q (q (w 0x20343c9875300aa 0x1562018ff10baa 0x18bc7448e2b0dc9 0xa9c00043df8e7a) (w 0x409460a460b93de 0x18bc4764817845a 0x1cec1ba884f0c1e 0x1cb46958b8a90cf)) (q (w 0x972476cca30e52 0x219c2ae88ed0096 0x3a0c30c873b0be6 0x237c31488d084bb) (w 0x1e445488c230d12 0x12c4ca46298806 0x157431487bf16c6 0x8b41f58e4b028a)))))) (q (q (q (q (q (w 0x3a5454c8a370596 0xe1421190390726 0x14b47688d2b024e 0x1a5462b860f18b6) (w 0x1cec2f9825d1bc2 0x9766518e830c32 0x13c47f3870307cd 0xe8c72f462982c6)) (q (w 0x2401c8ea70696 0x27c2ad85ab092e 0x1e4c40281ef0baa 0x2642d1881f1026) (w 0x281c6eb8b751986 0x3a0c39d85f30c52 0x44f7825d1946 0x97630586191fe2))) (q (q (w 0x15742d1c035140d 0x44f7845504ba 0x398a12ec3c10c16 0xdd47a08f531dfe) (w 0x168a344c44d184e 0x27bc344855d08aa 0x182c000825d0e76 0x39446558ca68b47)) (q (w 0x131474b81b9036e 0x22fc46c8a7b0e0e 0x14d40fc846f11be 0x6d47708b06836f) (w 0x99c81241b7836e 0x6d438380dc8373 0x7e64d8898511a2 0x2a847f646898be6)))) (q (q (q (w 0x330c04c81b501ba 0x17cc40b81b90d12 0x7e206ec44d17ae 0x17cc06e855d006a) (w 0x27bc12e861908aa 0x123a0fcc60b0002 0x5243a187e30e0e 0x84428a81b1035a)) (q (w 0x2bdc43480a718ca 0x207c40981b90f26 0x187c11d84990aba 0x222c657804b0a6a) (w 0x26544cf88cf1482 0x23cc4cc89831346 0x2f5c2d181f912ea 0x18644f7825d089a))) (q (q (w 0x2b2c00085f30c16 0x6e648c89628003 0x204a0fccd0712bd 0x2ba455a86230592) (w 0x3a2c1168db884bb 0x330c51484c50ab6 0x1cf475b8b071ade 0x7bc030810a8593)) (q (w 0x3ee453d85d711de 0x204c2378793100a 0x3fc43118beb103e 0xf540b182c90e2e) (w 0x1b542f981b904ba 0x161465185cd0b62 0x100c00090470aba 0xb266518de08373))))) (q (q (q (q (w 0x183c16481b90781 0x42c284031566 0x156c7498db88373 0x330c5b28a13098a) (w 0x3adc58389c31b7a 0x17cc0b78eb50e7a 0x2fa2164c60d0b62 0x23340858a5f00c2)) (q (w 0x1b544b988ef12be 0x186311881f0f26 0x1e4c03090990131 0x284c6388623103e) (w 0x157430685b10be6 0x411c4f782c907aa 0x26dc1eb88d480c3 0xb2403086411312))) (q (q (w 0x281c823855d13de 0x1860dc80010be6 0xb263548d83174d 0x183416480610781) (w 0x15ba030c0010372 0x10a40dcc6231522 0x257c21788ab03f2 0x2c1c6528d6e87af)) (q (w 0x3a1430f8813100a 0x168e0b185b117de 0x3b8405689010215 0x11bc3c9880503de) (w 0x2fac403881f1026 0x168c38b8ff10c46 0xf5c1ea84030daa 0x42e2d8825d02c6)))) (q (q (q (w 0x29ac42c8a291d55 0x36d40ce81ab0c56 0x131477082dd0cea 0x27341ac8d9c8b47) (w 0x168a305c96b116e 0x188c409880510aa 0x246c529896c8b47 0x3dac04f819d17a6)) (q (w 0x58c2d1822d0452 0x188a2d1c2dd098a 0x168c38b8ff10f62 0xf5c085855d0c16) (w 0x17cc503825d02c6 0x328c2e680610b62 0x2122085c0010b0a 0x13c45c8868505ca))) (q (q (w 0x22f212ec6b11cee 0x2a5c22b86bf0e2a 0x2cb412e855d06b2 0x187c40f88190fa2) (w 0x330c62f80f10a6a 0x281c4f78dbd13ce 0x1842d885f30216 0x14142408ca30b9a)) (q (w 0x42c2860f09f2 0xfac157801c8217 0x11641fa893302c6 0xd6440f855d0fa2) (w 0x93421486930c46 0x25844ca88ad133e 0x328c2e6810b1346 0x42c285b10be6)))))))) (q (q (q (q (q (q (q (w 0x1014569410b80c2 0x19845f5861f155a 0x3aac2ad8d8b1d0a 0x5bc75a8b81013e) (w 0x270c509425d8be6 0x974779855c87af 0x156c4028c730132 0x5c430f8b811026)) (q (w 0x330c59080f10a6a 0x12ac4f78dbd13ce 0x17cc2e6847d0972 0x281c1eb85850b62) (w 0x42c30680610002 0x339450340618782 0x18430c871713c6 0x1ca4650410b8782))) (q (q (w 0x97658a89e90d96 0x97466181b71abd 0x2bdc25b84990e76 0x31c43118813100a) (w 0x18345098a070b62 0x164c58a810b195e 0x17cc00080610c32 0x3f9c2118a48836f)) (q (w 0x426425f856f0aba 0x2644f78be9036a 0x1e4c0db8dbd1986 0x31c4311881f1522) (w 0x1cec2d885f3140e 0x183450985990c32 0x1842c98b150216 0x27ba030c3c10002)))) (q (q (q (w 0x18a44f7410b854e 0x1734240810b0036 0x42c28ca30c1e 0x3742ae41b780c2) (w 0x42c30c89ef006a 0x18422a8a07036e 0x18bc57840618782 0x1d4c205839301bb)) (q (w 0x22bc0d58ee1101a 0x152085c9851356 0x29b438b826d01fe 0x411c2ae83eb021a) (w 0x114c1d8865f062e 0x156c2cb856d171e 0x2bc43728393078e 0x171c20185f30c5e))) (q (q (w 0x13fc3788e250b86 0x161430785070a0a 0x103202ac00100c2 0x204c3a98bcf085e) (w 0x13d20dbc2dd103e 0x188c30f81f90a6a 0x2d8c5f085d483f3 0x201440f87531fe2)) (q (w 0x1dcc7c7425d9026 0x1b942ad8d770ba6 0x7e440988050c5e 0x42c2e385b100aa) (w 0x1bc42c28e250846 0x1562f9800100c2 0x1541ebc5931941 0x15600080610de2))))) (q (q (q (q (w 0x263464d81b70c45 0x10be0d58e1687eb 0x6de40981b7116e 0x188c30f85351995) (w 0x3d7a0dbc1b707ea 0xf7c1fac62f1e3a 0xf5c37880272116 0x15401381b70aba)) (q (w 0x16c420185f30216 0x161471284230b8e 0x15600080610de2 0x1ab42ae810d2035) (w 0x100c546865f0e76 0x2ab41a7860f09fe 0xfcc4998f590f26 0x188c40f87d1196a))) (q (q (w 0x17cc2d888ad048e 0x16147128423132a 0x1842e3888b0de2 0xfd4085c9610002) (w 0x1f4465a83f31266 0x17cc4b08623103e 0x161471284230b62 0x222c45682470de2)) (q (w 0x18402a89950b8e 0xfac499410d8002 0x266c317870f1e3a 0x112c4088f590596) (w 0x15408680272116 0x1bc400085851c4a 0x2c8c657405580c2 0x403085c300aa)))) (q (q (q (w 0x1ba478887be80ab 0x2be416a83c7081a 0x1aa432f86851662 0x6ac21186f114fe) (w 0x122432a84a6821b 0x355c0bd87df0a66 0x4344d6845b08b2 0x1e040f8812f0262)) (q (w 0x6ac1228e170f92 0x223445789a912c6 0x26944bb88f7130a 0x108c2e386f10b62) (w 0x1ba42c98c50821b 0x1a045988fa1078e 0x1bc453f86a90cbe 0xd641298aac8263))) (q (q (w 0x21e445388b902f7 0x1864787855d085e 0x4c40fc881304ba 0x171c37885b1021a) (w 0xf4040410d8846 0x21ac7bc80a901d2 0x11a41168261156e 0x261447b8977134a)) (q (w 0x2f84639403d935a 0x1e2c5538afd16c6 0xf4468822f1efa 0x1d940d589850aba) (w 0xf6457842f0f02 0xb5404f814b0425 0x1a1478c88d1126a 0x3c3c35886191c96)))))) (q (q (q (q (q (w 0x3d6469d8f5b007a 0x22bc57c81ab056a 0x1bc46a18027111a 0x12c38788a2807b) (w 0x1d82040c42f116a 0x188c11684ed1812 0x188a040c0811026 0x3c3c30c8dd704ba)) (q (w 0x111c01e80810aba 0x1bc42d8810d1a86 0x114a01ec4230b8e 0x2cc47ad8933212e) (w 0x157465a86b107e6 0x267c40f83590fa2 0x258408581f9155a 0x91c21185b10806))) (q (q (w 0x26542e3888b115a 0x13fc28284f9007a 0x1614712860f09d2 0x1842f980550de2) (w 0x69c0f840818002 0x1e54667812f0916 0x277441b88390fd2 0x19445fd88150612)) (q (w 0x3d643c38af7165a 0xad440f88131032 0x267c40885351daa 0x2040138d43088e) (w 0x222c456899b048e 0x265c4798983132a 0x13e4211803d12ea 0x389427484ff0a0a)))) (q (q (q (w 0x1bc42c285f30c1e 0x19a400080610b8e 0x5ec4b3403d80aa 0x1ac4211844d0aba) (w 0x360c4478ac71802 0x183465782c9134e 0x171c2e18055007a 0x42d8858500c2)) (q (w 0x91444d40018be6 0xf66a28d5310f6 0x2b6a02acc6d0da5 0x3152030c16f15a2) (w 0x372410740818a6e 0x1dc0e2827e8217 0x2cea086ca4b1a5a 0x4c60e0812f8c32))) (q (q (w 0x4a20bdc5351399 0x319a094c963157e 0x24c4444825319a2 0x69e4c2895f131e) (w 0x145c28a84c502f5 0x6de2ba800e82f7 0x3a8a040c23f0101 0x29a421041f18382)) (q (w 0xb26175827e845f 0xc2628284f915c1 0xf7e2bf85851851 0xfd62bf858b2051) (w 0x254a217c6a91bc9 0x422bc92b0e1e 0x229c828896a8903 0x29c1b28b0a8917))))) (q (q (q (q (w 0x13c63bc87ca894f 0x13d64d8824111bd 0x14ce49a82411189 0x1a020f8c61903e1) (w 0x331430784f90a0a 0x89477c822a8b17 0x21ac11888d08b47 0x265445789ab135a)) (q (w 0x411424589608463 0x27c0f18aa1220a 0x3d647ad8651068a 0x7e476b8819165a) (w 0x34ec38b82311d0a 0x2f947ac41e381ca 0x168c1368d3b03c6 0x141c2d885c70b2e))) (q (q (w 0x183c391841109fe 0x33143728e251c4e 0x411c39e862f1d12 0x27bc37884810be6) (w 0x212432f8f5883c7 0x110448a862f15e2 0x2c8c7e78e25087a 0x78c4f786f10902)) (q (w 0x7e67d08dec83c7 0x78c37883d70e45 0x198409441e393de 0x20544b6412992c6) (w 0x362c09484ed155a 0x8ba094c5b1034e 0x2ee405b8217017a 0x1944168812901fe)))) (q (q (q (w 0x3d6428384ff0be6 0x314439e8d3b0cfe 0x183c2118f0f0aba 0x11047d087230b8e) (w 0x328c1ef8e25087a 0x1bc40f185df0902 0x197c36541a793de 0x2f9409442178d52)) (q (w 0x85c69d8f590ca2 0x1c8c2e381a704da 0x110427f85071f42 0x183c211872f087a) (w 0x157465183df1c4a 0x1bc424085f31e1e 0x4a64f781e30bbe 0x1c8c0d3c5931509))) (q (q (w 0x1cbc27c86850822 0x1cec3788e250c1e 0x12040f18129189e 0x1c8a094c9ef0de2) (w 0xacc563850519fe 0x1bc424081290872 0x110c152412993de 0x4a624089ef0252)) (q (w 0x291a0f1c00114a9 0x34b452580771f8e 0x3adc5148baf0e5a 0x3e5471a42178e7a) (w 0x257c4c9898f1112 0x34b403b8a4a845f 0x3a9c3968a47054b 0xeac31786b5175e))))))) (q (q (q (q (q (q (w 0x4a40f182170e7a 0x15b40aa8e00842f 0x4a410b80091642 0x34b415281de842f) (w 0x18bc5148baf0e5a 0x4a40f182170c32 0x110c7e3810c83bf 0x4a40f181df042f)) (q (w 0x8344f9901083bf 0x257c466898f07af 0x141e0b783268903 0x2cc2d1c4231511) (w 0x26b446882a506b2 0x5c40788a4712c6 0x2c841178327028a 0x1c5c7cc85070aba))) (q (q (w 0x17cc30783090a0e 0x77c62883f50756 0x78c10b812903c6 0x3eb4193422f8252) (w 0x141427c868505e2 0x4a41fa858b0c1e 0x8bc10b83098e76 0x85e09481df03c6)) (q (w 0xa5a117c62f1451 0x356c176873d18a2 0x5c464642978756 0x3b6c14b8309021a) (w 0x85c0f1843903be 0x424c6dc410d8252 0x93431786e50ab6 0x251437885f3114a)))) (q (q (q (w 0x25244a58955098a 0x77e000810d129a 0x77c3068cff1595 0x77e0008951021a) (w 0x255c39183592151 0xf7c712842318a2 0x22944a68ca3049a 0x44a286f10be6)) (q (w 0x4340ef8f0f0aba 0x2edc68e8e6083c7 0x18341ed8caf19fe 0x114a10bc9510de2) (w 0x164c7128b311856 0x328c3918585151e 0x77c10b81e30e76 0x1bc4094800112a2))) (q (q (w 0x165c1f341df821a 0xeac8148acb03c7 0x29d431742178de2 0x3d7c1b68f1d1f5a) (w 0x111c225855d1cc2 0x25342828eb90096 0x77c013872319fe 0x434378821712a2)) (q (w 0x275a000c0010252 0x250a086c7090e1a 0x43608689410e0a 0x39a2094c419036d) (w 0x2f644d741df8e76 0x1b3a10bc9a11322 0x1ab47df83770f7a 0x189476a852d13a6))))) (q (q (q (q (w 0x15744d784c50bf2 0x319404f80b310ea 0x1e4c5b388131baa 0x85c4068809100a) (w 0x26444d081a50466 0xa5e1a4855c842f 0x35e2184c7a51a65 0x41fc36743db8746)) (q (w 0x1bcc39143df8d32 0x255482888a487eb 0x3fca20cc94b1292 0x8422c2c20d1402) (w 0xc3431a458b814e 0x842305c6bf0d7a 0x34244d0461f814a 0x18ae01789288c53))) (q (q (w 0x18a233fc2a11635 0x1e4c2c546298bf2 0x1a4e5d485148d13 0x1a6605383651511) (w 0x1bce2da85b90fbd 0x2a72381c7d12025 0x1c8a38ac4c505ba 0x140469547659dfa)) (q (w 0x26fc25984850a03 0x1e0605d85288ee7 0x2bdc349c6930421 0x33fc3b4478793e2) (w 0x1e561d08fd48ed3 0x2504025835912dd 0x1c9a3d8c9af09ca 0x30744d047bd8976)))) (q (q (q (w 0x2fc72487dd098a 0x13944a0809f0172 0x38023f4c991135e 0x20460b48807986e) (w 0x205e1a282eb1c59 0x23407c8a6d00ae 0x13944a088110fba 0x20de0b88a429023)) (q (w 0x33fc2e187e91022 0x25044df85b10b8e 0x118a3f4c22d09ca 0x31ec037806b1db2) (w 0x32e40b7816301f2 0x12b471985810976 0x1c9c3918f010cca 0x205a408c4e51282))) (q (q (w 0x13944a088110552 0x3e4048826c9023 0x5a461b85a8902f 0x250441b88110fba) (w 0x48c1f6485989ca 0xd0c3ee81690b52 0x1fa442c8c610172 0x1ac435990af139e)) (q (w 0xd0e27289410d5a 0x1fa6106910b0f1d 0x20f431284f30d79 0x54242cc53b1026) (w 0xcb410780230212 0x432c33248678422 0x12142c085830e4a 0x2cc43a89910922)))))) (q (q (q (q (q (w 0x27c450a8867014a 0x1dc423b84e910b2 0x16a42d687ff1006 0x5d40b1801b0b7a) (w 0x16c44bf89bd137e 0x12c4b782410646 0x26bc46e84e51282 0x353a2c1c7110d6e)) (q (w 0x185c24a849103e6 0x185c0b88d7e90cf 0xfac51187269117 0x22b613680f4911f) (w 0x1244272888f1281 0x2cc4c886170b5a 0x3d444d048b791ba 0x21d44df8a01117f))) (q (q (w 0x2cc4c88617014a 0x9040a2820d033a 0x13944a0804b12de 0x192c33848d5935e) (w 0xca44e7868d1392 0x4042476c2d505e2 0x25bc42287d117ea 0x26bc27289410096)) (q (w 0x1a3462c89ce91df 0x14ec47688ef0d7a 0x3cf2476c617135e 0x136c6028d4f0b42) (w 0x3ed40d788bb1342 0x23b456287df0e7e 0x1f740ce88d512b2 0x22dc0a28169041a)))) (q (q (q (w 0x26fc4f88a1510aa 0x904484897f137a 0x1adc4d7804b12de 0x21d405580af013e) (w 0x26444458617014a 0x13944a088dd0166 0xc341c786ba916f 0x1f5c1fb83fb0516)) (q (w 0x20f442c8a4d2022 0x24244bf89bd0f92 0x13944a0804b12de 0x14ec59748d5935e) (w 0x209456287cd057a 0x5e4031873f08ba 0x83c19581470292 0x285445b8211065a))) (q (q (w 0x160c44b88d513e2 0x24244bf89bd0e22 0x12c4b782410b62 0x26bc46e84e51282) (w 0x42b423b42bda136 0x16a432e88030b02 0x6c54185bd0e46 0x1c442d8817502c6)) (q (w 0x1c8c32e8d3c82eb 0x2cc28a45838e4e 0x13941f58940904b 0x1bf417d8e5891ab) (w 0xfdc1fd87230e9a 0xbee48489bd08ba 0x23b62d68a7107d5 0x274c84d85b11a22))))) (q (q (q (q (w 0x13944a08323057a 0x121437f8e5891df 0x149c63d84d106fa 0x2cc4c886ab0a9e) (w 0x23ce46e89bf013e 0x2ec72c837d18f5 0x121478086ff0a9e 0xbec3ef84e90b06)) (q (w 0x23cc10889f10f92 0x9044bf89bd137e 0x26bc46e804b12de 0x225c27289411a22) (w 0x1bfe393865d0e46 0x1f2407482fb214d 0x5fc3c789f10ece 0x21d40528e910422))) (q (q (w 0x1f743938c6d0dfe 0x23bc0a2817102d2 0x2374025896f0482 0x225c2d88d11135e) (w 0xaf44e9909b02ea 0x25fc27289410646 0x3f0237fc9bf137a 0x22ec4ac819d05aa)) (q (w 0x3754530820f0656 0x9044df89f1142a 0x13944a0804b12de 0x17dc31248ef935e) (w 0xbec3ef88f78a5e 0x2cc47787c91026 0x185c30889911342 0x34440ba88970dfe)))) (q (q (q (w 0x90415e89d32136 0x26fc191804b12de 0x13944a0897f137a 0x5d646e85b1135e) (w 0x1f7c40182fb0b79 0x16c44bf89bd08ee 0x13a46a042bd8e22 0x1c8c32e82bd05f7)) (q (w 0xaf62d889bf0e4e 0x2b144018d990e7d 0x268447b81b308ee 0x411c30b86111322) (w 0x2a44108820f0212 0xaf43e487cf13e2 0x24244bf89bd0482 0x5d42ae88dd135e))) (q (q (w 0x3e6413542bd8e22 0xaf4013896e8dff 0x199439342bda136 0x1acc06385290922) (w 0x14b429a89910c2e 0x1af2063c9af13a6 0xfec59688591e76 0x2a243c789f107ee)) (q (w 0x23be12082111616 0x23bc0bc838f192d 0x16c4484897f137a 0x274c84d89af0482) (w 0x21d21c7c8dd057a 0x26bc1c78543018e 0xaf44e9909b0b62 0x1c92063c1750aba))))))))) (q (q (q (q (q (q (q (q (w 0x124433284850b02 0x264430b85a90b5a 0x4240a880250a2a 0x27c457b8211041e) (w 0x11dc274853b10b2 0x58c3ff88030ee2 0x90406388970b7a 0x25044bf89bd137e)) (q (w 0x23742d889af09ca 0xaf484d871113a6 0xe3e7848e58818f 0x15747cc84778796) (w 0x13944a089af0096 0x157423b83e68b7b 0x13944a089af0096 0x1dc630b8aec88ef))) (q (q (w 0x2cb435f85351322 0x11dc0a282110f1e 0x15742de88970476 0x194439189af0096) (w 0x13944a0896f0e4e 0x2644344881e8b7b 0xce419b8b2b14b2 0x118c1f283731cae)) (q (w 0x12c2ae83cf0796 0x1adc272894112de 0x171c44b89af0476 0x166446e838f0b62) (w 0x11dc0a2816f0b36 0x15742e186650e42 0x25bc35b89af0096 0x39621c7c4e51282)))) (q (q (q (w 0x15747848edf1c5a 0x26bc27289410096 0x12c2ae81691cba 0x1a262728941135e) (w 0x15741f582a908ed 0x13944a089af0096 0x1a26391868908ef 0x29c4c886170a51)) (q (w 0x395c19c83370b7a 0x118c3b984ad069e 0x1d941e78bed1446 0x5bc46e8689052a) (w 0x26bc025855d08ee 0x25bc39387230d6e 0x9aa1e7c4e51282 0x5c46fb8411173e))) (q (q (w 0xf940c5843702de 0x11a47168fab07d6 0xf3c1c782a906da 0x25044b7804b0aba) (w 0xe3e84d89af09ca 0x274a1e7c6191185 0xe3e4b7838f1f4a 0x35458b816f079d)) (q (w 0x16fc28d86a2879f 0x11de75985a90b5e 0x3b2c23d85bf1be9 0x30dc23b861701b2) (w 0x411a06cc3e7001a 0xf9c06c83b503be 0xf3c1548e59055e 0x13944a086ad0692))))) (q (q (q (q (w 0x22ec7b8820081b3 0x16c42f986290e46 0x403413886270c4a 0x207406680691026) (w 0x84413e8c8513e2 0x3640a2816302d2 0x26bc1e788dd0482 0x27c157838f08aa)) (q (w 0x13944a086ad0692 0x13ac1ae82bc81b3 0x189c31284890b6a 0x1fcc4098f130a2a) (w 0x84444b878f13e2 0x25fc4de814502c6 0x26bc27289411212 0x77e46e89c9071e))) (q (q (w 0x9c40d181ff1175 0x1c8c2d885c71042 0x3e8c1e583c912b2 0x26440ef83e7078e) (w 0x237443a8a67201a 0x39ec40e80cd00d2 0x26bc4df827d190a 0xabc154838f08aa)) (q (w 0x25043568349013e 0x3641db829909ca 0x13944a080d90f2a 0x18a40d181b880d3) (w 0x213c10388bb1612 0xf2439185b119fe 0x26fc1f083c70796 0x9044ac84e51282)))) (q (q (q (w 0x2f7206cc9af071e 0x26840da869f1a32 0x16642cb884f0bd2 0x256435689bf19fe) (w 0x5144d7838f0482 0x16c449041b99242 0x237406c83e70372 0x1b403b807b14d6)) (q (w 0x1ab43ca827d05d6 0xcf42728941055e 0x185c2d440d980d2 0x27a439c41b99bea) (w 0x5a47ea8c370372 0x32fc36786cd04fa 0x3964799831105c6 0xaa4157806901b2))) (q (q (w 0x1ab42728941137e 0x3660b487dc80d3 0xd2c78583eb1eae 0x13944a086ad00d2) (w 0x3a40bf862680d3 0xd9425387671026 0x40344c8878f13e2 0x2e4066821110ea)) (q (w 0x5fe1c789af013e 0xe3c1b280a7018d 0x192460740c791ba 0x355c52b42bd9992) (w 0x204c31282bd0de6 0x1e3c4f88b6f0fe6 0xaf629a85b50f16 0x20f4288864517f5)))))) (q (q (q (q (q (w 0x19cc41988551536 0x36543ef868d0986 0xaf4108820d0162 0xaf62da85b90a6a) (w 0x264430b8b771a05 0x24244bf89bd057a 0x274c4e4838f135e 0xaf61db807b05aa)) (q (w 0x2f740da8df91341 0x185c40089eb0a5a 0xaf403d8077137e 0xbbc4e782e31cb2) (w 0xaa41a482eb12b2 0x1f744e9817f1e16 0x1154638817102d2 0x58c44b89af071e))) (q (q (w 0x1a40a2816f11ba 0x42521a5c4e51282 0x1ecc1ce84090846 0x1d4c10880b1000a) (w 0x2f7440f81ad0f26 0xd2c4c88535142e 0x273c72c83b7057a 0xbac17782e312b2)) (q (w 0x3c2c154834905aa 0x5fc02c890912fe 0x31c40b881690fba 0x225c4d7838f08aa) (w 0x25040b788dd02c6 0x1a44e9814509ca 0x37e427b8554857b 0x22425a83430966)))) (q (q (q (w 0x6d471688bb1342 0x5fc4df84030346 0x225c0b881690fba 0x21d45ee819d0e76) (w 0x285c40f87930b16 0x264403489d30a6a 0x51446e82bd0d66 0xe3c22a816318e2)) (q (w 0x26bc272894102de 0xd0e6f9834485c7 0x674171895905d6 0x5a43ee817f17ba) (w 0xe3c22a8c7102e2 0x5bc46e8163112e 0x14d40a284e51282 0x26bc15e86b31322))) (q (q (w 0xd0a171c06913a6 0x20421a1c2eb03b6 0x31c33288750966 0x160465c83431c5a) (w 0x1c9c3918f010b42 0xb8c2d885b90b6a 0xaf439d86b31322 0x225c63887dd02fe)) (q (w 0x58c0b8816911ba 0x11544d7814502de 0x274c2728941071e 0xf2c76740c780d2) (w 0x1a415ec3b502ff 0x250406383e707d6 0x101a171c00d09ca 0xd2439d82d703b6))))) (q (q (q (q (w 0x26fc17186ef05d6 0x31c1f582af0552 0xb8e00684e51282 0x13944a089bf080d) (w 0x341718071057a 0xfac15483e700d2 0xaf62728941018e 0x9f461b8e2f1ad9)) (q (w 0x31c1f582af057a 0x3942171c4e51282 0x1314530834b960a 0x184447d89a1139e) (w 0xcf417189911186 0x18c41c789af013e 0xf9c1d0806913a6 0xaf413e870112b2))) (q (q (w 0x250406383eb055e 0x17cc73e42e389ca 0x14d430887371342 0xe3c4d789911186) (w 0x2564272894113a6 0x14b47c88874867b 0xd764d78627175a 0x6d45848ead1341)) (q (w 0x207c3a9840f0812 0x171c2e18bd506ba 0x185c2d485af0b62 0xb9418989cf067a) (w 0xd245b482d51e66 0x25647178e5905c6 0x30dc08f83a1022a 0x90415e827d0e02)))) (q (q (q (w 0x274c1c789af137e 0xfac15782a900d2 0x250406383e70726 0x2e24571406989ca) (w 0xaf63598e4d01aa 0x1f7416b81d10191 0x186415e8e01186e 0xfac157806911ba)) (q (w 0x1a62728941018e 0x2f9c45d852d20b9 0x1f744d082d7037e 0x18644ac8b9703a2) (w 0xce419b8f1b14d6 0xe3c4d783eb055e 0x5bc1a784e51282 0x31e03484e51282))) (q (q (w 0x18e41e5859b0e45 0xd34175807b076a 0x33400686b307ca 0x3bc1c842bd8c2e) (w 0x3be03e85270632 0x13445c38cff1ac9 0x11544df80ef03e6 0x3400386b3071e)) (q (w 0x25041548617019a 0x3be034833109ca 0x7cc2688b870ed1 0x1c2728941137e) (w 0x166c39341f3801a 0x7cc29386391c1a 0x334359836b1cb2 0xaf419882a90c2e))))))) (q (q (q (q (q (q (w 0xb8e03484e51282 0x18e4296859b0fd1 0x3bc0ce807917ce 0x185c15e82e313a6) (w 0xd3c2728941019a 0x31c46e824100d2 0x1acc0a289af071e 0x3660b880d881df)) (q (w 0x3be272894101de 0xaf627280d91281 0x1d74171c1051515 0xc3432a828b0e92) (w 0x1afc1df83fb0162 0x1174108858b0d7a 0x1e4c3bd8b2d08b6 0x285c40f88190fa2))) (q (q (w 0xc4e29a824117ba 0x22410383d10e45 0x108c0f5819d1176 0x1e4c72c845b041a) (w 0x21142f983690fa2 0x29c35f881510ea 0x1c9c4778651059e 0xc4c2d885b50b72)) (q (w 0x24244bf89bd0a6a 0x23741208069069e 0x1644c889af071e 0x3bc15e8163112e) (w 0x13944a080c7028a 0xedc0ef42bd9392 0x21d48068e59014e 0x274c1bb836b06e2)))) (q (q (q (w 0x1a40778991057a 0xe3c06388dd0482 0x32bc10440ef935e 0x26fc22d8b09011e) (w 0x7cc29341df871e 0x2a44313900d0c2e 0x33fc13881df0f9e 0x1b2439185b10b8e)) (q (w 0xf1c1e487dd0cba 0x3e8c3ca8f7b0796 0x26fc1bb836b1cb2 0x2374120834f08aa) (w 0xf9c4d7838f018e 0xcdc19c82af0552 0x2504077806907d6 0x5fc1f541df89ca))) (q (q (w 0x13944a080ef07ce 0x185c10b417f83be 0x72439e89cf1176 0xed42038b5703b6) (w 0xce41f389bf001a 0xfac154817f0c62 0x1a4272894101de 0x7ce1c780c711ba)) (q (w 0x171c0cb87bd195d 0x2c240ff820704e2 0x9f4380811f022a 0x150c666845b03e6) (w 0xda418b831910ea 0x77c4e9817f1cb2 0xfac1f382a9055e 0x31c46e824101de))))) (q (q (q (q (w 0x26bc4df8069069e 0x13944a0838f08aa 0x31e719866480d3 0x3072077c1470e95) (w 0x31c4585417f8c22 0x5140b7816311ba 0x11544d784e51282 0x1a484d4197871e)) (q (w 0x77e83c821080d3 0x29ac46e41f3814a 0xa54786841703e6 0x250443a838707ca) (w 0x249c1c7845509ca 0x85e1a782d500d2 0xaf6272816f1281 0x30c41cf8ed305e9))) (q (q (w 0x250472c83890c62 0x1a41c7845509ca 0x19343a842f5861e 0x2cc80c85350656) (w 0x1a449389af1322 0x69445d431391ba 0x3cc2cd87e90b1a 0x149c29589a10a5a)) (q (w 0x1ec18986171bf6 0x426c06c816300da 0x13944a089bf1392 0x23741a782d5028a) (w 0x274c20883a9082e 0xa541c18f0d07ca 0x13944a0821705ea 0x77a079c2bd028a)))) (q (q (q (w 0xaf446e80f3013e 0x5140348927069e 0x1cc06c40f385aa 0x264210bc4e51282) (w 0x3ba436642f58a2a 0x33fa189c65f1a22 0x19c43b289cf0d2e 0x25044df868b1e66)) (q (w 0xbd219bc2d509ca 0xcdc367852d0a9e 0x426c326864b0626 0x1ec443a89d31392) (w 0x2abc3f9832b06ae 0x1df43c5878f16de 0x249c1c789bf0422 0x3cc16a814500d2))) (q (q (w 0x22dc32a86be81e7 0x1ec454888131086 0x5d217ac069124e 0xbd617a86270b72) (w 0x274c24287b10ae6 0x14b42a785490b36 0x225c40089eb0a56 0x3640b1861700f6)) (q (w 0x25044df89c92136 0x29443a89af09ca 0x1a449380b31322 0x85c079831391ba) (w 0x13944a0816f11ba 0x1df404f831281e7 0x3cc15082bd11ba 0xb540a28069124e)))))) (q (q (q (q (q (w 0x23740ad889681e7 0x13944a0824104a6 0x250210bc38f135e 0x3e215ec4e502c6) (w 0x19c4296868b00aa 0x273c326864b104a 0x21d44e986a91392 0xcac1a783570f62)) (q (w 0x1e3c5b78aaf0fe6 0x2cc860877d0f16 0x5140348927071e 0x1b4039817105aa) (w 0x85c07982bd01b2 0x132202ac4e51282 0xc3414587d31b36 0x22fa189c6710cea))) (q (q (w 0xc3414583379b36 0xfec18986430d76 0x83422e845b077e 0x1e443e4883d10b2) (w 0x1e9c3d68a1516de 0x24244bf89bd137e 0x16439d838f135e 0xaf444b80d900ee)) (q (w 0x273c4e484e51282 0x2bc0f988750d5e 0x1aac4e987b103be 0xb5407980551322) (w 0x1a44938145042e 0x25646578dae8627 0x2e1c0d281b51176 0x26fc3458f511342)))) (q (q (q (w 0x32bc136433d8e76 0x108c29187371b8a 0x1f2435f845b0a5a 0x1e3c4f88b87165a) (w 0x1a2c19e820d1ea2 0xca43258647105a 0x1ec40f988750626 0x272484d89cf13a6)) (q (w 0x1544c886af0d56 0x1cc036807700f6 0x25044df820b01b2 0x249c1c7845509ca) (w 0x1cec16a814500d2 0x15615e821701e6 0x154079c16f11b9 0x250202ac4e51282))) (q (q (w 0xca2079c4e501e6 0x33fc17a42bd8572 0x1ec42b989c92136 0x15342a489d3090a) (w 0x26bc4df852d0a9e 0x58c44b820b042e 0x2cc4c884e51282 0xbd60798069124e)) (q (w 0x26bc2dc85b502e9 0x3ea2189c069124e 0x17c17f8405033e 0x117422d8329077e) (w 0x191c32b87d10f5e 0x189c5ee8d71103e 0x1d741719070867b 0x107c4ac42e3815e))))) (q (q (q (q (w 0xb8c145842706bb 0xefc1fd8423033a 0x1dec22e845b041a 0x25fc4de87d10f26) (w 0x1a4493838f1212 0x38c02a8217028a 0x25040b188970626 0xe1e079820b09ca)) (q (w 0xb64347909f0ce1 0x25fc4df833685b3 0xcde0ce86171212 0xe262bd81050fa9) (w 0xe7652684f10305 0xe241ce83f7217d 0x24244bf89bd066e 0x36402c8145071e))) (q (q (w 0x188c0598991015e 0x1ec41898387103e 0x58c44b8069124e 0x3cc10584e51282) (w 0x60219bc217135e 0x41c43eb803f025a 0xfdc1fd828b0eba 0x27c43bc87c908ba)) (q (w 0xb6419b820d0f1a 0x14ec1c38835108a 0x1ec4189833d0a7e 0x26bc484897f137a) (w 0x82c10b8145071e 0x2bc0b1889701c6 0x185c17a8f77139e 0x2644272894101b2)))) (q (q (q (w 0x3cc03489270166 0x166c479872281c7 0x38f42948b8700ae 0x38c4e986ab1626) (w 0xe3c22a89c92136 0x58c0b880d90416 0x185c04f84e51282 0x1a449380b31322)) (q (w 0x3682071c2f501e6 0x274a17ac1830786 0x264426a8a1d0b06 0x1c4c7a885ed0b2e) (w 0x268445d86110396 0x249c4df85f50bf6 0x13944a080d900d2 0x204c31185f32136))) (q (q (w 0x514071821113e2 0xcde10b89af01e6 0xa2c54482ff03bd 0xe1e1fb83fb1b42) (w 0xe1c0cb82f508b1 0x249c1c78909137a 0x25040b1889700d2 0x1f243c6877909ca)) (q (w 0x514071821113e2 0x35920cbc0f3042e 0x149c3c084d10b36 0x274c30b80bb0d56) (w 0x1264298853f1322 0x13bc19b81970fae 0x26fc31386230a5a 0x3644d7897f137a)))))))) (q (q (q (q (w 0x27c440984e51282 0x85c0a280e30422 0xbea0cbd09b01e6 0x1c9c39187d70cba) (w 0x25fc4de89bf070e 0x85c0a280e31212 0x26bc2da85b90b62 0xc4c3d889d3071e)) (q (w 0x25040b18897032e 0x249c079820b09ca 0x31ea17ad09b00d2 0x264405d852518da) (w 0x11544d7852d0a5e 0x2c4c4c842fb871e 0x13ac4d085130c22 0x26bc17d86250bee))) (q (q (w 0x1e3c3f9817101b2 0x38c10889f11026 0x274c1a78217028a 0x225c0cb83130f62) (w 0x82c272894102c6 0xbee034892701e6 0x3964350808b0641 0xbec379874d076e)) (q (w 0x344417a84590846 0x1ec41aa835113a6 0x65c2d88313069e 0x8444f887c92136) (w 0x3640b1889701c6 0x2504484897f137a 0x249c1c789af09ca 0x15410b814500d2)))) (w 0x2ac0f30416 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605495619790),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,14966702233),(14,5030631860026606348162644895866912),(15,411078048925814595148352666896638757109794),(19,16712081601),(20,981870484633411611),(26,1004403328727646255),(27,122060287918215),(30,864778000343957537),(32,24846642993039092099235815724867576661325478240270),(36,65289410570967669760229511),(37,106115153797167),(40,4888595568657767060404891605606545),(42,133051041587314),(47,3367548648892260790728930442054176270729756678),(48,8965959893569145815174),(51,869297544030838929),(52,16241778802),(64,3579082724901046706193),(65,1121529913046163639),(66,16616688727486171559200521059907477510),(67,12885844032),(76,16644292638),(77,8412584595156056244392),(78,1094506666551378101),(81,100617462005907),(90,1058470171944280203),(99,1080992018573099158),(100,824254949747802251),(108,1089971725272170610),(110,136905507029170),(111,132505044336841),(114,13825917006),(119,1012654900665982928595003195398),(120,9150666046528579223649),(121,133051041333278),(129,62870046285209169762017416),(131,136905372188702),(133,264946977058585738679398121486),(134,16644980918),(135,127242468005662085500534803),(139,954879131560116373),(147,16309199026),(148,68915671624569631903293579),(151,87421711761561),(152,102815008792729),(154,8043645193034236928064),(156,64383048328715367900954771),(166,1059696320886729280101571313679),(167,1585388571379499040),(169,716156463526002742),(172,932333094467477639),(175,75264192429558412059443353),(186,599210735790257346260511359023),(189,827016490425324027076103684110),(190,212523165492200682788326650029407069528578917757329434),(191,986401580373926022),(211,1121529912845082802),(212,105563317993505),(219,8412557569709195894923),(220,7969939305727450595475),(232,986388934379659398),(238,8191178614880561479833),(239,14508844018487257410486286),(240,981886983952629915),(241,119311173083314),(247,86446239585456102966550542),(248,842269348257308807),(249,14508844018487257410486289),(252,9187573048773214306472),(265,18136064199188363872485390),(266,132506923581610),(267,133051041333281),(269,80273610948663),(279,133606367748243),(280,594281949060922058408360411215),(289,87971601784974),(302,7160294778276284340555670570369083),(311,711654512695975969),(314,166029410197518),(316,18943669410329915909079727572120764447),(317,29922832695026112912244742),(318,91819019944070),(319,94018043199622),(320,98416089710726),(321,124804368777350),(325,14905419600110310195234),(326,92918531571846),(327,95117554827398),(328,99515601338502),(331,1071953479747092526),(335,194621209362531),(338,1094478076094898315),(339,136354341593271),(344,95668787273862),(345,134156257861819),(347,100617260769454),(349,136352395354159),(350,11142090152090762821673),(351,136905036882101),(353,8228117154968917844127),(356,842269349062525062),(363,73148203422951770642595974),(364,911233280870161108712624087085),(365,136351656935452),(369,2482852305116529630772343909778045425966232907136488308751),(377,837765199746654346),(379,1053937981860438154),(380,32644945066125572801159182),(384,810742502202146832),(385,901329760518984575619112189995),(387,6715331001493094449206),(388,9187573055922724569288),(393,8928935763094683385881),(402,8191286701821508427915),(403,133603213631638),(409,584378731125893080478945517743),(414,692765067357194985727225994718841416508216738169269436422),(417,542274261241364605049249054859),(421,10588940058398791647246),(425,8929151952371149299727),(430,8929070901874192695354),(432,942176),(445,106114483224721),(448,9150584960292863656033),(453,986376289995858059),(454,1080969475564880016),(455,16241279040),(460,12215091228),(472,837769598330101906),(473,16711876663),(474,1089973376486105234),(476,1982560),(477,8966144560946687983763),(478,8117346603139205382289),(480,16644784218),(482,128150416794022560659816468),(491,279794096136885655473190289430),(492,126039224404754645062737951),(493,8965941876972485673080),(494,871582329921136333856434470944),(495,8892402629445894619309),(497,14508844018487257410519054),(503,8670987650767372263578),(504,7121199905160819875870),(506,136905506881749),(515,8412557571358463312011),(524,38884340952089902338576044580126580750),(534,132505916514461),(535,1085496717645291693),(548,869290946961080477),(555,12483739706),(559,16174817453),(576,39881018525342558964644665672843083798),(581,38883813485617791311710777597212483598),(582,1468216364308684806),(583,1468229558448218118),(589,564566551271195428713596698780),(592,111234457600773039487164461),(594,9187582050477058711698),(596,999917878626623689),(601,16711819465),(602,435805674616520401644369838214),(606,596759038434535576228230414534),(611,57491443542417847953778846112267059206),(613,12175328519691929477130),(626,1982519),(630,702645114417979425),(634,1116979577060073505),(640,1026935627764531388),(643,133603213631647),(647,73450582469827917707165878),(654,66499000698578620929720463),(657,936862535504150670),(665,819741997962543137),(668,2292167328366708793777896890294289),(683,14966267994),(684,594283158134599380445175087246),(686,1425454),(688,9150584960291521372257),(695,15791237168294584082458),(698,102815948316811),(700,477896845173195353846318374943),(702,36557907971070132391120708948521549968),(706,86445058993852977741291542),(709,10551893412126692392977),(711,1121521666038005929),(712,133604958249113),(721,57124143269711187126960142),(723,68916963018270675221815443),(731,16174817462),(740,581899224122280501407271682186),(741,1094498966950027442),(749,864774697848676383),(750,86871888756769),(751,1121529913650462902),(754,711652310518341665),(759,786487),(766,123314123386407213708361757),(767,247616118703174372530829410332),(769,1026942225773822109),(771,7600896314764337471503),(773,500915584819723041118006952914951292125218),(783,10551749296938616537105),(784,12483190842),(789,1089993170245247111),(790,16040878255),(791,1917155),(792,1982691),(793,71939720181063231424790694),(794,297137347494716228791800496162),(795,86444025976190899132301334),(796,8191286724913870004366),(798,132507124932816),(812,911220587444230069240163860512),(813,13282196222757367775272),(816,83572547919905),(819,34155991763778151293124625),(821,91277921253052160548397094),(822,1103507265045233832),(829,130305953980587),(830,122058072916127),(831,50474424068028620913950734),(840,32947139713123221101887532),(841,6775032976425481501498788997750798),(844,279798327561780294207553060881),(851,1080994218401956012),(865,67101249760372774411485280),(867,1982646),(889,123314123386405014953541657),(890,134702322532448),(895,6752310060232658354320),(896,12550856851),(897,15975173134797290856473),(905,999919527893639322),(906,264946674421302480245042307086),(907,105563720744993),(908,47153494035810483368894497),(909,864777996719628321),(927,14351864145614343323654),(928,986375739971518560),(929,14499438098204019736582),(930,1825580289944514897476308764278790),(931,14315123789751604543522),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(935,3023169),(937,3547451),(938,14631223386),(941,16644177936),(942,3318025),(943,981886983952621703),(944,54408008319310178454085665),(945,864776900026572833),(946,1121515066753458342),(947,3481873),(948,1121521665232666805),(949,3547409),(950,14499591230488700059682),(951,120959232483488),(952,1695919),(956,3449113),(957,3547417),(961,3416349),(962,6863008500583537827867),(963,1022605575802066490231445774350),(964,3023135),(968,3514655),(969,3547423),(971,14794739135668052885538),(972,14499591248083033849922),(973,3187043),(974,3187015),(975,819690869933482013),(976,1058442681200550027),(977,564557484327561832542917460136),(978,1876188),(981,4827763193918320733557128191672454),(983,3547439),(984,1089933789570146351),(986,14647165200672710262850),(988,3383611),(989,148570638214975554762364370958),(992,932333094467453063),(994,3350845),(995,80273610948675),(1000,3547457),(1004,711649014735487006),(1005,80273610948710),(1006,1089951383434608754),(1007,15052993570294320398402),(1008,1080944184179867760),(1010,252561531298705554139634548742),(1011,702641815480746012),(1013,1116972981198831736),(1015,3023183),(1017,3481935),(1018,990912328639307915),(1021,810742502202245148),(1022,58034269170230913495998497),(1024,8781650092566125043851),(1026,3383643),(1027,8191282210865660715142),(1029,3514715),(1031,8412584596254762442891),(1034,34155991763780352463994912),(1035,34563822548858899626935814964049461384),(1037,586850375942205011821372760096),(1040,3579064710499651502097),(1041,3383655),(1042,12322785372643577421855),(1045,279806791223248854758038175773),(1047,70729060353993773749002378),(1048,95662813470735),(1051,12282355847),(1053,8892330556458291216526),(1055,134156593750236),(1056,11678310537),(1059,58035339135439730027274273),(1060,1026919683100868776),(1061,62871558931738411075223692),(1062,11806208973589243494429),(1063,1085498366912733360),(1064,8633923006042299809964),(1065,1089990970483851399),(1066,3383659),(1070,1053958323832209555),(1071,136352328040481),(1075,564566854240605669758768201874),(1078,8855504605810728960144),(1086,684627416971264024),(1087,12953542816),(1093,118761148833927),(1095,9187559531378604695702),(1102,6678442016945168629896),(1103,12282150951),(1104,1026932878515363993),(1110,3894658446553275118810354003574920),(1112,13758734493),(1113,8191327241915340218518),(1120,133605830647955),(1129,106114483216529),(1130,133052048261234),(1136,16376365229),(1138,819735405792378934),(1139,264946673867810079443064709137),(1140,837749804301860922),(1141,864771402066083904),(1142,8191327246863545204886),(1144,927821796849270862),(1146,981864992377716826),(1147,12986944727088460570656),(1148,80273610948704),(1151,133605831123122),(1153,24181431311140196295327758),(1155,23879015370781403396653070),(1157,1292583126337929242),(1159,1099010266179010764),(1161,58035080944080237218766879),(1162,1080992568329224366),(1166,1094495120471482569),(1167,66195625441946408410366091),(1168,16711876789),(1169,1445708812606111776),(1170,29319698112943135964528654),(1191,1121515066954801321),(1202,1026921332435419304),(1219,8117382631936224346265),(1249,2031845),(1260,133605361385670),(1261,783705507583754289),(1263,11142657661718971670570),(1264,12322934001327489499206),(1266,31738103154494604124217358),(1267,16644964464),(1268,125359158403281),(1269,8781650092016033931406),(1270,58035339139943329654644769),(1271,2031798),(1272,3383583),(1274,19647258425742143007178777),(1275,136347026006112),(1276,136349643227225),(1277,19647258394225192691089440),(1278,1292568831210160160),(1279,8892402600856377434251),(1280,10551947470165694996502),(1281,5801383230797183359292692140400662),(1282,16644243480),(1283,2031712),(1284,6420237140058287759494),(1285,103366643605651),(1286,8670969627573977489550),(1287,1292568830941724704),(1288,1117012018828288152),(1289,125358889861273),(1290,3383599),(1291,12986944725439260139551),(1292,981886980193509403),(1293,7121163875264222076958),(1294,279803768576604364068803043350),(1295,932345738918355079),(1296,8191178615430451437703),(1297,131957033336999),(1298,1080943082252017745),(1299,8855148803293056737310),(1300,133605830877331),(1301,8892389113697934983342),(1302,16107618416),(1303,1058466873409683663),(1304,1094496770007457994),(1305,1071975472530317447),(1306,589328375662890811123247399054),(1307,106114214731921),(1308,1026937277300465809),(1309,8412670174545636294795),(1310,8670987630975357599883),(1311,6936818045462168944774),(1312,9150589446846235230297),(1314,100617059246215),(1315,100615112966278),(1317,1094478076094898346),(1318,11806425149669892284448),(1319,9150584976239540502678),(1320,130304678666394),(1322,16644522042),(1324,12987016787981636935697),(1325,70729060313450381449445510),(1326,8412715208892306628743),(1327,10551947470165694996494),(1329,11142315338119512449038),(1330,106114214764689),(1331,105563720646689),(1332,1094477525801844870),(1333,100615985512590),(1335,122059818082454),(1336,109413085282471),(1337,8892357580805304279174),(1339,824246703410528401),(1340,10551974489564368805902),(1341,856725236946700783730016108570),(1342,19647258443765338347929626),(1343,132506923630800),(1344,7637740263871517638790),(1345,16712007833),(1346,136905506832562),(1347,1085498367852429514),(1348,19647258394216945615552526),(1350,8892402621749917253808),(1351,1026942225639629000),(1352,3514721),(1353,2892097),(1354,1491040),(1357,3514703),(1361,2892123),(1362,842270998598467723),(1363,3416379),(1364,53198639728292136364368008),(1365,120410416455834),(1366,29319845722916825407553568),(1367,3481903),(1368,34154552733070276633559054),(1372,73451025178152895272599691),(1373,125359158419656),(1374,10604142622),(1376,9150639005139001606187),(1377,7342811698354348181614135569932316),(1378,14315123807345938333762),(1379,1876156),(1380,136351656951838),(1381,16712098008),(1382,106115422896301),(1383,103366643826827),(1386,1589797059895279630),(1387,5792966772361025167496),(1388,7084265876919165763648),(1390,8191142586083341156491),(1391,8191196638075298168971),(1394,1121521665232511129),(1397,129361814882671981582589978),(1398,14899863727),(1399,132504104698031),(1400,136905506963634),(1401,19647258394225192422604814),(1402,120407261962387),(1403,3383631),(1404,98967590600800),(1405,14765433011),(1406,3416411),(1407,8781650092566125289614),(1408,136905507012824),(1409,837755299443515453),(1410,2744607),(1411,16644915306),(1412,8929061886975671803965),(1413,19647110820264355939139598),(1414,981886983817895994),(1415,783706608773414958),(1416,551307616480813550813920455142348834324486),(1420,115462613680263),(1421,14508844000472858901004302),(1422,9150670558927856730280),(1423,837756402579324955),(1425,2040037),(1426,102816619348115),(1427,12215058456),(1428,8855306453474908422288),(1429,594283158134581366046397169806),(1430,3481969),(1432,1071985917487980717),(1433,131955691233424),(1434,11806208971939372072977),(1435,19647110820272602746191886),(1436,8191070527389791625366),(1438,70730351788228314701971594),(1439,71032730817082911062605962),(1440,7121280982050149761170),(1441,2028404384168011861222355525255174),(1442,11142315338119445266446),(1443,15975704609030874193934),(1444,19647258394225192691040270),(1445,71939277558301698507194507),(1446,9150688575525389566132),(1447,1116976274834137143),(1448,7969714102104837218440),(1449,842273747645841542),(1450,1085492868750647503),(1451,1071985919098314891),(1452,1062952876958261403),(1453,589330491504476601853754818699),(1454,16644980856),(1455,74962256181087482048880721),(1456,8412715217139449544904),(1459,3481963),(1460,1071960626908471438),(1461,932341341543014539),(1462,9150512881256066572303),(1463,3416427),(1464,544750440968490266730772561937),(1465,14764843069),(1468,8043618171433854951451),(1469,1080943079768596527),(1470,133605361270938),(1471,122059884912775),(1472,8412715218238961189014),(1473,4462655056206179551408873255616652),(1474,1080943082251624495),(1475,1121529362753642697),(1477,74962293218737005824442568),(1478,134704738697353),(1480,100616656593031),(1481,1026942225236975816),(1482,1058442130840731787),(1483,100615985520787),(1484,133605830836371),(1485,106114483200145),(1486,8191075032088930558091),(1488,1094477526070542490),(1489,106115422855322),(1490,11806979177636813996064),(1491,1085496718115152076),(1493,1121530462131003561),(1494,12987016787981636993041),(1495,1099011914909311159),(1496,1094496769940324502),(1497,1058470171944526011),(1498,1292595222710714416),(1499,136905573867689),(1500,8154384215269987958920),(1501,136905507029143),(1502,9664618512),(1503,1094496769738727571),(1504,999919527894032538),(1505,1094498968359362743),(1506,100617461899411),(1507,27808651491856696322809878),(1508,18136064199188913963876366),(1509,1292566082363932698),(1510,70730351792736862400528588),(1512,70730351792736862400528523),(1516,104576031436796394391986205),(1517,67103500542405931772928134),(1518,29319698112917294823981078),(1519,29319698112917294823981070),(1521,10551803340134145040406),(1523,8781650092566124912779),(1524,240188176272918688670088126495),(1525,29319845736440270149648410),(1528,5866771764703841624203),(1529,29319698112943136233275424),(1531,12953321629),(1532,16712098005),(1533,13577312604388730871887),(1534,16711876821),(1535,8966176068551893532811),(1537,74962330121231250302075052),(1538,8191340772507713495179),(1539,12987052816778052313120),(1540,106114214789265),(1541,8191286701271417012363),(1542,97318457368710),(1544,136903963148469),(1545,128657693171867),(1546,86871620321313),(1547,5903647236803349586055),(1548,12953297049),(1549,1121528809910419486),(1551,8191345281055344517259),(1552,9187577559523492823249),(1553,86446239585456102966550550),(1554,8781650092566125297799),(1555,132504104698025),(1556,999917878626599112),(1558,111225344855148633803726895),(1559,1585386372356341792),(1560,100617260744872),(1561,1067482319605629128),(1562,240188176272882659873069162527),(1563,14161469587),(1564,1121529913046130869),(1565,136905506963666),(1566,12282282119),(1567,128106930692230),(1568,136905507045596),(1569,999887088877969543),(1570,94904624852840169098043423),(1571,100617193595030),(1572,133605428265141),(1574,74961592125354319019557047),(1576,16175161566),(1577,29319845686895725909377038),(1579,74962293209729256813887688),(1580,15772401871),(1581,71939794188743398680805580),(1582,851282596369686674),(1583,1116978473857425467),(1584,122060287369351),(1585,1076448282543308939),(1586,10551893412126692425745),(1588,12282380423),(1589,24181431293125797785845774),(1590,128103306305670),(1591,981886983818403975),(1592,864778000075071521),(1593,12765561280206010277919),(1594,132506923376816),(1595,129757137608891),(1596,136905506963669),(1597,4219216619733198953004432920502408),(1598,227808473021317092718367973402),(1599,1982585),(1600,134155184070813),(1601,1116978479696125980),(1603,72846562340430665400041676),(1604,36574175444396339576037408),(1605,2974031),(1606,869297544702034070),(1607,8855306445777454497936),(1608,1026919682631073959),(1609,75264487762133718606119112),(1610,9187541523578440220872),(1611,34155991687204313848217632),(1612,132506923532469),(1614,122059884716167),(1615,8781713157805590683853),(1617,121510666248348),(1620,1949855),(1622,118761349963929),(1623,125359158263965),(1624,8597155608787634299030),(1625,10551785325185745502233),(1627,106114684551325),(1628,8929224050653963911366),(1629,264946673646399610962649014286),(1632,10201489432),(1633,16644685902),(1634,16309305557),(1635,133605830877365),(1641,4464548965583463874585),(1642,1094495119531548811),(1643,8670969634721742938251),(1644,8929061901823508857000),(1645,1080962878159519856),(1646,106115422830746),(1647,8929066404873044705419),(1648,1085496717712441545),(1649,29319845686869884500394006),(1651,133605830910133),(1653,846779546028187787),(1654,1058449279075721355),(1656,1089975026156232870),(1657,111527207249060129654824974),(1658,133603213631654),(1659,999917878022430855),(1660,9187573053174482428104),(1661,134156593627341),(1662,1085492868750647441),(1663,136904500256972),(1664,1071985918696046765),(1665,16712007861),(1666,129207381745837),(1668,1949915),(1669,12282192019),(1670,842273747780214938),(1671,129207381631133),(1672,136905372663977),(1673,7969754636150751019153),(1674,55314223010125689078906904),(1675,16242032718),(1677,986391685037899935),(1679,1094498968963309715),(1680,8892393620597372199057),(1681,1085495067303846033),(1683,1121529913180643545),(1684,53199119357155448965939336),(1685,1062974870412394684),(1686,1094478076094898330),(1687,1071985919098724522),(1688,71335294344913888814252206),(1690,106115422879917),(1691,1094477526070599854),(1692,932332544577454225),(1693,136905507078321),(1695,9003105606937009897652),(1697,134156190752941),(1699,29319845686869884500361230),(1700,1103511116020621519),(1701,1121526614914212056),(1702,1589832798117167152),(1703,68916963058801972490772634),(1704,1089990971088298185),(1707,123616834470152191827386402),(1708,864791194214604833),(1710,12886392896),(1712,133605361385607),(1713,16175055055),(1714,1121521666038005960),(1715,34156139369260888915304480),(1716,1089990971155439762),(1717,1067478470241165512),(1718,1949903),(1720,34155991763778153507848224),(1721,8191178615430451503246),(1722,8191286701821508370577),(1724,810746350761476216),(1725,116009685147786),(1726,999886538786586759),(1728,57128644878783260614418486),(1730,1491059),(1731,16241918016),(1732,1058448728716075162),(1733,1080969473349263407),(1734,8781677113610308010119),(1735,819684821210210321),(1736,1445681871819456526),(1737,1121529913449144499),(1739,117269494144196338226946082),(1741,122407096840658888262115334),(1743,11806208973589042167833),(1744,122105197422654854925770786),(1745,102816485294234),(1746,819754099772031030),(1747,36224383817068255530060829392864927776),(1748,120409073991837),(1749,87421308977176),(1750,824246153117777944),(1752,549703412781848784836318380171),(1753,8781442908838773792903),(1755,134155184021661),(1756,29319845736440270149992480),(1757,6899902026121131114550),(1758,16644571200),(1759,819741997224173593),(1760,1094478076094660755),(1761,106115020095645),(1762,62871485144761566481203340),(1763,8117414157133615882380),(1765,106114684543121),(1766,103366643761299),(1767,8892402629995650326701),(1769,4827763193918320661489088323436598),(1770,10551947455322220896270),(1771,711654513232846881),(1772,601694174053664785226502627466),(1773,936862535503716487),(1774,1071971074416189575),(1775,8412715217139449528474),(1777,32342344752912628957028366),(1779,999917877820973194),(1780,999901932352168093),(1783,3579078226246335963158),(1784,1094500068474699926),(1787,98416425255046),(1791,73146875099734884410867855),(1792,999914579822821510),(1794,133605831172274),(1795,133605831172277),(1796,16616688737389691836617105506075492358),(1797,8966135553747634798738),(1799,8781438389294415822982),(1800,32340979549718945017839630),(1801,122059683086432),(1802,117111881121927),(1804,102815075917971),(1805,133606300934298),(1806,7084198295981418356761),(1807,1914088672081821738),(1808,73146875099734884410867846),(1809,130872971697813208642609166),(1810,1098998170074448028),(1811,604188189753717385469403299995),(1812,1876088),(1813,8966067981611013931187),(1814,1089973376687399081),(1815,1076475771407745158),(1816,1085496716705767594),(1817,128108004450454),(1819,999919527356768410),(1820,120410080534685),(1821,15704416362),(1823,999886538987937931),(1824,927828394320977935),(1825,6752310067928769839134),(1826,1026919682966642856),(1827,29319698112943136232964110),(1828,34155733468823776722681870),(1829,1004403334030155942),(1831,65889888668765151050661916),(1832,12322934001327489499150),(1833,2398346971400487747601),(1834,7600923336362504347663),(1836,1089970077414260850),(1837,8412584591307564245127),(1839,68915892971992665942253714),(1840,837768498281513018),(1841,71939498793112749145948328),(1842,1049464069583937707),(1843,846779545692659851),(1845,8781496958631842013357),(1846,133055739748507),(1847,810742502202261534),(1848,15704965226),(1849,1117025764334076084),(1850,864790096045736000),(1852,648580475593957425),(1855,102816283992218),(1856,999886538719502471),(1857,15369715868),(1858,1080977169931051089),(1859,716157561896435770),(1863,589330793994077818007768629386),(1864,2398328957001978265617),(1866,132506923630768),(1867,12322906976431257542726),(1868,12322906976431257542670),(1869,999887088878067859),(1870,8966117532199883530374),(1871,67102135213101559642742929),(1872,4908892825985181278941840764264594),(1873,999895335215251591),(1874,824246152782233734),(1875,100617260753031),(1876,950362337122140307),(1877,824246152782291087),(1879,109412078534791),(1880,8191178615430451536017),(1881,999914579823091862),(1883,16175194339),(1884,136905507045564),(1885,106115422920864),(1886,1099010266178748588),(1887,6530908598401405993108),(1888,8781708649256550097071),(1889,67103352927907749632868498),(1890,6494042137350181625991),(1891,788223404620783751),(1892,130307765969102),(1894,102816283992234),(1895,136905574187175),(1897,8892389113697733558444),(1898,12987016787981905813536),(1899,12215107614),(1902,65289410570967669760229521),(1903,12953542832),(1904,12765628834750780792858),(1905,16241639454),(1906,134156593750204),(1907,66800641758581733673123996),(1908,1121528814273069273),(1909,599230082440865975189643051208),(1910,6936818045460759527558),(1911,2842927),(1912,1076488417939357864),(1914,5829855740962542395422),(1915,106114617516192),(1917,134704335896755),(1920,1049460773465243854),(1921,133606367969458),(1922,3579078221848289452046),(1923,12953452717),(1924,12953444525),(1926,1089973376687440038),(1927,15772401839),(1930,4807475826508591366795195292188810),(1931,66497856829283426775498896),(1933,842273746303697030),(1934,136905506963607),(1935,1076485117055426698),(1936,6936818041062713122950),(1937,896308694488260742),(1938,1094477526070583465),(1939,16242262122),(1940,601707774764319385980985639051),(1941,7121262966551994310710),(1942,995415926386376732),(1943,1103507266723184821),(1944,1080994218401956011),(1945,1067478468093370536),(1946,12953493664),(1947,1121530463741747368),(1948,1080970025589129360),(1951,549711876443393896683119198342),(1952,12953493680),(1953,71939831077705953421156518),(1954,100617461948563),(1955,8855419053355559501905),(1957,1071985919300157646),(1958,606663767453115158639357902990),(1959,999912377041338451),(1961,132507124932784),(1962,869282149793841168),(1963,12282093703),(1964,16712098024),(1965,136905507078311),(1966,8191178615430451536019),(1967,1121530463741468822),(1968,7084252339176946802713),(1969,8781442908837834277003),(1970,66800715464475091397607563),(1971,8191075032089131860107),(1972,62129252737103),(1974,8412701702492075384986),(1975,12953313437),(1977,106115020087453),(1978,824254949747736714),(1979,8670969628123867521163),(1980,927820695659610193),(1981,1121523862846480534),(1983,4827778040735130712100415426609286),(1985,10551803340134145040398),(1986,1116991675178483832),(1987,12765628834200420999194),(1988,13355924648408021327914),(1990,708167595791243854139286085654),(1993,869297543829381259),(1996,12282380441),(1997,1117012018358452376),(1998,16175054894),(1999,130304678707373),(2000,124806650757288),(2001,8412557571359201657000),(2003,106115422871725),(2004,247606446115881701997610811420),(2005,106115489980585),(2006,124806851911818),(2007,986403781008244890),(2008,134156727894235),(2011,1012654900665982928595003260938),(2013,8191345281055143190685),(2014,8670969634171383144587),(2015,1085463728873414798),(2016,68915671624569631903293594),(2017,1090000867967975594),(2018,68915893003520062491336849),(2019,133603213631623),(2020,8412557571358731853959),(2021,18777373889419200718953653516160606242),(2024,1058470170803429546),(2027,869297544433631403),(2028,106115020226717),(2029,122610110619814),(2031,102816485359770),(2032,133605361016971),(2033,8412715208892507955335),(2034,810742502202212376),(2035,100617059377302),(2036,846779546028318867),(2037,1026919682631098536),(2039,927840490828922958),(2040,711654509138894875),(2044,225322920576877649162462814222),(2047,98967590600806),(2050,133605361328329),(2054,8929151952371149709393),(2056,11806425149670160719904),(2059,927794302950825999),(2060,23878056036510077672480790),(2063,91282533276818569756532750),(2065,711652310853885985),(2070,6936696433977169379421),(2071,10551749296938616569873),(2073,264946673646399610962649014289),(2074,11806461196059701379097),(2079,117570471193471488694116358),(2081,932341340804661275),(2083,16175055023),(2084,106115020071065),(2085,1085473625216540847),(2087,1116991675178483767),(2089,136905305268392),(2091,73147797509002763210965142),(2092,11584825526706189361181),(2095,136905506914492),(2097,106114684543129),(2100,111230362977531430536224847),(2101,9187582063122516156623),(2103,1099003668102447292),(2104,122406174417886809864421391),(2105,1116998823144915064),(2106,132506923434160),(2110,297135835857880420980431011864),(2111,1071985917487882413),(2112,11585037196439035723823),(2114,453113559839192391425502478367),(2116,1121529913180389533),(2117,1099010266178789557),(2118,1121528264315543731),(2119,73148203413933578486399126),(2122,9187559541273404022956),(2124,86441553765684210439553055),(2125,2031858),(2128,16107069552),(2130,8855491099955487432747),(2133,160950340765492773027376709649),(2135,16242311280),(2136,8412539555310954938518),(2139,1049431081818857606),(2140,9187564047073396727953),(2142,8781438404139701903502),(2144,10551893420373096783894),(2145,8781474434036165386382),(2148,9187528012779088347305),(2153,8892357580804700209309),(2157,1445717610041507888),(2167,23878683284360327426474001),(2168,132505916629165),(2169,8892402614602017669289),(2172,80273610948723),(2173,264946674384368444856428871694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2550710 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc2fa8f6d1341 0x1aac3ef87ab17ce 0x14b480685410c2e 0x225c18986270c46) (w 0x26fc06c817102c6 0x26bc272894112fe 0xae41df874d0416 0xbfc4848e911636)) (q (w 0xe3c729835703e6 0x8444f88813137a 0x249c02a8875014a 0x3cc10b814500d2) (w 0x150c189804081b3 0x82c4d789bd175a 0xae472983bf03e6 0xe3c74883571636))) (q (q (w 0x27c4409878f0ece 0x15443a80a50422 0x85c0a28069124e 0x5d4313404181e6) (w 0x36423984750a7a 0x27c4409804113a6 0x21d41ab80a50422 0x85c079820b00aa)) (q (w 0x249c1c789af028a 0x64042404180d2 0x83c084805b0616 0x29410880e701d2) (w 0xae47044019877e 0xcac08480630046 0x1ebc108820f065a 0x100202ac3bf0f26)))) (q (q (q (w 0x1cfc3db814718fe 0x25fc4de87470eda 0x277a02dc4e51212 0x249c272894105fe) (w 0x1cf2042c04100d2 0x1a41fd88970036 0x1aac1c787d108ba 0x1844433852881b3)) (q (w 0x4040cf89a11176 0x2f7439f8d9b033a 0x36402d87470516 0x2644355854f010a) (w 0x27c05780b30156 0xefc00c887500aa 0x26f44df845d08b6 0x13944a0890912fe))) (q (q (w 0x1f440348927071e 0x207c3b587930f5e 0x35b200cc9af0c4e 0x127401f40d98d56) (w 0xfdc22c83c3030e 0x1d5c6cb877502a2 0x94032873f000a 0x2094289820f0212)) (q (w 0x3644c880b32182 0x2bdc00c835706aa 0x204c3e887930ef6 0x25fc4de8627103e) (w 0xe3c4d784e51212 0xcba00cc069124e 0x256420f82d5113e 0x1042728941084a))))) (q (q (q (q (w 0x1ebc0ce838f0166 0x962118069124e 0x40fc3a481a11f51 0x1963c990c10212) (w 0xcbc16a840506b9 0x36846cb80650046 0x26f422c8423004a 0xd54059890912fe)) (q (w 0x1ebc0ce838f06a2 0x1a449387932182 0x52458840259322 0x1db43db8c7f0802) (w 0x24244bf89bd1b42 0xd5402084e51282 0x424034892706a2 0x197c4764065871e))) (q (q (w 0x225c00d8a830b8e 0x1941fc83f713ae 0x1ebc3c990c1004a 0x1041c784e51282) (w 0x264403489270166 0x25400d8a5c804b 0xedc1fb8e59112e 0x196034838f137e)) (q (w 0x3f2204ac04111a9 0x17f44ac88bb0122 0x1946cb874d207e 0xac00a803101f2) (w 0x26fc04a8a710562 0x2504484897f137a 0xd441aa89af09ca 0xd3c1c78069124e)))) (q (q (q (w 0x1da472c40658cbe 0x3e4048809301c7 0x26fc158802b0062 0x7ac45d809500d2) (w 0x197432f806508b2 0x423a015c34f071e 0x348c18e8cff083e 0x1a44df8f332162)) (q (w 0x10427289411ef6 0x1947748d1080cb 0x19636886d30e76 0x6741a789bf0056) (w 0x9440f86232136 0x2644298900d0a5a 0x3442012c9af0032 0x26fc032402b99fe))) (q (q (w 0x1c74459809480cb 0x1a439d86c10e62 0x38a04ac65f0082 0x1b3c071c6a10d3e) (w 0x19432e865f012a 0x2a4431185f32136 0x26fc0ce80250f9e 0x26bc00c900d0a5a)) (q (w 0x26fc0714025869e 0x1b3a032c65f0cba 0x188c2f98065012a 0x396204ac34f135e) (w 0x3dec350869f0056 0x204c84d80950da6 0xd3c012820f13e2 0x1042728941137e)))))) (q (q (q (q (q (w 0x1a449380b30a5a 0x17b2012c0191322 0x12fc0ce802b8c22 0x268416e82f907c6) (w 0x1f7c2fe85f51f52 0xefc2f989af0e9a 0x249c1c7845d08b6 0x26f44bf890900d2)) (q (w 0x225c57289d6812b 0xad41fd83fd1cb2 0x2682071c38f137e 0x67425f84c50056) (w 0x25417f83e30ce6 0x116c02a883501c6 0x24244bf89bd08ba 0x1a449380b3071e))) (q (q (w 0x17d40dd40958be6 0x1d2c3bf87df0bfa 0x8c0318005800a 0xcb41958a630212) (w 0x27c450a90c1041e 0x1a7c4e780950f92 0x25fc4de86950d42 0x249c05989af1212)) (q (w 0x1d2a04ac68b00d2 0xcac084802300c6 0x2854860820f065a 0x252071c0b313e2) (w 0x644c8852f0a62 0xe3a04ac025135e 0x852074c5f3174a 0x298c4e780f38c62)))) (q (q (q (w 0xb5403185f50e8a 0x1f7c2fe81090046 0x4304107832d0656 0x1f244f88a1501c6) (w 0x25fc4de809501d2 0x1a449380b31212 0x644c8852f0a62 0x117200cc025135e)) (q (w 0x2ab440f87d100aa 0x2cc01280190c46 0x24244bf89bd1322 0x1a4493838f135e) (w 0x373a00cc8dd01b2 0xac41f540238d42 0x2504445909b1a22 0x16c4020806909ca))) (q (q (w 0x205c07e40258032 0x344402088ec80c7 0x1a427289412136 0x1b3c03286d0812b) (w 0x426c1a780950e76 0x23b2032c0190b62 0x19418988970036 0x13944a0909b1a22)) (q (w 0x642d8804100d2 0x116c02a87f680cb 0x121c3e4882508ba 0x225c00d85ad0f0e) (w 0x24244bf89bd0626 0x2cc2d88041071e 0x25646e8069124e 0x21d467e8bfd2135))))) (q (q (q (q (w 0x194296809506ae 0x642d880251322 0x1a4493838f137e 0x3abc2038eec8033) (w 0x1a8422087371cda 0x29c482b83ed1f46 0x186468885ad0b52 0x10403489bf2136)) (q (w 0x9600c84e51282 0x2cd2032c009100d 0x3d5c4a040959246 0x74c6d840e989ca) (w 0xe3c22a8e210fba 0x13944a0804100d2 0x3a841f541098c32 0x3a4115822902a3))) (q (q (w 0x186427289410082 0x9484d85c70212 0x3d3467d40e98032 0xfac1158b7f1cda) (w 0x1a408480e91bfe 0x186427289410082 0x426c67f85c70032 0x3362074c025137e)) (q (w 0x2d541d086cb0cbe 0x2c9403283e70d56 0x16fc67f869f01d2 0x1a44df909b0c32) (w 0x13944a080190082 0x9641124019804a 0xb1431a40258382 0x4262f98b7281d3)))) (q (q (q (w 0x223a00fc2bd003d 0x16c40bac5ad0922 0x6402084e51282 0x5d20cbc6172136) (w 0x2504020909b0c2e 0x2b520cfc01909ca 0x296433380a50c8e 0x117402a845a8343)) (q (w 0x1e4410640558fa2 0x1d1c02d87ad207e 0x26f416e84270652 0x1ec41c7890912fe) (w 0x1a4493801913a6 0x85e171820c8377 0x189c145805b0a7e 0x1e44548883d05b2))) (q (q (w 0x1eb450a8b6f0ef2 0x25fc4de87a70f52 0x27240cb81a11212 0x26bc00c89d30f62) (w 0x1a449380ab015e 0xae61c783fb07ee 0x83431181eb1f51 0x1ddc3bd89f1103e)) (q (w 0x1f7c01f812d0302 0x16c3ae833d0a7e 0x21402f874d0516 0xfac15081bb0572) (w 0x117422d83f707f6 0x2504484897f137a 0x13a4020838f09ca 0x28344e780ab015e))))))) (q (q (q (q (q (q (w 0x65c44b81a110ea 0x644e987b11392 0x33fc4d78069124e 0x27c84d89bf033e) (w 0x16c10b405f8c2e 0x26f41fb83fb0516 0x6841c7890912fe 0x274c3d889c9032e)) (q (w 0x2ac05789af0032 0x61a042c069124e 0x1d643ef803f0266 0x41c43a1874b0516) (w 0x83201fc0ab015e 0x4160a38183020a 0x1234327866b0d75 0xfc3f186570546))) (q (q (w 0x14fc04281050e86 0x2cb454882d90c4e 0x285441188550ef2 0x1f2c3e687cf13e2) (w 0x28344e7805f0f92 0x68405780ab10ea 0x26bc484897f137a 0x249c00c89d30f62)) (q (w 0x185c28689c900d2 0x33fc2748897032e 0x27c84d89bf033e 0x7442668dda807f) (w 0x96445d85f91342 0x188c5d6852d10ea 0x26bc27289410c4e 0x17e0cb801913a6)))) (q (q (q (w 0x288c7508f7b0769 0x8a41f583e7172e 0x27c01f88dd14d6 0x6402084e51282) (w 0x426c0cf85c30c2e 0x29ac02f8228807f 0x67c67f8617018a 0x2eb443a909b137e)) (q (w 0x1ec401f8b47103e 0x250403489270082 0x644e9819709ca 0x191c35d405f935e) (w 0x1f24196845b0212 0x83c3c789f1155e 0x644e987b1071e 0x2164e48069124e))) (q (q (w 0x10c40a481b100b5 0x1e5c15087c31636 0xfdc1fd81eb07d6 0x24244de845d08b6) (w 0x272441a82d9112e 0x33fc50689cf010a 0x21d484d89bf033e 0x17c46e8617175a)) (q (w 0x26bc0cb881f0c46 0x274c3d88b47108a 0x1a449380410032 0xfc2728941071e) (w 0x51c16f800480b7 0x8441958a630292 0x16c3e489f1142a 0x26f450689cf010a))))) (q (q (q (q (w 0x225c30b890912fe 0x26fc0cf8cff09d2 0x14fc31188452136 0x207c5d688750c4e) (w 0x1043d8803f168e 0x13944a08069124e 0x26bc00c89d3032e 0x212002c05f11ba)) (q (w 0x14744ac89a1036a 0x1f7461b8b25023e 0x1405d80c107ce 0x17cc43a805f11ba) (w 0x207c4228623175a 0x13944a0803f168e 0x274c3d88041135e 0x65c03489270032))) (q (q (w 0x142e38174800b 0x10427289410c2e 0xfaa002d09b0032 0x16b439384ad1446) (w 0x16e00d85c7007f 0x10400c803f2135 0x189a01fc4e51282 0x2cc02a805f903e)) (q (w 0x25fc4de88dd0626 0x249c3d8838f1212 0x26bc00289910a6a 0x426c02d889713a6) (w 0x250403480410032 0x3a84584408589ca 0x29ac11483eb04b2 0x2d1c22d809f06a6)))) (q (q (q (w 0x16c4313881f0fa2 0x21430c8065007e 0x1ec400289910a6a 0x13944a0801913a6) (w 0x1a4493838f135e 0x3a043ee40058082 0x6c5f881dd037a 0x237444b88bb10ea)) (q (w 0x904129824d04aa 0xe3c0348041000a 0x162728941135e 0x6610089e90335) (w 0x80201fc00d1ec5 0x4fa034c089037e 0x8142c483c9031e 0x107c20e806d040e))) (q (q (w 0x1d32042c1c9001a 0x14d4492410985fa 0x4ce12f8224825b 0x2ab20bac5bb0c45) (w 0x3f0a0c0c5f906b2 0x46421041879dce 0xea413e41978752 0x66e1f583e7055e)) (q (w 0x258a0cfc7ef0a25 0x1abc6094035806a 0x5420d0c5290a46 0x5b40e786191f8e) (w 0x5b40b388ea82a3 0x77627c84e28377 0x85e007800b1efd 0x21ac4d5903311a1)))))) (q (q (q (q (q (w 0xb741c9840e84bf 0xae6780871e8547 0x319215ec6fb1dd5 0x240a162c513160a) (w 0x179c6ef84bf033a 0xb7e32e86d085b3 0x241a171cd4b0da5 0x179c6ef84bf033a)) (q (w 0x6d44858a5e85eb 0xf9c08f822a85f3 0x3400480db05f7 0x1c2c7ff42fd82ca) (w 0x1c2c72c42ff9cb2 0x21247ff8af10627 0x18f435083299f42 0xcae393865f0d56))) (q (q (w 0x1c9c32f863d0651 0x13446b243298d56 0xcde30d80cb0a4e 0xca40118eb90d8d) (w 0x2f9a19ec6ab0656 0x2c0c54443518c2e 0x514020870b11ae 0x27c20f83b507d2)) (q (w 0x32bc533835100fa 0x1bec24284d10a16 0xd3c19e87231d72 0xdac606831906fa) (w 0xa3c19b86cf061e 0x197419583290046 0x361c355863d0e4e 0xcac19480231d72)))) (q (q (q (w 0x3ae478640418d56 0x1aac3678c0d1b9a 0xcf680f8456866f 0xdac02083370d8d) (w 0xca418780231d72 0x28cc355832b0d9e 0x32bc71240238d56 0x8e49080228083)) (q (w 0xca6362872b0e3d 0x126a17fc45105fd 0x116c1a78f53192a 0x152c3558e7508a6) (w 0x108c2a78a670a8e 0xcde5fe8b548657 0x1f4417f832b0536 0xca42968625103e))) (q (q (w 0xbfe565854f14ce 0x8c17f89a7066d 0xa6c3508d2a85ff 0x2b2c18943298a96) (w 0x8c17f83291ffe 0x16144a542ff9a22 0x248417f43139846 0xca6320906a85ff)) (q (w 0x17cc1948c210e61 0x1cf2011c02305fe 0x34aa17fc6ab0c36 0xbfc011432b8d2a) (w 0x1a0427b8c5a8047 0x1ab41b58e6a85ff 0x1c8c3788d16866f 0x8e44fa40238046))))) (q (q (q (q (w 0xd4e1548e4a86a3 0x118a172c2e52179 0x10cc7d38fab0f46 0x13647d74355853a) (w 0xe1e21b841e86bb 0x10621c4c1370401 0x20ac46c438f961a 0x231c46888db119e)) (q (w 0x36421cec89b119a 0xede1ac8a4d0166 0x189a1e3c5430c49 0x17e42eb43c98a6a) (w 0xfe614c9094879f 0x1aa475b85cb10a1 0xb121d3c3a70532 0x6ac1e742c5814e))) (q (q (w 0xff61838224879f 0x5c18283c31685 0x117408281830582 0x2a3a00bc211030a) (w 0x41629385290956 0x21320c2c73b01e1 0x292c85742c18466 0x3fac1fc89e6860b)) (q (w 0x26ec18282ed05c2 0x110466d42ed8552 0xaa41768305887a 0x5e00b845885db) (w 0x1f821e1c2411359 0x42ba200c16902e2 0x258a176c2ed19ea 0x15a436344058bb6)))) (q (q (q (w 0xa4c3508b1c8813 0x11c4337897a8833 0x1c2c002443388da 0x11ce3a78c2c886f) (w 0xbbe26e82ef1fa1 0x2d5455d8d49107d 0x2ed410744758a96 0x2d6a23bc0a50a86)) (q (w 0x1f24808448989b2 0x67e0cf86bc891b 0x340ec885d1679 0x11ce2399010893b) (w 0x3b72253c6091f75 0x1abc4f544c984c6 0x52c58544e389b2 0x70420f44e587e6))) (q (q (w 0x7140ff44ef8886 0x142e1788e6689e3 0x145a28dcd4d0c49 0x29458d451d8166) (w 0x14ee00d85ac8a4b 0x2a3229ec23d0c3d 0x1a64437454193d2 0x15ce6b388d08a97)) (q (w 0x3f142bdcf9301ad 0x212469a8fa7061e 0x160e591802f073e 0x3b7c7e28a090af5) (w 0x3b7a017c02f1646 0xbe2c1802f06da 0x9b22bdc6b11d81 0x107c39b80f703ea)))))))) (q (q (q (q (q (q (q (w 0x18c722831b0632 0x3f1476f40638882 0x9aa031c39f00c6 0x3b7c647886d16b2) (w 0x7d622080271746 0x22422c1c17116a5 0x161646b89a90476 0x10122c6cfc508d1)) (q (w 0x31c444688d10472 0x8b460a858d080b 0x397c7eb83448b1b 0x1aac1948be68b7b) (w 0x2940858d170c2e 0x25a4437899b0466 0xdf421b8f27116a 0x7242f9855d0642))) (q (q (w 0xcdc0ce81db00d6 0xb9c20387370e66 0x2c8c14986a10882 0xe0c4374233804e) (w 0x285c29685370da6 0x345c86089f11026 0x1cf44d4869f0d56 0x58c2cc8cff2046)) (q (w 0x9c0a2843712d2 0xca668885b10cbe 0x14c34f85510da5 0xb4c25c818d171a) (w 0xdc4194855c80a7 0x197c688872100a6 0xe7c1d582331092 0x2c8c2c1800707c2)))) (q (q (q (w 0xbc40794053820e 0x5bc2c183ab00a6 0x1cb42cb8baa80a7 0x17b460284071576) (w 0x1c51f861100ea 0x307a079c58303b6 0x1c9c3908cff0e5a 0xd0c18b8849059e)) (q (w 0x76c3088a3f01e6 0x2c8c2c18007073e 0x25a42a588d681e7 0xdbc083cd17086e) (w 0x51421183171092 0x16f402983ab05da 0x5bc1d4839f1646 0xf842c182eb068a))) (q (q (w 0x10dc5ee88d6831b 0x16c468b82310a6a 0x8ce167836f0e4e 0x8c429a8ce31dc5) (w 0xda439b85f31a2e 0x67411988490636 0xd140c68f2119d6 0x1c1f08145073e)) (q (w 0xbac1768b2302de 0x14c1d580f30b06 0x28fc211810681e7 0x3cc038802f0172) (w 0x5bc2c18007028a 0x3ce1d5805305da 0xf841d586311479 0x163407941078b06))))) (q (q (q (q (w 0x3ce0b781071646 0x1572083c5810ae1 0x1632079c16301e6 0x636591816f02c6) (w 0x1cf4103801b027d 0x1c9c33186b5195e 0x183404242339646 0x1bec1198cff010b)) (q (w 0x107c149806d1d7a 0x2c8c67681c9080e 0x1ad41788fc280db 0x1ad2119c4f90a0a) (w 0x1cf411987370d36 0x22d2119ccff0b32 0x3c9c4cd88d71bc6 0x39041188329886e))) (q (q (w 0x184407f82319a2e 0x3b7c39e801b04da 0x212416782d10d6a 0xe7c1d586a50a12) (w 0x3cc0b783231646 0x3fe3938ec900a6 0x76c19bc0f90461 0xc6c18f84bb00e2)) (q (w 0x3cc43538485083e 0x3b2439186fb01fe 0xe7c03682330e4e 0x5bc59180f30646) (w 0xeac1d4858300a6 0x1a6c864884881ff 0x1c9c39b80ff1a0a 0xe7c11987230df6)))) (q (q (q (w 0x14c59180f30646 0x61a07fc3ab0b06 0xb4419b418785e2 0x267a19bc727059e) (w 0xd0e46d89cd0216 0x23444d5810b1329 0x23421a1c343102a 0xd0c05988db102a)) (q (w 0x212463680628687 0x12c1c68163073e 0xc841a78343130a 0x183c27f83371092) (w 0x67403881db00d6 0x1bec0c68007083e 0x61c2f987270ca2 0x2c8c11987230e52))) (q (q (w 0x3cc191806d01fe 0x5bc1d4839f00a6 0x8c2031c3ab0b06 0xb442428abb1772) (w 0x105c20382cf0cc6 0x1ca40c3806300e6 0x1c8c39386fb01fe 0xea41d5806d0466)) (q (w 0xc8c5918583073e 0x18e02980f302de 0x2452036c57311b5 0x13e428285991f86) (w 0x2c8c396872319fe 0x1cf466b86b481ff 0x41c39142318c22 0x135c7e142339ad2)))))) (q (q (q (q (q (w 0x1cac33186b5090a 0xeac39e84070df6 0xc8c59180530b06 0x18c209841101e6) (w 0xca2190c7270e46 0x10dc4d488d70166 0x1cac31886831a2e 0x8c439183210e76)) (q (w 0xc8c031841101fe 0x160c029816f01e6 0x37bc4cf43218756 0x258a194c9ad1172) (w 0x430450e89f1091a 0x26146f78982866f 0xca619483371156 0x232444d8181119d))) (q (q (w 0x1c5c19488db11a2 0x51419085b10872 0x104407f82310846 0x5bc079832300c6) (w 0x3ce1d5858300a6 0x10dc3e4901112d1 0x3ca07fd0c113e2 0x1472031c0630886)) (q (w 0x26b2079d0c1160a 0x299a0c0ce851ef2 0x1cf2118c22d01ea 0x6c65187271de2) (w 0x76c13587370316 0x101c722812910da 0x10e42328edf1646 0x33fc042826a8253)))) (q (q (q (w 0xa4c167872702be 0x119476f8b230252 0x16f476f8fc50872 0xf841cf83a9005e) (w 0x18c0b780530b06 0x684203402f9646 0x2c8c2598663095a 0x235c5128ce2810b)) (q (w 0x21ba094c3b9086e 0xb5421b88d703e6 0x362c094819d083e 0x121416782d11772) (w 0x1acc2ae80851de2 0x1bec3938b230e7a 0x3cfa042c5f30e46 0x22d2094c00703b6))) (q (q (w 0x9c40d2819d040a 0x21bc5c289a908ee 0x142463d88d71336 0x146421b90af059e) (w 0x354465c8ef1090a 0x1acc2ae800718da 0x1cdc09481630d16 0x1c8c39386fb010a)) (q (w 0x1cf40c68b23028a 0xeac029802f0c2e 0xea42c1816f00c6 0x166c280852280a7) (w 0x14c67f847909a2 0x14e2c180631646 0x166c03e85030a45 0x21ba042ccff09a2))))) (q (q (q (q (w 0x10dc4b488d71ca6 0x134403e808d02bf 0x1c9c5fe8663090a 0x15742118145010a) (w 0x104c591840716d6 0x18c01780530822 0x14e1d5858302de 0x107c2ae842302bd)) (q (w 0x1c403980bb019a 0x160c0a283ab00a6 0x14e0b7802f00c6 0x18e003808b0969) (w 0x39ca042c2191745 0x34d418d8fc503ea 0xa6c149839f0756 0x22e7d3801b086a))) (q (q (w 0x10d4045808508c9 0x33b40b88df6810b 0x3f14017826b1806 0x6c2328463191a) (w 0x21247d582c3184e 0xe7c1d58439158e 0xaa44b2402f810a 0x12c587408586aa)) (q (w 0x10e45678a0b11f2 0x2b341f38c69010a 0xaca017c02f07ca 0xbe01786410c7e) (w 0x21639986f918fd 0x1cec6848d6d0001 0x1cdc0428b4d0117 0xdb41a940858e66)))) (q (q (q (w 0x25943088e8282bf 0x112c226844702be 0x57c4b24085810a 0x18fc22584470317) (w 0x7d6742851a831b 0x30f45238b95019a 0xdcc1a7822d0d16 0x422c79a80a31e82)) (q (w 0x2140c68aef0796 0x28e1f28afb0be6 0x33404f8e851a8d 0x28c46d8401172a) (w 0x5147a08373045a 0x422c79a83eb043a 0x2140c68aef0796 0x28e1f28afb0be6))) (q (q (w 0x4441e987291e29 0x2f141f3826b0232 0x44652383a11e8a 0x2bbc34d809d18fd) (w 0x63431f8fab12ca 0x81c37f409d810a 0x18c47e88b5700de 0x1cec39a86f907a2)) (q (w 0x9aa10cc3e7043a 0x1ca41e981fd0312 0x6261f3821d0432 0x18c42f982ef03e9) (w 0x1a9c0c483a315f6 0x4441a7822d013a 0x28c1578aef0662 0x259479a8f4106e6))))))) (q (q (q (q (q (q (w 0x63431f868b1f56 0x63457789e7010a 0x4b2042cf09010a 0x237a04ecd670c8a) (w 0x8b40a2821d041a 0xf9c1ed8b5c8147 0xf1c40f87930146 0x2bbc1b989d510ee)) (q (w 0x3e1479a8f41045a 0x28e78480851f56 0x426a088c15f20e5 0x28c2f987350df2) (w 0x3c240888fab1f0a 0x3dbc45e40a3810a 0x28c0da81ab11be 0x4b6042802f12b6))) (q (q (w 0x41243048a4116e1 0x22f40d180a28313 0x268c30a88df0312 0xdcc4ea8877025a) (w 0x3d041168aef069e 0x4447d58f851e6a 0xbc042895b1e12 0x28e2628902810b)) (q (w 0x3c24223815f15f1 0x4b630b89848223 0x18444ca41898a72 0x8744688189031b) (w 0x8b439983cb07ce 0x6261a789ad1352 0x162c4ca86131309 0x62443541f59402)))) (q (q (q (w 0x2bbc231846506e6 0x3c240af8af90222 0x26a2088c02f129a 0x3de428a86b90c8a) (w 0x6264358985014e 0xdd44ff8fd915f1 0x26b20fecf090e76 0x9ac47c81fd0312)) (q (w 0x1a2c0b4816302e2 0x1e3c3f98b2d0222 0x8b40a2886b03ea 0xbc4a6821d11a2) (w 0xdcc7a041118c2e 0x3c240af8af90222 0x57c79a8af88223 0xe8c1dc41899e12))) (q (q (w 0x2be40c4811107ce 0x212088cf0902be 0xf9c82583cb1ebe 0x214088415f8222) (w 0x6242cc89208313 0x38a40c5415f82be 0x44478480850e22 0x34ec786408582be)) (q (w 0x3f6c4a74111858e 0xbc3888e2912ca 0x3d6c02583b882bf 0x1574013815f0313) (w 0x4264096415f810a 0x7d61bc8f068317 0x62c116837b1829 0x6d420587bf0f22))))) (q (q (q (q (w 0xa843dd41fd8416 0x2a445783eb0356 0x21ac4ed825b043a 0x186c4c288d3191e) (w 0x18444ca81fd11a2 0x26b44a682930036 0x7f601780850aba 0x1cdc27c86fb0c1d)) (q (w 0x1c544d5907f1a86 0x26544c28f790152 0x1cec30a861b04b6 0x21ac18d834f0846) (w 0x12fc1ec421986f2 0x97c0c5907f0f16 0xc6c1a7822d0e76 0x26b4232821911a2))) (q (q (w 0xbc042855d129a 0x57c211846306f2 0x3054292418b831a 0x7d4105886b13b6) (w 0x2144d6801b0aba 0xf9c0a283e50542 0x57c0c581fd0726 0x234c10e8c8e831b)) (q (w 0xe4c1f3818d11a2 0xa4c042818b03fa 0x12c0af845f02be 0x15720afc0850aba) (w 0x57c15d418b8096 0x26520c6c0850aba 0x62c4a681f584be 0x3d04116834f070a)))) (q (q (q (w 0xbc30c855d1e6a 0x1bd20c5c18d010a 0x15742238ee50096 0x18440c58085031a) (w 0x1acc042873c8317 0xf2c7848d7883fb 0xfac1f38f5f0552 0x3fba10cc2a70e22)) (q (w 0xa9c1548ecf0dfa 0xf2c79b421d9e12 0x2c8c1b68e5f0eca 0x96e15383e50236) (w 0x118c6788f0f1775 0x864153821d04b6 0x398c15486328433 0x8660fe8218843b))) (q (q (w 0x96e29584f70a51 0xa9c12fcf5b0771 0x33c2135c55d0096 0xdfc1bc846507b6) (w 0xf943888dcb04c2 0x33c418b83da8567 0x1c44604846508d2 0x420470942bb87ca)) (q (w 0xee2161c94d0846 0x118c1bf837907b6 0x2f8c3c58aa70586 0x99c468894d115e) (w 0x1c4415982bb045a 0xf941c981450096 0x5bc46842b3854e 0x276c4d582dd03e6)))))) (q (q (q (q (q (w 0x31644a6886b135a 0xacc0a2804b045a 0x3d6215dc55d04d6 0x11a46478cf1059e) (w 0x9ac15982bb08ca 0xfaa135c55d054e 0x12c153826b04be 0x157402589850aba)) (q (w 0x1bf484542198432 0x9ae7848fef04bf 0x86610c8027054d 0x11146e182671651) (w 0x1574025812c84cf 0xada096c219010a 0x9aa10ccf41073e 0x3c3c0fe82a71f56))) (q (q (w 0x7f60968439005e 0x12c2318d370771 0x7f42ae812d0872 0xf9402983ea83fb) (w 0xa9c01381fc84d7 0x2096c12d005e 0x1a8439b8d2d0bc2 0x3adc3558bc30882)) (q (w 0x78c68841fd8e7a 0xe9c0fe8fef1986 0x1aac75b8bc3208e 0x1f020f1c3ab0e7a) (w 0x219453382511b5a 0x282a0fec22d000e 0x9fa159c1970622 0x2f0a15dca4b1416)))) (q (q (q (w 0x65c08e82b31e3e 0x12020cbc327001a 0x18b4317855d18b2 0x234485589628567) (w 0x148c51c8d8b10d6 0x3ca4343855d0d6a 0x1684320872b01e2 0xacc5e186e70106)) (q (w 0x1e4038803d024e 0x108c0a2812d0392 0xeac39e850703c6 0xc9c0b18415033a) (w 0x8e41eb855c8567 0x1f64478887d0d66 0x58c15988eb0fc2 0x65c0f1812d033a))) (q (q (w 0x108c19381450e7a 0xa8467a42b38a0e 0x7cc43242c393f6 0x362c60a82c31192) (w 0x5142d085231472 0x1b9c47f864102c6 0x18bc2ae86b51786 0x1cc03d8bff05d6)) (q (w 0xacc5d082d504fe 0xc9c2118197025a 0xeac39e850703c6 0x3f1c15d41e39f8e) (w 0x78e19381e3054a 0x41ba159c6631861 0x291a161c47b0df6 0x34411541298252))))) (q (q (q (q (w 0x11ec2b18dde8643 0x121467f8cf68653 0xcde156826a8663 0x3ec07c804304d9) (w 0xd0e35584bc81f3 0x3cca15dc2a50575 0xd6485243558c7e 0xdd6389871686db)) (q (w 0x28c21bfc37f08c1 0x9c01143858c22 0xe3635683a68047 0x19f2134c26906fd) (w 0x6f474f437f8c32 0xe9e68a8dac8743 0x302a0bfc00902fd 0x96403443a98c36))) (q (q (w 0xb0e24182c280d3 0x2f42190c61b0641 0x11e47f143b98fea 0xf2e35483de878f) (w 0x13921e8c00d105d 0x1ab40c243d38472 0xf5e7a98540830b 0xca2031c29300c5)) (q (w 0x18f45c543298906 0x6e609181b887b3 0x2f6a1edc6af0911 0x74c48f43df8c22) (w 0x14623d80508803 0xaf20c3cced030d 0x2aec16c42bd8e3a 0x1046388856085b3)))) (q (q (q (w 0xca21e3c47d078d 0x1aa464343298c22 0x6e608d81b8886b 0x2ae20a8c15106fd) (w 0x154c028437f801a 0x1960b4806480a3 0x16a00ec7110039 0x142c0c3405b82c6)) (q (w 0xaf637882bc830f 0x2941ab89fd041d 0x117e1ab81f2888b 0x2ce2231c4fb09cd) (w 0x88a23bc6150386 0x3e8223ece3900ea 0x2a92240c441087a 0xd2c108448383b6))) (q (q (w 0x120624087348697 0x393a244ca391bb9 0x123660385b30986 0x12b64f58d6b0a4d) (w 0x1aea0c5c18b054d 0x3e0c3c78b2d13ee 0xd3c34588d10166 0x3d043998261045a)) (q (w 0x4b42238f391e6a 0x1bd44d68267115e 0x1574025894d031a 0x62c153802f010a) (w 0x176436e8f888097 0x26fc0008730810b 0x19fa0c5c6410c7e 0x6361f383e5028a))))))))) (q (q (q (q (q (q (q (q (w 0x26a133c4471891 0x40ca04dc439158e 0x3d2c00742a7846e 0x67481644b58b92) (w 0x12d225dc5d90ba6 0x44402544b58e76 0x32441f24111852a 0x12c3888e291af2)) (q (w 0x18bc78e83ea897b 0x3c3c25e8e2d0552 0x2261c04b1e12 0x3c7433b8c4119f2) (w 0x3d6439e84b70d6a 0x14341f58f0d1596 0x12c3888e29025a 0x336225bc04b04d6))) (q (q (w 0x44482984bd1e12 0x12da088c04b1a76 0x3d040af855d0312 0x3b7c0af84c30096) (w 0x4440afc04b1e82 0x61c2f181dc8223 0xc6c63b86b51f86 0x391425e8cdd1496)) (q (w 0xb1c39e83390432 0x4441358439005e 0x38a4096850d02be 0x3b3a017c04b0e22) (w 0x9c01741119df6 0x13dc270402f8096 0x260c6d389608097 0xd5c38a412d933a)))) (q (q (q (w 0x5bc2b285a882bf 0x5c40b4828e830f 0x27441ff88928313 0x11642cc82dd1596) (w 0xbc01a856f081a 0xb1e3458ac28433 0xb7426285f918f9 0x236444d88c71fe2)) (q (w 0xce646688cf11a2 0x108c21482c70e6d 0x2a9c5b787c90432 0x7bc3c589f10f22) (w 0xd419c838f0052 0x22c30886170aba 0x86601786190e2e 0x22bc4558c830791))) (q (q (w 0x108c214905f1172 0xe4c2cf8f02858f 0x185c163840b0ade 0xbc30c87170116) (w 0x257c09a848a858f 0xb1c19cc96112c6 0x27c43c88aa71026 0xe3c01481ef0f16)) (q (w 0x186438b8617073a 0x237a163c611005e 0x306a0bac8d102ea 0x5d4206cc410d42) (w 0xf3c1ce88051026 0x233446c84c50806 0x233c468889b0bf2 0x5d420688da879f))))) (q (q (q (q (w 0x236a0bac8d11daa 0x1a2c18e8c1b20d2 0x20645968c4120be 0x2b2416a8ba0881b) (w 0x235a245c673033a 0x237c466806d0ca6 0xbc462406d91b6 0x108c81a87091192)) (q (w 0x122c46344b78e6e 0x23641e78a7b098a 0x12dc345806d0d2a 0x215420688df0b76) (w 0x207c40987d1100a 0x226c2fc88cd02ea 0x23446eb88cf11a2 0x1864308861710f6))) (q (q (w 0x2bec424406d8116 0x1b3c73286ca82eb 0x10d4697869705fe 0x8b4101803c85ff) (w 0x7840358208807b 0x2cc10c43cf83ce 0x256a036c06d0aba 0x1122206c88307fe)) (q (w 0x3e7c39b444984ca 0x6d47c3448b8882 0x22242fc8cd2896f 0x260c4c289931156) (w 0x6c2ae806d006a 0x1b601786110c2e 0x83a25ec3650a71 0x268a0f7c1ef16f2)))) (q (q (q (w 0xf3c01e44c38aae 0x82410c403d845a 0xdf42ae82711c82 0x185c1b58319062e) (w 0x4fc30c802f0116 0x79a18cc36b0036 0x167c37541e780e2 0x131417c436b87c2)) (q (w 0x79e46081e686fb 0x45609f81151731 0xf3e69f86f113dd 0x1a8418c8c411639) (w 0x3314045873b0526 0x6d426143199452 0xb74059821307c3 0x29546618b070132))) (q (q (w 0x108c16583eb028a 0x1cec39b86cd163a 0xdf409642138aba 0x29546618b070132) (w 0x16740288c151c82 0x1214424855b0b26 0x108c39586e70dca 0x1a7c017855d0036)) (q (w 0x1cec18c821d0426 0x22c66286d50316 0x14630b86110c32 0x1cec2428cfd21e5) (w 0x39042be8218825b 0xbc04586190c2e 0x1444b2812d0036 0x157408a82130d3e)))))) (q (q (q (q (q (w 0x22c39d821d0036 0x185c36a818b198a 0xf3c18c86190c22 0x108c544809880a3) (w 0x45401a82191e2e 0x157460a82711c82 0xdc41c1814502c6 0x33140458617188e)) (q (w 0xd3c18c802f0c32 0x1b540c5805112ca 0xf3c18c86170c22 0xc245db884880a3) (w 0xc640288af10de2 0x62c662808b079e 0x14630b86110daa 0x384463881b51329))) (q (q (w 0xd6416e80b31692 0x29546618b070132 0x4b6017803513ce 0x295404c90850985) (w 0xdbc1a78c151b7a 0x1cec096855d043a 0x3f9a109c293005e 0xf8a18cc01b02c6)) (q (w 0xb740598207033a 0x2c1c04c835918be 0x108c4f38a551986 0x29521bec02f006a) (w 0x9c478b8dbd18be 0xdf42ae821d06de 0x1cdc01e86a70a12 0x22c39d82130846)))) (q (q (q (w 0x184430b86d50316 0x18640178a2900a2 0x331418c81150526 0x8762c9894e8427) (w 0x2122109c2131876 0x2bc482f8c41063a 0xa43c8856e8527 0x27c1b5838f03de)) (q (w 0x1b41ce8349068e 0x114418b83110e2e 0x184430b873b0846 0x15ba036c619005e) (w 0x12341e441ef87c2 0x267c4d18e511daa 0x3e0c4ca899d1306 0x1e4454d8a9114be))) (q (q (w 0x81438b41ef83de 0x29540f78383845a 0xbc04f81e70132 0x6c096855c83df) (w 0x7be39d81ef0692 0x86413680f51c81 0x210408a875f040e 0xd2400d855d0562)) (q (w 0x18640178cc50e76 0x1cdc18d831f06aa 0xa4c4b2805100da 0x1b540c582130116) (w 0xb1a07ac6170c22 0xc7c6628115040e 0x2594028806d0e6e 0x62c109808b0526))))) (q (q (q (q (w 0x79c04f86170daa 0x2c1a10cc6110c32 0xf040da8cc321f6 0x3e6437185ab090e) (w 0x2641038205031e 0xbc1c186170c22 0xce2163c6190116 0xe0c10c82c718be)) (q (w 0x27c0f3809914aa 0xc6c0f78735005e 0x1b439b8355063e 0x62c109829312ca) (w 0x186404580510daa 0xfaa0f3c6170c22 0x4b207ac1e701ea 0x3d0c01e855d06fa))) (q (q (w 0x3d40b1836b022a 0x1b439b831f0636 0x28a4109829312ca 0x22c30c873b005e) (w 0x184436a818b198a 0x25c201ec0510c2e 0xf41e7405189ea 0x1b60a28fe6807b)) (q (w 0x32245ee80f58aba 0x1c1c29a81b513f2 0x295466180990aae 0x281c63889e71b7a) (w 0x2cc07a4115805e 0x27629a809d17ba 0x3d684c87891859 0x1af46cf88f71f95)))) (q (q (q (w 0x27c459687c91026 0x280a096c5350f1e 0x3d42ae812d00da 0x6d424c809d0b6a) (w 0x25c44ea8899090a 0x272c4c089c11346 0x243446f899312b6 0xc645038c71022a)) (q (w 0x316c345869d096a 0x1cec30b861105fe 0x3f9a036c619005e 0x135c25a828d02e2) (w 0x1cdc3408d310622 0x28a40368d2f0d36 0xf4662808b13de 0x185c30886d50316))) (q (q (w 0x874149406d8e76 0xf40368c3b0bbe 0x184436a818b0116 0x164c391403d8c2e) (w 0x27ba036c6f11876 0x276036803d175e 0xf9c036c06d13dd 0x2762cf809d0dc6)) (q (w 0x27401e8bc300d9 0x22c3708480807b 0x3e84045848b007a 0x1a74317406d807a) (w 0x3e84045844b0e6e 0xc74620409d807a 0xf4c4464115a0be 0x19bc6458512825b))))))) (q (q (q (q (q (q (w 0x22c08a89ee83cf 0x281a0f7c03d1f42 0x17e45f44213822a 0x343c6de84bf116a) (w 0x1c1c31781151a02 0x22c109873b0b76 0x30d420c8b5e8433 0x1cdc2fc831717d2)) (q (w 0x343c34e84bf117a 0x8644b8862f1a02 0x22c10981150e76 0x22c08a8a550c2e) (w 0x22c08a86110986 0x186404581150132 0x4560458115140a 0x58c47086e107cd))) (q (q (w 0x1b404e81ef022a 0x1b601e808b1f42 0x3eb41f68dd9068d 0xf439d82a92186) (w 0x36ca04ec06d06de 0x27ba08ac36f0e76 0x1cec1a386791882 0x1e8401e809d0116)) (q (w 0x2b5a0f7c06d06de 0x3d644f7421382ae 0x1e8404e81ef0596 0x2d4204ec06d06de) (w 0x284c5a841ef84c6 0x2fe45db8c328433 0x18ec04586f11882 0x27bc10ec06d007a)))) (q (q (q (w 0x26b425e894c84c7 0x26144b189a910d6 0xb1e53388d1132a 0x14e4410821d13f1) (w 0x8746614311836a 0xc461b286170622 0xd4c1f282cf1b25 0xc4404c42cf8552)) (q (w 0x299c30883c10eb6 0x36f452a89e70c32 0xc6479282c7059e 0x1b4308861704c6) (w 0x27630c809d007a 0x2744f7837106a5 0x20fa04ec21d00da 0xb2c1f282c78dc2))) (q (q (w 0x1b401e808b1d2a 0xb1c15b406d93de 0xf4045806d13de 0x24d2036c21d013a) (w 0x405c468412d825a 0x322432389ca856f 0xd640598c971562 0x1a2c07a42c78a6a)) (q (w 0x1b841d58731081a 0xd641e082c7031a 0x185c66180b313ce 0x1864202808b0c22) (w 0x6c01e8a07006a 0x2742ae826300da 0x186410e8099043a 0x236c059898e806b))))) (q (q (q (q (w 0xf401a862e80db 0x27601785b6806b 0xbc01e82630c5d 0x69c4904035806a) (w 0xf601a808b15f6 0x27ba07ac1570249 0x1be46db403d807a 0xe8c2cf83e6831b)) (q (w 0x1ba20d3c03d006a 0xf41d181a70df2 0xf639e8035806a 0x17720d3c2591441) (w 0x23aa10ecc152092 0x14347ae8ad91ece 0x299c11681fd0c36 0x258c432824b114e))) (q (q (w 0x98e3178c3a83fb 0x22bc4b1824910d5 0x14d44af42498ec6 0x137c66a42c792da) (w 0xc4629a8956859f 0x37dc08c82830dd5 0xdc26f85a90bd6 0xc5e01a83850ad2)) (q (w 0xc6e43d83ff11bd 0x37a0bec49f02f9 0x1aac2488b551696 0xa9417b8a4a81bf) (w 0xda41b78e6e854b 0xc7609b84f085ef 0x2fe05f80431a51 0x252c0d28ff11149)))) (q (q (q (w 0x2cc14b40298052 0x24ca14bc73b013e 0x5f4311431f8f0a 0x204c22d84590c4a) (w 0x1e2c4f887830f92 0xd474e417d8852 0x191c07443398012 0x15942e085a886a7)) (q (w 0x9344424355806a 0x22ba1b2c879111a 0x1c144b84245848a 0x18442b48c9c86d7) (w 0xdf65348d8886e3 0x1aa434a8c9f0869 0x1742af87e4871f 0x144477085d30042))) (q (q (w 0x131457b88051d32 0xb4616890b68043 0x22409f83cd0409 0x6d42ec439d801a) (w 0x5d63d281748747 0x30921e1c3c311b5 0x35a21e7c4ff09f2 0x2e4c26684fb1882)) (q (w 0x2c646128cff0b86 0x18f430b888b02e2 0x33fa1e9c6ab0012 0x151c44583e19646) (w 0x4441f343d387a6 0xf4c0b88b1907d6 0x110430287368223 0x214c7e48cff0d4a)))))) (q (q (q (q (q (w 0x3f1c135888b02e2 0x25b2088cb230222 0xf4e4b18865175a 0x2c621f1cb311d1d) (w 0x2384229440d82e2 0x200434244198e6a 0xd7221ac6af09ba 0x14ea229c11d0232)) (q (w 0x94c1d3448194e2 0x293454983c8874f 0x123601e80048917 0x88a24fc3d513dd) (w 0x4ca25ac1bf016e 0x2b2c002413382ba 0x143c628862e897b 0x100c6938569006a))) (q (q (w 0xf544f7870f136a 0x2d52261c70d000a 0x8a26bc9e907ea 0x27bc26180010a1a) (w 0x8e1ea870d000a 0x27bc38682630009 0x10d4179426387aa 0x98c718842f0666)) (q (w 0x33fc54783d70a0a 0xd426b80230b86 0x27bc38789b50806 0xf5426180010d56) (w 0x28ca011c70d000a 0xcf2131c3cf19fe 0x235c2ae8c731dde 0xd3c04f80cb019a)))) (q (q (q (w 0x38c45c9884f0a4e 0x1f6c06f8801090a 0x15b42b28b5504c6 0x435580230ab6) (w 0xd42f984c30eaa 0x26d4201870d000a 0x8e1ea89ef0e1e 0x98e1ea83b313dd)) (q (w 0x1c3400285bf0611 0x35647aa88b48613 0xc22199c2510b0a 0x27bc01182630b86) (w 0x12a4614402387aa 0x1c3c4da8d268613 0xf54386800513de 0xcf47808b00867b))) (q (q (w 0xf542b489ef006a 0x1f6a19ec70d000a 0xd7422984ff17ce 0x18bc24286af145e) (w 0x2ec46b0850f123a 0x349c2b489b5006a 0x26d44f78403067a 0x1c3c386800507aa)) (q (w 0xcf42df8bfc867b 0x27ba19ec3d513de 0xcca1d9c0051596 0x2c9c38789a9048e) (w 0xcce1ea89ef0b8e 0x30ec3738d031c55 0x1a6c6b3862f0ca2 0xccc62086f10d16))))) (q (q (q (q (w 0x98c2d88cff1352 0x1c34002898b0002 0x27bc0118a2d0806 0xcf438789b507aa) (w 0x1b9c2b68c5c8047 0xbca131c6f11876 0x10d4082825d01aa 0x17cc27f8caf0c46)) (q (w 0x1a6c59886851882 0x98c31786af099e 0x1d5420180350846 0x143788023067a) (w 0x33fc2e185b10e1a 0xf544f7870f136a 0x8c020905e8047 0x1c3c4da85c30b7e))) (q (q (w 0x1c3400286f1067a 0x1bc439183d513de 0xf544f7870d000a 0x8c19987228047) (w 0x27bc38680050de2 0x8e38789a907aa 0x417a020c2590969 0x186474d410584c6)) (q (w 0x98e2218a4a84bb 0x20dc01e81851361 0x6161ed8b3e807b 0x94c1ff85bb0129) (w 0x12fc2f98c52812b 0x179a179c5f10bd6 0x27c425f8813029e 0xbcc0ce820f1206)))) (q (q (q (w 0xbce33d8736829f 0x1bca195cc750655 0xcac83a40ef81de 0x37e23d80de8657) (w 0x1dc43168fb10001 0x223430c85e48667 0x17d42fb8ac4867b 0x310c12e887c879f)) (q (w 0xe7403443d79c7e 0x179411683d680d3 0x223422a8365067a 0x3814002433d8cc2) (w 0x22140178b2686cb 0x370c7f2439d867a 0x26c21ebca651736 0x10be46f8877047e))) (q (q (w 0x1221ac6410cd9 0x8dc0f940dd81ba 0x1be484541f386b6 0x10ac1ca840a846f) (w 0x102e5428004872b 0x163a215c0011881 0x248222acb2319fe 0x78c21b44a999fe)) (q (w 0xce619c8004886f 0xfc2261c33d1109 0x305453283d70476 0xbda1ebc22d1bae) (w 0xbde1b4836f1226 0x1cec1b78369042d 0x216c11c8856842f 0x93c11e887a8473)))))))) (q (q (q (q (q (q (w 0xbbc0c242398472 0xafc34d84a8830b 0x237a11ec29d04be 0x15a4002424f9dea) (w 0xafe36a83b484bf 0x12177c6e70009 0x29a400243b58dd2 0x135e36f800487e3)) (q (w 0x12270c6d50ae1 0x1bdc00244e58de2 0x13d62b2800489e3 0x1227cc56d0009) (w 0xeac00244fb8dc6 0xebe1d780048757 0x121d6c3ad0009 0x1b54318450196fa))) (q (q (w 0x141e5e180048a07 0x32e2284cc410009 0x3314002450b8daa 0x14662c880048a1f) (w 0x1228dcc790009 0x349c002451d93b2 0x14ee5df80048a73 0x122a0c6d5170d)) (q (w 0x1b5471045479c16 0x154670380048a97 0x337a041c0830009 0x389c00245578daa) (w 0x159636a8dfe8ac3 0x122b4c6d51cd9 0x2bc4002456d9b82 0x15ce6b080048ae3)))) (q (q (q (w 0x122becfb10009 0x2ebc00245839f8e 0x162e67a80048b0b 0x3d322c6ceb90009) (w 0x3d64002458f8daa 0x164e7f080048b23 0x122ccce1b0009 0x37c4002459ba00a)) (q (w 0x167e67380048b3b 0x122d9c6d51f85 0x422400245b7a0be 0x170666380048b7b) (w 0x426a2e4cc390009 0x1b5468b45cb8daa 0x176e7ad80048ba7 0x122efc6d51c59))) (q (q (w 0x28a40024327864e 0x179668f80048bc7 0x18aa093c1270009 0x1b5416b45e98daa) (w 0x17ee794800485af 0x121bfc37f0009 0x230400243bb8776 0x43636a810c8bfb)) (q (w 0x12000c0010009 0x1840024385870a 0x183e69d800480c3 0x1230acba10009) (w 0x2c04002461f9876 0x18ae78e80048c53 0x121c6c38d0009 0x78c002408b8116))))) (q (q (q (q (w 0x8ce36a823283c7 0x35a215dc2bb0009 0x61c00246318daa 0x65e0cb8004830f) (w 0x41a07fc6d501fd 0x7e400241078daa 0xc5e18b800483f3 0x12133c2670009)) (q (w 0xa4c002418d831a 0xa9615280048527 0x1201ac0350009 0x8bc00242cf859e) (w 0x4160828004845f 0x12131c2630009 0xfd4002403d807a 0xdf61be800487eb))) (q (q (w 0x12319cbb10009 0xdc4002435586aa 0xcce199800486e3 0x1211bc2370009) (w 0x172c01a40058856 0x2514622896a8857 0x387231ac9611192 0x18642d6463b84a6)) (q (w 0x59430c82fa8c7b 0x26a4385833885f7 0x35617d80d502ca 0x89406281bd0491) (w 0xbee30d822d0452 0x62c27d8ecd1921 0x1acc316859f0ac2 0xaac0f884f5067e)))) (q (q (q (w 0x75c0048b7f0c62 0x186401c8de71d46 0xb841a2418b800e 0x2b1c7d58e5b0136) (w 0x1c8a155c439047a 0x9cc2e38bfd094a 0x75c0f880090556 0x33c0b682291d46)) (q (w 0xcfe0c586ad0c32 0x33c356818b0555 0xcfc01b85c704e6 0x33c0b6822903e2) (w 0x12e401d40378c32 0xee52785cd0b2a 0x27ba0f8c02f13dd 0x5b401b82ab87d6))) (q (q (w 0x62c15540378316 0xaf42d442ab82da 0x124c75e82d30e3a 0x41c00585af008a) (w 0x105475e857107f2 0x18b4004833505c2 0x11635986b10d5a 0xda40638d030015)) (q (w 0x75c02283451d8e 0x2c8c0c586ad1d46 0x5b401b82ab019e 0x10d439040458c32) (w 0xd147638369018e 0x1ab47518045082e 0x33c0b680370316 0xde65482ab0c32)))))) (q (q (q (q (w 0x107a022c4c50109 0x127a042c56d0592 0x1841778dbb09ca 0x74c01b82810506) (w 0x1c3c6dd4061839e 0x82c3ed82d71c86 0x18414081d71502 0xdc30c81cf03a6)) (q (w 0x7ec1e6814280c3 0x16a4092818f0b12 0xd047548e2e818f 0x15b427c80c6819f) (w 0x18640b38e19075e 0xdc387870d0fb6 0x3a9447240c780c2 0xdc067873c824b))) (q (q (w 0x18430c81670456 0xde01b80c7024a 0x27ba063c72d0665 0x155c39e862d0c56) (w 0xdc064861915be 0xda4007403780c2 0x6fc56e406186de 0x3a8c56e827c819f)) (q (w 0x1a7c79741438c32 0x62e14e87370e6a 0x63e45a8dd511ad 0x414a0fdc70b1169) (w 0x94c19e427d852a 0xa7662186c2852b 0xff2155c53517e5 0x11e47cd42bd82a6)))) (q (q (q (w 0xc5c5d3855485a7 0x166c12f84f7179a 0x91c49a42ef870a 0x3dcc79543179146) (w 0x2184451844d08ce 0x94412388c5125a 0x24d4116823b04a6 0x111c79542519102)) (q (w 0x2182199cdcb08ca 0xcd611683331b1e 0x231219fc2351269 0x1e7c496833f066a) (w 0xd06383893a866b 0x3dbc49643af9286 0x24d411f8255118a 0x23921e6c3351146))) (w 0x17140f784b5078e 0x7be027861902ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666289266),(2,1121526064218751090),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,239478555724302879372056982676053456799775627191435274),(12,4624906896931827901477658102431880),(13,14966702233),(14,594278320992083023726576934944),(15,411078048925822023393198867443441444667426),(16,562165579976300144974562315531499812175906),(17,483383),(18,8191196629279070929041),(19,16712081601),(20,8043618172539943247899),(21,120960977551514),(23,1581239),(26,1826930),(27,12550791327),(29,5030587292675104855242970202488967),(30,1116993324646858866),(31,1071953480082743435),(32,8191070527389523124363),(34,7343088965789655503642497999257626),(36,65289410570967669760229511),(37,1053962173599563979),(40,1116998271308333089),(41,1121499123834839191),(42,71946493676246668789299004826024402958),(45,1121528260892934297),(47,1945608371244236832),(48,8412526042863006523531),(49,53199119357152700186869899),(50,122059616608403),(51,869297544030838929),(52,4462655047742924050855373231497355),(54,8855364983772758269967),(64,3579082724901046706193),(65,1121520564580049010),(66,6936818041062712983666),(67,12885844032),(69,14967087218),(74,36573585072016539659739153),(76,16644292638),(77,869297544500707496),(78,1974465),(81,264946674421302465400494309390),(90,1058470171944280203),(95,435807790716356108556700885127),(99,1076481819661426802),(100,824254949747802251),(103,8191142586083542483083),(106,824254949747744864),(108,1974479),(110,136904902590578),(111,8892357586302728216715),(113,8377647825138995449960361045000223),(114,13825917006),(116,297137347494716231541116469282),(119,136129065463146919049809389030130734678022),(120,9150666046528579223649),(121,23879015370789649801011222),(122,7748434236364347834515),(124,4219216619733198971018831429992583),(127,3894507404265225618779837653311510),(129,62870046285209169762017416),(130,9187496483181905231986),(131,1103501769634365555),(132,123616354638624696568184866),(133,264946977058585738679398121486),(134,16644489331),(135,127242468005662085500534803),(136,136903090692231),(138,1004398935513636999),(139,954879131560116373),(146,716152614362857526),(147,14295646322),(148,549711876443393898884088610950),(150,55011733035045336729772046),(151,87421711761561),(152,102815008792729),(153,999905230819901593),(154,8043645193034236928064),(156,64383048328715367900954771),(161,6457112614357624340626),(166,1059696320886729280101571313679),(167,4503237213220062389126429973667854),(168,842273746303803527),(169,716156463526002742),(172,932333094467477639),(175,2170443156859309945195031657848846),(186,120958292951208),(189,827016490425324027076103684110),(190,390660774542806199975480254115423709274138),(191,120410349166739),(192,131955220938833),(194,71032804635591001771557003),(195,8191327263356823527538),(196,100616925012106),(197,1085488469898657973),(198,120958427046002),(199,86444025976190901279784974),(203,1076463127560872050),(205,842273747377504394),(207,34156139261164601313984526),(208,67103537386355034053369998),(211,8191178614880561406087),(212,105563317993505),(219,8412557569709195894923),(220,118760679039123),(221,864778549764112448),(232,986388934379659398),(238,995415378242396298),(239,14508844018487257410486286),(240,981886983952629915),(241,999901933895303246),(243,32644945174223510810738702),(247,497706907821189598386637119542),(248,2031809),(249,34153888587224431340994577),(250,4746623636869502274452596613046304),(252,9187505468389987778674),(253,10469924892),(254,7637816838259187646497),(265,707149264002883720),(266,132506923581610),(267,68916999776635988869259406),(268,68916298710278198766231688),(269,80273610948663),(270,869294244489199649),(279,128655142576242),(280,58034933307062961994530849),(281,1121516168143847539),(283,1080992566382862450),(284,711652313672458273),(286,1121528261564129461),(289,87971601784974),(290,702614322790277145),(292,105563586428961),(295,9150296712870456139806),(296,100065759117345),(301,8781650092016235233422),(302,87971601817747),(303,14698569842),(305,842273747042017394),(307,120959232548978),(308,869298093518168209),(309,136901748514982),(311,711654512695975969),(314,166029410197518),(316,18943669410329915909079727572120764447),(317,29922832695026112912244742),(318,16712073397),(319,94018043199622),(320,98416089710726),(321,124804368777350),(325,14905419600110310195234),(326,92918531571846),(327,95117554827398),(328,99515601338502),(329,75264045004242751826755698),(330,83569393803297),(331,8228040583872667443215),(334,67101286662874168466481248),(335,194621209362531),(337,11585361481450729627674),(338,70729097265501268822294642),(339,264946673646399610962581856273),(341,34155733468823776722993184),(344,95668787273862),(345,9187527997933735002286),(347,927828391099752463),(348,9187577549076723024078),(349,6936818045460558168178),(350,4503145590547870268886223091187766),(351,837768498751094899),(352,11806208973589243486237),(353,136903896244412),(354,24181431311140196295327761),(355,8855365002463449587776),(356,842269349062525062),(359,1058466319492538482),(360,128102769434758),(361,136354006147224),(363,67103426696852052970094707),(364,37887501117083326240176906832131121166),(365,136351656935452),(367,9187564047073396990128),(369,75264524646610818211381424),(370,8781708621217057087630),(374,1080966727188471920),(375,68916963063314918571360370),(377,990905181343809707),(378,310374409171451304110629795672867597443086),(379,475423383278404302773246763041),(380,27506087995559712257204238),(381,7637816825065451446305),(382,67102983871424687523389584),(383,596759038692817022555247984820),(384,810742502202146832),(385,901329760518984575619112189995),(386,1080967826968477808),(387,6715331001493094449206),(388,999917878626623694),(392,8855274878243026100282),(393,86446239720617418101612566),(395,819740897712545817),(396,122607828803737),(397,9150296712868308394014),(398,56826413324833400894414988),(399,8043618185727237677083),(400,932332544376094855),(402,8191286701821508427915),(403,102816619348082),(404,14698586266),(405,1085496718114914480),(408,75264044986223956881498247),(409,7121262955555670073398),(410,100059182276637),(411,1121499123834757255),(412,113259765194866),(414,83567246057496),(415,819684821210226717),(416,12214804534),(417,72846193346994698733568198),(421,279803768244540444497489870862),(424,2398346975798534291481),(425,297137346387844030374816833570),(426,117108257243250),(430,1058466323049865370),(432,942176),(434,124259512238194),(437,136352327688256),(438,72544183090809514660061227),(440,120406120915058),(442,67103463608377689448333345),(445,106114483224721),(446,71031291772857637833588850),(447,8781636564172909142130),(448,9150584960292863656033),(449,66498004475292510776819745),(450,120960977551474),(451,869297543829495962),(452,66496823744058005826723980),(453,986376289995858059),(454,1085498914386649202),(455,8892389113700082729166),(458,11585073224685896048666),(460,12215091228),(462,10200817688),(464,8191178614880561422481),(465,12765556771658043711519),(467,453134114898949621847144275996),(468,932332544376094859),(469,102816619585650),(470,100617327632498),(471,16644489270),(472,837769598330101906),(473,14497005682),(474,134154512908402),(475,279798327561762288056119066655),(476,8634076146574324023435),(477,8412701686545599586418),(478,8117346603139205382289),(480,16644784218),(481,1080950779504238625),(482,128150416794022560659816468),(483,122059280818311),(484,12987016787981637378080),(485,1085496716772851885),(486,100059182276625),(487,117269494288334069109948482),(488,8633918500243380584595),(489,106394327428013047157358624),(491,869281599702442017),(492,9150670558927856992456),(493,8670996659618042208395),(494,871582329921136333856434470944),(495,8117553794012576735366),(496,16711885004),(497,589330793994077819657841393802),(503,8670987650767372263578),(504,842271545871089778),(506,136903694917746),(508,1121528264315601077),(512,8080520683831348682891),(514,105563720712225),(515,8412557571358463312011),(516,14698569910),(517,136903291977842),(518,115462613950599),(520,999899731583770721),(524,9003002005453882687644),(533,2031839),(534,132505916514461),(535,1116979578671136801),(537,199027308986435),(539,999901933895213134),(546,19647258389713345988214801),(548,869290946961055897),(553,1058466322848080019),(554,16711778473),(555,12483739706),(559,19646778751849431402987537),(561,1067481769178652810),(569,279807093454649707523289243680),(570,8892389114799460065487),(571,986375740105891990),(574,549711572035007005252333518987),(576,7969777158547873931414),(577,986391134678147211),(580,8781677116362912309383),(581,279803768576604373966018437152),(582,1949810),(583,1468229558448218118),(589,564566551271195428713596698780),(590,70730351788226114403811475),(591,2031671),(592,111234457600773039487164461),(595,999919527357014173),(596,136904500150453),(598,589331095967368390921541992590),(601,16711819465),(603,104576031409769848825667615),(605,856711332602670283501880361034),(606,16711876722),(609,105563317084184),(611,57491443542417847953778846112267059206),(612,65289410557456870878118033),(613,12175328519691929477130),(619,134705409843314),(624,981901281160478835),(625,8670969634171181932686),(626,16712114290),(630,702645114417979425),(631,102815747006621),(632,16443416690),(634,14295916658),(636,14161174642),(637,134704335839346),(640,120410080493682),(641,1859699),(643,1017928977057505394),(644,136905037152370),(645,8191336272207292186739),(647,15168348274),(652,117108525703282),(653,136904366006386),(654,120411020378226),(657,936862535504150670),(658,14508844000472858901004305),(665,819741997962543137),(668,1121521666239438962),(669,999917876814176370),(670,10551830369978246414353),(672,1121516167875862643),(675,8338914711901907861618),(677,56221802904120042653270131),(680,124259512262770),(684,594283158134599380445175087246),(686,1425454),(690,56221802904120042653343859),(692,121510196109427),(695,15791237168294584082458),(696,136904365719666),(697,120411019862130),(698,102815948316811),(700,477896845173195353846318374943),(701,1058470170803527855),(702,134155586986098),(705,102816619225202),(706,1099002566443196530),(709,102816619479154),(710,136905036890226),(711,606657721495837988192770965619),(712,16712007794),(713,120407999996018),(716,128107802738802),(717,120410550640754),(718,1026941121899708530),(721,57124143269711187126960142),(723,68916963018270675221815443),(729,1062978718233084019),(731,136903963148402),(734,1121521664158572658),(736,124257096343666),(740,1121520564311597170),(741,2031731),(745,13825368142),(749,136905305153650),(750,86871888756769),(751,837770147750289523),(753,124257096065138),(754,1017933924591100018),(756,999918973641351283),(759,786487),(765,564557181948496937052292604018),(766,124255217016946),(767,247616118703174372530829410332),(769,1026942225773822109),(771,7600896314764337471503),(773,500915584819723041118006952914951292125218),(775,136905305235570),(778,842273747041992818),(783,136904365981810),(784,12483190842),(788,136904768684146),(789,136904365498482),(790,16040878255),(791,1917155),(792,981904029939548275),(793,999919528296235122),(794,6369256037378551627566080588136495),(795,86444025976190899132301334),(796,8191286724913870004366),(797,864770299802165273),(798,118760544657558),(812,911220587444230069240163860512),(813,13282196222757367775272),(816,83572547919905),(840,32947139713123221101887532),(841,6775032976425481501498788997750798),(889,123314123386405014953541657),(896,12550856851),(897,15975173134797290856473),(905,999919527893639322),(907,105563720744993),(908,47153494035810483368894497),(909,864777996719628321),(927,14351864145614343323654),(928,986375739971518560),(932,14942159955973048975366),(933,15089733908562725388294),(934,15089887040847405711394),(937,3547451),(938,14631223386),(941,16644177936),(944,54408008319310178454085665),(947,3481873),(951,120959232483488),(956,3449113),(957,3547417),(964,3023135),(968,3514655),(969,3547423),(972,14499591248083033849922),(973,3187043),(974,3187015),(975,819690869933482013),(983,3547439),(986,14647165200672710262850),(988,3383611),(992,932333094467453063),(994,3350845),(995,80273610948675),(1000,3547457),(1004,711649014735487006),(1005,80273610948710),(1007,15052993570294320398402),(1008,1080944184179867760),(1011,702641815480746012),(1013,1116972981198831736),(1017,3481935),(1021,810742502202245148),(1022,58034269170230913495998497),(1026,3383643),(1029,3514715),(1031,8412584596254762442891),(1034,34155991763780352463994912),(1037,586850375942205011821372760096),(1040,3579064710499651502097),(1042,12322785372643577421855),(1045,279806791223248854758038175773),(1048,95662813470735),(1051,12282355847),(1053,8892330556458291216526),(1055,134156593750236),(1056,11678310537),(1059,58035339135439730027274273),(1061,62871558931738411075223692),(1066,3383659),(1071,136352328040481),(1087,12953542816),(1093,118761148833927),(1102,6678442016945168629896),(1104,1026932878515363993),(1110,3894658446553275118810354003574920),(1112,13758734493),(1129,106114483216529),(1138,819735405792378934),(1139,264946673867810079443064709137),(1140,837749804301860922),(1141,864771402066083904),(1146,981864992377716826),(1147,12986944727088460570656),(1148,80273610948704),(1153,24181431311140196295327758),(1157,1292583126337929242),(1159,1099010266179010764),(1168,16711876789),(1219,8117382631936224346265),(1249,2031845),(1264,12322934001327489499206),(1266,31738103154494604124217358),(1267,16644964464),(1269,8781650092016033931406),(1270,58035339139943329654644769),(1271,2031798),(1272,3383583),(1280,10551947470165694996502),(1283,2031712),(1284,6420237140058287759494),(1286,8670969627573977489550),(1287,1292568830941724704),(1288,1117012018828288152),(1289,125358889861273),(1290,3383599),(1292,981886980193509403),(1293,7121163875264222076958),(1295,932345738918355079),(1297,131957033336999),(1298,1080943082252017745),(1299,8855148803293056737310),(1301,8892389113697934983342),(1302,16107618416),(1306,589328375662890811123247399054),(1307,106114214731921),(1308,1026937277300465809),(1309,8412670174545636294795),(1314,100617059246215),(1315,100615112966278),(1318,11806425149669892284448),(1319,9150584976239540502678),(1320,130304678666394),(1322,16644522042),(1325,70729060313450381449445510),(1327,10551947470165694996494),(1329,11142315338119512449038),(1331,105563720646689),(1333,100615985512590),(1335,122059818082454),(1337,8892357580805304279174),(1339,824246703410528401),(1340,10551974489564368805902),(1342,19647258443765338347929626),(1343,132506923630800),(1345,16712007833),(1347,1085498367852429514),(1348,19647258394216945615552526),(1352,3514721),(1354,1491040),(1361,2892123),(1363,3416379),(1364,53198639728292136364368008),(1365,120410416455834),(1366,29319845722916825407553568),(1367,3481903),(1368,34154552733070276633559054),(1373,125359158419656),(1374,10604142622),(1376,9150639005139001606187),(1378,14315123807345938333762),(1380,136351656951838),(1397,129361814882671981582589978),(1398,14899863727),(1401,19647258394225192422604814),(1402,120407261962387),(1403,3383631),(1404,98967590600800),(1406,3416411),(1407,8781650092566125289614),(1409,837755299443515453),(1411,16644915306),(1420,115462613680263),(1421,14508844000472858901004302),(1423,837756402579324955),(1425,2040037),(1427,12215058456),(1429,594283158134581366046397169806),(1430,3481969),(1433,131955691233424),(1435,19647110820272602746191886),(1440,7121280982050149761170),(1442,11142315338119445266446),(1443,15975704609030874193934),(1447,1116976274834137143),(1449,842273747645841542),(1450,1085492868750647503),(1456,8412715217139449544904),(1459,3481963),(1460,1071960626908471438),(1461,932341341543014539),(1462,9150512881256066572303),(1463,3416427),(1469,1080943079768596527),(1471,122059884912775),(1472,8412715218238961189014),(1473,4462655056206179551408873255616652),(1480,100616656593031),(1485,106114483200145),(1486,8191075032088930558091),(1491,1085496718115152076),(1497,1058470171944526011),(1502,9664618512),(1504,999919527894032538),(1507,27808651491856696322809878),(1508,18136064199188913963876366),(1509,1292566082363932698),(1516,104576031436796394391986205),(1519,29319698112917294823981070),(1521,10551803340134145040406),(1524,240188176272918688670088126495),(1525,29319845736440270149648410),(1529,29319698112943136233275424),(1531,12953321629),(1533,13577312604388730871887),(1534,16711876821),(1538,8191340772507713495179),(1540,106114214789265),(1544,136903963148469),(1546,86871620321313),(1547,5903647236803349586055),(1548,12953297049),(1559,1585386372356341792),(1562,240188176272882659873069162527),(1563,14161469587),(1567,128106930692230),(1569,999887088877969543),(1570,94904624852840169098043423),(1571,100617193595030),(1574,74961592125354319019557047),(1576,16175161566),(1579,74962293209729256813887688),(1580,15772401871),(1583,1116978473857425467),(1584,122060287369351),(1585,1076448282543308939),(1589,24181431293125797785845774),(1591,981886983818403975),(1600,134155184070813),(1604,36574175444396339576037408),(1608,1026919682631073959),(1609,75264487762133718606119112),(1612,132506923532469),(1622,118761349963929),(1623,125359158263965),(1624,8597155608787634299030),(1625,10551785325185745502233),(1627,106114684551325),(1629,264946673646399610962649014286),(1632,10201489432),(1633,16644685902),(1641,4464548965583463874585),(1645,1080962878159519856),(1646,106115422830746),(1648,1085496717712441545),(1649,29319845686869884500394006),(1657,111527207249060129654824974),(1661,134156593627341),(1662,1085492868750647441),(1663,136904500256972),(1666,129207381745837),(1669,12282192019),(1670,842273747780214938),(1672,136905372663977),(1673,7969754636150751019153),(1677,986391685037899935),(1680,8892393620597372199057),(1684,53199119357155448965939336),(1692,932332544577454225),(1703,68916963058801972490772634),(1707,123616834470152191827386402),(1710,12886392896),(1713,16175055055),(1720,34155991763778153507848224),(1721,8191178615430451503246),(1722,8191286701821508370577),(1725,116009685147786),(1726,999886538786586759),(1728,57128644878783260614418486),(1730,1491059),(1733,1080969473349263407),(1734,8781677113610308010119),(1743,11806208973589042167833),(1745,102816485294234),(1746,819754099772031030),(1748,120409073991837),(1749,87421308977176),(1756,29319845736440270149992480),(1758,16644571200),(1759,819741997224173593),(1762,62871485144761566481203340),(1763,8117414157133615882380),(1769,4827763193918320661489088323436598),(1771,711654513232846881),(1773,936862535503716487),(1775,8412715217139449528474),(1780,999901932352168093),(1792,999914579822821510),(1799,8781438389294415822982),(1802,117111881121927),(1804,102815075917971),(1807,1914088672081821738),(1809,130872971697813208642609166),(1810,1098998170074448028),(1817,128108004450454),(1819,999919527356768410),(1821,15704416362),(1823,999886538987937931),(1826,1026919682966642856),(1827,29319698112943136232964110),(1828,34155733468823776722681870),(1832,12322934001327489499150),(1833,2398346971400487747601),(1834,7600923336362504347663),(1840,837768498281513018),(1841,71939498793112749145948328),(1845,8781496958631842013357),(1847,810742502202261534),(1848,15704965226),(1852,648580475593957425),(1855,102816283992218),(1856,999886538719502471),(1859,716157561896435770),(1863,589330793994077818007768629386),(1864,2398328957001978265617),(1867,12322906976431257542726),(1868,12322906976431257542670),(1874,824246152782233734),(1875,100617260753031),(1877,824246152782291087),(1880,8191178615430451536017),(1881,999914579823091862),(1883,16175194339),(1885,106115422920864),(1887,6530908598401405993108),(1889,67103352927907749632868498),(1890,6494042137350181625991),(1897,8892389113697733558444),(1898,12987016787981905813536),(1899,12215107614),(1904,12765628834750780792858),(1915,106114617516192),(1917,134704335896755),(1920,1049460773465243854),(1922,3579078221848289452046),(1927,15772401839),(1933,842273746303697030),(1937,896308694488260742),(1942,995415926386376732),(1946,12953493664),(1955,8855419053355559501905),(1959,999912377041338451),(1963,12282093703),(1966,8191178615430451536019),(1968,7084252339176946802713),(1970,66800715464475091397607563),(1972,62129252737103),(1974,8412701702492075384986),(1975,12953313437),(1977,106115020087453),(1978,824254949747736714),(1979,8670969628123867521163),(1985,10551803340134145040398),(1988,13355924648408021327914),(1990,708167595791243854139286085654),(1996,12282380441),(1998,16175054894),(2001,8412557571359201657000),(2005,106115489980585),(2006,124806851911818),(2011,1012654900665982928595003260938),(2014,8670969634171383144587),(2015,1085463728873414798),(2016,68915671624569631903293594),(2020,8412557571358731853959),(2031,102816485359770),(2035,100617059377302),(2036,846779546028318867),(2037,1026919682631098536),(2044,225322920576877649162462814222),(2047,98967590600806),(2056,11806425149670160719904),(2060,23878056036510077672480790),(2071,10551749296938616569873),(2081,932341340804661275),(2083,16175055023),(2084,106115020071065),(2087,1116991675178483767),(2092,11584825526706189361181),(2097,106114684543129),(2104,122406174417886809864421391),(2110,297135835857880420980431011864),(2118,1121528264315543731),(2124,86441553765684210439553055),(2128,16107069552),(2130,8855491099955487432747),(2140,9187564047073396727953),(2144,10551893420373096783894),(2153,8892357580804700209309),(2157,1445717610041507888),(2167,23878683284360327426474001),(2168,132505916629165),(2172,80273610948723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2550710 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c07b808902a5 0x24e40f78cae87fb 0x14cc5fb892c83df 0xf3443081ef082b) (w 0x8b412883351146 0x946116841483df 0x2f4183838911c9 0x3ae11380eb016e)) (q (w 0x3ae0758e81060d 0x2240fb81530321 0x3ae07580f707fa 0x3ac05b80bd0579) (w 0xef44c38da481d7 0x7de021804d060e 0x88410b8aa902a5 0x36920a9c0c3130e))) (q (q (w 0x227449c82171a52 0x54c183821f022a 0x7dc075801b0186 0x24e40f7822d04a2) (w 0x24b419988c481d7 0x3ac451879f067e 0xc5c44040eb845a 0x94c49a415381d6)) (q (w 0x3ac4408f6f125a 0x3ac4408dbf02a6 0x3ac1e6886081d7 0x54e1bb82de81d7) (w 0x7be2be84e513dd 0x16920fbc5531a41 0x6fc112421f8c22 0x89e32e81f68443)))) (q (q (q (w 0xa6c1138caf0859 0x8fc00942278d42 0x1c34075423f91f2 0x39ba14dc02f04a3) (w 0x186c6ba42bd9dee 0x38fc62188ea85bf 0x1692183c61904ba 0xc5e07b8dc50972)) (q (w 0x130c4b183070c75 0x3aa199c22d080a 0x1864330870d1d62 0x8b414d84050666) (w 0x91612982448667 0x130c1228f6112c5 0xcce14d8333048b 0xc06180824b0ff5))) (q (q (w 0x436a19ac29b0e2d 0x167219fd01106b2 0x151c1b285fd0236 0xdde5d3893e8237) (w 0x134c49a8bf30a6a 0x2c6424389310c5e 0xd449c80eb0b5e 0xe1425f81ef04be)) (q (w 0xdda1dec5730b62 0x136426989310792 0x15cc2d883851272 0x8344f88813126a) (w 0x514075816d118a 0x97c2f5819d077a 0xdde0f7862f006a 0x161c24284cd092d))))) (q (q (q (q (w 0x16bc31983b50956 0xddc4728119023e 0x24e41c285eb00f2 0x2aec1bbc25f006a) (w 0x170c1d743b59272 0x2f8c79643af876a 0x14b467188c4876b 0x6744728dd303aa)) (q (w 0x24d41ae84530d5e 0x7bc12f80eb0c5e 0x5142b983770be6 0xd7601a83af0c66) (w 0x204c53f83dd1269 0x23144518be313e2 0x3ef40ea82cf1256 0x17cc075811911ca))) (q (q (w 0x18cc0a2857306ee 0xd741848f011262 0x46612f8035075e 0x2c4056874b0de5) (w 0x144428b86230a5e 0x1e3c4f887f31026 0xdf41da892a859f 0x24dc16790c11222)) (q (w 0x17cc075892f11c6 0x24c40a2848706ee 0x40425f835d0a3a 0x59c46281571102) (w 0x140426f81ef0506 0x15cc01a86330232 0x7bc3178935075e 0x46638c88ea8203)))) (q (q (q (w 0x4c47c825511d5 0x11e023819082cf 0x3c20f7cb231385 0x17cc76a4255906e) (w 0xc263fe88f8859f 0x13d21aeca670176 0x28ec1a14377957a 0x37e0f7861701be)) (q (w 0x1c2c1bec4bd01e1 0xddc06f88d111ae 0x165c44587d90c2e 0x148a06fc5a1023a) (w 0x243a1bbc0bb1472 0x1abc2c083af8afe 0x148c2958a390a92 0xed60f786171076))) (q (q (w 0x1c2c38381f90fd5 0xa340c482910fb6 0x222c08e83b50176 0x1af21dac1ef0b2e) (w 0x1a14290868b0a5a 0x29545318b070d5e 0xc8c5bd8a09097a 0x8443c78aaf165a)) (q (w 0xe441a343bd813e 0x35ec13f828d0312 0xbc08e86b3019a 0x258a066c5971116) (w 0x51420283bd06fa 0xd0c0b1888b005e 0x7bc30b850d03c6 0x2194153896a8313)))))) (q (q (q (q (q (w 0xa9e4b08945110a 0x279a0c4c1890ab9 0x185c1a18189097a 0xed4066859703de) (w 0x7bc30b834301be 0x61416e8e3a8313 0x7bc281870b12a6 0xa842e5826b030b)) (q (w 0x142c5338b1b03be 0x157406b8d8b0312 0xbc0a28343019a 0xed42cb888b0c2e) (w 0x3360f7809f01be 0x13d42cb87230b95 0x782066c0cd0b02 0x61206bc4e103c6))) (q (q (w 0x4a630b825f0252 0x1cd206bcb3301ad 0x4a406b81c91df6 0x35e44586170a1a) (w 0x178431285d51329 0x1f40ce80d70be6 0x204c1f280e700fe 0xb541508afd0ece)) (q (w 0x1e2c3c789f10846 0x294729845f0a4a 0x362c296855b0a7a 0x8e44458a47005e) (w 0xf941358efa80ff 0x1c8c25987271446 0x1fc42b83ff10ee 0x97c4f88f8c80ff)))) (q (q (q (w 0x21bc38587c903c6 0x8e403f8e9108ba 0x37c08e81450a1a 0x362c0b185970c2e) (w 0x10dc4a2407f805e 0x25ac0f982dd01af 0x25b4442886512d2 0x18e4357855d00fe)) (q (w 0x33441d85230a56 0xbc0a2850d076a 0x1fe0b1861701be 0xbc4b48437054d) (w 0x295416e8b06819b 0xf9420f8efb0e46 0x117c29284230542 0x6d448541299ca6))) (q (q (w 0x21a44318f8d030b 0x4a44378189886e 0x1ec03c80cd0472 0x15746c58a4709b6) (w 0x143435986af0d56 0x33625f802f0ab6 0x4c43784db0311 0x172a094c4bf0a1a)) (q (w 0x254a0c4c1e304d6 0x78671d870b14c6 0x429435f865906a5 0x13d42428b550932) (w 0x7bc13b852d03c2 0x23a417c88f483c3 0x6240f084dd09b2 0x143422f85250542))))) (q (q (q (q (w 0xefc25f86170ab6 0x1f245578b2d1d22 0x1d9c073830b13e2 0x14b4052853d0f1e) (w 0x156c0948e5306ae 0xbe406b40e78c2e 0x25a426d80a512c2 0x143407388eb10ca)) (q (w 0x12fc30b802f0ab6 0x96c294802f14ce 0x222c0b1807f019a 0x51408e80df0b2e) (w 0x61450040d78c2e 0x1c2c2de8a5481cf 0x299c40687930626 0x12ea094c1ef005e))) (q (q (w 0x156c2ec802904e2 0xa409489528053 0xbc533855b01ce 0x1c1c31589a28053) (w 0x4a6317899b0e16 0x29545b485c91921 0x39c01489530e16 0x7bc2ad802f14ce)) (q (w 0x2dac0378129080e 0x1ec03c834d0c5e 0x33470784db09ba 0x157408e85971116) (w 0x1fc25f816301ae 0x7bc0a280df0c2e 0xa403a8a468053 0x1fc2cb888b023a)))) (q (q (q (w 0x266c07389528053 0x514286870b0312 0x33627a86170ab6 0x288c392838106c1) (w 0x165c4458617019a 0x153420284f50b02 0xbc2948a390a9e 0x12fc0b1861701be)) (q (w 0x1e426d80290176 0xeba014c1ef00fe 0x33630b850b020e 0xaca06bc381140d) (w 0x35c391872709f6 0x185c06684f5090a 0x1acc35581ef1116 0x136c26e80790052))) (q (q (w 0x1fc2cb811d09a2 0x4742cb888b148e 0x1bc03c82008053 0x1fe0f7837680f3) (w 0xa2066c1cb1c6d 0x8fc3ec40298b42 0x37e0148d8481af 0x1e611680790e2d)) (q (w 0xa406f85970765 0x1bc42584848053 0x28e405d807f09a2 0x8c22b40bb83de) (w 0xa60b7802881bf 0xa42cb8d850765 0x41e0178d848053 0x208ec1ef101d))))))) (q (q (q (q (q (q (w 0x3d94102412989c2 0x30640b94185811e 0x2a0a0c4c02f000e 0x58414741e18cbe) (w 0x7bc67f8ec283e7 0x8fe0f784848473 0x284a12dc1ef14e5 0x7bc55d427183de)) (q (w 0xa3e0f785a684ef 0x42153c1ef1469 0x7bc007401183de 0x2e0f7800a801f) (w 0x14e2159c1ef1925 0x7bc301430b83de 0xd0e0f788a08627 0x36321a3c1ef195d))) (q (q (w 0x7bc5b0434d83de 0xdde0f78dde86a7 0x3e8a1bec1ef1cc5 0x7bc7e0438183de) (w 0xebe0f78fc88723 0x16721d9c1ef1701 0x7bc24d43b583de 0xf360f78fea877b)) (q (w 0x101a1eec1ef1a9d 0x7bc1dd43fd83de 0xffe0f78f6c8777 0x315a0dbc1ef036d) (w 0x7bc67e440783de 0xbd60f782f4882b 0xb6200cc1ef0031 0x7bc72242d983de)))) (q (q (q (w 0x10d60f78a38882f 0xf6a21bc1ef08e9 0x7bc24443db83de 0x114e0f784ac888f) (w 0x7e2198c1ef0661 0x7bc14941f983de 0x115e0f790d28527 0x85a17fc1ef05fd)) (q (w 0x7bc2fd421783de 0xcae0f7832a88bf 0x182232c1ef0951 0x7bc177406183de) (w 0x8660f7821885df 0x2a5208dc1ef0235 0x412415e41ef805e 0x9aa132c2650892))) (q (q (w 0xa6614c82bd875e 0x25da1d7c4d107c1 0x11b41d144498482 0x410c46543a388de) (w 0x11bc23683a30bb2 0x1216387897888eb 0x11264ae84491195 0x12263f989e112ed)) (q (w 0xa9e0698495054d 0x12f2249c6010565 0x1c1c4bc449b8616 0x126e24d84a59302) (w 0x139425e8cfb07c1 0x12a46b180008953 0x25e424d87071302 0x176c1f244ab806a))))) (q (q (q (q (w 0x12ac242892f0756 0x112417c43e5894a 0x156428442f99196 0x12ac2938453086a) (w 0xbe2256c03512e6 0x11bc236809f0196 0x25d4242892f005e 0x25cc1f289470936)) (q (w 0x11240a280e68197 0x16fc0c385a91196 0xbc237846d09ea 0xf944a38485125e) (w 0x61e01a849b12ea 0xbe61d684f90815 0x24bc08880cb0f8e 0x14ea205c973090a))) (q (q (w 0x137426787c707c2 0xd4357840b095a 0x25cc242892f0222 0x29ac4654187830e) (w 0x202c2ec83a3033a 0x1f1c33a80cb1066 0x61c4bd822f05ba 0x251c237847108da)) (q (w 0x44424d897507ca 0x32e4b98485125e 0x6744058aeb1151 0x5bc0648475019e) (w 0xf944a3802f12ba 0xd44b9849b12ea 0x1632064c485125e 0x108c78784330d16)))) (q (q (q (w 0x202c0a28b670ade 0xe8c0da80e71012 0x11b406488cb0892 0xf944a3802f08de) (w 0x245c01a849b12ea 0x326242892f0196 0x33e01a8f0f045d 0x245c06780c90f8d)) (q (w 0x121449781110196 0x2022064c4a512e6 0x11b423583a30912 0xf944a3849b12ea) (w 0x32e255897d0192 0x2bf42ec819d14d5 0x11ac4bb89e10fe2 0x126c4ba846f08da))) (q (q (w 0x232c255897d0192 0x32e242892f0196 0x16c42dd84bd1301 0x4bc44382950556) (w 0x6ac46588a912ee 0x2bf42ec83a3033a 0x32c04f85170fe2 0x25f41f289470192)) (q (w 0x11ac24d89750956 0xbc4ae846f08da 0xc92064c485125e 0x1c2c4bc40cb8c36) (w 0x4be2149058819f 0xf32064c0cf0191 0xd2067c299066e 0x6cc1074187810e)))))) (q (q (q (q (q (w 0x51c7db41ab815a 0x38fc47542998192 0x425442ab834e 0xaae1d082aa864b) (w 0x83a1d0c3691d89 0x158c11f43a3941e 0x102e0eb8d7c87cb 0xce205ec0bd0455)) (q (w 0x10a627c85af0922 0x10ce35780d10699 0x29da09cc5670271 0x3262224c25904ba) (w 0x110420f438f871e 0x116c1fd810888d7 0x9aa084c2c11b3e 0x172c6c287270596))) (q (q (w 0x1cdc20e831502ea 0x5d62f98443083e 0x14bc47b80211025 0x16c437985b902ea) (w 0x3244cd89b311fa 0x14b436789c68043 0x1d2c0108e471c92 0x6c00a84c51122)) (q (w 0xfbc1708b53138a 0x6dc20b8a511cfe 0x23f439d8fff0722 0x34344d4899b0a06) (w 0x23c5c140158192 0xf842df860d0886 0x1c043ed82cb0e4e 0x343418c833704d6)))) (q (q (q (w 0x5417088308043 0x34340108fff0722 0x6cc0d78953116a 0x26a438d81b5034a) (w 0x184401788d71336 0x6742e58d850c32 0x861c782fe802b 0x23e1b285e30501)) (q (w 0x1f820bac4351eed 0x293a0d2c1d903b6 0x342c51641b7824e 0x10a426c83528583) (w 0x28b485083ba85ff 0x55c1d942c18582 0x186c62c822e862b 0xcde116825c8633))) (q (q (w 0xc0e26283031f11 0x5541d685db07d1 0xbe40db415593ce 0xeb401a84f902d2) (w 0x1134134415582aa 0xbe60278346836f 0x1d2207ac4f901e9 0x3243a5438f8192)) (q (w 0xece06485fe8723 0x2b121ddc0c90f69 0x3243ef43ef8192 0x10760648798882f) (w 0x41c2214c0c90e7d 0x324348446d8192 0x156064805488df 0x38a238c0c90de5))))) (q (q (q (q (w 0x32400b40e38192 0x11d6064907c802f 0xf3a0bec0c902f9 0x32407743cf8192) (w 0xb2c2c58a2c8193 0x3be27283050e42 0x428681e31459 0x3bc2db85cf0116)) (q (w 0x3be0178a2c8117 0xed2182c0010b6d 0x1741064485834a 0x1e4c3bd801714f2) (w 0x188c5a7881f0fa2 0x17cc11c893f112a 0x2f040a2817102c2 0x24144dc83b50bd6))) (q (q (w 0x16c4160825f006a 0x5e120820b0ae6 0x204c0c181ed0c45 0x32cc3c689f10ef2) (w 0x9041f9814b06a2 0xeac0b883ec80bb 0xdbc2a88cda8297 0x3e4317855d06d2)) (q (w 0xbd427e84d300da 0x1814177835310e6 0x16bc4c784871042 0xf1c0b082711632) (w 0x73445c805d112a 0x82c1208017033a 0xdc44d680ef12da 0x52c49f85730b62)))) (q (q (q (w 0x5e01a825f16fe 0xdc400b840b11b5 0xf843144017806a 0x22542118cd313aa) (w 0x3bc4b6815d1a36 0x12142cc8bc1135a 0xd412f85eb0be6 0x69416087e10b26)) (q (w 0x31c1bf405d802e 0x15740428da300c2 0x21cc10f848701e6 0xf0c0b9808104e2) (w 0x18544c7805d11b6 0x164c25f84db0be6 0x17c42f58bc1028a 0x5c0d284850fc2))) (q (q (w 0x3bc4b68035135a 0x279a00bc2c104be 0x5e00b899f0116 0x148a02ec6b3054d) (w 0x37a036c0390062 0x184c271408187aa 0x22e0068188810b 0x310a063c6b105c9)) (q (w 0x27b442340df8c32 0x3ce01782aa81df 0x7207cc02f1681 0x150c431401d8d6e) (w 0x5ce26d85008297 0x18bc30f80f1140d 0x1c04289eb0d56 0x5cc12f807109b6)))))))) (q (q (q (q (q (q (q (w 0x184c12f83530c26 0x1e4c31b408589b6 0x152a0b9c625103e 0x184c2f881838052) (w 0x21426d800d000e 0x16b41f085ca8313 0x2aac194802907fe 0x136c30981db180a)) (q (w 0x6260c48029810a 0x12440d084b1043d 0x686309856904ee 0x184c0d081830bcd) (w 0x21426d800d000e 0x2bb40c480710052 0x17c420480298c26 0xe12042c4db0c26))) (q (q (w 0x1a1428184530c02 0x136c30986af07b6 0x1de042807100ee 0x18bc0c1cd850235) (w 0x2140ed802900ee 0x1de12f85ea8053 0x21606986b30699 0x34e67989e50d7d)) (q (w 0xeac2c182bb07cd 0x59418c83388313 0x6960b8834c8343 0x1fe405080ad0a89) (w 0x17dc1e7841d0852 0x194439040a18bea 0x14d40a741ed9ae2 0x186455e8034843f)))) (q (q (q (w 0x304430684648473 0x128c07442a7889e 0x116c22e83c9077e 0x168a074c7c91026) (w 0xd1c0c542ab828a 0x14fc1e7418b889e 0x185c2e980348577 0xb960d784288583)) (q (w 0x3ffa177c73b2171 0x22d421682ef054e 0xa9e01a870b0b96 0x21ba177d0a10069) (w 0x17cc2fc82ef054e 0xa9e01a870b0c46 0x2c40a380a1098d 0x23f400a820f041a))) (q (q (w 0x131a050c5310e16 0x28217ac20f0162 0x207c4098793100a 0x8e401a852d054e) (w 0x5416040a18582 0x3ffa153c0350e16 0x103c4a94329844e 0xca41f38393073e)) (q (w 0x2ef47df842b05aa 0x2cc0a2855d1fce 0xa9c5ef820d013e 0xd438582c10472) (w 0x189c40f87530f26 0x15ec0978952854f 0x27142ae86db097e 0x2f6405985d50bae))))) (q (q (q (q (w 0x5445a818f0bf2 0xbbc153870b0a06 0x204c3c98753100a 0xd40508627103e) (w 0x61c16082390c32 0x11420740a1805e 0xa5c4a989c505aa 0x85c5b48e6b018e)) (q (w 0x157404f873b1ffe 0x15747f3827d0166 0x2f7c10680b3028a 0x2154215886f002a) (w 0x204c3c98753100a 0x1adc1e48535103e 0x1c2c16082390142 0x544104045806a))) (q (q (w 0x1c2c1608239008a 0xa1c2184045806a 0x17dc23880c90f8a 0x1e741f740a18292) (w 0x1454289848f0982 0x284312881315ee 0x5e422e845906be 0x6ac52f82110292)) (q (w 0x16e42da87d10f26 0x2fea050c5351e0a 0xd8c1af865b08de 0x1af418680e8818f) (w 0x1f24063845b0d7e 0x83c24789f10006 0x10742e8879d104e 0x3a6447b862507de)))) (q (q (q (w 0x207c42285150a26 0x16e42da80a10fee 0x11bc35e40038a6a 0x2863fb88451d2e) (w 0xfdc0bc8a010861 0x1f443c9845b08ba 0x1e2410640a18142 0xe4432d81af0d7e)) (q (w 0x28414282890532 0x1e743e28827091e 0x17dc1e78471083a 0x14d42dc85b50bf2) (w 0x28600180b1015a 0xfec393890d0c15 0x2cb422d845d07ee 0x207c40c86510fa2))) (q (q (w 0x16c40508625102a 0x131a063c5350b72 0x1e32097c6251546 0xe5c087c12b021e) (w 0x10a43a6820d0abe 0x17dc1e784710192 0xd7c47e8015025e 0x2b405880c706c6)) (q (w 0x1c1438585350006 0x2a1c4e240c78b72 0x4ae25f8503138e 0x2bf43f985d91d2e) (w 0x8342af878b0f1e 0x17dc05680c90852 0x63e63585b9079e 0x123c0c781b305c9)))))) (q (q (q (q (q (w 0x63e2dc83cf0f3a 0x1fcc2898e990255 0x2c40a482110f1e 0x31c385873b031e) (w 0x8e4160802f030e 0x1c2c47e8045006a 0x5417a418f806a 0x204c3c9880511fa)) (q (w 0x8e40c78625103e 0x16e401a870b0582 0xa64106418f808a 0x4ac2eb41ab8356) (w 0x6ac3c58afd1dc2 0x31c385873b002a 0xd411c802f030e 0x63c29784710c3a))) (q (q (w 0x1c2c47e80450582 0x5601a8d85006a 0x54022c70b1335 0x26ca00ac611006a) (w 0x5601a80150e16 0x30fc2d58c370465 0x58c5228a830b8e 0x185c01a8cc10036)) (q (w 0x251200ac0150c22 0x10aa063c961036a 0x361401a4015802a 0xd8401a4015802a) (w 0xd1a00ac0150257 0xd9c533418f8b8a 0x2fc00541af86d2 0x299c3fe82f7022a)))) (q (q (q (w 0x2fe00d822d0e2e 0x6bc137857904c9 0x8b477b846706e6 0x10e0218198822b) (w 0x45411c8241030d 0x5409586190036 0x22417c8230822b 0x5453380b90e2e)) (q (w 0xbda0c3c01b0c32 0x299c0c381af889e 0x6c09580150e2e 0x4720c3c619022a) (w 0xcd40c3811d9dee 0x541168619006a 0xf320c3c1150036 0xd24100804d0276))) (q (q (w 0x2e4116803f0462 0x6bc38b8a670112 0x1c5c53380b916d2 0x4ac00a86190e76) (w 0xfe0c381150036 0x4742ee837308d1 0x541168619007e 0x6a01fc1150036)) (q (w 0xa6c5338717035e 0x5401a812b022a 0x113c38b40b98c32 0x5401a81150536) (w 0x22c41be41158c32 0x84c0ca804d04e2 0x45405f8157026e 0xfc00d822d0e76))))) (q (q (q (q (w 0x4ac14d8a670e2e 0x2e430c8015006a 0x18641eb84048037 0x5600d812b002a) (w 0xfd200dc49f01d5 0x286c6eb40358b7e 0x3aec3b0403f982a 0x8b460488a500ce)) (q (w 0x39840e0838680cf 0x19c7b98b9b079a 0x8c1168c09048e 0x13b2033c02f01d6) (w 0x8ec01f80671ede 0xa7201fc39d045a 0x3aa033c25d002a 0xfe01f802f0bde))) (q (q (w 0x38647438b9d11f1 0x2e606f80150806 0x2fe0b0808b0519 0x32da08ac1b7007d) (w 0x58460b411d845a 0x9c43068dc68257 0x55c109819501da 0x63c10440ed8276)) (q (w 0xa440458089032a 0x3b609d812b01da 0x3b414d81f9209d 0x8b401780eb007e) (w 0x113408e8379022a 0x39bc11a8af881db 0x9a41bd81158ff6 0x112c01f822d01da)))) (q (q (q (w 0x47451b8114823b 0x3cd2076c0ed007e 0x874076c0ed045a 0x584023800a822b) (w 0x55c04580d6808f 0x47607685dd007e 0x9c40c9802d0b59 0x540b08047012e)) (q (w 0x64416684608257 0x864791828e830f 0x4840c38011012e 0x1ac095811d01ae) (w 0x8b400a82030412 0x45407685dd007e 0x25e07685dd089a 0x1262e281610091))) (q (q (w 0x542e284af0b59 0x3b42ee803f068e 0x64a095c11d012e 0x8b408e812b031e) (w 0x25c07685dd007e 0x4740248346823b 0x177401f822d012e 0x3c06b404981da)) (q (w 0x2fc65840978016 0xb4205fc5c70e4e 0x540cc85ad005a 0xb404581f2805b) (w 0x171c39380bf012e 0x12409b8115045a 0xb607685dd007e 0x10ba024c4d507b9))))))) (q (q (q (q (q (q (w 0x3b401780eb0e12 0x13e42d7402d805a 0x540ac851f0026 0x2009c15d0486) (w 0x1f9a045c0db06e2 0x13e447c824b0c1a 0x147c00985af0686 0x4cc121807102b2)) (q (w 0x54016815d091a 0x46a009c22d007e 0x404581d70c5a 0x90c038802f0026) (w 0xfc00a8133045a 0xc02009c02d091a 0x3bdc0f7833b196e 0x3dbc0a0408b845a))) (q (q (w 0x86a023c009008e 0x36c62c862f0bfa 0x1dbc133808b008e 0x3ac1aa848d0026) (w 0x90c038815d005e 0x540168133045a 0x3afc8314013807e 0x4a023c1130022)) (q (w 0x4e01780eb0e1a 0xec43868571093d 0x21fc46980470506 0x3ac79a801301be) (w 0x90c038815d005e 0x540168133045a 0x171c6304013807e 0xfac00d402d802a)))) (q (q (q (w 0xb60b6802d0062 0x5431e86310b5d 0x5401682288063 0x6a2016c16d045a) (w 0xb4009822d01be 0xb40098404805b 0x5840218a66807f 0xb4009822d007e)) (q (w 0x10e38d89a8807f 0x10c2e3870700a1 0x4c0168405007e 0x15ac0e38374805b) (w 0xfe0098717002a 0x5401f80cd0611 0x11e0098717005a 0x13c0cc816304a1))) (q (q (w 0x1dc09e8271047e 0x182403c81cb09aa 0x8b400a803f0612 0x299c38b8405005a) (w 0x11da01fc0470026 0x23ac12984c31b56 0x2bd4016801311f2 0x11f2023c03f045a)) (q (w 0x14600a822d02ba 0x144116838b0351 0x11e01f8013008e 0x88c05b811911f1) (w 0x11c122824902ba 0x2bd40168013002a 0x1d02023c03f045a 0x11c0ea81c30232))))) (q (q (q (q (w 0x4c116803f15ea 0x93445e403f805a 0x32b42e3870506d6 0x91401f81e50242) (w 0x92406283390026 0x4c0f2824502ba 0x541168229007e 0x11e009824502ba)) (q (w 0x14600a822d0451 0x1c1419c407982ba 0x31465685c71362 0x794090804700f2) (w 0x9140ae8249007e 0x5411682250026 0x11e009824502ba 0x57402380b70451))) (q (q (w 0x8b400a82450492 0x8b403340478026 0x1c341aa4079808e 0x8b41838253067a) (w 0x11c22480eb0026 0xa540dd408b80f2 0xc1a04bc01302ba 0x25c04540b7852a)) (q (w 0x11c00a8e3f00f2 0x22e71f809680f3 0x5404580c500a1 0x3ec166805680a3) (w 0x6fc034405781ee 0x1a4199800080d3 0x1a6116815d012e 0x11c009822d016d)))) (q (q (q (w 0x25e0de83888117 0xb414185710035 0x24c04b82810892 0x540168041045a) (w 0x183422480eb0e1a 0x1e402880690116 0x66200dc047007e 0xd0c11f8271095e)) (q (w 0x8b419b88eb052a 0x54020802d0026 0xfc03c805100d2 0x8b4033801b008e) (w 0xcdc0b3401b808e 0x541108013005a 0x4c0d4815d045a 0x3a00dc0470036))) (q (q (w 0x12f201fc451089e 0x1c2c02140418b8e 0x217a021c01b0026 0x12f2023c0130036) (w 0x6c20285c70086 0x40a00dc0470026 0xc24027859b00ea 0x14045e083150626)) (q (w 0x540e6825f00ee 0x1c5c202802d045a 0x10e00d801314ce 0x5d404480010409) (w 0x6c11680150392 0x71409b80f4808f 0x6c016830907e2 0x13e0098717080a)))))) (q (q (q (q (q (w 0x299c0218443008d 0x6c0098717009e 0x4c38b84050a32 0x1462218382808f) (w 0x1f41ae80698002 0x724021800d005a 0x6c533804f0112 0x7fa006c0130e2e)) (q (w 0x1a203cc13b0876 0x3dc00c813d086a 0xb9c039800f009a 0x299c04480790086) (w 0x101438b804f0392 0x1a6116801b0026 0x12c21a813d0031 0x8fa025c04d01ee))) (q (q (w 0x4f405d807d8922 0x8140ff81850002 0x1d4025800f087e 0x11c03c8069001a) (w 0x10c02781c90112 0x1c5c202801b045a 0xc22006c01314ce 0x24421f831d0aea)) (q (w 0x101400d802d045a 0x10e0098a670e2e 0x344a023c41f0035 0x110c023404b82c6) (w 0x6c00987170392 0x12c40258250808f 0x4c5338405045a 0x13fc028400d801a)))) (q (q (q (w 0x6409e800d047e 0x134023807301ee 0x8b40e48079001e 0x299c38b84050036) (w 0x84a006c0430026 0x71403c8011009a 0xb4116800d0612 0x299c38b84050036)) (q (w 0x4e2006c0430026 0x13411f8011074a 0x7140ab81370992 0x24c18482710432) (w 0x299c021800d0112 0x4c11684050e2e 0x892006c01b005a 0x9240ae80b901de))) (q (q (w 0x4c1168015048a 0x6600d800d005a 0x6a40338253060d 0x3400c81310986) (w 0x3611680130036 0x96470c827f09dd 0x5471f802502da 0x23a401188e48027)) (q (w 0x97400a8e3f01be 0x4e009844904b2 0x41200cc69b0a11 0x121c31e401b8c5e) (w 0xc5c02b40238b62 0xbc7384025802a 0x10e0a2856e805b 0xff2023c2e10ab9))))) (q (q (q (q (w 0x109c22d404b83b6 0xcbc1b6832c809b 0x14600a8c50809f 0x3c3a02bca910299) (w 0x27c5ef4067802a 0x26c443b8b2b0a86 0x1afa034c0150b62 0x13441e853501d2)) (q (w 0xf2c747404d8f92 0x136434a9047086e 0x1cf2039c0150052 0x2cc5a24079802a) (w 0xf92045c99313a2 0x540e585eb0092 0x22e045895a8093 0x1042010c6a90041))) (q (q (w 0x740608015034a 0x5412a401d802a 0x5444584108123 0x29540da83c08127) (w 0x2de00a9046812f 0x67445e860900ed 0x2c7a03bc0150346 0x674383825f0e26)) (q (w 0x25c52a8077002a 0x104203bc20b0b96 0x28aa04bc01502e2 0x1a5441f873709ae) (w 0x10d457f823e8173 0x105443b40bb802a 0x108c2038445017f 0x20fc39b8ce109e2)))) (q (q (q (w 0x542ae86950172 0x22c3258f888183 0x2abc0608b071582 0x42643c5878f16de) (w 0x268c4e589930002 0x5482380d90aba 0xd6405980d28117 0x3364c989d50183)) (q (w 0x14d4066803d0ab9 0x26c44c989d51396 0x27542238068807b 0x118c39b4069892a) (w 0x21dc21184351bb6 0x274456088e714fa 0x17cc1ac80690d5e 0x16c40428beb0aba))) (q (q (w 0x222c0b8855b09ea 0x268c0788007081a 0xf44d8801513aa 0x1dc2e589ef0116) (w 0x1c12d406994aa 0x8fc27b8c4d07c6 0x1cdc67084f107b2 0x1aa434a80b9107e)) (q (w 0x22e00a8001208e 0x330c58382791335 0x15741ea808b0e0e 0x27bc06c8015208e) (w 0x20dc208408b8b96 0x196205cc0151352 0x279c38383591ed2 0x2e605c855c819b))))))))) (q (q (q (q (q (q (q (q (w 0x1f243838cc3019a 0x3363c789f1165a 0x1c1c66180b30171 0x22c05cc0cd041e) (w 0x27bc03b8a5500d2 0x202416e8e1e819b 0x1abc14f85d9160e 0x376c00e879b097e)) (q (w 0x14b4512853f07de 0x2fac64485f50bee 0x2142d8855b0aba 0x104404b8093081a) (w 0x5438389b313ce 0x172c383899b1352 0x1dc52a80690116 0x101a00ec9ef019a))) (q (q (w 0x1a600a869519c2 0x3384034852d05b1 0xa8c1b24069802a 0x2a9c034862f160e) (w 0x97c059820f0f16 0x54823855d1986 0x1034140836480d3 0x2162f2802904be)) (q (w 0x1a435580730c5e 0x1a405c803c80d3 0xa0c7d682fe807b 0xa420680850c5e) (w 0x295400a825f007a 0x27bc00e80770b96 0xf600a821e803b 0x36f2034c17d041d)))) (q (q (q (w 0x15200ec00d003a 0x43a02ac7af04ea 0x6ac6ab855f0736 0xf3c20b80c90852) (w 0x2c409780a10bee 0x16e400185b5015a 0x1ce18889488007 0x2dbc1dd88390605)) (q (w 0x39c3c585f50dae 0x1de2628a01178e 0x1ab40a98837092d 0x2cc2d8855d0b5a) (w 0x13140da810b17d2 0x1b5c181408b802a 0x24e57e8b6f096e 0x24c3c590991f39))) (q (q (w 0x22c2fa83bb1072 0x26cc4378077028a 0x5435b870b1c76 0x14b429785310a6e) (w 0x240c0598f9c80ef 0x540da8e3b098a 0x8431085d300ee 0x741928503003a)) (q (w 0x1de05b855c8043 0xce2010c0210089 0x84192408b82d2 0xd640264021803a) (w 0x27c438590a111fa 0x2a440214093a132 0x19e033855c8087 0x174c31087110126))))) (q (q (q (q (w 0x12dc0a28f4e8143 0x544f888051402 0x125c5fe850a815b 0x16c400184750932) (w 0x17dc05688130792 0x14d42628c350bea 0x428471d89b311fa 0x540da87110e16)) (q (w 0x20dc2e9801d0c42 0x157404985d28007 0x1c4405086210006 0xe0228021003a) (w 0x2bdc40f87930d25 0x34a022c0151026 0x2524105860706b2 0xf8425e409392ae))) (q (q (w 0x400cc0190143 0x2c6001801d015b 0x187c154859707d5 0x405bc4bd0526) (w 0x24c066c55d0173 0x18bc2e4895300e6 0x18bc2e480b680e7 0x9e44e240938002)) (q (w 0x1fcc027817b0c9a 0x4264059878f155e 0x1cc1ea80930aba 0xcfc3288590809f) (w 0x2dc34584230aba 0x13c4c780050b6e 0x2c431785c90002 0x160018021003a)))) (q (q (q (w 0x260c4cf80c100cd 0x332027c99b1e8e 0x3d1c4c1899f0182 0x13c31785c91336) (w 0x840018005003a 0x7438580ac8007 0x72002c0031352 0xd6465d4021864a)) (q (w 0x2e2027c20b056e 0x26b4027855d0b92 0x18bc4d583610042 0xc4a68995000a) (w 0x166c28003803a 0x412010c01d015a 0x84002862f0002 0xb8a001c003003a))) (q (q (w 0x1613b85c30cba 0x854769830f0655 0x2c7c03440219456 0x82c4d988fd116a) (w 0x17cc304870b009f 0x2c0c161845680d3 0xab41f440738846 0xafc7ff87db02e2)) (q (w 0x24e0c582270092 0x22d458f8bcb1f05 0x1cc877886f0126 0xb7438580b30416) (w 0x157428180211c76 0x21ba039c015208e 0x10b40fb8b0321de 0x34444908fff0d42)))))) (q (q (q (q (q (w 0xb7403985c30cba 0x842ae870b1c76 0x1a400a90470a06 0x1574059862102fe) (w 0xc00a801d208e 0x17cc304804e8043 0x1142e1804880d3 0x1a429a8ed5009e)) (q (w 0x11c43e48108809f 0x3e0c5e48bdf13e2 0x13a458188b5163e 0x26cc10582b30092) (w 0x9ea024c06911fa 0xd8c1af86d9078a 0x5240bc81770846 0x81c0cf81e70fe6))) (q (q (w 0x1bc2798e510696 0x2c7c2f683b3097e 0x82c0ce81a3035a 0x14d438589b30b9e) (w 0x1be00a857700b2 0x105c1d983951aad 0x27c42758aa7009a 0x1bc10789030f16)) (q (w 0x11437683c90aee 0x11e424c85c3121e 0x45c034804f0092 0xafc2b18f991122) (w 0x173c388827d029e 0x428429a88fd1366 0x20dc3ed80b51c76 0x5fc00a85030e16)))) (q (q (q (w 0x2c7c0218172808b 0x17cc3048ed51606 0xaa41a240438a6a 0x17b4103807b007e) (w 0x9b400a81cb0112 0x3e640318563022e 0xafc030800f0772 0x2d4850827d0086)) (q (w 0x140c38588370fb6 0x29c43780150bbe 0x741058045013e 0x1c2c001817f0c42) (w 0x13ac265400f8042 0x39443f68ed50362 0x38c40f820f14c6 0x1544f88a1515ee))) (q (q (w 0x15740598359009a 0x42844d988fd001e 0x173c00e87110e16 0x174c00180210c42) (w 0x139418582b8801f 0x74010c01504be 0x841b08003001e 0x60a007c003003a)) (q (w 0xfe00780030a06 0x187c2b884f90761 0xbc11b89ef0087 0x3c3c022c1070c5e) (w 0x283405d4049802a 0x156080831e809f 0x27ba030c02f0201 0x17cc6174063815a))))) (q (q (q (q (w 0x27c44098019097a 0x27c027406993de 0x1a4817820f10c2 0x27bc01a80630d5e) (w 0x41c2ae805500c2 0x2040228049126a 0x2740068015005e 0x187c09180f8806b)) (q (w 0x27bc62c862f0ae2 0x11600a802f1b0a 0x127c024c60f08d1 0x9c24f404f8e1a) (w 0x1244f7404f809e 0x1560288107005e 0x24cc4158f6f05b5 0x24c449580490202))) (q (q (w 0x24fc0168035118a 0x41c04e802f126a 0xb6022804f00aa 0x29ba022c0150b49) (w 0x541144049802a 0x15600a822a809f 0x2dfa030c0150449 0x541a94063802a)) (q (w 0x1be00a837680d3 0x3802039c0151c65 0x547ae407b802a 0x24e00a8c588113) (w 0x104204ec0151d65 0x5407840a7802a 0x2c600a85e8815b 0x19205ac01505ad)))) (q (q (q (w 0x5417e4065802a 0x2ee00a849c8173 0xcc2060c01503c5 0x540d340d7802a) (w 0x37e00a8d7281b7 0x37a2071c0150b1d 0x5401d40e7802a 0x3a600a80f28077)) (q (w 0x2f2076c015094d 0x5402e40bd802a 0x176154855c802b 0x1572077c2af0ab9) (w 0x30c2ae40f185d6 0x38619180e08187 0x1572079c3230d69 0xc8c15840f58d66))) (q (q (w 0x3e6316855c81ef 0x159207dc3230a95 0x3a9c2ae41038646 0x4267d5855c820b) (w 0x1572085cf750ab9 0xc8c52d410f9fd2 0x45619188408227 0x157202dc32300b5)) (q (w 0xc8c05c41178336 0x46619183d08173 0x2ea08dc2ed0ab9 0x120c2ae40bb8646) (w 0x48e19182a4823b 0x1572095c3230901 0xb242ae412f88be 0x4ce0a1855c8263))))))) (q (q (q (q (q (q (w 0x157206ac0d50ab9 0xe842ae4037806e 0x5600a855c826f 0x1572048c0910ab9) (w 0x20dc2ae40b7816e 0xbc11b80428273 0xbc04083408277 0x24fc1ad80d2827b)) (q (w 0x4f44a180271276 0x24c49885370152 0x984430893500ce 0xd446280eb005a) (w 0xb6040802f127a 0x27bc6c280270275 0xbc01686690c5e 0x640108000804f))) (q (q (w 0xf845fe823e8033 0x11ec249402d8a82 0xd403e8044806b 0x1334034403587c2) (w 0x10a01ac03508f2 0x1422021c571211a 0x1f3c3458a91059e 0x1632022d01108e6)) (q (w 0x11421185b71036 0x234446d88cd008b 0x8419240699192 0x9c00e809880fb) (w 0x4ee0568a068153 0x31ba07ac0f500f1 0x5ac05e80db81b6 0xf9c08f80fa817b)))) (q (q (q (w 0x27ba08fc16f14d6 0x5ac219413b8276 0x4ee4f780a90276 0x29f209ec0271b79) (w 0xea40ce81bf18be 0xb7418c816f024a 0x2044f38a5506b2 0x4f458385cb0152)) (q (w 0x50607a813b13de 0x284401d84e700d9 0x2140f2825705a6 0xc843e0888b1c2a) (w 0x1c004816b01a2 0x18bc05485cb0282 0x36400689ef0276 0x23e40b282fa8013))) (q (q (w 0x91201dc22d143e 0x7f406280e901be 0x56c16f406d845a 0x2161168249048a) (w 0x243178d850085 0x21a068c0d90126 0x15ac3ed40df804e 0xa4088870b006a)) (q (w 0x3440048093006b 0x2fac15d862681d3 0x51c06486db0852 0x1ee45488a01188a) (w 0x3263e487cf13e2 0x11b4553839b1889 0xfec00f828b0f4e 0x109421380c9149a))))) (q (q (q (q (w 0x13a453e80af0156 0x266c50c8ff91122 0xb447e89b31352 0x1c2c1ac82dd00b6) (w 0x2404090a11c76 0x188407a809301a2 0x7e55e80e901be 0x3440888029011d)) (q (w 0x7c049862f0012 0x1fc54883d2811f 0x16c42ca83af0f7e 0x146c1c984bd0c6a) (w 0x18bc07a861f0ae2 0x24c00f822f11d6 0x9c00480d10222 0x1fc0a540ab811e))) (q (q (w 0x16c42ca83af03da 0x139430f851b097a 0x8bc47489570c5e 0x25341ac80090222) (w 0x7b2057c0f512ae 0x244d588710a86 0x21a404f8ff88193 0x7b429685430a46)) (q (w 0x32416e800901ea 0xebc03f81f501ea 0xa0425e85b10b2a 0x187c2b8851b075a) (w 0x18bc004811109ca 0x24c00f808f015e 0x3d4055835901a2 0x16541d7807e8193)))) (q (q (q (w 0x1fe30f851b097a 0x239c0aa88730fc2 0x2bc06489cd133e 0x44407a808f0156) (w 0x24c317800901a2 0x289c0f6408f803e 0xa0425e807f0b62 0xd642728571075a)) (q (w 0x23c46488db11a2 0x444013862f003e 0x3d4049800901a2 0x17a00fc0d9001a) (w 0x6e45a38a250b62 0xf9c04f80c50a82 0x5bc08f803501f6 0x42844d4896906b2))) (q (q (w 0x7c07a80270e16 0x240498d850222 0xd40218008806b 0x9ca021c0930c5e) (w 0x318c03f85c7037e 0x5bc09284bd0752 0x20401380790bc6 0x10c0048111003e)) (q (w 0x36401a80930c5e 0xb7c1d38d388013 0x22406581670076 0x287c042806d03d2) (w 0x7c00480eb045a 0x2312004c081004e 0x204013892d007e 0x404001401f8012)))))) (q (q (q (q (q (w 0x204013892d118a 0x3c55e40358012 0x7c06f80270012 0xee0048018803f) (w 0x7201ec25f0079 0x7c01388c90076 0x3c03480a88077 0x19c00f80350076)) (q (w 0x258201dc009004e 0x244af80c70146 0x840664043804e 0x7431780090b82) (w 0x7c01a803b004e 0x15f4000401d8132 0x1e407c827d016e 0xd4004801d09ca))) (q (q (w 0xf4021401d803e 0x258c4b582c71caa 0x9c007896d12be 0x7c01a80090076) (w 0x1a446f4035803a 0x236c46885351912 0x7401a88c9119a 0x760048027003e)) (q (w 0x13200fc0910219 0x7ec57b84491cf2 0xd641588fd1d2e 0x27c01a80231c8d) (w 0x2d4262812114d6 0x8e0b7807b1336 0x5bc0bf81d10265 0x38ec0118952806b)))) (q (q (q (w 0x30c0c085d30e16 0xd405a812114d6 0x1c4406f807b07d6 0x4e40048067003e) (w 0x7e6c2801d02de 0x5bc1f580350169 0x4282011c0090272 0x354011401f803e)) (q (w 0x7c00e8081126a 0xf245818056803f 0x28542d881c3065a 0xa8431e8031033a) (w 0xfac01c8a6b009a 0x40c2e9895311fa 0x5bc004806501f6 0x492011c3590e16))) (q (q (w 0x1bc015856b00ea 0x8c06f403584ee 0x361400f85cb0e22 0x7e1b090a1003a) (w 0x40400080190035 0x7c4f780090102 0x2b4003810a8037 0x6c01080238342)) (q (w 0xee004801d003e 0x19c13e862f016d 0x8c01d803d8002 0x7400f801b0012) (w 0x8e12f809c8037 0x1144f7403b807a 0x204013892d1262 0x5bc011403d8012))))) (q (q (q (q (w 0x2db406d8a6a8047 0x32244e580d3013e 0xd640118cc30a6a 0x7c01e80ad027a) (w 0xf6004801b003a 0x64021c0f300f1 0x6c00f803d009b 0x5bc01d403d8012)) (q (w 0x13401e89e68077 0x6e004801f0036 0x74004803b140d 0x7c040801b126a) (w 0x6e00d8a06803b 0x7400f80090099 0xe41f5401b8036 0x5bc0328031016a))) (q (q (w 0x3400d401d8012 0x40200fc0770037 0x9c0078003007e 0xfaa001c0090102) (w 0x3e2e381e10256 0x6c01dc70b00f9 0x2a4004800312d2 0x2401d4003804e)) (q (w 0x6c054800311ae 0x29c47c4003801a 0xf840718cfa8077 0xe4031863d0bc2) (w 0x40c07d83eb14d6 0x2400e816f00ca 0x36142e5801f0036 0x24011401d8006)))) (q (q (q (w 0x7e00189ef003a 0x2e4429b80951121 0x29c383800b10de 0x268c29b815e8017) (w 0x2c1c005887716da 0x1440c68077085a 0x9c6de8cc30036 0x2400e800114aa)) (q (w 0x27bc001801f0026 0x1ec27d83e68017 0x4c05e875a8027 0x170416e841921de) (w 0x14403b8eb7160e 0x5bc661801b00f2 0x2c62f80090002 0x7c6de8a55140e))) (q (q (w 0x9c4f7801d0006 0x1f400d4003801a 0xe0048003003a 0x8f421c81090135) (w 0x10f400140098006 0x4e17480028017 0xa00dc2f10005 0x76c001401d87e2)) (q (w 0x8e0ec8002803f 0xa013c1d70005 0x104c001403983a6 0xfe0e48002807b) (w 0xa026c1c10005 0x106c0014057839e 0x18e221800280bf 0xa032c4210005)))))))) (q (q (q (q (q (q (w 0x11c001406d8756 0x1be0788002808f 0xa03dc4390005 0x141c001407f8882) (w 0x2165d980028103 0xa044cd050005 0x20c001408f9b02 0x24666e80028107)) (q (w 0xa04acda90005 0x3c6c001409b8702 0x29e2c280028147 0xa054c58b0005) (w 0x43c00140ab9fbe 0x2be1938002815b 0xa05bc7010005 0x185400140bd8226))) (q (q (w 0x31608b80028187 0xa063c3bd0005 0x46400140c982a2 0x33627780028197) (w 0xa068c11b0005 0xe3400140bb8176 0x306060800281a7 0xa06ac11d0005)) (q (w 0x14c00140db84d6 0x37e0cb800280a7 0xa071c1230005 0x43c400140e99902) (w 0x3c6097800281d7 0xa073c0e70005 0x4c400140f98802 0xde01b800281f7)))) (q (q (q (w 0xa080cb530005 0xaf400140cf819e 0x42613180028207 0xa076c0ed0005) (w 0x5c001410b88d6 0x4360c48002802f 0xbca001c04b0005 0x12e03180ed0c12)) (q (w 0x143c00e80150ae5 0x19c317802906ca 0x844f740159b0a 0xd9200ac0151b0a) (w 0x5431785cb00da 0x17406d401d80ce 0x8c05583cc8043 0x1bc06780fb0202))) (q (q (w 0x5400e8021008e 0x1c2c08287da80bb 0x17403280d50046 0x7c062406f802a) (w 0x1bc029809b0216 0x5400e805d0042 0x1be077813680bb 0x18bc00e805d0105)) (q (w 0x1faa00ac01500ce 0x11c004401d8076 0x1c0c09a40098122 0x13146dc881f011e) (w 0x39c43aa8b270792 0x3a421185b101ca 0x10400085b7097a 0x139430f855b002e))))) (q (q (q (q (w 0x3d4033862f1b0a 0x544f780091dae 0x15c401e83048003 0x19c31780011b0a) (w 0x344f7801501ea 0x81a000c077152a 0x4240784009868e 0x414045801d01f6)) (q (w 0x172c060806d0a1a 0x33c07d401d8002 0x1fc056403b808e 0x1bc05a40118022) (w 0x17c162805310de 0x1314085807f033a 0x235c4cd8fff0a6a 0x19c38585d31c76))) (q (q (w 0x9f4008803b01a2 0x7407a80150042 0x341b080770002 0x1b403380dc8023) (w 0xdc000801d0022 0x4602580948003 0x56011801f0fb5 0x7641484a10515)) (q (w 0xa00fc02f010d 0x2ff406b90f908aa 0x2dc281808507c2 0x1a740ee85b28043) (w 0x43e408180130112 0x108c07f4013816e 0x514029805f0ba6 0x4c003801b016a)))) (q (q (q (w 0x405b802f0042 0x2af42e58d852142 0x2003c0010086 0x2c1fc40138086) (w 0xcbc15080da8017 0x86029806505aa 0x40c011c07501c1 0x1408580fd0056)) (q (w 0x4420a82d504da 0x4541198563065e 0xbc06d809d0542 0x84000800f016e) (w 0x3d5c01140218002 0x9b400280fd0056 0x8cc2b18011082a 0x8440a2800f013a))) (q (q (w 0xbc01087ad0f22 0x36c08a80b70166 0x1c2c1a7835710de 0x46c28007003e) (w 0x1c403588ac800b 0x5c40b187db007e 0x3ac0814021805e 0x2741198569002a)) (q (w 0x36c08a80050042 0x1c2c1a7835710de 0x3614003801f016e 0xb5402f40058002) (w 0x14c54481df0846 0x7ac1074015828a 0x5e445a87910c46 0x2cdc57980110f5a)))))) (q (q (q (q (w 0xa841199019065a 0x3c44880db013a 0x14711881f002a 0x2cc38580b71352) (w 0x46c28007003e 0x1655e85cb0ba6 0xfc00440078126 0x26012826d00c6)) (q (w 0x5240a3838f0039 0x2bcc58d82b5077e 0x224415080f71562 0x26cc388805b01b6) (w 0x2dc3ed805911fa 0xd6471188450222 0x1384004400f938e 0x11fc0468549027e))) (q (q (w 0xbc016800b00b6 0x46c280b70222 0x21bc00280290a82 0x7c007809f014a) (w 0x405b87db000e 0x146c281110e16 0x2af42e5800501b2 0x3240514005801a)) (q (w 0x361405b8eab14d6 0x2c413f4007800a 0x9cc06680110036 0x5bc02d8a6b00c2) (w 0x1e407980050172 0x2c402740098002 0x9c0268ea504e6 0x5bc02d80090072)))) (q (q (q (w 0x40038d850172 0x2dc7524007800a 0x3614088816f0752 0x3a92004c005000e) (w 0x444004803900ae 0x172c00280071b0a 0x1b4a004c051000f 0x311c397804900e6)) (q (w 0x5bc53583df006a 0x2f407c800307aa 0xe00280010176 0xc0b58f5700a9) (w 0x140048d85000e 0x140b780b48007 0xc2005c0010196 0x2c0b580550066))) (q (q (w 0xc00280010196 0x1a001cd850012 0x492001c00301b2 0x15c1ea80390192) (w 0x41c6c28003000a 0x27bc002c0190007 0x2344127848a800f 0xb540ce80c28013)) (q (w 0x2405983b70746 0x41ac80030182 0x43405982aa8013 0xd64004831b015e) (w 0x279c00180c10002 0x4c4051b7a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,46),(1,115),(2,16712032462),(3,15772270774),(4,9150666030035905003672),(9,16108044494),(11,16107061360),(34,616528598119379447088528351264),(40,1974507),(49,1548445),(52,5050914264794886889603940556734494),(54,12282388594),(60,238),(61,1581245),(62,136905372582002),(64,124258908299378),(65,136904365760626),(73,1925327),(75,100615448371297),(76,16644292638),(80,16711778418),(83,134155586691186),(84,12282282098),(87,12282151026),(95,9150670544632393170960),(96,12281856078),(99,8043591158639566766236),(105,132507191648370),(108,1974479),(111,131403921645682),(113,8633923003842873409583),(114,13825917006),(115,10738720925),(116,16376365213),(117,16175038637),(147,14295646322),(148,8154442781860782784658),(150,55011733035045336729772046),(248,2031809),(290,105563586494497),(355,8855365002463449587776),(419,14832697501),(434,124259512238194),(460,12215091228),(514,105563720712225),(606,16711876722),(626,16712114290),(647,15168348274),(654,120411020378226),(702,134155586986098),(710,136905036890226),(731,136903963148402),(791,1917155),(938,14631223386),(1017,3481935),(1042,12322785372643577421855),(1271,2031798),(1272,3383583),(1283,2031712),(1354,1491040),(1366,29319845722916825407553568),(1367,3481903),(1380,136351656951838),(1710,12886392896),(1758,16644571200),(1810,1098998170074448028),(1868,12322906976431257542670),(1883,16175194339),(1996,12282380441),(2144,10551893420373096783894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2550710 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x48608145015d 0x22005c0030182 0x16002800700a2 0x121c2d8851d12c1) (w 0x441286271d32 0x11409640098006 0xc03e801706b2 0x27bc07280010166)) (q (w 0x1a2006cd5d080a 0x3e001800100fa 0x3600684051592 0x24163807d1b79) (w 0xc06080010166 0x27c4409878f0fe6 0x144b1896b0016 0x20a004c405001a))) (q (q (w 0x2a2008c0030c5e 0x41ac832d0542 0x2fc36940158006 0x2a405782cb012e) (w 0x116c063834f06ae 0x38c21180630e56 0x29c1b2812901d6 0x3adc0698a070102)) (q (w 0x4400b807901be 0xc0368001024e 0x2abc3e48009002a 0x2c059878f13e2) (w 0x340608001000a 0x262002c4050006 0x160028405001e 0x2ba004c0e70489)))) (q (q (q (w 0x4a002c00502de 0xc03e4007800e 0xc00289ef000e 0x3572003c093000b) (w 0xc002850d0182 0x17e407483988017 0xd1c712400d8be6 0x3455684230b6e)) (q (w 0x2c1ac8a950eaa 0x15f425e85b10b86 0x1428680c109ca 0x18bc28780170002) (w 0x27ba000c003000e 0xc002850d0182 0x600280d90002 0x41168009080a))) (q (w 0x163428280a08003 0xc000807b0b6e 0x12f2000c00103e2 0x27bc00085c70006) (w 0x1b47cc8000800b 0x50006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h92 h95 h97 h107 h112 h115 h125 h126 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u123 := (R u59 Z3018 59)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2550710 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R u1 Z9 1),(R u1 Z9 1)⟩,Z719,Z1418,(R u126 Z2361 126)⟩,⟨⟨Z249,Z3923,Z249,Z249⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),(R Z2747 u125 125)⟩,⟨⟨Z406,Z4007,Z406,Z406⟩,(R u18 Z1082 18),(R u98 Z1943 98),(R u126 Z3010 126)⟩,⟨⟨Z587,Z4099,Z587,Z587⟩,Z1226,(R u98 Z2151 98),Z3451⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z771 u95 95),(R (R Z1499 u95 95) u125 125),(R Z2457 u47 47)⟩,⟨⟨Z302,Z3943,Z302,Z302⟩,Z917,(R u34 Z1811 34),(R u126 Z2794 126)⟩,⟨⟨(R u65 Z450 65),(R Z4028 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1126,Z2005,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z620,Z4130,Z620,Z620⟩,Z1264,(R u107 Z2211 107),Z3498⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3830,(R Z165 u2 2),(R Z165 u2 2)⟩,Z787,(R u126 Z1535 126),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z333,Z3962,Z333,Z333⟩,(R u18 Z982 18),Z1854,Z2886⟩,⟨⟨(R Z510 u66 66),Z4047,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1171,Z2029,Z3318⟩,⟨⟨Z647,Z4149,Z647,Z647⟩,(R u18 Z1302 18),(R u107 Z2253 107),Z3596⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3901,(R u1 Z207 1),(R u1 Z207 1)⟩,Z811,(R (R Z1653 u92 92) u95 95),Z2692⟩,⟨⟨Z352,Z3982,Z352,Z352⟩,Z1051,(R Z1899 u97 97),Z2947⟩,⟨⟨(R u107 Z547 107),Z4069,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1199,(R Z2088 u43 43),Z3378⟩,⟨Z667,Z1381,Z2309,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,Z723,(R (R Z1469 u31 31) u61 61),(R u126 Z2365 126)⟩,⟨⟨Z275,Z3928,Z275,Z275⟩,(R u18 Z890 18),Z1752,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z417 1),Z4011,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z592,Z4107,Z592,Z592⟩,Z1230,(R u98 Z2158 98),Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z775 u95 95),Z1503,(R Z2461 u64 64)⟩,⟨⟨Z310,Z3947,Z310,Z310⟩,Z948,(R u98 Z1826 98),(R u127 Z2834 127)⟩,⟨⟨Z460,Z4032,Z460,Z460⟩,(R (R Z1151 u31 31) u55 55),Z2009,(R u126 Z3220 126)⟩,⟨⟨Z626,(R (R Z4135 u112 112) u115 115),Z626,Z626⟩,Z1273,(R (R u107 Z2219 107) u123 123),Z3539⟩⟩,⟨⟨⟨Z176,Z3854,Z176,Z176⟩,Z791,Z1540,(R u59 Z2608 59)⟩,⟨⟨Z340,Z3966,Z340,Z340⟩,(R u82 Z999 82),Z1874,Z2904⟩,⟨⟨Z517,Z4053,Z517,Z517⟩,(R Z1179 u95 95),Z2041,Z3325⟩,⟨⟨Z652,(R Z4155 u115 115),Z652,Z652⟩,(R u82 Z1322 82),Z2265,Z3614⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3908,(R u65 Z221 65),(R u65 Z221 65)⟩,Z820,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2700⟩,⟨⟨Z378,Z3986,Z378,Z378⟩,Z1058,Z1905,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u107 Z554 107),(R Z4073 u115 115),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1211,(R u107 Z2102 107),Z3397⟩,⟨Z671,(R (R Z1391 u92 92) u123 123),Z2324,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z749 u31 31) u47 47),Z1478,(R u127 (R u107 Z2420 107) 127)⟩,⟨⟨Z287,(R Z3934 u115 115),Z287,Z287⟩,(R u82 Z903 82),(R u107 Z1777 107),(R Z2778 u62 62)⟩,⟨⟨(R u65 Z434 65),Z4017,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1107 82),(R (R Z1979 u47 47) u55 55),Z3071⟩,⟨⟨(R Z612 u92 92),Z4111,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1234,Z2166,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3806,(R u65 Z126 65),(R u65 Z126 65)⟩,Z779,(R Z1525 u62 62),(R (R Z2538 u97 97) u115 115)⟩,⟨⟨Z318,Z3953,Z318,Z318⟩,(R Z966 u115 115),(R u98 Z1836 98),(R u127 Z2847 127)⟩,⟨⟨Z472,Z4038,Z472,Z472⟩,Z1156,Z2016,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z632,(R Z4139 u112 112),Z632,Z632⟩,Z1282,Z2223,Z3553⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,Z795,(R u126 Z1546 126),Z2647⟩,⟨⟨Z344,(R Z3972 u112 112),Z344,Z344⟩,(R u82 Z1012 82),Z1882,(R Z2910 u128 128)⟩,⟨⟨(R Z536 u43 43),Z4058,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1184,Z2053,Z3337⟩,⟨⟨Z657,Z4160,Z657,Z657⟩,(R u82 Z1334 82),Z2285,Z3619⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3913,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z828 u112 112),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z398,Z3994,Z398,Z398⟩,Z1069,(R u34 Z1918 34),(R u126 Z2992 126)⟩,⟨⟨(R u107 Z558 107),Z4077,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1215,(R Z2115 u97 97),Z3422⟩,⟨Z694,Z1399,(R Z2328 u125 125),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,Z754,(R Z1494 u95 95),(R u127 (R u107 Z2427 107) 127)⟩,⟨⟨(R Z296 u66 66),Z3938,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z910 82),Z1799,Z2783⟩,⟨⟨(R u65 Z443 65),Z4022,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1114 82),Z1990,Z3091⟩,⟨⟨(R Z616 u92 92),Z4126,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1248,(R u107 Z2203 107),Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,Z783,(R u126 Z1530 126),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z329,Z3957,Z329,Z329⟩,(R u18 Z972 18),(R u98 Z1840 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z489,Z4043,Z489,Z489⟩,Z1162,Z2021,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z638,Z4145,Z638,Z638⟩,(R u18 Z1290 18),Z2241,Z3589⟩⟩,⟨⟨⟨Z194,Z3896,Z194,Z194⟩,Z805,(R (R Z1629 u31 31) u64 64),Z2664⟩,⟨⟨Z348,Z3976,Z348,Z348⟩,Z1027,Z1892,(R u59 Z2927 59)⟩,⟨⟨Z543,Z4062,Z543,Z543⟩,Z1191,(R Z2063 u112 112),Z3352⟩,⟨Z663,Z1349,(R (R Z2302 u47 47) u61 61),Z3635⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3918,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),Z2733⟩,⟨⟨Z402,(R Z4000 u112 112),Z402,Z402⟩,Z1074,(R u98 Z1936 98),(R u126 Z2998 126)⟩,⟨⟨Z575,(R Z4091 u115 115),Z575,Z575⟩,Z1222,(R u34 Z2132 34),Z3434⟩,⟨Z704,Z1407,Z2333,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3729,(R u1 Z10 1),(R u1 Z10 1)⟩,Z720,Z1447,Z2362⟩,⟨⟨Z261,Z3924,Z261,Z261⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z408 1),Z4008,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1083 18),(R u98 Z1944 98),Z3015⟩,⟨⟨Z588,Z4104,Z588,Z588⟩,Z1227,(R u98 Z2152 98),Z3452⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3784,(R u1 Z102 1),(R u1 Z102 1)⟩,Z772,Z1500,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨Z303,Z3944,Z303,Z303⟩,Z924,(R u34 Z1813 34),Z2795⟩,⟨⟨(R u65 Z452 65),Z4029,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1129,Z2006,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z621,Z4131,Z621,Z621⟩,Z1265,(R u107 Z2214 107),Z3500⟩⟩,⟨⟨⟨Z172,Z3831,Z172,Z172⟩,Z788,(R u126 Z1536 126),(R u59 Z2596 59)⟩,⟨⟨Z334,Z3963,Z334,Z334⟩,(R u18 Z984 18),Z1855,Z2889⟩,⟨⟨(R Z511 u66 66),Z4048,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1174,Z2031,Z3319⟩,⟨⟨Z648,Z4150,Z648,Z648⟩,(R u18 Z1305 18),(R u107 Z2257 107),Z3602⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3902,(R u1 Z211 1),(R u1 Z211 1)⟩,Z814,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2693⟩,⟨⟨Z353,Z3983,Z353,Z353⟩,Z1052,(R Z1900 u97 97),Z2948⟩,⟨⟨(R u107 Z548 107),(R Z4070 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1200,(R u107 Z2091 107),Z3382⟩,⟨Z668,(R (R Z1388 u92 92) u95 95),Z2311,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,Z724,(R (R Z1470 u31 31) u61 61),(R u126 Z2374 126)⟩,⟨⟨Z276,Z3930,Z276,Z276⟩,(R u18 (R Z900 u2 2) 18),Z1765,Z2753⟩,⟨⟨(R u1 Z421 1),Z4012,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1093 18),Z1955,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z598,(R Z4108 u115 115),Z598,Z598⟩,Z1231,(R u98 Z2160 98),Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z776 u95 95),Z1506,Z2488⟩,⟨⟨Z314,Z3949,Z314,Z314⟩,Z949,(R u98 Z1827 98),(R u127 Z2840 127)⟩,⟨⟨Z462,Z4034,Z462,Z462⟩,(R (R Z1153 u31 31) u55 55),Z2010,(R u126 Z3221 126)⟩,⟨⟨Z628,(R Z4136 u112 112),Z628,Z628⟩,Z1274,(R (R u107 Z2220 107) u123 123),Z3540⟩⟩,⟨⟨⟨Z177,Z3860,Z177,Z177⟩,Z792,(R u126 Z1541 126),(R u59 Z2609 59)⟩,⟨⟨Z341,Z3967,Z341,Z341⟩,(R u82 Z1000 82),Z1877,(R Z2906 u128 128)⟩,⟨⟨Z518,Z4055,Z518,Z518⟩,(R Z1180 u95 95),Z2043,Z3327⟩,⟨⟨Z653,(R Z4156 u115 115),Z653,Z653⟩,(R u82 Z1323 82),Z2269,Z3616⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3909 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z825 u112 112),(R u34 (R u1 Z1663 1) 34),Z2707⟩,⟨⟨Z383,Z3988,Z383,Z383⟩,Z1063,(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z555,Z4074,Z555,Z555⟩,Z1212,(R u107 Z2103 107),Z3399⟩,⟨Z681,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2325 u125 125),Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3758,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z750 u31 31) u47 47),Z1479,(R u127 Z2422 127)⟩,⟨⟨Z288,Z3935,Z288,Z288⟩,(R u82 Z906 82),(R u107 Z1781 107),(R Z2779 u62 62)⟩,⟨⟨(R u65 Z437 65),Z4018,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1108 82),(R (R Z1982 u47 47) u55 55),(R u59 Z3079 59)⟩,⟨⟨Z613,Z4112,Z613,Z613⟩,Z1235,(R u107 Z2197 107),Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3808,(R u65 Z127 65),(R u65 Z127 65)⟩,Z780,Z1527,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z320,Z3954,Z320,Z320⟩,(R Z969 u115 115),(R u98 Z1837 98),(R u127 Z2852 127)⟩,⟨⟨Z475,Z4040,Z475,Z475⟩,Z1158,Z2017,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z633,(R Z4141 u115 115),Z633,Z633⟩,Z1285,Z2235,Z3559⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3875,(R Z189 u66 66),(R Z189 u66 66)⟩,Z796,Z1547,Z2652⟩,⟨⟨Z345,Z3973,Z345,Z345⟩,(R Z1021 u92 92),Z1886,(R Z2911 u128 128)⟩,⟨⟨Z539,(R Z4059 u115 115),Z539,Z539⟩,Z1185,Z2056,Z3339⟩,⟨⟨Z658,Z4162,Z658,Z658⟩,(R Z1337 u92 92),(R (R Z2297 u47 47) u61 61),Z3620⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3914,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z829 u112 112),(R u34 Z1719 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z399,Z3997,Z399,Z399⟩,Z1070,(R u34 Z1922 34),Z2994⟩,⟨⟨Z559,Z4079,Z559,Z559⟩,Z1216,Z2117,Z3424⟩,⟨Z695,Z1400,Z2329,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,Z755,(R (R Z1495 u95 95) u125 125),(R u127 Z2428 127)⟩,⟨⟨(R Z298 u66 66),Z3940,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z912 82),(R u34 Z1801 34),(R u126 Z2787 126)⟩,⟨⟨(R u65 Z446 65),Z4024,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1115 82),Z1991,(R Z3097 u64 64)⟩,⟨⟨(R Z617 u92 92),(R Z4127 u115 115),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1254,(R u107 Z2205 107),Z3493⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,Z784,Z1532,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z330,Z3958,Z330,Z330⟩,(R u18 Z973 18),(R u98 Z1841 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z497,(R Z4044 u115 115),Z497,Z497⟩,Z1165,Z2025,(R u127 Z3260 127)⟩,⟨⟨Z643,Z4146,Z643,Z643⟩,(R u18 Z1293 18),Z2242,Z3591⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3897,(R u1 Z199 1),(R u1 Z199 1)⟩,Z806,(R (R Z1630 u31 31) u64 64),Z2671⟩,⟨⟨Z349,Z3977,Z349,Z349⟩,Z1037,Z1893,(R u59 Z2928 59)⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,Z1192,Z2064,Z3353⟩,⟨Z664,(R u59 Z1350 59),Z2304,Z3637⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3919,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),Z2736⟩,⟨⟨Z403,Z4004,Z403,Z403⟩,Z1076,(R u98 Z1937 98),(R u126 Z3003 126)⟩,⟨⟨Z579,Z4093,Z579,Z579⟩,Z1223,(R u34 Z2135 34),Z3439⟩,⟨Z709,Z1411,Z2342,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3733,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z721,Z1455,(R u126 Z2363 126)⟩,⟨⟨(R Z270 u2 2),Z3925,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z886 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z411 1),Z4009,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1087 18),(R u98 Z1948 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z590,(R Z4105 u112 112),Z590,Z590⟩,Z1228,(R u98 Z2154 98),Z3456⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z773 u95 95),Z1501,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨Z308,Z3945,Z308,Z308⟩,Z935,(R u34 Z1814 34),(R u126 Z2799 126)⟩,⟨⟨Z455,Z4030,Z455,Z455⟩,Z1132,Z2007,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z622,(R Z4133 u112 112),Z622,Z622⟩,Z1267,(R (R u107 Z2217 107) u123 123),Z3536⟩⟩,⟨⟨⟨Z173,Z3832,Z173,Z173⟩,Z789,Z1538,(R u59 Z2602 59)⟩,⟨⟨Z335,Z3964,Z335,Z335⟩,(R u18 Z985 18),Z1866,Z2897⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,(R Z1176 u95 95),Z2034,Z3321⟩,⟨⟨Z650,(R Z4153 u115 115),Z650,Z650⟩,Z1311,(R u107 Z2258 107),Z3604⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3903,(R u1 Z212 1),(R u1 Z212 1)⟩,Z815,(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2696 u115 115)⟩,⟨⟨Z356,Z3984,Z356,Z356⟩,Z1053,(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z550,Z4071,Z550,Z550⟩,Z1202,(R u107 Z2093 107),Z3392⟩,⟨Z669,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2317,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z747 u31 31) u47 47),(R (R Z1471 u31 31) u61 61),(R u126 Z2375 126)⟩,⟨⟨Z277,(R Z3931 u112 112),Z277,Z277⟩,(R u82 Z901 82),(R Z1768 u43 43),Z2756⟩,⟨⟨(R u1 Z426 1),Z4013,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1094 18),Z1958,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z600,Z4109,Z600,Z600⟩,Z1232,(R u98 Z2161 98),Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3801,(R u65 Z118 65),(R u65 Z118 65)⟩,Z777,Z1512,Z2512⟩,⟨⟨Z315,Z3951,Z315,Z315⟩,Z951,(R u98 Z1828 98),(R u127 Z2841 127)⟩,⟨⟨Z463,Z4035,Z463,Z463⟩,(R (R Z1154 u31 31) u55 55),Z2011,(R u126 Z3222 126)⟩,⟨⟨Z630,(R Z4137 u112 112),Z630,Z630⟩,Z1277,(R (R u107 Z2221 107) u123 123),Z3542⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,Z793,(R u126 Z1542 126),(R u59 Z2614 59)⟩,⟨⟨Z342,Z3969,Z342,Z342⟩,(R u82 Z1008 82),Z1880,(R Z2907 u128 128)⟩,⟨⟨Z524,(R Z4056 u112 112),Z524,Z524⟩,(R Z1181 u95 95),Z2044,Z3328⟩,⟨⟨Z654,Z4158,Z654,Z654⟩,(R u82 Z1331 82),(R Z2275 u112 112),Z3617⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3911,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z826 u112 112),(R u34 (R u1 Z1666 1) 34),Z2710⟩,⟨⟨Z391,Z3991,Z391,Z391⟩,Z1064,(R u34 Z1912 34),Z2965⟩,⟨⟨(R u107 Z556 107),Z4075,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1213,(R u107 Z2106 107),Z3405⟩,⟨Z690,(R (R Z1393 u95 95) u123 123),(R Z2326 u125 125),Z3670⟩⟩⟩,⟨⟨⟨⟨Z88,Z3759,Z88,Z88⟩,Z751,Z1481,(R u127 Z2424 127)⟩,⟨⟨Z289,Z3936,Z289,Z289⟩,(R u82 Z907 82),(R u107 Z1790 107),(R u126 Z2781 126)⟩,⟨⟨(R u65 Z440 65),Z4019,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1109 82),(R (R Z1983 u47 47) u55 55),(R u59 Z3080 59)⟩,⟨⟨(R Z614 u92 92),(R Z4124 u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1242,(R u107 Z2198 107),Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3809,(R u65 Z128 65),(R u65 Z128 65)⟩,Z781,Z1528,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z323,(R Z3955 u115 115),Z323,Z323⟩,Z970,(R u98 Z1838 98),(R Z2855 u115 115)⟩,⟨⟨(R Z483 u2 2),(R Z4041 u112 112),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1159,Z2019,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z634,(R Z4142 u115 115),Z634,Z634⟩,Z1286,Z2236,Z3568⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3881,(R Z190 u66 66),(R Z190 u66 66)⟩,Z797,Z1606,Z2653⟩,⟨⟨Z346,Z3974,Z346,Z346⟩,Z1023,Z1887,Z2912⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,Z1187,(R Z2058 u112 112),Z3341⟩,⟨⟨Z659,Z4163,Z659,Z659⟩,Z1341,(R (R Z2299 u47 47) u61 61),Z3632⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3915,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1723 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z400,Z3998,Z400,Z400⟩,Z1071,(R u34 Z1923 34),Z2995⟩,⟨⟨Z565,Z4083,Z565,Z565⟩,Z1217,(R u34 Z2119 34),Z3427⟩,⟨Z701,Z1401,Z2330,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3763,(R u1 Z99 1),(R u1 Z99 1)⟩,Z757,(R (R Z1496 u95 95) u125 125),Z2446⟩,⟨⟨(R Z299 u66 66),Z3941,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z914 82),(R u34 Z1803 34),(R u126 Z2788 126)⟩,⟨⟨(R u65 Z447 65),(R Z4025 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1120 82),Z1997,Z3111⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,Z1259,(R u107 Z2207 107),Z3495⟩⟩,⟨⟨⟨Z146,Z3826,Z146,Z146⟩,Z785,(R u126 Z1533 126),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z331,Z3959,Z331,Z331⟩,(R u18 Z974 18),Z1850,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z498,Z4045,Z498,Z498⟩,Z1167,Z2026,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z645,Z4147,Z645,Z645⟩,(R u18 Z1296 18),(R Z2247 u43 43),Z3594⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3899,(R u1 Z205 1),(R u1 Z205 1)⟩,Z808,(R (R Z1631 u31 31) u64 64),Z2690⟩,⟨⟨Z350,Z3978,Z350,Z350⟩,Z1038,Z1894,Z2932⟩,⟨⟨(R u107 Z545 107),Z4065,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1196,Z2070,Z3357⟩,⟨Z665,(R u59 Z1351 59),Z2306,Z3639⟩⟩,⟨⟨⟨Z244,Z3921,Z244,Z244⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1737 98),Z2738⟩,⟨⟨Z404,(R Z4005 u115 115),Z404,Z404⟩,(R u18 Z1077 18),(R u98 Z1938 98),(R u126 Z3004 126)⟩,⟨⟨Z581,Z4095,Z581,Z581⟩,Z1224,(R u98 Z2145 98),Z3445⟩,⟨Z710,Z1412,Z2344,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,Z722,(R Z1468 u31 31),Z2364⟩,⟨⟨(R Z272 u2 2),Z3926,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z887 18),Z1746,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z415 1),Z4010,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1088 18),(R u98 Z1949 98),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z591,Z4106,Z591,Z591⟩,Z1229,(R u98 Z2157 98),Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z774 u95 95),Z1502,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z309,Z3946,Z309,Z309⟩,Z941,Z1824,Z2802⟩,⟨⟨Z459,Z4031,Z459,Z459⟩,(R Z1150 u31 31),Z2008,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z624,(R Z4134 u112 112),Z624,Z624⟩,Z1268,(R u107 Z2218 107),Z3538⟩⟩,⟨⟨⟨Z175,Z3842,Z175,Z175⟩,Z790,(R u126 Z1539 126),(R u59 Z2603 59)⟩,⟨⟨Z336,Z3965,Z336,Z336⟩,(R u82 Z997 82),Z1867,Z2898⟩,⟨⟨Z513,Z4051,Z513,Z513⟩,(R Z1177 u95 95),Z2040,Z3323⟩,⟨⟨Z651,(R Z4154 u115 115),Z651,Z651⟩,(R u82 Z1319 82),(R u107 Z2259 107),Z3613⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3906,(R u1 Z213 1),(R u1 Z213 1)⟩,Z817,(R (R Z1656 u95 95) u128 128),(R Z2697 u115 115)⟩,⟨⟨Z377,Z3985,Z377,Z377⟩,Z1057,(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u107 Z551 107),Z4072,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1210,(R u107 Z2094 107),Z3395⟩,⟨Z670,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2323 u125 125),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3745,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z748 u31 31) u47 47),(R (R Z1473 u31 31) u61 61),(R Z2377 u112 112)⟩,⟨⟨Z282,Z3933,Z282,Z282⟩,(R u82 Z902 82),(R Z1770 u43 43),Z2757⟩,⟨⟨Z429,Z4014,Z429,Z429⟩,(R u82 Z1103 82),Z1971,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z604,Z4110,Z604,Z604⟩,Z1233,(R u98 Z2163 98),Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3803,(R u65 Z125 65),(R u65 Z125 65)⟩,Z778,Z1514,(R (R Z2537 u97 97) u115 115)⟩,⟨⟨Z317,(R Z3952 u112 112),Z317,Z317⟩,Z960,(R u98 Z1829 98),(R u127 Z2846 127)⟩,⟨⟨Z471,Z4036,Z471,Z471⟩,(R (R Z1155 u31 31) u55 55),Z2013,(R u126 Z3223 126)⟩,⟨⟨Z631,(R Z4138 u112 112),Z631,Z631⟩,Z1280,(R (R u107 Z2222 107) u123 123),Z3543⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,Z794,(R u126 Z1545 126),(R Z2617 u55 55)⟩,⟨⟨Z343,Z3971,Z343,Z343⟩,(R u82 Z1009 82),Z1881,(R Z2909 u128 128)⟩,⟨⟨Z529,Z4057,Z529,Z529⟩,Z1182,Z2047,Z3335⟩,⟨⟨Z656,Z4159,Z656,Z656⟩,(R u82 Z1332 82),Z2276,Z3618⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3912 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z827 u112 112),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z395,Z3993,Z395,Z395⟩,Z1065,(R u34 Z1916 34),(R Z2990 u62 62)⟩,⟨⟨(R u107 Z557 107),Z4076,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1214,Z2109,Z3417⟩,⟨Z692,Z1395,(R Z2327 u125 125),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,Z752,Z1490,(R u127 (R u107 Z2425 107) 127)⟩,⟨⟨Z293,Z3937,Z293,Z293⟩,(R u82 Z909 82),(R (R Z1795 u97 97) u115 115),Z2782⟩,⟨⟨(R u65 Z441 65),Z4020,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1113 82),(R (R Z1984 u47 47) u55 55),(R u59 Z3081 59)⟩,⟨⟨(R Z615 u92 92),Z4125,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1245,(R u107 Z2200 107),Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,Z782,Z1529,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z328,Z3956,Z328,Z328⟩,(R u18 Z971 18),(R u98 Z1839 98),Z2859⟩,⟨⟨Z486,Z4042,Z486,Z486⟩,Z1161,Z2020,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z637,Z4144,Z637,Z637⟩,Z1288,Z2240,Z3582⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3895,(R Z191 u66 66),(R Z191 u66 66)⟩,Z804,(R (R Z1628 u31 31) u64 64),Z2654⟩,⟨⟨Z347,(R Z3975 u115 115),Z347,Z347⟩,Z1025,Z1888,(R u59 Z2926 59)⟩,⟨⟨(R u107 Z542 107),Z4061,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1190,(R Z2059 u112 112),Z3351⟩,⟨⟨Z660,Z4165,Z660,Z660⟩,(R u59 Z1345 59),(R (R Z2300 u47 47) u61 61),Z3633⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3916,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),Z2727⟩,⟨⟨Z401,(R Z3999 u112 112),Z401,Z401⟩,Z1072,(R u98 Z1932 98),(R u126 Z2997 126)⟩,⟨⟨Z569,(R Z4085 u112 112),Z569,Z569⟩,Z1218,(R u34 Z2128 34),Z3432⟩,⟨Z702,Z1406,Z2331,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,Z763,(R (R Z1497 u95 95) u125 125),(R (R Z2456 u47 47) u64 64)⟩,⟨⟨Z300,Z3942,Z300,Z300⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1810 34),(R u126 Z2793 126)⟩,⟨⟨(R u65 Z449 65),Z4027,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1121 82),Z2003,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z619,Z4129,Z619,Z619⟩,Z1262,(R u107 Z2209 107),Z3496⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3829,(R Z164 u2 2),(R Z164 u2 2)⟩,Z786,Z1534,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z332,Z3961,Z332,Z332⟩,(R u18 Z981 18),Z1852,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4046,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1168,Z2028,Z3317⟩,⟨⟨Z646,Z4148,Z646,Z646⟩,(R u18 Z1299 18),(R u107 Z2252 107),Z3595⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3900,(R u1 Z206 1),(R u1 Z206 1)⟩,Z809,Z1646,Z2691⟩,⟨⟨Z351,Z3979,Z351,Z351⟩,Z1039,Z1898,Z2946⟩,⟨⟨Z546,Z4067,Z546,Z546⟩,Z1197,Z2083,Z3375⟩,⟨Z666,(R u59 Z1361 59),Z2307,Z3641⟩⟩,⟨⟨⟨Z247,Z3922,Z247,Z247⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2739⟩,⟨⟨Z405,(R Z4006 u115 115),Z405,Z405⟩,(R u18 Z1081 18),(R u98 Z1942 98),Z3007⟩,⟨⟨Z585,Z4097,Z585,Z585⟩,Z1225,(R u98 Z2148 98),Z3446⟩,⟨Z718,Z1413,(R Z2354 u62 62),Z3725⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
