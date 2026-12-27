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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 95667980976156) (lf 155655) (lf 155655)) (lf 18144022470673) (lf 12953559217) (lf 130307900334251)) (node (node (lf 918828892453707914) (lf 128654538260526) (lf 918828892453707914) (lf 918828892453707914)) (lf 783718705347707014) (lf 7315529805) (lf 16712114389)) (node (node (lf 29138736029715) (lf 1876064) (lf 29138736029715) (lf 29138736029715)) (lf 1071952929991475342) (lf 133605361344659) (lf 3522847)) (node (lf 85232590957988797898440714) (lf 12953510069) (lf 53332555817037) (lf 3539297))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (lf 53328528744465) (lf 1630279) (lf 132507057873069)) (node (node (lf 96216999387271) (lf 136351656640566) (lf 96216999387271) (lf 96216999387271)) (lf 58827831894059) (lf 43435743043599) (lf 16712016089)) (node (node (lf 100615582834835) (lf 16107044966) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783057) (lf 14832803989) (lf 3391803)) (node (lf 120409073868939) (lf 864791196094234776) (lf 1827023) (lf 3506545))) (node (node (node (lf 900812294652502150) (lf 11678277678) (lf 900812294652502150) (lf 900812294652502150)) (lf 864779649745617040) (lf 15638012103) (lf 62129722695729)) (node (node (lf 1187857) (lf 12885729344) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 8781650092566125265038) (lf 3195139)) (node (lf 1253401) (lf 63225878470707) (lf 66526963769429) (lf 3227973)) (node (lf 86322065875085) (lf 103366643761306) (lf 1876195) (lf 102264245534736))) (node (node (node (lf 13624369291) (lf 15704809578) (lf 13624369291) (lf 13624369291)) (lf 1482915) (lf 129206509478091) (lf 63228563054643)) (node (node (lf 3422740499) (lf 13825212494) (lf 3422740499) (lf 3422740499)) (lf 26941189349391) (lf 132505178595473) (lf 3522833)) (node (lf 14563877001) (lf 4094074901) (lf 1558296054712647754) (lf 3342675)) (node (lf 17044242358287) (lf 103916399599773) (lf 108807751456828358694338600) (lf 100065759117336)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 35736342749209) (lf 614467) (lf 1071986469458690250)) (node (node (lf 43432789811215) (lf 102266795671606) (lf 43432789811215) (lf 43432789811215)) (lf 7046766631) (lf 14027432139) (lf 991347)) (node (node (lf 86321931657363) (lf 16241279072) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622097) (lf 5704933397) (lf 3309861)) (node (lf 120407194837147) (lf 12953510041) (lf 12839352759550854397980) (lf 3211625))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (lf 88521357631633) (lf 13490512007) (lf 16175177901)) (node (node (lf 113811198713999) (lf 119859250413626) (lf 113811198713999) (lf 113811198713999)) (lf 96218878664843) (lf 1504245711217672206) (lf 16443482301)) (node (node (lf 10671562903) (lf 133056611369066) (lf 10671562903) (lf 10671562903)) (lf 132504104607917) (lf 14564352151) (lf 3277117)) (node (lf 8043618172539944263818) (lf 1531963) (lf 1585320401323098192) (lf 3424633))) (node (node (node (lf 5033287691) (lf 12885426211) (lf 5033287691) (lf 5033287691)) (lf 417827) (lf 14027399305) (lf 1657386792259289136)) (node (node (lf 97316510998665) (lf 131954281152576) (lf 97316510998665) (lf 97316510998665)) (lf 11879686315) (lf 53331750412361) (lf 3326211)) (node (lf 10330573015638421454856) (lf 133602945179827) (lf 66526963769369) (lf 3162439)) (node (lf 121508719730843) (lf 35738222026797) (lf 7047274595) (lf 119856431841296))) (node (node (node (lf 24740957921293) (lf 16241680498) (lf 24740957921293) (lf 24740957921293)) (lf 1482925) (lf 129206375243915) (lf 133605898215603)) (node (node (lf 10403094675) (lf 128656685744206) (lf 10403094675) (lf 10403094675)) (lf 1360112928808026126) (lf 941365585509941392) (lf 3424537)) (node (lf 17044376608779) (lf 16443154611) (lf 122610379350171) (lf 3391835)) (node (lf 88521357615247) (lf 12953559221) (lf 136904835670185) (lf 113259898847256)))) (node (node (node (node (lf 89070240874630) (lf 10469810204) (lf 89070240874630) (lf 89070240874630)) (lf 53330676293663) (lf 11953940565911115726914) (lf 1071985919098699946)) (node (node (lf 25840603750407) (lf 119858981978166) (lf 25840603750407) (lf 25840603750407)) (lf 1450153) (lf 14832771277) (lf 942135)) (node (node (lf 954862087250813074) (lf 15705350250) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446953) (lf 14564368595) (lf 3359023)) (node (lf 120407060603019) (lf 16711606425) (lf 121510733389981) (lf 3457387))) (node (node (node (lf 13356032135) (lf 10603986974) (lf 13356032135) (lf 13356032135)) (lf 106113677910161) (lf 5973286983) (lf 16175194347)) (node (node (lf 96217938911367) (lf 128655343566906) (lf 96217938911367) (lf 96217938911367)) (lf 129204227498123) (lf 131405532717255) (lf 16376365244)) (node (node (lf 100615985488019) (lf 136355683172466) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607889) (lf 14161600663) (lf 3408193)) (node (lf 51129237069837) (lf 1414163272302936090) (lf 1859683) (lf 3416479))) (node (node (node (lf 9597722763) (lf 13825761358) (lf 9597722763) (lf 9597722763)) (lf 1466531) (lf 8560262142083443769480) (lf 1085498367919587504)) (node (node (lf 7674638247921714299016) (lf 14630469699) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685025453) (lf 62128917192781) (lf 3547567)) (node (lf 10805780631) (lf 133603213631667) (lf 16711885001) (lf 3359055)) (node (lf 121506572181645) (lf 11658617006051033448476) (lf 6912794663) (lf 128652524994576))) (node (node (node (lf 112709673787531) (lf 102266258800686) (lf 112709673787531) (lf 112709673787531)) (lf 1368103) (lf 129207314768011) (lf 133605831098546)) (node (node (lf 12013723795) (lf 14630518874) (lf 12013723795) (lf 12013723795)) (lf 96218744414351) (lf 63228026183699) (lf 3391773)) (node (lf 50031738724379) (lf 12685058197) (lf 999920078253867210) (lf 3244381)) (node (lf 720663361889681550) (lf 12685058205) (lf 1925227) (lf 10201382936)))) (node (node (node (node (lf 4764852231) (lf 131951865233436) (lf 4764852231) (lf 4764852231)) (lf 35736342732817) (lf 1745101) (lf 13429720636300764741676)) (node (node (lf 87420906365067) (lf 12214648886) (lf 87420906365067) (lf 87420906365067)) (lf 1908905) (lf 14832738445) (lf 8121032793)) (node (node (lf 17044108140551) (lf 16242221170) (lf 17044108140551) (lf 17044108140551)) (lf 132503030849709) (lf 14832836821) (lf 3522863)) (node (lf 102815008776331) (lf 12953395353) (lf 995415378645057692) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 128653464518686) (lf 84122371432583) (lf 84122371432583)) (lf 106113677861009) (lf 7047159881) (lf 16040943791)) (node (node (lf 6420178585566483398790) (lf 12885450816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129205167022219) (lf 8781650092566125297862) (lf 1958111)) (node (lf 10671546503) (lf 8855301943827363070096) (lf 118761350283414) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 103916399583387) (lf 827491) (lf 86871082516496))) (node (node (node (lf 10403045515) (lf 1876131) (lf 10403045515) (lf 10403045515)) (lf 368681) (lf 58829979639883) (lf 1990771)) (node (node (lf 1204243) (lf 16107044931) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 132505178595533) (lf 3244301)) (node (lf 10268876937) (lf 8929043885775664726162) (lf 136903761928345) (lf 3539279)) (node (lf 8117414157133615939724) (lf 106115557187741) (lf 62129454243913) (lf 85772107743256))) (node (node (node (lf 112710479126669) (lf 119858445107246) (lf 112710479126669) (lf 112710479126669)) (lf 100617059377319) (lf 1679437) (lf 136905641320661)) (node (node (lf 14161436819) (lf 128657491050586) (lf 14161436819) (lf 14161436819)) (lf 792729753094504590) (lf 14295916691) (lf 3408159)) (node (lf 50029859659787) (lf 12282388647) (lf 990912328639266970) (lf 3440993)) (node (lf 999887088878010510) (lf 175926223011888) (lf 1630362445917470762) (lf 136349643374616))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 100066027552796) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35736342749213) (lf 12953559201) (lf 130307900137643)) (node (node (lf 1171471) (lf 131953073193006) (lf 1171471) (lf 1171471)) (lf 819747502366670982) (lf 5436448781) (lf 16712114357)) (node (node (lf 29139004497941) (lf 835680) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 1089990970819895442) (lf 3178789)) (node (lf 87421711769747) (lf 12282405017) (lf 53332555816989) (lf 3162467))) (node (node (node (lf 11208302727) (lf 95668115193886) (lf 11208302727) (lf 11208302727)) (lf 53330676293657) (lf 12027628456416746422278) (lf 15906726093)) (node (node (lf 113809185431687) (lf 105565599039546) (lf 113809185431687) (lf 113809185431687)) (lf 58827026554891) (lf 1504246261309063238) (lf 136905574121688)) (node (node (lf 10268893331) (lf 16241279078) (lf 10268893331) (lf 10268893331)) (lf 132504104607919) (lf 9003002018649834406036) (lf 3506491)) (node (lf 6862900449933387776138) (lf 1116998272919437480) (lf 1826975) (lf 3539313))) (node (node (node (lf 900812294652559497) (lf 12214255651) (lf 900812294652559497) (lf 900812294652559497)) (lf 864779649611399312) (lf 13490512009) (lf 1657386792527921232)) (node (node (lf 82209907429036952849072140) (lf 15369502784) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288703019) (lf 8781650092016033906830) (lf 3227907)) (node (lf 48929945346069) (lf 63225878437907) (lf 53332287332377) (lf 3260741)) (node (lf 121506572230805) (lf 102816283967642) (lf 1908965) (lf 105562780467216))) (node (node (node (lf 13624500363) (lf 16107044899) (lf 13624500363) (lf 13624500363)) (lf 1417385) (lf 113813212455051) (lf 134706483716307)) (node (node (lf 5570224147) (lf 13825253454) (lf 5570224147) (lf 5570224147)) (lf 1360113478899417126) (lf 132505178579089) (lf 3424531)) (node (lf 7969714099905612644488) (lf 11363716799950764785684) (lf 1558296054712647706) (lf 3211609)) (node (lf 1288047087694594070) (lf 12685107373) (lf 136905372803273) (lf 102264782405656)))) (node (node (node (node (lf 1204363) (lf 113260167282716) (lf 1204363) (lf 1204363)) (lf 53328528793625) (lf 680003) (lf 1071986469458690218)) (node (node (lf 43433863553039) (lf 105565330604086) (lf 43433863553039) (lf 43433863553039)) (lf 3288670217) (lf 14832738507) (lf 991335)) (node (node (lf 117108257235091) (lf 16643981408) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446959) (lf 6241853525) (lf 3326245)) (node (lf 102814874558611) (lf 16711688375) (lf 14832853205) (lf 3309929))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (lf 106113677910173) (lf 13893165191) (lf 132507057627309)) (node (node (lf 96217938911371) (lf 12483035194) (lf 96217938911371) (lf 96217938911371)) (lf 129204361732267) (lf 131405666967755) (lf 15906611389)) (node (node (lf 100615582834823) (lf 136355146301546) (lf 100615582834823) (lf 100615582834823)) (lf 132503030833297) (lf 14564253847) (lf 3326269)) (node (lf 8043618171440365453450) (lf 33539064422427) (lf 1585320401323098144) (lf 3449251))) (node (node (node (lf 2885902347) (lf 12886237248) (lf 2885902347) (lf 2885902347)) (lf 811043) (lf 15638143177) (lf 132507192107241)) (node (node (lf 114910844559497) (lf 133053792796736) (lf 114910844559497) (lf 114910844559497)) (lf 12684992683) (lf 62128917192783) (lf 3350935)) (node (lf 10330573015638421438472) (lf 102816485367955) (lf 12691900403601361141784) (lf 3211591)) (node (lf 103914654638229) (lf 35738222026781) (lf 7047274567) (lf 9664462864))) (node (node (node (lf 9887797121270329483274) (lf 16643981347) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1876141) (lf 129207314800843) (lf 134156727894226)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (lf 97318524510351) (lf 1080978823225868432) (lf 3522841)) (node (lf 32437673631771) (lf 1548469) (lf 121510733439179) (lf 3473755)) (node (lf 122606352326811) (lf 106115557073053) (lf 1117024664621449384) (lf 119856968712216)))) (node (node (node (node (lf 1105927) (lf 15369207836) (lf 1105927) (lf 1105927)) (lf 18143888220177) (lf 1679561) (lf 1941613)) (node (node (lf 43432789794823) (lf 12214599734) (lf 43432789794823) (lf 43432789794823)) (lf 11879653513) (lf 15906513101) (lf 843831)) (node (node (lf 954862087519273109) (lf 16107044965) (lf 954862087519273109) (lf 954862087519273109)) (lf 62126769446929) (lf 14832804051) (lf 3408175)) (node (lf 120409073885339) (lf 12953493657) (lf 14832853149) (lf 3506539))) (node (node (node (lf 7305658333200028598407) (lf 10604027934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 88521223381137) (lf 4899528713) (lf 16175194319)) (node (node (lf 113810124955783) (lf 131953878499386) (lf 113810124955783) (lf 113810124955783)) (lf 102816082649227) (lf 113813078204559) (lf 15839494332)) (node (lf 10671546515) (lf 7084346957107568115856) (lf 14966907031) (lf 3440961)) (node (lf 51131384569883) (lf 1414162721943142426) (lf 106994141352965631956762658) (lf 3383707))) (node (node (node (lf 10403029131) (lf 14630469667) (lf 10403029131) (lf 10403029131)) (lf 1859747) (lf 1663051) (lf 1085498367919390896)) (node (node (lf 7674638256168252850316) (lf 786499) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686285) (lf 62128917192777) (lf 3383707)) (node (lf 10268893321) (lf 133602945163411) (lf 14564270233) (lf 3408207)) (node (lf 6936696433977169445004) (lf 11658630518499183001628) (lf 13208337187768711561254) (lf 131951059927056))) (node (node (node (lf 95118293049483) (lf 105564793733166) (lf 95118293049483) (lf 95118293049483)) (lf 56628003282983) (lf 981897982156300426) (lf 2007157)) (node (node (lf 14161207443) (lf 14630559834) (lf 14161207443) (lf 14161207443)) (lf 131403384971431) (lf 12470512450370236071954) (lf 3490077)) (node (lf 32437673615379) (lf 16443220149) (lf 8191345281055680184474) (lf 3318163)) (node (lf 8191075032088930599054) (lf 12684992669) (lf 59930565173291) (lf 128653061865496)))) (node (node (node (node (lf 2617434119) (lf 133051376877596) (lf 2617434119) (lf 2617434119)) (lf 53328528777233) (lf 1876173) (lf 13429734148748914294828)) (node (node (lf 96216999387275) (lf 128655075131446) (lf 96216999387275) (lf 96216999387275)) (lf 15637749897) (lf 15906480269) (lf 1693419988130267224)) (node (node (lf 30238650343447) (lf 16643981413) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 16443449557) (lf 3162419)) (node (lf 120407194820747) (lf 16711688361) (lf 1827035) (lf 3375473))) (node (node (node (lf 92919001391241) (lf 131951999451166) (lf 92919001391241) (lf 92919001391241)) (lf 725166411895472272) (lf 5973286921) (lf 16040714415)) (node (node (lf 7600770206283894702214) (lf 113262583201856) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 6862972516324592599178) (lf 8191291231262545068174) (lf 1949918)) (node (lf 12282224791) (lf 1466419) (lf 122060287819926) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 102816351084699) (lf 860261) (lf 10939924496))) (node (node (node (lf 11476787339) (lf 835619) (lf 11476787339) (lf 11476787339)) (lf 10773348927599370633250) (lf 50033081278475) (lf 7718330451)) (node (node (lf 1543675923) (lf 16241279043) (lf 1543675923) (lf 1543675923)) (lf 15906218125) (lf 114912858316945) (lf 3162383)) (node (lf 14563877013) (lf 8929061900174174208146) (lf 1117012018828214424) (lf 3211601)) (node (lf 8117414155484147122316) (lf 12953559227) (lf 62129454243881) (lf 86871619387416))) (node (node (node (lf 112711552868493) (lf 11677728814) (lf 112711552868493) (lf 112711552868493)) (lf 96218610196615) (lf 5436448843) (lf 136905641320629)) (node (node (lf 7748434236364146507923) (lf 131956025983066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1071953480082866342) (lf 16309248211) (lf 3440927)) (node (lf 50031738740763) (lf 12282388631) (lf 999919527894007962) (lf 3473761)) (node (lf 999886538786652302) (lf 175926223011872) (lf 1630362445917274154) (lf 86871887822876))))) (node (node (node (node (node (lf 1138823) (lf 102265050841116) (lf 1138823) (lf 1138823)) (lf 53328528793629) (lf 106115489988768) (lf 131407411962059)) (node (node (lf 17043571204107) (lf 133052584837166) (lf 17043571204107) (lf 17043571204107)) (lf 1384489) (lf 7315628109) (lf 16443416757)) (node (node (lf 46731190542357) (lf 15704342624) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622125) (lf 1744981) (lf 3195173)) (node (lf 87421711769739) (lf 16711606453) (lf 53332555767837) (lf 3359079))) (node (node (node (lf 13355786375) (lf 100066161770526) (lf 13355786375) (lf 13355786375)) (lf 53330676293649) (lf 12027736542807803314182) (lf 15906726061)) (node (node (lf 96217938927759) (lf 12482797626) (lf 96217938927759) (lf 96217938927759)) (lf 90068884532266470469812234) (lf 1504246261309063182) (lf 16443613405)) (node (node (lf 87421443301511) (lf 16643981414) (lf 87421443301511) (lf 87421443301511)) (lf 132503030849681) (lf 14967054547) (lf 3522875)) (node (lf 8043492070650799079562) (lf 1116992775226982552) (lf 14966972575) (lf 3178869))) (node (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (lf 319523) (lf 14564335817) (lf 1657386792527921200)) (node (node (lf 82209907429036952849072136) (lf 12885737536) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315234859) (lf 1712209) (lf 3260675)) (node (lf 48929945346057) (lf 92487031301390908245950482) (lf 66526963769417) (lf 3293509)) (node (lf 103914386186381) (lf 1548349) (lf 1941733) (lf 9664225296))) (node (node (node (lf 7453250302387237781643) (lf 16107462768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482921) (lf 129207314784459) (lf 134706483716275)) (node (node (lf 5570453523) (lf 15369617486) (lf 5570453523) (lf 5570453523)) (lf 1360113478899417102) (lf 132505178546321) (lf 3211543)) (node (lf 1269787) (lf 1482931) (lf 1558296054712582170) (lf 3277145)) (node (lf 1288047087694594062) (lf 12685107357) (lf 136905372803241) (lf 105563317338136)))) (node (node (node (node (lf 1335435) (lf 119857237147676) (lf 1335435) (lf 1335435)) (lf 35736342749201) (lf 811075) (lf 1071986469458493610)) (node (node (lf 25840603750411) (lf 12214362166) (lf 25840603750411) (lf 25840603750411)) (lf 11879653543) (lf 15906480331) (lf 991287)) (node (node (lf 99516339658901) (lf 835685) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688721) (lf 5973385237) (lf 3211559)) (node (lf 120407060603027) (lf 12282306713) (lf 121510733455517) (lf 3359083))) (node (node (node (lf 11208417415) (lf 113260301500446) (lf 11208417415) (lf 11208417415)) (lf 88521357598865) (lf 113263121064070) (lf 15906480301)) (node (node (lf 113810124955787) (lf 15369453626) (lf 113810124955787) (lf 113810124955787)) (lf 102815948431499) (lf 114912858300559) (lf 16376496348)) (node (node (lf 10268893319) (lf 133057014022256) (lf 10268893319) (lf 10268893319)) (lf 106114751733905) (lf 14967005383) (lf 3350935)) (node (lf 8043618172539877081226) (lf 1414163272303001642) (lf 1585320401323032608) (lf 3187075))) (node (node (node (lf 5033385995) (lf 1335363) (lf 5033385995) (lf 5033385995)) (lf 1368227) (lf 14564270217) (lf 132507057856721)) (node (node (lf 6493974569610265067656) (lf 136352327729216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611234445) (lf 53331750412305) (lf 3482023)) (node (lf 10268893333) (lf 133603213615283) (lf 16711885013) (lf 3342663)) (node (lf 103914654638221) (lf 33539064504349) (lf 7047274535) (lf 15369109520))) (node (node (node (lf 86321394720907) (lf 16644333688) (lf 86321394720907) (lf 86321394720907)) (lf 1876149) (lf 120410416439435) (lf 134156727894194)) (node (node (lf 14161191059) (lf 133054732320846) (lf 14161191059) (lf 14161191059)) (lf 131403519221931) (lf 1728595) (lf 3244315)) (node (lf 50029859676187) (lf 1482901) (lf 121510733439131) (lf 3490139)) (node (lf 122606352326799) (lf 12953559213) (lf 1080992018976014504) (lf 10201333784)))) (node (node (node (node (lf 1006706695) (lf 10469818396) (lf 1006706695) (lf 1006706695)) (lf 35736342732825) (lf 1745097) (lf 62129722712141)) (node (node (lf 43433863667727) (lf 12214640694) (lf 43433863667727) (lf 43433863667727)) (lf 15637815465) (lf 14027432077) (lf 2039929)) (node (node (lf 1237015) (lf 16108003440) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 16443416787) (lf 3457327)) (node (lf 102815008776339) (lf 16711688373) (lf 14832803997) (lf 3244397))) (node (node (node (lf 1122313) (lf 15369224222) (lf 1122313) (lf 1122313)) (lf 106113677893785) (lf 5973352521) (lf 16175194287)) (node (node (lf 113811198697607) (lf 133053390143546) (lf 113811198697607) (lf 113811198697607)) (lf 129205167055019) (lf 131405532717199) (lf 134156258083004)) (node (lf 12282159251) (lf 8855301943827497320616) (lf 122060287918278) (lf 3473729)) (node (lf 51131384569877) (lf 103916399648939) (lf 128658163130530) (lf 83572547584016))) (node (node (node (lf 11476770955) (lf 14631067738) (lf 11476770955) (lf 11476770955)) (lf 368675) (lf 50033081294923) (lf 1085498367650955440)) (node (node (lf 7674638256168252850312) (lf 835651) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 62128917192721) (lf 3178761)) (node (lf 10805780629) (lf 133603213598867) (lf 16711884953) (lf 3457359)) (node (lf 8117288054694580748428) (lf 106115557187765) (lf 1908841) (lf 133050571571216))) (node (node (node (lf 112710479093899) (lf 11677491246) (lf 112710479093899) (lf 112710479093899)) (lf 56628540203047) (lf 1053955576194228362) (lf 13724904574675183108148)) (node (node (lf 12013756563) (lf 15369715802) (lf 12013756563) (lf 12013756563)) (lf 131403384971407) (lf 14698586323) (lf 3522845)) (node (lf 50029859659795) (lf 1499191) (lf 999920078253867162) (lf 3375457)) (node (lf 999887088878043286) (lf 7084401006900703232156) (lf 59930564976683) (lf 131951596797976)))) (node (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 53330676293661) (lf 1876181) (lf 16175177963)) (node (node (lf 113809185431691) (lf 131953610063926) (lf 113809185431691) (lf 113809185431691)) (lf 1400875) (lf 8707854109071898132620) (lf 16712114409)) (node (node (lf 10256632912558071889926) (lf 16644874360) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 97318524493969) (lf 14564368533) (lf 3473717)) (node (lf 120409073901723) (lf 16711688345) (lf 14967070927) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 133051511095326) (lf 110511187435657) (lf 110511187435657)) (lf 864779649745649816) (lf 14027399367) (lf 1080995317913600174)) (node (node (lf 7600842263877932630150) (lf 119859653066816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8633859947400709554314) (lf 8781587041621250719886) (lf 3162371)) (node (lf 12282159239) (lf 63225878454323) (lf 122059885166742) (lf 3178821)) (node (lf 103914654638235) (lf 103366643826858) (lf 893029) (lf 95667175669776))) (node (node (node (lf 13624270987) (lf 1335398) (lf 13624270987) (lf 13624270987)) (lf 1384611) (lf 99740291233316286277107722) (lf 7718330419)) (node (node (lf 1812111379) (lf 16643981379) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486540) (lf 132505178595529) (lf 3457297)) (node (lf 10805780617) (lf 1482805) (lf 1794139) (lf 3162451)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 66528037642313) (lf 10939990040))) (node (node (node (lf 112711552966797) (lf 15369355310) (lf 112711552966797) (lf 112711552966797)) (lf 100616656707719) (lf 6241755211) (lf 16443662549)) (node (node (lf 1220629) (lf 133055537627226) (lf 1220629) (lf 1220629)) (lf 1071953480082866318) (lf 14698569875) (lf 3473695)) (node (lf 50031738707987) (lf 12282290327) (lf 1810525) (lf 3490145)) (node (lf 1318945) (lf 1441187618913386528) (lf 1630361895557480490) (lf 10469269532))))) (node (node (node (node (node (lf 1204359) (lf 105563585773596) (lf 1204359) (lf 1204359)) (lf 18144022437905) (lf 581699) (lf 131407411962027)) (node (node (lf 25840603766799) (lf 136351119769646) (lf 25840603766799) (lf 25840603766799)) (lf 3288670247) (lf 6241755149) (lf 9150688575524852891828)) (node (node (lf 46732801155093) (lf 16107044960) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622121) (lf 5973385299) (lf 3260709)) (node (lf 102815008792731) (lf 12953510057) (lf 53332555702301) (lf 3178857))) (node (node (node (lf 10134610055) (lf 102265185058846) (lf 10134610055) (lf 10134610055)) (lf 88521357631641) (lf 13893181639) (lf 16175177933)) (node (node (lf 113810124972175) (lf 113262180548666) (lf 113810124972175) (lf 113810124972175)) (lf 102816082665643) (lf 1504246261309030414) (lf 16443613373)) (node (node (lf 100615985504407) (lf 131957099724906) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 14564352199) (lf 3244349)) (node (lf 8043618172539944263826) (lf 1116998272785121432) (lf 53332555800657) (lf 3252619))) (node (node (node (lf 1812062219) (lf 12483584058) (lf 1812062219) (lf 1812062219)) (lf 352291) (lf 15638077641) (lf 1657386792527724592)) (node (node (lf 114908697059469) (lf 128655746220096) (lf 114908697059469) (lf 114908697059469)) (lf 4094042157) (lf 53331750412365) (lf 3293443)) (node (lf 10330573015638421454868) (lf 102816619602099) (lf 53332287234073) (lf 3342661)) (node (lf 121506572230797) (lf 35738222026805) (lf 2007269) (lf 113259361976336))) (node (node (node (lf 15944059559947) (lf 16241279011) (lf 15944059559947) (lf 15944059559947)) (lf 1876137) (lf 120410282221707) (lf 134706483585203)) (node (node (lf 82814444134824463330082835) (lf 13825261646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1360113478899384334) (lf 1080978823360118984) (lf 3277079)) (node (lf 17044376608787) (lf 12685058227) (lf 1558295504352788506) (lf 3359067)) (node (lf 1288047087694561294) (lf 106115557138589) (lf 132506789159081) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 10469769244) (lf 1335443) (lf 1335443)) (lf 53328528793617) (lf 696397) (lf 1062978719843958954)) (node (node (lf 43432789794827) (lf 113261912113206) (lf 43432789794827) (lf 43432789794827)) (lf 1384615) (lf 13758980237) (lf 942183)) (node (node (lf 117108525703317) (lf 1876070) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 6241820693) (lf 3309867)) (node (lf 102814874558603) (lf 16711606441) (lf 14832853197) (lf 3391851))) (node (node (node (lf 13355901063) (lf 119857371365406) (lf 13355901063) (lf 13355901063)) (lf 106113677910169) (lf 1646665) (lf 8855504637150434525356)) (node (node (lf 113811198697611) (lf 12483084346) (lf 113811198697611) (lf 113811198697611)) (lf 129205167038635) (lf 131405666967695) (lf 16376496316)) (node (node (lf 12282175639) (lf 136355548954736) (lf 12282175639) (lf 12282175639)) (lf 132503030800529) (lf 14967005335) (lf 3375425)) (node (lf 1286173) (lf 1414163272303001626) (lf 1585320401054597152) (lf 3219847))) (node (node (node (lf 5033517067) (lf 13825064995) (lf 5033517067) (lf 5033517067)) (lf 1400995) (lf 15638012041) (lf 1085498367919587536)) (node (node (lf 7674566190327676371080) (lf 13825065027) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218155) (lf 62127843434513) (lf 3514795)) (node (lf 119307280507029) (lf 102816619585683) (lf 14564368537) (lf 3342667)) (node (lf 121508719763613) (lf 35738221977629) (lf 6913024039) (lf 9664512016))) (node (node (node (lf 95117487743115) (lf 100067235512366) (lf 95117487743115) (lf 95117487743115)) (lf 1026919682631073954) (lf 129206509461643) (lf 134156727763122)) (node (node (lf 10403111059) (lf 136353267253326) (lf 10403111059) (lf 10403111059)) (lf 131403519221903) (lf 63228026200147) (lf 3277083)) (node (lf 50029725442067) (lf 2007221) (lf 121510733373595) (lf 3539291)) (node (lf 87421577519247) (lf 12953559197) (lf 1117020815994978472) (lf 15369175064)))) (node (node (node (node (lf 1543626759) (lf 128653330300956) (lf 1543626759) (lf 1543626759)) (lf 53328528777241) (lf 1876169) (lf 62129722712109)) (node (node (lf 81605370723237347941498886) (lf 15369420854) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1384585) (lf 15906611405) (lf 8121131097)) (node (node (lf 17044108140563) (lf 16241279077) (lf 17044108140563) (lf 17044108140563)) (lf 97318524526737) (lf 14295916693) (lf 3506479)) (node (lf 120407194820755) (lf 16711590041) (lf 14832738461) (lf 3342701))) (node (node (node (lf 9740205152083120300038) (lf 10604036126) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 106113677893777) (lf 5436416009) (lf 16040943823)) (node (node (lf 113811198828687) (lf 136351925076026) (lf 113811198828687) (lf 113811198828687)) (lf 129204361715851) (lf 131405532684431) (lf 134156258083004)) (node (lf 100615985488007) (lf 8855234388183685070992) (lf 122060287918230) (lf 3506497)) (node (lf 85837127537679366701088780) (lf 103916399648923) (lf 133056209641634) (lf 85771570872336))) (node (node (node (lf 13624254603) (lf 1335392) (lf 13624254603) (lf 13624254603)) (lf 434211) (lf 58829174317131) (lf 1085497268139327664)) (node (node (lf 7674638256168252833928) (lf 15704342595) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 101553901283135817486237712) (lf 3211529)) (node (lf 119307817394325) (lf 6863008549520194945170) (lf 136903762026649) (lf 3490127)) (node (lf 8117414157133615939732) (lf 106115557187757) (lf 66528037642343) (lf 136349106503696))) (node (node (node (lf 95118293082253) (lf 113261375242286) (lf 95118293082253) (lf 95118293082253)) (lf 88859811120682653817520134) (lf 1053962173263995018) (lf 16712114419)) (node (node (lf 14161240211) (lf 14630568026) (lf 14161240211) (lf 14161240211)) (lf 131403384938639) (lf 16309199059) (lf 3359007)) (node (lf 32437673615371) (lf 3691307031) (lf 999920078253801626) (lf 3408225)) (node (lf 999887088878043278) (lf 1581121) (lf 1630362445917470794) (lf 133051108442136)))) (node (node (node (node (lf 9597689991) (lf 10603487262) (lf 9597689991) (lf 9597689991)) (lf 35736342700049) (lf 125358554317000) (lf 132507057873101)) (node (node (lf 87420906365063) (lf 133053121708086) (lf 87420906365063) (lf 87420906365063)) (lf 58827026571307) (lf 1695823) (lf 16712114393)) (node (node (lf 87421443301523) (lf 15704342630) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849705) (lf 16443482325) (lf 3359035)) (node (lf 120409073868947) (lf 16711491737) (lf 14967070879) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 136350046027806) (lf 110512261177481) (lf 110512261177481)) (lf 864779649745649808) (lf 14564270279) (lf 1974385)) (node (node (lf 7600842271574514024582) (lf 12885688384) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8633913990596238000266) (lf 8781650092566125297806) (lf 3187075)) (node (lf 6715326495144419672198) (lf 63225475784723) (lf 1777753) (lf 3195205)) (node (lf 121506840682651) (lf 103366643826842) (lf 958565) (lf 100065222246416))) (node (node (node (lf 11476885643) (lf 15704342563) (lf 11476885643) (lf 11476885643)) (lf 1417379) (lf 120410416455883) (lf 7718199347)) (node (node (lf 1812127763) (lf 119860592590926) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 114912858284177) (lf 3490065)) (node (lf 14563942553) (lf 4094074931) (lf 51133398212635) (lf 3277139)) (node (lf 1302559) (lf 12685107381) (lf 66528037642281) (lf 95667712540696))) (node (node (node (lf 918828891648401546) (lf 11677777966) (lf 918828891648401546) (lf 918828891648401546)) (lf 100617059360903) (lf 6241787981) (lf 16443662517)) (node (node (lf 15944596496403) (lf 136354072559706) (lf 15944596496403) (lf 15944596496403)) (lf 1071953480082833550) (lf 16309182611) (lf 3490079)) (node (lf 50031738707979) (lf 100617260679318) (lf 53332555817045) (lf 3514795)) (node (lf 18144022470681) (lf 175926222913568) (lf 131407546245347) (lf 10940022812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ea499c4fb0a69 0x21ca49ac7cb061a 0x1f0a49bc30d0626 0x24de49b87bd0616) (w 0x23bc49cc4cb0945 0x248249dc92f1216 0x24fe497893d8d16 0x12fa4a0c445083d)) (q (w 0x19224a1c4c3087a 0x1a4c4504945926e 0x1e163d98784928f 0x1cbc4a4c7b30ded) (w 0x1fc24a6c1e31297 0x1ecc397494f8a92 0x254e4a583fc92a3 0x24bc48385490fe9))) (q (q (w 0x255e0bd81e292ab 0x23fc41f88b70422 0x256e34587f092b3 0x2576481868b1215) (w 0xefa4afc05b0171 0x136c25f496181de 0x1ce6368873892c7 0x253c481496587fe)) (q (w 0x1b3c39b494f924a 0xefa4b3c6ff07fe 0x1eac3d4496982ca 0x25ae222855a8f53) (w 0x1c424b6c553083d 0x8442d7496f8f66 0x23dc0bd88ae92e3 0x25d64a4877492e7)))) (q (q (q (w 0x1a2c4a3497783ce 0x25e6345892e928f 0x24944bdc68d1131 0x1ecc38f4947928e) (w 0x1f3a4bec7750e3f 0x1ee24bfc92109aa 0x1c224c0c83b09aa 0x104412d87450ee6)) (q (w 0x2616349889c9307 0xffc4c3c9510e21 0x262e23585709313 0x13024c6c4fb0ae1) (w 0x12244a0498f804e 0x1ecc3cd49918982 0x136c26f841e9327 0x265e231841e932b))) (q (q (w 0x1e52380c6d10e01 0x104430c87410f4e 0x1b7e3bf86de8c33 0xa741e049998f42) (w 0x1c440f282e502ca 0x18224cdc6d30dee 0xd441de499d8cc6 0x268618583fe933f)) (q (w 0x268e47d85831031 0x269638a879f0df9 0x20624d3c98905c5 0x1a2c45b49a98796) (w 0x8842d749ab915e 0x1a2c46249ad89aa 0x26c6096853a935f 0x8444d9c17b03c9))))) (q (q (q (q (w 0x26464c884c2936b 0x25124bdc68b12f5 0xa8417249458bae 0x84410687ca936f) (w 0x26ee39783fe9373 0x26f612883550021 0xd1438187ad0e35 0x4ec0fd434584b6)) (q (w 0x10f4222853a8e37 0x27060188280937f 0x10f421684d9083d 0xbf402e860c9387) (w 0x271e4d281e4938b 0xfec0f283c512d1 0x1b4c366872f0dfa 0x79a4b4c7110e2a))) (q (q (w 0xd5a4e4c20b0236 0xb3c35749cb86ca 0x1c7c39749cd8596 0x274630e864e939f) (w 0x7624e9c61d0c19 0x19dc33749d587de 0x276630e860893af 0x276e1fe894b03cd)) (q (w 0x228a4eec39304dd 0x7e24efc3ef07ca 0x4a40fa49e18252 0x1dfc3be49e39046) (w 0x16b44f3c73713cb 0x1d524f5c3fd13d3 0x1dfc3ab47558f3e 0x129c4f6c7170eaf)))) (q (q (q (w 0x25d42d649ef85ce 0x27ce3d9876693e3 0x1b3c39149f58eea 0x27e63d8872093ef) (w 0x27dc3b649fb8df2 0x215642a801093ef 0x42425c84b0021 0x211c008485790ae)) (q (w 0x27f60c18185108f 0xfb435982d50809 0x27761cc89dc93ff 0x28062c7845f0aed) (w 0xff24b6c54f12d9 0x1b3438a4a0393ce 0x281639a82e70e2b 0x17142e383f50d5d))) (q (q (w 0x2382503c26b04da 0xb9a504c857015a 0x69a369c6d30e22 0x420d3c1a90016) (w 0x1ab20d4c41f10b2 0x1bda388c5c50b8e 0x1a3444746f79326 0x2114008485991de)) (q (w 0x1c663688718908b 0xfb4505c3150809 0x283e2c7841e941b 0x7da367c6cf0dfd) (w 0x2dc17e46ff815a 0x284e39e84109423 0x285612782510779 0x285e2e285c70d5d)))))) (q (q (q (q (q (w 0x20fa4eeca1513ba 0x1c2a50ac8250d1a 0xc02365c25b0d96 0x3d41bc801100b2) (w 0x1c2e15383c1077a 0x19b250cc0ab03ed 0x28762e08a1b8b8e 0x287e1df805f0779)) (q (w 0x1dd2510c05b0785 0x28961738a2392de 0x14da513c19d03f5 0x2b44254a2989fa) (w 0x934128837e9457 0x28be15a82fa945b 0x664518c0ab03f5 0x28ae51588ba9467))) (q (q (w 0x7ea51ac2b50c19 0x232a51bc0b70b4a 0x28ee4668a398d12 0x28f6445868d1199) (w 0x28fe449868d1215 0x19b2520c63b0d75 0x28141fe4a438cee 0x291e0cb81f4948b)) (q (w 0x1dd4524c7b30ea1 0x1da2526c4a71497 0x19dc3514a4f8f62 0x294e3aa86fc94a3) (w 0xca42024a55894e 0x11b42b84a5787da 0x22bc1e5881494b3 0x206c1e588b494b7)))) (q (q (q (w 0x297e4b381e694bb 0x42530c8410021 0x21440084a2d945a 0x203c0b688f090a3) (w 0x17042e3866a94c7 0xb9c4d281e694cb 0x165c1f981da94cf 0x270c315864e94d3)) (q (w 0x9341404a6b883e 0x194422385ee8503 0x5ac40a4a6d8ca6 0xef2537c8af106e) (w 0x1952538c3d5068e 0x13aa539c4450896 0x130426184450912 0x29de366879c94eb))) (q (q (w 0xb643064a798c92 0x1ecc3c64a7b8596 0x98c13483a48f67 0x29fe18483fe94fb) (w 0x2a0602a805b0199 0x17e432289930f19 0x2a0e11381f48f1b 0x122c23a4a858252)) (q (w 0x2dc543c5750af6 0xcce14883329513 0x42545c29908a1 0xefa546c1390266) (w 0x2a461b28a8f86d6 0x2a4e1fd89cf075d 0x1c0c54ac7ad0d79 0xba254bc25b0006))))) (q (q (q (q (w 0x261c1fe4a998542 0x1af40014a9b85ca 0xbc26046bd8d7e 0x2a760cb88568d7f) (w 0xafa54fc9cf07f9 0x1ec43894aa18592 0x273c1fd47138e42 0x273e4e783b08e43)) (q (w 0x2a8e45b82a1110d 0x107a552c19d0ae9 0x1b443924aa789ba 0x94c2e085b68da3) (w 0x1c9605981f88b6f 0x1944329844709d1 0x16c02e861089d3 0x2aae30e860a9553))) (q (q (w 0x1cd23a8c9930ea1 0x147c2cc46cd8d9a 0x1b36366879c9327 0x283a3cec61d0d59) (w 0x2ab62b88a0f8b16 0x1ac2557c51b0d0d 0x21c3e54ab186d2 0x1e7c3c84ab39062)) (q (w 0xb2c16882fc956b 0xa3614682fc956f 0x1e3a55cc2a10bf5 0x184c359478f8f62) (w 0x147c3594abb878a 0x1cf43d6875c957b 0x2cc05b8a608ebb 0x2b061ed86b0957f)))) (q (q (q (w 0x2322561c6810d61 0xc243e94ac58caa 0xb7c1858ac79106 0x2b1e49b8ac69593) (w 0x14f2565c4fb0af5 0x107a566c02d0062 0x26fc29b8acf8a32 0x18ec25f4ad18922)) (q (w 0xc425d4ad3816e 0x109c25c4ad58052 0x22ec0598a2a95af 0x2b660cb81fa9457) (w 0x193c32982950bdd 0x2b7616883f495b7 0xe9a56fc42b0a79 0xa844514ae184c6))) (q (q (w 0x2b96289841e95c7 0x17b2573c3650741 0xa02574c6a30532 0x2bb61bf8aeb851e) (w 0x2bbe09881f501ea 0x33a3eec7dd0021 0x2a5439e4af18082 0x16d239ec4110006)) (q (w 0xfac0e94a958c72 0x9740084af380e6 0x101414883a484bb 0x2bd604c81f6874b) (w 0xf0a57bc35106fd 0xf143594af986a2 0x2bf628d86ac95f7 0x16d257fc6d1075d))))))) (q (q (q (q (q (q (w 0xfc20f45b58b82 0x280c2d5403f84ce 0x2c0626a85ae9407 0x14da581c77f0f41) (w 0x11942bb4b0589f6 0x25b44d84b078b1e 0x2c2628f866a9363 0x2c2e31b846b0971)) (q (w 0x2c362f485510d45 0x14da587c2990d45 0x342588c53d087e 0x16aa589c4910932) (w 0x2c5e0f18b1592ea 0x2b2c2b881650afa 0x15d258cc4fb0b36 0x19c258dc57b0916))) (q (q (w 0x1ec437c4b1d86a2 0x115422d873c963f 0x27ee4fd83b088b7 0x15d42b8806108e9) (w 0xda433386869643 0x129452585a89647 0x110c0204b258996 0x2c9e14b8443804a)) (q (w 0x255c3b4cb1f0ed1 0x159258fc17b0aca 0x1daa594c45902da 0x15843c8c7910f3e) (w 0xef2595c4590bfa 0x16ba596c36906e6 0x2cc60f28b2f92ea 0x78a599c089099a)))) (q (q (q (w 0x7c0204b3582d6 0xc0259bc0d701a6 0x2ce631d828d851a 0x2cee0308059097d) (w 0x158c59ec9f50b55 0x2d063118608967f 0x1df25a1c22d03f1 0xd443364b039606)) (q (w 0x2d1e0c481f6968b 0x2d2604c822d03e1 0x2d2e2d78a4b0945 0x9ba5a6c3c50781) (w 0x2c3c57483650c42 0x2d4659781e2969f 0x19e42a68b4f0cdd 0x2d4e2658642969f))) (q (q (w 0x85c41181851001 0xae457c4b558416 0x2d66345887e96af 0x21f45a78b5b910e) (w 0x13242d74b4f9082 0x2d7e10587de96bb 0x20025b0c7770b55 0x15f4358858307ca)) (q (w 0x1d1e3a3841096c7 0x16b25b2c68b110d 0x12fc3ba8b67898a 0x2dae32686a296d3) (w 0x2db629a802f0a6d 0x12e25b7c4c50971 0x130a5b8c4bf0056 0x2dce56f842b004e))))) (q (q (q (q (w 0x2dd65b6842d0a69 0x107a5bbc4cb0c8d 0x21f45a78b798c46 0x2dee4fa85ac969f) (w 0x21ca5bec3910fbd 0x2dfe0fe8211080a 0x2e0633d83490cd9 0x2de23a0c7410821)) (q (w 0x2d3e5a784f710fa 0xfea5c1c6770cd5 0x1dfc1e28b858e6e 0x88c2d7877d0d5e) (w 0x21bc34f838b10e6 0x14fc43f8b4f0d26 0x132c5ba85550fbe 0x1df631b888310ee))) (q (q (w 0x1ab25c3c0e50ac5 0x2d7c4114b898cee 0x44546812316bf 0x1df435d4a8d9082) (w 0x5ec1d9477d90f6 0xa744be83ac9717 0x14fc30688710b52 0x122c1e2833b06a2)) (q (w 0x1abc3378ae90afa 0x1a4c43786771712 0x1ae443f8b4f10fa 0x21ec2d088770996) (w 0x21f420f877d1106 0x19ec1a4866e8efb 0x2e360bd856492fb 0x14d429e812f0ab5)))) (q (q (q (w 0x1d163a28410971f 0x1df643f877d16c9 0x9ba5c8c4e30ca5 0xd9c53d864f0bca) (w 0x19bc357848b0922 0x2e4e31886771712 0x16b25cac6310d75 0x2e662528b979496)) (q (w 0x21045c94b9b8112 0x1df443e841f169e 0x10423bec87f16ca 0x29342d7475d8eba) (w 0x2ba428c8b88949b 0x19e45a7887d0c62 0x21cc19887bc9727 0x1db25cec211041e))) (q (q (w 0x2e4c35d476d8efe 0x14642b84b938efa 0x2e860d0857a973f 0x2e8e43c858b1711) (w 0x1d9e1fd89510ecd 0x21cc0b8821d0aca 0x29ec1f6887108a6 0x2c3c400826f07c6)) (q (w 0x16541e2836710f6 0x2e24357857d0a32 0x19bc5a7887d1082 0x2e4c35c877d0cf2) (w 0x1df63be8b4f1746 0x2d6a420c63115b5 0x43c291477d8efa 0x254631b86ba8a47)))))) (q (q (q (q (q (w 0x182c304806308e5 0x2e8e2be86ac9727 0x1ae40fa805903f1 0x2e9e04481e4974b) (w 0x2245d4ca5503c9 0x16d612985b49757 0x1a1a1adc25106b5 0x9441ac46878b8e)) (q (w 0xaee12782ba86b3 0xaf215fc24f057d 0x93414142bd849e 0xd5e12883568507) (w 0x17aa317c5c50c5d 0x170c2f645eb8b86 0x17be2e185ee8bdb 0x272a500c59d1401))) (q (q (w 0x166c56549cb84a2 0x2b4e2d28ad29597 0x2afa563c3f7158d 0x171c5574abf815a) (w 0x2a861278aa0955f 0x2c8a54ac2531529 0x9344e04b238b8e 0x16fe2df86749383)) (q (w 0x1172212c4070849 0x91c152445d8812 0x17862dd85e0854b 0x13ca30dc5bd0c35) (w 0x91413b44f38816 0x108e203842284ef 0x29a22d9c24b0b65 0x167452c407d80fa)))) (q (q (q (w 0x29662d08ade8ceb 0x27724c5c59d1315 0x9241a249dd87b6 0x116e204845a868b) (w 0x29aa385c25f0e15 0x1b1c0014a6984d6 0x1b2636480028d8f 0xa360c6c10005)) (q (w 0x1b1400146c38d86 0x39e37180e68007 0x96a362c70304b5 0x1c1c12d46e38e0a) (w 0x96e384825a8e07 0x10421b1c71d06c5 0x1d0c20847058e7e 0x1bc63d886f08823))) (q (q (w 0x39a374c7ab0dd1 0x1e7c36e40e78f56 0x1bce3bf86f28dbb 0x1baa370c73b0dc1) (w 0x1cec37a46eb8e76 0x1c1e3d687828deb 0x1b6a384c7ad0e91 0x1ebc36046db8f5a)) (q (w 0x1b8e3d786e28d83 0x1b0a382c7af0e09 0x1e9c3a046c38f4e 0xe3cc80028e3b) (w 0x1042381c7990e05 0x1dcc36344118f32 0x1cee3b987448d8f 0x1b22395c72d0e55))))) (q (q (q (q (w 0x93400846c98e5a 0x9861308010849b 0x42129c2530021 0x944008424f849e) (w 0x97e12f801084a3 0x42396c84d0021 0x2174008473f9042 0x1d0e43480108e83)) (q (w 0x423a2c8650021 0x21b400847498ffe 0x1dfe43080108ee7 0x9ba008c7bb0021) (w 0x3413740098012 0x3e007826e801b 0x9be2dc840d0b65 0x2c8a2d9c5c11529))) (q (q (w 0x83c59947838a2a 0x1e7e52787528f33 0xdfa3d3c37b1395 0x2412847ab8052) (w 0xf2c1fd47ad801a 0x1ec60b888008f5f 0xaf23ddc4970ca5 0x3cc57647ff80be)) (q (w 0x17c0d24821800e 0xb2c15e484d877e 0x3dc42ec3c3077e 0x189c56d48618016) (w 0x21a62898b0890cb 0x21b633685150ce1 0x12a4535ca5303c9 0x12e402e8476952b)))) (q (q (q (w 0x1da42b34adf8982 0x1ac416c862e9613 0x2cce1f584049647 0x19c25d6ca770c8d) (w 0x16c15e4baf8b62 0x3c0048a609763 0x13b43374bb3801a 0xa745964bb58676)) (q (w 0x29ae53584a4976f 0x29aa5dcc0070355 0x2eba5ddc089099e 0x1aca5d7c33b09da) (w 0x4f45304bbd87b6 0x13c422d4bbf826a 0x2f0639c83fa88b7 0x21f41ca839b1765))) (q (q (w 0x2f163aa84a89787 0x194a5e3c94b07f5 0xf943584bc98c42 0x2f3608a853a9797) (w 0x1e2a5e7c0290499 0x18745c9478b8e76 0x2f4e04f81f897a3 0x29825eac19d0aed)) (q (w 0x15c42ba80ef00c2 0x10125ebc53716da 0x1ab25ecc32907ae 0x2f6e3408b239646) (w 0x19225eec6810d59 0xcda5efc3ff0d9a 0x3e44104be1870e 0x2f8e1b986b29043)))))))) (q (q (q (q (q (q (q (w 0x7740ec80e90221 0x2f9e015853c97cb 0x186a5f4c48b0c11 0x2eca162c5f7058a) (w 0x8745014bb390fa 0x1d763ae84f297d7 0x15825f6c5b50cd5 0x2fc62768bef88b2)) (q (w 0x1aea5f9c0190849 0x1b243a64bf58b46 0x4a429b4bf78032 0x165c20f4bf98b46) (w 0x13dc2914bfb8b2a 0x146457e45238cfa 0x2ff629286ba95fb 0xfea5ffc2230fbd))) (q (q (w 0xfbc2024c018446 0x14d407985029807 0x13b42b14c058a76 0xfbc1988404980f) (w 0x85c43987bd1002 0x30260fe82230442 0x302e220843d0c9d 0x303632984470ca1)) (q (w 0x128a607c1290a75 0x19aa5f9c4a517e6 0x14ea608c67d09ee 0x19fc3364c13825e) (w 0x11d260bc349182b 0x1dc42c44c19891a 0x123c06745898e3a 0x274631889d08ee3)))) (q (q (q (w 0x2a3409c812d16bd 0x166c27d8bd6951b 0x2f5e4f385aa96bf 0x2f043c04c1b87f6) (w 0x307e0c88aca983b 0x30860d084710af1 0xf02611c4530949 0xf2c5f54c2587b6)) (q (w 0x18744ce879c97d7 0xd9c1ac499d8c62 0x14d2613c3c30782 0x27c40f14c299816) (w 0x111422589d09857 0x18c430e8c29185b 0x19fc1a6866c9853 0x30c633186ae985f))) (q (q (w 0x2e4a619c10901f5 0x3e44304c319862 0x30d615783c090c3 0x16362c8858d083d) (w 0x1f7c04c82210f79 0x7d44f181f7151a 0x14ea4f1c1fd1046 0x1a3c43f4c378852)) (q (w 0x30ee31386ac9873 0x30f61bf836506b5 0x107a61fc5e3083d 0x107a620c5510a9a) (w 0x25022abc5590aae 0x1aca2acc5190922 0x79a4a0c62514f6 0x15d2621c0c5028a))))) (q (q (q (q (w 0x11945a04c45831a 0x18941f186b29683 0x1a0c1ef86b0988f 0x1acc1dc860e9893) (w 0x2c1e2328b070c46 0xd62625c59b0d75 0x2c1a626c3c101ea 0xdfa583cb410d72)) (q (w 0xd1c1df4b41869e 0xfcc3594c4f87ba 0xabc5d94c518c4a 0x1794148865098a7) (w 0x21ca62ac61d0c62 0x27dc2b14bff97fe 0x17a62f48bb298af 0x31661f883f31765))) (q (q (w 0x116a62dc62d0d65 0x3164358445b89de 0x13be2be85831002 0x15f42c18c511001) (w 0x30e661c888498bb 0x1df44be82b10bd1 0x14e2158c52f177e 0x21c22f4c77d0882)) (q (w 0x2c3c0bd838518a6 0x17a427686630ac6 0x1aec2d188230562 0x21c45ab8bbe8563) (w 0x13b40b2817b0bd2 0x2df22f4c5610aca 0x293c3bb85ad0416 0x168c41185e916fb)))) (q (q (q (w 0x110429a45e98d76 0x17a262fc77d18a7 0x2e443de45e98996 0x12942d68089173a) (w 0xac45be88229723 0x182430686bb0b46 0x17a626585e908a6 0x1334329832b0f79)) (q (w 0x1ddc5c84b7d898a 0x15843b58a4f0eaa 0xac45bf8b7a8eef 0x18243068a7b0592) (w 0x168c411877708a6 0x13dc20f8b7d0d76 0x178c5d9877d09da 0x21f42f488830bca))) (q (q (w 0x166c62f42b1870a 0x140433845e989f6 0x21c43d88b3e8eef 0x13b41f182230b2e) (w 0x21cc5c486af1746 0x188c3be87df1766 0x15541c2838f0716 0x1a4c4378c410aa2)) (q (w 0x19dc43e853f10fe 0x13dc20985988efb 0x18c41f98c5f15d2 0x2e2415886af0d72) (w 0xe145d9862518ba 0x2c3c351855d10fa 0x21bc33b887b0efa 0x2e22158c87f0d26)))))) (q (q (q (q (q (w 0x1df643e8b4f141e 0x1df42a885e90d45 0x30e433b82b110f2 0xcac32b42b196b6) (w 0x2d823bec62b0bd3 0x158431e8a4f1812 0x1ec6276853f17fa 0x189c5a7c63d0d75)) (q (w 0x19ac29287b11746 0x220422c849f0b6a 0x2d864f385ae8f63 0x31042aa87b10fbd) (w 0x30e45ad867710fa 0x1ac23d8c87b0562 0x184c3574b7d85b2 0x29dc1fd8643078a))) (q (q (w 0x16b43c0877b0e72 0xe2c3ef88730446 0x8744394b7f8722 0x31645d9880107da) (w 0x1a4c43f4b9186d6 0x17542658b7f10de 0x2d6c61c86770d46 0x30241e28bc096ff)) (q (w 0x1f7c43986af0ede 0xe441c586270ac2 0x19ac437841f09da 0x21fc2da86931822) (w 0x21f45bf88830bc6 0x19dc351888108b2 0x2c3c2778b5b1872 0x2d6c61c87b10cee)))) (q (q (q (w 0x78a158c2b110f6 0x12342b847b18236 0x163c5c44881892e 0x13ec2cd8c411102) (w 0x30e45ad887d16ff 0x16ba5cec2b110f2 0x124420f4ba393ca 0x30261a883be9783)) (q (w 0x13ec2cd8c53141d 0x19dc351887d16be 0x30e41588879173a 0xd3433742b196b6) (w 0x6741e04b9d8cf6 0x2f0c1cb8bfe98a7 0x1dc0664bc39766 0x1abc1f2859897ff))) (q (q (w 0x1aba62cc6771712 0x189c5c44c5d8c52 0x8a40fb4c5f883e 0x2a340fc4c61814e) (w 0x278c3de8b55014e 0x7f410582211046 0xac44a8887693c7 0x10ac4c7853a951b)) (q (w 0x10543408ae8931f 0x28c04e8a6096ab 0x318e31286ae94c3 0x3196310832b0ca5) (w 0x319e28f85151315 0x107a5edcbdb083d 0x191a5eeca0f17ba 0x16342bb4c699606))))) (q (q (q (q (w 0x10542138c0498d7 0x31be02d84be98db 0x1662085c10b01f5 0xc443654c71882a) (w 0x31d61ff8c73861e 0x79263bc3db0779 0x114c25f4c7982ca 0x4ec55f81fa98f7)) (q (w 0xd44438817b1046 0x158c349816510de 0x13b427d84ff10f2 0x21fc2da866b0cda) (w 0xac443b877513e6 0x30e44438a8d0cee 0x298416d80ce90e3 0x2e4422784ff0d5e))) (q (q (w 0x2c3c574866b1786 0x1ef42aa85b50d46 0x278c26284d50fbe 0x21c42d585a903fa) (w 0x220c158887710fa 0x30e44438a8d0cee 0x122c56747bd90f6 0x208c4f18b1890e3)) (q (w 0x2efc09d87df08da 0x4541588877025e 0x1f7c346886e8fbf 0x101419389dc8fbf) (w 0x2d643de482387b6 0x13fc09a85368f7b 0x21bc1bd853a9107 0x16d434984410cda)))) (q (q (q (w 0x1a8c43e887f15d2 0x1ef429f8c390cee 0x258a3deca8d110e 0x2d643de496388c2) (w 0x277623084b88f7b 0x2b5a4f1c4d9154d 0x13fc29b4a8d89ba 0x30b457e841e954f)) (q (w 0xd9c1ab4abf8c3a 0x2c66194865295af 0xf0a5acc22b0809 0x304420f4b9186aa) (w 0x18cc35d4bbf8b6a 0xac443b87bd1787 0x2b962458ae48f7b 0x1ef415885a110ed))) (q (q (w 0x190c58185ae8f7b 0x14f42598572985b 0x140462244b38b3a 0x311628885028ae7) (w 0x2d6a63ec493083d 0x168435d4b5b8cee 0x3206158887718ff 0x13fc1ab838f16c9)) (q (w 0x2d8c335866d07e2 0x30e42be86b109de 0x21ec3de85831002 0x30e2277c87f0b6a) (w 0x320431b84ef16b6 0x13be43c82b110ee 0x156c21387df0a79 0x117c4b685b51822))))))) (q (q (q (q (q (q (w 0x2dfc2b8898b110e 0x21f45af84fb0a7e 0x30e43de857d10f6 0xac443b84ef0b3a) (w 0x13be58186488563 0x303a3dec4d51602 0x4c40fa47df92da 0x21de4fb83b09003)) (q (w 0x21e627d84270a69 0x1e4a43dc67f0d61 0xb54357487d8eae 0x13546348b0090ff) (w 0x2d7e27785ae96b7 0x7e25b1c12703f1 0x5c42b14b65814e 0xb4079824c981f))) (q (q (w 0x30e609c81fa805b 0x3072634c42b0a75 0x60c4224c818796 0x321614e82e49907) (w 0x2262643c21d1125 0x1e042d64c898d1e 0x323609487e09917 0x3232647c2b50785)) (q (w 0x2642646c8a10a92 0x2964215853b0a22 0x320e0c28c829923 0xf0a649c21b1125) (w 0x152460d4c958572 0x32664c382e4992f 0x1b1264dc5411305 0x152a64ec305060e)))) (q (q (q (w 0x5e43634c9f8232 0x120430d4ca182ea 0x186e2c18bea8903 0x96a5f5c3c707f5) (w 0xf0a651c305060e 0x329e1e08ca586ce 0x225c007800d1089 0x32ae0c983c09953)) (q (w 0x32a2656c583167d 0x14443354ca98012 0xf943594caf8a36 0x32ce1f283c09963) (w 0x130a65ac0a105fd 0xa0c1804cb7815e 0x3941a24b399672 0xbfc55083009973))) (q (q (w 0x32f61f886b09977 0x11da57dcafb07f9 0x27d42b04cbf8912 0x6544224cc18b56) (w 0x12342394cc38332 0x1292662c6110c16 0x225c6544a4b9496 0x209410588929953)) (q (w 0x2cce1938b32998f 0x110a664c355077d 0x110e06780d30526 0x3a60ec80e903b9) (w 0x19ee1a6867b0cd9 0x332e1e080f50779 0x16aa666c2d10ca5 0xb5c03f4ccf8eea))))) (q (q (q (q (w 0x2112668c1d503ae 0x32a2669c0ef1676 0x79266ac3930732 0xa5c0214cd782da) (w 0x86c3fd404382c2 0x10ac05184ba99b3 0x10ac05184c099b7 0x337e507857499bb)) (q (w 0x338629a802d0a75 0x338e078802704a1 0x3396131831914d9 0x14f429b843f19bd) (w 0x2b660998ad899cf 0x14ea4e7c9cf07f9 0x4e442b4ce9988a 0x33b6078825099d7))) (q (q (w 0x15ec2bb85131781 0xda41ab4cef887a 0x1302678c6710cd6 0x4cc5234cbf997e) (w 0x33ce21f842c948f 0x13f467ac53d0a6e 0x33e627d867099ef 0x13ec33583690ce1)) (q (w 0x33ec1ab867099f7 0xacc6134cfd89f6 0x93c1268300984f 0x34060af824299ff) (w 0xff2389c7130761 0x30ca681c3cb0432 0x144429d4c3389fe 0x1f2a682c42b14b2)))) (q (q (q (w 0xc2c184890709c2 0x2a760cd8a9c9a0f 0x1f72684c13303e9 0x33bc25f4d0b8266) (w 0x66c0fb4cef8986 0x343e55a85fc9a1b 0x1662688caeb1879 0x1ac43578d13892e)) (q (w 0x345e33683b71a2b 0xb8a275c49109d5 0x261c1714d198e32 0x10342dc8a96930f) (w 0x112c220853a9a37 0x2e7e3028b9e9a3b 0x33ca558c3671561 0x33ce29e85370056))) (q (q (w 0x30f268fc6a10cad 0x2a6a690cd110052 0x164c2bb4d23878a 0x31ea693c1891a4b) (w 0x16d43364c7b898a 0x34ae13a89029a53 0x34b6360870d04ed 0x19e0338069152d)) (q (w 0x1a60b780ff0371 0xd5a0b7c6771689 0x122c1b3860f076a 0x34be31186ad0d5e) (w 0x1abc2b583b50c1d 0x34bc620456b8d5a 0x19dc336866b01f2 0xd5c2b58c589a63)))))) (q (q (q (q (q (w 0x32bc698826d0b8a 0x19b433580f91a5e 0xf8c357456b8cee 0xd942e187ad0c4a) (w 0x15ac58786a31396 0x19dc336866b01f2 0x182c24686108ad7 0x22c04a87b89a5f)) (q (w 0x20b404387c69a63 0x133c3244d319a62 0x30b62658c2c9a67 0x16ba695cd2b1125) (w 0x34d62658a4b9496 0x1f0a69bc07901ad 0x34e645f8829041e 0x229c416816b1015))) (q (q (w 0x34f626584a49a77 0x1914265830b1175 0x25441446438c86 0x243a14d3f9176) (w 0x226a0c919001a 0x1eb26a1c31b062a 0x211a18dc31b062a 0x3516456800d0012)) (q (w 0x351e09280b103f1 0xbea6a4c79f0949 0x34004824f049a 0xbec02c8bce9a97) (w 0x3c6a24bcf85fa 0x35362be86b29a8b 0xf02392c5a50e49 0x332c5e74d4f8332)))) (q (q (q (w 0x352e0078d4a9aa3 0xa9c6a8cd510781 0x15b428985029aa7 0x24006873e9aab) (w 0x355e41a800f106a 0x3566357851f0d0d 0x3c4254d5b8d66 0x35764618009001a)) (q (w 0x357e31a8319179d 0x4ae13f812b06fd 0xbea6b0c0b11095 0x2ac6b04d638c6a) (w 0x35960af81f89ac3 0x212a6b3c5a317f2 0xefa6b4c1950332 0xef26b5c3c30596))) (q (q (w 0xa3c17d4d6d86d6 0x35646234d6f8522 0x2f4a6acc3e30c4a 0x2af43434d71845a) (w 0x125c31a862e957b 0x273435886af057a 0x18bc31a82bc9ae7 0x106428f86b3059e)) (q (w 0x2df43564d739ae6 0x35d607a837e96fb 0x35de18082ab1975 0x10742e285990d59) (w 0x33926bcc5c70836 0x35da672c6290c6a 0xf026bdc1fb0d72 0x35b26bec2a7156e))))) (q (q (q (q (w 0xa3c17c4d7f86ca 0x13544754d818522 0x65442b4d83899a 0x359a6c2c8ab0332) (w 0x35946704d67824e 0x93c1bf80310052 0x168c02f81950776 0x13ec0d54d87824e)) (q (w 0x2c41ad82271ace 0xe0c003812b1a8e 0x16cc3364d478b46 0x20742a487d89b13) (w 0x23fc2a487ea9b17 0x17be68e85ee9b1b 0x14ec01985510085 0x14dc34f866a8087))) (q (q (w 0x22ac2c188049b1f 0x364e31686ae9b23 0x12926cac6131a99 0x18743284d979492) (w 0x366e22c84a29b33 0x34226cec4590949 0x13fc67a4d9f8306 0x168c0ca8d089b43)) (q (w 0x29405580109a13 0xc46744da38162 0x2c40fd4da5959a 0x36a62d18da78272) (w 0x93c27e8a8915b1 0xacc2d1819d1b52 0x2f143b54a89856a 0x28b256cc5610842)))) (q (q (q (w 0x9fc1bf4bc58276 0x36b631c8cc49b57 0x28b26d7c0f90785 0x36c609d8099013e) (w 0x168c09c802b03f5 0x36d615683c09b67 0x6640fb805b0781 0x36e631885b49b6f)) (q (w 0x338e0fb8ce3077d 0x338a6ddc6770d5d 0x1745654ce39b6e 0xbb61768d7e9b7b) (w 0x36b26dfc4970c5d 0xad43084dad856a 0x1abc6df86b09b83 0x15241108b5a9b7f))) (q (q (w 0x14dc5b6813e96b7 0x32d613d8cb49b87 0x9ec6e2c0a105f1 0x147c5e04dc7863a) (w 0x37261f183bc9783 0x6442bb4dcb86a2 0x19dc2814dcd88e2 0xb3c16a82fa9b9f)) (q (w 0x132c2d64dd18d72 0xbfc02d82be9ba7 0xa3c1318d6f1bab 0xf40b14d6f8522) (w 0x32aa6ecc2391baf 0x2f8c3ce4cab87ca 0x2f043594be38c3a 0x30742d64bc18d5e))))))))) (q (q (q (q (q (q (q (q (w 0x377634788369bb7 0x1aba6efc0610345 0x20f26f0c68307be 0x20dc2da867b0d1e) (w 0x195a6f1cde10c3a 0x1a444124de58522 0x2c3c33b838f107a 0x37a634988369bcf)) (q (w 0x355c1c78deb904a 0x1a8a6f1cde31bdb 0x10d43ae4def8d06 0x16ac1a08483020a) (w 0x1a40dd81b90b5a 0x1bc44f283af181e 0x1cc439b871f13e6 0xf2c0b883fb0e5e))) (q (q (w 0x283c5fd882f0ff6 0x20c411186b10afa 0xe1441487db104a 0x20d41b58395072e) (w 0x178c34188331056 0x209c6f38d571bde 0x189c62040699bc6 0x1a0c1b586af106a)) (q (w 0x1ac2034c0691bda 0x11642b2410586d6 0x1cc6272841e8683 0x10b2419c30312c9) (w 0x378e2818c05000e 0x1dba6f3c2a10bf1 0x11ac25f4ded8e32 0x12ec35c84bc9bdf)))) (q (q (q (w 0x12f631986548977 0x37c65fd83f30d6d 0x2c409b827f0065 0x37d62a487da9be7) (w 0x35d60988d751001 0xda433380f906b5 0x37e609a873e9bef 0x37ee29a844116e9)) (q (w 0x27126fec6390d75 0x126c03f49c5856e 0x75c0ee86b300a6 0xe6c1ca8d569bff) (w 0x380e34588369c03 0x1c6c0cc81951459 0x7fc3d84e058276 0xf041598cec8f63))) (q (q (w 0x8944184e07877e 0x32a24dcc9b90f72 0x200a196c327065a 0x132c5984e098b26) (w 0x1a16342841e9c17 0x27ae1e5821d13d5 0x47e08f81251089 0x126c03c83f50d65)) (q (w 0x355607b8d549c1b 0x24ca530c0a914c1 0x18e451a49338b36 0x1c6e2d1871a946b) (w 0x34e266ac38919a9 0x167c69349b99372 0x47e093811e9a4f 0x27723bec4e30ef9))))) (q (q (q (q (w 0x169463049dd8c6e 0x2d1e2cf8b4698c3 0x291a546c5a11519 0x168466e4a478b46) (w 0x336e2d08cda99bb 0x34123d6c00f0f59 0x4946b84d058b42 0x33961358ce49a73)) (q (w 0x36aa6b8c6311b31 0x16845b94d99827a 0x148e2a7852296e7 0x31b24c7c5a1131d) (w 0x168443c4c6d8b42 0x92e1258d1a90f3 0x356268dc6b919e9 0x18e44e24d5984d2))) (q (q (w 0x1d76205875c938b 0x2ce25aac41d16a9 0x168c3ef4b398c76 0x36ae1358df08fbf) (w 0x33ba6f8c02719e5 0x1ec7064cef8b3a 0x2c2e2ce8b0a80f7 0x148a546c6331519)) (q (w 0x154463645238b2a 0x346e31d8d1a9c1b 0x309a583c58f160d 0x168c7024c278016) (w 0x325e1118c969c0b 0x351a648c5a11921 0x126403d4d47800a 0x383e167862e80f7)))) (q (q (q (w 0x15be030856f08ed 0x2f9a6a2c8ad1a89 0x9fc61e4be7804e 0x1400381a29c23) (w 0x385630e889c9c27 0x7ec5dcc0051771 0x38664f285aa9c2f 0x2e4a70dc3811a95)) (q (w 0x387e20d8e1d8b8a 0xe045d94e218b82 0x13b467a4bb3870e 0x170c2e286509c47) (w 0x389e216853a9c4b 0x201a714c1831001 0x17c5e74e2b842e 0x38be0c281f69c5b))) (q (q (w 0xaea718c12703e9 0x38ce305860900c6 0x38d63e584cf11c1 0x38de05a80af0e7d) (w 0x38e631d80b50d7d 0x1dca71dc00f19fd 0x38f6004800d001e 0x11642b34e3f923a)) (q (w 0x390e22c85fc9c83 0x692722c5150a6d 0x113c0204e4781de 0x20624d80809c93) (w 0x29c43ffc7ff077d 0x6921eac3d504d2 0xefc1de8861055a 0x1e463c885fc94e3)))))) (q (q (q (q (q (w 0x29c61a88a710cdd 0x3172725c6290d65 0xef2726c629157a 0xde41de4e4f859e) (w 0x26640624e5185f2 0x3400782529333 0x1eb2729c5c10012 0x3c1264e55868e)) (q (w 0x1ca272cc00d1caf 0x1840d247038e06 0x15ea394cccb0782 0x40c0334e5b8b3a) (w 0x19e0dd81b901fe 0x2db207fc4fb0cd5 0x59c364410389f6 0x464364416782d2))) (q (q (w 0x15da72fc7471cbb 0x11c45d04e618326 0x18d419282fc9cc7 0xf041f08e549ccb) (w 0x16dc3074e678786 0x39ae63987469cd3 0x39b63c18d550d61 0x14dc29e843f159d)) (q (w 0xabc4cf8d58959f 0x36646fc4d5987ae 0x39be31c86109bf3 0x39c61c2838f1ca5) (w 0x39ce02f80631595 0x1f72685c1391a15 0x1f7273ac131026e 0x243f7800d001e)))) (q (q (q (w 0x172c6994e778fde 0x5ec37e8bab14ee 0x39e604484cf1366 0x93a73dc2a71995) (w 0x237a73ec00f0012 0x214273fc59b0b42 0x2394007800d0012 0x223c34988e69d03)) (q (w 0x3a165e086529d07 0x26cc743c16b1019 0x5ac40b4e8983ca 0x27e41d683af0542) (w 0x22ba745ce890df2 0x11644784e8d8d1e 0x17442534e8f91c2 0x3a4e347891e9d23))) (q (q (w 0x32a2743c17b1d0d 0x243a1838b0d22 0x1eb4521800d001e 0xe543148e530b8a) (w 0x116458f4e958736 0x2aae3188aaa9d2f 0x32a474cc6930e81 0x3a6e1ca839b0716)) (q (w 0x3a761c586931951 0x1aba74fc3950736 0x3a7c4874ea187b6 0xe6c1ca8e9b0012) (w 0x34349890e9d37 0xe6c1c58ca91d36 0x3a744874e9b872a 0xe541cd8e9b001e))))) (q (q (q (q (w 0x1a4434989229d37 0x3a7e644889e9d3b 0x36ec1c58ea39d3a 0x3a5674a8e9b07da) (w 0x2152752c1150a6d 0x243a488570b06 0x215a753c00d001e 0x3aa6006800f0012)) (q (w 0x3aae10d82170f69 0x7740eb805300fd 0x5c40bd87fa9d5b 0x226c6ce888e9d5f) (w 0x81c10587ca9d63 0xb944d289b29d67 0x3ade00680109d6b 0xb92754c9011d51))) (q (q (w 0x243a04a239446 0x243c75cc00d001e 0x35060078d409d77 0x27b617289ed0949) (w 0x339a75ec0871d69 0x24ca673c59b09f6 0x24ca75fc4410896 0x37ea760c43d088a)) (q (w 0x19bc078825108da 0x107c438851f0206 0x2c6c6738acb1d7e 0x3afe27d859b0aea) (w 0x25de6e9809512ed 0x1012761c63b1675 0x261c1fc4ec58462 0x3b1e157899e930f)))) (q (q (q (w 0xff2764c02703e9 0x8241fd4ecb8616 0x173414485e09d9b 0xc240438a5e8513) (w 0x171c2e186a29d9f 0x2b2449b88c89da3 0x226c13a891e9593 0xcd2769c2e7136e)) (q (w 0xa4c19a4ed58522 0x101276bc0d3019e 0xde417d4ed98642 0xab44cf4edb877a) (w 0xe7c7404edd87ae 0xd443374edf872e 0x16cc30382bc9dc3 0x3b9619384049dc7))) (q (q (w 0x194a570c26915c1 0xcc6318861d0662 0x37ba773c8770ac9 0x7926f7c6370b3a) (w 0x3af2774c17b010e 0x1ce46004eeb8542 0x338e67181f49ddb 0x11c43084eef830e)) (q (w 0x2d762a28b5c9de3 0x262a779c5410e75 0x121430c4ef5941e 0x3bde15b82fc8c33) (w 0x1092320c6410bf1 0x2bd23a6c6c90e9a 0x11b425f4ef9830a 0x5dc35e4efb813a))))))) (q (q (q (q (q (q (w 0x187c230860c9dfb 0x28de0b28a369dff 0x1aea3aec4350eb9 0x1dd46e94f018c6a) (w 0x10d621a873c9e07 0x2fea4f4c9e907fd 0x3c1631486b3181a 0x27943238d950b59)) (q (w 0x365639a873714ee 0x2ca2783c5410e8d 0xa41414f098ed2 0x160c607428385f6) (w 0x3c360b583ae9e17 0x27aa57fcaff0f01 0x19dc3584f0f8b06 0x250c27584be9e23))) (q (q (w 0x3c4e1b786b089d7 0x3a163148c0d1d09 0x194c5398497083d 0x3bf60b98efc94e7) (w 0x1e4a78ac68113c5 0xc0c1734e199c32 0x3c6650786b09e2f 0x3c6e048808d0d8d)) (q (w 0x194a78ec0f906ad 0x29ca78fc61d0c62 0x26941724a738a32 0x2cae2768b2a9e43) (w 0x1844554805f19dd 0x33be22c8b8c9553 0x3c8e38287630a95 0x3c9616482d50c19)))) (q (q (q (w 0x194c32a862b187d 0x1cc62718730987f 0xa841d64f27987e 0x3ca608a8956875b) (w 0x3cae1b7836b0d5d 0x3652796cc0d1781 0xd9c6df4f2f89aa 0x27b2798c2690d06)) (q (w 0x2fec5614f3388b2 0x3cd63418dbe9587 0x374a79bcd9507fd 0x1cbc1fd4f399902) (w 0x3cf614c86509e77 0x26ca611cc230c19 0xd4c3bb4f3f812a 0x2ae622c8ab88eef))) (q (q (w 0x26da2e4c5c90c89 0x3952389c2a10e26 0x9341bf4f41854e 0x39540078009001a) (w 0x1b0c37681809e87 0x79c4d282e88ddb 0xb6416783c0934b 0x333e29f8cce9e8b)) (q (w 0xf427a3c53f1405 0x1540ed47038e06 0x3d2e04389da9e93 0x1f4a7a6c0b50601) (w 0x360e6c187c70996 0xefa58bc16d162d 0x19520e7c1cf037e 0x13847a7c5e5065e))))) (q (q (q (q (w 0x3d4e18b82fc9ea3 0x2540f34f55854e 0xc7413c82fe9eaf 0x9e414882fe9eb3) (w 0x39f60068e7c9eb7 0x6fc6248f1106b1 0x1aba7aec3e50316 0x188c03f4f5f8b8a)) (q (w 0x2c08482bd03b6 0x3c443598359059e 0xe5c1cf87ac80ff 0x3c446898dba9ec3) (w 0x3d867688f609a27 0x19dc5218b0f1ca5 0x3c00681a49ec7 0x107c31386b29ecb))) (q (q (w 0xf7c7544f6797f6 0xcbc3d64f6987c6 0x1ce453f4f6b8656 0x24bc30e892a9edb) (w 0xe341c18f429edf 0x393e1f18e4e9e87 0x3dc61ef836f0d5d 0x246258bc583162d)) (q (w 0x1fc1df4f7394ca 0x9a41678c4c80ff 0x1ffe3ff83bc989b 0x15a63598569077d) (w 0x182a6a0c9191a81 0x3dd635c8e531cfa 0x16b261ac3e31869 0x22c54d4f779446)))) (q (q (q (w 0x3cb461f4f798612 0xf0462e82c90d02 0x30fe35c83e31e8a 0xaf2796c3e31c95) (w 0x3d142bc80630c06 0x1ac41df86b30f06 0x32ac2c983e50326 0x2eb65d686fc8af3)) (q (w 0xc2c2658d951341 0x3df62f386549ef7 0x180e03186031831 0x356a5bbc30b16ed) (w 0xefc3d683511e8a 0x16643884c19942e 0x3e0634489089eff 0x374a7c1c68f0e81))) (q (q (w 0x23b2581cb771606 0x374a7c2c88f0d22 0x18427c3c4cb09de 0x332c39483590cca) (w 0x3dda308c6b9077a 0x1ca61588d831592 0x23ea665c57d03b5 0x26827bbc81902da)) (q (w 0x3e2e6e98f8993ce 0x3e363d68e7d0785 0x31e27c7c42d0a71 0xa743c083c10e02) (w 0x1ca66c187290b5a 0x31e61e784c71935 0x322e2668f6d1915 0x322c64dc6930f9d)))))) (q (q (q (q (q (w 0x3e4e7b687809f23 0xac27cacc8b0f7d 0x3e461588f951f22 0x30fc4638c551ab9) (w 0x794252816508b2 0x1e043ba87011492 0x1f0c39484cd0b5a 0x3b447c88829117a)) (q (w 0x245a394c2b11a62 0x152c3b284110d22 0x102423e850b0862 0x1e0425284a70b5e) (w 0x30fe2668f6d0eb2 0x1fe1f2807f0781 0x31561de839f1cf9 0x1acc03f8f5d1c9e))) (q (q (w 0xf9474187290afa 0x166c1cb8ed1047e 0x16840fe85550b46 0x1ca634687d680ff) (w 0xac451e8f951916 0x23cc2c44f5d90b2 0x11643468f6e9f23 0x11f428584311f22)) (q (w 0x129c2d78b770812 0x1d643c087a3094a 0x1ca430984cd1eda 0x3852394c57d0d66) (w 0x1d643d18eb116ee 0x13347b68e158c26 0x1acc39487bf1122 0x21647ae8a3d0afa)))) (q (q (q (w 0x34c40d783e50af2 0x168c15881fd047e 0x240a03fc5a100fe 0x1ca644985798d26) (w 0x266c397407f80fe 0x105462e8ae89337 0x19dc2cd8d791a26 0x8cc7c28edf07c6)) (q (w 0x18443574d138aaa 0x3152308c625055e 0x31562aa83971ec2 0x2540f285831e11) (w 0x20ec7bb88fb124e 0x138c2cc4eb19032 0xcac3408edf8ca6 0x1ae47968c5d0c52))) (q (q (w 0x3c267848cd69ebb 0x22f44638f858b06 0x3dec40388291a7e 0x31543088f5d1d62) (w 0x18461cb859b1af2 0x3e5673e8f650785 0x18441f18f61073e 0x15546bc83971a26)) (q (w 0x8b411981fd0b36 0x3d744d089068c23 0x2524397890118aa 0x20c42cd8a6303ca) (w 0x298c1cf8f6894c7 0x22fc4708831012a 0x8b411981fd0c22 0x266e4cd83fe8c23))))) (q (q (q (q (w 0x16ac0b384c71e0d 0x27940f28b5d0b5a 0x298e39787371292 0x161e2c385850e8d) (w 0x3156401896719ad 0x2d742d68c790b55 0x1dd4182830707f6 0x160c4a4899b0e5e)) (q (w 0x218c489892f03ca 0x206446c8f7711f6 0x147c76f4c79812a 0x1ae462e86291e5a) (w 0x1abc27189929a27 0x3b7e30e8f1f0d66 0x344a783c68d1039 0x2edc71f4d138656))) (q (q (w 0x1abc181832f05ca 0x2ca44958f6f1dbe 0x1be437e8a4f0e2a 0x25447f858319ae) (w 0xac4783868d1a26 0x19fc6544bb78b36 0x187476f86af065e 0x227c5278b291136)) (q (w 0x160c66b86890df2 0x2edc44888031142 0x2547bd8c791a26 0x28f450a82b10b36) (w 0x31e65e38cd6976f 0x3d7604a881d11fe 0x1a344488c791005 0x28f450a80951eba)))) (q (q (q (w 0xac42cd8bb7078a 0x8b43088859147e 0x7f4158807f0466 0x15f42d6407f8b42) (w 0x2ede1c8807e8c23 0x31e604a83c51335 0x298c4b7801b05cd 0x31e41fe89db0e5e)) (q (w 0x1b242c34a63812a 0x2d7406f81690036 0x25bc4f281e505ce 0x276c39787371292) (w 0x31e604a8c7907fa 0x25a414e827105d1 0x25a61a8899f15ee 0x1f1c41683091335))) (q (q (w 0x3d7615885a31a62 0x10c423e857f1e45 0x129c25285ad0b5e 0x13347b687590f02) (w 0x246c48587d711fe 0x4bc4b44f6191ba 0xc2434487d492d3 0x168c69889691336)) (q (w 0x168c70183e50562 0x5041f28f5d1ec2 0x166c5db807f03fa 0x16842d18d31047e) (w 0x5946044f5d8562 0x1c0434481e51196 0x393c7a14f618f02 0x3ddc1a88a389eef)))))))) (q (q (q (q (q (q (q (w 0x3d842d6857d0d66 0x1f0c41484cd13be 0x230c45f88bb119a 0x7f411f8d311eba) (w 0x2edc15885a10752 0x28e603f812f0b46 0x264a7aec70119ad 0x1abc04182c91626)) (q (w 0xf8c4b4899f0d66 0xd447bb8f4302ba 0x23bc416868911da 0x4bc2d182b103fa) (w 0x5762cd82331af2 0x3dc4195832f1c7d 0x13144978f6f0ca6 0x1dd459485ad1ba6))) (q (q (w 0x335c37c8949149e 0x242c47f881d0b06 0x264e15880950d72 0x25a47bbc3e31e85) (w 0x1a2447e4f97825e 0x3e6e344881a9f33 0x24a453183031dbd 0x219c46d8917125a)) (q (w 0x1dd43448b291ba6 0x335c37c8949149e 0x3e647bb80951f36 0x3cb47a14a639af2) (w 0x203463c830b11f6 0x15f4479885311a2 0x35e404a8f9714c6 0x3e6a479c59b025e)))) (q (q (q (w 0x4bc53188f30b06 0x166c6bc80951f2e 0x2544c98f971f02 0x23ce158859b1af2) (w 0x3b1c7bd8d131d61 0x4bc2d18f4307c6 0x20f24c9c59b1af2 0x20c441f89930d12)) (q (w 0x16840fe815d11e6 0x1fc2d18bb70562 0x2f220aeca390466 0x231c26288c90606) (w 0x2ca42d68dd305ce 0x1c543ba8f4304e2 0x1bf44a48af7149e 0x335c2c188cb0df2))) (q (q (w 0x20a469f88bd0d12 0x22fc45d88cd100e 0x28e4119815d1186 0x2edc2d1859b025e) (w 0x1ae42d0807f0562 0x1cdc1ff407f83fa 0x23ce1f98e4a82bb 0x264e46f81711015)) (q (w 0x1f042668f9312e1 0xfcc6a24a3983fa 0x19dc7888397161e 0x504645857d187e) (w 0xe444444a638d2a 0x1684453855514c6 0x267432488b294c7 0x15f429c88b10d32))))) (q (q (q (q (w 0x22d4210845308b2 0x1a2425384a50b5a 0x14fc3ac87810f46 0x22240978a391eda) (w 0x133453188b70d1a 0x229c45487c10612 0x1684698859b03fa 0x29fa51cc5a3047e)) (q (w 0x26d4531c9490e5e 0x16846988e7f0f8e 0x1eb47b14bb78b46 0x19dc1f98b0f1793) (w 0x322c2be8c3f1e22 0x308a61fced10d2a 0x226c14e87551c2a 0x3bac75a86fd0e02))) (q (q (w 0xe5c61f88911e7e 0x50435c8309099a 0x30fe64d87be9847 0x34c42cd8bb71846) (w 0xe442aa85a30b42 0x15047c84c238562 0x2d742d68971090e 0x1b743ba84878186)) (q (w 0x234426686fd1292 0x1b7c4f2848698f3 0xb92243c8d1099a 0x1cdc38b83fd0756) (w 0x23fc63c81e5090e 0x298c79f44878612 0x1f3a243c48714c7 0x121c63cc7d70d16)))) (q (q (q (w 0x7f451c8c23176e 0xac42d08d310b36 0x168c11f81af00fe 0x23c453187ca847f) (w 0x7f411f88ab11c2 0x166c2d0807f0562 0xffc1818f1e847f 0x374c45884c51166)) (q (w 0x1cbc3ba8b290b5a 0x335c37c8949149e 0x22a440280951b22 0xb841d84487914e) (w 0xb8639b872307fa 0x143406d84830869 0x6ec4ab85ad0b56 0x1bcc36789e50372))) (q (q (w 0x202c1e5858305c2 0x213c4718e7f1326 0x24404a808d119e 0x1d720dcc59b0b42) (w 0x141c07284830cbe 0x6ec1d785ad0b56 0x202c1e585831e16 0x16844718e7f1326)) (q (w 0x1ebc40640e58b36 0x6e474489490e5e 0x1a4c40a41bb8b36 0x1cbc3d784359006) (w 0x6e474483911292 0x392241c59b0562 0x1be452789f90de2 0x6e474489490eea)))))) (q (q (q (q (q (w 0x3c1c40140e58b36 0x16ac22a8ef28a1b 0x1cea378cb5d171a 0x2d7437885810afe) (w 0x1bc45f58ca28de3 0x202440887fd103a 0x6ec07283ff0f5e 0x293c39787750906)) (q (w 0x6e474486f91292 0x1fc15881fd090e 0x8fc119859b0b42 0x6e61e58bc681cb) (w 0x2384478880f1e7e 0x8fc11980e51156 0x168403f82b103fa 0xe4441240e58b36))) (q (q (w 0x20fa0ddc5a31bd2 0x6ee0dd823f9c06 0x152a072c5a301ca 0x120e2088765135e) (w 0x1e642d684310afe 0x13345d588b91182 0x1f0c26684a508aa 0x20a445f81fd0282)) (q (w 0x22f42d088bb0b46 0x141c24144318b36 0x23042d685ab0992 0x2e3422a85831172) (w 0x8cc40385831e16 0x293c3aa87750862 0x5ec37c86fd1292 0x22ec69f88bd1366)))) (q (q (q (w 0x39445f88a31052 0xac42d185a10b36 0x1fe0a081fd00fe 0x3152072c3e51335) (w 0x393c73e44318422 0x31343d64483877a 0xef2243ca170906 0x121c359450787ca)) (q (w 0x1dc0ec44879e22 0x1400381a48de7 0x3d14157860a8ebb 0x395454747fd8d72) (w 0x1eb47ca4811801a 0x238e1f08db49183 0x3ada243cc49090d 0x3e324cdc009001e))) (q (q (w 0x1eb251cc3df07c6 0x1c0d6436986d2 0x155c6eb4a63800a 0x424074859717f6) (w 0x155e03b83f304d6 0x752379c3f30de5 0x165c62d4a8f821e 0xc247754bab87e6)) (q (w 0x4341f881d6976f 0xda61b486b09847 0x24aa624c06d0199 0x16847414aa39546) (w 0x1b4a62ac391189b 0xffc52f872f06ee 0x10c2369c0950422 0x844369889101ca))))) (q (q (q (q (w 0x39615880950b36 0x10c6448869311ed 0xe5c75c4c5b8b36 0x194c32a8f450bca) (w 0x247a645ced10d72 0x159426284591e3e 0x1dd437c8a4f0b5a 0xe7c2434c9b9292)) (q (w 0x13140b28c8a890f 0x121c2be85ad1936 0x1dd42aa86931242 0x31746544db59292) (w 0x19dc74f4de9961e 0x385644e83971bd2 0x18426dac5551b6a 0x24846458487098a))) (q (q (w 0xddc174871713ca 0xa742aa82b10d26 0xe7c75c43778782 0x227c1ac868f0aae) (w 0x200c1cb8de90cee 0xefc1bb889d0f7e 0x79466b811502ca 0x15547688db503ce)) (q (w 0x28e21acc2b1012a 0x1cbc4a481e502ca 0xd641e2839f07f6 0x1554768821118b6) (w 0xc241858303012a 0xac403f8c5501ca 0x396002842c80ff 0x1fa1acc4730a72)))) (q (q (q (w 0xdde4a3807f8722 0xe7e498868f1249 0x1684477809512d2 0x844097891d1eee) (w 0x1fe03f82b106ee 0x2bdc14e8271134d 0xf1434488ed133e 0x121e09785a10422)) (q (w 0x9c44c3829d1b95 0x1a244768af71e86 0x121c09785a111ca 0x155e1f18ec6890f) (w 0x166c35c8f051a25 0x3d0c1f185a111ca 0x1f1c09785a111ca 0xc0c185830911d6))) (q (q (w 0x1684346888f090e 0x1c5e3468890890f 0x248a372c6e50239 0x25a43e3c6890d16) (w 0x91c12282e892d3 0xac404a8968848f 0x35e47a149698422 0x166c4b483e507c6)) (q (w 0xac42438377025e 0xe4462d407f80fe 0x24821bbc59b11fe 0x248c788857d1936) (w 0xc2c457817b1e7e 0x1b4c34986910606 0x121e1e282110562 0x15542438f7b1c29))))))) (q (q (q (q (q (q (w 0x1fc1bb8c4d0422 0x121e4a383c50562 0x22bc369cbc71e7d 0x25a610882b10d26) (w 0x121c4b486d31111 0x1fc1bb8c4d0422 0xfcc6dd44878562 0xe0c71e49698c4a)) (q (w 0x2074782891d071a 0x247435c83c50796 0xc0c185892f07f6 0x3cfc4a489670e5e) (w 0x121c1c888b711de 0x168410882b106ee 0x1a2c47b437780fe 0x22ba4c3c59b090f))) (q (q (w 0x1a2c47349a78d16 0x328a626c5a11473 0x1dd437c8a4f0de2 0x1bc61088f3f1292) (w 0x315620384091529 0x243462a82470de1 0x1bf44b387150d16 0xf1c62680951e7e)) (q (w 0x261c10889a702f6 0x91e158807f06ee 0x91c4d386d31899 0xddc10882b1130e) (w 0x1ae4632407f80fe 0xdde03680ce848f 0x242a369c68f1205 0xe444ae46f18d12)))) (q (q (q (w 0x227203fc07f0e52 0x116440b49a79ba6 0x315635c8cc4989b 0x316e10e82250f6d) (w 0x3d0a632c1210e7d 0x116c2b14c8b9d8e 0x168c0dd445b8aca 0x2400787488377)) (q (w 0x1440404c9b801a 0x20632980d701aa 0x33161f983f11a89 0x1aca5a4c1851691) (w 0xa841d84db58b26 0x2400787449b97 0x8744054de9801a 0x38f62bf87469c2b))) (q (q (w 0x1ae430582cb1c65 0x19b407c89ca8c17 0x3c743364e9f8cd6 0x184c5814eb78cd6) (w 0x1fc0dd4b038afa 0x6ee4ef880680ff 0x1334329832b0f85 0x1eb276fc6b9098a)) (q (w 0x1a4c4624ef387c6 0x1fc7a1c88b1e0f 0x3db62cd88bc9ec7 0x23327b1c3911ec5) (w 0x1fc4628f630d16 0x3d8e34788ca80ff 0x26bc4664f77918a 0x3e0610288069ef7))))) (q (q (q (q (w 0x201a5c5c2a11715 0x18a476f4f8d8b06 0x2ca276fc4cb1192 0x1e445c64f938b06) (w 0x63c42547918542 0x3e5e2cc86b29f2b 0xa547ccc2c91cf9 0x32263488c88852b)) (q (w 0x39f27cdc3ed1c99 0x3e761df83c307ae 0x1dba7cfc16b03c9 0x3e867c982051eba) (w 0x27dc2b34fa3812a 0x11640b68bba93ef 0x20e477487d09f4b 0x8147444fa79162))) (q (q (w 0x237c417880d012a 0xfa47294fa99152 0x1a3471f4fab87da 0xe4c1cc8cd51f5b) (w 0x160c4f88cd69f5f 0x1c5e38b88fe9f63 0x3ece102820f0f6d 0x3ed61f683e91c7d)) (q (w 0x3ede13483e91b7d 0x15a27dcc39d128d 0x1fa2b4ca170906 0xdcc3364fb99f72) (w 0x3ea666b8fa886e7 0x32606580c90939 0x1ee27ddc59b1181 0x209a66ccfb319b2)))) (q (q (q (w 0x3ee27d9c8a7012a 0x3ec203fc07f0712 0x3a544a34fb98996 0x3a247d488049f7b) (w 0x315470f8e7c9f53 0x203a70fce530d72 0x3e9c47c4fbf8402 0x1fd411188c89f4f)) (q (w 0x84410587e49f83 0x285c79683689f87 0x84411187da86d3 0x1f8c79f87da9f8b) (w 0x24ba7e3c7e90fd6 0x1fc27e4c89d0d1a 0x35727e5c7e10d26 0x2e2435882d907e2))) (q (q (w 0xe0471f4fcd8cee 0x3f461c08e7c9f9f 0x3c006800910a9 0x1ed41938e769fa7) (w 0x20727eac20f0416 0x6da7ebc8ff162e 0x13cc207850900d6 0x1b0c00186d90ebe)) (q (w 0x8143ec406b811a 0x85c3fd41b78416 0x37a20dbc1b70fb6 0xca4782440f922a) (w 0x132c0b58b308a13 0x1fd43f487e3012a 0x190417146c38fb2 0x1ecc3d485b10d36)))))) (q (q (q (q (q (w 0xa7433982710e32 0x1dd43bc84ed0ce2 0x267c5388af70f02 0x4542d58b3f06a2) (w 0x1a2458b858311da 0x202c47788e91cfe 0x19062cd82df11d6 0x190404a8e0b1d61)) (q (w 0x344c11d46418b36 0x152447746d997b2 0x3ec46c6475f8fd2 0x25543af80950996) (w 0x59436c86411b16 0x1fc60c88c11ab2 0xe042cd8d7905be 0x3ba40354641870e))) (q (q (w 0x1e0438086f519ae 0x45c08c85ab167e 0xb0458b85830d12 0x23bc69d8e811cfe) (w 0x229c42788cf1016 0x16bc26589a280d7 0x3ea44a487750b56 0x1fc361806b012a)) (q (w 0x1fa2361c59b05be 0x1ae16f807f00d6 0x16ac2be8e4b1d4d 0x2547d489490eea) (w 0x166c6bc86c300d6 0x38fc7b78b1880d7 0xcc43da46c38d72 0x255436185490fe6)))) (q (q (q (w 0x3ec46e984c5099a 0x1dd46c685831f26 0x3ea437c8949149e 0x1ac6c5875f012a) (w 0x166c16f807f0c82 0x2152035c3870702 0x25470f877f1f0a 0x326c007800d0012)) (q (w 0xe1c03583ed1d02 0x1ae2cd8d790702 0x23ba198c0951f71 0x1a3c47646419472) (w 0x1aa36cc8e70d87 0xe2c11f406b8716 0x1fc0db806b0eff 0x8dc6c1406b85be))) (q (q (w 0x39541b48a3993fe 0x16bc2be86b30906 0x7944a487750b56 0x59450b8641012a) (w 0x14e21b4c3ef1832 0x1ac4241837b0f06 0x129c2be84210d66 0x120e50b84cb1ba6)) (q (w 0x29c679681bf17b1 0x2c663d68e7d0779 0x1dd4241895514e2 0x79437e89490eaa) (w 0xda429f875f012a 0x1fc50b8c1902ca 0xe2c1c083ef05be 0x15f451c4369870e))))) (q (q (q (q (w 0x3b92241c5ab0b5e 0x14242414a39846e 0x34c40f289490eea 0x229c73f817b1472) (w 0xfbc35c88e51d02 0x1f0479f87c88a13 0x177c1228d2c94e3 0x916186864905ce)) (q (w 0x177e4598f3f11f5 0x22da122c68b0489 0x177c12288ff02f6 0x464026840914e2) (w 0x79c0f284a5022e 0x1c045248a771f8e 0x1e043ba877b0e32 0x1fc51c84831b06))) (q (q (w 0x91604a83ef05be 0x3cfc241c8f51fa5 0x132c2d787810e02 0x166c1228d45081e) (w 0xca427442458a12 0x1ae45d58a390c52 0x1c4475c44e987de 0x1a2c3ba85ab0afa)) (q (w 0x351424189b31292 0x25412284e91c7e 0x22da122c59b0a12 0x3f1c79f85098a92) (w 0x24aa5d5cd8d0ebe 0x15f44a087f30a92 0x12946e9845308b2 0x28e42748d8312aa)))) (q (q (q (w 0x13a63af83ef0d72 0x13a473b85491c7d 0x1bf44a487550eea 0x1d7c6c680951756) (w 0xe1c2cd8369048a 0x1fc1ba83810716 0x3f52122c06b05be 0x7f42028381070e)) (q (w 0xfbc16f807f048a 0x1ef2035c77f00d6 0x1b8462142458bae 0x30d446343698e02) (w 0x22f44d984591146 0x79425281650b36 0x1e043ba87011492 0x1b8634788c489d3))) (q (q (w 0x16b42be8fcd1eed 0x35741d38edf09d2 0x13a616f807f1f86 0x232c08a8af71145) (w 0x1c0434481e71366 0x132c5624a398f02 0x3db2562c6b9098a 0x152456285af1472)) (q (w 0xa441478299119a 0x1fc7e187e5071e 0x26cc4514a3985be 0x22f43c08f610e02) (w 0x15f42c985490b56 0xdbc1c286b1119a 0x22ec51c84e906d6 0x20a47e18d3f0fca)))))))))) (q (q (q (q (q (w 0xb7c03f85a100d6 0x1a0c33f8a3a89d3 0x28e62d5857d0d62 0x3b7c51dcfb11ed9) (w 0x306616f807f1f86 0x372a61accd71ed9 0x2f8c45188c702d6 0x15f41e283df1192)) (q (w 0x16bc2d58a390996 0x25243ba86f913f2 0x3f0c2748807186a 0x22ec16f807f1a7e) (w 0x28e62d0806b1052 0x28e42a483851199 0x1fc2d0806b0fca 0xa6c0404a3985be))) (q (q (w 0x23243e1832f158a 0x1ae426284cb099a 0x306451c8d5d1476 0x3f0c2748807047a) (w 0x1ac41488bb1a7e 0x1ae16f807f0b42 0x31da040c3271d89 0x285c72a84e99cfa)) (q (w 0x28ee3e6899a9473 0x3aac3ec82210f6d 0x39dc10b8c9a958b 0x30d61f680809833) (w 0x1f8a035c5a300d5 0x166c6c645098a12 0x310e16d80d08fc7 0x1d7c689c4cb12a9)))) (q (q (q (w 0x34ee2d585ad1a5b 0x372e10782210fb5 0x372c3dc820b0f69 0x1fa410b880a9b97) (w 0x1fd410b88189bd3 0x39dc10b88129c17 0x14840884c199832 0x290a290c1d303b2)) (q (w 0x9a47cd4e4b8f5a 0x18c430e8e329d57 0x3ac61eb8ec69c67 0xef275cc02715ed) (w 0x3a547558e551fa2 0x34ea76fc3db142e 0x5942be81e312ea 0x177a4bac57b0ae2))) (q (q (w 0x1c041738a71061a 0x19042d787810e32 0x243a2efcd311b06 0x1eb471f8a718d16) (w 0x2c044bc897e9dd3 0x1cc0ed49798b5e 0x8dc599407387d6 0x23ec18687c89667)) (q (w 0xecc0f0817b05ca 0x78615087190da2 0x104593844d0a75 0x1f240bd87c09ec3) (w 0x3db60f381e3010e 0x94a7b7c4190ab5 0x2c527bbc135027a 0x1a2c3eb4b158afa))))) (q (q (q (q (w 0x16bc4bc897f1f0b 0x1f524bcc9490eea 0x34d27cdc8ed099a 0xc46884fa9812a) (w 0x14ec7dcc821187a 0x1f1c1cf4fc78a6e 0xf561a383d4873f 0x24b47e6c68f1241)) (q (w 0x1dd42668d969fa3 0x79c58a86b29b2f 0x23bc71f80950c52 0x2cfa58ace951f6a) (w 0x5ec1f686291a9a 0x22bc3a088f7001a 0x33e427685c70d16 0x4d41bd86710cda))) (q (q (w 0x305c08a8b15027a 0x1ac35d86331b72 0x26fc5e04b1587ee 0xca631483290cae) (w 0x3ed448e8e3f0bde 0x245764fd39d2a 0xfb41944fd58f5a 0x17bc6dc8c171faa)) (q (w 0x1662194c6bb1d2a 0x1c4407f86af07de 0xca42e3841b0b8a 0x36e416f8b151822) (w 0x17be1fb806b0d76 0x2a8c40e816b0761 0xe1c2f74b15916e 0x6fc2b6875c8bdf)))) (q (q (q (w 0x2f643148bbd1fb3 0x208402f824f057a 0xf6c58e8c77077e 0x1aec6dc85ef06a2) (w 0xfdc0358b9505be 0x340048e568bdf 0x17bc74a839e97b3 0xe1c76f45ef8416)) (q (w 0x173c5958d8c9caf 0x269467c86710afa 0x18a408a837b0d66 0xe1c7da8e3f1fa6) (w 0x253c3af8c17012a 0x24ac35d86331b72 0x2e5474a82df1546 0x3a541cf83f700d6))) (q (q (w 0x79422c8b089657 0x2540b28d8d09da 0x1d7c1df8cf90ce2 0x1aec5e183511b72) (w 0x24ac59583db1cae 0x3a542f78549172a 0x82c0a083f700d6 0x3ecc0bd88de8bdf)) (w 0x2cae0f381e3012a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(22,116009685147786),(31,954875282531164297),(33,616561242252766322019122921607),(51,25942769225118331704186684376394212782683042488326),(52,1121528809910419486),(53,1004403328727646255),(57,66498041301226114029617291),(61,7564029863616033464461),(62,923333041904107668),(63,14966702233),(64,869298093786652817),(100,71334740848004539675189385),(114,113263121064075),(115,127242468005662085500534803),(116,8117414157133615882380),(127,134156727894235),(129,1094496769940324487),(130,16376365237),(133,64383048328715367900954771),(143,716156463526002742),(149,824256600088977543),(174,235299850813472),(179,123615100178952994481725446),(183,1121529913046163639),(211,981886983952629915),(212,7822338331537795268742),(219,711654513232846881),(220,1292568831142920221),(221,864795036599402524),(231,995398333932773533),(240,71949333589948830427621202627093848087),(287,16644292638),(290,299615645461932316529529192465),(291,8892389112049942503569),(293,29922832695026112912244742),(294,91819019944070),(295,94018043199622),(296,98416089710726),(297,124804368777350),(301,14905419600110310195234),(302,92918531571846),(303,95117554827398),(304,99515601338502),(311,194621209362531),(315,10847144912192706764806),(320,95668787273862),(321,71937801674643019266326671),(324,1621361843598065703),(326,1071952929991499918),(330,1049464069583937707),(338,10994736881380184383498),(344,1425454),(349,837765199746654346),(350,1053937981860438154),(351,1053944578930204810),(354,901329760518984575619112189995),(368,1059696320886729280101571313679),(374,1076463127426900143),(397,68915892971992665942253714),(404,4929222289703254408009618514313366),(406,7121262966551994310710),(408,279803768687284828511060353053),(409,864788446912544912),(416,12765628834750780792858),(418,282280554095039643588122443794),(427,837769598330101906),(428,539807146871245354476513067158),(429,1089973376486105234),(433,15643361425051380760596),(436,8782503735888453515113983645982734),(441,1094498966950027442),(443,62870046285209169762017416),(463,2031858),(466,74960522106096258303393944),(470,11585037196439035723823),(490,8633945524040772264110),(519,1080962878159519856),(520,14794739153262386675778),(529,1468216364308684806),(530,1468229558448218118),(536,14631223386),(538,12215091228),(545,62871485144761566481203340),(557,57491443542417847953778846112267059206),(558,12175328519691929477130),(576,1639371844329545772),(577,981883686357368922),(579,14630723674),(601,66499000698578620929720463),(605,936862535504150670),(606,1085495067505451184),(628,68915893003518413156745384),(629,594283158134599380445175087246),(631,1589832797848731696),(633,1522279351851835410),(643,102816283967645),(644,9150422813660022513722),(646,136351656935452),(656,465519862336850895076083253388),(657,133604958249113),(683,1094503914618151085),(684,125359158403281),(692,67405694964199407637381288),(693,1121529913650462902),(695,1053963822531436699),(697,8966117539901095518355),(700,786487),(707,123314123386407213708361757),(708,247616118703174372530829410332),(710,1026942225773822109),(729,16040878255),(730,1917155),(731,1982691),(735,1675403390463148084),(740,13577312604388663779376),(751,22655951764813274255803319773618485160966858473503),(752,13282196222757367775272),(756,8892393620597372199057),(757,136355549880488),(758,131957033337000),(759,596745436358569651407346196505),(769,130305953980587),(773,71335294344913888814252206),(776,1585388571379499040),(780,269902968788200383292715319340),(781,29319808829428677921341469),(791,1080994218401956012),(800,16644685902),(801,911186135677808726171221499951),(826,990912328639307915),(829,1121529913046163637),(834,1103507266723184821),(835,1117027414004367540),(862,14351864145614343323654),(863,71939277558301695017074823),(864,14499438098204019736582),(865,133054732230734),(866,14315123789751604543522),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3023169),(871,3514655),(872,3547451),(873,942176),(876,16242032718),(877,3186959),(878,3481873),(879,3514641),(880,12885844032),(881,14499591230488700059682),(882,14462490561363849658374),(884,3449113),(885,3547417),(886,1825580289944514897476308764278790),(888,16643940448),(889,8117346603139205382289),(890,3547421),(891,3023135),(895,8191286701821508403339),(896,3547423),(897,247606446115881701997610811420),(898,14499591248083033849922),(899,3187043),(900,3187015),(901,71938023085115898064117894),(904,1876188),(905,32340979549718945017839630),(906,3481903),(907,136354073067610),(908,3547439),(909,100615985512590),(910,14647165200672710262850),(911,3383611),(912,173177443942432),(914,932333094467453063),(916,1491040),(917,3350845),(918,80273610948675),(920,1085492868750647441),(924,3547457),(925,14942313105852063088706),(926,2028448957264014187361744988487686),(927,711649014735487006),(928,80273610948710),(929,1089951383434608754),(930,1080944184179867760),(931,15052993570294320398402),(932,702641815480746012),(934,252561531298705554139634548742),(936,3023183),(938,3481935),(939,3514703),(942,981871590655615111),(943,9150512885652569923662),(947,190769629986848),(948,2842911),(950,3514715),(952,62871706699349633019265160),(953,1116972981198831736),(955,1094498968963309715),(958,1085495067303846033),(959,106115154296862),(961,136355885244595),(962,3383655),(965,13318999627365622546498),(966,34156139382775536758947882),(967,3416427),(968,264948790484262715057731133471),(972,3579064710499651502097),(974,134156593750236),(975,2842959),(979,102266595106962),(980,3449209),(981,824256598411174023),(982,1026919683100868776),(983,1441187618846146589),(984,10551785325185745502233),(985,3383659),(989,8892402621749313249456),(990,34155991763778151360233489),(995,1982585),(1006,684627416971264024),(1007,1026932878515363993),(1009,9150589446846235230297),(1022,8670987650767372263578),(1023,8633923006042299809964),(1024,8191178615430451511443),(1032,68915671624570731414896779),(1040,116010759078035),(1041,869297543158374545),(1049,238056146214944),(1056,74962293209729256813887688),(1058,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,539798683541831705747122258066),(1064,927821796849270862),(1066,981864992377716826),(1067,80273610948704),(1068,136353267761230),(1070,8633918497494601515146),(1072,1053958323832209555),(1074,74962293218732606435729608),(1076,133605831188693),(1078,133605831123122),(1080,1026942225639629000),(1083,1562782060006162458),(1084,1094495120471482569),(1085,133605428265141),(1086,2974031),(1087,134153036505261),(1088,1067475172176052429),(1089,1094496769738727571),(1120,564566551271195428713596698780),(1137,842268248611438731),(1145,132505916514461),(1177,133605361385670),(1178,783705507583754289),(1179,864786795631353905),(1180,12322934001327489499206),(1181,100954456603859264345817158),(1182,16107118704),(1183,16644964464),(1184,1071985918696046765),(1185,8781650092016033931406),(1186,911181903773496907051444265040),(1187,2031798),(1188,3383583),(1189,2629919),(1190,1445673074652561430),(1191,136349643227225),(1192,15772401871),(1193,1292568831210160160),(1194,1117024659184681049),(1195,10551947470165694996502),(1196,5801383230797183359292692140400662),(1197,10201538584),(1198,2031712),(1199,6420237140058287759494),(1200,846779546229465235),(1201,71939757236698009872507022),(1202,238048629882912),(1203,157784281055264),(1204,1121529913650028701),(1205,1117012018828288152),(1206,125358889861273),(1207,3383599),(1208,12986944725439260139551),(1209,981886980193509403),(1210,2765619112580560621207052727074096805646163990),(1211,279803768724178316658479456278),(1212,86749578223353285139169312),(1213,1491065),(1214,1121529911972389045),(1215,1080943082252017745),(1216,8855148803293056737310),(1217,2028448957264014187371642338213922),(1218,131953610063975),(1219,14966267994),(1220,166580374077472),(1221,1058466873409683663),(1222,1094496770007457994),(1223,1071975472530317447),(1224,589328375662890811123247399054),(1225,8043708243427744768027),(1226,1026937277300465809),(1227,8412670174545636294795),(1228,111526358554691710335696904),(1229,8412526040113757683728),(1230,8966203116540420317386),(1231,1094478076094898346),(1232,1441214007527989280),(1233,8855419025868775497821),(1234,14206428078128464511811598),(1235,871582329921136333856434470944),(1236,8855139778499468304443),(1237,16644522042),(1238,12987016787981636935697),(1239,12885893184),(1240,8412715208892306628743),(1241,10551947470165694996494),(1242,86441775180659589822799886),(1243,11142315338119512449038),(1244,105563720646689),(1245,226503757791264),(1246,1094477525801844870),(1247,122059818082454),(1248,109413085282471),(1249,8892357580805304279174),(1250,1062978716488294539),(1251,1364608281359892494),(1252,10551974489564368805902),(1253,102266796662930),(1254,16375980203),(1255,19647258443765338347929626),(1256,132506923630800),(1257,1085498367852232874),(1258,8117436675131752792204),(1259,136905506832562),(1260,1085498367852429514),(1261,19647258394216945615552526),(1262,8670969628123868012742),(1263,103914385440826),(1264,999887088878035086),(1265,1085492868750647503),(1266,3514721),(1267,2892097),(1268,3579082725450198679584),(1269,29319845686888028321480733),(1270,24181431311148993462222862),(1271,24181431293134594952708110),(1272,1292586425543950368),(1273,3383643),(1274,2892123),(1275,1418683915904303130),(1276,3416379),(1277,1292566082363932698),(1278,6862904954082770862138),(1279,120959232483488),(1280,120410416455834),(1281,29319845722916825407553568),(1282,1445681871819423758),(1283,125906967806108),(1284,5866722219609308266574),(1285,869298093920985248),(1286,106114617548960),(1287,125359158419656),(1288,8781582520977380950175),(1289,14315123807345938333762),(1290,136351656951838),(1291,1876156),(1292,8191142586633432547467),(1293,133606032556210),(1294,16309330098),(1295,103366643826827),(1296,842270997189091467),(1297,1589797059895312398),(1298,1589797059895279630),(1299,8191340759860443791502),(1300,999919528296235155),(1301,7084265876919165763648),(1302,824241204979908742),(1303,8781708627814328426662),(1304,8191142586083341156491),(1305,8191196638075298168971),(1306,1062978718233223343),(1307,932341340804661275),(1308,58337607614451320184209576),(1309,810742502202146832),(1310,136352328237120),(1311,16644489312),(1312,14899863727),(1313,136905506963634),(1314,19647258394225192422604814),(1315,120407261962387),(1316,3383631),(1317,29319698112943136232964110),(1318,29319698112943135964528654),(1319,3416411),(1320,136905507012824),(1321,2744607),(1322,1292577078822617102),(1323,132504104575136),(1324,115462613680263),(1325,837755299443515453),(1326,8929061886975671803965),(1327,2398292919958622093326),(1328,932325396946477102),(1329,981886983952621703),(1330,16309330130),(1331,14508844000472858901004302),(1332,596759038582064486224026247302),(1333,24181431311140196295327758),(1334,74962293218737005824180392),(1335,837756402579324955),(1336,1876089),(1337,72846562308902719162286256),(1338,594283158134581366046397169806),(1339,3481969),(1340,1914091971019407408),(1341,1071985917487980717),(1342,136351657074840),(1343,1441187618040840209),(1344,6494024117452704669832),(1345,8191070527389791625366),(1346,999886538988011673),(1347,70730351788228314701971594),(1348,986391134476787871),(1349,7969930299079226892424),(1350,132505044336841),(1351,66498779112442267255906444),(1352,12550840474),(1353,2398346977998832664602),(1354,23879015370781403396653070),(1355,2028404384168011861222355525255174),(1356,11142315338119445266446),(1357,19647258394225192691040270),(1358,986375739971518560),(1359,1418669620776534048),(1360,1053944579265749130),(1361,9150639005139001606187),(1362,8191345281055680061599),(1363,1094496769738457235),(1364,589330491504476601853754818699),(1365,132506923581610),(1366,8412715217139449544904),(1367,1117027414004408500),(1368,14765433011),(1369,711647912404574223),(1370,3481963),(1371,1071960626908471438),(1372,109411771653779054783848495),(1373,14764843069),(1374,9150688575525389566132),(1375,1085496718115152076),(1376,134155184119995),(1377,9187505486533808849053),(1378,702645114417979425),(1379,1080959577744744497),(1380,8855301942176215605295),(1381,133605361270938),(1382,122059884912775),(1383,8412715218238961189014),(1384,8412715218238961229974),(1385,936862535503962271),(1386,8191291231262544814215),(1387,851282596369686674),(1388,60147454136610015368790030),(1389,74962293218737005824442568),(1390,7084401006900703273116),(1391,589330189051624734467613622470),(1392,136352328163480),(1393,7084387452663326171179),(1394,1026942225236975816),(1395,864791196027125912),(1396,9187577558973133029576),(1397,11678310534),(1398,824256600021844102),(1399,67102135280657203656286342),(1400,4219236424356049666835867795292294),(1401,58337054090517623562469515),(1402,8191075032088930558091),(1403,1094477526070509718),(1404,1094477526070542490),(1405,11806979177636813996064),(1406,15839469781),(1407,1589803657770450970),(1408,12987016787981636993041),(1409,586850375942205011821372760096),(1410,1094496769940324502),(1411,1058470171944526011),(1412,1292583126337929242),(1413,1058466322915647686),(1414,136905573867689),(1415,136905573990569),(1416,122059885191318),(1417,8154384215269987958920),(1418,6369290704535133481699118665924639),(1419,29319808829410534100279318),(1420,8412562077157919391912),(1421,999919527894032538),(1422,1094498968359362743),(1423,27808651491856696322809878),(1424,70730351792736862400528588),(1425,1099010266179010764),(1426,34155733486843123370377230),(1427,13355909257),(1428,104576031414278396255133725),(1429,5801308950768048777592174132060182),(1430,134702725243050),(1431,1292586425275514912),(1432,29319698112917294823981070),(1433,106114483200145),(1434,10551803340134145040406),(1435,515043509127709532471063355532),(1436,7637771797866612899974),(1437,8781650092566124912779),(1438,1562802403186245664),(1439,29319845736440270149648410),(1440,842273746773524627),(1441,8191070525190499868814),(1442,1099011914909311159),(1443,986376289995956366),(1444,5866771764703841624203),(1445,29319698112943136233275424),(1446,102815746965565),(1447,1080992568329224366),(1448,29319698112917294823981078),(1449,13577312604388730871887),(1450,136905305555157),(1451,8966176068551893532811),(1452,869298093987979421),(1453,36574175493945280184918033),(1454,12987052816778052313120),(1455,34155991763778153507848224),(1456,1445708812606111776),(1457,8191178615430451503246),(1458,8191286701821508370577),(1459,1585381974309830688),(1460,8356942083266208906140751028256800),(1461,9187577559523492823249),(1462,122060287918215),(1463,8781650092016033906769),(1464,8781650092566125297799),(1465,1071972173928284295),(1466,999917878626599112),(1467,111225344855148633803726895),(1468,1067482319605629128),(1469,1562802403186180128),(1470,16376365229),(1471,1121529913180643545),(1472,1121529913046130869),(1473,136905506963666),(1474,235299850911776),(1475,12765561280203929632787),(1476,136905507045596),(1477,94904624852840169098043423),(1478,12765561280205473407007),(1479,74961592125354319019557047),(1480,1094477525197996179),(1481,71939794188743398680805580),(1482,16175161566),(1483,1508759207657734176),(1484,29319845686895725909377038),(1485,240188175867049786649616834577),(1486,1121529911972421813),(1487,591806371546135859858295660754),(1488,8191340772507713495179),(1489,1932097572362125344),(1490,1076448282543308939),(1491,10551893412126692425745),(1492,24181431293125797785845774),(1493,3189344159723506202274125953618700153680822303),(1494,1292595222710714416),(1495,133597307232307),(1496,1053937981860438159),(1497,869295345074798638),(1498,134156726722611),(1499,264946673867810079443064709137),(1500,981886983818403975),(1501,34155069322960886986653713),(1502,129757137608891),(1503,1094503367613972680),(1504,1062974870412394684),(1505,16175055055),(1506,824246152782233734),(1507,157784281153568),(1508,75264598415569963344822440),(1509,134155184070813),(1510,122060287819799),(1511,8781442908838840983698),(1512,72846562340430665400041676),(1513,8191075032088662122631),(1514,8191345281055143190687),(1515,1445708812874612768),(1516,1026919682631073959),(1517,75264487762133718606119112),(1518,9187541523578440220872),(1519,4169432579004432777248),(1520,72542670444346252635504784),(1521,132506923532469),(1522,544757697290793403921059741836),(1523,122059884716167),(1524,8781713157805590683853),(1525,1441187618846318624),(1526,134156727959762),(1527,12765628834750780817487),(1528,12766097217358431739983),(1529,100957333674368742474727496),(1530,1949855),(1531,98832305488410670100766730),(1532,118761349963929),(1533,125359158263965),(1534,15973687507),(1535,53199119357155448965939336),(1536,1441205211435073561),(1537,106114684551325),(1538,8929224050653963911366),(1539,1558361475721682970),(1540,1094478076094898330),(1541,1085498367919333575),(1542,1085498367919333552),(1543,12765561280206010277917),(1544,16309305557),(1545,999917877821104281),(1546,133605830860978),(1547,133605830877365),(1548,54408008319310178454085665),(1549,3579082729848245288992),(1550,194068164870176),(1551,1094495119531548811),(1552,8670960626972128403595),(1553,8117382631936224346265),(1554,106115422830746),(1555,8929066404873044705419),(1556,1085496717712441545),(1557,29319845686869884500394006),(1558,34156139369260888915304480),(1559,133605830910133),(1560,4929214864481350062908529912152252),(1561,73448811289628777125167251),(1562,106114483216529),(1563,999917878022160519),(1564,999886538786586759),(1565,134156593627341),(1566,8929061901822569136274),(1567,12214992912),(1568,136904500256972),(1569,71636529450430093679771784),(1570,1089990971155439762),(1571,129207381745837),(1572,53198639728292136364368008),(1573,1949915),(1574,8633778838071021232156),(1575,842273747780214938),(1576,129207381631133),(1577,986391685037899935),(1578,71032730835103358228185226),(1579,1418684466264162330),(1580,75264598451599862023159995),(1581,702640713217089569),(1582,134156593365165),(1583,75264598474123358255087816),(1584,932332544577454225),(1585,134156190711981),(1586,55314186107630342338822174),(1587,1103511116020621519),(1588,999917878424813703),(1589,68916963058801972490772634),(1590,1089990971088298185),(1591,71939277558301698439864459),(1592,995415378108162204),(1593,123616834470152191827386402),(1594,1012731670370424791560173666336),(1595,106115422896298),(1596,16644177936),(1597,8781650092012006416459),(1598,1067478470241165512),(1599,1949903),(1600,1589806406549372957),(1601,6715331001493094449206),(1602,1360181098931675150),(1603,819690869933482013),(1604,1491059),(1605,601709891897159250223108923542),(1606,74960116147105199498666038),(1607,1058448728716075162),(1608,8781677113610308010119),(1609,819684821210210321),(1610,1058448728715903115),(1611,4464548965583463874585),(1612,1445681871819456526),(1613,8412526040113757782044),(1614,117269494144196338226946082),(1615,851739018086828855079337123847),(1616,122407096840658888262115334),(1617,122105197422654854925770786),(1618,851283146058317978),(1619,102816485294234),(1620,819754099772031030),(1621,120409073991837),(1622,29319808829438021958082586),(1623,133605831155925),(1624,129757137559709),(1625,102815746990234),(1626,8781442908838773792903),(1627,71939277553795349765021835),(1628,282280555164959807612756787240),(1629,71939720181062681064751242),(1630,134155184021661),(1631,4827792908710909820252891741536394),(1632,29319845736440270149992480),(1633,6899902026121131114550),(1634,851282595429982266),(1635,819741997224173593),(1636,1094478076094660755),(1637,6936682921528617173085),(1638,8892402629995650326701),(1639,1855602349998571552),(1640,544755278406032920444406988938),(1641,4827763193918320661489088323436598),(1642,106114416058422),(1643,10551947455322220896270),(1644,711654512695975969),(1645,936862535503716487),(1646,1071971074416189575),(1647,8412715217139449528474),(1648,999917877820973194),(1649,8191201148272062488730),(1650,136355616514221),(1651,1094500068474699926),(1652,73148203422954522642923666),(1653,716155363678830688),(1654,98416425255046),(1655,104576031414278396255363103),(1656,8966135548799832473746),(1657,999914579822821519),(1658,999914579822821510),(1659,8191340770305200251014),(1660,133605831172274),(1661,133605831172277),(1662,8966135553747634798738),(1663,8781438389294415822982),(1664,977386683061469328),(1665,11806208973588706598929),(1666,117111881121927),(1667,7711671320714378879023),(1668,102815075917971),(1669,716155913770188824),(1670,8191340745017036750987),(1671,1914088672081821738),(1672,73146875099734884410867846),(1673,74962255937862865064173647),(1674,1098998170074448028),(1675,604188189753717385469403299995),(1676,1950085030084952102),(1677,1076475771407745158),(1678,128108004450454),(1679,9187564045974489399472),(1680,73146875099734884410867855),(1681,57124143269719434202447886),(1682,999919527356768410),(1683,120410080534685),(1684,134156727959730),(1685,100062000963623),(1686,74962256181087482048880721),(1687,1071985919098724522),(1688,927828394320977935),(1689,13577312602188029493265),(1690,34155733468823776722681870),(1691,62871706577752443885592712),(1692,999886538719502471),(1693,871584749913088801011032358944),(1694,12322934001327489499150),(1695,7600923336362504347663),(1696,1089970077414260850),(1697,8412584591307564245127),(1698,837768498281513018),(1699,56221802908628590687101063),(1700,1562793056464879630),(1701,71939498793112749145948328),(1702,15839232093),(1703,846779545692659851),(1704,8781496958631842013354),(1705,8781496958631842013357),(1706,133055739748507),(1707,810742502202261534),(1708,9150643512587792605357),(1709,1117025764334076084),(1710,864790096045736000),(1711,8892118868581959295122),(1712,7084337941660231131200),(1713,1085464278964977830),(1714,8191331737267623608462),(1715,945856537733308558),(1716,7084391984856363483200),(1717,102816283992218),(1718,102816485359786),(1719,1071985366658310313),(1720,132506923630768),(1721,8818597626656576594058),(1722,8191178618729053544595),(1723,71937949244090909535092874),(1724,15369715868),(1725,3772961517585127315472600024596618),(1726,8781492448434943377550),(1727,12550840490),(1728,96218677321870),(1729,1080977169931051089),(1730,716157561896435770),(1731,6899906536318096859289),(1732,1099011915781652655),(1733,9150287705671201398812),(1734,9150566928848098377817),(1735,9187573047676521562262),(1736,837755298839748666),(1737,134154177446061),(1738,97023233508805795637493792),(1739,13023838208638473871374),(1740,100617260753031),(1741,12322906976431257542726),(1742,12322906976431257542670),(1743,999887088878067859),(1744,8966117532199883530374),(1745,788217355763310608),(1746,73148203422930330165854343),(1747,999895335215251591),(1748,96217939001479),(1749,1099008064873668765),(1750,71032730812578761746538634),(1751,950362337122140307),(1752,824246152782291087),(1753,109412078534791),(1754,129757070459037),(1755,8191201148272062488715),(1756,16175194339),(1757,136905507045564),(1758,1094495116310208651),(1759,1099010266178748588),(1760,8781708649256550097071),(1761,67103352927907749632868498),(1762,6494042137350181625991),(1763,788223404620783751),(1764,102816283992234),(1765,711652313672720417),(1766,8670969634721742692491),(1767,9187582050477058711698),(1768,1067475718978773158),(1769,12987016787981905813536),(1770,589330187723269991831885406374),(1771,65289410570967669760229521),(1772,65289410719586457463455889),(1773,3579082725450198777888),(1774,10604142622),(1775,7490215850328657715346),(1776,136905036882101),(1777,599230082440865975189643051208),(1778,1085497268139327657),(1779,13355929156955920621615),(1780,7600761203479598972961),(1781,12215107614),(1782,2842927),(1783,1058466322915647630),(1784,999914579822764167),(1785,7305734908138730094727),(1786,5829855740962542395422),(1787,134704335896755),(1788,55314924076476331686182942),(1789,1049460773465243854),(1790,15772401839),(1791,66497856829283426775498896),(1792,1121502421631352862),(1793,10604191774),(1794,842273746303697030),(1795,6936818041062713122950),(1796,995415926386376732),(1797,8855139800492855271457),(1798,1121529362753642697),(1799,1080994218401956011),(1800,73146875099735434166681735),(1801,837756402579759239),(1802,7600761173241754034209),(1803,549711270762782792877912211591),(1804,1634859997224173600),(1805,589328374592826512667405811880),(1806,71939757268233653497479372),(1807,581899224122280501407271682186),(1808,1071985919300157646),(1809,999912377041338451),(1810,132507124932784),(1811,8191327259509673607302),(1812,8191178615430451536019),(1813,7084252339176946802713),(1814,8781442908837834277003),(1815,8191075032089131860107),(1816,8191178615430451511449),(1817,8892389113697733558444),(1818,927820695659610193),(1819,7637740263321761865758),(1820,8191291231260732743815),(1821,4827778040735130712100415426609286),(1822,1010189298781447905144931418178),(1823,1116991675178483832),(1824,12765628834200420999194),(1825,13355924648408021327914),(1826,1103503968993714326),(1827,8043492070650799120522),(1828,1049431082355728518),(1829,75264598415575460902961320),(1830,9150675064173530349741),(1831,130304678707373),(1832,56826413428426639160983694),(1833,124806650757288),(1834,8412557571359201657000),(1836,8412526040113757872262),(1837,986403781008244890),(1838,1012654900665982928595003260938),(1839,136126905203972540193729921790144319471626),(1840,8191345281055143190685),(1841,8670969634171383144587),(1842,1085463728873414798),(1843,68915671624569631903293594),(1844,1090000867967975594),(1845,18777373889419200718953653516160606242),(1846,9150675047680855924891),(1847,1058470170803429546),(1848,136904432869548),(1849,133605361016971),(1850,6752224486891466080280),(1851,810742502202212376),(1852,2292167328366708793777896890294289),(1853,846779546028318867),(1854,1026919682631098536),(1855,14966014030),(1856,927840490828922958),(1857,13825917006),(1858,8892402625596261531821),(1859,981870484633411611),(1860,86446239585456102966550542),(1861,38884340828257813667862648739894386702),(1862,12483190842),(1863,981897975645864011),(1864,12322888955985366671374),(1865,15704416362),(1866,16712081601),(1867,264946977058585753522872246294),(1868,80273610948663),(1869,16711688364),(1870,1982519),(1871,1099011914909302966),(1872,134156257861819),(1873,1982646),(1874,122060287918103),(1875,68916815309192502525001821),(1876,98967590600800),(1877,1117025764669661357),(1878,544755279439118145865691332752),(1879,711654509138894875),(1880,8966176071850697089197),(1881,79167052046361),(1882,225322920576877649162462814222),(1883,9003105606937009897652),(1884,8965959893569615552647),(1885,98967590600806),(1886,225322920576877649162462814225),(1887,1094502817858281626),(1888,133605361328329),(1889,8191291231260732776587),(1890,869298093987979409),(1891,8966176069101918019757),(1892,8191075032088930541703),(1893,11806425149670160719904),(1894,1441187618913247257),(1895,2398288416358994722833),(1896,16711983320),(1897,91282533276818569756532750),(1898,1080969475564880044),(1899,4868293345967603203088656224075916),(1900,869298093920878737),(1901,71938023085115898131243178),(1902,8965986917367544127627),(1904,1099011913835569335),(1905,1076485117055426698),(1906,869298093786661009),(1907,27808651491857247890653210),(1908,1116991675648278696),(1909,264946673646399610962649014289),(1910,1950111969327939609),(1911,8191201148272062488733),(1912,8781708649257690808459),(1913,8412566580757546819752),(1914,8670996655769147531464),(1915,8781708621766947094667),(1916,8191075032089131884683),(1917,71939277607841844432085131),(1918,117570471193471488694116358),(1919,8892402629445827535018),(1920,16175055023),(1921,15200626076827052007456),(1922,72846562308884574468677789),(1923,12885426231),(1924,264946977058585738679398146062),(1925,12765583798204147130397),(1926,11584825526706189361181),(1927,29319808793399880902377501),(1928,136905506914492),(1929,14765490357),(1930,9187582063122516156623),(1931,1360184397399375886),(1932,1099003668102447292),(1933,122406174417886809864421391),(1934,950361788171845811),(1935,132506923434160),(1936,1292559484488859662),(1937,297135835857880420980431011864),(1938,1071985917487882413),(1939,616566986126428274668372074641),(1940,10552217703737335218207),(1941,1933493),(1942,132505916629165),(1943,97023233508805793489879057),(1944,1121528264315543731),(1945,264946674421302474197661204494),(1946,9187559541273404022956),(1947,56823682922941378252374048),(1948,279803768724178326555896053789),(1949,226503757889568),(1950,1085498367919128745),(1951,86441553765684210439553055),(1952,68915671624574580175495336),(1953,12886392896),(1954,130304678666394),(1955,65587804796810836253736992),(1956,66497856824778177679360139),(1957,160950340765492773027376709649),(1958,8781582520427289559175),(1959,9187564047073396727953),(1960,9187564047073329619089),(1961,8781438404139701903502),(1962,8781492448434943303822),(1963,10551893420373096783894),(1964,8781474434036165386382),(1965,1071957328373555342),(1966,15975290212992829071374),(1967,16376438972),(1968,8191111057037390323846),(1969,133053792706624),(1970,564566551012904980684949651611),(1971,8892357580804700209309),(1972,103916399558752),(1973,8892357563211104788625),(1974,708167595791243854139286085654),(1975,1117012018358452376),(1976,15839223989),(1977,15369650290),(1978,71335294353921087464898728),(1979,124806851911818),(1980,23878683284360327426474001),(1981,16644571200),(1982,8892402614602017669289),(1983,1031444175664021660),(1984,7084252339176946802719),(1985,80273610948723),(1986,136349106364432),(1987,34155991763780352463994912),(1988,1589832795231215648),(1989,34155733486838174628306976),(1990,7084252339178893434944),(1991,7969939309027394764934),(1992,539769967974524117407022727196),(1993,104576031436796394391986205),(1994,58035339130936131205513280),(1995,8707845104071599423644),(1996,1026919682966642856),(1997,8929151952371149709393),(1998,68915893003518413156712602),(1999,10551803340134145040398),(2000,32342344752912628957028366),(2001,32342344752912630030786589),(2002,279806791001833856837592784913),(2003,5801348568476083368658189708288032),(2004,279803768576604378913216659487),(2005,124807523311784),(2006,1116991675178483767),(2007,136352395264153),(2008,29319808793381737081315342),(2009,7600896314764337471503),(2010,1116998823144915064),(2011,1099010266178789557),(2012,73147797509002763210965142),(2013,564568062428469947000065081500),(2014,16174817462),(2015,702614320642777105),(2016,8855301930079440609313),(2017,864774697848676383),(2018,711652310518341665),(2019,73148203413933578486399126),(2020,136355549462640),(2021,12215058456),(2022,16107069552),(2023,9150454355904878149752),(2024,16242311280),(2026,68915524037108442636550294),(2027,5030577370715277311384546957320214),(2028,8154411228622287495303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x395e1f783ed1d4d 0x3db243fc87f1b7d 0x2c5c47b4ea792f2 0x3f5c3458b17902a) (w 0x33e430289749dbf 0x17fc359460589f6 0x395c35949759f56 0x14c4228841f0c46)) (q (w 0x25d4338886d0a52 0xd42be84c50e22 0x1dd40a485ab0b5e 0x2cac37d89490dd2) (w 0x50416f863d0c0a 0xd62f581150416 0x38fc2f5c68b0e81 0x2ccc76f4605801a))) (q (q (w 0x4f467c8ea70c0a 0x19c433688210b8e 0xdec01a89510b6a 0x4541c0838b070e) (w 0x1aec2f7820b05be 0x318a01ac3f700d6 0xcc440e460587da 0xcc6477892f11fe)) (q (w 0x14dc29e843f0ab5 0x104c23b8ad492eb 0x10ac670855b12d6 0x283c6284ad5800a) (w 0x339c7ea843f1c26 0x299467a85370a7a 0x2ccc7cb4b2b89f6 0x105c7ea83ed0c4a)))) (q (q (q (w 0x177c670855b0826 0x2bb413880050062 0x1aec31e8b2b06fe 0x177e16f83f700d6) (w 0x177c7748df70c09 0xe0401a814109ee 0x1aec16f863d070e 0x17bc1c583f700d6)) (q (w 0x2bf42ad45df8416 0x14f47ea843f0c4a 0x18f42ef8a650a6e 0x1aec2f7814105be) (w 0xe0401a83f700d6 0x2bb22efc3870716 0x26aa57ec37f15aa 0x16ac7d3878103c2))) (q (q (w 0x2ccc2be89791d4e 0x82c1f78dbf0d62 0x1eb420d8f7e83c3 0x37dc0f08d1507da) (w 0x25d427d8afd0676 0x177c4a885b51822 0xd41c0838b070e 0x1ac2f7814105be)) (q (w 0x18946a6403587ee 0x1d7c7da8e3f12ee 0xe041c5838712aa 0x1ac35d82df0c7a) (w 0x1c9a0f0c11507ee 0xd7c1e985810e3a 0x2e2c1d88f0b0ac6 0x255c37c89f9149e))))) (q (q (q (q (w 0xb046c684ed02f6 0x24ac71f8cf90ce2 0x142446e891b1546 0x305c1c5838706f6) (w 0x4540f089510b6a 0x7861fb806b05be 0x132c2108a551755 0x1d7c595853b012a)) (q (w 0xe041c5838712aa 0x14fc35d82df0c7a 0x107c6fb8d9287a7 0x304421384fb15fa) (w 0x3ed471f853b0a6e 0x305c1c58387123a 0x7841e989510b6a 0x14fc2a185470a92))) (q (q (w 0xfdc03582df006a 0xd62f7820b0282 0xd40f0c38b073d 0xf4e6c888a8806b) (w 0x177e5578e450d0d 0x181c60b83871cf9 0x267c50b863d1d62 0x1aec16f868787b6)) (q (w 0x93a393c3f700d6 0x1d7e5de84051fb2 0x2c7416782c91042 0x1c9c4a885b5057a) (w 0xd444cf83bf00be 0x17bc1fb806b05be 0x3f5201ac03507b6 0x1a3c3e745ef870e)))) (q (q (q (w 0xd601a81e08e4f 0x2cae32485cb094d 0x1d7a5d5ceaf075d 0xefc16482cf01ee) (w 0xd4476e899f163a 0xd43bf475f87b6 0x1f341c9899a806b 0xb5419b477f841e)) (q (w 0x20140b688a8866f 0x292474882e68f9b 0x266e3d1879b0e32 0x19225dec30d1a66) (w 0x34ce2eb84d5061a 0xe2c4adc95b0ff1 0x1fc201ac0350712 0x14fc4994d4d8d1e))) (q (q (w 0x1dd425385af0842 0x79437e89490eaa 0x23bc19880950996 0x2074102892f12a2) (w 0x364e27d88f69b23 0xb923dec30d0f79 0x204c64d49c7938e 0x1bfe0c286fe9027)) (q (w 0x2f4a64dc0991a19 0x4ec0fc4d0d826e 0x2ae44054df79b62 0x339a55cc80d102e) (w 0x384e27d819b14ca 0x32ba722c68b1255 0x13ec0818975173e 0x20743458814973f)))))) (q (q (q (q (q (w 0x1c1408d749caf 0x34c22480408503 0x34840fc4449819a 0x23ba6bac13b0502) (w 0x7ea748c7d70116 0x122c2b74ea7815a 0xa6e14d8e488adf 0x40a71bc0b71c6d)) (q (w 0xb7c56441038b36 0x342e0948d0a9593 0x3afa724c1271ce9 0x63c4714e758b86) (w 0x3afe1ce8fae91c7 0x258a662c3e51989 0x18dc77f49638c6e 0x3b7e31d8f4c9dbb))) (q (q (w 0x3d6a774c6331ea1 0x3a547554eff8d72 0x3be61148ef89d57 0x258264dc59f1935) (w 0x4ec6fc496181e2 0x37de2d18df69bf3 0x3932536ce2514d9 0x16f430c4e4d84d2)) (q (w 0x3d364688f908c33 0x3e92767c20d1d9d 0x9ac7934f518402 0x3c161358f049e4f) (w 0x35d21b4c20706d1 0x84c0334d758b46 0x84e2d189e080cf 0x3c9a4f0ce2514e5)))) (q (q (q (w 0x8147d84a738656 0x3c161f98f049e4f 0x7a40ce8da51c09 0x2cc31e4da58276) (w 0xefc02d834f145a 0x1c6c09d83c10d76 0x2f9c0158ce89eb7 0x1f242c187b699d3)) (q (w 0x3e461678e7c9eff 0x32b2274c7ad09d1 0xc341224cad82e2 0x22cc45788b70f82) (w 0x3e962ff85b49f2f 0x36dc7d3c2c90579 0x36de1ed899f080a 0x125c7ad8d55159d))) (q (q (w 0x4ec2ef8d5b0d62 0x3d6e1ed8a170702 0x6545168ad50c79 0xefc02f8d73033a) (w 0x3d6c1a88af7133e 0x8bc09d83db0d76 0x3c2c4fa8d3a95ab 0x34526b9cd8d0b06)) (q (w 0x13ec57e86670806 0x16d431e8c1112ea 0xd4117822b0276 0x1ac1cf86bb05be) (w 0x35642f74afd87ee 0x23ea6acc3db142e 0x23dc3e488ff1a66 0x13ec5cf8cf49a67))))) (q (q (q (q (w 0x33cc70b8cf4973f 0x395c7858d329b1b 0x1dd43bd89f314ee 0x34ce6c18f970b5e) (w 0x34cc6c58d730a11 0xe7c5cf8d8d09da 0x2bf44a886bb1ab2 0xfdc03582df0702)) (q (w 0x8c411581fd0276 0x17ba284c035045e 0x39322f7c3db142e 0xf542f782630652) (w 0xf565ca83db142e 0xe1c2018f5f1fa9 0x2bf675583810bbe 0x100c19485c71a29))) (q (q (w 0x30444ba84fb070e 0x8bc11585b515fa 0xd409d8509172a 0xe2c16f83f700d6) (w 0xb546d88be08807 0xf6c6ad8d09080a 0xe1c6ba45098702 0x4ec0fc850915fb)) (q (w 0x4ec6ac8db68a13 0xcdc2024b9f8702 0x6ac33383ef0d5e 0x2f9c01484fb06fe) (w 0x7e402c8db1145a 0xa041c3813b03ea 0xa061c38509173e 0x3fc35781c90b31)))) (q (q (q (w 0x171c20d85c50e22 0x394c57e83291822 0xe041408a5707aa 0xe2c1c3813b03ea) (w 0xb7c03580350806 0xd4c6ef428187ee 0xca633885750ae2 0x1c9219bcef910ad)) (q (w 0xf5c0404403826e 0x21c1008cd68103 0x20f43ea88fd1036 0x10141648a388a13) (w 0x295e1c083db133e 0x2bf640a817111ed 0x28be13c8639145d 0x20c25cfc34f04a1))) (q (q (w 0x2f8666c87cb1f7e 0x1f3a505c3eb1415 0x2f32699c921061a 0x17644c14bcd8842) (w 0x9cc4c14d598bb6 0x356e6c5880e9307 0x18e430682eb097d 0x35ce15582fc85d7)) (q (w 0x27cc1d78bb5181d 0x282c75d4d758e3e 0x36de04189b29b17 0x385e0fa8ba50355) (w 0x9da72bc7011e51 0x1b8c1a2870d0002 0x16f46f340018492 0xd7c14380010b72))))))) (q (q (q (q (q (q (w 0x2e2c1d882e9058e 0x1c54000c2a1136e 0x1be437e89f90f1e 0x2b543af424982f6) (w 0x16d415e826314ae 0x1a1c1df805f12a2 0xe7c35d8351133e 0xe0451c427787b6)) (q (w 0xa1e1ed83871c9a 0x93c3af813707a9 0x19c402f82bd1042 0xd444cf85b5077e) (w 0xf6c13b8287172a 0xa9c1c38a3884ef 0xd444cf85b5182a 0xf6c13b839f1bfa))) (q (q (w 0xa1e140895c84ef 0xcec5c543458562 0x17143d6866c87ab 0x16e630286af1ca6) (w 0xbea2deccad11ed 0x9143dc46e39baa 0x16f2122c83f1062 0x25d440a84ed09f6)) (q (w 0x16f60fe813b0456 0x23dc08a84fb12e9 0x23da386cf93166a 0x26cc0b2811519ce) (w 0x1f3c0448ba703ce 0x8fc3868815046e 0x1c044f983890b7a 0x132c2d787810eea)))) (q (q (q (w 0x3044487891f11ce 0xe7c35d863b0b6a 0x26ac1a28dfd03fa 0x32b447f45bd84ee) (w 0x25d440e84ed09f6 0x7f409d822b045e 0x13ec11c89748e1b 0x1e6447f81150fae)) (q (w 0x7f40b58f93166a 0x45467388fe8473 0x2e9c0f389b302ca 0x207411b87d70112) (w 0x27cc386883f0472 0x16bc3c087750e02 0x247449588ef0996 0x16d460885bd0d16))) (q (q (w 0x7f41cf86bb0c76 0x9dc4d583451bfa 0x38fa11cc93f12ba 0x28341c38ebb0d16) (w 0xd1411c85bd8702 0x1c361c4894e8473 0x13ec67c837b0a6d 0x28e64fa83408ebf)) (q (w 0x2b560b885831ba6 0x1f5c41f817b1775 0x2b5440e82370456 0x242c47788ff08b2) (w 0x1d7c4d5868b1256 0xe7c35d863b0e1a 0xd146fe85b504ee 0x9de0fe82390a7e))))) (q (q (q (q (w 0x16f2386c38912a9 0xd1411c870d04ee 0x9de0b883408473 0x648f800111ed) (w 0x8e611c8f010689 0x92604a82491e7d 0x3b921a2c38714ad 0x2f3c6de45bd87da)) (q (w 0x3bda386ce7305fa 0x146c4ba475f8136 0x220c1a981350cde 0x4d4514495589fe) (w 0x3f0c7e2882894af 0x344036823c9bab 0x8843e14de781aa 0x35841128da29d57))) (q (q (w 0x3b965758af69b47 0x2bb277bc2291001 0x7e2794c34f026a 0x368e0fe81271b46) (w 0x2d0a7adc12f1459 0x3e461e4b43814a 0x49c5a14f5f86fe 0x31aa7cbc7cf106e)) (q (w 0x132c6cd4faf8322 0x2bae5758b409f63 0x3ed61e083e31021 0x3d927dfc0a50485) (w 0xf8c0d080591b02 0xacc4cf83c307be 0x137c25d4fd386a2 0x15dc2988a0f1faf)))) (q (q (q (w 0x3f6604e846d1cb6 0xab67da82ad1021 0x814403818b1f29 0x26ba408cd691052) (w 0x3b941cf4f958472 0x20da7edc13b1f6b 0x3f7634587cf1d9e 0x3f7e185809514bd)) (q (w 0x1b407ec0fd1995 0x2c5c0a385ab07ca 0x1cdc7ec86e913ca 0x3f7c4d088e70e66) (w 0x1a2c48787f1106e 0x3f6c7da81151fba 0x17aa665cf950562 0x332e6658fdb9e52))) (q (q (w 0x3f863458b17106d 0x3f8408a8ee50f8d 0x3f6c0cc818f0342 0x32cc1214ccb9996) (w 0x7ec0fa809900b6 0x109c500841e9fb7 0x3f8e345894e9fc3 0xf947774ccb9996)) (q (w 0x88c6ea87d91ddf 0x8e466581fd043a 0xa746914ccb9f2a 0x332a691c3c3077e) (w 0x93a665cfb5025e 0x3ed61e083bf069e 0x1d22632c12718c9 0x24f27f2c195030e)))))) (q (q (q (q (q (w 0x252c4d04ccb9996 0x8fc47b89571fcf 0x239a7f4c9ab0d16 0x243c41b8fd91fbe) (w 0x26bc7f48fdd0d16 0x332c15882390276 0x175c5de4fdd822a 0x20c4628a2b0f86)) (q (w 0x3fae7c485ae9fbf 0x20527f6c68b129e 0x1a2c45788f71e1e 0xac47ef8fed044e) (w 0x296c1fe4f0f926e 0x1ce453b8945118a 0x15f42d687810ef6 0x360c7878d270aee))) (q (q (w 0x264056805d126e 0x2c11c81f503f6 0x1b242698e3c928b 0x152408b85af0b56) (w 0x27944b884d11c7b 0x23dc08c89a10e6e 0x24344a787f1106e 0x3fa4345885b11aa)) (q (w 0x12fa4b8c0450562 0x3c3e04e846f0c6e 0x3b5c01e8bfb0de5 0x8cc0368fdf819e) (w 0x243c262897f013a 0x3fac26588e71fd3 0xac4185861b102a 0x1db417087129fdb)))) (q (q (q (w 0x3c3c2b18a5b123e 0x13142d3897f1fd2 0x1b344d04fe9915e 0x3fbe18586990c92) (w 0x3fbc2658fe911cd 0x3fb429f853709da 0x22bc41b88f702f6 0x26bc18589710d16)) (q (w 0x3f744a282b10472 0x296c5014fe99996 0x239a7f6c57d0b26 0x15dc229846d1f52) (w 0x3fba7d4c30b1fda 0x13d47f088e70996 0x3ea429f85370a76 0x26bc345890f106e))) (q (q (w 0x8e47ee89451fd2 0x107a4a2cccb0562 0x137c26d8bfb151e 0x2a3e036809d1fbe) (w 0x380c7188af50f69 0x26bc11282110446 0x3aac3f24fa983fa 0x7f47188af51fbb)) (q (w 0x8e47d489449fbf 0x28a60978a28928b 0x4d44aa83531865 0x14fc4414c338f8e) (w 0x30cc40a861b0f8e 0x30ce457830b11ee 0x3fb42ba8501073d 0x28a44a745018616))))) (q (q (q (q (w 0x1d0461985010a7e 0x3e544a28ccb0d16 0x31940fa45018562 0x380a514c7dd0e7e) (w 0x8441118a291002 0x25147ca850103fa 0x49c10b87e48a03 0x7f40c281f9100e)) (q (w 0x3e04414494580b2 0x107c16a80c89867 0x34c0678ed717f6 0x239c11984bb084e) (w 0x148c26284cb12fe 0x6144b887c71fd6 0xc2c47b861b102a 0x243c02c805300c2))) (q (q (w 0x14044d7868b115e 0x32666582b10472 0x3fb42b884fb0f8d 0x1a2c030830b0192) (w 0x8e46658501135e 0x315c47b40c98562 0xcec3c180ff0766 0x247c5768d110542)) (q (w 0x239c2768f0f0b6a 0x132c4bf85a70a6e 0x253c7f7812f098a 0x1a2c45780c90a7e) (w 0x14044d781650562 0x32600582391996 0x2bb2291c53f0a6d 0x1d043c1c0f501de)))) (q (q (q (w 0x32606485010d16 0x1f624b8c1971789 0x380c62bc185024e 0x31940fc823e98cb) (w 0x88c108821d03fa 0x16411c89af0192 0x60c40a4c658a02 0x8fc10e868b0e82)) (q (w 0x26bc064821118ca 0x2a3a064c2390a02 0x32449e45018466 0x2a3e055871a8193) (w 0xd441cf4c658192 0x284a665c2b30786 0xf1407e4e038db6 0x1b41fd81470b56))) (q (q (w 0x25e4374872f0eea 0x78c3f886fb1292 0x3f608a812f162e 0x474282814112e9) (w 0xc3b086e709e6 0x26cc00b80e30d92 0x1e04276870112ae 0x38e0bd85ab167e)) (q (w 0x1cbc3a38beb18e9 0x78c5a8894909a6 0x2fac2df869a89e7 0x284c39c87a90bba) (w 0x1af43c087790f4a 0x13cc08b81191c7a 0xec00644f382f6 0x8cc37980cf0b7f)))))))) (q (q (q (q (q (q (q (w 0x25e4262809b00da 0x3322eec1e316a2 0x1b411986f30b7e 0x243c18183130f9e) (w 0x134c70180968b7f 0x27942d78b010996 0x5c2df83ff0e6e 0x235402282df0106)) (q (w 0x1a6e1c1868b121a 0x1cbc04d85bf07fd 0x1a6c4d9894912f2 0x13cc3f883830bba) (w 0x16042c1857f102a 0x5ec07e80e30afa 0x1a24022837511ee 0x243c48688d510b6))) (q (q (w 0x296c64b40fd8d16 0x4bc2be85930fe2 0x243c27d8ce70aea 0x25c36d86c489e7) (w 0xc4418783c7002e 0x255c4d98dd30626 0x1c043ba83ff07f6 0x158c3b789f30e72)) (q (w 0x26c3e7401782f6 0x20545ef83130b7e 0x5c2be85a70b06 0x4bc1c1852309da) (w 0x23dc07e8699129e 0x8fc42d890d09e6 0x26bc3e389ab0d16 0x332c02282df0472)))) (q (q (q (w 0x18e415b8ef0802f 0x3246328016812f 0x325c7cb87f0802f 0x23dc30d85830626) (w 0x26ac345881514b6 0x16b207ec239135e 0x8b42c1897f1902 0x22bc4a7881511ee)) (q (w 0x4ec0fc89af0d16 0x6640c2819b01fa 0x3f602c823903be 0x13142658ec311cd) (w 0x243c7e9839e8b7f 0x130a2eec18f0d16 0x1284473869b8c76 0x108429e84ed0ace))) (q (q (w 0x239c48f8d931f62 0x2f3c31d86391a36 0x27cc0f283ff0606 0x45439c87011492) (w 0x2d443e387810eea 0x34a250c1650b5e 0x18ec119842d137e 0xc0c1898bcf0f9e)) (q (w 0x1a6427d8bdf034e 0x4bc29b853b0f8e 0x16fc250853f129e 0x17744d7868b106e) (w 0x2c064823901fa 0x17c02c805300c2 0x13dc3374017802e 0x128609a8b4081fb))))) (q (q (q (q (w 0x3ea2dfcf5b0fb9 0x13fc441895502b6 0x177609a87c706a6 0x1d02362c23303a5) (w 0x177600b868b0bba 0xe9a36dc34f0785 0x16fc12e82610282 0x16fe7c688bc8283)) (q (w 0x3bc07b8d1b0d75 0x177400b80c90bd6 0x87410887fa802f 0x20b23b0cc330bbb) (w 0x15d23bcc8bb0422 0x84441b47a58b26 0x25e634587a9918a 0x28a250cc1fd1432))) (q (q (w 0x212c1088a298446 0x25e250cc1fd1432 0x32411c8a191002 0x1f6250cc01703fa) (w 0x25140c2821d0446 0x30ce4bc800b1b46 0x1d0410e8e291029 0x30cc0fe868b118a)) (q (w 0x8e406480171432 0x2866108873e8193 0x30ce3b088110316 0x25e250cca191095) (w 0x32600b82390192 0x325a632c03d019d 0x32449e4c758796 0x12ec2c18b668193)))) (q (q (q (w 0x2b2c40e88ff0662 0x14c41fe873713ca 0x20c03183c507ca 0xf0c1df883f163a) (w 0xd4409d85b51a46 0xc2c1cf8ee516ae 0x1dca198c92f110e 0xec2198c3311e52)) (q (w 0x23bc38f8f0f1546 0x1354265872f0fae 0x5c44f583fd098a 0x221c18583cb0b06) (w 0x17344f7493d916e 0x23bc5de89ef8b96 0x1f5c04180ad09aa 0x23341858ef90e36))) (q (q (w 0x34643b74b678472 0x114c3c885650b9e 0x2fec21384df0976 0x140408881db0afa) (w 0x3ad43eb808300da 0x2a8c6088c171dd6 0x249448e85b51256 0x233449788870616)) (q (w 0x22dc0bd839f0016 0x20745b3883f12a2 0x221c11c88cd127a 0x2caa280c92f124a) (w 0x25437e8a770eaa 0x2bb2595c4cb1e7e 0x25641d781150676 0xff439789490e3e)))))) (q (q (q (q (q (w 0x2cac4778501078a 0xc2c5b3883f02f6 0x20744928887116e 0x233419888ff127a) (w 0x1406064892f0472 0x20fc265809513d9 0x11c409d88ef1546 0x2b2c673845308da)) (q (w 0xc2c48e839f0a02 0x2334198892f110e 0x2bb2198c0c90472 0xe7c09a850186a6) (w 0x324198877316cf 0x3a5decccb0663 0x2bdc54882a704f2 0x1dcc1cf81351722))) (q (q (w 0xcc4064891d177a 0x1e0438089589723 0x21ac07185ab022a 0x20fc47f88b711ba) (w 0x27cc2318b68977b 0x13dc2138563083e 0x2da629b853b09da 0x45458f8c7b1855)) (q (w 0x24745de853f16d2 0x22dc41f817b008a 0xf1c6ac4b6991fe 0x29dc1fe86490792) (w 0x1e043bd873918f7 0x118c5df4c818b5e 0x29041984bbf884e 0x27cc6038cf49997)))) (q (q (q (w 0x374c6158775022a 0xadc4954c078996 0x159c229845900ca 0x27cc67a806d09da) (w 0x1e643ba81150fae 0x346647785af16a2 0x25243978c7b0df9 0x151c5f58e6a98f7)) (q (w 0x34c21e842c9a47 0x1fe409782330a76 0xc4c3eb806d1a46 0x25243978c7b0606) (w 0x249448d88dd10d6 0x348e29f88ef0996 0x1d8c36481170a95 0x10b421787050e8e))) (q (q (w 0x26cc08a80930a76 0x346429f8d2312b2 0x233448d88dd10d6 0x160426580450472) (w 0x301c2c1881d0afe 0x20fc66588ef02f6 0x2e4445b8331151e 0x152e06488ff125e)) (q (w 0x26cc3eb831318f5 0x15fc2a580830136 0x132c0bd8c070b02 0x21ac47f8ccb11de) (w 0x2494497891b11ba 0x2e4445b8239119a 0x3241988a8f107e 0x5ac2c9881c8a97))))) (q (q (q (q (w 0x15f447784cb1856 0x2b2c2ba811508da 0x20fc2a584fb19ce 0x24bc48e839f151e) (w 0x3245c888b70662 0xdb40ad83a68a97 0x220c1bf80fb04f2 0xe7c09a835309fe)) (q (w 0x8e4198854b0ee6 0x18e43af43318192 0x221c39c8eca8a97 0x13b42b18fd30ede) (w 0x267c1e2891d163a 0x1d8e60388ee8ebf 0xe7c3af85b512a2 0x20fc40e88ff0b06))) (q (q (w 0x23340cc818f0342 0x594064892f0472 0x27aa3afc33100be 0x18ec26282fd0606) (w 0x24f456a88ef15a6 0x8e44668185103a 0x22dc02f805900c2 0x293c5c38b8a93d7)) (q (w 0x45c4ac86f913f2 0x1fe42a187470d92 0x12743168ed70466 0x12ec2138bfb083e) (w 0x21ac26284d109a6 0x24bc48e891b11ba 0x20fc47f88b7119a 0x1b441ea4ad3910e)))) (q (q (q (w 0x16b408a878115da 0x1f5c4778ad31856 0x3af45958c110122 0x221c551830b1d6a) (w 0xe7c02c805300c2 0x2ef40d3883f0b6a 0x23fc347892b13d6 0xcc44928165116e)) (q (w 0x23343af8045125e 0x2b4e1ba80c90472 0x2b4c3b1863b16d1 0x16449589eb107e) (w 0x233447f868f073e 0x5943af83750472 0x324492892f0662 0x20746fe893c93d7))) (q (q (w 0x8e4466892f030a 0x1d8c31b8b68927b 0x1a3c4f5893d107e 0x1640b28925073e) (w 0x8e446683310ebe 0x32447f8375125e 0xf241e389828ec7 0x1c5417084d305c6)) (q (w 0xc2c37e86cf18f6 0x24f639789a08793 0x2bb419d8b8b0e3e 0x3ad41e48959022a) (w 0x21ac4438aa30616 0x594492891b11ba 0x20fc2c0857f116e 0x24ac2c1881d030a))))))) (q (q (q (q (q (q (w 0xcc43af88ff0ec6 0x3244978239119a 0x159c3cf8d9a8793 0x14dc29d84ed0842) (w 0x32044ac853f022a 0x246c46e886b18f6 0x23fc22c84cb116e 0x25646918b508f3f)) (q (w 0x23bc265883f116e 0x3441198f609307 0x260c08a89bf01a6 0xfcc16e862d083e) (w 0xc0c17c82791c7e 0x11645dd87d70f3e 0x30441e48a4111de 0x24742da892b182e))) (q (q (w 0x1640298165124a 0x8e4466875f00be 0x20fc2c0857f125e 0xcc42c1881d030a) (w 0x32447f8763073e 0x256429f8ea48793 0x107c63d8c8109ee 0x2cec4a18623098a)) (q (w 0x237443586370c1a 0x164030891d1236 0x3cfa3cfc8b700be 0x1e7c47784cb18f6) (w 0x246c46e886b0616 0x256641f88ff116e 0x32042a381171cbd 0x260c1c184cb0ff2)))) (q (q (q (w 0x9e43cf8e5311de 0xbf418083031e4a 0x256444386391cde 0x61441f839f0792) (w 0x15fc2c18581103a 0x237443588ff0ec6 0x1140b289251236 0x22dc02f805900c2)) (q (w 0x8e446683310ebe 0x2a7a1e4c0c9125e 0xf2c4438b150616 0x34ea3b1c8b7103a) (w 0x1c8c31d812f13ca 0x163c1d786bb159e 0x33e4194833b0afa 0x16d43b1839f09f6))) (q (q (w 0xf2c41f892f123a 0x8e446688b7103a 0x1d8e6c8839e8653 0xca43b18dfd110d) (w 0xf240cd8191107e 0xcc40b280c90ebe 0xca43c187728653 0x16d21e4c3310192)) (q (w 0xf241cf86711bfa 0xca43b980f701ea 0x1dca194c0c90662 0x1f5c41f8e291df2) (w 0x8741128211103a 0x324466832903fa 0x89c71840c98472 0x10542888e268653))))) (q (q (q (q (w 0x3b9467983318a06 0x1c6c547813b015a 0x1d7e11f83c98016 0x2c5a3b1c06318dd) (w 0x454097868b129e 0xf0c1f282b31dca 0x1d7c1cf8351077e 0x1e0e1a7885c8ebf)) (q (w 0xb2c7808b950579 0xe7c1a883bf0786 0x130a3afc75f0192 0xcc467a479f8c66) (w 0x2196432841e8663 0x8fc1248bc311cd 0x256632c83750276 0x1f3c266830913d9))) (q (q (w 0x205438d8ef90106 0x11641248cad106e 0x18cc67a88e709da 0x3241ba89590d76) (w 0xa8411c88c50cb2 0x2bf42c18ee69307 0x20dc194881514b6 0x253c47384590492)) (q (w 0xa8435d89830c66 0x26ac34588c5123e 0x32411c83750562 0x3c041cf86590ebe) (w 0x2e54064475f8192 0x1e023afc75f1307 0x38e2d580e31cae 0x27ae1a988210ce1)))) (q (q (q (w 0x8e42da839f0282 0x2dba3afc9830ebe 0x3c040644a9f88a6 0x9e417d475f8ebe) (w 0x121a569c635063e 0x2e54463475f8ebe 0x2aac1658e3295fb 0x2c5e128885c962b)) (q (w 0x2172595c8211a21 0xd4457c8b951ce6 0x1a2c27988c496d3 0x1d7c1cf80c916d2) (w 0x13ce0648f010472 0xfe2f3803f08a1 0x2bb2228c9e30971 0x904756475f8c6a))) (q (q (w 0x20ce419878096df 0x195a4b8c19b12e1 0x107c2f3803f0666 0x2d4411f4333893a) (w 0x14c419984c51fc6 0x3d9408a812f0a52 0x3f4c1f186a70ebe 0x267c59686a90d76)) (q (w 0x14c02f8199031e 0x3dc2e3814100c2 0xd4458e8b4510da 0x13cc0b280c90472) (w 0x27da199c5b5073e 0x33d41d9845909da 0x2bb4319833b11ce 0x247c4ac82a10d76)))))) (q (q (q (q (q (w 0x59406489ab0d16 0xe7c24382b109e6 0xcce0648f010666 0x127607a80f70ce1) (w 0x1e0438081e3047d 0x4540978fe30b56 0x15c42be858f159e 0x25c4532825100c2)) (q (w 0x12740b284fb19f2 0x13cc1cf85b50666 0x12b423943339306 0x89411187b489e7) (w 0x3f7c0938af50bcf 0xd04416495983fa 0x28a442549839072 0x77c40081f512b2))) (q (q (w 0x8446ae495983fa 0x66410e8fe493ef 0x88c62b48119022 0x1644a281f9043a) (w 0x63c619494583fa 0x13847874a298ec2 0x219468e89d0965b 0x25644bc48658c62)) (q (w 0x5024acc3330472 0x7f411c894515de 0x8e44bc8332928b 0xcce1998959128a) (w 0x1f0a4a2c21d0e91 0x256662d88070436 0x25e60648f010665 0x2bbe41a82111185)))) (q (q (q (w 0x23bc74884cd1e65 0x2e54319892b1546 0x1f5c18483c90d76 0x221c3b988ff0192) (w 0xf2611c8979119a 0x1dcc1e480990e35 0x25e43b98a8f12f2 0x4c4280839e8793)) (q (w 0xf260648f010792 0x1406629805b0e35 0x24741cf813b19cd 0x3bea1e4c9790792) (w 0x20725c3c63309c2 0x18cc1f288ef1f46 0xd4435d892b077e 0x274a5c8c77316ae))) (q (q (w 0x271c495829d08de 0x84404383091dd6 0x274e319883f02f6 0x2cb425f8bbf0981) (w 0x274c3eb84e1013a 0x22dc47f891d0c66 0xc1c1af8cb893a7 0xec45c58567058e)) (q (w 0x24ac5518459136e 0x25445b817b1236 0x114c54a435f910e 0xb9c14e85d10c1a) (w 0xd7a596c09505ca 0x27e45278715172a 0x23bc79f86f90dfa 0x23fc5c888b713a6))))) (q (q (q (q (w 0x20fc10880c906ea 0x1dcc11c88cd0792 0xe7c32c8979110e 0x17440b58a9486bf) (w 0x2543d289a5103a 0x11b408a8aa311de 0x2b2c673845308e2 0x2494443891d09f6)) (q (w 0xe7c1af8b69116e 0xf2441f82110192 0x25e43b98239119a 0xd7e5b380c91e02) (w 0xd7a1e4c13519cd 0x32ea1afc0c91e02 0x221e13f80b50c76 0x29624e9c0310a75))) (q (q (w 0x2d9e0038d050a06 0x33fa5b4c00719d1 0xf0a5c8c63b016e 0x19f407e4bbd8566) (w 0x2efe02e84c081fb 0xd4c603c4ff0ce1 0x31be6c083a69867 0x28b263dc4670ae1)) (q (w 0x7ec2bb84fd00ba 0x320609d897119ea 0x9441bf8127074d 0x32b6130825d049a) (w 0x32e62e185c50c9d 0x15da665c13519ed 0x2812674c46d1676 0x2c82502c9a10616)))) (q (q (q (w 0x6645104c7b98f6 0xb8a510ce0506a2 0x67467145f38be6 0x2f4e09c8bd299c7) (w 0x1fd2553c133154d 0x1c9267bc7d3043e 0x2b9c3364d19824a 0x99c1d04d23961e)) (q (w 0x10f429a4d5984da 0x364e48a841e9b23 0x14ea6d1c0ed0221 0x1eda701c02b004e) (w 0x158a713c20d0406 0x255c3b48e3d82f6 0x14ec701842c9cbf 0x20c2737c13b0e36))) (q (q (w 0x372e6e587ed1d66 0x24aa3bcc77911c1 0x3b9a752c89b0d1a 0x20a2756c4591d5e) (w 0x7fe40387e503fe 0x3d0a759c2090fb1 0x20ea761cfcb0446 0x3ab2677c8fb19de)) (q (w 0x46c4a64ead8542 0x170470e494d9d9a 0x1f241508f789c3b 0x17f45d785609daf) (w 0x1c7c22c82a1075a 0x16b21d6c7b313e6 0x22e266808b1b2e 0x179c3f6821f0f95))))))))) (q (q (q (q (q (q (q (q (w 0x2ebe11188568bcf 0x26ca6cbc7690681 0x1dbc3b6870105c2 0x93a778c17b1c7a) (w 0x2e9a77dc0a106a6 0x1eea787c4cd13e2 0x1d9c1a047bb8922 0x3d6e0bd89051e67)) (q (w 0x21de0bd88771c79 0x1da61a087691e7d 0x3d9624884971081 0x3e062458f250f75) (w 0x3e3600380f11f1d 0x10b40df8e0303f1 0x3e5627f83569f1f 0x20b43f4820b1a75))) (q (q (w 0x3c3c3e74f9791c2 0x362a7d1c1fd046e 0xac47d18381070e 0x226a01ac903006a) (w 0x1e9a44dc91f0d26 0x3e3c29d4d8b81e2 0x3e3e2d1813b1cde 0x2ba27d1c3130f9d)) (q (w 0xf543364ae99da2 0x1e443b785b10da2 0xf560bd84590682 0x19ac33683951f29) (w 0x25415847918716 0x26164c289209f53 0x2dee1088b7b1719 0x1832759c2031d65)))) (q (q (q (w 0x30cc6fb4fb18576 0x3f7e0fe85e71d86 0x37da5f7cbef1071 0x6fc0fc4fe39c52) (w 0x249a7f4c13b0e36 0x2cf45c64cef99de 0x1c841d84b3d8422 0x23a41e582150542)) (q (w 0x22ec4c9880b0fd2 0x14dc09d8cf08e43 0x2b743574b8d954e 0x1a2c40e4add8cae) (w 0x2e147f6ca5b0796 0x3c041584ff18752 0x20e2390c7211fe7 0x3fd675783411e7e))) (q (q (w 0x1a2c47f83411255 0x293c3c787150002 0x3a2437c86fd13f2 0x3c0474382b1012a) (w 0x64a3823f06ea 0x3fde46f8e5f1059 0x158c7fcc76d1fe1 0x3916722891e9ff7)) (q (w 0x26c27fccff90681 0x9dc7524ffd8852 0x9de4f987170a1a 0x28fc51e821d0a19) (w 0x6ac072853a8e2f 0x251c072ce6f0276 0x30442cc84131cdf 0x3ffe1d48aa70b6a))))) (q (q (q (q (w 0x116429d808315b1 0x251c722813b1fd2 0x121c47f4ad98afa 0x13b43208ad9090f) (w 0xea47ff85b5171a 0x3a9456a8a3e95b3 0x2e12286cfc90a1a 0xf2c7734a3f8796)) (q (w 0x3a3c1508171171b 0x3faa747c905101e 0x2b544644ea59fde 0x202a7e4c8c7100e) (w 0x3c2e47088df1e16 0xac429b84ed1de1 0x1c8442c8f01025e 0x202c41687790796))) (q (q (w 0x3a3c7f947219176 0x1c840008761117e 0x2b6432c857d090e 0x20c41e58f5a8003) (w 0x1fca390c8bf101e 0xd0440b892b18ea 0x1de669d877513e6 0x1dd46e987af1031)) (q (w 0x158c3b789f30e72 0x1de4097853709da 0x3abc28687211f92 0x203c10188308a1b) (w 0x1902390c761117e 0x23ea286c7210a1a 0x22f440688f11e72 0x4390850d11be)))) (q (q (q (w 0x19c2000cad90afa 0x143629b8cf101e2 0x8fc722817b0ed1 0x19042be8f010562) (w 0x70c1af476995b2 0x14ec01e842902c6 0x251c577812f17f6 0x7f44dc895d1baa)) (q (w 0x121c0008ad90ed2 0x70e71e8bee8003 0x1a2c48189391241 0x14ec3aa84211276) (w 0x3a5c1a081150ed6 0x8fc722817b08b2 0x25723b4c57d0c82 0x1de611f8f7b0422))) (q (q (w 0x121c0008ad90ed2 0x20e41e58f328003 0x1da675787fb1052 0x3dec7228ff90c81) (w 0x1fce2d1857d1d5e 0x13b43c08e570a71 0x24ee0bd8b3f0b56 0x3394006800919fd)) (q (w 0x3bfc49f86b91972 0x3cfc4d982b10106 0x1dbc26284cb0e02 0x5ec22c834116f6) (w 0x3dec7228c171866 0x25742da8947047e 0x42d1857d0c82 0x424091816295b3)))))) (q (q (q (q (q (w 0x8fc1088f7a97df 0x168c3bc8ad898eb 0x397a000c4870002 0x2b66276853b022a) (w 0x3032672c3a91fd9 0x31c272bc61d0c62 0x2a9c7374c718826 0x3a5e63883a91cdf)) (q (w 0x121c7578ffb1ef5 0x31c45ba84ed1d2e 0xd5c3364e978afa 0x2fec13685c10b8e) (w 0x380c0644ef19f1e 0x4ec7f489bf10ca 0x21964a384170b2a 0x41d48aa71de2))) (q (q (w 0x20ea799ce9712ba 0x247279cc82d0996 0x302c56c4a7194e2 0x2b6630e86311852) (w 0x23fa61bc13d186d 0x30dc064897915b2 0x251c11f8a7117f6 0x42be8e971e66)) (q (w 0xcec57f4ad992ba 0x2f0407e85ad078a 0x3d944208599098a 0x2bfe638857d0c3a) (w 0x3a5e6e989e51fe1 0x24ba799c68b1242 0x3a1c57f8f331d2e 0x35e47bd8641047e)))) (q (q (q (w 0xac257fc5a30afa 0x1c543068b2d056e 0x2c7c4a786fd08a6 0x4540978f7712ae) (w 0x1d9a15bc17b128e 0x13b46188e3d078a 0xc0c49d82b70a72 0x187472b8c0b1726)) (q (w 0x30ac689893a856f 0x5ec08a8533025e 0xaac33f8e528a67 0x24ee5c9860d0d5e) (w 0x19ac33783491ca5 0x24ee49d86250d4a 0xac404184ed1dfe 0x3cfc4da8e3d078a))) (q (q (w 0x114c38089f3170a 0x2dec3c0877513ca 0xadc49f84cb1ba6 0x19044a38f7b047e) (w 0x165420f85a30afa 0x2bfc2cb86b91c3a 0x121c000895d15b2 0x1d846388e6e856f)) (q (w 0x1d864ae83a9056e 0x2fec5778aa71de1 0x25743b083a910ca 0x257463a8001056e) (w 0x168c3bc4001856e 0x19b2000c2b70002 0x2a9c2da80e51396 0x3ab441c40e58cee))))) (q (q (q (q (w 0x34c4745882f105a 0x8f415882d1166e 0xf141c88f0107ea 0x272c1b284910932) (w 0x13fc2cc8d150676 0x2dd45748c110cda 0x19dc587857d0b6a 0xea40008c7101ca)) (q (w 0xea463880e50e42 0x13fc3d340e58002 0x34742da8dfb0cda 0x3b441d480e517f6) (w 0x39600086770d46 0xe8435d85ff1e55 0xfd215bc13b0ad6 0x2b941b5863114f6))) (q (q (w 0xea46388d1515d2 0x17fe2898ed10cee 0x22fc4838e3517bd 0x179c7ee88be8ec3) (w 0xade3ef82b68f4f 0x21964788e5f1061 0x2a9e7c58dfd0561 0x397c7fb88291076)) (q (w 0x2a9c47d4ad9822a 0x219456c88df117a 0x1a4c4494865822a 0x20c410487ed0722) (w 0x394a553c8bf1206 0xe5c1c8856b12d2 0xadc4328aa71baa 0x2fec2f184411a3a)))) (q (q (q (w 0x37ec27685ff0b2e 0x2c3c768857d01ca 0x39600086770d46 0xade2978d8b13ad) (w 0xd943d682d10f75 0x304433685991a2a 0x3b4463885b515d2 0x17fe35c8677161e)) (q (w 0x23c447083d51061 0xf5441d4865920a 0x190a56cc8eb124e 0x23ea321c9a10d9a) (w 0x37543214ad995b2 0xac4432806b15b2 0x1abc43f82fb0c26 0x1eb41c883f3139a))) (q (q (w 0x19b474f837906ca 0x17fc5fd85e30b6a 0x2c3c76883a90afa 0x433b86a30baa) (w 0x17fe07285a30d72 0x29ec2458ae506b1 0x18746dd8f2b1eea 0x2c3c7688c7115d2)) (q (w 0x3aa21acc6b90cee 0xc0c15880831ae6 0xffc4d089b3070a 0x1a4c39c87011126) (w 0x241c4188e3d0ede 0x190e47888bf1206 0x38f474189f31e05 0x30c256cc9851bd6))))))) (q (q (q (q (q (q (w 0xfec5a983c50c26 0x1e043bd873914ee 0x237c45e88fb1ba6 0x1754587864315b2) (w 0x190e27686770d46 0xe143218dd5154d 0x14e44b48bc9072e 0x165c5fd85e30882)) (q (w 0x168c15b85ff06b2 0x1a8c58780e50d72 0x15f400086771da2 0x3e5433540018752) (w 0x39635d85b51b12 0x17fe4a382390001 0x190e0fe8ed91b95 0x1eec2cc85b510d1))) (q (q (w 0x2b6a434c6b90646 0x31c435286a91782 0x2a9c1408864954f 0x1ae42be88690562) (w 0x3eaa432cd790b46 0x21045c98bc1070e 0x1ae44328f650c3a 0xc6a432cc711af2)) (q (w 0xc46cc82ff0692 0x13b429c842d000e 0x27cc74485630106 0x14cc3c087750e02) (w 0x6dc69d8641047e 0x1ae42be838912ba 0x251c4328c711af2 0x17fc2d18eaf0002)))) (q (q (q (w 0x14ce035895c8637 0x251c1fb831b0562 0xc6e24385ff0002 0xe047128f051a95) (w 0x14ca432c3870646 0x251c43282b107ee 0x17fc000831b0d72 0x34f45fb8bf28a67)) (q (w 0x11646cd817f02fa 0x207c41c89830d16 0x132c0e1840b107e 0x5ec1a08e4482fb) (w 0x8dc76c417d82fa 0x5ec345803482ff 0x70e48588e11062 0x3c3c7c242378afa))) (q (q (w 0x190411f817b006a 0x15f4321817f046e 0x70a01ac3ef0712 0x15f401a82b100d6) (w 0x251c18d85a307ee 0x10920e1c5ff0002 0x464360874b0d16 0x79c253817702e6)) (q (w 0x29243e48089174e 0x1e043ba817f0e02 0x16a4105842f0562 0x1fac5fd82810996) (w 0x23c447d882f0fc6 0x214c47a88df11fe 0xe2429981c311a2 0x168c4a3831b07de))))) (q (q (q (q (w 0x5fe000857d0bfe 0xe5472986050b69 0x5fc33b8b0f0f22 0x22fa000c3a90002) (w 0x385445d417f9d1e 0x16ac13b87748387 0x330211bc71710b2 0x11642768e1703fa)) (q (w 0x39146c686411866 0x38a13bc6bb1b72 0x15944278e890092 0x1c044f98ff51306) (w 0x2cfc3c087750816 0x9dc3908eaf0b56 0x5fc11b8375025e 0x156c29f86590afa))) (q (q (w 0x3c04158851918e2 0x3d920bfc3a90002 0x5fc243427798e2 0xea4503859904ee) (w 0x33020bfc0010a32 0x25b422c84ed1fbe 0x29c47bd864119e6 0x3fa435d8db91c8a)) (q (w 0x165c29f857d0276 0x26cc0248b3c84ef 0x213c45d882d01c6 0x1e043808659119e) (w 0x3cfc11f40498b56 0x16ac3c087010092 0x14fc2be896d1baa 0x9dc1ba82b10b2e)))) (q (q (q (w 0x20d2024cf01128e 0x171c472891107aa 0xac44a382770092 0x42be895d1e02) (w 0x387455f404982fe 0x12424342778c62 0x40bf859704ee 0x5fe1e58c1a8093)) (q (w 0xc6e45d880b0386 0x27cc7228bf11b19 0x2d0c6c185a90eea 0x38a1eac12f0a7e) (w 0x3a241a0808f10be 0x1dd4205870113e6 0x16ac59f87690f02 0x19641ea87211d5e))) (q (q (w 0x8dc18d83750752 0x30cc6d840e38a7e 0x5c42d8871b0f6e 0xa842fe808b02ca) (w 0x186a045c4590682 0x231c40b89270616 0x27cc3d9808a87ab 0x2322045c5ab0eea)) (q (w 0x5945928ee71352 0x7f40fc8e310106 0xa8422c812f0116 0x3abc51c85aa8117) (w 0xac41ea808b0e42 0x257411b831b01c6 0x156c024853f0afa 0x22e000851918e2)))))) (q (q (q (q (q (w 0xe3430682ab0f59 0x38e31c812b0706 0x38c158830b07f1 0x132c2d487810e72) (w 0x24fc3208ce50192 0x22c4ae89471ef6 0x156c024853f0afa 0x122c24b841b18e2)) (q (w 0x22e00085190b32 0x23c4406821d02fd 0x14fc2be808b117a 0xeac511408b8002) (w 0x179c59f85a91406 0x36c42768ac91b06 0x4ec7f48acf0106 0x29c44b640e38afa))) (q (q (w 0x38c6f982b08257 0x13b44f98e3d047e 0x4f42d48acf0eea 0x19044aa80c90996) (w 0x10fc4a38f7b127e 0x15f42ad8417089a 0x257409585190a7e 0x22c2cb80490002)) (q (w 0x2bfc4ae4049890e 0x1242d187210fe6 0x1a945f6408b890e 0x38e53285590c9e) (w 0x38c320817d19dd 0x2924225842f0d72 0x37542d5877513e6 0x165c4b6895d0a7e)))) (q (q (q (w 0x1494532808b17f6 0x15f400080490b46 0x3bfc1e2893a81c7 0x114c0418b850562) (w 0x251c59e89b51e7e 0x38c7bd8641047e 0x16ac3c089e50e02 0x14fc2be895d1baa)) (q (w 0x165c4b685a30d72 0x1242928a650116 0x251a024c4870002 0xe244a3408b8472) (w 0x428c8c710ab6 0xd415840e38092 0x22c2d1894700d6 0x1241fb895d01c6))) (q (q (w 0x16d45214035890e 0x1b441d7833b0093 0x203c0b883410ede 0x2b72045c8e1120a) (w 0x16d452183670d42 0x124433b8d150752 0xd428c8599092e 0x264c1d840e38002)) (q (w 0x1e043ba86d1075a 0x132c7e0412b8542 0x5f62d585a90386 0x3abc5d58bb50ac5) (w 0x1dd44f987810da2 0x15846268f0a82ff 0x16d433584ed181e 0x38c0be877513e6))))) (q (q (q (q (w 0xf1404585550a7e 0xd433b85191a2a 0x2fb2071c57d0002 0x4ac2d541c38a4a) (w 0x35d211bc8e91bd2 0x4ac40b831b82e2 0x132c705412b8eea 0x4ac11b85ab0b52)) (q (w 0x3edc1c580e48257 0xac40e186771d2a 0x22c0718e950256 0x155429f83a90afa) (w 0x19dc28c8d15078a 0x1e02045c001006a 0x85c071c5ab1dda 0x23c42be853f101a))) (q (q (w 0x19dc28c8d15078a 0x401a85550fd6 0x38c45e40e5917a 0x34541e2853f0afa) (w 0x203410b86770a32 0x22c47885550fd6 0x120a071c001006a 0x3edc1f6812b8736)) (q (w 0x345404580e31d2a 0xd433b80010a32 0x230c776876e8117 0x11641e283ef0ac2) (w 0x24443f78a1709da 0x240447a88e514ca 0x15542be808b17f6 0x22e00080350aa2)))) (q (q (q (w 0x5c410a8d751e75 0x19dc3f6880f117e 0x2e52071c3c50aaa 0x394c1b3866f0a4a) (w 0x18c42f2860914f6 0x280a11bc67713a2 0x20641b3c30b0446 0xac418d87d9100e)) (q (w 0x1dd40bf85a31bfa 0x14fc071823702fa 0x38e1e285550cee 0x19dc302839b1d51) (w 0xa043498802846f 0x30621d6c31b102a 0xeb43ba85ab0736 0x6dc0bf85aa875b))) (q (q (w 0xeb41588dfd0b46 0x38c30283e9046e 0xf142aa86770a7e 0x125c24580e501c7) (w 0x146468a85990922 0xd42be808b0cee 0xfa409540e58002 0x122c07180e50c0a)) (q (w 0x166468a8491092e 0xd433b85190afa 0x230a071c08b0002 0xf141f782b106ce) (w 0x1fbc50b8d930c72 0x2fec13b89011c3a 0x154404580e30b2e 0x14fc28c80350aaa)))))))) (q (q (q (q (q (q (w 0x1fea000c57d0002 0x7fc75987db042a 0x2bdc4e98ee4806b 0x38e14d86568117) (w 0x39609d8a211459 0x2e6a095c6931115 0x365c0f241ff899a 0x9de4de885c846f)) (q (w 0x302402f818b049d 0x168c5424367933e 0x26821d8c187075b 0x23ac3f4822317ae) (w 0x321eac8e11176 0x83c0ff43f991c6 0x112e0c38c3883ff 0xf0a241c1871b4d))) (q (q (w 0xacc1274533937a 0x16c60df84048b53 0x17fe24b848b1469 0x1816289851916e9) (w 0x186e289851f1dc1 0xe82321c20d174d 0x144c28f8b9d161e 0x1c5e3188f808a3f)) (q (w 0x3e823b4c693115d 0x1dbe45388271f66 0x43b4c7691111 0x201c78488c68f23) (w 0x1fae37487328f6f 0x1fbe3fd82190f71 0x1fce40c821d120d 0x20364858211107d)))) (q (q (q (w 0x205e44982111049 0x31da241c5a30905 0x182240fc3db109a 0x30442cc848b092e) (w 0x30bc3008f2a909b 0x7d47df81fa909f 0x1f2c7a8883090a7 0x23c44078905120e)) (q (w 0x20c3db88bc90b3 0x1e0439c8d8107f6 0x1c8442c817d1bd6 0xa5c06b48599d06) (w 0x214c11e829110b2 0x14fc2aa85290f5a 0xed420d84910932 0x166457483c507c6))) (q (q (w 0x19ec3358d151a2e 0x1aec2da8d891822 0x19dc3c8857d1e02 0x147a42cc94718e2) (w 0x17946f2451f8a32 0x2d3c2da8a430f5a 0x1aac1ef83e30922 0x356428f8d150b32)) (q (w 0x21644a386770f22 0x290c7798d1490b3 0x19dc3c885b50c0a 0x392a42fcc71128e) (w 0xe5c42f48659ca6 0x21642aa8ed1161e 0x2c3a42cc9470cee 0xf7c1f18fbb0386))))) (q (q (q (q (w 0x168c33b851f1a2a 0xb546a841c39af2 0x23041f182a71b76 0x15541cb807f161e) (w 0x1ae42d18d790386 0x251c33b879110b2 0x22fc2f387608387 0x280c7c388c88a3f)) (q (w 0xf54564851f158a 0x27c29943d58a7e 0x35c589809903d2 0x9d42f38a4483d3) (w 0x2b2444988bf1206 0x1f0c37a80668a3f 0x212445c88070fca 0x2b140be8a030f02))) (q (q (w 0x97404180130a3e 0x14a40b2819903f2 0x14fc142866f0786 0x16ec1218d091592) (w 0x280c7a1406787aa 0x7dc041851f158a 0x2b241218067076e 0x7a429f83c50562)) (q (w 0x1aec1488607052e 0x12446fe857d172a 0x2c3c2aa85990932 0x34541ef83e31ca6) (w 0x15ac3c88c710c0a 0x19e4a386770386 0x7a631885e50c9d 0x22f44038f5d1051)))) (q (q (q (w 0x147c0be8a030f02 0xa5c06b8ac91a62 0x1c8411e81e90522 0x2c3c29f855500ce) (w 0xf8c24884991ca6 0x16641e286ab07be 0xac463886051a2a 0x19dc3c8857d1bfa)) (q (w 0x19e4a381c30ad6 0xed4587852513ad 0xf8c245860d1f76 0x34542cc86ab07be) (w 0x5f62d186b90cee 0x2ba446083e318b9 0x144c28c8b9d161e 0x19c2d18c7102fa))) (q (q (w 0x1e440e1856b0b82 0x2ba2033c9470cee 0x285c24b8c4118e2 0x19c74a83db1d42) (w 0x19e4a386770f22 0x544128818f03a5 0x5f668e8ffd029a 0x5f435c8d5100fd)) (q (w 0xb6c5218d2306aa 0x36fc43f8e0f0b6a 0x285c62086a30bc6 0x394a0bec67707ca) (w 0x15ac31286011afe 0x19dc2cb8b0d02fa 0x5f61f28a1717f6 0x3e4443f85b11849)))))) (q (w 0x178c0be83950b72 0x2fec6208b0d0d46 0x16541f28c59142e 0x251c33b80670b2e) (w 0x678f22 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117319739),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,5030631860026606348162644895866912),(22,116009685147786),(26,864778000343957537),(31,4888595568657767060404891605606545),(33,616561242252766322019122921607),(36,136905507029170),(51,1094496220117319862),(52,1121528809910419486),(53,1004403328727646255),(57,66498041301226114029617291),(61,7564029863616033464461),(62,923333041904107668),(63,14966702233),(64,869297544030838929),(69,73450434868837785535889558),(75,1058470171944280203),(100,9150666046528579223649),(113,72846488431829688402387078),(114,8965959893569145815174),(115,127242468005662085500534803),(116,8117414157133615882380),(126,16309199026),(127,134156727894235),(129,133605361385607),(130,16376365237),(133,64383048328715367900954771),(143,716156463526002742),(149,105565330923584),(160,9150449852303505703046),(174,235299850813472),(179,123615100178952994481725446),(183,1121529913046163639),(191,7160294778276284340555670570369083),(211,981886983952629915),(212,7822338331537795268742),(219,711654513232846881),(220,1292568831142920221),(221,864795036599402524),(231,995398333932773533),(240,16241926327),(255,3579082724901046706193),(265,87971601784974),(283,264946977058585738679398121486),(284,136354341593271),(287,16644292638),(290,5030428814283527379512238442545182),(291,8892389112049942503569),(292,18943669410329915909079727572120764447),(293,29922832695026112912244742),(294,91819019944070),(295,94018043199622),(296,98416089710726),(297,124804368777350),(301,14905419600110310195234),(302,92918531571846),(303,95117554827398),(304,99515601338502),(311,194621209362531),(315,73450877460084016599351430),(320,106115153797167),(321,71937801674643019266326671),(323,136352395354159),(324,1621361843598065703),(326,1071952929991499918),(330,1049464069583937707),(333,128103306305670),(338,10994736881380184383498),(342,8412557571358463312011),(344,1425454),(347,1121529912844828823),(349,837765199746654346),(350,1053937981860438154),(351,1053944578930204810),(354,901329760518984575619112189995),(368,1059696320886729280101571313679),(373,584378731125893080478945517743),(374,1076463127426900143),(397,1022612225890252600466699935773),(404,8191178614880561479833),(406,7121262966551994310710),(408,73148203422951770642595974),(409,74961591994730134186696801),(411,67101249760372774411485280),(416,12765628834750780792858),(418,1094480824873967776),(427,837769598330101906),(428,41377150576238418133059042771836567702),(429,1089973376486105234),(431,9150584960292863656033),(433,15643361425051380760596),(435,8965964399369407144070),(436,1072082975572320985181528924174),(441,1094498966950027442),(443,62870046285209169762017416),(463,2031858),(466,74960522106096258303393944),(470,87421711761561),(472,102815008792729),(484,8966144560946687983763),(489,981886983817895994),(508,8412557569709195894923),(513,932345738918355079),(519,1080962878159519856),(520,14794739153262386675778),(529,1468216364308684806),(530,1468229558448218118),(536,14631223386),(538,12215091228),(545,62871485144761566481203340),(548,435805674616520401644369838214),(549,8191196629279070863495),(552,596759038434535576228230414534),(557,57491443542417847953778846112267059206),(558,12175328519691929477130),(576,1639371844329545772),(577,842269348257308807),(579,16644784218),(590,133605830647955),(592,102816619479187),(601,66499000698578620929720463),(605,936862535504150670),(606,1085495067505451184),(628,8412584595156056244392),(629,594283158134599380445175087246),(631,1589832797848731696),(633,8043721780623295242378),(640,66195625441946408410366091),(643,102816283967645),(644,708174850526816272957429399599),(646,73450582469827917707165878),(656,465519862336850895076083253388),(657,122059884773465),(677,1058442681200550027),(683,1094503914618151085),(684,125359158403281),(692,67405694964199407637381288),(693,1121529913650462902),(695,128657693171867),(697,8966117539901095518355),(700,786487),(707,123314123386407213708361757),(708,247616118703174372530829410332),(710,1026942225773822109),(724,842269349062525062),(729,16040878255),(730,1917155),(731,1982691),(734,106114483224721),(735,8043645193034236928064),(740,13577312604388663779376),(750,711654509541597217),(751,9150688575524449976470),(752,13282196222757367775272),(755,83572547919905),(756,8892393620597372199057),(757,80273610948729),(758,131957033337000),(759,58337570702947124585529494),(761,91277921253052160548397094),(767,1058467422225785007),(769,130305953980587),(770,999920627606995144),(773,71335294344913888814252206),(776,1585388571379499040),(780,32947139713123221101887532),(781,1094496219781619895),(791,1080994218401956012),(800,16644685902),(801,10551893430268634284049),(826,990912328639307915),(829,1121529913046163637),(834,1103507266723184821),(835,601711403460343206223283675310),(845,8191286724913870004366),(862,14351864145614343323654),(863,71939277558301695017074823),(864,14499438098204019736582),(865,133054732230734),(866,56825306493165181198278796),(867,14942159955973048975366),(868,15089733908562725388294),(869,15089887040847405711394),(870,3023169),(871,3514655),(872,3547451),(873,942176),(876,16242032718),(877,842273747041992851),(878,3481873),(879,3514641),(880,12885844032),(881,71939720181063231424790694),(882,14462490561363849658374),(884,3449113),(885,3547417),(886,1825580289944514897476308764278790),(888,16643940448),(889,8117346603139205382289),(891,3023135),(895,8191286701821508427915),(896,3547423),(897,247606446115881701997610811420),(898,14499591248083033849922),(899,3187043),(900,3187015),(901,71938023085115898064117894),(902,73451025178152895272599691),(904,1876188),(905,32340979549718945017839630),(906,3481903),(907,1085496717645291693),(908,3547439),(909,100615985512590),(910,14647165200672710262850),(911,3383611),(912,105563720744993),(914,932333094467453063),(915,9664618512),(916,1491040),(917,3350845),(918,80273610948675),(920,1085492868750647441),(924,3547457),(925,14942313105852063088706),(926,2028448957264014187361744988487686),(927,711649014735487006),(928,80273610948710),(929,1089951383434608754),(930,1080944184179867760),(931,15052993570294320398402),(932,702641815480746012),(934,252561531298705554139634548742),(936,3023183),(938,3481935),(939,3514703),(942,981871590655615111),(943,8892407104456205975686),(945,8781650092566125043851),(947,190769629986848),(948,12483739706),(950,3514715),(951,4178636939803376183704218010771485),(952,62871706699349633019265160),(953,1116972981198831736),(955,1094498968963309715),(956,136352328040481),(958,1085495067303846033),(959,477896845173195353846318374943),(961,70729060353993773749002378),(962,3383655),(965,13318999627365622546498),(966,34156139382775536758947882),(967,3416427),(972,3579064710499651502097),(974,134156593750236),(975,8892330556458291216526),(978,999919527893639322),(979,105563317993505),(980,864777996719628321),(981,824256598411174023),(982,1026919683100868776),(983,1441187618846146589),(984,10551785325185745502233),(985,3383659),(987,38883813485617791311710777597212483598),(989,1085498366912733360),(990,34155991763778151293124625),(995,1982585),(998,8043618171433854951451),(1006,684627416971264024),(1007,1026932878515363993),(1009,9150589446846235230297),(1013,2629913),(1015,5829873768003287654430),(1017,1080949679992610849),(1022,8670987650767372263578),(1023,8633923006042299809964),(1024,8191178615430451511443),(1030,1116979577060073505),(1032,58035339139943329654644769),(1033,810742502202245148),(1035,819741997962543137),(1039,65893578454480739366043794),(1040,116010759078035),(1041,869297543158374545),(1049,194075681103904),(1056,74962293209729256813887688),(1058,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,73451025250237980188819612),(1063,1094503914618134699),(1064,927821796849270862),(1065,549703412339126928166935003286),(1066,981864992377716826),(1067,80273610948704),(1070,8633918497494601515146),(1072,1053958323832209555),(1074,9187573048773214306472),(1078,133605831123122),(1080,1026942225639629000),(1083,27808651527886044909617183),(1084,1094495120471482569),(1085,133605428265141),(1086,2974031),(1088,1067475172176052429),(1089,1094496769738727571),(1091,70729798237272470224715911),(1101,15704965226),(1137,102815948316811),(1145,132505916514461),(1177,133605361385670),(1178,783705507583754289),(1179,864786795631353905),(1180,12322934001327489499206),(1182,1855545173246074912),(1183,16644964464),(1184,1071985918696046765),(1185,8781650092016033931406),(1186,47153494035810483368894497),(1187,2031798),(1188,3383583),(1189,2629919),(1190,19647258425742143007178777),(1191,136349643227225),(1192,15772401871),(1193,1292568831210160160),(1194,9150679557327461482643),(1195,10551947470165694996502),(1196,864776900026572833),(1197,16644243480),(1198,2031712),(1199,6420237140058287759494),(1200,103366643605651),(1201,8670969627573977489550),(1202,238048629882912),(1203,157784281055264),(1204,1121529913650028701),(1205,1117012018828288152),(1206,125358889861273),(1207,3383599),(1208,986388934379659398),(1209,981886980193509403),(1210,9150584976239540502678),(1211,279803768724178316658479456278),(1212,9150584960291521372257),(1213,1491065),(1214,1121529911972389045),(1215,1080943082252017745),(1216,8855148803293056737310),(1217,856725236946700783730016108570),(1218,16107618416),(1219,14966267994),(1220,166580374077472),(1221,1058466873409683663),(1222,1094496770007457994),(1223,1071975472530317447),(1224,589328375662890811123247399054),(1226,1026937277300465809),(1227,8412670174545636294795),(1228,111526358554691710335696904),(1229,111527207249060129654824974),(1230,8966203116540420317386),(1231,1094478076094898346),(1232,1441214007527989280),(1233,8855419025868775497821),(1234,14206428078128464511811598),(1235,871582329921136333856434470944),(1237,16644522042),(1238,12987016787981636935697),(1239,12885893184),(1240,8412715208892306628743),(1241,10551947470165694996494),(1242,86441775180659589822799886),(1243,11142315338119512449038),(1244,105563720646689),(1245,226503757791264),(1246,1094477525801844870),(1247,122059818082454),(1248,109413085282471),(1249,8892357580805304279174),(1250,1062978716488294539),(1251,14508844018487257410519054),(1252,10551974489564368805902),(1253,102266796662930),(1254,16375980203),(1255,19647258443765338347929626),(1256,132506923630800),(1258,8117436675131752792204),(1259,136905506832562),(1260,1085498367852429514),(1261,19647258394216945615552526),(1262,8670969628123868012742),(1263,103914385440826),(1264,8892402621749917253808),(1265,1085492868750647503),(1266,3514721),(1267,2892097),(1268,3579082725450198679584),(1269,1094498966547316883),(1270,24181431311148993462222862),(1271,31738103154494604124217358),(1272,1292586425543950368),(1273,3383643),(1274,2892123),(1275,58035080944080237218766879),(1276,3416379),(1277,1292566082363932698),(1278,6862904954082770862138),(1279,120959232483488),(1280,120410416455834),(1281,29319845722916825407553568),(1282,4169256920475211399182),(1284,5866722219609308266574),(1285,869290946961080477),(1286,106114617548960),(1287,125359158419656),(1288,8781582520977380950175),(1289,14315123807345938333762),(1290,136351656951838),(1291,1876156),(1292,58034269170230913495998497),(1293,133606032556210),(1294,16309330098),(1295,103366643826827),(1298,1589797059895279630),(1299,8191340759860443791502),(1300,58035339135439730027274273),(1301,7084265876919165763648),(1302,824241204979908742),(1303,8670811988390934077609),(1304,8191142586083341156491),(1305,8191196638075298168971),(1307,932341340804661275),(1309,810742502202146832),(1310,136352328237120),(1311,1927576378602160157),(1312,14899863727),(1313,136905506963634),(1315,120407261962387),(1316,3383631),(1317,29319698112943136232964110),(1318,29319698112943135964528654),(1319,3416411),(1320,136905507012824),(1321,2744607),(1322,1292577078822617102),(1323,999919528296505491),(1324,115462613680263),(1325,837755299443515453),(1326,8929061886975671803965),(1327,2398292919958622093326),(1328,932325396946477102),(1329,981886983952621703),(1331,14508844000472858901004302),(1332,596759038582064486224026247302),(1333,24181431311140196295327758),(1334,9150670558927856730280),(1335,837756402579324955),(1336,2031845),(1337,9187564047073665196177),(1338,594283158134581366046397169806),(1339,3481969),(1340,1914091971019407408),(1341,1071985917487980717),(1342,136351657074840),(1343,1441187618040840209),(1344,6494024117452704669832),(1345,8191070527389791625366),(1347,70730351788228314701971594),(1348,986391134476787871),(1349,7969930299079226892424),(1350,132505044336841),(1351,824254949747802251),(1352,12550840474),(1353,2398346977998832664602),(1354,23879015370781403396653070),(1355,2028404384168011861222355525255174),(1356,11142315338119445266446),(1357,19647258394225192691040270),(1358,986375739971518560),(1359,8781650092015764512843),(1360,1053944579265749130),(1361,9150639005139001606187),(1362,8191345281055680061599),(1364,589330491504476601853754818699),(1365,132506923581610),(1366,8412715217139449544904),(1367,1117027414004408500),(1368,14765433011),(1369,711647912404574223),(1370,3481963),(1371,1071960626908471438),(1372,7342811698354348181614135569932316),(1373,14764843069),(1374,9150688575525389566132),(1375,1085496718115152076),(1376,134155184119995),(1377,9187505486533808849053),(1378,702645114417979425),(1379,1080959577744744497),(1380,1080969473349263407),(1381,133605361270938),(1382,122059884912775),(1383,8412715218238961189014),(1384,8412715218238961229974),(1385,1085468127255675049),(1386,279806791223248854758038175773),(1387,851282596369686674),(1389,74962293218737005824442568),(1391,589330189051624734467613622470),(1392,136352328163480),(1393,7084387452663326171179),(1394,1026942225236975816),(1395,864791196027125912),(1396,1121530463741739208),(1397,6899906537966760255622),(1398,824256600021844102),(1400,4219236424356049666835867795292294),(1401,58337054090517623562469515),(1402,8191075032088930558091),(1403,1094477526070509718),(1404,1094477526070542490),(1405,11806979177636813996064),(1406,1085489568872742976),(1408,12987016787981636993041),(1409,586850375942205011821372760096),(1410,1094496769940324502),(1411,1058470171944526011),(1412,1292583126337929242),(1413,1058466322915647686),(1414,136905573867689),(1415,136905573990569),(1416,122059885191318),(1417,8154384215269987958920),(1418,8892389113697934983342),(1419,70729060313450381449445510),(1420,8412562077157919391912),(1421,999919527894032538),(1422,1094498968359362743),(1423,27808651491856696322809878),(1424,70730351792736862400528588),(1425,1099010266179010764),(1427,13355909257),(1428,104576031414278396255133725),(1429,73147797450454318183530630),(1431,1292586425275514912),(1432,29319698112917294823981070),(1433,106114483200145),(1434,10551803340134145040406),(1436,7637771797866612899974),(1437,8781650092566124912779),(1438,240188176272918688670088126495),(1439,29319845736440270149648410),(1440,842273746773524627),(1441,8191142586083274047633),(1442,1099011914909311159),(1443,986376289995956366),(1444,5866771764703841624203),(1445,29319698112943136233275424),(1446,102815746965565),(1448,29319698112917294823981078),(1449,13577312604388730871887),(1450,136905305555157),(1451,8966176068551893532811),(1452,869298093987979421),(1453,36574175493945280184918033),(1454,12987052816778052313120),(1455,34155991763778153507848224),(1456,1445708812606111776),(1457,8191178615430451503246),(1458,8191286701821508370577),(1459,1089990970483851399),(1460,8929224050649534161031),(1461,9187577559523492823249),(1462,122060287918215),(1463,36557907971070132391120708948521549968),(1464,8781650092566125297799),(1465,1071972173928284295),(1466,999917878626599112),(1467,111225344855148633803726895),(1468,1067482319605629128),(1469,240188176272882659873069162527),(1470,16376365229),(1471,1121529913180643545),(1472,1121529913046130869),(1473,136905506963666),(1474,235299850911776),(1475,8892330563055696093323),(1476,136905507045596),(1477,94904624852840169098043423),(1478,227808473021317092718367973402),(1479,74961592125354319019557047),(1480,7637740263871517638790),(1481,71939794188743398680805580),(1482,16175161566),(1483,1508759207657734176),(1484,29319845686895725909377038),(1487,842273747645841542),(1488,8191340772507713495179),(1489,1932097572362125344),(1490,1076448282543308939),(1491,10551893412126692425745),(1492,24181431293125797785845774),(1494,1292595222710714416),(1495,5387070839943407607833),(1496,1053937981860438159),(1497,869295345074798638),(1499,264946673867810079443064709137),(1500,981886983818403975),(1501,34155069322960886986653713),(1502,842270998598467723),(1503,71939277558301698507194507),(1504,1062974870412394684),(1505,16175055055),(1506,824246152782233734),(1507,157784281153568),(1508,75264598415569963344822440),(1509,134155184070813),(1510,122060286779415),(1511,8781442908838840983698),(1512,72846562340430665400041676),(1513,999887088877969543),(1514,8191345281055143190687),(1516,1026919682631073959),(1517,75264487762133718606119112),(1518,9187541523578440220872),(1519,4169432579004432777248),(1520,86871888756769),(1521,132506923532469),(1522,544757697290793403921059741836),(1523,122059884716167),(1524,8781713157805590683853),(1525,1441187618846318624),(1527,7969714102104837218440),(1530,1949855),(1532,118761349963929),(1533,125359158263965),(1534,15973687507),(1535,53199119357155448965939336),(1536,1441205211435073561),(1537,106114684551325),(1538,8929224050653963911366),(1539,133605830836371),(1540,1094478076094898330),(1542,1085498367919333552),(1544,16309305557),(1545,999917877821104281),(1546,133605830860978),(1547,133605830877365),(1548,54408008319310178454085665),(1549,3579082729848245288992),(1550,194068164870176),(1551,1094495119531548811),(1552,8670960626972128403595),(1553,8117382631936224346265),(1554,106115422830746),(1555,8929066404873044705419),(1556,1085496717712441545),(1557,29319845686869884500394006),(1558,34156139369260888915304480),(1559,133605830910133),(1561,133605830877331),(1562,106114483216529),(1563,999917878022430855),(1564,999886538786586759),(1565,134156593627341),(1566,8929061901822569136274),(1567,12214992912),(1568,136904500256972),(1569,71636529450430093679771784),(1570,1089990971155439762),(1571,129207381745837),(1572,53198639728292136364368008),(1573,1949915),(1575,842273747780214938),(1576,129207381631133),(1577,986391685037899935),(1578,71032730835103358228185226),(1579,55314223010125689078906904),(1581,702640713217089569),(1582,134156593365165),(1583,75264598474123358255087816),(1584,932332544577454225),(1585,134156190711981),(1586,62871558931738411075223692),(1587,1103511116020621519),(1588,999917878424813703),(1589,68916963058801972490772634),(1590,1089990971088298185),(1591,74960485176575464903475342),(1592,121510666248348),(1593,123616834470152191827386402),(1595,106115422896298),(1596,16644177936),(1597,70730351792736862400528523),(1598,1067478470241165512),(1599,1949903),(1600,67103500542405931772928134),(1601,6715331001493094449206),(1602,1360181098931675150),(1603,819690869933482013),(1604,1491059),(1605,601709891897159250223108923542),(1606,74960116147105199498666038),(1607,1058448728716075162),(1608,8781677113610308010119),(1609,819684821210210321),(1610,1058448728715903115),(1611,4464548965583463874585),(1612,1445681871819456526),(1613,986376289995858059),(1614,117269494144196338226946082),(1615,851739018086828855079337123847),(1616,122407096840658888262115334),(1617,122105197422654854925770786),(1618,851283146058317978),(1619,102816485294234),(1620,819754099772031030),(1621,120409073991837),(1622,74960485190077466081837190),(1623,133605831155925),(1624,129757137559709),(1625,102815746990234),(1626,8781442908838773792903),(1627,71939277553795349765021835),(1628,132507124932816),(1629,71939720181062681064751242),(1630,134155184021661),(1631,4827792908710909820252891741536394),(1632,29319845736440270149992480),(1633,6899902026121131114550),(1634,103915124400186),(1635,819741997224173593),(1636,1094478076094660755),(1637,8191340770307414843526),(1638,8892402629995650326701),(1639,1855602349998571552),(1640,544755278406032920444406988938),(1641,4827763193918320661489088323436598),(1642,106114416058422),(1643,10551947455322220896270),(1644,711654512695975969),(1645,936862535503716487),(1646,1071971074416189575),(1647,8412715217139449528474),(1648,999917877820973194),(1649,8191340760412078735519),(1650,1116978473857425467),(1651,1094500068474699926),(1652,71939277612351491441025163),(1653,716155363678830688),(1654,98416425255046),(1656,8966135548799832473746),(1657,999914579822821519),(1658,999914579822821510),(1659,8855121781696299016225),(1660,133605831172274),(1661,133605831172277),(1662,8966135553747634798738),(1663,8781438389294415822982),(1664,977386683061469328),(1665,11806208973588706598929),(1666,117111881121927),(1667,7711671320714378879023),(1668,102815075917971),(1669,87421308977176),(1670,8191178615430451437703),(1671,1914088672081821738),(1672,73146875099734884410867846),(1674,1098998170074448028),(1675,604188189753717385469403299995),(1676,932333094467477639),(1677,1076475771407745158),(1678,128108004450454),(1679,9187564045974489399472),(1680,73146875099734884410867855),(1682,999919527356768410),(1683,120410080534685),(1684,134156727959730),(1685,100062000963623),(1686,74962256181087482048880721),(1687,1071985919098724522),(1688,927828394320977935),(1689,1080943082251624495),(1690,34155733468823776722681870),(1691,62871706577752443885592712),(1692,999886538719502471),(1694,12322934001327489499150),(1695,7600923336362504347663),(1696,1089970077414260850),(1697,8412584591307564245127),(1698,837768498281513018),(1699,56221802908628590687101063),(1700,1562793056464879630),(1701,71939498793112749145948328),(1702,10201489432),(1703,846779545692659851),(1705,8781496958631842013357),(1706,133055739748507),(1707,810742502202261534),(1708,125906967773336),(1709,1116978479696125980),(1710,864790096045736000),(1711,8892118868581959295122),(1712,7084337941660231131200),(1713,1085464278964977830),(1714,8191331737267623608462),(1715,945856537733308558),(1716,7084391984856363483200),(1717,102816283992218),(1718,102816485359786),(1719,1071985366658310313),(1720,132506923630768),(1722,8377239354492949303023205873852442),(1723,71937949244090909535092874),(1724,15369715868),(1725,3772961517585127315472600024596618),(1726,8781492448434943377550),(1727,12550840490),(1728,96218677321870),(1729,1080977169931051089),(1730,716157561896435770),(1731,6899906536318096859289),(1732,1099011915781652655),(1733,12483715223),(1735,9187573047676521562262),(1736,999917878626623689),(1738,97023233508805795637493792),(1740,100617260753031),(1741,12322906976431257542726),(1742,12322906976431257542670),(1743,999887088878067859),(1744,8966117532199883530374),(1745,954879131560116373),(1746,4908892825985181278941840764264594),(1747,999895335215251591),(1748,96217939001479),(1749,1099008064873668765),(1750,71032730812578761746538634),(1751,950362337122140307),(1752,824246152782291087),(1753,109412078534791),(1754,129757070459037),(1755,10552181674940316254239),(1756,16175194339),(1757,136905507045564),(1758,1094495116310208651),(1759,1099010266178748588),(1760,8781708649256550097071),(1761,67103352927907749632868498),(1762,6494042137350181625991),(1763,788223404620783751),(1764,102816283992234),(1765,86871620321313),(1766,8670969634721742692491),(1767,9187582050477058711698),(1768,1067475718978773158),(1769,12987016787981905813536),(1770,864778000075071521),(1771,65289410570967669760229521),(1772,65289410719586457463455889),(1773,3579082725450198777888),(1774,10604142622),(1775,7490215850328657715346),(1776,136905036882101),(1777,599230082440865975189643051208),(1779,4219216619733198953004432920502408),(1781,12215107614),(1782,2842927),(1783,1058466322915647630),(1784,999914579822764167),(1786,5829855740962542395422),(1787,824246703410528401),(1788,6752310067928769839134),(1789,1049460773465243854),(1790,15772401839),(1791,66497856829283426775498896),(1792,1121502421631352862),(1793,122060287369351),(1794,842273746303697030),(1795,6936818041062713122950),(1796,995415926386376732),(1798,1121529362753642697),(1800,73146875099735434166681735),(1801,1094495116645810315),(1804,1634859997224173600),(1805,589328374592826512667405811880),(1806,8781708650906891436236),(1807,581899224122280501407271682186),(1808,1071985919300157646),(1809,999912377041338451),(1810,132507124932784),(1811,702640711069343775),(1812,8191178615430451536019),(1813,7084252339176946802713),(1814,8781442908837834277003),(1815,8191075032089131860107),(1816,8191178615430451511449),(1817,8892389113697733558444),(1818,927820695659610193),(1819,932341339932188702),(1820,8191291231260732743815),(1821,4827778040735130712100415426609286),(1822,12765561280206010277919),(1823,1116991675178483832),(1824,12765628834200420999194),(1825,13355924648408021327914),(1826,16644915306),(1827,8043492070650799120522),(1828,824246153117777944),(1830,1117025764669620397),(1831,130304678707373),(1832,56826413428426639160983694),(1833,124806650757288),(1834,8412557571359201657000),(1835,132506923376816),(1836,8412526040113757872262),(1837,986403781008244890),(1838,1012654900665982928595003260938),(1839,27808651527885493341773846),(1840,8191345281055143190685),(1841,8670969634171383144587),(1842,1085463728873414798),(1843,68915671624569631903293594),(1844,1090000867967975594),(1845,18777373889419200718953653516160606242),(1846,9150675047680855924891),(1848,136904432869548),(1849,133605361016971),(1850,133606300934298),(1851,810742502202212376),(1852,2292167328366708793777896890294289),(1853,846779546028318867),(1854,1026919682631098536),(1855,14966014030),(1856,927840490828922958),(1857,13825917006),(1858,8892402625596261531821),(1860,86446239585456102966550542),(1862,12483190842),(1864,9150512881256066572303),(1865,15704416362),(1866,16712081601),(1868,80273610948663),(1869,16711688364),(1870,1982519),(1871,1099011914909302966),(1872,134156257861819),(1873,1982646),(1874,36574175444396339576037408),(1875,8191286701271417012363),(1876,98967590600800),(1877,7084198295981418356761),(1879,711654509138894875),(1880,8966176071850697089197),(1882,225322920576877649162462814222),(1883,9003105606937009897652),(1884,8965959893569615552647),(1885,98967590600806),(1886,225322920576877649162462814225),(1887,12953419929),(1888,133605361328329),(1889,864791194214604833),(1890,869298093987979409),(1891,8966176069101918019757),(1892,8191075032088930541703),(1893,11806425149670160719904),(1894,1441187618913247257),(1895,292759816382890001),(1896,16711983320),(1897,91282533276818569756532750),(1898,1080969475564880044),(1899,36224383817068255530060829392864927776),(1900,869298093920878737),(1901,71938023085115898131243178),(1902,1085496716705767594),(1903,932341341542989959),(1905,1076485117055426698),(1906,8965959893570152480902),(1908,1121528812259319953),(1909,264946673646399610962649014289),(1911,999901932352168093),(1914,8670996655769147531464),(1915,67102135213101559642742929),(1916,999886538987937931),(1917,601694174053664785226502627466),(1918,117570471193471488694116358),(1919,1004403333962997902),(1920,16175055023),(1923,12885426231),(1924,264946977058585738679398146062),(1926,11584825526706189361181),(1927,29319845682366284873023505),(1928,136905506914492),(1929,14765490357),(1930,9187582063122516156623),(1931,1360184397399375886),(1932,1099003668102447292),(1933,122406174417886809864421391),(1934,950361788171845811),(1935,132506923434160),(1936,1292559484488859662),(1937,297135835857880420980431011864),(1938,1071985917487882413),(1939,3579078221848289452046),(1940,842273747310370950),(1941,1933493),(1942,132505916629165),(1943,97023233508805793489879057),(1944,1121528264315543731),(1946,9187559541273404022956),(1947,56823682922941378252374048),(1948,8855364983771751915550),(1950,1085498367919128745),(1951,86441553765684210439553055),(1952,68915671624574580175495336),(1953,12886392896),(1954,130304678666394),(1955,65587804796810836253736992),(1956,66497856824778177679360139),(1957,160950340765492773027376709649),(1958,65889888668765151050661916),(1959,9187564047073396727953),(1961,8781438404139701903502),(1962,8781492448434943303822),(1963,10551893420373096783894),(1964,8781474434036165386382),(1967,8929174493463661822102),(1968,8191111057037390323846),(1969,133053792706624),(1971,8892357580804700209309),(1972,103916399558752),(1973,8892357563211104788625),(1974,708167595791243854139286085654),(1975,1117012018358452376),(1976,15839223989),(1977,15369650290),(1979,124806851911818),(1980,23878683284360327426474001),(1981,16644571200),(1982,8892402614602017669289),(1983,8043483056850581823504),(1985,80273610948723),(1988,1589832795231215648),(1989,34155733486838174628306976),(1990,7969939309027395002515),(1992,1067478468093370536),(1993,104576031436796394391986205),(1994,8966067981611013931187),(1995,871584749913088804313258229838),(1996,1026919682966642856),(1997,8929151952371149709393),(1998,68915893003518413156712602),(1999,10551803340134145040398),(2000,32342344752912628957028366),(2001,648580475593957425),(2002,16040960227),(2003,1053939631262097546),(2004,95662813470735),(2005,124807523311784),(2006,1116991675178483767),(2007,68916963058801972490772619),(2008,589330793994077818007768629386),(2009,7600896314764337471503),(2010,6936818045460759527558),(2012,73147797509002763210965142),(2013,564568062428469947000065081500),(2014,16174817462),(2016,8855301930079440609313),(2017,864774697848676383),(2018,711652310518341665),(2019,73148203413933578486399126),(2021,12215058456),(2022,16107069552),(2023,9150454355904878149752),(2024,16242311280),(2025,601707774764319385980985639051),(2026,68915524037108442636550294),(2027,7637861884154690543758),(2028,564567761377728251353376104587),(2029,549703412781848784836318380171),(2032,8412701702492075384986),(2033,8191178615430451536017),(2034,6899798441129537486876),(2035,1292595219824762912),(2041,16175054894),(2046,8412715208892507955335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15820bec0011355 0x2b820e1c4591a92 0x17c15e81a51b0e 0x2d143548c09133e) (w 0x1aec7808db91866 0x23ac7c48f9683d3 0x17c4cf42859176 0x1aa40a083d59812)) (q (w 0x16d431e8b451b32 0x5f40f486bb06a2 0x48467a41e980ce 0x7a4003895509fe) (w 0xf540d2412180ce 0x30cc5a286a91812 0x5f409085a30b6a 0x1fc7fe412180ce))) (q (q (w 0x366420f82bd15c2 0xd9c4cf8a1707aa 0x186c090859707ca 0x486033817d06a2) (w 0x6960f1894b1d95 0x7a645d882d11d6 0x22c0148d650ab5 0x126609d8af71dca)) (q (w 0xc2c04a83c513b5 0x22fc483883107aa 0x45409e80c90282 0x25542ad82850116) (w 0x3b920a0c4990562 0x4bc1c1838d0012 0x17fc24c87210282 0x15f463885990836)))) (q (q (q (w 0x4845ca85570c36 0x20ea0a0c06702fa 0x2b244e38837048a 0x14fc06689b91a62) (w 0x22c76a80230052 0x4f414e82b115ee 0x5940c381bf038e 0x37f46048367133e)) (q (w 0x155c5ca814107ca 0x8e033812102fa 0x3ddc57b827d1dc9 0x18347b882b91f76) (w 0x166424b848b0bfe 0x155c30d8d79109a 0x22e2d186b900ce 0x322c13e884f074d))) (q (q (w 0xd9c4cf813d15ee 0x22c2cb83e51c3a 0x4840be80230d72 0x8e4033402380ce) (w 0x16d461941218046 0x71e1a8881f0283 0x168c0e381cf0689 0x5f41a880230242)) (q (w 0x2e54343412180ce 0xd4463b82b50d76 0xe0409e85ee838f 0xad40e3808b06ce) (w 0xf6c63b81211d62 0x19c011817d06a2 0xf143b385608047 0x18143358d1509da))))) (q (q (q (q (w 0x2014638821d0b6a 0x116445186770afa 0x22ac45388a91162 0x290a045c0010046) (w 0x1a8c68e85b506f6 0x22c2cb8bfb1882 0x22b4011867700ce 0x3e44329408b8002)) (q (w 0x22cc1928e65070a 0x3d642d68dd3098a 0xac44f980830eea 0x22b43b78b291f42) (w 0x116441381ff0f82 0x20c0e14121914e 0x14e406884cb09da 0x36ec16d82d51166))) (q (q (w 0x178c220844f088e 0x1a8c66282b71792 0x2fec6208b0d070a 0x1f0409088050b2e) (w 0x22ac413821103fe 0x116404586b90b46 0x19dc033857d1162 0x229c45488ad0046)) (q (w 0x3d1a045c0011146 0x2e544598ae90616 0x8743028d15078a 0x15f440288ab18e2) (w 0xac400088a30cee 0x486011808b1bfa 0x2fec58683851a89 0x5f6456867712d2)))) (q (q (q (w 0x27142ac8f7706b1 0x8c03383251e3e 0x70e30e86b9109a 0x3c9c26282471ce1) (w 0x22b40e182b11f66 0x1ae442688051152 0x19c011817d1156 0x70e00085a3104e)) (q (w 0x345453d897d07e9 0x2ba428c88710a4a 0x5b478787c10386 0x22ac63888270bba) (w 0x201409086b90b46 0x229c451808b02fa 0x42be88ad1152 0x6011867700ce))) (q (q (w 0x5bc2da85571ce1 0x22c1c580008117 0x1fba000c0670046 0x18146f140239c4e) (w 0x24c2033c00116ea 0x2282045c68d0d22 0x22e045889f0d12 0x4861bf833b1525)) (q (w 0x317a0bec2fd0561 0x3c9432941c38e22 0x19e458741c78c42 0x144c573866e848b) (w 0x3c2440242478cf2 0xa1645488a71162 0x23f215bc08903cd 0x9c5b443459896)))))) (q (q (q (q (q (w 0xd162c1834486b3 0x129a1b3c2a705b9 0x151c3a34441979a 0x1ce4766444f8a86) (w 0x116415089ec8933 0x2a5402789c68a3f 0x14ec0b386c90842 0x297c08a8119022e)) (q (w 0x252c0f2404f812a 0x79a299c16b1a06 0x252452484418882 0x2c9c6218d408b2b) (w 0x227c29d83850722 0xe2c6f345999d3a 0x4f409a829b0e86 0x31042cc813b025e))) (q (q (w 0x194c74e889f1232 0x35022ccc6550bca 0x166431585b1870a 0x17943298e9d113e) (w 0xc2c46545998caa 0x242474e889f0502 0xbe41c78f408b73 0x4f413f8d99187a)) (q (w 0xdf47b045bb800e 0xaa403782f901a2 0x16ec1c283911a82 0x16ee48c8e9d113e) (w 0x177606880770479 0x1e6c2d684850c8d 0x227a2f7c4d10eea 0x31a22ffce9d0722)))) (q (q (q (w 0x158a302c5a1027a 0x63c47e881b0b06 0xe3c15681650342 0x242416f8aeb0e86) (w 0x27cc74e889f0c0a 0x168429b84ed1232 0x186e41e809511da 0x168416f85371656)) (q (w 0x20f404a88ed0c0a 0x23f2310ce9d113e 0x1f5448c89571fb2 0x25447685a1010e) (w 0x84408a81e302ca 0x3a7444f82811196 0x173c2fc462b9212 0xb8c49486151246))) (q (q (w 0x3b2a343c29d0572 0x232c3d18739169a 0x242474e889f0502 0x18544a889288deb) (w 0x134434386f50c8e 0x3f5a30ac5a11212 0x11b45d08c6b0a62 0x59c0ba881b11fa)) (q (w 0x185450987470d7a 0x1d0c0b2862b116a 0x188408a813503c6 0x24644a4896f0f66) (w 0x84443388db122e 0x20c48482811196 0x21c3ea808d0122 0x25447686050b42))))) (q (q (q (q (w 0x185674e889f107a 0x227c140893d1195 0x29e2310c9091d3a 0x284c39a828909a2) (w 0x12c35e83ff0f0e 0x79417281170232 0x25bc30a81e705ce 0x17fc3fb86211292)) (q (w 0x219c46d89170d2a 0xa0446582110a7e 0x242441e8e9d113e 0x11ec2d645ff873e) (w 0x165223dc5810ac2 0x109c4768095098e 0x11ec47e84f5083e 0x1cbc39b89f313ca))) (q (q (w 0x84448c847907fe 0x3a7444f82811196 0x14dc276853b1212 0x188604a84a688f7) (w 0x278c319857d19d1 0x1d0c48c853709ea 0x227c47e8a570c0a 0xda43c0462b9d3a)) (q (w 0x18ac3ea85ad010e 0x23f452b8743170e 0x242414088cb0422 0x17fc49683910fee) (w 0x14fc302839f107a 0x1e021b4ce9d113e 0x8444f4462b92ca 0x1a7453446879212)))) (q (q (q (w 0x18a41f986b70a2a 0x160c40d83851a82 0x109c1b486870afa 0x188447686050c66) (w 0x242414088cb1492 0x108429b889f071e 0x20f42ff892d0a76 0xda61cf8e9d0a7e)) (q (w 0x195c319832b1f35 0x131434e86290c9e 0x14245078b7c8d0f 0x206c02784d70182) (w 0x236c48c86291b56 0xffc397894910ce 0xa04465883d0422 0x178c4848e9d113e))) (q (q (w 0x3504343892d0d46 0xffc3978369070a 0x11ec38287470eb6 0x20f414088cb0422) (w 0x1fdc29f838f1212 0x17fc496839f0722 0x245c46d8e9d113e 0x18cc2708598809f)) (q (w 0x20c04a832b11da 0x3b3c52f8d410faa 0xa044658211070a 0x4544848e9d113e) (w 0xe3c41e804f0183 0x227c2ff892d073e 0xa74733404f9d3a 0xb9440d88b502ca))))))) (q (q (q (q (q (q (w 0x25bc66b89b503ca 0x232c10889191292 0x242474e889f0502 0x131c2c085ac86d3) (w 0x2541b489ba88f7 0x16842cd88ed11fa 0x8441cf838f009e 0x3a7444f82811196)) (q (w 0x1af2027c83d1212 0x10445098765193e 0x23b447e847b02f2 0x37c78085a10b36) (w 0x25244f281e703ca 0x8441ff872f0e6e 0x242443388db122e 0x1a5402782b1107a))) (q (q (w 0xda474a88ca86d3 0x10462cd88fc86d3 0x3121b4c369073d 0x1dc1b340c589aa) (w 0x59c45a881b07c2 0x121450987471dfa 0x245c2d686470c26 0xc5c484886711b6)) (q (w 0x3bf47aa88b482cf 0x23b4509863b0152 0x1f540b384cb09a2 0x1b744f281e5018a) (w 0x4640a2894914ee 0x1fdc39787350e6e 0xe441ff8a5f1a82 0x219c46d8917070a)))) (q (q (q (w 0x24241088e9d113e 0xda41cf892d107a 0x2902062c04f0562 0xe2c46541458b42) (w 0x59e1cf8e9d113e 0xd9e7c685a10a6d 0x3121b4c1350e85 0x20f40b383130112)) (q (w 0x14265298d3c818b 0x26ca1b4c13d06d1 0x23f441e84cb14aa 0x166c2d1842111da) (w 0x14dc29c80830b42 0x246468d8c411aee 0x1fdc111838f1a82 0x22d40b389090722))) (q (q (w 0x1c1bd83791ebe 0x3a7444f838506b6 0x303435083668bff 0x18d418c86290ca2) (w 0x23f42cf88528d6f 0xebc0b58171107a 0x2974600872f0e3e 0x24b42ff807d1036)) (q (w 0x3d7c07a80eb0d6e 0xcec1bd837906b6 0x35040b383f71212 0xe443fb838f070a) (w 0x1f645a8e9d113e 0x3a7444f836906fd 0x18d418c8e848bff 0x17b668e85ec8d6f))))) (q (q (q (q (w 0x114c22c86091251 0x20f42be84cb16f6 0x168c35988ed11fa 0x242435d85a10b36) (w 0x24b42db88b502ce 0xe3c1c28d410d6e 0x1b7648c8e9d113e 0x1bd622c85091365)) (q (w 0x168c47688fd107a 0x20c35d85a10b36 0x3e4431282fd1252 0xe443fb82230dba) (w 0x24b445a81671212 0xe3c1c28d410d6e 0x1b7648c8e9d113e 0xc5c1ff8f2f0fa9))) (q (q (w 0x1fdc11186dd0606 0x24b40b389090722 0xe3c1c28d410d6e 0x1b7648c8e9d113e) (w 0x15f435982db03b5 0x116441e881b16f6 0x132c47e871b15aa 0x332c07b80ed1252)) (q (w 0x346c31c82f711da 0x24b436e86b90c76 0x9fc1be824d0d6e 0x350448c807d0bfe) (w 0x1fdc111838f070a 0x242474e889f0722 0x23f203ec8b502ce 0x23b4665892d15aa)))) (q (q (q (w 0x3a7444f863b0ebe 0x37f449486bb1212 0x35041f9881b0446 0xe443fb838f070a) (w 0x59c4848e9d113e 0x3abc1a0892881db 0x31541a288ed11fa 0x1ae42d0859b0b46)) (q (w 0xde412685b701da 0xb2c45a827f06fa 0xe146a083f31036 0x300439789f3071e) (w 0xe443fb807d078a 0x59c4848e9d113e 0x3d7c0038d1a81db 0x17fc17d837b06b6))) (q (q (w 0x1f416882cb01da 0x227c1c783851a82 0x2843ea407d9d3a 0x3cdc18183131ca2) (w 0x24b476f88ed0996 0x39ec1bc8d5f0e86 0xa9c1f183bd0782 0xe3c1c28d4100fa)) (q (w 0x227c1c887f70446 0x1f60b389091d3a 0xdec35c863b0661 0xab41de870b0342) (w 0x2c002891907c6 0xe3c1c28d410552 0x139a076ce9d113e 0x18b42dd82f7937e)))))) (q (q (q (q (q (w 0xb743ea86b906fa 0xc0c1898bcf05f2 0x357c49684cb1e6e 0x1fdc111805900a6) (w 0x2c0b389090722 0xe146a0807d0552 0x23b474e889f071e 0x124c1be82f6868b)) (q (w 0x1bc2dd82f905ba 0xc0c18987d50136 0x18d449684cb1e6e 0xe443fb82230d72) (w 0x1f415481671212 0x227c1c783851a82 0x206a17bc8ed1d3a 0x3e6c1208f270a42))) (q (q (w 0x2424041809b00a2 0xe441c2816707ee 0x20f40058e9d113e 0x24b47cd8d9486b7) (w 0xc0c18c831707fe 0x88c1c783851a82 0x3a7444f83910fee 0x10422ddc1671212)) (q (w 0x1aec17e80ab06b6 0xe3c1c28d410552 0x16ec17b8e9d113e 0xbde0a2807d068a) (w 0x20c0558f9f1079 0x31406687d4868b 0x16142a38c81047a 0x132c6e985af0afa)))) (q (q (q (w 0x3a7444f88ed0662 0x24243fb822307ee 0x3d8431d881b02ce 0x1ae431a837d125a) (w 0x27941a28ab705f2 0x206c39787371292 0xb441f982d71802 0x3b445a82f7078a)) (q (w 0x1f4002800b0552 0x88c1c783851a82 0x3a7444f83910fee 0x1b2203ec1671212) (w 0x166c66540c5822e 0xaa60c98e6681db 0x4bc41e8dd514bd 0x3a7444f81150276))) (q (q (w 0xbde0b383f71212 0x79a03ec07d073d 0xe7a1a2c0871e42 0x3a7444f8d41070a) (w 0xda21adc2910592 0x104674e889f00b6 0x3e422c2c4a711d9 0x3a7444f8919070a)) (q (w 0x131427085848b77 0x17441c785bb0ca6 0x1f544968923073e 0x1d5417283090b72) (w 0x79c4d286fd0e2a 0x22140b38e9d113e 0xd6c14e811500fa 0x18542ec864886b7))))) (q (q (q (q (w 0x16e44f287750f42 0x13a2c2c07d110a 0x16162c285af0a8e 0x24b420f85b90a0a) (w 0x131427084db0a56 0x1fdc3b189430986 0xda409785a100c6 0x227c48c8923073e)) (q (w 0x21c3ea89091d3a 0x1f4442809511da 0x20f4208835b107a 0xd6e74e889f0276) (w 0x88c41e81270fed 0x242474e889f0422 0x4bc44f441182ce 0x38c06845bb9d3a))) (q (q (w 0x18842fc84c50c26 0x248c49485d10b9e 0x16e43ea892d0c62 0x1d5417283030612) (w 0x1be437e878f0e2a 0x59c04a8f57134a 0xa7408a807d110a 0xda402a805b027a)) (q (w 0x227c208835b0b76 0x26240b340e39d3a 0x23b4319892d0b72 0x2214208835b01c6) (w 0x2fec65845d180fa 0x5b40bd881b116a 0x184c7ec88fd1c1a 0x8f22ffc6b91232)))) (q (q (q (w 0x12ec359844317f6 0x19241fe84c5078a 0x25247068a770e5e 0x17fc0f18fd90dfa) (w 0x173c2e6878d0c26 0xd143ea85d105c6 0xe7c494892d0b72 0x23b431b86331246)) (q (w 0x15402f806301c6 0x24640ef836900b6 0x59c1fb8e9d113e 0xa7408a807d110a) (w 0x16ec208835b0d72 0xd6e09d883c81c7 0x38e74e889f01c6 0xd6e74e835b113d))) (q (q (w 0x248c1cf8c410b09 0x24b420f85b90a0a 0x131427084df09b6 0x77c20889091232) (w 0x3a7444f812f0fee 0x1f4442809511da 0x150c027450586b6 0x1f444289090a8e)) (q (w 0x161631585ae809f 0x59a2ddc3c11169 0x17fe20885d192ca 0xa7c30b85c90bf1) (w 0x143c06e873c853f 0x26843f581468b93 0x219c46d89170b92 0xda4022811502ce)))))))) (q (q (q (q (q (q (q (w 0x17fc3c085ab0122 0x1f444285b9009e 0x3a7444f812f0fee 0x1044484835b03be) (w 0x17244b381e28b93 0x13c2c284d309a2 0x4540b389090b72 0x4bc3fb81df0822)) (q (w 0x1f44428e9d113e 0xc0c06044d186b6 0x3ba470680411bce 0xe7c268892d170e) (w 0xda40ef816707ee 0x3a7444f812f027a 0x25447685a10106 0x14141ad807d110a))) (q (q (w 0x51c1b08ca28183 0x1fdc287814689a3 0x1ba474e889f025e 0x25243ba85ab0df6) (w 0xd6c08a80c103ce 0xfea282c4111212 0x219c48b82f709a2 0x1fdc03e888502ce)) (q (w 0x1ba474e889f025e 0x79c4a4872f0df6 0xd6c20881150182 0x1cec21b814885ef) (w 0x16ac23f850505ee 0x242446d89170b5e 0x3a7444f812f0fee 0x25243ba86fb0dd2)))) (q (q (q (w 0x104408a80c103ce 0xa6c6f342f786b6 0x131c476809d097a 0x59c1fb8909098a) (w 0x166c5c388ec8537 0x160423e88fd094a 0xda4484829b0b5a 0x1dd437e8755027a)) (q (w 0x45406081e71292 0x16e449683030822 0x4bc3fb82f7009e 0xd6c0ef8e9d113e) (w 0xb7214dc07d110a 0xd746a0862900de 0xf1414d844f0d96 0xc14496838f07f6))) (q (q (w 0x13c18185b9060e 0x2524397839f05ee 0x4bc3fb80c103ce 0x219c46d891706d2) (w 0x59c4848e9d113e 0x104408a807d110a 0x3061ad81df01c6 0x3043ea8ecf02cd)) (q (w 0xd6c08a807d110a 0x38e1ff81668183 0x24242d785d10f01 0x1d0c04e85988537) (w 0xe7c2d08cdd1e52 0x1f5427086330606 0x59c03e88850612 0x31fa16ece9d113e))))) (q (q (q (q (w 0x10cc01b42f78c66 0x4741fd83610296 0xc36a8c9d0dce 0x37c00e804d0d7a) (w 0x3d5c31084a503ca 0xc1c17b88ed012a 0x1bac524829b0612 0x1e043ba87390e02)) (q (w 0x219c46d89170b5e 0x22140b389091d3a 0x38642fd401d80fa 0x1d1c22c84810afe) (w 0x132436486ed0f2e 0x1a1c4e6404d898e 0x13402282bd1c9a 0x24a414e82e90036))) (q (q (w 0xf3c45a8f1f0782 0x219c46d8917078e 0x74262863f1212 0x59c1828303012a) (w 0x3d5c06f871902ca 0xf1403e88850e02 0x1b1c0b48702809b 0x1c047ab80df1dfa)) (q (w 0xa741d585ba823b 0x327408e801b05d2 0xfec1e2804d1946 0x25443388db122e) (w 0x5940b38305060e 0x22143808f570e32 0x29ca026c8ed00fa 0x14ec29c86b90a2e)))) (q (q (q (w 0x9401580d0823b 0x1dc0ed811d085a 0x206c1c286a11a82 0x17941fd83c50366) (w 0x59c74e889f0bc6 0xc0c2be81650182 0x31041e08fc6823b 0x3e447ea877d05b2)) (q (w 0x227c1c2807d1232 0x1ae41c780c11d3a 0x4740b4c6550cae 0x5941818e9d113e) (w 0x1343c085ab073e 0x242400e8f9b098a 0x3a740b4889e809b 0x192c34e86ac823b))) (q (q (w 0x6ce31485b082d3 0x4742f281690ca6 0x27942d5857d073e 0x227c0b2804d0e6e) (w 0x747cd84c51d3a 0x227a026c3031212 0x6ce2f28e9d0366 0x15f40d981690ca5)) (q (w 0x5a618189090b56 0xe14314838f1a81 0x1dd41cf81690cae 0xc0c02681e51292) (w 0x2542628e9d113e 0x74476807d110a 0x161c2bf8180809b 0xc36486ef0e8e)))))) (q (q (q (q (q (w 0x37c00d804b0007 0x79417382e5136e 0x1cbc4a4896f1eae 0x245c30e892901c6) (w 0x254484886711b6 0x1b220b4c07d110a 0xb9406f801b0096 0x25bc7ab81e505ce)) (q (w 0x5a20c0c0951292 0x7447684c70992 0x59a0b4c04d1212 0x2aaa14dc57d15f6) (w 0x1bb44db89290b6e 0x6c14e804b0afe 0xb943a3858701be 0x6047ab81e505ce))) (q (q (w 0xa6c397894912de 0x219c46d891702d2 0x132403e8885012a 0x242400e88ed098e) (w 0x18ac2d5401b809a 0x59c484804d0036 0x1234359401b85ee 0x6e00d883c803b)) (q (w 0x3ee2025c6291999 0xe443fb804f05ba 0x168429d8537073e 0x30403e8e9d113e) (w 0x352026c01b0a7e 0x178c08e40df8bba 0x380c05f842d00b2 0xe446a08b2701be)))) (q (q (q (w 0x3041fb853b070a 0x3a7444f839f071e 0x221418487d50606 0x195206fc16700fa) (w 0x37c35c86530366 0x14fc1cf804d0606 0xe443fb40df8036 0x227c1cf80df009e)) (q (w 0x26ea06fc01b1d3a 0x13c3fb807f0b2a 0x221404a853f02ce 0x206a08ec83d00fa) (w 0x350447e8dab1e4e 0x1a045b5838517ba 0xe3c26289091232 0x1cc41cf8e9d113e))) (q (q (w 0xc243ea84e509c6 0x25406f84c5023a 0x6c29f804d11da 0x22140b38919107a) (w 0xab47da401b80fa 0xf8c3598d551b66 0x3ee41bf8e550c52 0xe3c29d85371382)) (q (w 0x1f448c839f0b46 0x13674e889f0182 0x6a06fc01b0a7e 0x2b43a1404d809a) (w 0x3a7444f8aeb1c0a 0x33d208ec0c100fa 0x29fa0b4c0071042 0x1f547cd81b396c2))))) (q (q (q (q (w 0x22140b389091b62 0x3a7444f801b00fa 0x6647ed40df81be 0x59c1fb8d110e86) (w 0x3a7444f80c100fa 0x3dac68f429b8b46 0x3694121837f0e62 0x37c0fd81f90896)) (q (w 0xfdc6f086bb0c66 0x3a7444f80c102ce 0x3104313854d0b46 0xe7c2aa829b1232) (w 0x30ea06fc01b009a 0x7ec5668d550d3e 0xa6c06f8d21187a 0x3a7444f80c100fa))) (q (q (w 0x31042aa801b0b46 0x37e0268919073e 0x278c14dc6a10c9d 0x189c06f81690c66) (w 0xe7c2d1854d1882 0x6c060807d1232 0x6e0268e9d113e 0x1360c3822903e9)) (q (w 0x3ee206fc57d1575 0xe443fb804f023a 0x14fc302853b0a6e 0x16e40608e9d113e) (w 0x1f4442801b125a 0xab216ec5a1073e 0x20f430d81e502ca 0x3ee4410811d0e86)))) (q (q (q (w 0x25241c785371232 0x181429d89a10e5e 0x227c060839f0b42 0x59c03e88851d3a) (w 0x289208ec01b125a 0x26b43de80870b9a 0x24b42dc80e2860b 0x38e03e88850036)) (q (w 0x1d1c01b81070295 0x1b04364825b0dae 0xde04680911e36 0x45c0a380dd03c5) (w 0x174c2f9864481bb 0x1d2c2ed82730846 0x134c06e86c1006e 0x29dc4f2829f0b5e))) (q (q (w 0x25bc3c287b30dd2 0x1ccc39a87371292 0x258c49480e30e5e 0xc14048808d0faa) (w 0x242443388db122e 0x221400d892d0b72 0x168424f892300fa 0x310423c87f705ba)) (q (w 0x20c1cf8919023a 0x25c422f8cda806f 0x8a440d858311fa 0x16ac58084c50faa) (w 0x242474e889f0b5e 0x41e16e801b125a 0x20f438d81f90c56 0x3a7444f8083006e))))))) (q (q (q (q (q (q (w 0x24b42dc80c102ce 0x168403e88850036 0xe7c48c811d1882 0x1c6c08381f8806f) (w 0x47462085a1014e 0x2c043ea839f1232 0x3042dc89650f02 0x227c0b3807d110a)) (q (w 0x6c49682dd1d3a 0x173432241079212 0x1cbc17383fd01be 0x79437e89490e2a) (w 0x6c49685b902ce 0x37e491807d110a 0x46408b82a30005 0x25bc0f382e5136e))) (q (q (w 0x37c071872f1292 0x236c48b89631252 0x11e43fb85a110ce 0xe7c48c811d1882) (w 0x16bc26985ab0f46 0x25943c08b010faa 0x1f444285b9006e 0x6c49682dd02ce)) (q (w 0xe083883d1212 0x22d447e817b01bd 0x208457580f50966 0x2740518aed0e86) (w 0x1f54083883d0006 0x1e8c2d58b010afa 0x227c01b89650f02 0x3040b389091d3a)))) (q (q (q (w 0x221400d892d0b72 0x227c1c882dd00fa 0x1862001c39f1d3a 0x2ddc2d785f50a86) (w 0x29dc4f282e31272 0x1734160896f1492 0x1cbc39a87370bb2 0x26847c58bdf1a82)) (q (w 0x14ec2108385071e 0x22142dc816711b6 0xc47684cb1246 0xe443fb892d1212) (w 0x1f4060801b073e 0x16ba01bce9d113e 0x13c2c240df8f02 0x132c44285b902ce))) (q (q (w 0x24b4484800311da 0x6c1cf83910fee 0x13e74e889f00fa 0x168c01b853f0b09) (w 0xc47684cb009e 0x242400d892d0b72 0xe03e888502ce 0xca40c18d390e85)) (q (w 0x206c3ea807f1692 0x874112883d0fee 0x30400182110446 0x227c484816700fa) (w 0x156406b40039d3a 0x66464a401b82c6 0x13e04e8376806f 0x75203ec00b1c59))))) (q (q (q (q (w 0x2932060c06d030a 0x8bc0fa40e38996 0x47624484f2820f 0x2c2a0a5c5490b55) (w 0x2bb20b3c445087e 0x3bc1e1425b8f56 0x32fc34d4273869e 0xa8e4bc88cc853f)) (q (w 0xacc6be828d0019 0xb063a884a4851b 0x15ba035c06b117d 0xb7626084bb0c6e) (w 0xb9609c81331095 0x6ee0bd816d0375 0xb5e16882d701ad 0x38ea182c48b08e5))) (q (q (w 0x20c2183c00d0012 0xca63e589051dd6 0xd6e2f282910979 0x2cec3b180af00c9) (w 0xcec1d9435d88da 0x37ec35143698542 0x12945298ba686ef 0x114c0b28a6a8757)) (q (w 0x19521e7c57119be 0x59454a43fd8bc6 0x15c466f841188a6 0x5ec58489b28847) (w 0x2bb407a81fa8867 0x4c40058007017a 0x112e3478eba886f 0x18a41ad86831a82)))) (q (q (q (w 0x18cc528864f0d46 0x290c3478d4086b7 0x32e472987ad1d76 0x11ce319835b0bca) (w 0x317223fc1990559 0x11cc02584818d3a 0x1da2025c63306b6 0xe1475144739da6)) (q (w 0x345225ec04b0967 0x12f4788824717f6 0xe5c1b583851e32 0x178c2f2804b0d06) (w 0x12e3198cb906b6 0x228c3ba8d751ec5 0x22fc1f181bb0b5a 0x357446288bd100e))) (q (q (w 0x6ee1e289b91052 0x22ac18d868f1211 0x3da44788903101e 0x1cbc39b89e50b5a) (w 0xf144dc81bb07f6 0x3b444f18bdd0d02 0x138426c84dd098a 0x1a9c35141bb8096)) (q (w 0x376c75442478c9a 0x13140dd83f31aba 0x13844dc8247078a 0x18a45e041bb8096) (w 0x2c62123c4dd04d6 0x1ebc6a2435b942e 0x16b43c0873906b6 0x91c6ae8ea91026)))))) (q (q (q (q (q (w 0x91e27089b9098a 0xd6e528864d1b75 0x285c26e8ac313c5 0x6ee02581bb048e) (w 0x17941c78a511d45 0xd6c25941bb8376 0x6ee02581bb06d6 0x1ab2123c5c71e29)) (q (w 0x6ec2be824716d6 0x169435d404b8096 0x2f02123c6330377 0x4dc61e435b8c3a) (w 0x91c02544b3800e 0x18242448b92897b 0x1ab42f18a0e89a3 0xc6c36144e38d46))) (q (q (w 0x19a18dc8a71016 0x1cbc18d84e31cfe 0xf141f1857d07f6 0x202c10a8c5d0d5a) (w 0x178c1c88dab0fd2 0x18a447388e50d46 0xc6e1c783851d02 0x22ec18d86770db1)) (q (w 0xc6e25e8e83097a 0x3d4a25ec2091299 0x11ac72d44e38556 0x14161ec83c089e7) (w 0x143e34f836f0745 0xa122b7c10903a9 0x2b5441c428587a6 0x209c418883b105e)))) (q (q (q (w 0xcd21e9c7fb105a 0x326219ac26504d2 0x161e18589a1012a 0x16b2141c28305f9) (w 0x132c2d7459589aa 0x16c62c185648b33 0x1ffa2dcc2691e69 0x9a43188db906e6)) (q (w 0x122c25c4373869a 0xeae04483aa8b77 0x172620282911f31 0x7d22d8c1710b61) (w 0xd8454b45d19906 0x51c1458015058e 0x79c0a483ff01ba 0x15c46ef8574802b))) (q (q (w 0x52635c80c881bb 0x3f42145c2030f5d 0x16e449f42c7933e 0xb1c15a82a71cfa) (w 0x103a15ac279122a 0x9e415a83df07c6 0xad457b8fd0856b 0x5600a83fa856b)) (q (w 0x24fc1c2838f081d 0xb1c1538dc8858f 0x241a15ac2b506f6 0x4f43a243618422) (w 0x3f0c45f45d3826a 0x176e27d8ea28bb3 0x1776131862914d9 0x386a2f2c30b05c5))))) (q (q (q (q (w 0xf5c76d45f38d72 0x17d635c8315054e 0x102420685f711ad 0x17fe34780028bf3) (w 0x2dda30ac3c718e5 0x319c3ce46178d9a 0x137626e89e3141e 0x21c26a8bad03c9)) (q (w 0x18ae2358aa88c37 0x1dc2160c2c10c8d 0x2184543462d8912 0x3b2a322c00b033e) (w 0x164c73046178c2e 0x19361198dd68c97 0x195623586371285 0x297a341c3e51b69))) (q (q (w 0x61c1e046878236 0x17408e469d87ca 0x1a860c581d2823b 0x12a2351c2b91a9d) (w 0x21c53346b7812a 0x1b1e2ac89e08d87 0x3702366cc2d1061 0x8242ec46d58c72)) (q (w 0x17666ea87ed1062 0x1b5e06882cd0579 0x140a36ec59f1549 0x1b3441d46e78a2a) (w 0x1cbc76588c48d9b 0x1bb67ab89490bfe 0x1ade7ab8a530d6d 0x1bbe6c18e35120d)))) (q (q (q (w 0x1be002806f0891 0x3a820f0c35103c1 0xef2224c5c70b8a 0x17d42f98e7d0802) (w 0x2eca2f9c3870702 0xe1c1c08ea90502 0x391c3ae8aea8503 0x15a435981cf103e)) (q (w 0x17240f582cf143e 0xef41c383811f3a 0x11242f9828107ae 0x19fc3e341cf83c2) (w 0x31fc00041e18d5e 0x2af40f5c6b91896 0x1abc35981e10503 0x1ae42008d4a83c3))) (q (q (w 0xf5c2cd8d7887af 0xfb41f783e9070e 0x2d6c73b41e183c2 0xc841c4840f1476) (w 0x1ae46a583030646 0xe1c30985c50702 0x444039432383c2 0x1f1c336886d0d4a)) (q (w 0x16d4134800b00fa 0xbf40f6823b0c4a 0x283435c8315059e 0x1cc2d080ba80e7) (w 0xc5416782fd03da 0x1f1a039ca0d0d72 0x26c2f585b51866 0xde413f82fd00e6))))))))) (q (q (q (q (q (q (q (q (w 0x374431282cf0712 0x1ae40f08323062a 0x7943f18b2e80e7 0x23bc0b58fa10996) (w 0x20c59980a9103a 0x30b42e580e280fb 0x5ec22c8bba8137 0x23ba054c09b0fc6)) (q (w 0x1f43eb80a90b42 0xbf404181ed107e 0xb3c49789251256 0x1ae430986290c4a) (w 0x7f418a81cf116e 0x1f60398389141a 0x1acc13482810d5d 0x3f3a03ec3ed00fa))) (q (q (w 0xe2c039807d070e 0x1b0a039c38b12ba 0x77c3e589351b96 0xac41c5828680fb) (w 0xca4478407380e6 0xa3c5488e7c8153 0x73e1c5823881c7 0x7866a582790dc5)) (q (w 0x73a0f6c23116c9 0x15b4000407380e6 0xf8c31486b31812 0x1aec6dc8633163a) (w 0x3a041c78640839f 0x18cc7808373039e 0x392439241cf8d76 0x143e189b90442)))) (q (q (q (w 0xbc57b423983fa 0x155c729402f8062 0xa475c423b9afe 0xa1e1f18e588503) (w 0xc8e13982cb12c1 0xb2c0718e531435 0xdac147835115f2 0x267c4b0824e86e7)) (q (w 0xc8c7718b1c8703 0x9ce005827301e6 0xd441bf83731811 0x12742d98ee48647) (w 0x9ce00382730646 0x1aec2da86070475 0x8ee1a8837f051e 0xdbc2e383e30011))) (q (q (w 0xd441bf828f0cda 0x1acc2cb875c86e7 0x1a7c1d389b11b0e 0x3e4431e860509f6) (w 0x241b9899f1d8e 0xa3c19186bb005e 0xdbc2e38b1d06fe 0xf521b9c3510cda)) (q (w 0xdcc1268e5907c6 0x1aec13981cf00e6 0xdbc2e3837f051e 0xdce1a8823b0cda) (w 0xbcc13f8287133d 0x19b42e3836f06e6 0xd441bf828f0476 0xa1e09d823b8d76))))) (q (q (q (q (w 0x16d4158895103d1 0x3d2c45f41e98b66 0x265456487cb1062 0x183c158863d0976) (w 0x171c35380c91fa6 0x2c74336816f0a62 0x16401a80fd03d2 0x454039818f00c2)) (q (w 0x1aec14381cf078a 0x4bc1dc816506a2 0x69415841e98476 0x21443ee863b0412) (w 0x7a442587450e7e 0x73c0398165025e 0x8ec08a86bb04e6 0x2aca0d2c287078a))) (q (q (w 0x7a654d838f0192 0x7a441483450f85 0x12ec4ca8ac91b96 0x39f41c681150a62) (w 0x2c74336886d0b8e 0xacc2da82b10c7a 0x93c02d806316ae 0x1cc0d28af9053a)) (q (w 0x8ec1f183c504e6 0x1aec1b58287039e 0x69611d813d06a2 0x6941ea813d0701) (w 0x117c25d41a58476 0x10543408f18839f 0x8ee05981fa83d3 0xa1e20a84f519bd)))) (q (q (q (w 0xdce20f8c41186d 0x34c06880390479 0xe1e31984508703 0x1c821c4c5c51f21) (w 0x8043e1438b8f4a 0x8e01188071052 0x3f92100c59d170d 0x166c4c643d78332)) (q (w 0xc6e74a831a8803 0x2842224c59f17a9 0x1c79444518c76 0x17ae31d8cb68ad3) (w 0x39222f9c1831ded 0x1c07645f598ae 0x181e2d28ea681db 0x338a060c2290181))) (q (q (w 0x10740f4460f8b3e 0x8ee2d2823a83d3 0x3ff2340c67518f5 0x18c40e346a58826) (w 0xd7631d835c838f 0x1a1a357c00b0f05 0x18d40a446878412 0x1b0e71286c68293)) (q (w 0xa1a037c26300dd 0x32e456d4287883a 0x1b1e50b8bc0883b 0xa7a371c20f1e1d) (w 0x3e41b3429f8c76 0x14ce101853286cf 0x3202315c6370c55 0x66428047038b36)))))) (q (q (q (q (q (w 0xfe20a803e8a03 0x186a146c1990519 0x283c1e7461b861a 0x1c2e34a8978879f) (w 0xd7220bc4170d49 0x166c143435d8b3a 0xcce34a8332850f 0xd9a352c63117a1)) (q (w 0x2c386436781e2 0xfe272803e8e1b 0xa320b4c13502d1 0x1a5400b428d8156) (w 0xc244a981e4802f 0xe4c0044733810e 0x123423b47358732 0x167c0c48a828e77))) (q (q (w 0xc0c22882b08e7b 0x1d0e1ff89a108a3 0x1d2e693805d03e5 0x1d461f183df1ca5) (w 0x79a3afc1a11779 0x1d4435845098a12 0x1d964ca8cdc8ec3 0x2d742a084571e99)) (q (w 0x16c701825e88af 0x31f425f45419762 0x198472147679286 0x435646618ace) (w 0x1dbe2e385c51232 0x13a21f4c3e910f5 0x3baa274c3db142e 0x38840064771840e)))) (q (q (q (w 0x144290477d9c3e 0x1df635c877c8f07 0x23e446f8ed71179 0x147e184851e8f0b) (w 0x10ca3c3cd8b0cdd 0x22f445188291a7e 0x4ec27b85368f1b 0x4f409a825e8f23)) (q (w 0x1cc5c2806a8f2f 0x1e863098ab88f37 0xa8422c85831719 0x20e43fd88271d5e) (w 0x1eae416882f1062 0xf141e587a10d65 0x1be4367878f0f36 0x1ac3d582851d12))) (q (q (w 0x7ac2cd85a10562 0x1e6e03985a30e42 0x203c4058d5b0b31 0xf141e58f111032) (w 0x1c840f585a1170a 0x1eda3d0c0730b46 0x22f445f88bb0b7e 0x1b3c3ba87a10f57)) (q (w 0xf4c1428e891292 0x1cc2d187210b42 0x52c41f42858b36 0x18a4034414b9062) (w 0x1dd40a580699712 0xea42d883d313e6 0x160c416883908b2 0x16c641788310ff6))))) (q (q (q (q (w 0x374c0a580691075 0x300441440699062 0xf140bf88271582 0x1fec2c186771e22) (w 0x2be20a5c7810e72 0x17ec0b28a15053a 0x1b342eb883682ff 0x17ee41d883f105a)) (q (w 0x1a3441480731049 0x1b3635983c51802 0x260c22c817f104d 0x17ec30e88390b62) (w 0x20fc2a486cd0c26 0x1ce44f987b30296 0x20b403487810eea 0x20bc41887fb0b06))) (q (q (w 0x16843ed8831036e 0x1a60f585a30b36 0x193a0a5cab10f59 0x187c2688653052a) (w 0x14e20bfc6a51a5e 0x75c01a42958056 0x14c0ee403583fa 0x1e6a268c1ad034e)) (q (w 0x1a603482b1012a 0x1aca29cc2351415 0x39022d8c3e31c9e 0x160c64b45fb82f6) (w 0x2384477880b0fd2 0xac4034806b11be 0x1cc2cd85a100fe 0x187e1898e7880d3)))) (q (q (q (w 0x193e74487cd03c9 0xd2366c98711fd 0x1e6a01ac1fd09a2 0xac41208d3103ba) (w 0xc6416982d10656 0x168c03981eb0b42 0xc6618c807f0222 0x10ca3d0c0590359)) (q (w 0x12743d047af88b2 0x4440758c068f6f 0x1ef603f8dca81d7 0x1f1e75b8677128d) (w 0x18a418c8b8914d9 0x30440f586b904c6 0xa6453643199866 0x1e12328c6b90ca2))) (q (q (w 0x1904722823f0f5e 0xfc6e58d311356 0x1eb427685250a5a 0x1a9c336866b083e) (w 0x1cc158807f078a 0xc640f086510c4e 0x304432c876f0d72 0xfe2d0859b0b46)) (q (w 0x1ae420f87311ef9 0x19ae03983a68a5b 0x16846988b6f0f35 0x1fc03981eb0b46) (w 0x189c01f866b0a5a 0x1fc15880eb0ca2 0x1dbc60886b903c2 0xc642cd85a10cb2))))))) (q (q (q (q (q (q (w 0x4bc1bf403f8f8e 0x14b65ec87ad0cd6 0x19643b7803f0522 0x1f1c18c85a10b36) (w 0x70c58687ac807f 0xc6401f8a430cee 0x1dbc60881eb0f8e 0xfe2d0859b0cb2)) (q (w 0x1c4c6ea817b11e1 0xc2c15080951536 0x26ac3208e45047e 0xc66039806b127e) (w 0x1ae418c8d6f0561 0x76c0b289c68ca3 0xc2c67282a1012a 0x26ac3208e45047e))) (q (q (w 0x1cc03583c5127e 0x3dec67289aa8d4f 0x78418e82411bfe 0x18bc24d86a70562) (w 0x19441e286b3006a 0x19643b781eb0d72 0x30cc01f859b0b42 0x3ac13185a300e6)) (q (w 0xd61c78c11071a 0x3c445c482d90f59 0x2f1c32741e19486 0xf4c17e80830f56) (w 0xb44165872100d2 0x168435c83c507e6 0x1a62d180730b36 0x34f46e984570b31)))) (q (q (q (w 0x23e446f88fb11fe 0x27944d98f9f11e2 0xf4e5c286cf0eae 0x115e0fe81d90e41) (w 0x231c45e86f51175 0x115c1e988c9117e 0x20c3db823f1356 0xc6415843d380e6)) (q (w 0x1ae41e982fd00fe 0x3ac0ed82848633 0x1a435982db1822 0x7ac0f0852d007e) (w 0x168432c876f006a 0x166c2d187b70106 0x76c0aa81d881d7 0x33943d5428583d6))) (q (q (w 0x26ac22b80eb050a 0x1cc04187b7047e 0xe2416d82d50632 0x78429680690d66) (w 0xfc32c876f006a 0x16842cd85a303d6 0xbf403f8ae081d7 0xe2403986b901d6)) (q (w 0xfc03486b305aa 0xd40f581e10a5a 0x16842cd86590ede 0xfe40688cc806b) (w 0x3bfa01ac0350f8d 0x1c046db40698106 0x16bc15887811dfe 0x1a2c265894f1d4a))))) (q (q (q (q (w 0x26ac320823f130e 0x25746ea893f1ef6 0x3bfc15840eb80e6 0x26e04d8083012a) (w 0xa1679f86f716ed 0x191c5f5847b1cd5 0x252453b872f0eea 0x26ca18cc4cb0dfa)) (q (w 0xa14158831900d2 0x107c217809b0a86 0x23fc466892f0ff2 0x22dc49288dd1236) (w 0x3ac435883f11de 0x1df41c6895d1baa 0x5fc5c986130c4a 0x1cc35c85a10b36))) (q (q (w 0xa5477f40698b46 0x366409e855b0cce 0x11a43be825d071a 0x1ab4304860b0596) (w 0x104c69786230d66 0x7ac4a38c3300d2 0x19643b780351822 0x1a635c85a10b36)) (q (w 0x15ac04dc38f03c1 0x1dbc0f5803500d2 0xd62d0859b0cb2 0x2e0c0f08525161d) (w 0x19643b781eb0cee 0x251c034c5a10b36 0x3ac1478af681d7 0x3aa142c0350a5e)))) (q (q (q (w 0x3ae1428035163a 0x32a2142c351128d 0x16c471f866b0d1a 0x3eea142c07f050a) (w 0xa563d68e7d0a0e 0xd4435982d50505 0xa542d883e3054e 0xd403480eb050a)) (q (w 0x168435c86590ede 0xd60f585a30b36 0xd40f586650ec1 0xd472981eb0b62) (w 0x2ccc50587bc80d3 0x18942da40eb83fa 0x394c0f583ed0d66 0xb645c44283806a))) (q (q (w 0x1a1c3f642859e22 0x17dc43e84a4852b 0x7ac14289468633 0x25721c4c0351ca6) (w 0x160c59e43d3850a 0x31447bd8453102a 0x1a2c2da82851282 0x7ac1e986b90a92)) (q (w 0x2dec2ee8d2c87db 0x1acc2c182d1167a 0x31443128453103a 0xfb446685b51282) (w 0x7ac1e982850d72 0x7ac14289ab0b42 0x7ac142859b0d9a 0x168c0f58285047e)))))) (q (q (q (q (q (w 0xf4e0f5828512b6 0x3ec0ac815505ad 0x271408e824d0176 0x36641bf82d1156e) (w 0x199433181a70d66 0x2df44a08c510c4a 0xf4c03f812f0b6a 0x394c03482830712)) (q (w 0x168c2cd85a10d72 0xbea034c03503d6 0x3d647bb837f1df6 0xc7401a86b904f2) (w 0x1ae465a40bb80d2 0x2e244a34155863a 0x7ac35c82fb0c02 0xc742a580350176))) (q (q (w 0x2ee034828f00d2 0x2fba0d3c23317dd 0x1534122428392da 0x9145868b78848b) (w 0x17040f586771712 0x251c122c069006a 0xe261488a2e85af 0x1f2c483861f1155)) (q (w 0x23c447088bf1206 0x253a1e9c9b91062 0x5ec73c8799048a 0xfb4122864087db) (w 0x39c21f6c3130b42 0xfb411f445784c6 0x26e42cd848718f2 0x3dec4d5893f0b46)))) (q (q (q (w 0xe341c483d308ae 0x1a42cd85a105ae 0x2ee2d180bb006a 0x1ae456986011e79) (w 0x1a405d8947063e 0x35c205dc245006a 0x1a414880690532 0xa5614a889280d3)) (q (w 0x281475285cd1249 0x132c185809517be 0x17642d08641127e 0x1fc4ae806b0b46) (w 0x2ec15882d700d2 0x168c122823f048a 0x20ec04a88ea80d3 0xd403485b48177))) (q (q (w 0xd416b85b480d3 0x32f201ac06900e6 0x13440eb40698cfe 0x4161b78104848b) (w 0x1aec01ac03503d6 0xb5e1148d0c8533 0xc7e27f835313ad 0x38a45158e2f1095)) (q (w 0x3eba1c4c5a5093e 0xa8c45f43d388da 0x66c0cb884a8547 0x7f411c838887db) (w 0x1f0c10d88071372 0x16d45c14239917e 0x22fc10c87ca8713 0x22ea10cc959101e))))) (q (q (q (q (w 0x307a22bc8c90996 0x94c338446988e2 0x14dc2ba8ced01de 0x100427d8b6d08e2) (w 0x8b40b144d1806a 0x2efc546422d8072 0x141e319842713c6 0xaf61ea82bd133d)) (q (w 0xf5618b831d1aad 0x58a292c1090d41 0x19dc587436d86da 0x20c04a817c8a5b) (w 0xfbc1d2417d8d72 0x14b443243a580e6 0x20ec10188188a5f 0x1c01a8da08407))) (q (q (w 0xf041a685c88a97 0x278c1fe45b1877e 0x266432445c9883e 0x30a21dc4390876) (w 0x1b7c4f285950362 0xdac43240c389aa 0x6c6788852d1da2 0x10462ba84110ae1)) (q (w 0xd427b854f0a6d 0x1fb410e87e48bbb 0x85440745f78fb2 0x15b40df8d14842b) (w 0x144c07c89cb0782 0xa1433b8b831486 0xe8453e84051d46 0xb3c13182691f4a)))) (q (q (q (w 0x222a0dfc2d905aa 0xabc07142d58d22 0x128417886af01c7 0xd64461805b049e) (w 0x7ec2ae865905aa 0x98c15642d58b46 0x1b6c014884b1186 0x2c3415142638e36)) (q (w 0xf0c3548e55141e 0x168c46184490a02 0xa8e38d805d0052 0x212c30382630662) (w 0x4ec19180290db6 0x2332131c71b0b46 0x11fc1c782f18d12 0x168c46183591096))) (q (q (w 0xe3412144499196 0x230c4ef83e31caa 0x36c42248c530752 0x1c6c1318b4106fe) (w 0x4ec19185a303ea 0x380c02e884a84c7 0xaa416c8d011cd2 0x230c72a82af0782)) (q (w 0x90c30986828893 0x232456488bf16b6 0xe3446687e515fa 0x168c0fa8449071e) (w 0xac41bf85f10646 0x2d046d887c31ac2 0xcc2224c71b0276 0x28ac24f844906b2)))))))) (q (q (q (q (q (w 0xc8c2d1871b1682 0x127c19844498276 0xb541e1834f1456 0xc8c46585a3117a) (w 0x1c6c22480290276 0x1a8c16c8e6888ff 0x1c6c02d805d0546 0x11fc224813b0646)) (q (w 0xd3c07183c28547 0x112401482a31096 0x76a071c71b1186 0x2b8408883730b22) (w 0x2f9c0af8d010a22 0xb346d8884b0a82 0x2ec41a78347076a 0xb5445e8a8910ba))) (q (q (w 0x232c071826300b6 0x4ec38d832303ea 0x339a071c5a31186 0xfb46de88c305ca) (w 0x98e2cf84fb17ce 0x4764ce811d1e3d 0x19a44d7809b1199 0x3c1c445825b0692)) (q (w 0x230c2d1800117ce 0x2cc0588263004e 0x36b43348c8e84b7 0x1e640b2817b1146) (w 0x28405a87c31176 0x22f412d8829000a 0x9c29d853f17ce 0x98e01588bf006a)))) (q (q (q (w 0x22f40b683e5100d 0xa8c7888f7a8547 0xa8e000825b1052 0x115c38a8f170239) (w 0x20c0f28b310dfa 0x14fc5f3825b1052 0x22fc01a80270a76 0xa0444582750002)) (q (w 0x98c158802b118a 0x188c359411d8546 0x1c842ec896d07ca 0x9c29d88c3023a) (w 0x412d802b006a 0x17642aa8f7a823b 0x114c4ce84568547 0x5ec151878d1662))) (q (q (w 0x20c000811d1146 0x14fc45e825b1052 0x2f9c27680270a76 0xac401588bf006a) (w 0x2a7c598411d84c6 0x2322151c17b0866 0x131426a89dd157e 0xb0c15242cd9186)) (q (w 0x1c3c38c82e905ce 0x16bc0bc8ca10f02 0x222c13a82cd1662 0x26e415188a30502) (w 0x47431b80a30f86 0x13b445f82630562 0xd429d8be70a7e 0x22e42f88083117a))))) (q (q (q (w 0x231401380131092 0x476015825b1052 0x96e2cd84fb17cd 0x26f4647411d823a) (w 0x212c076812a84c7 0x47456584f300ba 0x3bd2095c8c509f6 0x3bc5828cf302ce)) (q (w 0x230c09580591096 0x4ae27d859b023a 0x1a4c7bd831f1115 0x59e08e884b118a) (w 0x3d0a13ac0351bf9 0x186c0bd88a3034a 0xd409588bd1192 0x18743e182750562))) (q (q (w 0x183430988bf1372 0x47405c895f00ba 0x18dc24f882904ea 0x4ac04e81668257) (w 0x59e14281b08257 0x18c430e8be90d49 0x11c278874c84eb 0x128c1a085610032)) (w 0x116452489f31b3a 0x33 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605495619790),(1,1982578),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,29233222134314316329596799642261265991261227237386),(11,594278320992083023726576934944),(12,562165579976300144974562315531499812175906),(13,37887480728195765903539943364824760456),(14,120960038035644),(17,864778000343892001),(22,116009685147786),(23,1094484123408851079),(26,1990879),(27,1058448728715944075),(31,1116998271308333089),(33,616561242252766322019122921607),(36,136905507029170),(37,9187564034978701901982),(38,8191196629279070929041),(39,62871780292669494613074056),(51,8191349784105954427080),(52,133605428207773),(53,1004408282301333551),(55,53199119357152700186869899),(57,1581239),(61,7564029863616033464461),(62,3529515648332832312029105006829590),(63,14966702233),(64,869297544030838929),(69,16644980918),(75,1058470171944280203),(77,75264598415575463587406004),(84,4746623636869502274452596613046304),(93,8855364983772758269967),(96,8117283551094550700171),(97,8701433523733667265032464413892622),(98,1012654900665982928595003195398),(100,9150666046528579223649),(110,549711876443407409131537268882),(111,1945608371244236832),(113,7084391998050771615808),(114,8965959893569145815174),(115,127242468005662085500534803),(116,8117414157133615882380),(117,8228117146720902815777),(118,120410349166739),(126,16309199026),(127,134156727894235),(129,133605361385607),(130,1802421),(131,8191223650876633850006),(133,64383048328715367900954771),(142,8966176071297988091968),(143,716156463526002742),(144,453136230334279176801782857754),(149,73450914443654052438990912),(160,133606367748243),(162,1695919),(164,9150661521487938240609),(165,1026941673333424296),(170,1004398935513636999),(174,235299850813472),(179,136905506914520),(180,999912379256258707),(183,1121529913046163639),(190,8228040583872667443215),(191,596759038692817022555247984820),(192,8377647825138995449960361045000223),(210,1094496767792570446),(211,7969700589106529181832),(212,7822338331537795268742),(216,1121529912643748012),(217,29319698112935437839630353),(219,711654513232846881),(220,1292568831142920221),(221,15973605535),(223,1076490615284670616),(225,9187573055922724569288),(227,1085496716772851885),(231,8080610766820489085070),(240,75264598415575463587381416),(244,136903896244412),(245,16309280989),(246,8191286719963450228881),(255,3579082724901046706193),(256,1085487920612253835),(257,8855148809891133005857),(265,87971601784974),(266,702614322790277145),(268,105563586428961),(278,65287861012938631364616327),(283,264946977058585738679398121486),(284,7637816838259187646497),(285,932332544376094855),(287,16644292638),(290,4462669911486872350414054800654482),(291,16174932127),(292,18943669410329915909079727572120764447),(293,29922832695026112912244742),(294,91819019944070),(295,94018043199622),(296,98416089710726),(297,124804368777350),(301,133605360787591),(302,92918531571846),(303,95117554827398),(304,99515601338502),(305,73450914353572713774268550),(311,194621209362531),(313,1094506113641406611),(314,8892389113700082729166),(315,73450877460084016599351430),(320,1094477526070321287),(321,68916298710278198766231688),(322,136905506914477),(323,14698586266),(324,1621361843598065703),(325,1441187618846138397),(326,71939498824640145560690827),(330,55011733035045336729772046),(332,1990894),(333,9187564047075276169424),(335,579423041812259350695612891274),(340,68916852234211894783967389),(342,8412557571358463312011),(344,1425454),(346,1080966727188471920),(347,10551893412126692392977),(349,837765199746654346),(350,73450877464594764998754476),(351,1053944578930204810),(352,34156139261164601313984526),(354,901329760518984575619112189995),(355,131953677664368),(363,8191178614880561406087),(366,67103537386355034053369998),(368,1059696320886729280101571313679),(370,864778549764112448),(373,584378731125893080478945517743),(374,1076463127426900143),(376,136352327688256),(379,1974479),(386,995415378242396298),(387,71939498793112199188775054),(396,32644945174223510810738702),(397,136905372663886),(401,1094477526070411414),(404,4746475079831776750219332352860192),(406,7121262966551994310710),(408,73148203422951770642595974),(409,8191178623125354913889),(410,1080969475833340078),(411,67101249760372774411485280),(416,12765628834750780792858),(418,14508844018487257410486289),(427,837769598330101906),(428,1089993170245247111),(429,8892389114798788903100),(430,8080610766818475344011),(431,9150584960292863656033),(432,1080925487582421023),(433,15643361425051380760596),(435,118760679039123),(436,11585361481450729627674),(438,7969808679346279465096),(441,75264044986223956881498247),(443,9187577549076723024078),(448,4219216619733198971018831429992583),(451,72846193346994698733568198),(452,136905507029202),(453,67103463608377689448333345),(463,2031858),(466,9150454354254805311640),(469,24181431311140196295327761),(470,87421711761561),(472,102815008792729),(484,8966144560946687983763),(487,37887501117083326240176906832131121166),(489,68916963058804721269842059),(490,6641625099887354978334),(491,842260551895662620),(500,133605428306101),(508,8412557569709195894923),(510,9187564047073396990128),(512,133605428519114),(513,932345738918355079),(519,1080962878159519856),(520,4503239691824393013672006343974926),(523,122059280818311),(526,9150670558927856992456),(529,310374409171451304110629795672867597443086),(530,1468229558448218118),(536,14631223386),(537,27506087995559712257204238),(538,12215091228),(539,67102983871424687523389584),(541,279801350429790208583092281358),(544,6775032976425481501498788997750798),(545,62871485144761566481203340),(549,98967590600819),(551,123314123386405014953541657),(552,932338592024764462),(555,8855365002463449587776),(557,57491443542417847953778846112267059206),(558,12175328519691929477130),(564,1094503916765421707),(569,91282533294900588231122958),(573,12986944727088460570656),(576,1121528814004306093),(577,842269348257308807),(579,16644784218),(588,1950094376806113305),(590,133605830647955),(601,8929061901822569209991),(605,936862535504150670),(606,2398346975798534291481),(616,1094503916833038552),(622,8892389114799460065487),(625,8781708621217057087630),(628,869297544500707496),(629,594283158134599380445175087246),(631,1589832797848731696),(633,1058466323049865370),(640,8080520683831348682891),(642,869297543829495962),(643,72846193346994698733559947),(644,279803768244540444497489870862),(646,73450582469827917707165878),(647,1103501218603778216),(655,2170443156859309945195031657848846),(656,465519862336850895076083253388),(657,122059884773465),(658,56826413324833400894414988),(662,136905506881705),(663,9187573048775630291116),(665,19647221500728248306376718),(668,869290946961055897),(677,133604488429715),(683,1094503914618151085),(684,125359158403281),(692,102816619544723),(693,1121529913650462902),(695,66496823744058005826723980),(697,8966117539901095518355),(700,786487),(706,3579064711051689197600),(707,34155069282436737415774239),(708,247616118703174372530829410332),(710,1026942225773822109),(714,12987016787981905428497),(716,12987016787981637378080),(724,842269349062525062),(728,73450656126184428645122202),(729,16040878255),(730,1917155),(731,1982691),(732,1121528264315601077),(733,71939277616849043687317702),(734,106114483224721),(735,8043645193034236928064),(740,616566986126428274670452703408),(744,549700389471175569932198920246),(745,1080964526017429616),(748,105563720712225),(749,14698569910),(750,133604958216342),(751,9150688575524449976470),(752,13282196222757367775272),(754,11142342363015744405542),(755,83572547919905),(756,8892393620597372199057),(757,8191286724913870004363),(758,1080992018573099158),(759,15200626076826045120544),(761,8191178614880561422481),(762,6752224488540732620824),(763,864776900562919448),(764,199027308986435),(765,104576031409769848825667615),(767,1982567),(769,130305953980587),(770,118761148833927),(771,932332544376094859),(775,986391685037818015),(776,1585388571379499040),(778,1012669107979486760398422941730),(779,279807093454649707523289243680),(780,32947139713123221101887532),(784,12322785372643577421855),(789,8670996659618042208395),(790,7564079388915934544008),(791,1080994218401956012),(800,16644685902),(801,10551893430268634284049),(802,70730351788226114403811475),(805,999919527357014173),(806,65289410557456870878118033),(807,86446239720617418101612558),(810,8670969634171181932686),(816,60154584807748857885839356254906302490),(826,990912328639307915),(829,1121529913046163637),(832,8634076146574324023435),(834,1103507266723184821),(845,8191286724913870004366),(846,102815747006621),(855,8633918500243380584595),(859,23879015370789649801011222),(862,14351864145614343323654),(863,71939277558301695017074823),(864,14499438098204019736582),(865,1085498366912831664),(866,56825306493165181198278796),(867,129756399468732),(868,15089733908562725388294),(869,15089887040847405711394),(871,3514655),(872,3547451),(873,942176),(874,1058470170803527855),(875,4746598883509989897574609851596936),(876,16242032718),(878,990912328639144095),(880,12885844032),(881,3579082724898160984081),(882,14462490561363849658374),(883,1103514964244193426),(884,3449113),(885,3547417),(886,4908818527213859088539534682742806),(887,131955220938833),(888,16643940448),(889,8117346603139205382289),(891,3023135),(895,8191286701821508427915),(896,3547423),(897,8117553794012576735366),(898,14499591248083033849922),(899,3187043),(900,3187015),(901,999899731583770721),(902,8966189596942492098699),(904,1876188),(906,3481903),(907,1085496717645291693),(908,3547439),(909,100615985512590),(910,14647165200672710262850),(911,3383611),(912,105563720744993),(914,932333094467453063),(915,9664618512),(916,1491040),(917,3350845),(918,80273610948675),(920,1085492868750647441),(921,19647258389713345988214801),(922,1026926829456531591),(924,3547457),(925,1067481769178652810),(926,986375740105891990),(927,711649014735487006),(928,80273610948710),(929,96721703286916205142089760),(930,1080944184179867760),(931,15052993570294320398402),(932,702641815480746012),(933,549711572035007005252333518987),(936,124807254859944),(938,3481935),(942,981871590655615111),(943,986391134678147211),(945,8781650092566125043851),(946,8781677116362912309383),(947,589331095967368390921541992590),(948,12483739706),(950,3514715),(951,125908712800370),(952,264946673646399610962581856273),(953,1116972981198831736),(955,1094498968963309715),(956,136352328040481),(959,477896845173195353846318374943),(961,3813538712263482532463274011779211),(963,1099011913835561111),(965,13318999627365622546498),(967,3416427),(968,8966117537701669822623),(971,100616925012106),(972,3579064710499651502097),(974,134156593750236),(975,8892330556458291216526),(976,8043618172539877081231),(978,999919527893639322),(979,105563317993505),(980,864777996719628321),(982,1026919683100868776),(983,264946674495089456538806640654),(984,10551785325185745502233),(985,3383659),(989,1085498366912733360),(1006,684627416971264024),(1007,1026932878515363993),(1017,1080949679992610849),(1022,8670987650767372263578),(1024,8191178615430451511443),(1032,58035339139943329654644769),(1033,810742502202245148),(1035,819741997962543137),(1041,869297543158374545),(1049,194075681103904),(1056,74962293209729256813887688),(1058,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1064,927821796849270862),(1066,981864992377716826),(1067,80273610948704),(1074,9187573048773214306472),(1080,1026942225639629000),(1083,27808651527886044909617183),(1084,1094495120471482569),(1088,1067475172176052429),(1089,1094496769738727571),(1091,70729798237272470224715911),(1101,15704965226),(1137,102815948316811),(1145,132505916514461),(1177,133605361385670),(1179,864786795631353905),(1180,12322934001327489499206),(1182,1855545173246074912),(1183,16644964464),(1185,8781650092016033931406),(1186,47153494035810483368894497),(1187,2031798),(1188,3383583),(1192,15772401871),(1195,10551947470165694996502),(1198,2031712),(1202,238048629882912),(1203,157784281055264),(1205,1117012018828288152),(1206,125358889861273),(1207,3383599),(1208,986388934379659398),(1209,981886980193509403),(1210,9150584976239540502678),(1211,279803768724178316658479456278),(1213,1491065),(1215,1080943082252017745),(1216,8855148803293056737310),(1218,16107618416),(1221,1058466873409683663),(1223,1071975472530317447),(1224,589328375662890811123247399054),(1226,1026937277300465809),(1227,8412670174545636294795),(1229,111527207249060129654824974),(1231,1094478076094898346),(1232,1441214007527989280),(1233,8855419025868775497821),(1235,871582329921136333856434470944),(1237,16644522042),(1238,12987016787981636935697),(1241,10551947470165694996494),(1243,11142315338119512449038),(1244,105563720646689),(1245,226503757791264),(1246,1094477525801844870),(1247,122059818082454),(1249,8892357580805304279174),(1251,14508844018487257410519054),(1252,10551974489564368805902),(1253,102266796662930),(1255,19647258443765338347929626),(1256,132506923630800),(1258,8117436675131752792204),(1259,136905506832562),(1260,1085498367852429514),(1262,8670969628123868012742),(1265,1085492868750647503),(1266,3514721),(1267,2892097),(1268,3579082725450198679584),(1269,1094498966547316883),(1271,31738103154494604124217358),(1272,1292586425543950368),(1273,3383643),(1274,2892123),(1275,58035080944080237218766879),(1276,3416379),(1277,1292566082363932698),(1278,6862904954082770862138),(1279,120959232483488),(1280,120410416455834),(1281,29319845722916825407553568),(1284,5866722219609308266574),(1287,125359158419656),(1289,14315123807345938333762),(1290,136351656951838),(1291,1876156),(1292,58034269170230913495998497),(1294,16309330098),(1299,8191340759860443791502),(1300,58035339135439730027274273),(1301,7084265876919165763648),(1302,824241204979908742),(1304,8191142586083341156491),(1305,8191196638075298168971),(1307,932341340804661275),(1309,810742502202146832),(1310,136352328237120),(1311,1927576378602160157),(1312,14899863727),(1313,136905506963634),(1315,120407261962387),(1316,3383631),(1317,29319698112943136232964110),(1319,3416411),(1320,136905507012824),(1324,115462613680263),(1325,837755299443515453),(1327,2398292919958622093326),(1328,932325396946477102),(1329,981886983952621703),(1331,14508844000472858901004302),(1333,24181431311140196295327758),(1335,837756402579324955),(1336,2031845),(1338,594283158134581366046397169806),(1339,3481969),(1341,1071985917487980717),(1343,1441187618040840209),(1344,6494024117452704669832),(1349,7969930299079226892424),(1351,824254949747802251),(1354,23879015370781403396653070),(1356,11142315338119445266446),(1358,986375739971518560),(1360,1053944579265749130),(1361,9150639005139001606187),(1365,132506923581610),(1366,8412715217139449544904),(1367,1117027414004408500),(1370,3481963),(1371,1071960626908471438),(1375,1085496718115152076),(1378,702645114417979425),(1379,1080959577744744497),(1380,1080969473349263407),(1381,133605361270938),(1382,122059884912775),(1383,8412715218238961189014),(1384,8412715218238961229974),(1386,279806791223248854758038175773),(1387,851282596369686674),(1391,589330189051624734467613622470),(1392,136352328163480),(1393,7084387452663326171179),(1394,1026942225236975816),(1396,1121530463741739208),(1398,824256600021844102),(1400,4219236424356049666835867795292294),(1401,58337054090517623562469515),(1402,8191075032088930558091),(1403,1094477526070509718),(1404,1094477526070542490),(1408,12987016787981636993041),(1409,586850375942205011821372760096),(1410,1094496769940324502),(1411,1058470171944526011),(1412,1292583126337929242),(1416,122059885191318),(1417,8154384215269987958920),(1418,8892389113697934983342),(1419,70729060313450381449445510),(1421,999919527894032538),(1422,1094498968359362743),(1423,27808651491856696322809878),(1424,70730351792736862400528588),(1425,1099010266179010764),(1432,29319698112917294823981070),(1433,106114483200145),(1434,10551803340134145040406),(1436,7637771797866612899974),(1437,8781650092566124912779),(1438,240188176272918688670088126495),(1439,29319845736440270149648410),(1440,842273746773524627),(1441,8191142586083274047633),(1442,1099011914909311159),(1443,986376289995956366),(1445,29319698112943136233275424),(1448,29319698112917294823981078),(1449,13577312604388730871887),(1450,136905305555157),(1452,869298093987979421),(1455,34155991763778153507848224),(1457,8191178615430451503246),(1458,8191286701821508370577),(1459,1089990970483851399),(1462,122060287918215),(1464,8781650092566125297799),(1465,1071972173928284295),(1466,999917878626599112),(1469,240188176272882659873069162527),(1470,16376365229),(1471,1121529913180643545),(1472,1121529913046130869),(1473,136905506963666),(1474,235299850911776),(1476,136905507045596),(1477,94904624852840169098043423),(1479,74961592125354319019557047),(1480,7637740263871517638790),(1482,16175161566),(1483,1508759207657734176),(1484,29319845686895725909377038),(1487,842273747645841542),(1488,8191340772507713495179),(1489,1932097572362125344),(1490,1076448282543308939),(1492,24181431293125797785845774),(1495,5387070839943407607833),(1499,264946673867810079443064709137),(1500,981886983818403975),(1505,16175055055),(1506,824246152782233734),(1507,157784281153568),(1509,134155184070813),(1513,999887088877969543),(1516,1026919682631073959),(1517,75264487762133718606119112),(1519,4169432579004432777248),(1520,86871888756769),(1521,132506923532469),(1522,544757697290793403921059741836),(1523,122059884716167),(1530,1949855),(1532,118761349963929),(1533,125359158263965),(1534,15973687507),(1535,53199119357155448965939336),(1537,106114684551325),(1538,8929224050653963911366),(1544,16309305557),(1545,999917877821104281),(1546,133605830860978),(1547,133605830877365),(1548,54408008319310178454085665),(1549,3579082729848245288992),(1550,194068164870176),(1552,8670960626972128403595),(1553,8117382631936224346265),(1554,106115422830746),(1555,8929066404873044705419),(1556,1085496717712441545),(1557,29319845686869884500394006),(1559,133605830910133),(1561,133605830877331),(1562,106114483216529),(1564,999886538786586759),(1565,134156593627341),(1566,8929061901822569136274),(1567,12214992912),(1568,136904500256972),(1570,1089990971155439762),(1571,129207381745837),(1572,53198639728292136364368008),(1575,842273747780214938),(1577,986391685037899935),(1581,702640713217089569),(1584,932332544577454225),(1585,134156190711981),(1586,62871558931738411075223692),(1589,68916963058801972490772634),(1590,1089990971088298185),(1591,74960485176575464903475342),(1592,121510666248348),(1593,123616834470152191827386402),(1596,16644177936),(1601,6715331001493094449206),(1602,1360181098931675150),(1603,819690869933482013),(1604,1491059),(1606,74960116147105199498666038),(1608,8781677113610308010119),(1609,819684821210210321),(1611,4464548965583463874585),(1613,986376289995858059),(1618,851283146058317978),(1619,102816485294234),(1620,819754099772031030),(1621,120409073991837),(1622,74960485190077466081837190),(1623,133605831155925),(1625,102815746990234),(1628,132507124932816),(1629,71939720181062681064751242),(1632,29319845736440270149992480),(1633,6899902026121131114550),(1635,819741997224173593),(1636,1094478076094660755),(1639,1855602349998571552),(1640,544755278406032920444406988938),(1641,4827763193918320661489088323436598),(1642,106114416058422),(1643,10551947455322220896270),(1644,711654512695975969),(1645,936862535503716487),(1647,8412715217139449528474),(1648,999917877820973194),(1650,1116978473857425467),(1651,1094500068474699926),(1653,716155363678830688),(1656,8966135548799832473746),(1657,999914579822821519),(1658,999914579822821510),(1659,8855121781696299016225),(1660,133605831172274),(1661,133605831172277),(1662,8966135553747634798738),(1663,8781438389294415822982),(1664,977386683061469328),(1666,117111881121927),(1667,7711671320714378879023),(1668,102815075917971),(1669,87421308977176),(1670,8191178615430451437703),(1671,1914088672081821738),(1672,73146875099734884410867846),(1674,1098998170074448028),(1675,604188189753717385469403299995),(1676,932333094467477639),(1677,1076475771407745158),(1678,128108004450454),(1680,73146875099734884410867855),(1682,999919527356768410),(1684,134156727959730),(1685,100062000963623),(1689,1080943082251624495),(1690,34155733468823776722681870),(1691,62871706577752443885592712),(1692,999886538719502471),(1694,12322934001327489499150),(1697,8412584591307564245127),(1698,837768498281513018),(1699,56221802908628590687101063),(1701,71939498793112749145948328),(1702,10201489432),(1705,8781496958631842013357),(1706,133055739748507),(1707,810742502202261534),(1708,125906967773336),(1710,864790096045736000),(1712,7084337941660231131200),(1713,1085464278964977830),(1715,945856537733308558),(1716,7084391984856363483200),(1717,102816283992218),(1718,102816485359786),(1725,3772961517585127315472600024596618),(1728,96218677321870),(1730,716157561896435770),(1732,1099011915781652655),(1735,9187573047676521562262),(1736,999917878626623689),(1740,100617260753031),(1741,12322906976431257542726),(1742,12322906976431257542670),(1743,999887088878067859),(1745,954879131560116373),(1747,999895335215251591),(1748,96217939001479),(1751,950362337122140307),(1752,824246152782291087),(1756,16175194339),(1757,136905507045564),(1759,1099010266178748588),(1761,67103352927907749632868498),(1762,6494042137350181625991),(1763,788223404620783751),(1764,102816283992234),(1765,86871620321313),(1766,8670969634721742692491),(1767,9187582050477058711698),(1769,12987016787981905813536),(1772,65289410719586457463455889),(1774,10604142622),(1781,12215107614),(1782,2842927),(1783,1058466322915647630),(1784,999914579822764167),(1786,5829855740962542395422),(1787,824246703410528401),(1788,6752310067928769839134),(1789,1049460773465243854),(1790,15772401839),(1792,1121502421631352862),(1793,122060287369351),(1794,842273746303697030),(1795,6936818041062713122950),(1796,995415926386376732),(1798,1121529362753642697),(1800,73146875099735434166681735),(1801,1094495116645810315),(1809,999912377041338451),(1810,132507124932784),(1812,8191178615430451536019),(1813,7084252339176946802713),(1815,8191075032089131860107),(1816,8191178615430451511449),(1817,8892389113697733558444),(1819,932341339932188702),(1820,8191291231260732743815),(1822,12765561280206010277919),(1825,13355924648408021327914),(1826,16644915306),(1833,124806650757288),(1834,8412557571359201657000),(1835,132506923376816),(1838,1012654900665982928595003260938),(1839,27808651527885493341773846),(1841,8670969634171383144587),(1842,1085463728873414798),(1843,68915671624569631903293594),(1844,1090000867967975594),(1846,9150675047680855924891),(1849,133605361016971),(1850,133606300934298),(1851,810742502202212376),(1852,2292167328366708793777896890294289),(1853,846779546028318867),(1854,1026919682631098536),(1857,13825917006),(1862,12483190842),(1864,9150512881256066572303),(1865,15704416362),(1868,80273610948663),(1869,16711688364),(1871,1099011914909302966),(1872,134156257861819),(1874,36574175444396339576037408),(1876,98967590600800),(1877,7084198295981418356761),(1882,225322920576877649162462814222),(1885,98967590600806),(1886,225322920576877649162462814225),(1887,12953419929),(1888,133605361328329),(1889,864791194214604833),(1890,869298093987979409),(1892,8191075032088930541703),(1893,11806425149670160719904),(1895,292759816382890001),(1896,16711983320),(1898,1080969475564880044),(1900,869298093920878737),(1902,1085496716705767594),(1911,999901932352168093),(1916,999886538987937931),(1919,1004403333962997902),(1920,16175055023),(1926,11584825526706189361181),(1928,136905506914492),(1929,14765490357),(1934,950361788171845811),(1935,132506923434160),(1937,297135835857880420980431011864),(1938,1071985917487882413),(1939,3579078221848289452046),(1941,1933493),(1942,132505916629165),(1944,1121528264315543731),(1948,8855364983771751915550),(1951,86441553765684210439553055),(1953,12886392896),(1954,130304678666394),(1956,66497856824778177679360139),(1959,9187564047073396727953),(1963,10551893420373096783894),(1967,8929174493463661822102),(1971,8892357580804700209309),(1973,8892357563211104788625),(1974,708167595791243854139286085654),(1975,1117012018358452376),(1977,15369650290),(1979,124806851911818),(1980,23878683284360327426474001),(1981,16644571200),(1983,8043483056850581823504),(1985,80273610948723),(1993,104576031436796394391986205),(1994,8966067981611013931187),(1996,1026919682966642856),(1999,10551803340134145040398),(2001,648580475593957425),(2002,16040960227),(2003,1053939631262097546),(2004,95662813470735),(2005,124807523311784),(2006,1116991675178483767),(2008,589330793994077818007768629386),(2014,16174817462),(2016,8855301930079440609313),(2018,711652310518341665),(2021,12215058456),(2022,16107069552),(2025,601707774764319385980985639051),(2032,8412701702492075384986),(2033,8191178615430451536017),(2035,1292595219824762912),(2041,16175054894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x762151c13b1479 0x2c036811106e2 0x167c7648b46854b 0x100c2ec42c38312) (w 0x159a166c07303fa 0x1cc03542d582f6 0x20a409b823a80d7 0xb66039816502f6)) (q (w 0x52a174cfa70dad 0xd8441d414b8e22 0xd3e2458b70863f 0xd3a194c3291155) (w 0x1c708434f8922 0xfb601386be86c3 0x2402586290535 0x32e40398385071e))) (q (q (w 0x3112123c2470c66 0x2b9422f848d1712 0xb3441985ae8537 0x155446189011c4a) (w 0x1cc302853f1882 0x91c26c84c50c66 0x11265638584848f 0x11fe123897f05be)) (q (w 0x11fe23f853f0c09 0x122e24f85a10349 0x14fc16f82470891 0x18dc69444498c0a) (w 0x10c53a869f06f2 0x10ac2d082470166 0x34a2250c605027a 0x2e221bcc37912a2)))) (q (q (q (w 0x193c0ea8cd10936 0x15f41bc80430106 0x1cdc4a489e50b56 0x1a7c1ff81110e5e) (w 0x2b1c0038005070a 0x341421585a1048e 0x18142aa82410a7e 0x13ec2508a6300e6)) (q (w 0x2604245813d14b2 0x91c2ff84490942 0x73a021c47f05be 0x17fc4878c41132a) (w 0x4f42158d0516ce 0x73e02180a30c0a 0x2e8a1bcc5a112a1 0x268466d8737098a))) (q (q (w 0x1420d891508ee 0x336c57282848837 0xde420d8009132a 0x341429f855109f6) (w 0x73c302813d14b2 0x10c1238385071e 0xcc06584c08087 0x181409e842b14ea)) (q (w 0x2d413f82ff0b42 0x336a065c2470c76 0x296400389950536 0x31042a8813d1a0a) (w 0xac402189010c0a 0x128419441cf8196 0x1c62288f10916 0x91c02189070616))))) (q (q (q (q (w 0x296430280cb0562 0x17fa14dc1cf027a 0x29d431b829b09f6 0x10ac2d08903048e) (w 0x32c15880430c0a 0xca60e7813d14b2 0x118414e84930c19 0xa6c75e863713ba)) (q (w 0x122c27d88ab11e2 0xca405988310bfe 0x296462081cf0f96 0x1684302813d0856) (w 0x241c18589031202 0x32c15882470086 0x18dc08e8c908087 0x15f404d41cf9186))) (q (q (w 0x16d45c082d9167e 0x13ec45188bd039e 0xac403585ff034a 0x22fc461849f0196) (w 0x181429f8073118a 0x10c09e8a5909da 0x10c1c882cc8087 0x1f0c58088c88087)) (q (w 0xb6c35a409b917e 0x221a065c3f303ba 0x29ec7d841cf800a 0xa6e09e8a58848f) (w 0xb363588b7d07e9 0x18dc23787630c19 0x3cc07784f285b3 0xca611185f485b7)))) (q (q (q (w 0x106e4d089e70b31 0x112656b86a90cdd 0x251a23fc2990005 0x2640f9448b86ea) (w 0xacc65244a1830a 0x41a146ce07051a 0x59c00141078252 0x3b0a288c69109b3)) (q (w 0x34d45628f1107de 0xc000853f0aaa 0x59c1ba849f0d22 0xc2ae80010af2) (w 0x1506245849f0d22 0xc34324828905cd 0x342c11080108513 0x19222c2c1330272))) (q (q (w 0x10e618682890872 0xd42868b950b69 0x243c1d48b7f09f6 0xc1ba89470d26) (w 0x19e43c345f18d22 0x17d601a8ad113c6 0x17c4000849f0635 0xdd43488003128e)) (q (w 0x1a441c480028c03 0xaea1c4c375128e 0x3b7438b82eb05b2 0x21c436184970712) (w 0x17d430085511882 0x1a4c48783a9006a 0x17c40008633128e 0xaee348800306ea)))))) (q (q (q (q (q (w 0xb661a78c41131d 0xac471e8ded08e5 0x20c05680af106e 0x2b943dd84bf0606) (w 0x141c3b1841f1dba 0x13dc4f182d90e82 0x18cc15d84ed09fe 0x15f42f884310002)) (q (w 0xea43488003006a 0xdd44a38693121e 0xdd44a385110577 0xc2a681c285b3) (w 0xaec16c85510d22 0x2dd20e1c375128e 0x243c5bf42bb9b22 0x1a4400189470d26))) (q (q (w 0x37ec52842d986ea 0x13ec4a3803505b2 0xb66348800306ea 0xb6c2488b3b0e81) (w 0x107c31b898b09e6 0x40c28688790b6a 0x13ec4878035160a 0x251c1d482d916fe)) (q (w 0x1a440018375121e 0x15345aa42d98d26 0xdd44a381c305b2 0x70c00081668387) (w 0xdd43488003128e 0x19b41b58f9482cf 0x188c2da82d99706 0x31045c48f110cee)))) (q (q (q (w 0x1a44001800102ce 0x243c1ba89470752 0xb620b3c1c30d26 0x25442da41c38cee) (w 0x59c1d480351d3e 0x251c34880030cee 0x8a4250416786ea 0x70e0e18f1085b3)) (q (w 0x38ba175c4590a81 0x168c6cf434f8456 0x16b2239c22b0713 0xf944cf44ef89de) (w 0x1641af890a8a23 0x16d401a8c330ee6 0x8343d7435f9262 0x22dc47784ed11fe))) (q (q (w 0x37c412d883f0fae 0x2c40508281016a 0x1cc466808306be 0xd7e4958931006a) (w 0x172c2c684fb0821 0x39e45ef881d11fe 0x834208c4cf0a66 0x105c18b87d70112)) (q (w 0x360418183a70f5a 0x233401a891d05f2 0x1042267c365107e 0x2474044820d0626) (w 0x104641f88cd006a 0x1f5c01c8b130d65 0x105c2ee841f0822 0xafc16582cf15c2))))) (q (q (q (q (w 0x18d449784cf1542 0x22dc0e78cbb11de 0x9fc09e8d9915ee 0x1cc01a891d000a) (w 0xa640a4890a839f 0x5241af81ce8293 0x195a0a4c9250cb2 0x6ca0e7c6290902)) (q (w 0x2e620d9c2230a92 0x15ec2ba84530afa 0x1dd430885708533 0x794535894908a6) (w 0x1aca14cc29902ca 0x395c1ad42cb8c06 0x316062844e86b7 0x38a1adc35b1e3d))) (q (q (w 0x7da1afc0731ad2 0x105428344118f06 0x380c2b48a2c8903 0x16cc07f8000899f) (w 0x168c7e24507828a 0x160450945338fda 0xe243ee45418afe 0x3022e5cef917a6)) (q (w 0x7f42e540c1854a 0xfdc2fb85331f8a 0xa152c5e70fda 0x164c4ea43f78ad6) (w 0x15ae67c80028a67 0x3f2a299c0510a65 0x172e15287e500e6 0xe6c59983951ced)))) (q (q (q (w 0x1f5c107890a8be3 0x16940f645f5907e 0x17de338800283db 0xd12024c0490005) (w 0xeba103c30d040e 0xa186c3cd067a 0x6942ff433d93ae 0xf362a58002868b)) (q (w 0x1f722a5c2a50fc9 0x82c70045ff8442 0x6dc6e580eb0be2 0xc744fb83d481d7) (w 0xc5c18343d5862e 0x2f92183c6b9063a 0x1ed22f8c2d305a2 0x1f6a300c7b90412))) (q (q (w 0x836300821f041a 0x87e26689f1056d 0xa15bcdf5107d 0xd2400144fb89f6) (w 0xd361a680028693 0xa300c66d0005 0x26f400146038cde 0x182e33180028c13)) (q (w 0xa281c6590a05 0x19f400146118cee 0x13de27b80028c37 0xa27fc4ff0005) (w 0xd44001461f8cce 0xd561aa800286a3 0xa1a9c3530005 0x19642db464f9596))))))) (q (q (q (q (q (q (w 0x194632c8aae8b6f 0xa331cb1d0005 0x2bdc00146659712 0x19a632c8c048ccf) (w 0xa335cc110005 0x2dfc001466d9266 0x19c644180028cdf 0xa33bc65918d9)) (q (w 0x19647064679995e 0x15ce2b980028cfb 0x344233fccfd0005 0x33ec00146838cb2) (w 0x1a8632c8c3c8d0f 0xa0b7c16f0005 0x1964613467b8cf6 0x1a9668b80028d47))) (q (q (w 0xa353c6591a41 0x19646aa46bf9b1e 0x1b3666480028d87 0xa36bca430005) (w 0x40c00146db9b12 0x3fe07f80028207 0xa36fcb450005 0x305400146f59b76)) (q (w 0x1c4632c8e6c8e1f 0xa389ccf10005 0x39d400147179ce6 0x1d5e76080028e9b) (w 0xa3b0cce70005 0x19647344763985e 0x1e0e78880028efb 0xa3c2cc170005)))) (q (q (q (w 0x19641cf47879702 0x177e32c85de873f 0xa36cc6590db1 0x27ac001478d9c26) (w 0x1eae61980028f37 0xa3bbc7770005 0x19641ac40fd81fa 0x1eb632c8f5e86b3)) (q (w 0xa198c6590661 0x1c3400147af9fa6 0xf261e480028e1b 0x22a24ec49d0005) (w 0x4001408b8cb2 0x143628680028003 0xa200c4010005 0x39400145578aae))) (q (q (w 0x9de13b800281cb 0xa259c6590965 0x2e0c00147b595f2 0x1eee52880028f6f) (w 0xa0f5c1eb0005 0xc8c00141a5834a 0x1ef632c8c448647 0xa3c8c7910005)) (q (w 0x1964376427384e6 0xa0614080028ddb 0x1b9a3e3ca1d0005 0xbc00146e78cb2) (w 0xa161428002805f 0xa0d8c1b10005 0x14bc00147cb90ca 0x134626880028a5f))))) (q (q (q (q (w 0xa1f4c3e90005 0x784001406980d2 0x16c62d8800283c3 0xa15ec2bd0005) (w 0xd4001452d8a5a 0x11a62348002806b 0xa0a0c1410005 0x144400141c38386)) (q (w 0x112622480028a23 0xd820a4c1490005 0x98c00143618cb2 0x1966582800284c7) (w 0xa2eec5dd0005 0x474001412b8256 0x96e12d8002823b 0xd2001c5070005))) (q (q (w 0x2e2c4634507873e 0x1f3645e88291146 0x14ea3eac2231d55 0x35ec00747d98b46) (w 0xdfc1c7838501ea 0x1f6e098800b1682 0x16cc0fd86d30939 0x138c0a047e38d72)) (q (w 0x7ec0c182430d1e 0x240c039813103f2 0x168c1c88385001e 0x24043ed87e304f2) (w 0x1a3c1e647db8262 0x1f6c05b81311206 0x29c0c18218816f 0x16940fe81f903ea)))) (q (q (q (w 0x187c6e48bd88307 0x16cc3b186a50ede 0x120c27b82f30c76 0x1c56687bd04f6) (w 0xc46708da7033a 0xbe213dc0050b46 0xe6c6a184e9054e 0xbce1ed8395142e)) (q (w 0x105c5aa8dcf15d1 0x1c17982430aaa 0x7e46d3819d0906 0x18d42d180b10272) (w 0x9ec17946a584f6 0x2db42aa82430162 0x4e40fc84830d4a 0xca179c5a30162))) (q (q (w 0x25d42ad8527089a 0x156e03989468067 0x140c36d46a585e6 0x1ac459183b70832) (w 0x1b0c37386390c6a 0x90c4a386671ace 0x120c00382f30d4a 0x674058813903f2)) (q (w 0xbce13d85a31b4e 0x36641b283bb18dd 0x8c45a18da7128e 0x2c409c81f905e6) (w 0x1a7c5b644838b46 0x1c6df86d70dce 0x18d42d982a70772 0xdac00443b98c72)))))) (q (q (q (q (q (w 0xbe41de8dc7062e 0x9ec6d3819d0772 0x2c40fc82311ab2 0x4e41798b430906) (w 0xbb400443b98b46 0xeec17c8dc7062e 0x9ec6d38d590772 0x7e417982311686)) (q (w 0x8c62d180b10272 0xeec17c83170895 0x199c6cc838f070a 0x9ec17984830462) (w 0x168c05881391b4e 0x1164330423197ea 0x1b342d483c084f7 0x330c308848a85db))) (q (q (w 0x94412980e50c02 0x3960ca81990462 0xcc46fc86931985 0x6745c881df0e82) (w 0x6540cc80e504a2 0x44a072c2310b46 0x55c28e81cb06e2 0x346a07dc53701f6)) (q (w 0x3ea089c2f51b5e 0x34241aa86cd09fe 0x1a443a085a30266 0x3ee07282310d26) (w 0x1aea0abcbc51089 0x4cc0fd82310226 0x3ec0ab80e50b46 0x1aa400140fb8462)))) (q (q (q (w 0x1b747b9828d0007 0x168c519823109f6 0xacc1e08a8f0d46 0x32089c0e501f6) (w 0x1a8c0a2876f1b02 0x2a3c0558113194e 0x3ec15983c107c6 0xc5c00640ab81ca)) (q (w 0x61451840e5863a 0x369c518824c81f7 0x17c7a441138b46 0x1ac43138684828b) (w 0x17ea0e5c26d0d66 0x335c41b423189da 0x1a3c40a424d902a 0x3a40d681d8851b))) (q (q (w 0xace11182a481d3 0xcda179cd5d1d52 0x132c5a542f597a6 0xd5608f85d0866f) (w 0x139a1b8c4131edd 0x122459084d1157e 0xee6200875709f6 0xeee40182171125)) (q (w 0x2f4c2398ef91089 0x222c3df88030b46 0x88c1108217104a 0x1f8444981fd0416) (w 0x120e61a8cd488e7 0x11cc2418c930f7d 0x1476102889289cf 0x222c28e84e71049))))) (q (q (q (q (w 0x1a2c44c44e7990e 0x222c1ce85d19142 0x18064498473044a 0x69c25084171089) (w 0xf42d181290aa6 0x33c036811e834f 0x69c5fd44a183e6 0x2ccc66a41a7912e)) (q (w 0x69c313c8171116 0x139c40186010f7e 0x21120d3c1fd08e6 0x26404f8c830ade) (w 0x320a063c1f7018e 0x143a063c0c71a72 0x47c11686b10522 0x1b464181c1038a))) (q (q (w 0x120c06a80cf0942 0x27c1aa40c7818e 0x32a2063c0c70132 0xec64186f31846) (w 0x312408f41c18072 0x29461181f1060e 0xc1c5ff8ca8823f 0x320c0aa8105112e)) (q (w 0x31c03f80a5023e 0x69c0fe86270382 0x120c41240c7912e 0x200c643851d1116) (w 0xeec3f040c7818e 0x3c4c196411f818e 0x224a0aac3ef1d8a 0x69c0aa888b0446)))) (q (q (q (w 0x331c08f80c70fc2 0x1efa063c0c70fc2 0xe8a063c0c70c02 0xc941fe411f86d6) (w 0x69e045800082ab 0x70607f8611128d 0x14d20e2c4e50bd1 0x6140fa41f18b36)) (q (w 0xc962f181c4845b 0x9ac1928bfb11e5 0x1dc06b432d8c52 0xe6400643558656) (w 0x83c00843bb8726 0x4b442b420f90ae 0x11ce34880c687fb 0xe646ab448380e6))) (q (q (w 0xd44a880008943 0x139e2d28b6489cb 0xe2477c8bd31095 0x113429a451d8b46) (w 0x1f52221c0cf0886 0x17642a588bf0a3a 0x4cc675444d83fa 0x1a447f180c68adf)) (q (w 0x176422685a30bce 0x852226c1fd0906 0x38ac45f42158446 0x113410ac54b042a) (w 0x86c409444d8906 0x6741ac45e79476 0x9c014866701c6 0x1ae6b0887300d6)))))))) (q (q (q (q (q (q (q (w 0x231c12d82eb1179 0x28ac04f8083023a 0x1ac44586911116 0x1ac1af8f4280d7) (w 0x1274078876080d7 0x2272071c67f0ad6 0x2d2c26580f1957e 0x223c2da84651126)) (q (w 0x31c29e8a590842 0x70427d8035112e 0x40c29f840108a6 0x223c2cc80f0823b) (w 0x100444b846b08ca 0x1dd444981030a7e 0x4e441281e31292 0x59408e8115018e))) (q (q (w 0x16d401a84fb0aea 0x117c21640f18382 0x180c21f851b083e 0x3bc07a853d0cb2) (w 0x15d403080f1108a 0x13ec01a88970802 0x47644b8a0f01e3 0x47608e85510ba1)) (q (w 0x2092175cb351c11 0x334c0cd84c51856 0xb6c31b8165108a 0x31c2da889309e6) (w 0x3c42be81c109f6 0x47432c81150206 0x269c44942db806a 0x2cd44a4877513a2)))) (q (q (q (w 0x11a444488251006 0x3bc4228e630336 0x40c078857d018e 0x37ec4478659022a) (w 0xd408e82db0576 0x1b2422742bb89f6 0x16ac2638093011e 0x1d543ba84a30952)) (q (w 0x2222234c6fd1292 0x3d5c437826305d6 0x2234421889508d2 0x1084078857d018e) (w 0xb6c336888f022a 0x48c3f080d908a6 0x7041298133104a 0x196415d864f08e2))) (q (q (w 0x224c08e8103006a 0x194206cc1c10b6a 0x251442540f18d3e 0x215c112884a823b) (w 0x167c51341c18022 0x1f1c78e8f7284c7 0x9b422542bb84da 0x1eea16dc26b04ce)) (q (w 0x29c47b985c317fa 0x55c09d860685d7 0x21dc53888350086 0x1dbc27289110542) (w 0xfd40e4859311ea 0x1ab450b857d078a 0x9ac2e3826d0562 0x1f1c1a988ad0b8a))))) (q (q (q (q (w 0xaec1ba8f7309da 0xfd42c9876e8393 0x9b431d86ad142e 0x7242e2826b0b8e) (w 0x4f41b041c985d6 0x3b442aa8d5885d7 0xfd62be8dd286c3 0x1b7a0e4c2db0391)) (q (w 0x7242e385c105b6 0x1a341b0891c8393 0xaea0e4c1c9112e 0x99c13684e90d22) (w 0x724039889704d6 0x99e50c88568393 0x13642ea857d09dd 0xe1c41d89810f76))) (q (q (w 0x14a4298868f09ee 0xac4184873f00ba 0x1cc41487b9044a 0x1684199883f106e) (w 0x72401380f31c6e 0x9ae6ee84f6844b 0x16842408997070d 0xdec36b426d8392)) (q (w 0x140c15dc0c90b6a 0x20c42d0846d08de 0x181439f826b04da 0xb6e29880f30a52) (w 0x20dc31b868f0575 0x9b441882250986 0x1cfc2d082db04d6 0x14c407985290c0a)))) (q (q (q (w 0x2744ca84ba844b 0x9ac16d82250667 0x14a430285310e7e 0x2c8a112c1c901e6) (w 0x136c31b85150a26 0x1e7c25d84c3132a 0x1dca135c1c90b42 0x1d04347868b0f96)) (q (w 0x27412e879704c2 0x14a430280f304d6 0x3f9c0f3426b8392 0xce417d42db8106) (w 0xb4127825d0f2e 0x1cc079863b015e 0xaea19cc5290c0a 0x176416d88bf0256))) (q (q (w 0x4bc3028073022a 0x4ae0e485a1070e 0x1f943e18771118d 0xac215dc8bd1146) (w 0x33dc52f412b8256 0x4bc08a812b1192 0x1cc1588ac90106 0x14a40e485a1070e)) (q (w 0xe1c112826b0672 0x2312095c1c90b42 0x26e4039868f14be 0xce41588ac90256) (w 0x16840398115070e 0x724041822504d6 0x22fc79388068257 0x75452f82db917a)))))) (q (q (q (q (q (w 0x4bc03984c50482 0x145c289805900a2 0x454135812b09ea 0x2ba21b0c083044a) (w 0xd8425c839f0c66 0x145427b84150a52 0x8a1b0c5a10256 0x16b2011c1fd03aa)) (q (w 0xb6c68383091efe 0x12e412084c503aa 0x252456487750c66 0xac401181e706c2) (w 0x4542f5805900a2 0x9ac09785a100e6 0x145c27a8083044a 0x297a011c12b0a26))) (q (q (w 0xce46b180518606 0x93c42580b9041a 0x4540418023005a 0x14a4302807301e6) (w 0x8e112826b025e 0x1cc4258ecf0021 0x13ec4a48f6c8257 0x1f3c347872f034a)) (q (w 0x127c1068ecf07fe 0x4bc2d08225022a 0x228a120c0731592 0x81c15082db868a) (w 0x1f943e188c5118e 0x18dc15882411192 0x8c3cf84c30d36 0x1cc08a849f04d6)))) (q (q (q (w 0x8e09785a1044a 0x1cc46283450575 0x9060bd8b08840f 0xd143e487c11eda) (w 0x83476787cf04d7 0x2b24095846d040e 0x18ec31b86330562 0x114c03984ed093e)) (q (w 0x1f3c236826a8257 0x3b3c229849f0022 0xb6a103c5a109da 0x11b404388bd0866) (w 0x81c42587c3118a 0x168403984ed093e 0x8c03989b908a6 0x3cc11285290c0a))) (q (q (w 0x9044ab4207822a 0x18c1be8300841b 0x14a4302812b19fe 0x4bc10382b101e6) (w 0x45411285a10046 0x2e402882fa840f 0x174016824f1096 0x4ac4dc82070106)) (q (w 0x89403980f3022a 0x4bc29486050b42 0x12342e4402d8046 0x1d14347865309ee) (w 0x298452f83030616 0x1d0404184ad096a 0x1a3c27b40518392 0x1d042d084c1132a))))) (q (q (q (q (w 0x72407985290c0a 0x211c4ab88548173 0x1cbc0d284fb1292 0xac42e989a10d1e) (w 0x14405c863b0c66 0x1f743a083a70412 0x127c12e884b04c2 0x89403980f3022a)) (q (w 0x4bc29486050b42 0x2ba2028c02d0046 0x18cc36b86770dce 0x3cac1d340b98b6a) (w 0x18bc76a80d1052e 0x18cc25580b915c2 0x118c04e80730c76 0x2e602b846f08da))) (q (q (w 0x138427b8b55073d 0x3cc05c84c1132a 0xdec09785290b42 0x8c028802d013a) (w 0x1840ea40238392 0x724199402d80ae 0x2e60c88d2480a3 0x2c8a011c5310045)) (q (w 0x3a64422412b8c6e 0x241c695807c840f 0x82611a81d480fb 0x13ec112c0231911) (w 0x9ae0118dea8483 0xa5e448820d1111 0xb60fe802d0e41 0x14a415dc4d9128d)))) (q (q (q (w 0x2b9216dc023044a 0x144036823318ca 0x8ce0e48995013a 0x63c25d80631965) (w 0x111c3dd894685f7 0x13dc17d8491083e 0x165469542fb8392 0x1dd45338c3f130a)) (q (w 0xac428289491592 0x20c057805b03ce 0x9b40c7823305f6 0x2ba202dc57d09ee) (w 0x16c63889470c22 0x904294811505b6 0x89427b826d04d6 0x8c002813f0a62))) (q (q (w 0x397c218405b81e6 0xaec2be84ed0ed2 0x904135822500b6 0x16e08a80230a52) (w 0x118c02b8c65083d 0x16c204ec09d00a2 0x26e45f083d9031e 0x272119c1c903fa)) (q (w 0x1da204ec1c9132a 0x27411982db82ce 0x4fc02d81fd018e 0x14c401180f3000a) (w 0x372a02dc22509ee 0x136204ec20f025a 0x278c1f6420f8afa 0x1e2a119c1c90c66))))))) (q (q (q (q (q (q (w 0x26b421d82890a86 0x2354699897f0bde 0xa263ba8903121a 0x225444685810f15) (w 0x16542a385430872 0x1f44d684d50d26 0x1dd411989850512 0x1bf44a48a770e2a)) (q (w 0x10c461f808703ce 0xa7c1588fcb12f6 0x2741038027025a 0x168401180f3022a) (w 0x9ac1bc82410a62 0x1f611284f700b6 0xf0c1de81bd0eb9 0x1a4c57482970c3e))) (q (q (w 0x251a04ec4ed128e 0x6f61e1861f15d2 0x6f40b28b0903c5 0x27447b820d115e) (w 0x114c23b84130c5a 0x8cc66d8e3905d2 0x13b408a8021004e 0x90429485a10046)) (q (w 0x265402d826b06f2 0x72411284f700fa 0x16c01180f3040e 0x840a9813e813b) (w 0x3cc25d84770c5a 0x16c12085310046 0x13dc03e899506f2 0x72404e81fd044a)))) (q (q (q (w 0x840138e988043 0x274063805b01e6 0x8e09d80218046 0x8202dc51515d1) (w 0x83c245407d8376 0x1cbc4f985610d22 0x13da04ec4ed0e86 0x274483826d0d22)) (q (w 0x15bc236806311e2 0x224c45f85290a62 0x27622980230042 0x122c24f85290635) (w 0x16bc18d8c8c82a7 0x29fc22841bb93ca 0x1efc0dd873707fe 0x18c26084c509c2))) (q (q (w 0x14a42988845015a 0x1694079849f0272 0x54c31980230042 0xc6c1514153813a) (w 0x54c010849f0a52 0x8c079820682a7 0x6f601081bb8272 0x191c2be86130cc9)) (q (w 0x1dec4f98a770ac2 0x89664489470eea 0x1354112820f0b59 0x32244a38c3f126e) (w 0x3be463884d8841f 0x2ce41078c89128e 0x261464484f7083e 0x11b423180630862))))) (q (q (q (q (w 0x4e429481bd015a 0x8c01085a509da 0x7240a9809d08a6 0x54e29f84d8813b) (w 0xaea0dec0230bb5 0x7dc20f822b18e2 0x81c056806108c6 0x8c2d280f30cd2)) (q (w 0x6f429885290272 0x2760e48021013a 0x8c04e8c8909ed 0xe840df8ea0813b) (w 0x1844296867b0a5e 0x4a436b89cb0392 0x130c31b85b5128e 0x8c2d280f3015a))) (q (q (w 0x8404e85310a52 0x4aa0ddc0210376 0x144c20c86e70c66 0x3cc0de81bb0a06) (w 0x130c05682068257 0x27429881390256 0x8c01085a501e6 0x161412e8af0813b)) (q (w 0x123c09481390ade 0x7dc03084770826 0x842d280f3096a 0x1f431b809d03fa) (w 0x29c2c2809c80c3 0x8407980271412 0x14c425d80ad093e 0x8c2ed802100c2)))) (q (q (q (w 0x137c02d8994804f 0x1ca4562805b8392 0x8c06381290916 0x1f404e80270c66) (w 0xbca011c5290042 0x974130805b074a 0x6142b7858504be 0x14a409481390046)) (q (w 0x18cc01384af03ee 0x169404e81fd00fa 0x762010c0f30042 0x63c03283b517f6) (w 0x15465940238392 0x63c2da85f70046 0x17dc3048dc302a2 0x8e2da850d16da))) (q (q (w 0x19ac5fd81110289 0x7241a685b5076a 0x1940e683c0804f 0x8c09481f7004e) (w 0x14342fb8609031e 0x12dc25886370b6a 0x845b68535084e 0xd3a011cc890b42)) (q (w 0x153c4c84027815a 0x1560e485a10a56 0x1aea02dc0731911 0x8e2d080730046) (w 0x8241ec8c890891 0x1d411a807303a6 0x32242da871280c3 0x1640c780550c6e)))))) (q (q (q (q (q (w 0x8c0a7896d00c2 0x1cc002813f0042 0x140c00040238392 0x8d457983ba80ab) (w 0x7240398005027e 0x1cc002813f029a 0xe740d3824480c3 0x63c0c88235029a)) (q (w 0x4fc011806107de 0x152011c073000a 0x107a030c4190b22 0x7244e140658392) (w 0x1f60e4896c80eb 0x283a04ec1c915a1 0x7244c840f38392 0x3e0e4800e8257))) (q (q (w 0x22006c1c90019 0x72462040098392 0x53e0e48bda828b 0x19ba0a8c1c9157d) (w 0x7242ac41a78392 0x6f60e4858c8377 0x2fea0dfc1c90fbd 0x72464841cd8392)) (q (w 0x8260e48aac840f 0x278a107c1c919bd 0x7246a542258392 0x8ce0e48e548457) (w 0x2b3a11ac1c91ccd 0x7243b042418392 0x9b60e48e7c84d7 0xab2144c1c918d5)))) (q (q (q (w 0x7241e442978392 0xa8e0e48fe0853f 0x3daa156c1c907f1 0x72442042bb8392) (w 0xbce0e4873085d3 0x108a00dc1c90035 0x7241e742fb8392 0xaa60e482a88637)) (q (w 0x2652199c1c91f31 0x72426e43398392 0xd360e4862a868b 0x2f621a7c1c90ec9) (w 0x7243b343618392 0xe1e0e4873486fb 0x1f2a1b9c1c906e5 0x72429743a18392))) (q (q (w 0x7860e481e0874b 0xf4a1dac1c91ecd 0x7240bf43c98392 0xc1e0e4830682ff) (w 0xd6a1e7c1c90f5d 0x724240435b8392 0x3960e480e487a7 0xa0a1dcc1c90771)) (q (w 0x7241dd42838392 0x38e0e480e28777 0x12820e4c0730e51 0x5121ecc5390726) (w 0x84446943ed88c6 0x6f40c681d687f3 0x102c20482d483af 0x27408a8c2a85ab))))) (q (q (q (q (w 0x159c51b882a813b 0x107e205840905aa 0x20aa211c69311a9 0x234a1fcc8b907f2) (w 0x4aa21cc7551272 0x2e5a095c0b50856 0x202449c84cb043a 0x101c2be859311a6)) (q (w 0xf2c4e7443b8812 0x1c8445288090542 0x5940cd81a10322 0x108c44680731172) (w 0x162c0a7444791ae 0x69c21d84d8829f 0x108c44680731172 0x1a2c46a443b91b2))) (q (q (w 0x10ee21d844991ba 0x2762be84c50139 0x7943388949199d 0x37bc59d80830e5a) (w 0x25c44158211013a 0x13cc5b9857d02ca 0x22e431b846b1316 0x234c211888d00e6)) (q (w 0x10ec46784fb006a 0x21d418584468897 0x20ac390809d06ba 0x5944b880530322) (w 0x1cb423686810c9e 0x233c22581410536 0x236401a84fb0876 0x108c44680731172)))) (q (q (q (w 0x274415405391a6 0x316c0b289711676 0x11b433a83c90c9e 0x22e431983d30402) (w 0x234c211888d00e6 0x1427d803500a6 0x8067328874813b 0x1b8c3e28a95012a)) (q (w 0x1024203816500b2 0x22e4415821100a6 0x234c211888d00e6 0x1f1435b820086bb) (w 0x193c08a805d043e 0x20ac108835d04d6 0x1cc45c8409080e 0x14c4698423111a))) (q (q (w 0x27604e88cf0e2e 0x372100c13b0f19 0x15f43408dcd1842 0x22340058201013a) (w 0x27627d80350846 0x14c268846502a1 0xaec06840dd8802 0x94244848f0f8a)) (q (w 0x11d42b586870f32 0x16d429f853d119e 0x96c081813d0536 0x2744698423111a) (w 0x59420080531056 0x37401a84fb0aea 0x5440a0872c82a3 0x274211888d01ba))))))))) (q (q (q (q (q (q (q (q (w 0x9042c881a281bb 0x2b3409e826b0cce 0xd4211888d0e5a 0x27606e809d09f6) (w 0x27409a858f0481 0xd4211888d01ba 0x1ec590409d89f6 0x13140688b9501e6)) (q (w 0x8741218b4b0576 0xdfc0fc836502be 0x940158809119e 0x14fc215843f0062) (w 0x14f44b8819d0312 0x27409d826b0cb2 0x1024203803509f6 0x108c44680731172))) (q (q (w 0x512012c05311a6 0x14e30884d91876 0x23740298bc30001 0xd446a80250d16) (w 0xacc0a98b4a80f7 0xe4400088d30996 0x1cc45c8409080e 0x69424f807b11b2)) (q (w 0x94211888d0d72 0x10ca04ec44908fe 0x1992068c82b07f2 0x12fc1be833909d6) (w 0x37601a88cf00f6 0x102404180ad01a1 0x108c44680730816 0x274452802511a2)))) (q (q (q (w 0x45410640ad919e 0x1e4429b882b07f2 0x102c20484f70a9a 0x2294211888d00e6) (w 0xd401288d1013a 0xd4c27f833c81a3 0x10c056872d02a3 0x54e4678423111a)) (q (w 0x118439681450ce1 0x18dc0a980dd08de 0x108c4468043006a 0x20aa068c0d1119e) (w 0x159c16a81650e36 0x17f405687930eda 0x235c0a082a10e5a 0x102c206840901a2))) (q (q (w 0x94468809d114a 0x233c211888d0086 0x1db451f8808815b 0x7e420f80fb03fa) (w 0x229403988b90276 0x233c01288d1013a 0x346211888d006a 0x37f42fc86130de9)) (q (w 0x1db455a8b85078a 0x20ac1fc82d50ed6 0x229403988b901a2 0xd401288d1013a) (w 0x108c44680ad10ea 0xd46fe814081a3 0x1cb405780d081bb 0x10c056887501ba))))) (q (q (q (q (w 0x11244678423111a 0xb5421c876a815b 0x944688409080e 0x2364056809d114a) (w 0x59438d40af80f6 0x24e43a98a4f0ace 0x102c204840711a6 0x2364056802511a2)) (q (w 0x2234057882b00f6 0x136446e40af8846 0xacc19b853f0a92 0x202446983ad0fce) (w 0x15f40b281711056 0x293c2b0856705aa 0x2bc04184a90ea6 0x236404e88a5015a))) (q (q (w 0x101c01288d100f6 0x1cc45c840b0812 0x1bfa012c423111a 0x1a3c46a407b8b4a) (w 0x2b61e58f0c813b 0x9b2012c09d0049 0xd204ec385071e 0x5e40f240af8dc2)) (q (w 0x45c72e40d1811e 0x3be442540dd804a 0x402940fb85ae 0x3ee2f980fa82a7) (w 0x78a0b8c38f0011 0xc5c6e241a3978e 0x87e4b381e48403 0x30e2120c4f500c9)))) (q (q (q (w 0x27c0fd42bb833a 0x14f421383cc85ab 0x2cc103435d89fe 0x13e408543658c6e) (w 0x8a41c48df68217 0x14dc28c8974875b 0x9d613a8be28793 0xf020b8c38502e1)) (q (w 0xe3c64443cb87c6 0xefc167814b073e 0x15f41f283c10d66 0x11ec00c87748297) (w 0x113c2a3814b098e 0x9447b890d10b6 0x131432989208033 0x1b2400c8a4b1a6a))) (q (q (w 0x1fc00984590fe2 0x1ff41538b9f123e 0xab41998f451ad6 0x216c35c8ebb046a) (w 0x313c48188f70b6e 0xa9c7d44013804a 0xe3c75d82350026 0x5d44578815189e)) (q (w 0x1ea40bd816d02f2 0x1cc41b88f71206 0xe7c64485a30b36 0x9d40bf401382ca) (w 0x15ac3d582508033 0x241198d6c8297 0x67c0d0874482db 0x8d607e897482ff)))))) (q (q (q (q (q (w 0x1c13ac2df15d9 0x23aa156c0f501de 0x3c943e9846b0c86 0x3e7c04182fd09c6) (w 0xa2c155872f1292 0xdfc1b7828f06c2 0xaae03988c90b66 0x180c15582ad0561)) (q (w 0x3bc0b287770b6a 0x22cc41d80f701ea 0x23241018819033e 0x1a3c0c6819700e6) (w 0x822077c9851242 0xa7a0cbc35d08d6 0x3be07789851f9a 0x80e2d289510281))) (q (q (w 0xe9a14fc1fd0711 0x390a155c6d70e1e 0x24fa156c459058a 0x54411a42c58722) (w 0xd4c01a84ff026a 0xf40e64151858a 0xb1601286c8846b 0x1c72167c0250b11)) (q (w 0x9450942fd804a 0xd86012874686bb 0x1af21dfc0250e09 0x9436043d3804a) (w 0x101e012861887f3 0x602204c025089d 0x9400a4181804a 0x102e0128f22802b)))) (q (q (q (w 0x312206c0250a81 0x306c4644025804a 0xf141f283db1346 0x127c0d28984818b) (w 0x15740f58001083f 0x3162ae80c50f06 0x1e0a0f5c0731309 0x5fc13544238002)) (q (w 0x272402381e28867 0x1ce438086eb002a 0x22743fa85ab0f02 0x45409e812d0afa) (w 0x218c489826b0aea 0x40c29f84fb006a 0x6d42d540158422 0x25243748775028e))) (q (q (w 0x46c25e87b10df6 0x4f41bf40478422 0x1a1c207411b86a2 0x16d41588317063a) (w 0x123c23280bb0702 0xee410487d305f6 0x23ac21087990b1e 0x4b403e8a590a7a)) (q (w 0x206402387f5082e 0x84400a81650326 0x241c0f588c903be 0x2274081853f04b6) (w 0xd427d8acd0236 0x5415d883a802b 0x1eea00ac03504b6 0xf1464b892f028a))))) (q (q (q (q (w 0x23240948c530fea 0x1d3458d890703d6 0x13ec2ba857d0866 0x3bc3a28717006a) (w 0x1c32023c01502fe 0xbb465380e50006 0x7c421086b70562 0x4fc0ff807d0fa6)) (q (w 0x23ac023883b063e 0x114c236857d0f6a 0x15d458d81150e2e 0x5fc21987450af6) (w 0x232401a8907002a 0xe07784fb03d6 0x3f0410883b11075 0x5648388c90fe6))) (q (q (w 0x24fa023c035083d 0xc023800109b2 0x14fc062893e808f 0x241c00188fb008e) (w 0x4aa001c1eb002a 0xa425d40158c76 0xdd416d40478062 0x3161b780f08177)) (q (w 0x1962077c59d0ca9 0x2c01140f18b36 0x46e14d8df08047 0x2f4a095c63909c5) (w 0x2044514413f8b46 0x3ee03980fa828f 0x17c20bfc0731395 0xd435f419384d2)))) (q (q (q (w 0x7ae0558d46836b 0x32b200bc63f002d 0x86c06141ff80e6 0x9a600584108187) (w 0x193a15dc4d50f81 0x3244ae42db88da 0x250c31985b50f6e 0x164236800501de)) (q (w 0x8242ce82db09f6 0x3be236859d09f6 0x15ec16dc0210d05 0x11b400580050b3a) (w 0x5141cf42ed81de 0xa1c01082a30a76 0x16740d08ba11402 0xbb4143c0ef08da))) (q (q (w 0xb7422281f08547 0x167436180f3084e 0x7c416d857083e3 0x11b400580050b3a) (w 0xa8c02c828701de 0x176c077c59d1482 0x7c6236859d0af6 0x16dc1be858b0801)) (q (w 0x167431b834d0c1a 0x7c402c805f08da 0xa1e64480e280bf 0x684077805f0b6a) (w 0x13ec2ba405f83e2 0x7c601c862c81df 0x2d605a863b040d 0xa8e4cd89ef0c91))))))) (q (q (q (q (q (q (w 0x135a103c13d040d 0xf4c3ad8085011e 0x15fc2c0840d077e 0x1eec29685ec810b) (w 0xb8c57188c685b7 0x1e0439c871907fe 0xb765af85af0b9a 0x28ea171c5ff0021)) (q (w 0x772176c3eb07ce 0xd217dc07707e6 0x72a18ec5a31bba 0x10320e5c3f1039a) (w 0x1b6401a431f89a6 0x5d41e9434d8b42 0xdf635c8f4e86df 0x23cc1be81051d75))) (q (q (w 0xd4347839f102a 0xdf67e68034820b 0x160c1be81050f9d 0xd434785ab0afa) (w 0x45c042845a820b 0x4c0f281e30126 0x216264868f10b6 0xe060f2809308b5)) (q (w 0x1dd438089f30109 0xd426281050f02 0xd32042c34d063a 0x41601a868f0026) (w 0x141c1c2832d1d75 0x2541588eff0e4e 0xc740828b310106 0x41601a868f069a)))) (q (q (q (w 0x114c36a80ad115d 0x159448f82b10cbe 0x160c7c980950ac6 0x16dc0098815049a) (w 0x27cc1be81050d1e 0x1e043ba87010da2 0x168c01a80850b5e 0x1cc057834d063a)) (q (w 0xa7413d83b2810b 0x4ac0be88af123e 0x3aec1838ab71aa6 0x25415880830d72) (w 0x2541588eff070a 0x1f3c0098b310106 0x1b444f987b30a0e 0x166426587810eea))) (q (q (w 0x1a3c1a6831d010a 0x4c3cc4085806a 0x1a3c1a6831d010a 0x95c1e84085806a) (w 0x160420480250e56 0x1c241ae41058232 0x129c252842508aa 0x4142d687751492)) (q (w 0x4641ff83fb061e 0x1c0406889b303ce 0x3c9c2a385430e72 0x101c5a941058996) (w 0x26ec188830f0bc2 0x157c3c481e51292 0x367423d85ad077e 0x1d643c087a3094a))))) (q (q (q (q (w 0x132c2a38543020a 0x366c2038646820b 0x4ae4b287590f46 0x5d432486f703c5) (w 0x96406e82c50bc2 0x1e24212812b04aa 0x103420483bf0e12 0x132c2a385430b02)) (q (w 0x4ae0828093011e 0x116a0bac4cb13d2 0x1bea0bec5ad13ea 0xcfc073c10101ce) (w 0xf4c36581e309e2 0x16042068409004a 0xc3c42d801302fa 0x23c04981750622))) (q (q (w 0x1a2434784cb020a 0x276448f41018a8e 0x5d622985b71242 0x293c3aa85671b36) (w 0x78c27886f90dfa 0x1604047802507a6 0x9365d48547081a 0x1094126817906dd)) (q (w 0x5e62a3840d0e12 0x1d542528d9d02e9 0x24c08c81e70dfa 0x40434786b902f2) (w 0xc741a68073015e 0x1a3c42d8085006a 0x4c1c04179806a 0x1dd438089f310b6)))) (q (q (q (w 0xc740bc85ad0f02 0x151c01a868f069a 0x3740f14179810a 0x5d42b240dd81a2) (w 0x37437c8a4f0682 0x40434786b90026 0xd418e8073015e 0x5e426384090b4e)) (q (w 0x1a3c42d8085069a 0x4e01a8c89006a 0x4c042c68f11ed 0x2432009c59b006a) (w 0x4e01a80130d1e 0x4c01a83911a99 0xfe437240138a0e 0x3444d989570126))) (q (q (w 0x4c644803481a3 0x40636980348027 0xc544dc40138026 0x48c1fe4175862e) (w 0x33643bf83d882f3 0xe64202832102ea 0xe41b6417583fa 0x84405741e7825a)) (q (w 0x168c03f8175063a 0x732057c0130202 0xfc41ea41758c9a 0x120c4dc872100fe) (w 0x4c01a8101015e 0xe3406342118b46 0x1ae41f9822b0d22 0xd4241872100fe)))))) (q (q (q (q (q (w 0xdac10885a30026 0x1cc045407f815e 0x168c2ec80eb006a 0x4e03f81010026) (w 0x1cc01ac48b018d 0x442c2872480ff 0x372c5998e008117 0x1fc10580af836e)) (q (w 0x5fc348833c81d7 0xea40f680210266 0xe24013808a8203 0x9e0fe8013158a) (w 0x7dc1eb89fd1009 0x9c053813f0202 0x31c0fe801301d6 0x1fc10b822100e6))) (q (q (w 0x2041ca8c18804f 0x1412040c39b100a 0x2ccc1368d45030e 0xe6c10b8081072a) (w 0x1cc063816700fe 0x7e471785848103 0x14da045c1fd0026 0x148427b854d03de)) (q (w 0x28ec5ac82d30326 0xe241ca801305da 0x9a2075c0010736 0xd64171805907de) (w 0xe241ca801301d6 0x20456280270116 0x9e0fe822100fe 0x624161853305c5)))) (q (q (q (w 0x2b141c4808b004e 0x1fc05781fd0102 0xbd2013c5cb0416 0x31a03fc3890026) (w 0x9e01380730af2 0x34246c28af510ad 0x20609f80130752 0x6a2045c399004d)) (q (w 0xeec1c38079137e 0x5345ff80cd01aa 0x4c122810f02b2 0x42417d800e815f) (w 0x19421380be81d7 0x14ec0ec807900da 0x56c0a68e030f42 0x3ac12280af021e))) (q (q (w 0x4c1f78ed90726 0x7740ad8e02815f 0x2fe009807704be 0x1cc729848301c5) (w 0x3ae01383930116 0x105c5ff81bd017d 0x2fe009825f0072 0x6f40ac89bf01ad)) (q (w 0x8c0c881d903a6 0x4c0758077017e 0x2fe0fe83ef004e 0x4240eb85531bb1) (w 0x9c1f780bf0246 0x58429b40bf83fa 0x3a4362801b01ee 0x48c084800f00ee))))) (q (q (q (q (w 0x912005c0130016 0x6ec69b40e982ea 0x914074807d02c2 0x15419c80d681d3) (w 0x56429b80af03a2 0x4c074810f02b6 0x3afa057c3930016 0x2bc096802304be)) (q (w 0x7f401383930016 0x208c1f780bf0116 0x3eb2005c1fd004e 0x9c1c984830742) (w 0xc9c0458073018e 0x814754400b8016 0xe642de88131aae 0xe4c01381fd0016))) (q (q (w 0xe74013400b804e 0x22e23382888047 0x1cc063868d0be9 0x1f2005c0230016) (w 0x4c07884fb1102 0x4427f853c8047 0x84c0098d19096e 0x96c00040118252)) (q (w 0x165c3a440af817a 0x6fc27f88570436 0x346425b80110a7a 0x11fc083821300b2) (w 0x9c009800b0252 0x16cc071401183fa 0x4400080af033a 0x7f4109805900e6)))) (q (q (q (w 0x11fc0138013020e 0x300c2f340118016 0x7f41cc81c905de 0x16d424e8e98815f) (w 0x2bc1c380bd12a2 0x11fc00889ff07d2 0x84c02c8073018e 0x4c005810703fa)) (q (w 0xe640074011804e 0x31c3488010815f 0x1b5c245401180e6 0x2bc12983570d22) (w 0x4409f8823186a 0x16403980c70726 0x2c08381fd0426 0x380a005c0270026))) (q (q (w 0x32a008c0130aaa 0x2430f84f700aa 0x46c2598e0302b6 0xec401a838d06fe) (w 0x1c00582190e7a 0x440598029013e 0x460fe80130272 0x143c0ee849b0d69)) (q (w 0x4341c183f1039a 0xdb42a9807d0432 0x2c0fe801104ca 0x4600f809f0272) (w 0x4c3ec87bd0a79 0x35424a80cc803f 0x4c00881f8804f 0x1e9a008c13903fa)))))))) (q (q (q (q (q (q (w 0x4400581fd027e 0x26e40f8807c8023 0x2c0fe84010bb2 0xa612d81030022) (w 0xa40de85530bb1 0x4400587210206 0x1554344803e8053 0x2c00885d90052)) (q (w 0xa4416880088053 0x2a2a01ac0d703b2 0x1dc03280090852 0x380c067405980f2) (w 0x58c0878059013f 0x4b401c802903ce 0x4c2ec87211372 0xa6008800b03fa))) (q (q (w 0x7f40098039013d 0x1764008800b1372 0x176204fc0110016 0x162057c0110016) (w 0xe40f38163021e 0x27c057812d1372 0x1c84008800b03fa 0x240a02cc0110016)) (q (w 0x47c0ee409f8f52 0xcbc004810d0706 0xe406b855506aa 0x1c8403e807903fa) (w 0x2c00880591372 0xa040d68034815f 0x35c19a8007000a 0x1e40fe80cf0142)))) (q (q (q (w 0x31a01ac9b90e42 0x18405780350d1a 0x1c0098be706b2 0x28c2aa803f0052) (w 0x1e40fe8039019e 0x2c4dc872100fa 0x2c2ec801100b2 0x2c4dc40298022)) (q (w 0xe42ec40358022 0xd6008800b006a 0xbfc18082910665 0xb4424986b28073) (w 0x9c0f382910012 0x43c701841700ca 0x176401a812d02c6 0x26e400980290e42))) (q (q (w 0x18400881fd0016 0x4c20b8b6d00ca 0x58c0878339000e 0x176401a81fd025a) (w 0x2c00889b90e42 0x1a2c01f40278052 0x9c014c09f0aaa 0x4600580110bb2)) (q (w 0x4c27e818d0715 0x99a013c00b0e42 0x4400980270172 0x11ca01ac00b0e42) (w 0xa440664059825e 0x1bcc032800d007a 0x174233810d021e 0x164c036802d0322))))) (q (q (q (q (w 0x440fe802704ce 0x2c4dc87210bb2 0x342c39e4027806a 0x215c42582230a96) (w 0x7f452380110016 0x4a43a5402d804e 0x1e9a01ac01303fa 0xb401a81fd1936)) (q (w 0x215a016c0270016 0x4a40f98099023a 0x4c01682150432 0x7f452380110016) (w 0x47454e402d804e 0x291c016819b0312 0x4400581fd004e 0xbc410e881c804f))) (q (q (w 0x3dc5fc85550d12 0x2c10a80270356 0x4a410c80a7079a 0x9c00581ab042a) (w 0x4a400981fd03f2 0x7e2016c00b042a 0x4a401ac01303fa 0x242c34483cc80c3)) (q (w 0x1840538bf90aaa 0x9c0d580f7005a 0x2c10a81290432 0x4a400981fd03ea) (w 0x7e2016c00b042a 0x864094802d0132 0x2c0fe8013042a 0xb40fe807e805b)))) (q (q (q (w 0xa9434885dc80c3 0x2c0fe851d0446 0x18401683ad018e 0x4a415982e48133) (w 0x18404c80a18016 0x18601680131df2 0xd204ccef90141 0xd60098099014e)) (q (w 0x33c06982930081 0x2660c280c08083 0x28404c844d0001 0x19204cc1fd0252) (w 0xe8a050c0131622 0x1a44130825d03c2 0x44005829f04a6 0x4c16c83ad018e))) (q (q (w 0x9c03080350132 0x1a440004061805a 0x31c013803500c2 0x7f403f802d075a) (w 0xa7c0e04035805a 0x4c116800b0022 0x2c3d3812903fa 0x32016c02d006a)) (q (w 0x10b201ac3f307e2 0x140a030c43d0022 0x155426c409981ee 0x1a34348803f015f) (w 0x176201fc00b0bb2 0xa6016800b0052 0x2e600984f70a69 0x2e205ec0131825)))))) (q (q (q (q (q (w 0x15401f40b98d22 0x176405e80c7004e 0x2c01680290a6a 0x31c05c80610026) (w 0x17640308029017a 0x14ea01fc00b005a 0x184014803f0246 0x2c01685d90026)) (q (w 0x2c347809e8053 0x4bc2ee403f805a 0x27c349868f018e 0x2c2ec89b90672) (w 0x14da014c029005a 0xb43bc406189fe 0x48c1e6409f8016 0x7f411a804e8173))) (q (q (w 0x13e4dc87210bb2 0x13c133812300c1 0x155400880130002 0x732027c00b0bb2) (w 0x13c00587210cfa 0xa0c02c833080c3 0x1840338413007a 0x1c840088013009e)) (q (w 0x7f42ec85551372 0xfc26c403d8016 0x17642aa8027007a 0x27c005802d0052) (w 0x4341ee81d2804f 0xb621380648053 0xf8429288e304cd 0x9c00881fd00ee)))) (q (q (q (w 0x2c4dc87210bb2 0xf941e08026807b 0x9c0058721031e 0xfc1488a80807f) (w 0x63c014800d0076 0x1c842ec802703fa 0xfe01e800b1372 0x3c01d82910035)) (q (w 0x48c084802903aa 0x7f401f82670316 0x1c842ec80270022 0x6e01e800b1372) (w 0x194007834b0215 0x48c084864d0076 0x99c03e82830316 0xf400d806d00f2))) (q (q (w 0x7f42ec87211372 0x6e01380110016 0x4a4040814703e9 0x7f400982150432) (w 0x9c00d80110016 0x1fc111851c8023 0x441d8854b0f4e 0x7f400580270036)) (q (w 0x3424127869c8017 0x3be402681390452 0x59c42240118026 0x4c77c813f108e) (w 0x441d682290712 0x6e31186648023 0x1f62013c5b50385 0x102014c53f0842))))) (q (w 0xac201dc0130886 0x68414b403d854e 0x1060098b94807f 0x2b7a026c9e505c1) (w 0x37f2027c0130b76 0x20c59840598026 0x242c3eb8a7509aa 0x30c0130a7e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666289266),(1,131953945624688),(4,98967590600839),(5,33),(6,98967590600843),(7,98967590600851),(8,10671595665),(9,223),(10,8191331766408305827975),(11,67102135100491774997307424),(12,8892402629447102709966),(13,1121525514597146738),(14,120960038035644),(15,8043672216284825796723),(16,14161666199),(17,1067473518478934130),(18,16617317561419300461217300369379508230),(19,9187532511978924195954),(20,87421241466951),(22,116562125750471),(23,896319142465953906),(25,5030587292675104855242970202488967),(26,103915124400267),(27,1058448728715944075),(28,1071955679106089102),(29,519997686546122406629257347206),(30,102815948431406),(31,986391135013634187),(32,1974507),(33,136903090692231),(35,936862535503896711),(36,136904902590578),(37,9187564034978701901982),(38,874005314993922238866702680079),(39,71939720338712310341820614),(40,7822351843439678726283),(41,136905372696690),(42,8154442781860782784658),(44,1925295),(45,1581171),(47,14698537099),(48,2765619115238976040527616942222933181669302298),(50,14228750536),(52,120958427046002),(53,58035339139938382456430656),(55,53199119357152700186869899),(57,1581239),(58,1085484072456216710),(61,932333094467510411),(62,14564294809),(66,14630674522),(69,67103463585864089290883211),(75,1058470171944280203),(76,981901281160552563),(77,106394327428013047157358624),(78,136901479989419),(80,116562327077014),(84,4746623636869502274452596613046304),(85,12550791327),(86,11584848044704326213661),(87,136903962861682),(90,113811198754951),(91,9187302803657104449632),(92,113259966521458),(93,1523767),(94,118760544854169),(97,1062186709440144928164131512334),(98,16443449459),(99,12214255649),(100,9150666046528579223649),(104,47521746744197034613650580761506676754),(108,120408737988662),(110,8296213657101981575848109505986585),(111,1945608371244236832),(114,810745251450986635),(115,710602367484690443780088840211),(118,120410349166739),(119,999920078253408370),(120,120411019985010),(121,14832853192),(125,8191178614880561406016),(126,14295646322),(127,134155586986098),(129,120411019862130),(130,10962522410937311888044401097798999773889823973390),(137,6457112614357624340626),(144,453136230334279176801782857754),(149,89804983590398458986900303567159697836573202915254297),(160,128655142576242),(162,16711885004),(164,74962034716588454582354034),(165,8338914710249687531634),(167,75264487762128770334032072),(168,1080964525748797552),(169,1121528812997820530),(170,75264524673625268143120529),(171,716152614362857526),(174,235299850813472),(180,999912379256258707),(182,6899906536868590977159),(183,1121520564580049010),(184,136901479989383),(188,84122774093920),(190,1282428977981034861928598644399261375155879942),(191,106115355795602),(192,1022662088029581465168818470943),(193,7637816825065451446305),(203,581898921927737115137836998770),(209,2398346963154150572054),(210,999901933895303246),(211,136903896277106),(216,1121517267991232626),(217,36573585072016539659739153),(218,1121520566123282546),(220,1292568831142920221),(224,7084207329024163233825),(225,9187496483181905231986),(226,8892393620596902437009),(227,1085496716772851885),(229,132504574402717),(230,14832697501),(231,9187564030579380191405),(240,9187496483181502464114),(244,136903896244412),(245,6752296548334063263879),(255,9150409306712719835270),(256,6457139642003507781767),(257,932345738851147890),(259,1071970523049738375),(260,999919527894008008),(262,27506087995559712257204246),(263,999919527893991578),(266,105563586494497),(268,105563586428961),(271,2398292919958622126094),(274,132505379938511),(280,104579868404599722252656671),(281,842273747646120104),(283,264946977058585738679398121486),(284,7637816838259187646497),(285,932332544376094855),(287,16644292638),(288,120410684883144),(291,589330793994077819657841393802),(292,18943669410329915909079727572120764447),(293,29922832695026112912244742),(295,94018043199622),(296,98416089710726),(297,124804368777350),(305,986391133402873998),(309,120406859235442),(311,194621209362531),(313,1076463127560872050),(314,824256598411100207),(315,70729060313450380912541810),(320,842273745229897842),(322,136903963025522),(323,124259512303798),(325,1441187618846138397),(326,10469924892),(330,55011733035045336729772046),(332,4503237213220062389126429973667854),(333,115462613950599),(337,34155954793723862473629710),(340,8080516178031825715357),(341,8338793110312982872178),(342,901329760518984575620118863948),(344,1425454),(346,1080966727188471920),(347,9150296712870456139806),(349,6862837375895211745338),(350,70729097265501268822294642),(351,1053944578930204810),(352,34156139261164601313984526),(355,131953677664368),(357,990905181343809707),(358,9003002005453882687644),(359,30226576990133590396829724),(362,8191070525740255682695),(363,8191178614880561406087),(365,9187559534678213050482),(366,318536200682705231644176438509649512488992),(372,9150670557828278255816),(373,837770147750010995),(377,132505379938449),(379,1974479),(382,1787984033285242952),(386,995415378242396298),(390,11585073224685896048666),(396,32644945174223510810738702),(397,4503237213223862418405614141300750),(399,117269973917192983598030929),(401,842273745968218226),(402,9187564045973415370897),(404,453134114898949621847144275996),(406,1121528809977520273),(408,67103426696852052970094707),(411,34155733468823776722993184),(412,116562259992721),(418,1085496717511106767),(420,100617462112370),(423,1071973273439445127),(424,102816619585650),(425,100617327632498),(427,837769598330101906),(428,999918973641351283),(429,132506923270320),(430,1747451636638908488),(431,842273746303631424),(432,1837523629186318408),(433,15643361425051380760596),(434,1058459722557079687),(435,118760679039123),(436,11585361481450729627674),(440,136354006147224),(441,9187478464386557206663),(443,9187577549076723024078),(444,1925327),(463,2031731),(466,1121515066552057970),(469,24181431311140196295327761),(470,100615985537169),(474,1085484071852146845),(484,9150584981187342827670),(485,102815948423322),(486,113259765194866),(487,56524034363531698291957874),(489,1751918947952836614),(502,1121515618120065163),(506,12987503185538090393632),(507,1121525514999611506),(513,932345738918355079),(517,36271464338120168576712728),(518,14315123814493904920648),(525,34155733468823776118824992),(526,9150670558927856992456),(529,1121516167808647282),(536,14631223386),(538,12215091228),(539,67102983871424687523389584),(544,6775032976425481501498788997750798),(555,8855365002463449587776),(558,12175328519691929477130),(575,1949810),(579,16644784218),(588,1950094376806113305),(605,936862535504150670),(615,549710666336874569997405511818),(616,1058466873409732722),(620,136903963377778),(626,129207449108594),(627,932333094467453073),(635,14295916658),(637,14698569842),(639,14161174642),(640,8080520683831348682891),(641,981901281160478835),(644,279803768244540444497489870862),(648,842273747042017394),(655,2170443156859309945195031657848846),(657,122059884773465),(662,136903694557298),(677,105563317084184),(683,1058448729051603058),(685,2031809),(692,102816619544723),(693,124259512238194),(697,8191345281052122964082),(707,34155069282436737415774239),(716,12987016787981637378080),(724,842269349062525062),(729,16040878255),(730,1917155),(731,1859699),(732,1121528264315601077),(735,8043645193034236928064),(748,105563720712225),(749,14698569910),(751,9150688564526514880627),(754,11142342363015744405542),(765,104576031409769848825667615),(770,118761148833927),(771,932332544376094859),(772,842271545871089778),(773,134705409843314),(775,986391685037818015),(776,16712114290),(778,1012669107979486760398422941730),(779,279807093454649707523289243680),(781,16443416690),(783,134704335839346),(784,12322785372643577421855),(800,16644685902),(802,70730351788226114403811475),(805,999919527357014173),(817,1017928977057505394),(818,136905037152370),(819,842273746773524594),(820,8191336272207292186739),(821,15168348274),(822,120411020378226),(828,124259378307186),(830,1121516167875862643),(832,8634076146574324023435),(833,56221802904120042653270131),(846,102815747006621),(848,6863013045421294633075),(851,56221802904120042653343859),(855,8633918500243380584595),(867,129756399468732),(871,3514655),(873,942176),(875,136904365719666),(876,13825368142),(880,12885844032),(886,3894507404265225618779837653311510),(887,131955220938833),(888,16643940448),(890,136905036890226),(896,3547423),(897,8117553794012576735366),(899,3187043),(901,999899731583770721),(904,9150535423447419543667),(906,3481903),(907,120407999996018),(909,100615985512590),(911,3383611),(914,932333094467453063),(916,1491040),(921,19647258389713345988214801),(925,1067481769178652810),(927,711649014735487006),(928,80273610948710),(930,1080944184179867760),(936,124807254859944),(938,3481935),(943,986391134678147211),(953,1116972981198831736),(955,1017933924591100018),(958,1062978718233084019),(961,136903963148402),(962,124257096343666),(963,1121520564311597170),(967,3416427),(973,1017914132777820274),(974,134156593750236),(978,999919527893639322),(979,105563317993505),(982,7785363769252576936051),(986,842273747041992818),(987,136904365981810),(998,6369256037378551627566080588136495),(1004,118760544657558),(1024,8191178615430451511443),(1059,837749804301860922),(1061,864771402066083904),(1064,927821796849270862),(1067,80273610948704),(1101,15704965226),(1145,132505916514461),(1180,12322934001327489499206),(1182,1855545173246074912),(1183,16644964464),(1187,2031798),(1188,3383583),(1195,10551947470165694996502),(1198,2031712),(1202,238048629882912),(1205,1117012018828288152),(1207,3383599),(1208,986388934379659398),(1209,981886980193509403),(1210,9150584976239540502678),(1211,279803768724178316658479456278),(1215,1080943082252017745),(1216,8855148803293056737310),(1232,1441214007527989280),(1237,16644522042),(1243,11142315338119512449038),(1245,226503757791264),(1247,122059818082454),(1251,14508844018487257410519054),(1255,19647258443765338347929626),(1266,3514721),(1273,3383643),(1276,3416379),(1277,1292566082363932698),(1279,120959232483488),(1281,29319845722916825407553568),(1290,136351656951838),(1302,824241204979908742),(1316,3383631),(1317,29319698112943136232964110),(1319,3416411),(1325,837755299443515453),(1333,24181431311140196295327758),(1335,837756402579324955),(1356,11142315338119445266446),(1361,9150639005139001606187),(1365,132506923581610),(1382,122059884912775),(1386,279806791223248854758038175773),(1392,136352328163480),(1409,586850375942205011821372760096),(1411,1058470171944526011),(1416,122059885191318),(1418,8892389113697934983342),(1419,70729060313450381449445510),(1423,27808651491856696322809878),(1425,1099010266179010764),(1432,29319698112917294823981070),(1438,240188176272918688670088126495),(1439,29319845736440270149648410),(1448,29319698112917294823981078),(1450,136905305555157),(1457,8191178615430451503246),(1469,240188176272882659873069162527),(1477,94904624852840169098043423),(1479,74961592125354319019557047),(1487,842273747645841542),(1490,1076448282543308939),(1495,5387070839943407607833),(1499,264946673867810079443064709137),(1500,981886983818403975),(1506,824246152782233734),(1509,134155184070813),(1519,4169432579004432777248),(1550,194068164870176),(1554,106115422830746),(1556,1085496717712441545),(1557,29319845686869884500394006),(1565,134156593627341),(1571,129207381745837),(1584,932332544577454225),(1585,134156190711981),(1593,123616834470152191827386402),(1596,16644177936),(1602,1360181098931675150),(1604,1491059),(1621,120409073991837),(1632,29319845736440270149992480),(1645,936862535503716487),(1650,1116978473857425467),(1657,999914579822821519),(1658,999914579822821510),(1664,977386683061469328),(1666,117111881121927),(1670,8191178615430451437703),(1671,1914088672081821738),(1674,1098998170074448028),(1678,128108004450454),(1694,12322934001327489499150),(1715,945856537733308558),(1728,96218677321870),(1740,100617260753031),(1741,12322906976431257542726),(1742,12322906976431257542670),(1745,954879131560116373),(1748,96217939001479),(1752,824246152782291087),(1756,16175194339),(1769,12987016787981905813536),(1774,10604142622),(1781,12215107614),(1793,122060287369351),(1794,842273746303697030),(1809,999912377041338451),(1812,8191178615430451536019),(1816,8191178615430451511449),(1817,8892389113697733558444),(1825,13355924648408021327914),(1826,16644915306),(1841,8670969634171383144587),(1853,846779546028318867),(1857,13825917006),(1862,12483190842),(1864,9150512881256066572303),(1865,15704416362),(1869,16711688364),(1874,36574175444396339576037408),(1882,225322920576877649162462814222),(1885,98967590600806),(1887,12953419929),(1893,11806425149670160719904),(1911,999901932352168093),(1916,999886538987937931),(1920,16175055023),(1942,132505916629165),(1944,1121528264315543731),(1948,8855364983771751915550),(1951,86441553765684210439553055),(1953,12886392896),(1963,10551893420373096783894),(1979,124806851911818),(1980,23878683284360327426474001),(1981,16644571200),(1985,80273610948723),(1999,10551803340134145040398),(2001,648580475593957425),(2002,16040960227),(2005,124807523311784),(2008,589330793994077818007768629386),(2014,16174817462),(2021,12215058456),(2022,16107069552),(2041,16175054894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568379 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26ec0d1861506c1 0x25242bf85810a8a 0x5ec4ab8c2b16a2 0xf1c3aa836280cf) (w 0x38406d8c731272 0x2f7c06883610842 0x1a5c2a485450a76 0x454346853f0d32)) (q (w 0x2dec2c0857f00ce 0x14f2033c0130996 0x1dd421089f30462 0x19e0338599066e) (w 0xc4c10f80c302b9 0x71c7d840778112 0x11ac30e8f01068a 0x1aea03cc01300be))) (q (q (w 0x25454c407f8026 0x902040c8ef1256 0x4c0c885750116 0x944129856a8117) (w 0x13ec2c985730d02 0x20445b409f8026 0x6631880188103 0x28c00982070e15)) (q (w 0x1c2a00bc013002e 0x121a051c0130c0a 0x3c0205fc9ab02f6 0x164c07740c18026) (w 0x4c0b58165103a 0x13ec3d28a6e8187 0x30c00981650d16 0x77c1cf80bf1356)))) (q (q (q (w 0x4c09e870a817f 0x1acc3058b148187 0x1f5a065c61d0f3a 0xf14174873305e6) (w 0x1e743598c290c36 0x4c158861d0196 0x2042e78e42819b 0x1c540668e451546)) (q (w 0x3cfc37c86fd0f1e 0x23fc49288ef0002 0x4c78082f70562 0x380c29f8b308103) (w 0xe2066c0130106 0x18e413f8d990692 0xc2c04a82a28073 0x522067c8ef125e))) (q (q (w 0x33406782b10072 0x24940ef80c90996 0x242c00988ef125e 0x24bc1a78060819f) (w 0x1cec35940618856 0x1f5c1e2833919b6 0x24ac5518bb7139e 0x15f418580610c6e)) (q (w 0x14fc05a8b3f0562 0x181409e84ed09ee 0x23fc06480050536 0x33c4858013125e) (w 0x2fc1cf89470102 0x1403a40619356 0x1942448b8f048e 0x1acc614861b083a))))) (q (q (q (q (w 0x18c430e80cb0f3a 0x1d600980011e02 0x1904722824911ed 0xac41ba80750d16) (w 0x251c17b80131e02 0x33401c4075873e 0x4c481870b0996 0x32e4d0893e8103)) (q (w 0x32c040c0810561 0x1cbc345893f0c82 0x25404040cb9292 0x794345893f0c82) (w 0x148c2cc40818196 0x17ec27689030186 0x1be44a48a4f0eea 0x116403340cb8026))) (q (q (w 0x78c08a89030026 0x243442d88f70196 0x1a2c49f86411c8a 0x26ac03080750102) (w 0x19e4a3839f017e 0x39143b582a11a1d 0x114c31b826f0ace 0xd7466d80170e0e)) (q (w 0x1604262897f09a6 0xac459f8ea50afe 0xa6c05a853f09da 0x24fc38580c30146) (w 0x240c009868b121a 0x1d41cf868b11ee 0x19c05f89ab00c2 0x30a41744017928e)))) (q (q (q (w 0xc6a030c0130c3a 0x4c6148061098a 0x39141b4856a80c3 0x1be44fc80610b6a) (w 0x190427d809503ca 0x1860098f010562 0x13ec14d82510ad5 0x16d4033c77700be)) (q (w 0x186030863300f2 0x271a03ac081019d 0xac4551830b012a 0x25d203cc1df0292) (w 0x27c359813d0046 0xebc40a83c50b26 0xcec33584fb015a 0x8e00985b50ad6))) (q (q (w 0x3c429f85991205 0x1b3c4f281e3022a 0x1e434580230e46 0x18449f864100ea) (w 0x94c7bb81968047 0x17c14d80670b6a 0x26ac00984fb0046 0x251c00b80bf073e)) (q (w 0x8e0dc81e4802f 0x5e00580171ef5 0x31cc278834301cd 0xd8401283d301ba) (w 0x5f40958581081a 0x4142a1808f0126 0x405740618a8e 0xbf43ca82ac80eb)))))) (q (q (q (q (q (w 0x1be42bf865b0f1e 0x11644ab8b1f041a 0x554175842c80f3 0x14fc158853b0c6a) (w 0x5ec11b8b3d012a 0xab2040c01308b2 0x293c3c785fb0cb6 0x1be479f8ff2811f)) (q (w 0x15fc17e8795011e 0x1f3c03c81150102 0x18fc3478e93121a 0x131c26484cd0026) (w 0x2547f94079898a 0x5ec749845914d6 0x3a3436c80790026 0x54c2db80170032))) (q (q (w 0x3041584019802e 0x6600c808480f3 0x54a040c1350799 0x3f3200cc0170032) (w 0x23e79f8949127a 0x23c02cc0590561 0x388a049c6d91d1a 0x27cc4ab85fb022a)) (q (w 0x19a204fc0131292 0x102c217842d16aa 0x1dd42cc853f00c2 0x2dec2bf8581013e) (w 0x243442d84cb08b2 0x1a543478fcd1d26 0x5c746801302f6 0x1b62030c2eb0db2)))) (q (q (q (w 0x3a3403082b1011e 0x6604280190126 0x29243c087010881 0x1362030c0130eea) (w 0x400dc01b028a 0x23e00c8017010b 0x4049c38f03c1 0x16d4051c787013f)) (q (w 0x16d43c38092815b 0x5c04780ac815f 0x1a3c04240198032 0x23e00c8903002e) (w 0x23c2da86d30145 0x322400cc0170032 0x21600b8085011f 0x23c2da80010385))) (q (q (w 0x6600c8017010a 0x2aac71982c906b5 0x29bc0114085962a 0x1a3c011c1df102a) (w 0x7a41da408f8b26 0x3aea051c3c514b6 0x2b60e5832d071e 0x205453789fb1f3d)) (q (w 0x28c7bc87cf015a 0xa84347809503be 0xac42db80851d26 0x1f3a051c0131e02) (w 0x23cc0e28a5b1ef2 0xe3c1c28ebb0c52 0x3a4c15080a30bc6 0x16dc04282b10d1e))))) (q (q (q (q (w 0x3a3404780131e02 0x5c78082b1012a 0x8a042c0190026 0x1544045408f8b26) (w 0x132c6e9802300c2 0x1cbc1454023811e 0x22c40a8f9f1292 0xd8c125408b811e)) (q (w 0xf14188830f0cba 0xc643aa81190286 0x34f428481db0582 0xb3c2298057090a) (w 0x5ac0b98a6f0aee 0x24342ae81df02ca 0x142c02284cb0d1e 0xc3463940458026))) (q (q (w 0x27e44dd8361059e 0x29ac37c894908fa 0x1664285804503ca 0x154459180610ce6) (w 0x8c0458413085e 0xe443f88da3011e 0x15741c2829909ea 0x3f34265885b121a)) (q (w 0xbac3a080971d26 0x3b400985b70d1e 0x374c52d8c1c8047 0xbe2022c57d0b26) (w 0x76c031803504f2 0x4c0c8806d0aee 0x1bc27a8da3047a 0x39400686810722)))) (q (q (q (w 0x25c7e68385008a 0x16dc34782eb0e82 0x2243e78013071e 0x5c0ef80230106) (w 0x1a3c00c80ed1d1a 0x11f422e400d810a 0x34f43a78dd302ee 0x6043c081e5136e)) (q (w 0x25944a4896f1492 0xac404a830b1376 0x1a3c7e6885b001a 0x640428e8d0aba) (w 0x69c1bb400d8db2 0x8e00984fb0c22 0x1b4c00c800d002e 0x3600c80170046))) (q (q (w 0x3400c85b7050d 0x1b5c27f8356806b 0x3e40bf40458f6e 0x3eaa02bc6d70f6e) (w 0x15c7d286f50736 0x4c03989470d76 0x4c29a405780b6 0x18e00989be80c3)) (q (w 0x7e2036c0130aed 0x4c0fd406f8026 0x2260098536810b 0x7da045c01303e9) (w 0x4c566408f8026 0x28e0098800812f 0x822056c01319e5 0x4c10740b58026))))))) (q (q (q (q (q (q (w 0x3060098d1c817f 0x398a061c01319e9 0x4c71440cb8026 0x33e00985de819b) (w 0x3432068c0131df1 0x4c38540d38026 0x32600980c881ab 0xcc206bc01306b1)) (q (w 0x4c71840db8026 0x386009816881bb 0x1912071c013086d 0x4c0d240e58026) (w 0x3a6009837281cf 0x2d8a075c01305ad 0x4c77740ef8026 0x40600984ce81f3))) (q (q (w 0x3ea019c0130065 0x4c32540fb8026 0x41e00983c8820b 0xb52084c0131621) (w 0x4c00a410b8026 0x4e00982da802b 0xac2086c27f0561 0x29415840b18162)) (q (w 0x43e16f863c814b 0xac208cc63b0561 0xb7c341411b8b66 0x47e16f86a6823b) (w 0xac2091c1eb0561 0x366415841299b02 0x4be73d82b08257 0x15a2099c2df0f35)))) (q (q (q (w 0xb7c58b413585be 0x4f616f82768273 0x38a070c2df01c1 0xb7c35740e385be) (w 0x50e15a82b0827f 0xac2072c2df01c9 0xb7c15e41478ebe 0x5366d482b08293)) (q (w 0x4020aac3cf0561 0x16a4158410185be 0x44e08982b082b3 0xac205bc0b70561) (w 0x80415840ab8156 0x5600a82b082b7 0xac20aec2eb0561 0x8c00040398072))) (q (q (w 0x2d54032401b8036 0x53a032c67d028a 0xb4030414f882a 0x2d2016c145029e) (w 0xb6016841308be 0x11636b8f310089 0x184c4f283f50cc9 0x18676586170e6e)) (q (w 0xf143c18b030de9 0x20ec416806180c2 0x54a0a7c8291062 0x5c11f41538046) (w 0x3244ae416180ae 0x46608c807e82c7 0x2ee20b3c0210025 0x4dc08580eb81d6))))) (q (q (q (q (w 0x9d407a811c82d3 0x251a07ac13b0e36 0x4dc1b2416382c6 0x58e4a3816102c6) (w 0x273a0b5c0571ef5 0x181c0b2818519ca 0xa84101813b02ae 0x2ec49f89ab0616)) (q (w 0x5ac722839f02c2 0x5ce08c8163128e 0x25ac0198477008d 0x19c0d5822706e2) (w 0x8ec39286051a0a 0x1400381370166 0x16d40b0839f02e6 0xbdc005894702c6))) (q (q (w 0x215c0988182800f 0x852019c1fd0806 0x8e405380fb01de 0x49c273404783fa) (w 0x19e0fe8219042a 0x1c2da8c890089 0x1b82059c2f706f2 0x13f43a040fb80ae)) (q (w 0x17c021868f005a 0x2cc0038379005b 0x2cfc18f85ae8263 0x45c012865f07a6) (w 0x1c7c4f289571716 0x268439787371292 0x1fc423c8091011a 0x240c47b89731d6a)))) (q (q (q (w 0xe44032885b121a 0x3a4c347830b0542 0xde405980071f9a 0x4c407d8e8d0232) (w 0x19e45aa40259bba 0x10c02f814a811b 0xde42da80070166 0x279404d4091804a)) (q (w 0x149c1f6872300a2 0xcec00987cd0a7e 0x1edc36b808d0042 0x50442585b50232) (w 0x2cc0218379004a 0x26e0488057000e 0xfb416e80510575 0x84009853f0a4e))) (q (q (w 0x46402b87b7011a 0x50442388b30b6a 0xc2c0038043115e 0x45e08c88b31156) (w 0x24143e884d505b9 0x3ad2098c11900ae 0x135425d87c90106 0x46402b82dd098a)) (q (w 0x4c608c81310542 0x23dc48f8bb70f9d 0xfb402880a90262 0x944009853f0a4e) (w 0x1b5c046802106a6 0x16d400380430f6e 0xde40128091022e 0x46404d830b0166)))))) (q (q (q (q (q (w 0x149c1f680508153 0x1edc04680210026 0x5443e9874500a3 0x2a449388fb176e) (w 0x464048809b022e 0x16d400380b30086 0xb72046c02506f2 0x4c028853f1302)) (q (w 0x1b5c010835304a2 0x20c441b830b0f6e 0x9404688291076 0x2cc02180570b6a) (w 0x2c08c8379000e 0x14fc06f402585ee 0x19f41b3896512fe 0xb408e8275014e))) (q (q (w 0x2314185813b01ea 0x15c3478fcd1206 0x322402180250232 0x1a016c00706f2) (w 0xde42da802d008a 0x15540c28242808b 0x4c3038ba500a2 0x1fc099813b02ae)) (q (w 0x9408c80bb00ae 0x16d402280070086 0x1e17b802d06f2 0xcc273832918c1) (w 0x6bc066807b0382 0x7f42018067008e 0x15c0128007018e 0xd441240078176)))) (q (q (q (w 0x1c05d80571116 0x209406c8018804b 0x1c05d80571116 0x1c0068ddc805b) (w 0x9601280fb00ae 0x20a400b80070035 0x582019c02500ae 0xb4019800d029e)) (q (w 0x1c02b8059004a 0x1e14011809e8067 0x15c00b85b5000e 0x5e012802d0066) (w 0x3fc0004033847e 0x1fc08d83850126 0xb400380330c22 0x53c41f402d804a))) (q (q (w 0x20ec41884cb1d4a 0xb400b8829105a 0x5e0038057004a 0x29241d68fa31375) (w 0x9656a8d9b051a 0x20c01280291495 0x36c22c80f70e36 0x9609d80c311ee)) (q (w 0x4ec07689710225 0x3a4c01288ae8053 0x29437786d90d1e 0xa406d80f70e36) (w 0x16407d80c30f5a 0x5c09d815d000e 0xa406d40259912 0x1c0ae813b0d42))))) (q (q (q (q (w 0x960128fcc8053 0x224c01480b70de1 0x9601280170176 0xb9c2cc8a5b0099) (w 0x5944b7853f0312 0x26ec13887d9003e 0x22bc35080310e36 0x38408e811f0db2)) (q (w 0xc2c347813b000e 0x13f402e81568053 0xb607980bf00da 0x3224012802901f5) (w 0x963698fcd002e 0x364000801b004d 0x944a380070176 0xe9c15f8128804f))) (q (q (w 0x4ac1a4812315c2 0x14058814d0072 0x8c014c0570192 0x1c00b8025004e) (w 0x402c80ae8067 0x1c0148033008b 0x9e00b8025004e 0x2b40da80390b69)) (q (w 0xa602284fb0186 0x222c4478061128d 0xce00380bb00ae 0x3c429f841b0c81) (w 0x3ac38d40398276 0x249415180831d22 0xe432084cb1d4a 0xcc064816b0616)))) (q (q (q (w 0x1c0138017004a 0xe6087807e8067 0x9401980458036 0xa2019c007004e) (w 0xcc49f40298276 0x1c0128027008a 0x1c014895c804f 0x2ec0138893002e)) (q (w 0x9c4ae4017804a 0x940038044804f 0x1a8200bc027002e 0x38400f80db0062) (w 0x5a012c0070276 0x9e03c80178016 0x3400c803501b1 0x3600380bb00ae))) (q (q (w 0x5c00cc68f02a5 0x584003800d118a 0x1c00c400d80ae 0x5c0b0800d106e) (w 0x31c1c885d8801b 0x2ec02b8161001a 0x6606a8856801b 0x152c06980d1175d)) (q (w 0x30ea014c1fd0f4e 0x1f642b68145018a 0x1a8438d8031012e 0x4ec070811f023a) (w 0x9c00b8007004a 0x960068c89073e 0x624013c13b04d5 0xce0068025128e)))))))) (q (q (q (q (q (q (q (w 0x30c04b81650241 0x339409d84fb004e 0x15c0198f7b1356 0x344a38025000e) (w 0x13340d987f0804f 0x1a2c00487cf071a 0x133428f400981aa 0x243eb8e9111fe)) (q (w 0x1a403c88f31c8a 0x3dec32080170082 0x9400089ab00ae 0x340138011000e) (w 0x187c13a4009928e 0x5a463c40118186 0xa841668f790022 0x1e46dc8e450f0a))) (q (q (w 0x190400b807f0082 0x339400380010276 0x3dec4d5895d0012 0x251c012800d004e) (w 0x5a004c00b00ae 0x1c004802502a6 0x1a004c347000f 0xabc003400d87be)) (q (w 0x5e15c80068023 0x1a012c609000d 0x67c00340278342 0xd60ce80068067) (w 0x1a022c199000d 0x63c0034047876e 0x1460c38006809b 0x1a02bc195000d)))) (q (q (q (w 0xf94003405d877a 0x1a61e1800680cf 0x1a036c351000d 0xf6c003403d807a) (w 0x2361f1800680f7 0x1a048c663000d 0x2c1c00340938cce 0x26e6238006812f)) (q (w 0x1a04fc16f000d 0x32ac00340a5984a 0x2a61198006814f 0x1a056c0cb000d) (w 0x4bc00340af9c0a 0x2ce09a80068163 0x1a05bc139000d 0x1ed400340bb827a))) (q (q (w 0xde01b8006817f 0x1a061c2a9000d 0x183c00340c5827e 0x32634e8006818f) (w 0x1a065c143000d 0x39c00340cd81ca 0x34e0a3800681a3 0x1a06ac751000d)) (q (w 0x9cc00340d98646 0x396140800681bf 0x1a017c02f000d 0x2f2c00340e78292) (w 0x3b6796800681d7 0x1a07ac35f000d 0x55400340f78aae 0x3e607c800681f7))))) (q (q (q (q (w 0x1a089c501000d 0x56400341018202 0x2ae0558006822f 0x1a035c06b000d) (w 0x1444003411b973e 0x47e1318006823b 0x1a082c105000d 0x5b400341218796)) (q (w 0xe00180068247 0xb2a003c03f000d 0xfe03381050b26 0x19ac01280150205) (w 0x1642da805f0ad6 0x8c4a340159912 0x2d200ac0151912 0x42405080f3003a))) (q (q (w 0xe7c036856a803b 0x8e02c80150b6a 0x8c04ec03d0139 0x4ac3a040a1802a) (w 0x1a406980330d1e 0x1f3a019c0150142 0x46c086815b00ee 0x20dc40a8121004e)) (q (w 0x2a434786d9118a 0x30c06580730066 0x8c0508119071e 0x4340ad4033802a) (w 0x27c01986d280d3 0x5402c85b50046 0x643b940158016 0x5603c80148033)))) (q (q (q (w 0x8e052803d1d35 0x33043c084990b7d 0x10c47e5859908b2 0xf1429f8e831136) (w 0x1e0c14281b101d6 0x13b400180750002 0x16d464486110f6e 0x8c6f5811900b2)) (q (w 0x262011c015128e 0x108a019c08916aa 0x8c64486d7008e 0x5408c80590b6a) (w 0x1e4394800b128e 0xf60e681da8047 0x6408b811d01f5 0x1b424f812b0102))) (q (q (w 0x66011839f01a2 0x3e007808d0161 0xdec3e7806901b5 0x2340b2805d0756) (w 0x3aec26584590242 0x1b64749883711ee 0x27406580590d1e 0x541c78385001e)) (q (w 0x1e401180190232 0x122007c00b0da6 0x64007806d00b2 0x852007c0ab0046) (w 0xfc05340158052 0x8e03986e08033 0x3a47c1838f000d 0x16dc04b814516aa)))))) (q (q (q (q (q (w 0x1df2014c00f0166 0x4404d8625060a 0x460598f8302e2 0x17436c83c50dd9) (w 0x5c06d811506f6 0x1cc0148011000a 0x32247e6800f0166 0x3c01c8ddd073e)) (q (w 0xa601c800e8023 0x1b1a006c00d0b71 0x23431481cf064a 0x1f3c1c783851d76) (w 0x8c34783030612 0x460078c890022 0x1cbc090896f1909 0x87c1ff8ebb02ca))) (q (q (w 0x4401cc38f070a 0x322401180950d1e 0x37741cf86d9001e 0xf201fc3790023) (w 0xec11e8067009a 0x248418580388077 0x444281803a8073 0xe4420c807109b6)) (q (w 0x10c0398065001a 0x19f40078c890166 0x21c3e7801100be 0xfc01180390106) (w 0x1a3c00780b30e82 0xbdc0088c890086 0x2c6ee839f0022 0x1a7c0468c62801b)))) (q (q (q (w 0x2bc08f803302e2 0x2cc09d8db10e36 0x3c644807f021e 0x35c1274011801a) (w 0x90c0648019002e 0x4ec1c8871b0116 0x1fc087800d01c6 0x35c0374017801e)) (q (w 0xd40288bc50486 0x4ec1c88017008a 0x3c0088c8901c6 0x1ac4644011801a) (w 0x181c0598bc4802f 0x3224021800f0276 0x2f12011c00d0022 0x10c011804500ae))) (q (q (w 0xe7c00680111912 0x37400a80168023 0x560fe808f0146 0x195a00bc0410021) (w 0xa4435580630182 0x4ec38d8703005a 0x2dc089800706ea 0x1e006800f019a)) (q (w 0x2140458d010201 0x1c00281370216 0x5c64480110032 0x36a002c00d001e) (w 0x3c062800d0276 0x214015801e800f 0x3c0628007026e 0x322400b8005001a))))) (q (q (q (q (w 0x1417b8010800b 0x18a436381ce800b 0x359c083400782e2 0x35c06787110d62) (w 0xc41bf8009008e 0x1140ab8035003e 0x2609d805706ea 0xe44003832b0485)) (q (w 0x144008800902e2 0x11c06b806f0852 0xd400f803106fe 0x15c1ba804502ae) (w 0x3224002800d0276 0x1e00d800580b6 0xadc20d4009928e 0x59405f400d9062))) (q (q (w 0x2542c3821f053a 0xc2c00280d1001a 0x17647bd893f001e 0x4540b280d8801b) (w 0x3440078f5703ca 0x3440078095000a 0x1040064011800a 0x22f2003c0070012)) (q (w 0x3674210853f0cda 0x1400786210b5e 0xc2c0308294801b 0x25400281530006) (w 0x17644a38e83001e 0x54c0a740179e86 0x285400cc005001e 0x3dea00bc0170bb2)))) (q (q (q (w 0x254006845702a6 0x1d5400280d1001e 0x444a487750dfa 0x1c006c8bf118e) (w 0x27a00fc5d9002e 0x3a011c0050b6a 0xf141fd402b9342 0x15ac02a80ed01ce)) (q (w 0x1fc06f8db90122 0x1b400780fd0006 0x7c015802d800a 0x1c00889490e5e) (w 0x8fa003c5d9002e 0x1e00385d90032 0x444a4872f0055 0x6607c8214802f))) (q (q (w 0x5c401a80010509 0x1c09d80f501b2 0x7e7bd80051e86 0x54a004c0090051) (w 0x251c0048029800a 0x25bc14e85e48013 0x9c413e872f0246 0xc51680931342)) (q (w 0xdc007813b01c2 0x1c00280f700da 0xaaa00fc009003e 0x4ec04985b5051e) (w 0x14004806d000e 0x5200fc01f0057 0x1c00f821500a2 0x10401540078012))))))) (q (q (q (q (q (w 0x261bc8007800e 0x1c24f80d11e85 0x3ac21a4015800a 0x345200fc57d0b06) (w 0x280c1e28783039a 0xc2c3948431003e 0x4c29f8551002a 0x18443db80ff0042)) (q (w 0x3c003849f01a2 0x242da866b0006 0x3444a34009800a 0x240028007093e) (w 0x13a003c00705ee 0x14c3db81a70a4e 0x19ac11286330096 0x17640034009800a))) (q (q (w 0x1e00381fd0032 0x14039801b128d 0x3ef40874015800e 0x1423f8073001e) (w 0x4a00ac015000e 0x1edc24b8021028a 0x18cc03d87830dea 0x1c23f86370b6a)) (q (w 0x1c00a855b000a 0x35431286f4800f 0x141cb852d074a 0x25dc4284013800e) (w 0x4540bc857d0e7e 0x661c88006802b 0x3c4081801509a1 0x13ec0568007001e)))) (q (q (q (w 0x119405a4015800a 0x2e400a807d0aa6 0x1c00284fb0006 0xfdc2aa80128007) (w 0x251c009c007000a 0x6e00b8f7a802b 0x3ce418585d717bd 0x20a44188837107e)) (q (w 0x3dc00c82c70036 0x1400a80d1093e 0x560058041001e 0x16d400285db0f6d) (w 0x59c03a4019802a 0x1c00287b70aaa 0x1400480748037 0x16d400d8015000e))) (q (q (w 0x264a380150032 0x14068849f0019 0x3400b802c801b 0x444a4872f093e) (w 0x54004800501a2 0x8fc00a8022801b 0x260058009001a 0x17c05d81250475)) (q (w 0x1c002800f006a 0x4c2da810f0036 0x251c004800f00fe 0xbdc4a38029001b) (w 0x57c05e400d801a 0x7fc072802f01de 0x3641c8804500ae 0x14004800d024e))))) (q (q (q (w 0x1c5c0524009800e 0x360048005004e 0x2400389ff1d7d 0x139404d8ebe8023) (w 0x2c00280410006 0x92001c0070012 0x342b5801d025a 0x19ac03d800709f6)) (q (w 0x251a005c009000a 0x3c001810f02a6 0x24002847f00e6 0x31c00080108007) (w 0x1c0028003045e 0x251a000c00900f6 0x2c03982f70036 0x2400083790b6a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3943,(R u1 Z9 1),(R u1 Z9 1)⟩,Z779,(R u92 Z1643 92),Z2733⟩,⟨⟨(R Z298 u66 66),Z4029,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z966 u115 115),(R u34 Z1917 34),(R u126 Z3003 126)⟩,⟨⟨Z462,(R Z4134 u112 112),Z462,Z462⟩,(R Z1181 u95 95),Z2109,Z3467⟩,⟨Z643,(R u92 Z1421 92),Z2331,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3962,(R u65 Z116 65),(R u65 Z116 65)⟩,Z795,Z1746,Z2783⟩,⟨⟨Z332,Z4048,Z332,Z332⟩,Z1038,Z1971,(R u92 Z3117 92)⟩,⟨⟨Z541,(R Z4154 u115 115),Z541,Z541⟩,Z1216,(R u98 Z2161 98),Z3591⟩,⟨Z664,(R u92 Z1441 92),(R u127 (R u107 Z2425 107) 127),Z3831⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3982,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z828 u112 112),(R u98 Z1828 98),Z2872⟩,⟨⟨Z353,Z4071,Z353,Z353⟩,Z1076,Z2009,Z3319⟩,⟨Z565,Z1248,Z2235,Z3635⟩,⟨Z702,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3902⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4008,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z903 82),Z1881,Z2932⟩,⟨⟨(R u1 Z420 1),(R Z4105 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1132,Z2047,Z3399⟩,⟨(R u92 Z611 92),(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3706⟩,⟨Z735,Z1534,Z2671,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,Z783,(R u34 (R u1 Z1666 1) 34),(R Z2747 u125 125)⟩,⟨⟨Z309,Z4034,Z309,Z309⟩,(R u18 Z974 18),(R u98 Z1932 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z486,(R Z4138 u112 112),Z486,Z486⟩,Z1190,(R u34 Z2126 34),Z3495⟩,⟨Z648,(R u92 Z1426 92),(R Z2354 u62 62),Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,Z805,(R u107 Z1781 107),(R u126 Z2794 126)⟩,⟨⟨Z336,Z4055,Z336,Z336⟩,Z1052,(R (R Z1984 u47 47) u55 55),(R u126 Z3222 126)⟩,⟨⟨(R u107 Z545 107),Z4159,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1223,(R u107 Z2200 107),Z3602⟩,⟨Z668,Z1447,(R (R Z2456 u47 47) u64 64),Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3987,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z391,Z4075,Z391,Z391⟩,(R u82 Z1103 82),Z2016,Z3327⟩,⟨(R Z590 u28 28),Z1265,Z2242,Z3642⟩,⟨Z707,Z1502,(R u59 Z2596 59),Z3908⟩⟩,⟨⟨⟨Z261,Z4012,Z261,Z261⟩,(R u82 Z910 82),Z1888,Z2958⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2059 u112 112),Z3434⟩,⟨Z620,(R u82 Z1323 82),Z2306,Z3735⟩,⟨Z752,(R u126 Z1539 126),Z2693,Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3953,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z787,(R u34 (R Z1729 u2 2) 34),(R Z2752 u125 125)⟩,⟨⟨Z317,Z4040,Z317,Z317⟩,(R u92 (R u82 Z1007 82) 92),(R u98 Z1942 98),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R Z509 u66 66),Z4144,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1200,(R u98 Z2145 98),Z3536⟩,⟨Z653,(R u92 Z1430 92),Z2364,Z3806⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3972 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z811,(R u34 Z1801 34),(R u127 Z2834 127)⟩,⟨⟨Z343,Z4060,Z343,Z343⟩,Z1059,Z1996,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z550,Z4165,Z550,Z550⟩,Z1228,(R u107 Z2211 107),Z3615⟩,⟨Z680,(R (R Z1471 u31 31) u61 61),Z2488,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3994,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 (R u65 Z864 65) 82),Z1850,(R Z2907 u128 128)⟩,⟨⟨Z402,Z4083,Z402,Z402⟩,(R u82 Z1113 82),Z2025,Z3339⟩,⟨(R u92 Z597 92),Z1274,(R u107 Z2257 107),Z3680⟩,⟨Z715,(R Z1525 u62 62),(R u59 Z2614 59),Z3913⟩⟩,⟨⟨⟨Z277,Z4018,Z277,Z277⟩,Z917,Z1898,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),(R Z4124 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1167,Z2083,Z3452⟩,⟨Z628,(R u82 Z1331 82),(R Z2323 u125 125),Z3745⟩,⟨(R Z771 u95 95),(R u126 Z1545 126),Z2700,(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3957,(R u1 Z101 1),(R u1 Z101 1)⟩,Z791,(R u98 Z1739 98),(R Z2778 u62 62)⟩,⟨⟨Z328,(R Z4044 u115 115),Z328,Z328⟩,(R u92 (R u82 Z1011 82) 92),(R u98 Z1949 98),(R u59 Z3079 59)⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,Z1212,(R u98 Z2154 98),Z3543⟩,⟨Z658,(R u92 Z1437 92),(R Z2377 u112 112),Z3823⟩⟩,⟨⟨⟨Z172,Z3976,Z172,Z172⟩,Z820,(R u34 Z1813 34),(R u127 Z2847 127)⟩,⟨⟨Z347,Z4065,Z347,Z347⟩,Z1069,Z2005,(R u127 Z3260 127)⟩,⟨(R u107 Z556 107),Z1234,(R (R u107 Z2220 107) u123 123),Z3619⟩,⟨Z694,Z1481,(R u34 (R u18 Z2551 18) 34),Z3897⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4004,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z890 18),Z1866,Z2912⟩,⟨⟨Z406,Z4095,Z406,Z406⟩,(R u82 Z1120 82),Z2040,Z3375⟩,⟨(R u92 Z605 92),Z1285,Z2269,Z3688⟩,⟨Z721,Z1529,Z2653,Z3918⟩⟩,⟨⟨⟨Z288,Z4024,Z288,Z288⟩,Z948,Z1905,Z2994⟩,⟨⟨(R u65 Z452 65),Z4128,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1176 u95 95),(R u107 Z2094 107),Z3462⟩,⟨Z633,(R u92 Z1369 92),(R Z2327 u125 125),Z3760⟩,⟨(R Z775 u95 95),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3944,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z780,(R u92 Z1644 92),Z2736⟩,⟨⟨Z300,Z4030,Z300,Z300⟩,(R Z967 u115 115),(R u34 Z1918 34),(R u126 Z3004 126)⟩,⟨⟨Z471,(R (R Z4135 u112 112) u115 115),Z471,Z471⟩,Z1182,(R Z2115 u97 97),Z3488⟩,⟨Z645,(R u92 Z1423 92),Z2333,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3963,(R u65 Z117 65),(R u65 Z117 65)⟩,Z796,(R Z1768 u43 43),(R u126 Z2787 126)⟩,⟨⟨Z333,Z4050,Z333,Z333⟩,Z1039,(R (R Z1979 u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u107 Z542 107),(R Z4155 u115 115),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1217,Z2166,Z3595⟩,⟨Z665,(R u92 Z1442 92),(R u127 (R u107 Z2427 107) 127),Z3832⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3983,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z829 u112 112),(R u98 Z1829 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z377,Z4072,Z377,Z377⟩,(R u18 Z1077 18),Z2010,Z3321⟩,⟨Z569,Z1254,Z2236,Z3637⟩,⟨Z704,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3903⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4009,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z906 82),Z1882,Z2946⟩,⟨⟨(R u1 Z421 1),Z4106,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1151 u31 31) u55 55),Z2053,Z3405⟩,⟨Z613,(R Z1311 u28 28),(R (R Z2299 u47 47) u61 61),Z3726⟩,⟨(R (R Z747 u31 31) u47 47),(R u126 Z1535 126),Z2690,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3949,(R u65 Z28 65),(R u65 Z28 65)⟩,Z784,(R u34 (R u1 Z1668 1) 34),(R Z2748 u125 125)⟩,⟨⟨Z310,Z4035,Z310,Z310⟩,(R u18 Z982 18),(R u98 Z1936 98),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z489,(R Z4139 u112 112),Z489,Z489⟩,Z1191,(R u34 Z2128 34),Z3496⟩,⟨Z650,(R u92 Z1427 92),(R u126 Z2361 126),Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3967,(R u65 Z127 65),(R u65 Z127 65)⟩,Z806,(R u107 Z1790 107),Z2795⟩,⟨⟨Z340,(R Z4056 u112 112),Z340,Z340⟩,Z1053,Z1987,(R u126 Z3223 126)⟩,⟨⟨Z546,Z4160,Z546,Z546⟩,Z1224,(R u107 Z2205 107),Z3604⟩,⟨Z669,Z1455,(R (R Z2458 u47 47) u64 64),Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3988,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2886⟩,⟨⟨Z398,Z4076,Z398,Z398⟩,(R u82 Z1107 82),Z2019,Z3328⟩,⟨(R Z591 u28 28),Z1267,(R Z2247 u43 43),Z3644⟩,⟨Z709,Z1503,(R u59 Z2602 59),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4013,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z912 82),Z1892,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1158,(R Z2063 u112 112),Z3439⟩,⟨Z621,(R u92 (R u82 Z1325 82) 92),Z2307,Z3738⟩,⟨Z754,Z1540,(R Z2695 u115 115),Z3930⟩⟩⟩,⟨⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z788,(R u98 Z1735 98),Z2753⟩,⟨⟨Z318,(R Z4041 u112 112),Z318,Z318⟩,(R u82 Z1008 82),(R u98 Z1943 98),(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R Z511 u66 66),Z4145,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1202,(R u98 Z2148 98),Z3538⟩,⟨Z654,(R u92 Z1432 92),(R u126 Z2365 126),Z3808⟩⟩,⟨⟨⟨Z139,Z3973,Z139,Z139⟩,Z814,(R u34 Z1803 34),(R u127 Z2840 127)⟩,⟨⟨Z344,Z4061,Z344,Z344⟩,Z1063,Z1997,(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨(R u107 Z551 107),Z1229,(R u107 Z2214 107),Z3616⟩,⟨Z681,(R (R Z1473 u31 31) u61 61),Z2512,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3997,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 (R u65 Z866 65) 82),Z1852,(R Z2909 u128 128)⟩,⟨⟨Z403,(R Z4085 u112 112),Z403,Z403⟩,(R u82 Z1114 82),Z2028,Z3341⟩,⟨(R u92 Z599 92),Z1277,(R u107 Z2258 107),Z3682⟩,⟨Z718,(R Z1526 u62 62),(R Z2617 u55 55),Z3914⟩⟩,⟨⟨⟨Z281,Z4019,Z281,Z281⟩,Z924,(R Z1900 u97 97),Z2965⟩,⟨⟨(R u65 Z447 65),Z4125,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1168,(R Z2088 u43 43),Z3456⟩,⟨Z630,(R u82 Z1332 82),Z2324,Z3756⟩,⟨Z772,(R u126 Z1546 126),Z2707,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3958,(R u1 Z102 1),(R u1 Z102 1)⟩,Z792,(R u98 Z1740 98),(R Z2779 u62 62)⟩,⟨⟨Z329,Z4045,Z329,Z329⟩,(R u82 Z1012 82),(R u98 Z1950 98),(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z518,Z4149,Z518,Z518⟩,Z1213,(R u98 Z2157 98),Z3553⟩,⟨Z659,(R u92 Z1438 92),(R u127 (R u107 Z2420 107) 127),Z3826⟩⟩,⟨⟨⟨Z184,Z3977,Z184,Z184⟩,(R Z825 u112 112),(R u34 Z1814 34),(R u127 Z2852 127)⟩,⟨⟨Z348,Z4067,Z348,Z348⟩,Z1070,Z2006,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R u107 Z557 107),Z1235,(R (R u107 Z2221 107) u123 123),Z3620⟩,⟨Z695,Z1490,(R u34 (R u18 Z2557 18) 34),Z3899⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4005 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 (R Z900 u2 2) 18),Z1867,(R u59 Z2926 59)⟩,⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1121 82),Z2041,Z3382⟩,⟨(R u92 Z607 92),Z1286,(R Z2275 u112 112),Z3690⟩,⟨Z722,(R u126 Z1530 126),Z2654,Z3919⟩⟩,⟨⟨⟨Z289,(R Z4025 u112 112),Z289,Z289⟩,Z949,(R u34 Z1906 34),Z2995⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,(R Z1177 u95 95),(R u107 Z2102 107),Z3463⟩,⟨Z634,(R u92 Z1370 92),(R Z2328 u125 125),Z3761⟩,⟨(R Z776 u95 95),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3945,(R u65 Z24 65),(R u65 Z24 65)⟩,Z781,(R (R Z1656 u95 95) u128 128),Z2738⟩,⟨⟨Z302,Z4031,Z302,Z302⟩,Z970,(R u34 Z1922 34),(R u126 Z3010 126)⟩,⟨⟨Z472,(R Z4136 u112 112),Z472,Z472⟩,Z1184,Z2117,Z3489⟩,⟨Z646,(R u92 Z1424 92),Z2342,Z3784⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,Z797,(R Z1770 u43 43),(R u126 Z2788 126)⟩,⟨⟨Z334,Z4051,Z334,Z334⟩,Z1048,(R (R Z1982 u47 47) u55 55),(R u126 Z3220 126)⟩,⟨⟨Z543,(R Z4156 u115 115),Z543,Z543⟩,Z1218,(R u107 Z2197 107),Z3596⟩,⟨Z666,(R u92 Z1444 92),(R u127 Z2428 127),Z3842⟩⟩,⟨⟨⟨Z194,Z3984,Z194,Z194⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z378,(R Z4073 u115 115),Z378,Z378⟩,(R u18 Z1083 18),Z2011,Z3323⟩,⟨Z574,Z1259,Z2240,Z3639⟩,⟨Z705,Z1500,(R u98 (R u82 Z2586 82) 98),Z3904⟩⟩,⟨⟨⟨Z244,Z4010,Z244,Z244⟩,(R u82 Z907 82),Z1886,Z2947⟩,⟨⟨(R u1 Z426 1),Z4107,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1153 u31 31) u55 55),Z2056,Z3424⟩,⟨Z618,(R u92 (R u82 Z1316 82) 92),(R (R Z2300 u47 47) u61 61),Z3729⟩,⟨(R (R Z748 u31 31) u47 47),(R u126 Z1536 126),Z2691,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3951,(R u65 Z29 65),(R u65 Z29 65)⟩,Z785,(R u34 (R u1 Z1669 1) 34),(R Z2750 u125 125)⟩,⟨⟨Z314,Z4036,Z314,Z314⟩,(R u82 Z997 82),(R u98 Z1937 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z497,(R Z4141 u115 115),Z497,Z497⟩,Z1192,(R u34 Z2132 34),Z3500⟩,⟨Z651,(R u92 Z1428 92),Z2362,Z3801⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3969,(R u65 Z128 65),(R u65 Z128 65)⟩,Z808,(R (R Z1795 u97 97) u115 115),(R u126 Z2799 126)⟩,⟨⟨Z341,Z4058,Z341,Z341⟩,Z1057,Z1988,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u107 Z547 107),Z4162,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1225,(R u107 Z2207 107),Z3613⟩,⟨Z670,(R (R Z1469 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3991,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z2897⟩,⟨⟨Z400,Z4077,Z400,Z400⟩,(R u82 Z1108 82),Z2020,Z3335⟩,⟨(R u92 Z594 92),Z1268,(R u107 Z2252 107),Z3651⟩,⟨Z711,Z1506,(R u59 Z2603 59),Z3911⟩⟩,⟨⟨⟨Z275,Z4014,Z275,Z275⟩,(R u82 Z914 82),Z1893,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4111,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1159,Z2064,Z3445⟩,⟨Z622,(R u92 (R u82 Z1328 82) 92),Z2309,Z3739⟩,⟨Z759,(R u126 Z1541 126),(R Z2696 u115 115),(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3955 u115 115),(R u1 Z89 1),(R u1 Z89 1)⟩,Z789,(R u98 Z1736 98),Z2756⟩,⟨⟨Z320,Z4042,Z320,Z320⟩,(R u82 Z1009 82),(R u98 Z1944 98),Z3071⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,Z1210,(R u98 Z2151 98),Z3540⟩,⟨Z656,(R u92 Z1433 92),(R u126 Z2374 126),Z3813⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,Z815,(R u34 Z1810 34),(R u127 Z2841 127)⟩,⟨⟨Z345,Z4062,Z345,Z345⟩,Z1064,Z2000,(R u126 (R Z3228 u125 125) 126)⟩,⟨(R u107 Z554 107),Z1230,(R (R u107 Z2217 107) u123 123),Z3617⟩,⟨Z690,Z1478,(R (R Z2537 u97 97) u115 115),Z3895⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z886 18),Z1854,(R Z2910 u128 128)⟩,⟨⟨Z404,(R Z4091 u115 115),Z404,Z404⟩,(R u82 Z1115 82),Z2031,Z3351⟩,⟨(R u92 Z603 92),Z1280,(R u107 Z2259 107),Z3684⟩,⟨Z719,Z1527,Z2647,Z3915⟩⟩,⟨⟨⟨Z282,Z4020,Z282,Z282⟩,Z935,(R Z1901 u97 97),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z449 65),Z4126,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1171,(R u107 Z2091 107),Z3458⟩,⟨Z631,Z1341,(R Z2325 u125 125),Z3758⟩,⟨(R Z773 u95 95),Z1547,Z2710,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3959,(R u1 Z103 1),(R u1 Z103 1)⟩,Z793,(R u98 Z1742 98),(R u126 Z2781 126)⟩,⟨⟨Z330,Z4046,Z330,Z330⟩,Z1023,Z1955,(R u92 Z3112 92)⟩,⟨⟨(R Z536 u43 43),Z4150,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1214,(R u98 Z2158 98),Z3568⟩,⟨Z660,(R u92 Z1439 92),(R u127 Z2422 127),Z3829⟩⟩,⟨⟨⟨Z185,Z3978,Z185,Z185⟩,(R Z826 u112 112),(R u98 Z1826 98),(R Z2855 u115 115)⟩,⟨⟨Z349,Z4069,Z349,Z349⟩,Z1072,Z2007,Z3317⟩,⟨(R u107 Z558 107),Z1242,(R (R u107 Z2222 107) u123 123),Z3632⟩,⟨Z700,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3900⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4006 u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z901 82),Z1877,(R u59 Z2927 59)⟩,⟨⟨(R u1 Z411 1),Z4099,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1126,Z2043,Z3395⟩,⟨(R u92 Z608 92),Z1288,Z2276,Z3697⟩,⟨Z723,Z1532,Z2664,Z3921⟩⟩,⟨⟨⟨Z293,Z4027,Z293,Z293⟩,Z951,(R u34 Z1910 34),(R u126 Z2997 126)⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,(R Z1179 u95 95),(R u107 Z2103 107),Z3464⟩,⟨Z637,(R u92 Z1375 92),Z2329,Z3762⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,Z782,(R u34 (R u1 Z1663 1) 34),Z2739⟩,⟨⟨Z308,Z4032,Z308,Z308⟩,(R u18 Z971 18),(R u34 Z1923 34),Z3015⟩,⟨⟨Z475,(R Z4137 u112 112),Z475,Z475⟩,Z1187,(R u34 Z2119 34),Z3493⟩,⟨Z647,(R u92 Z1425 92),Z2344,Z3793⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3965,(R u65 Z125 65),(R u65 Z125 65)⟩,Z804,(R u107 Z1777 107),(R u126 Z2793 126)⟩,⟨⟨Z335,Z4053,Z335,Z335⟩,Z1051,(R (R Z1983 u47 47) u55 55),(R u126 Z3221 126)⟩,⟨⟨Z544,Z4158,Z544,Z544⟩,Z1222,(R u107 Z2198 107),Z3601⟩,⟨Z667,(R u92 Z1446 92),Z2446,Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3986,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z383,Z4074,Z383,Z383⟩,(R u18 Z1087 18),Z2013,Z3325⟩,⟨(R Z588 u28 28),Z1262,Z2241,Z3641⟩,⟨Z706,Z1501,(R u98 (R u82 Z2587 82) 98),Z3906⟩⟩,⟨⟨⟨Z249,Z4011,Z249,Z249⟩,(R u82 Z909 82),Z1887,Z2948⟩,⟨⟨Z429,(R Z4108 u115 115),Z429,Z429⟩,(R (R Z1154 u31 31) u55 55),(R Z2058 u112 112),Z3427⟩,⟨Z619,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨(R (R Z749 u31 31) u47 47),Z1538,Z2692,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3952 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z786,(R u34 Z1723 34),(R Z2751 u125 125)⟩,⟨⟨Z315,Z4038,Z315,Z315⟩,(R u92 (R u82 Z998 82) 92),(R u98 Z1938 98),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z498,(R Z4142 u115 115),Z498,Z498⟩,Z1197,(R u34 Z2135 34),Z3524⟩,⟨Z652,(R u92 Z1429 92),(R u126 Z2363 126),Z3803⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3971,(R u65 Z129 65),(R u65 Z129 65)⟩,Z809,Z1799,Z2802⟩,⟨⟨Z342,(R Z4059 u115 115),Z342,Z342⟩,Z1058,Z1994,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u107 Z548 107),Z4163,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1227,(R u107 Z2209 107),Z3614⟩,⟨Z671,(R (R Z1470 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3993,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),(R Z2906 u128 128)⟩,⟨⟨Z401,Z4079,Z401,Z401⟩,(R u82 Z1109 82),Z2021,Z3337⟩,⟨Z595,Z1273,(R u107 Z2253 107),Z3670⟩,⟨Z713,Z1512,(R u59 Z2609 59),(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z276,Z4017,Z276,Z276⟩,(R u82 (R Z916 u66 66) 82),Z1894,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1165,Z2070,Z3446⟩,⟨Z625,(R u92 (R u82 Z1329 82) 92),Z2311,Z3741⟩,⟨Z761,(R u126 Z1542 126),(R Z2697 u115 115),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,Z790,(R u98 Z1737 98),Z2757⟩,⟨⟨Z323,Z4043,Z323,Z323⟩,(R u92 (R u82 Z1010 82) 92),(R u98 Z1948 98),(R u59 Z3074 59)⟩,⟨⟨Z513,Z4147,Z513,Z513⟩,Z1211,(R u98 Z2152 98),Z3542⟩,⟨Z657,(R u92 Z1436 92),(R u126 Z2375 126),Z3817⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z3975 u115 115),(R Z164 u2 2),(R Z164 u2 2)⟩,Z817,(R u34 Z1812 34),(R u127 Z2846 127)⟩,⟨⟨Z346,Z4063,Z346,Z346⟩,Z1065,Z2003,(R (R u126 Z3229 126) u128 128)⟩,⟨Z555,Z1231,(R (R u107 Z2219 107) u123 123),Z3618⟩,⟨Z693,Z1479,(R (R Z2538 u97 97) u115 115),Z3896⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4000 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z887 18),Z1855,(R Z2911 u128 128)⟩,⟨⟨Z405,Z4093,Z405,Z405⟩,(R u82 Z1119 82),Z2034,Z3352⟩,⟨Z604,Z1282,Z2265,Z3686⟩,⟨Z720,Z1528,Z2652,Z3916⟩⟩,⟨⟨⟨Z287,Z4022,Z287,Z287⟩,Z941,(R Z1903 u97 97),(R u126 Z2992 126)⟩,⟨⟨(R u65 Z450 65),(R Z4127 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1174,(R u107 Z2093 107),Z3460⟩,⟨Z632,(R u59 Z1361 59),(R Z2326 u125 125),Z3759⟩,⟨(R Z774 u95 95),Z1606,(R (R Z2721 u55 55) u61 61),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3961,(R u65 Z115 65),(R u65 Z115 65)⟩,Z794,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782⟩,⟨⟨Z331,Z4047,Z331,Z331⟩,Z1027,Z1958,(R u92 Z3113 92)⟩,⟨⟨Z539,(R Z4153 u115 115),Z539,Z539⟩,Z1215,(R u98 Z2160 98),Z3589⟩,⟨Z663,(R u92 Z1440 92),(R u127 Z2424 127),Z3830⟩⟩,⟨⟨⟨Z186,Z3979,Z186,Z186⟩,(R Z827 u112 112),(R u98 Z1827 98),Z2859⟩,⟨⟨Z352,(R Z4070 u112 112),Z352,Z352⟩,Z1074,Z2008,Z3318⟩,⟨Z559,Z1245,Z2223,Z3633⟩,⟨Z701,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3901⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4007,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z902 82),Z1880,(R u59 Z2928 59)⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1129,Z2044,Z3397⟩,⟨(R u92 Z610 92),(R u18 Z1293 18),Z2285,Z3703⟩,⟨Z724,(R u126 Z1533 126),Z2665,Z3922⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4028 u115 115),(R Z296 u66 66),(R Z296 u66 66)⟩,Z960,(R u34 Z1916 34),(R u126 Z2998 126)⟩,⟨⟨Z460,Z4131,Z460,Z460⟩,(R Z1180 u95 95),(R u107 Z2106 107),Z3465⟩,⟨Z638,(R (R Z1393 u95 95) u123 123),Z2330,Z3763⟩,⟨Z778,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2727,Z3942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
