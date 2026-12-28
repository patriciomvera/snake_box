import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2568089 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3178861) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 127007083520135) (lf 62129722712109)) (node (node (lf 792721505079361672) (lf 133051108442136) (lf 792721505079361672) (lf 792721505079361672)) (lf 1080969475564863656) (lf 7583965257) (lf 112434676543674628493180980)) (node (node (lf 119307280507029) (lf 15369420854) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136309) (lf 66526426882121) (lf 3187075)) (node (node (lf 2214830105) (lf 131957099724906) (lf 2214830105) (lf 2214830105)) (lf 106115557187757) (lf 1876069) (lf 3473723))) (node (node (node (lf 11208417415) (lf 3342709) (lf 11208417415) (lf 11208417415)) (lf 129204227498123) (lf 15638077641) (lf 139104396091565)) (node (node (lf 12013707411) (lf 133051376877596) (lf 12013707411) (lf 12013707411)) (lf 133603213615283) (lf 118211795902611) (lf 9298276040562678857908)) (node (node (lf 32437539397651) (lf 136351925076026) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297269) (lf 1117012018828214424) (lf 3375385)) (node (lf 352291) (lf 9298023808194401697964) (lf 1612345298024710182) (lf 3293509))) (node (node (node (lf 5033385995) (lf 3506559) (lf 5033385995) (lf 5033385995)) (lf 12685025453) (lf 1679437) (lf 132507057856689)) (node (node (lf 17044108140563) (lf 16241279006) (lf 17044108140563) (lf 17044108140563)) (lf 4094074901) (lf 6241820693) (lf 1121530463204868280)) (node (node (lf 51129505521691) (lf 16107044931) (lf 51129505521691) (lf 51129505521691)) (lf 32439015923739) (lf 8389369885) (lf 3227941)) (node (lf 1482925) (lf 12953559201) (lf 108807751456828358694338600) (lf 3293523))) (node (node (node (lf 918828891648401546) (lf 138548129792016) (lf 918828891648401546) (lf 918828891648401546)) (lf 4362477585) (lf 14832738445) (lf 134706483716307)) (node (node (lf 100615582834823) (lf 15436374118) (lf 100615582834823) (lf 100615582834823)) (lf 31339772698647) (lf 12617996333166656897094) (lf 139104597278908)) (node (node (lf 8117414157133615890572) (lf 15436914790) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026805) (lf 6241853473) (lf 3309875)) (node (lf 819747502366670982) (lf 1876169) (lf 1630362445917470794) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 1646665) (lf 68727060930605)) (node (node (lf 936845490254913672) (lf 10469269532) (lf 936845490254913672) (lf 936845490254913672)) (lf 63225878454323) (lf 132505178579089) (lf 136905641320629)) (node (node (lf 119307280490633) (lf 136351656640566) (lf 119307280490633) (lf 119307280490633)) (lf 31339772715033) (lf 8120901705) (lf 3285391)) (node (node (lf 35736342700049) (lf 136355548954736) (lf 35736342700049) (lf 35736342700049)) (lf 139100906021045) (lf 958565) (lf 3326269))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 15638012041) (lf 9298226494919463764140)) (node (node (lf 14161207443) (lf 1335326) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 14430134419) (lf 66527500640313)) (node (node (lf 10404098780955983101962) (lf 117660629778496) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 136901614297241) (lf 14161633435) (lf 3244315)) (node (lf 1400995) (lf 1532087) (lf 127558852821158) (lf 3342663))) (node (node (node (lf 11476885643) (lf 9663922192) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 6241787981) (lf 132506990739632)) (node (node (lf 30238247673863) (lf 12215148598) (lf 30238247673863) (lf 30238247673863)) (lf 12148170901) (lf 14295916693) (lf 68727329235005)) (node (node (lf 85837127663781805736280084) (lf 827470) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414162721943142426) (lf 16980353229) (lf 3162407)) (node (lf 1368103) (lf 106115557171377) (lf 132506789404841) (lf 3490135))) (node (node (node (lf 253963) (lf 10939990040) (lf 253963) (lf 253963)) (lf 62126769446957) (lf 5436465223) (lf 134156727894226)) (node (node (lf 118209782145159) (lf 16107462768) (lf 118209782145159) (lf 118209782145159)) (lf 1396146124410372118) (lf 119311441748167) (lf 25636634718)) (node (node (lf 10551960966121102983190) (lf 16108003440) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 33539064504349) (lf 12987084340327049003040) (lf 3424567)) (node (lf 3288670247) (lf 125358554317000) (lf 130307900334283) (lf 3457383)))) (node (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 5973352521) (lf 110016824881924623227781164)) (node (node (lf 3422740499) (lf 105563585773596) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 1728595) (lf 139104933028053)) (node (node (lf 7969714099905612644488) (lf 12482887738) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023605) (lf 119311441764505) (lf 3449251)) (node (node (lf 87045020344130017658339344) (lf 138555109113976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557138589) (lf 2007269) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 3375485) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 58829174300683) (lf 62129722695729)) (node (node (lf 7748434236364146507923) (lf 548894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929061901273685835922) (lf 1744981) (lf 13872528070709319761976)) (node (node (lf 102814874558603) (lf 128655746220096) (lf 102814874558603) (lf 102814874558603)) (lf 106115288604825) (lf 14765605018) (lf 3408159)) (node (lf 434217) (lf 35738222010401) (lf 66528037642343) (lf 3359055))) (node (node (node (lf 86321394720907) (lf 105562780467216) (lf 86321394720907) (lf 86321394720907)) (lf 401447) (lf 14027432139) (lf 1085497268139327664)) (node (node (lf 47832446984211) (lf 12886237248) (lf 47832446984211) (lf 47832446984211)) (lf 16443187381) (lf 16443482325) (lf 14020102025498824769596)) (node (node (lf 103914654638221) (lf 16107044942) (lf 103914654638221) (lf 103914654638221)) (lf 103916399648939) (lf 139103053652125) (lf 3309867)) (node (lf 3691307015) (lf 680003) (lf 136905372803241) (lf 3318163))) (node (node (node (lf 5301854215) (lf 10201096216) (lf 5301854215) (lf 5301854215)) (lf 106114751766673) (lf 5436465229) (lf 133605831098546)) (node (node (lf 1253401) (lf 16644333688) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 118761685827734) (lf 8658067521)) (node (node (lf 35736342749213) (lf 16644874360) (lf 35736342749213) (lf 35736342749213)) (lf 68723570860061) (lf 63229100089443) (lf 3178809)) (node (lf 3288670217) (lf 56630687899719) (lf 129758144512202) (lf 3211625)))) (node (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (lf 58827831861259) (lf 14564270279) (lf 139104127639757)) (node (node (lf 5570453523) (lf 15369207836) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 12470386349580669698066) (lf 9298276040563618513108)) (node (node (lf 7969822190145161560200) (lf 126456320278586) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94298575369917379513745432) (lf 136903762026649) (lf 3383707)) (node (lf 106113677861009) (lf 139101174472861) (lf 56631493189671) (lf 3547567))) (node (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (lf 11879686315) (lf 13758980235) (lf 13577380161132188991536)) (node (node (lf 117108525703317) (lf 1875998) (lf 117108525703317) (lf 117108525703317)) (lf 7852171315) (lf 6241853525) (lf 136905574121656)) (node (node (lf 12550627467) (lf 138551351017536) (lf 12550627467) (lf 12550627467)) (lf 7084382990303170461848) (lf 8389369941) (lf 3244321)) (node (lf 1482915) (lf 11806492703664571351072) (lf 66527500754985) (lf 3260753))) (node (node (node (lf 95118293082253) (lf 126453501706256) (lf 95118293082253) (lf 95118293082253)) (lf 4362477613) (lf 14832771277) (lf 1666395641519816786)) (node (node (lf 47832446984199) (lf 14362632278) (lf 47832446984199) (lf 47832446984199)) (lf 9002857885867424759956) (lf 1761367) (lf 139104664395965)) (node (node (lf 8117288054694580748428) (lf 15369683030) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12550824091) (lf 778271) (lf 3457327)) (node (lf 100616656707719) (lf 696397) (lf 8855486620552901755048) (lf 3490145))) (node (node (node (lf 97316510998665) (lf 15369175064) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607913) (lf 5436465169) (lf 66528306159669)) (node (node (lf 84628054252200188107210772) (lf 105565330604086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 828762948696850582) (lf 66526426882133) (lf 1056881)) (node (node (lf 35736342749201) (lf 131956831289446) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311901) (lf 133606435250403) (lf 3326265)) (node (lf 12416524455) (lf 98530627489893313900199942) (lf 1062978719843958954) (lf 3391851))))) (node (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 127008023044231) (lf 68726792478797)) (node (node (lf 936836693155217544) (lf 136349643374616) (lf 936836693155217544) (lf 936836693155217544)) (lf 1466419) (lf 5436416017) (lf 112434676557187076642734132)) (node (node (lf 101715094462601) (lf 126456051843126) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558569) (lf 8120901717) (lf 3195139)) (node (node (lf 35736342732817) (lf 136355146301546) (lf 35736342732817) (lf 35736342732817)) (lf 106115557187741) (lf 827491) (lf 3506491))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 14027399305) (lf 132507057627309)) (node (node (lf 14161191059) (lf 136349911810076) (lf 14161191059) (lf 14161191059)) (lf 133603213631667) (lf 16309199059) (lf 2039929)) (node (node (lf 32437539397643) (lf 138550948364346) (lf 32437539397643) (lf 32437539397643)) (lf 136902151184567) (lf 14832787659) (lf 3424537)) (node (lf 417827) (lf 9298010295745849426076) (lf 128108608643271) (lf 3342661))) (node (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 5436448843) (lf 132507057660081)) (node (node (lf 30238247673875) (lf 16643981342) (lf 30238247673875) (lf 30238247673875)) (lf 7852236853) (lf 14564368595) (lf 2072701)) (node (node (lf 51131384569883) (lf 16241279043) (lf 51131384569883) (lf 51131384569883)) (lf 1414163272303001642) (lf 12839492372788570325020) (lf 3260709)) (node (lf 1876141) (lf 12953526449) (lf 108807751488355205353373736) (lf 3342675))) (node (node (node (lf 918828892453707914) (lf 85772107743256) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583834161) (lf 15906480269) (lf 134706483716275)) (node (node (lf 118207768879239) (lf 15704342563) (lf 118207768879239) (lf 118207768879239)) (lf 1396146674501828646) (lf 12617996333166656897046) (lf 139104060407996)) (node (node (lf 2214846491) (lf 15704342629) (lf 2214846491) (lf 2214846491)) (lf 35738222026797) (lf 6241787937) (lf 3326259)) (node (lf 1035920284480454790) (lf 1745101) (lf 1630362445917470762) (lf 3342691)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 5436416071) (lf 68726792233005)) (node (node (lf 7674638256168252833928) (lf 10940022812) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225475784723) (lf 132505178546321) (lf 139104664576213)) (node (node (lf 119309428007061) (lf 138550679928886) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 5973286937) (lf 3293443)) (node (node (lf 2214797329) (lf 138554572243056) (lf 2214797329) (lf 2214797329)) (lf 103916399599773) (lf 1876195) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 92919001391241) (lf 92919001391241)) (lf 3288703019) (lf 8560262142083443769480) (lf 9298240007367613317292)) (node (node (lf 12013756563) (lf 12214255646) (lf 12013756563) (lf 12013756563)) (lf 8929061901273753084066) (lf 133605092909203) (lf 13872528070710125199448)) (node (node (lf 10404224881745549475850) (lf 12885729344) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 106115288703129) (lf 14765670602) (lf 3326235)) (node (lf 1466531) (lf 12886425782) (lf 127558852591782) (lf 3162443))) (node (node (node (lf 13624369291) (lf 9663963152) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 47832447000599) (lf 12482723875) (lf 47832447000599) (lf 47832447000599)) (lf 16443154611) (lf 14832836821) (lf 68726792364093)) (node (node (lf 85837127663781805736280076) (lf 1876046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12685107379) (lf 14832738461) (lf 3309863)) (node (lf 3691323431) (lf 869298094524989600) (lf 136904835915977) (lf 3539287))) (node (node (node (lf 5301854219) (lf 100065759117336) (lf 5301854219) (lf 5301854219)) (lf 35737416572945) (lf 5302214727) (lf 134156727894194)) (node (node (lf 819738705199775878) (lf 16241279011) (lf 819738705199775878) (lf 819738705199775878)) (lf 12416639155) (lf 118761685926086) (lf 8658067577)) (node (node (lf 1318945) (lf 16241279077) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 12987084340327048937504) (lf 3473719)) (node (lf 3825541159) (lf 1630279) (lf 130307900334251) (lf 3506535)))) (node (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (lf 3959775243) (lf 7047094345) (lf 139104396091627)) (node (node (lf 5570224147) (lf 10469531676) (lf 5570224147) (lf 5570224147)) (lf 63225878437907) (lf 63227757764691) (lf 139104933028021)) (node (node (lf 7969822190145161576596) (lf 117660227125306) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953443865) (lf 136903762043081) (lf 3482023)) (node (lf 88521223381137) (lf 139101174472885) (lf 1892455) (lf 3473729))) (node (node (node (lf 900812294115631238) (lf 3391869) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288702989) (lf 12175202411205714526218) (lf 62129722499121)) (node (node (lf 86321931657363) (lf 639006) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 5973385299) (lf 136905641238745)) (node (node (lf 10537361547) (lf 131954281152576) (lf 10537361547) (lf 10537361547)) (lf 136902151184553) (lf 120960373571738) (lf 3440927)) (node (lf 10773348927599370633250) (lf 35738221944865) (lf 62129454243913) (lf 3457359))) (node (node (node (lf 95117487743115) (lf 9664225296) (lf 95117487743115) (lf 95117487743115)) (lf 352295) (lf 14832738507) (lf 1990771)) (node (node (lf 30238650327047) (lf 1335363) (lf 30238650327047) (lf 30238650327047)) (lf 12685058197) (lf 14832803989) (lf 14020102025498287898684)) (node (node (lf 103914386137229) (lf 16241279054) (lf 103914386137229) (lf 103914386137229)) (lf 103916399648923) (lf 1135028616360984732) (lf 3359023)) (node (lf 6912663591) (lf 811075) (lf 132506789159081) (lf 3375457))) (node (node (node (lf 647175) (lf 10201186328) (lf 647175) (lf 647175)) (lf 132504104607917) (lf 5436465225) (lf 2007157)) (node (node (lf 31338296188951) (lf 16912449571) (lf 31338296188951) (lf 31338296188951)) (lf 12282388631) (lf 118211594469526) (lf 8658034801)) (node (node (lf 2214846493) (lf 16912449637) (lf 2214846493) (lf 2214846493)) (lf 68723839311925) (lf 106993846205060452603936802) (lf 3211577)) (node (lf 7046832169) (lf 56630687948871) (lf 129758144512170) (lf 3309929)))) (node (node (node (node (lf 4764917767) (lf 3539315) (lf 4764917767) (lf 4764917767)) (lf 90068884532266470469812234) (lf 15638012103) (lf 139104127639725)) (node (node (lf 82814444134824463330082835) (lf 126454307012636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 100617462112403) (lf 12470512450370236071954) (lf 9298276040563618513076)) (node (node (lf 1269787) (lf 128655343566906) (lf 1269787) (lf 1269787)) (lf 94300641405253634983526424) (lf 136903761928345) (lf 3490067)) (node (lf 105563922071704) (lf 139100905971869) (lf 1612345848116297798) (lf 3178821))) (node (node (node (lf 352267) (lf 3408255) (lf 352267) (lf 352267)) (lf 12684992683) (lf 129206375243915) (lf 13577380161132188794928)) (node (node (lf 954862087250813074) (lf 15435874334) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094107701) (lf 7852466261) (lf 136905573990584)) (node (node (lf 837755303000948874) (lf 639043) (lf 837755303000948874) (lf 837755303000948874)) (lf 1531963) (lf 6241820701) (lf 3293473)) (node (lf 1417385) (lf 11806492703664571285536) (lf 66528037642313) (lf 3342673))) (node (node (node (lf 112710479126669) (lf 128652524994576) (lf 112710479126669) (lf 112710479126669)) (lf 7583703085) (lf 15906513101) (lf 1666395641519816754)) (node (node (lf 84022336846697872777953286) (lf 1876003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 48934106587207) (lf 139104127525053)) (node (node (lf 8117414157133615939732) (lf 136353804124246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12550758555) (lf 6376054863) (lf 3522863)) (node (lf 127005875314855) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 3514795))) (node (node (node (lf 114908697043081) (lf 126454038577176) (lf 114908697043081) (lf 114908697043081)) (lf 132503030800529) (lf 62127843434513) (lf 68727597867093)) (node (node (lf 84628054252200188107210760) (lf 12214452278) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 5973401673) (lf 8657969217)) (node (node (lf 2214846481) (lf 133056342933606) (lf 2214846481) (lf 2214846481)) (lf 68723570810909) (lf 1053968771944571042) (lf 3359035)) (node (lf 11342766217) (lf 98531217785703672605851654) (lf 129207784521898) (lf 3441003))))) (node (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 15637881001) (lf 117661167575174) (lf 68726792478765)) (node (node (lf 936845489248239752) (lf 138548666662936) (lf 936845489248239752) (lf 936845489248239752)) (lf 32439284441139) (lf 7583965201) (lf 139104933028083)) (node (node (lf 119307817394325) (lf 128655075131446) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558553) (lf 5973385241) (lf 3227907)) (node (node (lf 2214830097) (lf 138554169589866) (lf 2214830097) (lf 2214830097)) (lf 139101174472891) (lf 860261) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (lf 837764100167843978) (lf 15638143177) (lf 139104127393965)) (node (node (lf 10403111059) (lf 138548935098396) (lf 10403111059) (lf 10403111059)) (lf 133602945163411) (lf 14295916691) (lf 66528306077785)) (node (node (lf 32437673615379) (lf 12885450816) (lf 32437673615379) (lf 32437673615379)) (lf 101717107875993) (lf 14832787611) (lf 3490073)) (node (lf 811043) (lf 1581243) (lf 128108608643239) (lf 3211591))) (node (node (node (lf 11476770955) (lf 83572547584016) (lf 11476770955) (lf 11476770955)) (lf 12684992653) (lf 6241755211) (lf 132506789224625)) (node (node (lf 30238650343447) (lf 16912449566) (lf 30238650343447) (lf 30238650343447)) (lf 12416622771) (lf 14832804051) (lf 68727329366109)) (node (node (lf 33537319477269) (lf 16912449603) (lf 33537319477269) (lf 33537319477269)) (lf 1414163272303001626) (lf 16980353237) (lf 3309861)) (node (lf 1876149) (lf 12953526433) (lf 136905372803303) (lf 3359063))) (node (node (node (lf 253969) (lf 10200793112) (lf 253969) (lf 253969)) (lf 7583703057) (lf 8707854109071898132620) (lf 134706483585203)) (node (node (lf 118209782161559) (lf 15704809578) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501828630) (lf 12617996333166656798742) (lf 1139544861982818492)) (node (node (lf 2214846487) (lf 15705350250) (lf 2214846487) (lf 2214846487)) (lf 35738222026781) (lf 5973352481) (lf 3359031)) (node (lf 1035927981061849222) (lf 1876173) (lf 1630362445917274154) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (lf 3959791659) (lf 5973286983) (lf 110016382146554406048989228)) (node (node (lf 1204243) (lf 100066027552796) (lf 1204243) (lf 1204243)) (lf 32439284424723) (lf 131955422757064) (lf 139104664576181)) (node (node (lf 119309428007049) (lf 105565599039546) (lf 119309428007049) (lf 119309428007049)) (lf 66524279136281) (lf 8120901657) (lf 3326211)) (node (node (lf 4362346521) (lf 136355683172466) (lf 4362346521) (lf 4362346521)) (lf 139100906021037) (lf 1908965) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (lf 4094009387) (lf 1663051) (lf 1974385)) (node (node (lf 14161240211) (lf 12482723870) (lf 14161240211) (lf 14161240211)) (lf 8929043885775664726162) (lf 16309182611) (lf 13872528070710125199416)) (node (node (lf 102814874558611) (lf 15369502784) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 120960373571738) (lf 3490077)) (node (lf 1859747) (lf 1581121) (lf 127008761233574) (lf 3244363))) (node (node (node (lf 13624500363) (lf 100065222246416) (lf 13624500363) (lf 13624500363)) (lf 3288686631) (lf 5436448781) (lf 132506990543024)) (node (node (lf 30238650327059) (lf 12483584058) (lf 30238650327059) (lf 30238650327059)) (lf 12685090997) (lf 16443449557) (lf 14020102025498824900700)) (node (node (lf 103914386186389) (lf 15435874382) (lf 103914386186389) (lf 103914386186389)) (lf 12685107371) (lf 16980353181) (lf 3162411)) (node (lf 6912548903) (lf 581699) (lf 136904835915945) (lf 3244381))) (node (node (node (lf 647179) (lf 102264782405656) (lf 647179) (lf 647179)) (lf 62126769446953) (lf 12322848423588720623686) (lf 134156727763122)) (node (node (lf 963853893275631750) (lf 16241680498) (lf 963853893275631750) (lf 963853893275631750)) (lf 101717107957911) (lf 118761685926038) (lf 8658067569)) (node (node (lf 18144022470681) (lf 16242221170) (lf 18144022470681) (lf 18144022470681)) (lf 33539064438813) (lf 12987084340326780502048) (lf 3506487)) (node (lf 7046766631) (lf 47834058006599) (lf 130307900137643) (lf 3539303)))) (node (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (lf 7181131819) (lf 7047159881) (lf 132507057873101)) (node (node (lf 3422773267) (lf 10469621788) (lf 3422773267) (lf 3422773267)) (lf 92484965266054652776169490) (lf 63227623530515) (lf 136905641074869)) (node (node (lf 7969822186296669536392) (lf 12483076154) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023593) (lf 119311441666201) (lf 3514795)) (node (lf 106113677893785) (lf 106115557073053) (lf 57731273482311) (lf 3506497))) (node (node (node (lf 900812294652502150) (lf 3416479) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 12175328511995280900106) (lf 62129454063665)) (node (node (lf 117108257235091) (lf 14362001438) (lf 117108257235091) (lf 117108257235091)) (lf 3825639475) (lf 6241820755) (lf 136905641238713)) (node (node (lf 12550643867) (lf 133053792796736) (lf 12550643867) (lf 12550643867)) (lf 136902151184537) (lf 14094516378) (lf 3490079)) (node (lf 1384611) (lf 35737953509409) (lf 62129454243881) (lf 3490127))) (node (node (node (lf 95118293049483) (lf 9664315408) (lf 95118293049483) (lf 95118293049483)) (lf 166029477363750) (lf 15906480331) (lf 64329148555315)) (node (node (lf 47830836371463) (lf 639011) (lf 47830836371463) (lf 47830836371463)) (lf 16443220149) (lf 16443416725) (lf 139104664527069)) (node (node (lf 121508719730837) (lf 16643981390) (lf 121508719730837) (lf 121508719730837)) (lf 103916399583387) (lf 778327) (lf 3408175)) (node (lf 6912532487) (lf 630857) (lf 136904835670185) (lf 3408225))) (node (node (node (lf 647199) (lf 117657945423896) (lf 647199) (lf 647199)) (lf 132503030833297) (lf 62127843434569) (lf 68727597867123)) (node (node (lf 48930482233367) (lf 16912769148) (lf 48930482233367) (lf 48930482233367)) (lf 100617327796375) (lf 1777753) (lf 1056889)) (node (node (lf 35736342749209) (lf 16913309820) (lf 35736342749209) (lf 35736342749209)) (lf 35738221912093) (lf 106994141352965631956762658) (lf 3277113)) (node (lf 7046897705) (lf 56630151012359) (lf 1062978719843958954) (lf 3342697)))) (node (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (lf 102815948431499) (lf 13490512009) (lf 130307900154029)) (node (node (lf 10134659219) (lf 128653330300956) (lf 10134659219) (lf 10134659219)) (lf 133602945179827) (lf 14430150867) (lf 9150688575524852891828)) (node (node (lf 17044376608787) (lf 131953878499386) (lf 17044376608787) (lf 17044376608787)) (lf 94300641436780481642561560) (lf 1117012018962530504) (lf 3211543)) (node (lf 1335331) (lf 139100905906333) (lf 1612345848116297766) (lf 3227973))) (node (node (node (lf 614411) (lf 3441023) (lf 614411) (lf 614411)) (lf 11611234445) (lf 15772246155) (lf 13577380161131920359472)) (node (node (lf 954862087519248530) (lf 15704342558) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639445) (lf 5973385237) (lf 1121530463204868280)) (node (node (lf 1286173) (lf 1876035) (lf 1286173) (lf 1286173)) (lf 33539064487979) (lf 8389369933) (lf 3178789)) (node (lf 1482921) (lf 11806492703664302850080) (lf 66528037642281) (lf 3162451))) (node (node (node (lf 112711552868493) (lf 131951059927056) (lf 112711552868493) (lf 112711552868493)) (lf 4362477609) (lf 14027432077) (lf 1666395641519685682)) (node (node (lf 100615582834835) (lf 1335397) (lf 100615582834835) (lf 100615582834835)) (lf 31339772796967) (lf 48934106488855) (lf 139104597410012)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 846779546229620890) (lf 6376054815) (lf 3162419)) (node (lf 127004935774343) (lf 1679561) (lf 9150666052578913616040) (lf 3539297))) (node (node (node (lf 114910844559501) (lf 128653061865496) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607889) (lf 7583965261) (lf 68727597867061)) (node (node (lf 84122774184073) (lf 117659958689846) (lf 84122774184073) (lf 84122774184073)) (lf 35737953558581) (lf 8120901719) (lf 1056833)) (node (node (lf 4362346527) (lf 136354877866086) (lf 4362346527) (lf 4362346527)) (lf 95507501207548606221221916) (lf 1089997568963535010) (lf 3391803)) (node (lf 15637749927) (lf 127008023060679) (lf 1941613) (lf 3457387))))) (node (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 126457260597382) (lf 68727060930637)) (node (node (lf 936845490254913676) (lf 10469228572) (lf 936845490254913676) (lf 936845490254913676)) (lf 63225610018867) (lf 101553901283135817486237712) (lf 136905641320661)) (node (node (lf 101715094446217) (lf 131953610063926) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023607) (lf 66526426865689) (lf 3260675)) (node (node (lf 4362346525) (lf 133057014022256) (lf 4362346525) (lf 4362346525)) (lf 103916399665309) (lf 893029) (lf 3178813))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 84122371432583) (lf 84122371432583)) (lf 1053936882281627786) (lf 14564270217) (lf 8855504637150434525356)) (node (node (lf 12013723795) (lf 286750) (lf 12013723795) (lf 12013723795)) (lf 133603213598867) (lf 16309215443) (lf 66528305946681)) (node (node (lf 32437673615371) (lf 12885540928) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297257) (lf 14832722075) (lf 3522841)) (node (lf 1368227) (lf 1581239) (lf 127558852821190) (lf 3293511))) (node (node (node (lf 13624254603) (lf 85771570872336) (lf 13624254603) (lf 13624254603)) (lf 15906349229) (lf 7315497035) (lf 132506990739664)) (node (node (lf 47830836387863) (lf 12214255651) (lf 47830836387863) (lf 47830836387863)) (lf 12685058227) (lf 16443416787) (lf 68727329366077)) (node (node (lf 51131384602653) (lf 14362001486) (lf 51131384602653) (lf 51131384602653)) (lf 1414163272302936090) (lf 14832803997) (lf 3326245)) (node (lf 1026919682631073954) (lf 12953460897) (lf 132506789404873) (lf 3424599))) (node (node (node (lf 647185) (lf 10200834072) (lf 647185) (lf 647185)) (lf 35737416605713) (lf 44535523139655) (lf 133605898215603)) (node (node (lf 118209782145171) (lf 16107044899) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501730326) (lf 12617996332616565440534) (lf 1139544861982818492)) (node (node (lf 2080595991) (lf 16107044965) (lf 2080595991) (lf 2080595991)) (lf 68723839311931) (lf 12987084340327049003088) (lf 3408183)) (node (lf 1384489) (lf 1876181) (lf 1630361895557480490) (lf 3424615)))) (node (node (node (node (lf 89070240874630) (lf 3482023) (lf 89070240874630) (lf 89070240874630)) (lf 7181017131) (lf 7047028807) (lf 110016824868412175078228012)) (node (node (lf 1812111379) (lf 102265050841116) (lf 1812111379) (lf 1812111379)) (lf 63225878470707) (lf 114912656949392) (lf 134706483601589)) (node (node (lf 6789122479188201341064) (lf 12482797626) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542169) (lf 136903762043093) (lf 3350935)) (node (node (lf 4362346513) (lf 138554706460786) (lf 4362346513) (lf 4362346513)) (lf 139100906021021) (lf 1941733) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (lf 7315234859) (lf 58829174317131) (lf 62129722695761)) (node (node (lf 14161436819) (lf 12885426206) (lf 14161436819) (lf 14161436819)) (lf 8929061900174174208146) (lf 1089988771796639890) (lf 13872528070710125068344)) (node (node (lf 10537361555) (lf 126456722931776) (lf 10537361555) (lf 10537361555)) (lf 136901614280857) (lf 14765670554) (lf 3359007)) (node (lf 368681) (lf 35738222010417) (lf 1908841) (lf 3342667))) (node (node (node (lf 909820593553113227) (lf 102264245534736) (lf 909820593553113227) (lf 909820593553113227)) (lf 401451) (lf 7315628109) (lf 132506722107568)) (node (node (lf 47830836371475) (lf 12885426211) (lf 47830836371475) (lf 47830836371475)) (lf 12416622741) (lf 14564368533) (lf 14020102025498824900668)) (node (node (lf 103914386186381) (lf 15704342606) (lf 103914386186381) (lf 103914386186381)) (lf 12685107355) (lf 139103053717661) (lf 3244331)) (node (lf 56628540153895) (lf 614467) (lf 136905372803273) (lf 3342685))) (node (node (node (lf 253959) (lf 105563317338136) (lf 253959) (lf 253959)) (lf 62126769446929) (lf 1712209) (lf 1099011914909499570)) (node (node (lf 963870385950048390) (lf 16643981347) (lf 963870385950048390) (lf 963870385950048390)) (lf 12416639143) (lf 972895731106496662) (lf 1056893)) (node (node (lf 18144022470673) (lf 16643981413) (lf 18144022470673) (lf 18144022470673)) (lf 68723570860077) (lf 1859683) (lf 3522871)) (node (lf 3825606697) (lf 56630151028807) (lf 129207851638955) (lf 3178857)))) (node (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (lf 7181000715) (lf 14027399367) (lf 132507057873069)) (node (node (lf 5570256915) (lf 10469810204) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 63227757748243) (lf 139104664330421)) (node (node (lf 7969822190145161576584) (lf 15369453626) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023577) (lf 136903762043033) (lf 3547567)) (node (lf 106113677893777) (lf 139101174472877) (lf 57731273482279) (lf 3522881))) (node (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 15772262603) (lf 13577380161132188991568)) (node (node (lf 99516339658901) (lf 827422) (lf 99516339658901) (lf 99516339658901)) (lf 4094074931) (lf 7852433491) (lf 136905574121688)) (node (node (lf 12550627475) (lf 136352327729216) (lf 12550627475) (lf 12550627475)) (lf 136901614182553) (lf 1810525) (lf 3522847)) (node (lf 1417379) (lf 11806492703664571351088) (lf 66527500755017) (lf 3178833))) (node (node (node (lf 112710479093899) (lf 9664503824) (lf 112710479093899) (lf 112710479093899)) (lf 1450033) (lf 13758980237) (lf 63228563054643)) (node (node (lf 47832447049751) (lf 1335374) (lf 47832447049751) (lf 47832447049751)) (lf 16443154581) (lf 9003002018649834406036) (lf 139104664527037)) (node (node (lf 6936696433977169445004) (lf 16912449614) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12550824107) (lf 778319) (lf 3440943)) (node (lf 88859811120682653817520134) (lf 696393) (lf 9150666052579048063176) (lf 3440993))) (node (node (node (lf 1187857) (lf 10201374744) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 7583965263) (lf 66528306159701)) (node (node (lf 48932092846103) (lf 102266795671606) (lf 48932092846103) (lf 48932092846103)) (lf 12282290327) (lf 5973401685) (lf 8658034753)) (node (node (lf 2214846489) (lf 128658296356966) (lf 2214846489) (lf 2214846489)) (lf 68723839311917) (lf 106994141370980030466244642) (lf 3309881)) (node (lf 11879653543) (lf 56630687883271) (lf 129758144315562) (lf 3359083)))) (node (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (lf 129205167038635) (lf 14564335817) (lf 139104396091597)) (node (node (lf 10403094675) (lf 131951865233436) (lf 10403094675) (lf 10403094675)) (lf 102816485367955) (lf 133605092925651) (lf 9298262528114529304756)) (node (node (lf 32437673631771) (lf 133053390143546) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974297) (lf 977398781112287384) (lf 3277079)) (node (lf 319523) (lf 7084401006900703232156) (lf 1612345848116068390) (lf 3260741))) (node (node (node (lf 2885902347) (lf 3473791) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 128656552321162) (lf 132507057856721)) (node (node (lf 1237015) (lf 16107044894) (lf 1237015) (lf 1237015)) (lf 7852204085) (lf 7852499029) (lf 136904768684216)) (node (node (lf 33537319477275) (lf 15435874371) (lf 33537319477275) (lf 33537319477275)) (lf 33539064487963) (lf 6241755165) (lf 3195173)) (node (lf 1876137) (lf 12953559225) (lf 108807456308923179341512744) (lf 3277139))) (node (node (node (lf 112711552966797) (lf 136349106503696) (lf 112711552966797) (lf 112711552966797)) (lf 7583703081) (lf 15906611405) (lf 1666395090623021106)) (node (node (lf 118207768879251) (lf 15435874339) (lf 118207768879251) (lf 118207768879251)) (lf 31339772796951) (lf 47834326425623) (lf 139104597409980)) (node (node (lf 8117414155484147122316) (lf 15435874405) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1548349) (lf 6241853521) (lf 3277107)) (node (lf 127005875298439) (lf 1745097) (lf 1925227) (lf 3162467))) (node (node (node (lf 114910844690577) (lf 131951596797976) (lf 114910844690577) (lf 114910844690577)) (lf 864788446778294416) (lf 5436448785) (lf 112434528969722038816768052)) (node (node (lf 101715094462613) (lf 12214640694) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813337) (lf 5973401625) (lf 3162371)) (node (node (lf 35736342732825) (lf 138553901154406) (lf 35736342732825) (lf 35736342732825)) (lf 95509714830349899516968988) (lf 1089999767986790562) (lf 3440955)) (node (lf 12416589993) (lf 118210990497927) (lf 68727060930667) (lf 3539307))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11dc4c9c55708d9 0xf341e9859a932b 0x67c0d2859c932f 0x266e20f83e89333) (w 0x1e343f2c8390fc9 0x1cbe41c872e933b 0x16c44cfc50d10f5 0x268e41c878c9343)) (q (w 0x26964c4850d10fd 0xef43cbc7170f2d 0x267e4cf897c934f 0x1e444d4c829104d) (w 0x26b62bc85a69357 0x1d4a4d7c51507d1 0x20a43eb49b19072 0x26ce2b68827904e))) (q (q (w 0x1ba24dac5b10d55 0x20924dbc719106e 0x20e43e949b99072 0x26f641c88369377) (w 0x15b44dfc6e90fa6 0x1dee41c877a9383 0x21664bc848510b1 0x270e45f84851091)) (q (w 0x16844e2c7130fd1 0x26f64de8824938f 0x1d923a9c9a30ea5 0x7f42ee49b99372) (w 0x272e228899a9393 0x273641b88391015 0x200a4e7c7170e6d 0x183c3a089d19046)))) (q (q (q (w 0x183c4e8879c93a7 0x74c12a460f87b6 0x275613183bc93a3 0x210a4ebc8410dd1) (w 0x1cde39b86e90e2e 0x18f24ecc0e309e1 0xef42b689db8d52 0x27763c687d31016)) (q (w 0x277e0d582a7001d 0x1cf43aec82d0eb9 0xb8a4f0c1b3052e 0xb4435049e3860e) (w 0x19f41b586ce93cb 0x16f431c49e78dd6 0x107c27849e984be 0x105c20349eb882e))) (q (q (w 0x27be16282a893db 0x27c611d823f0dbd 0x5724f9c6130c8d 0x145c35f49f58732) (w 0x27e6342866c93ef 0x1ada4fdc6130be1 0x236400749fd8b9e 0x1c6638c883093ff)) (q (w 0x280645783991189 0x1e54501c7db0fb1 0x1ece40787b2940b 0x1ed2503c6fd115d) (w 0x1c443b447b58fb6 0x20cc41a878e8e23 0x4bc099800e8ed3 0x1df641a877c8f1f))))) (q (q (q (q (w 0x23343c74a098e62 0x23d4007478f826a 0x2346468800e9417 0x1e8a466c8cd001d) (w 0x28363a383db0e1e 0x26ba41ec83d0dd1 0x129c27549af8a22 0x284650283ba941f)) (q (w 0x251a3acc7130eb1 0x284e2ab88b30aba 0xb9a3b2c8390ec9 0x1d943c649b99372) (w 0xd1250bc2e7142b 0x1c543b64a198506 0x287639a82e71437 0x287e2c785910db9))) (q (q (w 0x1ccc3e3c8290f8d 0x20e43e24a2189ca 0x1cce38887328f8b 0x1d6a464c8c9001d) (w 0x15241f4475b8e2e 0x23f427e89089447 0x289e3e287d2944b 0x1cd2514c8351065)) (q (w 0x145c35d47358e2a 0x1dcc417873e9457 0x1f642b54a2d8366 0x1c243af47158e2a) (w 0x71a384c7430532 0xf6a46cc95911b2 0x164436f49598f36 0x23d40e34a2f8b1e)))) (q (q (q (w 0x1c3c3a348f592ea 0xaf43d1870f8366 0x2a429742bd87b6 0x28c634286ba8e8f) (w 0x28ce2c585910cd5 0x6ca51ac4a909d9 0x1df43b349d393a6 0x19aa51bc2e9068a)) (q (w 0x15e42f94a398d0a 0x1ec641c87b09477 0x230a51ec6850d6d 0x187c3264a3f8dea) (w 0x290e37a89089483 0xb4c26981550179 0xd9c1b288a482ab 0xeec4d18836948b))) (q (q (w 0xd9444d49a38dd2 0xd9448f4a479232 0x16c42cf4a499142 0x25bc516831a9497) (w 0x235e46b800e8637 0x2304526c5711179 0x29462a58158949f 0x19a2529c6f512f9)) (q (w 0x193a52ac58b0b22 0xe740af4a5793da 0x12842764a598aa2 0x69c0f14a5b8a22) (w 0x7dc0fe864e83c7 0x192421085da94bb 0x47c44d4a5f8c9a 0x2102530c9191176)))))) (q (q (q (q (q (w 0x1bd44c448418fb6 0x164435c4a638df2 0x10943274a658b1a 0x1c4c4064a67883e) (w 0x12c2fb857e94d3 0x8ec12385f694d7 0x163c22d862a94db 0x1fde41c87f694df)) (q (w 0x20e61b88215068d 0x2062538c2610779 0x11404048199052 0x29d62fe864894e7) (w 0x29de2ac85571165 0xfa253cc1ff04fd 0x20d43b34a7b893a 0x1c6440a4a7d902e))) (q (q (w 0x2056102842a8e33 0x18a253fc8250d61 0x20b437f46298b1e 0x6cc000873d1503) (w 0x2a1610782171507 0x205a543c6751185 0x29f41724a89906a 0x2a1c4624a7d8cb6)) (q (w 0x1c0437f8000950f 0x1c0633a865c8dff 0x220a3aac8350ea9 0x2482545c305060e) (w 0x1c5c3c24a8d842a 0x1e160e985a08e2f 0x15f2547c5370d99 0x1daa2bec1ad0b16)))) (q (q (q (w 0x12c2fd4a918e26 0x184c2f94a938092 0x1c4e3898792952b 0x203254bc6730db9) (w 0xd7c37047138e26 0x184c36e480d8ce6 0x2a6e18388ae9533 0x14ac511c5451445)) (q (w 0x2a7e266869c953b 0x205a550ca1505c9 0x17f454b47558eaa 0x19cc37048178cb2) (w 0x2a8e09b852e952f 0x1b723fec80f0ff9 0x1fa2407c6e305aa 0xa3c1a247e99522))) (q (q (w 0x1fe641a87f89523 0x131c2574aa58ece 0x2aa613b8080954f 0x1b8a555c5710bcd) (w 0x1c5c1a14aad8bfa 0x2ac62e38646955f 0x193a559c1d305c5 0x13443714ab584ae)) (q (w 0x1ef641687bc956f 0x1eaa55cc5af0b35 0x19d44ab47ab905a 0x2af62ff86d29577) (w 0x14d255fc30d126d 0x17fc31d4ac1894e 0x1f9e41487e69587 0x1ab2562c3711121))))) (q (q (q (q (w 0x9427949b99372 0x132c1f44ac78042 0x193410185da9593 0x13341f44acb8c8e) (w 0x2b3e22a843e959b 0xfa2568c04b087d 0x17ec4984ad38832 0x1afc168869e95ab)) (q (w 0x15c44984ad78d6e 0x205c2f04ad9925e 0x1fa63f482e695b7 0x16bc35f4add8b3e) (w 0x2b86162833895bf 0x1adc35d82050bb1 0x2b9621e853495c7 0x1e6a434c869001d))) (q (q (w 0x1e6e1ed80011502 0x2a06142828d1505 0x2b9e36c82d50d41 0x2ba602a839502ad) (w 0x2b5a0dac1b5001d 0x6ca575c6b70b22 0xd7c3714a0d941a 0x2bbe26686dc95db)) (q (w 0xfa22bdc58b0af5 0x15a2017c1bf005e 0x1f6c4084af19422 0x2bce25384ec9023) (w 0x2bd62a484370a61 0x19a257bc9af13b1 0x128c2978af989a2 0x1adc10286ba95f7)))) (q (q (q (w 0x13cc20c84ec95fb 0x1c2638481b295ff 0x2c0629a84530a5d 0x2c0e2ae80c702d1) (w 0x1aba582c2a30ce1 0x19d44dec6e9137a 0x26fe4df8568960f 0x2c2621084170b55)) (q (w 0x14aa585c5790cd1 0xee2568c52f15a2 0x1a72586c6f106f2 0x197a587c2cb0cca) (w 0x1aaa588c5e70682 0x1922589c5af0ce6 0x17fc2f04b1584f2 0x2c662e2864e962f))) (q (q (w 0x289e2728a270ad9 0x5a258dc5af0c9d 0x26cc3584b1d823e 0x17c24d9c5b10a1a) (w 0x20443ec4b1f8c32 0x2046151866a8fb3 0x2c862d984810c6d 0x1f22591c43d0bf5)) (q (w 0x11dc31b4a1b9436 0x35c5108168964b 0x2c9e2e485a89443 0x11cc2b64b2983b6) (w 0x2cb60fb81e29657 0x210637488410f91 0x26fa597c83b0dd1 0x20d441d4b318a82))))))) (q (q (q (q (q (q (w 0x1b34419c6e91066 0x1e8e3d183da906b 0x1b3a41dc027021d 0x7745934b339062) (w 0x1b4a593c1c70c56 0x26ec2b34b358ed2 0x1f6c3e44837906e 0x26ee11189de8f93)) (q (w 0xd2459bc7171085 0x101c2754b398dd2 0x1f743cb8b0c9677 0x1dbe3cc876e967b) (w 0x2cfe37482e51086 0x13b25a0c0cb061a 0x26fa011c4eb0046 0x1dbc1744b43831a))) (q (q (w 0x2cee0118b3a968b 0x14aa5a3c4770c75 0x5a25a4c45f08aa 0x27343744b4b81ae) (w 0x2d3625183e8939b 0x138a5a7c5b10b35 0x1afa3ebc7d70f8e 0x2d462e685a903f2)) (q (w 0x2d4e2e681db0b51 0x2d56344829d0cd5 0x10123cec79d07b5 0x169c5abc5a9004a) (w 0x169c4e485ac96b3 0x2d6e2e286b69393 0x288c5aec6850db9 0x2d860fe85d896bf)))) (q (q (q (w 0x19b25b1c6730da1 0xf6a5b2c689053a 0x10dc29547a18f42 0x19c416586a096cf) (w 0x8d43074b698cd2 0x2db641386aa96d7 0x166c2d081ed0b85 0x20de41b86e896df)) (q (w 0x14d25b8c5190d75 0x143c59d4b738272 0x2cde59b86e896eb 0x1b725bbc0b909ad) (w 0x2cf42b44b798a8a 0x2cde59b8344967b 0x14aa5bdc4cd1675 0xfcc4ca4b7d88b2))) (q (q (w 0x2e0621b83e896ff 0xef25c1c5c50c8d 0x6b42bd4b85860a 0xabe0d582ae8af7) (w 0x7920f0c1a703c1 0x164434c41e5834e 0x1a762c8869c8d33 0x15fa34fc5910d3d)) (q (w 0x6ac156457f835a 0x8960d48224855b 0xac2113c1a9044d 0x164434d42b18356) (w 0xaae0d582aa8d37 0x2792154c1ab0551 0x164435049e58b22 0x189e2c786268d43))))) (q (q (q (q (w 0x17622ebc58d0bad 0x16342ee45d98b1a 0x18ae2c7862a8bbb 0x27ba2edc58d0bb5) (w 0x164454f49ef8356 0x2c3e2c88b0e953f 0x26d2573c4d115cd 0x16142df49b58de6)) (q (w 0x1a062c486808b7f 0x10ca21ac3cf0869 0x68410d4433879e 0x17062c285c08437) (w 0x1a0a2e1c5850b85 0x162433f46838b12 0xa660d182988cff 0xa5214bc1a3052d))) (q (q (w 0x161c30842958346 0x18362c3860c8c23 0x126224dc3d10935 0x67c0eb449987a2) (w 0xfee1e683fa83af 0x15d21fcc3cd07f1 0x6942b94575834a 0x15de0d285768ae7)) (q (w 0x296252dc0df14b5 0x1bcc4f44a5980be 0x27860d189e093d3 0x29aa18dc8ef0635) (w 0x6845424a6b835a 0x289e2aa8a26950b 0x26ca578c6fd15e1 0x1bdc4ee49b38dea)))) (q (q (q (w 0x2c9e0038b2693bb 0x2385c70b0001 0x1c0c000470d8e1a 0x1c1638280008e07) (w 0x26a000c7070001 0x1cf40d9409b8e36 0x1c6e39f81b28e0f 0x6ca39ec7410365)) (q (w 0x1d140d9473f8e86 0xf6e3cf83da8367 0x1ba23a0c8430dd1 0x20a439146e9907e) (w 0x1c963ed87248e47 0x26a396c7db0e59 0x1e64393409b8fb6 0x1d0e41687de8e4f))) (q (q (w 0x1d323a2c82d0e91 0x20bc3814749905a 0x1c6e417871a8e07 0x1cf2382c8230e09) (w 0x208c3ce473d9046 0x1e6640487b88e9b 0x1cfa000c8090001 0x20241ed473f9012)) (q (w 0x1cee3e8873a87b7 0x1f023cec7d10f4d 0x1f44385479f8fa2 0x1e863e887a08e17) (w 0x1d8a395c78b0e55 0x1e2c3bc47638f16 0x1e263c587888ef3 0x3a386c78b0e19)))))) (q (q (q (q (q (w 0x6e400741a7834e 0x6b60d6800e8373 0x3a0cec19d001d 0x6ac00741a98352) (w 0x6de0db800e8357 0x3a3c5c8d3001d 0x22a400747a791ba 0x1f06470800e8f73)) (q (w 0x3a3e8c8ed001d 0x222c00747db91d2 0x2026478800e8fbf 0x71a007c8e5001d) (w 0x2c0e34007800e 0x3600681c68017 0x15ca0e3c3d30ae9 0xf4c2bb457387a6))) (q (q (w 0x71e2c181c68aeb 0x15d22b9c5830ae5 0x162c2bf45758b06 0x15fe2638b0e8aef) (w 0x2d2a411c59115cd 0x12453548298aba 0x20be2c78b26905b 0x193a41fc1df0551)) (q (w 0x18a412181bb0bb6 0xbb617689ee9087 0x6aa445c01d03c5 0xee2454c00b000e) (w 0x117c32648d386ca 0x23862088a0c91bb 0x23962db85b91419 0x18ea474c9b70f19)))) (q (q (q (w 0x1c2c3b048ed939a 0x29ae21c853091e3 0x2be2573c76f05c9 0x131c3384af9898a) (w 0x90c3144b0f8cd6 0x189a593c6470c9e 0x1c3a5a5c6e1048e 0x1a1c5ad4b8786ee)) (q (w 0x2cd659a83ba9713 0x1ac25c5c8e90779 0x16bc4d5c3bd1356 0x2e36326864704ae) (w 0x2cd25c7c70d0f85 0x191c32785fd04ae 0x17fc4764b358b8a 0x46c248852e91db))) (q (q (w 0x13ca5c9c4e31723 0x1cd40b44b958806 0x1e5c1dc4b9793ae 0x2e6e47483b89733) (w 0x1b825cec2830cb9 0x8fc3154b9f871e 0x19625d1c5fb1743 0x1e843f94ba58ce6)) (q (w 0x18343d08804974f 0x16fa5d4c237100b 0x283238dc71b0fe2 0x18da3f8c6090c0e) (w 0x17fc31b4bab939a 0x1a445a586dc975b 0x2ebe08d85309697 0x1a4436e4bb1885a))))) (q (q (q (q (w 0x2ed62e28b589767 0x1b8a5dbc49109d9 0xb5434e4bb985aa 0x57404f80ba9777) (w 0x2eec37140bb82c2 0x11dc41b4bbb8dba 0x2ef60fa85be906f 0x2efe2a7855107d1)) (q (w 0x15bc32f4bc18dc6 0x1a2c24f8b769787 0x2f1e3878806978b 0xee2577c4cb15dd) (w 0x7bc3564bc9831a 0x18325e5c5bd0c7a 0x171c2d3460d9006 0x169a5e7c3fd179b))) (q (q (w 0x15e45e74bd187fa 0x106c20b864697a7 0x1934210864897ab 0x2f663cf87e097af) (w 0x193a4ecc40313b1 0x15e45b44bdb84fa 0x2f7e2bc85f097bb 0x2f8635882bf0d01)) (q (w 0x16aa5f1c49f0cd1 0x1a2c5f14be583b6 0x2f865f086aa97c7 0x19aa5f3c0e509e1) (w 0x187c5684be98d1a 0x11142364beb8c26 0x543864bed8892 0x126a5f7c46d007a)))) (q (q (q (w 0x2fc627084e50126 0x4cc5f9c43d0a61 0x1aac5de86ae97eb 0x18ec11886ce977b) (w 0x1d343e6854297ef 0x196404c84988f9b 0x10dc2f84bf98cb6 0x2a5fec61517f7)) (q (w 0x38c2794bff8722 0x11b401e84349803 0x115e22b80829807 0x2daa5cac0e91729) (w 0x16c431b863d089e 0x113c22285e096d7 0x301e13e83ca980b 0x191a604c70f0fe9))) (q (q (w 0xff42754c0b8daa 0x2bfc17b85aa981b 0x892607c3fd0b8e 0x4cc5604c118476) (w 0x30560728af29827 0x8225f9c13917e5 0x106c2d44c178056 0xd3c3714c198b5a)) (q (w 0x1f5e3eb85689837 0x2f6a60ec46f0c8d 0x2fc2794c1f8b5e 0x100c2784c2187d6) (w 0x30965ea84ea9847 0x309e20f842513e5 0xef2612c613184a 0x2cc0584c298f1a)))))))) (q (q (q (q (q (q (q (w 0x14c405684ae9857 0x19b408d8a18985b 0xd9c4d14a198a5e 0x30c624884e0985f) (w 0xeda619c6a70da1 0x19ec3f8831504da 0x30d636986d10cfa 0x2c9a61bc6070c6d)) (q (w 0x2eda61cc3dd0b8e 0x124432e4c3b817e 0x2b421f8530987b 0x30fe56884af0012) (w 0x45c08c809d0179 0x26f440683b8813b 0x152c2a383e8817b 0x17ec22f8ba09883))) (q (q (w 0x19cc35c4ba18be2 0xee436882fb1887 0x1f743ea87971452 0x171459a846f0ad6) (w 0x300c3d589588fab 0x2cd6149865c8f57 0x170238ac71513ad 0x940f04c45974e)) (q (w 0x312630f86dc988f 0x14c4248842d15b5 0x311c2d34adb8a5e 0x13d435d4c478b52) (w 0x1afc1778c469897 0x1ae2177c5a916a2 0x12243234c4d85f6 0x33c2734c4f8c2a)))) (q (q (q (w 0x173c1f44c51892e 0xfa262acad718a7 0x89262bc5130a1e 0x172c5e84c598092) (w 0x316e0748c2297a3 0x317629c84f70acd 0x317e2d3841916b1 0x318628d851907d1)) (q (w 0x17145ad84d115ad 0x132c22c899a98c7 0xf7c2e78ad69337 0x30b6616852a95af) (w 0x319630d8a6d0dc5 0x1afa633c61907d1 0xd9c1dc4c69866a 0x31b6097852e98d7))) (q (q (w 0xbba637c3670775 0xa0c17c4c718b8a 0xe643714c7385f6 0x1a4c19086b898eb) (w 0x2c7e21b8b1e98ef 0x1a4c63cc3890dc1 0x2bd430c8c1a98f7 0x20f440c86589837)) (q (w 0x1adc2d7859e98fb 0x320616a869e98ff 0x186c641c39d0dc5 0x321e19386be990b) (w 0x174432481ff0d7d 0x45a645c6131913 0x323e19b8c8d8056 0x193a648c23904fd))))) (q (q (q (q (w 0x206441e4c9388de 0x325e237864c992b 0x19c264ccb51188d 0x15e41774c9b895a) (w 0x327e13a8650993b 0x30e2650c3670fa9 0x91c3704ca3883e 0x329e0628168994b)) (q (w 0x22a654c54916b9 0x2d2462b419b8336 0x11641f44cab894e 0x2eb623b8bac995b) (w 0x32be34482a10cd9 0x32a662b8cab1951 0x202420c84109c1 0x188436f4cab80b2))) (q (q (w 0xfa430f8b5c9963 0x32d62518a231967 0x3aa65bc57917a1 0x80c2ec4cb98006) (w 0x32f630a83e89977 0x89265fc3d507f5 0x1a5435d4cc1847e 0xf7c3488ae29987)) (q (w 0x331626383e895c7 0xfa2663c61b0dbd 0x2ecc1f44b4b9696 0x31042984bb39446) (w 0x332e05a80b09993 0x15a2666c6750da1 0x9b43874827904e 0x73c2ce4ccf84d2)))) (q (q (q (w 0xad44f041cf8b72 0x334e1f5859a99a3 0x33563d0881f0cfd 0x14ba66bc4531591) (w 0x12ec66a4cd98156 0x39c27642c38586 0x1a1c33444bb8956 0x1b4c16186cc99ab)) (q (w 0x12b409b85348587 0x32762e28c9c99b7 0xfa266ec4a30cd1 0x337e3098c2715de) (w 0x193a4d3c9a70fb9 0xf8c28e4ce183fe 0x17f4325451d87ba 0x210e22a88428c97))) (q (q (w 0x2b2a671c2c70551 0x172458a48439086 0x207e3d0881e962b 0x16aa10cc2190bcd) (w 0x12b46364ce583be 0x169c21289c898db 0x339e41286aa9393 0x2eea5b6cb6d0ad9)) (q (w 0x1afa674c3e30c3e 0x1ae2675c5cd066e 0xef2676c5cd064e 0x1e342b686b10c6a) (w 0x20f44db8a031352 0x1a4c35d463593ae 0x33c64cd86b699df 0xf1435f4cf38dba)))))) (q (q (q (q (q (w 0x33de34686e099eb 0xd1a67cc68d0dbd 0x117c3234cfb8e2e 0xccc35f4cfd87d2) (w 0x340612186de99ff 0x1ae4681c4cd0d3d 0x19f433d87f09a0b 0x8405481a69a0f)) (q (w 0x22342a0890a9a13 0x113425e82bc9a17 0x52c0a481ef0466 0x52e0be88aa8293) (w 0x2bc2119c5411679 0x242215ec3790a82 0xdc4369444d862e 0x16ec2de87f0897b))) (q (q (w 0x343603a88fa967b 0x343e09281270e19 0x344618883730771 0x344e12c825d0e0d) (w 0x34561b0830f0771 0x6ca520c4891481 0x232268bc25904ba 0x1c480800d0016)) (q (w 0x133426186689a33 0x1b8268ec5791a37 0x2b42954d1f858e 0x17f464b4d218a62) (w 0x207e40f8be0992f 0x275a5f0c9011a31 0x16c44d54d198dfa 0x27c0b049ab84c6)))) (q (q (q (w 0x90c371409f82ba 0x15e45d14d238482 0x10941f44ba397be 0x15e468e8c5f1a4b) (w 0xa84344866a9a4f 0x34ae35286cc9a53 0x221a696c2410c99 0xdc44434d2f830a)) (q (w 0x34ce511852e9a63 0x1eb269ac6730d79 0x17f431d4d378e7a 0x13ac68484f09a73) (w 0x34f6228848e9a77 0x34fe1f484cb0a5d 0x6aa50bca170779 0x13146564d41814e))) (q (q (w 0xaa2656c5350a62 0x19c43348d438596 0x351e30286ce9a8b 0x13cc2768419080d) (w 0x19c26a5c4a91a93 0xb2c3384d4d894e 0x2a0a6a7c4a70cd2 0xaa43384d51845a)) (q (w 0x34fa6a9c4a71a9e 0xc1450b4d3f9602 0x16b40fe81e0942f 0x7445414d558b4e) (w 0x17ec66085f09aaf 0x13b457f8d3e9983 0x356e1fe83e89ab3 0x7560ea81cd1505))))) (q (q (q (q (w 0x25c26aec5710cb1 0x1d243834d5f94ca 0x358e544865c9ac3 0xb8a6b2c75b04a9) (w 0x98c5c24d67851e 0x1d4e3a98254970b 0x35a61e985831505 0x35ae212841b09e1)) (q (w 0x1ab26b6c6d91901 0xff469f4d6f8cea 0x13c269fc4f309da 0x35ac1f44d7187fa) (w 0x35d62a685309ae7 0x34ca6bbc4c5095d 0x16a26bcc3e90946 0x11bc58d4d7b8b8a))) (q (q (w 0xa141b583429637 0x32f65338cbc9afb 0x196a6bfcab90d6d 0x173c3234d818ae2) (w 0x17cc30d88a89b07 0x27bc162858d06ae 0x361635d8afd0d6e 0xd2c2fd85230dc1)) (q (w 0x1a14334866b06ae 0x71469286b89b0f 0x361c692c2a913de 0x19ac33480af1b0a) (w 0xd441544d858d0a 0x1b7c22982c70bf2 0x1b7a1a8c6190dba 0x1634454861b071a)))) (q (q (q (w 0x2bf435b89ef058a 0x346c6c245f98d76 0x19a405783510bf2 0x18aa1a8c6850cd6) (w 0xce40dd81ff0c9e 0xfa44e584250d72 0x17cc2fd858f18c2 0x34941ab8d29074a)) (q (w 0x19ac33480af06a2 0x11542fd45f99a36 0x13a42024d258be6 0x176411280031aaa) (w 0x7040de83dd0c2a 0x2bc69283570552 0xd5c4f786b917f6 0x19a405785f91a4a))) (q (q (w 0x1d442445f98cd6 0x19442a4bfb80ce 0x18f26c2cbfb1166 0x35c2714d8788f6) (w 0x22bc0bd88509b13 0x363603a88b49b17 0x2444459811f1129 0x22fc08f889e9b1f)) (q (w 0x185c2f94d91923a 0x87c6928b4c9b27 0x1aec16288a913de 0x17e435b858d15fa) (w 0x2d363358669015e 0x10a421080851b09 0x9241218b4d1b2b 0x22a44f7821f0be6))))))) (q (q (q (q (q (q (w 0x163457e86bb058a 0x19a405785f90d6e 0x129c33445f98cd6 0x365e1318926969b) (w 0x366631b863908ee 0x17ea592c6f91649 0x2abc3a045298a52 0x22ba6cdc367155f)) (q (w 0x367e4938d9d80ea 0x25b400580070fa1 0x2c00388cc9b43 0x22e40054da3922e) (w 0x369e45c80069b4b 0x36966d38da50f71 0x36926d1c00d1b45 0x23426d2c8b9001a))) (q (q (w 0x24b4003800b001a 0x18a622d86289b4f 0x1aba6d4c6490c9e 0x30642024827904e) (w 0x36b62bc85ac9b57 0x24a649783f31251 0x1a726d7c5790b51 0x329436e4ab7956e)) (q (w 0x36c62bf8525194b 0x1a6a6d9c61b0be5 0x12144a8469b956e 0x1740454ab788f2) (w 0x228c286886280bb 0x36de6b585da9b6b 0x71a6dcc6130c91 0x36f63878dbb8fc6)))) (q (q (q (w 0x10fa6dfc4ab1a91 0x1a6e0c5351602 0x254a6e1c32d0666 0x1a1436f4dc59576) (w 0x37261f988fa9b8f 0x18a6e5c5711205 0x3736040808908ba 0x22f2313c45f0c4d)) (q (w 0x189c3704dcf8bfe 0x8c07546278dbe 0x8fc6d24dd189da 0x375651186e29ba7) (w 0x1ae435d842516c1 0xf7c5b086be9baf 0x375e6eb869f099a 0x7bc15d844911c1))) (q (q (w 0x1b3c36686370462 0x14c2470c6ed0c72 0x7fc3244dd98266 0x377623b856a9bb7) (w 0x98c6efc5b10c71 0x169c20b8a5c9bc3 0x36926f1c5d30b52 0x4426f2c27504f6)) (q (w 0x37a60cc8de7805a 0x193c31081f71b49 0x7dc1e54deb8c8e 0x2ee454c4ded83f2) (w 0x17143244bb98c26 0x34b63108d2c9bdf 0x9cc45786fd0e29 0x1534443818517ae))))) (q (q (q (q (w 0x11bc31086e30a6e 0x616245884914ee 0x18840c2824117ad 0x37c6025813a830b) (w 0x219452d852b1a66 0x2db427e850d116a 0x230c45c86490b5e 0x151436e84c70ce6)) (q (w 0xfa40c386fd1766 0x22bc6c2848914ee 0xe741208397110e 0x11bc0c28dd5071a) (w 0x1b7a0c2c6211172 0x288a6f9c6930712 0x22e43278df58b9e 0x18fc6784df798f6))) (q (q (w 0x1bf45a1463f9172 0x15a2678ca771687 0x22bc37e818d134e 0x318417d832d10ca) (w 0x29dc35b86b909ea 0x269e29b86931172 0x18fc6fb82570c82 0x1a4c63d8df308be)) (q (w 0x1afc36a8dda8c7f 0x33826edc5d115fa 0x37de45c899b0ba2 0x266c6fb8c0b0d71) (w 0x302e2e888b91bb6 0x1e545018c930ad9 0x219437e818d0772 0xcdc0ff835f115e)))) (q (q (q (w 0x1ae437082fb0666 0x324e53b84f50ba2 0x130416084491419 0x3e42b685690462) (w 0x1c843e983b9077a 0x32c0c689b70f1a 0x22d44328409060a 0x187c62b8c6107d2)) (q (w 0x22dc45888a71172 0x22ac37e8a7709ea 0x280c60e856c8983 0x1922390ca770f2a) (w 0x61c39083bb04ae 0x1b8c1af838f110e 0x130637e84f50982 0x1302390cc950cb5))) (q (q (w 0x1a442e881e70752 0x22ba260cc0b1926 0x22d2260c4c1074a 0x13fc63e849109d6) (w 0xfa44e08a4f082e 0x16a430f846f1176 0x1bf40c686490c9e 0x15dc457886514ee)) (q (w 0xccc19b81ff1182 0x19cc342869103f2 0x13046458afd0d7e 0x22e431f8da50ba2) (w 0xa3c52787208983 0xc9c2d488ab1176 0x322c35f857703f2 0x1a1446086730ba2)))))) (q (q (q (q (q (w 0x22ba31fc4c1115a 0x174431f86fd19fe 0x1ada31fcafd14ee 0x288c37047218d26) (w 0x1a4c45c82cd183b 0x184c36f4c938b9e 0x1c8464986ba992b 0x18fe31f8da50d26)) (q (w 0x84418983f11419 0x27142f183b90b36 0x26fc22487f90f1a 0x270459789b70dd2) (w 0x221c457817f0dfa 0xd7c1cd8393149e 0x219425886e11a36 0x315c63083e9116a))) (q (q (w 0x22e436e85fd0c3e 0x13d445b88b1114e 0x173c53b82b30b5e 0x1acc54c88bd0af6) (w 0x369451185c51176 0x22b445c85d10b9e 0x269a0bfc63f0982 0x266c30f864f04ae)) (q (w 0x22e44cd86471172 0x1c846058da48e43 0x1ae2390c17f0c7e 0x1fe42f149a799c2) (w 0x293c37e8215165e 0x9e445d8a77115e 0x193c6f585a90bfa 0x269c34285770c8e)))) (q (q (q (w 0x269e45689f3117a 0x63c37e8a110ad9 0x22e46ea835f14ee 0x22bc20f846f09ea) (w 0x379413c86431092 0xee2321c9a704ae 0x15b43ee8797189a 0x1ae23eec6fd031a)) (q (w 0x1f744578a118666 0x29dc34886e106be 0x187c63083e910ca 0x13d445c86430c92) (w 0x36944d3841f08de 0x1c840bf863f0982 0x1b8416686b88983 0x5fc39084c10d26))) (q (q (w 0x130624583e882ff 0x2eaa31fc1350a5d 0x1b82321c6ed0bfe 0x152436e47218736) (w 0x75c0d882968fbb 0x254385874b0ec2 0x9541a18347002e 0xedc3c689b10ef6)) (q (w 0xe41a341b1842a 0xedc0d8878d0ef6 0x8542f141b1842a 0x109420c89ac852f) (w 0xaa40048cc0934f 0x26ec6d28a4f83b6 0x15e433486710d12 0x172452785a89757))))) (q (q (q (q (w 0x2e8c11f89bb1b4a 0x293e2bc8bdf0bf6 0x892605cd3f0809 0x106c6054c4d809a) (w 0x29c62681bb188e 0x1405782a50156 0x892649c5791172 0x57c6984ce18376)) (q (w 0x2ce43be811b0686 0x369411e823b165e 0x1a2c46286eb19c2 0x128c334868f09aa) (w 0x284c21b83e915f2 0x324c3dc84030802 0x230c2bc88b9115a 0xd5c141804d0416))) (q (q (w 0x100c25587b882bf 0x100425687b889ab 0x57c3388b0f1702 0x57e2bc88b9009a) (w 0x324e256843d0f71 0x11c670c08517f5 0x34c466c87b89a63 0x186c36a8da503ee)) (q (w 0x19a43388b690596 0x100420e8c191926 0x22cc45c83df082e 0x33662bc815f0be6) (w 0x1405580a71815 0x6ec6c985dc9817 0x1ee4201882f16b2 0x19a4347868b1816)))) (q (q (q (w 0x2c3c2f9843d0946 0x57c6928cd907d2 0x293a0afc5791172 0x127c5f186690d1e) (w 0x293e2bc83e3161e 0x13545278c6716d1 0x2f7c2bc88b90806 0x1a2c4174a4f82be)) (q (w 0xf8c25186690d1e 0x13e4280874c905f 0x1f1460184e10f5a 0x11ec31b880b0f62) (w 0x80c24880851092 0x22fc2ee8b690de6 0x2ff4231845b0c32 0x7c41783e90882))) (q (q (w 0x284c5ac84050b5e 0x22dc45888b9116a 0x230c45983eb0bbe 0x17ec5ef823f0bfa) (w 0x293a231c57902be 0x17ec2318ac10092 0x212231c57902be 0x11ee12a8d8504ae)) (q (w 0x1a3446286eb0dd1 0x3694623829d0cd6 0x11ec3ac8ce103ee 0x8fc46188b3008a) (w 0x57c2fd820b17be 0x284c20e841b082e 0x118c60c81c907fa 0x1b54299447b8af2))))))))) (q (q (q (q (q (q (q (q (w 0x19a43388b690156 0x100423d87b9095a 0x57c5ef846307be 0x36920afc5791172) (w 0x17ec11f846396a2 0x10642008c9317be 0x11ee0af86890af2 0x34945ef85cd1ba5)) (q (w 0x11ec1f48b8116b2 0x1a1c2bc88b909aa 0x2eaa23dc15f0d12 0x36942e685a9004a) (w 0x57c2bc8bdf047e 0x9415287b889ab 0x135227cc5a9188e 0x22e41f48d25086e))) (q (q (w 0x15e40af86890d0e 0x15e40dd84f889ab 0x135420c85cb08c6 0x15e4344847b0ce2) (w 0xa742fc446382be 0x13562bc847b8cd6 0x1aec6608d1d1701 0x19ac05782a905d6)) (q (w 0x17e227cc5790cd2 0x100426a84f90546 0x19a433580af0f72 0x57c2bc88b908c6) (w 0x186c4f88a3a8547 0x19ac14e8b531b4a 0x10062bc868506a2 0x15e415182211645)))) (q (q (q (w 0x57c14e8b531b4a 0x172c64c44638af2 0x26ec69283e90832 0x22e434386890552) (w 0xa8c00480030af2 0x118c2fc846302be 0x3382231c15f0af2 0x369453781f703f6)) (q (w 0x1356459823f008a 0xa8c0018c930bf5 0x13e62bc84630ce2 0x16a402684d517bd) (w 0x13e41108da50b9a 0x19ac34484010546 0x13562bc815f08c6 0x18541f48a6716a1))) (q (q (w 0x17342d481f709aa 0x1341108bdf1b4a 0x19ac587868909f2 0x22e40af82a308c6) (w 0x171c1f4415f8af2 0xf745d142a38c2a 0x118e34682a30bba 0xa743358b0f0d12)) (q (w 0x8845ef8d551b4a 0x7f445c8003009a 0x57c4d685790b5a 0x13e6694822489ab) (w 0x1ec633582a10449 0x13e43d8868f08c5 0x22e411f85ed1b4a 0x26b42bc85ad03fa))))) (q (q (q (q (w 0x892231c4d502be 0x344c12a482f8752 0xb8c04882990eba 0x20ac3ad876f05ce) (w 0xe9445783070d5a 0x89419d88b7114e 0x7244d685af0ca6 0x1bac33982b30416)) (q (w 0x20bc45588c3118a 0x70427c87b10d1a 0x15e40af85ad09aa 0x1ec641f87b889f3) (w 0x172c5c0482b815e 0x20ac3358b0f0d42 0x118c5ef84d51172 0x13e46d286c3043e))) (q (q (w 0x26b42bc85ad03fa 0xa946aa482b82be 0x1ec62d687b1000a 0x1932417c5370dc5) (w 0x361c459483f830a 0x99412a89b11016 0x108421480851092 0x20fc45f85dd0de6)) (q (w 0x20ac46286851186 0x87c3d8866b0ce2 0x13e46d28239047a 0x16bc10584d508c6) (w 0x15e42d681fd0392 0x1a02231c15f135a 0x96c38785071042 0x18e44f486b10d5a)))) (q (q (q (w 0x1dac3b28a69104a 0x454432830d05c6 0x22dc4538d550042 0x22ac37985ad0392) (w 0xa0c14e82c50592 0x10a4159868d0cd6 0x22fc2ee89c91b4a 0x1004309861b1186)) (q (w 0x16bc32988b90d86 0x57c4d685ad03fa 0x15e423185f30bfa 0x7f46ca85dc858b) (w 0x90c0af89ad0b5a 0xb14692862b0492 0xb162bc84630be6 0x172c1f4868719b9))) (q (q (w 0x57c4d688b9058a 0xb162bc84631a4a 0xa8c6d2868f19b9 0x7f445c82c51b26) (w 0x17cc0af89ad0b5a 0xfa20afc57908c6 0xbdc27841fd8b96 0x100635f88c2858b)) (q (w 0x2642231c4f509fa 0x1b9a26ac6ef0dea 0x2e2a27ccbbf073a 0x141e0c686fd060a) (w 0x1a062b889c70dd1 0x1ec627e84ff1105 0x2192415c50d10e9 0x2bc15749b18a1a)))))) (q (q (q (q (q (w 0x256a332c2cb0cca 0x251a3d8c7b11056 0x18da415c87309fe 0x106c59d49bb9016) (w 0x39445a49c789d6 0xe541c88da493e3 0x9e41398da49427 0x29c1798d42949f)) (q (w 0x346c24f84ed0cd2 0xcb46d242f3961e 0x57c4604a6f8666 0x1ae42668cbc9647) (w 0x36a25c0c6bf1b52 0x5b46534bab8ba2 0x2c006800e9807 0xccc19689651b86))) (q (q (w 0x319e29b852e9817 0x16141e683ed1889 0x5f40c78848988b 0x26d44db88249927) (w 0x14dc556863a9933 0x11dc4db88371016 0x1c863468720994f 0x1b8a65ecd0d1155)) (q (w 0x10dc2fb4cd98c32 0x2dc08c4cdd8c2a 0x1a5e34b83e899c3 0x3754370845b1599) (w 0x3382566c41f1336 0x462698cc61065e 0x176e2ed84250852 0x34fe1ee83e30a3d)))) (q (q (q (w 0x32f26a1c4d11ad9 0x16345b04d6d874e 0x324e6498d8a96c3 0x31ba5bcc68b16f1) (w 0x1bb45614c6f8de2 0x22a600688a89587 0x2af2666c6eb1999 0x15746c44abd8dda)) (q (w 0x20b62c5882c9b0f 0x31725e2c5111789 0xf8456b45558aaa 0x31462ae8c5095af) (w 0x346262ec6eb1a21 0x6946b44d118ab2 0x35a637c8ddc9a33 0x3782151c58f0545))) (q (q (w 0x1bf45e44d898de6 0x2da652a8b689793 0x2eb2571c3e715c5 0x61c15e4bad8df2) (w 0x13e60e184f8857b 0x31125d5c1bb1755 0x1bcc64c4c4587e6 0x34c60e28d309933)) (q (w 0x20da583c6eb160d 0x1bcc5e548378df2 0x1fc62c387f09797 0x341a59ec5851679) (w 0x1be46cc4d078b0e 0x7560cf81d49b17 0x2db2472c58511c9 0x1bdc5c64b6d8dea))))) (q (q (q (q (w 0x329e2ab8ca6971b 0x2f12590c6f91641 0x1bbc2aa4bc58a9e 0x35a62ab8d688aab) (w 0x20da5c2c6fb1709 0x1bc461748378aae 0x36563788d9a985f 0x26aa60dc5491835)) (q (w 0x1bcc5b549ab8df6 0x328637e8ca096d7 0x329a3eac6fd0fa9 0xd944d14ca78df2) (w 0x366e0b988a49b33 0x19aa6d1c9171b45 0x4ea6e1cb0f0d42 0x2d5a09dc003000a))) (q (q (w 0x28325abc9ad0af2 0x15c42ce4dd3846e 0x255c23c88609bb7 0x378623c88b29bbb) (w 0x19226f5c3f30b3d 0x25fa6fbc58d0b1e 0x22ca6fcc95707e6 0x30642ee4dfb87e6)) (q (w 0x11dc4594dfd8b52 0x25fc2d889909bff 0x35e45118a6a9c03 0x17cc62685f094d7) (w 0x380e1e486de989b 0x1ae2604cc090b81 0x1ae44614e0585aa 0x18aa703c5af0b62)))) (q (q (q (w 0x2632315c5f31a4a 0x1b824bdc97b0b62 0x34404498d873e 0x38264b880070016) (w 0x20fa6d5cdab0b59 0x131c276483f8c42 0x383605280ea9c17 0x32c24f8c9f110c9)) (q (w 0x25d2707c6210d36 0x38464b8896d0cea 0x202450586751b41 0x3844003800b001a) (w 0x2c00681ac9c27 0x69a70ac58b000e 0x131c34f4e17801a 0x262c33a89869c33))) (q (q (w 0x38762d886ac9c37 0x14c270fc4a70045 0xac6d24e21826a 0x1c7406d4e238112) (w 0x10f45b9471d8e06 0x2d8e5b186ba9c4b 0x1b82713c69b0dbd 0x2b22714c57f0a4a)) (q (w 0x38ae27684f30832 0x132c290c4190a41 0x1aea716c4ed09e6 0x1afa717c6910996) (w 0x2192210c421083e 0x9944244e3181ca 0x38d605287b89c67 0x3332633c49118cd))))))) (q (q (q (q (q (q (w 0x22f2419c6eb1066 0x1afa0afc8c102be 0x38e635c8e379a06 0x1aaa71dc3330b9a) (w 0x1bac3f88b3d0a02 0x38fe14782e49c7b 0x1ae4508832d1c29 0xc841938e149423)) (q (w 0x1240268ac09c83 0x2c003800e9c87 0x6a2722c965001a 0x235a723c00d000e) (w 0x252c006800b000e 0x25340e988fa9c93 0x1ae436b86489c97 0x1afc566864e9c9b))) (q (q (w 0x6fc13c85d11c9f 0x1a8c6af8e4e9ca3 0xfa430f8dd49c9f 0x38bc1f44e538d22) (w 0x394c36f86e10c3e 0x1a8c6af8e4f0b9e 0x1b7c32086b89c9f 0x171462346419c9e)) (q (w 0x196c3aa82549ca7 0x394c3e0857103a6 0x95c6b682db051e 0x233413982151c2a) (w 0x6a454a8e45074a 0x3400580071b42 0x164434286931c2a 0x9cc72886410ce6)))) (q (q (q (w 0x16bc62146419c9e 0x20642ce87558cb6 0x1dfc2b881d3138a 0x394c1a187c10f02) (w 0x391414782db042a 0xe146d1835f152a 0x22a451c8da10352 0x3400580071c2a)) (q (w 0xe4c1cb86a31abe 0xe9c5f04c438c82 0x19041c983971886 0x191c13e848e9887) (w 0xf942c6858f1bee 0x1a1435c4e4f87c2 0x9e42e88e4c9ca3 0x170a320c6411886))) (q (q (w 0x2a941714c43974e 0x1902552c1d3052e 0x1ad43704e4d877e 0x173c5118e4d0c82) (w 0x15c45524e4d8b1e 0xe946d14aa5851e 0x393462387c1154a 0x1c7228a390fa2)) (q (w 0x385400588a9001a 0x17f4309862117c2 0xc8c19682fb0b1e 0x2e9a722c6410666) (w 0x7cc2e18447096e 0x179c32f865b081e 0x2a9412a859d0b42 0x27143ac8571042a))))) (q (q (q (q (w 0x1d9c544876b0ffa 0x2a960e9828f05c6 0x2e9e5528a951815 0x28e46d083a51b46) (w 0x6a43d3878b0f82 0xbec351862d0356 0xccc70a832317c2 0x3682726c641065a)) (q (w 0x27bc1128a39174e 0xbec351862d0676 0xccc70a832317c2 0x1b7a5d3c641065a) (w 0x2e9c48b8e55870a 0x16442c0893d12c2 0xccc1968e4d000e 0x36e25d3ce450c82))) (q (q (w 0x36845528c0b1c06 0x39546d189ef1472 0x16042c6893d12c2 0x18b45d3800b0b22) (w 0x2f8472282fb0d46 0xcb41998e150646 0xf243244aa58c82 0x3914552800d0b1a)) (q (w 0x1b7c320832d0666 0x3914552800d0b22 0x394c3208333065a 0xcb41998e150646) (w 0x31443a43238c82 0x1ad432443c981ae 0xe5c13986410dbe 0x2b72191ce450646)))) (q (q (q (w 0x2fc276464183a6 0x2a9637a871490eb 0x5840ad804300c1 0x18637a89c08087) (w 0xf2443580c711f9 0x74c062887a8793 0x3400387c091fb 0x179256ec9610016)) (q (w 0x1d025d3c5fd085a 0x74c4be4c0b9aca 0x129c6ac4d659212 0x106c2128a0e9ab3) (w 0x105c20f8a0e9b43 0x283c2d189c69c07 0x36841f48cd715f2 0x129c2978b011582))) (q (q (w 0x393637686e89c8b 0x354272ac0d705cd 0xf2a6a8c2550076 0x47c6014e5785f6) (w 0x39661508be89807 0xeea6d9c21f1b65 0xa341744e5b84c6 0x397e2e68cfe9cbb)) (q (w 0x1ada625c6731895 0xa5a730c5910b1a 0x8041404e638bfe 0x2e2a100c0870106) (w 0xcdc7244281860e 0x29c2764b8b865e 0x399e53b89b69ccb 0x1e82734c76f13c5)))))) (q (q (q (q (q (w 0xc5c5e44e6b8a72 0x39b62b086d09793 0x30da5c3c373170d 0x333c4104c3788fa) (w 0x39c601d821a9cdf 0x39ce29e85390f45 0x19fe15f8e6f0cfd 0x2caa737ce7104a9)) (q (w 0x14f47354b2b8a12 0x39c63f081c69cd7 0x39d633a867d1b79 0x75e12a801703ad) (w 0x1c3a695cd2b0acd 0x251a73bc30b0602 0x1440ab4d8d9b1a 0x1c1c3a281d69cf3))) (q (q (w 0x16c40e9859c8e8b 0x39f62568aa29cf7 0x178a307c44f0c1d 0x14243f84e7f8ffa) (w 0x7dc6234e818a06 0xd1c5d885e69d07 0x1bfa3bdc77b0fee 0x171435c4bb1824e)) (q (w 0x183639e860c9d0b 0x3a1e6f7823f1b51 0x3a262ff8e7f1c99 0x2e6a67dccfb0e81) (w 0x36522acc55902fa 0x3a2e1058d9594ee 0x2e2253ac5af14e9 0xcb435d4e8d89ea)))) (q (q (q (w 0x34c37f4e8f8d12 0x3a4e2e48db89d23 0x288a74ac0b301dd 0x268a74bc6db17ae) (w 0x12dc3414e998dfa 0x3a7608f83449d37 0x58261ec6731879 0x1a1437044cf899e)) (q (w 0x3a863798e1c9d3f 0x30ba751c4251445 0x15bc14b4ea584c6 0x168420785c29d4f) (w 0x117c1f445c38b3a 0xb8a754c64d14ce 0x1c1c755c30b0396 0x3abe0b382e89d5b))) (q (q (w 0x1c1c5d8c1251761 0xdbc0e881cb1d63 0x2ce41a18d7d1d5e 0x7463a087170ede) (w 0x2aba748c0cd1d21 0x1d0c2b94aaf842a 0x3a6c32f4eb38e0e 0x15e41a84e9b8cb6)) (q (w 0x3ade04984989d6b 0x6cc2b986790cb5 0x17345084eb98fc2 0x1bc034870a9d77) (w 0x3afe05782a89d7b 0x18ec31c84130b81 0x19322e0c231046e 0xf2445a4ec18c26))))) (q (q (q (q (w 0x3aa62658ea89d87 0x36aa2acc6fd0ab1 0x39ac68b4ec58af2 0x8e412185f69d8f) (w 0x193c3118c529d93 0x12242604c538c9a 0x3342629cc530983 0x33461a38343012a)) (q (w 0x10d41f7847308d9 0x21a1f7c7af0f46 0x29dc617443580b2 0xb4416686de88db) (w 0x27fe06e89fe8f5f 0x28c472884251975 0x3a7c2128bbe9977 0x452765ca311ca2))) (q (q (w 0xa745f44ecd805a 0x2ac25f4c579053b 0x2f1c3084ecf8916 0x3b462238610978f) (w 0x3b4e2e3848b0c9d 0x3b561dd8e670f19 0x3b5e13186fd06be 0x3a6220cc4190b55)) (q (w 0x3b3c5e04e9984c6 0x172c28d86be9783 0x1fe42f34ed98652 0x170a76dc571165e) (w 0x345a76ec70f0fea 0xa9464d4edf9d7a 0x2e065c086489937 0x2284770c6751149)))) (q (q (q (w 0x3b8e183888c9143 0x4aa478c8f10531 0x2552772c7050e52 0x1d44ab4ee780ea) (w 0x4ac39587c29dd3 0x23c2095c0970936 0xef2395c1a3012a 0x18742fb48f184d6)) (q (w 0x3bae1bc88948c3b 0x3b92776c3f30f09 0x1afa777c06b00e2 0x9046f74ef18baa) (w 0x11cc5134ef3848e 0x187277ac3ed09f6 0x10a40194ef7843e 0x215423b885c9df3))) (q (q (w 0x109428f4ab7956e 0x3bee35d86b90996 0x1136545844d10d5 0x21ae5458abf10dd) (w 0x13641e480cb10c9 0x2afe10f8d929517 0x1aea723c00b1c8d 0x3bfe3498efd865e)) (q (w 0x22a24e6c9cd0c79 0x25b2780c27504f6 0xfcc340496d94aa 0xc1c4264f0383a6) (w 0x17b4567484d90be 0x175472445ed809a 0x98c5a34acf87d2 0x3a4e13d8e92968f)))))))) (q (q (q (q (q (q (q (w 0x1f665a387d91ad1 0x2752782c2631b3d 0x1e8a783cd69140a 0x2fc229dc53f0a76) (w 0x16143554f098816 0x93c1a34f0b8b12 0x3c363ca87830776 0x230c45583071735)) (q (w 0x3c3e2e286be9737 0x1b34368844b1751 0x285650a8e549753 0xef221ac2750869) (w 0x3c460be86fd142a 0x39ca789c05902b9 0xb2c4544f15970e 0x3c4e1ce8f129e2f))) (q (q (w 0x3c662a380b902b1 0x56a78dc0b7021d 0x235a78ec0b70736 0x260a78fc133025e) (w 0x17243274a8d951a 0x32361928c8c9e43 0xc6a791c0b70225 0x98c140431b856a)) (q (w 0xacc68b4f258dee 0x3ca601081169e4f 0x92a795c0510105 0x3cb602c821f0c2e) (w 0x1ee2797c28f166d 0x1aea798c0e101ba 0x37aa799c32f0d12 0x17fc4a84deb83a6)))) (q (q (q (w 0x3b8c4514f35929e 0x23ec18389549dc7 0x2f841838e089e6f 0x1c00687de97c3) (w 0x173435c4f398016 0x2e40894f3b866e 0xcdc6d24f3d8a32 0x11cc4e04f3f865e)) (q (w 0x343ed4f4189f6 0x22527a1c00b000e 0x61c6cc4f45830e 0x25045064d998dfa) (w 0x222a7a3c8e712ce 0x91c6d441fb83f6 0x9140ac488b8c92 0x28b418e42458742))) (q (q (w 0x3d262fe8b82945b 0x14ca7a5c6890d71 0x124c3cd45338922 0x1384049871c9e9b) (w 0x5cc448471d89ca 0x3d4630f8b829e9f 0x223a7a9c2391c8d 0x74c6ed4f5582e6)) (q (w 0x3d661cb8e0e9eaf 0x26144c083231305 0x3d7627e89bc9eb7 0x38527afc2731c29) (w 0x211a7b0c3970726 0x189a7b1c17302f6 0x22fa7b2c1c10726 0x47c41c4e339c66))))) (q (q (q (q (w 0x24844c888a31186 0x1be4377898a9ecf 0x366e6cd88c49ed3 0x3dae48e82151301) (w 0x34be7b18d2f1091 0x3d8e48880751159 0x23127b6cac31189 0x5cc58e4f6f80ea)) (q (w 0x3dce2c78c4c9ee3 0x204228802d0919 0x15c414b4f75810e 0x5f40bb886e9eef) (w 0x5f40c688649ef3 0x3dee1cd8da6831b 0x218e0bb817310c5 0x218c4328181110d))) (q (q (w 0x218e3098b148303 0x25e27a1c9691e85 0x14344aa4f7d87e6 0x11dc0304f7f90e6) (w 0x3e0646188b3117e 0x33ba7c1c50d1241 0x14344c84f858642 0x3e0c4364f87910a)) (q (w 0x22542a089569f07 0x3dfc23b89a49f13 0x21927c5c5690ad6 0x21127c6c17b0316) (w 0x21167c6884902ee 0xf2a7c6cf3512ad 0x2e4a7c7c19704e2 0x31c41e8b970f8e)))) (q (q (q (w 0x3e464548a389727 0x28c468d85d50a3d 0x363c5cb4f939ca2 0x14dc5c94f9580ea) (w 0x2e4e27f8177137e 0x3d6240fc4bf103d 0x184c6264f598382 0x14d43338ba09f2f)) (q (w 0x346c5b44f998a62 0x3e6e23b89c09a37 0x36d27c7c3951f1d 0x2ffa7b8cf831ee2) (w 0x3d9c4c14bff872a 0x262c58389869ecf 0x248c10a89849f3b 0x1d46e289bc9f3f))) (q (q (w 0x3e8e2c685a69f43 0x385a7cecf9d1311 0x29fa70bc00b000e 0x34043134a7f936e) (w 0x331e1cb8cc69a03 0x1486276852109e5 0x331a7d2c5b114fd 0x3e9e1cb861b0d36)) (q (w 0x382e54f8e0b0d39 0x26ea7d4c19702b5 0x326441b89b70d8a 0x36a2362c4770b62) (w 0x26ee0dd82790b92 0x22fa6d4c25b0365 0x120440f4dff9bfe 0x26fc64c882508fa)))))) (q (q (q (q (q (w 0x207e2d889b700c2 0x3eae028813302ad 0x2732012c02503c5 0x85467d49cd8b62) (w 0x15c456d4fad86e2 0x3ebe2ff883495b7 0x30b279cc8991e71 0x3ec61f184371742)) (q (w 0xd27d9c6751931 0xd604080870846 0x108e42f806712a9 0x2a2a722c58d1c89) (w 0xc8c7ac4a8b85b6 0x3e9e0e08fa69eb3 0x275271dc1bd1c75 0x1bb461b49d58df6))) (q (q (w 0x2cae2ab8b2a986f 0x3cb26efc6f31bbd 0x37dc52f4f2d84ea 0x30262c28c0894bf) (w 0x2012707c1c11c1d 0x69473a48058b0e 0x18362c3860c9ceb 0x2882307c5870c1d)) (q (w 0x161c5e3455d8aba 0x6be0d785c09443 0x314a2e0c1a31501 0x1bf47834a818386) (w 0x8ce3778232978f 0x375a2adc55b1e05 0x1bbc4df4c5394ca 0x2e066fb8b809baf)))) (q (q (q (w 0x30d2695c6f51a55 0x1bd45954c358df6 0x3c0e1c58f2c9657 0x2d1a73ac5891ce9) (w 0x1bdc1404b478df6 0x23b637688ec8503 0x2a02754cdf71d51 0x1bec3ec4a8184ea)) (q (w 0x8ce0c382328fb3 0xfba783cbfd1f61 0x8fc72343ef8aae 0x155e11c8226847f) (w 0x1814249828911c9 0xa5c63e865b0c06 0x1ba43fe86750ae2 0x22ea796c83d1032))) (q (q (w 0x195c2f34fb19bf6 0x14ac1528df09f6b 0x2c727dbc6710a5e 0x2c1c70040c7818e) (w 0x5b458e4fb994fe 0x279c2c18dbc82db 0x279e2ff8e6313d2 0x37024f4c2470c55)) (q (w 0x13f44894dbd8152 0x29fc7dc897a9227 0x1b3c2a088a09f73 0x3ee47ce48a18da6) (w 0x228c06388c29f3b 0x31e4ad88831242 0x3ee64918b31111d 0x25fa4aec4fd12b9))))) (q (q (q (q (w 0x19445f4fbb903e 0x165e2cb8c0a9f7b 0x14aa470c7f111c1 0xdc474e4fbf894e) (w 0x3edc57c8b689f83 0x13f47044fb7894e 0x1cdc06348d991b2 0x1cde4898920818f)) (q (w 0x247448c8fb3123d 0x16c46b749139246 0x3e1c4d288251102 0x3e744db850d133e) (w 0x3f0e0d4862a9adf 0x39c33684cd0a41 0x12ee25584bb054a 0x26aa7e2c0e71469))) (q (q (w 0x1f6c43489ab862e 0x21a27e3c7c111a2 0x22ba7e4c8d1062e 0x24d20c6cf79031a) (w 0x2127bcc9391f66 0x9520a8c08902a2 0x3a944374f059e0a 0x24ca7e5c87f110a)) (q (w 0x22027bcc92f1ef2 0x21fc442887b1f66 0x3f367ce8f79062e 0x23927ddc9451f75) (w 0x18422485390cfa 0x2d0c4de8a7f04b2 0x247443f8317185e 0x239c4a0898b12f2)))) (q (q (q (w 0x2e4c4394b439266 0x36343d88f9b1f02 0xe9c3d883a91686 0x2e4e29b89be9687) (w 0x2d0e1d3818d1685 0x21bc7e583671cd9 0x3e0c7c388310d4e 0x3f344db8d6f0a1a)) (q (w 0x12c7e34d6f874e 0x129c25d852f0a56 0x35bc1d389bf0a6e 0xe9c0c683a91686) (w 0x30bc62e8cce8977 0x30dc61a87a30ac2 0x26dc534878d1062 0x21c44378e4d06ce))) (q (q (w 0x26944d0887710ce 0x140c2848f831f0e 0xe9c1d484bb0a1a 0x21de49489268977) (w 0x23124d0c9451419 0x5f445d88c11f66 0x28360be88be934b 0x39ac5c38d171345)) (q (w 0x28345a1c9bf1ce6 0x268261ac6ab0b6e 0x2e1c3d149a191e6 0x181c41988df127e) (w 0x25ec2d88e010b7a 0x98c31e863b0b0a 0x1e8249fc5610aca 0xd8c0d98c990cee))))))) (q (q (q (q (q (q (w 0x25fc4c7847d0902 0x18474c88f3128a 0x30d24bdc9a51d4a 0x25044c589791c36) (w 0xc54188897b11ce 0x244c7bc8f9d1e16 0xea41d389b7104a 0x25ee17d82f89227)) (q (w 0x197435681c918e5 0x24d42d88a4b0cea 0x1fc24d2c92f1272 0x26841b3890f1196) (w 0x18e423e8587046e 0x1aa418a831113ba 0x202c3c689d51d32 0x98c2848503136e))) (q (q (w 0x209440589a5127e 0x1f9c5978a89136e 0x243e2848503107a 0xeec66682891d8d) (w 0x22fc1b3865d02fa 0x262c48e8e1b130e 0x24cc473894112ce 0x13b41f58491121e)) (q (w 0x14246c680e509e2 0x2a2448984f509fa 0x26dc597878d1062 0x243e1d484bb074e) (w 0x19d41dc8367123d 0x1b1449349138d4e 0x246249fc92f1272 0x3eec75286cb1b12)))) (q (q (q (w 0x26fc40588251e16 0x24fc32989b71d32 0x12046834987874e 0x266464c8ddf0c7a) (w 0x26dc40585b1132e 0x11dc4ab883d0fce 0x202c7d2863d062a 0x5f445d85b1136e)) (q (w 0xe9c49f8263130e 0x332249fc3a9121e 0x10247b5843d0266 0x31b45a18cd10fb6) (w 0x14dc44f825d04b2 0x2cc46178c5d0772 0x25044738653137e 0x1e341b3896912ce))) (q (q (w 0x24743a08717136e 0x24cc4c582db141a 0x243c1d483a7127e 0x13f460a8d8c8fb7) (w 0x12ec48787db09ea 0x1f6e7cd89268977 0x243e432807510e5 0x22ec49fc0751299)) (q (w 0x36242fe86e49283 0x26fc40586730a6e 0x261e1af89b71932 0xeea4d0c0e513fd) (w 0x261c74c47538ea6 0x124429b87d6930f 0x374a3ebc5350a62 0x266418a83110b0e))))) (q (q (q (q (w 0x27546c4847d132e 0x1e3440589dd0fce 0x98c4db883d1d32 0x26dc4ee49978b62) (w 0x14244cb499984c6 0x2bc24c3c9870a06 0x265e29b854d148e 0x261c4a684771331)) (q (w 0x266625d83a71b3e 0x3dd423b82571399 0x15340288531124e 0x324c45781731122) (w 0x26960b5892f031a 0x22ec45984771399 0x26644d2826302fa 0x28d24d2c4bb074e))) (q (q (w 0x363443789ff81ca 0x305627a84fd0a1a 0x30d61d388d10fb6 0x2efc7898f7b02b5) (w 0x30de496802b005a 0x3402c839d02ad 0x30dc087831f064a 0x3740b988910166)) (q (w 0x5ac0c68c93115e 0xe9c49688d1186a 0x43a61ac9a50976 0x21ea61bc0b30326) (w 0x27540ad83170326 0x1e341af8a4710b2 0x28c4db8e9900c2 0x28e13189970a5e)))) (q (q (q (w 0x13f44cf89ff1b19 0x261c3e080a309ea 0x30d44d283a90976 0x56c1cd800c8147) (w 0xac0168bbf1e26 0x221c06e8c370166 0x1ee40c68c931172 0x16c40b58a7f05f6)) (q (w 0x5f445d89cd0aca 0x30d413180a3030e 0x28e25d83a7134a 0x129c49a857115a9) (w 0x13b41f5859b0ade 0x363443780e509e2 0x1f6c27a84fd0a1a 0x24bc2d8883d0fce))) (q (q (w 0x363225dc04b0092 0x216627a84fd09da 0x234405280ad0fb6 0x4cc44844bb8976) (w 0x1f6e25d88af02e6 0x4bc4c3cf4f115d 0x12ee25d87db11a2 0x1f6e05289a110d1)) (q (w 0x5f40c38133110d 0xe9c05184bb1332 0x1ee40978886932f 0x26640be8187132e) (w 0x28e1d380a30976 0x254225dc4e31b19 0x266645f899780ea 0x3dc443240a38146)))))) (q (q (q (q (q (w 0x2c424cfc0bf01ca 0x129c43e88810ae2 0x14bc216843d0922 0x3e0c2a68b970a62) (w 0x2fc072899f10ca 0x2a243fc89d70e6a 0xac00549a1965e 0x2fc5cb89f0934b)) (q (w 0x27fe24f866c93e3 0x221a523c19302ad 0x261e4c3818702fa 0x261a56ac17d0f71) (w 0xb1c164816b1cf2 0x5f44594b11855e 0x15342974c35924e 0x24bc0be88ba98e7))) (q (q (w 0x2b5656a88d09a0f 0x20a6b7c133025e 0x26426c4c193005a 0x16646054dd39d4a) (w 0x260c54689950bce 0x14c4216843d12aa 0x1ed43fc88a30a9a 0x98c4eb8b2f1b32)) (q (w 0x24841d389371312 0x24844c4897d1ba6 0x28c1d389370752 0x256c5bf89548b33) (w 0x3484297842d0952 0x1ed445189910a9a 0x98c4eb8d991d4a 0x256e49083a7126e)))) (q (q (q (w 0x20226e9c0e71ab1 0x26241d4859912b6 0x4e42ccc0a312fa 0x9a4136831a92b7) (w 0xc6e27a887484d3 0x228c1b28e991311 0x24dc4ad89210266 0x21d62cc83a70146)) (q (w 0x28c43a81371011 0x3c4134495b8b32 0x31c6cc8559166e 0x248445183651186) (w 0x2b44ad812f1a92 0xb6c43a8809014a 0xe9c05189371312 0x230a063c5990236))) (q (q (w 0x24dc063826982fa 0x29c2051c3a70146 0x69432f40c791d2 0x1a0449845998346) (w 0x2d0a43ac92f126a 0x317435583150b6e 0x20f44d48675160e 0x23c2474c9b70f1a)) (q (w 0x2ce446548f1862a 0x27ca4adc1a10346 0x14dc2378a991626 0x20f44df80611352) (w 0x2a5411d8e0e9627 0x2a546e14e1b9f2e 0x6b40d481b90356 0x1b3c11a88e49cdb))))) (q (q (q (q (w 0xd9c6178c5d0d56 0x20943c685390cea 0x26fc22489b71062 0x14247634e799382) (w 0x23a46178c5d1066 0x3d3e4db878d06ce 0x345c5a1879f1e11 0x30bc29c8c5d04ba)) (q (w 0x1e3427e89c1137e 0x2d0e4eb87c9136e 0x1aac14b83af0b2d 0x1b8c33985fd1eba) (w 0x209427e835f0dc2 0x85459787f9136e 0x26dc3c680bc8b2f 0x1a9c73586d0817b))) (q (q (w 0x30bc62e83b91a2e 0x26dc418878d06ce 0x8ec7cb4c2f8a12 0x16bc3254f09952a) (w 0x1f42325c6ab0d9e 0x1f040ce878b11d2 0x2b6c4984f5d8f4e 0x14dc40c87f91ee3)) (q (w 0x26fc41e8b2f1626 0x101a7bac92f126a 0x12a47e44f79883a 0x1384078843d1b1a) (w 0x15c42ca83191262 0x1de43808c7d0512 0x14bc29887a30922 0x14f429c84130b72)))) (q (q (q (w 0x26fc4e086ab0a6e 0x19d44958925160e 0x1f2448689b7104a 0x165641e881913ae) (w 0x17c429885fd151d 0x31f42b88931087a 0x234407288590922 0x143460a8d8d10de)) (q (w 0x15f416d859509fa 0x26dc41889390cea 0x210a2cac92f126a 0x11bc25783df07ce) (w 0x1b2446247799382 0xc5c5e489bd1f42 0x210e4db878d137e 0x220443888671e9d))) (q (q (w 0x210c436888510f6 0x26dc4128f0b01ca 0x2c9c2c68d729087 0x10e43bc849d1086) (w 0x11bc05185950012 0x1de61d383a91382 0x210e38081a311d1 0x210c7cf8edb1309)) (q (w 0x31bc62e8ec690cf 0x21c646f891912fe 0x247c4c788eb1685 0xf34205887110ce) (w 0x27044df8d8d09c2 0x20644eb87c90f1a 0x26dc4128f0b107a 0x23a67ae8a0a90cf)))))))))) (q (q (q (q (q (w 0x10b43bc88670952 0x14dc29785310922 0xe9c1d48595137e 0xfcc42189528ef3) (w 0x37e41e6840b10e2 0x3c2c297849109c2 0x20943e488190a6e 0x20f44df89c10f1a)) (q (w 0x210e6c689b713ae 0x14c4254843d11d1 0x1de44218b930a5e 0x1de61d383a90b2a) (w 0x246448f8d5d1235 0x210e48986d106ce 0x31f427886a519a5 0x2614442857101ca))) (q (q (w 0x14dc421897f131e 0x13d429a85310922 0x1f9c4db88310f1a 0x246a352c83d1032) (w 0xf4c2c185711e9e 0x219e38086590346 0x25ac4a188eb185d 0x160c43848e9923e)) (q (w 0x23a432c886707a6 0x1e3428489131086 0x20f440c89b71062 0x3e7c555898487a7) (w 0x3e0a421c97f131e 0x14dc072883306ce 0xf4c248852f10b2 0x1a94216884311d2)))) (q (q (q (w 0x36342868b2f0ff2 0x10f443446a589fa 0x143442c853501ca 0x13d427e8d8d1f8a) (w 0x1e3448986cc9087 0x36246ee48679062 0x1c542378867110a 0x17f429b855307d2)) (q (w 0x17c429880450b1e 0x2ff42868cc10bf6 0x3d3c3e84867936e 0x282c3d3819d0f16) (w 0x219a434c7c1119a 0x210c24e8869087a 0x13f46c68fc50d4a 0x16542be877909ea))) (q (q (w 0x16561d380a30752 0x21ec4408adb10f9 0x2fc07284ba8d4b 0x1de652e81e28977) (w 0xabc433c2cb1a3d 0x12ec3bc82f9015e 0x124417d83170d4a 0x14dc237852f017a)) (q (w 0x1f247ba89bf1382 0x1fe441e881913ae 0x16542be8e1b165e 0x12ee1d383a90146) (w 0xa5c20385fd17a9 0x23444d0857109e2 0x24bc48689351262 0x15f470d8b2f0ff2))))) (q (q (q (q (w 0x363427a8fc50146 0x12ec28683a709fa 0x267a203c3a90b2a 0x143429788590a9a) (w 0x382a434c4fd1b1a 0xbec370811505ae 0x95c1dd83bd06be 0x35ac2788a57083a)) (q (w 0x287c35283e901ca 0x2e7417c411599d2 0x288a352c2fb0d4e 0x1a9e6fb864f1ad6) (w 0xeec1de86a51491 0x11bc3bc86a704ae 0x14dc2a68715133e 0x21a4248849d022a))) (q (q (w 0x13f42868d8d080e 0x20643fc84bb09ea 0x20f4597878d0e6a 0x28c70d89b713ae) (w 0x4562ca83a90afa 0x101e4978f711269 0x36341f988711251 0x2d0c48844bb879a)) (q (w 0xf346fc892711aa 0x3c2c270840b0976 0x27043c688250f92 0x13f44db89d7137e) (w 0x124425383a91b1a 0x45432983a70a5e 0x15ec2a38b688b2b 0x129c2768843133e)))) (q (q (q (w 0x13f428687351b1a 0xea44df89d709ea 0x16562ca8537022a 0x2c4d185d31569) (w 0x1b74370862106be 0xbec3bc82f90afe 0x287c5358877017a 0x363427180bf09c2)) (q (w 0xe9c25389d70f92 0x15ec14e852f0922 0x6ac4bd80bc8d4b 0x2fc35288d1034e) (w 0x27042718b1308de 0x36344eb84fd0f92 0x14bc24884ad094e 0xe9c05181150b2a))) (q (q (w 0x363425388688d4b 0x275c4df873509fa 0x16541d486a50a6e 0xbc2154115822a) (w 0x150441945958ba6 0x1f4450588d106f2 0x4d409b81390fbe 0x24e42a088908d4b)) (w 0x3e7c598889c8d4f 0x1a9c5228cfb042a 0x4cc421cfb9137e 0x8698236))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(17,118761685926023),(18,126457193234599),(23,954875282531164297),(26,53198934889711963091337350),(33,544755279439118145865691332752),(46,62871706577759590912499848),(48,544987237864570912),(77,129660319644891343849947155),(78,534854176828936409132123234440),(79,8117414157133615882380),(81,74962256289190918019350622),(93,544757697290793403921059741836),(94,5131994362031248947700329339093024),(99,4722789856972504301585),(138,5030607089437723988162086133547040),(149,34457485285851971472023562),(157,102265051635847),(164,212523165492200682788326650029407069528578917757329434),(165,100059920646177),(168,7674696811760307019912),(170,121508719665298),(175,127001244287006),(182,86441664356061265778647062),(191,1139547611097038878),(192,10470228001),(194,1139543210903052318),(198,12886147105),(205,515041091276016255618669183112),(206,80273610948643),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(215,911232676960712175905661231149),(216,1427402879245769241828179982856112097452228642),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(227,194621209362531),(231,13208413748962376736809),(232,174245343079428345645767602044337593270303),(234,255045873673483131460744527882),(235,91284746525816695933976616),(240,100066833784966),(241,126455112851590),(242,126456052375686),(253,15436406921),(254,9187528014429429596364),(256,72543223887198110849573004),(268,13355924648406880313355),(269,10994736881380184383498),(274,102266125508746),(275,128654404575370),(281,4612109405175234887709),(287,1067478468093370536),(290,41875144472763757057525538908229812372),(308,136347495440417),(320,4464535439940503601184),(330,11289668611578937106450),(331,1630362445917470779),(332,11289920815357093109778),(334,1139544311555612853),(337,8892398125847945208020),(340,837769598330101906),(341,1089973376620331187),(342,1089971177462849682),(343,1089973376486105234),(344,1089973376620322962),(350,4612109405175234822173),(353,4237315833064303522959802078134545244209348674),(354,972895730301067431),(374,837771247530205330),(375,1121523866068074712),(377,1094498968695120058),(397,118211593576471),(401,139104932995265),(424,9335174031210683580598),(484,963870386016215063),(489,23021349496673257682830516782921219635302346792992),(493,14794739153262386675778),(503,67797402372312751034098613982509678602),(508,12027664488512367419398),(509,12027736546106405347334),(512,1044953873154768926),(515,61484137663799689551095824976488644672),(524,1044962121707233446),(528,136903225057464),(529,16644178040),(537,1486230763086635018),(538,8892267487368991449233),(550,1116992773347090489),(555,7674768884197953249416),(561,1044936274593112094),(566,562985691509030944),(573,9187577560622870315189),(588,1522263958689046546),(589,1522279351851835410),(605,29232842953608411533423357210163523658367711633440),(606,114852675792881974466011165),(608,1085492868750647441),(615,66498926925102680015872140),(618,16913465473),(636,9335151509361906786461),(643,423374102792110105),(654,136354006221005),(656,9150553451042148909206),(660,1058470171407368347),(665,120959836307539),(669,15052993575241854238749),(682,1585335794150318160),(683,128654740119690),(684,35738154893343),(685,38689869460746877604061239),(686,26599578080272879938953242),(697,194620672491619),(698,194621209395299),(699,16242262243),(701,15705358563),(702,16242229475),(703,136355885244595),(714,4888595568657767060404891605606545),(715,344402311690321853310926961063593574375483),(716,203417369329699),(735,13282160193960348811304),(736,2028404386284037923462673126735878),(737,891425031574052344718489354278),(747,1117024664621465800),(748,1080992019110232232),(749,614088687900872197106937569428),(750,1117024664621220008),(758,15906463915),(764,9187577560622870315190),(774,277331515939561726010775109666),(775,307042076882487431396084695084),(776,13429788193594314162220),(782,1058458625931321514),(787,9335151511563211866284),(788,1135037413930442924),(789,9298240006267967209642),(794,316949224232488240312916312096),(799,120960373448861),(800,3837386676579871416342),(801,4612194984016132948048),(805,517291676324204106244210165136801445642300),(818,134704335896755),(831,19940793260981850140194676532354359330),(832,38689869460746878073749542),(833,13724936103172250435636),(843,9335156008563756302517),(844,1135043461982863572),(845,9150688575525389566132),(846,1117027414004367540),(847,1135041812513849524),(848,1135043461982617780),(850,623994926896310326270159167582),(851,1135012669683376192),(866,316950433453541336762647511119),(884,28455207006),(895,14351864145614343323654),(896,13651153631026661179442),(897,14499438098204019736582),(898,14647012050793696149510),(899,14315123789751604543522),(900,2312442300355490579888528234397714),(901,14942159955973048975366),(902,15089733908562725388294),(903,15089887040847405711394),(904,3449143),(905,3023169),(906,576512435524599840),(907,3547451),(908,3121523),(909,2271889873848535090615370251567138),(910,3813555389741971526666017119122403945823158278),(912,1139544311152943261),(913,3449113),(914,3514649),(915,3547417),(917,282270278373146871828672757766),(918,3514653),(919,3383583),(921,2547999),(922,3514655),(923,1117010367815032890),(925,3318049),(926,14647165183078376472610),(927,14794739135668052885538),(928,28992077918),(929,3187043),(930,50180425894264476946820392258879422498),(931,120956615057555),(932,3186987),(934,14647165200672710262850),(937,38688024574640084572487712),(938,111834825621627466419028018),(940,3481903),(941,3547439),(942,3186995),(945,3350835),(946,3383607),(948,3121473),(951,3547447),(956,1085493967993495686),(957,124829707924541934716543018),(958,3416379),(962,1612345298024710199),(964,3350845),(965,80273610948675),(967,86322065752122),(971,3547457),(972,3285329),(973,2028448957264014187361744988487686),(974,3318087),(975,3318099),(976,14942313105852063088706),(977,15052993570294320398402),(979,80273610948709),(981,454634856505791655805331191643960242651202),(983,139104060121269),(984,136353804386393),(985,3481935),(986,3514703),(988,80273610948638),(990,3187027),(992,1035908187906162790),(994,3383639),(995,3449175),(996,3514711),(998,307039356319737415769300418588),(1000,1089951383434608754),(1002,5050916748228279681007576045551648),(1003,500174324238138663901440770070),(1004,4169450600000951689248),(1005,55314075418151553732362264),(1006,139104597409997),(1007,702641815480746012),(1010,3383655),(1011,3449191),(1012,1616823056242884630),(1016,2535581007851665260734022372622370),(1019,3383659),(1020,3416427),(1022,3481963),(1026,277331515939597768003812868140),(1028,1116972981198831736),(1030,139102985822269),(1031,139104060407989),(1032,1099011914909311159),(1034,65289669010057027776749704),(1035,111834973357709642949214290),(1036,3449203),(1039,174245177351909006016041879818898118295584),(1041,136355885326525),(1043,316949224343168706955740381216),(1044,10551929453568162258970),(1045,117657945448526),(1046,1090000867430719627),(1047,139104060145757),(1049,4612231017210527318076),(1050,4722929496601989464156),(1051,62128581705807),(1052,11585118287070851473434),(1053,55616491349509745386070151),(1054,28186771550),(1055,1139543208688459806),(1056,4722789869618968805446),(1057,41875428426497300379507895306155196442),(1058,10201727009),(1062,9150404794861318774800),(1068,115458788237401),(1073,9335137998015349399721),(1075,139102986346675),(1076,41875428426497300342663965446737952800),(1077,1116998270905163831),(1082,4908922549542408554641803662852134),(1083,1035945574924869696),(1093,9298244509318241558704),(1104,7707939644313202640124046998339644),(1108,1026919683100868776),(1124,819735405792378934),(1126,837749804301860922),(1128,864771402066083904),(1129,96718788228419618752167965),(1131,80273610948686),(1132,9150548929847785488473),(1134,1085489020191482032),(1136,2329668603827925542803029412029136331589442111276283396130),(1138,2454431560583041301546289728946210),(1142,4612194984015461744688),(1144,96718788480624495413166097),(1146,1135006073687965820),(1150,8486186851288941322263),(1159,1245208),(1183,15435874335),(1184,1884262),(1196,14315123807345938333762),(1197,837739905743609882),(1198,1135024762164027481),(1206,15369650290),(1219,12886179873),(1222,626471412470831097305934168220),(1225,1504246261309063238),(1226,1504264403250921542),(1227,16107044895),(1228,1966192),(1229,125359158403281),(1230,2941249),(1233,4722789856972772868128),(1234,68915413320603656676008073),(1235,1094503917571219657),(1236,3449209),(1237,36574175471422335386648601),(1238,1094503917638443206),(1239,1026940026482163865),(1240,83571004612638),(1241,299615645461918801333137440793),(1242,13872496542763753201752),(1243,27717009502),(1244,316949224343213723158590046230),(1245,9298244509318174482601),(1246,4722911482202540408888),(1247,576512435524665376),(1248,576512435256164384),(1249,131951059673118),(1250,3481959),(1251,1049465171511795922),(1252,74962256293719262833090758),(1253,1026940026280878283),(1254,38690090848697360352673840),(1255,3547423),(1256,1360143716006101034),(1257,2515288693821595256373964144181282),(1258,1441214007528063008),(1259,28723642462),(1260,1040450275608043655),(1261,911162559004888571988586995760),(1262,1020099166546584232057572294688),(1263,1094477525801844870),(1264,282280554095039643588122443794),(1265,11437526296992653131814),(1266,1135043461982617785),(1267,4237642543515028428393852329292736487647182882),(1268,76171182140359338062487722),(1269,118211527385238),(1270,126457864577158),(1271,837771247731761298),(1272,453131696050929501380190355480),(1273,1139543212648366288),(1274,76472675527300427052957836),(1275,1121523864993988761),(1276,1139547611231568050),(1277,1139543212648317130),(1278,1121530463808848073),(1279,1099011914171326642),(1280,851266649557827614),(1281,3514721),(1282,2892097),(1283,12885958686),(1284,2580767),(1285,1134987379708313724),(1286,131948912058401),(1287,133605160050886),(1288,9187577554575019221164),(1289,869298643206905886),(1290,11843201539279130247199),(1291,316932297130984129881297854486),(1292,94909679945352030299062331),(1293,2810167),(1294,1292563883072208918),(1295,16980418780),(1296,307042983687456028022492430370),(1297,139103523545288),(1298,1117010367546597430),(1299,38688873246482259215908886),(1300,3416445),(1301,1121530462063755417),(1302,2434136759790973803798492227059736),(1303,16980418748),(1304,1139547611231617208),(1305,16309330098),(1306,118761685434515),(1307,18136064257745605194104854),(1308,1139547611231699122),(1309,1094504467595583658),(1310,1139547611231748312),(1311,16644055070),(1312,1139543210634641553),(1313,136351656714294),(1314,1134992872366907451),(1315,56825306493165181198278796),(1317,13208413754460270542886),(1318,1053905541636317214),(1319,1085473625149415454),(1320,7563885732483294199948),(1321,136354877939814),(1322,16309330130),(1324,9334975834338937225364),(1325,118211795427475),(1326,132505111175335),(1327,9150670557827942449320),(1328,1035930179346415643),(1329,16644964481),(1330,16711983288),(1331,132505715417264),(1332,3481969),(1333,9335147001364232749195),(1334,129206173802669),(1335,1121502422503882782),(1336,11806492703664302718993),(1337,6494024117452704669832),(1338,132502963200105),(1339,95),(1340,864792845160382608),(1341,1026938926702100680),(1342,35063091961344752762634262),(1343,4722911475605470642232),(1344,1121528812594897041),(1345,2028404384168011861222355525255174),(1346,264949393987766173110248816646),(1347,1135043453391888414),(1348,3416435),(1349,83568722632727),(1350,1117021362931564587),(1352,11585073225236054728730),(1353,129207784136843),(1354,1139543212648317098),(1355,139102986403957),(1356,1139544862318485724),(1357,864757652734271518),(1358,1139536064144818376),(1359,1117027414004408500),(1360,1445686270402904086),(1361,120960373448851),(1362,544987238133006368),(1363,1103514963975757970),(1364,7121204408759574691976),(1366,139102986403949),(1367,4722848419710847377458),(1368,1085497268072218825),(1369,1396172513092231218),(1370,132506722107441),(1371,16107307089),(1372,1612416766616289350),(1373,1134973634403524686),(1374,14020088508102268911676),(1375,1085496717980688557),(1376,133605092835482),(1377,13577366650333239574576),(1378,7084252354570109820987),(1379,118211594215559),(1380,1026942225639637192),(1381,74962293209726508034818248),(1382,1139536064614637756),(1383,616564567905782101944015618126),(1384,128657626120396),(1385,1026940026280837319),(1386,864771402066083873),(1387,9298280542513911234761),(1388,8634112159971199967296),(1389,916185046192899905250831196263),(1390,1035926881885814886),(1391,136903694680169),(1392,7084382990303103352984),(1393,9335174029561080512725),(1394,129206710386827),(1395,1950089428668399638),(1396,58337054090517623562469515),(1397,9298280542513307254996),(1398,139104060407869),(1399,139104060383445),(1400,28413151358205853526523936),(1401,133605160050838),(1402,139103993176218),(1403,8412683683694915035271),(1404,133605831188693),(1405,133605831123098),(1406,136905573990569),(1407,118211594494102),(1408,14094540954),(1409,10551929440923711389721),(1410,1094498968359362743),(1411,4612231017210527285304),(1412,127007620407462),(1413,1099011915513651410),(1414,11806479192865420607517),(1415,133605831123122),(1416,4908818549280445068714057414041633),(1418,1085497268072095913),(1419,13356005721448725102666),(1420,1121528813870252208),(1421,132502963167313),(1422,86441664356061815668711446),(1423,139103993348301),(1424,1657386792527913033),(1425,129208119345182),(1426,1657386792527921231),(1427,9298244509318241714380),(1428,1085494518957400233),(1429,1585333594590093344),(1430,126455716831366),(1431,27918336094),(1432,4722929484506018873373),(1433,15200693646216236204092),(1434,13651113095329265180691),(1435,4722789854223926706202),(1436,4722789853673566847002),(1437,1035946675981140168),(1438,2535600816102142132265419658395682),(1439,4722789852024635015190),(1440,38690090763120168722120729),(1441,1427417853996306228848107348719363698261770272),(1442,1950088878576943126),(1443,1657386792527716417),(1444,15906521293),(1445,626472924366164552817562976456),(1446,134156727894231),(1447,13208413754460270772294),(1448,1121523315976634537),(1449,1121523315976364201),(1450,1121529913046130869),(1451,8966176093294126874824),(1452,1044962122311319752),(1453,1121530463808970968),(1454,1139547611231781084),(1455,9335174031210750705864),(1456,1080992019110232231),(1457,940909693458982192140555878460),(1458,1121529911972389045),(1459,129207381934285),(1460,9298276039463033012434),(1461,4103505916690493054526937070523963172245274690),(1462,36574286156393677350109216),(1463,7302553858654636807934968194465862),(1464,1121530461929537689),(1465,115462278439051),(1466,9187514494833447813320),(1467,73752592536779443454320793),(1468,139104530301141),(1469,9039940542243771400392),(1470,115462748348618),(1471,12322934004626561294410),(1472,76171514199765411257778348),(1473,1121528814205984976),(1474,11806425149669825052697),(1475,123617277192009961460531234),(1476,9187573055923462799573),(1477,1121498023584800846),(1478,596758433233301074223644999712),(1479,12507189738243388162054),(1480,14764630043),(1482,1040449725516931207),(1483,4722789838828884672534),(1484,15975456864322930016288),(1485,614073270333130938950187483166),(1487,1139544860908806301),(1488,9298240006267967611082),(1489,76171292834334579537576138),(1490,1666466560019808338),(1491,1630433370859986986),(1492,4237315833064222388369022851401518292576829506),(1493,9298280541963685331113),(1494,13577366650333239771215),(1495,14765604891),(1496,117570471193471488694116358),(1497,9335174027361922941128),(1498,9187564043226314358984),(1499,118761685434451),(1500,1139543212648267957),(1501,9335169527061367455956),(1502,7627077366491404415415201427030088),(1503,1139536064882999453),(1504,626470506366937860168507170961),(1505,1666456664415027250),(1506,9335146994218279608473),(1507,4169378535259148582944),(1509,113652604392412726822567977),(1510,1085494518957547718),(1511,1085494518957662409),(1512,1121523315976626377),(1513,8966203116541158547657),(1514,132506990485703),(1515,132506990485680),(1516,2908499),(1517,1085495067505336465),(1518,623996742166823858302160109778),(1519,1094504467595583690),(1520,74960116241692341310070841),(1521,1139544311555875029),(1522,1044962120432017577),(1523,972895730301067417),(1524,9335147005214604058805),(1525,1139543212782485714),(1526,12322848430735546228806),(1527,67963555842068352477073370509482319890),(1528,846853145309238579751365017670),(1529,129207381745803),(1530,129207381500043),(1531,7708226811946787237148528652976173),(1532,111838108835827811588161620),(1533,1179727),(1534,132506923581645),(1535,8412584596254762442891),(1536,968389381894381703),(1537,86441664356074460052430873),(1538,1630361895557636173),(1539,8892199941622528737425),(1540,297137347494716228791800496162),(1541,576512432571498534),(1542,1040450275608510665),(1543,8892371093253520957623),(1544,103916332474506),(1545,1094492920508293259),(1546,7084373963858502164544),(1547,70124486732194071539032209),(1548,127008761258150),(1549,139103993176251),(1550,1139544861445783740),(1551,1085481872358776937),(1552,118211593429015),(1553,1040450275608019079),(1554,9335137998014275797193),(1555,1139543212648243401),(1556,15200693613226860347424),(1557,63475173277808086433841299),(1558,1089992070465749194),(1560,12618523257621661278278),(1561,940873120095347681622732800057),(1562,12885540897),(1563,55616380669045303061651592),(1564,9298244509318174605513),(1565,118761684885527),(1566,1666466566462398514),(1567,8929278094948869767372),(1568,125359158263965),(1569,2434166482744992868098160277864488),(1570,297137346941367964621597106216),(1571,1044962122311057576),(1572,1139544862318362829),(1573,136901546647641),(1574,1062978719843827884),(1575,1085496718383489169),(1576,12618090908207934595091),(1577,623997044361407791257462669479),(1578,623997044361412293759726158028),(1579,1121521666105204940),(1580,102266125508763),(1581,1040450275608289415),(1582,11806479223652350337056),(1583,1044962122311344342),(1584,1121521666105114777),(1585,623997044361412295409798979800),(1586,1139539913106604205),(1587,10335526995),(1588,1121523865061171353),(1589,96718788498638895130804256),(1590,133605428011155),(1591,11806479192865622065184),(1592,1121528813870399704),(1593,139102315061402),(1594,1139540462862344349),(1595,1139547610493149365),(1596,1139544860908806325),(1597,1139547609687875765),(1598,4722888963654916227154),(1599,108208048433055081739894822),(1600,1135041812513849533),(1601,1139540462862180509),(1602,1139539913106366621),(1603,1121523865061089449),(1604,1121528814205862057),(1605,9335174030111171870889),(1606,65288746528717261354746001),(1607,75263602025646816876478609),(1608,864788446711185552),(1609,12886081569),(1610,1139544862318485692),(1611,132502963200081),(1612,4464634545523806421080),(1613,133605830877331),(1614,9187573055923731357912),(1615,8892393620597372199057),(1616,5050916748228279681007576045543456),(1617,9298244509318174679241),(1618,139104597278893),(1619,9334899240155291967536),(1620,9335174031210213744855),(1621,6494033124652764766344),(1622,1026935627563204762),(1623,1121529911972421813),(1624,1139544862318100653),(1625,626472924476876542457211945160),(1626,76473745663681218561597640),(1627,9187573052624927908041),(1628,819738705199775883),(1629,76473745663680668939780273),(1630,1490998),(1631,12027736546106740891654),(1632,1058470170803519626),(1633,1121515068766748853),(1634,1103507267192979656),(1635,1139544861915488429),(1636,1026931779137937562),(1637,64383048328715367900954771),(1638,14020088512500852293692),(1639,123616834470152191827386402),(1640,52174511276858908223245567086349860904),(1642,1121529913046376658),(1643,1026942225639629000),(1644,1139539913106628796),(1645,133604220297363),(1646,132506923409578),(1647,9335137998015148269772),(1648,65288783476248604570755208),(1649,851282596369686674),(1650,1044962120432017543),(1651,15200693644017212915800),(1652,9335169527061703000269),(1653,1121523315305160857),(1654,1121530463137489065),(1655,1139547609419415733),(1656,50583440990233),(1657,76473745668182069678473425),(1658,1121523865061171361),(1659,1139544311153000629),(1660,1139544312226742453),(1661,4722789854223926640666),(1662,72846340947973834312122568),(1663,1121523865061171369),(1664,9335151511563211866289),(1665,1135041812513890484),(1666,76171514204269013099806900),(1667,126456722931745),(1668,116009685147786),(1669,1135007172125237302),(1670,12214255647),(1671,123615100291544634567647238),(1672,28723126303),(1673,14315123796898967068706),(1674,96718788228419618550841369),(1675,14905419607257672720418),(1676,29922832695026112912244742),(1677,9298276039463033053394),(1678,1094503917571219669),(1680,14765605011),(1681,139102986313901),(1682,129207784546474),(1683,73450914551760238665187532),(1684,1121529913046163637),(1685,7708187196958688130282974318657616),(1686,1139543210836074669),(1687,10470162465),(1688,75263159357832243644145800),(1689,1139536064144801946),(1690,1121523865061097589),(1691,12212194965348715659298),(1692,13577871061738244931632),(1693,972895730300936330),(1694,114912589840528),(1695,119311374590104),(1696,98416425255046),(1697,134706416558269),(1698,8966135548799832473746),(1699,114852675792886373519163437),(1700,1035946125889290374),(1701,1035946121862733958),(1702,133605831139506),(1703,133605831139509),(1704,411077715929231053555777610326019267510278),(1705,8966135551548611543186),(1706,1040455772025569414),(1707,16616688722534411402086033104557981706),(1708,1094500068206264470),(1709,8523422700980582056135),(1711,15369437304),(1712,11031603344631304355874),(1713,1878064824006098994),(1714,1117019163639873575),(1715,11437499272096421175334),(1716,1585329197416046624),(1717,128107534688406),(1718,1581110),(1719,864777450520887329),(1720,1040450275608436886),(1722,139101778190490),(1723,1089992620221554834),(1724,9335147001364501561498),(1725,1121528813870399654),(1726,11585118260682304167978),(1727,108208048433055081740124230),(1728,13651113095330943262770),(1729,1121528814205796553),(1730,144),(1731,12617969311018801094687),(1733,1657430223572795496),(1734,1753174),(1735,102265051004955),(1736,1080966175620202523),(1737,1085496717980573866),(1738,562985691509047338),(1739,105560700207153),(1740,423374103060545565),(1741,138548935098401),(1742,12885549120),(1743,1572928),(1744,133606300901577),(1745,837768498281513018),(1746,98967590600734),(1747,864790096045736000),(1748,122105677195626758332022818),(1749,1040455773099180166),(1750,1094503917571063974),(1751,1094503917638443174),(1752,9335169510015111635099),(1753,1139539913509134509),(1754,1116978479696125980),(1755,9150634525731381903510),(1756,1139543212648366256),(1757,224308023312483),(1758,1053926985334677642),(1759,8966153565944704819334),(1760,128656954572938),(1761,9298276039463032750258),(1762,1135040155125456974),(1763,1139547611231781052),(1764,819711762869313590),(1765,8486321992267675230262),(1766,53199082463666751790989448),(1767,1053911039865626654),(1768,7969961829223346929810),(1769,8966144558747664728211),(1770,1139540463399272636),(1771,563001636642553888),(1772,120959836332171),(1773,13208386729564038815782),(1775,13577348635934797389872),(1776,5436063761),(1777,1085494518957547689),(1778,1085466478122246174),(1779,65289410570967669760229521),(1780,65289410719586457463455889),(1781,13208337187767973437495),(1782,869298093518282912),(1783,1121528814205984944),(1784,914332989407846546),(1785,1139547610761617589),(1786,9335174030111037751517),(1787,16175112368),(1789,56630687883294),(1790,9150666051479267508390),(1791,16106790942),(1792,9298276032309361516649),(1793,133605092892873),(1794,1121523863249158325),(1795,9002839832431151603742),(1796,1116991675178483832),(1797,9150688575523980214422),(1798,819740354534367366),(1799,9335169527061702738093),(1800,1135043461781430389),(1801,76171477310752275358351477),(1802,124806650757288),(1803,1026919682631073959),(1804,1135041812513841332),(1805,76473708765689471985008826),(1806,113643749955257346237980728),(1807,133605160050823),(1808,120959836577949),(1809,515037464498629473723766415390),(1810,129206710657163),(1811,9335169527061367193780),(1812,9335169510015715664027),(1813,8412710711340798935190),(1814,9150580474289180573846),(1815,1139547609755197624),(1816,968374535332282392),(1817,131951059410974),(1818,698140964632444958),(1819,76171514217785310546690228),(1820,9298280542513306992820),(1821,9298280542513239957673),(1822,4192710258614144095408718211193115768867061794),(1823,11437499272096421175318),(1824,1121521114201645228),(1825,133605092581515),(1826,133606300901530),(1827,1026919682631098536),(1828,98967590600782),(1829,126456051646503),(1830,233104854622302),(1831,16175112385),(1832,1139547611231748280),(1833,9187564043226314096808),(1834,11437373169657520111647),(1835,869298093987987513),(1836,1139544311555645621),(1837,11806492730053185994784),(1838,11437247068317056942099),(1839,1121523315305357481),(1840,16711983320),(1841,13356005721448725102651),(1842,972895731106341011),(1843,3383424),(1844,15975425339125202829350),(1845,14942425704639981224002),(1846,74962367019223544285446278),(1847,91284894117785883143143462),(1848,222109000056931),(1849,15053106169082238533698),(1850,37783396502000237560561704),(1851,123617129618052973334986786),(1852,1427417853996326518685351272995557442326904864),(1853,13208413754460270772279),(1854,133605428256915),(1855,1914089222441812010),(1856,2535600816102142060197929076195362),(1857,8560329705972183736487),(1858,1121530463808970936),(1859,623997044324487282614945054891),(1860,4612194984015730294826),(1861,770184260119650354),(1862,9187573055923462774873),(1863,1121529912375124149),(1864,117570471175457090184601610),(1865,9335137998015349203089),(1866,64684246671374755394920582),(1867,9335137994166387581104),(1868,508958439301939232),(1869,921139219441970303187357696050),(1870,11584825526706189361181),(1871,1139547611231649980),(1872,13872496542763753201720),(1873,1139538814132003033),(1874,4612194976866689835040),(1875,1630427866926506043),(1876,1085489020795486384),(1877,1396182408629731369),(1878,7870342485614900700145815564681250),(1879,11437229051169768464411),(1880,16616688732437931716369072554770653190),(1881,262474119626695491017844785186),(1882,9335174031210683621558),(1883,1522263958689046551),(1884,549957784193497929607120731413282958934050),(1885,75264635322574957832405161),(1886,1823994135250722834),(1887,950361788171845811),(1888,1139543212648169648),(1889,963870386016665623),(1890,8966176092743229816966),(1892,129206173704365),(1893,76473745663674069051441309),(1894,65289410679054060817121425),(1895,1085497268072161425),(1896,13429788193594314154028),(1897,1085494517279621265),(1898,576496490458251296),(1899,103911432658976),(1900,1121523314298642585),(1901,38689869460746878073782314),(1902,487304290122605574901487157182466651111458),(1903,247607957531410640064389308434),(1904,9297861641219789971484),(1905,9150404801458388541468),(1906,163425615864559321056148537350),(1907,16643981343),(1908,16912449567),(1909,702630266581557309),(1910,13208332681419566997559),(1911,195614475623089176797392363538),(1912,1121515067961442473),(1913,1121528813870096557),(1914,4722758339472834953238),(1915,1058458625931436205),(1916,1049431081818857606),(1917,9187577548526832779416),(1918,1121530462130839705),(1919,1139547609419391129),(1920,8892357563211104788625),(1921,8892389092256384262289),(1922,1360192648165802022),(1923,9298249013467222294733),(1924,9335137998015013822650),(1925,1693423836756484184),(1926,129359785358015156426375194),(1927,1121528813870317752),(1928,26296534905579585715617823),(1929,76472675437228434505547921),(1930,2535548816574497813508442351271970),(1931,1103507265045233832),(1932,7859033637662647066764),(1933,55617266144289887205113992),(1934,76472675473257231524511897),(1935,86322065752142),(1936,1085494517749383337),(1937,65288783476248604570755222),(1938,4464621024277013389344),(1939,14905784418069815631906),(1940,65288783413198209518993543),(1941,7674566196924947456136),(1942,1427417853996326528592196686810974967701135394),(1943,38689869402176441069002778),(1944,824242854582894622),(1945,1121529912375025817),(1946,1080992561818869838),(1947,1116992768381034553),(1948,810742502202245148),(1949,1121530463137374361),(1950,75263491412736369298186390),(1951,1121498023584800798),(1952,4722789869068676046880),(1953,1080962878159519856),(1954,85767141990433),(1955,594245071879327059109264850984),(1956,1121528813870252141),(1957,1121529913448792245),(1958,156546505898354161178027518096747805097990),(1960,9335174030110903369933),(1961,1026919682966642856),(1962,837755296490463263),(1963,13208386729564038815799),(1964,1139543762806513837),(1965,8633945489401927565418),(1967,8892353066758370107560),(1968,1139535513248047272),(1969,1523770),(1970,9335151511563211907253),(1971,94909975115782902760308856),(1972,16913399937),(1973,1080992565912535083),(1974,111230473072524620821037086),(1975,16912449615),(1977,1058471821681574060),(1979,13355960682703672369211),(1980,126457192980614),(1982,8855473044873370263623),(1983,136349643120718),(1985,1116994972370542650),(1986,1139547609419407541),(1987,1135043455740772441),(1988,138548934844494),(1989,871584749912845593436813492256),(1990,1135039063197065294),(1991,869295894763380881),(1992,626472924476817994559859818664),(1993,626472924476808980763803721880),(1994,56220806572743685501607958),(1995,9335137998015013798060),(1996,76171292834334577591214234),(1997,4722875441310490812448),(1999,1135035761441079339),(2001,127008962789574),(2002,38690090848697360352739384),(2003,9335169527061300125869),(2004,66498041368780108440174737),(2005,6936696433976766767243),(2006,38690238395623402113310746),(2007,38690238436166247341867100),(2008,126449676247070),(2010,109412029908191688335450154),(2011,623996742166783317106601943196),(2012,623978000606404402238418534432),(2014,16107044881),(2015,133605428486346),(2016,11585118260681968443421),(2017,623994324019996159026714984582),(2018,118761685704851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c3e0819d1cf1 0x23343e88a0b11a2 0x1f4409788428fa3 0x210e352811b10d2) (w 0x24e44988fad1121 0x291467d4871921a 0x21c41e989231f3e 0x46c4f888590922)) (q (w 0x4cc1d384fd0a1a 0xd9c17d855887a7 0x282c46887b905f2 0x1f6c0d581a7119a) (w 0x14346c68fc507a6 0x1a9442184f509fa 0x27821e9c115074e 0x3af446246a58456))) (q (q (w 0x6cc30688a1128a 0xee411582b5062a 0x291467d89a3166e 0x20c435384491e16) (w 0x27047dc878d104a 0x177c4ad89b7137e 0x46c3e8808d025e 0x14a2353c57d1526)) (q (w 0x1f6c7e288590352 0x13d427e850d1b1a 0xf4c1d48a930d4e 0x454051862d074e) (w 0x165c67d43d38afa 0x233446887c1042a 0x3c9c4d14529801e 0x18841af839f0f42)))) (q (q (q (w 0x1b841e688770816 0x2a9c25884e10dba 0x4cc2958c2d0922 0x256c6c685290096) (w 0x275c3e485370236 0x3c2c4df89c10892 0x28c08a89b7104a 0xf361d483a707a6)) (q (w 0x2b42258c77905f1 0x2b44df853719d2 0xf4c0518115079a 0x367c18b80bc879b) (w 0x3ddc49a459793e2 0xbe2353c92f121a 0x1f0617d835f1c52 0x24c23e8c0bd1346))) (q (q (w 0x95c3e886a78d4e 0x165c6b587790c9e 0x1fe426c811b074e 0x2eec1f485fd165e) (w 0x287c6748ad1093a 0x26fc4e0853708de 0xf4c1e683a9022a 0x1f041de43cd8146)) (q (w 0x193c12b86a71346 0xfa42fe87791ad6 0x33a450f8bbb13da 0x1e343fc8525093a) (w 0x26dc59784ed09e2 0x13f42868d8d13e2 0x46c1d383cd09ea 0xf4c1d480a3022a))))) (q (q (q (q (w 0x15f41e983a91c36 0x1e2c5a143cd8146 0x282c46688d10f4e 0x13f408d886912b6) (w 0x15fc6d8898c87a7 0x21dc05e82fb05f2 0x124427184e1017e 0x14a402581330a56)) (q (w 0x1f1c23785370ef2 0x46c41e89c1137e 0xf4c2bd829d09fa 0xf3432983a91b1a) (w 0xa7605183a7022a 0xf4e05580ad0ce1 0x3e0c6da8d9910dd 0x39412b89bf0a1a))) (q (q (w 0x38ac6d08e030ca2 0x14dc2a48a230daa 0x12c099852b1f6e 0x2d345828a550356) (w 0xe9c14e84a71a9a 0xf342bd83d30146 0xbec258429d822a 0x12c64e089bd08de)) (q (w 0x14ac7a084bb1861 0x1e5c29b8f891e16 0x1d044df89a90f8e 0x12ee6c684fd107a) (w 0xf7c26cc4cb1675 0x12ec253852b0aa6 0x4cc2fb86130c2a 0xea4736804b0092)))) (q (q (q (w 0xa740518115074e 0x19cc258429d879a 0x294056866d10b2 0x454051829d0156) (w 0x5f46d34115879a 0x332214ecc931bca 0xf3628a89af0872 0xc64739836b1065)) (q (w 0x2c1c35581f50b6e 0xc664db88250cea 0x1dcc18c8c731271 0x314406a87030e1a) (w 0x12bc27e887709ca 0x24ac49280371b1a 0x24d441e87c7119e 0x9d414e4319921a))) (q (q (w 0x36dc17c864f063e 0x13c464689ed03c6 0x22bc18c80e5079a 0x3c405182db125a) (w 0x6340288f191a0e 0xea4588898702d6 0xe9c08a8c9315aa 0x139400a871c853b)) (q (w 0x22c401b84fd1bf6 0x379218cc17d114e 0x36dc17c864f063e 0x13c464689ed03c6) (w 0xc646c680e5079a 0x5f445c883d0f8e 0x2b541d48b11053a 0x324c0b580a305b6)))))) (q (q (q (q (q (w 0x341c0c680f1130e 0x101a0f1c3a7022a 0xa762be854d1c36 0xd7c03d80790c95) (w 0xb4620815b02b2 0x19d458382fb186e 0x20643fc829d1272 0x20f459788251062)) (q (w 0x24b449a8c15136e 0x2cc06e8c9302d6 0x78c1d48987031a 0x1e61d380a3022a) (w 0x17f440282291899 0x1b3c45e85390a7a 0xd9c2db8f2d1066 0x18b454388c50d56))) (q (q (w 0x20c441288a71162 0x1ee27e88ad136e 0x153470d8adb1179 0x352c6c6429d9182) (w 0x20643fc829d00f6 0x5f4460883d165e 0x78c06e83a900f2 0x261c0c680a30afa)) (q (w 0x1e61d381151a0e 0x153421e857b16d1 0x138203dc52f0a6a 0x363441e87c710ee) (w 0x5f46fd884083c7 0x129c6c684fd03c6 0x14478c807b0922 0x261c649818d02d6)))) (q (q (q (w 0x374615407b9a0e 0x1ec56a84ad054a 0x4544c3818d00f2 0xe9c4c38d6f074e) (w 0x5f44964079822a 0x125c7a6407b9172 0x162c0e18f72822b 0xa7634589fe83c7)) (q (w 0x30b2152c4390a55 0x191a18cc3e308aa 0x14c21e6c58d0b1e 0x2722203c4390272) (w 0x12a455144b19f46 0xa961528ad08977 0x22cc44a8fc11221 0xff416285aa8a53))) (q (q (w 0x2b4421e852a858b 0x165e57387fe8aff 0x782325ca8b1d85 0x16ac2158a5d003a) (w 0x9cc723442b8b8e 0xf8c2518ad08d4f 0x6b40db8fc28e3b 0x1de66ad8a0e8ee7)) (q (w 0x1aec57e8ae10cd5 0x6fc19c8a648f17 0x171462f47c1838a 0x16a40fb8baa8fa3) (w 0x23e23edce530b8a 0x5c4423480590d6 0x5f4498417982f2 0x249c0c788549083))))) (q (q (q (q (w 0x210642088bc831f 0x30ca41cc839110d 0x2cbc4df85591452 0x185c6d2484394ee) (w 0x211e327864d0ba2 0x237242cc2fb16c5 0x117c565486988b2 0x3b24434486b88b2)) (q (w 0x1744643487188a6 0xbb605382ec90ef 0x21f635b85a30cd1 0x2bda440cdcf117d) (w 0x163462348a187fe 0x5a2468c58b037e 0x44246eca77143a 0x2f5a474c0b301be))) (q (q (w 0xc4438348eb8c26 0x247e13183b69227 0x2552492ca090691 0x1bd454649298dea) (w 0xaa44f78ce0925b 0x25167a289269287 0x255a4adcebb0af5 0x1da472d496b9dd6)) (q (w 0x25ee7328dd08ed3 0x178a4c6c6ef12ad 0x263e4ab894f1e6a 0x13623b4c7691579) (w 0x23f445d44d9898a 0x74c48348fd83a6 0x60c424499f92f2 0x273c3ff4183910e)))) (q (q (q (w 0x1a9e13c86a69343 0x28bc4d1c6131ba9 0x27260ff8cba936f 0x191a4f8ce151f21) (w 0x5e40c149ff8ba2 0x60e6e2895482f3 0x5a2413ca77104d 0x29dc270416994ee)) (q (w 0x15b653b856c89c3 0x15aa2b4ca770ad1 0x29dc2b3456b94ee 0x139653b84e48acf) (w 0x138a273ca7709cd 0x29dc4ee44e394ee 0x26fe53b89be93bb 0x2c1a504ca7715e1))) (q (q (w 0x29dc58e4a1d94ee 0x26ce53b89b29493 0x2d0252aca77167d 0x29dc4de4a5794ee) (w 0x1d0653b8740937b 0x2cba41eca771079 0x29dc4eb4a8f94ee 0x1ba653b86e893af)) (q (w 0x2ce2551ca7717dd 0x29dc5f84aa794ee 0x2b6e53b8b969557 0x3282570ca7717d9) (w 0x29dc3ea4ae794ee 0x1eae53b87aa8fab 0xaf24e0ca771381 0x29dc32142bd94ee))))))) (q (q (q (q (q (q (w 0x1a0653b86808c87 0x2db2578ca7718f9 0x29dc2834af794ee 0x1c5653b87148a0f) (w 0x20d2582ca771931 0x29dc419483594ee 0x2c1e53b8b369067 0xa02588ca771805)) (q (w 0x29dc030428194ee 0x2a9653b8aa480c3 0x3a22589ca771c99 0x29dc5574b1d94ee) (w 0x23b653b88ec955f 0x742597ca771d49 0x29dc69541d194ee 0x2ce653b8eda966f))) (q (q (w 0x302a59fca771bad 0x29dc5cd4b4194ee 0x8ce53b82329687 0x3e2a5b1ca7719f5) (w 0x29dc7924b6d94ee 0x2e5e53b8e989727 0x207a5cdca771e5d 0x29dc7d2481f94ee)) (q (w 0x2eee53b8fae973b 0x5b2362ca770d89 0x29dc53f416d94ee 0x2f2653b8f9494ff) (w 0x1e2598ca771661 0x29dc063407994ee 0x21d653b8874818f 0x3e6a051ca770145)))) (q (q (q (w 0x29dc31a4bed94ee 0x273653b89cc8c6b 0x2f23ebca770fad 0x188471b40bd94ee) (w 0x29de6f78e850b8a 0x330a5f7c5d119fd 0x34145f74bf1865a 0xc8c0de85d10666)) (q (w 0x302e50f8cb29807 0x139260acb450fd9 0x192c4554c2b8f92 0xbac4f743c98792) (w 0x192e30b857a85d7 0x2d6c78782d11c31 0x30be028815893df 0x1416282850b0f45))) (q (q (w 0x18ea618c78d18dd 0x1f4c405856b089e 0x173c6624c3388fa 0x1992628c6bf0d76) (w 0x199635d82f90752 0x1e6a63ecd6b0bb1 0x9523cdc4b5012e 0x14c1254c8783d6)) (q (w 0x17241928c169933 0x1a445ad432583b6 0x2e0c1218b18982f 0x2e0e30b8dee8487) (w 0x1d12604c1f51811 0x23c0b44ca1990e 0x1992047c0c101f2 0x13b435f841b16c2))))) (q (q (q (q (w 0x2d8628b832909e2 0x13f44eb8a030acd 0x266c0454cb38dea 0x116c2fb4cbb8222) (w 0x564084808a9987 0x331610a8aa68213 0x396a669c40b1555 0x8c43874cfb86f2)) (q (w 0x4de09b8dbc99ff 0x1b82682c2411d2d 0x1a4c35d8d1f859a 0x352e0bf88c29a57) (w 0x249a6adc5711305 0x1d45034d5d8dfa 0x8bc1a34a079aba 0x11344024d5d846e))) (q (q (w 0x1140268464900b 0x11964e386b6808b 0x18846414d6b96b6 0x45c0108e949907) (w 0xac4fb82090232 0x174443b827b066e 0x2d4464585769ae7 0x15aa6c4c5d1147a)) (q (w 0x29c43ca8a03105e 0x3bcc2378855031e 0x392431082431502 0x362460b8a07124e) (w 0x3c3c17d8b5b0d26 0x29c67338c28905f 0x31a35ac6b50dbd 0x37d436e41898312)))) (q (q (q (w 0x3924310894b0d6e 0x2152614c8771f0a 0x2d020c4ca810312 0x111c510825d039a) (w 0x1fe410a82970bce 0x196c14481cd951e 0x30a434881889b33 0x62643b8f851c92)) (q (w 0x2a54438823b0dc5 0x14146784db18c42 0x188449d86e30a6e 0xc3c46a83130e1e) (w 0x3e1472482291292 0x1a441f4844110ee 0xbec35f85cf1296 0x281c4938c290312))) (q (q (w 0xe340e6891099e3 0x36c44a7857119e2 0xc3c35f85cf07d2 0x18b4361818905f6) (w 0x8a44a6894b11aa 0x1a142be89530d22 0x392450389271852 0x62641788771f0a)) (q (w 0x244441e88191b31 0x7364a9857111aa 0x33c632d88191079 0x36c44a783a90399) (w 0xca435f85cf07d2 0x18b4361818910e6 0x3924114894d1296 0x1a4433988771f0a)))))) (q (q (q (q (q (w 0x249c61486850afa 0x251a0c4ca07105e 0xfac05f84df09de 0x16bc17d859b14aa) (w 0x20f43f386b70d76 0x196c32f86730922 0x20f440c894d051e 0x281c417818911f6)) (q (w 0x11bc55a8a70839b 0x2514360871505f6 0x281c29b8a230b9e 0x392226fc9271296) (w 0x2fac371838d1912 0x124434981cd1222 0x254c503867315e2 0x25142378714839b))) (q (q (w 0x288c43bc54d1b06 0x1b5429b8a071296 0x392c2ce41cd839a 0x25340e686b70b5e) (w 0x20bc0c4883d0fce 0xe3415441cd940e 0x3bfc5c580af1962 0x1a143c586690cd6)) (q (w 0x7320c4c1891462 0x15ec0c489530ae2 0x626417894d0bbe 0x253c54c854d09bd) (w 0x21dc1f441cd8312 0x252c503853708a6 0x95c0c78ed489bf 0x17444ff8db90982)))) (q (q (q (w 0x1b8c1af823b1c92 0x734349869109be 0x249c4a58a950be2 0x6244a78613140e) (w 0x385427c8944831f 0x1ebc2e7835f0772 0x28f43428dc705f6 0x63c2be8c8b1462)) (q (w 0x1e340c4894f0c26 0x281c41789271cce 0x63e2f48c2c8313 0x7365ac84170b4d) (w 0x17da26fca690dd1 0x3cdc493478b8db6 0x29c453489da8f5f 0x5d4581482f8dd2))) (q (q (w 0x21de3e484e682eb 0x179a4a2cd63151d 0x1d024edc1a1034a 0x12240454ab59732) (w 0xbec5e34b0380b6 0x2f1e1668e049733 0x3d2a614c5a30d6d 0x317c5a84c89865a)) (q (w 0x358e3fe86e89917 0x17fc3768e671665 0x366612882e69667 0x36c65188c611df5) (w 0x35a26dacc611461 0x2443844db78a6e 0x371615b87089b7b 0x189a6e7c4770ad9))))) (q (q (q (q (w 0x1c6a313c1c10d26 0x3184360471b83e6 0x374616e85c28d83 0x2a0a6ebc4371c41) (w 0xd1c01d80150422 0x3776547877d15b6 0x37d627b84fb0f45 0x37e637785410e29)) (q (w 0xfcc615cc2b13ad 0x8c41608a829bf7 0x23c07c81f10026 0x20d2009c0fb077a) (w 0x9ac48940f98cea 0x3ee1dd83b904ce 0x7c62958df10a5d 0xee20b8c17111a5))) (q (q (w 0x281c54740138026 0xb066b185e684d7 0x234e49083071219 0x297a489cb450e81) (w 0x2a9a541c1bb0c42 0x98c12a4aa7851e 0x2d1666f818884ab 0x139427384b30935)) (q (w 0x1c4e3898b469ac7 0x3816371823b0be5 0x23064a980751181 0x1d1a22bc45108ad) (w 0x1c4c72d4747814a 0x254e0c98de68e27 0x379e760820313e5 0x55a450c3dd1141)))) (q (q (q (w 0x11dc4d94e29825a 0x19062d886409367 0x1ae43488ad30d7d 0x1a4c30c86c095a7) (w 0xb9a360c32f1be6 0x6640454e37860a 0x39964cd8ea89c9b 0x23b2678c57119e1)) (q (w 0x1be445f4e7988ee 0x22ec0bb887a9d13 0x22fc5d688c49d2b 0x138a74bc8bd1166) (w 0x20f43e389bf18ce 0x2b0e1318ac298cf 0x3b2661c4511985 0x275a076cc5718c2))) (q (q (w 0x81c04e4e99940e 0x365e6cb89509d4b 0x30ba21dc43b0bed 0x5ac4c38c930262) (w 0x3b0e03a88ba9d53 0x3b1e0b580811925 0xd600180530069 0x24a649483231319)) (q (w 0xce2764c6ef1189 0x1a1c5c48e850a32 0x3b6e0dd81c11502 0x3a12775c4131811) (w 0x147a190c3210d12 0x3a1478784cd14ce 0x13fc06584e48a3f 0x3bee05581a894cf)))))))) (q (q (q (q (q (q (q (w 0x2542792c6851a01 0x33c449a4f278df2 0x24d65038931125e 0x26d2674c54919d1) (w 0x1a4460e49b589fa 0x13f42b44c1d87be 0xf7c24e8d3299e3 0x8fe2c7823e9e5b)) (q (w 0x19b222ac4550dc5 0x261a797c68b0946 0xcc41e54f3598e6 0x5bc4284f3784ee) (w 0x5be0bc8891115e 0x6220bcc6850cd1 0x24a450341898646 0x3cde0cc8f369253))) (q (q (w 0x396a378c6f118d5 0x9ec1924c6b8df6 0x30761f38c1c864b 0x1e26e7c6f91b9d) (w 0x117c18c40798dea 0x1bee37d8cfa8633 0x4da619c6f91865 0x1bdc47841378012)) (q (w 0x33ee6fb8e6491e3 0x3cb201ac1bb0069 0xf345654e5b87ce 0x37565178dd4879b) (w 0x209a732cb1f1e0d 0xf7c26c48278dea 0x21ae1ee886a89b3 0x1c6a3b4c6ed0ed1)))) (q (q (q (w 0x1bf4389471b8b0a 0x2d161918b448e27 0x2eea360c1c50d81 0x1bbc59846ed8dda) (w 0x273637989cc9663 0x35ca2cac3df0b29 0xf443cd4bbb8326 0x4561e881148f37)) (q (w 0x18d21e8c6f90d89 0x1bf442146358dfa 0x2f637b80bc8d8b 0xeee1d68a070775) (w 0x228203cc6a300f1 0x1bcc5ce43e187c2 0x1bf650388748def 0x29da1f2c3e510d5))) (q (q (w 0x1bac07c48438382 0x1bae37c8bec81f3 0x2d822cac48b0b29 0x145c70f486b81ca) (w 0xcc4195800690eb 0x29de21689949143 0x37bc58c8edb0c51 0x2d862e6857a8c53)) (q (w 0x3852413c4fd104d 0x371a5cec38d0712 0x22aa22fc6e108be 0x2e743704a9b9536) (w 0xd3c36c852e97db 0x35ce33084ea869f 0x19326a3c36f1a8d 0xe4c67b46238c46))))) (q (q (q (q (w 0x22ec7d88a4a99ef 0x3b6e45a88c3117e 0x21f2783c2ed0cd9 0x9140ad487d8d0e) (w 0x3cb618689bc848b 0x12ae25582a70ce1 0x22a27a0c2b50e55 0x28e474f8b5d048e)) (q (w 0x5ac0ae89869e8b 0x3d3613489369e97 0x23da7a7ca9b1185 0xc1c4c448d391a6) (w 0x24ca7aec9071266 0x24bc49b886f1366 0x1bac4c4486f924e 0x3a7c1238b5c9367))) (q (q (w 0x3dce18386f09ee3 0x22527bac0df186d 0x26bc4744f7788ee 0x25547bf89aa91d3) (w 0x26ae4a6895110e6 0x248a058c0df0161 0x2916522888f06f2 0xa9e25682a70cd9)) (q (w 0x14d27bdc3f309c1 0x17ea6bbc5311aee 0x139a11fc5f1047e 0x25422fdc2e91436) (w 0x35c45d4a1b9efa 0x186462b4f7d9206 0x130c0248c2d0bee 0x12621e852b0a62)))) (q (q (q (w 0x18643718c110bed 0x1262a48049086e 0x33f2608cc6118d1 0xe7a67ec4cb1336) (w 0x10f46094f818a9a 0x11ee344847a9827 0x350405281ad0ce1 0x8c21e84ed0a5e)) (q (w 0xfa27c1cfbf094e 0xf3c3d54f8b8d0e 0x8fa1e7c993088a 0x2ac4fc444588f6) (w 0x37247be40ad815a 0x3ec427184e11b0e 0x11cc739447b89c2 0x230a6e4c5690ada))) (q (q (w 0x5227c8c865062e 0x38d427641498822 0x387c6c644118046 0x178a71ac4f509fa) (w 0x2cc7144e759cea 0x3e560138caa9c53 0x318a7cdc0a70561 0x4427cec5c519fa)) (q (w 0x2227d0c117059e 0x2bf2017c277005e 0xd944934fa38d0a 0x8545b14fa5912a) (w 0x157650d855c9f5b 0x27c250dc2791e41 0x98c31d4faf9f46 0x347e1688d1e9f67)))))) (q (q (q (q (q (w 0x36fa4d9c9b312a9 0x194c56b4dbf800a 0x39760688e5c95af 0x110e221844b0bc1) (w 0x3ede0fa81eb0b39 0x2c62702c61b1c09 0x27c27dccdef08b6 0x28c47d18e61059a)) (q (w 0x15e41e94fbb9d3e 0x127c28884ec9f83 0x187c2a486e29f87 0x2b1c60781e09f8f) (w 0x171c2d58a5d094e 0x2b347e383e907fa 0x26ec7af4a5d945e 0x20d63778834958f))) (q (q (w 0x303e48d85711231 0x2702482cdcb1209 0x8544e84dcb89fa 0x3eee7b88fba9ebf) (w 0x35ec6f781f71ca5 0x3f262d88f5683ef 0x3be26d8c6851b61 0x269c1f44ef9840e)) (q (w 0x34f45be49a79a3a 0x2df670184a7091e 0x62e23c818b1381 0x10ca26fc4df0c79) (w 0x161c22382371a6e 0x25fc1bc889a9a6f 0x3ef67de885c9f97 0x9a413189cd1a0d)))) (q (q (q (w 0x95c5a04269941a 0x1f40ab4fcd8416 0x1a1422f407d80fe 0x117e18f8f1a80ff) (w 0xe7e3708ca5073d 0x281c37a86ef1eb5 0x9601284f09e37 0x29c27adcd691129)) (q (w 0x20bc0304fcf84c6 0x140c41b482f84c6 0x346c0114fd18a72 0x16a41028dfc9a37) (w 0x3de600f8f789fa7 0x3f5621482070bb9 0x19ec4de84b90d99 0x1e341db8b870f46))) (q (q (w 0x18e42dd8e671062 0x2382366ce671016 0x238618883150d52 0x3f5e4ea8a051b9d) (w 0x39cc59e8bf71ced 0xc0423b88371fa2 0x1aac2dd88311016 0x3e25fbce67104a)) (q (w 0x399c3e985670c5e 0xe941b7888e9fb3 0x2e1c15d88910e1e 0x222444b862f0d9e) (w 0xaec67f462f83ea 0x3ae267fc6cf0c76 0x17fc3048b3d056a 0x39cc735862f19fe))))) (q (q (q (q (w 0x2c1435581f50b76 0x19d44498889112e 0x20c4412880b0a72 0x1bcc41e88191cce) (w 0xe9c73b888c8c5f 0x33fc44886091fb7 0x157c73988e11796 0x2094418862f0a12)) (q (w 0x222444b8e671016 0x14e433a86f31126 0xdbc7ed88908c5f 0x222444b888f148a) (w 0x28744514cff8d86 0x1c0475b82e49fb7 0x1c3c1d382b7111a 0x23b45c382311122))) (q (q (w 0x20645fc85731666 0x16f43a0883d0ede 0x399c41286ad1c3a 0x39ac4ac87e10f7a) (w 0x13f4284855f1ce6 0x14e429e862f1fb6 0x1bcc4498889112e 0x3ae2118c8a30cea)) (q (w 0x38742de8b3d056e 0x182433a86f30d5a 0x33fc19d837c8abf 0x1e242af88e10576) (w 0x182430387a30f42 0x3e440588311032 0x225c733883d1066 0x1bb437988931112)))) (q (q (q (w 0x142473388250cea 0x8c445186f30a06 0x399c7ec8ce686fb 0x19d4379823106fa) (w 0x27a42f942319146 0x274475e8e7086fb 0x3af40d9455f842a 0x398c2af825b04be)) (q (w 0x231432188be8abf 0x338c411866c8c5f 0x105c6b98bce8c87 0xfa465b8b2707d2) (w 0x315c5c48b5b147a 0x1bb62e28df71f72 0x1bce70b8e151af5 0x1aea3c4ce830b51))) (q (q (w 0x127c34384ed1e0e 0x143c24f8b3a911b 0x30a4275489187be 0xe441ca800c9127) (w 0xfa443e84ea93d3 0x29c2794bf998ae 0x30a6334866d0b46 0x18c43198e8115ed)) (q (w 0x32de68a8eb08c67 0x1b8a673c54d1c41 0x29c267fc38d0c42 0x42268ac25d0626) (w 0x13f427241098326 0x1aa46214d7387e6 0x274a621c1f5082a 0x17b4371444b8896))))))) (q (q (q (q (q (q (w 0x274e23b8df88bdb 0x1b8a70ec32f05b1 0x23ac4d145278a4e 0x37565eb8dd49347) (w 0x732738c1cd0c9d 0x2ad2740c2430b8a 0x333c5c38b33057e 0x3a0e2e28e86999f)) (q (w 0x39ac3d08503137d 0x99c241847f0366 0x399c3c68c5d11e2 0x2ad419f8a5484cf) (w 0x11fe1d68a0715b6 0x197a241c6c70cb5 0x1bfc3a6828b092a 0x184451088011006))) (q (q (w 0x6411a81f30c62 0x376c5a0840f007a 0x2a3c54486e9138a 0xa2e2b882c1088e) (w 0x230433984a71431 0x18461b88832892b 0x19b2318c6751665 0x1bc23a6c4d1098a)) (q (w 0x1afa400c36710b2 0x36b4460480385da 0x315c44683e890b3 0x28661a888c091e3) (w 0x7424fac54d13e9 0xa342af4dad842a 0x1d6c3fe828f050a 0x157e3a086e91b5a)))) (q (q (q (w 0x152c2a38c570ef1 0x35366a688c09d0f 0x1be4441832310fd 0x2e444a2487f8dea) (w 0x3e0a5c8c28f154e 0x2cf459b4eb1934e 0x1ab42b285610a06 0x20943e98675143a)) (q (w 0x2cf63778e671062 0x21fe377887f1109 0x3ef2030c0611185 0x1be44834eb78df2) (w 0x3ef637a856c9e0f 0x24b419186f91ed5 0x3c6e37c8f1a925b 0x281c49686ef1f3d))) (q (q (w 0x23d2496ca07074a 0x1bbc4bf4f6b8dde 0x3f6637788609f3f 0x242a43fc87f140d) (w 0x3f6e50383a70dde 0x3f767ed80d71d91 0x28ac43f80c51d91 0x1c441748fdd1b1a)) (q (w 0x3f6c4e881d30eae 0xcb41658e851f3e 0x95c14184d51ed6 0x1d5e503827304f2) (w 0xc8c42f8065147d 0x24b43ab86f5140e 0x3c5a37aca0704fa 0x1bd47b447578b22))))) (q (q (q (q (w 0xaac7928a6290bf 0x217c1d28d010596 0x1bd650383a70dea 0xcd42f183c90b2d) (w 0x19a46d8856f05f6 0x29c05785fd1c56 0x1a1474f807f1b8e 0x3c1c31382ab0552)) (q (w 0xe9414183a714c6 0x165e78d8a2f140e 0xba40e48b091a65 0x178c06b87ff0ede) (w 0x15bc2bd8d8d1436 0x19a42fe8e2b1152 0xa0c36f86e11962 0x2bc05580a7145e))) (q (q (w 0x217e50383a70552 0x174c32784c11b09 0xfa45eb86210eae 0x28bc37a885f0d16) (w 0xc8c51f8a431e36 0xe9c1d2892d0b2e 0x122c6c24757940e 0x17ec1f9892890bf)) (q (w 0x12445078d8d01ae 0x15ec529866903a6 0x217c32785c70836 0xb2c4338cfb1446) (w 0x1bd41418fc70eae 0x28fc1d38a43145e 0x281c49685970646 0x74c60a8f568837)))) (q (q (q (w 0x30643278a530b5e 0x281c1d38a4310be 0x38ac6c680d71446 0x14057886903c2) (w 0xac47cd81bd10ce 0x106c46085770556 0x165c1918a43147e 0xe9c1d28a2f1e36)) (q (w 0x1bd4141892d140e 0x165e03a89288837 0x1bd676480751319 0x165c51f441b8836) (w 0x281c3abc3230b2f 0x1bbc491485f8dea 0x15ec75d8e148ddf 0xaac057868502f2))) (q (q (w 0x3da41c2839719c6 0xb1c50383a714c6 0x15da057c41b10be 0xe9c2e287db1912) (w 0xfa474684e48557 0x7242d58b0907d6 0x1c5c75783488837 0x29d42f1485f8ede)) (q (w 0x217c3f687ff1bb6 0x15c41d286ef051e 0x3c6c4968a071182 0x1bbe7ed81d31d92) (w 0x2a0442fc0651fb1 0x2c3c5d586891ed6 0x3b2426a80af0cd6 0x1bbe37785930af6)))))) (q (q (q (q (q (w 0x281c377827d10bd 0x106c72a46ef9d92 0x1fec17d876f0f8e 0x36341e4851f0ffe) (w 0x17f43768c110bc6 0x193c2b785771f72 0xaac56388d10c92 0x281c1d385c50fb6)) (q (w 0x106c3778f9e8837 0x3f6c78d84d51d92 0x19c4460441b925a 0x281c3ab841a89ab) (w 0x19c637c891c8837 0xd0a377c6f9113d 0x195c26a47578b82 0x3d0a32bc4910ade))) (q (q (w 0xe4c31348d18df2 0x9c413b88d09253 0x1be44bc498d940e 0x281c0cb8eb68df3) (w 0x47c4924a3f8836 0x24b451f86ef1622 0x19c4460828f1d12 0x249620d8a07074a)) (q (w 0x21fc51fc1991d6d 0x249620d8a07124a 0x3ada521c54d0ddd 0x106c5038929131a) (w 0x27d412486e2931b 0xd24377811b0a9a 0x1d9c39a877d1622 0x21fc0628e3f0eda)))) (q (q (q (w 0xbec199833511a2 0xa3c492898d0796 0x19c4494892d1182 0x106c5038e89074a) (w 0x144c6c38d8c8493 0x1fec35b87c709ea 0x13141f485e30b96 0x15bc2bd85fd0922)) (q (w 0x1a144fc8e9f00fe 0x3a241248a391b8e 0x28bc20d80af125a 0x281c1d38f071e36) (w 0xe9c783407f8836 0x27c2124ca070836 0x131651c868512b6 0x173428d851716b1))) (q (q (w 0x1d547ab47fb96a2 0x21fc3fd86f90ae2 0x271439a88191622 0xd0c3c087830efe) (w 0x23042bb8e89051e 0x1bbc0df8333098a 0x24b478d867111a2 0xe5c1af841b015e)) (q (w 0x1fc1cc83850726 0x3d9203fc249140e 0x1fc53140af8d1a 0x1fe20d8f690836) (w 0x9261d285791899 0x15f21c2c3a51899 0x17dc2f9845303fa 0x1b641e582031ea6))))) (q (q (q (q (w 0x3da43498a310daa 0x1fc50383a503c6 0x15f20fec6bb09a2 0x21c42f88f6b1d1e) (w 0x173c1f4861508a6 0x7f41918bef1e1e 0x281c1d281e309a2 0xe120fec6bb00fe)) (q (w 0x106e0e08e8f0afa 0x364c2288f8b0af9 0x19341e5823b14da 0x78c20d8f6b04e6) (w 0xe9403f83230d76 0x13167878a0717de 0x18547b58bf107d1 0x2fbc2e784c50c2e))) (q (q (w 0x281c1d281e30646 0x80c1e544c580fe 0x281c30d86d711a2 0x2342101cf6900fe) (w 0x1b8c1cb83991d4a 0x3da434986910406 0x31a435d81fd098a 0x1f720feca07066a)) (q (w 0x3184101c6190d66 0x1fc50383a503c6 0x394402444c59ed2 0x78c6308335098a) (w 0x3da403f8a07074a 0xc8c37a404983fa 0x126503804903fb 0x122262ca2319b1)))) (q (q (q (w 0x3b222f8ca07147e 0x6642f8832310be 0x3152024ca070092 0x17c61918e8f17e2) (w 0x29f230bc1fd140d 0x311c33982fb0ade 0x397c1d386b70d7e 0xefc35a46d7940e)) (q (w 0xe5c26246b5940e 0x186435a8cef11a2 0x1b5c72f81e307ba 0x23041d28671051e) (w 0x3147b4807f1d6a 0x3c1c024887f1d12 0x131650383a70c2e 0x1a445f88cc711a1))) (q (q (w 0x1b5c26285cb07d2 0x3ad472f88c1051e 0x19c47b4807f03c6 0x3c1c74480c5074a) (w 0x21fc50383a70c2e 0xcb446844c58092 0x281c66386bb15fa 0x2b3a35acf6900fe)) (q (w 0x37ac2a68e651c0a 0x197424884eb1b1a 0xfac37783511182 0x16742cf8b110ade) (w 0x1d9c4e287351512 0x78c174876b0eda 0x3141d2867100fe 0x2b8c024887f1d12))))))))) (q (q (q (q (q (q (q (q (w 0x3c1c26286f903a6 0x1a4c3398a07074e 0x16bc30b8f690d6a 0x1bbc2a68e0486a3) (w 0x1cd41998b1111a2 0xba41a8876d0d7e 0x1a14460857d051e 0x1be40e986b50d26)) (q (w 0x19c474480c5098a 0xe9c30b8f071ed2 0x21fc50383a500fe 0x21475b43518092) (w 0x335c7a9823d084e 0x164c2be823f0be6 0xe5c03f861b0dc6 0x8f67b48a0711a2))) (q (q (w 0x206c4e78b111485 0x1be4623856f0cb6 0x1b8c460828f047a 0x2b3433986b30d0a) (w 0x23441cb8cc70c36 0x3da41a8807f03c6 0x3c1c74483a50ce2 0x12443f8a07074e)) (q (w 0x109430c8ac8847b 0x1a4c35c86df0dc2 0x109e503832d0726 0x13160f18ea30d71) (w 0x1bbc0e48419177d 0x273c3b78b1105d2 0x15bc2be865b1036 0x1b544608385051e)))) (q (q (q (w 0x131433986b30d0a 0x3c1c74480c50ce2 0x6ec024887f074e 0x3da4213823d0666) (w 0x1fc1d281e306a2 0x273c0b64419940e 0xe6432d86ef1036 0x1fc1c286e30ade)) (q (w 0xa3c74480c51ed2 0xe9c78383a50ce2 0x63c03f416d940e 0x13941f98f26831f) (w 0x74c174876d0f92 0x36340c785a70df2 0x5b430c8c5715a6 0x1acc34288c1051e))) (q (q (w 0x19c427a8673099a 0xe9c7838e89018a 0xccc0dd804910fe 0xd447b48427047a) (w 0x281c03f83a503c6 0x27e4460416d8832 0x130c51b8283051e 0x1bbc1f481d3023e)) (q (w 0xd7c1cc86190df2 0x1b8436e84250b9a 0xccc20c816d0d72 0x3a240628427047a) (w 0xe9c7838f690ce2 0x1fc50383a503c6 0x7f41a8804910fe 0x301c4224049940e))))) (q (q (q (q (w 0x9f46c2407f82d6 0x1242cb8a6282db 0x63e19186268093 0x23020f1cc5719dd) (w 0x81408c41fd9b7e 0x29fa102cfd50bba 0x16ec23a863d076a 0x8f60248e671016)) (q (w 0x137a1a8c049123d 0x8d430644198092 0x58422e8042884f 0x2c2a021c2cf059a) (w 0x244a166cbdd0d1e 0x124553828f04a6 0x11d61388d84859f 0x2202262ca3b1181))) (q (q (w 0x196c462856f189a 0x17f435c86730d26 0x37fc26f863b0b5e 0x12441e8819117e) (w 0x2dc28b811289bf 0x35c0628d8d10e6 0x6bc1a14597817e 0x74c12987f50e0e)) (q (w 0xba46878bb103d6 0x25442cb82cf1c7e 0x1bc49d894911aa 0x1a8c15984df00ea) (w 0x202c65e828f065a 0x20f43888f631cce 0xe9c1d287410e2e 0x28ac6c641eb8092)))) (q (q (q (w 0x255c43980d70d26 0x363c2948b11059e 0x3d8c14788951166 0xa3c26f4529997a) (w 0x3d8c733880b197a 0x1d0438b852900ea 0xcb41d289d70e6a 0x7ae02481eb074e)) (q (w 0x1a4c36f8dff1a71 0x3dbc02488bf0726 0x5ac733880b13a6 0x65c44388b3117e) (w 0xe945e4432d8092 0xcb403a8873018a 0x7ac0b581970332 0x95c1d3827d197a))) (q (q (w 0x361402488c108ea 0xcb63398c9483d7 0x230223ac9b11185 0x194c15744a7894e) (w 0xa8615088c0855f 0x230226fc6891181 0x19ac46045298d1a 0x16ee33488c08b2f)) (q (w 0x23022eec66d1181 0x15e446046178cde 0x19a632986988af3 0x1a7a335c6530d39) (w 0x277c460466d8ca6 0x15de32985768cdf 0x2302331c6631181 0x198446046678cce)))))) (q (q (q (q (q (w 0xef602483bc8cc3 0xab21dbc049076d 0x1242b642ad8ca6 0x15a602485688adb) (w 0x2302338c6851181 0x12435746858d16 0x1a2e02486b08d13 0x1ab2346c0490d55)) (q (w 0x127c460468f8092 0x128e25188c0893f 0x2302257c653095d 0x12431d44ad895a) (w 0x18de02486368c77 0x18e234cc0490da5 0x12436746398092 0x15ae024856a8d3b))) (q (q (w 0x1b422b3c0490acd 0x194c158469f8092 0x1a1e34388c08563 0x18f21dcc0490771) (w 0x194c416463d8092 0x1ab656088c08d57 0x2a7a2bec6530af9 0x12451346af8ca6)) (q (w 0x1ad63298aea8d63 0x2302367c049137d 0x2da446046d195f6 0x1b5e0248a548da7) (w 0x295a36ccb5d1181 0x2d9446046ef8092 0x1be65c488c08deb 0x23023aacbe31181)))) (q (q (q (w 0x26b4460476797a6 0x1e060248e668eff 0x2ef23c1c0491379 0x2f1446047dd8092) (w 0x1d0602487408ff7 0x2a3a40dc0491079 0x1244eb482d8092 0x1ba602486e8907b)) (q (w 0x230242fcaf91181 0x2de44604871961e 0x23460248ada90ff 0x2302489c65318c5) (w 0x2f7c460491f993a 0xb0e02482c2924b 0x30fa494ca0f1181 0x32a4460492d8ca6))) (q (q (w 0x26363298c2c92b7 0x23024d6ccb51181 0x347446049b199b6 0x26fe63688c0937b) (w 0x23024e9cd531181 0x17e446049d79a9e 0x270602489c08bf3 0x23024efc049142d)) (q (w 0x34a446049f59746 0x281e6bc88c093f3 0x350a507c6531901 0x349c4604a178ca6) (w 0x1a6e329869a944f 0x314a340c0490d01 0x1245784a378ca6 0x28e651c88c09477))))) (q (q (q (q (w 0x23020d8c0490361 0x2d5c4604a3f9b86 0x294e70f88c09487 0x230252acb4d1181) (w 0x12438a4a5794d6 0x298e3298e108e2b 0x384a535c6531c1d 0x20444604a6d8ca6)) (q (w 0x29d66e388c09023 0x389a179c2f31181 0x194c71d4a7d8ca6 0x2a7e72888c0951f) (w 0x2302560ccaf1181 0x390c4604ac99a8a 0x2b6e5af88c0959f 0x2302571c049160d))) (q (q (w 0x380c4604aeb9c8a 0x2be66ac88c095e3 0x340a57dce591181 0x36844604b078ca6) (w 0x2abe0248aae9613 0x2302587c0491da9 0x28c44604b119d3e 0x2d3676588c09463)) (q (w 0x23025a8cbe91181 0x3ad44604b5596aa 0x74602481d096af 0x23020d7c049035d) (w 0x12459c4b5d9cfa 0x2d060248b409673 0x3c325a1c0491685 0x1247854b5f8092)))) (q (q (q (w 0x2da60248ba896cb 0x3bd25b1c04916c5 0x1242ad4b798092 0x2db60248b6c8ab7) (w 0x207a5c4c0491735 0x194c705481f8092 0x2e8e3298fa69737 0x2302585cb0b1181)) (q (w 0x194c7ac4ba99f32 0x2ef67c988c09757 0x12f253fc04914fd 0x1245e444bd8092) (w 0x2f263298e64978b 0x1bf2063c049018d 0x12405146fd8ca6 0x2f4e64d88c08147))) (q (q (w 0x1d4a14ec29d1181 0x194c70d47538092 0x1f5e02487d697bb 0x33a218cc6530631) (w 0x39b44604bdf8ca6 0x2fa66e988c097c7 0x23021e9c3d31181 0x3efc460471d8e3a)) (q (w 0x1de63bc88c097e3 0x23020c1c6530305 0x194c60149c99392 0x27be32989ee9807) (w 0x29c2421c6531085 0x5e44604a718092 0x28f651e88c082f3 0x2302603cc0b1181))))))) (q (q (q (q (q (q (w 0x194c70c4c0b9d1e 0x5c60248170982b 0x2a9a616cdb51181 0x1246ee4aa78092) (w 0x4e0248012987f 0x3ea629cdaf1181 0x1246fd40fb8092 0x318e64488c098ab)) (q (w 0xb024dcc0491371 0x12467842c18092 0x319e0248c6698db 0x2302615c0491855) (w 0x18a446043218642 0x32063298e388c53 0x230249ac6531269 0x1244a2487590ea))) (q (q (w 0x322679788c0928b 0x351a519ca331181 0x21f44604c9b8092 0x327666a88c090fb) (w 0x2302654c6531aed 0x2b44604caf9ee2 0x27c64f888c0815b 0x2302658cfaf1181)) (q (w 0x33dc4604cb59f06 0x1c8639088c099ab 0x2ad266dcf451181 0x1246624ab58092) (w 0x33a60248f2c998b 0x3722677cfa31181 0x38d44604cf18092 0x304e60988c099ef)))) (q (q (q (w 0x2302255c4ab1181 0x111446042a7854e 0x297652e88c0888b 0x3e72680c0491a29) (w 0x1247d64d038ca6 0x34567e088c09a1f 0x2302614cc291181 0x190c46049a7934e)) (q (w 0x34760248fce8c87 0x20ba5fccbf91181 0x1247e6482f8092 0x34a67dd88c09a4f) (w 0x2302446c88d1181 0x3f0c4604af395e6 0x2df65be88c09a73 0x1b326a1c0491f65))) (q (q (w 0x12465b46cd8092 0x2fde0248bf6996f 0x2302376c6ed1181 0x1240c54d1b9a36) (w 0x224644888c08317 0x99a667c049199d 0x1246e542678092 0x351e76288c09a8b)) (q (w 0x2302145c0490515 0x124400474d8e9a 0x23c647888c09003 0x157a6a7c0491b59) (w 0x3a1c460455f8092 0x1260248b909aa7 0x23025c8ceb11181 0x2bc4604cf999f2))))) (q (q (q (q (w 0x92612488c0815f 0x23026accf331181 0x194c0f542cd859a 0x194e426885083d7) (w 0x3702426c51b1d99 0xc1455a4851894e 0x1b8430f86969183 0x39fa34bc1c50dc6)) (q (w 0x253c6bbc6e90ae2 0x195434e4d79929a 0x368673487409b27 0x22ec45e8a4d052d) (w 0x36be2d88dda9b5b 0x36c631d8eeb0c71 0x23e227cc62509f1 0x36d649789311eae))) (q (q (w 0x22f26dfc28f0dad 0x331244ec89d02e6 0x19cc3c14dc1851e 0x15043084dc38bba) (w 0xf8c21b898c8c23 0x10dc2a4898c9b8f 0x1f1c40d4dc987c6 0x374e6b688f89b97)) (q (w 0x2b4465a8cdf0919 0x2fc457884a708a2 0x52e0a58dd2891b 0x17721d0c2410741) (w 0x10dc5f84dd38506 0x37ee17d8a709bbb 0x29d2701c1f51e29 0x70c682ccaf1a0a)))) (q (q (q (w 0x2bc43234e0b8c42 0x11e43294b099612 0x13f44138af70f5e 0x194e21186470b5e) (w 0x1c52413c7810f19 0x2c246c6865308de 0x9040b786df0ce6 0xb6c5eb827504e6)) (q (w 0x288c2a685370c42 0x11bc32846538386 0x20fa4c9c99315ef 0x5bc298811b1052) (w 0x2fc46c683971906 0x70c69684c11a7a 0x194c371824117ae 0x1d044e7862110fe))) (q (q (w 0x194e31081c31a0a 0x288c38a846f1b05 0x20fe31081c30a6e 0x20fa245c48b193d) (w 0x288c2e7848b02de 0x2eac2a686210386 0x46c5c4483f8ca6 0x2ad416e865a9613)) (q (w 0x243448d8c0f1bb6 0x206c40c87e71232 0x197408d8532993f 0x327a299c28f1712) (w 0x2a04228853302de 0x20643398c831a5a 0x2ecc2d78bab1036 0x8ec2be8a950b9e)))))) (q (q (q (q (q (w 0x1884371835f1de6 0x70c348865319fe 0x904324883f194a 0x5be310883f0dc6) (w 0x5bc535838d0755 0x5be3298bab05b6 0x320a245c5cf0915 0x18840e1848b177e)) (q (w 0x194e5ea8bcc8a67 0x20743fa8dd11d35 0xbf4181873f0e1e 0x1cfe12e8edc8cbb) (w 0x20fe3ca8a030ad5 0x22a305c60b0d31 0x226213ac27500b2 0x39325d5c8b902e6))) (q (q (w 0x9f426083e9005a 0x2ece00480630a8a 0x6025e6c27d1481 0x34bc5e68bab1766) (w 0x261c1d3814b02de 0x9c08c4bb38a9a 0xcc40054bd59142 0xe4c4d24c9f8656)) (q (w 0x1ee464f83cb0232 0x269626584d317aa 0x13041f4802d0111 0x2eac5d98181134a) (w 0x5ac6978bcd04fa 0x261c1d3814b02de 0x2c1038118934b 0x5541c98cfb0c92)))) (q (q (q (w 0x81e64f83cb0db6 0x37323efc1730fbd 0x60410387df004e 0x9f40a5816f134a) (w 0x261c6978bab074e 0x81e2a68bb302d6 0x7240e98c191175 0xe9c6f681e08fbf)) (q (w 0x2ece2a68180934b 0x2f360b28163059d 0xe9c0a58173111e 0x272c0174bd5874a) (w 0x15142a485f7013a 0x82c45e83310056 0xe4c1a18aaf1b4a 0x22b41af83970db6))) (q (q (w 0xc2c6ab402f874a 0x2fc46186d705d2 0x22c445b81171dfe 0xacc3a0876f114e) (w 0x13d46538d8e8a8b 0x834511802d0a8a 0x2b8c1a181230242 0x1d0438b88ad110e)) (q (w 0x13d465388b28247 0x22ec6068d8c8db7 0x26c0e98491092e 0x151408b80bf05d2) (w 0x84c36d8a23005a 0xdb409f8145154e 0xcac1e582570246 0xbc3b7883d110e))))) (q (q (q (q (w 0xa3c45f87410e2e 0x81c5ea83a5115a 0x261c5d583a70296 0x26e0b58bb31a5e) (w 0x74c2bb8fd31175 0xcd46b38ba30392 0x369413883cb05f6 0x1c5c0178f370136)) (q (w 0x22b414787410ede 0xe9c0a583a517aa 0x5ac10389871756 0x18e2017cd2f1766) (w 0x31ac131879314d2 0xf4c0538af88137 0x374a053c9d31a9a 0x194c1f441238ce6))) (q (q (w 0x15e45fe861310fe 0x52e2b78d7e828b 0x2b6c3388c2713f9 0x12fc51d43d38c26) (w 0x1dbc3a045458926 0xc1c1dc465385d2 0x1d043cb83b68db7 0x2ed43e88ad68f27)) (q (w 0x2914562893893a7 0x2b16514882c93fb 0x47c45c4bab957a 0x17fc6bb4c0d9712) (w 0x33ee117821a984f 0x311c56e81d31b41 0x6fc6d3858d0b16 0x33fe48081c3038a)))) (q (q (q (w 0x33fc12b8dfb1abd 0x6fc6d38df700f6 0x28cc14181c3038a 0x20462c585911022) (w 0x349c21689931295 0x1a044b285f3047e 0xb9c05f84f107d6 0x1c443d984f511b2)) (q (w 0x206c3748a1d03a6 0x25c45f08c4715ba 0x369c2c7858d0b16 0x23d440883a91202) (w 0x23660e281c3037e 0x9fc03e835f0f25 0x70c0e281bf1b4e 0x8cc44c813504ae))) (q (q (w 0x37dc27a810b05f6 0x1ad43e08a650c8e 0xf9c40883a911b2 0x23d46d3858f0b1a) (w 0x1f60e281c3037e 0x7145198ebf12d9 0x369c03d846c87cf 0x7140e181bf11ea)) (q (w 0x1f448b8df704ae 0x1b747c08a2e80fb 0x70c2c881c50676 0x2bda35ac07d0b1e) (w 0x1634587871504ae 0x287c29b835f0b1e 0x28bc1c78899030e 0x369c03e86b5122e)))))))) (q (q (q (q (q (q (q (w 0x1f60e181c5037e 0x61e18384fd0c69 0x34445018d691295 0x7140df8da71b4a) (w 0x1ec03e89690386 0x18e42408e028d6b 0x236c2c086cb1a86 0x34745cb8263127a)) (q (w 0x70c0e281bf1b4e 0x25a43c0880b00f6 0x25d23e0c6b500fa 0x1ad429b87c10dce) (w 0x164403d8b9706be 0x7140df8da70b1e 0x1ee03e89690386 0xe9c4808c0d07cd))) (q (q (w 0x22641af83a5122e 0x1f603d8a2f0732 0x29922c7c1771171 0x1ea2c8c07b066a) (w 0x163c37546b5874a 0x13d42c8887912d2 0x28722c7c94b1cc2 0x24f446d858117ee)) (q (w 0x7140e188f51202 0x163c5318971037e 0xe9c35a83e700fa 0x16064b4894b00f6) (w 0xc0435487f11649 0x3f44480893d11b6 0x6fc0e281c311ea 0x1e0440588251796)))) (q (q (q (w 0x1ad41f3807d14c6 0x252c23b807b074e 0x25c42c0850912d2 0x7242d441bf8b1e) (w 0x6fc7508d6712c2 0x1e043a088250ede 0xf9c2c7897114c6 0x162c4b486b5122e)) (q (w 0x1ec1d389010b1a 0x1ee03d8e4f00fa 0x230c27e8dcb09c5 0x16bc31e407d916a) (w 0x11c0258158837f 0x71643b883c8387 0x26421f3c193185d 0x2914486458192ba))) (q (q (w 0x5dc436458b93fa 0x70c4c3458d915a 0x157c43041c382d6 0x214c42b884b10b6) (w 0x3d3c68e458f909e 0x22ba2c8c8bf115e 0x250c2ee46a99686 0x134c07e80b70d42)) (q (w 0x2942269c15d02ae 0x26bc02bc057032a 0x3bc080813300f6 0x4061d3800301d6) (w 0xfa424e8c410afd 0x3ac07780570062 0xc603d83a70006 0xb6202bc07b17fd))))) (q (q (q (q (w 0x24a4158854d0cd2 0x107463483a7074a 0x56c0198ef907be 0x1540058051032a) (w 0x40c018805702ae 0xc075819501de 0xc603d8101074e 0xc408c8ae9193d)) (q (w 0xe9c00180eb032a 0x3612018c07b0202 0x3cdc6c240339f1e 0x2dc07f80330016) (w 0xe9c00180eb0062 0x2aa46c2403380f6 0x3f4019805702a6 0xc07581950062))) (q (q (w 0x27da018c133074e 0xf945fa40338ba2 0x23346df8d4c80ab 0x6b417d83a505d6) (w 0x2fc07183a71192 0x32ac6c241018062 0xe9c08080ef1142 0xf0c03d8103032a)) (q (w 0xac607181b68203 0x160216cc64b14bd 0x1076347868b0cea 0x1a9a2bfc2730c45) (w 0x21a41f285f70836 0xf9603d861508a6 0x17c1e583350175 0x106c3538e47072a)))) (q (q (q (w 0x337403d861507c6 0x57220dc3e517de 0x11740e0839118b2 0xf7456584510bee) (w 0x892311c07b0c2a 0x1a9c52f81bb00aa 0x2b2c22885f70c46 0x18541ee83e50836)) (q (w 0x337202ac07b074a 0x1ec30a8b151c8e 0x24946118dc68377 0x114411081b70202) (w 0xf2c125809f0176 0xe5402f857f10d2 0x1541f181bb04e6 0x1224021405f8c2a))) (q (q (w 0x704434864d0796 0x1aac11240438722 0x19140ae8c470bee 0xe9c228845d08b2) (w 0xe440e08615162a 0x6ee1128cdc813f 0x18540dd80450875 0x704124809f0382)) (q (w 0xe9402a805f0086 0xfa2021c54b0c2a 0x1ec4e5404580f6 0x17e03d89ae80ab) (w 0x29ea04fc07b1445 0x1ec00641bb80f6 0x2e03d800a801b 0x244a003c07b000d)))))) (q (q (q (q (q (w 0x1ec62b422180f6 0xf9603d8b4a844b 0x256a1f4c07b19bd 0x1ec4cd441b80f6) (w 0x188e03d89ac8aff 0x33ca322c07b1881 0x1ec630464b80f6 0x1a9e03d8bbe8cd3)) (q (w 0x22a235ac07b1959 0x1ec50347c180f6 0x212e03d8a9c9023 0x289a427c07b1a65) (w 0x1ec66b485380f6 0x216e03d8a5690af 0x38aa43bc07b1599 0x1ec56d487980f6))) (q (q (w 0x22a603d8af89133 0x2f0245cc07b1699 0x1ec66448c980f6 0x236603d8be8919b) (w 0x1de246dc07b1e01 0x1ec260477980f6 0x240603d8cba8983 0x30b2489c07b18a1)) (q (w 0x1ec7a9491780f6 0x24f603d8b44924b 0x2b4a4a1c07b1c2d 0x1ec076494b80f6) (w 0x228603d88a081db 0x27c24adc07b1821 0x1ec658495d80f6 0x259603d8cda92c3)))) (q (q (q (w 0x340a4b4c07b19f9 0x1ec4d3496d80f6 0x25d603d89a292e3 0x1bca4c9c07b17f1) (w 0x1ec4f446f380f6 0x17c603d85f09337 0x23c24d1c07b1721 0x1ec6a948f180f6)) (q (w 0xb3603d82cc934f 0x12320f1c07b03c5 0x1ec474448d80f6 0x29e03d80a691d3) (w 0xf4a0a2c07b0289 0x2e3c24d407b80f6 0x31540e284b3012e 0x234401c807107e6))) (q (q (w 0x2c3c25f867e87a7 0x12fe5998bab156a 0x34a233fc57b1a99 0x29c24d6c4f50a6e) (w 0xaac56342e185c2 0x1772155c7db1bde 0x4bc0ad48239046 0xd7c4ba49af8c8a)) (q (w 0xc1c1de86db04ae 0x24ee03a893a9397 0x295402284d11345 0x13462bc876717fa) (w 0x1ba23b3c93b1161 0x153401748b1938a 0x268e2518c9c9277 0x19324f4c3651d39))))) (q (q (q (q (w 0x153c37249f18982 0x5d44a344cd899a 0x1a54022417590e6 0x1a5621b80448a9f) (w 0x1b9624e84d90a5d 0x332a4a3cec31c95 0xe47a044a18942 0x1dbc41482e91caa)) (q (w 0x2a7a4fec767139e 0x2882503cbbd16c2 0x287e11a826304ba 0x35c2511c1771189) (w 0x13ca513c04512e2 0x2472517c403094e 0x24cc48389891ee6 0x127c2764a339316))) (q (q (w 0x3532513c971144e 0x349456788a91df6 0x289e2bc8a2f144e 0x1e346358f5d1569) (w 0x1ebc68e4a458f02 0x1d47a74a5192a2 0x295e1d68a511a3a 0x1d9c039806d0dfd)) (q (w 0x24415b8d1314bf 0x3d7417382e30502 0x239c483899f1312 0x1c445288a5712ce) (w 0xade1d68a451036 0x29c4037825113f9 0x1a32522c0d70e82 0x10362db859b081a)))) (q (q (q (w 0x283c1ef849d16f5 0xb342948b0a8b37 0x14a6458859c859b 0x230a507c4fd1f79) (w 0x35144aa4a579a8a 0x299627f856c94c7 0x28d606f85171469 0xb96172873302d1)) (q (w 0x28bc010840310b1 0x227c0b988be8043 0x29605281fc8e67 0x3342517c51715e5) (w 0x1c5c1dd83b903de 0x28344994a7b8f2e 0x19cc562869e941b 0x16fe3fa85be953b))) (q (q (w 0x2702523c05b148d 0x2d0254fcc2b08d2 0x21e2554c7671dbe 0x15c44c0487981be) (w 0x2b2e1af8342958f 0x14bc6e384a50089 0x37c2764acd8c8a 0x2a163b38a8495a7)) (q (w 0x2382c7670e09 0x1d9c38540018ece 0x1c363b3870c8e17 0x1f3256dc76716d5) (w 0x1d9c1ed47cd8ece 0x1e863b387a087b7 0x1e8a4acc76712b1 0x1d9c37f47a38ece))))))) (q (q (q (q (q (q (w 0x1c0e3b387028dff 0xb0a551c7671545 0x1d9c3d542c38ece 0x1fc63b387f08f57) (w 0x23920eac76703a9 0x1d9c0d848e58ece 0x2ba63b38e3c8363 0x354257bc7671cd5)) (q (w 0x1d9c7394af98ece 0xfbe3b383ee9617 0x3af20e8c76703a1 0x1d9c7484b158ece) (w 0x17063b385c09687 0x183a5a2c7671761 0x1d9c29d460f8ece 0x2d2e3b38ee48a77))) (q (q (w 0x1caa5a6c76716d1 0x1d9c777472b8ece 0x207e3b3881e96c3 0x30fa282c7670a09) (w 0x1d9c0094b698ece 0x2dae3b38df48027 0x33c20a4c7670291 0x1d9c4704b7b8ece)) (q (w 0x2e3e3b38c4291c3 0x32da366c7670d99 0x1d9c3194b918ece 0x157e3b3855e8c67) (w 0x99a145c7670515 0x1d9c78a42678ece 0x1d5e3b387569763 0x353a59ec7671679)))) (q (q (q (w 0x1d9c1e94bbd8ece 0x1d043b782e687a7 0x2efe483899f0ecf 0x1b5a26cc4d90aa5) (w 0xc2091c7830246 0x16145c740318012 0x63e1c9818e971f 0x22bc46286fb110d)) (q (w 0x21742c788488df7 0x38cc4e18f6c8b1f 0x5ee0bd88bf117a 0x21764438df91189) (w 0x14ba4e1c29105d1 0x1bfc4ac4bc1894e 0x2fa625580a69797 0x292a5f7cee91189))) (q (q (w 0x2bcc1f580bf0fd2 0x100c67247e99252 0x22c64588dda9497 0x2daa5fbc1331199) (w 0x34426e8aa315c2 0x102c224879a9547 0xddc18a87068817 0x1e3462e8b0f14e2)) (q (w 0x10c410c479b8f02 0x2b8c16f88d08433 0x255418688728863 0x2ffe37f870697f3) (w 0x22b2606c5791591 0x24e2486c90d02fa 0x462608c8c502fa 0x35da611c3370cd2))))) (q (q (q (q (w 0x28744624c2d8516 0x27de4fb8864985f 0xbec27a85af0801 0x29c4375841913ba) (w 0x105460444018f02 0xeec1de8dcf0576 0x2d6a604c78d0fa6 0x2e0261fcfb9044a)) (q (w 0x3c3a421c5c51086 0x30fa620cfb9044a 0x522168cc4105a2 0x1c542ac8b0f0e5a) (w 0x1a5a0a4cd110d9e 0x2f234bc39b0d4e 0x9ec790472d8a6e 0x306060870a9883))) (q (q (w 0x310e07180271f41 0x22b2628c0b90089 0x5dc4614c579eaa 0x2a5c6744c599106) (w 0x28745118a011766 0xc340c08177075a 0x1c72511c3a7197a 0x14847168e95137a)) (q (w 0xa0c4bd80bf1566 0x32f425385dd0246 0x33a433987410ede 0x316423a8a23061a) (w 0x14861d38cbd02ee 0xb9a4bdc21317fd 0x143c44649bd83a6 0x359c07982e8911b)))) (q (q (q (w 0x175402240f3851e 0x1aec35f8da50d0e 0x1062511c2251816 0x95c6d28c630b5e) (w 0x1fc6ff81eb117e 0x6045098da50796 0x14840bb8a6f02d6 0x1dbc0e980f2952f)) (q (w 0x32f454787411176 0x11445f84ab3874e 0x16c0b5808708b2 0x2acc5118181108a) (w 0x2a5c13b83cb0732 0x6041d2858d14de 0x5dc0b58521108a 0x1914578808688b3))) (q (q (w 0x1042446c88d0176 0x2ec01a84c90a1e 0x159c29b815d02c2 0x1f4c07a808708de) (w 0xbec44687811b7e 0xe5402c82711f1e 0xe942c684590382 0x5dc29088450302)) (q (w 0xd61d38cbd02d6 0x2ee1d38bcd1979 0x3d613b83330795 0x243a199c56f1cf5) (w 0x16243834035806a 0x11661868a1c8823 0x2d8c10682130b81 0xd163a08717068a)))))) (q (q (q (q (q (w 0x6ca290c7f10c75 0x15e4623458d962a 0x243e38187a4911b 0x8c64528231113d) (w 0x6d2167c2cf1ec5 0x1ad20dac0e30062 0x42428a805f08a2 0x53408b815502a6)) (q (w 0xcc47ba81b5021e 0xd413b8f370056 0xe5447a410982d6 0x2ec053410f8722) (w 0xe9c6d28e151b46 0x54e01a832b029b 0x54c0dacf95036d 0xf2c084812f0266))) (q (q (w 0x2220a9c03502d6 0x3fc02284f1082e 0x16c05c810b020e 0xf2c0a9815d1f52) (w 0x3fe29b816b006a 0x28ac1478a6d1289 0x14ba085c491182a 0x29c1df810b1612)) (q (w 0xe441ca8e151b46 0x14dc07f835f0732 0x42401a83a7197a 0x1dcc379859a81ff) (w 0xcd45158bbd001e 0x1c0ce87a7051e 0x3c4198e08801f 0x43c70a8da3014e)))) (q (q (q (w 0xe5450980571336 0xd41af83990722 0x3fc08483a7197a 0x251427a8c3a801f) (w 0xa3c33a87830dae 0x4045cd40579b46 0x15c47a854d0dc2 0x32f470a8e09014e)) (q (w 0xcd417d8109074e 0x5ac00783cb0656 0x27ac0454057806a 0x5740ab8645020e) (w 0x1640da80310266 0x3c1e5803500ae 0x14546f4403182d6 0xc406f80b3135e))) (q (q (w 0xe940b58035001e 0xc6071883a801f 0x2dc7ba802d135d 0x15c7d581b880af) (w 0x15e19580b70062 0xe9c65e8bcd014d 0x53207fce151b46 0x5ac01a83a500ae)) (q (w 0x15e00782710212 0xe0c1c880ff1425 0x424007827100ae 0x3ce40b98da4801f) (w 0x43443b805c80af 0x1894022405d80be 0x29cc045824b082e 0x13ac0db810300a6))))) (q (q (q (w 0x3262029c02309da 0x40c15885fd14e6 0x34e42b28561166e 0x19cc4f287830d1e) (w 0x1b0c17d816b0bba 0x1e0441888250fa6 0x287418d8e3e81ff 0x3fe17580fe8203)) (q (w 0x3aac33e80d312f5 0xa0c3c1812303a2 0x1a8427685dd09ea 0x3fc0468a5b01be) (w 0x8a41d38cbd0202 0x9c41e5833505f6 0x1dbc361803502d6 0xa3c4a241018e82))) (q (q (w 0x12442538ee10207 0x222465e86c30202 0xcd41d388a3112e 0xe9444782710796) (w 0xd479b805702d6 0x14a080c173001e 0x13b406f82ed053a 0x229402e8bd5094e)) (q (w 0xe9413883cb0202 0xd479b805702d6 0x1fa2029c173001e 0x20ca080c6f709ea) (w 0x41e2a08b3d06f6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,968380033294016545),(9,29233222134314316329594321042099601097795785900042),(16,1058472920454586482),(17,118761685926023),(18,8486475169634681413782),(23,1139532212229529633),(24,64986551926765506207555719),(25,9187564034427402395801),(26,118210453241889),(33,72846451574386283672502429),(34,14228750536),(36,8117089873214856159274),(41,64986884094274465750589471),(42,119311240405195),(43,810742502202245153),(46,42041237181953000125388336538175348881),(47,119311441690777),(48,1116941091468476446),(60,126456119214201),(61,1139547611097555058),(62,1117010360835227670),(63,8892199941622528671777),(71,708186330525489717430808944659),(77,4169450606597081890848),(78,534854176828936409132123234440),(79,16980353224),(81,1117024664419754118),(82,1035946122198278258),(83,1017931725769457778),(86,1139547605325471858),(87,9335133493863415980146),(88,64987511238522682488291475),(93,869257953960796191),(94,76472675203001665288863776),(96,122404993754203550075928582),(99,35737886261265),(118,9187455941986816770182),(121,93695994037013331371630617),(122,9187347846800874930321),(124,563016481593196636),(125,7870367244415686452791706793541649),(127,1520396477823504646502301749271366644901483790324684701729),(128,532350791105123472931436290086),(129,522480784196984887),(131,309521584070648485757013205021),(138,2332724718724998253256490438705158),(145,63473070155292609173970966),(149,34457485285851971472023562),(155,128655411044499),(157,102265051635847),(162,1139543212648358002),(164,2028468760979653883531857399881754),(165,108208048433061136637419590),(168,7674696811760307019912),(170,121508719665298),(175,127001244287006),(180,1288047087694594070),(182,16174817457),(183,139104395567159),(184,11806208973589243486237),(186,86446091993499562355712026),(188,1139547610090717298),(189,111230473644551596780298257),(191,1139547611097038878),(192,10470228001),(193,1135043453391888462),(194,1139543210903052318),(195,4464621020428722692128),(196,1139547611097399374),(197,48383813427217),(198,12886147105),(199,1139547610627449013),(205,515041091276016255618669183112),(211,91819019944070),(212,94018043199622),(213,98416089710726),(214,124804368777350),(215,111234457600773039487164461),(216,18943669410322057190275958781503733794),(217,14905419600110310195234),(221,118211661627592),(223,1657452763560935472),(225,8117481728719608438817),(226,47834259308566),(227,194621209362531),(230,1044962122311319761),(231,13208413748962376736809),(232,309515235143798960621990723615),(234,31133529438102815655477258),(235,91284746525816695933976616),(240,100066833784966),(241,9335174015815440072885),(242,126456052375686),(245,1121502422235488371),(248,990907379225952402),(251,9187564045975429071030),(253,15436406921),(254,1035946121862733938),(256,72543223887198110849573004),(257,9335174026812502778061),(258,614090803631881119930512515220),(259,139104395960353),(268,13355924648407215857675),(269,10994736881380184383498),(272,76171514199764863985320051),(274,136903762043084),(275,128654404575370),(280,9298276037809067155484),(281,562998336295469085),(286,36574175403863393710907425),(287,1058470170803470504),(289,1121528813870252205),(290,5111711971772808855189187672096916),(292,8707921675709886857330),(298,1360149214235279398),(307,2535600812172100020686518409756689),(308,74962256289195862197280801),(309,3408064),(314,72845455256526777952116872),(320,544971292731113504),(325,20605366681673887102475032809062055970),(330,11289668611578937106450),(331,1630362445917470779),(332,11289920815357093109778),(334,1139528917520367730),(336,102816485367922),(337,8892398125847945208020),(338,128657626120331),(339,134152969150578),(340,837769598330101906),(341,623997044324496290913711562934),(342,819754100241612915),(343,837768498751094899),(347,9150666050926558060576),(350,562998336295403549),(352,58830449360938),(353,63140865398124028221031242144504447048),(354,8560329700476840386743),(358,9150643533480057020530),(359,837732756300709910),(360,9187564043225575891120),(364,74962293182703257513205928),(368,2398324453952643661847),(370,16926990841650492131721238),(375,1121523866068074712),(377,1017931727581429874),(396,130306490867827),(400,9187564043223428407410),(401,139104932995265),(402,8892371075658583056529),(406,1139543212648005749),(409,13208891140419489685559),(418,30225359365397191783038982),(423,1139545409993547963),(424,1441214007528095800),(446,9298240006267967348906),(450,1062978719843885228),(463,76473561092630749182853276),(464,9298023808194401697969),(475,1441187618913452080),(476,1441187618913452064),(477,1441187618913386528),(478,1441187618644951072),(484,117659959230487),(486,9150670557827942711496),(487,6774587281134563385326454354542662),(488,4612231016111619637327),(489,282281462007011051268118667286),(493,1805998431794724936),(496,118210990121095),(498,76473745650166570851860680),(499,66496713050082214595928203),(500,1139543212648243404),(503,8276050094276458866467115964661770),(508,12027664488512367419398),(509,12027736546106405347334),(512,34155106238985175625367582),(515,120960037904523),(517,2028471242300673572443619741220870),(518,113652235457531251960594505),(520,14315200350945269841954),(524,62129386946608),(525,1139547609486778482),(526,931007081019790585770514645048),(528,136903225057464),(529,16644178040),(531,277331515939561726011110653986),(533,72846304000435343800713398),(536,18136064266755552825303066),(537,1486230763086635018),(538,8892267487368991449233),(541,1062978718434410635),(545,1630361895557537869),(546,9187537018878160076914),(549,2515288693821595278891962281033762),(550,1116992773347090489),(554,1139531665762771132),(555,923349534779777160),(556,4612231017210124361753),(559,55315034689386229911437448),(561,1044936274593112094),(562,9187577553474769576146),(566,562985691509030944),(570,136349643120670),(573,12618608874393092939858),(575,19647221536770239666315286),(577,111830250518345513156714546),(581,9187564045973415370897),(582,1139531666433908850),(586,94908794375479071382929467),(588,1522263958689046546),(589,1522279351851835410),(591,118211795902578),(592,64987621918987124745617555),(593,14295916658),(595,14430134386),(597,1017931725836279922),(598,14161174642),(599,963886882650996851),(600,9150666051479267909830),(605,120960708993171),(606,14020088505352482938909),(607,20771621605576233774097302412956287008),(608,132505379938449),(610,1062978720179241074),(614,9335115470120399896733),(615,66498926925102680015872140),(616,1085496718316462194),(617,1544941100557331636090438912874897083627605042037095759986),(618,124258908258418),(620,9298194962574374174876),(623,136905640812658),(624,1540279456911474758),(625,1540279456911474710),(626,1540279456911376406),(627,1540278906820018198),(636,9335151492319476555933),(642,1837523629521862681),(643,35737819283481),(654,136354006221005),(655,75264524642103368145567896),(656,61147023387106425884889307076400316450),(659,1139540461721452699),(660,57181517660198),(665,9335174030107010637969),(669,1837523629790265373),(674,517967839459205205),(679,1121531011081502901),(682,1585335794150318160),(683,128654740119690),(684,35738154893343),(685,4243233078744013463607),(686,4868347791147642144683789977378842),(687,309519165923802806174831886367),(691,193520221225040),(692,193520221224992),(693,193520221159456),(694,193519952724000),(697,194620672491619),(698,194621209395299),(699,15705333875),(700,129208120270962),(701,15705358563),(702,15436898419),(703,14832836817),(704,1135043459901522009),(709,1135012671697158205),(710,30225064149929771279835154),(711,76171182126821595641470992),(712,9150666030035836862494),(714,72845750544066088493457553),(715,134155586650226),(716,203417369329699),(733,134155586912370),(735,15053047625036465766440),(736,247605841542286926641138581510),(737,891425031574052344718489354278),(747,1117024664621465800),(748,1080992019110232232),(749,614088687900872197106937569428),(750,134154512908402),(758,1139531665628430507),(760,9187564034978500583605),(764,9187577556224219463794),(765,26297162157928486757777430),(773,14020088496555383291949),(774,277331515939561726010775109666),(775,37480722275694266527842348),(776,563016481592795165),(779,1099002567986659442),(782,1058458625931321514),(785,9335174030109561127026),(787,9335174029561348718773),(788,41875732783973988881666786822137716850),(789,9298240006267967209642),(791,9298239935891034996766),(792,4612231017211802509372),(793,20771641892937597656480042175093293088),(794,4464621020978478514208),(795,1657386792527921232),(796,1657386792527921200),(797,1657386792527724592),(798,1657386792259289136),(799,120960373448861),(800,36574175471412439178207254),(801,614085060385566118166249226354),(802,14832697501),(805,9335174031760506552529),(809,30239925518358),(811,97863179329587),(814,276899572657911084732245871725231149004965029429477410),(816,134705409843314),(817,134705409581170),(818,75263602214811197378969750),(819,124808731189362),(820,136903761952921),(821,1117027411990839411),(822,1135041810500321395),(823,842271545871089778),(824,139104933027954),(831,1053968771071754354),(832,517972787932479526),(833,13724936103172250435636),(834,139104664330354),(835,136905641074802),(836,1693419988130136120),(837,1693419987324829752),(838,1693419988130267224),(839,1693419988130267192),(842,129206845006024),(843,1139543210299138205),(844,1711436585126035516),(845,9150688572223633391731),(846,1711436585663037500),(847,1711436585662906428),(848,1135043461982617780),(850,2312442299146564760276648040136722),(851,139103053611165),(852,9150449851747977658398),(853,1062974317032202355),(854,118211057238130),(855,1117027412326383731),(856,3247018814125625311254),(858,114912522731674),(864,76473745627647470988599449),(866,37783396389389903293841439),(870,170161290326085189071339062072786997805090),(871,6174736416),(872,124259109388402),(873,9298276030116244635762),(875,30790016974870),(876,1139547610761887858),(877,11806461178467179749408),(882,126458267345050),(884,424),(885,62128313196576),(886,9187564043225575850098),(887,544983387359035417),(888,11806479192865622130720),(889,9187564043223227007144),(890,1121511768218574962),(891,544997684231733304),(892,9187564043225643262066),(893,96723363592960381536174110),(894,70730646814484068185931814),(895,1751918947952836614),(896,13651153631026661179442),(897,1769933346462318598),(898,1787947744971800582),(899,14315123789751604543522),(900,2312442300355490579888528234397714),(901,1823976541990764550),(902,1841990940500246534),(903,15089887040847405711394),(904,3449143),(905,4169450592853186543648),(906,6174670880),(907,3547451),(908,3121523),(909,277330306866150144393750085666),(910,128657626144882),(912,1139531664151781490),(913,3449113),(914,3514649),(915,3547417),(917,34456525915544701768908806),(918,76469022621574281231269920),(919,3383583),(921,131951865233441),(922,3514655),(923,1117010367815032890),(925,3318049),(926,14647165183078376472610),(927,3991996744684384869592983271290146467577380898),(928,432),(929,3187043),(930,50180425894264476946820392258879422498),(931,14765187219),(932,3186987),(934,121510330515570),(937,2398346971950981890080),(938,1139534964968824946),(939,52174227224088951577941800193437548550),(940,3481903),(941,3547439),(942,3186995),(945,3350835),(946,3383607),(947,30790016876566),(948,37783101309053562094321696),(951,3547447),(953,9298240006262598221958),(956,8523368657785053610098),(957,124829707924541934716543018),(958,3416379),(959,1058473471284658290),(960,413),(961,66528238829624),(962,1612345298024710199),(964,1044962122311057585),(965,9335110968719057592490),(967,86322065752122),(969,35738154893360),(971,3547457),(972,3285329),(973,960679253881880512021227913248),(974,3318087),(975,3318099),(976,1824012830304206920),(977,1837523629186318408),(981,6774587281134231325918179115991110),(983,1116998272918601785),(984,136353804386393),(985,3481935),(986,3514703),(988,80273610948638),(990,3187027),(992,98968060395688),(994,3383639),(995,3449175),(996,3514711),(998,37480390175749196260900892),(1000,9187564043226314383574),(1002,616566985867709920896671514656),(1003,7453178208505624264726),(1004,4169450600000951689248),(1005,76171514199766513923932342),(1006,931039717331005828323848421448),(1007,1017924020395630622),(1010,3383655),(1011,3449191),(1016,309519165997517732022256468002),(1019,3383659),(1020,3416427),(1021,9335020892325443477618),(1022,3481963),(1024,7708108006276379231926934898696224),(1025,9187523502580646174871),(1026,1116998272919207993),(1028,1116972981198831736),(1030,139102985822269),(1031,139104060407989),(1032,1139522869333803122),(1034,65289669010057027776749704),(1035,111834973357709642949214290),(1036,3449203),(1037,420),(1039,307045703955184262902748741664),(1041,9150580471538992431218),(1043,321),(1044,10551929453568162258970),(1045,117657945448526),(1046,416),(1047,544997682688040992),(1049,563016481593065532),(1050,68727262249052),(1051,62128581705807),(1052,94906432786908168847605786),(1054,428),(1055,176477790928928),(1056,128655746220065),(1057,76171514199764861501964403),(1058,10201727009),(1059,75264524660114467851730974),(1061,139102315430088),(1062,75263048690874751508447377),(1063,139102315413658),(1064,1053960520640577650),(1065,8671010165468786425970),(1067,121510599155912),(1068,1058472919313989746),(1069,1139520667223416946),(1070,1134992873373302814),(1071,124259646742642),(1073,9335137998015349399721),(1075,139102986346675),(1076,132505983885488),(1077,9187559539076192723097),(1079,614090803521092542702476001312),(1080,124259109585010),(1082,1121514514984001650),(1083,139102785249468),(1084,8154429269961918849171),(1086,75264155639667351533183090),(1087,139104060350578),(1088,1080992561818869790),(1093,9298244509318241558704),(1094,8671014676762847412338),(1096,1121522765482598514),(1097,75264635322574959376261330),(1100,1139547610761724018),(1102,128653330300961),(1104,869296444452053127),(1108,118207835979890),(1112,517972787999858726),(1116,9335174000970690699378),(1120,292766964819165209),(1124,76473450484245341574242449),(1126,111064097464474),(1128,17594266632214),(1129,9150449853955188408377),(1131,80273610948686),(1132,968374535534567538),(1133,1085466478256726161),(1134,16926990787607296603275286),(1136,34714767393886764328940354632340517085829843591202),(1138,299613227610234533879222730786),(1140,64987289796530653948436616),(1141,1139543212648112304),(1142,563012083009585200),(1144,9187446934790850691186),(1150,1035911480870232087),(1152,4482848325663525781442146834940040),(1154,8634112154473641828406),(1158,105565598990369),(1159,1472695771055865862),(1161,9187564034978970435768),(1163,9335174009766783688818),(1167,9187564045425673175154),(1170,98967926169768),(1172,118761685827698),(1174,8634067136076064587891),(1178,70730646814484620961644594),(1181,139103052914721),(1182,9335174030111171772494),(1183,15435874335),(1184,1884262),(1185,98967590600871),(1186,63779392602162),(1187,126456051843111),(1189,9335174025161289031864),(1193,65289410557456870878118033),(1196,1747451636638908488),(1197,1121523864255864985),(1198,9335173996571838972018),(1200,9335174016363585175666),(1202,76473745587108476802629746),(1204,1085495068377948360),(1205,1134992873239355453),(1206,76171514199764863985188979),(1208,1058472920589369458),(1210,1139543212648005808),(1219,12886179873),(1222,990909579994415219),(1223,109417084915129649931599914),(1225,75264155635162102235725938),(1226,1504264403250921542),(1227,16107044895),(1228,1966192),(1230,2941249),(1231,1080990366620844071),(1232,2973983),(1233,136904366006386),(1234,869298093384007814),(1235,9187519001731743850610),(1236,3449209),(1237,74962256289173871830507552),(1238,1139547602573566041),(1240,111063224967282),(1241,1117024657037000736),(1242,13872496542763753201751),(1243,1139543212648104124),(1244,36574286156372784414244886),(1245,9298244509318174482601),(1246,1396172513092231190),(1247,120956816351346),(1248,5906235424),(1249,11437499269896189689875),(1250,3481959),(1251,1049465171511795922),(1252,76473745650164368942637170),(1253,792358098593123057195991621664),(1254,544997684231667760),(1255,3547423),(1256,1360143716006101034),(1257,76171514199764864320847987),(1258,1441214007528063008),(1259,124259243827314),(1260,1040450275608043655),(1261,199018785882147),(1262,124523824041323385426673696),(1263,19647073926779507122053142),(1264,282280554095039643588122443794),(1265,11437526296992653131814),(1267,4237642543515028428393852329292736487647182882),(1268,11584848044704326213661),(1269,118211527385238),(1270,126457864577158),(1271,76171514199764863649734771),(1272,1085497266796888209),(1273,1139543212648366288),(1274,76171182131349938308202610),(1275,9187523502030754922520),(1276,1121520564580032626),(1277,1139543212648317130),(1278,71946777681972486200700469567958466566),(1279,1121528814205796521),(1280,851266649557827614),(1281,3514721),(1282,2892097),(1283,626472924144713527747822157938),(1284,3394597262067920928800),(1285,1134987379708313724),(1286,131954281152545),(1287,1585333595127021600),(1288,9187577554575019221164),(1289,869298643206905886),(1290,11843201539279130247199),(1291,134705007009907),(1292,9335174026812032729202),(1293,1085494517749522601),(1294,563016481593032760),(1295,37480722140570882396266530),(1296,307042983687456028022492430370),(1298,1117010367546597430),(1299,1058472920454709362),(1300,3416445),(1301,1121530462063755417),(1302,2434136759790973803798492227059736),(1303,1121514514984124530),(1304,1139547609419415666),(1305,6490995069910590485377454237941792),(1306,136903627317395),(1307,623997044287575753677314777203),(1308,1139547610090455154),(1309,63779392733266),(1310,1139547610493419634),(1311,9298276030114096889970),(1312,1139543210634641553),(1313,8671014676764995158130),(1314,282276625491981290012196208671),(1315,61964384938171274156474513),(1316,10551803340134145040406),(1317,1044962121572868231),(1318,1053905541636317214),(1319,1085473625149415454),(1320,74962256118053578664845344),(1321,118761685311602),(1322,134155586953330),(1323,1116940541712662558),(1324,9334975834338937225364),(1326,626470506182407361891413753970),(1327,213860313481234),(1328,1035930179346415643),(1329,1116940541713039392),(1330,1585314902959194137),(1331,1540278906014588953),(1332,3481969),(1333,9335169526508390031475),(1335,1121502422503882782),(1336,35737886392352),(1337,6494024117452704669832),(1338,1139547610761625714),(1339,1504313883555913798),(1340,864792845160382608),(1341,71946777714161043026866710741162213408),(1342,9335169523759611019379),(1343,66527433523256),(1344,1121528812594897041),(1345,9335169526511208628397),(1346,32342455257716895141478406),(1347,1135043453391888414),(1348,3416435),(1349,83568722632727),(1350,1117021362931564587),(1351,9298280536463375671411),(1352,11585073225236054728730),(1353,129207784136843),(1354,1139543212648317098),(1356,1139544862318485724),(1357,864791192133902366),(1358,134698563764284),(1359,396364601266274326),(1360,1445686270402904086),(1361,55497297295264351977437296352259489815),(1362,66526628151328),(1363,517946396431958042),(1364,247607654820295348447059632146),(1365,103375628089503363965288518),(1366,139102986403949),(1367,58827899101234),(1368,1085497268072218825),(1370,35738154893344),(1371,16107307089),(1372,1612416766616289350),(1373,1134973634403524686),(1374,14020088508102268911676),(1375,1085496717980688557),(1376,1121511768487010418),(1377,13577366650333239574593),(1378,381),(1379,8855491060922825105507),(1380,8338874179505261527154),(1381,1414234190802993194),(1382,71032288009629259174928499),(1383,118208976740466),(1384,128657626120396),(1385,972895731106128019),(1386,864771402066083873),(1387,9298280541962477576307),(1388,8634112159971199967296),(1389,500916249596007452945182747866694723174472),(1390,1035926881885814886),(1391,136903694680169),(1392,1504253408134668358),(1393,32989308665882),(1394,129206710386827),(1395,616566985867709920896671506464),(1396,511805451490984386646572047264783700131874),(1397,128107534303346),(1398,139104060407869),(1399,139104060383445),(1400,118211527385202),(1401,118761685434482),(1402,139103993176218),(1403,1824026575273435208),(1404,50180385232885341968700090921890496518),(1405,1139534963089514610),(1406,136905573990569),(1407,118211594494102),(1408,14094540954),(1409,72845344589573134576918664),(1410,544999334170386520),(1411,1135041810835865715),(1413,1837537374155546696),(1414,11806479192865420607517),(1415,35738154827808),(1416,1139547609687883890),(1417,28455182449),(1418,222653386579986),(1419,13356005721448725102666),(1420,1121528813870252208),(1421,132502963167313),(1422,563012083009732650),(1423,139103993348301),(1424,1657386792527913033),(1425,129208119345182),(1426,1657386792527921231),(1427,9298244509318241714380),(1428,1085494518957400233),(1429,1585333594590093344),(1430,126455716831366),(1431,563012080190840864),(1432,68725382578205),(1433,563013732679901244),(1434,13651113095329265180691),(1436,517972787932512298),(1437,1035946675981140168),(1439,68725651472416),(1440,3221569574),(1441,14351814606019314769930),(1442,14351832620417824284678),(1443,1657386792527716417),(1444,15906521293),(1445,17530678889124769464139782),(1446,63140865388219903370051416335550390344),(1447,13208413754460270772294),(1448,9335110974215340597362),(1449,1121523315976364201),(1450,1121520564311597170),(1451,9335174026812368273522),(1452,1044962122311319752),(1453,1121530463808970968),(1454,120958829617266),(1455,15790705694060463783962),(1456,23878424912840908148531218),(1457,32989308600346),(1458,206716307021912),(1459,129207381934285),(1460,145657469609199642671983077534381105168402),(1461,1837523629521952844),(1462,12987624852550708854816),(1463,7302553858654636807934968194465862),(1464,1121530461929537689),(1465,115462278439051),(1466,9187514494833447813320),(1467,73752592536779443454320793),(1468,391856603189739542),(1469,123323420671525002253295648),(1470,118211526918258),(1471,12322934004626561294410),(1472,76171514199765411257778348),(1473,9187564045425672847533),(1474,11806425149669825052697),(1475,123617277192009961460531234),(1476,517946946456313882),(1477,1121498023584800846),(1478,596758433233301074223644999712),(1479,4132543599405718667321),(1480,3568255355512842314900971159197495528282857478),(1481,544997681681326112),(1482,1040449725516931207),(1483,62126769537056),(1484,6825804264613263974432),(1485,9150688560678224183411),(1486,1139535512979595432),(1487,1139544860908806301),(1488,9298240006267967611082),(1489,9335169523210190692467),(1490,1666466560019808338),(1491,1630433370859986986),(1492,76171182131333993711485042),(1493,563012083009683516),(1494,13577366650333239771215),(1495,14765604891),(1496,309515236398254127075517857826),(1498,9187564043226314358984),(1499,118761685434451),(1500,1139543212648267957),(1501,75264524574524632911257745),(1502,309517352276634317415055114271),(1503,8855473083357954768918),(1504,120960708722802),(1505,1666456664415027250),(1506,837755294745616406),(1507,136904768463029),(1508,1058470171608981619),(1509,247613398103517339262421909510),(1511,1085494518957662409),(1512,1121523315976626377),(1513,124257096065138),(1514,869280497707261983),(1515,132506990485680),(1516,2908499),(1517,1085495067505336465),(1518,76473708761182573218447475),(1519,1139547061341495411),(1520,74960116241692341310070841),(1521,74962293205176722878677106),(1522,1044962120432017577),(1523,972895730301067417),(1524,1017931725500735602),(1525,1139543212782485714),(1526,9335151504415446753448),(1527,2064508),(1528,120960709116018),(1529,129207381745803),(1530,129207381500043),(1531,111064097464459),(1532,1116976275706552375),(1533,1179727),(1534,132506923581645),(1535,247603725516224686323537100806),(1536,968389381894381703),(1537,1121528811319795827),(1538,1630361895557636173),(1539,76473745654662473360932978),(1540,560805281397815644977146876414283504435232),(1541,1121515067424546930),(1542,71032915243979706371031154),(1543,8634112156672665083962),(1544,138551351017505),(1545,1058464120469282930),(1546,1135041810433212531),(1547,9335174030110903435477),(1548,127008761258150),(1549,139103993176251),(1550,139104932765884),(1551,1085481872358776937),(1552,118211593429015),(1553,75263159303789047847223432),(1554,9335137998014275797193),(1555,4612203994514123972650),(1556,73753072219680453824766066),(1557,48384350666774),(1558,2515303549404408924402198767779874),(1559,9297704011932350480414),(1560,15200680102428179562528),(1561,1855545174051389472),(1562,12885540897),(1563,55616380669045303061651592),(1564,9298244509318174605513),(1566,1666466566462398514),(1567,9187577559523090161840),(1568,1085494517749325969),(1569,65289927174381174294454407),(1570,297137346941367964621597106216),(1571,1044962122311057576),(1572,1139544862318362829),(1573,136901546647641),(1574,1062978719843827884),(1575,1085496718383489169),(1576,918844285683703957),(1577,1058473471284396146),(1578,463919145969901590),(1579,102265050841121),(1581,1040450275608289415),(1582,11806479223652350337056),(1583,1044962122311344342),(1585,1121523863517569138),(1586,1139539913106604205),(1587,693602726965411862),(1588,1121523865061171353),(1589,1441214007528095776),(1590,1585333595462623264),(1591,11806479192865622065184),(1592,1121528813870399704),(1593,139102315061402),(1594,1139540462862344349),(1595,1139547610493149365),(1596,1139544860908806325),(1597,1139547609687875765),(1598,8855486620552029077654),(1599,108208048433055081739894822),(1600,9298280537012527595635),(1601,1139543211641249949),(1602,1139539913106366621),(1603,1360118426768850985),(1604,139102516559986),(1605,9187523510829668024489),(1606,65288746528717261354746001),(1607,75263602025646816876478609),(1608,864788446711185552),(1609,12886081569),(1610,1139544862318485692),(1611,132502963200081),(1613,14020088509751536082989),(1616,50180425894265383714990096123265630242),(1617,9298244509318174679241),(1618,139104597278893),(1619,9334899240155291967536),(1620,963881381267652723),(1621,6494033124652764766344),(1623,1139547609687761010),(1625,66526628208720),(1626,1058466873208397938),(1628,819738705199775883),(1630,1490998),(1631,12027736546106740891654),(1632,1058470170803519626),(1633,129206643695786),(1634,58827831918618),(1635,1139544861915488429),(1638,14020088512500852293692),(1639,67959316865511071794822338479277752352),(1641,846853145309211557603643629641),(1642,1139531664957284466),(1644,1139539913106628796),(1646,132506923409578),(1648,65288783476248604570755208),(1649,851282596369686674),(1651,139101778436253),(1653,1121523315305160857),(1654,1121530463137489065),(1655,1139547609419292786),(1658,1121523865061171361),(1659,74225155981401),(1660,1139540460714762354),(1661,10994750418568285085706),(1664,35736879628313),(1667,126456722931745),(1668,116009685147786),(1669,1135007172125237302),(1670,12214255647),(1671,58827899101210),(1672,28723126303),(1673,14315123796898967068706),(1674,1058472916428152946),(1675,14905419607257672720418),(1676,29922832695026112912244742),(1677,76171477238713925323776114),(1678,62126769504288),(1679,139102986379445),(1680,14765605011),(1681,139102986313901),(1682,129207784546474),(1684,1139547609688113266),(1685,1139547609688113333),(1687,10470162465),(1688,75263159357832243644145800),(1690,1121523865061097589),(1691,269894505384981744420605149194),(1692,968391028141899890),(1693,972895730300936330),(1694,114912589840528),(1695,119311374590104),(1696,98416425255046),(1697,1657386792527724609),(1698,66526292607008),(1699,8671010163816297185394),(1700,1035946125889290374),(1701,1139543208419590174),(1702,124259243802738),(1706,1040455772025569414),(1708,1121515066619011186),(1709,9150638968851158327395),(1710,1414190210337841178),(1712,11031603344631304355874),(1713,103375628089502813068115986),(1714,1117019163639873575),(1715,11437499272096421175334),(1716,1585329197416046624),(1717,9187577559522083528914),(1718,1581110),(1719,864777450520887329),(1721,12618117938602933084182),(1722,139101778190490),(1723,517973337956999210),(1724,8634112117639532363818),(1725,1121528813870399654),(1726,11585118260682304167978),(1728,13651113095330943262770),(1730,144),(1731,12617969311018801094687),(1732,9335174030110903435433),(1733,1657430223572795496),(1734,1753174),(1735,102265051004955),(1736,1080966175620202523),(1737,114852565067381536404766771),(1738,562985691509047338),(1739,131954280874033),(1740,1396146674501820438),(1741,138548935098401),(1742,12885549120),(1743,1572928),(1746,98967590600734),(1747,864790096045736000),(1748,122105677195626758332022818),(1749,1040455773099180166),(1750,109416420787241579843117086),(1751,108203325485551235583762470),(1752,61146921975065661993044060364001869858),(1753,1139539913509134509),(1754,886435798775146797732618633280),(1755,1585388572453232672),(1756,1139543212648366256),(1757,224308023312483),(1758,2312442300355490579888528234397719),(1759,517946396499173398),(1760,517972784979566618),(1761,7748434218219788238904),(1762,2312442301262406305528384630046738),(1763,1058466873074098291),(1764,1139539912703975539),(1766,53199082463666751790989448),(1767,1585329197147611168),(1770,1139543212715114672),(1771,1058466872469971101),(1772,120959836332171),(1774,1058466873141207154),(1775,13577348635934797389872),(1776,5436063761),(1777,1085494518957547689),(1778,1085466478122246174),(1779,1139543212648169641),(1781,13208337187767973437495),(1783,1121528814205984944),(1784,914332989407846546),(1785,1139547610761617589),(1790,9150666051479267508390),(1791,16106790942),(1792,9298276032309361516649),(1794,1139539913509404845),(1795,9002839832431151603742),(1797,1139547611097047154),(1798,819740354534367366),(1802,124806650757288),(1806,75264635128894884081246356),(1808,120959836577949),(1809,515037464498629473723766415390),(1810,129206710657163),(1812,56826413324833400894414988),(1815,1139547609755197624),(1816,968374535332282392),(1817,131951059410974),(1819,11437274089914821189654),(1823,11437499272096421175318),(1824,1121521114201645228),(1828,98967590600782),(1829,126456051646503),(1833,9187564043226314096808),(1834,11437373169657520111647),(1835,869298093987987513),(1837,139102651064474),(1838,11437373171306787553299),(1839,1121523315305357481),(1841,13356005721448725102651),(1847,91284894117785883143143462),(1848,8892375605650315198640),(1850,60150102410084754279964678472482504744),(1851,123617129618052973334986786),(1852,563012083009577008),(1856,9187564043226314358957),(1857,76171514199766513923522731),(1858,1121530463808970936),(1861,770184260119650354),(1865,9335137998015349203089),(1867,13577938677313427013662),(1868,3506368),(1869,921139219441970303187357696050),(1875,1630427866926506043),(1876,8117432186374928293921),(1877,1396182408629731369),(1878,7870342485614900700145815564681250),(1879,11437229051169768464411),(1881,262474119626695491017844785186),(1884,549957784193497929607120731413282958934050),(1888,1139543212648169648),(1891,864787894874734625),(1895,1085497268072161425),(1896,13429788193594314154028),(1897,1085494517279621265),(1899,103911432658976),(1900,1121523314298642585),(1901,108208011521560239841525790),(1902,487304290122605574901487157182466651111458),(1905,9150404801458388541468),(1907,16643981343),(1908,16912449567),(1910,13208332681419566997559),(1912,1121515067961442473),(1913,1121528813870096557),(1915,1058458625931436205),(1918,1121530462130839705),(1919,1139547609419391129),(1921,8892389092256384262289),(1922,1360192648165802022),(1924,9335137998015013822650),(1927,1121528813870317752),(1928,26296534905579585715617823),(1929,76472675437228434505547921),(1932,7859033637662647066764),(1934,76472675473257231524511897),(1935,86322065752142),(1936,1085494517749383337),(1937,65288783476248604570755222),(1940,65288783413198209518993543),(1941,7674566196924947456136),(1944,824242854582894622),(1946,1139526167331815457),(1947,869298093518168209),(1949,1121530463137374361),(1950,75263491412736369298186390),(1951,1121498023584800798),(1955,594245071879327059109264850984),(1956,1121528813870252141),(1957,8117432186925086769185),(1958,136352327729185),(1959,1116998272918429726),(1960,9335174030110903369933),(1963,13208386729564038815799),(1965,12987210451561975382044),(1966,9150666030035837517881),(1967,11142315362309506523184),(1968,1139535513248047272),(1969,1523770),(1971,94909975115782902760308856),(1977,96718677800160054364004384),(1978,64986551913254707258335368),(1979,85769490931740),(1980,15436669065),(1981,12618036865563303231567),(1982,1035927976699158551),(1983,136349643120718),(1986,1139547609419407541),(1987,1135043455740772441),(1988,138548934844494),(1990,1135039063197065294),(1991,869295894763380881),(1992,1116976274834137118),(1995,9335137998015013798060),(2002,864776895597092923),(2008,126449676247070),(2010,109412029908191688335450154),(2011,1612345298024603689),(2012,1121528813870227632),(2018,118761685704851),(2019,139104395829436),(2020,108203325485551235583762487),(2021,9298194926832661831741),(2027,4169360520860639100960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568089 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c45d81d30201 0x150408383711756 0x27c0f84101914e 0x24a457983fd01be) (w 0x190445d4107894e 0x2bcc08383eb017e 0x2fc5cd41079252 0xa3c01786d70dc2)) (q (w 0x4046cd805d020e 0xe9c65e888705f6 0x9c41e583351186 0x15c0b583a518ae) (w 0x14c00780351e6e 0x3fc614864880bb 0x129c2fe867305b2 0x20c425e869f014e))) (q (q (w 0x15041b886110f02 0x17445f816f1b36 0x221c46183a518ae 0x9c41e5833500a6) (w 0x32f40b58f3700ae 0x14e0078035074e 0x1c6432d405d877e 0x3fe4618a87199a)) (q (w 0x28ac2d18c1509d5 0x15f407f851718d2 0x2abc45e85f30ade 0x37c45440ff851e) (w 0x19cc2ee8ce30156 0x1e04418869f094e 0x150407f810786be 0x8ec1238d9b18ae)))) (q (q (q (w 0xe9c65e83970702 0x221c029835f006a 0x33ba07fc05d001e 0x2d467141098a2e) (w 0x2d604e8119053a 0x129c29584371179 0x159c29b81411a1e 0x2d9a085c7810fa6)) (q (w 0x37fc085410d813e 0x2d427a805f1482 0xac443835f074e 0x9dc1d283a318ae) (w 0x14c007816b1b4a 0x42e01a805d01fe 0x159c72d84f50139 0x2e243e9811b0282))) (q (q (w 0x221c1af8dff0f02 0xe941d18c570056 0x14c007816b1b4a 0x42c01a805d01fe) (w 0x15f202ec3a7197a 0x17404ecf9710c6 0x42c1478aaf117a 0x36941d283a318ae)) (q (w 0x3c1d38cbd01fe 0x2f5402ec05306be 0xa3c5de40ff801e 0x5cc62b8889112e) (w 0x42e44e83a7197a 0x8240f280031b99 0x1864124410f8bae 0x228c28b84ea829b))))) (q (q (q (q (w 0x16742d085b107d6 0x271405384a70ade 0x131444d8b1303a6 0x227c01a83a7197a) (w 0x14dc24a415382e6 0x1d045d58b330e2e 0x91c6cd8153113a 0x315c1af83970476)) (q (w 0x21420a9c173113e 0x2274687811b10b6 0x145402f810f029a 0xac19880b50212) (w 0x54c02b83a304ee 0xd41d3816b18ae 0x174029835f001e 0x2cea02ec3a501fe))) (q (q (w 0x127c17984eb0b46 0x2f5c32684c10a22 0x3fc02982470c92 0xd402e83a504fa) (w 0x290402f80b48213 0x15c1d1802b0662 0x17413e83a50212 0xe9c0b5805301fe)) (q (w 0x1772029c00f006a 0x150407c405d894e 0xa8c08588871186 0x193432785fd0bb6) (w 0x366c515805d0982 0x6f416a82d3058e 0x9f41e58393001e 0x14c0b580350656)))) (q (q (q (w 0x14dc24e84d6816b 0x230c0b988a281ff 0x2d428880ff1066 0xb1c6cd8a2b00ba) (w 0xd7c1c982d505a6 0x3c0b5827d0796 0x2d601a80530656 0x1760b9823100b9)) (q (w 0x230c2a08611020d 0xe9c02e8887115a 0xb1c5158d9b006a 0xf2c02ec39305aa) (w 0x14c195800f02d6 0x17207fc0b5006a 0x2d401a80530656 0xccc44d405d801e))) (q (q (w 0x129c16685bb020f 0x206c2af87e7113a 0x32f451582311146 0x315c05a8733074e) (w 0xcac0b988971112 0x3c6cd803500a6 0xb3408384d48213 0x157c3f3889d094e)) (q (w 0x32f411888a31036 0x225c4448c570e66 0x137a083cd9b02e6 0x42416581070176) (w 0x3c62b80b5074e 0x3ddc31d410780a6 0x33e42fe87811016 0x5cc02e810717aa)))))) (q (q (q (q (q (w 0x2d4399825700a6 0x1fc202ec0ff001e 0x4044e6830b0902 0x1a6434f88bb0cf6) (w 0x2eac308883102be 0xdc445388c30f02 0x2a7451541018a82 0x32f41b885410202)) (q (w 0xd419582b3074e 0x41e28b8efe8203 0x377c2b78dfd1175 0x1b8c33985fd0cb6) (w 0x32f4147802f0dc2 0x22ea084c8c3074e 0x2bc2fe8b231bbe 0xc2085c39319f2))) (q (q (w 0x42437081e105ae 0x202c40c810b005e 0x41c46187811036 0x22b40808d9b0726) (w 0x3fc12b805d110e 0xcac0de83a702d6 0x2d4399803500a6 0x3acc32d400f801e)) (q (w 0xe94007402f9d56 0x10e4466400f9b0a 0xd60bd858e8063 0x17a029c6451bb9) (w 0x17657984a71692 0x2d60d681ab147d 0x3fe044845d0101 0x20a080c57b0da5)))) (q (q (q (w 0x261c0b5805f00b6 0x3c0c68c93004e 0x1c1ff8814820f 0x20c02d8059008a) (w 0x310c08881170172 0x324c0718027020e 0x3c0b5818d130e 0x4260078c92820f)) (q (w 0x3c08480270319 0x23b466188408213 0x116c23786e317de 0x1c120892504ae) (w 0x3fc621811703fe 0x130450683e1008a 0x42407181110172 0x324c0838987031a))) (q (q (w 0x1142a5816b001e 0x38c08880b907c2 0x261c0c6810902d6 0x13a429540ff801e) (w 0x3fc28880550afe 0x4260078107031a 0x42e0078c010319 0x3d3427a83d117dd)) (q (w 0x13045068c350a2e 0x324c0c680ff0a22 0x12c2087c00f020e 0x2fc433a8a3b0ade) (w 0x1b745f7810f1a0e 0x15fc084810b0922 0x116c02a85171e9a 0x3fc28884c100be))))) (q (q (q (q (w 0x3c0838c93031a 0xb543358bf08213 0x15428b857f0212 0x41c0c680ff0a22) (w 0x1547104109801e 0x261c083857f0a22 0x43e007818d01fe 0x124465e810311a5)) (q (w 0x100c2d5810b03be 0xf443468d070b5e 0x2fbc4128a1d0cea 0x2fc435786e70f02) (w 0x4240b080b7021e 0x117422d8c35141a 0x17c7a684c100aa 0x13d42bf85170a22))) (q (q (w 0x6344c38c9301fe 0x156007816b020e 0x21040ae835f0c61 0x5ac0288bf50266) (w 0x14b207fcc93130e 0x2b52081c4a9025e 0x261c02a81031bb2 0x3a2c0274103801e)) (q (w 0x324c4c380511b3e 0x2b54486828f001e 0x28a027c00f00aa 0x2c1fe832904ea) (w 0x3234278811713d6 0x13c65e80e508be 0xb42a5805f02d6 0x1ab4649818d0c8a)))) (q (q (q (w 0x15456a81330206 0x254a027c00f130e 0x37c059864500be 0x634081854b009e) (w 0x13e0078c93130e 0x12a40978f3517dd 0x3042081c00f130e 0x40c56a81331aea)) (q (w 0x3c4c38055009e 0xa3c3ef8652809f 0x2fc0728cbd00ea 0xb404081ff022e) (w 0x15dc02f80450016 0x2dc05c8c351e26 0x4cc21e84391782 0x2b542a680510386))) (q (q (w 0x1540b581031822 0x24346498987031a 0xe82081c04f001e 0x1441f3815d016e) (w 0x41c29184ea820f 0xb40418081082e 0x10e478c805f008a 0x261c0c6816b00a2)) (q (w 0x41e361800f1926 0x152c322802d11d1 0x56c16382448213 0x2cc25480b10212) (w 0x1540b5810715aa 0x3c6498987031a 0x13c0818d6f0d86 0x13e02a800f130e))))))) (q (q (q (q (q (q (w 0x22f2058caff0089 0x1e8a081c8ad1a1e 0x37c0fe41078e1e 0x14407e80828213) (w 0x22c0ff811681fb 0x2bc4795408b8056 0x21e43228ad5005a 0x4d42538bc11602)) (q (w 0x261c0c6805502d6 0x42e027800f1926 0x43e05b838702ad 0xea4088c2ad06b9) (w 0x2b54098821d029b 0x70402c838b1c52 0x634027805502d6 0x42c0078c93130e))) (q (q (w 0x13c087814c82a7 0x9ec581414d82d6 0x1454018805e82bb 0x261c027818d0262) (w 0x2b1434e417b801e 0x18c4420843b0bfa 0x2bf47a6419d8cea 0x574506810b033a)) (q (w 0x54c005818d0056 0x3c0b589871926 0x42c60883e30cda 0x2e4754415d801e) (w 0xe3c0c68a170cda 0x20cc7a6419d930e 0x5ac7548c230a6e 0x6d6649818d0056)))) (q (q (q (w 0x11420b80fd0115 0x57460881b50172 0x5341af838f02f6 0x42c00481530016) (w 0x261c098810f1926 0x3c0b5804f031a 0x283407f810a8117 0x175435e40fd801e)) (q (w 0x165407e8f4d066e 0x2e40aa80450116 0x5ec0ae819d036a 0x5341af838f1822) (w 0x2c004810b1926 0x6344c38131021e 0x54c0b5804f001e 0x23b46738c108117))) (q (q (w 0x11bc0078987009e 0x20c12b827b141a 0x88c0268a731082 0x43c005802b0116) (w 0x634027816b0262 0x54c0078c93130e 0x3dd40ff89008017 0x43c0ac800d0056)) (q (w 0x2b5409680df0166 0x13c02a816b0016 0x3c6498987031a 0xa7c250400b82a6) (w 0x254c0158045001a 0x23a409680df0166 0x14402d8ad500be 0x261c64981530016))))) (q (q (q (q (w 0x154007816b031a 0x297c383400b809e 0x3e30c86d8801b 0x2962026c2c702ad) (w 0x28414d87c10156 0x1d44a7404f8356 0x182c1ed4055917a 0xc74516877506de)) (q (w 0xaec15f869e8117 0x1c345b5408b8116 0x2e614182e88143 0x29fa07ecbe901d5) (w 0xc3407fc9c11636 0x43e106860e8217 0x4b600b80190d01 0xfe01f80410581))) (q (q (w 0x27a020c1ef190d 0x4c66948a3d0b96 0x195a0a6c56f1571 0x74c77682e90506) (w 0x55639686ce82a7 0x32820abc46f1719 0x37fc358415986c6 0x2354205415d9f62)) (q (w 0x2a7c36789c11292 0x138c46880390032 0x5ee615883d0f92 0x4a0cec4250089) (w 0x6d639287350f1a 0x11cc55587bd12b1 0x1f1c3d98ae10a72 0x206c37486cf1382)))) (q (q (q (w 0x1be426584ce836f 0x6e602c8a811de6 0x70e4598fb1036d 0x3c8a0f0c671198d) (w 0x1bac4bc41e5865e 0x12044e041ff929a 0x87627e881e8413 0x30e2118c367097d)) (q (w 0x19142b5823b88de 0x351421142458a6e 0x35a46368954848f 0x92e27e81b68493) (w 0x146c33486191131 0x9de1e9895484eb 0x5ec27e88ef12fa 0xa7e12c8a7a853b))) (q (q (w 0x15d4151c70d0fc5 0xb1e62e8d128563 0x25ba165c28305c5 0x6f413f42d396ca) (w 0x25d464a88c90d36 0x385213fc61314d6 0x1e8a16acc83101e 0x2bdc68b42d98a06)) (q (w 0x26441b38a9085d7 0x3632176c9371212 0xbce05f80d7144e 0x44c01380a901dd) (w 0x280c5af40a98232 0x23ec7b9895681df 0xc6e493891112aa 0x24844698a1d1245)))))) (q (q (q (q (q (w 0x15b41af80ee8663 0x11b2077c46f10ee 0x2f7214fc741053e 0x56216ac61305aa) (w 0x12144ee43338622 0x302431e426f84de 0x1c2c3b0437b88ee 0x16142c386388703)) (q (w 0x306462882048707 0x8164b8857918a6 0x250c105861b0989 0x2d440e481db04aa) (w 0xe4603a891083b7 0xe4e238853d0ad5 0x1c3c1cac50516f5 0x1302187c393061e))) (q (q (w 0x64c02c84351e32 0x162c2a0883280b3 0x2d8a1cbc923111e 0x2c3c08d83a1849e) (w 0x1b8c263835f0a5e 0x3b3c04f80451532 0x11b21d1cbdf0c26 0x23544ab8b45058e)) (q (w 0xb1e03a806f1292 0x11b21dfc7410f2e 0x1d44ab83670742 0xe4477383a3077e) (w 0x1c2c3a843a19b0a 0x11dc41789208747 0xefe1d0891d1222 0x2cd21e8c477105d)))) (q (q (q (w 0x1e8c46880930cee 0x1c1c3878b450dfe 0x1bc03483631512 0xc4418a847d0902) (w 0x34744178b9704d6 0x252446a895507a7 0xefc1d0807512a2 0xefe1c98b6a8743)) (q (w 0x345c3de8cd315ed 0xc443e485391a26 0x1564688846d0d8a 0xf8627e83671a8a) (w 0x23544aa83e392ae 0x5142688d8d1292 0x2a4c57541459222 0x353417a8d4118a6))) (q (q (w 0xbd62bc8a270042 0x21cc0c981db0409 0xc5c7d2875b163e 0x29c4587874112ae) (w 0x15e44178ab707c2 0x98c4aa88d51292 0x244417a8d8d12a2 0x76e1d08075028a)) (q (w 0x23ec05381871b19 0x25540a2895103b6 0x367c1d0857900ea 0x61e03a8926828b) (w 0x30320edc1c91e09 0x15e436884a31a2a 0x5160be8144840b 0x196c2a2828915d1))))) (q (q (q (q (w 0x20643c088250cea 0x20c45a642f59036 0x14f433a87811966 0x367a18bc3d507b2) (w 0x2f3c39b4145828a 0x24841cb86cf013e 0x3e921d0c5370aee 0x193c12b8b0f00ea)) (q (w 0x27c5e785c7039a 0x20cc77443d58aee 0xf663a087171ece 0x5141d083d50b16) (w 0x11dc55243a18a6e 0xf564888921123a 0x22546c78fa50291 0xf5403a894911aa))) (q (q (w 0x242a0a4c5370742 0x47c54882ed1066 0x1d0455a87171dc6 0x1f4c6368ee685db) (w 0x15dc5e78d8d0f02 0x14545f343a1828a 0x26221eac3fd16da 0xf546c68c6d0492)) (q (w 0x28ca124c7810fa6 0x1e343e9831b1ad2 0x19141d082490f02 0x5f429b81490a9a) (w 0x1bfc2088a3a8293 0x97412c80371a32 0x2c3c2cc81df034e 0x2fc06780d505f2)))) (q (q (q (w 0x347c433835f1032 0x1b8440d8bc50566 0x12942638d8d073e 0x11201bc491093a) (w 0x2b4401b892d179e 0xde0a2857717be 0x162c1ec80751f11 0xde0a48145006e)) (q (w 0x250c003849d1b55 0x24b2124c697008a 0x2b4412483df179e 0x9262bb8bdf1906) (w 0x4cc29780310375 0xd9c1638b62873f 0x1d44a78957042a 0x92477387810f1a))) (q (q (w 0xdc1c885771652 0x27a201bc1450292 0x248448488a3051e 0x2f7c0dd8ad08493) (w 0xbb436d8d0a8377 0x1e043c6858b072e 0xb1e3a087170492 0x6ee2bb8bcf0375)) (q (w 0x2f427084690f5d 0x6ec6c68d4509fa 0xb1c5ef8ad10922 0x20f43e481490492) (w 0x51401b87410e2e 0x92603a831a817b 0x1e043c681490376 0x2a2163c145006e)))))))) (q (q (q (q (q (q (q (w 0x95c790848f0326 0x2c3c17d844d17c2 0x1a5c370835f156a 0xf7c26484c3098e) (w 0x2f7c6418ad1125a 0x1e3405e82c70492 0x5240a280370f02 0x24441e8891c806f)) (q (w 0x23541e989508153 0x3b9c05480751292 0x2c9201bc0370153 0xda05ec5850b0e) (w 0x140c5bd403782fa 0x5261c98b2b0f46 0x163201bc037030d 0x3312124cb0f06ea))) (q (q (w 0x212c08d842d1f6a 0xb1e2488215109e 0x47c1b2843102e1 0x2f020b8c7810f1a) (w 0x1b3c46885370236 0xc6e7d28d0e85db 0xdd603a894f1b1e 0xe861c88397828a)) (q (w 0x39429b8f7f0ad1 0x1e044548bc10fa6 0x2e541d080751e3e 0x2152072c037094e) (w 0x3924032846f1882 0x1c84641807514c6 0x3946c683970a9a 0xf8a1cbc0370722)))) (q (q (q (w 0xe5c03a894911aa 0x3946c68391006e 0x6b46a640379dce 0x15344df82a50356) (w 0xccc68e40e5894e 0x1d6c10a8263172e 0x252446a894f12a2 0x5142c980750e82)) (q (w 0xdc1c882db1dce 0x2974215403782fa 0x36320a2c3fd15e2 0xdc1d543339152) (w 0xe5e2b78596806f 0x326c30286730bc6 0x95447343a18422 0xdc6cf43d1833e))) (q (q (w 0xf4e5a28d12806f 0x1d41eacb2f12ad 0x1d418d43d99332 0xdc2be8bdc8637) (w 0x253c6c7831a87c3 0xf841ba83908637 0x15c440b8d7686eb 0x1d44a7894d042a)) (q (w 0x2b44248881b1032 0xf841c883750a9a 0x272a1bac03717be 0x19cc02443e1904e) (w 0xf9e02f8bb687c7 0x202c281850915b5 0x2cac2818ada87fb 0x2f423b86eb1ad2))))) (q (q (q (q (w 0x102e14981d487ff 0x1a72054c3750151 0x14f42134375884e 0x317434f869d062a) (w 0x60c1b386f108da 0x3b9c03a88d512ae 0x20c43c6862d0bbe 0x104605483910f02)) (q (w 0x140c28488e10d1d 0x2c1440588251062 0x24642d886750f02 0x232c490891d1246) (w 0xffc4ab4417922a 0x262c3c087d31016 0xffe2ef897f1322 0x105c1ff8b2f132d))) (q (q (w 0xffe0548411006e 0x1c543018267090d 0x2bdc0a4879b01f2 0x1d843b1875d0f32) (w 0x110c38a40f98ebe 0xddc5d8850311ca 0x1b6c0e783310d1e 0x3e414a82db060e)) (q (w 0x3174206865b0132 0x20943f388190ff2 0x9ac31687971406 0x20f451d87811036) (w 0x303c20b87410cea 0x248448d89231232 0x3ba204cc9151196 0x18142f140f98152)))) (q (q (q (w 0x75455442118422 0x2abc09381250512 0x23bc4b78a8d1a1e 0x9ac3fc82111306) (w 0xd9c4be89830ae2 0x2a41ff809901f2 0xc541ba41d5806e 0x2ad4418853d0622)) (q (w 0xd9c3c0846d0d8a 0x68c5ff426791c6 0x343c5578127024a 0x1a742c3823504ce) (w 0x2ad44188311062a 0x1e4008878108da 0x41a14ac3670c5a 0x240c47f88c7081a))) (q (q (w 0xc4418a8c9b120a 0x1f9c29e8539060e 0x2ad413388251062 0xd9c3c0881b0d8a) (w 0x75433a82950cea 0xffc04c862d01f2 0x3e1a07cc0370152 0x75627a858117ce)) (q (w 0x7560ea86eb12ad 0x2fc24884f509dd 0x1b5c32f8635083a 0x754485828f060e) (w 0x15c47008b4f07d6 0x25fc4c889851316 0x20643f38781104a 0x2c8458541d59036)))))) (q (q (q (q (q (w 0x262455e8ccf0bfe 0x25bc477897d1306 0x99e3c088311016 0xa564c088e30c65) (w 0x25e47a385710819 0x14e411a82950c62 0x3174362869d0a7a 0x1bc40f782670cea)) (q (w 0x1f9c0ea836708da 0x206c3c688251062 0xdc04c80f90f02 0xb0204cc3ff0152) (w 0x3a6c19e85e31da2 0xd8c38788071042 0x2a640d881906c2 0x2a40f981e91161))) (q (q (w 0x3e62b88ab514e2 0x112a0eac03d0e15 0xebc6ef863d046e 0x7a62d88311062a) (w 0x2b8c048828916d1 0x2646cf423791a2 0x14bc29b88328133 0x28ec32d8491067e)) (q (w 0x46c40d88190cea 0x242406b827684cf 0x12442718d8c84ef 0x14dc2978bc102ce) (w 0x46c03c8cf70ad2 0x20f43e487810fa6 0xc1c0b3847e852b 0x272c2bd43319206)))) (q (q (q (w 0x121a19eccbd014e 0x13841b183f101f6 0x12443db87071ef6 0xc5429788c7168a) (w 0x112406b80d50622 0x319c0aa82d30a6e 0x363427e8d4518da 0x46c14a8331067a)) (q (w 0x1e0441287d30f1a 0xdc316883d0f92 0x304c5f140d58132 0x3e1c67b857b10f2) (w 0x14dc2a386cf0da6 0x3ee2538bc11602 0x14bc2488f7b12ad 0x36342c08c6d0a6e))) (q (q (w 0x1e043e9811b01f6 0x22944bf883d0f92 0xe44773811f01aa 0x227a06ac0370132) (w 0x2f0463985371eb6 0x3ee3c087d3094e 0x13f414ac16718cd 0x3b9c08f80fb1b1a)) (q (w 0x35404c811b0722 0x190c02384d281f7 0x37c0518a0b0326 0x129c5e088a90d5a) (w 0x16047c38cf710c2 0x25fc40f826f09ea 0x3ec452898b12e6 0x47c773878101aa))))) (q (q (q (q (w 0x46c04c80370722 0x22a40748078808f 0x1b8c3308f0881ab 0xcca07dc6131532) (w 0x7a2137c0bf01ae 0x27544a6894911aa 0x1e344cc807518d6 0xf320f4c7811016)) (q (w 0xf32198c613184a 0x2bfc04f848d17d6 0xf5c2a14333894e 0xc542438d170492) (w 0x31b40aa84490622 0x1f3c03c8cf71a8a 0x33c58a870d0f76 0x5403483331b1a))) (q (q (w 0x25544a488d500ca 0x234403a87d3017e 0x3b9a124c62d0f02 0x2b8a0f4c5df03d2) (w 0x35345a4828315da 0x27c0f4857b087e 0x129c57f884b0096 0x12e46880bf1152)) (q (w 0x26cc5b5842f16fd 0x260c4c4806b0e1a 0x25bc477897d12aa 0x135415281aa8667) (w 0xb4c40f89988357 0x1e044128cf703fe 0x1ed40f483330146 0x3634067883d002a)))) (q (q (q (w 0x3ba446882490096 0x11c04c80371ec6 0x247427a86f68097 0x35c6c6833d15e6) (w 0x248448c88f711a6 0x28e05f8099006e 0x2fc405884370af5 0x15343fd84a7014e)) (q (w 0x3144518d8d1106 0x2fc484817101ae 0x2cac25a8bca83d3 0x31b43d7847b00d6) (w 0x351463681550892 0x33c47f88c7144a 0x1f4c19e8d8d1052 0x20f439a80150f92))) (q (q (w 0x1e043c680a303d2 0x264025804711a2 0x1334058406b806e 0xd7c0f884370bd2) (w 0x1b6c2bd809f1096 0x22a45798aff014a 0x2962538cbd014e 0x3df447f821d120d)) (q (w 0x1ac0528d8d1052 0x1e3404c80a303d2 0x20f439a80bf0f02 0x11c01b804b11a2) (w 0x15ec029805e80d7 0x129c0538af315fe 0x3144528d8d110a 0x248c485817101ae))))))) (q (q (q (q (q (q (w 0x12c46880bf00d6 0x11e0238099006e 0x27c69e80fb0a55 0x21fc4758ec113e2) (w 0x2df4198404b8c26 0x14dc65a4053894e 0x1ae6e78d6909ea 0x28e48484311569)) (q (w 0x2c5437f8d170f35 0x1e043c68c5d00d2 0x151c21e8100814b 0x3a406a88a31012) (w 0x236445486ad1782 0xa7206ac11b094e 0x47c06a8d8d02ce 0x161c34e40d58d86))) (q (q (w 0xdc06a40fb8b12 0x3560238f630132 0x24411580fb13c1 0x2d8c0f788310622) (w 0x1e0455a88d115c6 0xd9c16d8ee708da 0x11c04c8f6301aa 0x1b5c04a8b6081ab)) (q (w 0x232c3618553027a 0x1b9448880bf11ee 0x129c4548bc11602 0x234c04c8047006e) (w 0x5ea080c11b01aa 0x47e6c680d70e6e 0x234406a88f70202 0x2fc42a5888e8203)))) (q (q (q (w 0x13d402f84370466 0x2fc0628af310da 0xdc053857b0202 0x234c47b80470132) (w 0x35447b811f01aa 0x38c06f88088203 0x3b8c08d8c131152 0x5c47b984310af6)) (q (w 0xd9c55a8cbd014e 0x25f206fc7810f1a 0x37c6c688ef04ee 0x4041b38ab5100a) (w 0x26401b804701aa 0x3dcc5128294823f 0x1e043c6811b023e 0x2ad440280df1b1a))) (q (q (w 0x11c06a810106ce 0x1a9206fc0370132 0x2d8c46883110122 0x37c051843115c6) (w 0x2ad40f7883101f6 0x4041b3846d0f02 0x11e04c804701aa 0x304c0f88cdd09b1)) (q (w 0x2662538009159e 0x1e0437583fd1549 0x11e02381868147 0x2c6c685010479) (w 0x37e0be804681ab 0x184c6f3887f0981 0x24bc0b28c548203 0x249c6c6893709fa))))) (q (q (q (q (w 0x11c06f80370016 0x11e53c8f0e806f 0xbec1af8421136d 0x36e412b8a71161e) (w 0x1a4426040df93e6 0x47e30989f30c96 0x3a043e880471631 0x394a023c5c5039a)) (q (w 0x90c62086f318ee 0x143c60b41658b8a 0x17140b284c1039a 0x137c19786b882cb) (w 0x198c17c83aa82e3 0x7a63488044839b 0x25720ffc26d0779 0xc0c0ff421d8736))) (q (q (w 0x3edc054823683ff 0x15c43f387f901f2 0x23544a7881b04d6 0xdc351894d1292) (w 0x18542e788f08457 0x7f211bc64d0c9e 0x144c11040e781ce 0x10dc11241fd92da)) (q (w 0x14bc29889ef047b 0x3054276424983fa 0x9b67dc8c3f044a 0x1bca023c165008d) (w 0xc843388e0b19da 0xa563308b5a84ef 0x171406f8577008d 0x11445d780ee808f)))) (q (q (q (w 0x144c112809f1ea2 0x3c7a06fc18909ea 0x3be2e282491496 0x210c16882f104d9) (w 0x72410a875304ae 0x3bc2bb894f1af6 0x255c1b38ae71f12 0xbec42140df81be)) (q (w 0x3be63786f104ae 0x1e04023878d12ae 0x3d8c01b807501be 0x37e21e8c64808f) (w 0x3852101c2030449 0x3f147c281ad01be 0x173404f820318b6 0x3e1472440df8b96))) (q (q (w 0x37c101809f1c0a 0x2f9206fc5cb0b9a 0x392472086191296 0x10f42988c650d56) (w 0x8f4690420398ee 0x2d4c11f423d9f8a 0x8f446b843d0406 0x80e06f8a4b18ee)) (q (w 0x80c04f85130589 0x37e4a883d501be 0x189c37186251c91 0x254404f83e51dae) (w 0x15dc5e8857716a6 0x37e4a880df07aa 0x32142f48b531c91 0x26343498319125a)))))) (q (q (q (q (q (w 0x153460e86e10dc6 0xd7c1b38fa512ae 0x37c3c0878d18d6 0xdc023807512a2) (w 0x106c09840479ec6 0xf7c289877881bf 0x128c43e420387ba 0x77c42c8c19008a)) (q (w 0x25c4098891f0ee6 0x2d5411f8437087a 0x8f62bc8b5317a6 0x3c7a018c1330061) (w 0x8fe2538bc1172a 0x3ee43bd82571861 0xd9c5da80450ade 0x2b4414a8c7084db))) (q (q (w 0x8fc13683dd1946 0x85429b8f890e3a 0x253c13b895715ce 0x3e94504423f847a) (w 0x26a136c5370a9a 0xd7c2fe8c770b5e 0x32bc58886d91c92 0x33b427a826304da)) (q (w 0x255a136c6710262 0x8fc4a8826d0462 0x1d44a7894911aa 0x1a8c7b18047047a) (w 0x8e44ba4047806e 0x8c67848a951f2e 0x2b5a11cc49d16e9 0xb1c5d2423f8a26)))) (q (q (q (w 0x253c04f8c490ae2 0x6241188513044a 0xa241e9426d9222 0x11b41278d9516c6) (w 0x9b413bc95706ce 0x25244a6857d00de 0x206c40c88d51222 0x9b601b826b0ff2)) (q (w 0x13d4115816702f5 0xdc36181890462 0x9dc31689110afa 0x25241368d8d00de) (w 0x23420b3c91111aa 0xd8c5c881b30182 0x1bc034831306c2 0x21ac68e8b9710e6))) (q (q (w 0x1e3446a8949006e 0x59c4a889110f02 0x25141498d188183 0x362c08a85b50cb2) (w 0x1b842fe86731642 0xd8c7d2854d0dc6 0x1a4619835f06c2 0x98c5cb83d900de)) (q (w 0x59c4a880c11b1a 0x1e0440d880b1032 0x25344a4891111aa 0x200a060c04700ea) (w 0x2bac58080e901da 0x35aa076c4a71152 0x59e25386710836 0x353446b80990af5))))) (q (q (q (q (w 0x39c45480ed01d2 0x8dc4a7409982ce 0xd1c1dd821504ae 0x1cc4397877d0f1a) (w 0x236c33f40e79222 0x16c5f88085086e 0x2c409d801f0a96 0x5a405f8d4909e6)) (q (w 0x19442a84c101ce 0x255c1b380990236 0x1bd4448891102ce 0x106c232401f894e) (w 0x2442042c4a70ce2 0x25440428957165e 0x281a00fc037003e 0x188c4ae851b064e))) (q (q (w 0xc6c5aa81790a66 0x244403d81890af6 0x93c53d407b806e 0x255c1b3846d04b2) (w 0xb6c032885500f6 0x7c3a089111292 0x7e02380750182 0xbec1af88b91f49)) (q (w 0x244401b8d1d172e 0x7c4a883d512a2 0x7e06080751222 0x171408f857702c9) (w 0x1afc48989c6808f 0x26600f83aa80f7 0x224c289810d0449 0x196c32f86730922)))) (q (q (q (w 0x23ca060c56f0aee 0x6840d288e3163a 0x15cc10982a281cf 0x60c5de81d10cb6) (w 0xa3c46a894912ae 0x3ae2074c81b1032 0x2a9c6e0820d162a 0x206c3888eab1032)) (q (w 0x3c7433540ed851e 0xe640ca854d0dc2 0x3b408d8d8f1cb6 0x3146c6887301d2) (w 0x164c06b80cd01a6 0x2354488894912aa 0x3c7472440ed80ea 0x36141cc854d1e6e))) (q (q (w 0x654383822901d2 0xc045fc80170dfe 0x46c0928d8f0616 0x234436b82e90072) (w 0xa3c40d871101da 0x25544a4891111aa 0x343a00bc59300ea 0x14dc7c486e306be)) (q (w 0x21cc78f86cf00ba 0x100c03a8911129e 0x2bcc279811b09ea 0x3146c684a71152) (w 0x5c05f82f301ae 0x3a627e817a80bb 0x2c0427a85470ef1 0x363425382ed1782))))))))) (q (q (q (q (q (q (q (q (w 0x234408d8d8f01d2 0x5c02e807512aa 0x28ac61e84ec802f 0x363443983350a2e) (w 0xa3c05f80d7018a 0x7ac724405d9222 0xd0c1af83cb01ea 0x36141298f8f032e)) (q (w 0x38fc1748d8f05f6 0x2444147805d11a2 0x1c4440c871700ea 0x3b600b881b0e82) (w 0x3146c68a2f10e5 0x263a086c0bf01ae 0xaac10a81691342 0x2c045a480550236))) (q (q (w 0x80c4c9856f0af2 0xe9c25380a701be 0x3e3c72440df9222 0x36146058ceb066a) (w 0x5ec5e284f51056 0x1d408680df1b1a 0x5e6b6801701da 0x36ea06fc68716e1)) (q (w 0x8544ed82c10e1a 0x2232076c82d0ff2 0x2ff402285c71bc6 0x4ee2bc8205023f) (w 0x25c20b2c3dd0061 0x25a46e341838a3a 0x31a40c4c6690a36 0x93456583ca83a3)))) (q (q (q (w 0x58c167422b84ae 0x36341d38cbd01ae 0x251211bc0170016 0x22841e5426d8ce6) (w 0x9c0408cab029e 0x25242af89568103 0x1544cc807501ce 0xdfc1148e48829f)) (q (w 0x1bfc43987871e6e 0xa14146817302ee 0x1bc03488d506be 0x361403a8d0f198a) (w 0x53c36180af02c6 0x32f402a8237075a 0x45a0a7c3a7002e 0xa0c17d84d51a12))) (q (q (w 0xb40e482e905ce 0x10dc42980451832 0x330213bc579087a 0x21cc13b89f502ca) (w 0x36140b98177112a 0x15e406b816b00ea 0x2c6c6881b0e22 0x35542148f2882cb)) (q (w 0x361c1f587b10efe 0xbec26a8491038a 0x72417482e70506 0x2c7c0c180451832) (w 0x1f24388816516ae 0x35c0b5883d1036 0x15e40058d8d197a 0x8dc0a78017040a))))) (q (q (q (q (w 0x20478f414f874e 0x2254439842d119a 0x5dc13e8ed301da 0x1bc034828d02e6) (w 0x58c66280751b0a 0x53c11b816b0b26 0xe9c00b8cbd00aa 0x53c11b83a70276)) (q (w 0x153463a40179ec6 0x4ee03a8e4a8103 0xa3c6e0814f9d5e 0x15440d87111ada) (w 0xaa20b2c3a7002e 0x5ce0bc8a39095a 0x60e4af855f12fd 0xcfc2e080fb12e5))) (q (q (w 0x74c12f825b05d2 0x49c07381831ebe 0x3ee27f831c81cf 0x3a40208d7d0eee) (w 0x2efc4c58b1518ce 0xe9c1d680e711ce 0x1e044188055042a 0x1c5c3ad881b0e22)) (q (w 0x49408d80d70e82 0x20f439a806f1052 0x2045d3853081cf 0x96c2e041258a9a) (w 0xba46c8818384be 0x226c44b8f5f03a6 0x49c03780e7024a 0x35c4148a490236)))) (q (q (q (w 0x363402a82151ada 0x20f439a8165014e 0x1d043ad881b0e22 0xe9c2bd882d0ff2) (w 0x395c17340e7802e 0x8167af81d304ae 0x3b46b18cbf0865 0x8143df87ad0f4a)) (q (w 0xd7c00087050e06 0x1bc03481a3051a 0x58c03a8cc51a1e 0x39c0b58cbd01ae) (w 0x1d043e487110eb6 0x29c6c6883d1036 0x15400b857b074e 0x12dc24c40e782ca))) (q (q (w 0x9b2076c65f0cb6 0x392c17441658922 0xa3c0a7423780ea 0x5c0a7c81b0e22) (w 0x7ac4aa426d874e 0x1c1c1388eab1c92 0x3cdc17d82bb0796 0x8345a18d670332)) (q (w 0x21cc42a806906be 0x2a9c46a89491c96 0x9b403a80651712 0x1c441d38237018a) (w 0x7ae14780171036 0x9b64a48ead12a9 0x25441a0818313a1 0x1bc11b894d1292)))))) (q (q (q (q (q (w 0x46c093826f00ea 0x1d043ad881b0e22 0x2d9c02f8872824f 0x129c27a86cf0a6e) (w 0x2fc0628d8d15e6 0x49c03a88d11052 0xac202fc83d0e6a 0x7ac02f4127834a)) (q (w 0x17e00b80e7074e 0x34320c1c5090411 0x9ba02fc05f074e 0x16c418e41a58236) (w 0x49c3bb859d1f6e 0xb9c72e8285162a 0x253446a8e4b05d2 0x1c441d383ad1332))) (q (q (w 0x1bc03a881b0fce 0x5dc05d80d700d2 0x363400b80e70bbe 0xe9c02f8cbd0016) (w 0x2ef4092897e80bf 0x67c0e9895f14c2 0x3704147811b1d5e 0x1fe440d8711042a)) (q (w 0x3ea073c017105a 0x36340bd80e90ee2 0xa141738b4503de 0x392c46a8f5f014e) (w 0xe9c1d6894d046e 0x1d043ad881b0e22 0x39c0d2806f00ea 0x29c6c640fb802e)))) (q (q (q (w 0x39c07d882902ef 0x15ec1d3883d0e6a 0xdac55740e7802e 0x39c6b640fb8512) (w 0x206402e40e780aa 0x9b202ec0751036 0x2d0c1298d670576 0x1c440d08213041a)) (q (w 0xa3c40d8aa71712 0x5c0a7805d00ea 0xe9c0a788d1074e 0x1d4086405d802e) (w 0x2fc42f483cc821b 0x1b3c4e0853708de 0x2bcc25384f515fe 0xe9c086814f814e))) (q (q (w 0x5c06b8d8d017e 0x361413e8648821b 0x29c3568aeb0bd2 0x39220cfc11b074e) (w 0x2eec02185f100b2 0xa7427a882b032e 0x5c6338d85178a 0x67c08d8d8d00ea)) (q (w 0x17c073805d021a 0x17c02e810d11a2 0x10e1d38cbd01ce 0x8144a6405d8176) (w 0x58c687807506be 0x206c3a087110eb6 0x35c00b816b00aa 0xe9c65e800b1b1a))))) (q (q (q (q (w 0x58c02140bb8086 0xf2c1af834481cf 0xb9c09382fb1f6e 0x2524725827d1cba) (w 0x1c441d38d85129a 0x1bc034881b0fce 0x363406b816b00ea 0x39c1d38cbd0016)) (q (w 0x5c02e80bb0bbe 0x385200bc04300be 0x9e41398f6119f2 0x10e30982310096) (w 0x34c066890f07f1 0xa1c542404b81ae 0xba4037805d8522 0x1caa02fc81b0e22))) (q (q (w 0x3d8a05dc2e7056a 0x2ec1744017802e 0x2ee01c81d300de 0x5a2073c70d07dd) (w 0x2ee4e7876f0176 0x1c5c36b82fb0455 0xaac440410d8e82 0x58e46283a70bfa)) (q (w 0x22ec6d685710905 0x74c145878482d3 0x1f9c45d8dad0ae2 0x22dc41687f91036) (w 0xe120cfc215114e 0x11bc53241a58c26 0x2f41e741eb9b1a 0x13dc23b8d6907e6)))) (q (q (q (w 0x5bc0d240bd89f6 0x45c7bc84f0834b 0x3dc05e88651b1a 0x22ec45986eb09ea) (w 0x202c41e8a030f6a 0x3de17d80bf0f02 0xc3438083e710c9 0x230c112807a840b)) (q (w 0x2dea102c2fb040a 0x3642d7870d08c6 0x8146c68e5d1bd6 0x22fc5fe81a5118a) (w 0x22dc2be85df01ee 0x280c459806d114e 0x206c40c87e7107a 0xbec14782e9017e))) (q (q (w 0x22b43a0876f1ace 0x3de00b88bb03a6 0x2b4a102cdff14ad 0x2f0c54942098952) (w 0x10f429585310922 0x84e4ec82090f72 0xa3c10284751b1a 0x13d440d8819115a)) (q (w 0x22fc6b485370dd6 0x5c459883d1406 0x3047028da48457 0x1d1c27640c19a56) (w 0x2f0c2d6426d8952 0x100c0118d3b0922 0x21745fa826d0ee6 0x8e40d88190182))))))) (q (q (q (q (q (q (w 0xba4634810d037d 0x22dc27f8aa310ca 0x1dbc41e87b5114e 0x13d43c0880b0e82) (w 0x3040118d8c8183 0x13d429b822b1cbe 0x22fc6ff86eb1ad2 0x280c456828f01ee)) (q (w 0x8e00b88b3107a 0x15bc7b0832d0cb5 0x1b3a060c863034a 0x1f8457b87a10966) (w 0x2a1c380865b0ae6 0x206445b88c31656 0x280c46283931036 0xf0c5c141a5907a))) (q (q (w 0x196c3398e851422 0x2a3c2e28e530ade 0x206401180c1034a 0x22b4459828f1036) (w 0xe9c2ef80f70b26 0x18043874023802e 0x12e459287a30cf2 0x60c0e78c050cb6)) (q (w 0x29343758d690b62 0x22ec45f88c3051e 0x22dc45388ad1166 0x1e04405883d1406) (w 0x1fe440d88190fce 0x2aec6c040c1905a 0x30207bc94d12aa 0x60e0118055002e)))) (q (q (q (w 0x363427d812d0229 0x197c339849108ca 0x13d410c8c050cb6 0xa3c3758d69149a) (w 0x22b445988bb117e 0x20f450188b7114e 0x20b43fc881b1032 0x15400b8183034b)) (q (w 0x69406041838046 0x1ee460c839e8183 0x36344ec80b3134a 0x13d42bb820508ea) (w 0x22fc6b485370dd6 0x5c459883d1406 0x18bc5568636834b 0x56c0d282ef0b5e))) (q (q (w 0x14dc1af8143110e 0x35a41a1811b09ea 0x8546e0828f0dd6 0x22b445988bf1bfe) (w 0x280c2bb8055002e 0x202c3a08717107a 0x50e0c180230f02 0xa3c5578169033d)) (q (w 0x20b43fc881b1032 0xdb4090800c82d3 0xa3c5578dc106d2 0x46c10a8124801b) (w 0x522090c82d0ff2 0x231407d836f0e1e 0x3aac00688870242 0x2abc6e088a7116e))))) (q (q (q (q (w 0x1dbc41e8a03051e 0x300c729400d8e82 0x22cc0b4800d1186 0x1542bb8143115a) (w 0x3600b83a70046 0x202c03580bd1b19 0x1e0437587b51406 0x54c0e24023907a)) (q (w 0x1b472e812701b2 0x177c0e983f31dda 0x206c3f387410ede 0x3941048df080d7) (w 0x14dc6c68bc117e2 0x351427a847519ee 0x39646186eb0e2a 0x177c4598023117d))) (q (q (w 0x8e00b8b231176 0x1e1414683f50e19 0x29c05f856f05d2 0x1dbc03681d3029e) (w 0x48640d87e70e82 0x4846c68fb10495 0x229c45b88c30292 0x2c8c45d88b3115a)) (q (w 0x5c1d3883d1406 0x293c4348b668243 0x16bc2758c63044a 0x15bc3c2859d07d6) (w 0x1ac6c680a7094e 0x231440d87e70242 0xe9c45988ad0086 0x5c59188bb03a6)))) (q (q (q (w 0x26b438a40238046 0x10e00b80e50dd6 0x97c12d8d7d020d 0x1c5c29e84b9082a) (w 0x1bac38a862f1cf2 0x85445388b70e82 0x10c072c8c5117e 0x37fc00b88bf115a)) (q (w 0x10e00b80551166 0x10b44258af11561 0x15ec14b82c10bfa 0x85405384a70ade) (w 0x112083c82d0ff2 0x29045ed8da50ba6 0x212438e8cd504fa 0x31b423784790a6e))) (q (q (w 0x230c0838d8d1a8a 0x22cc1d3832302de 0x5c456883d1406 0x91408d8838820f) (w 0xb042168bf10d5a 0xe9c053856f0af6 0x20f450188ad042a 0x5c46287410e2e)) (q (w 0x1f840e382c08243 0x6dc57b846707e6 0x2cac6a284fd18da 0x2820a1c83d1406) (w 0x1b40db8e5d00e6 0x22dc45d8fb103a6 0xe4c3a0876f114e 0x286459883d1406)))))) (q (q (q (q (q (w 0x2843ed81631d4d 0x4846c681431186 0x22dc1d38107118a 0x20b43fc82151166) (w 0x10c050c017115a 0x22ac006802300aa 0x12f2006c017074e 0x84c45d41078a82)) (q (w 0x230c10280a31b1a 0x22fc37584f5116e 0x14dc40d88191166 0x1b0c2ef8dff0e2a) (w 0x28ac0b281f08147 0x15cc32f41218412 0x1e843d587e109b6 0x4846c680bd09f6))) (q (q (w 0x221c29f80a3066a 0x1ed427a88b7032a 0x1e04405883d1406 0x12e429b881b1032) (w 0x22fc3758dff0e2a 0x28e2ef80171166 0x65c3e68e331865 0x48645f88b7027a)) (q (w 0x251471f82bf0d05 0x13ac2788491017e 0xf6c3d5881d07d6 0x22dc09088870a7e) (w 0x1ed427a8781051e 0x12e43a0876f107a 0x363445f86eb0e2a 0x219427f850b0a1a)))) (q (q (q (w 0xa3c6ff86c30146 0x22cc45f86eb115a 0x2fea051c5df002e 0x34051885d032e) (w 0x28e00b88b31bfe 0x48600681991b09 0x3694652821507c5 0x48423a818f1cbe)) (q (w 0x1bac27a88ad0182 0x1c5429b88b3117e 0x28c02a80171bfe 0x37fc051805501ca) (w 0x28e00b88ad1166 0x854557880d0091 0x28c0114049851e 0x2cc4625869e8183))) (q (q (w 0x1e04418854106e2 0x28c060804281cb 0x28e53281768087 0x341e383c112e9) (w 0x325c08340c18086 0x9f40cb888710ba 0x4863c08831118a 0x2194461847508b1)) (q (w 0x2ff41e2807a8287 0x62c459407b89ea 0x1ec6c64149802e 0x21940a1814909fe) (w 0x3040908849118a 0x5c0068043115a 0x378442e407b8afa 0x484424807b032a))))) (q (q (q (q (w 0x3402188ad0182 0x33d2011c023002e 0x50c0a485c509ea 0x48442488c510ca) (w 0x3402188ad0182 0x1ee00b80231646 0x41c2378f491185 0x654443885d0c22)) (q (w 0x20c40118b2300f6 0x3406088c50f02 0x8e00b88ad0086 0x5c361819f1159) (w 0x11e41238d8d014e 0x341d381991092 0x22cc011857b00aa 0x1ee02180170646))) (q (q (w 0x29fc2378c1f1091 0x11d418680610316 0xc8c6a5807b10ca 0x5c459804302de) (w 0x212423c885c80c3 0x28a03dc199032a 0x13fc0bb40a3874e 0x21240cb88871662)) (q (w 0x21940b480a308f2 0x280c03088c500f6 0xe9c45688b3107a 0x15ec02a800d002e) (w 0x14dc0dd40618046 0x11e4123856b1b1a 0x22cc41e8a031092 0x219423a810a8147)))) (q (q (q (w 0x282053c27d0332 0x15400680a70146 0x352c19180610046 0x28600b804302de) (w 0x29c23a818b1091 0x1f6a051c8651186 0x7aa053c3a70aee 0x318c5278b190dda)) (q (w 0x219405185c5014e 0x22cc41e807b1406 0x184050800d002e 0x3632006c0430046) (w 0x74c76d40238016 0x22ec005881b0fce 0x402021c00d002e 0x203c6978057013a))) (q (q (w 0x5bc30982070102 0x3640734057801a 0x1b43da80930926 0x20f418b894518aa) (w 0x22b41478a871166 0x177c45d88b7114e 0x231431688c309fa 0x1b40934061802e)) (q (w 0x364050ceed00f7 0x22cc23d8c550126 0xe9c40d87c70fce 0x230c27e85df1176) (w 0x5c021805700c2 0x2b7a02bc00d0046 0xbec4328deb0cd2 0x359c07980619166)))))))) (q (q (q (q (w 0x22b4011800b1b92 0x28e00b88bb03a6 0x15bc5378e070a51 0x28c3388a1903c2) (w 0x1dbc45d83a703a6 0x3440d87e70e82 0x28e00b88bf00ae 0x16cc3868b0b0115)) (q (w 0x1cc6b38e5d0b6a 0x155401e81d31bd6 0x3ec46ff8b7f14ce 0x22dc45383ad1166) (w 0x20c43e986a31176 0x1f1c3a0876f0f02 0x20f43da881b0fce 0x22e46288bf0046))) (q (q (w 0x22c035c06b1165 0x5c45d88ad0146 0x22e02b800d0046 0x359c0798bfd00c1) (w 0x1d043b788ad0afa 0x74c011881b0fce 0x22ec00680570116 0x22b4011806b002e)) (q (w 0x15e00680171176 0x22b2030c5cf0089 0x1ae00b88bd02d2 0x2b2429780ab09a9) (w 0xe9c103847b0922 0x13f440d87c70af6 0x15c021806b1186 0x10e0068023002e)))) (q (q (w 0x8d41b78b0b0d31 0x16dc2dc8d190e1a 0x37ac776806d1afa 0x24c06c82151ebe) (w 0x2314459847b1ae6 0x22dc45383a70086 0x1e0441888bd1176 0x1f1c3a087170eb6)) (w 0x22b402b881b0fce 0x8c00b88c309fa 0x43801a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,1761313),(6,106115354779680),(7,9335174026811630264434),(9,29233222134314316329594321042099601097795785900042),(11,12953534495),(15,7084387494444835012639),(16,1058472920454586482),(17,704545),(18,8486475169634681413782),(23,33800682143498843958459825928895316611495287423010),(24,112713364906123),(25,9187564034427402395801),(26,911200040096166703921396899873),(27,136352328269855),(31,58830448975883),(32,166030081343529),(33,1117019164378611767),(34,14228750536),(35,9335174030110902853747),(36,9335043356444154355767),(37,193140409412957761349448032266),(38,54710497992602620552970380),(39,626459624078972236524669714566),(41,626472622171607642006491365490),(42,1917034),(43,1058472369222795319),(44,8892109852585537773713),(46,284758551490908695319070179334),(47,2332742053813523996023376488685590),(48,1121528814004502732),(60,126456119214201),(61,4206335084797406363654),(62,1117010360835227670),(63,8892199941622528671777),(64,139104060186781),(66,1139547610359193714),(71,708186330525489717430808944659),(76,864793387398856735),(77,4169450606597081890848),(78,626470506329873212144430162035),(79,16980353224),(80,7261384920476589719399252239728646),(82,2535600812171509585255225205342214),(84,33067857354168633469377840186987115144480955891746),(86,1139547605325471858),(87,9335133493863415980146),(88,968390482211733654),(90,76171477031510404481728626),(92,1396214294466838550),(93,1072090532207288853195393327126),(94,61151628041264717849776154434299617312),(99,35737886261265),(106,4464621016031213133857),(111,1121513417552896114),(114,9187307279762229297181),(116,544983385815375894),(118,111838108831314865306353682),(119,53174231615183741004809050659593084960),(121,93695994037013331371630617),(122,9187347846800874930321),(123,916151800548438076766691115058),(124,33067857354168633469377841093755266830647962124320),(125,563013182521040949),(126,68312241727916948677771378),(127,8892123343588780605472),(129,1053944571412856858),(131,1711436585125765149),(132,1035946122064060530),(134,477893214373904897446362013718),(135,307042076882487431396084637739),(136,465521978768795551508016021619),(138,2332724718724998253256490438705158),(143,72846451641951824230400114),(145,63473070155292609173970966),(146,109417121596906287424954410),(147,4206335084793312657414),(149,34457485285851971472023562),(150,63229100089351),(152,1139547610426310770),(155,128655411044499),(157,126456051327007),(162,5132046386646207308121320438808690),(165,108208048433061136637419590),(166,1612416774937829446),(168,7674696811760307019912),(169,886458763679773548575596142614),(170,9334597485234819104800),(171,596758430023418982762189094944),(172,3367551376800496292247190837712636264982069282),(174,72544035075516254988255254),(175,127001244287006),(177,76171514168239664713801758),(179,1139547611097391218),(182,16174817457),(183,139104395567159),(184,1121523862712033394),(185,76473745587089785239273586),(186,86446091993499562355712026),(188,1139547610090717298),(189,396364598112149526),(191,1139547611097038878),(192,10470228001),(194,1139543210903052318),(195,12885426207),(196,616566986015765827375953289331),(198,12886147105),(205,515041091276016255618669183112),(206,128107668996300),(211,91819019944070),(212,94018043199622),(213,70730499366684499979059314),(214,124804368777350),(215,111234457600773039487164461),(216,18943669410322057190275958781503733794),(217,14905419600110310195234),(218,4784070647042639330752900292227786498428289034),(219,309519467896949264999437090848),(220,616566985867926131068355354738),(225,569490201209445940768171884574),(226,47834259308566),(227,194621209362531),(230,606659232874486959907605233778),(231,13208413748962376736809),(232,616566986015765825725276561523),(234,1823999083052941318),(235,91284746525816695933976616),(237,1360192651790262314),(241,9335174015815440072885),(242,75263602079690012673384598),(244,1139547611365736648),(251,9187564045975429071030),(253,15436406921),(254,76171514199764863985311859),(255,11806425149669825126432),(256,72543223887198110849573004),(257,1121523315238314098),(259,139104395960353),(264,13356005718149585920045),(268,13355924648407215857675),(269,10994736881380184383498),(270,76473745420448901505458290),(272,76171514199764863985320051),(274,136903762043084),(275,128654404575370),(280,1139543212648317114),(281,562998336295469085),(283,93700237342093039540363286),(284,1121522765482598600),(285,9298244509318174548049),(286,1121525515335164018),(287,9298280541962410467443),(289,1121528813870252205),(292,623997044324491785663742689395),(298,1360149214235279398),(307,4612231017210795483163),(308,74962256289195862197280801),(309,3408064),(311,693617018469081111),(314,9335174026811428511858),(319,5132063720829809807808135462887539),(320,544971292731113504),(331,1630362445917470779),(332,11289920815357093109778),(335,2535583481010959707039811879911456),(336,102816485367922),(338,128657626120331),(339,134152969150578),(342,819754100241612915),(343,837768498751094899),(347,9150666050926558060576),(350,562998336295403549),(352,58830449360938),(353,63140865398124028221031242144504447048),(357,1396214294534086694),(358,9150643533480057020530),(362,5132063720829809758265239684751475),(364,15053088154683460649032),(368,2398324453952643661847),(370,16926990841650492131721238),(373,309515236398254127074913951778),(378,170161290366662390399930133713422089781282),(391,479138343840552070405467397469908809023513),(395,309521584070644009649606156365),(400,9187564043223428407410),(401,139104932995265),(402,8892371075658583056529),(408,626472622171607642006491906256),(423,1139545409993547963),(424,1441214007528095800),(445,560846487607681651635397153485181340106784),(446,9298240006267967348906),(448,1382623778508455942),(449,202317723639856),(457,1585335793613381664),(458,1010265462141132813510994296857),(459,134152364900451),(464,940943844211168035737010921517),(465,1346594981489491974),(475,1441187618913452080),(476,1441187618913452064),(477,1441187618913386528),(478,1441187618644951072),(479,1010265462141132819009291018272),(484,117659959230487),(488,1360219033223643171),(496,76473450479681260552118304),(500,1139543212648243404),(508,12027664488512367419398),(509,12027736546106405347334),(512,34155106238985175625367582),(515,120960037904523),(517,2332732150293357327472211335110666),(524,62129386946608),(545,1630361895557537869),(546,9187537018878160076914),(554,1139531665762771132),(555,923349534779777160),(559,55315034689386229911437448),(566,562985691509030944),(570,136349643120670),(573,12618608874393092939858),(581,9187564045973415370897),(589,1522279351851835410),(593,14295916658),(595,14430134386),(597,1017931725836279922),(598,14161174642),(599,963886882650996851),(605,120960708993171),(606,14020088505352482938909),(608,132505379938449),(616,1085496718316462194),(618,124258908258418),(624,1540279456911474758),(625,1540279456911474710),(626,1540279456911376406),(627,1540278906820018198),(636,9335151492319476555933),(643,35737819283481),(655,75264524642103368145567896),(656,61147023387106425884889307076400316450),(659,1139540461721452699),(660,57181517660198),(665,9335174030107010637969),(669,1837523629790265373),(674,517967839459205205),(679,1121531011081502901),(682,1585335794150318160),(683,128654740119690),(685,4243233078744013463607),(686,4868347791147642144683789977378842),(693,193520221159456),(698,194621209395299),(699,15705333875),(700,129208120270962),(701,15705358563),(702,15436898419),(710,30225064149929771279835154),(712,9150666030035836862494),(735,15053047625036465766440),(737,891425031574052344718489354278),(748,1080992019110232232),(750,134154512908402),(758,1139531665628430507),(764,9187577556224219463794),(765,26297162157928486757777430),(774,277331515939561726010775109666),(779,1099002567986659442),(782,1058458625931321514),(785,9335174030109561127026),(787,9335174029561348718773),(788,41875732783973988881666786822137716850),(789,9298240006267967209642),(796,1657386792527921200),(799,120960373448861),(802,14832697501),(814,276899572657911084732245871725231149004965029429477410),(817,134705409581170),(818,75263602214811197378969750),(819,124808731189362),(820,136903761952921),(823,842271545871089778),(824,139104933027954),(832,517972787932479526),(834,139104664330354),(835,136905641074802),(836,1693419988130136120),(837,1693419987324829752),(839,1693419988130267192),(842,129206845006024),(843,1139543210299138205),(844,1711436585126035516),(846,1711436585663037500),(847,1711436585662906428),(848,1135043461982617780),(851,139103053611165),(852,9150449851747977658398),(853,1062974317032202355),(854,118211057238130),(858,114912522731674),(864,76473745627647470988599449),(870,170161290326085189071339062072786997805090),(871,6174736416),(872,124259109388402),(873,9298276030116244635762),(875,30790016974870),(876,1139547610761887858),(877,11806461178467179749408),(884,424),(885,62128313196576),(886,9187564043225575850098),(887,544983387359035417),(888,11806479192865622130720),(889,9187564043223227007144),(892,9187564043225643262066),(893,96723363592960381536174110),(894,70730646814484068185931814),(895,1751918947952836614),(896,13651153631026661179442),(898,1787947744971800582),(899,14315123789751604543522),(900,2312442300355490579888528234397714),(901,1823976541990764550),(902,1841990940500246534),(903,15089887040847405711394),(904,3449143),(905,4169450592853186543648),(906,6174670880),(907,3547451),(909,277330306866150144393750085666),(910,128657626144882),(913,3449113),(915,3547417),(919,3383583),(925,3318049),(926,14647165183078376472610),(927,3991996744684384869592983271290146467577380898),(928,432),(929,3187043),(930,50180425894264476946820392258879422498),(932,3186987),(934,121510330515570),(938,1139534964968824946),(939,52174227224088951577941800193437548550),(940,3481903),(941,3547439),(946,3383607),(947,30790016876566),(948,37783101309053562094321696),(951,3547447),(956,8523368657785053610098),(960,413),(961,66528238829624),(962,1612345298024710199),(964,1044962122311057585),(965,9335110968719057592490),(967,86322065752122),(969,35738154893360),(971,3547457),(974,3318087),(975,3318099),(977,1837523629186318408),(983,1116998272918601785),(984,136353804386393),(985,3481935),(986,3514703),(988,80273610948638),(994,3383639),(995,3449175),(996,3514711),(1000,9187564043226314383574),(1002,616566985867709920896671514656),(1003,7453178208505624264726),(1004,4169450600000951689248),(1005,76171514199766513923932342),(1006,931039717331005828323848421448),(1010,3383655),(1011,3449191),(1016,309519165997517732022256468002),(1019,3383659),(1020,3416427),(1022,3481963),(1024,7708108006276379231926934898696224),(1026,1116998272919207993),(1031,139104060407989),(1032,1139522869333803122),(1036,3449203),(1037,420),(1041,9150580471538992431218),(1045,117657945448526),(1046,416),(1050,68727262249052),(1051,62128581705807),(1054,428),(1055,176477790928928),(1056,128655746220065),(1058,10201727009),(1059,75264524660114467851730974),(1061,139102315430088),(1062,75263048690874751508447377),(1063,139102315413658),(1064,1053960520640577650),(1067,121510599155912),(1068,1058472919313989746),(1071,124259646742642),(1075,139102986346675),(1079,614090803521092542702476001312),(1080,124259109585010),(1082,1121514514984001650),(1083,139102785249468),(1087,139104060350578),(1088,1080992561818869790),(1093,9298244509318241558704),(1094,8671014676762847412338),(1100,1139547610761724018),(1108,118207835979890),(1112,517972787999858726),(1116,9335174000970690699378),(1120,292766964819165209),(1126,111064097464474),(1128,17594266632214),(1131,80273610948686),(1134,16926990787607296603275286),(1142,563012083009585200),(1150,1035911480870232087),(1154,8634112154473641828406),(1158,105565598990369),(1163,9335174009766783688818),(1167,9187564045425673175154),(1170,98967926169768),(1172,118761685827698),(1178,70730646814484620961644594),(1181,139103052914721),(1182,9335174030111171772494),(1183,15435874335),(1184,1884262),(1185,98967590600871),(1186,63779392602162),(1187,126456051843111),(1196,1747451636638908488),(1197,1121523864255864985),(1200,9335174016363585175666),(1202,76473745587108476802629746),(1204,1085495068377948360),(1205,1134992873239355453),(1206,76171514199764863985188979),(1210,1139543212648005808),(1219,12886179873),(1225,75264155635162102235725938),(1226,1504264403250921542),(1228,1966192),(1230,2941249),(1231,1080990366620844071),(1233,136904366006386),(1235,9187519001731743850610),(1236,3449209),(1237,74962256289173871830507552),(1240,111063224967282),(1242,13872496542763753201751),(1243,1139543212648104124),(1244,36574286156372784414244886),(1245,9298244509318174482601),(1246,1396172513092231190),(1248,5906235424),(1249,11437499269896189689875),(1250,3481959),(1251,1049465171511795922),(1252,76473745650164368942637170),(1253,792358098593123057195991621664),(1255,3547423),(1256,1360143716006101034),(1257,76171514199764864320847987),(1258,1441214007528063008),(1259,124259243827314),(1263,19647073926779507122053142),(1264,282280554095039643588122443794),(1265,11437526296992653131814),(1267,4237642543515028428393852329292736487647182882),(1270,126457864577158),(1271,76171514199764863649734771),(1272,1085497266796888209),(1273,1139543212648366288),(1275,9187523502030754922520),(1276,1121520564580032626),(1277,1139543212648317130),(1278,71946777681972486200700469567958466566),(1279,1121528814205796521),(1280,851266649557827614),(1281,3514721),(1282,2892097),(1286,131954281152545),(1287,1585333595127021600),(1289,869298643206905886),(1290,11843201539279130247199),(1292,9335174026812032729202),(1293,1085494517749522601),(1294,563016481593032760),(1295,37480722140570882396266530),(1296,307042983687456028022492430370),(1299,1058472920454709362),(1300,3416445),(1304,1139547609419415666),(1306,136903627317395),(1307,623997044287575753677314777203),(1308,1139547610090455154),(1310,1139547610493419634),(1311,9298276030114096889970),(1312,1139543210634641553),(1313,8671014676764995158130),(1314,282276625491981290012196208671),(1315,61964384938171274156474513),(1318,1053905541636317214),(1319,1085473625149415454),(1320,74962256118053578664845344),(1321,118761685311602),(1322,134155586953330),(1326,626470506182407361891413753970),(1327,213860313481234),(1331,1540278906014588953),(1332,3481969),(1333,9335169526508390031475),(1336,35737886392352),(1338,1139547610761625714),(1339,1504313883555913798),(1342,9335169523759611019379),(1343,66527433523256),(1344,1121528812594897041),(1345,9335169526511208628397),(1346,32342455257716895141478406),(1347,1135043453391888414),(1349,83568722632727),(1351,9298280536463375671411),(1353,129207784136843),(1354,1139543212648317098),(1356,1139544862318485724),(1357,864791192133902366),(1360,1445686270402904086),(1361,55497297295264351977437296352259489815),(1362,66526628151328),(1365,103375628089503363965288518),(1367,58827899101234),(1370,35738154893344),(1375,1085496717980688557),(1376,1121511768487010418),(1377,13577366650333239574593),(1379,8855491060922825105507),(1380,8338874179505261527154),(1382,71032288009629259174928499),(1386,864771402066083873),(1387,9298280541962477576307),(1388,8634112159971199967296),(1390,1035926881885814886),(1393,32989308665882),(1394,129206710386827),(1397,128107534303346),(1399,139104060383445),(1401,118761685434482),(1402,139103993176218),(1403,1824026575273435208),(1404,50180385232885341968700090921890496518),(1405,1139534963089514610),(1407,118211594494102),(1408,14094540954),(1411,1135041810835865715),(1414,11806479192865420607517),(1415,35738154827808),(1416,1139547609687883890),(1418,222653386579986),(1419,13356005721448725102666),(1420,1121528813870252208),(1425,129208119345182),(1427,9298244509318241714380),(1429,1585333594590093344),(1430,126455716831366),(1432,68725382578205),(1436,517972787932512298),(1439,68725651472416),(1440,3221569574),(1441,14351814606019314769930),(1443,1657386792527716417),(1445,17530678889124769464139782),(1450,1121520564311597170),(1451,9335174026812368273522),(1452,1044962122311319752),(1453,1121530463808970968),(1454,120958829617266),(1461,1837523629521952844),(1463,7302553858654636807934968194465862),(1465,115462278439051),(1467,73752592536779443454320793),(1468,391856603189739542),(1469,123323420671525002253295648),(1471,12322934004626561294410),(1472,76171514199765411257778348),(1474,11806425149669825052697),(1475,123617277192009961460531234),(1477,1121498023584800846),(1478,596758433233301074223644999712),(1479,4132543599405718667321),(1481,544997681681326112),(1483,62126769537056),(1484,6825804264613263974432),(1486,1139535512979595432),(1487,1139544860908806301),(1488,9298240006267967611082),(1489,9335169523210190692467),(1492,76171182131333993711485042),(1493,563012083009683516),(1494,13577366650333239771215),(1496,309515236398254127075517857826),(1500,1139543212648267957),(1501,75264524574524632911257745),(1504,120960708722802),(1507,136904768463029),(1508,1058470171608981619),(1511,1085494518957662409),(1513,124257096065138),(1516,2908499),(1517,1085495067505336465),(1521,74962293205176722878677106),(1524,1017931725500735602),(1526,9335151504415446753448),(1529,129207381745803),(1530,129207381500043),(1531,111064097464459),(1534,132506923581645),(1535,247603725516224686323537100806),(1539,76473745654662473360932978),(1544,138551351017505),(1546,1135041810433212531),(1549,139103993176251),(1552,118211593429015),(1555,4612203994514123972650),(1558,2515303549404408924402198767779874),(1559,9297704011932350480414),(1562,12885540897),(1563,55616380669045303061651592),(1566,1666466566462398514),(1570,297137346941367964621597106216),(1571,1044962122311057576),(1574,1062978719843827884),(1575,1085496718383489169),(1577,1058473471284396146),(1578,463919145969901590),(1582,11806479223652350337056),(1583,1044962122311344342),(1587,693602726965411862),(1589,1441214007528095776),(1590,1585333595462623264),(1593,139102315061402),(1596,1139544860908806325),(1597,1139547609687875765),(1598,8855486620552029077654),(1599,108208048433055081739894822),(1600,9298280537012527595635),(1602,1139539913106366621),(1604,139102516559986),(1605,9187523510829668024489),(1606,65288746528717261354746001),(1607,75263602025646816876478609),(1608,864788446711185552),(1609,12886081569),(1611,132502963200081),(1613,14020088509751536082989),(1619,9334899240155291967536),(1620,963881381267652723),(1623,1139547609687761010),(1625,66526628208720),(1626,1058466873208397938),(1628,819738705199775883),(1630,1490998),(1632,1058470170803519626),(1633,129206643695786),(1634,58827831918618),(1638,14020088512500852293692),(1642,1139531664957284466),(1644,1139539913106628796),(1646,132506923409578),(1648,65288783476248604570755208),(1651,139101778436253),(1653,1121523315305160857),(1654,1121530463137489065),(1655,1139547609419292786),(1661,10994750418568285085706),(1664,35736879628313),(1667,126456722931745),(1670,12214255647),(1671,58827899101210),(1673,14315123796898967068706),(1675,14905419607257672720418),(1676,29922832695026112912244742),(1677,76171477238713925323776114),(1678,62126769504288),(1681,139102986313901),(1682,129207784546474),(1684,1139547609688113266),(1687,10470162465),(1688,75263159357832243644145800),(1690,1121523865061097589),(1691,269894505384981744420605149194),(1692,968391028141899890),(1695,119311374590104),(1696,98416425255046),(1697,1657386792527724609),(1698,66526292607008),(1699,8671010163816297185394),(1700,1035946125889290374),(1701,1139543208419590174),(1702,124259243802738),(1706,1040455772025569414),(1708,1121515066619011186),(1709,9150638968851158327395),(1710,1414190210337841178),(1712,11031603344631304355874),(1714,1117019163639873575),(1715,11437499272096421175334),(1723,517973337956999210),(1724,8634112117639532363818),(1725,1121528813870399654),(1726,11585118260682304167978),(1730,144),(1731,12617969311018801094687),(1732,9335174030110903435433),(1734,1753174),(1737,114852565067381536404766771),(1738,562985691509047338),(1739,131954280874033),(1740,1396146674501820438),(1742,12885549120),(1743,1572928),(1746,98967590600734),(1747,864790096045736000),(1748,122105677195626758332022818),(1749,1040455773099180166),(1750,109416420787241579843117086),(1751,108203325485551235583762470),(1752,61146921975065661993044060364001869858),(1753,1139539913509134509),(1754,886435798775146797732618633280),(1755,1585388572453232672),(1758,2312442300355490579888528234397719),(1759,517946396499173398),(1760,517972784979566618),(1761,7748434218219788238904),(1762,2312442301262406305528384630046738),(1763,1058466873074098291),(1764,1139539912703975539),(1770,1139543212715114672),(1771,1058466872469971101),(1778,1085466478122246174),(1781,13208337187767973437495),(1783,1121528814205984944),(1785,1139547610761617589),(1791,16106790942),(1798,819740354534367366),(1802,124806650757288),(1806,75264635128894884081246356),(1809,515037464498629473723766415390),(1810,129206710657163),(1815,1139547609755197624),(1816,968374535332282392),(1819,11437274089914821189654),(1828,98967590600782),(1829,126456051646503),(1833,9187564043226314096808),(1834,11437373169657520111647),(1837,139102651064474),(1841,13356005721448725102651),(1847,91284894117785883143143462),(1848,8892375605650315198640),(1850,60150102410084754279964678472482504744),(1851,123617129618052973334986786),(1852,563012083009577008),(1857,76171514199766513923522731),(1865,9335137998015349203089),(1867,13577938677313427013662),(1868,3506368),(1876,8117432186374928293921),(1877,1396182408629731369),(1884,549957784193497929607120731413282958934050),(1891,864787894874734625),(1895,1085497268072161425),(1897,1085494517279621265),(1900,1121523314298642585),(1902,487304290122605574901487157182466651111458),(1907,16643981343),(1910,13208332681419566997559),(1912,1121515067961442473),(1913,1121528813870096557),(1915,1058458625931436205),(1918,1121530462130839705),(1921,8892389092256384262289),(1922,1360192648165802022),(1927,1121528813870317752),(1928,26296534905579585715617823),(1944,824242854582894622),(1949,1121530463137374361),(1950,75263491412736369298186390),(1951,1121498023584800798),(1957,8117432186925086769185),(1958,136352327729185),(1959,1116998272918429726),(1963,13208386729564038815799),(1966,9150666030035837517881),(1967,11142315362309506523184),(1981,12618036865563303231567),(1982,1035927976699158551),(1983,136349643120718),(1988,138548934844494),(1990,1135039063197065294),(1992,1116976274834137118),(2008,126449676247070),(2011,1612345298024603689),(2019,139104395829436),(2020,108203325485551235583762487),(2021,9298194926832661831741),(2027,4169360520860639100960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568089 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae1d380af02e5 0x97c1e5835f0ead 0x3d7c039825704b6 0xf44328335042a) (w 0x22cc7d88b7f14ce 0x22ec45b816b117e 0x1d0438b875b117a 0x20f43da881b0f8e)) (q (w 0x22b402b800d0046 0xf2a045c043002e 0x37ac12b85af1116 0x299c43283351ebe) (w 0x22c19188b31f62 0x1d6c3e387e70086 0x15c45e87411036 0x5ac00b88ad1176))) (q (q (w 0x3ae2021c00d0046 0x644653873b04b6 0x22dc453813d1402 0x2064361802309fa) (w 0x50457140579036 0x994653408b828e 0x22c4438a0100ae 0x1dbc75588b3106e)) (q (w 0x164c1d687410dde 0x2c8c456828f0bbe 0x8c00b84fd0086 0x369202bc6c3001a) (w 0x184c04e8207101e 0x345d18057117e 0x5c46180431646 0x8341b7834280af)))) (q (q (q (w 0x1c5c40c8301005e 0x1d0440d8a1d0ede 0x15c4628a87051e 0x3401188c309fa) (w 0x177c45b88a70b26 0x5c0218b23115a 0x1b843498da4805f 0xeb45008c8501ea)) (q (w 0x7a435d40578d86 0x256c334808b8b96 0x15c0c0409d866a 0x372449d809d108a) (w 0x15e591800b02d6 0xf2c2d782570831 0x148204ec33512b6 0xfb40e5810d05fe))) (q (q (w 0x2a2c53380f31b7e 0xa3c453816b10ca 0x1f1c3a0876f1016 0x1e043e985551036) (w 0x152c6e340a38046 0x22cc6ff80a3013a 0x22b4005816b1426 0x27600b88bf1646)) (q (w 0x17dc35d84370cd1 0xd0c34f820b0ce6 0x12f41b883350bfa 0x28e44381810a82) (w 0x20c43a08717013a 0x2a3c14788c50f02 0x2c8c00688ad00ae 0x276021802f002e))))) (q (q (q (q (w 0x2a2c03f82fb1b7d 0x284c04e85c503a2 0x2314147800b0146 0xbc4568057151e) (w 0x1d0438b87811062 0x8c00b80431646 0xe4094402f801a 0x1c0439e84970e52)) (q (w 0x231454380fb1936 0x85445b88a7024a 0x206c40c87811062 0x46c461882d0ff2) (w 0x2abc755813f110e 0x1dbc02a828f1b82 0x15e01188c30e82 0xb7c564849100f9))) (q (q (w 0x19cc14b87830ade 0x4bc37085fd198a 0x4942a680810236 0x2c1d383ad1402) (w 0x20b43fc8055042a 0x15c01188c309fa 0x5c00688ad005e 0x504081407d8d86)) (q (w 0x369203fc017028e 0x286c0b7820719aa 0x1fc659846f1bfe 0x10c011807d110e) (w 0x22b401780571186 0x2aba03ec017001a 0x1fe1b783a10506 0x1b2c69b84791965)))) (q (q (q (w 0x71c14b85e7007e 0x1c1c39c87430322 0x2abc3778eab0e7a 0x20b43fc876f198a) (w 0x8c3a087171afa 0x13045ed403f842a 0x29fc6e185af0946 0x27613e83cb05f6)) (q (w 0x2dc160856f147d 0x28e298815b085a 0xbec14b86c70f05 0x293c51f83cb0ade) (w 0x2314461882d0ff2 0xcac0b683ca814f 0x28c08d8d0f014e 0x8ec65940a3842a))) (q (q (w 0x211405185370c8a 0x284c01f8283013a 0x22dc0b583ad027a 0x279c45f89bb09fa) (w 0x20c445388c500fe 0x154461859300ae 0x20b43fc87811016 0x325c659403f8046)) (q (w 0x34bc2a084bd04fa 0x279c45f803f110e 0x164c03e88c500fe 0x20c44058055114e) (w 0x8c41687f90f02 0x22b401780571186 0xfe0218017001a 0x602024c93b0091)))))) (q (q (q (q (q (w 0x17f444c80810a36 0x1ac098856f052e 0x22b402183230092 0x5c41687f900aa) (w 0x16bc74b4049801a 0x1f6c4058a8f188e 0x20b43fc82970ade 0x22b43c08163074e)) (q (w 0x32c1734057802e 0x1c3c0c881cb0612 0x1fc3f087e30e76 0xd403b8057038e) (w 0xa5c083856f0fb6 0x12446281631afa 0x229c2c983a7075a 0x22b402a8215116e))) (q (q (w 0x1dbc3c088311016 0x20b43fc87410e2e 0x340118017005e 0xe9c4558043007e) (w 0x55c507400d802e 0x1304198401789fa 0x184c43f8053094e 0x14dc2378cb2805f)) (q (w 0x19cc2d78a9913e6 0xd627e878314fe 0x1f941738c210f09 0x126a01fc1d30eca) (w 0x15d406884b717b2 0x3bb427284e10d12 0x1d944e287c9104a 0x271a021c76b0eda)))) (q (q (q (w 0x12635f86bb187a 0x3692029c0bd0dd5 0x3a02ac1e5191e 0x145c024400f8aa2) (w 0x86c04883a28093 0xec00a81a1045a 0x27446b382e305ce 0x98c1a8805783a6)) (q (w 0x25142d78d3480d7 0x13b41f584910b3e 0x1dbc17480bf09e2 0x1de40d87e70e82) (w 0x1afa03ec14b0bf1 0x18633480df00c2 0x89456b82390089 0x20600683aa80ff))) (q (q (w 0x18406f861513e1 0x2dda04ec87310aa 0x1a1c25185190e9a 0x5e50280168147) (w 0x272a053c39b1b49 0xd46174017802e 0x22c35f403589fa 0x1734645408b8cd2)) (q (w 0x2f61318638815f 0x1bca060c6691df9 0x19a47878ceb065e 0x1e043c680ee8197) (w 0x3be563897881cf 0x3ce0068037150d 0x36c207ac1a107a1 0x12ba080c5ff06ee))))) (q (q (q (q (w 0x31cc0ad84c90166 0x36dc36c41038a9a 0x1c4c3ca85fd1406 0x17f43ec410798d6) (w 0xd7c5888a750a6e 0x202c6d84107820e 0x2e5c3c082fd06ee 0x42e5c982631a3a)) (q (w 0x20c45d882c3167d 0x1e04240847d0606 0x98c4768d1d172e 0x1b32086c5ff1726) (w 0x41c459412188fa 0x552083c8af117e 0xa0c1cb412589fa 0xd7c2fe8aaf052e))) (q (q (w 0x11434286e10dba 0x4a67698a410d4e 0x4be107825913a1 0x7e404582250a3d) (w 0x394c3c4861f1b12 0x4fe2e285a903ee 0xee453883730e7d 0x206c3f387810f1a)) (q (w 0x50e1818edc8283 0xb9c1b9825d1b79 0x1e341dc8a7105c6 0x51e3a0876f0f02) (w 0x72c53f81f31681 0x103c55541498616 0x96468b871b0f3e 0x53e5c385be8297)))) (q (q (q (w 0x55e17d84f51e1d 0x35ea040c2db0101 0x13aa0adc1ad034e 0xb520b1c225093a) (w 0x5960068987040e 0x872080c2bb0201 0x245c76c8ced09f2 0x5a619486711172)) (q (w 0xa7a0b6c66509d9 0x7245a0417386ce 0x23e404c88aa82ef 0x367a0c0c081001a) (w 0x98c2004183801a 0x7c45f88b308ee 0x7e0c0800d0306 0x22bc00f8dff04d1))) (q (q (w 0x43a0c0c00d006e 0x15bc5a0854505ea 0xfac2d585a70392 0x1b4039811509c2) (w 0x106422785af0b7a 0x202c3e48263168e 0x1e0441e80d51966 0x229c45685df1646)) (q (w 0x22cc00688af116e 0x7c01184fd1bfe 0xc441b0879281ab 0x106430085bd0e8a) (w 0x1d641318b47042a 0x35442086e914d2 0x7c46180811bfe 0x22bc45b88a7115a))))))) (q (q (q (q (q (q (w 0x164c00680371166 0x3401b88bf0302 0x7ec5968ec681ab 0x7142488ae4821f) (w 0x13208ac02307e6 0x2fc17c82af0592 0x5ac549810f022a 0xca46838987186a)) (q (w 0x15f40408cbd031a 0x32a2026c00d15aa 0x85459c842d0266 0x2b54028804d1082) (w 0x341c48689870016 0x1a9c691404d801a 0x76451b89431d8e 0x146c33482f900b6))) (q (q (w 0x9c22f8117055e 0x261c0b5804d01c2 0x32f4006818d0652 0x13606a8081003e) (w 0x1764027829b1901 0x7ec015804505f2 0x2cc79e8c37109a 0x134002800901ba)) (q (w 0x634194898702d6 0x20400f8cbd001a 0x367461a400981aa 0x2d1a015c00d003e) (w 0x15bc42085f50bfa 0x3c142d0820b042a 0x3461a83f3121a 0x3c48b404d8046)))) (q (q (q (w 0x2b8c08d8ba8801f 0x1ecc5bf842d0506 0x1352027c3670dd2 0x13d424886bf029a) (w 0xbe405f8c55038a 0x43e37489c507e6 0x8c007804f1821 0x3042007c987031a)) (q (w 0x2abc6ca835f1172 0xa0c0078841042a 0x10b402681c9021e 0x2714004802b16fe) (w 0x1ba453487590f66 0x261c4868d070652 0x8c0068c35031a 0x354040801f197a))) (q (q (w 0x3e0068c928013 0xc4022402b803e 0x3b64194816b1e7a 0x28340048081197a) (w 0x7c4c3818d01aa 0x2332026c02b001a 0x18e42fe86ab087a 0x36ac2d582630b5e)) (q (w 0x2b5402682f70306 0x10143c0880b130e 0x240408cbd1db2 0x63401580d5141a) (w 0x13600f800b001a 0x2c17c80ab1599 0x32f406e8329130e 0x13e006818d0102))))) (q (q (q (q (w 0x904583885719b1 0x21c35c81c10c3a 0x349466185a50402 0x13c0e48f050416) (w 0x3cf4089804500b6 0x5ac02680dd0166 0x1ba43ac8329130e 0x240408cbd1db2)) (q (w 0x63401580d5141a 0xaba026c01f001a 0x38401382f908be 0x32f40b5800503be) (w 0x76c2d640058102 0x1344208577042a 0x1d6476c8005080a 0xac004800b0dd2))) (q (q (w 0xca4506890d130e 0x7c65e800d031a 0x32f2026c0d50102 0x2eb2027c081047a) (w 0x3c140e485ab0b5e 0x1ffc3fb875b1016 0x210410a8c11186a 0x21e006801f121a)) (q (w 0x15bc5e9803115a9 0x2c20280871cc6 0x24344c38081197a 0x7c00688411822) (w 0x204c38b83488157 0x95c35a86390236 0x16bc763808308ae 0x2434005816b16b2)))) (q (q (q (w 0xa0c013898700b6 0x63419480e105f2 0x20465e81df001a 0x1ae42d180868167) (w 0x24342b781cd052e 0x20465e818d0652 0x304450688410bfe 0x384059801f001a)) (q (w 0x8542ff80ab03be 0x37c022804f1082 0x1340b48c111db2 0x6344c3890d0652) (w 0x28340048081197a 0xac006801f01aa 0xd9c1758ccc8013 0x27c200fc46d18ba))) (q (q (w 0x36942fe8c8d15de 0x23141188a831b5a 0x229c456857d003e 0x117c6f288af116e) (w 0x22ac03c802701c2 0x9ac51487f90102 0x280c59587810f1a 0x22cc4618009107a)) (q (w 0x3632015c00d006e 0x11bc2608d451a72 0x379401580890012 0x1e401380e108be) (w 0xdc45588c30012 0x462015c081001a 0x171c5e7802d18be 0x369434b831f016e)))))) (q (q (q (q (q (w 0xc9413f8a6b0aee 0xdc00480811156 0xe74053404d801a 0x2cac00f88c5009a) (w 0x1e04501878d1062 0x229c45688c31d32 0xc9445988af116e 0x3401b88ab0056)) (q (w 0x231200fc0090102 0x22dc456808102e6 0x1360068037115e 0x2c3c53882b302b1) (w 0x1d6409482571bca 0x20413586e90ff2 0x22bc45b88a70012 0x57c10a8593001a))) (q (q (w 0x57c10a804d115a 0xdc01588ad003e 0x11d407f401f801a 0x3e444618a7104ae) (w 0x22bc004801f0057 0xaa00fc00d006e 0x22bc004801f0326 0x7e6c2800d006e)) (q (w 0x2a94367847105b1 0x9643878b2b0a76 0x2c3c5018311062a 0x229c4618e99156a) (w 0x22b44578365116e 0x221c00680371166 0x7e0068037003e 0x36c38f806d0001)))) (q (q (q (w 0x31543e48f7b0126 0x8c040800d1d32 0x230c03c84fd0022 0x22cc45380811156) (w 0xdc45d801f0046 0x7c0c680f1001a 0x95c7384001801a 0xd41db85af0aee)) (q (w 0x1e3400488af14fe 0xdc46184fd0f02 0x5dc6d54011801a 0x344208577042a) (w 0x15bc133402b8016 0x17f41148d5d189a 0x3cc18b869d0c1a 0xac2ef81651822))) (q (q (w 0xed41888315000a 0x230c316801105f6 0x22bc45b88a7115a 0x1c5c3c088310046) (w 0xc944c3800b0e82 0x3401b88ab1926 0x16a2002c0090102 0x16bc2bb802b03be)) (q (w 0xecc1d88a7f006a 0x22bc4568009000a 0x8c27e80811156 0x1600680371186) (w 0x25412c825d13c1 0x2abc68781b10572 0x1d140f68b408023 0x441b183610766))))) (q (q (q (q (w 0x1d043ad878314fe 0x2543854011842a 0x343c03680730e96 0xec418a81d7155e) (w 0x57c10a8011076a 0x230c04084fd000a 0x22bc45b88a7115a 0x1d043ad85930046)) (q (w 0x7c00680371166 0x3400f818d0002 0x1600680988003 0x145c019802502d9) (w 0x146cf40118652 0xad45104005801a 0x179c054842f155e 0x36b410a80f91f6e))) (q (q (w 0x8c411488bd149a 0x2431686c302fe 0x22dc45388ad0d46 0x1fe445d88b3115e) (w 0x1ba44e2800d04d6 0x38c4008401f8afa 0x964187401190ca 0x59a012c46d0de2)) (q (w 0x1e3401288c5003e 0x3a643c08d011406 0x22bc45b88a7115a 0x22ac00888b3001a) (w 0x2400080050102 0x2fd47988f3c8023 0x200456b8537008a 0x1bc417d8bc90cd2)))) (q (q (q (w 0xae10c840a804b 0x293407d8aaf0d02 0x221c0c98025117a 0xbec18780e510ca) (w 0x11b4378825904ba 0x15f400f88c506ce 0x22dc45388ad0012 0x1e3404088ab115e)) (q (w 0x1fe43c088310fa6 0x19c424800d04d6 0x22ec45980011f62 0x7e00280111b1a) (w 0x32bc310848b013d 0x96000800902fe 0x93427b8b8f0b3d 0x5cc0db86f10726))) (q (q (w 0x7c01288c508da 0x18b404080671092 0x22bc45b88ad0012 0x36347d888bb1166) (w 0x343c087d30f1a 0x1400886e9138a 0x7e1c983948023 0x240bf81850485)) (q (w 0x9407388c4804b 0x22b400080110012 0x96002800d115e 0x28f41218ef310ed) (w 0x1c7201bc5c502fe 0x2c6426086f90996 0xc8403388491bca 0x22ac45980251646)))))))) (q (q (q (q (q (q (q (w 0x240408011000a 0x2b5c5fb40058002 0x45fe8cc10cd2 0x30d2008c0090462) (w 0x34002802580ea 0x13e299817e809b 0x2b5c7988f3d0089 0x2ff40088669087a)) (q (w 0x634194857d02d6 0x324c0278081197a 0x1340068005130e 0x2aba008c0090002) (w 0x1a0407d82110056 0xd9c0088841149a 0x261c649804f118a 0x22bc45b88ad0012))) (q (q (w 0x1fe47d888bb1166 0x8c006804d04d6 0x582008c001000a 0x19a45e380b700b6) (w 0x3b647878c8112da 0x340c689870652 0x2040028cbd02d6 0x2400880470b8a)) (q (w 0x81c60340118002 0x6e419286f28057 0x534626404f8642 0x18430a8a81189e) (w 0x27141f9832901be 0x13c6838c350dd2 0x261c0408cbd031a 0x4006800f0022)))) (q (q (q (w 0x14011800902d6 0x379400e815080cf 0x2d540878f4b15aa 0x8c018854b17a6) (w 0x20465e818d0652 0x12244c3805b07ba 0x3461a800f0012 0x343c557811b0506)) (q (w 0xd9c03388410af6 0x13c683804d115e 0x37c1ee802b1822 0x634486832900c2) (w 0x32f40078011130e 0x34000800502d6 0x287a000c0090102 0x2cc44ab40058622))) (q (q (w 0xcec0004009912a 0x3e1d28000801b 0x2008c2a10001 0xe1c000401d8712) (w 0xc610f80008057 0x2026c2230001 0x4e4000404f8cde 0x1e609a800080cf)) (q (w 0x2040c3530001 0xe3c000408786ba 0x266006821a8113 0x2053c00d0531) (w 0xd5c00040a98752 0x2ce1ac80008157 0x206ac35b0001 0xd3400040db8696))))) (q (q (q (q (w 0x37e1c6800081bb 0x2070c38b0001 0x343c740e586aa 0x3ce5f9800081cf) (w 0x207ccc1b0001 0x31ec00040fb9362 0x43e5b9800081ff 0x2089c9f90001)) (q (w 0x18fc00041159be6 0x4667128000822f 0x2094c00d1cdd 0x2bec00041339582) (w 0x4e65ae8000826b 0x2d2a0a6cef70001 0x340954151801a 0x56678180008257))) (q (q (w 0x20afc4070001 0xd3c0004137826e 0x59625d800082c3 0x20b4cea90001) (w 0x36cc000416d973a 0x5de006870882e7 0x20c0cabf0001 0x2fb400041838d82)) (q (w 0x62e2558000830b 0x20c7c2a70001 0x3467d4191973e 0x65e6eb8000832b) (w 0x27f20cccce70001 0x34522419f801a 0x69e63c8000834b 0x3712000c1110001)))) (q (q (q (w 0x3405d4111801a 0x3600681468177 0x2240cc854d0bd9 0x24c482865e828f) (w 0x2d20d8c0cd0122 0x129c5f489d71a36 0x27c22a884a816b 0x2c4204fcaff0162)) (q (w 0xa920dbc0810a4a 0x129c05a86a110be 0x25f205ac9d714aa 0xa0445741bb9ab6) (w 0x1fbc5b741bf9156 0x4920e3cb430096 0x7364aa89270f5e 0x1eba0e8c1bf1185))) (q (q (w 0x1dbc72a819f00e2 0x6dc0bc407181ae 0x5446841b79472 0x76650a83b883af) (w 0x4e625688230271 0x1b5a0edc079130d 0x206c38882e311fa 0x78615b8d9e83bf)) (q (w 0x22fc4cf8f5d1ca9 0x9544e8894683d3 0x3c0f041eb84c6 0x23e47e4893083db) (w 0x26d20f8c92f126e 0x16c417485290caa 0x24bc49b80d703a6 0x1c443c08825115e)))))) (q (q (q (q (q (w 0x2a6c03541f39036 0x7cc0be88bb1186 0x206c3c687590e22 0x32f401187810dd2) (w 0x7de141808683e7 0x2be20fcc00f1b3d 0x94c0fdc001011a 0x1e340ff81eb0416)) (q (w 0x2e5c68e82bb06be 0x1ba43ac80f500de 0x1e0440582630706 0x80603a88fb03f2) (w 0x8b4102cd610251 0x74c4e881ff0413 0x177c10088bb1156 0x1ba43ac80f50f1a))) (q (q (w 0xe0c5cb8d1d0576 0x1e0440581f904c6 0x82c09681fa841b 0x22f40e989d103fe) (w 0x83410088bb1156 0x3d41af82bb0706 0x7e45cb8d1d04c6 0x1ba43c6880b0eb2)) (q (w 0x35840ca41fb8f02 0x2be45874195845e 0x7ee0fd89988403 0x7ae374875903d5) (w 0x3b2106c7490131 0x2a1438682870f86 0x17c0d880d301ae 0x74c61385b5042e)))) (q (q (q (w 0x24e44988db515b2 0x271449788cf1256 0x4044bf40ed8dd2 0xbf4171421192ee) (w 0x50c0a04213850e 0x3be0778981025e 0x2c4c380890205 0x36a2081c16b031a)) (q (w 0x1d645a08041162a 0x21a020c1d30dd2 0xa1c020820b06fa 0x395417482830522) (w 0x24bc467892b03a6 0x35c40d87110afa 0x10665e802302fa 0x6546a185630d31))) (q (q (w 0x9541d883030076 0x22bc0e9806b0426 0x229c45b88bb118a 0x283465e85df0082) (w 0x202c3c6826b1452 0x1c4437487590f02 0xfdc02e40419036 0x309c34085b505d2)) (q (w 0x24e44988db503a6 0x35c0be892f1256 0x1ba44e28cbd0046 0x1a0202ec81b0e22) (w 0x22ec45e81d31f62 0x40c020805d00d7 0x7ec5068cbd0046 0x37453e4141801e))))) (q (q (q (q (w 0x5042be8a950c26 0xa1c33c89348287 0x17c0d880d3150a 0x74c2dc8681185a) (w 0x233c49589311b6a 0x22bc497893711f2 0x206c40c86e9138a 0x6c6128828081a7)) (q (w 0xa4458a41fb9aca 0x260c4b18d1713c6 0x2354616421591c6 0x1a0445882198b0a) (w 0x1d644e88075042a 0x206c38882130dd2 0x25bc0dd865c842b 0x29c45878281045a))) (q (q (w 0x18b410a81a1049e 0x206c40c86e9138a 0xa4458a8d168377 0x257c4be89e30502) (w 0x7ec10981bb11be 0x7ee40d87110d86 0xd7c58780050771 0xb042fe844714fa)) (q (w 0x1e043c686c31aee 0x7ee0fd8d0c800b 0xd7c0fbc20b03ed 0x29340e9800505c6) (w 0x230c45e8a9b0d52 0x7ec45388bb1156 0x50c40d871101a6 0x160a0800f0d86)))) (q (q (q (w 0x2ff40bf80751279 0x2d0c3f741438302 0x79c02f82170b86 0x5bc3c28da7185a) (w 0x24ac4988ad903a6 0x22bc49788f9119e 0x1ba44e286c30c5a 0x3d5c10c868083f7)) (q (w 0x8560e98075129e 0x3d5c09785850cb9 0x93c4a78a710ae2 0x18b410a81a100ea) (w 0x1ba44e287590d46 0xca10ac81b1032 0x85449f4033866e 0x352a10accbd0d86))) (q (q (w 0x7ec10a88ab02de 0x3c00286a30286 0xb9a002c1410afa 0x84c1408d131686) (w 0x367c3d7894911aa 0x1a403a881b0e22 0x255400781d30287 0x10540a741fb80ea)) (q (w 0x79c50e868f042b 0x2b7433a83070db6 0x257c4be897f125e 0x1e3441281fb11be) (w 0x604002862d0f02 0x7ee007857d0282 0x1b6c34782150d11 0x856183878d104a))))))) (q (q (q (q (q (q (w 0x8661488a5f1165 0xdcc388870713c6 0x2ad40f3881b04b2 0x22bc6d281d3037e) (w 0x22ec46188c51536 0x140fd88a7116e 0x3c2be81410302 0xc0417141fb997a)) (q (w 0x23542c6421b850e 0x2a146bb8b41046a 0x25242b88291039e 0x1bc03a894f01ee) (w 0x1c4437489c50436 0x3b9c0e9881b1032 0xf45ff40f7927e 0x35dc160812d0c0a))) (q (q (w 0x2a141fa88b2807b 0x196c10d8291007a 0x29340e981cf0f0a 0x2a1c46188bd118a) (w 0x3dc45388b71176 0x206438886e9138a 0x7ec65e80f79036 0x89403b41fb800a)) (q (w 0xba417d80d71b1a 0x206c38881d305c6 0xfe40fa8e5480ef 0x1e142ce85c3081e) (w 0xfac63f41f583a6 0x89427684f1182a 0x74c05f80d71b1a 0xc0c6898200843b)))) (q (q (q (w 0x1ea40fa85831b3e 0x2c5438686ff0fe6 0x1bc351862d001e 0xa4403a875900d2) (w 0x8741738077050e 0x206c38886e9138a 0x24fc03b81a303a6 0x5040fd8bfd000a)) (q (w 0x2a8c6c642018afa 0x11bc38a89c100fe 0x36144598de5108e 0x1ed445b88a717fa) (w 0x140fd8201107a 0x2e0210ec57d0282 0xb9c17d8d851bca 0x174440d8711043a))) (q (q (w 0x80445d8da503a6 0x7ec002857d0302 0x2a1401e42018282 0x25415a8fb7007b) (w 0x71c46882e705d2 0x15c47ab8681081e 0x253c4ab894911aa 0x74c037807500d2)) (q (w 0x1ba44e286a30c5a 0x25649f881b0e22 0x17f4328848900fd 0x37942358d8d0bc2) (w 0x16bc6c288b31f62 0x22f45268f570f0a 0x27143fe80951176 0x7ec00282010dd2))))) (q (q (q (q (w 0x92002ccbd0282 0x71e0028095801e 0xd20fdc00f1a0d 0x8c461800f1536) (w 0x6343348bba8403 0x2ff40078c93130e 0x15f40c08da50402 0x2a1450e8c2c8403)) (q (w 0x2a6c17380d109ba 0x22dc453821b039e 0x206c38886e9138a 0x73e0e9868107ee) (w 0x86e45e855b1165 0x32f40e388bb0402 0x160a080050046 0x1adc17380bf18f9))) (q (q (w 0x6f40f1822505f6 0x67435d41418d26 0x395417d8e2f0d72 0x1c440e981411b1a) (w 0x3fe34980ff1036 0x2f443d85af0305 0x3fc4bc892f170a 0x7b408a85fd0c32)) (q (w 0x1e04405878d000a 0x70431540ff801e 0x26640f58d9e8283 0x15f407f81410416) (w 0x1c1a07fc00f000a 0x82412a4141841a 0x98c5cb89d50606 0x22fc45781d30307)))) (q (q (q (w 0x3fc45388b71176 0x1e3400282b3001e 0x177c37487590f02 0x103c02540ff997a) (w 0x189c15b80d2833b 0x17a0dec6c3003a 0x6842da80750096 0x3d5c2078585042e)) (q (w 0x74c34086e9138a 0x12c03481408097 0xc0c12a8383045a 0x98c5cb89d501ea) (w 0x1e04405878d01da 0x206c40c86e90eb2 0x3bc499404b83a6 0x12c47389671316))) (q (q (w 0x74c0de81e10d46 0x1ba44e287590566 0x844313897c8097 0x2e5c4ea830706be) (w 0x237c4bc892f04c6 0x202c3c6800f0096 0x24c32f404b8f02 0x4b4542829105d2)) (q (w 0x16d400788af04aa 0x22f452681d31eae 0x12c45b88bb117e 0x1ba44e287590566) (w 0x32f440d88190e22 0x2d02025c00501fe 0x2b5c2a7405f83a6 0x24e2049c6690182)))))) (q (q (q (q (q (w 0x1fd41dd81f51b26 0x21c386835f0f52 0x17f403b82830522 0x68410585f31a4a) (w 0x20c43c6857d00be 0x1c4437489c50f02 0x1a403a806f1036 0xa4411b40778d46)) (q (w 0x345c6898b151686 0x1dc6cf88d51292 0x12c31680050566 0x1d440d8711001e) (w 0x270a03bc94100d2 0x50c4aa40c1819a 0x74c007807500ee 0x24c43240779282))) (q (q (w 0x29c410583051a4a 0x12443240ed80be 0x34406182fb1b1a 0x297c14882e905c6) (w 0x15f40768d131166 0x74c02580050566 0x250440d88190e22 0x1dc45788b7114e)) (q (w 0x8646894049801e 0x12446181d113c6 0x1dc45388b7115e 0x74c00780050566) (w 0x1264a0881b0e22 0x25d4105825700bd 0x2504024801d152a 0x32f402580050afa)))) (q (q (q (w 0x8b41dd89308093 0x7d42b88099001e 0x1c343a787a90fea 0x30403780750e0a) (w 0x68435181d30c5a 0xc144fb403b8076 0x22bc03bca7105f6 0x16bc7d8800f1b1a)) (q (w 0xec45e8f570d02 0x27143c0878d00be 0x74c40d87110dd2 0x12c02480f71282) (w 0x1fbc46a86fe81db 0x97412c8d190b86 0x1bc03a80691b3e 0x271431682b30182))) (q (q (w 0x74c40d87110dd2 0x97412c8edc81df 0x229c45b8a4d115e 0x1a8c076800f01de) (w 0x18b400282b301ee 0x12437489c50096 0x5fa076c94103a6 0x34a01dc1c10076)) (q (w 0xb8c01d8f4f0376 0x82c00780870506 0x27143c0878d00be 0x74c40d87110dd2) (w 0x35e201dc01d0d86 0x45403a85fd049e 0x2a12077c1c102fe 0xb9c61682910036))))) (q (q (q (q (w 0x352c7a7868113c6 0x6ec45388b7117a 0x3c07780d304ba 0x74c07686c30076) (w 0x1415981c11282 0x12440d87110096 0x24c0c6401b997a 0x3d3c02b87928077)) (q (w 0x1d643888d250076 0x17c374881b0416 0x15f401288bb115e 0x6c00785df197a) (w 0x254035403b800a 0x6c65e803b0046 0x39541da8d9e8077 0x341c0e9881b0e22))) (q (q (w 0x6c0078cbd0046 0x291c33481e48093 0xd401580b71186 0xb9c05f83c9130e) (w 0xed440d88490e22 0x22ec45781d304c2 0x5ac002800f0092 0x6c65e80230016)) (q (w 0x6401e402b8076 0x2b6437e89311272 0xed40f781a31256 0x74c72a80c105d2) (w 0x1c4401180d71a0e 0x73c39f40199036 0x293445781d3025e 0x229c45b88bb117a)))) (q (q (q (w 0x1d644e2800f0032 0xacc01d802b0dd2 0x6c65e8023000a 0x5a411340198c5a) (w 0x219c0d3808705ae 0x7400782071772 0x6c00281c10032 0x6c00780408033)) (q (w 0x3c081402b8032 0x6a015c01b0056 0x3c02e403583f6 0x283410d802b0036) (w 0xd40118019001e 0xd600d8cbd0056 0xfdc46180c10e15 0x3d42c285b50366))) (q (q (w 0x4bc34082171b5e 0x7cc0f882551eae 0x7ec31381d303d2 0x1c4401a801d001e) (w 0x1ba440d8759138a 0x8c65e80190056 0x1600282b30036 0x349200cc6750429)) (q (w 0x2944aa809301aa 0x367c4a4887311aa 0x3140eb807512ae 0x6e08d88d1019a) (w 0x3924052803312a9 0x367c4a4887311aa 0x3346c6801b12ae 0x23440eb80d7018a))))))))) (q (q (q (q (q (q (q (q (w 0x3c002811b00ea 0x139a00dc57d0302 0xefc5bd402b82a6 0x22dc45380d10e1a) (w 0x22ec7d8802b0067 0x349403f402b9166 0x1c2a01ac57d01aa 0x3d3c68b82e30522)) (q (w 0xac6c6803503a2 0x84c459806d00e6 0x1f2450189c50e22 0x74c74c86e91036) (w 0x22dc45d88c5115e 0x3c002801b114e 0xdcc0ca401b997a 0x2e5c08581eb03fe))) (q (q (w 0x257c4bf892f12f2 0x1e043c685df11be 0x98c0ff8af88057 0x252446a821318d6) (w 0xac0e98d9f1332 0x23440eb80cd00d2 0x3c002811b00ea 0x1ba43ac87810f1a)) (q (w 0xae00d881b0e22 0x98c0ff83770409 0x22fc0e9821318d6 0x22dc45d88c5115e) (w 0x3c2ef802b114e 0x1ba43ac87810f1a 0x32f400d881b0e22 0x27ec07285268037)))) (q (q (q (w 0xae2be8a950c26 0x3c14635822d0131 0x2c543a8800f1b3e 0x1a4725899911aa) (w 0x23443c68759019a 0x1d401587810dd2 0x6c2ef80050236 0x6044e58d4a8057)) (q (w 0x1c441098183117e 0x1ba440d878d0eb2 0x22dc45385df0f02 0x280c4058052806b) (w 0xd4457403b8f6a 0xac45d81d3001e 0x6e65e801b0afa 0x23547ab819d0d01))) (q (q (w 0x271449f81d3129e 0x1a446880750dd2 0xae002811b0036 0x179c127807703a1) (w 0x22cc7d8846b1b1a 0x3d5c2d78a4d0ffa 0x22f434086e9138a 0x3c45788bb03a6)) (q (w 0x233a00dc01b0056 0x22ba015c1a107a2 0x6c65e4035801e 0xb8417e8af88037) (w 0x365c4ea8b9703fe 0x3344a4892712a2 0x1e3403a806f11a2 0x1d043ad802b0f02))))) (q (q (q (q (w 0x1fcc0d781b2807b 0x40a388948083 0x10458a808d023a 0x7fc17e835f0c4e) (w 0x29444ea8b93172e 0x1d44a4892712a2 0xac3c0880b0f1a 0xf408d87410eb6)) (q (w 0x50a000c01b0b26 0x1d449389550362 0x6c000813f0093 0x1792000c00f0aee) (w 0x5468b829103aa 0xb9c10982e30bfa 0x95c128824f1baa 0x1aa40e888af06be))) (q (q (w 0x6c09f800f1e9e 0x1dbc45b88a70aee 0x22f441687f90e82 0x37fc20040158002) (w 0x22cc45f88af04c6 0x400a804b801e 0xf846a54001997a 0x400788af02de)) (q (w 0x1342fb40158096 0x3a4c724404b887a 0x361476789b7003a 0x5bc00a801b00ea) (w 0x122029c0010c26 0x15e00a8049801e 0xc1443980f90115 0x266403a8d1d05f6)))) (q (q (q (w 0x3c02980571b3e 0x32f400a801b0002 0xbec58688948003 0x8844f78f0f022e) (w 0x97400c401592ae 0x100c0b180448033 0x3cc06a87b919ba 0x8fc0fe824902ca)) (q (w 0x21a029c01b0002 0xa0c6f780790bd6 0x1b5c1af8257110e 0xc144608a71161a) (w 0x3c45787410f2e 0x56462780ca80af 0x2c34424888700bb 0x17143a08797018e))) (q (q (w 0x3c3a02fc00f115e 0x219402f82fb0312 0x74202bc5c500ae 0x22dc45388af0032) (w 0x6600788c30f02 0x2c5416e80971289 0xbf436381b30306 0x1e5c3ad86090606)) (q (w 0xf40858d1d172e 0x25242c989990e82 0xf603a892711aa 0x3c49382250029) (w 0x361400d85c5189e 0x17e00087410f2e 0x35c00a84f502f5 0x1d043cb805f1b1a)))))) (q (q (q (q (q (w 0x255c007803d124e 0x6c2ef800100ea 0xddc1bd40158092 0x3c4578c6b04c6) (w 0x231445385930d46 0x164201ec80b1166 0x1e5c4cc803d001e 0x6c00087810e82)) (q (w 0x274c0198056807b 0x1cc0368053116a 0x2314459883d1406 0x5401e801b0002) (w 0x231401e862d0032 0x400d8593002a 0x3e3408581f8802b 0x1d44cc88d512ae))) (q (q (w 0x54000801b0b26 0xcc3ed80488067 0x542bb80010036 0x220408580348067) (w 0x229c00d8593117e 0xcc00088c5002a 0x18b43ed8018806b 0x15dc00d8593006a)) (q (w 0xcc00088c5002a 0x2ec46364001997a 0x2f424081010b7a 0x98c56189d5172e) (w 0x1d043cb883d1406 0x562ff87811016 0x200cc01d0c4d 0x2e1c1dc40018152)))) (q (q (q (w 0x7c12c825d061e 0x29200dc78d0fa6 0x2f44b3403380de 0x40a01ac5850b0e) (w 0x254000403d83b6 0xf601e80008093 0x17144e9805d0aed 0x15e2f7808680a7)) (q (w 0xc601880e1010d 0x2b3452f840912b1 0x250a02ec079011a 0x31142d5803103ce) (w 0x34c44ca82ad07d6 0x32a4013842d08ae 0x5ac351805d0f72 0x229c00080230016))) (q (q (w 0x16bc03c8049116e 0x3d3c27e8a1c80bb 0x181c025805d1186 0x202c2aa8b470bfa) (w 0x106445e87b51406 0x231473c883d0f02 0x261c6498023007a 0x22bc1318001031a)) (q (w 0x37fc45988bf0092 0x1201ec0a90092 0x164c380790152 0x14a01ec03d0002) (w 0x81c0c84047808e 0x287434488c50ce6 0x12c0548a9a8097 0x209402388c309fa))))) (q (q (q (q (w 0x124011800b0f02 0x40c689871926 0x3c0008005007a 0x1609f87da8003) (w 0x2e7258e3710e5 0x3cc333878b010d 0x6b40268119087a 0x43388a19031e)) (q (w 0x2b403381ac807b 0xf60008a19007a 0x17ac29a8667010d 0x11e33886df0bd2) (w 0x18c4e4841f0335 0x37c044816d12c2 0x20440148047003a 0xe001800115ea))) (q (q (w 0xf4001811b11a1 0x286404283c91b0a 0x40c6810716ae 0x17ac29280868007) (w 0xce436f80110266 0x28c46778d2902da 0xfa2008ca190ce2 0x21400880031a7e)) (q (w 0xe00080a916ae 0x35040c5813900ad 0x1ab4454811901d6 0x289a008c001094e) (w 0x4200ec57901fa 0xadc43740118006 0x201400880298042 0x46000818d0006)))) (q (q (q (w 0x7470684a71a91 0x401480110002 0x460c68003100a 0x13943e580711a19) (w 0x351c6aa81c907d6 0x363400085791646 0x26ac7eb89988053 0xf60c6880510de)) (q (w 0x209403a868b12a9 0x16bc1f584e50f8a 0x1c0ee8c5310b2 0x2c8c014813502e6) (w 0xf243d8803d0af2 0x201400080111b1a 0xba008c18d0006 0x8400e402f8002))) (q (q (w 0x86000802f003b 0x2e32017c1551185 0x21544aa887f0982 0x367c017806500ea) (w 0x4430980210f62 0xc4028001031a 0x4623a8fd68007 0x542001c0a90005)) (q (w 0x255c0ba808f0466 0x1c8c46a88731056 0x1a403780750e5e 0x26644ea878d0f22) (w 0x21cc18288fa8043 0x8401ec075005f 0x745918003030e 0x247a023c18d0002))))))) (q (q (q (q (q (q (w 0x742bc80470fa2 0x840c340478002 0x17245214021831a 0x1b4c16683df000e) (w 0x21ca003c5790302 0x1c9c4a488d50026 0x1a403a8797139e 0x1c24884e30f96)) (q (w 0x1ec401480211b3e 0xc0c68047100a 0x741e48d8d1646 0x172c34a40078002) (w 0x4e057888d088a 0x766cf807514a1 0x22aa010c0011646 0xa601e8865060a))) (q (q (w 0x31401ec0bb0e81 0x1d443988fb129a 0x1d9400d40478002 0x3532024c9df05ce) (w 0x129c141803f0ade 0x400d876505c6 0x74c46288b7114e 0x7c036870c807f)) (q (w 0xfc1de87951406 0x74c02480c30192 0x22cc45588bb118a 0x11c45388b710ca) (w 0x2c406a8cdc803f 0x7a01fc4a71152 0x1c6cf818d0052 0x69447d401f8006)))) (q (q (q (w 0x122023c00100ea 0x22ac45d88c503a6 0x229c45b88651166 0x36341e48029008e) (w 0xc0c68d9f003e 0x9640064003800e 0xa00fca71000f 0x5544aa40038152)) (q (w 0x34744a881671efe 0xa60008075005e 0x692023c18512c9 0x12603a88fb005e) (w 0x63400080291b1a 0x141c47d40299b3e 0x32025c07510e6 0x235447d895704a2))) (q (q (w 0x1bb440280751292 0x95c13182591332 0x32e2006c0010096 0x46c4548851026e) (w 0x367c0c6800c8097 0x4024400d8052 0x367c0c6800d1b1a 0x31402588dc801b)) (q (w 0x21cc47d8e4b005e 0x634001800100ea 0x6d2001c00d1b3e 0x2c3b6876500d2) (w 0x21cc47d802f1056 0xf2403a894911aa 0x367c0c6800d0006 0x230c23a81548007))))) (q (q (q (q (w 0x22ac1828001006e 0x444cc400b90ca 0x634000800b020e 0x367c45583051166) (w 0x141a005c00310ca 0x229c46287810036 0xc143b3400d916e 0x964088401190ca)) (q (w 0x3404460850703be 0x22ec0e980110186 0x634000800d0016 0xc1445988b7114e) (w 0xc4328d9f1156 0x5c46140038152 0x6fa005c6131156 0x445b88a7000e))) (q (q (w 0x3c00140079156 0x1d405d894c8007 0xf2006c0010e82 0x2c044c940118002) (w 0x5e0008203094e 0x13443bc84531741 0x268c0018517196a 0x268c00980010af2)) (q (w 0x42bc80a916ae 0x1b4405988708027 0x840008579023e 0x29d2009c0a90026) (w 0x33bc4b0816d0c36 0x9d400180011ab2 0x6e00180011432 0x4643dc807511ad)))) (q (q (q (w 0xc43a84a7146a 0x26743c240218002 0x3df47d888bf0df6 0x4ec788402981ae) (w 0x225415e8956805f 0xf60c3807504c6 0x255c4b587f10135 0x1afc2d7807511aa)) (q (w 0xbc17d830305fa 0xf413184fb09ee 0x150441f402f830e 0x231444386fb1bfe) (w 0x22ca017c999005e 0x34406c802900f6 0x1572014c00101ae 0x1f5c08d815d007a))) (q (q (w 0xbc27a8669086e 0x36342ef80030052 0x32f4009801b0042 0xbe009800c8053) (w 0xee3f587e50075 0x1f8435f8af71731 0x3bb46f585750b5e 0x22ec4598b790076)) (q (w 0xbc45b88af118a 0x846c680010bbe 0x282017c0130036 0x34406c88b30076) (w 0x401780d71efa 0x846c680130bbe 0xee2a58196805f 0xec334802f1331)))))) (q (q (q (q (q (w 0xa665e80030052 0x116c35a80d50bed 0xbe00186690a36 0x18413d892519b9) (w 0x76442a82fb013a 0x1d4725896b00ca 0x363400180f10002 0x16442a403d8042)) (q (w 0x18403280751716 0xc00080790076 0x1f201ecd9f007a 0x15ac34387d30fca) (w 0x3794423846f0982 0xc6ac85411b0a 0x5646c240498002 0xec03083371b4a))) (q (q (w 0x231445d8049110e 0x46ac803d1f62 0x3634014801b0006 0x6e00980a90042) (w 0x9c70e81050105 0x385464886b308c2 0x27fc32686470a62 0x2ac06a80dd0352)) (q (w 0x53407d802f009a 0x2ff430a843719ba 0x8600080030cd2 0xa4010801b1979) (w 0x4c0f0401b8152 0x144401f40218036 0x4645f18a5301c6 0xc00084a70212)))) (q (q (q (w 0x363406b800c804f 0x6c01080270053 0x7c462402f8026 0x3d3c45d800b03a6) (w 0xbc45388b7115e 0x840138d8d0002 0x2a465e80130036 0x3692009c0250017)) (q (w 0x1140168ce11de2 0x19a403c80a30062 0x6e00080030076 0x12443d98a770a69) (w 0x8617485fb0ed6 0xa0c0188f3f0035 0x22ec0e980030042 0x45918fb100f2))) (q (q (w 0x1fb43ad81288037 0x1c2c1148eed0ea2 0x2fc0688055024e 0x98c03680730036) (w 0x8c0b585df141a 0x22ec0e988af114e 0xec3348cbd1646 0xc000800b130e)) (q (w 0x2eec6ac8da48037 0x19a461a801b02b2 0x44c380030076 0x6e009800b1926) (w 0x19cc248856f0c2d 0x1f9c344847b1dda 0x206c00089a90f8e 0x3ec402189e30506))))) (q (q (q (q (w 0x74c45785df186a 0x32f40008b231176 0x6c7a684fd1e9e 0x2a4009800b0046) (w 0x3cec2a480468017 0x6409886710cd2 0x56a009c0030002 0x21d451a801700ce)) (q (w 0x2f0200bc0010006 0x6603c8001134e 0x5e44b0851b0c45 0x4089800302de) (w 0x3e243b489568037 0x266403a894f12d6 0x2a841de40218026 0x2d6c5808668804f))) (q (q (w 0xc33186670166 0x55c0bd402d8002 0xbe06b8001034a 0x5e01080171b1a) (w 0x2c3c5c380411315 0xfec12887a90f3a 0x71401a802b033e 0x4ac405875900de)) (q (w 0x13dc18182fd0072 0x1e04374874109f6 0x1d463381a511a2 0x4f42c986a30002) (w 0x1e4137801300f2 0x5c00c8d8d0002 0x5c00c8d8d005e 0x6dc137800c8027)))) (q (q (q (w 0x154a006c57b0002 0x13c0d5810f08a6 0x21d42538a351a9a 0x5e00089a30006) (w 0x1e344bc8fcb18d5 0x363406b87810022 0x4c006857b002e 0x3e3441a89568033)) (q (w 0x2f04339853700ea 0x86000857b14aa 0x25dc4bf801512f1 0x3634008895f11be) (w 0x6403c826f0042 0x360098001001a 0x2c044f68aeb164d 0x129c494801701ce))) (q (q (w 0x15ec00188750a2e 0x6c01480158002 0x367c009857b001a 0xde43ea400d8016) (w 0x9ec70a40138a82 0x1431481930372 0xc00085c502e2 0x2242a68b10802f)) (q (w 0x360068d0c8033 0x3400dc001020d 0xae08688c48043 0x22dc45388bf0042) (w 0x22f445588af0002 0x57a010c00b001a 0x3a0c2ab851b12d2 0xbec0438f0f00c2)))))))) (q (q (q (w 0xb45878a7106be 0x1714002800300f2 0x21241308001006e 0x23140098887002e) (w 0x22bc0008021006e 0xaa002c00b001a 0x22dc45388bf0036 0x2c45e88af0002)) (q (w 0x6e0b7817e8027 0x546c68b6b0385 0x6c4628001116e 0x18438784411156) (w 0xbec18182fd025e 0x2314374801f0eb2 0x22ec0e980130036 0x22bc45588bd000a))) (q (q (w 0x400688a7116e 0x74002c00b0006 0x396c0a2884e801b 0x425380b301b6) (w 0x29747e387788027 0x4c64485dd02c2 0x732009c001094e 0x140098d8d00ea)) (q (w 0x3664140400d801a 0x1c4403a89550f5e 0x1d400440159036 0x9bc579807909ea) (w 0x46cf8015017e 0x4c00d000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,152),(2,136902084050976),(3,3894673291858816867605699604250654),(4,69823399047487717650989087),(5,1925312),(7,193),(8,463901000336662550),(9,1139543212379791542),(10,614076294639797725595124883478),(11,5111783787106199814656590188093585),(12,139104932307058),(17,704545),(18,12885172255),(19,19647110851799450076315670),(20,1035945565730635807),(25,309521583517029978668850733074),(44,8892109852585537773713),(60,1286299),(64,12685041819),(67,103366039781530),(68,16980091037),(79,9335020891779244720278),(83,1378164161628233746),(84,183),(90,76171477274748769992622194),(92,1396214294466838550),(116,544983385815375894),(137,136904365744242),(139,14765670557),(144,170161290326085189071523529513524093321250),(145,63473070155292609173970966),(146,9334597484685063290912),(151,11142315362309909176365),(164,544983937114783785),(165,31240868792888314689201333667581379725222815866914),(167,20771459324013159049212607835098382370),(170,9334597485234819104800),(187,282280554021248159845097685010),(195,12885426207),(204,16980197533),(210,34457595885250522737016863),(223,7084369445960324218910),(251,103364428193835),(266,4594123672187695309478365920875471600529719328),(298,1360149214235279398),(309,3408064),(311,693617018469081111),(347,9150666050926558060576),(352,58830449360938),(357,1396214294534086694),(370,16926990841650492131721238),(448,1382623778508455942),(545,1630361895557537869),(595,14430134386),(608,132505379938449),(618,124258908258418),(701,15705358563),(712,9150666030035836862494),(802,14832697501),(852,9150449851747977658398),(873,9298276030116244635762),(884,424),(904,3449143),(938,1139534964968824946),(940,3481903),(960,413),(961,66528238829624),(969,35738154893360),(977,1837523629186318408),(983,1116998272918601785),(995,3449175),(1006,931039717331005828323848421448),(1020,3416427),(1037,420),(1056,128655746220065),(1088,1080992561818869790),(1219,12886179873),(1233,136904366006386),(1244,36574286156372784414244886),(1246,1396172513092231190),(1265,11437526296992653131814),(1286,131954281152545),(1322,134155586953330),(1343,66527433523256),(1377,13577366650333239574593),(1401,118761685434482),(1419,13356005721448725102666),(1493,563012083009683516),(1504,120960708722802),(1544,138551351017505),(1609,12886081569),(1625,66526628208720),(1630,1490998),(1667,126456722931745),(1678,62126769504288),(1702,124259243802738),(1730,144),(1731,12617969311018801094687),(1734,1753174),(1743,1572928),(1778,1085466478122246174),(1791,16106790942),(1809,515037464498629473723766415390),(1829,126456051646503),(1850,60150102410084754279964678472482504744),(1851,123617129618052973334986786),(1877,1396182408629731369),(1957,8117432186925086769185),(1958,136352327729185),(1959,1116998272918429726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568089 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x24da006c0151b3d 0x35c006401581d2 0x2600280091b1a 0x3607480cf0065) (w 0x27a004c0091979 0x6e05f826f0102 0x13045e086d50ca1 0x361408d82570b5e)) (q (w 0x255417280271372 0x1d5403a87af1c96 0x35341418a550ce6 0x6c005857b0002) (w 0x46a68755094e 0x61c15b800b0af6 0x240148009000a 0xc1c4be401b997a))) (q (q (w 0x35c00a8011034a 0x3448540118002 0x231c47f88f91212 0x6c05a8d8d0022) (w 0x24005857b0002 0x2fc4de4009800a 0x13d40098af31176 0x1c4409281551b1a)) (q (w 0x22bc00085911036 0x364618f4f1156 0x1fe410a86c71ce9 0x72c0e9824d04b2) (w 0x1aa413587811a3a 0x229c4628007037e 0x3d3c45588af116e 0x3400588bd1186)))) (q (q (q (w 0x1605480050012 0x644c34007804a 0x2b0a004c0050002 0x261c00b8a0d1bfe) (w 0x1e0440588af1926 0x210400380091822 0x21a006c0050016 0x2eac1af83b10596)) (q (w 0x2b0c12a85630416 0x388a008c7811016 0x22fc2608de500b2 0x44c4d181d30022) (w 0x1e4006857b1a0e 0x44c3816b0006 0x30444578c931082 0x1ba43ac881b0e22))) (q (q (w 0x1465e80070012 0x16c21f40038016 0x15340cc8f4b00a2 0x1e4649800b0112) (w 0x1f72003c005130e 0x39dc3fa87a30cf6 0xb0458b8443041e 0x164c09186d30ade)) (q (w 0x263c088250002 0x341c26a81d30171 0x32cc20480090af6 0x14dc2a38645085a) (w 0x361c24881170a6a 0x2104467892b09fa 0x1fe406b80031e9a 0x206c3e3871104d6))))) (q (q (q (w 0x1e40118cbd0016 0x1c6088001130e 0x26002817d000a 0x98c56185bd0241) (w 0x22dc4538a0d1102 0x8c27e8a7f115e 0x3642087811016 0x53c75581f70291)) (q (w 0xd7c3648cb30826 0x403c814b0f26 0x206c3e3871114fe 0x13f43c1867d0cf6) (w 0x85c06c83808023 0x5241738091014e 0x1c4400081cb1d56 0x444c340139036))) (q (q (w 0x3431688af116e 0x229c7a780071822 0x32f40018f4d0012 0x3600280230016) (w 0x278c173809102ed 0x4c00681d3025e 0x1e0c38887590cfa 0x1c608881b0dd2)) (q (w 0x22dc4578f4f09fa 0xc7a68009114e 0x21040118001197a 0x3c054800b000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h23 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3810,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),Z1782,Z2757⟩,⟨⟨(R Z400 u71 71),Z3937,(R Z400 u71 71),(R Z400 u71 71)⟩,(R Z1230 u87 87),(R u48 Z2028 48),Z2990⟩,⟨⟨Z595,Z4043,Z595,Z595⟩,Z1398,Z2231,Z3318⟩,⟨⟨(R u48 Z790 48),Z4158,(R u48 Z790 48),(R u48 Z790 48)⟩,Z1528,Z2541,Z3594⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1059,(R u98 Z1837 98),Z2794⟩,⟨⟨(R u65 Z440 65),Z3958,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1268,Z2094,Z3017⟩,⟨⟨Z624,Z4063,Z624,Z624⟩,Z1424,(R Z2275 u112 112),Z3432⟩,⟨(R u18 (R u1 Z836 1) 18),Z1548,(R (R Z2620 u55 55) u59 59),Z3639⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3885,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1113 82),Z1905,Z2898⟩,⟨⟨Z513,(R Z3978 u79 79),Z513,Z513⟩,(R u18 Z1305 18),(R u34 Z2135 34),(R Z3123 u128 128)⟩,⟨⟨Z675,Z4095,Z675,Z675⟩,Z1464,(R u48 Z2345 48),Z3491⟩,⟨(R u82 Z910 82),(R u95 Z1635 95),Z2671,Z3704⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3917,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u23 Z1190 23),(R u98 Z1949 98),Z2946⟩,⟨⟨Z546,Z4006,Z546,Z546⟩,Z1349,(R Z2191 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z723,Z4142,Z723,Z723⟩,Z1501,(R u48 Z2448 48),Z3560⟩,⟨(R Z964 u87 87),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,Z1799,Z2768⟩,⟨⟨(R Z404 u71 71),Z3941,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1242,Z2053,Z2995⟩,⟨⟨Z606,Z4048,Z606,Z606⟩,Z1402,(R u48 Z2240 48),Z3324⟩,⟨⟨Z794,Z4163,Z794,Z794⟩,Z1533,(R u34 (R u18 Z2561 18) 34),Z3604⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,Z1076,(R u98 Z1841 98),Z2804⟩,⟨⟨(R u65 Z447 65),(R Z3962 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,(R u109 Z2103 109),Z3091⟩,⟨⟨(R Z640 u45 45),Z4068,(R Z640 u45 45),(R Z640 u45 45)⟩,Z1430,(R u109 Z2320 109),Z3445⟩,⟨(R u82 (R u65 Z862 65) 82),(R u127 (R u95 Z1592 95) 127),(R (R Z2642 u119 119) u123 123),Z3651⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3897 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z520,Z3984,Z520,Z520⟩,(R u82 Z1322 82),(R u98 Z2152 98),Z3196⟩,⟨⟨Z694,(R Z4106 u103 103),Z694,Z694⟩,(R (R Z1473 u31 31) u61 61),(R u109 Z2363 109),Z3498⟩,⟨Z917,Z1643,Z2680,Z3722⟩⟩,⟨⟨⟨(R u23 (R u7 Z314 7) 23),Z3921,(R u23 (R u7 Z314 7) 23),(R u23 (R u7 Z314 7) 23)⟩,Z1197,(R u7 Z1965 7),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z558,Z4010,Z558,Z558⟩,(R (R Z1367 u31 31) u59 59),Z2198,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z747 u31 31),Z4146,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1506,(R u48 Z2458 48),Z3575⟩,⟨(R u18 Z971 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2732,Z3789⟩⟩⟩,⟨⟨⟨⟨Z88,Z3831,Z88,Z88⟩,Z1032,(R u34 Z1810 34),Z2779⟩,⟨⟨(R u1 Z420 1),Z3946,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,Z2064,Z3003⟩,⟨⟨Z613,(R Z4053 u103 103),Z613,Z613⟩,Z1407,Z2253,Z3333⟩,⟨⟨Z798,Z4167,Z798,Z798⟩,Z1538,(R u98 (R u82 Z2587 82) 98),Z3616⟩⟩,⟨⟨⟨Z187,Z3873,Z187,Z187⟩,(R u18 Z1087 18),Z1868,Z2872⟩,⟨⟨Z455,(R Z3967 u79 79),Z455,Z455⟩,Z1287,Z2117,(R Z3096 u59 59)⟩,⟨⟨Z652,Z4074,Z652,Z652⟩,Z1437,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3462⟩,⟨(R u18 Z891 18),Z1618,Z2652,Z3680⟩⟩,⟨⟨⟨Z275,Z3903,Z275,Z275⟩,(R u23 (R u7 Z1135 7) 23),(R u98 Z1932 98),(R Z2911 u128 128)⟩,⟨⟨Z528,Z3988,Z528,Z528⟩,(R u82 Z1329 82),(R u98 Z2160 98),(R Z3200 u61 61)⟩,⟨⟨Z711,(R Z4110 u103 103),Z711,Z711⟩,Z1478,Z2375,Z3524⟩,⟨(R u23 Z934 23),(R u34 (R u1 Z1668 1) 34),Z2691,Z3756⟩⟩,⟨⟨⟨(R u7 Z318 7),Z3926,(R u7 Z318 7),(R u7 Z318 7)⟩,Z1222,(R u48 Z2013 48),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z565,Z4014,Z565,Z565⟩,Z1375,(R (R Z2221 u111 111) u123 123),(R u63 Z3268 63)⟩,⟨⟨Z780,Z4150,Z780,Z780⟩,Z1510,Z2499,Z3581⟩,⟨(R u18 Z982 18),Z1754,(R (R Z2747 u119 119) u125 125),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1043,(R u98 Z1827 98),Z2787⟩,⟨⟨(R u1 Z426 1),Z3954,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,(R Z2086 u45 45),Z3012⟩,⟨⟨Z617,Z4059,Z617,Z617⟩,Z1415,Z2265,Z3341⟩,⟨Z820,Z1542,Z2610,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1103 82),(R u109 Z1887 109),(R Z2881 u55 55)⟩,⟨⟨Z498,(R Z3974 u79 79),Z498,Z498⟩,(R u18 Z1297 18),(R u34 Z2128 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u109 Z664 109),Z4078,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1441,(R u48 Z2341 48),Z3471⟩,⟨(R u82 Z903 82),(R Z1629 u31 31),Z2656,Z3692⟩⟩,⟨⟨⟨Z287,Z3912,Z287,Z287⟩,(R u23 Z1184 23),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z532,Z3996,Z532,Z532⟩,Z1337,Z2170,Z3222⟩,⟨⟨Z719,Z4117,Z719,Z719⟩,(R u95 Z1485 95),(R u63 (R u48 Z2392 48) 63),Z3540⟩,⟨Z951,(R u34 Z1723 34),Z2696,Z3762⟩⟩,⟨⟨⟨Z391,Z3933,Z391,Z391⟩,Z1226,(R u48 Z2020 48),Z2969⟩,⟨⟨Z588,Z4035,Z588,Z588⟩,(R Z1391 u123 123),Z2226,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z785,Z4154,Z785,Z785⟩,Z1516,Z2525,Z3587⟩,⟨(R u82 Z998 82),Z1768,(R Z2751 u125 125),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),Z1792,Z2761⟩,⟨⟨(R Z401 u71 71),Z3938,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1235,(R u48 Z2029 48),Z2991⟩,⟨⟨Z599,Z4044,Z599,Z599⟩,Z1399,(R u48 Z2235 48),Z3319⟩,⟨⟨Z791,Z4160,Z791,Z791⟩,Z1529,(R u34 (R u18 Z2551 18) 34),Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,(R u98 Z1838 98),Z2795⟩,⟨⟨(R u65 Z441 65),Z3959,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1274,(R u109 Z2096 109),Z3071⟩,⟨⟨Z626,Z4064,Z626,Z626⟩,Z1427,(R u109 Z2307 109),Z3434⟩,⟨(R u18 (R u1 Z838 1) 18),Z1551,Z2623,Z3641⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),(R u34 Z1906 34),Z2901⟩,⟨⟨Z515,(R Z3979 u79 79),Z515,Z515⟩,(R u18 Z1306 18),(R u98 Z2145 98),Z3177⟩,⟨⟨Z681,Z4097,Z681,Z681⟩,(R (R Z1469 u31 31) u61 61),(R Z2354 u45 45),Z3493⟩,⟨(R u82 Z912 82),(R u95 Z1637 95),Z2673,Z3706⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3918,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u23 Z1191 23),(R u98 Z1950 98),Z2947⟩,⟨⟨Z547,Z4007,Z547,Z547⟩,(R (R Z1363 u31 31) u59 59),(R Z2193 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u7 Z726 7),Z4143,(R u7 Z726 7),(R u7 Z726 7)⟩,Z1502,(R u48 Z2450 48),Z3561⟩,⟨(R Z966 u87 87),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R u34 Z1800 34),Z2773⟩,⟨⟨Z405,Z3942,Z405,Z405⟩,Z1245,Z2056,Z2997⟩,⟨⟨Z607,Z4049,Z607,Z607⟩,Z1403,(R u48 Z2241 48),Z3325⟩,⟨⟨(R u48 Z795 48),Z4164,(R u48 Z795 48),(R u48 Z795 48)⟩,Z1534,(R u98 (R u82 Z2577 82) 98),Z3613⟩⟩,⟨⟨⟨Z184,Z3864,Z184,Z184⟩,(R u18 Z1077 18),Z1850,Z2805⟩,⟨⟨(R u65 Z449 65),(R Z3964 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1283,Z2106,(R Z3092 u59 59)⟩,⟨⟨(R Z643 u45 45),Z4071,(R Z643 u45 45),(R Z643 u45 45)⟩,Z1432,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3449⟩,⟨(R u82 (R u65 Z864 65) 82),(R u95 (R (R Z1600 u79 79) u87 87) 95),(R (R Z2645 u119 119) u123 123),Z3661⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3898,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,(R u34 Z1917 34),(R Z2908 u119 119)⟩,⟨⟨Z522,Z3985,Z522,Z522⟩,(R u82 Z1323 82),(R u98 Z2154 98),Z3197⟩,⟨⟨Z695,(R Z4107 u103 103),Z695,Z695⟩,(R u95 Z1474 95),(R u109 Z2364 109),Z3505⟩,⟨(R u23 Z922 23),(R Z1658 u128 128),Z2681,Z3724⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3923,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1199,(R u7 Z1971 7),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z559 u79 79),Z4011,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u95 Z1368 95),(R (R Z2217 u111 111) u123 123),(R u63 Z3265 63)⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,Z1507,(R u48 Z2459 48),Z3577⟩,⟨(R u18 Z972 18),Z1746,Z2733,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u23 Z1037 23),(R u34 Z1811 34),Z2781⟩,⟨⟨(R u1 Z421 1),Z3947,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1254,Z2067,Z3004⟩,⟨⟨Z614,Z4054,Z614,Z614⟩,Z1411,Z2257,Z3335⟩,⟨Z814,Z1539,Z2594,Z3617⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3874,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1088 18),(R Z1874 u45 45),Z2875⟩,⟨⟨Z486,(R (R Z3969 u79 79) u103 103),Z486,Z486⟩,Z1288,(R u34 Z2119 34),Z3111⟩,⟨⟨(R u109 Z653 109),Z4075,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1438,(R (R u109 Z2327 109) u125 125),Z3463⟩,⟨(R u18 (R Z900 u2 2) 18),Z1620,Z2653,Z3684⟩⟩,⟨⟨⟨Z276,Z3904,Z276,Z276⟩,(R u23 (R u7 Z1141 7) 23),(R u98 Z1936 98),Z2912⟩,⟨⟨Z529,Z3991,Z529,Z529⟩,(R u82 Z1331 82),(R u98 Z2161 98),(R Z3201 u61 61)⟩,⟨⟨Z714,(R Z4111 u103 103),Z714,Z714⟩,Z1479,(R Z2381 u112 112),Z3536⟩,⟨(R u23 Z935 23),(R u34 (R u1 Z1669 1) 34),Z2692,Z3758⟩⟩,⟨⟨⟨(R u23 (R u7 Z319 7) 23),(R Z3928 u103 103),(R u23 (R u7 Z319 7) 23),(R u23 (R u7 Z319 7) 23)⟩,Z1223,(R u48 Z2016 48),Z2965⟩,⟨⟨Z571,Z4015,Z571,Z571⟩,(R u95 Z1379 95),(R (R Z2222 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨⟨(R u48 Z781 48),Z4151,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1513,Z2511,Z3582⟩,⟨(R u18 Z983 18),Z1763,(R (R Z2748 u119 119) u125 125),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3841,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1048,(R u98 Z1828 98),Z2788⟩,⟨⟨Z429,Z3955,Z429,Z429⟩,Z1264,(R Z2089 u45 45),Z3013⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,Z1418,Z2269,Z3408⟩,⟨(R (R Z826 u79 79) u112 112),Z1545,(R (R Z2615 u55 55) u59 59),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1107 82),Z1888,(R Z2883 u55 55)⟩,⟨⟨(R Z509 u66 66),(R Z3975 u79 79),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1299 18),(R u34 Z2131 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z665 u79 79),(R Z4079 u103 103),(R Z665 u79 79),(R Z665 u79 79)⟩,Z1447,(R u48 Z2342 48),Z3473⟩,⟨(R u82 Z906 82),(R Z1630 u31 31),Z2664,Z3696⟩⟩,⟨⟨⟨Z288,Z3913,Z288,Z288⟩,(R u23 Z1186 23),(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z533,Z4002,Z533,Z533⟩,Z1341,Z2172,Z3223⟩,⟨⟨Z720,Z4122,Z720,Z720⟩,(R u95 Z1487 95),(R u63 Z2399 63),Z3543⟩,⟨Z952,(R u34 (R Z1729 u2 2) 34),Z2697,Z3763⟩⟩,⟨⟨⟨Z392,Z3934,Z392,Z392⟩,Z1227,Z2021,Z2977⟩,⟨⟨Z590,(R Z4038 u103 103),Z590,Z590⟩,Z1394,(R u48 Z2228 48),(R u63 Z3273 63)⟩,⟨⟨(R u48 Z786 48),Z4155,(R u48 Z786 48),(R u48 Z786 48)⟩,Z1519,(R Z2537 u97 97),Z3589⟩,⟨(R u82 Z999 82),Z1769,(R (R Z2752 u119 119) u125 125),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1011 82),(R (R Z1794 u97 97) u103 103),Z2762⟩,⟨⟨(R Z402 u71 71),Z3939,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1236,(R u48 Z2031 48),Z2992⟩,⟨⟨Z604,Z4045,Z604,Z604⟩,Z1400,(R u48 Z2236 48),Z3321⟩,⟨⟨(R u48 Z792 48),Z4161,(R u48 Z792 48),(R u48 Z792 48)⟩,Z1530,(R u34 (R u18 Z2557 18) 34),Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1070 u87 87),(R u98 Z1839 98),Z2799⟩,⟨⟨(R u65 Z443 65),Z3960,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1277,(R u109 Z2097 109),Z3085⟩,⟨⟨Z630,Z4065,Z630,Z630⟩,Z1428,(R u109 Z2309 109),Z3437⟩,⟨(R u18 (R u1 Z840 1) 18),(R u127 (R u95 Z1583 95) 127),Z2624,Z3644⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3895,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1119 82),(R u34 Z1910 34),Z2904⟩,⟨⟨Z518,(R Z3980 u79 79),Z518,Z518⟩,(R u82 Z1316 82),(R u98 Z2148 98),Z3194⟩,⟨⟨Z683,Z4101,Z683,Z683⟩,(R (R Z1470 u31 31) u61 61),(R u109 Z2361 109),Z3495⟩,⟨(R u82 Z914 82),(R u95 Z1638 95),Z2678,Z3716⟩⟩,⟨⟨⟨(R u23 (R u7 Z308 7) 23),(R Z3919 u79 79),(R u23 (R u7 Z308 7) 23),(R u23 (R u7 Z308 7) 23)⟩,(R u23 Z1192 23),Z1955,Z2948⟩,⟨⟨Z548,Z4008,Z548,Z548⟩,(R (R Z1364 u31 31) u59 59),(R Z2195 u59 59),(R Z3228 u125 125)⟩,⟨⟨(R u7 Z729 7),Z4144,(R u7 Z729 7),(R u7 Z729 7)⟩,Z1503,(R u48 Z2453 48),Z3572⟩,⟨(R Z969 u87 87),(R u98 Z1740 98),(R (R Z2724 u55 55) u61 61),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u23 Z1025 23),(R u34 Z1801 34),Z2776⟩,⟨⟨Z406,Z3944,Z406,Z406⟩,Z1247,(R (R Z2058 u103 103) u112 112),Z2998⟩,⟨⟨Z611,Z4050,Z611,Z611⟩,Z1404,(R u48 Z2242 48),Z3327⟩,⟨⟨(R u48 Z796 48),Z4165,(R u48 Z796 48),(R u48 Z796 48)⟩,Z1535,(R u98 (R u82 Z2583 82) 98),Z3614⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,(R u18 Z1081 18),Z1852,Z2859⟩,⟨⟨(R u65 Z450 65),(R Z3965 u79 79),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1285,(R u109 Z2109 109),(R Z3093 u59 59)⟩,⟨⟨Z650,Z4072,Z650,Z650⟩,Z1433,(R (R u109 Z2324 109) u111 111),Z3456⟩,⟨(R u82 (R u65 Z866 65) 82),Z1606,(R (R Z2646 u119 119) u123 123),Z3665⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3901,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u23 Z1130 23),(R u34 Z1918 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z524,Z3986,Z524,Z524⟩,(R u82 Z1325 82),(R u98 Z2157 98),(R Z3198 u61 61)⟩,⟨⟨Z703,(R Z4108 u103 103),Z703,Z703⟩,(R u95 Z1475 95),(R u109 Z2365 109),Z3517⟩,⟨(R u23 Z924 23),(R u34 (R u1 Z1663 1) 34),Z2682,Z3745⟩⟩,⟨⟨⟨(R u23 (R u7 Z316 7) 23),Z3924,(R u23 (R u7 Z316 7) 23),(R u23 (R u7 Z316 7) 23)⟩,Z1200,(R Z1979 u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z560 u79 79),Z4012,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1370,(R (R Z2219 u111 111) u123 123),(R u63 Z3266 63)⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,Z1508,(R u48 Z2460 48),Z3578⟩,⟨(R u18 Z974 18),Z1751,Z2736,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u23 Z1038 23),(R u34 Z1813 34),Z2782⟩,⟨⟨(R u1 Z423 1),(R Z3949 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1256,Z2074,Z3007⟩,⟨⟨Z615,Z4057,Z615,Z615⟩,Z1412,Z2258,Z3337⟩,⟨Z815,Z1540,Z2597,Z3618⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3875,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),(R Z1877 u45 45),Z2878⟩,⟨⟨Z489,(R Z3970 u79 79),Z489,Z489⟩,(R u18 Z1290 18),(R u34 Z2122 34),Z3112⟩,⟨⟨(R u109 Z654 109),Z4076,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1439,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3465⟩,⟨(R u82 Z901 82),Z1623,Z2654,Z3686⟩⟩,⟨⟨⟨Z281,(R Z3906 u103 103),Z281,Z281⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u98 Z1937 98),Z2921⟩,⟨⟨Z530,(R Z3993 u103 103),Z530,Z530⟩,(R u82 Z1332 82),(R u98 Z2163 98),Z3220⟩,⟨⟨Z716,(R Z4112 u103 103),Z716,Z716⟩,Z1481,(R u63 (R u48 Z2388 48) 63),Z3538⟩,⟨(R u23 Z936 23),(R u34 Z1719 34),Z2693,Z3759⟩⟩,⟨⟨⟨(R u23 (R u7 Z320 7) 23),Z3929,(R u23 (R u7 Z320 7) 23),(R u23 (R u7 Z320 7) 23)⟩,Z1224,Z2017,Z2966⟩,⟨⟨Z572,Z4016,Z572,Z572⟩,Z1381,Z2223,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z783,Z4152,Z783,Z783⟩,Z1514,Z2512,Z3585⟩,⟨(R u18 Z985 18),Z1765,(R Z2749 u119 119),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1057,(R u98 Z1829 98),Z2789⟩,⟨⟨(R u65 Z434 65),Z3956,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1265,(R u109 Z2091 109),Z3015⟩,⟨⟨Z619,Z4061,Z619,Z619⟩,Z1420,(R Z2270 u112 112),Z3424⟩,⟨Z830,Z1546,(R (R Z2616 u55 55) u59 59),Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1108 82),(R u109 Z1898 109),(R Z2884 u55 55)⟩,⟨⟨(R Z510 u66 66),(R Z3976 u79 79),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1302 18),(R u34 Z2132 34),(R Z3121 u123 123)⟩,⟨⟨Z671,Z4088,Z671,Z671⟩,Z1452,(R u48 Z2343 48),Z3488⟩,⟨(R u82 Z907 82),(R Z1631 u31 31),Z2665,Z3697⟩⟩,⟨⟨⟨Z289,Z3914,Z289,Z289⟩,(R u23 Z1187 23),(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z541,Z4003,Z541,Z541⟩,Z1343,Z2179,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z721,Z4123,Z721,Z721⟩,(R Z1498 u125 125),(R u63 Z2401 63),Z3553⟩,⟨Z953,(R u98 Z1735 98),Z2699,Z3764⟩⟩,⟨⟨⟨Z395,Z3935,Z395,Z395⟩,Z1228,(R u48 Z2025 48),Z2978⟩,⟨⟨Z593,Z4039,Z593,Z593⟩,Z1395,(R u48 Z2229 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u48 Z787 48),Z4156,(R u48 Z787 48),(R u48 Z787 48)⟩,Z1521,(R Z2538 u97 97),Z3591⟩,⟨(R u82 Z1000 82),Z1780,Z2753,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),(R (R Z1795 u97 97) u103 103),Z2767⟩,⟨⟨(R Z403 u71 71),(R Z3940 u79 79),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1239,Z2034,Z2994⟩,⟨⟨Z605,Z4046,Z605,Z605⟩,Z1401,Z2239,Z3323⟩,⟨⟨(R u48 Z793 48),Z4162,(R u48 Z793 48),(R u48 Z793 48)⟩,Z1532,(R u34 (R u18 Z2560 18) 34),Z3598⟩⟩,⟨⟨⟨Z172,Z3860,Z172,Z172⟩,(R Z1072 u87 87),(R u98 Z1840 98),Z2802⟩,⟨⟨(R u65 Z446 65),(R Z3961 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1280,(R u109 Z2102 109),Z3087⟩,⟨⟨Z632,(R Z4067 u103 103),Z632,Z632⟩,Z1429,(R u109 Z2311 109),Z3439⟩,⟨(R u82 (R u65 Z859 65) 82),(R u127 (R u95 Z1586 95) 127),(R (R Z2641 u119 119) u123 123),Z3649⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3896,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1120 82),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z519,Z3983,Z519,Z519⟩,(R u82 Z1319 82),(R u98 Z2151 98),Z3195⟩,⟨⟨Z687,(R Z4103 u103 103),Z687,Z687⟩,(R (R Z1471 u31 31) u61 61),(R u109 Z2362 109),Z3496⟩,⟨(R u82 (R Z916 u66 66) 82),(R u95 Z1640 95),Z2679,Z3719⟩⟩,⟨⟨⟨(R u23 (R u7 Z310 7) 23),Z3920,(R u23 (R u7 Z310 7) 23),(R u23 (R u7 Z310 7) 23)⟩,Z1196,Z1959,Z2958⟩,⟨⟨Z554,Z4009,Z554,Z554⟩,(R (R Z1366 u31 31) u59 59),(R Z2196 u59 59),(R Z3229 u128 128)⟩,⟨⟨(R u7 Z735 7),Z4145,(R u7 Z735 7),(R u7 Z735 7)⟩,Z1504,(R u48 Z2456 48),Z3574⟩,⟨Z970,(R u98 Z1742 98),(R (R Z2726 u55 55) u61 61),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3830,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u23 Z1027 23),(R u34 Z1802 34),Z2778⟩,⟨⟨(R u1 Z411 1),Z3945,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1248,(R (R Z2059 u103 103) u112 112),Z3001⟩,⟨⟨Z612,Z4051,Z612,Z612⟩,Z1406,Z2252,Z3328⟩,⟨⟨(R u48 Z797 48),Z4166,(R u48 Z797 48),(R u48 Z797 48)⟩,Z1536,(R u98 (R u82 Z2586 82) 98),Z3615⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,(R u18 Z1083 18),Z1855,Z2871⟩,⟨⟨(R u65 Z452 65),(R Z3966 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1286,(R Z2114 u97 97),(R Z3094 u59 59)⟩,⟨⟨(R u109 Z651 109),Z4073,(R u109 Z651 109),(R u109 Z651 109)⟩,Z1436,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3460⟩,⟨(R u18 Z890 18),Z1617,Z2647,Z3670⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3902,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u23 (R u7 Z1132 7) 23),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z525,Z3987,Z525,Z525⟩,(R u82 Z1328 82),(R u98 Z2158 98),(R Z3199 u61 61)⟩,⟨⟨Z705,(R Z4109 u103 103),Z705,Z705⟩,(R u95 Z1476 95),Z2374,Z3521⟩,⟨Z926,(R u34 (R u1 Z1666 1) 34),Z2690,Z3749⟩⟩,⟨⟨⟨(R u23 (R u7 Z317 7) 23),Z3925,(R u23 (R u7 Z317 7) 23),(R u23 (R u7 Z317 7) 23)⟩,Z1202,Z2011,(R Z2963 u125 125)⟩,⟨⟨(R Z564 u79 79),Z4013,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u95 Z1372 95),(R Z2220 u123 123),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z779,Z4149,Z779,Z779⟩,Z1509,Z2488,Z3579⟩,⟨(R u18 Z981 18),Z1752,Z2745,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u23 Z1039 23),(R u98 Z1826 98),Z2783⟩,⟨⟨(R u1 Z424 1),Z3953,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,Z2080,Z3010⟩,⟨⟨Z616,Z4058,Z616,Z616⟩,Z1413,Z2259,Z3339⟩,⟨Z817,Z1541,Z2598,Z3619⟩⟩,⟨⟨⟨Z194,Z3880,Z194,Z194⟩,(R u18 Z1094 18),(R u109 Z1886 109),(R Z2880 u55 55)⟩,⟨⟨Z497,(R Z3973 u79 79),Z497,Z497⟩,(R u18 Z1293 18),(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u109 Z663 109),Z4077,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1440,Z2329,Z3467⟩,⟨(R u82 Z902 82),(R Z1628 u31 31),Z2655,Z3689⟩⟩,⟨⟨⟨Z282,Z3910,Z282,Z282⟩,Z1182,(R u98 Z1938 98),Z2932⟩,⟨⟨Z531,(R Z3994 u103 103),Z531,Z531⟩,(R u82 Z1334 82),Z2166,Z3221⟩,⟨⟨Z718,(R Z4113 u103 103),Z718,Z718⟩,(R u95 Z1484 95),(R u63 (R u48 Z2390 48) 63),Z3539⟩,⟨Z941,(R u34 Z1720 34),Z2694,Z3760⟩⟩,⟨⟨⟨Z353,Z3932,Z353,Z353⟩,Z1225,(R u48 Z2019 48),Z2968⟩,⟨⟨Z575,Z4034,Z575,Z575⟩,(R u95 Z1384 95),(R u48 Z2224 48),(R u63 Z3271 63)⟩,⟨⟨(R u48 Z784 48),Z4153,(R u48 Z784 48),(R u48 Z784 48)⟩,Z1515,Z2513,Z3586⟩,⟨(R u82 Z997 82),Z1766,(R (R Z2750 u119 119) u125 125),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1058,(R u98 Z1836 98),Z2793⟩,⟨⟨(R u65 Z437 65),Z3957,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1267,Z2093,Z3016⟩,⟨⟨Z621,Z4062,Z621,Z621⟩,Z1423,(R Z2271 u112 112),Z3427⟩,⟨(R u18 (R u1 Z833 1) 18),Z1547,(R (R Z2619 u55 55) u59 59),Z3637⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3884,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),(R (R Z1901 u97 97) u103 103),Z2897⟩,⟨⟨Z512,(R Z3977 u79 79),Z512,Z512⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z674,Z4091,Z674,Z674⟩,Z1453,(R u48 Z2344 48),Z3489⟩,⟨(R u82 Z909 82),(R u95 Z1633 95),Z2670,Z3703⟩⟩,⟨⟨⟨Z293,Z3916,Z293,Z293⟩,(R u23 Z1189 23),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z542,Z4005,Z542,Z542⟩,Z1344,Z2185,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z722,Z4141,Z722,Z722⟩,Z1500,(R u48 Z2446 48),Z3559⟩,⟨Z963,(R u98 Z1736 98),Z2700,Z3765⟩⟩,⟨⟨⟨Z399,Z3936,Z399,Z399⟩,(R Z1229 u87 87),(R u48 Z2026 48),Z2989⟩,⟨⟨Z594,Z4042,Z594,Z594⟩,Z1397,(R u48 Z2230 48),Z3317⟩,⟨⟨Z789,Z4157,Z789,Z789⟩,Z1526,(R Z2539 u97 97),Z3593⟩,⟨(R u82 Z1007 82),Z1781,Z2755,Z3809⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
