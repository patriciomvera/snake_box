import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16242098262) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622125) (lf 48934106587207) (lf 3195205)) (node (lf 113810124955783) (lf 101167352135830) (lf 13060754226330580041762) (lf 3539327)) (node (lf 120407194837147) (lf 811075) (lf 132507057873069) (lf 95668115193886)) (node (lf 100617059377319) (lf 15906480331) (lf 14020102025498824769596) (lf 117659958689846))) (node (node (node (lf 13355786375) (lf 16108003440) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 5973401673) (lf 3359067)) (node (lf 1812127763) (lf 136902151184565) (lf 57731273252903) (lf 15369109520)) (node (lf 2080595991) (lf 1026937276964864194) (lf 132506722107568) (lf 11677319203)) (node (lf 15637749927) (lf 114912858267791) (lf 3195139) (lf 126456320278586))) (node (node (node (lf 13624270987) (lf 138554572243056) (lf 13624270987) (lf 13624270987)) (lf 32439284424723) (lf 14698569931) (lf 3424615)) (node (lf 47830836387863) (lf 68723839311931) (lf 66528037642281) (lf 1597464)) (node (lf 237593) (lf 5973286983) (lf 139104933028021) (lf 15435874339)) (node (lf 102816082649227) (lf 132505178595533) (lf 3293473) (lf 138551351017536))) (node (node (lf 25840603750407) (lf 12416622741) (lf 778331) (lf 3252619)) (node (lf 963870385950048390) (lf 9298023808194401697964) (lf 1630362445917470762) (lf 102265050841116)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 2072819) (lf 113261375242286)) (node (lf 15906349229) (lf 133605361377491) (lf 3408183) (lf 117661569302606)))) (node (node (node (node (lf 1597575) (lf 15369715802) (lf 1597575) (lf 1597575)) (lf 35737416622097) (lf 12617996333166656798742) (lf 3211591)) (node (lf 3288473615) (lf 35737953558581) (lf 8929260084949279064226) (lf 9663963152)) (node (lf 120407194820747) (lf 1859779) (lf 9298240007367613317292) (lf 13087522846)) (node (lf 127005875364007) (lf 14027432077) (lf 1139544861982818492) (lf 128655075131446))) (node (node (node (lf 11208417415) (lf 16912449637) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 8120901657) (lf 3490139)) (node (lf 10403094675) (lf 1531963) (lf 128108608643271) (lf 16241524752)) (node (lf 10551960965571011592206) (lf 47834057990151) (lf 134706483716307) (lf 12482723875)) (node (lf 12416524425) (lf 114363102478478) (lf 3326211) (lf 138550948364346))) (node (node (lf 86321394720907) (lf 133603213631667) (lf 6241869901) (lf 3391851)) (node (lf 30238650327047) (lf 68723839311925) (lf 132506789404841) (lf 827416)) (node (lf 204817) (lf 14564270279) (lf 9298276040562678857908) (lf 16107044899)) (node (lf 3288703019) (lf 132505178595473) (lf 3260709) (lf 14630469699))) (node (node (lf 81605370723237347941498886) (lf 9002857885867424759956) (lf 6376087639) (lf 3187075)) (node (lf 32437673631771) (lf 4362575921) (lf 1062978719843958954) (lf 117658213859356)) (node (lf 1417385) (lf 113813212455051) (lf 1990891) (lf 15369355310)) (node (lf 1360113478899417126) (lf 5973385299) (lf 3522871) (lf 126457662455886)))) (node (node (node (node (lf 1335443) (lf 16242131034) (lf 1335443) (lf 1335443)) (lf 62126769446953) (lf 118211661586583) (lf 3490127)) (node (lf 114910844559503) (lf 66524816023607) (lf 893029) (lf 102264245534736)) (node (lf 103914386186381) (lf 1679555) (lf 13577380161132188991536) (lf 10604027934)) (node (lf 8486285992611741450374) (lf 1695823) (lf 1056893) (lf 138550679928886))) (node (node (node (lf 1812062219) (lf 16242229350) (lf 1812062219) (lf 1812062219)) (lf 106114751733905) (lf 136354006204616) (lf 3375457)) (node (lf 14161207443) (lf 1414163272302936090) (lf 127558852821190) (lf 10603446296)) (node (lf 10671571086) (lf 127008023060679) (lf 2007157) (lf 1597603)) (node (lf 58827831877675) (lf 5436465229) (lf 3514795) (lf 119859653066816))) (node (node (lf 112711552966797) (lf 8929043885775664726162) (lf 8389369941) (lf 3309933)) (node (lf 118208171532435) (lf 106115557187757) (lf 136905372803241) (lf 16107044888)) (node (lf 319523) (lf 15638077641) (lf 13872528070709319761976) (lf 16644333688)) (node (lf 7315365933) (lf 1080978823225868432) (lf 3408175) (lf 15436636262))) (node (node (lf 113809185431687) (lf 1396146674501828646) (lf 6376054815) (lf 3416479)) (node (lf 32437673615371) (lf 106115490054320) (lf 62129722712109) (lf 126454307012636)) (node (lf 1876141) (lf 8634004080183119200394) (lf 1925307) (lf 16241770542)) (node (lf 97318524510375) (lf 14832804051) (lf 3506491) (lf 136353267253326)))) (node (node (node (node (lf 2617368583) (lf 15436914790) (lf 2617368583) (lf 2617368583)) (lf 91882494649641645356941328) (lf 118761685827734) (lf 3342675)) (node (lf 936845489248256140) (lf 106115288719541) (lf 1941733) (lf 113259361976336)) (node (lf 990895282651873428) (lf 1876169) (lf 132506789224625) (lf 131951999451166)) (node (lf 7046766631) (lf 12322848423588720623686) (lf 1056881) (lf 117660227125306))) (node (node (node (lf 9597722763) (lf 136355146301546) (lf 9597722763) (lf 9597722763)) (lf 7084346957107568115856) (lf 12765570287955625000986) (lf 3539297)) (node (lf 116558702747794) (lf 846779546229620890) (lf 1908841) (lf 12214255640)) (node (lf 2080579601) (lf 7896134315035445444742) (lf 13724936101521842143284) (lf 14630469667)) (node (lf 102816082665643) (lf 62127843434513) (lf 3244303) (lf 128655746220096))) (node (node (lf 43432789811215) (lf 12416622771) (lf 139103053652125) (lf 3482023)) (node (lf 118209782210711) (lf 139101174472885) (lf 1925227) (lf 86871887822876)) (node (lf 1368227) (lf 1663051) (lf 136905574121688) (lf 102266258800686)) (node (lf 12685025453) (lf 12470386349580669698066) (lf 3522863) (lf 16643981379))) (node (node (lf 96217938911371) (lf 101717107957927) (lf 1056861) (lf 3408255)) (node (lf 85232590831888008332066826) (lf 12953518256) (lf 68727060930605) (lf 136349911810076)) (node (lf 30239724216359) (lf 6241787981) (lf 68727329235005) (lf 105565330604086)) (node (lf 96768768688270) (lf 16443482325) (lf 3375425) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 136353804124246) (lf 1138823) (lf 1138823)) (lf 62125695688749) (lf 48934106587159) (lf 3227973)) (node (lf 113811198828687) (lf 101167352037526) (lf 13060772240729089523746) (lf 9663873040)) (node (lf 102815008776339) (lf 1630403) (lf 139104396091565) (lf 100066161770526)) (node (lf 127005338443943) (lf 13758980237) (lf 14020102025498287898684) (lf 119858981978166))) (node (node (node (lf 10134610055) (lf 1982693) (lf 10134610055) (lf 10134610055)) (lf 132503030849705) (lf 8120901719) (lf 3391835)) (node (lf 5570224147) (lf 136902151184553) (lf 56631493189671) (lf 126453501706256)) (node (lf 2080595983) (lf 1630279) (lf 1085497268139327664) (lf 11678277678)) (node (lf 12416589993) (lf 113813078204559) (lf 3227907) (lf 128655343566906))) (node (node (node (lf 11476885643) (lf 16644980856) (lf 11476885643) (lf 11476885643)) (lf 102816619602099) (lf 120410684874907) (lf 3457383)) (node (lf 47832447000599) (lf 68723570860085) (lf 108807456308923179341512744) (lf 13825064984)) (node (lf 237585) (lf 7047028807) (lf 136905641074869) (lf 15436374118)) (node (lf 8633913991695816810658) (lf 114912858316945) (lf 3178789) (lf 13826023502))) (node (node (lf 43433863536647) (lf 16443187381) (lf 778327) (lf 3375481)) (node (lf 7896026205551422750854) (lf 9298010295745849426076) (lf 1630362445917274154) (lf 105563585773596)) (node (lf 1384611) (lf 50033081278475) (lf 2072811) (lf 117659421818926)) (node (lf 15906218125) (lf 133605092909203) (lf 3424567) (lf 119860592590926)))) (node (node (node (node (lf 1204363) (lf 126458467762266) (lf 1204363) (lf 1204363)) (lf 62126769446959) (lf 12617996332616565440534) (lf 3359055)) (node (lf 5435957263) (lf 66524279136309) (lf 8929278099347788546210) (lf 10939924496)) (node (lf 120409073901723) (lf 696393) (lf 1974385) (lf 113260301500446)) (node (lf 127005338427527) (lf 15906611405) (lf 25636634718) (lf 131953610063926))) (node (node (node (lf 13355901063) (lf 16913309820) (lf 13355901063) (lf 13355901063)) (lf 106114751766673) (lf 136903762043093) (lf 3539291)) (node (lf 14161191059) (lf 32439015923739) (lf 128108608643239) (lf 136349106503696)) (node (lf 87421577519247) (lf 56630687883271) (lf 16309313715) (lf 12483584058)) (node (lf 15637881001) (lf 114363102445710) (lf 3350935) (lf 13087801408))) (node (node (lf 95117487743115) (lf 133602945163411) (lf 8389369947) (lf 3441003)) (node (lf 47832447049751) (lf 68723839311917) (lf 136904835915977) (lf 1875992)) (node (lf 532505) (lf 15638012103) (lf 2039929) (lf 16107462768)) (node (lf 7315234859) (lf 132505178579089) (lf 3309861) (lf 14631329882))) (node (node (lf 87420906365067) (lf 1499191) (lf 6376087631) (lf 3219847)) (node (lf 50029859676187) (lf 4362543153) (lf 1941613) (lf 119857237147676)) (node (lf 1482921) (lf 129207314800843) (lf 1990875) (lf 126455514972206)) (node (lf 1360113478899417102) (lf 7852433491) (lf 3391803) (lf 128656685744206)))) (node (node (node (node (lf 873787397950750854) (lf 136354072559706) (lf 873787397950750854) (lf 873787397950750854)) (lf 62126769446929) (lf 118761685926086) (lf 3162451)) (node (lf 114910844559501) (lf 66524279136297) (lf 958565) (lf 105562780467216)) (node (lf 121506572230797) (lf 1745091) (lf 13577380161132188794928) (lf 15369224222)) (node (lf 8486322021408760414342) (lf 44535523139655) (lf 8658067521) (lf 105565599039546))) (node (node (node (lf 5033287691) (lf 136354877866086) (lf 5033287691) (lf 5033287691)) (lf 132504104607913) (lf 1794139) (lf 3440993)) (node (lf 12013756563) (lf 1414162721943142426) (lf 127558852821158) (lf 286744)) (node (lf 10671538318) (lf 127008023109831) (lf 68727597867093) (lf 13825761358)) (node (lf 32438747488267) (lf 5436465225) (lf 3547567) (lf 12885729344))) (node (node (lf 918828891648401546) (lf 8929061900174174208146) (lf 8389369933) (lf 3285391)) (node (lf 118209782145171) (lf 106115557187741) (lf 8855486620552901755048) (lf 1982488)) (node (lf 352291) (lf 14027399305) (lf 136905641238713) (lf 16912449571)) (node (lf 11879686315) (lf 1728595) (lf 3440943) (lf 15705071722))) (node (node (lf 96217938927759) (lf 1396146674501828630) (lf 6241853521) (lf 3506557)) (node (lf 50031738740763) (lf 106115490054320) (lf 68726792478797) (lf 128653330300956)) (node (lf 1876149) (lf 8634058123378647646346) (lf 1135040162709586106) (lf 136351119769646)) (node (lf 97318524477583) (lf 14295916693) (lf 3522875) (lf 138552290541646)))) (node (node (node (node (lf 4764917767) (lf 15704342629) (lf 4764917767) (lf 4764917767)) (lf 106114751783085) (lf 118211594469526) (lf 3408215)) (node (lf 936845489248256136) (lf 136901614297269) (lf 2007269) (lf 117657408552976)) (node (lf 990895282651873420) (lf 1745101) (lf 132506990739664) (lf 16241639454)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 1056833) (lf 119859250413626))) (node (node (node (lf 10403029131) (lf 138554169589866) (lf 10403029131) (lf 10403029131)) (lf 8855234388183685070992) (lf 12765570287955624935450) (lf 3162467)) (node (lf 116560313360530) (lf 1548349) (lf 66528037642343) (lf 12482723864)) (node (lf 253977) (lf 8486430125394151096454) (lf 139104933028083) (lf 14631067738)) (node (lf 96218878664843) (lf 7583965261) (lf 3162395) (lf 131954281152576))) (node (node (lf 43433863553039) (lf 12685058227) (lf 1135028616763703500) (lf 3277173)) (node (lf 118209782145159) (lf 106115557073053) (lf 59930564976683) (lf 10940022812)) (node (lf 1400995) (lf 50033081294923) (lf 136905574121656) (lf 105564793733166)) (node (lf 11879686285) (lf 12470404363979179180050) (lf 3178801) (lf 16644595832))) (node (node (lf 113810124955787) (lf 101717107859607) (lf 729169) (lf 3441023)) (node (lf 87421711769747) (lf 581699) (lf 68726792233005) (lf 138548935098396)) (node (lf 30239724199943) (lf 7315529805) (lf 68726792364093) (lf 12214362166)) (node (lf 96768768655502) (lf 14832803989) (lf 3522881) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 35737416622121) (lf 12617996333166656897094) (lf 3293509)) (node (lf 7600842263877932630150) (lf 100617260679318) (lf 133606435250403) (lf 85771570872336)) (node (lf 120407194820755) (lf 1663171) (lf 132507057627309) (lf 102265185058846)) (node (lf 127005875314855) (lf 14832771277) (lf 16980549821) (lf 15369420854))) (node (node (node (lf 11208351879) (lf 16643981413) (lf 11208351879) (lf 11208351879)) (lf 106114751783057) (lf 5973401625) (lf 3440987)) (node (lf 5570256915) (lf 864792845495992488) (lf 1612345848116068390) (lf 128652524994576)) (node (lf 2080563215) (lf 47834058006599) (lf 16443662547) (lf 12214255651)) (node (lf 11879653513) (lf 114363102478534) (lf 3260675) (lf 131953878499386))) (node (node (node (lf 13624369291) (lf 16913416316) (lf 13624369291) (lf 13624369291)) (lf 100617462112403) (lf 990912328639266970) (lf 3211625)) (node (lf 30238650327059) (lf 68723570860077) (lf 136905372803303) (lf 14362001432)) (node (lf 532509) (lf 7047094345) (lf 9150688575524852891828) (lf 15704342563)) (node (lf 8633913990596238000266) (lf 132505178595529) (lf 3195173) (lf 14362001475))) (node (node (lf 43433863667727) (lf 12685058197) (lf 778319) (lf 3424633)) (node (lf 5972893719) (lf 1581121) (lf 1630361895557480490) (lf 13087506460)) (node (lf 1417379) (lf 58829979607051) (lf 2072795) (lf 119858445107246)) (node (lf 1433647) (lf 8043744303020015894674) (lf 3473719) (lf 13825253454)))) (node (node (node (node (lf 1335435) (lf 128657491050586) (lf 1335435) (lf 1335435)) (lf 62125695688721) (lf 119311441748119) (lf 3408207)) (node (lf 5436219409) (lf 35737953558569) (lf 827491) (lf 95667175669776)) (node (lf 8043618171440365453450) (lf 11953940565911115726914) (lf 62129722695729) (lf 117658348077086)) (node (lf 127005875298439) (lf 14832738445) (lf 8658067577) (lf 16241836086))) (node (node (node (lf 13356032135) (lf 128658296356966) (lf 13356032135) (lf 13356032135)) (lf 132504104607917) (lf 136903762043081) (lf 3244381)) (node (lf 10403111059) (lf 1414163272303001642) (lf 128108608413863) (lf 138548129792016)) (node (lf 87421510402190) (lf 98531217785703672605851654) (lf 16309182643) (lf 12885426211)) (node (lf 1400875) (lf 113813011087502) (lf 3449251) (lf 113262583201856))) (node (node (lf 95118293082253) (lf 6863008549520194945170) (lf 6241869853) (lf 3457387)) (node (lf 47832446984199) (lf 95509714830349899516968988) (lf 136904835915945) (lf 15435874328)) (node (lf 532497) (lf 13490512009) (lf 13872528070710125199448) (lf 1982627)) (node (lf 4094042157) (lf 132505178546321) (lf 3326245) (lf 1597541))) (node (node (lf 113809185431691) (lf 31339772796967) (lf 6376087583) (lf 3375485)) (node (lf 50031738724379) (lf 11806492703664571351088) (lf 68727060930667) (lf 10469810204)) (node (lf 1876137) (lf 120410416439435) (lf 1990843) (lf 128654538260526)) (node (lf 1360113478899384334) (lf 7852499029) (lf 3440955) (lf 131955220676686)))) (node (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (lf 91880723694654925561987088) (lf 972895731106496662) (lf 3277139)) (node (lf 792713258540826760) (lf 66524279136281) (lf 1876195) (lf 9664225296)) (node (lf 846763051944411276) (lf 1679561) (lf 13577380161131920359472) (lf 126454441230366)) (node (lf 1384489) (lf 44535523139599) (lf 8658034801) (lf 13087752250))) (node (node (node (lf 2885902347) (lf 138553901154406) (lf 2885902347) (lf 2885902347)) (lf 132503030800529) (lf 51133398278219) (lf 3490145)) (node (lf 14161240211) (lf 12685107379) (lf 127558852591782) (lf 1335320)) (node (lf 87421510402190) (lf 118211393151111) (lf 68727597867061) (lf 14362001443)) (node (lf 58827831894059) (lf 7583965263) (lf 3383707) (lf 15369502784))) (node (node (lf 1171471) (lf 7852171315) (lf 8389369885) (lf 3375473)) (node (lf 100615985488007) (lf 139101174472891) (lf 9150634525732254580904) (lf 16643981336)) (node (lf 417827) (lf 15638143177) (lf 136905641107641) (lf 16912769148)) (node (lf 12684992683) (lf 50033618231379) (lf 3457327) (lf 16107724912))) (node (node (lf 113810124972175) (lf 1396146674501730326) (lf 761945) (lf 3359103)) (node (lf 50031738707987) (lf 12953551032) (lf 68726792478765) (lf 131951865233436)) (node (lf 1026919682631073954) (lf 5436448843) (lf 2072701) (lf 138550143057966)) (node (lf 792729753094504590) (lf 14832836821) (lf 3309885) (lf 119861129461846)))) (node (node (node (node (lf 4765048839) (lf 15705350250) (lf 4765048839) (lf 4765048839)) (lf 132503030849709) (lf 1777753) (lf 3424599)) (node (lf 936845489248239752) (lf 106115288719529) (lf 1892455) (lf 119856431841296)) (node (lf 990895282651824268) (lf 1876173) (lf 132506990739632) (lf 136350046027806)) (node (lf 11879653543) (lf 12322848423588720590862) (lf 3162371) (lf 12483076154))) (node (node (node (lf 10403045515) (lf 16242311280) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 12765570287405265141786) (lf 3309923)) (node (lf 1237015) (lf 35738222026805) (lf 62129454243881) (lf 12885426200)) (node (lf 253969) (lf 8486466154191170060422) (lf 136905641320661) (lf 1335397)) (node (lf 129204361732267) (lf 7583965257) (lf 3490079) (lf 16241918016))) (node (node (lf 25840603750411) (lf 16443154611) (lf 1135028616763703452) (lf 3309941)) (node (lf 819742003734659206) (lf 139101174472877) (lf 58830516477995) (lf 95667980976156)) (node (lf 1466531) (lf 58829174317131) (lf 136905573990584) (lf 11677491246)) (node (lf 15906250925) (lf 133605092925651) (lf 3211569) (lf 16912449603))) (node (node (lf 113811198697611) (lf 100617327796375) (lf 12987084340327049003088) (lf 3473791)) (node (lf 87421711769739) (lf 614467) (lf 110016824881924623227781164) (lf 10603487262)) (node (lf 56628540203047) (lf 14027432139) (lf 14020102025498824900700) (lf 13087719478)) (node (lf 96218677297294) (lf 16443416725) (lf 3547567) (lf 128657222615126))))) (node (node (node (node (node (lf 1335431) (lf 14630559834) (lf 1335431) (lf 1335431)) (lf 62125695688745) (lf 12617996333166656897046) (lf 3342661)) (node (lf 1187857) (lf 1515577) (lf 8634112179769926238370) (lf 86871082516496)) (node (lf 102815008776331) (lf 1728707) (lf 9298226494919463764140) (lf 105563719991326)) (node (lf 100617059360903) (lf 15906513101) (lf 139104664395965) (lf 126456051843126))) (node (node (node (lf 13355835527) (lf 16644874360) (lf 13355835527) (lf 13355835527)) (lf 132504104607919) (lf 66526426882073) (lf 3473755)) (node (lf 10134659219) (lf 1116994424628740264) (lf 1612345298024710182) (lf 131951059927056)) (node (lf 17044242358287) (lf 56630687948871) (lf 16443662515) (lf 12215148598)) (node (lf 15637815465) (lf 936862535504150670) (lf 3293443) (lf 136351925076026))) (node (node (node (lf 13624500363) (lf 138555109113976) (lf 13624500363) (lf 13624500363)) (lf 133602945179827) (lf 1810525) (lf 3342697)) (node (lf 47832446984211) (lf 68723570860061) (lf 132506789404873) (lf 14630469656)) (node (lf 4362280977) (lf 14027399367) (lf 9298262528114529304756) (lf 15704809578)) (node (lf 1417261) (lf 114912858284177) (lf 3227941) (lf 14362894422))) (node (node (lf 81605370651179753903570950) (lf 16443220149) (lf 778271) (lf 3449251)) (node (lf 1269787) (lf 4362575929) (lf 15772442795) (lf 113260167282716)) (node (lf 1482915) (lf 120410416455883) (lf 2072763) (lf 11677769774)) (node (lf 26941189349391) (lf 8929206032956583854226) (lf 3506487) (lf 15369617486)))) (node (node (node (node (lf 1597579) (lf 131956025983066) (lf 1597579) (lf 1597579)) (lf 62126769446957) (lf 119311441649815) (lf 3457359)) (node (lf 97316511015053) (lf 35737953558553) (lf 860261) (lf 100065222246416)) (node (lf 4093878299) (lf 1646787) (lf 13577380161132188991568) (lf 119857371365406)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 8658067569) (lf 136351656640566))) (node (node (node (lf 109962438189190) (lf 131956831289446) (lf 109962438189190) (lf 109962438189190)) (lf 132503030833297) (lf 119311374647496) (lf 3318163)) (node (lf 12013723795) (lf 1414163272303001626) (lf 127008828350631) (lf 10469212184)) (node (lf 10671571094) (lf 118211393167559) (lf 1099011914909499570) (lf 12886237248)) (node (lf 32438747504683) (lf 1712209) (lf 3482023) (lf 117660629778496))) (node (node (lf 112710479126669) (lf 8929061901273753084066) (lf 68725718605853) (lf 3539307)) (node (lf 100615985488019) (lf 106115557187765) (lf 136905372803273) (lf 15704342552)) (node (lf 10625612833327407104016) (lf 14564335817) (lf 13872528070710125068344) (lf 16643981347)) (node (lf 7315267629) (lf 941365585509941392) (lf 3359023) (lf 1876163))) (node (node (lf 87420906365063) (lf 30239992635415) (lf 6376054863) (lf 3391869)) (node (lf 32437673615379) (lf 106115557171377) (lf 62129722712141) (lf 15369207836)) (node (lf 1482925) (lf 129206509461643) (lf 1925339) (lf 131953073193006)) (node (lf 1360112928808026126) (lf 14564368595) (lf 3473723) (lf 16242032718)))) (node (node (node (node (lf 1543626759) (lf 15435874405) (lf 1543626759) (lf 1543626759)) (lf 91882494582086001678942224) (lf 118761685926038) (lf 3293523)) (node (lf 936828446616682632) (lf 66524816023577) (lf 1908965) (lf 13087408144)) (node (lf 990878240020267148) (lf 1745097) (lf 132507057660081) (lf 128653464518686)) (node (lf 3288670247) (lf 44535523106831) (lf 1056889) (lf 113262180548666))) (node (node (node (lf 5033385995) (lf 131957099724906) (lf 5033385995) (lf 5033385995)) (lf 132504104607889) (lf 12765570287955625001034) (lf 3514795)) (node (lf 99516339626131) (lf 12685107355) (lf 127008761233574) (lf 11677319192)) (node (lf 253981) (lf 127007486173319) (lf 13724918087123332661300) (lf 14362632278)) (node (lf 58827026554891) (lf 5436465169) (lf 3211535) (lf 126456722931776))) (node (node (lf 25840603766799) (lf 4094107701) (lf 105181121517887267174711324) (lf 3457393)) (node (lf 118208171532423) (lf 106115557138589) (lf 9150666052578913616040) (lf 16912449560)) (node (lf 811043) (lf 14564270217) (lf 136904835801273) (lf 100067235512366)) (node (lf 15906218155) (lf 50033618214931) (lf 3506479) (lf 1982659))) (node (node (lf 113811198713999) (lf 1396146124410372118) (lf 761937) (lf 3383707)) (node (lf 50031738707979) (lf 12953551024) (lf 68727060930637) (lf 16241623068)) (node (lf 1368103) (lf 7315497035) (lf 68727329366109) (lf 102266795671606)) (node (lf 96768768688294) (lf 16443449557) (lf 3350935) (lf 14362124374)))) (node (node (node (node (lf 10134560903) (lf 16107044965) (lf 10134560903) (lf 10134560903)) (lf 106114751783081) (lf 5973401685) (lf 3490135)) (node (lf 1204243) (lf 136902151184567) (lf 57731273482279) (lf 9664503824)) (node (lf 1302559) (lf 1876181) (lf 132506990543024) (lf 138549069316126)) (node (lf 12416524455) (lf 12322848423038629232654) (lf 3187075) (lf 15369453626))) (node (node (node (lf 11476787339) (lf 136355548954736) (lf 11476787339) (lf 11476787339)) (lf 32439284441139) (lf 121510733373595) (lf 3342691)) (node (lf 30238650343447) (lf 35738222026797) (lf 66528037642313) (lf 548888)) (node (lf 532511) (lf 5436416071) (lf 136905641320629) (lf 1876131)) (node (lf 129204227498123) (lf 7583965201) (lf 3522847) (lf 136352327729216))) (node (node (lf 43433863536651) (lf 12685090997) (lf 1135028616763637916) (lf 3342709)) (node (lf 963857191810515078) (lf 139101174472861) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 1859747) (lf 58829979623499) (lf 136904768684216) (lf 13087653934)) (node (lf 12684992653) (lf 118211795902611) (lf 3244337) (lf 16913031292))) (node (node (lf 96217938911367) (lf 101167352135846) (lf 1859683) (lf 3506559)) (node (lf 102815008792731) (lf 680003) (lf 132507057873101) (lf 10940039198)) (node (lf 56628003266567) (lf 14832738507) (lf 14020102025498824900668) (lf 113261912113206)) (node (lf 1450033) (lf 1761367) (lf 3178821) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x84e10682130eb5 0x84c346820b0d25 0x212623283988427 0xea2425c34f0641) (w 0x174a426c3ad068e 0x16cc2fd484f8cce 0x199633386648bf7 0x173a428c4850961)) (q (w 0x3cc3d045cf8cee 0x19d42c548539016 0x19dc31848558b6a 0x216633b867490af) (w 0x1a1a42dc58b0c62 0x190a42ec719077e 0x216433146438b5e 0x217e0d084d690b3))) (q (q (w 0x212a430c0230755 0x21961d5886386fa 0x219e33a86770ca9 0xf1e1e183c70641) (w 0x7a22dfc5b30b7d 0x173c32a486982fa 0x21ae33f858a8b9f 0x21b623084630fe9)) (q (w 0x1c3a432c8650759 0x7aa437c46108ce 0x10a43624871836a 0x21d606c813490e7) (w 0x135243bc29104e1 0xe9243cc34b095a 0xbb21b4c3c106d2 0x98c2a4487b8582)))) (q (q (q (w 0x14d4161857e90fb 0x1304288487f8b1a 0xd3c20c4881840e 0x9641264883868e) (w 0x221e262851c910b 0x4a444c0830261 0x4a3e3c7c70e6e 0x1d543ef877500f2)) (q (w 0x1c1c16f871e9117 0x18d631b8634911b 0xbe2307c6590c1d 0x18dc308488f8466) (w 0x178a448c5d70c23 0x19dc31045ad8b5a 0x225616f811c9127 0x17aa2f8c5b10be1))) (q (q (w 0x17c431448978ce2 0x1f2c39d80128be3 0x1d543ef80128e77 0x1eac39780128f97) (w 0x1e5439580128e5f 0x226607d80fd0e57 0x173418685ab0c0d 0x227619983a49137)) (q (w 0xbda33dc67b0b15 0x11bc3fa489f83ba 0x1ec3f148a188d6 0x16bc2ea48a38e76) (w 0xc8439f8012914b 0x1876333861c8e7f 0x1c9e3be87270025 0x162c2ea86590cf9))))) (q (q (q (q (w 0x17623bec1ed0bab 0x6ec0fc45d98b66 0x229e10d82f68377 0x19c433748a985ba) (w 0x16c62d885bc9157 0x5d22dec07b0261 0x1d543ba88ad8436 0x87c3ba48af9056)) (q (w 0x1cdc0ba48af915e 0x17fc18647378ff2 0x20ac3aa81748ff3 0x5842d585cc8eab) (w 0x173603c81308b57 0x22b2415c53b0ab9 0x57414248ad843e 0x40c39d48b182b2))) (q (q (w 0x106a459c10b020e 0x4d245ac303060e 0x89c17948b78106 0x22ee44b85e09173) (w 0x182a45ec105025d 0x19de318860b8cee 0x19c431148bf873a 0x1dd411388408c47)) (q (w 0x230e29d85589183 0xbda2f1c84f0bc5 0x231616e884f845a 0x231e0ac815d04fd) (w 0x9fa464c3030679 0x231c0c488ad04b6 0xc0c18484b6915b 0x232e25d84a4918f)))) (q (q (q (w 0x2336391875f0025 0x22c645a88b10025 0x1cce3e187330025 0x642233c4670e35) (w 0xd4426a419182b2 0x94a467c51f0a3a 0x19fa468c25d0a4e 0x165c41f467f8c6e)) (q (w 0x126c2ad48d38b32 0xd5429048d5892e 0xdf41e848d7869e 0xeac1d6834f11b3) (w 0x16be2d7865691b7 0x195e3b184230ee5 0x142624c83870a11 0xf4618b831b07a1))) (q (q (w 0xac246ec3370755 0xa9a46fc2c7036a 0x1472470c16902de 0xe1c28348e389d6) (w 0x5b40d585210a3a 0x239e12f82e291cb 0x4a474c6630aa1 0x1ffa475c0d701a2)) (q (w 0x141a476c3af0a3e 0x178c0f748ef8932 0x23c6334859c8bc7 0x23ce0b080010b86) (w 0x247ac1b503dd 0x23222cec59f0b3a 0xac1d5459f868e 0xeb42cf83a891ef)))))) (q (q (q (q (q (w 0x74e0e981c48b3f 0x17462f586710ba1 0x17ae14782910da9 0x8cc47cc2e305e5) (w 0x1dca47dc16902d6 0x1fba47ec7a7036a 0x11943f148ff88ca 0xc8c20a490188c2)) (q (w 0x240e1e28320882b 0x17ca482c17d03dd 0x2f409a45b38b66 0x17ce0be84a6826b) (w 0x12260af84950911 0x1f82483c0810265 0x1194436836b08c6 0xefc106851486d7))) (q (q (w 0x242e14887069213 0x1932486c0b1025d 0x7640fc464d8cb2 0x6740fc465983aa) (w 0x24460da84e2921f 0x252324c6710c91 0x16cc15649138462 0x173e2e781ea922b)) (q (w 0xe4404084611145 0x13ac28d48a39202 0x2466230880a922f 0x184e2ff86690c25) (w 0x246e04080831199 0x1a9a48ec1ff0a25 0x794105876f0412 0x24860bb8274923f)))) (q (q (q (w 0x1ef2491c4ed0b05 0x249e3d889258ad6 0x144a494c2950f7d 0x199c320492b89da) (w 0x6440cf82808c83 0x24b619983ac8ccf 0x249649284610f61 0x1352497c03d0751)) (q (w 0x24c628d851f034e 0x106a499c5610f79 0x98c2a34935866a 0x1f0249bc5590abe) (w 0x12e42af49339266 0x15740d584d29273 0x69c2af493b8ab2 0x24fe32684e2927b))) (q (q (w 0x142628481e1113d 0xa1244fc0830759 0x1ad400946678cce 0x97c17b46b58d82) (w 0x19b42c1494185f2 0x23c42ff45b58b6a 0xbd22ffc30d0002 0x90447948f184b6)) (q (w 0x99c2a44943847e 0x58c00945878b0e 0xbd40d182a682c7 0x1ac098494585ee) (w 0x252616d811c928f 0x22843f184690fc1 0x226e44d816088d3 0x228617c81d905e9))))) (q (q (q (q (w 0x252e3fa80ed0dd1 0x1f02243c495090d 0xce24a6c5910b36 0xc6c22f494f8692) (w 0x914140445d88ba 0x162c42c854e848b 0x2166311867888bf 0x112c4a8c58b086e)) (q (w 0x17fa4a9c4610b22 0x12d24aac35b06c6 0x141a4abc351068e 0x16d431045078716) (w 0x19dc23e45b5886e 0xba310c3b50736 0x6a41a6c021069a 0x256626285208cef))) (q (q (w 0x256e1eb83d50bfd 0x148428d81dd0a0d 0x257e199841a92bb 0x7f24b0c44b0875) (w 0x114497490f921e 0x258e03a83aa925f 0x143a4b2c1010261 0x3f436e4967876a)) (q (w 0x25a609d81410e02 0xbd24b5c19d0321 0x4ec35b496d85be 0x162c33f861e92df) (w 0x19e42c5467f8812 0x19bc338867892e3 0x19c62be858b0cdf 0x15fa303c6070619)))) (q (q (q (w 0xb425946798cda 0x19d442b847c92e7 0x187e31b861e8ceb 0x19be2c5866f0b05) (w 0xe6233fc0cb0cfd 0x16cc3404857875e 0x25de2c582b312eb 0x1a042f4c5fd0bd1)) (q (w 0x105a2fec58b04e6 0xe924bcc4130056 0x104a4bdc3a9004e 0x1c024bcc9790676) (w 0xcf24bec68d00ea 0x64219ec3a512f6 0x25fe13f82810052 0x9fa433c8670b15))) (q (q (w 0x180c1864981853a 0x12cc01683388c07 0x217c25b49838962 0x13142ac485f8962) (w 0x23ac4b78700930b 0x1dd2391c75f0e46 0x68426948eb8ac2 0x261e079843a92df)) (q (w 0x25f2302c6050619 0x162a4bec13f029a 0x184c18646758cea 0x1d6c11b868c8c27) (w 0x18a24c4c13f027a 0x25d42c546298c6e 0x25d606582728c6f 0x10e231bc637055d))))))) (q (q (q (q (q (q (w 0xe6242cc58b10b2 0x12e42a6498b864e 0x263e1998412931b 0x12224c8c4c50a35) (w 0x57c24344898612 0x94e0ae8252890f 0xf920c7c159031d 0x126c2a243e5860e)) (q (w 0x151e24d85468a8b 0xce2245c15f0915 0x57412843398606 0xf9e18383e684a3) (w 0x7120e1c15b0385 0x5640c941c582b6 0x21e624b88788327 0x93a19dc3030675))) (q (q (w 0x574126424f82ba 0x21f624d887c849b 0xdca2a4c49b0a91 0xc141b84373860a) (w 0x218e182886286e3 0x135a269c49709a5 0x125c26a44d7892e 0x22160ae888489ab)) (q (w 0x21ba468c15d11a1 0x1ec48d48a39146 0x74e0ad81d29237 0x161a4a7c303129d) (w 0x123c261458787f2 0x14e624985388987 0x13f229bc4930a6d 0xbfc1ed44fd8922)))) (q (q (q (w 0xf6617f83d887b7 0x120217dc2fb0659 0x55c241432d82ae 0x120e23089608903) (w 0x22b2440c5951101 0x166431048ad85de 0x255617e89548c43 0x24adc2ff12b5)) (q (w 0x16a400045a78b4e 0x16862d080008b53 0x22d1c5a30001 0x170c0b040018b4a) (w 0x170e2e281608b4b 0x5822e2c5c702c1 0x172c0b045c78b92 0xc36300830c82c3))) (q (q (w 0x162a2e4c6810b15 0x19a431d458b8cfa 0x16ee33485ba8b97 0x170a2d0c66b0b41) (w 0x19ac18645c38cd6 0x168e33085a2861b 0x180a2e2c6610b89 0x194c00046018cc2)) (q (w 0x171e32985c68003 0x185a2e0c62f0b81 0x18bc2d346038c5e 0x181631786048b4f) (w 0x4a2d4c5f70b51 0x59c009415982b2 0x57e0af801282cf 0x4a0adc15b0025))))) (q (q (q (q (w 0x594009415d82ba 0x17de39e801282cb 0x4a30bc6ff0025 0x1d34009462f8e86) (w 0x194e3a580128c77 0x4a330c6db0025 0x1d1c00946698ea2 0x4e34580128cd7)) (q (w 0x5d2003c00702e9 0x440ba400d801a 0x5d639881748023 0x1202196c3010659) (w 0x123419644818602 0x12062468480865b 0x122a243c309090d 0x68443c448b892a))) (q (q (w 0x161e24d85868cfb 0x17da0afc30902bd 0x1f3c0ba45f78f9a 0x185e384861682eb) (w 0x18ea317c7d10c5d 0x1f54329463b8fae 0x198637286608ca7 0x19aa334c7db0cd1)) (q (w 0x1a5c009466b8fa6 0x1a062c9887a8027 0x19fa310c4650c41 0xc8c1d2447188e2) (w 0x1a2e1b0898a8cff 0x1482306c6230c19 0x23bc0ee816909aa 0x34003815c8d2f)))) (q (q (q (w 0x1b9601180e08db7 0xcf237fc8670a25 0x39c098436786ce 0x1041b9470980aa) (w 0x23ba398c3ab074a 0x1cf628d852103ba 0x2612165c2cb0b55 0xc942ff47438a7a)) (q (w 0xe408b47478652 0xbda3a5c0fd0262 0x188c4b8474d85b6 0x1f3605883e48ea3) (w 0x46c05382650175 0x46a132c12f022e 0x1c46647cf81ce 0x1f4e00687d18022))) (q (q (w 0x19ba3eac1b11135 0x19be3b6876f09da 0x1f5e12580cf0501 0x1bfa3edc4c512b9) (w 0x67413f46ff89da 0x21ee2b5876490f3 0x23360ff82bb05ed 0xbd22c0c66d0b01)) (q (w 0x13ac28f4961850e 0xeaa4c5c1ff0b06 0x264e02080031192 0x101a48ec4eb1239) (w 0x940ac49958186 0x170c32284c2932f 0x266603781328c8b 0x1f424cdc0d50265)))))) (q (q (q (q (q (w 0xbd4116823305ae 0x4ca3e8c76905f2 0x13dc44d499d817a 0x76411d44f989f2) (w 0xbda44dc2f905ea 0x143a4cfc22d05a2 0x13b4287486790ce 0x268e0ff82f69343)) (q (w 0x47408d80a90175 0x2696013841a8153 0x1f4a4d3c4b90a35 0x26a60ec87d38ed2) (w 0x25421ecc61307b1 0xe4c23e461386c2 0x188c31a8405086e 0x19ec4b8886b0c3a))) (q (q (w 0x254631a847c8727 0x1f4a4d5c3b50ce9 0x15843b849ad845e 0x104a4d8c775135f) (w 0x26ce21b832307a6 0x106420980b107cd 0xcc426384b087cf 0x26de11b82f6936b)) (q (w 0x1d6c34686dd05be 0x26e60a581490282 0x12c24ddc14b0d6d 0x15a43b643318662) (w 0x14724dfc4ed137b 0x1ada4e0c51f06a2 0x26ac4e1c7730852 0x271e11b8520938b)))) (q (q (q (w 0x1ada4e4c5690ee1 0xfac2be87751372 0x2941d983b107b2 0x22ac31a843b08fa) (w 0x184c4b8886b0c46 0x13ac4e4876d06c2 0x26e61ff875d0ece 0xf641f589a70a99)) (q (w 0x2941d783b30762 0x188c31a843b08fa 0x19ec4b8886b0cca 0x27243b683610c26) (w 0x1d743b383ff1372 0x27143b789c30ee6 0x102400b839e934f 0xc9c19649b98652))) (q (q (w 0xd44e2c39f09ca 0x18f44dc859d0062 0xecc1d886050ff2 0x184431a843b08fa) (w 0x21ac30e86230c92 0x1db41b0867b12e2 0xe4c1eb83d51392 0x1d743b389a70ec6)) (q (w 0x23aa4d3c9c30e42 0x23ae3b889a70896 0xe6401980170b51 0x28c1ed49a7873a) (w 0x18624e1c4050812 0x102405183db134e 0x15ac3b840a3880a 0x23ae47586198eca))))) (q (q (q (q (w 0x115e300862d08ad 0x180625b834b0965 0x148a316c0b30501 0x13dc28749a789d6) (w 0xc54263873c89ef 0x2736124827e9397 0x1ada4e7c23705f1 0x52434649d18282)) (q (w 0x4c439186b700d6 0x274e3b18701025e 0x9924eac29f05e5 0x15409843f387e6) (w 0x12c4016818e93af 0x96412949d98966 0x6344edc2850506 0xfbc43149dd81aa))) (q (q (w 0x277e267832090c7 0x2786216842b0641 0x212a198c4cb0661 0x24da425c3f5070a) (w 0x156a4f1c317099e 0x15724f2c5410536 0x5ac2a349e78536 0xebc28f49e989a6)) (q (w 0x279a4c4c47d1312 0xd3c4e549e78a7e 0x272e28287d2869f 0x274a4f5c1db0239) (w 0x18a409d848301ce 0x15a43b6836110d6 0x27b63b883ff0d6e 0xd4018863d1389)))) (q (q (q (w 0xecc1d8895b0c0a 0x192423e89b90906 0x18c4308861f0c52 0xd8442a886b12e2) (w 0xe4c1ea89c90eda 0x1d9c22589ed0ec6 0xe4e20e87210eba 0x21ea4d0c3b51341)) (q (w 0x15843b887750726 0xebc48b43938ee2 0x18c4336847d0afa 0x14c442a89178896) (w 0x26ac3b784c5130a 0x2716225839311d6 0x1dbc32a89a11379 0x12e426289a190aa))) (q (q (w 0xe624f6c77111d6 0x2941ec83b30682 0x184c279848307d2 0x15f42b4876d06c2) (w 0x184431485590a62 0x1d9c42a886b0cda 0xe4c47587710eba 0x27164f689c50896)) (q (w 0x1db430983d312f1 0x12e44d0877493df 0x15a44f749a18ee2 0xe443af89a1099e) (w 0x112c1c988eb0ee2 0x26863ba89c50ec6 0x156429889bf0af9 0x23ac3b883931342)))))))) (q (q (q (q (q (q (q (w 0x1dd442a866d0896 0xfa41a083d8937f 0x26b21a0c47d0732 0xedc291868d0346) (w 0x120c0528341075e 0x1db41b0861309e6 0x13ac4df876f1392 0x157c298853f0afa)) (q (w 0x184431489a10ab2 0x215443586310cda 0x23ac3b8875d0ece 0xd063ba844b0726) (w 0xec401880190bfd 0xe7c1ea83d70766 0xd84309868b0906 0x21ac31486110896))) (q (q (w 0xc9c25289bd064e 0x27b433d876b0c82 0x1c843ae87670972 0x156447540198ee2) (w 0x100442b43938726 0x15f427589170a36 0x13b43b7844b0cda 0x27243b683610c26)) (q (w 0x18441c985310afa 0x112c42a886b0cda 0x21ec3ba83410032 0x663b885610ee2) (w 0xcc21a0c2d105e5 0xd6433f4331890a 0xf6603a81308727 0x148e07380f30e02)))) (q (q (q (w 0xc822ffc1a709a5 0xccc25844ff89fe 0x1d439181328ed7 0x1c044e9868d12d2) (w 0xcf2391c13b0292 0x1c8a42bc3a50692 0xebc1c9472387fe 0x18a423e8405086e)) (q (w 0x215443586310c3e 0x17721c9c0190ec2 0x85e10b887b8b86 0x218619a88610831) (w 0x23ae26884c50321 0x26524b4c1490d6d 0x6c17d4995884a 0x245a00dc407080a))) (q (q (w 0x19ec42a8665131a 0xc5c19783e6922f 0xf9e01f83a8865f 0x83e10782110b55) (w 0x14da108c29f05e9 0x15f44c6c6050cba 0xe4c161866d07aa 0x1d743b3866f10aa)) (q (w 0x1d643b7876d09da 0x15f62b587650ada 0x1d8c391c7230d6d 0xef400c87610afa) (w 0x272442d847d0776 0x15843b787710eea 0x1c8c3b0457d8ee2 0x13042d5476d8032))))) (q (q (q (q (w 0xef414386070aa2 0x1d6c23e82f50776 0xb0c16286310cc6 0x21541ea82bb0582) (w 0x1d9c3b183930cde 0x1db43b787210eba 0x15ac2b487590eca 0x15f43b887750ada)) (q (w 0x130625c84b48727 0x15f643586290875 0xe4e3b885610725 0x1c8c3b184250d6d) (w 0xe92337c0190ec2 0x34c20b47218696 0x19bc1c9472387c6 0x1a341e4873c8727))) (q (q (w 0x1adc21781490636 0x643b08569069e 0xe4c26287710eda 0x19be4b4868c869f) (w 0x215c1ac843b0a46 0x11f443583af0c52 0x21543ac87650c62 0x1d843af856d0ad6)) (q (w 0xfbc21745238032 0x148e3b685228ebb 0x148a3b3c3c11205 0x1cf21a7c771069e) (w 0x148e19083c5099e 0x272a3b7c3e3082d 0x148439e853f0346 0x13144c2855f0a36)))) (q (q (q (w 0x274413286dc90af 0x262407382658e02 0xe041c187650876 0xcf41b3835906fe) (w 0x216e3af83150636 0xcf44c9856b06e5 0x216c291c523062e 0x215443586310c52)) (q (w 0x15a43b4875f10ae 0x19d242dc0190ec2 0x1db442d8903875e 0xd3e1c98771069e) (w 0x15b43ac80f304c9 0xdfc1c1843b01ce 0xd9c19e876506b2 0x148c3af83150636))) (q (q (w 0x15a442b886b0c52 0x10743b687690ebe 0x99600c87610ee6 0xd3c13283c90cdd) (w 0x1dcc00c87610ee2 0x9963b885610726 0xeb41a7c0450261 0x148e4d3858286cf)) (q (w 0x45234bc3810d2d 0x1f4c48d82d7016e 0x132411687010dba 0x147c07380f301da) (w 0xe0c3ad843b0a36 0xe944be83590702 0x96c12643838756 0x50c3e886dc8ee7)))))) (q (q (q (q (q (w 0x8dc2a8868d050e 0x146c28f86650972 0x25f41c086250eb6 0xeac1d283690706) (w 0xbd21b4c54b0cae 0xe0e2a4887d04ce 0x26a22a4c9c70cdd 0x189617a82f904b6)) (q (w 0x1f4c282822d0a3d 0x12a4297862504b2 0xc6c1c185490992 0xe0c4dd875a8707) (w 0x15b43ac854b06d2 0x245a1c1c56b0eca 0x78417b45498a62 0x1f4c116851f0cdf))) (q (q (w 0x4c2312c62504b2 0x1c041b9868d925e 0x1d6c4be813f0752 0x12a42a4852f0c4a) (w 0xe0c39e87310992 0x152c32b80190ec2 0x15ac3b287750ad2 0x1d941b487308707)) (q (w 0x1c04486891a86d3 0xd6407380f30752 0x186c31184370872 0xf4c1b48323080a) (w 0x15ac3ac87650706 0x1d8c00c87610ada 0xda62b4854b0cae 0xda419e86971261)))) (q (q (q (w 0x643b087690ebe 0x195c48185690a96 0xd2c39e43698a96 0xc542b585690e62) (w 0x1dc43b68369078a 0x99400c87610726 0x186200cc7710ac2 0x6600c87750896)) (q (w 0xccc20c80b1131d 0x2d4056895e84cb 0xe0e1c083a486d3 0x4ba00cc9af0031) (w 0x17c41584393819e 0x17c611e827e8a93 0xac230cc5410ab9 0x16444d8461b8b66))) (q (q (w 0xa8c2af40198032 0x156c1fb85468c4b 0x1a5e133855a8caf 0x13e236ec0750265) (w 0x56227cc5350a66 0x1e3a380c0290162 0x22fc23e4297852e 0x1d6e11281fa8eb3)) (q (w 0x1d7e1d683c306e5 0xea23b0c2c70b05 0x3c42d447698792 0x8142d2476d81de) (w 0x8140b047758402 0x3439347d18402 0x1f4e00387850022 0x7e242bc22903f1))))) (q (q (q (q (w 0x64c0fe485b843a 0x74c0fe48bf921e 0x7140fb41d383f6 0x1f361f787cc921b) (w 0x1f4a48bc37d06e5 0x8ac3a647d38f0a 0x25a616b82f49237 0x25c04c81a50699)) (q (w 0xb6c16b87d2834b 0x25f60d08192869b 0x262609980270831 0xed434780750efd) (w 0x3b446f498f877e 0x2b4497872691bf 0x26a615d82b09343 0x119e437856b08cd))) (q (q (w 0x21be49b89e91275 0x24de20987010831 0x8760b4821d119d 0x173e49581b50b9d) (w 0x24ee480856b11fd 0x74a4d6c0af02b9 0xac014889f06d6 0xdae233800301ae)) (q (w 0x74a48bc9170755 0x10624d7c1fd0086 0x227c431c3ab10c6 0x22fa4d8c335126a) (w 0x114021889f0666 0x34445e49bb8262 0x26f61b88444917b 0x24ea4dfc1890505)))) (q (q (q (w 0x20024e2c4671112 0x7f24e4c56b08c6 0x227a4e5c15b02b2 0x227a4e8c303060a) (w 0x272419a89350886 0x42408289cb06d6 0x274404189c50216 0x26c2085c4671276)) (q (w 0x4ca19ac08301ae 0xdae233893b0106 0x36406889bb0e75 0x20243fa833506d6) (w 0x118449d80830216 0xd9a085c46708c6 0x34439d433580f6 0xda4451436781ae))) (q (q (w 0xcd41b38133025e 0x21b4480833308ce 0x12dc0d0818e86d7 0x52c363418f8962) (w 0x2040598666913f 0x364099812f1146 0x21b4480810b08ce 0x50c375466786d6)) (q (w 0xd9c34e812f01f6 0x119c03d88a300ea 0x239a451c86d1202 0x158c40782f70a02) (w 0x11fc34e84e9041a 0xc8c33b84a7012a 0x6d40ff880d066a 0xec07e890503da))))))) (q (q (q (q (q (q (w 0x1e6c09880450086 0x9d42f28643114a 0x5f409980bd050e 0x24d64d482f6920b) (w 0xbda0f3c1ff03ce 0x1424280851711ce 0x6d440684e90ac6 0x11fc3cd81e703d2)) (q (w 0x24bc19a8323094e 0x22943218897120a 0xa1c13a85e50bc2 0x4cc05e876502fa) (w 0x11402180fd01ce 0x174415841e78262 0x15a440681b503d2 0xbd40ff82bb1022))) (q (q (w 0x22cc3cd81e705f2 0x4c406b836701ce 0x227c49288a30266 0x2464333878302fa) (w 0x42c233876506d6 0x42e230886d1202 0x23720f3c0811335 0x174415643678102)) (q (w 0x1426068812e86d7 0x145e36280d10d69 0x42a2e8c333096d 0xccc0c745e19392) (w 0x1ec040863a8ccf 0x42c2f088bd0ad6 0x42c2b588ff08ce 0x42406b863a8ecb)))) (q (q (q (w 0x22f43b281310266 0x119c085856b0bc2 0x67c12982808217 0x119e4ed819102d6) (w 0x1b3a2f0c8d5104d 0x17640f447658ade 0x125c3b5881890db 0x218c4af476b892a)) (q (w 0x23ca431c333125a 0x12d2180c301091a 0xd2c20c48a38666 0x944ed48b386aa) (w 0xdac0f7446788ce 0x9401384b686d7 0xc00580e091e7 0xab40bb85f091ff))) (q (q (w 0x17c62ec85b303d2 0xa0c13f80d51359 0x1cf41a583aa9203 0x131425943c5878a) (w 0x5a40ce88f8920b 0x9fc06a819102d6 0xb0c15648f98502 0x235c27f4919847e)) (q (w 0x24961a588c889ff 0x4c2464c3491191 0x194343493b81fa 0x15c34c499b80b6) (w 0xe724cdc99b0e16 0xee428a49a9864e 0x1c1c09e86929363 0x27161da839a9377))))) (q (q (q (q (w 0x17224b3c59912cd 0x27261608915922a 0x208c00680070c75 0x87c10d800693a7) (w 0x87c10d86da93d3 0x27be0ea81c493db 0x56c0fb49f183ee 0x5640ba800d000e)) (q (w 0x1caa4f9c00d000e 0x27d63cf800d000e 0x265a4f9c17513e5 0x265e0fc81f7007a) (w 0x9424fac01113e9 0x27ca128c2b90ada 0x3430b49f38022 0x1c4c0088713000e))) (q (q (w 0x34008872e8e27 0x1cba3dac7b5000e 0xe1c47749f780fe 0x27ee28e852113f3) (w 0x59e03c807f02cd 0xce24fbc07913ed 0x2cc1c949fd8c02 0x121425b49ff850a)) (q (w 0x1edc19387ae9403 0x281624284b29407 0x281e0d1819f03ed 0x28260d1819f03e9) (w 0x282e1db83bf0fd9 0x2836225844d0df5 0x1aba507c18703f9 0x1352508c6f90852)))) (q (q (q (w 0x113437048b39166 0x1fc0cf81929427 0xcb250ac1f903ee 0x28662d58a178c7e) (w 0x14221ccc3610731 0x10c0e24a1b81f6 0x1422504c1311412 0x1e400945098206)) (q (w 0xa1250ec07f00e6 0xa8c0034a1f830e 0x1bc4584a218542 0x2052511c0d900d6) (w 0x283650686eb08aa 0x1b4a512c4290da5 0xb3c17a4a278ada 0xd8c1ad895a9453))) (q (q (w 0x28ae10f817486b7 0x45408c838d00a5 0x28be0148132945b 0x1c5a518c2a305f1) (w 0xa40fd4a3389da 0xd544b74a358046 0x157a51bc55b0aba 0x151c1fb831712de)) (q (w 0xc6c1e74547946e 0x1b403886169473 0x7ec01f81c480db 0x68c0cf8169140e) (w 0x28ee25d85108c2f 0x10ea51ec2d505e5 0xf341904a3f86c2 0x163c27688669483)))))) (q (q (q (q (q (w 0x290e0da84e090cf 0x14e2522c44b0e1d 0xa7c1a04a478cbe 0x16442cb88469493) (w 0x293614f827e9497 0x24da2bec0ed0af9 0x109c3344a4f805a 0x7844674a518d6a)) (q (w 0xa7c2af4a5382e2 0x108c21286d494ab 0x296621486b094af 0x87c52dc29d05f1) (w 0x27fe06789fe94bb 0xd44269851903f1 0x295c43988028a33 0x21ce1b0883a9007))) (q (q (w 0x297e36184250fc1 0x1f1a530c25d04fd 0xd2c4bc4a639162 0x1094367434b8826) (w 0x299621286d292f3 0x299e10d82dd05e5 0x94a01fc03f03ed 0x29a6141827f015e)) (q (w 0x1c4a535c5690e35 0x7ea536c2db05ae 0xa84389403f807e 0xfdc27f4a6f8546) (w 0x13fe2af89fb0ab6 0x157e53482b504fd 0x29c649285190755 0x21321e2c3150789)))) (q (q (q (w 0x27ea426c31506e6 0x443354a7389a2 0xa8440e8a21001a 0x5343434a758546) (w 0x8c43e94a77827e 0xc2424547d38456 0x1c0618387008917 0x141a3e6c40d0f99)) (q (w 0x125c4b745078932 0x26ee53b89ba92df 0x261a036c07500d9 0x163c495446d88da) (w 0x1b6e00886da9257 0x287a491c58f1245 0x11ac34540db81b6 0x261e18c89e28d17))) (q (q (w 0xc024f1c10b0031 0x144ee430182ae 0x2636249898c93bb 0x29ca50fc8d5146d) (w 0x11bc4dc4a3782d2 0x26ae2cc89aa9373 0x1b6a27cc49109f1 0x118c4ca46db82ea)) (q (w 0xcbe216832e932b 0x872216c4651389 0x11944d5421d82e2 0x184e235861288cb) (w 0x173a4d5c5931391 0x243c53845cf8b1e 0xedc02d839c921f 0x1a2231c463064e))))) (q (q (q (q (w 0xdca034c5a30b72 0x27d2022c045087e 0x8c4d2443f8f3e 0x7d64f781f48b47) (w 0xb5c05b80fb1459 0x1a5c17a40b78016 0x15409a45b98542 0x12144b98338826b)) (q (w 0x12b44be433990a2 0xb6417944ad805a 0xedc35648518532 0x75c0e249738fe6) (w 0x23ba0ebc1f7007e 0xc9c252497d862a 0x9160678244934b 0x94e12980050321))) (q (q (w 0x14724e2c25b0abe 0x20d24e4c4970932 0x12da4f7c7f3064e 0x14ac47943a18742) (w 0x28b6011828293eb 0xe4a26ac97d09a9 0x62450f497d81f6 0x29ce023859e94e3)) (q (w 0xa0a53bc17502b1 0x5043714a7994e2 0x29f6021899694f7 0x135e259860109ad) (w 0xe4a122c2450021 0x12c2300c0cf0c5a 0x6742af4a7f8916 0x2a0e0ce8a689503)))) (q (q (q (w 0x61e480818702b1 0x2a1606780d51395 0x210a543ca6d05e9 0x272a544c8310976) (w 0x27a40068a8b8022 0x2a3610d821f02ea 0x27a400680110c5d 0xa64547c21f0436)) (q (w 0x19a2548c8190f6e 0x209c003800d0022 0x27f64fe84b69527 0x167a316c0cf0c59) (w 0x22da1b7c00306de 0x20c0c38a850c5a 0xf44217462d93a2 0x2a161b084e4916f))) (q (q (w 0xe3e28d838f0e79 0x292254ac44b0f81 0x444e94a49845a 0x440af4a979046) (w 0x2a6624a8007001a 0x1b6a54dc18909ad 0x440ac42438486 0x2a7e0ba800d153b)) (q (w 0x204a1a0c21b0681 0x1c82550c6f9089e 0x8521a8c4d306a2 0x103c06f421590f6) (w 0x21ee0128a2c8e43 0x27ea516c20d0d0d 0x34c14044d589aa 0x2a8e0c4827e81a7))))))))) (q (q (q (q (q (q (q (q (w 0x1c2a552c65714a9 0xc9c0514aa7864e 0x160642a85808147 0x2aa636785690da5) (w 0x145e1ff80d70a2d 0x2aae06780d50d69 0x1b2c00680110d69 0x19aa556c6cb000e)) (q (w 0x2074008800d000e 0x44003815a955f 0x3400387329563 0x1dfa559c7e70022) (w 0x1baa55ac7e902fa 0x13144ec4ab781d2 0x2aee2ec88709573 0x4455ec56113a5))) (q (q (w 0xb6416e854b0bc2 0x16142ad4abf85ea 0x161655f82f509a2 0x2ada29dc53b0ab5) (w 0xa8c55e4ab781e6 0x208a55ec5850542 0xa8455e80110ac2 0x27ca2c2c5850546)) (q (w 0x23142c24abd9392 0x32c05f86c48b0b 0x50c0a08682957f 0x46401d80529583) (w 0x245274053823a 0x3cc36c4a4f8006 0x3043c04ac381da 0x1b32060cabf0d72)))) (q (q (q (w 0x4a05fc17d017e 0x165c23e4abf801a 0x1c3174ac58852 0x2064563c00d0022) (w 0x2b2e16c82f49593 0x22460f588910735 0x17224e2c9c512fd 0x2aec2e4486d90da)) (q (w 0x2b361e485209577 0xbc2567c58f0b15 0x8c0974ad1850e 0x2b56120827695a7) (w 0x126e24d84970ab1 0x156648f82130f75 0x21c43c4817d1059 0x13b4521491f83da))) (q (q (w 0x2b6611282f695af 0xbda42bc07310ad 0x152421d4adb8456 0x78c0ee80988a93) (w 0x1146228860483c7 0x13da164c2c90595 0x114c22842cb8776 0x114e31e832c88a3)) (q (w 0x237227bc5351431 0x1cc098407180e2 0x2b7e2b587f495bb 0x27f2570c64d09c1) (w 0x3f44a348f391e6 0x2b8e1b683a8928f 0x156a572c0f10b39 0x2b845674ae7898a))))) (q (q (q (q (w 0x186c2e44ae189da 0x2ba60ff86808c37 0x1eba575c41d0e85 0x1b12576c70d027e) (w 0x51e039869b028e 0x21523e3c0430f8d 0x28d43e34aef8216 0x1b123e3c0ad03f2)) (q (w 0x1f1c0ff8681051e 0x17e40a381330262 0x1ebc2c9878115de 0x160c26d843a828f) (w 0x2bb40a38798851f 0xb5c16d8736828f 0x1c3409d86c489b7 0x2bb62b487fc8f8f))) (q (q (w 0x1572578c5af159d 0x25a2579c53f0542 0x248c4764af58542 0x224c307866d0736) (w 0x11a41b0843b0c4e 0x113c02a80830fc2 0x1ba44a581e10cb2 0x1ff430b84db0e6e)) (q (w 0x1e642b585690fea 0xbe44a088010576 0x524362446985ee 0x51c11286278d36) (w 0x51e0a387c708d2 0x2b7a234c0c90b39 0x1584402469b81e6 0x20020a3c801028e)))) (q (q (q (w 0x6d457647c78ac2 0x1ebc0a586c48fc3 0x235c1c5832091db 0x8dc56648d78a3e) (w 0x6d434d82b09297 0x268c0f4469b8ffa 0x1fee3fd817d1347 0xcb456b813d0431)) (q (w 0x16ac2e2863f0bbe 0x1fdc43881ef02f2 0x19242ec82e50e6a 0x16cc0da891912e2) (w 0x171616285910b92 0x177e15d81b51345 0x2b7e077824112ed 0x16742d281790bbd))) (q (q (w 0x2b7c2e2805d00c2 0xaec16287fb093a 0x1ff40da89190d36 0x1cd43fb87c50ad2) (w 0x23b40a387630f02 0x16442e485b30bb2 0x17163cc810b100a 0x49e0f7812704ed)) (q (w 0x171638685c51001 0x1694077c0ef15c9 0x49c162817b02f2 0x17644bb82ad1232) (w 0x49e2e485b30bd2 0x250a062c0c508d1 0x6bc0d9817b02f2 0xaec27a858288d3)))))) (q (q (q (q (q (w 0x3d42ce82f70b4a 0x1f143fa844b01ee 0x15ac2c887350fee 0x24d40ff85690ffa) (w 0x7bc0ff817b02f2 0x250a07ac91903d6 0x5ec0bc84830066 0x7fc4b281e90fea)) (q (w 0xb1c16282f70dd2 0x1c2415982b10576 0x1fdc3e280f500aa 0x225c43586290e6a) (w 0x17242ec89711156 0x1e6207ac5910216 0x3d40a387630fc2 0x1e640a387630f02))) (q (q (w 0x200440288ed0b8a 0x51e449848281eb 0x3d22e2c1b51229 0x1742d340f58f8e) (w 0x30438645df80c2 0x1cd61fa88d68d37 0x277a3b1c10b0b91 0x1e0628f85210a0a)) (q (w 0x1f163c083cb1481 0x26b23e3c04d0131 0x26fc13f803f146a 0x9742a347e18312) (w 0xfc48647f5943e 0x14ec1aa85fe8fef 0xd542ae45ff9056 0x1fee4f2854109a6)))) (q (q (q (w 0x1482415c05b0735 0x15121e6c4c7079a 0x9fa1fec11d07fa 0x2442263c25b04be) (w 0x604534454586c2 0x13fe27f851c91af 0xa7426d8adb0e6d 0x243607a88ed0532)) (q (w 0xbd417c823109b5 0x25fa26dc8ed121a 0x23b614f84c5044e 0x221a2f9c3270be5) (w 0x1a9a486c1e103b2 0x24465058699076a 0x14822c0c44b0b01 0x8d61e484d1046a))) (q (q (w 0xa5e2f582970d71 0x24562f589290d79 0xffc06080c30d61 0x5d40068ab09253) (w 0x277e281851e926b 0x9fa3bec17d0ef9 0x16c3494a0b82b2 0x112c34e4a418f5a)) (q (w 0xe141e74ab18d5a 0x1c7a1e7c9c10a3e 0x2942ce4a45948a 0x17c1ca843b086e) (w 0x61453440a580c6 0x124c247854c872b 0xc2418184b095bf 0x1f1e11787c68963))))) (q (q (q (q (w 0x2afa121c24312fd 0x282a55fc0070022 0x23f441c4a0b82ba 0x24181818e91fb) (w 0xd144c640098612 0x2bb62f1827695cb 0x15424d2c17d1349 0x2bde2cd82910846)) (q (w 0x2be63f584ed0fd9 0x3400380110cc1 0x1c008865295f7 0x112c4064afd801a) (w 0xc8c0c74aff9076 0x2c0e29f855a9603 0x1472582c1370dc5 0x161441c4b0783c2))) (q (q (w 0x1a92584c83b106e 0x1a42585c82d08c6 0x2a62231c7a108c6 0x6d441c4b0d845a) (w 0x28b438c4b0f8f4e 0x1be446f8812945b 0x2c463d38839108e 0xe5e04583970d31)) (q (w 0x2c4e2cc85911081 0x2c563d281b5106d 0x2c5e0b5816f0475 0x2c663cb80650e09) (w 0xdaa58dc92b0e3d 0x83434c436b836a 0x19b44914b1d8fda 0x2c8611682f2963f)))) (q (q (q (w 0x2c8e368814b0f75 0x2c9609f813b0d79 0x2c9e09f814b0d61 0x4400680070e75) (w 0x1a0c1158aac9653 0x1aba595c13d0276 0x1b62596c13b026e 0x2cbe59686b10282)) (q (w 0x2ca257ec82115f9 0x1a8455f4b299012 0x1abc0a48684957f 0x50457d4ac19582) (w 0xb7456d4b31955a 0x1b5c21488469667 0x1b5c2128804966b 0x8ac11b8afc966f))) (q (q (w 0x2cee1188a309673 0x6740d389cd1549 0x1ac24e6c29d02d6 0x1a0a552c13d0292) (w 0x2cf655286870276 0x1a72447c29d111d 0x1b9a59fc7e300b6 0x1b5a5a0c6c30282)) (q (w 0x2ac40a486c70896 0x200c48886751687 0x1b440a086f4968b 0x2ab40a086ee968f) (w 0x131c5344b319662 0x46c1fd80ba9693 0x15ac3f7411b822a 0x2d2e2f086da87f7))))))) (q (q (q (q (q (q (w 0x2a5a5a6c22b05e1 0xfdc20b4b4f85ae 0xefc10685ce96a3 0xb6c5a64b5380ae) (w 0x156c255852e969b 0x8b458382f296ab 0x2d661fb852e96af 0xbe25adc233146d)) (q (w 0x3cc40a4b5d8462 0xd5c20c4b5f8f52 0x21b21abc02f0cee 0x1042744677836a) (w 0x140428e84ab012a 0x2724006804b037e 0xf7c20d41bf846e 0x14741e5867d0642))) (q (q (w 0x56400885010a3e 0x6341e68357037e 0x8dc4e488b50532 0x1ea40da883a837f) (w 0x20f41da87ee8797 0x276c0c68a6287bf 0xe560b583948957 0x90a280c2cf152d)) (q (w 0x90e14f88d51492 0xbcc0b581850abd 0x2c8228ec29d0466 0x1c54e455f85ba) (w 0x23a24edc00d02ea 0x292625c88e990aa 0x105c20d83490861 0x298e25d88e88693)))) (q (q (q (w 0xccc496830510c9 0xbd45ae8a6c953b 0x1c4a5b0c13b1643 0x1c4e14c829d1236) (w 0x2a94343813b16c2 0x27ea5b0c13b165e 0x5a411984c98992 0x1a1c3898b2096c7)) (q (w 0x2932389cb2f154a 0x253a552c01102b2 0x156a207c02b081e 0x8f42e2494f8a4e) (w 0x2d961da86c29643 0x2a5a0eec1dd0475 0x25a45564b6785b6 0x2dae2628a5496d3))) (q (q (w 0x1b443678b530d05 0x17225a9c6bb0dae 0x2abc21f81b50be2 0x23542a38a6896db) (w 0x242625d890896df 0x2a0e44d8a8305f1 0x2d765a68b5d16d1 0x94e4bf825314d1)) (q (w 0x2d745b0813d0d05 0x28ea596cb2d16c2 0x2d7635286a709da 0x17143524b698d5a) (w 0x17144164b718d22 0x171441c4b738f42 0x2cb43894b758f4e 0x213e16d884e8e27))))) (q (q (q (q (w 0x1c4c14e8299155a 0x246c5a94b2d96c2 0xa6455686b10ad2 0x2d843898b2d053a) (w 0x186a389cb610da6 0x3a455482c7036a 0x1aec36b87130d5e 0x1b4a074cb610d62)) (q (w 0x289c0748b610ac2 0x13b433840e996c2 0x6140d384b28ce3 0x289e3778afa8e27) (w 0xebc1df897b0025 0xb6c0ff8b6c95f7 0x25a417a82f90576 0x2cb6560856916c6))) (q (q (w 0x10fc5578b2112fd 0xbe415d82db0466 0x2b040f2896905ea 0x274a590c569165a) (w 0x25f44b482f505b6 0x3a4590851d1582 0xc141b68a0a8a3b 0xbe4119825286db)) (q (w 0x2c840f28ac112d2 0x14ac389451d8a3a 0x226c0c282f91302 0x1ffa0c2c1e50a3a) (w 0x1bd2295c6d1084a 0x203a389c685077e 0x25e43fe49d39246 0x16f607e85bc8ffb)))) (q (q (q (w 0x24243d28b150be1 0x2dd442a85c90caa 0x15a44a78b7316e2 0x69c0ce8981047a) (w 0xbe444d82bb03fe 0x79428e818505ea 0x1e642318796830b 0x7944b48a8288c7)) (q (w 0x61656081850a3a 0x4cc07e887b1415 0x354505451d825e 0x5d228ec7d70a3a) (w 0x147417c89690462 0x10ba28ecb4d128e 0x156c5aa83ef0996 0x1192217c24713ce))) (q (q (w 0x240c49744cb941a 0x2d0403a8131021a 0x28344018b470996 0x364217856b0997) (w 0x131c13388f90502 0x8ac11b82e3048e 0x1f5c0f282f505f2 0x10be07481850a3a)) (q (w 0x42603581090261 0x636505818d1201 0x26621a7c06b069d 0x251c31d48f981aa) (w 0x614480c8f912fa 0x1bda0c2c42f01d2 0x614481c6d30282 0x3640994185885e)))))) (q (q (q (q (q (w 0x2d02484ca23085f 0x4a4a7cb4708ca 0x260635a89798292 0x2d12511c0e912fa) (w 0xb6c006856b1392 0x1ec01c811b05de 0x3f4097813101b2 0x25f414e829f0532)) (q (w 0x189c58587ea9507 0x16cc23182b3036a 0x27d42c585c90c1e 0x4bc07389070ad2) (w 0x4cc0128285047a 0x6145418a2301aa 0x27ac17b42b381d2 0xc6422d800705b6))) (q (q (w 0xf7421880bb062a 0xa6415984190b46 0x4044be829d053e 0x3540998027025e) (w 0x3a40c28a831446 0xd242578b588567 0x2c1c17b43198836 0xacc5604463845a)) (q (w 0x2141b488b08567 0x6444ff4085807a 0x29244fd4005800a 0x64611b891b1526) (w 0x16cc33285511621 0xebc23e86390c66 0x118c0f084b90a3e 0x200c0c888e7141a)))) (q (q (q (w 0x64611b89b7050e 0x4420d867d08c5 0x36448483e313fe 0x15a44e4856b0322) (w 0xa7414f8299046e 0x64607482b3030a 0x57c48d8a7709ad 0xa7c14c897d128e)) (q (w 0x253a257c8f9053a 0x18ce4018551941a 0x25404c8353005d 0x9ec0af84d6805f) (w 0x1d43194095819e 0x15ac47c80950266 0x64407482b3095e 0x2560c2829f053a))) (q (q (w 0x15ac04a800b0995 0x64407482b3095e 0x27fa04ac185053e 0x92c1f187230632) (w 0xa7c04a80d91212 0x25607482b3030a 0x18bc3348a630ca5 0xbc1158b308497)) (q (w 0x1ac4a381310076 0x242440181910496 0xacc47c8095000a 0xa6414380e903ca) (w 0x2560c2829d053e 0xa7414c884f152d 0x2540c28ac10323 0xe45b3811a8567))))) (q (q (q (q (w 0x25f431d80fd0262 0x3a44ee8ac10633 0x2540c2829d0532 0x14233813286a7) (w 0x4045a2400581b2 0xc6406a8907025e 0xd4c00282b31582 0xa7c14c80e903ca)) (q (w 0xace04a8185053a 0x33c13d88c702c9 0x200c474884282cb 0x27fc0df857286a7) (w 0x5941a98909117a 0x77c25c802f00d6 0xa1c0c888e708c6 0x2540c2829d053e))) (q (q (w 0x8dc07489b711f2 0x294c47341658566 0x26dc11b81651202 0x2540c2829d053e) (w 0xc620b2c0e90566 0x1d44a7419191f2 0xe4c0828133141a 0xacc0b28191019e)) (q (w 0x200c0748299053a 0x41604a8185053e 0xec017822b152d 0x41431d806b0262) (w 0xa6414e82b311f2 0xee0c2809501d2 0x10743f783df0eb1 0xda420d84170646)))) (q (q (q (w 0x1545068005016a 0x24240978133117a 0x5940c8803b01b2 0xa6414e80950566) (w 0xee07481e5030a 0x11204ac0cf0c75 0x7942ac404586fe 0x5961358928820b)) (q (w 0x2a3a0c2c2311671 0x11bc4d441919032 0xace2358398837f 0xb2a05bc16f016d) (w 0x134447642cb8b1e 0xd4e2ca8a3a8633 0x233a1b4cb2b1649 0x55c27b437f9392))) (q (q (w 0xe660aa84688727 0x1e021efc1551285 0x5c43e2446982e2 0x132e2c88580895f) (w 0x151a27bc1691411 0x23543fa454791aa 0x13fe4e484fe8ab3 0x28fa052c46b0149)) (q (w 0x124c1c9446b88d6 0x16062c786fe8727 0x12ba319c9c90e69 0x1184265422f845e) (w 0x28e23780a288c3 0x28e2237c299152d 0x8cc54b4317862e 0x267c17a82f9059e)))))))) (q (q (q (q (q (q (q (w 0x12bc14e846e895f 0x12be01d899f0ada 0x14441df84ed0d49 0xb3c54044cb8a2a) (w 0x79417a82f91136 0x25231cc4af0076 0x23e4098812f00d6 0x41c081863a812b)) (q (w 0x252332c8f9012a 0x63204ac2f5056e 0x25431c418d801a 0xec2b6803b01d2) (w 0xbdc0ed823a812b 0x3fc169897d0236 0x7945608299053a 0x3a401d8095095e))) (q (q (w 0x15b401d80e90cca 0x2562b3803b8076 0xbd416c8a8105f1 0xbd416c82dd1662) (w 0x162215bc03b12da 0x52435d43fd87fa 0x25ec32944af8d22 0x11f41d7891115f6)) (q (w 0x18c41fe8447008a 0x76c08d80fd10aa 0x25f417b823b03ba 0x92a022cac105be) (w 0x25f44a3815909ae 0x23e459981751662 0xa7414c8803008a 0x79424582b7050e)))) (q (q (q (w 0xec2b1803b01d2 0x39c4eb8870808b 0x6d42e4861b0bb2 0x7fc119843f155e) (w 0x157c17c82bb05b2 0x231454b41dd85ea 0x158c0ee829d0532 0x25401d80e9008a)) (q (w 0x5d4122818c808b 0x77646c83ac831b 0x29a40ce818d04a5 0x84417c82d905ba) (w 0x254022829f11aa 0x11601d80e903ca 0x2b2a04ac23114b5 0x1584022418d8532))) (q (q (w 0xa7430040458076 0x364099800508ce 0xd2418f8010800b 0x21405a8b33012a) (w 0x159c00289dd0956 0x4cc01e818d07fe 0x22c2002c0d9025e 0x4cc01e860110f6)) (q (w 0x12042c0d9025e 0x114042829f0ac2 0x160f280e90076 0x23a201dcaa70e29) (w 0xb4456d40459512 0x8ee528824a81d3 0x2a5a122c1df005d 0x8ac549424b853a))))) (q (q (q (q (w 0x25417a82f70532 0xb761688500856f 0x246c1a4c2d71525 0x1c0068aa487fb) (w 0xb3c4e681751696 0x76414f88d50a96 0x99c18c855a87ff 0xd4a233c29f04b6)) (q (w 0x123450c44ab89da 0x13b456b888110fe 0x14061dc85ce891b 0x1c00680110475) (w 0x108c3cc423b8e6e 0x62446387e08abf 0x135626a837e8c03 0x86c10f846f05e9))) (q (q (w 0x92a16ec21f05ba 0x250417b82f905a2 0xb7600289e305ba 0x11be10d821f08dd) (w 0xbd231cc2251581 0x125454c88ad0532 0x199610d821f1536 0x19645608073165d)) (q (w 0x18e44a082f705c6 0x11bc5a782f48dff 0x11be10d821f0dfe 0xbdc17c82db0495) (w 0xb7437f846f1282 0x2a5a125c00513c6 0x1f41b742dd843e 0x11be022883c86df)))) (q (q (q (w 0x6411389411579 0x4e438c46ff911e 0x1cd621188048e47 0xb5c0c884bb0995) (w 0xbe417a81ff044a 0x25041228b308997 0x25417b807311f2 0x9165608b2f044a)) (q (w 0x2064548874d0475 0xa1c14c829d14c6 0x215432a82e50996 0x2541fe423b9006) (w 0x1b540a486ab056e 0x1400c82450476 0x1c7c28e86fa8477 0x4ec0a082870d5a))) (q (q (w 0x20d436b8a630292 0x92c2b4823b108e 0x250457e423b9006 0x1a9c11280951236) (w 0x8ec3688149168e 0x2a8204ac0050032 0xd2211dc7610ad6 0xbe417a821f0436)) (q (w 0xade16d88a6848b 0x62417b803f13e1 0x2541a4c665007f 0x142b680190ad2) (w 0x294c26a40958496 0xff611388b911f6 0xa744f9866f06fd 0x89c4e483fd0532)))))) (q (q (q (q (q (w 0x13540d087f68997 0x213c26541a193f6 0x15b400c82270342 0x92c04a8569000a) (w 0x13560ea82f68997 0x15b400c8227007d 0x2542b480050996 0xb6c0d0403f8496)) (q (w 0x6411388b907fa 0x1dc204ac5690ada 0xff62b6824b800a 0xad413f8181152d) (w 0x2bf2265c2f3059e 0x7fc0c88aaf0956 0x195451484ab843e 0xd04265834110aa))) (q (q (w 0xd061fe88451086 0x265a255c21b0955 0x22d420b82b9016a 0x12ac0fb827b04f2) (w 0x11bc20e8655007e 0xa7454b81b905a2 0x21541a082870532 0x15b4421884507fa)) (q (w 0x67412940b58ae2 0x2bc425541b994d2 0x87c0f288af15fa 0x2b8c33542b98436) (w 0x14542768af9075e 0x211425d83531362 0x7cc5b48573107a 0x131c41880db01a6)))) (q (q (q (w 0x215432a82f504b6 0x92c11281ff0572 0xbe4421803f016a 0xa1c512846e81b7) (w 0xbe206dc84301b6 0xd06276835303fe 0x1b5c06c81390e3d 0x89412386ad0502)) (q (w 0x1c5a1a9c2f90572 0xa0436780d90272 0xae4112824716ba 0xd4c1a082f903fe) (w 0x215432a80050032 0x17c21a0c0db007e 0xd4e0da848d058a 0x1b3406c81390e29))) (q (q (w 0x89412386a30502 0x7fc1a980190322 0x112c40541398e82 0xbcc15d89230ad6) (w 0x16bc326866d0272 0x20b456785c910aa 0xfc1a088350f42 0x202a09cc0db016a)) (q (w 0x6463b0844f0ad6 0xd0600c81b50be1 0xa0436880d90e45 0xae411282470d4e) (w 0xff6002801886a7 0xfc09c82f906a6 0xae41fe413981b6 0x248a15cc1390532))))) (q (q (q (q (w 0x19b417b82bb08e6 0xa1c42a8a6310ce 0xd4e25d82b90272 0xd4c367842914c5) (w 0x298a1a9c139050e 0x4e41438353166a 0xbdc16d8ac686a7 0x215433681910de2)) (q (w 0x20643d0882d09da 0x36c05a8353106a 0xae409c829d0532 0x3b4147861a8323) (w 0xb1c2b5880f089e 0x215433688371082 0x1c6215cc9710c46 0x21c402a8057085e))) (q (q (w 0xbdc0ff821b0032 0x1bd416d891b0d4e 0x2bf42e485d90572 0xa740c888370f4a) (w 0x2d401f81390532 0x8ec37c413981b6 0xaec0ff83408323 0x172417a82f9048a)) (q (w 0x127c436423b8f4e 0x144400c88fd15ae 0xb6c17b81ff0436 0x8ec14c829d1526) (w 0x16bc326866d0322 0x13b43d38acf10aa 0x20cc423883f1072 0x36e05a80db0272)))) (q (q (q (w 0xb8c12d863912fd 0xbe45a481d9033a 0x36c2b480b505ea 0xe7c46587e88273) (w 0x10641ac83230746 0x1540bb827b09d2 0xbdc0fc81f703c2 0x1400c821b037a)) (q (w 0x1224567860f0c86 0x36c54b846f083a 0xa1c14e8299007e 0x15a4422883d0272) (w 0x5ac46b413981b6 0xb6c10d82f28323 0xb5c16e81b8837b 0x4e417a82f905b6))) (q (q (w 0x246c21f40b5816a 0x10a415b8aac8373 0x4e40028019008a 0x2d414e8299050e) (w 0x210c06d8569107a 0x1402022c0db0ad2 0xa741ca40b5841a 0xa7410f87e081b7)) (q (w 0x139c33281f68273 0x231c09c8a9b0916 0x8ee1fe80450312 0x8ec242856d0691) (w 0x62446381391536 0x239a022c04507fa 0x8ee17c851f03c2 0x794022899f0dfd))))))) (q (q (q (q (q (q (w 0xa740c8424587fa 0xdfc33786fe8573 0x89c0f282450572 0x14ba122c04507fa) (w 0x220c19083dd16a2 0x9e445a88b30a42 0x87428281d704f6 0x25424381a1053a)) (q (w 0xfc12285690ada 0xff411389c903ca 0x13544f9403f808a 0x231c09c87e10532) (w 0x272401f818903ee 0xfe02283fd044e 0x92a022c87912fd 0x1ffa04ac03f0ac2))) (q (q (w 0x2a5a09cc83f0846 0x22a40c68a5d0ac2 0x20f201fc03f012a 0xd8444840958ac2) (w 0x75e0b3893a8343 0x8765928b270e0d 0x2872122c1490d25 0x1aea125c9f7029a)) (q (w 0x194a13cc7930296 0x27444e5427b928e 0x40c07f866085bb 0x91612286bc8207) (w 0x1b621a0cb050e0d 0xd061a08145027e 0xd263d6813f0e15 0xd4e3db813f0e29)))) (q (q (q (w 0x19a21cac60d0565 0x11c1f343a3928e 0xc741c08930808f 0xf9e39883a5062a) (w 0x1fa21feca030f59 0x52c341442f86c2 0x11ac385446f829a 0x122c25b44738e2e)) (q (w 0x12262b68800890b 0x3216ec08305b9 0xe920ddca8d0376 0x146a1d2c303060a) (w 0x147a255c4970932 0x57c2e844cb8a0e 0x9961998265126e 0x135600580ad1379))) (q (q (w 0x2d20b2c1650d35 0x35c4cc44e980b6 0x1416068876e8a03 0x135a28ec0d10c75) (w 0xd9c0b1c15902c6 0xbd226bc36702be 0x138a2b8c58710fa 0x67451b458789da)) (q (w 0x12ce55c84c50966 0x93644288f10499 0xfe61f883f90a5d 0xeb207ac48901e9) (w 0x35c4c445f186e6 0xbdc47088e68c1b 0x6bc1ef463985f2 0x16c0d046658366))))) (q (q (q (q (w 0x1ab43f988150796 0x11aa0d0c10b1076 0x24543bc4395872a 0x26b40af83f88cd3) (w 0x1a6e4e9880c8cdf 0x9e01380230831 0x1064296867d0509 0x163c41f467d882e)) (q (w 0x3cc21c458d8b1a 0x52c36746ff8216 0x36433e47238f72 0x1064013833a8cfb) (w 0x147a19dc0d910ea 0x18ac27585fb15d2 0x42c16084370b6a 0x19b44c586808833))) (q (q (w 0x23a22dac2c10bf2 0x19a43df86bd0852 0x21542da462b8216 0x19f42dac62b052e) (w 0x12ac4ae84b9088e 0x42c2b0894d0ad2 0x4cc38081d28c57 0x5bc11c816703ae)) (q (w 0x3f4527815882cf 0xa9406c833b050a 0x15741c5851f02ce 0xfc4296852508b6) (w 0x1344267834b07c6 0x11742b6862b0fb6 0x15a42b084ab12ba 0x1a640a486c282cf)))) (q (q (q (w 0xfe42b8852e83af 0xd2c25480d1049a 0x15b42b08413082e 0x52436742858cfa) (w 0x2cfc55d433b8d4a 0x42c0eb833b0c26 0x111c525828507a6 0x184a0ebc5610ad2)) (q (w 0x29d45598b290b22 0xf4c292855d0542 0x640eb87db0696 0x147c0ff8233044e) (w 0x111c0b3884f0a0e 0x1584255895d08ba 0x16d20b3c10b0ad2 0x75e08585611496))) (q (q (w 0xa1642782370995 0x75e25c867d03ad 0x42c3f58ab50ced 0x1cec1b084188953) (w 0x64254872f0cd6 0xa1c28f885703fe 0x8bc2ae838b038a 0xfc4292890908b6)) (q (w 0x1f6c1a583d307c6 0x251c142894d03ae 0x111c255895d02ce 0x158422e856d0ad2) (w 0x19ba0b3c10b0c1a 0xfc44a3841701a2 0x59c1c2845b062e 0x59e2b0845d0c1a)))))) (q (q (q (q (q (w 0x182c44989b30565 0x1f020ebc10b06c2 0x6844604317829a 0x213c28383cf03fe) (w 0x11743568973062e 0x14143e543178a16 0xc5c1a5c9470c1a 0x11742b6856902ce)) (q (w 0x42c43541678ac2 0x2cf21c5c635062f 0x4fc3dc43cf82ce 0x106609f87b087e3) (w 0x1ec21cac0f30729 0x59c10e44a9913e 0xe141fc873e82cf 0x2a6400689c10db6))) (q (q (w 0x6ac1428011000e 0x27244a0850713f6 0x158411b891b139e 0x4fc3e042858ad2) (w 0xa140b343f98e3e 0x59e2b0845d079e 0xf3e3d6814d0d31 0xb040a689230d4d)) (q (w 0x3f42e682128957 0x12ac3dd872f1256 0x1ec2109c6550cda 0x84a255c69d029a) (w 0x1a92109c60d03ae 0x12ac10987b9029a 0x2c7a109c3cf1222 0xed416083cf83ae)))) (q (q (q (w 0x1cec329872f0cd6 0x183410989470e66 0x11742b484470a0a 0xf3a109c56102ce) (w 0xb0409f8719076a 0x12ae3a8846c879f 0x42c1b083cf0e0e 0x106620c870e879f)) (q (w 0x10641e783f10e2d 0x15a422382130692 0x84e2b0894d02ce 0x4fc356834b0e3d) (w 0x117410987c1029a 0x2c742e742138ac2 0x24ec488801900aa 0x1ccc07e89470b9a))) (q (q (w 0xd2e08587eb0fda 0x2d600c80550169 0x9ee1da827b1221 0x15a4282860d0695) (w 0x1c2c09d86c28697 0x524368434b8696 0x194c4a383cf8d4e 0x132e466892287e3)) (q (w 0x13b432a866d0a26 0x173405a869c8a0f 0x1cec07e89471276 0x42c306850703ae) (w 0x19ac4a3833a816b 0x164413d83f1016a 0x2d62b485050c1a 0x9ee08584ab0e31))))) (q (q (q (q (w 0x9ec1da81d70a0d 0x141a13dc59106c2 0x9ec40783b510aa 0x1b3a13dc10b0b22) (w 0x2d413d87170276 0x11742b484470696 0x8340d040b58ac2 0x251c49d86ad1116)) (q (w 0x1584282860d0f96 0x1c7a0d0c56d0ad2 0xd841da81a10956 0x1fcc40a88411626) (w 0x59c10980b51076 0x158422e8569088e 0x183439540b58216 0x59e2b68505128e))) (q (q (w 0x1a440b3813f0e09 0x2d422e8793029a 0x12ba0b3c56d0ac2 0x2d422e8167050a) (w 0x1e4a0b3c56d0ac2 0x141c495892305d2 0xed40eb86550cda 0x1ea42c881670f4a)) (q (w 0x2d43cd87970f46 0x15b42b48561088e 0xe6c384846a816b 0x42c1b0860b1126) (w 0x3b4163854882cf 0x10c20d0c3610216 0x2cf20ebc9690aae 0x84e2b0845d050a)))) (q (q (q (w 0x9ee3d6814b0d85 0x154125891f0031 0x42c097813101a2 0x12a423587228497) (w 0x18a42ec824b01ce 0x155c042886b0b92 0xc5422384310fb6 0xe1418e895d129a)) (q (w 0x9ec08583f508b6 0xe142b4863303fe 0x158405a83f508b6 0x1ec4160869a810b) (w 0x11f40b386308497 0x42c591834b876a 0xed44a886728737 0x92e085880f0496))) (q (q (w 0x1074125839b0e45 0x20541a588408497 0x21413d824b1076 0x2d420e8569088e) (w 0x8740858561129a 0xedc02d8890810b 0x341b081b50026 0x2ca455780070022)) (q (w 0x89c00c81d71566 0x18cc42781a703fe 0xc542b4828512ba 0xfd422d8385063a) (w 0x92e085856108ba 0x246c57a8b3b1565 0x10c436181490d32 0x2cec57e427b87ea)))))))))) (q (q (q (w 0x244448d843115ea 0x42c20e8675076a 0x111c1258b1304f6 0x158422d831508ba) (w 0x21604280b507ea 0x24aa125c2250131 0x119441b427b8996 0x15b40428278850b)) (q (w 0x1c1409f8792862b 0x10fc0eb845c8697 0x18cc1aa81a7045a 0xfd42b4856112ba) (w 0x69e2b6879f1096 0xed42c781670a0d 0x1e6c22381a70f4a 0x15b43d185610f52))) (q (q (w 0xc5410981678ad2 0x2142b680b50f2e 0x641258690834f 0x188402a8b1900b2) (w 0x69c3d2845b071a 0xd8418a81670e0a 0x1e6c3cb87a31096 0x10741fa80850f3e)) (w 0x15a42b08447016a 0x116a00cc10b0ada 0x158400c83130622 0x33))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,869295341987151919),(3,1026919682631073927),(4,127006680727726),(6,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1094496220117393614),(13,6937391252185562137352696987500616),(19,118761685377159),(23,6494010598407284031622),(29,8486430102296889712670),(31,1116998822741934174),(34,8486331036855090684078),(35,114363102224523),(41,66498447197157976588845200),(52,1582191371073917348503010435743750),(54,932325396946477086),(56,1040445877024596103),(74,16980508784),(81,465561775305978883238361762364496114368546),(82,64640729236572871077548868048787881999),(84,8117522258919379148940),(91,7121258451406152687760),(95,8485749997727039873047),(96,117659958239255),(98,117570471175457090184601610),(105,968375087236792467),(109,8929264569304701395113),(116,106115422855313),(119,117570471193471488694116358),(122,14362787926),(129,6899798441129537486876),(130,1080969473349263407),(132,120407194738827),(133,95),(141,6936786505969716838540),(147,1427417850506677007530128195947216313386287135),(154,87421509361679),(156,1117024663345430617),(163,1860055371688263706),(172,873790146729820294),(173,873792345753075846),(174,873796743799586950),(175,124804368777350),(176,14905419600110310195234),(177,614090803558139176332473483398),(178,963870386419064855),(186,107214464712872),(194,869293696008462448),(195,58639691477383589835980938),(198,139101174423733),(199,8523413684433464967302),(200,8929061902373466005673),(201,1035927981128999046),(208,309517351981630540618521722909),(210,936858133631975564),(220,58337533795941580073476154),(221,68915892971990466314748043),(222,869295894897729693),(223,12322888959833724805134),(225,1053944579064430763),(226,1053944578930204810),(233,8633913992245169733770),(238,72543260848255648392151182),(241,1067467472507117710),(243,113811735699591),(250,579413066993516285054074077322),(263,123616834470152191827386402),(264,136902151209143),(266,2028399432408039214169089823227920),(267,2271877479334687806636249575604240),(270,1573022),(279,9187564032778806075537),(282,1121528812259319953),(285,623994625255178273264523149468),(289,616566985831122729758635704488),(290,12886081600),(294,869296994879168658),(295,1089973376620331187),(296,56826413423925238221193362),(297,599232499111769452597506064552),(306,69823436044572409723961478),(316,12886425658),(317,940945658153299779342303985744),(322,8855491055973680480335),(327,517286689427102108695301729244003095109658),(331,136351656190009),(345,12322906976431257542726),(347,106114617548957),(348,8929093428670369226921),(356,123617277192009961460531234),(357,1657393389933232205),(366,7637740263871517638790),(381,12027736546106405347334),(384,29922832695026112912244742),(390,14499591248083033849922),(395,3506304),(396,75264524651099022461124785),(406,23757373539),(407,9187568539678377894089),(408,9187573052624927908041),(410,113812742332555),(412,73450914556265487358607560),(413,15704653930),(414,69521130771167260737863874),(416,12886196380),(420,113262583857230),(421,105565599809594),(422,7121294492848293650486),(423,111611101716619),(424,8855486620551492485288),(425,126456723390566),(427,7932933209995214921862),(429,2028466291749516073564784185065478),(435,1040445877024710791),(436,98967926145055),(437,32340979549720044529565710),(438,66196326490279354777616518),(439,8671005660219421614219),(440,1053955576194228362),(441,1053962173263995018),(447,9150670557827942449320),(449,1067467474789310662),(453,2891904),(455,9298244509318241714317),(457,37783396502000237560561704),(458,264946977058590268120166260767),(459,927820693511921679),(460,247607957310063223079140941863),(464,8523413690482456576143),(465,74959267587867864047075448),(466,13960339651),(482,9298244509316563935374),(483,8412670175645416308881),(485,9298212957725321977899),(486,1085494517279621265),(487,16107307120),(488,131955691233424),(492,113810125045905),(493,1522266157712302098),(495,2028404386284037923462673126735878),(498,981902380739747986),(499,614091105900292572028834799814),(505,66498705320962372790296716),(508,138551351296124),(509,14698528846),(510,8486466157489234174016),(511,76171513983568989845381297),(519,119310837670039),(522,972895731106103367),(524,119859653623898),(534,1504264403250921486),(535,8486430074260350001227),(543,837768498281513018),(552,14942425704639981224002),(553,27112816739),(555,2515266406971510306941989988876316),(559,4722911482202540408888),(560,68727262109756),(561,132506721984685),(562,62128581705807),(563,75264524470952838343073969),(564,75264524556531677361733805),(565,12765628834750780792858),(566,12765561280205473407007),(567,1179713),(568,4722762847470307696671),(569,856725236946700783730016108570),(576,23757406307),(577,1558314196654440474),(578,1089999768187879590),(579,15705358563),(580,14362828886),(581,16242262243),(582,4237642543515028428393549876454362307396730914),(589,16711983320),(598,128106460790951),(599,12483428410),(600,15571148995),(601,623997044324487282064853745838),(608,127006881923177),(609,13282160193960348811304),(611,103916131229862),(612,76171219020334484220641449),(617,1080992019110232232),(618,579422437386256546727319494803),(619,5030631862747612108302154076405898),(621,963872585375948886),(628,37783101309046414865981457),(635,70729023469513376347185294),(636,2535600817311215543840439949131810),(638,13429788193594314162220),(639,623997044324478254521815269548),(640,118208171483271),(643,1020120927764879247327212830800),(644,118210050646163),(651,968361341193633816),(652,70428415436174596618125454),(654,8929192493016616616070),(657,7707912406611942490279523723739196),(661,131955757547609),(667,1675405039931916340),(668,1675407238955171892),(669,1139547611231748280),(674,109411771653779054783848495),(675,623997044361407791257462669479),(676,232760536037143348928926007322),(680,9298239996920776065112),(684,623997044361407791257462661287),(687,963872582959571002),(702,38689094629935189449990173),(704,4612194984015461744688),(706,139104932995265),(707,13356005721448724906026),(709,28455207006),(710,136355549028477),(718,14351864145614343323654),(719,8486466158039661658246),(720,14499438098204019736582),(721,118211594018951),(722,14315123789751604543522),(723,14942159955973048975366),(724,15089733908562725388294),(725,15089887040847405711394),(726,3449143),(727,3481969),(728,3514655),(729,3547451),(732,136904768495797),(733,3186971),(734,113810125070475),(735,3547423),(736,3318049),(737,14499591230488700059682),(738,38689574254271261716135983),(739,14794739135668052885538),(741,3187043),(742,96217939001483),(743,309519165923712734181814820878),(744,1040455773166624934),(746,20335034462),(748,3547439),(751,122406174417886809864421391),(752,15369437304),(753,1400645325454360590),(756,3547447),(757,136343804387383),(760,70730204160229230425260170),(761,108202661326189092844003375),(763,80273610948709),(765,3547457),(766,4722789852024635015190),(767,76473745663680668939780273),(768,1040432681274704047),(769,3318099),(770,14942313105852063088706),(771,15052993570294320398402),(775,3481935),(776,3514703),(779,1053944579802652841),(780,1139547609419415733),(781,4722789854223926640666),(782,3449175),(783,3514711),(785,3416411),(786,1121523865061171369),(787,14362476630),(788,3514715),(790,7637780809464249835658),(791,1035908187906162790),(794,3514721),(795,4722789854223926706202),(796,76171477090079192823234716),(797,133050705985670),(800,3449191),(801,3481959),(802,2271889873848535090615370251567138),(804,3416427),(806,3481963),(809,1080944184179867760),(811,76171514204269013099806900),(812,103915594293390),(816,702641815480746012),(818,2028404386284037923464322595749894),(819,69823804979453883109982342),(820,1116998272918487097),(821,1053922586415644778),(824,38690238436166247341867100),(828,15200693646216236204092),(829,28186771550),(831,114363102478407),(832,11806479192865622130736),(837,100949254004974105169363023),(838,936862532618010763),(843,1121523863249158325),(858,80273610948632),(878,113810125013137),(882,963870385950048399),(895,12765561280206010277919),(896,116009685147786),(900,10670530575),(905,1080949682140225564),(912,8006783231187345358982),(913,15705047146),(915,819735405792378934),(917,837749804301860922),(919,864771402066083904),(920,8634058125577939419334),(921,927821796849270862),(922,1135024762164027481),(925,981864992377716826),(926,9298244509318241714380),(929,9187573055923462799573),(931,16617114724944771795730637837180223498),(933,990879339733221515),(938,1135006073687965820),(941,869290946491195534),(942,119311374639304),(943,579421832554398342737652990090),(944,114852675792881974466011165),(945,3539072),(946,14697709592),(947,8892357580805304344770),(948,1085481323206942862),(949,125908511481958),(950,123615100291544634567647238),(953,851282596369686674),(954,117269494144196338226946082),(958,38689426680315922522431502),(986,864790096045736000),(995,8892267487368790024334),(997,1134987379708313724),(998,119861331779735),(999,990895282651758619),(1000,122105197422654854925770786),(1001,7121262966551994310710),(1002,145657470096019569166547312004427082432546),(1003,1094475876803010707),(1020,14315123807345938333762),(1021,626472924366146514227314466984),(1022,128657222615129),(1025,16644751449),(1045,100948774286038799349047313),(1060,1504246261309063238),(1062,8634058125027780444298),(1063,132504104575133),(1064,1139516820879220912),(1065,8486484160886587252763),(1068,4722789871818260496410),(1069,1085463729074946190),(1070,1080950781651853342),(1071,74962256293719262832951494),(1072,972895730972352647),(1073,8523422700980246069390),(1074,68916778559838786648817806),(1075,4612194984016132948048),(1076,11142297321521979711530),(1078,4722789847626051567654),(1079,5111783787408652626005325860470984),(1080,11142315338119512449038),(1081,9298212923638247186507),(1082,968374535870169230),(1083,11437526296992653131814),(1085,101167351849095),(1091,1121528814205984944),(1092,113811198828698),(1094,6973580914923319853086),(1095,132504104657065),(1097,3383643),(1098,9335043399328464011404),(1099,3416379),(1100,6862904954082770862138),(1102,1040449725382910154),(1104,12953518253),(1105,1044962121573064870),(1106,3481903),(1109,3416445),(1110,69823878667341090608521391),(1115,8855414554161495736464),(1117,2580791),(1118,120410952949907),(1119,8486322025257252274310),(1121,1139547611231748312),(1122,139104395731117),(1123,15503745190),(1124,1035947225669755014),(1125,13208413754460270542886),(1128,134702658117778),(1129,16644964481),(1130,16711983288),(1133,8855414550312466382990),(1134,1040445877024571527),(1135,94905289007702009469853725),(1137,132506721845357),(1138,76171219020309195453202601),(1139,9298010295746184970396),(1140,4722911475605470642232),(1141,9187564044322335940742),(1143,1135037413930401964),(1145,8523413693231168536719),(1146,11142315338119445266446),(1147,936862532081139847),(1148,100615985438855),(1149,76171218835662161023672476),(1150,9150639005139001606187),(1151,117659959222411),(1153,1982620),(1154,1121528813870399654),(1155,113810125013127),(1157,7084261359569871495198),(1158,1121528813870096557),(1159,576949579437753854169768378502),(1160,131955220938833),(1161,7121204400513036157064),(1163,70730204160228680669446282),(1164,11585118260682304167978),(1165,106114483200145),(1166,13577871088677286715472),(1167,747786514375139103323181146126),(1168,1396207697464320022),(1169,14020088508102268911676),(1170,1049465171377447046),(1171,12885639232),(1173,13577366650333239574576),(1174,1040449725315760270),(1175,114363102093451),(1177,12885917760),(1178,1026919682631098536),(1180,136903694680169),(1181,87421711663243),(1182,1121515066820534441),(1183,1914089222441615402),(1184,12953493680),(1186,1116998823077920948),(1187,87421711687819),(1188,8117436682278578323596),(1189,1085495067438227601),(1190,16913006721),(1193,68725584314442),(1194,2028466290842674116885172300431366),(1195,127007620407462),(1196,1121528813870252208),(1197,2028466291749516060052333485178886),(1199,1040449725517127830),(1200,12953550905),(1201,936862535235395729),(1202,120407194837134),(1203,1657386792527921231),(1204,106115221594269),(1205,1035925232752582790),(1206,139101174431901),(1207,1080992019110232231),(1208,27918336094),(1209,1135020365459718225),(1210,11437373169657520209951),(1211,4722789853673566847002),(1212,657604719695413273),(1214,100615985537171),(1215,8486331036855090659496),(1216,80274013634694),(1217,70126220951341723301773506),(1218,1121530463808970968),(1219,9298280542513911234761),(1222,36272091504896278249619508),(1223,6715330993793694048310),(1224,1121528814205984976),(1225,69521130771167260804972683),(1226,1540278906819895321),(1227,7158129430352400441490),(1229,927828394320977935),(1230,10671472663),(1232,62871780391747587306209334),(1233,11142702718605899153446),(1234,108202698242195238399959087),(1235,1085495067505197165),(1237,4612109392530448465962),(1238,873796744135131270),(1239,8633913992245169840270),(1242,1085494518957662409),(1243,132504104698001),(1244,103375480398456633684475911),(1245,12886196368),(1247,1040432681274695830),(1249,846853144571350802404473471046),(1250,599232499222458924788975255720),(1251,1085495067505336465),(1252,16175112368),(1255,132504104665233),(1256,113812541137055),(1258,1121502422705299632),(1260,8560329705972183711912),(1261,1026919682631073959),(1263,1139543210835968173),(1264,9187505488733838868674),(1265,1425454),(1266,1139547610493149365),(1267,1121529912375042229),(1268,8412584591307564245127),(1270,564559297937638673671957897362),(1271,9298194954321929101383),(1273,8412526042313250930856),(1276,1135037413930442924),(1277,9298244509318241452204),(1278,8523413693231168536710),(1280,1094503917571063974),(1282,1094503917638443174),(1283,101716571013289),(1285,7158165463545855164550),(1286,138553096110173),(1287,824254950485901447),(1288,136349911556124),(1289,837755298839748666),(1290,69520060742900351029821599),(1291,27381252195),(1293,118208171581587),(1295,9187577558973266985127),(1296,9187505475537685807239),(1299,810742502202245148),(1300,106115422945461),(1301,7195099482442733838508),(1302,8855148803289835233310),(1303,91819892392071),(1304,136902151110825),(1305,8633787863964255625246),(1306,96768768532615),(1307,9298280541963685331113),(1310,1139516821147680944),(1312,7600923328665922953231),(1313,13355929156955920621615),(1314,1135026963468754974),(1315,1837536825540509748),(1317,16913465473),(1318,1121502422369714342),(1322,1121523865061171383),(1323,16643727447),(1324,86869539495966),(1327,117661569327182),(1328,1103483076057931942),(1329,38690090848697360352739384),(1330,16241074263),(1331,1139516820946280621),(1332,8929061902373466046630),(1333,15771877406),(1334,7121294485151041167390),(1335,9187347845151808798750),(1336,75264635363083714307678375),(1337,69521130766643865874161798),(1338,9187532497135450030186),(1340,75264635363083714307678358),(1341,105563585773593),(1342,7158129430351393734795),(1343,1089999768255258822),(1346,13355924648408021327914),(1347,7121271967152904314910),(1349,4624869764775942602002249773301894),(1350,8412584591307564245134),(1353,1116991675178483832),(1354,1135012665455501376),(1355,133052987965608),(1356,124806650757288),(1358,69823878775441777262977166),(1359,8412526040113757872262),(1361,1040432681274720431),(1364,868376),(1365,824246153117777944),(1366,98967590600728),(1367,1053941280395296874),(1368,1135026962529230864),(1369,927840490828922958),(1370,8486430115490425069607),(1371,981870484633411611),(1375,810742502202146832),(1376,1278096),(1377,711654509138894875),(1378,12987052815129657344025),(1380,1035926881885814886),(1382,1085495067438088337),(1383,233104854622302),(1384,106115489988665),(1385,87421510344839),(1386,11437247068317056942099),(1387,109412398870107956040917039),(1388,106115489980561),(1389,106115489964177),(1390,96217939001489),(1391,1693423836756484184),(1392,4612194984015730294826),(1394,297140974382909596262176669748),(1395,1121530463808970936),(1397,9187573055923462774873),(1398,16624574905800796888285198),(1399,3383424),(1401,1121529912375124149),(1402,136902151151773),(1403,13872496536164938293303),(1406,1080962878159519856),(1407,1135035763588415581),(1408,8523413675636834746439),(1409,1121529913448792245),(1412,8633945489401927565418),(1414,8892353066758370107560),(1415,9150639005135377129515),(1416,6369300612288459218998474782474287),(1417,16913399937),(1418,8855491099955487432747),(1419,1080963428250927248),(1421,911200037070355696843114283038),(1425,16107700336),(1426,1572895),(1427,1294401),(1428,981883686357368922),(1431,1294492),(1432,98967590600860),(1433,139101174341777),(1435,138552827412569),(1437,136902151053457),(1438,1294480),(1440,13825704014),(1441,138553096011869),(1443,16107405424),(1445,6789212565475876470904),(1451,1085495066498629805),(1453,9298280541963685470377),(1455,9298140900131283918875),(1457,9298244509318174482601),(1458,113257281626136),(1461,9187564043225643098295),(1463,5111783787408652625982233968566452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab202cc2331461 0x42c3f989731056 0x5f42ea81ee810b 0x1ac33540b58216) (w 0x69e519871882cf 0x75e151893d1461 0x203a109c21f1461 0x2b22125c7e3076a)) (q (w 0xc4657a8b3b1236 0x1c62189c2290799 0xbb218ac70b076a 0x11bc12243858416) (w 0xe362cb87f0848b 0x23f21cdc5971525 0x2b6459e43cd8b2e 0xfd60b484c887e3))) (q (q (w 0x1ad2218c5910fe5 0xc7c22d445d928e 0x4fc38e431d863a 0xc7e0858858827f) (w 0xa020d1c1a30bfd 0x42c202445b8f9a 0x4a60858128880b 0x10e221dc10b0875)) (q (w 0x42c21b44398216 0x11f6085847c886f 0x102a204c10b0811 0x42c203440b8216) (w 0x10f6085843c880f 0xe7a1cec10b0739 0x42c2fe439f8216 0x117e085845e8953)))) (q (q (q (w 0x25c2255c10b0cf5 0x42c2c544c98216 0x141608589768997 0x6a289c10b1385) (w 0x42c4d5401b8216 0x15c6085857c8aaf 0x18da2bec10b10cd 0x42c2a4458b8216)) (q (w 0x16d60858ac48a93 0x2b822e4c10b159d 0x42c14745d58216 0x171608585c4851f) (w 0x49a2c0c10b0b01 0x42c43641278216 0x182e085877c8bfb 0x12306c10b0c35))) (q (q (w 0x42c53140058216 0x186e08586708c27 0xfa310c10b11d1 0x8c507403f8216) (w 0x20f42c288448217 0x278a315c5990b22 0x1344312463383f2 0x5ac26882a30cae)) (q (w 0x187c20446258b0a 0x3040b287028c6f 0x5961238b4a8183 0x271222dc45b0a5d) (w 0x940c942438486 0xa8c15089f2804b 0x195e01382648327 0x24ec09980d70a39))))) (q (q (q (q (w 0x1bdc4b288108a3b 0x1572337c4550896 0xe72338c29b14c2 0xaf4176467380ca) (w 0x6cc2d381610512 0x7ac0bc817b035e 0x19d62fd85d903da 0x19de037806b0c75)) (q (w 0xebc1c5c38b08f9 0x19f60a586d28cf7 0xe2e2cb84230715 0x251c35481490da5) (w 0x158c24288308d37 0x26dc421883d0c26 0x2ccc16f82871442 0x11e4337884512da))) (q (q (w 0x1b4c0a486a91046 0x11e628e880114ca 0x20c408e809300e1 0x210c4a2861304c2) (w 0x2ccc1438a2105ee 0x26dc41e882312da 0xd640a386308cdf 0x1c41d783ad0b6a)) (q (w 0x166414a86131062 0x2a5a0a3c4650fde 0x210c59d8adb15ea 0x1fbc3378845028e) (w 0x26dc41e859908ca 0x1e3407388110da6 0x14744008a6512ca 0x244c54b41478262)))) (q (q (q (w 0x19be16d82d70222 0x44c2cc867b012d 0x19bc4db8147107a 0xac4008a6508f2) (w 0x147406a8029003e 0x1ef433b863b0262 0x1b4c0a486a90cfa 0x119441e40d58d36)) (q (w 0x44e1ec87ef136e 0x19b433d84b90a45 0x2bbc41e82950c42 0x2cec2c884651086) (w 0xb7c54b88450462 0x44c15d82db05ae 0x1352089c3d90fde 0x211422588110ade))) (q (q (w 0x45c08c804f05be 0xf645328113088e 0x33c05688010f1a 0x35406880b1014e) (w 0x1ef436981490d52 0x1b4a067c9030cfa 0x33e067871b0276 0x4bc07d86770265)) (q (w 0x50438d86a90dee 0x33c369813b0292 0x4a42df8762819f 0x44e52a803e81ab) (w 0x132203cc07910b5 0x2c53e41199156 0x11e60d6860c828f 0x210a26ac1b50a09)))))) (q (q (q (q (q (w 0x572282c5970c56 0x245c1d6415d80fa 0x7640ef809c8a3b 0xe3e1c7811c813b) (w 0x148e00680071515 0x25342b0859b0f79 0xc03e8a728b7f 0x12c203ec1c3038a)) (q (w 0x30c3bc41c3898a 0x72c158462b8d7a 0xa5c33441cb83a2 0x13142588982852f) (w 0x19a6001851c8963 0x23ac01680030be1 0x19be2d784ca8be3 0x139233bc61f0815))) (q (q (w 0x4a233dc15302ae 0xf2428f412980ca 0x1ba40a086c48cfb 0x132a244c48909b6) (w 0xb4c12844db927e 0x1226244862684a3 0x2c0a313c25f0d2d 0x193426546978542)) (q (w 0x163c57786788d37 0x940fb467989da 0x113421d402583f2 0x19160cd864483ef) (w 0x136a354c611062d 0x1d9c23444db86c2 0x46608c85828da7 0x181e20f84210c0d)))) (q (q (q (w 0x7da345c6a90d15 0x18dc18b41f781da 0x46236dc3270c6f 0x256c20241198582) (w 0x12040bf84a68dd3 0x120645085be82ff 0x1392253c56d1079 0x3cc3d244e58d36)) (q (w 0x140c1bf469b901e 0x82c0f4437f82d2 0x1a0c14a86aa8a07 0x8441ff82f88def) (w 0x10c28c43ff853e 0x1f228cc083125e 0x21d41b7890f0382 0xa6c31680030a32))) (q (q (w 0x1f60b7816b0106 0x5ac0e0c35509a5 0xf6a1b7cb6f0ab6 0xf6e204840b07d2) (w 0x4642bf83ed0a6d 0xfa6577866d0582 0x1b32216c42d0fe5 0x14de38a85198276)) (q (w 0xc5a38dc4250d05 0x52c5b247378b7e 0x92612480ce8e7f 0xba1ffc56707fd) (w 0x29a2025c0030096 0x10c20d1c19d0346 0x1c7a1c6c38d0b0a 0x15b431d474d8b22))))) (q (q (q (q (w 0xa94573463b8e56 0x5a40b7822f0a7a 0xa6c29f8ae6845f 0x14fc22d89e6854b) (w 0xbe222dc29b048e 0xd0c2874751844a 0x30c204433f867e 0x4ca3b7c4250eb3)) (q (w 0x1dc60418889015a 0x156c46483f710c9 0x20c4e8807d0226 0xa7c316800311aa) (w 0x51c444407d807e 0x236a1fbc9d1044a 0xcbc487462d8e42 0x894316811310de))) (q (q (w 0xfc014818903e6 0x299c2938558865f 0x26fc0c0825d1696 0x152c141828114f2) (w 0xbe2293c03f053e 0x156601f829f0436 0x2acc390c2670421 0xfc14f818114e2)) (q (w 0x131c10845598ab2 0x1f0c14f88d513da 0xbe401f8a4d015e 0x149c01f829f0ab2) (w 0x1df614f82f88ab3 0x36403e4781807e 0x44c464886480fb 0x23542cf890f060a)))) (q (q (q (w 0xd423c6c03f053e 0x18b4089832f06da 0x150c03e878d01a6 0x29c40f881f316de) (w 0x2354014827d0312 0x87c112803f053e 0x56c45b804680fb 0x7f446d802b0666)) (q (w 0x11c011815c808f 0x156c1b78355118e 0x29a4057867104ba 0xfc14f807d149a) (w 0x20c06f407d844a 0x12dc2e880470056 0x27941aa84d3118e 0x293453480af0ce2))) (q (q (w 0x158c245803f053e 0x7cc2a08a8c808f 0x235403e804714e2 0x87c112803f053e) (w 0x7cc29f8a8c808f 0x11c0b28a4d14e2 0x15643c0821f0436 0xa7c46a854b0a4e)) (q (w 0xc141d64047807e 0xdf41d5407d8606 0x144f140d3875a 0x642023c04701bf) (w 0x2c4a089c29d0ac2 0x11c2cc8047012a 0x29341aa896e808f 0x2561238af30d2e))))))) (q (q (q (q (q (q (w 0x293412385911089 0x56c2408b4a82b7 0x56e2a5829f149a 0x57614c84c705e9) (w 0x56e002815b1495 0x25fc014890d153d 0xf042f841918502 0x147c43d85690ad6)) (q (w 0x24340f088eb0486 0x27540c88b4b16ae 0x64614f88d50a96 0x23540c8822d13b5) (w 0x119c17c4191853e 0x64614f81910422 0x6440f8ca4b007d 0x56e02389e302b6))) (q (q (w 0x7c43128569146d 0x56e023815b0466 0x223c462818d0735 0x158428241918b0a) (w 0x11c0ad8585007e 0x56c1c6800482b7 0x1fba0adc04713c6 0x4dc37342438ad2)) (q (w 0x15cc22d89f3037a 0x90c24385851392 0xe3401f829f0c02 0xfec023815b044e) (w 0x61c0ea8078837b 0x15ac22d87d713e6 0x121c0de870b0fde 0x27543e189c90486)))) (q (q (q (w 0x56c113829f0c02 0x1e6023838d007e 0x1e40b484d109fd 0xe3401f829f0b0a) (w 0x1f0c023815b044e 0x122c1d081fa80f3 0xdfc2b189df0312 0xfc4f98a4b0ac2)) (q (w 0x272414c829f053a 0x1e411382f9044e 0x159c023c04702b6 0x1e41ff81f080f3) (w 0x9245264047808e 0x56e084866a80f3 0x40a0c3c5050b7d 0xe342df4103820e))) (q (q (w 0x51e0078146837b 0x6820c8c1910b7d 0x5a402541a1889e 0x264c1d2833c8097) (w 0x6a60d483568487 0x19120bac1750a45 0x70c1174249891e 0x9f62c7861a845f)) (q (w 0x184a14cc58f0a0d 0x164c08c429d8b2a 0xa6e14d87fa8233 0x27e2182c22713c5) (w 0x8be4438959045e 0x1c0a197c38106e5 0x804124433d9216 0xd56294841286a3))))) (q (q (q (q (w 0xfc0f8819111a5 0x86c32c82f6807f 0x7c601c811a8323 0x5ac01f829f0345) (w 0x133429d80da8347 0x9fa06dc03f053e 0x152c2f08b4b13b6 0x68a13fc03f053e)) (q (w 0x63413f80db81b6 0x44c13f418d85f2 0xfc14f818c8227 0xa7c5338112831b) (w 0x6345894113807e 0xfc14f83ff0902 0x91c2078484831b 0xe440b586190536))) (q (q (w 0xa7c1418a4d008e 0x139c0e9416b807e 0x94a085c10b096e 0x36c14d827f14ce) (w 0x68e01f829f0bfe 0x62413f856302d5 0x63406f416b94ce 0x214451e8113048f)) (q (w 0x5aa089c03f053e 0x68c06d803f053e 0x159c0c680df0226 0x21ec015810a81b7) (w 0x26fc03c88c7135a 0xfc14f81891546 0x23441b786708217 0x17842b48a35151a)))) (q (q (q (w 0x91c08580db0a96 0x293414180af00f2 0x44e01f829f10f6 0x97433881c10ab5) (w 0x36c14f8b6f0572 0x1e452682470216 0x7d44ea416b807e 0x178443d811313d2)) (q (w 0x25403c829f0a96 0xfc123810b02d6 0xbe410d8a2a80f3 0x5ac04a80791416) (w 0xa7c5268283015e 0x1e6123810b007e 0xa7c03c81f305f1 0x2752057c03f048e))) (q (q (w 0x25413f821b0cb2 0x42c03c8181007e 0x151a04ac0af048e 0x287c06d80950e42) (w 0x1e401f810b053e 0x99c0dd4079848e 0x287c4b581f3033a 0x256001854b0bc2)) (q (w 0x29340ae89ed01bd 0x178410882f9012a 0x63401f829f0a96 0x3e03c800b001e) (w 0x91c30088ad0421 0xfc14f854b0bc2 0x1df401f400f801e 0xa942078a7e80f3)))))) (q (q (q (q (q (w 0xa04022831916d6 0xfc14f80470722 0x3c116823304fe 0x1140b28186808b) (w 0x8cc0f2829f0a96 0x1401f800f045a 0x1142b48186808b 0xbe2002c079000a)) (q (w 0xa7c00289e3044e 0x2052002c03f001e 0x6f42c8800f90e6 0x3c216403f9626) (w 0x1efa007c7f31082 0xcf438e4045827e 0x1eec148883e808f 0x2b0c30640798f16))) (q (q (w 0x1c6403287ec812b 0x36e54a87b0815f 0x1e9206fc3270809 0x109c36d410b876a) (w 0x306358870d0182 0x1e6c0758ac30dc1 0x6d430640eb956e 0x1c7421386b08227)) (q (w 0xeac0208264827f 0x28a2020c861113a 0x17c05a415d8542 0x31c56a41658366) (w 0xdd41bd84de82d7 0x221c1c389588303 0x6265b18b0c830f 0x17f42fc826d0d01)))) (q (q (q (w 0xb040da8aef0b8a 0x1abc0a286bc831b 0x22fc0168668833b 0x21a2016c08303fa) (w 0x18441cf41a3836a 0x137432085f2837b 0x1aa41cf80b50956 0xe6430641c1864e)) (q (w 0x112c1c541f38b16 0x15ac2b080da83eb 0x404569896481b7 0x79c59287068423) (w 0x79e002872f000a 0x86e3dd81051255 0x33a123c66f0a29 0x8c47b42538ada))) (q (q (w 0x165c2c88b0884cb 0x424330427f8b7e 0x21a42ef84528213 0xcb2140c1b510e2) (w 0x5842e585df016a 0xa0410182070b4a 0x4b2140c1b515ae 0x4ba141c0fd00d6)) (q (w 0x25e428b429b81ce 0x26d206bc0d101ae 0x1cf4190834706aa 0x261446183210662) (w 0x27240c389e10e86 0x241214fc4c50386 0xc82152c9db1532 0x112c13d42b981a6))))) (q (q (q (q (w 0xf8c059852e8633 0x4bc099803d021a 0x14602889488663 0xae6199876b0571) (w 0x42025c06b0095 0xfa219ec2d705b6 0x2464107c20f0cbe 0xd1e3b185b309da)) (q (w 0x8fc2c5812104e5 0xb043b185e90512 0xd1c57285108243 0x16cc2e485af1232) (w 0xb0433c83ed0ec6 0xd1e276811906f2 0xde41a383450fa9 0x1a042c08511051a))) (q (q (w 0x1d8c2fd85c90b5e 0x464160867907da 0x1f643a7820f09da 0x13b4285858d104a) (w 0xa6a08cc7a71072 0x9cc2c5871d017a 0x464144823f0242 0x142c2c687630bd2)) (q (w 0x258208cc7a70582 0xe640f984a90576 0x1d8c2ec81eb03da 0xa1c0f982748243) (w 0x7ce17b82f90576 0x1d8c2f4812103fe 0x1d8c2f481f28243 0x83e07e85cc83e7)))) (q (q (q (w 0x1d62139c29504e9 0x10d44244289884e 0x7ec25683aa851b 0x15a4067429b8a42) (w 0x7c60f88130868f 0x33a1aac56b019d 0x1aa415943578ac2 0xdb62b486ce8567)) (q (w 0x33a00cc019019d 0x8a4566436f87ba 0x11ec1ad884886eb 0xc9c36d840b0842) (w 0xde618b861f0c22 0xdee23a84030871 0x255403183290739 0x11ec20f8475086e))) (q (q (w 0x2841bd437d8842 0xc9c06f837d0816 0x6fc03183788143 0x18a4050847b0806) (w 0x28618b86110c3e 0xd6a06fc28d08f9 0x2941cf836102fe 0xec423b87f90b96)) (q (w 0x18d432180df0766 0xf5439b84cb0c52 0x541bc40a5864e 0x3ec09986b5017a) (w 0x1acc1078add00e6 0xb940ce859b0d92 0x29206fc46f164e 0x37c35b87370c22)))))))) (q (q (q (q (q (q (q (w 0x166c36486bf0d66 0x286c35a40a585ca 0x1b140bfc501128e 0xb940ce80a5037f) (w 0x1b12052c46f164e 0x1cc06f81330a2e 0x674593846f041e 0x2840df40df85ca)) (q (w 0x1acc05280df0d6e 0xb940ce859b0d92 0x672050c46f164e 0x11bc59382e502fe) (w 0x37e47f8282814b 0x3dc33a82e90c19 0x11f20dfc05f0366 0x9e2141c4490762))) (q (q (w 0x1afc35981bf0ada 0x6fe2cd82e50d92 0x1ad40148a0103a5 0x1cc07f80fb0266) (w 0x256c0df86b715ba 0xc9419484010506 0x166c36486b30646 0x6fe06783d7164e)) (q (w 0xe7c23b80310875 0x1ba2146c3631092 0xecc1d8847b1372 0xd841b6435b9092) (w 0x37c0df828d06b6 0x18c4308861f0c52 0x1ae43b18aef062e 0x6742cd86c90d66)))) (q (q (q (w 0x1b342378b2705ca 0x29436280cf0142 0x23e44be845c8143 0x18a41be8406814b) (w 0xc5c04f86110c3e 0x1b1405e806f0d6a 0x1acc0bf812f0262 0x37e56e86b70d92)) (q (w 0x251c06f80e7063d 0x2841ab86d70896 0xb940ce80a50b36 0x692050c46f164e) (w 0x37e1e180d3009e 0x6961d6834706e5 0x1ad4015843301be 0x251c1ec813301f6))) (q (q (w 0x67405086c300ea 0x2862378b2705ca 0x284363810107b1 0x11bc59382e5033a) (w 0x82c2c0876481bf 0x37c56e86b70e7e 0x40423785650dae 0x1b1c172819d164e)) (q (w 0x122c25841bf8142 0x7042b586cd130e 0x1b1420e856f0d9e 0x122c580428d8d86) (w 0x7042b586370d9a 0x1b0c35c86b70d9e 0xa341adc56f017a 0xa3636286b70d72))))) (q (q (q (q (w 0x1b441468a5706b5 0x1b1456e859b037e 0x15944b2805501be 0x4bc23780a50422) (w 0xb940ce8b270202 0x6740bf80a10d8e 0x296172846f164e 0xa0206fc1b5024d)) (q (w 0x1764326823f0482 0x37e3b184cb01be 0x166436a85850da1 0x8c41b441278b2e) (w 0x67617a82f704c6 0x49e2c881270dad 0x6fe23586230991 0x1b0c1fb81130d6d))) (q (q (w 0x1b3c36b82c7037e 0x1aec06785690ac2 0x1ac09880e7020e 0x1b1c22681270d6a) (w 0xd84554406b8a02 0x1abc22681270ae2 0x1aec09980750d86 0x2cbc035850901a2)) (q (w 0x1b1c05286bd0d5e 0x1054339406b86aa 0xf4c308841d017a 0xc7c18b846501aa) (w 0x1ac40938065076a 0x9c412b85a4820f 0x6cc1ef80c50b16 0x182c05a82070392)))) (q (q (q (w 0x3244af86cd017e 0x1afc35980d5017a 0x2fe3b185e90d92 0x129420e89390da9) (w 0xebc191847d1196 0xa1c09383a9075a 0x24b4366817d04ea 0xd6405f8055024a)) (q (w 0xf4c31886290876 0x2bbc18b85e90c82 0x1ae43b184ab063e 0x29435e8127000a) (w 0x1b0c1aa86c701e6 0x3cc05286bd020e 0x2fe35883550d8e 0x162c30681950cc9))) (q (q (w 0x250415d80c9155a 0x213c11b89b703e6 0x1b2435f80bf0da2 0x1af400286b9024e) (w 0xd5436380f3014a 0x2fe035817f0d62 0xaec5568479140d 0x246c17c83f11282)) (q (w 0x1b1c0bf86b101e6 0x894093806b06aa 0x31635b80a50d7a 0xbdc368891d0b11) (w 0x1b5c16f89b7033a 0x2fc223844b08ee 0x49c5778655018a 0x5fc35883550d8e)))))) (q (q (q (q (q (w 0x2fe05286bd00d6 0x2512062c2a104d1 0x32600282f7162e 0xf342c285991629) (w 0x166413f410793c6 0x41c2c883ca824b 0x382083c1e50b7e 0x16443aa419d815a)) (q (w 0x41e1298106837f 0x1ab20e4c5911069 0xb3c0df41f38b22 0x16fa12bc5bf05a2) (w 0x4d413b4127824e 0x142c8879084d3 0x30c093427f8b7e 0x14b420d428184fe))) (q (q (w 0x1294191828101ea 0x2f406786970972 0x174c2d6864104ee 0x72413f886902fa) (w 0x6fc150825d15ce 0x7fc11e80051496 0x9762df822d0466 0xe6c12c82f50b7d)) (q (w 0x8b4083825d0b0a 0x93a12cc5bf0466 0x964589424f8ac2 0x9662df82f706ae) (w 0x14127c2d5049d 0x96412ec25b0b7e 0x19f40f081be8503 0x10c40f98237046a)))) (q (q (q (w 0x292c3a6806500ae 0x96412d82810b7e 0x16fc16f8b2e80cb 0x24340e441e184b2) (w 0xaa41b582e302fa 0x8d613f8a4b0576 0x6fa140c5910f51 0x5f416d81c916c6)) (q (w 0x94c140836b046a 0x16fc03281e104fe 0x96412d82bb047a 0x93c5894065824a) (w 0x78612d85bf000a 0x6fa11ac26906d5 0x292c2df8b63121a 0xab445d8234849f))) (q (q (w 0x143b982810166 0x9fc15d823d0b7e 0x93c0e4817d056a 0x784032825d04fe) (w 0x41c12c825b024a 0x16fc5ad8a4a80cb 0x14943ae855c8167 0x10c403e86d283c3)) (q (w 0x16e525805500b6 0xfc30885910109 0x11a40f787670bae 0x7cc525810700b6) (w 0x9d402a899c807f 0x17b445285ad03de 0x178c13a407d8bde 0x4bc09880bd00aa))))) (q (q (q (q (w 0xa1c03e82b101ce 0x95c140817d05f2 0x9fc2df82bb0166 0x1f34198407d820e) (w 0x14bc267856b03c2 0x99c16b862715e6 0x1f417781d9037e 0x16fc5258065019e)) (q (w 0x2cc12b849d090e 0x1314313824e80fb 0x1f6525807d0392 0x131425986970915) (w 0x2ac05c4085800a 0x2bcc062852f07de 0x21424380cf0a7e 0x1940f282a112d2))) (q (q (w 0x2ae03e85bf1496 0x9d42f3861f1329 0xfc1ee80f50186 0x14bc2b5830707a6) (w 0x8b413f8065000a 0x49c067803f8b7e 0x2b6c17982870aa6 0x7240df817d045a)) (q (w 0x125c26284d1090e 0x1f42df827f1496 0x238c27040658156 0x149420b40b9824a) (w 0x1405e80c301ea 0x7ba062c27f0b7e 0x9d42f288a500b6 0xfc29e8555018a)))) (q (q (q (w 0xbcc0f98287024e 0x6fc0b8822d15b6 0x12740be80b3090e 0x16fc13f8a4b020e) (w 0xfe06780ab00fa 0xc8c1908aeb0811 0x9d40bb84b512ae 0x192c06185e90c3a)) (q (w 0x2e414381270c9e 0x11fc0c382f301ea 0x62414f89c90a42 0xfc0e484b30386) (w 0x41c0f28005019e 0x1f42df827f1496 0x33a01fc0650156 0x4ec093405b8a7e))) (q (q (w 0xfe1ab803f0e9a 0x1963878ac308e5 0x2c4a03ec3df0559 0x2c4a01fc357007e) (w 0xd1c01f40ab86ae 0x2ce19c80ce807f 0x16fc15182a1037d 0x3161ab8a4a8173)) (q (w 0x16405c890d0049 0xd5c00282f905ee 0x278c2df8227018a 0x2e61ab8b13007e) (w 0x64a083caf3019d 0x31417c82f703aa 0x16fc11389c90172 0xfe055803f13c6))))))) (q (q (q (q (q (q (w 0x47c59282b7165d 0x30c052862a8157 0x29605286bc8173 0x1c12062c27b166d) (w 0x496383871f0d02 0x91a093c03f0709 0x7640544187807e 0xe2402940a983b6)) (q (w 0x14e130825f023a 0x54c0aa815115d9 0x64e52c871c823b 0x33a0dfc3e1019d) (w 0xfc17641c38a5e 0x76601f854e8393 0x33a0f0c03f0a99 0xfc28741ef87c6))) (q (q (w 0x8b601f858283e7 0x15fa11ac03f0a21 0xfc23e4247807e 0x95e01f84a8849f) (w 0x2bba12cc03f08e1 0xfc22f425b807e 0x99e01f876284bb 0x1322134c03f0955)) (q (w 0xfc18b427f807e 0xa3601f84ca8503 0x1712147c03f051d 0xfc2fe429f807e) (w 0xad601f8ade855b 0x1882167c03f0c19 0xfc3b042d1807e 0x2d601f80b485ab)))) (q (q (q (w 0x1b6a176ca05019d 0xfc27242f3807e 0xc7e01f84da862f 0x352190c03f0d15) (w 0x8bc06740d5807e 0xcc601f833e845f 0x1352060c03f0181 0xfc04a4339807e)) (q (w 0x59601f8164812b 0x702089c03f0225 0x36c06741c1807e 0x36e01f8120819f) (w 0xaca090c03f0319 0xfc141418d807e 0xfe01f80de8507 0x239206fc60f0519))) (q (q (w 0xa3c158416982d2 0xa3e076844f058e 0x1ee43d681a10dc5 0x7fc17b81048343) (w 0x2cec1a682f6820b 0x7ea159c14b0ef2 0x8860c1822100e6 0x140450d89470e4d)) (q (w 0x1b7c0a086b8858f 0x11dc101892a867f 0x13e43c4822d091a 0x19b432682ed097e) (w 0xa34168825d0caa 0x1e1c110875704b6 0x1e443bd8725053a 0xaec3c782c71006))))) (q (q (q (q (w 0xbe40d5819f050e 0xb4c3bb834d032a 0x1a3c3e982b3128a 0x1de409d87030292) (w 0xd5c19f86b90296 0xebc0fa80a285a7 0x5a417685210f0e 0x974308861f0a66)) (q (w 0x1e443bd87250502 0x1e3c163880301ea 0x1dfc1ab819f050e 0x6ac169878b1296) (w 0xacc4a2834d05f2 0x1c0c0a4868f0fa6 0x52c3bc833f0276 0xb5c17b40a38d72))) (q (q (w 0x1ae419f814b0ef2 0x25943c1419f8146 0x1e441d7809103ea 0x1e3c16380f506ae) (w 0xcfc09d870315ea 0x1de40a4868f0146 0x2460cf86b90296 0x4c409988dd1341)) (q (w 0xa744c7877f0f0e 0x1e4422581f508ca 0xb1c40180f506ae 0x25a41438af50f1e) (w 0xcfc051813b0e06 0x52434782370f16 0x67c35c814b0ef2 0x23c08a40918122)))) (q (q (q (w 0x1e0a159c10112ca 0x25a413082b30122 0x1de4347870305ae 0x52c0a4813b033e) (w 0x24605186b9067e 0x12b44778381074d 0x7ec1e48acd0cfa 0xebc12740a380ee)) (q (w 0x1e4c0a286e0833f 0xb1427d822c8567 0xbec304830d0b86 0x760cc8343003a) (w 0xa720ccc3bb049d 0x22c43842c78846 0x251c280872e85a7 0x52c53d42ed9436))) (q (q (w 0xed40c342fb814a 0x8dc3138b470972 0xa844a082f503fe 0x1fc0c581fc830f) (w 0x99c2fd81c880ff 0x248c455827e8393 0xc361a3881c83fb 0x1a8219fc3551011)) (q (w 0x1ed44e48229029a 0xd360b9817102da 0x6d42a487cf0ddd 0x2074225814506c2) (w 0xd541a38809063a 0x5b43aa87b50582 0x24c3f3817302e2 0x146c4e482390792)))))) (q (q (q (q (q (w 0x1e7c1708499092e 0x5cc0b8816d04a6 0x24e1ab834d13c6 0x20840fe844b067d) (w 0xd5c3aa82c10126 0x5c40b9816d0f6a 0x24e129830d0f3e 0x7fc56c81a313c5)) (q (w 0x93c1df82f7157e 0x96c318879f0f0a 0x7f415d82670bb2 0x141aa88090896) (w 0x1d541a3881d0126 0x5cc0b8816d06ae 0x209c21486ca8473 0x8e611c841d0936))) (q (q (w 0x2b6435083bf0531 0xaec11c881913b2 0x112c24b849503fa 0x20741aa880904b6) (w 0x1d540498005068e 0x5cc0b8816d06ae 0x27640d18ac88473 0x27240ff822713c6)) (q (w 0x99c2ec82391042 0x1e7c3c28497092a 0x5cc049800502e2 0x94c1a3881d02da) (w 0x5b6002821c8127 0x5c619186770501 0x8c01584410759 0x5ce0b680b101c6)))) (q (q (q (w 0x69211cc735108d 0x38c011802b0006 0x5cc1f2831b02da 0x4ec35d41738162) (w 0x1b1a170c705034b 0x5ca186c70f0276 0x255c15c41bf837e 0x10424e87010cae)) (q (w 0x1061838411081a 0x1a24352803f0d59 0xae634886950d3e 0x2c40b6800301b9) (w 0xf1c20883aa81bb 0x5cc1b78307167a 0x6d431d43078126 0x8c335862f016a))) (q (q (w 0x2c44f1830700aa 0xdbc06e8041068e 0x1060b6809102e6 0x2cf402080770a39) (w 0x10441a381bf01ba 0xd541f2404182e6 0x144a382fa81bb 0xf4406e416d8082)) (q (w 0x10406c80b102da 0x2aac0a581e681b3 0x36406ec0410162 0x36403d868c81b3) (w 0x91206cc0dd0082 0x364002868d0792 0x1ee02080dd00f6 0x278a06cc44106e5))))) (q (q (q (q (w 0xd1c06c40dd917e 0x104420580f481b3 0x5b61e980bd0646 0x1cea0b9c35715fd) (w 0xeb41ac8443087a 0x2c41e980e70256 0xd1c33541bf8082 0x4c402a88f503cf)) (q (w 0x18a42ec816d037e 0x1cac14082670c3e 0x1ec048817d04a6 0x10405882dd13c6) (w 0x2f40b8818e82db 0x18bc33380f507a6 0x57c02082dd02da 0x362058c07b0162))) (q (q (w 0x20401583ad01a6 0xcd2015c0410162 0xac03d88ff0822 0x121c0e1402b8082) (w 0x14c1c74041868e 0x24c42f405384c2 0x46049801080f7 0x1a006c0930019)) (q (w 0x24c4f040078126 0x34e04988628163 0x27ca06cc0931441 0x24c49a416d8126) (w 0x63e0498a9c82e3 0x5d20ddc0930375 0x24c4ed41758126 0x98604982a4837f)))) (q (q (q (w 0x9ca049c0930679 0x39c08942738186 0x185c0b642a58576 0x213c183c94105f2) (w 0x7e40c881c48637 0xc76066840883f3 0x128425c84b50e29 0xa2416881770646)) (q (w 0x17a4358829504e6 0x4fc140861f04ce 0x62209fc54b0e1a 0x2162598887010a) (w 0x7ea0c4c2b7060d 0xbf44a941fb8446 0x1f741aa87c905fe 0x188c13f422386ae))) (q (q (w 0x60e0c181fa85fb 0xbf41ab84830f81 0x7ee1b0870701e6 0xbf647c89470e5d) (w 0x29041cf84a311e9 0xbf64be82fc85ff 0xc5c30885d905fe 0x1f040d0873704ce)) (q (w 0x1edc26c839106ae 0xbfe0fd8361036a 0x26940b5819b0601 0x68448c82ed0f5e) (w 0xc5c0b281fb09b2 0x18c1c88a4106c2 0x99c2d985e9016a 0xc7c0e782690c82))))))))) (q (q (q (q (q (q (q (q (w 0x1de40da817d055a 0x59649987b705fe 0xe8a0d0c4a70f49 0x5c20fdca1b0a02) (w 0x96407a42ff83aa 0x167207ac3230666 0x17e111806300be 0x130a031c2230e8d)) (q (w 0xa3c41b43078c8e 0x19b41ab83471082 0xa0431482670b66 0xd54407825b0dea) (w 0xc7c07d812e863f 0xf640a486a6863f 0xc7e18f80ad0da2 0x120c16781d109f9))) (q (q (w 0x255407b85450ca2 0x18c41b8b150c0a 0xd1c1ea83250652 0x14ac4ca876f0506) (w 0xaa4368881f0e92 0x187c12d86310fda 0xa3432682810c52 0x2b744f182230ffe)) (q (w 0x203c07d831f013e 0x7461e78a1b06aa 0x2d1c0e8897d0f15 0x2bc06a41a18342) (w 0x116444a40af8e32 0x6111800083a3 0x16a2141c2230b4d 0x88c22b428d8446)))) (q (q (q (w 0xc961118604863f 0x1682194c2230ff1 0x88c4c643338446 0xcf611184f8866b) (w 0x114219fc2230ed9 0x88c2ef434d8446 0xd8e11183de86b7 0x181a077c22301dd)) (q (w 0x88c03443698446 0x36e11180da80d3 0x1f201fc223007d 0x88c00e407d8446) (w 0x3ae08f80ea803b 0x932111c00505f9 0x5bc054424d800a 0x5be00289448153))) (q (q (w 0x7c217ec0050c71 0x62417141f18016 0xb8e1128ad91282 0xae635382b90d0d) (w 0x1c5c516885d1635 0x23ea1b5c13d0e32 0x37c007416982d2 0x37e0e989e2801f)) (q (w 0xab432a849f0469 0x5143e041d384b6 0x1bea1b6c0fd0df6 0x89435680fd0286) (w 0x1f7c4cb436d86da 0x2e1b680430016 0x72e16281cb0459 0xdb635181490d99))))) (q (q (q (q (w 0x8b21bcc94102d9 0x269a1bdc3af134e 0xaec153822d0356 0x8dc17c82f71282) (w 0x93c1d783b70d06 0xa0412d86350cda 0x112c05284650da2 0xb720d5c6d70d8e)) (q (w 0xc0c03d42a7945e 0xb5c55f407b861e 0x6f414042d785b6 0x3cc3c941bd864e) (w 0x4ec38e43038f62 0x26dc18a430f8daa 0x18c41aa8a450b6a 0xc3c59e835704b6))) (q (q (w 0xd5452243158276 0x1c640c9870b08ca 0xdec2da43278276 0x19b425c8355148a) (w 0x96c16883270c62 0xb7c4468a6d0462 0x64c14a83150576 0xb9459e8b2f061e)) (q (w 0xc5600280910276 0x27ec119823705ad 0xbf2119c347109e 0xbd217ecac1046e) (w 0x8cc4db816f00a6 0xb42029c84f068e 0x8ce35586f70852 0x7ec214829505a1)))) (q (q (q (w 0xbf402984b90466 0x94c00280910292 0x1542029c019062a 0x119432942339422) (w 0x24444a385010e66 0x1cea17eca1b049e 0x251c28087cb0896 0x1aaa193ca1b1562)) (q (w 0xc9c17e842903f6 0x5040a480530466 0xd5412d8631062a 0x140445e810880a7) (w 0x14e1ab80528213 0x1bc42f4817d04e9 0xd3c4f1892d04ce 0x2f4068866107ee))) (q (q (w 0x1d428086dd052a 0x5045978ac10df2 0x8ce02980050122 0x199c298823d0081) (w 0x10a414a825d04ae 0xb740af80bd0056 0x1428086dd03f6 0x241a0fdc5bd1436)) (q (w 0x7ec009c01301ae 0x2440a48a1b0b7a 0x7bc4af41fb800a 0x252c38c829d0a6e) (w 0x64c59e82d10972 0x7ec18782950276 0x1404880530466 0x12e44a5871883df)))))) (q (q (q (q (q (w 0x1c5411ec2d1053a 0x2cf40f7806d01a6 0xc3c14a813b0326 0x244029823303f6) (w 0x5dc451406d800a 0x17a425c853704ea 0x2f413382d1047a 0x4ec0c98b3d00da)) (q (w 0x8cc0fd830f052a 0x14e002809100a6 0x1b659e891b14dd 0x2a1a069c75113c5) (w 0x2cbc036c06d1676 0x14c09d8193967a 0x18bc0e985d483df 0x1d5433381b509da))) (q (q (w 0x2a640c2800d155e 0x278c11581ff000a 0x10ac0c7400d844a 0x3402d81070082) (w 0x239a006c34706ae 0xbdc01781df0222 0x2cec1ab800d05f2 0x4c401580d1049a)) (q (w 0xaa403a85010dba 0x286c2de8012801b 0x226437040139582 0x140400681310206) (w 0x5240f7801300ea 0x2cc2006c0530282 0x2cec37080e902ba 0x10fc07f82508027)))) (q (q (q (w 0x2bd450d891b02e2 0x2cec0a080050026 0x23c08d401380a6 0x173c0f3402b85ee) (w 0x251c0ff8185076a 0xd8a020c9e315ea 0x7ac0bd8179039e 0x3dc155822d04ea)) (q (w 0x36c33685d90bd2 0x16e12d826704ae 0xa1c1aa873b064e 0xb7c3e5804105f2) (w 0x1544f1802b0576 0x4bc0988add017a 0x286c4a385f715ea 0x11ac0f3402b8a02))) (q (q (w 0x18a44a38a1b0a02 0xd5c19340418502 0x39c080873b0082 0x246c4a38ab30056) (w 0x140488af51436 0x2cec280800d0292 0x272015c0530026 0x16c0d480e5033e)) (q (w 0x1cc33089e301a2 0x1bec506828700aa 0xaec17c802f0096 0x2b6c0ef822b1666) (w 0x96c0c38631144e 0x2cec28080050122 0x345a080530026 0x50408486eb0dda))))) (q (q (q (q (w 0x24ec06b40138056 0x16455f402b8266 0x4ac20b402f909e 0x2a408d836f0856) (w 0xb5c55f82f703b6 0x1192020ca1b15ea 0x75c20e83571562 0x1a9c34c80190082)) (q (w 0x340158af5005e 0x52402980131582 0x4ec029819306aa 0x2cf405f86ba801b) (w 0x2b02009c253001a 0xf40f8402f80d6 0x9c556898105b6 0x5fc0158a1b03ae))) (q (q (w 0x34009802f15ea 0x16f404089808083 0x18c444984388097 0x7443638b43049e) (w 0xf4c17a80e70222 0x35c2d180d9025e 0x2ec3a580511302 0x10420e842b0162)) (q (w 0xd5400c86c115ea 0xac02586c3076e 0xbc0bf86831436 0x104a020c00d0026) (w 0xe401e874b07e6 0x9c1ce89810646 0x6ac140841d0c22 0x641db804106ae)))) (q (q (q (w 0xac02a804b0d86 0xbc50d817f0d06 0x1400683550026 0x6bc0d98362801b) (w 0x99c2d982af059e 0x661b582b88027 0x9e00685010489 0x9e013800d0439)) (q (w 0x1cea015c00d05f5 0xbb450d814b0142 0xac1aa8027001a 0x912013c02b128e) (w 0x211a013c027001a 0x1dc4f1402b8232 0xe611489e2805f 0x3600680270439))) (q (q (w 0x58423b81cd0459 0xcf419281f3046a 0x7ca013c5330596 0x9c1de838b0aee) (w 0x198c149828b03c2 0x96c16888ab0caa 0x56a013c42304fe 0xcdc3af403d8422)) (q (w 0x38a020c00300e2 0x4ba011c02302ce 0x11942238117014e 0x343fe89cf106e) (w 0x1c8c07d83d90fd6 0x146367813b0e2e 0xbbc22383f50509 0x45408b82df0126))))))) (q (q (q (q (q (q (w 0x20b4028812f014e 0x3ec1ec87eb05e6 0x4ec38b80c30ffa 0x143c4800d0912) (w 0x4c2028c6cf0e46 0x8e002812f0046 0x25c1d78173049d 0x14c00f813280a7)) (q (w 0x8c07e866b00de 0x14401e82810c6a 0x1ff4391813b0e2e 0x1faa00fc6cf001a) (w 0x93c23283af074e 0x25b44e78aff106e 0x1dbc19186350ffa 0x143c482810c3e))) (q (q (w 0xf41b9800d0912 0x19ac037804f0e46 0x4ec38b801f0092 0x119400e40518d9e) (w 0x20ec57f823f0942 0xd5c3d182d1106e 0x44407f8839136e 0x8c53a825704ea)) (q (w 0x20341ea8051050e 0x1ff440d8745007a 0x22ac09d87170186 0x1dbc13385e904fe) (w 0x1224140861f132a 0x1c8c0028789001a 0x7600f804d0d9e 0x8e0bb84c105a1)))) (q (q (q (w 0xa1c53a82751072 0x99c2f487890186 0x111457f403d800a 0x273c41b8465088e) (w 0xbcc416803d12da 0x3ec1ec87eb06e2 0x124027804d003a 0x265419183d3003e)) (q (w 0x1c5c140861f0ede 0x1b3c3fe813b0186 0x1c8c00287890912 0x1b3a00ec33b001a) (w 0x7600e86f30282 0x197429c825504ad 0xdc18b401f864a 0xbcc3db4035806a))) (q (q (w 0x112c232403d8f5a 0x52c59187ad0f82 0x2a640df88f28093 0x1462628374809b) (w 0x5b2029c00713f9 0x12ec013405b83aa 0x20e41da8320804f 0x1fc4409883f1066)) (q (w 0x1be15a882480d7 0xf6a038c03f1019 0x1f1c05140818646 0x23e1e480770452) (w 0x25e247849112cd 0x2760a885030e91 0x211a050c2ab04ed 0x28e41c883f15ae))))) (q (q (q (q (w 0xaa053c2c50919 0x138203cc0790522 0x1382054c1b109ea 0x91a058c1b1039e) (w 0x1e5a05dc4930922 0x17543a940bf8216 0x3460a981570e8a 0x8a418980b3045d)) (q (w 0xa3c37340b3898a 0x246c17140d78fd6 0xa3450b40e38d06 0x19240da867b062e) (w 0xc2403d40e584fe 0x188c44b80d680f7 0x21c400e40d79156 0xbe41128b3c81d3))) (q (q (w 0x47c079830c81ef 0x474403807081fb 0x48c079869b16be 0x1c600684890196) (w 0x3d4248837706d1 0xd6419683ad1486 0xd6c14680e50c7a 0x127419c81550482)) (q (w 0x18402a827f0c92 0x3fe06580d500ba 0xbc41b1828712e9 0x7fc103820302f6) (w 0x3a447a880705be 0x3cc078869b00e2 0x176413485ad0246 0x244006848904ce)))) (q (q (q (w 0x3fc078c01d000a 0xd5400684890122 0x3ce00e800513c6 0x7407980eb01fd) (w 0x3424489e306aa 0x3ce1a380050122 0xd5c08f80e3165d 0x3cc07fc13b027a)) (q (w 0xfc3f940f3868e 0x2bc09480d10fca 0x16c4065811f00e2 0x1c600684890502) (w 0x1c2057c0f101d5 0x24400e835506ae 0xd1c4f180f3000a 0xeb2038c34701fe))) (q (q (w 0x41ac86150102 0x1740aa824101ca 0x35419c805500c2 0x6140861f0196) (w 0xf2407a869f06d1 0xd641af83a9075a 0x55412080e5051a 0x154030805d00ae)) (q (w 0x127406a83390002 0x12241aa80fd0196 0x1c40028091001a 0x2c2000c01d13c6) (w 0x176c31f8219065a 0x65c0bd80ef067e 0x47407488f5027a 0x176400e80cb0246)))))) (q (q (q (q (q (w 0x122413f864904ce 0xaec4db4057801a 0x15c06a81131336 0x47c172801d0002) (w 0x1404880cb093a 0x1c4285800d0912 0x3fa000c34713c6 0x1cc2000c001068e)) (q (w 0x15e1e4867d0706 0x608f800105c1 0x20d2038c9230f51 0x2064178817007e) (w 0x2c60da80b5023a 0x5f40ff8ad104e9 0xaec04080d18346 0x48c19c811302aa))) (q (q (w 0x176413485ad0162 0x206002809104ce 0x4dc52184f10599 0x18f42fa882f065a) (w 0x19242ba835b01a2 0x90415d85ad0bb2 0x20406a8155047e 0x44c134826704fe)) (q (w 0x24405780cb0672 0x278c1aa800d0912 0x74000800505ca 0xa840558aac8103) (w 0x2ae08f80f70546 0x1b4416380e30df1 0x47c07b80ab050e 0x4f409b85190276)))) (q (q (q (w 0x4040800d0912 0x2d2040c34706ae 0x32c091817d0142 0x1222050c00d0912) (w 0xa6a013c00d004e 0x92055c3c900ee 0xbdc4a0861700b6 0x47c002822701ee)) (q (w 0xcb405440258002 0x20d42ed863f0432 0x5ec2b280ef067e 0x7ac47a885302f2) (w 0xb9409180a1023a 0x6d404884890196 0x99c2ec82690b5a 0x14006827f0c92))) (q (q (w 0xd643b4405b8002 0x34407286a30fd2 0xaec02a806100ba 0x44c06a81290482) (w 0x16b42ec805b0672 0xa0413482670b62 0x142c00e802513c6 0x122406580010102)) (q (w 0x4f40028091001a 0x1ea2000c1a5068e 0x35c3f94025804e 0xccc2db405b8fc6) (w 0x5e00b805d80ce 0x18603b822503f1 0xa0c10c80370b0d 0x24642e181610bba))))) (q (q (q (q (w 0x19e0008a6a806f 0x142758085034d 0x97c0dd40818e3e 0x1dc0308ad90c2e) (w 0x268a030c9e301a6 0x1c203bc1b504de 0x10fc4b482d91426 0x8c411582bb0f4a)) (q (w 0x1c617c82f5046e 0x20c3b882a7135d 0xb402180859112 0xa9417b402d9112) (w 0xab402a81ff0262 0x6d413385d911ea 0x6440c183788087 0x1d6a057c083044e))) (q (q (w 0x16e413040b180e6 0x16602c84c508c6 0x141138a1505f1 0x250417f82f681af) (w 0x10a06bc22701ae 0x2ad402140e382fa 0x1e5a072c0050f2e 0xc44378405b80b6)) (q (w 0x115416a40eb91be 0x1a72078c4ed01df 0x3ce3568685051e 0x63207ac22513c5) (w 0x1fcc4f788150772 0x83c37a40fd8d5a 0x203c4208653051e 0x210207fc1a10f4a)))) (q (q (q (w 0x1c240e040fd81fa 0x40e3cd87a308d6 0x278a083c15f02c5 0x87c4f141098316) (w 0x1ce03989e28217 0x2762041c08313c5 0x13dc4f1411183ca 0x45e15b89e2822b)) (q (w 0x12ca08cc5cd13c5 0xfc44f1411b83ca 0x48e56c89e2823b 0x278a094cadd13c5) (w 0x51c4f1412b82ea 0x4ee44489e2826f 0x278a0a3c19113c5 0x7940644149841e))) (q (q (w 0x55e11089e28193 0x278a03fc07f13c5 0x26bc4f1415b8636 0x57e0c489e282bb) (w 0x278a005c00b13c5 0x2bc4f1405180a2 0x260f28008815f 0x278a040c1e50101)) (q (w 0x2c44f140ab8156 0x21604289e28163 0x278a059c0b313c5 0x3dc4f1402d805a) (w 0x23e04789e281ef 0x278a06bc0d713c5 0x84c4f140ff81fe 0x59e006848882c7)))))))) (q (q (q (q (q (q (w 0x1c4437e80270e3d 0x23404581ec82db 0x1c641ab816c82e3 0x5b6000871d0e2a) (w 0x2492030c0611679 0x252c010c09b0042 0x22434383c900ae 0x68c47a81ff00aa)) (q (w 0x1c54006806102fa 0xd1c13385d90e2e 0xd540b680010e0a 0x15c060870a80af) (w 0x1c5400680050e3a 0x5c06840578002 0x248c27182bb0066 0xd5c38f8a4509da))) (q (q (w 0x23d40b5820d06aa 0x1840be81b50346 0x1c5c38a86fd0722 0x17a42ec825b0cda) (w 0xd1c13f864904ce 0x438c81670e0a 0xec3b786b08137 0x9a430e809b0077)) (q (w 0xea204dc00102ce 0x19f41aa8243065e 0x15434383c50792 0x68c47a81ff0112) (w 0x1c54006806102fa 0xd1c13385d90e2e 0x26c2c280010e0a 0x9a430e803b00ae)))) (q (q (q (w 0x1e9201dc1670002 0x1e7439487a7004a 0x15e1da81f4804b 0xb2030c17103e9) (w 0x1cc319402d86aa 0x56c0b4409b81ea 0x26a060c30501ae 0x34c4a0811505fe)) (q (w 0x26e07a80730246 0x1ce44058027101d 0x26c07e891103ea 0x74035842300de) (w 0xb41aa825b0cc6 0xd5c0608167000a 0x362035c03b068e 0x23fc070810d1236))) (q (q (w 0x1cc0698133015a 0x26e00680050252 0x2bf2068c92b01fd 0x2b0413d8af5022e) (w 0x26c07e89111686 0x74060806b02c6 0xd5412d866d0caa 0xd1c002803b005a)) (q (w 0x92035c35702ce 0x74035803b01c6 0x29c0894025868e 0x1e843a08833106a) (w 0x19b432a8025105e 0x1ac13f864904b6 0x26e1ab8347003a 0x252c1f382651249))))) (q (q (q (q (w 0x1b74073809b0792 0xd1c01d800d07b2 0x15c405409b86aa 0x944178833106a) (w 0x961ab835502ce 0x1e6c3d4844b0205 0x15e13f862301c6 0x5e454284f50725)) (q (w 0x10c0da854508c2 0x1e8441988351016 0x944db82bb00ae 0x192401d809b01ca) (w 0x74035835504fe 0x961ab8167068e 0x1e6c3d480610d21 0x17640be80e30f4e))) (q (q (w 0x247a030c16704ce 0x1a8c0fa808d0116 0x1e8441988351016 0x17641ab802500c2) (w 0x59c002835504ce 0xd1c00e806b0076 0x1e6c1438070804b 0xec0be80e304ea)) (q (w 0x99c2f4825b0cda 0xd541a3801d00d6 0x20d4075880a80c3 0x1b743cb40718f42) (w 0x38c03080bd00ae 0x99c2d9835500e2 0x74035802506ae 0x960b3803b068e)))) (q (q (q (w 0x9425780e306d9 0xd1c00e806b0076 0x2cbc16d811c804b 0x6fa01dc71d14de) (w 0x1cc0588941028e 0x1b0a02bc15701ea 0x4fc01d40618356 0xee006800101ee)) (q (w 0x3fc50683af0531 0xc2de800b125e 0x19b409d8085015e 0x188c13385b304b6) (w 0xec1ab835504fe 0x1ae0128347003a 0x41c038c0b70021 0x57c0e2810b00fe))) (q (q (w 0x2b0403d8057022e 0x941a3803b00ae 0xc140ad8ac080f7 0xd1c01d805700f6) (w 0xedc068407b804a 0x3cc00581ff060a 0x52408c813700b6 0xd5c035807b0006)) (q (w 0x96c3368655003a 0x9fc31182670b66 0xec02b84af06aa 0x4ca001c025068e) (w 0x14041808511fe 0x134095400b801a 0x2b040b18af5022e 0xec02b80030016)))))) (q (q (q (q (q (w 0xe012800d068e 0x2e19c810f053d 0x19420483af0cfd 0xaec03b83590716) (w 0x2540fb844d0016 0x176400e81b50db2 0x188c134861d04ce 0x1c3c0b3842304fe)) (q (w 0x123416289228017 0x12e414382d08077 0x13611b89c705e2 0x1a1c02bc08d05a5) (w 0x1c645b18a6d009a 0x29140fa83af0076 0x1c3c00583570e3e 0x127438e842306aa))) (q (q (w 0x7437e8705004a 0x176412d866d0caa 0xc13f864904ce 0x2e0b3800100ce) (w 0x1b6408d806d0031 0x20452180ef08fe 0x7400283570e3e 0x96c33686550e0a)) (q (w 0x19c001827f0c92 0x6012800b0002 0xf6436e80ad09ad 0x9405f84af0b7a) (w 0x12ba005c3af0f2a 0x213c21f8941046e 0x94000800b16c6 0xd1c1ab87a903ea)))) (q (q (q (w 0x1e9c1aa879b02ce 0x1b840a086ba8017 0x104083400b8016 0x1b7403a8009015a) (w 0x4c200cc00507b2 0x136006812f0dca 0x11fc25c82d10145 0x5bc13181c3096a)) (q (w 0xce415d826d05ea 0x93402680e70226 0x5dc13f8649000a 0x80c01b404d8086) (w 0x154074800f01b6 0x27c07d81a10262 0x1dbc1e98323009a 0x18403780c3132a))) (q (q (w 0x21c4a380191006 0x94006800505ca 0x16cc2ec825b0cc6 0x1924134861d04ce) (w 0x5440da835504fe 0x2c021817902f6 0xd1c00e835702ce 0x1ab2007c0030002)) (q (w 0x135c0d083bf1246 0x2d0c15d824f075e 0x200c2de80090192 0x94000800d000a) (w 0xd5c12d866d0c62 0xd540018347003a 0x2d0c1274009801e 0x3c00489111006))))) (q (q (q (q (w 0xd5412d8631001a 0xd9c0ce400986ae 0x141e483d90dba 0xd9c0388980801f) (w 0x3c5a1824f075e 0x18c400688030b7a 0xd5c5b1835504b6 0x244278347004a)) (q (w 0x2a64029400f8002 0x1dbc1cb824e806f 0x200c03088711686 0xdc4a081ff046e) (w 0x245b1884f001e 0x18c4012800d000a 0x187413385d904b6 0x10c0bb835504d2))) (q (q (w 0x741ab81670016 0x260018001068e 0x3e1ec892f0031 0x6607981430e25) (w 0x119423580ed0de9 0x64007805b0496 0x4211838b075e 0x188c12d866d004a)) (q (w 0x16cc588800b04fe 0x59c1a3801d04ce 0xd5c0048a0d0006 0x8dc11d400f86aa) (w 0xebc02b80f3136e 0x2c44506800f0716 0x188c1aa800b0012 0x9fc33685d90b66)))) (w 0x59c1ab825b04ce 0x260018347003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,106115355623479),(1,106115354779694),(2,1581239),(3,98967590600839),(4,136352395378743),(6,215),(8,98967590600851),(9,247606143921333798935885725702),(11,193128923104894284342929514506),(13,846849518089030855946956030024),(14,1917034),(15,2515308499048244797237055984164886),(16,576949579437758370963937960078),(17,8523287541306391724071),(18,126456790728759),(19,37783396483986388874092578),(21,623996741834561727563032961079),(22,70730646882077102776246318),(23,113809185431598),(26,58830448975883),(27,69823362217048873356296358),(28,132503030603822),(29,4237642543515028428393549876454380450143920162),(30,69520835551139058686623766),(31,2535581007247792588184223685558303),(32,70730683825116388485349511),(33,7121159343620470726694),(34,136352328040568),(35,9150449851754554531870),(36,76171182000724101053480985),(37,7637668205177968132239),(40,9187564043225038725166),(44,136905372786881),(45,1032518163724700995380894203982),(46,193128923104871765245213884422),(47,14351922699557398528015),(49,2028456387322359838346022978994186),(52,193132550029904561722414415878),(55,206724829847640),(57,87420906364974),(60,41875712499088503712552542970529128503),(62,52174227224088951577941800193437548550),(66,8634008573884188672046),(71,623994626214472011641965912110),(72,1490998),(73,869298643206906003),(75,202317723639887),(78,11142914320168420458531),(80,93695551315155562946355227),(82,1572888),(84,13356005718149585920045),(85,8892262988718240047150),(89,41875732783973081560175833236875911214),(90,463901001343385614),(92,864791189852184599),(93,208915598712892),(95,1080977172749492282),(98,63145794350504112229780067201621631056),(103,12885663808),(106,17044175241230),(110,8486322022506594091054),(111,8633913987295756763182),(116,11142887295272188502030),(120,14020088508102268641309),(130,1080967274326007855),(132,127004801294382),(136,8560329705972183662639),(137,481918149437284378),(141,623997044324487282064853745711),(144,37782879758955350617096239),(146,792357794553666578273781809182),(147,11806425149670160793647),(154,87421509361679),(156,1117024663345430617),(164,87421711638574),(172,873790146729820294),(174,8633913987296629211182),(176,14905419600110310195234),(178,569510450458629531428922548271),(179,86),(181,11437373171306787553299),(192,1630361895557537869),(204,1585329197416120397),(206,963870386218524806),(209,91277847448039477437923375),(220,58337533795941580073476154),(222,463918595677175822),(228,35738154893360),(229,114859537981668596111482906),(233,34156139364758386114945066),(236,1693419988130136120),(238,72543260848255648392151182),(241,1067467472507117710),(250,563016479982411856),(254,563012083009683516),(266,2028399432408039214169089823227920),(267,2271877479334687806636249575604240),(269,7464521003396424265348751452274735),(270,1573022),(273,824246153520488512),(284,1135043459901522009),(290,1573008),(292,277330306866150144393750085666),(295,193520221225040),(297,187),(300,396364600662482975),(301,413),(302,66528238829624),(307,432),(313,11437526309087280939033),(316,12886425658),(318,563013732679901276),(319,416),(320,428),(321,1823976541990764550),(324,12618117929805699014681),(331,136352328237113),(335,481918149437308975),(342,26391433527334),(345,105565599793210),(355,544997684231725112),(356,123617277192009961460531234),(360,66527433523256),(377,463919145969901590),(381,1573020),(384,29922832695026112912244742),(385,8043645209524696244251),(387,15053047625036465766440),(395,58830449360938),(396,940945658153299779342303977552),(398,12617969311017995788295),(399,307039356319764441765379637276),(400,3948067152569081397327),(404,1747451636638908488),(406,23757373539),(408,1657386792527667271),(410,4427745545031283966004),(412,481917599077490714),(416,12886196380),(419,235),(420,113262583857230),(421,105565599809594),(422,1824026575273435208),(424,2271889873847502041422045460684834),(425,126456723390566),(426,219),(427,253),(433,247605841542286926641138581510),(435,1040445877024710791),(436,1837523629521952844),(453,66526628208720),(457,37783396502000237560561704),(458,264946977058590268120166260767),(492,113810125045905),(508,138551351296124),(510,8486466157489234174016),(524,119859653623898),(535,8486430074260350001227),(562,62128581705807),(565,12765628834750780792858),(566,12765561280205473407007),(577,1558314196654440474),(599,12483428410),(609,13282160193960348811304),(628,37783101309046414865981457),(641,11142342363015744405542),(649,103375627981416972908396614),(661,131955757547609),(668,1675407238955171892),(674,109411771653779054783848495),(683,562985691509047338),(687,963872582959571002),(702,563012083009781840),(704,563012083009585200),(719,8486466158039661658246),(725,15089887040847405711394),(729,3547451),(733,3186971),(734,113810125070475),(736,3318049),(737,14499591230488700059682),(739,14794739135668052885538),(741,3187043),(746,563012083009732650),(748,3547439),(756,3547447),(757,136343804387383),(763,80273610948709),(769,3318099),(783,3514711),(785,3416411),(788,3514715),(804,3416427),(878,113810125013137),(884,465522895143708307142464802077541291606022),(895,12765561280206010277919),(909,79170810601488),(923,3506368),(938,1135006073687965820),(951,1540278906014588953),(954,117269494144196338226946082),(1000,122105197422654854925770786),(1062,8634058125027780444298),(1080,11142315338119512449038),(1083,11437526296992653131814),(1091,1121528814205984944),(1143,1135037413930401964),(1160,131955220938833),(1164,11585118260682304167978),(1165,106114483200145),(1168,1396207697464320022),(1171,12885639232),(1201,936862535235395729),(1216,80274013634694),(1224,1121528814205984976),(1226,1540278906819895321),(1245,12886196368),(1277,9298244509318241452204),(1286,138553096110173),(1304,136902151110825),(1313,13355929156955920621615),(1315,1837536825540509748),(1327,117661569327182),(1376,1278096),(1382,1085495067438088337),(1402,136902151151773),(1403,13872496536164938293303),(1415,9150639005135377129515),(1426,1572895),(1428,981883686357368922),(1435,138552827412569),(1437,136902151053457),(1441,138553096011869),(1443,16107405424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2bd42578b3b0371 0x72c1b283628017 0x112c2fb83390906 0x1d54008800701ce) (w 0x2cec48d83d91652 0x772003c5bd15ea 0x26044268367066e 0x3e2de80590096)) (q (w 0x7fc0828a310125 0x3ec098805501d2 0x19b402c8007001e 0x99c2d985d904b6) (w 0xd5c1aa827f0c46 0x10c0bc817b004a 0x241a3801d0016 0xc62003c0030002))) (q (q (w 0x1e6c3d487a5017e 0x2cec48d80368017 0x2cdc274852a801f 0x2d0c1278a5f0e36) (w 0x10c0bb800f1222 0x2bd41ab80070016 0x402c801d001a 0x19b432a8631004a)) (q (w 0xc1a3800904b6 0x672001c35502ce 0x1d41ec86dd0082 0x400680051582) (w 0xc1aa8347004a 0xed406284648003 0xd5c5a3805b141a 0x19b41aa80030002)))) (q (q (q (w 0x16412d827f0caa 0x341a3801d0012 0x60028091004a 0x6a001c3230045) (w 0x196c304853907d6 0x1f02002c5c70b86 0x1ecc3db87bb004e 0x2d2003c0010e5a)) (q (w 0x39c155812d00aa 0x2f406680098026 0x17a40be887704ea 0xa440e4820504ce) (w 0x180c0fa85128017 0x9243e88343068a 0x14d4100800b0e82 0x72430f848f0a66))) (q (q (w 0x108c14082d104ba 0x22005c2c10522 0x9c405e80cd040a 0x99c2f482750392) (w 0x3e00082788013 0xcc03480150b3d 0x11b406a83d706b2 0x112c06583030dfe)) (q (w 0x59c006872d0e0e 0xd2c1c882810c52 0x26ec01780870832 0xe405540118002) (w 0x5603982448027 0x86a00cc1530139 0x6e3dd8693077e 0x8e3b785c1029d))))) (q (q (q (q (w 0x9605e892102b9 0x1c540228047058d 0xc7a013c71902ce 0x6d42a284e306ba) (w 0x21c4063805e805f 0x13bc286801f0652 0x97425f83ed005e 0x192413385d905a2)) (q (w 0x12fc002401f84fe 0x108c57b806f04ba 0xa0430f825b0cc6 0x6d428181790522) (w 0xafc15e82670bb2 0x96c2fc8291024e 0x25c00f8464800b 0x7e12d86550846))) (q (q (w 0x1f043df80cf0075 0x4cc0128130805f 0x2140244025802a 0xd540a487b1014a) (w 0x1c1c07884230dc6 0x2c943dd87c10f7e 0x96c336801d02ce 0x52c05240378002)) (q (w 0xd5c00080370077 0x9201bc347001e 0x1efa012c3470002 0x1e1ab8001000e) (w 0xb1c10581211069 0x20fa020c3470056 0x3c02088410016 0x41a3826b00f2)))) (q (q (q (w 0x59c1358027000e 0xd1c1ab8037003a 0x1eea003c001164a 0x12005c72d005e) (w 0xac1058121003e 0x64135807902ce 0x2c0a282670bb2 0x9fc3248007093a)) (q (w 0xdc12d86550cda 0x3c1ab8347003a 0xd0c18e40058002 0xe4c12480350506) (w 0x81408987d10482 0x155c57b81d90402 0x4e409082c11232 0x1440f8841107e))) (q (q (w 0x187c0da8167001a 0x1e42d986630e6e 0x1274005801904d6 0x19b413f8649000e) (w 0x3c00e825b0caa 0xd1c1ab82670bb2 0x852002c0370002 0x7f425e82c3058a)) (q (w 0x11ec23a857d0b02 0xff41aa8010800f 0x47c09e800704b2 0x1eec3d9872d001e) (w 0x340b387c10f72 0x43db834706ae 0x2e4212803c800f 0x1c383802d014a)))))) (q (q (q (q (q (w 0x41a3826b02ce 0x2e0008b24800f 0x37c056810902b1 0x540a481310266) (w 0x1b8c003800b0e0e 0x3c12d866d01e2 0xd1c3dc87bb0f56 0x1e00083570f82)) (q (w 0xc040b0832b0045 0x5ac01982070406 0x59c0be80b503a6 0xa0430f82670bd2) (w 0x6641f583348017 0x1dbc198834d04fa 0x17040a78425132a 0x21c005832d0c7a))) (q (q (w 0x6c078891909c6 0x19b42d9861f0c92 0xfc2ea86310caa 0x96c133828104fe) (w 0x13b400381b502ce 0x1ecc3dd87b90f82 0xd5c00780010e5a 0x16002854b068e)) (q (w 0x12003c17b04e9 0xa22002c0010076 0xa5c13984270006 0x33400340038d7a) (w 0xf240108962800f 0x1062005c075159a 0x11d423d839506aa 0x32c1a483fd05e6)))) (q (q (q (w 0x9ac4dd87070026 0x1edc00e8167001a 0x39c23587ac8023 0x4c401680cf0f62) (w 0x9ac008801506aa 0xd1c00e82810c52 0x4600280010f26 0x2c3d68165124d)) (q (w 0x7fc0448693043a 0x440da81a3016a 0x1400087930f6e 0x7400682670bb2) (w 0x17ac0124011868e 0x59c0be80088027 0x26402788ee8033 0x6f428f805503c6))) (q (q (w 0x10641908361075e 0x23c01c834906aa 0x59c1a089bb06a6 0x6b406e401b803a) (w 0x39c0ae80290562 0x94098813305ce 0x9ac000801b002a 0x99c2d985e9000a)) (q (w 0x3c008834706ae 0x9d402f8016802b 0x9043ba80a10062 0x2d408982eb02aa) (w 0x4842ab891902fa 0xd4c04382c10176 0x96c33689bb07f2 0x6d413385b30bd2))))) (q (q (q (q (w 0xba41758008802f 0x20a441a81a302fa 0x10bc07c400982ce 0x5140058035062e) (w 0x172c2dd86a3065a 0x55412087750032 0x44c0ff82eb0412 0x2ec09085571232)) (q (w 0x5c08f80090582 0x440078015036a 0x19b40028001003a 0x99c2d985d904b6) (w 0x26006834706ae 0x2413580030f7d 0x187c13385e90002 0x27ea001c1670502))) (q (q (w 0x76429a8217038e 0x2bdc21184b90336 0x96c331850b029a 0x1c7c09281ff02ce) (w 0x11c38e86fd0e22 0x17e40008b2504d6 0xd1c1ab800504b6 0x17a400180130006)) (q (w 0x66c156400b84ce 0x3e149817905a2 0x92430183430a25 0xc1a008c2010fa2) (w 0x4d40f640138592 0xd14009817904ea 0x440e485790716 0x17a42ec84330202)))) (q (q (q (w 0x2bdc140861f04ce 0xa440ec85330a6a 0x172008c25b0cc6 0x31c0c086e900c6) (w 0x7b40db847f019a 0x5e4007811104ea 0xd440e48013032a 0x443cd81f5068a)) (q (w 0x76425c85350a66 0xacc2af814d15ee 0x1ca43ce87a90696 0x2424e850b04d6) (w 0x96c3318001164a 0x187c13385e90bb2 0x1413f86490502 0x2c0b3800d06ae))) (q (q (w 0xc1488347003a 0x16ac1858a468023 0x72411f820106a2 0xc2c29c4013853e) (w 0x16ac323865f0986 0x3c00982bf057a 0x20a411c8af703b2 0xa4412d86630ea6)) (q (w 0x1c03e400f836a 0x18fc003c32d006a 0x44c05d81550b56 0x155c48c8201040a) (w 0x6d400781210582 0x127428582910022 0x17a412d866d0012 0xd5c00282670b66))))))) (q (q (q (w 0xc0058167001a 0x1a007c347003a 0x80410281130b96 0xb0448c877505d6) (w 0x211c3a78b0f0242 0x7400787a7104a 0x16cc2f48009093a 0x59c1a3835704ce)) (q (w 0x2ca001c0030016 0x4006824500a2 0x241ab800504d6 0xda40b340078006) (w 0x16ac03e857b049e 0x7a4019817902f6 0x221c1d781ff10e2 0xc5c27584f31322))) (q (q (w 0x11fc48c80a91486 0x1924003811b036a 0x9fc31885d90b66 0x1ee43e0825b04ce) (w 0x43c9872d0f66 0xd1c1ab800504d6 0xea001c0030012 0x872001c0030002)) (q (w 0x52c11140058002 0x412280a505f6 0x94c00280030122 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h16 h31 h48 h55 h57 h59 h76 h112 h125
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4121 u57 57),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1184,Z2172,Z3633⟩,⟨Z344,(R (R Z1390 u95 95) u123 123),(R Z2512 u57 57),Z3886⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),Z2783,Z3963⟩,⟨Z948,(R u98 Z1937 98),(R Z3200 u61 61),Z4039⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R u48 Z2228 48),Z3733⟩,⟨(R u1 Z417 1),Z1433,Z2604,Z3911⟩,⟨(R u16 Z725 16),(R u98 (R Z1745 u66 66) 98),(R (R Z2910 u119 119) u128 128),Z3981⟩,⟨(R u82 Z1000 82),Z1991,Z3319,Z4059⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4164,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1247,(R u125 Z2319 125),Z3787⟩,⟨Z519,Z1504,Z2665,(R Z3927 u76 76)⟩,⟨(R u48 (R u16 Z790 16) 48),(R u34 Z1801 34),Z3004,Z4005⟩,⟨Z1063,Z2040,Z3473,Z4078⟩⟩,⟨⟨Z317,(R u82 Z1328 82),(R u63 (R u48 Z2385 48) 63),Z3854⟩,⟨(R Z562 u76 76),Z1548,(R (R Z2722 u55 55) u61 61),Z3945⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R u127 (R u125 Z3151 125) 127),Z4022⟩,⟨(R u82 Z1120 82),Z2102,Z3574,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4126,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1190,(R Z2195 u59 59),Z3644⟩,⟨(R u16 Z361 16),Z1395,Z2538,Z3898⟩,⟨Z659,(R u98 (R u65 Z1695 65) 98),Z2805,Z3968⟩,⟨Z961,(R u98 Z1944 98),(R Z3229 u128 128),Z4045⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4151,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,(R u48 Z2242 48),Z3739⟩,⟨(R u65 Z437 65),Z1447,Z2623,(R Z3915 u57 57)⟩,⟨(R Z750 u31 31),Z1764,Z2946,Z3985⟩,⟨(R u82 Z1010 82),(R (R Z2008 u111 111) u119 119),Z3327,Z4064⟩⟩,⟨⟨Z275,Z1274,(R u48 Z2331 48),Z3803⟩,⟨Z529,Z1513,Z2680,(R Z3932 u76 76)⟩,⟨(R u48 (R u16 Z795 16) 48),(R u98 Z1827 98),Z3017,Z4009⟩,⟨(R u18 Z1077 18),Z2047,Z3493,Z4083⟩⟩,⟨⟨Z323,Z1337,(R u63 Z2394 63),Z3866⟩,⟨Z621,(R u16 Z1620 16),(R Z2749 u119 119),Z3950⟩,⟨(R u82 Z906 82),Z1882,(R u127 (R u125 Z3161 125) 127),Z4027⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3579,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4130 u57 57),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1200,Z2211,Z3686⟩,⟨Z389,Z1401,(R u34 (R u18 Z2560 18) 34),Z3902⟩,⟨Z705,(R u98 Z1731 98),(R Z2881 u55 55),Z3973⟩,⟨Z966,Z1958,(R u63 (R u48 Z3267 48) 63),Z4049⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4155 u57 57),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1225,(R (R Z2275 u76 76) u112 112),Z3758⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),(R Z3919 u76 76)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1780,Z2965,Z3992⟩,⟨Z1032,(R u48 Z2013 48),Z3337,Z4069⟩⟩,⟨⟨Z293,Z1285,(R u48 Z2341 48),Z3816⟩,⟨Z551,Z1528,Z2691,(R Z3936 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),(R Z3096 u59 59),Z4014⟩,⟨(R u18 Z1094 18),(R Z2063 u112 112),Z3538,Z4092⟩⟩,⟨⟨Z333,(R (R Z1363 u31 31) u59 59),(R u63 Z2401 63),Z3875⟩,⟨Z632,(R (R Z1653 u80 80) u95 95),Z2757,Z3955⟩,⟨(R u82 Z912 82),Z1901,(R u127 (R u125 Z3165 125) 127),(R Z4031 u57 57)⟩,⟨Z1156,(R u98 Z2148 98),Z3595,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4142,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1208,(R (R Z2221 u111 111) u123 123),Z3706⟩,⟨(R Z403 u80 80),Z1421,(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨(R Z720 u80 80),(R u98 Z1737 98),Z2904,Z3977⟩,⟨(R u18 Z974 18),(R Z1979 u55 55),(R u63 (R u48 Z3272 48) 63),Z4054⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4160,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1229,(R Z2299 u61 61),Z3764⟩,⟨(R (R Z507 u66 66) u76 76),(R Z1494 u95 95),Z2647,(R Z3923 u76 76)⟩,⟨(R u16 Z782 16),Z1794,(R Z2990 u57 57),Z3997⟩,⟨Z1051,Z2021,Z3385,Z4074⟩⟩,⟨⟨Z309,(R u82 Z1316 82),Z2375,Z3830⟩,⟨Z557,Z1539,Z2700,Z3940⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R (R Z3118 u123 123) u128 128),Z4018⟩,⟨(R u82 Z1113 82),(R Z2088 u57 57),Z3543,Z4099⟩⟩,⟨⟨Z340,Z1369,(R u48 (R u16 Z2451 16) 48),Z3882⟩,⟨Z640,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2768,Z3959⟩,⟨Z922,(R u34 Z1916 34),Z3196,Z4035⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3614,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1186,Z2174,Z3635⟩,⟨Z346,(R (R Z1392 u95 95) u123 123),(R Z2513 u57 57),(R Z3895 u76 76)⟩,⟨Z656,(R u98 (R u65 Z1689 65) 98),Z2794,Z3964⟩,⟨Z950,(R u98 Z1938 98),(R Z3201 u61 61),Z4040⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4148 u57 57),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1215,(R u48 Z2229 48),Z3735⟩,⟨(R u1 Z421 1),Z1438,Z2610,Z3912⟩,⟨(R u16 Z726 16),Z1746,(R Z2911 u128 128),Z3982⟩,⟨(R u82 Z1007 82),Z1997,Z3321,Z4060⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4165 u57 57),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1262,Z2320,Z3789⟩,⟨Z522,Z1507,Z2670,(R Z3928 u76 76)⟩,⟨(R u48 (R u16 Z792 16) 48),(R u34 Z1802 34),Z3007,Z4006⟩,⟨Z1071,Z2041,Z3488,Z4080⟩⟩,⟨⟨Z319,(R u82 Z1329 82),(R u63 (R u48 Z2388 48) 63),Z3858⟩,⟨Z564,Z1551,(R (R Z2724 u55 55) u61 61),Z3946⟩,⟨(R u82 Z901 82),Z1867,(R u127 (R u125 Z3152 125) 127),Z4023⟩,⟨(R u82 Z1121 82),Z2106,Z3575,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4127,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1191,(R Z2196 u59 59),Z3680⟩,⟨(R u16 Z362 16),Z1398,Z2539,Z3899⟩,⟨Z660,(R u34 Z1720 34),Z2859,Z3969⟩,⟨Z962,(R u98 Z1948 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4046⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4152,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1222,Z2252,Z3741⟩,⟨(R u65 Z441 65),Z1464,Z2624,Z3916⟩,⟨Z761,Z1766,(R u125 Z2956 125),Z3986⟩,⟨(R u82 Z1011 82),(R (R Z2009 u111 111) u119 119),Z3328,Z4066⟩⟩,⟨⟨Z276,Z1277,(R u48 Z2332 48),Z3805⟩,⟨Z531,Z1515,Z2681,(R Z3933 u76 76)⟩,⟨(R u48 (R u16 Z796 16) 48),(R u98 Z1828 98),Z3071,Z4010⟩,⟨(R u18 Z1083 18),Z2053,Z3495,Z4084⟩⟩,⟨⟨Z328,Z1341,(R u63 Z2396 63),Z3868⟩,⟨Z622,(R u16 Z1623 16),Z2753,Z3951⟩,⟨(R u82 Z907 82),Z1892,(R u127 (R u125 Z3162 125) 127),Z4028⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2125 34),Z3591,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4131,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1202,(R (R Z2217 u111 111) u123 123),Z3697⟩,⟨Z395,Z1403,(R u34 (R u18 Z2561 18) 34),Z3903⟩,⟨Z706,(R u98 Z1732 98),(R Z2883 u55 55),Z3974⟩,⟨Z967,Z1959,(R u63 Z3268 63),Z4050⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4156,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1226,Z2276,Z3760⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),(R Z3920 u76 76)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1789,Z2977,Z3994⟩,⟨Z1037,(R u48 Z2016 48),Z3339,Z4071⟩⟩,⟨⟨(R Z296 u66 66),Z1286,(R u48 Z2343 48),Z3823⟩,⟨Z554,Z1529,Z2696,(R (R Z3937 u57 57) u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1838 98),Z3112,Z4015⟩,⟨(R u82 Z1103 82),Z2064,Z3539,Z4094⟩⟩,⟨⟨Z334,(R (R Z1364 u31 31) u59 59),(R u48 Z2446 48),Z3878⟩,⟨Z634,(R (R Z1654 u95 95) u128 128),Z2761,Z3956⟩,⟨(R u82 Z914 82),Z1903,(R u125 Z3175 125),Z4032⟩,⟨Z1161,(R u98 Z2152 98),Z3596,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4143,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1210,(R (R Z2222 u111 111) u123 123),Z3718⟩,⟨(R Z404 u80 80),Z1424,(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨(R Z721 u80 80),(R u98 Z1739 98),(R (R Z2906 u119 119) u128 128),(R Z3978 u57 57)⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),(R u63 (R u48 Z3274 48) 63),Z4055⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4161,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1231,(R Z2300 u61 61),Z3765⟩,⟨(R (R Z509 u66 66) u76 76),Z1500,Z2652,(R Z3924 u76 76)⟩,⟨(R u48 (R u16 Z784 16) 48),Z1795,Z2992,Z3998⟩,⟨Z1052,(R u48 Z2025 48),Z3441,Z4075⟩⟩,⟨⟨Z310,(R u82 Z1319 82),(R Z2376 u112 112),Z3847⟩,⟨Z558,Z1540,Z2710,Z3942⟩,⟨(R u82 (R u65 Z862 65) 82),Z1854,(R (R Z3119 u123 123) u128 128),Z4019⟩,⟨(R u82 Z1114 82),(R Z2089 u57 57),Z3545,Z4100⟩⟩,⟨⟨Z341,Z1375,(R u48 (R u16 Z2453 16) 48),Z3883⟩,⟨Z645,(R u34 (R u1 Z1663 1) 34),Z2773,Z3960⟩,⟨Z934,(R u34 Z1917 34),Z3197,Z4036⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3619,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1187,(R Z2191 u59 59),Z3639⟩,⟨Z349,(R (R Z1393 u95 95) u123 123),Z2525,Z3896⟩,⟨Z657,(R u98 (R u65 Z1692 65) 98),Z2795,Z3965⟩,⟨Z952,(R u98 Z1942 98),(R u125 Z3210 125),Z4043⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1216,(R u48 Z2230 48),Z3737⟩,⟨(R u1 Z424 1),(R Z1441 u76 76),(R (R Z2619 u55 55) u59 59),Z3913⟩,⟨(R u16 Z729 16),Z1751,(R u125 Z2944 125),Z3983⟩,⟨(R u82 Z1008 82),(R (R Z2005 u111 111) u119 119),Z3323,Z4061⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4166 u57 57),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1264,(R Z2324 u111 111),Z3794⟩,⟨Z524,Z1509,Z2678,(R Z3929 u76 76)⟩,⟨(R u48 (R u16 Z793 16) 48),(R u34 Z1811 34),Z3015,Z4007⟩,⟨Z1074,Z2043,Z3489,Z4081⟩⟩,⟨⟨Z320,(R u82 Z1331 82),(R u63 (R u48 Z2390 48) 63),Z3860⟩,⟨(R u16 Z572 16),Z1606,(R (R Z2726 u55 55) u61 61),Z3948⟩,⟨(R u82 Z902 82),Z1872,(R u127 (R u125 Z3153 125) 127),Z4024⟩,⟨Z1129,Z2112,Z3577,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4128,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1192,Z2200,Z3682⟩,⟨(R u16 Z373 16),Z1399,(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨Z669,(R u34 (R Z1729 u2 2) 34),Z2872,Z3970⟩,⟨Z963,(R u98 Z1949 98),(R u63 Z3265 63),(R Z4047 u57 57)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1223,Z2257,Z3745⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),Z2630,Z3917⟩,⟨(R (R Z772 u80 80) u111 111),Z1769,(R u125 Z2957 125),Z3987⟩,⟨Z1023,(R (R Z2010 u111 111) u119 119),Z3333,Z4067⟩⟩,⟨⟨Z287,Z1282,(R u48 Z2333 48),Z3806⟩,⟨Z532,Z1526,Z2682,(R Z3934 u76 76)⟩,⟨(R u48 (R u16 Z797 16) 48),(R u98 Z1829 98),(R Z3092 u59 59),(R Z4012 u57 57)⟩,⟨(R u18 Z1087 18),Z2056,Z3496,Z4089⟩⟩,⟨⟨Z330,Z1343,(R u63 Z2398 63),Z3873⟩,⟨Z628,(R Z1628 u31 31),Z2755,Z3953⟩,⟨(R u82 Z909 82),Z1893,(R u127 (R u125 Z3163 125) 127),Z4029⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3593,Z4110⟩⟩⟩,⟨⟨⟨⟨Z88,Z4132,Z88,Z88⟩,Z1203,(R Z2218 u111 111),Z3703⟩,⟨(R Z400 u80 80),Z1404,(R u98 (R u82 Z2577 82) 98),Z3904⟩,⟨(R Z718 u80 80),(R u98 Z1735 98),(R Z2884 u55 55),Z3975⟩,⟨Z970,Z1962,(R u63 Z3269 63),Z4052⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4157,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1227,Z2281,Z3762⟩,⟨(R u65 Z450 65),(R u125 Z1480 125),(R (R Z2645 u119 119) u123 123),(R Z3921 u76 76)⟩,⟨(R (R Z776 u95 95) u111 111),Z1790,Z2978,Z3995⟩,⟨Z1038,(R u48 Z2019 48),Z3341,Z4072⟩⟩,⟨⟨Z300,(R u18 Z1297 18),(R u48 Z2345 48),Z3826⟩,⟨Z555,Z1530,Z2697,(R Z3938 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z3113,Z4016⟩,⟨(R u82 Z1107 82),Z2065,Z3540,Z4096⟩⟩,⟨⟨Z335,(R (R Z1366 u31 31) u59 59),(R u48 (R u16 Z2448 16) 48),Z3880⟩,⟨Z637,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2762,Z3957⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1906 34),Z3177,Z4033⟩,⟨(R Z1176 u95 95),(R u98 Z2154 98),Z3603,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1212,Z2223,Z3719⟩,⟨(R Z405 u80 80),Z1425,Z2594,Z3908⟩,⟨(R Z723 u80 80),(R u98 Z1740 98),(R (R Z2907 u119 119) u128 128),Z3979⟩,⟨(R u82 Z997 82),(R Z1983 u55 55),Z3317,Z4057⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4162 u57 57),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,(R Z2302 u61 61),Z3773⟩,⟨Z512,Z1501,Z2654,(R Z3925 u76 76)⟩,⟨(R u48 (R u16 Z786 16) 48),Z1796,Z2994,Z4003⟩,⟨Z1053,(R u48 Z2028 48),Z3465,(R Z4076 u57 57)⟩⟩,⟨⟨Z314,(R u82 Z1323 82),(R Z2378 u112 112),Z3848⟩,⟨(R Z559 u76 76),Z1541,Z2719,Z3943⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,(R (R Z3120 u123 123) u128 128),Z4020⟩,⟨(R u82 Z1115 82),Z2093,Z3546,Z4101⟩⟩,⟨⟨Z342,Z1381,(R u48 Z2456 48),Z3884⟩,⟨Z646,(R u34 (R u1 Z1666 1) 34),Z2779,Z3961⟩,⟨Z935,(R u98 Z1932 98),(R Z3198 u61 61),Z4037⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3620,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1189,(R Z2193 u59 59),Z3641⟩,⟨Z353,Z1394,Z2537,Z3897⟩,⟨Z658,(R u98 (R u65 Z1694 65) 98),Z2804,Z3966⟩,⟨Z960,(R u98 Z1943 98),Z3222,Z4044⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1217,Z2233,Z3738⟩,⟨(R u65 Z434 65),(R Z1444 u76 76),(R (R Z2620 u55 55) u59 59),Z3914⟩,⟨Z735,Z1763,(R u125 Z2945 125),Z3984⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),Z3325,Z4063⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4167,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1265,Z2329,Z3800⟩,⟨Z528,Z1510,Z2679,(R Z3930 u76 76)⟩,⟨(R u16 Z794 16),(R u98 Z1826 98),Z3016,Z4008⟩,⟨Z1076,Z2044,Z3491,Z4082⟩⟩,⟨⟨Z322,(R u82 Z1332 82),(R u63 (R u48 Z2392 48) 63),Z3861⟩,⟨Z618,(R u16 Z1618 16),(R u125 Z2744 125),Z3949⟩,⟨(R u82 Z903 82),Z1880,(R u127 (R u125 Z3154 125) 127),Z4026⟩,⟨Z1132,Z2115,Z3578,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4129,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1197,Z2205,Z3684⟩,⟨Z382,Z1400,(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨(R u16 Z674 16),(R u98 Z1730 98),(R Z2880 u55 55),Z3971⟩,⟨Z964,(R u98 Z1950 98),(R u63 Z3266 63),Z4048⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4154,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1224,(R (R Z2271 u76 76) u112 112),Z3756⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),Z2636,(R Z3918 u76 76)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1777,(R Z2962 u123 123),Z3988⟩,⟨Z1025,Z2011,Z3335,Z4068⟩⟩,⟨⟨Z288,Z1283,Z2339,Z3809⟩,⟨Z550,Z1527,Z2690,(R Z3935 u76 76)⟩,⟨(R u16 Z798 16),(R u98 Z1836 98),(R Z3094 u59 59),Z4013⟩,⟨(R u18 Z1089 18),(R Z2059 u112 112),Z3536,Z4090⟩⟩,⟨⟨Z331,Z1355,(R u63 Z2399 63),Z3874⟩,⟨Z630,Z1643,Z2756,Z3954⟩,⟨(R u82 Z910 82),Z1894,(R u127 (R u125 Z3164 125) 127),Z4030⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3594,(R Z4111 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4141,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1205,(R (R Z2219 u111 111) u123 123),Z3704⟩,⟨(R Z401 u80 80),Z1413,(R u98 (R u82 Z2583 82) 98),Z3905⟩,⟨(R Z719 u80 80),(R u98 Z1736 98),Z2901,Z3976⟩,⟨(R u18 Z971 18),Z1965,(R u63 (R u48 Z3270 48) 63),Z4053⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4158,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1228,(R Z2297 u61 61),Z3763⟩,⟨Z491,(R u125 Z1483 125),(R (R Z2646 u119 119) u123 123),(R Z3922 u76 76)⟩,⟨(R u48 (R u16 Z781 16) 48),Z1791,(R Z2989 u57 57),Z3996⟩,⟨Z1039,(R u48 Z2020 48),Z3384,Z4073⟩⟩,⟨⟨Z308,(R u18 Z1299 18),Z2354,Z3829⟩,⟨Z556,Z1538,Z2699,(R Z3939 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),Z3117,Z4017⟩,⟨(R u82 Z1109 82),Z2077,Z3542,(R Z4098 u57 57)⟩⟩,⟨⟨Z336,(R (R Z1367 u31 31) u59 59),(R u48 (R u16 Z2450 16) 48),Z3881⟩,⟨Z638,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2767,(R Z3958 u57 57)⟩,⟨Z917,(R u34 Z1911 34),Z3194,Z4034⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3613,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4145,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1213,(R u48 Z2224 48),Z3722⟩,⟨Z406,Z1427,Z2598,Z3910⟩,⟨Z724,(R u98 Z1742 98),(R (R Z2909 u119 119) u128 128),Z3980⟩,⟨(R u82 Z998 82),(R Z1984 u55 55),Z3318,Z4058⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4163,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1236,Z2311,Z3774⟩,⟨Z518,Z1502,Z2664,(R Z3926 u76 76)⟩,⟨(R u48 (R u16 Z787 16) 48),(R u34 Z1800 34),Z2995,Z4004⟩,⟨Z1059,(R u48 Z2031 48),Z3467,Z4077⟩⟩,⟨⟨Z316,(R u82 Z1325 82),(R Z2379 u112 112),Z3849⟩,⟨(R Z560 u76 76),Z1542,(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,(R (R Z3122 u123 123) u128 128),Z4021⟩,⟨(R u82 Z1119 82),Z2094,Z3547,Z4102⟩⟩,⟨⟨Z343,(R (R Z1389 u95 95) u123 123),Z2488,Z3885⟩,⟨Z647,(R u34 (R u1 Z1668 1) 34),Z2782,Z3962⟩,⟨Z936,(R u98 Z1936 98),(R Z3199 u61 61),Z4038⟩,⟨Z1182,Z2170,Z3632,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
