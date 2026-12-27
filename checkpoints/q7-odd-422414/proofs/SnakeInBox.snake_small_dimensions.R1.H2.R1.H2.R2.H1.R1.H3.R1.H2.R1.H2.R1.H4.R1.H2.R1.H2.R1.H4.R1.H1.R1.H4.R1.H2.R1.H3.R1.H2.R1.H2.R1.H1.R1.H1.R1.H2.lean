import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2537134 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (lf 1400875) (lf 13893197967) (lf 62129722712141)) (node (node (lf 81605370651179753903570950) (lf 113261912113206) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1466419) (lf 14564368533) (lf 134706483601589)) (node (lf 118209782145159) (lf 136351858475188) (lf 120960977617050) (lf 3482023)) (node (lf 10551960965571011592206) (lf 127007486173319) (lf 1859683) (lf 3457359))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (lf 129205167022219) (lf 16175079625) (lf 139104396091565)) (node (node (lf 7600842263877932630150) (lf 131953878499386) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 133602945163411) (lf 118211661586583) (lf 13872528070710125068344)) (node (lf 50029725442059) (lf 12550824107) (lf 53332555702301) (lf 3178789)) (node (lf 53328528777233) (lf 15638143177) (lf 128108608643271) (lf 3473755))) (node (node (node (lf 5033385995) (lf 131951059927056) (lf 5033385995) (lf 5033385995)) (lf 11879686285) (lf 63228026183699) (lf 1990771)) (node (node (lf 12013707411) (lf 128656685744206) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 66526963769429) (lf 68726792364093)) (node (lf 102814874558603) (lf 139100905906333) (lf 139103322218701) (lf 3244337)) (node (lf 30239724199943) (lf 129207314784459) (lf 136905372803303) (lf 3309923))) (node (node (node (lf 95117487743115) (lf 102265185058846) (lf 95117487743115) (lf 95117487743115)) (lf 792729753094504590) (lf 1089988771796639890) (lf 2007157)) (node (node (lf 2080563207) (lf 138553498501216) (lf 2080563207) (lf 2080563207)) (lf 12416639127) (lf 1117015867454554312) (lf 8658067577)) (node (lf 51131384569883) (lf 47834058006599) (lf 6376087631) (lf 3178813)) (node (lf 1384489) (lf 1679563) (lf 1630362445917470794) (lf 3539307)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 15101190349) (lf 68727060930637)) (node (node (lf 87420906365063) (lf 126456051843126) (lf 87420906365063) (lf 87420906365063)) (lf 63225475784723) (lf 9003002018649834406036) (lf 139104664330421)) (node (lf 963870385950048390) (lf 33539064487963) (lf 1810525) (lf 3326221)) (node (lf 10671579279) (lf 1035945575462789254) (lf 194621209395299) (lf 3277139))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (lf 1053944578930204810) (lf 1080987069697327304) (lf 1974385)) (node (node (lf 10035244966473436872712) (lf 1753174) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 1089971177462849682) (lf 118761685827734) (lf 136905641107641)) (node (lf 32437673615371) (lf 33539064504349) (lf 105181121531399715324264476) (lf 3309861)) (node (lf 123705863954577) (lf 50033081294923) (lf 127558852591782) (lf 3293533))) (node (node (node (lf 13624254603) (lf 100066027552796) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 120410953392339) (lf 1666395641519816754)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (lf 12685058197) (lf 6510288969) (lf 14020102025498287898684)) (node (lf 120407194820747) (lf 1532079) (lf 139103053652125) (lf 3359031)) (node (lf 10847144907794660253702) (lf 120410416439435) (lf 136904835915945) (lf 3424615))) (node (node (node (lf 1171471) (lf 119857371365406) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 5973385299) (lf 68727329415253)) (node (node (lf 5838921751) (lf 138553901154406) (lf 5838921751) (lf 5838921751)) (lf 12282290327) (lf 51133398212635) (lf 8658034785)) (node (lf 8117288054694580748428) (lf 56630151012359) (lf 6375989279) (lf 3178821)) (node (lf 3825606697) (lf 1941709) (lf 130307900334283) (lf 3342701)))) (node (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (lf 10994520702001000833034) (lf 16174932169) (lf 13429788193594314162220)) (node (node (lf 113810124972175) (lf 138550679928886) (lf 113810124972175) (lf 113810124972175)) (lf 63225878437907) (lf 48934106488855) (lf 1135043461982617780)) (node (lf 5973155863) (lf 1414163272303001626) (lf 53332555816989) (lf 3522833)) (node (lf 2214846493) (lf 7047159881) (lf 16242262243) (lf 3408215))) (node (node (node (lf 109962438189190) (lf 100065222246416) (lf 109962438189190) (lf 109962438189190)) (lf 7315234859) (lf 1728595) (lf 13577380161132188991536)) (node (node (lf 6493974569610265067656) (lf 1917034) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074931) (lf 66526426882133) (lf 136905573990584)) (node (lf 50031738707979) (lf 68723570860061) (lf 123709890977949) (lf 3326247)) (node (lf 1417385) (lf 58829174300683) (lf 62129454243913) (lf 3440993))) (node (node (node (lf 11476885643) (lf 119857237147676) (lf 11476885643) (lf 11476885643)) (lf 25841409253391) (lf 120410819158163) (lf 134706483716275)) (node (node (lf 7748434236364146507923) (lf 131956025983066) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 30239992635415) (lf 136903762043093) (lf 139104597410012)) (node (lf 6862900449933387776138) (lf 1433759) (lf 9298167940976811278492) (lf 3506487)) (node (lf 127004935774343) (lf 981897982156300426) (lf 132506789159081) (lf 3211625))) (node (node (node (lf 43433863553039) (lf 131951999451166) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849681) (lf 7852466261) (lf 13724918087124272185396)) (node (node (lf 30238650327047) (lf 136355548954736) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136309) (lf 12765570287955624935450) (lf 3195139)) (node (lf 8117414157133615890572) (lf 118211393167559) (lf 106390194929471084095537184) (lf 3342661)) (node (lf 12416524455) (lf 15906480269) (lf 129758144512202) (lf 3482023)))) (node (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (lf 129205167038635) (lf 16174932113) (lf 139104127639757)) (node (node (lf 96217938911367) (lf 119859250413626) (lf 96217938911367) (lf 96217938911367)) (lf 133602945179827) (lf 12617996333166656798742) (lf 70926621024345)) (node (lf 50029859676187) (lf 12685107371) (lf 68725718605853) (lf 3440927)) (node (lf 6509830175) (lf 15638012103) (lf 1612345848116297798) (lf 3539287))) (node (node (node (lf 1812062219) (lf 119856431841296) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 63227623530515) (lf 16175177961)) (node (node (lf 3422773267) (lf 2064508) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 6510288983) (lf 2072701)) (node (lf 87421711769739) (lf 103916399599773) (lf 121510733389981) (lf 3440943)) (node (lf 1368103) (lf 12175328519691929477130) (lf 66528037642313) (lf 3539297))) (node (node (node (lf 15944059559947) (lf 131951865233436) (lf 15944059559947) (lf 15944059559947)) (lf 1360112928808026126) (lf 133605092909203) (lf 134156727894194)) (node (node (lf 116560313360530) (lf 128657893703776) (lf 116560313360530) (lf 116560313360530)) (lf 1396146124410372118) (lf 136904298930389) (lf 1139544861982818492)) (node (lf 1286173) (lf 1745097) (lf 6510338135) (lf 3440955)) (node (lf 819750800968704134) (lf 1679437) (lf 1117024664621220008) (lf 3391851))) (node (node (node (lf 25840603750407) (lf 1425454) (lf 25840603750407) (lf 25840603750407)) (lf 1080961229026328744) (lf 16443416787) (lf 136905641320661)) (node (lf 118208171532435) (lf 8120639529) (lf 121510733373595) (lf 3326211)) (node (lf 17044242358287) (lf 118210990497927) (lf 123709890961569) (lf 3342667)) (node (lf 12416524425) (lf 1504253957890457614) (lf 1062978719843958954) (lf 3391859))))) (node (node (node (node (node (lf 141838208024582) (lf 3178869) (lf 141838208024582) (lf 141838208024582)) (lf 32438747504683) (lf 13893165199) (lf 62129722712109)) (node (node (lf 81605370723237347941498886) (lf 117659958689846) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 32439284441139) (lf 16443482325) (lf 139104933028053)) (node (lf 819742003734659206) (lf 136351858475176) (lf 120960977551514) (lf 3514795)) (node (lf 10805829787) (lf 127008023044231) (lf 63229100089443) (lf 3490127))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (lf 837765199746654346) (lf 15101141137) (lf 1080994218401956012)) (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (lf 133603213598867) (lf 118761685926086) (lf 13872528070709319761976)) (node (lf 50031738724379) (lf 12550824091) (lf 68725987057693) (lf 3195173)) (node (lf 6509830161) (lf 14564270217) (lf 127008828350631) (lf 3490139))) (node (node (node (lf 5033517067) (lf 136349106503696) (lf 5033517067) (lf 5033517067)) (lf 15906250925) (lf 12470404365078758055954) (lf 64329148424243)) (node (node (lf 14161191059) (lf 131955220676686) (lf 14161191059) (lf 14161191059)) (lf 12685090997) (lf 6510288981) (lf 14020102025498824900700)) (node (lf 120407060603019) (lf 851282596235411612) (lf 123709890863261) (lf 3162419)) (node (lf 56628540203047) (lf 120410282221707) (lf 132506789404873) (lf 3342691))) (node (node (node (lf 95118293082253) (lf 1294366) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 1089990970819895442) (lf 68727597867123)) (node (node (lf 3691241495) (lf 128658296356966) (lf 3691241495) (lf 3691241495)) (lf 12282388647) (lf 1794139) (lf 8658067569)) (node (lf 103914654638235) (lf 56630151028807) (lf 6376087583) (lf 3309885)) (node (lf 3288670247) (lf 14832738507) (lf 1630362445917470762) (lf 3178861)))) (node (node (node (node (lf 9799024774) (lf 3375481) (lf 9799024774) (lf 9799024774)) (lf 58827831894059) (lf 16174932173) (lf 68727060930605)) (node (node (lf 96216999387271) (lf 128655075131446) (lf 96216999387271) (lf 96216999387271)) (lf 32439284424723) (lf 1761367) (lf 1135043461982863540)) (node (lf 963870386419851398) (lf 33539064422427) (lf 53332555817045) (lf 3211535)) (node (lf 10671546511) (lf 1646665) (lf 133606435250403) (lf 3293523))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 1008919579920498832) (lf 70926084186217)) (node (node (lf 9731956877) (lf 1785946) (lf 9731956877) (lf 9731956877)) (lf 1089973376486105234) (lf 118211594469526) (lf 136904835801273)) (node (lf 50029859659787) (lf 68723570860085) (lf 123709890978005) (lf 3326245)) (node (lf 123705863938193) (lf 58829174317131) (lf 127008761233574) (lf 3318163))) (node (node (node (lf 10403045515) (lf 102265050841116) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 133605092925651) (lf 1666395641519685682)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 16443220149) (lf 8120967257) (lf 139104664527069)) (node (lf 120409073901723) (lf 1532063) (lf 9298167940976811344076) (lf 3408183)) (node (lf 10847144912192706764806) (lf 129206509461643) (lf 128108608430249) (lf 3457383))) (node (node (node (lf 17043571204103) (lf 123155906297886) (lf 17043571204103) (lf 17043571204103)) (lf 11216124826914660876304) (lf 6241820755) (lf 68727329415221)) (node (node (lf 30238650327059) (lf 131957099724906) (lf 30238650327059) (lf 30238650327059)) (lf 828762948696850582) (lf 50033349713947) (lf 8657969249)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 1843297) (lf 3195205)) (node (lf 7046832169) (lf 1679501) (lf 130307900334251) (lf 3285391)))) (node (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (lf 10994736874783114616842) (lf 13893181585) (lf 139104396091627)) (node (node (lf 96217938911371) (lf 1523770) (lf 96217938911371) (lf 96217938911371)) (lf 11289668611578937106450) (lf 47834326425623) (lf 2039929)) (node (lf 5973155873) (lf 1414163272302936090) (lf 68725718605909) (lf 3244315)) (node (lf 18144022470673) (lf 5973286921) (lf 1892455) (lf 3424599))) (node (node (node (lf 109962438246537) (lf 102264245534736) (lf 109962438246537) (lf 109962438246537)) (lf 4094042157) (lf 50033618231379) (lf 1657386792527921200)) (node (node (lf 1204243) (lf 1966192) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 5973401685) (lf 1121530463204868280)) (node (lf 85231410240267290920763402) (lf 11658900734476825231388) (lf 139103053766869) (lf 3309867)) (node (lf 1482921) (lf 58829979607051) (lf 62129454243881) (lf 3473761))) (node (node (node (lf 13624369291) (lf 123155772080156) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 133604958691475) (lf 134706483585203)) (node (node (lf 117108525670547) (lf 136354072559706) (lf 117108525670547) (lf 117108525670547)) (lf 1396146674501828646) (lf 123709622509769) (lf 139104597409980)) (node (lf 8043618172539944263826) (lf 102266796621982) (lf 9298154428528259072156) (lf 3522871)) (node (lf 127005875364007) (lf 1053955576194228362) (lf 136904835670185) (lf 3309929))) (node (node (node (lf 25840603750411) (lf 136350046027806) (lf 25840603750411) (lf 25840603750411)) (lf 132503030833297) (lf 7852499029) (lf 13724936101522781667380)) (node (node (lf 47830836371463) (lf 138554572243056) (lf 47830836371463) (lf 47830836371463)) (lf 66524279136297) (lf 12765570287405265141786) (lf 3227907)) (node (lf 1302559) (lf 127007486189767) (lf 12987084341976450695200) (lf 3211591)) (node (lf 15637749927) (lf 1695823) (lf 129758144512170) (lf 3506545)))) (node (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 129204227498123) (lf 16175079629) (lf 139104127639725)) (node (node (lf 113810124955783) (lf 123157785346106) (lf 113810124955783) (lf 113810124955783)) (lf 133603213615283) (lf 12617996332616565440534) (lf 66527500640313)) (node (lf 32437539397651) (lf 12685107355) (lf 68725987057749) (lf 3473695)) (node (lf 53328528793617) (lf 1777865) (lf 1612345848116297766) (lf 3359067))) (node (node (node (lf 2885804043) (lf 123154966773776) (lf 2885804043) (lf 2885804043)) (lf 12684992683) (lf 63228026216531) (lf 16175177905)) (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 66526426882121) (lf 68727329366109)) (node (lf 120407194837147) (lf 139100906021037) (lf 139103053766813) (lf 3457327)) (node (lf 30239724216359) (lf 120410416455883) (lf 66528037642281) (lf 3162467))) (node (node (node (lf 42333143965709) (lf 136349911810076) (lf 42333143965709) (lf 42333143965709)) (lf 11879702699) (lf 133605361344659) (lf 134156727763122)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 12416639155) (lf 136904298930377) (lf 1139544861982818492)) (node (lf 33537319477275) (lf 1745101) (lf 6510338127) (lf 3473723)) (node (lf 1035927981531660455) (lf 6241755211) (lf 1925227) (lf 3441003))) (node (node (node (lf 43432789794823) (lf 123156980039726) (lf 43432789794823) (lf 43432789794823)) (lf 1080961229026328720) (lf 14295916693) (lf 136905641320629)) (node (lf 118209782145171) (lf 136901614297269) (lf 120410684874907) (lf 3350935)) (node (lf 10551960966121102983190) (lf 127007083520135) (lf 15101304993) (lf 3359055)) (node (lf 15637881001) (lf 1504253957890424846) (lf 129207784521898) (lf 3424627))))) (node (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (lf 58827026571307) (lf 113813078204559) (lf 68726792478797)) (node (node (lf 87420906365067) (lf 119858981978166) (lf 87420906365067) (lf 87420906365067)) (lf 63225610018867) (lf 14832803989) (lf 139104933028021)) (node (lf 963857191810515078) (lf 1531963) (lf 990912328639266970) (lf 3547567)) (node (lf 10805829783) (lf 963883583378350214) (lf 194620672491619) (lf 3539279))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (lf 1053944579064430763) (lf 16174882961) (lf 1135037413930401964)) (node (node (lf 26940249612303) (lf 138550948364346) (lf 26940249612303) (lf 26940249612303)) (lf 837769598330101906) (lf 972895731106496662) (lf 136905641238745)) (node (lf 32437673615379) (lf 846779546229620890) (lf 105180088500219139439820828) (lf 3227941)) (node (lf 88521357631633) (lf 15638012041) (lf 127558852821190) (lf 3539291))) (node (node (node (lf 9597722763) (lf 138548129792016) (lf 9597722763) (lf 9597722763)) (lf 12684992653) (lf 12470512451469814947858) (lf 63228563054643)) (node (node (lf 10403111059) (lf 138552290541646) (lf 10403111059) (lf 10403111059)) (lf 12416622741) (lf 8120901717) (lf 14020102025498824900668)) (node (lf 120409073885339) (lf 1135011022429913260) (lf 139103322218653) (lf 3277107)) (node (lf 56628003266567) (lf 129206375243915) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 112710479126669) (lf 113260301500446) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 1089990970954113170) (lf 66528306159701)) (node (node (lf 5838725143) (lf 131956831289446) (lf 5838725143) (lf 5838725143)) (lf 12282388631) (lf 51133398278219) (lf 8658067553)) (node (lf 103914386186389) (lf 56630687948871) (lf 6376054863) (lf 3350935)) (node (lf 3825541159) (lf 15906480331) (lf 1630362445917274154) (lf 3244397)))) (node (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (lf 58827026554891) (lf 13893214353) (lf 13429734148749316948012)) (node (node (lf 113809185431687) (lf 131953610063926) (lf 113809185431687) (lf 113809185431687)) (lf 63225878470707) (lf 48934106587207) (lf 1117027414004367540)) (node (lf 3825475607) (lf 32439015923739) (lf 53332555817037) (lf 3244303)) (node (lf 720663361889681550) (lf 5973286983) (lf 15705358563) (lf 3342675))) (node (node (node (lf 1140924423) (lf 85771570872336) (lf 1140924423) (lf 1140924423)) (lf 3288703019) (lf 1080977173958426768) (lf 62129722695729)) (node (node (lf 11879456909) (lf 1835104) (lf 11879456909) (lf 11879456909)) (lf 1482805) (lf 1777753) (lf 136905574121688)) (node (lf 50031738740763) (lf 33539064438813) (lf 123709890977997) (lf 3211559)) (node (lf 88521290514576) (lf 58829979639883) (lf 1908841) (lf 3375457))) (node (node (node (lf 11476787339) (lf 1277980) (lf 11476787339) (lf 11476787339)) (lf 26941189349391) (lf 118211795902611) (lf 1666395090623021106)) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 8120901705) (lf 139104664395965)) (node (lf 120409073868947) (lf 1499311) (lf 8265136760400524181660) (lf 3424567)) (node (lf 127005338443943) (lf 129207314768011) (lf 136905372803273) (lf 3506535))) (node (node (node (lf 25840603766799) (lf 126454441230366) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849709) (lf 7852433491) (lf 68727597867093)) (node (node (lf 47830836371475) (lf 136355146301546) (lf 47830836371475) (lf 47830836371475)) (lf 1515577) (lf 12765570287955625001034) (lf 3162371)) (node (lf 8117414157133615939724) (lf 12027664488512367419398) (lf 12987084341976450695256) (lf 3227973)) (node (lf 7046897705) (lf 15906611405) (lf 130307900137643) (lf 3375473)))) (node (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (lf 10994736881380184383498) (lf 16175079631) (lf 132507057873101)) (node (node (lf 113810124955787) (lf 113262180548666) (lf 113810124955787) (lf 113810124955787)) (lf 11289920813158069854226) (lf 12617996333166656897094) (lf 70926621122649)) (node (lf 1269787) (lf 1414162721943142426) (lf 51133398294557) (lf 3359007)) (node (lf 53328528793629) (lf 1646791) (lf 57731273482279) (lf 3473751))) (node (node (node (lf 1138699) (lf 1179664) (lf 1138699) (lf 1138699)) (lf 7315267629) (lf 63227757764691) (lf 1657395039200706608)) (node (node (lf 3422740499) (lf 1982578) (lf 3422740499) (lf 3422740499)) (lf 4094107701) (lf 53332287348809) (lf 136904768684216)) (node (lf 85232590957988797898440714) (lf 103916399665309) (lf 121510733455517) (lf 3359023)) (node (lf 1482925) (lf 12175256455500821782538) (lf 66527500755017) (lf 3490145))) (node (node (node (lf 13624500363) (lf 126454307012636) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 133605361377491) (lf 133605898215603)) (node (node (lf 117110136348821) (lf 138553095848026) (lf 117110136348821) (lf 117110136348821)) (lf 1396146674501828630) (lf 136904298930391) (lf 139104597278908)) (node (lf 8043618172539944263818) (lf 178126521466952) (lf 9298167940976408625308) (lf 3359035)) (node (lf 127005338427527) (lf 1053962173263995018) (lf 1080992019110232232) (lf 3342697))) (node (node (node (lf 43432789794827) (lf 138549069316126) (lf 43432789794827) (lf 43432789794827)) (lf 132503030800529) (lf 14564368595) (lf 13724936103172250435636)) (node (node (lf 47832447049751) (lf 138555109113976) (lf 47832447049751) (lf 47832447049751)) (lf 8120639543) (lf 121510733439179) (lf 3260675)) (node (lf 18144022454295) (lf 113812943986823) (lf 12987084341976450662432) (lf 3342663)) (node (lf 12416589993) (lf 43435743043599) (lf 1062978719843958954) (lf 3539313)))) (node (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (lf 129205167055019) (lf 15101173905) (lf 130307900154029)) (node (node (lf 113811198697607) (lf 126456320278586) (lf 113811198697607) (lf 113811198697607)) (lf 133602810945683) (lf 119311441748167) (lf 13872528070710125199448)) (node (lf 50029725442067) (lf 103916399648939) (lf 53332555767837) (lf 3490079)) (node (lf 2214830097) (lf 1908937) (lf 1612345848116068390) (lf 3391835))) (node (node (node (lf 5033287691) (lf 126453501706256) (lf 5033287691) (lf 5033287691)) (lf 15906218155) (lf 50033618214931) (lf 16175145137)) (node (node (lf 5570453523) (lf 123159127523406) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 5973401673) (lf 68727329366077)) (node (lf 102814874558611) (lf 139100906021021) (lf 139103322218709) (lf 3506479)) (node (lf 56628003282983) (lf 129206509478091) (lf 13282196222757367775272) (lf 3228003))) (node (node (node (lf 9887797121271134789642) (lf 138548935098396) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11745452199) (lf 1089990970954121427) (lf 1099011914909499570)) (node (node (lf 2080563219) (lf 133055940280416) (lf 2080563219) (lf 2080563219)) (lf 101717107957911) (lf 1008925627905638600) (lf 1056863)) (node (lf 51129505521691) (lf 14228750536) (lf 6510338079) (lf 3506491)) (node (lf 1035927981128999046) (lf 7315497035) (lf 59930565173323) (lf 3457387))) (node (node (node (lf 43433863536647) (lf 102266795671606) (lf 43433863536647) (lf 43433863536647)) (lf 1080961229026295952) (lf 14832836821) (lf 139104664576213)) (node (lf 118208171532423) (lf 136901614297257) (lf 120960977617098) (lf 3416479)) (node (lf 10551960966121102983182) (lf 127008023109831) (lf 15101272225) (lf 3408207)) (node (lf 15637749897) (lf 12322848423038629232654) (lf 1941613) (lf 3473779))))) (node (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 113813011087502) (lf 68726792478765)) (node (node (lf 113809185431691) (lf 123157516910646) (lf 113809185431691) (lf 113809185431691)) (lf 63225878454323) (lf 16443416725) (lf 136905641074869)) (node (lf 963870386419851410) (lf 33539064487979) (lf 120410617757850) (lf 3383707)) (node (lf 10671579287) (lf 1035941177416278150) (lf 194621209362531) (lf 3162451))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (lf 1053937981860438154) (lf 16175079569) (lf 1135039063399170220)) (node (node (lf 10035244966473436872716) (lf 1687630) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 1089973376620331187) (lf 118761685926038) (lf 136905641238713)) (node (lf 50029859659795) (lf 1548349) (lf 105181121517887267174711324) (lf 3260709)) (node (lf 123705863954589) (lf 1663051) (lf 127558852821158) (lf 3244381))) (node (node (node (lf 11476770955) (lf 86871887822876) (lf 11476770955) (lf 11476770955)) (lf 15906349229) (lf 12470512453668838203410) (lf 1666395641519816786)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (lf 16443187381) (lf 66526963769417) (lf 14020102025498824769596)) (node (lf 120407194820755) (lf 1532087) (lf 139103053717661) (lf 3309875)) (node (lf 56628540137479) (lf 129207314800843) (lf 136904835915977) (lf 3408231))) (node (node (node (lf 918828891648401546) (lf 117658348077086) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688745) (lf 1744981) (lf 66528306159669)) (node (node (lf 5838659591) (lf 136354877866086) (lf 5838659591) (lf 5838659591)) (lf 100617327796375) (lf 51133398278171) (lf 8658034801)) (node (lf 6936696433977169445004) (lf 47834057990151) (lf 6376054815) (lf 3547567)) (node (lf 7046766631) (lf 1810637) (lf 1630361895557480490) (lf 3309933)))) (node (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (lf 58827831861259) (lf 15101190345) (lf 13429788191944845393964)) (node (node (lf 96217938927759) (lf 136351656640566) (lf 96217938927759) (lf 96217938927759)) (lf 63225610002451) (lf 48934106587159) (lf 1135041812513849524)) (node (lf 5972877321) (lf 1414163272303001642) (lf 68725987057755) (lf 3490065)) (node (lf 1318945) (lf 7047028807) (lf 16242229475) (lf 3359063))) (node (node (node (lf 110512261177481) (lf 86871082516496) (lf 110512261177481) (lf 110512261177481)) (lf 4094009387) (lf 1080987069563076752) (lf 1657395039200706664)) (node (node (lf 11879587985) (lf 1884262) (lf 11879587985) (lf 11879587985)) (lf 3825639475) (lf 53332287348821) (lf 136905574121656)) (node (lf 50031738707987) (lf 68723570860077) (lf 139103322218715) (lf 3309863)) (node (lf 160532187676712) (lf 50033081278475) (lf 66528037642343) (lf 3408225))) (node (node (node (lf 13624270987) (lf 113260167282716) (lf 13624270987) (lf 13624270987)) (lf 26941189316623) (lf 133605361361107) (lf 134706483716307)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 31339772796967) (lf 123709622509781) (lf 139104127525053)) (node (lf 120409073868939) (lf 1499295) (lf 9298167940976811344028) (lf 3473719)) (node (lf 127005875314855) (lf 1053962173398221003) (lf 136905372803241) (lf 3178857))) (node (node (node (lf 43432789811215) (lf 128653464518686) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849705) (lf 6241853525) (lf 68727597867061)) (node (node (lf 47832446984211) (lf 138554169589866) (lf 47832446984211) (lf 47832446984211)) (lf 3825655861) (lf 12765570287955625000986) (lf 3187075)) (node (lf 8117414155484147122316) (lf 12027736546106405347334) (lf 12986944728738600517664) (lf 3293509)) (node (lf 11879653543) (lf 14832738445) (lf 129207851638955) (lf 3457393)))) (node (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (lf 129204361732267) (lf 15101190289) (lf 132507057873069)) (node (node (lf 113811198697611) (lf 117660227125306) (lf 113811198697611) (lf 113811198697611)) (lf 11289920815357093109778) (lf 12617996333166656897046) (lf 66528306077753)) (node (lf 32437673631771) (lf 12685107379) (lf 68725718605901) (lf 3408159)) (node (lf 2214846481) (lf 14564270279) (lf 57731273252903) (lf 3490135))) (node (node (node (lf 1812045835) (lf 113259361976336) (lf 1812045835) (lf 1812045835)) (lf 7315365933) (lf 63228026200147) (lf 1657395039200673840)) (node (node (lf 5570224147) (lf 2031736) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 66526963769431) (lf 1121530463204868280)) (node (lf 87421711769747) (lf 139100906021045) (lf 139103053766861) (lf 3408175)) (node (lf 12081004712) (lf 12175328513094859710474) (lf 66527500754985) (lf 3514795))) (node (node (node (lf 7453250302387237781643) (lf 128653330300956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899384334) (lf 120410953375891) (lf 134156727894226)) (node (node (lf 98966516703378) (lf 126458870415456) (lf 98966516703378) (lf 98966516703378)) (lf 1396146674501730326) (lf 136903762043081) (lf 139104060407996)) (node (lf 8043618172539877081226) (lf 1679561) (lf 6510338139) (lf 3391803)) (node (lf 127005875298439) (lf 1053962173398212746) (lf 1117020816129196200) (lf 3359083))) (node (node (node (lf 43433863536651) (lf 100067235512366) (lf 43433863536651) (lf 43433863536651)) (lf 797232803100295312) (lf 14832804051) (lf 139104933028083)) (node (lf 47832446984199) (lf 8120639541) (lf 121510733439131) (lf 3293443)) (node (lf 18144022421519) (lf 127008023060679) (lf 15101305049) (lf 3162443)) (node (lf 15637815465) (lf 1504253957890457670) (lf 129758144315562) (lf 3359091)))) (node (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (lf 129204361715851) (lf 16174915729) (lf 139104396091597)) (node (node (lf 6420178585566483398790) (lf 128655343566906) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133603213631667) (lf 119311441748119) (lf 13872528070710125199416)) (node (lf 32437539397643) (lf 103916399648923) (lf 68725987057741) (lf 3522847)) (node (lf 6509830173) (lf 1646729) (lf 1612345298024710182) (lf 3440987))) (node (node (node (lf 2885902347) (lf 128652524994576) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 63227757748243) (lf 132506990739632)) (node (node (lf 10403094675) (lf 126457662455886) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 8120901719) (lf 68727329235005)) (node (lf 120407060603027) (lf 139100905971869) (lf 123709890928797) (lf 3522863)) (node (lf 56628540153895) (lf 113813212455051) (lf 13282196226605859799080) (lf 3260771))) (node (node (node (lf 86321394720907) (lf 100066161770526) (lf 86321394720907) (lf 86321394720907)) (lf 11745452175) (lf 981902380739747986) (lf 133605831098546)) (node (node (lf 5838659603) (lf 136354475212896) (lf 5838659603) (lf 5838659603)) (lf 12416639143) (lf 1117012018962530504) (lf 25636634718)) (node (lf 51129237069837) (lf 1630279) (lf 6376087639) (lf 3522875)) (node (lf 1035927981531652230) (lf 7315628109) (lf 59930564976683) (lf 3506539))) (node (node (node (lf 43433863667727) (lf 1490998) (lf 43433863667727) (lf 43433863667727)) (lf 1080961228892078224) (lf 16443449557) (lf 139104664576181)) (node (lf 118209782210711) (lf 101717040857256) (lf 990912328639266970) (lf 3449251)) (node (lf 10551960966121102950414) (lf 118211393151111) (lf 123709823844512) (lf 3440975)) (node (lf 8560118009301034123400) (lf 13893198023) (lf 68727060930667) (lf 3506547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ea47bc4550945 0x21e243dc83b04d2 0xfda47cc83504d2 0xe6c1ae48fb8ab6) (w 0x23fe1ca840691fb 0x18da480c35f0945 0x1b412a490391f2 0x241e41087c4920b)) (q (w 0x1ce238ac8210e29 0x4b40bd4739901e 0x242e026809e9213 0x226a486c80f1019) (w 0x162c2d2490f825a 0x244e41087349223 0x203448ac80f0f61 0x245e350880d8aea))) (q (q (w 0x1eb248cc5af0d39 0x24760bf891b8e2a 0x247e383881f0dbd 0x207a490c8211015) (w 0x248e3d6881f9042 0x249e2ba89258dbe 0x1f2a3aac8210ea9 0x24ae2cf89298e02)) (q (w 0x1b7c40fc81f1015 0x1d2248cc919125b 0xf1c27e49219242 0x24c60f985d8925f) (w 0x2a499c3e111f9 0xdc41bf835d077e 0x24d641087ec877f 0x24de206841306b9)))) (q (q (q (w 0x17ca49cc7050e3d 0x20243f2493b8402 0x183e1aa860f0eda 0x1fcc387c7b70e1d) (w 0x24fe0e18252927b 0x1b7a4a0c64f0be1 0x1c1441549439052 0x1c6a38fc71f0dbe)) (q (w 0xf524a2c73b0fe2 0x5f24a3c00b08b6 0x24cc2034949825a 0x240e2d789029297) (w 0x2a4a6c20b04a9 0x204c3a1494f8546 0x1d0e0d782950e42 0x1b84337832b0d89))) (q (q (w 0x99c2dd863092a3 0xe541cd84a88b77 0x1f1649a87c492a7 0xa924aac94502f9) (w 0x8f436949578576 0x14bc45c49598476 0x24ca4adc8ab115a 0x14042bf895d88ea)) (q (w 0x20243b6495f8a06 0x149629283550f4e 0x22bc2e081d30b4d 0x22dc459887910fe) (w 0x258e33b865a92c3 0x224a4b2c6130be1 0x1eba4b3c8b9067a 0x1ab23d7c8191036))))) (q (q (q (q (w 0x1c1c40b49698b9a 0x25b63db87b492d7 0x1e0a3c0c7f10f01 0x25be39e87838f6e) (w 0x15ca37fc6ff0e99 0x50c00549719236 0x1e6a4bac13f12e7 0x25de3d6879b9042)) (q (w 0x1d5a4bcc7030eb9 0x25f638b897b9036 0x205a4bcc9790f45 0x4e4005497f8f36) (w 0x1bec3b84981826e 0xd724c1c72b06aa 0x150429e8985881e 0x14b44c249878afe))) (q (q (w 0x209641286de9313 0x262e2a0853d06b9 0x140a4c6c3c9114d 0x1cea4c7c5370776) (w 0xbb416b49918e02 0x22b42ac88a89327 0x5540048152932b 0x229c204835c82a7)) (q (w 0x218c2b388a882ab 0x26660a4800a932f 0xa04188499b828e 0x267e3818750933b) (w 0x13f24d0c71d05ae 0x1e4a4d1c52f1266 0x269e38c89a5901e 0x20843c749a98932)))) (q (q (q (w 0x26ae37f87188f1f 0x26b631b87050fe9 0x26be38e899f05b1 0x1b7c39d87f1104d) (w 0x1cfa4d8c2570e77 0x26d612b89b38e0a 0x26943bf49b78f32 0x26ee29b835c9373)) (q (w 0x221c44184b7111d 0x26fe3c787ac937b 0x1c724e0c81b1031 0x1da41aa47038e06) (w 0x6bc37d872a8e3b 0x1cae1e485028df7 0x1ac24e1c0c90a01 0x128420349c58cee))) (q (q (w 0x95c48987ac938f 0x229c04a800a9227 0x87610e85f69393 0x19624e5c97b0e95) (w 0x162c2f949cd8cee 0x1dee410877a939f 0x10844c549d18f5a 0x275640d879c93a7)) (q (w 0xd724ebc6e1116d 0x276634185cd0836 0x22da4edc6770d59 0x1e0438d49dd8dce) (w 0x22da4f0c3fb13bf 0x16a24f1c8ad0dd2 0x1d324f2c1cd0b8a 0xb5c12b87398e72)))))) (q (q (q (q (q (w 0x279e4d4817e8e9b 0xfea4f4c80f0efd 0xf2427e49eb9372 0x27be2d7859c93db) (w 0x22a445389eb0931 0x27c62c1886e93d7 0x27ce12b894502fd 0xef410b861d0be9)) (q (w 0x27d622684a68beb 0x175e31f839d0bad 0x5fa414c7b71051 0x1c043f749f78e3e) (w 0x14c2fb859093f3 0x8ec12385f693f7 0x27fe1f4862693fb 0x28061ac835b085d))) (q (q (w 0xc4a410c8210fad 0x28161988a038416 0xc0618181b30601 0x1fea181c4310a0d) (w 0x1d663ac8a07901e 0x101c504c3e107a9 0x1f5e49a87d69417 0x76a49ac1f504ed)) (q (w 0xdfc01541db83e2 0x22140e188ce941b 0x28464108816941f 0x1d2a509c44906b9) (w 0x1fda50ac7f91036 0x25ae36387f792d6 0x179250bc80b0d45 0x2a3ebc6350fae)))) (q (q (q (w 0xb4a50cc0fd01f2 0xa3410582590e72 0x286e40986ec8e73 0x28760d780030e42) (w 0x1a8250fc205041a 0x198c4394a218996 0x289640d87f89447 0x1f1a513c20b04b1)) (q (w 0x21d2514c7f91036 0x1bb40014a239446 0xe541c446ed8dde 0x1bbe331864a8713) (w 0x28ae16b89210d45 0x1cda1c4c389080d 0x52c2804a2d9036 0x28c6208835c945f))) (q (q (w 0x1d7a519c0c50015 0xbd451047058e0a 0x28860e1859e8ebf 0x1d3a3aac755102d) (w 0x14c2fd4a358e02 0xf1c2034a3780a2 0x13402785fa9473 0x285e2d78a169477)) (q (w 0x17ca51ec2690c6d 0x19843684a3f8c26 0x290e19386d49483 0x184c3684a458cc2) (w 0x26ee29989ba948f 0x11fc3464a4989fa 0x1ce60e187389497 0x29023fcca2d0ff1))))) (q (q (q (q (w 0x1b52516c6470bfa 0x1402520c5090cc2 0x272c1874a4d829a 0x293e3f887dc9397) (w 0xb2c3684a518eb6 0x28d43e54a538dae 0x28d614683108f97 0xc4a52ac20b0bc9)) (q (w 0x1b4252bc5e514a2 0x206c3ec4a598bfa 0x118252ec74b14b7 0x18ec3114a5f88f2) (w 0x1fec40787da94c3 0x298e32385e10ff7 0xb4a532c705061d 0x120c36b4a678386))) (q (q (w 0x1e1e409878694d3 0x204c3bb4a6b8ed2 0x262629589888eef 0x1b52536c3c70a0d) (w 0x17fc3644a6f8d06 0x140c066899894e3 0x29ce4c4899989fa 0x29d64cb89950052)) (q (w 0x22ac2b288a7078e 0x29ca53bc8a90abe 0xf1c53b84070136 0x15944538997132a) (w 0x29de454855f1156 0x229c4cb8a731329 0x22a42af88ab0aca 0x29e62d686ac94e7)))) (q (q (q (w 0x29ee4818637116e 0x265c539809b080d 0x29ce4548565114e 0x229c2af8a751155) (w 0x29ce53988a90aca 0x22da53ac2f5116d 0x1b4445786831206 0x16b42c088b90b4a)) (q (w 0x18dc2f385fd0bfe 0x1bf43f687d90c6a 0x94c39a87370e0e 0xd74459852b11f2) (w 0x103c20b84150416 0xd2c1a8889310f2 0x26540dc86dd0052 0xe9c53b88b1132e))) (q (q (w 0x157c4558a730776 0x1cde4548565114e 0x16441ae83730b49 0x2c1dd894708a2) (w 0x14ac4c247d98792 0x77c0f987d90a02 0xeec1a7835103b2 0x265c4ca87371336)) (q (w 0x15944538a7314ee 0x1cde454855f1156 0x129c1b884cf06b9 0x2c22b87d98956) (w 0x158c45583c90776 0xf24455490390c6 0x3ec431800b0ac6 0xd3c481494781fe))))))) (q (q (q (q (q (q (w 0xe1a481c737128e 0x26162538947872e 0xd3c4314a738956 0x229c53ec56914ef) (w 0x157453b49039206 0x134c1b884a894ff 0x11d41ff84a89503 0x2a0654087d906ba)) (q (w 0x240e53f89031159 0x29fe254895d0955 0x1cdc48180250052 0x2a0e22a85069207) (w 0x129a542c5ff0c69 0x203c3e445798af2 0x2a1e1be8406901f 0x2a26453840f02a9))) (q (q (w 0x2a22545c52d0a05 0xdc41ae4a8d8892 0x2a46296835c951f 0x13f2549c52b09f9) (w 0x6b42bf4a958a5a 0x2a345498a88952f 0x15742b188ad1156 0x240c53e834f10c6)) (q (w 0xcc442649038e6e 0x2a361a881de94fb 0x133c2518a9986fa 0x1cdc48183f31512) (w 0x2a4c455856310c6 0x1292549c3f31512 0x133c54980250052 0x2a4e1f987371512)))) (q (q (q (w 0x2a6e01280290955 0x129c54ec47d06b9 0x2a861f38a9f92a6 0x218c54d899b0a0d) (w 0x155c2ae8aa39156 0x2a4e39b8a93115a 0x229c2b485611545 0x2722549c7371526)) (q (w 0x101a4e4c8a70136 0xa42544a999532 0x218c4e48a99004a 0x22ac2b08563114e) (w 0x1cdc224844d099e 0x2a2454cca931206 0x23e4038874c9547 0x22dc459883505ea))) (q (q (w 0x36c35984210846 0x7c40f984a90d1e 0x77c0ec83770366 0xd74269835110f2) (w 0x6e44cc852d0a5e 0x218c54c890310fe 0x158445584550ad2 0x1d3639b8a931546)) (q (w 0x198c19386d51171 0x1d5c35083110cc2 0x1d2c38386fd1016 0x224c14682d30e92) (w 0x14b428181150296 0x134c45b835d05ea 0x6e436e84ad09aa 0x218c54c890310fe))))) (q (q (q (q (w 0x22ac22a88b50ad2 0x1cdc5498aa30ac2 0x1d3401280290952 0xa420346fd8e6e) (w 0x156c22b89c9114e 0x155c455855d10c6 0x1cdc54986fd115a 0x101c1f38a8e8e93)) (q (w 0x11244e487491332 0x22ac453886308ae 0x22b42ab855b0aba 0x1bf639b8a930dfa) (w 0x15e4280474987fe 0x2c1e1835c8af3 0xddc2bc84570892 0x266c0c6835103be))) (q (q (w 0x1ab445b41df8052 0x14023a6c6610cc6 0x2a341bb835d0a56 0x77c2508a190786) (w 0x218c45688ab1336 0x229c2b4855b0ac2 0x1bf448187370e92 0xe5c25341df8052)) (q (w 0x115c20289848e93 0x1d5e014804f0016 0xd744c2c3e30a01 0x1d5c1bb84a7099e) (w 0x22ac50c814708ae 0x156c2b08863115a 0x13c453800b0ad2 0x1cdc01481df080a)))) (q (q (q (w 0xeec1ae41df8dfa 0x15a445688a7099e 0x128c07c88630aba 0x1bf439b84570956) (w 0x133c252440583be 0x155c4568a89089a 0x286420288ab0ac2 0x129600581df0e6e)) (q (w 0x218c2b184051155 0x22b2202c00b094a 0x12962ae85691512 0x12944318a1912a5) (w 0x101639b840506b2 0x1644546839d0b49 0x129443184a308aa 0x134c0ef890306b2))) (q (q (w 0xf3439b855b115a 0x101437e85611156 0x22ac2ab88ac894b 0x129445383c9081e) (w 0x22aa252c4050dfa 0x1d5e2ab855b131a 0x76213fc1b504fd 0x16442d281f306a2)) (q (w 0x218c54684a30896 0x2a2445584cf0ac6 0x1cdc1f983cb0792 0x1d5c45681df1206) (w 0x128a481c6fd080a 0xf0c1ae8449099e 0x77c39b85611156 0x10143ab88ad094a)))))) (q (q (q (q (q (w 0x240c45344058dfa 0x25742544405880a 0x1bf439b8a9b094b 0x77e202802503be) (w 0x1b5c45c85ff0fad 0x6cc47c86230686 0x105401988b30362 0x77c36e802b081e)) (q (w 0x224c45888790416 0x1bf623f835c880b 0x1cde23f83a306b9 0xac39b8183130d) (w 0x12ac4ca89971336 0xc4c19386d507fe 0x13ec27c87010eb6 0x17941e983d50fba))) (q (q (w 0xe9c0ef85fd07ca 0x1cde4588053022a 0x2a240c1847f0afd 0x12ac3688995132e) (w 0xf541f984fb09f2 0x13e602983e107a6 0xf8402983ff07a5 0x13e6449873709f2)) (q (w 0xf0445385611155 0x134c1ae4737877a 0x22a425387d7899e 0x156c2b284fb115a) (w 0x240e02988a707a2 0x22a44aeca811159 0xf1c455855f0aae 0x2572481c7371206)))) (q (q (q (w 0xd4443189970aba 0x2576481805307a6 0x54e1dd835102a5 0x15a44c6c35110c5) (w 0x21e44ae8153114e 0x240c45884f90416 0x266c43141539126 0x22b4255837f0aba)) (q (w 0x17fc4598415132a 0x1d6c38087dd0bca 0x13ec43c820b0626 0xf841e983d512ba) (w 0x21340a988b90662 0x22c40298115074e 0x12aa0a9c8931206 0x25d44cb84f986fe))) (q (q (w 0x229a380c4fb0276 0x4ec38088630ad2 0x1c0648180531412 0xf5c2b4814b10c5) (w 0x2a1ebc053114e 0x52c0a6899709f2 0x218a3eec05309f6 0x1f7445585630696)) (q (w 0x240c380815307ae 0xf5e1ca835c82a7 0x22ba380c4a907c2 0x22c42c887390b56) (w 0x22dc1ae82f50e6e 0x1c0426a84d3093a 0x11542248071116a 0x15e4449887910fe))))) (q (q (q (q (w 0xd2c1a8834f106a 0x22ac454818d0352 0x15842b28863115a 0x54c0ef85690ab6) (w 0x12a41d18a0c8af3 0x115c1df835d0016 0xe8e1dd83c90892 0xefe1ae847d0a01)) (q (w 0xe8c25584a7072e 0x229c1dd815303be 0x136c1ae43a38af2 0x1014228800a8e6f) (w 0xf241d383ff1512 0x6a41e3857b0a02 0x6341a58351034e 0x15e445383bb132a))) (q (q (w 0x54e0a983a3132e 0x2a021d1c39706b9 0x155c45488ad07c2 0x229c0a988ab0abe) (w 0x101620081538af2 0x229c2b28a7f1151 0x26143eb4579880a 0x266c0058457094e)) (q (w 0x54c02785790046 0x156c456856910c6 0x159445485611156 0x12a20a9c405114e) (w 0x17ec45844058fae 0x22bc2c787390af3 0x16a403882f50446 0x7f443c887f0362)))) (q (q (q (w 0x224c1a8834f0066 0x5244cd814b0056 0x15a441a8863031a 0x77c2be8a89083a) (w 0xce1ab88b502a6 0x22da0efc1830a05 0x82c44940338066 0x54c0c485028e73)) (q (w 0xcc544856910c6 0x101425484d508aa 0x17dc45840338892 0xce01984aa880b) (w 0x101c54484511391 0x159427e8451914e 0x54c01988a9132e 0x218c4e484068067))) (q (q (w 0x156c2ae8457114e 0xcc4ca88ad0956 0x1134544403382a6 0x155c45684071392) (w 0x229c0a9855f1152 0x22ac2b188630ac2 0x157c45484ab0066 0xd72019c0331156)) (q (w 0x12ac4a987dd88ee 0x2a22481c03307ce 0x157c455895d8a56 0x240c45489950aca) (w 0xb1c34740338066 0x13f2481c6ad0d6a 0x14ac548497582a6 0x29fe1a7887e941b)))))))) (q (q (q (q (q (q (q (w 0x9ea546c34b1125 0x29ea13dc27d0362 0x15fa13ec8f90dba 0x82c2bc4a7b8306) (w 0x1c1c39a82530402 0x23e443f87ed0386 0xd3c13e889310f2 0x11e42c7834b06a2)) (q (w 0x133c3ec88af0896 0xcc544815306fa 0x105445984170812 0x11d453d427d914e) (w 0x157c455850309fa 0x54c544827d1152 0x25d424e8a7a84fb 0x22a42b088ab0066))) (q (q (w 0x22ac281827d0aca 0x9f60a9827d0ac2 0x2a2420484490fb1 0x158c2b488ab114e) (w 0x9f613e8863132e 0x22ac2af8aa11151 0xf9c1ae84770a56 0x9f6019839504fa)) (q (w 0x140c1f387dd1541 0x218c1bf899b06e2 0x155c45581530aba 0xcc456855b114e) (w 0x271a019c27d132a 0x218c50c8757012a 0x22b42ad88a70aba 0x1d5c0a485070066)))) (q (q (q (w 0x22b42ae88631432 0xfcc54441538066 0x15e64c4815284fb 0x22bc383c5831161) (w 0xcc44b5864a8e6b 0x1d323abc6dd051a 0xd2c4498757073a 0x14242188455116a)) (q (w 0x21342b584e312b6 0x1f5c295835d0a62 0x3fc43f81530a5a 0x15e4453856910c6) (w 0x6c417f45798066 0x25ae1ca84a28eaf 0x14b41ae87d70af2 0x5522bcc1530a56))) (q (q (w 0x9c25184d3099e 0x15a428080c50016 0x54c0198a1910c6 0x15e428041558af2) (w 0x25d402984fc92eb 0x2a220aac57902aa 0x5244bac8630ad2 0x28b651685e0938f)) (q (w 0x218c549c1850afd 0x140c1e488a70ad2 0x127c2bc8153138e 0x15e60aa84490066) (w 0x11242bc8a1912e9 0x54e019815302aa 0x16740aac7cb05ad 0x1f2e33086ac8af3))))) (q (q (q (q (w 0xaec17f49758b5a 0x1ac40fd85d4938f 0x11dc5494a998d5a 0xcc2b188630946) (w 0x22b42b08a89099e 0x2a6e0a988ab0aae 0x1b7431b87c50b39 0x2a8e0fb86b48f8b)) (q (w 0x2a4a552c35110f1 0x16bc45b86ad0906 0x23e40e187c50b5a 0xdf4457835110f2) (w 0x133c4598a9b06be 0x21fc5448417082a 0x229c456886301fe 0x22ac2b085570ac6))) (q (q (w 0x265a0a9c03302a6 0x1f160198153030e 0x257254dca4f0bc9 0x1f1428089950aca) (w 0x54c454855f1156 0x2a9e23a8a928f8b 0x1f1427a89951512 0x22a42af88ab0aca)) (q (w 0x1f160198153132e 0x266427e802708a1 0x15942af87c51156 0x54c4ca89971152) (w 0x15944ca895d0066 0x54c454855f1156 0x54e4d6873e8067 0xd540018a1b0ed1)))) (q (q (q (w 0xa0c1458a1c88a3 0x129c23b857e8e7f 0x2576210835c8f8b 0x6ba4cac3e70afd) (w 0xe6c2bf49839306 0x266619386d6932f 0x4224d6c47f0da1 0x1b9445c4a1b8192)) (q (w 0x2aae1cb83849553 0x153e2a7835b0aa1 0x129a2a8c7b70fe5 0xf0428147f388aa) (w 0x120c32b4aad8a6e 0x2ac62278501155f 0x1b52559c5310a01 0x7ec3584ab58a5e))) (q (q (w 0x1d242554ab78d5a 0x21dc03688308e93 0x3ec080800a90ef 0x2aee48d85709573) (w 0x5ea4c2c9850a0d 0x163a55ec56701ca 0x206c38b4abf8b46 0x1b7c40f86a09583)) (q (w 0x15c2561c663103f 0x27544114ac5924a 0x2b2636f84ed158f 0x2b2e2ab86e50a1e) (w 0x2b361d483af08a1 0x2b3e1ce83950b51 0xc4a568c58b0cad 0x13542534ad392fa)))))) (q (q (q (q (q (w 0x13f402983d295ab 0x26ac0bf4ad78a02 0x91c0db4ad985aa 0x2adc36882c315b7) (w 0x6ac2164add8d62 0x2b7e1ad83590afe 0x2b862f3830d0c99 0x15d2571c5ff0bc1)) (q (w 0x1e72572c499137e 0x10cc228479d9582 0x209c36f4ac1887a 0x1cda3f8c7f1104f) (w 0x106c4ae473789b2 0xeb408c84f092bb 0x1e8c3db894295cf 0x2bae48d857495d3))) (q (q (w 0x1a8a576c11702f5 0x20362d784cb101a 0x13c2577c37d0955 0x25dc2b84af18a1e) (w 0x1edc3ff4af389de 0x1de257ac7a30c8e 0xc1db86f90eca 0x2be630c85f095ef)) (q (w 0x15443da4afb877a 0x1ed614f86588aa3 0x1e5a57ec5b10c5d 0x2bfe16a899f933e) (w 0x15c2580c9ab05a9 0x5ea3c9c793122a 0x26a40bd491595d6 0x169a575c0f51353)))) (q (q (q (w 0x2c160e78b038b8a 0x20a636f88290f2d 0x1c7c4844b078932 0x2c2e41186de9613) (w 0x208a586c50f1589 0x206636f88191036 0x1dc41aa481b8d86 0x208e40b86c48ee3)) (q (w 0x6dc31381d11605 0x2c3e38f817a9607 0x1fba588c6390d59 0x1fc631787ef8fe2) (w 0x2c1a3cbc7b70f2d 0x241114b0781ea 0x1c144154b13854a 0x2c5e36f8315162b))) (q (q (w 0x1d4a58cc3cb0015 0xb5441587538ece 0x3a417a8b1b8dbe 0x128c01384a6963b) (w 0x2c86492856c963f 0xb62591c3310621 0xe1c2514b258ea6 0x12b42514b27963e)) (q (w 0xbf435a4b2986be 0x2cb626a8a989657 0x19ca597c12d162d 0x3d40bd4b31856e) (w 0x2cd61f4835c9667 0xd543dd88130ed1 0x2cde2d785988ed3 0x1ec63d889a5092d))))) (q (q (q (q (w 0x17242d381f10d69 0x2cee16d86589673 0x2cf62e481cf0b4d 0x2cfe33d82990cb1) (w 0xe125a0cadd0da9 0xbfa5a1c3d1000a 0x1db41aa4b4585b6 0x169c01483848edb)) (q (w 0x16aa5a4c5a5168f 0x24c42d54b4b8702 0x170435649318b4a 0x2d3e23c86ac969b) (w 0xc525a8c6770da1 0xf0454a4b53825a 0x2d562c08598952b 0xd525abc12d09e1))) (q (q (w 0x158c36f476f8ede 0x2d6e2c0865696b3 0x195c32f82c10d21 0x24b649686a296bb) (w 0x183a5afc3c11491 0x79c2df460f846a 0x2c9a5b0c5990b3e 0x10cc5664b6389aa)) (q (w 0x29ac1aa4b65887a 0x1e8e3db87a294d7 0x1b7a3dbc14f0a0d 0x3d416a4b15962a) (w 0x2c5658a831096cf 0xf425b4c5330da1 0x2dae2f985f100aa 0x1b423e4c9e90f91)))) (q (q (q (w 0x2db633e89e98a7a 0x143c5ac89230ae5 0x1b7c56384ee9247 0x2d66295892e958f) (w 0xfda5b7c98b0da1 0xd9447d4b7186ca 0x2dd611d822296e7 0xdf42514b77863a)) (q (w 0x2dee037817c96f3 0x278603789e102f9 0x24223afc6e90ebd 0x155c57849098ac6) (w 0x16ee37385ba95e3 0x2b7a5bec6eb0ae9 0x15645724adf8a7e 0x2c362ab8b0c95cb))) (q (q (w 0x2bca48ac55d1229 0x15a44f04af38aae 0x248e2ae892293c3 0x27aa406c6e91019) (w 0x1bdc00149eb8066 0x1be637c80028def 0xa378c6f10005 0x1bd400146f38de6)) (q (w 0x1bd639081ae8007 0x6ba390c723035d 0x1c9c0d747238e4a 0x6be39481ae8e4b) (w 0x1b7a1aac76b06a9 0x1d9c38846df9056 0x1c9e40987ba8e23 0x1c82378c8150de1))))))) (q (q (q (q (q (q (w 0x20541aa4721902a 0x1ca640487bc86ab 0x1c8a379c8090de5 0x20243b647239012) (w 0x1dae3f587be8ecf 0x1c92001c7eb0005 0x1eac3c547258fd6 0x1e2e3d587a88edb)) (q (w 0x1dba37bc7ab0ded 0x1d94384476f8f56 0x1cc63b287308e13 0x298237cc7650df1) (w 0x159c599476587d2 0x1eae02889fa8f53 0x2c1a3ddc6e51619 0x1b9449147bd8ace))) (q (q (w 0x12ec258876e8f7f 0x20261d68b708fd7 0x2c8a409c9d50ef9 0xb744ab48158246) (w 0x117c06786589057 0x16d42db89829247 0x1fbe3f7863493f7 0xff2530c6f70e8d)) (q (w 0x4643d44b079372 0x2abe23b8aae961b 0x2c8e32c84790cbd 0xff4599c9df02f9) (w 0x2dfe123862296e3 0x27a64f48b818daa 0x1be25c1c1830a01 0x13c25c2c0f301da)))) (q (q (q (w 0x146409186c912fe 0x19e45a6497f8662 0xd9c1b08450970f 0x2e2e28c8ae69713) (w 0x117a5adc43116b5 0x1be43e14b8d8192 0x2e460268226971f 0x196a5c9c6f90f19)) (q (w 0x6e42d44b958862 0x6325cbc35f0b5a 0x2ccc1fc4b9981b6 0x46455e4b3380de) (w 0x2e7652d85e09737 0x2a3f7c5ff0fdd 0x10c42804b9f8706 0x13f25d1c1151743))) (q (q (w 0x2e96296845507c2 0x27825d3c4d9170d 0x281c3bf4ba98326 0x2b325d6c6471757) (w 0x1e8c3e64baf8882 0xeb41b2859909da 0x2ece3c083fc9763 0x189a5dac4790da9)) (q (w 0x2ee62fd8bb7847a 0x36c2544bbb8be2 0x2efe0748496977b 0x2b3257fc28d15fd) (w 0x191a5e0c36706c2 0x1f4a5e1c5810cc2 0x28943234bc58ede 0x2f263098b6a978f))))) (q (q (q (q (w 0x1e525e5cb8f0b09 0x160c24a85e1149e 0x2f3621d83ad06ca 0x2f3e2538b1f1465) (w 0x6b25e8c35f1471 0x65c55e4bd382c6 0x2f5e54984a897ab 0x2f6630586091305)) (q (w 0x6da5edc5ff0c5d 0x1dd41b74bdd8586 0x2e04368436f8df2 0x140a5efc6831703) (w 0x2f8e1d38be1822a 0x13f25f2c6830da1 0xf1c5dd4be7874e 0x2fae2e08b4897d3))) (q (q (w 0x1ac25f6c431094d 0xb2c36b4bef8cc2 0x2fce165868c97e3 0x13b23cfca070f3d) (w 0x2fc06c4af595ea 0x12aa5fac17102da 0x2fcc36b4bf78046 0xf8c2f84bf38da2)) (q (w 0x29ae535844497f3 0x1dd2564c3ad1591 0x15241ae4bfb8df2 0x16043264bfd8a8e) (w 0x300621884ec97ff 0x1fa2601c35b09c1 0x11f44d647e98df6 0x9d413981b6935b)))) (q (q (q (w 0x301e4d68bf2980b 0x118a604c5ff0d85 0x302e25484a30192 0x30361bb85c30b49) (w 0x302a607c5810c91 0x1692608c35906ee 0xe7431f4c1386ee 0x305e2c58b5c982b)) (q (w 0x1a8a60cc58b0be1 0x112c32b4b319662 0x2cc434e4c1b8cfa 0x307633f86589663) (w 0x187c56b4c1f8532 0xf6c1fb4c218c26 0xf400786f89847 0x140a612c3fb07ee))) (q (q (w 0x30a60a18c27879a 0x2a615c33f036d 0x1e9c2934c2d827e 0x1f042c24c2f8ece) (w 0x18541e085f09863 0xfdc01e83b89867 0x37437c4c3587f6 0x30e622b800a986f)) (q (w 0x18bc31b83df0c1d 0xd7c2544c3b8b5e 0xf7c1ed85e0987b 0x310637d87d4987f) (w 0x15c2621c3770945 0x3022622c6c70f5e 0xe642d34c098cc6 0xc6c36b4c478b56)))))) (q (q (q (q (q (w 0x1ec63d885709893 0x25063098941148d 0x162c60c83e316d5 0x31361c184a89897) (w 0x5ea601c3571805 0xa0416a497192e2 0x31461cd896a989f 0x314e33f829b0cb1)) (q (w 0x31565b5864f0da5 0x315e28180cd08c1 0xd6c29683c1152a 0x196c08a899c98b3) (w 0xe9c600499d8a02 0x316e0798acc9803 0x18ba62ec3650929 0x133c2bf4c5f8c12))) (q (q (w 0xe546054c6192ba 0x36c5f64c6386b2 0x3196218864a97db 0x2fca633c3a70a05) (w 0xf4c2814c698c3e 0x2b5c2308009019a 0x14e429a835c98d7 0x17ec1f68bb68a73)) (q (w 0x3f46264bb78be2 0x31be07e84a898db 0x1c72492c9250ae5 0x16f2638cc350eee) (w 0x1ebc36445bd978a 0x1ebe29183310ae6 0x1b42639c02903b1 0xe9c5164c758c3e)))) (q (q (q (w 0x28b628085030862 0x31ce2d38c730b49 0x31de1bb84d70951 0x31e617684ad0d61) (w 0x17045a684791205 0x1ad416f8c7298f7 0x13f263ec5a71672 0x3b424d4c7f8862)) (q (w 0x18542f84c81887e 0x135c268835c9907 0x18740288222990b 0x1692643c5f10bf6) (w 0x171c6094c898b8e 0x146c257856c9827 0x16941cb8b489917 0x323e2418902991b))) (q (q (w 0x23f2648c5c1169a 0x240a649c47d07ce 0x2c9a64ac3590b9a 0x315c27e4c978fba) (w 0x2adc4fe8bdc98af 0x27f436b4c998d62 0x43c0bf4c9b8c36 0x4fc280410f8152)) (q (w 0x327e2e08c7c993b 0x328634282fb0d5d 0x2be2397c6f70e5d 0xcdc36a4af98782) (w 0x18646244ca38d0a 0xe744814ca5955a 0x1be43bc4ca786b2 0xfec61a807500f6))))) (q (q (q (q (w 0xbfa654c3651902 0x281c3234cab83e2 0x16b42d24cad904a 0x32c617d86b0995f) (w 0x186c659c3410dad 0x32de2e48b2a996b 0x18fc65cc1f50d69 0x9da65dc6130b9e)) (q (w 0xd040db42778472 0x10dc5d74cbd867e 0x32fe65e86d4975f 0x20a462ec43b18b9) (w 0x32c633d8cb09053 0x31f2660c45b0cbd 0x26ec5a84c7d8b16 0x331612386d49987))) (q (q (w 0x32c16d83230549 0x331e32d83238576 0x38c0bd4cc98d5e 0xfb41f284fc9997) (w 0x333e29b8b50999b 0x2f9e2c08be715c5 0x1372668c96d0fbd 0x3212669c35706b6)) (q (w 0xd7266ac455199a 0x142427e4cd787ce 0x19ec14d865a99b3 0x321466a8cce99b7) (w 0x1b4c19e854c999f 0x1b4a66ac67716a2 0x187c5a84cdd8c42 0x113c4dd8cdf86ba)))) (q (q (q (w 0x248e491865699c3 0x40a671c58b1825 0xd6c62b4ce5800a 0x1692673cbe9176e) (w 0x11d44974ce986fa 0x33b61dd8c5699d7 0x27d2677c3bd06b9 0x8f41114cf181f2)) (q (w 0x33d63418a9899e7 0xd6467a4cf786ba 0x33e6043840699eb 0xeda67dc0870015) (w 0x19d21dbc71d0eee 0x1dde323864d0566 0x24ba67ec68306b9 0x2efa67fc48308f2))) (q (q (w 0x2f7c1ae4bbf8972 0x34061ad8cec97bf 0xd72681c39d0d59 0x339a682c9bb17ca) (w 0x14e42814ce7878e 0x19ac14286489a0f 0xd7430c8bf29a13 0xd641b88c0a9a17)) (q (w 0x33ae23e8cea9a1b 0x1b1a641c3bd1905 0xd543b94d0f8cc6 0x34461ac854c8ee7) (w 0x6fe2db81bf0b35 0x762689c0f502fd 0xf8c54e4d158042 0x345e2d685a8953b))))))))) (q (q (q (q (q (q (q (q (w 0x34664a187a309e1 0x28c268dc6790cad 0x11642534a318816 0x31f62e08c7c9a3b) (w 0x184c1cd89ad06b9 0x348607a89089a3f 0x101a691c2bd0549 0xf8c3ee4d25874e)) (q (w 0xa4e3a282928fbb 0x179a3a2c381080d 0x75c5a54d27841e 0x327622d8c9c9a53) (w 0x34ae0eb83810b51 0x2de2696c47508c5 0x34be1be84a90192 0x2bba698c1ef0b51))) (q (q (w 0x24c2699c0cd018a 0x1ffa69ac5a50742 0x19843254d378f2e 0x31a61ad8c689a73) (w 0x2dfa644c3731911 0x2dfe36a86d107d2 0x125a69dc35b0c45 0x4dc0c64d3d8876)) (q (w 0x350621d84949a7f 0x285a6a1c5af0c6d 0x25e41894a17923e 0x33b62968cec92f3) (w 0x315a6a2c6411929 0x351e39b84d50a5a 0x1ab2685c98b1a15 0x1a143584d498d96)))) (q (q (q (w 0x353623f86ae9a97 0x353e3688c930d59 0x1b4a6a8c0e315b1 0x2f1c3c84d538cfe) (w 0x355e38283129aab 0x1cda6acc75305ad 0x1bdc4034d5b8812 0x1a0c5888d049abb)) (q (w 0x357e4ae841b0842 0x2f626b0c2430da5 0x13ba337c66f0cda 0x162c4984bd98246) (w 0x3596064800a9ac7 0xdfc2544d67804a 0x35ae26587ba9ad3 0x1b226b6c58b0bf5))) (q (q (w 0x11d44a54d6f8662 0x13e41bf84a91ae3 0x49409486f89ae7 0x49c09586f69aeb) (w 0x150c29f835c9aef 0x29be2a38a6e9af3 0x195a6bdc581195d 0x162c6bec47f08ea)) (q (w 0x164466485009aff 0x101a664c5c10b4a 0x11d422f4d81812e 0x36161f485f69b07) (w 0x2bda6c3c2bd0da9 0x190455f4af7807a 0x2a4623e8a90957f 0x362628180cd09f9))))) (q (q (q (q (w 0x279a6c5c33f0da9 0x13644ae49e781ca 0x363e0e685a69b1b 0x31725c6c4751719) (w 0x137a583c365160e 0x2fc0b84d9188fe 0x90c36b40bf82da 0x162c5dc4d93847e)) (q (w 0xe841ae4bb99832 0x162c6bf8c8d1b2b 0x36661d585e49b2f 0x4225adcb5b15c5) (w 0x9140334d9b8012 0x5f26cec16902d6 0x211a6cfc1190ac6 0x26ec2804da18342))) (q (q (w 0x16a40dc82569b47 0x324c02584fe9b4b 0x1ab26d3c3c9080e 0x28a43234c8f991e) (w 0x36ae33086b29b53 0xb5a6d6c2c10551 0x19841768647142a 0x98250ac6ad0d6a)) (q (w 0xd0c0d8823f03ba 0x128c6b384a89b5f 0x36ce00f800a9b63 0x36d60d8826d0bad) (w 0x95a6dbc9b304a9 0xf84215415382a6 0x36ee69684a89b73 0x335a6dec0c70015)))) (q (q (q (w 0x141c2818dbf88ee 0x370e16082a49b83 0x1b126e2c65f0cae 0x115432f4dc78c0e) (w 0x195c160865e9b93 0xa9432f4dcb88aa 0xefa6e5c4551b96 0x7cc0ec43bf930a)) (q (w 0x12a26e6c5a50b56 0x373e1bf84f908ea 0x179a6e8c4191075 0x1a45cc4dd38b02) (w 0x129c3a483be9733 0x37326ebc4571bab 0x33cc2f84dd986ee 0xe842d44cf38bf6))) (q (q (w 0x37761be85aa9bb7 0x37026efc35f0b3d 0xd726f0c407072a 0x6e45674de386ee) (w 0x379e1be8dcc9bcb 0x28726f4c4310c99 0x15320dec1c5037a 0x37ae36a86d307da)) (q (w 0x20ca6f6c5830c8d 0xa343254def84d2 0x37ce2fe85f69be3 0x1dcc1b64df5874e) (w 0x37de1f3842e8ee7 0x94a6fcca250c95 0xa341694dfb9366 0xbd435a88e69bfb)))))) (q (q (q (q (q (w 0x129457748e785da 0x252a252c37d150e 0x12a26ffc475093a 0x375a700c3a10732) (w 0xb0c17f4dd7828e 0x251a701c6b1156e 0x251e25584a70046 0x16aa61ec4ad1879)) (q (w 0xefa702c0210046 0xefe25584a706ee 0x140a703c3770951 0x366a704c13b0a76) (w 0x8046f94d9b800a 0x118423b85029be7 0x11dc23047b78f6e 0x38360e188d69c17))) (q (q (w 0x383e1ae844f1b45 0xd642998bb51b45 0x38462e085a6976b 0x384e141832b061d) (w 0x376a70ac53f04f9 0x19dc3da4e1786e6 0x17cc30d81b68f6b 0x2adc4ab82bb0642)) (q (w 0x32144914e198d62 0xc5c2fd86d509ea 0x19dc32b86590642 0x255c6ca86ae9c37) (w 0x33c70c8e1b1c3b 0x386633b86590cae 0xaf42fc831d0549 0x186436886d307c6)))) (q (q (q (w 0x186c19d86d2863b 0x2adc4ab82bb036e 0x35f470c45f98d62 0x195c067831d0bf2) (w 0x17ea18ec6770cb2 0x33c70e83211266 0x17e66be86590cae 0x38662f983e50bf5)) (q (w 0x17e41f483e10be1 0x1c403f882e8bf3 0x219403688369c37 0x1fc4fb48379c36) (w 0x383670688869c37 0x20d270ec0f5092d 0x387e45688630336 0x21e2545c3c11515))) (q (q (w 0x45c4274a6794ce 0x214a710c89510ca 0x185c2f94e23822e 0x2adc4e386b09c4b) (w 0x2b622fcc6590bf2 0x1bac3174e2781ea 0xe6c1ce86b29c53 0x299653286de9c57)) (q (w 0x38b6453807f10c5 0x844717c6f70e65 0x38c64b687fe8423 0x38ce27b847708c5) (w 0x2a71ac7270b11 0xfa43124e378132 0x24c71b46258c7e 0x38de62383848127))))) (q (q (q (q (w 0x22a271cc58b0b55 0x169a71dc8af06ca 0x11dc22f4e3d8b16 0x29a6534868c9c7f) (w 0x17ca662ccc50da1 0x390e10b8e418c36 0x2032345ca690d15 0x184c31f4a698346)) (q (w 0x1bec3e185869c8b 0x39261d683f69c8f 0xbfa539c45914e5 0x2ecc3d04e4b956e) (w 0x23a25d9c4ed06be 0x3936331866713f6 0x26562bf89950aa5 0x34f2727c6770da5))) (q (q (w 0x160c44447938f26 0x394e0278a829ca3 0x169a72ac3ed0c45 0x19845ca4e578b5a) (w 0xd5c1ac8552972b 0x396e2ff886e9cb3 0x39563698e550da9 0x39762538b1f0205)) (q (w 0x397e20e842306b9 0xfa41ce86390851 0x398e11e81b69cc3 0xf9c4c589bb0a99) (w 0x17da732c48317fa 0x85c7124e678c2e 0x39ae1ad842a9cd3 0x18c2736c1f50c7d)))) (q (q (q (w 0xe542d24e6f8b5e 0xfda2e8c5d11ce3 0x2572739c4951372 0x2fc45234e7586b2) (w 0x399436b4bf18c26 0x170431f4e658da6 0x39e62d084a29cef 0x1b4a73dc05302a1)) (q (w 0x193273ec685066e 0x1a0c55b4e7f940e 0x3a0e34286ac9d03 0x1b42742c6130da5) (w 0xeb42784e878d0a 0x3a2e212835c9d13 0x16623e4c7c90b31 0x1c1c34da99b52))) (q (q (w 0x1fc21c3c4631816 0x17e23f8c6e30bfe 0x178a59dc58b1676 0x143c4344e8d8416) (w 0x3a460cf88469d1f 0x3a4e1d083971221 0x17e274ac5c90b4d 0xd7274bc6590532)) (q (w 0x1b5a74cc6150b86 0x171c1ae4e9b8a12 0xba617484a89d3b 0x15ba554caa91159) (w 0x1b742888b9b1236 0x24ac41346dd8972 0x48c68c492b8b06 0x3a7e21d8bd89a33))))))) (q (q (q (q (q (q (w 0x237a750c39d0bb1 0x2322751c4bf0972 0x28a43264ea58996 0xd6c2164a298b32) (w 0x3a944654ea786b2 0x1fdc36248cb9d46 0x14b41e184fe8fef 0x128c1cc8b269d4b)) (q (w 0x14f431186da9d53 0x109c41b462386b6 0xb946e14eab882a 0x112c2538657018e) (w 0x19326e1cb231afa 0x34de21d8d3d1a6e 0x332a312c5cf0c49 0xe6435a4ccb8322))) (q (q (w 0xd842de4ead8946 0x3abe30c86d68b7b 0x2202758c53112bd 0x3944414eb380fe) (w 0x3ad6344835c9107 0x6d44ff83e90daa 0x1b541f486fc9d6f 0x3ae61cd8c931cca)) (q (w 0x1d92548c4d31521 0x127c5c647658486 0x38ce0668e32971b 0x2d5a5b4c67d16d1) (w 0x1b8c5424b578ac6 0x343e3708d0e950b 0x3872538c6e314e1 0x157c69e4e1d8ace)))) (q (q (q (w 0x399e10b8e669a7b 0x2022573c56115cd 0x15a45bd48098ac2 0x2e2e2b08b8a96f7) (w 0x318a645c5591915 0x158c4a44c638736 0x31762b08c5c9293 0x2e6a640c5671901)) (q (w 0x159c6894b9b8322 0x3aee37585729a27 0x2f6a756c4d71d59 0x15844144bdb8dd6) (w 0x1b760c886dc9053 0x16f2312c1b10c49 0x1b9c48c45bd86ca 0x2b0e3708ac29233))) (q (q (w 0x2cca590c6eb1641 0x159c4f34b338ad2 0x39ce2b28e7293cf 0x351a332c6651c99) (w 0x15945d84d4789b2 0x32a62b48ca89763 0x41e08380070215 0x322a085c6eb15f9)) (q (w 0x1b8c62f4afd8dca 0x2efe2ac8bbe98bf 0x3432645c55f1a81 0x156c1fc4d0d89ae) (w 0x39362ad8eba9a83 0x2c82604c6e71811 0x15845644b218ab6 0x1ebe37287ae9593))))) (q (q (q (q (w 0x2f32583c565160d 0x14dc6524bcd8aca 0x30ee3738c3a994b 0x20e379870d0105) (w 0x1a4659186910cb1 0x542386c01f17ed 0x14025fbc005000e 0x162c5a34ebb8a12)) (q (w 0x160c2cd4b479222 0x3afe1e38de09d7b 0x17b402a823d0451 0x25fe1d6897e9d83) (w 0xf42761c3650b39 0x1541c44ec587c2 0x3b260cf884c9d8f 0x3b2e2d38c470bb1))) (q (q (w 0x3b3647485af11e9 0x17cc2f880550445 0xb2e16586ae9d9f 0x189a768c3311a1d) (w 0x256a769c5f31c32 0x1b5274fc5091d3e 0x38dc2d54ed58686 0xe9c1d684049c6f)) (q (w 0x141e583889daf 0x233469e88c89db3 0xeb427948c991ba 0x3b6e1d685e691bb) (w 0x260a1d2c3a50061 0x10ec32342f985f2 0x18843458cdc9dbb 0x3b7e2a187d699bb)))) (q (q (q (w 0x2a2770c0270209 0x198c447493d927a 0x3b961ce85d49dc7 0x1d12773c5af0d3d) (w 0x115458f4745813a 0x3bae0a285029dd3 0x34f2345c68b0da5 0x34ec3464eed897e)) (q (w 0x1ac2346ce550d16 0x1ad269dc68308fa 0x17ca777c39d0736 0x20ba778ced30486) (w 0x10c475d4ef384d2 0x73e0e78e369d77 0x206637088191a1d 0x205c2778b950d8d))) (q (q (w 0x2e564a1891f0f46 0x28aa77ac36510c9 0x28ae17a84bf01d2 0x192277bc28d05a9) (w 0x1e0c1fe47f78fee 0x70c4da4ef99286 0x3bee17f86b0936b 0x3bf6037871f1291)) (q (w 0x252477fc11710a1 0x1fec3244f0182fa 0x1fee14685831d1a 0x94a781c5c118e5) (w 0x1aba3fcc6490ff2 0x82c52b4f058cee 0x22f41d688cc94af 0x3bfe0968efe9e0f)))))) (q (q (q (q (q (w 0xb4a784c98b0afd 0x160c0e18e8d14ba 0x11b45e24a5d851a 0xe3c0f585bf07ba) (w 0x167c2f3864d0c92 0x82c52e82530b36 0x293c49489910b06 0xb4c3a58a250e9e)) (q (w 0x15ba3a5c1c3051a 0x3a425c8d3d137e 0x15e60e185788e9f 0x26fe43e820b1115) (w 0x249252ec0db094d 0xcc44d8bc58dd2 0x3c3637489269e17 0x3c3e091812d108d))) (q (q (w 0x3c4643080e5112d 0x2b9a441c0e31105 0x25144a44f1393aa 0x1ba42b64f1584aa) (w 0x70c4f94f178996 0x227443080e300da 0x25bc1fc4f199066 0x1b478a4f1b84aa)) (q (w 0x37ee6fd86de9e2b 0x23da6eac4551ba9 0x23da78ec3990742 0x3aa278fc3950736) (w 0x1684063800b0792 0x2abc77488f70cb6 0x3c741ae8a9d0906 0x14044c28dd51506)))) (q (q (q (w 0x1fc48e4a9d88aa 0x15a45b8491d9c9a 0x3ba6371882696e3 0x332a78ec0f505ad) (w 0x36f42534f21822e 0x390610c8e409e47 0x189a792c28b05b1 0xadc0d743f187e2)) (q (w 0x1a144f14f2783ca 0x1fc4f94f299552 0x3cb63cb88c89e57 0x22ca6f8c43b1be1) (w 0x70c4714f2f91f2 0x238e12b894d1116 0x3a32798c1f504f1 0xa7c32d4f338bfe))) (q (q (w 0x3cde06384a69e6b 0x13c279cc36507f5 0x1b40be497992f2 0x82c78a4f3b825a) (w 0x3cf628d876e9e2b 0x1dc279fc22b1da5 0x17ea7a0c51f0a36 0x131c2ba4f43879a)) (q (w 0x3cf628f8f3c9e8b 0x2d2a7a3c7c10b0d 0x540e44b4b83aa 0x219e44188669e93) (w 0x3d2e17982f10df5 0x178a7a6c1c30b35 0xf1c6c44f4f949e 0x130426387729ea3))))) (q (q (q (q (w 0x3d4e09486ec8ee7 0x3a527aac5c10d5d 0x3d5e2c58e95839a 0x3d662ff8f4f1dd1) (w 0x17da6abcd570dbd 0x2c8c22f4f5b877a 0x177c2784f5d8cbe 0x2e9c4ae4f5f8d92)) (q (w 0x33b61ad8cec9ec3 0x9827b1c0f10dd9 0x25b42b94f658402 0x45c29183110eba) (w 0x3d9e372855d0662 0x1574096850f12e1 0x17147224f698dca 0x2b9e3ce8ae69ed7))) (q (q (w 0x2c6a7b6cc151375 0x14445ec4f6f8612 0x3dce23686749ee3 0x15fa632c66118c9) (w 0x291a7bac95d09b2 0x12040b84f778cc2 0x3dee33b86d49ef3 0x37da7bec32d0de9)) (q (w 0x1b9c7734df791fe 0x1c7e38f8b7a9eff 0x2d327c0c5111249 0x16fa7c1c661095a) (w 0x3e162cd859f071e 0xb4a7c3c43114d9 0xb627c4c2f30376 0x3d4a7c5c25902f2)))) (q (q (q (w 0x3e3637a8f53824a 0x3e2c19781c10376 0x26cc58b830f1c26 0x3e3e36f87050ea6) (w 0x15b27b1c0eb1ec5 0x82c5324f91898e 0x3e4e2fe8e7694cb 0x3e5637a87270b09)) (q (w 0x19327cbc6831461 0xc727b9c6491ee6 0x199c3244f998b16 0x3e6e3e081af0b0a) (w 0x1bda7cec9bb0da9 0xa927cfc07900e6 0x19f436a4fa1819e 0x8cc11b86349f47))) (q (q (w 0x3e9e2a286d69f4b 0x37824a2c94504a9 0x3ea62fd8a3b00a2 0x17da7d5c3c719e6) (w 0x3a2a121c2390486 0x82c1874e8b883e 0xee41b183f69f5b 0x1b4a7d7c7790ee2)) (q (w 0x19327d8c2c70586 0x30cc6824fb38b06 0x1fa63f486109f6b 0x179a7dbc6851ca9) (w 0x3ee62c18b0b14b6 0x25223eac7d51f09 0x113c4974fbb80fe 0x33027dec98904fa)))))))) (q (q (q (q (q (q (q (w 0xeb452a4cc18542 0x3efe39b857e94ab 0x3cea7e0c53f12b9 0x2aee372850f1576) (w 0x3cee45c87bb1155 0x234a14bca61052d 0x4d2530c8f50a1e 0xa5a09ac6f30e26)) (q (w 0x2c043d442978172 0x18742fb4b0181ea 0x3f0e1b28a208c3b 0x194e32986550bf1) (w 0x19561ae85d30d69 0x3f16123823f1ced 0x218c43c8e2d13ed 0x3f262e485a89f8f))) (q (q (w 0x1abc23e83a109b9 0x3acc42f43a18d62 0x3f2e03f817e9d67 0x19dc4914fcd81ca) (w 0x3d6e30c8f5a9f9f 0x3f463d1848f09dd 0x26c2677ccef0be1 0x3f4458749b18386)) (q (w 0x125a7e8cac51286 0x2b14587879709ce 0x14244cc4fd39286 0x3f561e685f69333) (w 0x3f5e45380711069 0x143c41c4fd984ae 0x3a3c43a4fdb908a 0x3f7637687e29d1f)))) (q (q (q (w 0x367a7efc9350d69 0x14743b84fe195ce 0x24e46cf451d8a42 0x3f460968fd08a43) (w 0x36e27f1c2811629 0x170435a4fe5982a 0x231c07a88849fcf 0x3fa62868924918f)) (q (w 0x21f27f5c2c1036d 0xa3458a4fed825a 0x3b0e0e18ec29fdf 0x230e46085ff1185) (w 0x19327f8cc9302d1 0x5a27f9c28d0876 0x255a122c345048a 0x3fd632b8659019e))) (q (q (w 0x3fde09781310ded 0x32be1af8caf1c51 0x33ba4b3c9671099 0x1952677c35d0c32) (w 0x10c4282465599ea 0x10d621a84508a0b 0xa7c449820b165d 0x82c5a9429f8502)) (q (w 0x2d4e288884c965f 0x3fe609583b309e5 0x3af27fdc239036d 0x14843d24ffd8386) (w 0x6540cd882c8a43 0x3bce77988709fff 0x4006452894910e9 0x20ba290c5211715))))) (q (q (q (q (w 0x22825c5cfff1b42 0x64c4294da19bde 0x3ffe2c18e8c9bdf 0x3f4a55dc19b1575) (w 0x3a427e9c4b901ca 0x38845874e918332 0x24e4388810e9c43 0x400e17d8d4a821f)) (q (w 0x40160cf81a31059 0x2174462807f1b3d 0x67e0cf8858a00f 0x59c0b6848501b1) (w 0x40266be8922890b 0x27146be85d309b9 0x386c71045d39e0a 0x402e3098ece9c43))) (q (q (w 0x2352806ca3b1db1 0x4b446a5001a002 0xf9c2a5500f914a 0x20e40968832a023) (w 0x404e0bf817b00da 0x216a80ac14309fd 0x405e45188f51ece 0x33a267cc3cb19f1)) (q (w 0xdf425450199d42 0x407611085faa037 0x195a6b0cd611ca9 0x2e3633b89c5171a) (w 0x6ba72ac37d1295 0x16bc51e501f84ca 0x2bb44848850947b 0x40862ff881a90a3)))) (q (q (q (w 0x315a4aac95504a9 0x408e1ad83c1176e 0x228a812c4b9112d 0x5246ea4f0b9e16) (w 0x2c41cf8030a04f 0x7f60fe83a48063 0x3cba124c24907e1 0x159479c439f8496)) (q (w 0xfc62b08e48874b 0x3fe2724c5571ee1 0x15a47954f2f8ac6 0x3ce62ad8f449e57) (w 0x3e42737c6e71cdd 0x1b9c51e4f458dd2 0x27a629e89e8947b 0x389a66ec1b519b9))) (q (q (w 0x155c55d4e278ace 0x15962b28fcc9577 0x245a2b3c56715d5 0x15744b849178dd2) (w 0x15662ac874e8abb 0x3d9a3a7c55b1239 0x15a470d491d832a 0x1e4e2ab879292e3)) (q (w 0x3be2575c0331d3d 0x15a438f4e1b8ac2 0x1c7e3728ac48ad3 0x3e02087c197021d) (w 0x1ba479c45578aae 0x3be62ad8f449d3f 0x27a2744c5611d11 0xe6c65349e98cfa)))))) (q (q (q (q (q (w 0x157e2af8d36994f 0x408a3f7c6e30fdd 0x158477e4d379866 0x156e2ad8fae8ac3) (w 0x39aa14fc563053d 0x8c6dd456386b2 0x3bd44364dbb8e1a 0x3bd6295895c9cd7)) (q (w 0x3bf629f8f790afd 0x2162416c1971059 0x315a79cc8710322 0x6444164f459266) (w 0x16ec4a88e46905b 0x3b4a723c5ff1e66 0x12dc44d4f67848e 0xc1494897912e))) (q (q (w 0x20ec6f7886a8527 0xd7c5de4b8b9716 0x37be3ba836c977b 0x2c9a7b8d01711bd) (w 0x1f5c5934f798896 0x40627c0c455152a 0x3e466748ddd03e6 0xc427d7c45509f9)) (q (w 0x1f127e6c331022e 0x1f1620e8e5f0fae 0x3b42621cc4306b9 0x40e54ed18a32) (w 0x639087430e5a 0x96411982b103c6 0x82c4a68b2f0626 0x1c6c4bd89910e43)))) (q (q (q (w 0x20ba396c12d0e2e 0x1d0e4168847033a 0x21a2416c8971145 0x253244bcf0f1dfe) (w 0x1cb47dd4ff980e2 0x66c5be501780fe 0x408e1938a56a033 0x20d2814c19910c5)) (q (w 0x120c32d502b8346 0xd3c8148f0ca05b 0x50c683502f8996 0x40ce1a59028a063) (w 0x1ec281ac5fd0db1 0x141c28184310a12 0x12dc25388a88f63 0x87c7a15037895a))) (q (q (w 0x40ee225865aa073 0x14025a9cb531155 0x2374453503d8a76 0xeda46ec8b11156) (w 0xafc0b7503f807a 0x41062568a5c857f 0x3eca817d02f116d 0x24ac4584fb38876)) (q (w 0x218a821c8af116a 0x411606d88931612 0x402c51f823b19b9 0x41261a68878a08f) (w 0x402a6dac6171b69 0x3db2825ca3f0476 0xb046c34f6d8d9e 0x413671d88a69b0f))))) (q (q (q (q (w 0x413e45c85231099 0x4146029804b0711 0x22bc4498fff1169 0xb0c1a14fff9162) (w 0x32c066865ea0a7 0x415e20083d0a0ab 0xd7282ccaaf0a95 0x10fc21a505b88ea)) (q (w 0x417614381bc886b 0x370276accc51da9 0xe042c7505f878e 0x141e38a3919e6) (w 0x373c23184f8a0c3 0x1c6dd4dcf800e 0xd5c30c8b6e9b77 0x40ee33e903aa0c7))) (q (q (w 0x1f62832c6791659 0x1f66204827d0896 0x419e15084590cbd 0x1ede004814f0f6d) (w 0x10b21e1c3c309f9 0x34bc0055069994e 0xf0e1e18ad69a5f 0x41ae56b83cd09f9)) (q (w 0x13543eb83e9180d 0x41be72f81aca0db 0x2de2838c44904f9 0x1d6451a50738896) (w 0x41d606d82d48eb3 0x1f5a6dbcdb71001 0xf243db50778776 0x41e600f81028f6f)))) (q (q (q (w 0x9f2433c0e910cd 0x41ee20a840913d2 0x2bba83ec9c70cb5 0xd2443c507f81b6) (w 0xb1c0fc82fea103 0x2eda841c6b50d5a 0x42165578b5d0fba 0x342c3eb84551529)) (q (w 0x113c56b5087899e 0x3e468e508986b6 0x309e0a48c269a3b 0x19626f1cde311ed) (w 0x271e3588ab7138e 0x222c4248a0510f9 0x422e2e08c8c940b 0x17042d381ef0c49))) (q (q (w 0x112c5b146259e06 0x1ad2846c4d5170e 0x2ce42e0868705fe 0x380c7bd508f969a) (w 0x2de459650918cee 0x424e26a84770906 0x101a84ac3511bcd 0xf841e9509787aa)) (q (w 0x426e5069088a133 0x4276593858b1b89 0x28e25d0cba10ddd 0xfa42f8509f8702) (w 0x428e53a887ea143 0x429637386e111e5 0x1b840918ae91d11 0x213445888a71172))))))) (q (q (q (q (q (q (w 0xcc45b88931156 0x17fc371897ea14f 0x22ac45888a71172 0x25fe01988b3109a) (w 0x42a637086e311e1 0x21a44328ac910dd 0xcc09684eea157 0x42be484879d215b)) (q (w 0x35ae45b8d6b1159 0x22dc45684cb1259 0x15ca858c0332146 0x42ce019818f1552) (w 0x218a85ac19910e1 0x25e285bc84d0322 0xeb401981230662 0x3a241858a7092f3))) (q (q (w 0x293c3d188170bca 0x1b8c7748943123e 0x2b1285cc0330bfe 0x1c478d50bb8066) (w 0x42fe5748bd8a17b 0x2e560198fe31729 0x162c1f68aaf0aa5 0x374c6e245539896)) (q (w 0x374e585843114b6 0x26525cac1231729 0x154c59384770af6 0x4306846895c9fc7) (w 0x142472c8305214e 0x3f8e7e08e591fc6 0x429e1ab83590a95 0xcc1828dd31595)))) (q (q (q (w 0x22b41d6820b069e 0xd4443c88ab1162 0x229c7f18aa91a3a 0x427668e909c9ba7) (w 0x4274861c4772021 0x3f8c8538305069e 0x3c5e0198f16a13b 0x374e45c909d1ba5)) (q (w 0x96284ec79d1d11 0x1cee01981c30e76 0x312c2c583ed20b1 0x3f8c3df88aca0b3) (w 0x22b48148dd310c6 0x1efe4558fe31ba6 0x2caa6e9cb872021 0x1efc45c4b2b8b9e))) (q (q (w 0x22c41d690b88f7f 0x14243df88a71166 0x2e5285cc8ab1fc7 0x1efc4594b958662) (w 0x431e5ca884ca18b 0x43263df90a90a12 0x1c7471ace35037d 0x22bc6bc838b0cde)) (q (w 0x18243368c4b10fe 0x142436486c70bfa 0x2c2c4e085db0c82 0x19b60198825101e) (w 0xcc60b8c011771 0x1c7471a86fa8cdf 0x285c34f84710ee2 0x22bc2d78c5f2146))))) (q (q (q (q (w 0x21fc6bc838b0cde 0x1424336832b065e 0x275485c85db0c82 0x247c40587ed1616) (w 0x1efc8548825101e 0x43242a1853f218a 0x218a336c34f0066 0x160459b4c01825a)) (q (w 0x10c42518b5d06be 0x218c33790ad115e 0x432429f85430cda 0x275485c8509218a) (w 0x42a4412880f1616 0x19b645b80330f7e 0x250c4b68f171159 0x19b445b90a90066))) (q (q (w 0x19b645587bf0a12 0x14fc2a18e9d0d59 0x154c6bc90588cdf 0x2d763368fe319c6) (w 0x13ba671cd031659 0x3fc218887f1ede 0x1b1c17684a301b6 0x1984777839512a6)) (q (w 0x2c2c4e089d519c6 0x10c44b54ce38066 0x35e46718863215a 0x27542848b95109a) (w 0x2a62671c0331616 0x2c2c4e086c70cc2 0x19ec2424d038066 0xc9c45690b31532)))) (q (q (q (w 0x152c08a83ef1a06 0x2c9c218847709de 0x2c2c4ea85091a3a 0x429c2a7894312da) (w 0x1efc3368b5d19c6 0x42b443143ef8066 0xfbc59385090862 0x2c2c4ea8ce3214e)) (q (w 0xcc33687bf16ba 0x2f6c1af8d7a87df 0x20844fc83f10bc2 0x17fc40b881d0ef6) (w 0x20aa336c3ad14e2 0x1b8c459481d818e 0xfbe3df83ef1043 0x1efe35685a10cad))) (q (q (w 0x1d3e0cc80e30e9d 0x128a5aece5b10e1 0x11dc2418ce38f7e 0x22e41f788aa9a07) (w 0x23d685288f487df 0x22ac26a89d7218d 0xfbc76f83ef0a12 0xfbe1f7847d2022)) (q (w 0x2b126bdc34d10fd 0x17fc52a4e35a052 0x2b1459090b49cb7 0xeb45714f178066) (w 0xfbe1f788b89edf 0xcc5648bd910ad 0x129c07f8dc49fc7 0x27547f150a59a3a)))))) (q (q (q (q (q (w 0x22ac7f1c0331616 0x163485290b38862 0x42d48598c42a16b 0x15042848305114e) (w 0x42ce1f785450a7a 0x21bc25380db10a1 0x3c3c7f18e890862 0x250c3818b0b13aa)) (q (w 0x214645388ab0066 0x42cc42884230e85 0xfbc2a2898b0a12 0x27764ee88b290a3) (w 0xfbc29e885112ba 0x42ce019891e90a3 0xcc8518b1b10fd 0x42e656488b0a16b))) (q (q (w 0x229c4f185091156 0xd7c47d8852a18b 0x10c474484a30246 0x250c7f189d50f06) (w 0x22c401983ad1616 0x3f8e4f188a71156 0x22f445d8e49109d 0x21442848fe2909f)) (q (w 0x278c28490b89177 0x15242a38c430862 0x22ec42888ab114e 0xcc2b948bb87de) (w 0x10c442890c48ae7 0xc1445d858d214a 0x22f674888ac9177 0x23647838b5710d5)))) (q (q (q (w 0x3714063865e9c93 0x3922783c4a71d23 0x142458589d5124a 0xcc45d885113c6) (w 0x14248148e489fc7 0x3f8c57488bb10a2 0x22ac019885113c6 0x22ee81488ac90a3)) (q (w 0xd441ae834f1bb1 0x162c63683ed1836 0x24044f74ae99896 0x21fc5ec81c30862) (w 0x22bc45b884d1166 0x203c58589d50066 0xd3c0198901904a 0xd441ae88790842))) (q (q (w 0x2ba428485410a7a 0x376645683ef10a2 0x39264f189d313b9 0x129a6ecc3ef1bb2) (w 0x27542778431208a 0xcc78783051616 0xfbc7248dd90a12 0x39263098c149bb3)) (q (w 0xfbc7f1c5451159 0x306c2a64dd99bb2 0x4116625858b07da 0x34426eccdd91155) (w 0x132c45b4d1186ae 0x15ac4f18509158a 0x24926eccdd90066 0x11dc2a650a58066))))) (q (q (q (q (w 0x262c59390c587ce 0x43262108d10a18f 0x312e3098c4b218e 0x262c1ce83951221) (w 0x42fc42950c7a08a 0x2c9c218898b0066 0x240443c50bf8a12 0xcc4a9835101fe)) (q (w 0xd646888e5f0e86 0x142462590c7217e 0x3f8c6ec885107de 0x1514625490187de) (w 0x22aa85fc9e313ba 0xfbc42890bf1202 0x38a430786369203 0x3be459085af0982))) (q (q (w 0x213c42d885910aa 0x1eb43f687a317b2 0xcc2b5891f1286 0x11dc2a683d91156) (w 0x431c6888b270862 0x176c35c85091896 0x15ac1f78851217e 0x9d4815460f9202)) (q (w 0x315419f8341036e 0x184c1ae8c511c92 0x40a2427c5470a92 0x16bc858485595d2) (w 0x15ac45788b71166 0x213c42a90bf069e 0x21446ec89010c1e 0x3764480902907de)))) (q (q (q (w 0x196416e89c68c1f 0x262c2e38e010b1a 0xb7633b86ad138a 0x338a2a6c3e70a99) (w 0x183c16e8677218a 0x306c2a6484f87de 0x183c16e884f0b1a 0x1164415484f87de)) (q (w 0x38042c68ea90cb2 0xc144278bfd0b8e 0x183c33b86ad138a 0x19dc59d482b87de) (w 0x1ab41ce898a909f 0xd0a42ac67710a3 0x37ac3ee82c313fa 0x19dc18288551a22))) (q (q (w 0x22ca42ac477138a 0x22b449288598dd6 0x40ac45649018066 0x59c02f8901123f) (w 0x2c19f82c50272 0x3fc07e818505fe 0x42bc435416788b2 0x21648524901919a)) (q (w 0x59c45d80db1202 0x15145fe85cd1c02 0x213c754843110aa 0x2adc4e285091056) (w 0xfbc30786770d5a 0x12a40128dcc82cf 0x183e2c58377188e 0x184c62a8c5106b9)))))))))) (q (q (q (q (q (q (w 0x2156269898a9057 0x215423e8d1109c1 0x3f8c270c3ef02ce 0x3a4454f490187de) (w 0x2b242f384310b02 0x22c410588a7075a 0x2c2c52d8509060a 0xd4443c834f0066)) (q (w 0x12b42848e3513c6 0xcc2a289e30a92 0x13840b383ef1202 0x13842a48d1f1156) (w 0x67a270c16707de 0xcc56288a71642 0x22cc59088a6833f 0x13840b38509095a))) (q (q (w 0x11f42a644e19202 0x2ff40b384e109aa 0x59c27084d707de 0xfbe4eb88b882cf) (w 0x21344318f131615 0x138601988a71162 0x224c1a583ef0a12 0x2b9c803490182ce)) (q (w 0x231442e88ef10ea 0x296c3308b5a938f 0xeb458590211592 0xf9c3eb8c9693af) (w 0x2ba60b3889295cf 0x22dc4598d43115d 0x154e2a98ae696b7 0x22ac72c854f1202)))) (q (q (q (w 0x275e01989d69203 0x430247ad0a911e9 0x2b9e480854f1cb2 0x42f2625c3491125) (w 0xe7c4588835075a 0x38b42904c558066 0x229c42688b110c6 0x312c43c8a8d138e)) (q (w 0x22ac0c781670a12 0x135468190648a43 0x271c2908994938f 0x240426a8e5915ce) (w 0x153c72c85530a9e 0x20f40e188308a43 0x22bc39d887e8a9f 0x3cdc72e45539c5a))) (q (q (w 0x265623b902c9203 0x5f24e3c34915d1 0x374a573c033213a 0x13045354c4b9926) (w 0x12a42188bb2992f 0x35aa5d9c033094e 0x2382681c5211f82 0x2aa42848d03124a)) (q (w 0x312c01985211f82 0x249645585211f82 0x224c8198fc11159 0x2496290892502ce) (w 0x2ba2625d0b9114d 0x36c5d94d038696 0x22c47168fc7075a 0x229c4568ac5095a))))) (q (q (q (q (w 0x142401988791552 0x24942c68aaf12ba 0x257445d89c71a06 0x340c492858d155e) (w 0x3b7c62149259156 0x312a5d9c53f0a86 0x2ecc21883ef0a12 0x23644eb88da9767)) (q (w 0x275c4594c4b91c2 0x340e1f788b91162 0x229c62590292149 0x2ecc1f785090696) (w 0x59c29089251126 0x193c6098d789767 0x150c26a866f1886 0x2844538466f8a7e))) (q (q (w 0x238446c88db1ede 0x312e0e68fc89423 0x350e1c181d50b55 0x2409e82270649) (w 0x1ad432887571cba 0xd1c2d0834b19c6 0x271c4498cdb0946 0x4f65d981670a42)) (q (w 0x4f21fdc03307f5 0x2ecc33790c31926 0x120c808413d8a42 0x7c42d44651956e) (w 0x196c357849d0eaf 0x40a445c8c450cc2 0x1724193834b062e 0x229c5088033095a)))) (q (q (q (w 0x6dc1938aa90ca2 0x224c09e8339066a 0x2494290866f0b02 0x4f65d9850902ce) (w 0x19bc09e8aaf2021 0x4f645585211766 0x24942848d03114d 0x1b8c4eb43359156)) (q (w 0x228444a889f0a12 0x41d47004651914a 0x1ac4356828105da 0x209433086ff0cb2) (w 0xd1c01988811036 0x163446288c31042 0x1e843c083f88cdf 0xcc85584ed00fe))) (q (q (w 0x10c4480865e8f43 0xd2c45883ad0f42 0x19bc2c6834910f2 0x59c32884d51af2) (w 0x1484492813d066a 0x208445c43358a12 0x19441a383350cdf 0x3c5a19ac92502ce)) (q (w 0x2b242188b27095a 0x19bc456834b1162 0x59c3288509114e 0x249409e8335214e) (w 0x1604679413d9156 0xfb41f1821c82cf 0xcd67e08520843b 0x162c8428edf0c1d)))))) (q (q (q (q (q (w 0x26c4211839e8ca3 0xd2c457887f1c5a 0x1944574803311ea 0x14846bc813d066a) (w 0x2ba41a389c710f2 0x11dc23e8b26866b 0x416485390110ca3 0x218a19ac13d066a)) (q (w 0xce4192474f8e9e 0xf44313823d0282 0x128c3278bb716d6 0x150c1ce83950d5a) (w 0x14fc26a8d7912ba 0x506290813d15d2 0xd2c0a086531201 0x4f419a8ae909aa))) (q (q (w 0xcd61a38ae88283 0x2aa42a941418282 0xfb42fb834b0402 0x87610e887907c6) (w 0xce647281c31119 0x19442a5821d15d1 0x4f40a090a720b2 0x336c55b8efa827b)) (q (w 0x4f20a0c4770906 0x1bc419413d866a 0x1486749860e843b 0x14fe01989a11f95) (w 0x150e1a584e11155 0x183e4268fe11161 0x150a3d0c9d30279 0x2ba43d0850913ba)))) (q (q (q (w 0x1d4c06d8c4e8a87 0x10c436f8a9f0cbe 0x208601985091592 0xd2c28489e309c1) (w 0x1386455854315d2 0x15041a4852106b9 0x4f42c590451836 0x1c40a9454395d2)) (q (w 0x108c4598835073e 0x22cc4c581c30b5e 0x229c4ee88af116e 0x2ba43d0834910f2) (w 0x21fc09e84e10a86 0x1ca639487e482a7 0x1e8668886510a99 0x54e0a984e10a86))) (q (q (w 0x10c456284ad1885 0xcc45388b11592 0x13841a4852089c3 0x29d441044e19156) (w 0x1486453858d1162 0x20ac1a5874f1165 0xcf42a385490a12 0x4f42a288ad114e)) (q (w 0x1384290834910f2 0x2ba42a385490a12 0x22b443f88ab13c6 0x4f40a98bfd0a8a) (w 0x151457488ad2066 0x2b1a0a9c13d02a6 0x184c73244e18066 0xb7626a82dc8a43))))) (q (q (q (q (w 0x6da0a0c47d0281 0x15323a7c33b066e 0x54c16e8ae90282 0x13544284141827a) (w 0x1e8409e81530cee 0x39820a0c1410a86 0x152464286ad0a8a 0x151c2a28cd50cee)) (q (w 0x2ba40a981410a92 0x205209ec335027a 0x30420a0ced10eaa 0x21ca0a9cd791dbe) (w 0xcc0bd42dd9ee2 0x5fe019817e82f7 0x15d219ac0330929 0xcc2b844958066))) (q (q (w 0x5f6019817c8a87 0x13c20c0c0330301 0xcc27744f18066 0x13b601984ec89df) (w 0x15b22a6c0330add 0xcc24c456d8066 0x126e019849a8933 0x13ca24bc033092d)) (q (w 0xcc1fc44f38066 0xfde01983f687f3 0x27da1fec03307f9 0xcc4f9456f8066) (w 0x15d60198ad88ae3 0x2b0a3aac03316f9 0xcc57647a18066 0x2036019880c9043)))) (q (q (q (w 0x2c72415c0331635 0xcc40f48518066 0x1b7e01986de903f 0x2c2a412c0331049) (w 0xcc4a148818066 0x209e01988269187 0x30d2472c03315e9 0xcc61248f58066)) (q (w 0x250e0198b16924b 0x308a4d0c033161d 0xcc3d749c78066 0x275e0198c708f5f) (w 0x3462493c033124d 0xcc5ec49f38066 0x1fc601987f093ef 0x32b2495c0331255))) (w 0xcc48b4a118066 0x29a60198a68922f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(24,53198934889708114599313542),(25,95),(65,23575750664013640577925126),(73,96217938935951),(95,8117414157133615882380),(131,117659959279767),(133,13577312604388663763017),(135,130869688362016222753202190),(154,27202970889757340920266758),(158,1094496220117393614),(160,37783396492986988307562525),(169,73148535495878545707294877),(170,1616823056242884630),(179,8670879544034477555811),(189,1288047087694594070),(190,1288047087694594062),(191,1288047087694561294),(192,1288046537603203086),(207,72543149938068035941924952),(215,222104838832168),(222,31131758528153741401669642),(223,13208413748962376736809),(231,69823804974949733793865862),(237,1035929631336022183),(239,990912328102060191),(254,15637487750),(264,17531121683048928624328710),(270,6862837357200896417807),(289,129206173704365),(290,5111711970866114490478215791067284),(292,138554573168781),(315,797232803033186448),(317,131953275027600),(318,15101231311),(319,1080963428250878096),(329,17531416866987303042629638),(331,34456525915544701768908806),(335,601694174053453080856019460127),(351,66497856869826268782346380),(357,1121523863249158325),(366,5111781306086415294320222111416352),(372,972895730301067431),(380,36573105438660073663922220),(384,16644513974),(385,120410080493651),(398,9335174031210683580598),(401,12416606363),(410,1540279456911474758),(412,8855473083357954695207),(426,216059672625224),(439,30830486416546749686562822),(451,4908912642396202648349303235002568),(452,8486466158039661658246),(463,131951059410991),(464,9187577550176570228920),(465,119311240364231),(466,1504258906229694478),(475,32039633624114613744893962),(479,8523382168583801094294),(481,8634067138824709456011),(491,14228750535),(503,16913465473),(504,1504261105521385542),(507,183623744045126),(508,183623744045070),(509,183623744012302),(510,1504245711217672206),(514,129755929460842),(538,34759827421229969580310534),(552,3099395317538511470598),(578,56826155070416369027793036),(586,1585337444088872992),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(594,1040449725315334286),(624,576511335945879578),(630,1558296054712647754),(631,1558296054712647706),(632,1558296054712582170),(633,1558295504352788506),(636,968389382498336903),(642,990912328102002771),(654,1837521980522823709),(656,1139543212648104124),(658,29017651170518961222123548),(668,121510733349021),(671,195611453197918226425913270294),(673,12987084341976316444704),(678,1585320401323098144),(679,8486322008206566809616),(680,3023201),(681,69520835506141548071215146),(683,576514084724539421),(684,34760196396652087761887264),(685,67797402372312750923445173886997069834),(686,38689205310367193228328982),(687,34760233285634986286137366),(688,38688983890906357032017937),(689,123159598186640),(690,10551929466763308433439),(691,26599578080272879938953242),(692,4722722284834474115089),(694,1585337444088905816),(695,576478346570022926),(696,14508844000472858901004302),(697,1585337444088905760),(698,16926990841650492131688462),(700,31435871654542306642878486),(733,13577348635934796931113),(734,297137346941367964621597106216),(744,1085494518957547689),(745,626472924476808986263375249577),(747,9150670557827942449320),(762,8670987641972487217325),(764,9187577560622870315190),(775,579403089887133719752108924942),(782,1058458625931321514),(785,626471413208890032881357258924),(786,623997044324487282064853745838),(808,8486497687635838484680),(809,9187573052623585460403),(810,626472924366146531820909822121),(818,623991297499098549949783703596),(822,4685546137609459657245335354990652),(823,16913399937),(837,9335169527061367193780),(838,626472622208523650349258932396),(840,9298276039463032750258),(878,4759696870214537043997),(879,3539072),(886,213856219643910),(887,13651153631026661179442),(888,216055242899462),(889,218254266155014),(890,213308745809960),(891,222652312666118),(892,224851335921670),(893,224853617901608),(894,134704738697416),(895,3449143),(896,972895731240755350),(897,3514655),(898,3547451),(899,128650578813027),(900,3350797),(902,118211594018951),(903,3514641),(904,3547409),(906,3383583),(910,213310893555784),(911,4612122919274464084000),(912,3501628076212217737214886696519013108675723278),(913,218256548134952),(914,220455571390504),(915,3187043),(916,2990435),(917,990912328437547147),(918,47688366808428672603897123629693132814),(919,162179173138438),(920,3350823),(922,128658296430691),(923,136904298930380),(924,102261762416683),(925,4722830383870988599310),(927,17833685210871661313736710),(929,86871888756769),(930,1040445326933483655),(932,118211594494102),(933,2434173912501107104681488659439663),(934,1044953869195321459),(935,139100906021032),(937,3547447),(938,1585329197751664672),(939,1044962120432033961),(940,13688002049638943612954),(943,1693419988130209847),(946,15906717873),(947,218258695880776),(948,195168951697480),(949,3285347),(950,3318099),(951,222656742391880),(952,224306009833544),(953,299610809242095478857383075846),(955,921139219441970303187357958226),(957,3383631),(960,3481935),(961,3514703),(963,3187027),(965,3318109),(967,3383639),(969,2596433184796295188168745448374294),(971,3514711),(973,3383643),(974,2842911),(975,3039579),(976,563016481593032760),(977,3514715),(980,10551929453568162258970),(981,1090000867430719627),(983,4612172460517417549853),(984,36391713812676230963383885471431262230),(986,9335174031210079281335),(987,8929210537655454359691),(989,563003285842886688),(990,4722762847470307696671),(991,75264635376620353927921863),(994,1013428124396994705),(996,1508763056686776390),(997,136904768684149),(1002,1010267275345448851108805279782),(1003,123709622509772),(1004,1094498418939256982),(1006,121510196502728),(1012,37480832969660159670714408),(1013,1824024375511933004),(1015,563012083009699888),(1016,68727060914280),(1017,1094495120471548054),(1019,316950433269082905973854011442),(1020,287236849347309189185243791398),(1021,287236849716500806075570118703),(1028,12322906983029065572431),(1030,4464621029226963206176),(1031,3449191),(1033,2842959),(1034,11585118278274758623261),(1036,4612231017210527318076),(1037,4722929496601989464156),(1038,102266997989527),(1039,576527280542253112),(1040,10551803340134145040406),(1041,15200693646216236204092),(1042,3440768),(1043,3473536),(1044,38689869442725882091987023),(1045,576491542320398358),(1046,9150593984536695742522),(1051,927828394320977935),(1063,9335174031210683621561),(1064,576527278595825714),(1066,1139534415615697111),(1068,16107184225),(1075,963870386419064855),(1083,6715398548333900587023),(1085,8264925050529462878257),(1088,3408000),(1089,117659958239255),(1099,981871590654828571),(1117,15033679905),(1118,123155906789409),(1121,3506304),(1123,8043744286519219970071),(1124,846824135148410040490903928854),(1125,136354475982937),(1134,104580717454789894455574554),(1137,747786514375139103323181146126),(1138,35063091961364546388115530),(1139,8560325196869628534839),(1146,100957481266341228218777670),(1147,1094495120471548102),(1148,95667176218673),(1149,1504255607157899334),(1150,14564360396),(1151,113813011112078),(1152,7969961829223347151006),(1153,9298280542513307254996),(1154,11142049619144025038865),(1155,3383655),(1156,10551947470165694996502),(1157,6420237140058287759494),(1158,3449209),(1159,8264979067335235330075),(1160,1094503917638443206),(1161,1589797059895279630),(1162,38689205292352794718846998),(1163,4464634536726706454560),(1164,4464634545523806421080),(1165,2892063),(1166,4612122900030191558685),(1167,15033565217),(1168,3088695),(1169,9003105606939157643476),(1170,15090940898005362073618),(1171,70375254458400),(1172,3481959),(1173,4722884455657577693222),(1174,4722911475605470642232),(1175,1058466873409683663),(1176,9150666051479267770566),(1177,14564360395),(1178,833263249520951440),(1179,14228775057),(1180,3547423),(1181,129758144512043),(1182,13613913316773089886216),(1183,11142297321521979711530),(1184,76473524293741835720483018),(1185,576493191252230170),(1186,1292559484488859662),(1187,8486470663288824971407),(1188,10551947470165694996494),(1189,977397681265098894),(1190,11142315338119512449038),(1191,1094477525801844870),(1192,14020088512500382261301),(1193,14430052502),(1194,232747236229669978938445873166),(1195,837771247731761298),(1196,139104596893867),(1197,121504357154906),(1198,16175079636),(1199,1013430877135569050),(1200,8338468814851498491950),(1201,1139547611231568050),(1202,1139543212648317130),(1203,103912170799132),(1204,1121530463808848073),(1205,118761685926089),(1206,3514721),(1207,2744623),(1208,4722722293080878473238),(1209,986374640459989126),(1210,136903694131305),(1211,2892123),(1212,309517351981630540618521722909),(1213,3416379),(1214,2580767),(1215,76171182126839191989092411),(1216,87421711769734),(1217,3099395317540793450536),(1218,120410617782426),(1219,1139534415280070816),(1220,123709890977999),(1221,139103322218696),(1222,1433630),(1223,1139531116141191322),(1224,3481903),(1225,1396217593001721878),(1226,133605495578802),(1227,123709823721632),(1228,139104059367485),(1229,120407194820742),(1230,777500098112323837167787278395),(1231,2810167),(1232,576478346570055702),(1233,9335065931624279081170),(1234,3449175),(1235,2810143),(1236,232759326963731751916523438102),(1237,2547999),(1238,139104060383445),(1239,1292563332980850710),(1240,38689426680315922522431502),(1241,3547439),(1242,15975344268833882234894),(1243,1544761063621574670),(1244,2810191),(1245,139103053766856),(1246,9150593984536427307062),(1247,8633913996085943459883),(1248,3416445),(1249,990912324880752787),(1250,1139547611231617208),(1251,1504253408134668358),(1252,87420973473870),(1253,1400652473420890154),(1254,1139547611231699122),(1255,1094504467595583658),(1256,2892111),(1257,139104395993309),(1258,3416411),(1259,826975986097646090377973268550),(1260,9335174032310597918945),(1261,1139547611231748312),(1262,16644964481),(1263,2744607),(1264,2914900833214291722257),(1265,16644833409),(1266,1085494517078286505),(1267,3247018808625517027342),(1268,76473524289237686672859340),(1269,7896134253454135836686),(1270,990912328639307915),(1271,13208413754460270542886),(1272,8633787858466026315806),(1273,4722780864068108902429),(1274,972895731307430035),(1275,12765561280206010277917),(1276,3481969),(1277,36573880323514957748928556),(1278,129206173802669),(1279,138554573168812),(1280,131956429463696),(1281,11585037196439035699226),(1282,6369256027706776000641441565368346),(1283,3449203),(1284,128657491845258),(1285,8634058125027579117706),(1286,123709890977992),(1287,8486484158686758821927),(1288,576524531696156754),(1289,986406530055766216),(1290,5050894460773731803735194545209366),(1291,38690090848697360352739384),(1292,118208171532426),(1293,963886330949066886),(1294,1918659564040838266886),(1295,32340684347767820887670790),(1296,13208332681418425950255),(1297,9298275992726473170974),(1298,3416435),(1299,11142315338119445266446),(1300,34760454700612563551961138),(1301,4722911475605000609830),(1302,7505387898412236316570225952514146),(1303,990912328639144095),(1304,16174973135),(1305,85222285721734),(1306,11585073225236054728730),(1307,129207784136843),(1308,1058466322848465038),(1309,129207784038539),(1310,13577348635934461386769),(1311,1139543212648317098),(1312,139100838338653),(1313,139104597278781),(1314,139102985822269),(1315,1139544862318485724),(1316,1139531116342493384),(1317,1117027414004408500),(1318,990912328639144083),(1319,3481963),(1320,2974011),(1321,139104060407989),(1322,109411771653779054783848495),(1323,32644945066126123295170586),(1324,139104597278829),(1325,3416427),(1326,118761685925911),(1327,1103514963975757970),(1328,9298276025712023183453),(1329,35063092006408789468790858),(1330,38689574254271261716135983),(1331,11437765008663691845682),(1332,4464621029226963206161),(1333,34457559077345613054541842),(1334,1058466323049865370),(1335,1139547609218121885),(1336,14020088508102268911676),(1337,73450730012249808406995078),(1338,16643465271),(1339,1499166),(1340,136905573990505),(1341,1013430876934234267),(1342,85770296074299),(1343,1302582),(1344,8302003220902328230038),(1345,1094495120404332698),(1346,1657393389933256752),(1347,1040449725315760270),(1348,15101231182),(1349,1058469622188712090),(1350,1302586),(1351,968390482010407111),(1352,1013431426891849943),(1353,1013430876934234263),(1354,1058469622188753101),(1355,8302025743845180014736),(1356,9187577558973267247304),(1357,1914089222441615402),(1358,1094502817254269082),(1359,995413729243398294),(1360,121510464995478),(1361,1121515066820534441),(1362,1302574),(1363,8302025742199469367447),(1364,16913268865),(1365,977398780709625990),(1366,1139539913039519898),(1367,133605831188693),(1368,1094498968963555482),(1369,1013430326775750810),(1370,1139544861244612796),(1371,136905573990569),(1372,118209782145162),(1373,309514329630174494103362068497),(1374,1288077324331507738),(1375,124807925784691),(1376,27506272503542194532073478),(1380,4722848418613416312911),(1381,563003285842837578),(1382,27506161805062804009533446),(1383,15503794342),(1384,1099011915513651410),(1385,1292566082363932698),(1386,1121520016703504534),(1387,8634067138824709456076),(1389,130304812941480),(1390,9335174031759432679613),(1391,8855450584058294812829),(1392,7505387856700126030729720984199195),(1393,13356005721448725102666),(1394,38689205292383033905905686),(1395,264946977058585738679398121486),(1397,856721304912327355511609974813),(1399,1040449725517127830),(1400,12765709902292852490266),(1401,316941969902793790644325449754),(1403,32039412254177976394047494),(1404,1139539913509396685),(1405,1139539913509298381),(1406,1585335794821423189),(1407,12654984380961251581974),(1408,26296202859679909463449626),(1409,623993417178057513059625566343),(1410,1085494518957400233),(1411,284757342233196325944452268046),(1412,38689094625413994817773590),(1414,86441553801710807428620317),(1416,1121530463809020120),(1417,56221766037669437796352171),(1418,4722789854223926706202),(1420,1058459725509836934),(1423,118761685926023),(1424,508960090381549647),(1425,133605831123122),(1426,1950088878576943126),(1427,8486475169637500305608),(1428,118211593576519),(1429,1121528812863414441),(1430,75264635363109005894017224),(1431,94904624852840169098043423),(1432,7627107077052457967525339046019156),(1433,2914918847612801204241),(1434,15906537672),(1435,13208413754460270772294),(1436,1121523315976634537),(1437,9187577560622870356153),(1438,1121523315976364201),(1439,1121529913046130869),(1440,1139547611298758872),(1441,65894353303314524758671559),(1442,101716906631336),(1443,73450914556265487358607560),(1444,8560329705974331457736),(1445,1040455772629491847),(1446,1121530463808970968),(1447,1121523865061335251),(1448,1139547611231781084),(1449,119857237205085),(1450,1612413468148555846),(1451,12765561280205473407007),(1452,8670983144970466771151),(1453,13577920662914649292848),(1454,8855491084563197567006),(1455,9335110967620082966728),(1456,891425031574052344718489616454),(1457,75264118786712700272099528),(1458,27506272503543844001349638),(1459,11437373169657520209951),(1460,1139544312226996437),(1461,8707921672962785788108),(1462,1139544312227045589),(1463,1139544861982859464),(1464,23879015370781403396653070),(1465,12322888965331752706122),(1466,851282595832750218),(1467,851278747542053002),(1468,1040450275608510671),(1469,10551893412126692425745),(1471,1139544862251368668),(1472,9335151511563212128460),(1473,990912328638931103),(1474,1842020078430904330),(1475,9187573055923462799573),(1476,26297235985448724523532298),(1477,1008893188419747873),(1478,76473745663672971553079447),(1479,195164521971718),(1480,1053937981860438159),(1481,186368428949510),(1482,73446966471072129072193565),(1483,127000640020519),(1484,720663361888641039),(1485,1288079527045750813),(1486,1878060425422848074),(1487,1040449724778430602),(1488,916142128071627735384957280306),(1489,120960976576539),(1490,1094498419207758029),(1491,9187573055923462873301),(1492,2914900832664401690641),(1493,3039567),(1494,1508769654561849426),(1495,34759974995184208725999622),(1496,2170475350252355925755882562535503),(1498,1139531116543705242),(1499,9298240006267967611082),(1500,76171292834334579537576138),(1501,9298240006267967471818),(1502,118761684787223),(1503,1540284404713799735),(1504,27506272508047443628711954),(1505,1666466567536140370),(1506,544988887534764064),(1507,1878064824006230098),(1508,76473450479738995181469900),(1509,3911169165215450349574),(1510,284758853980834210783664201807),(1511,972895731106144394),(1512,1058466322848006215),(1513,851268850863530128),(1514,1288077324264357905),(1515,8302025743849005564063),(1517,13577366650333239771233),(1518,103916265373864),(1519,76473745650166570851860680),(1520,120960977551387),(1521,120960976511003),(1522,1139547610761887957),(1523,896337203100432245440337813611),(1524,76171182131347190535807180),(1525,75264524642109967228846280),(1526,118761684885527),(1527,136903694680181),(1528,1139543212648267957),(1529,9335169527061367455956),(1530,66498742345067554189582476),(1531,837756402579759239),(1532,1062978719844114637),(1533,179771359182854),(1534,139103053611165),(1535,1666456664415027250),(1536,86867525984283),(1537,136354476007629),(1538,132503232192657),(1539,9335169527061367455961),(1540,114852565094406983399596124),(1541,8929206035155875692742),(1542,1085494518957662409),(1543,1666456664482406450),(1544,8929264583050610270409),(1545,1121523315976626377),(1546,132506990485680),(1547,76171477315286115515269330),(1548,1094504467595583690),(1549,1139544311555875029),(1550,1139544311555596466),(1551,1139544311555612853),(1552,76473450488742895968469198),(1555,1058466873409265803),(1556,1058466873409249419),(1557,1139514621117661341),(1558,986374640459923590),(1559,37480131907821365445066780),(1560,222108463186019),(1561,1085496717980950733),(1563,1841989291568349190),(1564,986406530055225478),(1565,7464233779847732975262145941504072),(1566,118207567044679),(1567,1630361895557636173),(1568,198465338834984),(1570,2596457949339663019897467078934560),(1571,127008761258150),(1572,1139540462862295195),(1573,1121523314097250473),(1574,1040450275608019079),(1576,14430126281),(1577,1139544311555645621),(1578,72544182901672625974927402),(1579,8929215044004330766538),(1580,8929282601297611768013),(1581,1845914700889494800027447644577810),(1582,103367400792108542938767439),(1583,1657393389933232205),(1584,1085491220020125856),(1585,133055538454729),(1586,1666466566462398514),(1587,120960977158219),(1588,9335169527061703000269),(1589,599233709292125307270466224332),(1590,1040450275608092807),(1591,972895730300870791),(1593,8560329705972183711912),(1594,1139544862318362829),(1595,1121523315238314134),(1596,136905572950073),(1597,76171514204273961841918163),(1598,75264598474127207284015278),(1599,120960977551443),(1600,12618090908207934595091),(1601,1085496717980852429),(1602,136903762043084),(1603,71032730754029767500349595),(1604,1121523315976560841),(1605,12618090910408166268998),(1606,8560329705974532849870),(1607,9298280542513307295960),(1608,76171514204273961841959128),(1609,1810649),(1610,9298280542513911234761),(1611,2454453841690544221455374980022290),(1612,9187577556223548539069),(1613,1139539913106604205),(1614,1094495670428213395),(1615,9187564043226314375342),(1616,1139547610493149365),(1617,1139547609687875765),(1618,1139539913039519931),(1619,138555177189577),(1620,56831271429371022594851252093531553823),(1621,101717040857255),(1623,111229698818183583327068231),(1624,1121529912375042229),(1625,1139540462862180509),(1626,1139539913106366621),(1627,1121523315305275561),(1628,1121523865061040297),(1629,9335174030111171870889),(1630,139100905865373),(1631,1139544860908650653),(1632,1094498968963309715),(1633,9335174031210750632136),(1634,139104597278893),(1635,1099011913835552923),(1636,5050924178894851949597395089244358),(1637,10551960978765486727194),(1638,130306826453197),(1639,9335174031209609765079),(1640,2974049),(1641,123159866687693),(1643,14832795848),(1644,120410617757789),(1645,1121529911972421813),(1646,9335169527061702738093),(1647,76473745663681218024734920),(1648,76473745663681217957617864),(1650,819742003734659211),(1651,623994928667413969166757707983),(1652,1044962122311327951),(1653,1058466323519676623),(1654,8929237562002467578061),(1655,9335110971468507898056),(1656,972895731307503763),(1657,8670987639222433071242),(1658,9335174029561080512725),(1659,76473745650164371560169672),(1660,1058459725174284427),(1661,932325396946477190),(1662,1139547611365736648),(1663,1103511116020621519),(1664,8929215044004330725581),(1666,9335174027361318961352),(1667,986399382491603098),(1668,13651153627726985224245),(1669,76473708765686172778922184),(1670,9187568539678377894089),(1671,14020088512500852293692),(1673,10551929453568162258958),(1674,819750800968704143),(1675,127006881923177),(1677,1121529913046376658),(1678,1094493471136538771),(1679,1139543212648243404),(1680,86441553801713007995387935),(1681,851282596369686674),(1682,113812742193227),(1683,13355924648406880313355),(1684,1040455772629557383),(1685,1044962121035997319),(1686,1089990971155439762),(1687,8523368657784717525126),(1688,1044962120431968425),(1689,1040449725315375251),(1690,9150666051479267909830),(1691,76171255918323485374070989),(1692,1666466560019677234),(1693,1139547609755197624),(1694,12618090910408166268950),(1695,5903674262249538740366),(1696,1504255607157899278),(1697,1040455773166362759),(1698,9298280541962477576307),(1699,9187568543526937108682),(1700,9335174027911947329752),(1701,1139547609419415733),(1702,1121523865128444088),(1703,1139547611298889960),(1704,28411823044005510519185422),(1705,1139544312226742453),(1706,1544798451580813394),(1707,4722789854223926640666),(1708,1950089428668301334),(1709,136904298930383),(1710,205060126621702),(1711,9335174030110500806872),(1712,9335151511563211866289),(1713,74962367014719950362837190),(1714,116008611299462),(1715,116009685147786),(1716,972895730904776839),(1718,1094503917571096746),(1719,114852675792881974466011165),(1720,977397131509285006),(1721,968387729405624455),(1722,1842004685268148230),(1723,1824007878944710662),(1724,123709890822301),(1725,1433654),(1726,133605831155925),(1727,1094503917571219669),(1728,932356186829086859),(1729,981904030141407378),(1730,129206375235754),(1731,139102986346675),(1732,120960977551507),(1733,1139544860908757149),(1734,136905372737753),(1735,1044962122311000233),(1736,1117027412326662344),(1737,139102986313901),(1738,128107668996300),(1739,73450914551754191149842636),(1740,13355929156954645700650),(1741,117659959222411),(1742,544755278406032920444406988938),(1743,10551947455322220896270),(1744,8855274904080005603375),(1745,1139531116342476954),(1746,91282459710595072717611022),(1747,8080651300866537078923),(1748,35063091988392191936053318),(1749,1121523865061097589),(1750,1103514961828012178),(1751,38219138714800128892264596842663231622),(1752,972895730300936330),(1753,83022926962826),(1754,9150670557278186627245),(1755,1670861853187981326),(1756,1008919579853389968),(1757,8929206034601757237383),(1758,98416425255046),(1759,14832787656),(1760,120410080870554),(1761,1094498968695120058),(1762,8966135548799832473746),(1763,114852675792886373519163437),(1764,1094498968963571890),(1765,73450582456316567458594962),(1766,8523413684433464967302),(1767,8929206034605582499975),(1768,1085490669390921744),(1770,1094495120403939478),(1771,986406526565662867),(1773,1040450824424702118),(1774,1040455773166624934),(1775,1612398074918617126),(1776,986402131404865678),(1777,73450766923757856256327884),(1778,15503794215),(1779,69823804979453883109982342),(1780,1666447868322136114),(1782,13651113095330943262802),(1783,15052930516600733884422),(1784,111829918476942290041921591),(1785,129206173147179),(1786,129204025663563),(1787,72543814313632103021019278),(1788,1878064824006098994),(1789,4722789847626051567654),(1790,11437499272096421175334),(1791,977399330801049742),(1792,128107534688406),(1793,1121530462130905270),(1794,127008760782983),(1795,1040450275608436886),(1796,1139531115805270173),(1797,1089992620221554834),(1798,8486511180284925698087),(1799,9335146996416699236506),(1800,1121528813870399654),(1801,11585118260682304167978),(1802,123709890879645),(1803,1040450824827379878),(1804,129207784546474),(1805,4722776353871411855374),(1806,12617969311018801094687),(1807,123155906691105),(1808,34231393810884068181906870472183898134),(1809,8264843959344266731547),(1810,1085496717980573866),(1811,26296202859679909463449614),(1812,1657386792527921249),(1813,136905573867704),(1814,113260301246479),(1815,164378196393990),(1816,3039585),(1817,133055739748507),(1819,8523413693231168536710),(1820,1094503917571063974),(1821,126458199138375),(1822,1094503917638443174),(1823,995415378779332754),(1824,1139539913509134509),(1825,1139539913509036205),(1826,1139543212648366256),(1827,4237642543515028428393852329292736487647207468),(1828,1139543212648112304),(1829,9187577545776107536564),(1830,12987016787981905813536),(1831,1139547611231781052),(1832,8486321992267675230262),(1833,8966104026349072146571),(1834,8523373161384681005198),(1835,127008760971369),(1837,896306371543924372040243961903),(1838,7969961829223346978962),(1839,15101231249),(1841,130304208887976),(1842,139104060244156),(1843,1085496716369977517),(1844,1085496717980590253),(1845,8486430102296889712670),(1846,1085497268139139241),(1847,13577348635934797389872),(1848,127558852821193),(1849,3247018815225741262918),(1850,16175079625),(1851,1121528814205984944),(1852,8597223194671640666322),(1853,7490215850328657715346),(1854,1139547610761617589),(1855,1896078671618916402),(1856,1139547609419653289),(1857,1139547610493419701),(1858,1139544862318485692),(1859,1139547610761887925),(1860,12765628834750780792858),(1861,16174973073),(1862,13355929156955920621615),(1863,9298140884736309698590),(1865,1094503917571219657),(1866,1121523315976298665),(1867,9187577560622870315189),(1868,8892398125847945208020),(1869,139104060145757),(1870,1121524415823773900),(1871,12987052816778052313120),(1872,136355549880488),(1873,136354474958935),(1874,8302021236950171861131),(1875,131955691208848),(1876,8597218685024632193230),(1877,1085491215857999887),(1878,1121514518809747640),(1879,1139539913106628796),(1880,1013430323420307610),(1881,7600878300365559554063),(1882,1139545409590984885),(1883,8855504629451973951669),(1884,16980320444),(1885,120406858768467),(1886,13208386729564038815782),(1887,1058466322848104590),(1888,130305752514731),(1889,108202698242195238399959087),(1890,119860593516682),(1891,69521130766643865874161798),(1892,10469777441),(1893,9150666051479267508390),(1894,9298276032309361516649),(1895,8707921672960638042284),(1897,9298240006267967209642),(1898,9335151500564874297500),(1899,1062942976655351883),(1900,8671005660219421343883),(1901,13355924648408021327914),(1902,13651113095330339184727),(1904,963879732268687506),(1905,9150404784419448447030),(1906,131957033582760),(1907,113643749955257346237980728),(1908,233104854622302),(1909,990912328102273181),(1910,12618117945200271351830),(1911,16711753912),(1912,9298240006267967250602),(1913,8855148803289835233310),(1914,132506252452059),(1915,11437499272096421175318),(1916,12987052816778924777545),(1918,8301994203254759858316),(1919,981870484633411611),(1920,708167594684214036332414230542),(1921,75264524642109965081100456),(1922,1139547611231748280),(1923,73450582442805770187129014),(1924,1139534415280013472),(1925,9150593969137224466464),(1926,544988887534731296),(1927,711654509138894875),(1928,963872585442344983),(1930,264946673646399610962649014289),(1932,38219077798235187768618725565786349600),(1933,28412671679800195573694478),(1934,11437373169657520111647),(1935,133605361377481),(1936,10551960980966120611869),(1937,7969961829223145488518),(1938,11437247068317056942099),(1939,1819518574713471015),(1940,134705208270977),(1941,23878056036510077672480790),(1942,1062225701984066208323351543830),(1943,12765628834200420605963),(1944,1080965627274182828),(1945,109412398870107956040917039),(1946,1099011913835569335),(1948,1080950782457413665),(1949,1135026959375073312),(1950,1824026575072108616),(1951,9298240006267967193133),(1952,1837537373954220104),(1953,1058470171944239243),(1954,8929215044004532109524),(1955,222109000056931),(1956,10847144907794660253719),(1957,1842038771873669164),(1958,13208337187768711438383),(1959,1914089222441812010),(1960,1058466873409659027),(1961,1751932692720738310),(1962,1121530463808970936),(1963,9187573052624927580329),(1964,4612194984015730294826),(1965,1139539912234213546),(1966,8966135553199758000274),(1967,517286689427102108695301729244003095109658),(1968,1121529914053157089),(1969,1751930493697449994),(1970,792729752825872427),(1971,76171182140359338062487722),(1972,37782510941167465194053654),(1973,9335137998015349260457),(1974,9335137990317962666160),(1975,109412398870107956041179215),(1977,921139219441970303187357696050),(1978,1121528813467697312),(1979,1139543212648267893),(1980,73450730016758360065032392),(1981,1139547611231649980),(1982,14314948153214964662301),(1983,13872496542763753201720),(1984,601709891971112877298493800648),(1985,1121528813869506649),(1986,891425031574052344718489354278),(1987,1058466322848104531),(1988,11437526291494759424041),(1989,6288294709540321106910483858055195),(1990,17833574498879822037737478),(1991,2596457942689168883803926728884255),(1992,9150666051479267893455),(1993,1121528813869989997),(1994,3911169165217732329512),(1995,1139547611366039759),(1996,9335174031210683621558),(1997,8195009592078595304595239553302568),(1998,1139544860841803964),(1999,1823983689688825871),(2000,950361788171845811),(2001,1139544311153205436),(2002,1657395039200321581),(2003,1139540463197847709),(2004,8670987648569691422859),(2005,8670987648569691291822),(2006,11585037196439035723823),(2007,1094495670428688586),(2008,139104060121269),(2009,111829881547431942942285874),(2010,626472924403067052012930293960),(2011,76473745650166568704188588),(2012,38689869460746878073782314),(2013,86441553765684210439553055),(2014,1094503917168582863),(2015,1121520017038999712),(2016,132506252451997),(2017,108202661326189092844003375),(2018,1121528813870096557),(2019,62266099888730169598541846),(2022,11585118260681968443421),(2023,76473745663672971553325268),(2024,2596388618048186549767325564010527),(2025,38689205319406831834234911),(2026,1062978719373934731),(2027,113259361722383),(2028,11142761241211866308646),(2029,9298140877039728304144),(2030,200662080110598),(2031,75264192533135705326846096),(2034,72846488503903778537603216),(2035,1121528813870317752),(2036,4722803383716654194720),(2037,134702188298408),(2038,6863008500583537827867),(2039,38689869402176441069002778),(2040,8006607590252323438732),(2041,111829881506892948957519927),(2042,9003105606937009922230),(2043,1824007880823758854),(2044,91277847339953085911261201),(2045,98967926169768),(2046,108203104088588605979025455),(2047,109416715953224384858914863),(2048,708177872841491411418101317646),(2049,1139547609419407541),(2050,85771571437601),(2052,9003105606939157668054),(2053,76473450479738993033724076),(2054,8671005666816961405067),(2055,9298140900131283918875),(2056,1135030266232520916),(2057,5801308944721869864786460504481814),(2058,8117553796212875042955),(2059,18943669410329915909079727572120764447),(2060,106389641527148872540086289),(2061,1040450275608486038),(2062,1058470170803527819),(2063,14905478146905801613352),(2064,38690238436166247341867100),(2065,57125729955436995786694682),(2066,963872581348958266),(2067,8966104026349407748235),(2068,10603995169),(2069,9664471073),(2071,136351723561054),(2072,986399382491603083),(2074,1139544860908814445),(2075,945838393240854617),(2076,1058470171944280203),(2077,1139544310817661106),(2078,1139531116342124698),(2079,32039633624114613744893967),(2080,118211593576471),(2081,73148646198809850488078374),(2083,626472622208528154501192302766),(2084,1499182),(2085,76473450479738993235148974),(2086,126458200178759),(2087,138548934877277),(2088,8486466158036507517062),(2089,851282596570955932),(2090,133605830647955),(2091,981896882577072266),(2093,119311173255368),(2094,2332732137901572505995236178280458),(2095,1058466322848481434),(2096,599234011486632664189098901639),(2097,1139544861915750605),(2099,1094498968694874259),(2100,76171514204273410408284304),(2101,8117553796213143863435),(2102,9335142496116680630487),(2103,1013426475196727452),(2104,1013430327111737551),(2105,8966158070098450620623),(2107,8302021240799134081227),(2108,819742003734659215),(2109,1139544312092827855),(2110,9003105598140849766568),(2111,1040449725517127703),(2112,1531950),(2113,1121523865061081225),(2115,626472621950201671078523887816),(2116,8966171583096624423118),(2117,75264524642109967430238414),(2118,616567590700005037278085365960),(2119,75264524642109967363121334),(2120,9335174031209676865718),(2121,616566683415326501548989210824),(2122,69823804979453883109859462),(2123,70730204160229230425260170),(2124,128656686538890),(2125,73450877631245545411035336),(2127,8671010166567827783815),(2128,129207784546506),(2129,16644489273),(2130,70375254491168),(2134,12765561280206010277919),(2137,3383424),(2138,1116992771736354838),(2139,10604478497),(2141,576514084792107040),(2148,1085489020862537884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2537134,get4 s2537134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2537134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x332a48cc0331231 0xcc78d4ac38066 0x206e019881a958b 0x3c62563c0331e01) (w 0xcc40c4ad98066 0x2ba60198b149033 0x3c32576c0331e41 0xcc5e24af58066)) (q (w 0x2c3e0198ee89617 0x3d7a58ac0331eb1 0xcc5324b178066 0x1fbe01987ee94cb) (w 0x3ee258dc0331f1d 0xcc38f4b1d8066 0x2df60198dfa8e3f 0x26c25d9c0331fa1))) (q (q (w 0xcc7e349b18066 0x2f660198fe8978b 0x43a611c0331aad 0xcc7e9410f8066) (w 0x30d60198d50984b 0x2552621c0331fdd 0xcc50b49558066 0x313e0199020942f)) (q (w 0x24b2638c0332025 0xcc710492d8066 0x332e019902e995b 0x237266ac0332085) (w 0xcc62248dd8066 0x26a601989a8988b 0x1ec2584c0331611 0xcc80c47b18066)))) (q (q (q (w 0x338e03f90488067 0x26a2681c1c30ae1 0x2c443684d1181ca 0x12626a8c6831a33) (w 0x219c42f4d578f2e 0xb6c4ab48679106 0x374e0bd88629ad7 0x21f26ecc1a71099)) (q (w 0x26dc24c4ad995b2 0x6da4dbc0e90386 0x337a6f5c9230cf6 0xff26fdc67712d2) (w 0xa5a710c3650f92 0x5ec5b3807500f6 0x24e43a9817f1212 0x1224218849b0f32))) (q (q (w 0x21fc17f82ad058a 0x218c0c7836505da 0x5fc484821c858b 0x12f40088acc843b) (w 0x16741d283f7087a 0x203c3c0849b0932 0x87438c871b134a 0x218c07282c5068e)) (q (w 0x16b43588ab708ce 0x63c1b286790d5a 0x2a9210ec4d90afe 0xd3c43f80e90af2) (w 0x1ac417685ad043a 0x22bc1b286ad084e 0x19e445488a7174e 0x13641ac8415211a))))) (q (q (q (q (w 0x140210ec8b512ba 0x874455844f198e 0x257426c86790d62 0x65c41a421d916a) (w 0x11dc83e86b0858b 0xcc47d64ba78cf2 0x22e4458884d1126 0x2abc4078b54998f)) (q (w 0x2d561d383f70efe 0x11dc32d82db174d 0x257433c86b1156e 0x87610e88b50aee) (w 0x2daa16dc9a70935 0x13ba5d3c41b0c72 0x5fa71ac71713aa 0x2f1c38b4e5980de))) (q (q (w 0x21c6428d2e978f 0x36ea697ca87081a 0x98443c4dbb803e 0x2ef65de83fa9cc3) (w 0x54a748c52f18c5 0x13243b841538a62 0xb1c17f44c38986 0x3b466ba84c28993)) (q (w 0x3b7e1d6820b1589 0x2e5e12b8b9707f5 0x35a24fac0fb13e9 0x1fc1fd4d698202) (w 0x3bee28685729dd3 0x1752780c9df07f5 0x45c0be45d59c02 0x25164a2817e9c03)))) (q (q (q (w 0x41600280090209 0x3c3638a87ad0929 0x3c4e23580bb08a1 0x2bba78bc1e504a5) (w 0x1a0c5a64f1988ae 0x3c864e885729e37 0x15b279bc6171ced 0x1ba425b88c312da)) (q (w 0x2b605681708dd3 0x6040b8c9390dbd 0x17c09c81689eb3 0x3dc649c817e9ebf) (w 0xfea7c7c20b1285 0x415a4e8c49513a2 0x35341ae4fb987c2 0x17242d38c8903e2))) (q (q (w 0x1c6437f8f1c9a9b 0x3f263758c249f8f 0xcd2482c2691209 0x52c2814fcb8972) (w 0x3f4e69e88aa9fa3 0x3f86326879f09e5 0x11427f1c6631171 0x1454090811d01ce)) (q (w 0x269427684f31a7a 0x10ec3be877f13aa 0xe944dc8c5c823b 0x14560e985aa8243) (w 0x26e65c68ccf1389 0x6025c6c43b09c1 0x163a62ec0e505b6 0x107c6824b5596aa)))))) (q (q (q (q (q (w 0x45c5804fe9884a 0xa345804fef851a 0x4b408c8966a00f 0x404e21d84f292cf) (w 0x1a1435882c30da9 0x408649c8b9aa033 0x21e23acc7591be1 0x1e74279502d84de)) (q (w 0x2ec62c18bb08f3b 0x3232817cd8d1699 0x3f7430850338b22 0xfbc6c6866e9fbb) (w 0x107441a50439552 0x415e7eb8aa4a08b 0x416655484150cdd 0x21e2832c3e307a1))) (q (q (w 0x24e40be507584ae 0x2c445b5507d8f0a 0x324450684830b1e 0x410c1f7821d0c82) (w 0x2574210841b20b2 0x374a842caa90cde 0x22ac28081150306 0x87424d84310876)) (q (w 0x15fc0c783ef0cde 0x1e1449c8aa92086 0x218a6e9c77f134a 0x3a443f834f01ca) (w 0xfec4548dd3211b 0x374e8429059114e 0xb7c72c8fc710fd 0x16a417680e50372)))) (q (q (q (w 0x22a41f785c11fce 0x410c842857f031e 0x20d40378dd306be 0x229c554866f084e) (w 0x374c1b288af20b2 0x416445388a900de 0x2aa43378427106a 0x16a43438caa9f8f)) (q (w 0x22bc2e08b4d1fce 0x410c1f7835f06ca 0x257482c88a71152 0x374a655caa90cde) (w 0x218c1a78cab20ae 0x19bc21390591f8e 0xa3443f4cab9552 0x10c41a788930c9a))) (q (q (w 0x283456b88631fa2 0xfdc455806f074e 0x1e0c51283f107f6 0x160c2cc87cd0f8e) (w 0x16b42e088af06ca 0x229c45483ef043a 0x20d4210841b20b2 0x22c4554866f084e)) (q (w 0x2d3c56b47c79956 0x416482183ef141a 0x19bc4ae84210836 0x1f363e38cab1552) (w 0x1dfc4d2908d0935 0x1f34455843b07e2 0x2aa41f7866f043a 0x22c482c88a71152))))) (q (q (q (q (w 0x2d2445747cd9956 0x1f1c3e68365169f 0x19042108cab0b22 0x2aa41f7866f043a) (w 0x1f1e82c88a71152 0x2aa420a842720ad 0x6f410847cd8cde 0x8c405c82b306d2)) (q (w 0x16642cd8ae1007e 0x3b6c2f086470c9a 0x296c512880f09e6 0x160c3be877f13aa) (w 0x1f3443141bd875a 0xeb40de83f900de 0x22bc4538427106a 0x16b422488ab0862))) (q (q (w 0x32545b184790d5a 0x257420a821d0c82 0xfbc3e38aa90cde 0x2dac45847cda086) (w 0x112423c8b110f9a 0x190464a858f16c6 0xfbc82187c7043a 0x19bc4ae84150836)) (q (w 0x3c0472c47cd9552 0x6144314b6380de 0x128c06d835f16c6 0x63c3e68c7b094e) (w 0x410c3e3821d0c82 0x229c213883507de 0x616554866f082a 0x6146308c910ca1)))) (q (q (q (w 0x1f1c64a841512ba 0x410c554821d0c82 0x6b20c2c66f07de 0x3c54431421d869e) (w 0x19be20a89e287df 0x387c41a83ef1161 0x1f1e42c88ac87df 0x2aa651887cd84fa)) (q (w 0xb8464ace030da9 0x1a0c849901b0d62 0x6144ee87c719ea 0xb8417f4cab86b2) (w 0x1ac41618477094e 0x32ac3378683156e 0x1d2c43f4dd3830a 0x1d2e45788b1116a))) (q (q (w 0x6dc3108dd30da1 0x1a0c3588ab70586 0x6145548cab0cde 0x61431c86d29ba7) (w 0x19bc3418dd30d5a 0x2aa60c28aa91956 0x39f4369833b036d 0x28c43e34cab830a)) (q (w 0x2aa655484d509a2 0x374e4f1841513b9 0x248c45a4aa99552 0x3c0634186ac9247) (w 0x3c560c2863d1462 0x374c78a825b04f5 0x3f1e54487c69e2b 0x10247e3853d17bd))))))) (q (q (q (q (q (q (w 0xfcc0c287c7081e 0x1eb425c854ca087 0x68421d89f70f36 0x22b441a884d116a) (w 0x8ec6558e4f1126 0x61434181b10c42 0x25c76341a18a12 0x15361128229000a)) (q (w 0x1e6e31f85cf1955 0x89c5c880051d8d 0x1534588879a844f 0x22a42088bfd0342) (w 0x3c6c34188ab1552 0x61478a84151462 0x1b6a0d0cdd32086 0x89a4fbc6210476))) (q (q (w 0x6844fb854d0692 0x410c51886831e36 0x6866e98aa9030a 0x1ae4454843b12b5) (w 0x1ac2113c859030a 0xd3c17f49f797ba 0x32ae55b89f69723 0x1a0c29e89590daa)) (q (w 0x374c1f987c71f8e 0x32ac3694ec7830a 0x28c434189591957 0x61476386131ba6) (w 0x18f435641a18342 0x22b436e884c9d8f 0x1a4c3a5834f10c6 0x401c43f46dd85da)))) (q (q (q (w 0x3c3c431874b916a 0x21e41a8834d1c3e 0x34ec55782ed0dba 0x22a431486d117fa) (w 0x224c2c688ab1552 0x3c6c0c286830f36 0x102c1ae86831d8e 0x10546e98411030a)) (q (w 0x401428885588dbb 0x1566456884d10fe 0xd743418b110db9 0x6146e984110816) (w 0x196c1618b448dbb 0x399423b8d3b1976 0x28fc3098a470b1e 0xd743418f1b0dba))) (q (q (w 0x374c0c284110816 0x4b43a541a18342 0x1d2e79486ac8dbb 0x261a3cdc5cd1a91) (w 0x6843e38185043a 0x374c3418c94843b 0xfcc7e381850a7a 0x87610e81a10f8e)) (q (w 0x6143418e0314dd 0x6dc65a8bde930f 0x2adc358898705f6 0x14f46e98683043a) (w 0x103c2048fc7030a 0x6860d087c707e6 0x27a210ec97d0f51 0x10c421d88b515a2))))) (q (q (q (q (w 0x1b524c3c7c7030a 0x29be0c28c9b17ba 0x61434185331681 0x2d043e68a311683) (w 0x2d06433817e8f9b 0x6866e987cd0341 0x1f364ee84db0f8d 0x39825a2c39b0341)) (q (w 0x18ec2008a5703e2 0xb0c449854d036e 0xe9c55486af0636 0xc9c4d686210bfa) (w 0x33246d181150daa 0x11fc0c289bb08ea 0xeec1ae81a11162 0x218a18dc3c7168a))) (q (q (w 0xc6a200ce1f02fa 0x6840c289ad0c72 0xc6e5a283bb06ba 0x19ba2a6cd7d1169) (w 0x1f1a18dc3ff0636 0xeec18d89dd0e6e 0x356c3e3431b8342 0x118264ac1a113ba)) (q (w 0x29246c4847519c2 0x2d140d08aa91376 0x19bc64a831b030a 0xaf40db431b992a) (w 0x7c47bd865b1f8a 0x17042d285a90b22 0x29447d64b459eaa 0x98443c8e8d14a3)))) (q (q (q (w 0x35ac44980090452 0xa0418b85810b46 0xc9c7e285fd0c76 0x3dec5a8865b0cae) (w 0x32d67aa88b1030a 0x3c0c6fe824b12c1 0x61465182fb1126 0xbb42c986930c52)) (q (w 0x18847e286da85f7 0x1e643a982fb036e 0x35342d38c8b0372 0x100c65a8591116a) (w 0x17047aa8b4506be 0x22ac55488a9095a 0x102c68f8c930636 0x28c423a847f030a))) (q (q (w 0x18844d642fb8342 0x35724b0c1a1030a 0x1ddc0978131002e 0x281c1898d3d1916) (w 0x1f843ed8705134a 0x1ae44498fff0416 0x160c454843b030a 0x1dde45788b1116a)) (q (w 0x18e43f0ca53036d 0x33260c286af0b9e 0x6143bb833d0ab1 0x156619388b51152) (w 0x387c43186dd1125 0x156443c83510692 0x7d417e863f0bfa 0x22a434982c3036e)))))) (q (q (q (q (q (w 0x332435586d505da 0xc6c45584ad12c2 0x119c2058d1f1926 0x105417d8a3108fe) (w 0x19bc0c28aa90342 0x11d417d858d0cae 0x102c5188d1f08fe 0x32540d081850cde)) (q (w 0x166431585e08343 0x4b46ec886285f7 0x105c3e3431b8246 0xd4a0d0c1a10832) (w 0x3cd47254559864a 0x22d433b89c519b6 0x27542778431044e 0x6144548abd0e2e))) (q (q (w 0x89e45589dd0a12 0x3f82315c1a1114d 0x3f72220c4410522 0x1102337c20f040e) (w 0x19dc8044441825e 0x6144558bcd116a 0x22a431589e3095a 0x19dc3658c6a8d57)) (q (w 0x6dc17e89568dbb 0x273432b82bb019e 0x1fe217ec9e3030a 0x3f5a3bbc1c3051a) (w 0xd1c44947f98342 0x2aa618b8e6492c3 0xd3c5bb85f707dd 0x36e412581851cca)))) (q (q (q (w 0x33c6d188ab0342 0xaac15380090196 0x2d441318aa91126 0x614649863b1d0e) (w 0x33e1cd89e30f8e 0x2514100820b0809 0x6dc0f782eb01b6 0x8fc35488631c3e)) (q (w 0x98c73286d1069e 0x614649863b1d0e 0x6841cd8db90f8e 0x33e4b089e3019e) (w 0xfe445789b50f09 0x22c42c883ad0b4e 0x140c18c88ab0bee 0x8fc0db8c4903de))) (q (q (w 0x2d44131862b1cca 0x614649863b1d0e 0x36e44f187c70c7a 0x33c43f81a10736) (w 0x8046db864887df 0x22c480585f70b02 0xd4c70488ab1dbe 0x1b4411f86610686)) (q (w 0xfbc449828d1cca 0x6846dc80cf10fe 0x98c125839b0c56 0x18ec5a888b51d0e) (w 0x324c0c289e30f8e 0x61431d8e87180a 0x33e64987c713c6 0x22bc45a81211155))))) (q (q (q (q (w 0x61473b8b511fd2 0xfbe31587c713c6 0x1aac202d08b115d 0x1df452d85e10b02) (w 0x68445583ad07f2 0x107c68f88b10c56 0x22a41f785fd030a 0x33c4f18e8b09a2)) (q (w 0x2b5c3e384ad1926 0x3a2c20f84751a3e 0x324c3e381a1030a 0x3f44501889287df) (w 0x200449c87050802 0xc9c33085830c8e 0x1b444588431022a 0x30cc27e8dc11cca))) (q (q (w 0x22d421583e91b72 0x1f1c0d0856319be 0x22c2200c9e3030a 0xc9c82583130416) (w 0x224c12587c7030a 0x1b44352863e8d53 0x33c1f7842b07d2 0x1f1c4f181a1030a)) (q (w 0x1012067c39b1926 0x18ac25685fd179a 0x22ac45884d11152 0x324c20f8d1f15ae) (w 0x11fc32b88b50342 0x278c3e38e8b08ea 0x61474589ad030a 0x32d45a243ef8f8e)))) (q (q (q (w 0x347c1f785910b1a 0x3a2c20f847f08ea 0x61406780690ff2 0x33e64987c713c6) (w 0x2d141c280231969 0x11d468f85910b1a 0x107c1f7847f09a2 0x278c0d081851d16)) (q (w 0xfbe3e3839b1926 0x163c2fb825b1ced 0x3a1c0db44058b22 0x278c0c2826d04de) (w 0x1a9463a46ab8f8e 0x10ac1f486ab0c7e 0xe6c067887907de 0x6144f187c71926))) (q (q (w 0x26b44ae40cf8342 0x40ca1f7c0cf030a 0x36724a2c1a10c82 0xa9406583430012) (w 0x1b541a683491b0e 0x109c4a288b50cb6 0x11fc3eb86390c42 0x15f44ae84750902)) (q (w 0xfbc0c286130aee 0x25724a2c0cf0836 0x25142c680cf1afa 0x26d60c283ef0c26) (w 0x26d445a8bcd1151 0x2b5c4558945115e 0x22c44ae87d708ea 0xfbc2fe86130c56)))))))) (q (q (q (q (q (q (q (w 0x15dc25681a1030a 0x22ba1f7c0cf0836 0x17f431c8bcd191a 0x22c431588a90342) (w 0x33c20d81851a3e 0x2b5c4558c07095a 0x133c26c8d1f0b22 0x106c2bb81a1030a)) (q (w 0x33a4a2c0cf116a 0x11d44a249b592ba 0x29444494945936a 0x35f42c083170bc2) (w 0xc9c1d6865b0502 0x2b5c36a85fd1156 0x11fc23a8b6d1162 0x18ac4a2895d1a3e))) (q (q (w 0x15dc20d83ef10f2 0xfbe06781a1030a 0x295a4a2c0e910fd 0xc4a4dac8930636) (w 0x31a2501c2370462 0xd944db4a518a82 0x295e072898c936f 0x1504554c3e916a1)) (q (w 0x1f344ee84d906ba 0x2af60c280cf07de 0x22a45cd8cbf1099 0x13641ae854109aa) (w 0x33c1f787cd13ba 0x3234352898d030a 0x277426a81a11d2a 0x39ca5a2c0cf07de)))) (q (q (q (w 0x22a425681a1209a 0xfbc06789dd09aa 0x1e6449c8b45075a 0x176c2c884ad092e) (w 0x22a455e88b50876 0xfbc06789dd09aa 0x277426a88a914ae 0x13ca52bc3ef019e)) (q (w 0xd844ea811d0266 0xfe473987130efa 0x3f5c105820d0de6 0xf6425681a118aa) (w 0x295c43c83ad0bb6 0x397c07380df0876 0xd7426a88a901ca 0xfbc4ee84d90f9a))) (q (q (w 0x259c36a40df819e 0xd2c64688630d4a 0x150426a81a10d72 0x33c3e684d906ba) (w 0x224c0c283ef13ba 0x164452b88790416 0x275427985db0c82 0x12b406f84970f22)) (q (w 0x277426a88a90876 0x37e1d683ef019e 0x277426c8e5f18a9 0x176c06f80cf07de) (w 0x22d206fca5710f2 0xd742a080df1552 0xfbc3e689dd09b2 0x22d206fc185019e))))) (q (q (q (q (w 0x2c1c43f88930f6a 0x31547eb89b70416 0x12b40d08185073e 0x33c4ee84d51152) (w 0x163452b8879075a 0xfbc06f88af0bb6 0x33c4ee84d91cbe 0x355419a40df87de)) (q (w 0x125c4d3817a81cf 0x33342818431022a 0x3d14455411d87ca 0x13641ae854101be) (w 0x277426a81850f9a 0x150455483ef019e 0x1f344ee84d906ba 0x37e0c280cf07de))) (q (q (w 0x21fc2c0828d0abd 0xd3c6468893128a 0x3f5c09088af0696 0x6841a88e5f10f2) (w 0x1a9445a88a9095a 0x2d4462c88ab0da2 0x13540c285410c32 0x1f344ee84d906ba)) (q (w 0xfbc31580df1162 0x2f548224121819e 0x259c69e87991272 0x22ac090886301ca) (w 0x2d4436b88b518b2 0x18ac06f88b10c32 0x1364454835d0a82 0xfbc4ee87cd09aa)))) (q (q (q (w 0x61435c84ad019e 0x15140d5857e819f 0x34f4810879881bf 0x42dc8268d108243) (w 0x5cc4ee81a10b8e 0x33c3e380df0916 0x213c5c04133830a 0x262c5b78a9907d2)) (q (w 0x27144ed86770266 0x213408c8121116a 0x2774067818501be 0x2d941fc41218f8e) (w 0xd844d28781092e 0x2d8c38c871b06ce 0x2132099c06f02fe 0x63c0c9857f0a8a))) (q (q (w 0x61409088350266 0x48607287c7019e 0x2d94246807b07f5 0x27543c08b57215a) (w 0x89c38b871b1126 0x262c1c590b71736 0x122c27181730a12 0x37c42681190242)) (q (w 0x4ce0c280cf0f8e 0x89e3588ab714dd 0x29ba1b0c8b1074e 0x2adc46e84f3074e) (w 0x33c0d089870d62 0x27740c2868309c6 0x2e6c38b89d519ea 0x464099841d1cbe)))))) (q (q (q (q (q (w 0x33c0c280df109a 0x6b2099c7c713ba 0x15fc099817302b2 0x13ba1ecc7c7019e) (w 0x1d9c09387a70a52 0x1e041fc83a9159a 0x1c6c246836713aa 0x12cc0bf8b630e2e)) (q (w 0x63c1ec80e5097a 0x33c0c286b90afe 0x1bc09087c710b2 0x38d21ecc133106a) (w 0x4645d48d9f091a 0x14242a2884d0326 0x4cc41a806f07b2 0x4863e381850242))) (q (q (w 0x1fc099d04910fd 0x1e9449c817d1586 0x262c09e8c628327 0x138c3e381a1030a) (w 0xd821ecc1211152 0x397c1f883f70d06 0x2ea438d88350f02 0x128c06d835f02f6)) (q (w 0x4844548185094e 0xf642bf818f13ba 0xd8608c87c7019e 0x89e4ee80cf044d) (w 0x614113868320dd 0x1f1c067857f13ba 0x237427983a7044f 0x10c40c984e30342)))) (q (q (q (w 0x5cc0ac811906c2 0x33c1ec857f031e 0x7ec77241938f8e 0x302c4e289db109e) (w 0x27841d6835f1162 0x22a427181851666 0x2b7c0c789dd0242 0x21340d588350342)) (q (w 0x33c1ec857f0326 0x2cd436b43618f8e 0xd844b38f7b18c6 0xf640c9884d15be) (w 0x1ae427181211152 0x277406781a1030a 0x277c1fc41218f8e 0x20d406d806f1cb2))) (q (q (w 0x63c2248e5f0e02 0xe9c28080cf0afe 0x39472c41938a06 0x1bc1fc87851272) (w 0x15fc0c78e5f106a 0x2164090895b074e 0x33c3e381850d72 0x1a0c56e8bb486c3)) (q (w 0x33c0c988a906c2 0x256c28187c713ba 0x48445586b910b2 0x89c5ef4193830a) (w 0x61406f8423083a 0x89e06787c713ba 0x3e641ce83e917bd 0x3a9c23089db16a2))))) (q (q (q (q (w 0x33424d904d044e 0x27740d0843109f6 0xf6645480cf030a 0xd843418e031569) (w 0x5cc4ee83d909fa 0x1c644d288a91156 0x256c2bf818f02f6 0x61435c88590242)) (q (w 0x64c08a87c7019e 0xe9c67183f886c3 0x32c466281b687b3 0x32dc75384610cee) (w 0x10c424d904d044e 0xd841ec84fd1b12 0x1c6438d89a50f02 0x5cc4ee81a102f6))) (q (q (w 0x256c2bf818f1156 0x61435c88590242 0x64c08a87c7019e 0x89e45480e51152) (w 0xd8608089730359 0x224c36a828d1a71 0x33c2bf8eeb02c6 0x61427e84310f8e)) (q (w 0x12a41b0887f035a 0x278438b835f144a 0x22d472f883516f6 0x13f46c48faf0892) (w 0x15fc0c788ab02e6 0x1ae442c812112b6 0x4543e380cf030a 0x2f3a1b0c2270326)))) (q (q (q (w 0x89c1b0805309f6 0x33c09088ab0326 0x64e0d08fd88243 0x218a113c28d05b1) (w 0x1f1c297812114f6 0x26321b0c185019e 0x41344f543d98242 0xd3c2d484b3128a)) (q (w 0x118405986f90ee2 0xe541c58ea71152 0xf84216839d13b6 0x68443c8fd713ba) (w 0x614297857f0352 0x1645eb87c7019e 0x29c0dc802d00b6 0x26cc38881930152))) (q (q (w 0x23e47eb83f90f0a 0xd8428083d910f2 0xe9c1f0842d072a 0x21340c788b30342) (w 0x15fc0d48835034e 0x1f1c06781850a5e 0x15fc0ef812110c6 0x1f1c06781850a5e)) (q (w 0x22c2016c12110c6 0x1d6c2fb878107e2 0xc9c1a183110476 0xa340c28a530dae) (w 0x213445588930246 0x302c1af88b5034e 0xb4631835d07d2 0x218c2bf81a91d4e))))))) (q (q (q (q (q (q (w 0x33c3e381a10242 0x68482b83fa80b3 0x8047eb825480b7 0xd442fb887911f2) (w 0xd2c02c40a98342 0x218c06781852122 0x16643f89dd0242 0x22c41d6858305f5)) (q (w 0x26cc52d880f0152 0x16c3c2877d0efe 0xd7c1cc86ad0d96 0x108c45a8c0b115e) (w 0x262c29e813d1822 0x1f1c06781a1030a 0x22ac09088631166 0x1620efc9dd005a))) (q (q (w 0x48443181df069e 0x20242c18bac80b3 0x25bc02d41df8876 0x25d40de40a98152) (w 0x2a4458880903be 0x33c0d088af209a 0x22cc090886313ba 0x16445488b50876)) (q (w 0x29da054c02d1156 0x1e7c6f841bd8242 0x19841a5889315d6 0x15142e3884d0d5a) (w 0x33c0c286b91316 0x218c3e389dd10b2 0xbee01688ab0242 0x198419381230eb1)))) (q (q (q (w 0xd2c36886d71126 0x15fc0d3884d030a 0x21fc17d87c7019e 0x22ac0908863116a) (w 0x22a405481bd005a 0x1d5c5c840a980b2 0xe5477786ad0d0a 0x6840c2842d0b8e)) (q (w 0xfa4090886313ba 0x165431941bd819e 0x23e40c9864705f7 0x26cc51287ed10f2) (w 0x1e143be877b06a2 0x17f421d866100b6 0x1fb447c86328327 0x16b402d877b06a2))) (q (q (w 0x22bc82681930d5a 0x22d405485fd037a 0x218c4ee80cf0342 0x22a401688ab0242) (w 0x1f22054c8b300b2 0x41347e7805b0b02 0x218c0d08cf5115e 0x276c2d6802d0242)) (q (w 0x16e0c289dd019e 0x262c5ef83e916dd 0x19dc02d884f0b8e 0x61405489c513b6) (w 0x1643e389dd019e 0x6a42118f0880b3 0x484431805900b7 0x1660c280cf0f8e))))) (q (q (q (q (w 0x10ec1fb881309d9 0x7c40ec40a986ca 0x16a41a88eef069e 0x2daa0d4c39d072a) (w 0x1ab4454904d0326 0x22d445588b318c6 0x140d4858f115e 0x276c01683cf07a2)) (q (w 0x1641f0835d073a 0x218c02d81a11d4e 0x277406787c70242 0x3945b1402d830a) (w 0x4861a880a080b3 0x64e210898b1525 0x15140dec1a70afd 0x33c0c9818486c3))) (q (q (w 0x167c17681548733 0x2c9c0e185831d5a 0x22c42c88c9f115e 0xd7c43c86410342) (w 0x33c25380db0946 0x3f9c34282fe82ab 0x314465d8b27169a 0x21fc1cc89e302aa)) (q (w 0xd4445484a701fe 0xb406781a1030a 0x1ab20aac43b0862 0xf665a683999d52) (w 0x2a321f7c4211e11 0x6144f183ef0636 0x2572259c02d019e 0x13660c284bd8d06)))) (q (q (q (w 0x31441ec86cd1cc9 0x13be06781a1030a 0x39dc7e28e8b1269 0x1b5c6288b271fce) (w 0x6841ec868306a2 0x14a627780cf030a 0xf9c2fb800907a1 0x291c4ac834b1ad6)) (q (w 0x163415d81b70c26 0x195c2e785c10cb6 0x22d44e289db0cee 0x157e06781a1030a) (w 0x35a319cb6d12b9 0x122432d80c11b0e 0xd844ae853d0cfa 0x157c4f180cf116a))) (q (q (w 0xb421884e302aa 0x14bc5c140d7830a 0x6144f188ab07de 0x35444ae4155819e) (w 0x173426c86ac8a7b 0x614067853d1316 0xb421880d702aa 0x8fc7458fe489b3)) (q (w 0x294c36b86830686 0x30840d081850da2 0x13f42808a2f0276 0x1ada29ec1850342) (w 0x33c0c28f291f62 0x17340678cb88de7 0x160c3bb4711805a 0x22c464f820b115e)))))) (q (q (q (q (q (w 0x21e445a80cf0b22 0x19245d583f88e27 0x17dc2c083a70e33 0x1fe43308713147e) (w 0x8fc11c88790da6 0xa3438881b704da 0x305443f842504c6 0x276c45a8893069e)) (q (w 0x26ec2e686f3019e 0x13640c288ab0a7a 0xb421880d702aa 0x26ec2e68d490696) (w 0x55426c88ab0a7a 0x33c0c2843101ae 0x33c3cd40d7805a 0x1c4a26cc18513c6))) (q (q (w 0x8fc13686d30cc2 0x21fc1318711036e 0x1364379834f182a 0x14f44dd85cd13b6) (w 0x6144f180cf005a 0x88a26cc14b1126 0x17c42fb8243080a 0x52426c86131c92)) (q (w 0x17344ed85070296 0x33c016853d1376 0x1c620a5c18513c6 0x198414687f90b02) (w 0x1b4c4498879147e 0x8fc1a5826d0472 0x109443f8711036e 0x184c72486f3069e)))) (q (q (q (w 0x26ec2e689db116a 0x278c067802d0a7a 0x10160a583a7030a 0x109413187f91589) (w 0x26ec449820b182a 0x61401689e30a7a 0x1014458814b074e 0x17346a4834b154a)) (q (w 0x33c0c2853d1376 0x298a0a5c9e3005a 0x1ab445786610b06 0x17f41ac8461181a) (w 0x276c2c888b51162 0x241d389e3019e 0x614309861f07a6 0x3c041ae43d38342))) (q (q (w 0x278c067861f07a6 0x414c35b4405830a 0x26ec3418fd10daa 0x38244f180cf06ba) (w 0x33c35644d9830a 0x21e2388c9e30a7b 0xd44457887f0ff6 0x3f446068b2b1126)) (q (w 0x1a1436586dd036e 0x13641ac87110cc2 0x276c45a8591080a 0x17f44f180cf0342) (w 0x184c458861f0c42 0xa345144405830a 0x21fc454889306ca 0x112445a8ca30b06))))) (q (q (q (q (w 0x33840db88af069e 0x173c2e0835d1376 0x22c420285ad0b9a 0xb4310861f0c26) (w 0x52c0c289e301ae 0x2e4020905c880b 0x1aa4187859b0bce 0x1ff43828929149e)) (q (w 0x21e4323820b1002 0xd442c1822b1126 0x22c40db83270676 0x294c36b88b50cc2) (w 0x163c4578c751866 0x170468289bb19c2 0x278c2d685cd0b9e 0x8fc31f422b830a))) (q (q (w 0x61429b84d98dae 0x136626c81848d53 0x1c4a36ec6cd0d59 0x21fc131826d0486) (w 0x1b4c330834f182a 0x341426c84f50dba 0x278c06789db0d52 0x305226cc893030a)) (q (w 0x13640db89bb1972 0x278c0c286f3019e 0xfe43fc88788dbb 0x1e0431f8e8b0d56) (w 0x192c70487fd074e 0x1b5c33086830686 0x21fc14686dd0da2 0x224c26c81b71656)))) (q (q (q (w 0x8ac4ed88b50de6 0xb406b814b080a 0xd2c0c289e3019e 0x8ae1ca8e648297) (w 0x11743568c0b0d9a 0x278c06789db08ee 0x3a2c7ef4405830a 0x1b4436b8683047e)) (q (w 0x18fc3558185019e 0x52c4f1802d080a 0x1a0c1c3845c880b 0x6145a883878da2) (w 0x17340a580cf0342 0x278c01684050b82 0xb420285cd1b7e 0xbf44e2440593c6))) (q (q (w 0xbf64f180cf030a 0x166427983691fed 0x19d440787a3100e 0x178453187db0fbe) (w 0x224c17e88b50b06 0x1a0c23b82ad1946 0x6dc457858d08ce 0x17342e785c106ba)) (q (w 0xb40c286b90b5a 0x22c41d689e30d26 0x160c3e58a6289b3 0x33c4ed88b5075a) (w 0x1172355c18513c6 0x3c6c2d2835d06ee 0x276c2c886ab115e 0x187c30988b109b2))))))))) (q (q (q (q (q (q (q (q (w 0x61420285fd0c42 0x278c06b802d019e 0x327a202c14b1156 0x1176309859106a2) (w 0x9b42c8834f18e5 0x170435a81f5036e 0x117473b8b4d0d0a 0x52c202855f0c82)) (q (w 0xb4067818513c6 0x419400281a889b3 0x13642fb86d71cca 0x7d40db8239047e) (w 0x1a1435a845d1cee 0x6840c28b4d0b82 0x10142af8641019e 0x6a6016814b13c6))) (q (q (w 0x6142f883e11791 0x19840ef445d8342 0x61429486d11152 0x117445888af1156) (w 0x157c32081a90b1e 0xb40a589e3080a 0x198453c8bb083bf 0x142427788e51152)) (q (w 0x22c41d6858303be 0x22ac06b80cf08ba 0x19040d4858f115e 0x52c4f184050abe) (w 0xf6445441df805a 0x1f6c407859906ca 0x298c2f085ad0cc2 0x22c41d685830d56)))) (q (q (q (w 0x22bc0ef85fd0c26 0x22ac202855f0352 0x6840c289e30296 0x52e06b802d019e) (w 0x3c040a5895d0059 0x33c01686390353 0x33c0d441df830a 0x17345b741a9830a)) (q (w 0x52c0ef81a913b2 0xfba0d4c185005a 0x33c01681df8af6 0x2d221ecc14b030a) (w 0x26d2202c1a10916 0xfbc1a888790696 0x614067802d0296 0x22c42fe8327075a))) (q (q (w 0xf6452386d10daa 0xf664558185005a 0x1ffc3d184b309e5 0x22c41d685830c8e) (w 0x6842c9858f1792 0x52c3208a5101ae 0x6a44558185005a 0x12ca26cc3d90cc2)) (q (w 0x1d6454644b38352 0x198473283270966 0x1084455834f10fe 0x6141ec814b005a) (w 0x12cc31c84048967 0x19042c884d9115e 0x12ce016814b0842 0x22a40c9c193094d))))) (q (q (q (q (w 0x6144ae84790966 0xf640a5802d019e 0x251477b8a8c8967 0x20043a981931152) (w 0x11e45e485810c8e 0x21fc851895d0966 0x33c06b81a1069e 0x52c0d4864114a2)) (q (w 0xf643308185005a 0x24a43e88b608327 0xe441d587fd06aa 0x39c53186470d32) (w 0x39e2c183651b52 0x167c2f182511549 0x1e044948a4f074a 0x1a5445b435586ca))) (q (q (w 0x39c1aa8795066a 0x35c31483650b06 0x22ba06bc02d0352 0x17f431c80d7080a) (w 0x1b4445488b10b22 0x119c23c8449148e 0x14bc0aa895d0842 0x6a4320819309c6)) (q (w 0x35e0a58185005a 0x1b5418d83ad2045 0x2574707867d1156 0xfbc0c184210af6) (w 0xd2c44980cf0296 0x35c45a835110f2 0x614016861f0bfa 0xb40c2895d16da)))) (q (q (q (w 0x22c406b88b50296 0x39c309863281cf 0x61401680d7116a 0xeb445540d78296) (w 0x52e81d895c81cf 0x33c01681df13c5 0x39c1fc4155830a 0x1e0456b80e79162)) (q (w 0x1b5c38d84790c26 0xcf40378e590daa 0x257421381ad106a 0x294477b889302aa) (w 0xb54140814b116a 0x278c1f7818f0342 0x428c0c280cf005a 0x35c431887f01c6))) (q (q (w 0x64e21388348297 0x1c0c72c89e3005a 0x218c071814b0ea2 0x278c1f7818f01ae) (w 0x21fc0c280cf005a 0x128c23c8a468297 0xfec1d6835f1162 0x252438d878107f2)) (q (w 0x224c4ae818f10c6 0x33c1f780d7068e 0xb44f1814b02aa 0x58c36b414b830a) (w 0x22ac224903d1842 0x6b441a806f0296 0x6840aa895d084e 0x278c1f780d710c6)))))) (q (q (q (q (q (w 0x52e0c280cf005a 0x4540aad07d07f1 0x58e27e8da3074e 0x11e436a842717a5) (w 0x218c0c7842102c6 0xfbc2bd895d01ae 0xb40c280cf13c6 0x28b42c18b4e8353)) (q (w 0xfe43be8a5b144a 0x18e40d48503074e 0x1b4445a85911162 0x58c23c844f148e) (w 0x63c06b88630342 0xfbc2bd84210296 0xb44ae8185019e 0x3940bf41a993c6))) (q (q (w 0x3b7445a41df831e 0x2f245b686610b02 0xeb44588613148e 0x1c6c512878107f2) (w 0x6a445581df0e2e 0x68420d857b12ba 0x278c1f780d710c6 0x22a40c280cf005a)) (q (w 0x1bc0c9414b8296 0xb44f188630296 0x5e424d414b81ae 0x1dfc4ea89a509e6) (w 0xeb41b288090efa 0x184c7338caa8353 0x2f242d68b5483bf 0x3c6c3418e4503be)))) (q (q (q (w 0x195c05488b483bf 0x77c458858d075a 0x3c6c23b88af06ca 0x6141f38e8b0d06) (w 0x22ac0a580cf0342 0x2a6284802d04e2 0x10ec0efc6571169 0x22c42c681a90862)) (q (w 0x1a0c78d8a47115e 0x21e441a80a91d16 0x218c455807f00de 0x35c01680cf030a) (w 0x354474540a98296 0xb40a580cf030a 0x6a478d86508353 0x1bc41a84251d16))) (q (q (w 0x6840c288631152 0x52c06b802d019e 0x1a0c58840a98152 0x20d47f48e8b0353) (w 0x52c054886300de 0x614067802d01ae 0x9b437981b68153 0x52c016863b04de)) (q (w 0x3d44a988a88637 0x218c0e1853f01b6 0x52c77782ed01ae 0x1661b2805886ab) (w 0x36c2188bc71cb1 0x16445484a90946 0x39dc45888af0b06 0x22d406b88631c92))))) (q (q (q (q (w 0x19841ca818513b6 0x173421288350d5a 0xf66067814b005a 0xb847198dad0ab1) (w 0x33c25484a30192 0x3caa202c1850d9a 0xd5407a88af1bca 0x22ba1aac0d710c6)) (q (w 0x21fc16f85a900b2 0x9dc20288a906aa 0x98c18d81f510f2 0x3bbc35686cb07b2) (w 0x276c2128395106a 0x218c45e835d0b9a 0x14bc29b853b0a66 0x52c06b802d019e))) (q (q (w 0x364c7244059830a 0x37ec6508c6b036e 0x6841ab83590b9a 0x52c5958059030a) (w 0xd7213bc02d019e 0x6dc34186210d52 0x2cac0c28ca10d5a 0xb7e01680cf0296)) (q (w 0x22bc2c78fe90801 0x338416f85c10c72 0xd3443c827702c6 0x164054814b005a) (w 0x58e06b8863030a 0x13f45a6867714bd 0xe941d388af1b12 0x344c38d878107f2)))) (q (q (q (w 0xb4067816310fe 0x1640c280a90296 0x58e24580d710c6 0x5f213bc6131f69) (w 0x107c200431b822a 0x1124670835d0b1e 0xb7c2e08ea9115e 0x33c02c80a90342)) (q (w 0x52c016834d10f2 0x8fc1ec42df830a 0x32840db86210dae 0x33c59582df0b9a) (w 0x1640c2814b005a 0xff216fc1631152 0x12a4281835f074e 0x5fc0be80db022a))) (q (q (w 0x20043fe89390f02 0x331455b81b686ab 0x22c21ecc0cf030a 0x327c457858312ca) (w 0x160414688930692 0x33c0c286470c96 0xf62200c14b005a 0x61436a86b10586)) (q (w 0x32ec38343d9819e 0xcec64f81b7115e 0xb406781850692 0x192a202c5810296) (w 0x3972259c57517da 0x10143238431149a 0xbb4259828d1126 0x218c1aa82df10fe))))))) (q (q (q (q (q (q (w 0x198406780a901ae 0xf6433b88b50d0a 0x61402c81631152 0x37b445844058296) (w 0x22bc2c782770862 0x1ad47f385cd1d52 0x218c1aa802d0342 0x198406780a901ae)) (q (w 0x22a41ec8677116a 0x52c0c2805902c6 0x10c41e9840084ef 0x1b5c30f8c2106ba) (w 0x22d413b86a7080a 0xf6433086830cee 0x22a416f887f06aa 0xb406781a102c6))) (q (q (w 0x61402c80a90296 0x32ca02cc0d710c6 0x22ec02c41638c42 0x33c0c28d5f01ae) (w 0x2d0202cc14b005a 0x218c0678b2b0152 0x9de0a5802d01ae 0xb7e38d87810749)) (q (w 0x164213bc0a904ee 0x173c4ed8b391976 0x22a413b88ae86ab 0x33c016814b06aa) (w 0x277c1fe4277830a 0x22c407183ad02fe 0x302c1af88ab10fe 0x9dc65d8ab70d06)))) (q (q (q (w 0x218c59580590152 0xb42e789db01ae 0x9de0c2814b019e 0xfbc13b80d71175) (w 0x33c0c28277031e 0xfbc0c24277805a 0xf4e0c7802d019e 0x22ea1ecc163036d)) (q (w 0x2e721e9c0d707a6 0x22d42fe87170b06 0x3dec36d83ad1292 0x328c19f88b11126) (w 0x22bc0db8f2917e2 0xb40c285c102c6 0xf4c13b80a90296 0x16445580d710c6))) (q (q (w 0xf64067874a8803 0x52c01681850802 0x30fc33743d984ee 0xda422085e10bce) (w 0x2b9c5b8858314b6 0x2b1c09688b50e2e 0x163444983ad05fa 0x3ca45f88ca31162)) (q (w 0x18a40c286b9036a 0x35c43183d30152 0x22bc1ec80591156 0xbf60a5802d0b82) (w 0x38844548387164d 0x117445883ad0b06 0x18845a888b50b1e 0x170445782fd036e))))) (q (q (q (q (w 0x6840c285ad0b9a 0x2a40a5802d019e 0x68602c88ab04ee 0xbf645581191099) (w 0xe1e21d8c0b1151 0x22ac5b8835f09e6 0x33c0d089db116a 0x1c5c4ea81850296)) (q (w 0x1641ec82fd02fa 0x35c43183d30152 0xeb464d88b087b3 0x1ab434183d9074e) (w 0x22ac0a580cf030a 0x30d21ecc1a100b2 0x21fc44982ed051a 0x3ca46508ca30d6e))) (q (q (w 0x276c45a83d9036e 0x52c06781850342 0x218c1e982770152 0x14f40a541a181ae) (w 0x1b4c1d38c9887b3 0x22c44ea861309e2 0xbf40be8ae70e2e 0x6141ec85cd17fa)) (q (w 0x2a40a5802d019e 0x22ac06b886307a6 0xbf60d0850900b2 0xbf40d0868319ad) (w 0x23921ecc1850296 0x90c2c083a7070e 0x33c722845d072a 0x198428480591156)))) (q (q (q (w 0x6dc0d086cb0d06 0x19dc45a82770d0a 0xf642e6818505fa 0x302a1c3c02d0296) (w 0x239421d88a90456 0xd2464f88af0b06 0x1b2c3418661019e 0x164401688b50d9a)) (q (w 0x52c0c282fd0cee 0x2b9c0968893075a 0x14241e983871162 0x35c43180a90342) (w 0x108402cc0591156 0xd040d640a9805a 0x109c2bf818501ae 0x35e0678059005a))) (q (q (w 0x52c06b84bd0db5 0x614016862100b2 0x1640c280a91316 0x35e5f2895c8153) (w 0x35c31c8e83036d 0x1e744a440d793a6 0x2a406b41a1825a 0xb40a5805904ee)) (q (w 0xb63158185019e 0x21f202cc06d02f9 0x2a6471889d1362 0x1eb2067c43b0935) (w 0x429445640d7a166 0x105470f814b805a 0x6a451841858832 0x34620d4c4111cca)))))) (q (q (q (q (q (w 0x9de284822b9f2e 0x39b435b4185830a 0x1b3c36689f70b9e 0x22b480290a485fb) (w 0x105401682fd0682 0x9dc11581a90832 0x8ae80288ac8353 0x2daa13bc4b9124d)) (q (w 0x1b5a17ec5f107c2 0x188451f83e70476 0x6a60d488a6870f 0xf4e3248a071049) (w 0x2d221ecc5090ae5 0x27e441344019ce2 0x12fc0728496880b 0x117628c8b948883))) (q (q (w 0xff2259c7970935 0x124e3c181810926 0x60225ecdf91101 0xfd424d44d980fe) (w 0x2b0a1fac4f30302 0x2a6c41344ef8232 0x14f628785428a53 0xb2a055c0ab1fe1)) (q (w 0x168435642cb8586 0x6cc0da82788a7f 0x1ab426486b484f3 0x156652788268993) (w 0x17fc37190b31045 0x15ee08a8ab08abf 0x3eda2e7c64509e5 0x11f426e462b836a)))) (q (q (q (w 0x18ce3c188c288fb 0x117a294c3ad0a51 0x33623b84f7019a 0x22ba328c3ad09e5) (w 0x37cc1894695966e 0x287234cc3311ade 0xc4c01d800f040e 0x230c38189a102fa)) (q (w 0x1dc2353c88112f6 0x2022354c4af096a 0x148c85246ab8c66 0x355c46146b78dca) (w 0x198c40d46cd86ca 0x1b7626990868d9f 0x1bce27e8e7b0a01 0x179a383c02d1101))) (q (q (w 0x231c43445598ab2 0x22b2388cc8b0932 0x2c9436f47138332 0x6c431085d68e33) (w 0x1d2e14689428baf 0x230a3abc97d1f99 0x2bfc24c47598dc6 0x347c0d4475b81d2)) (q (w 0x10be1cd842e8eef 0x111a3bdc02d16f9 0x1df624c849b08d2 0x1dfe36b823b0be5) (w 0x17ea3c2c1711291 0x5f23c8c3cb043e 0x33fc523479b82e2 0x1e7e2088a311376))))) (q (q (q (q (w 0x270a3d2c3c71f51 0x38c58447a7818a 0x1f1e56f84288f6b 0x14823e4c3c711fd) (w 0x13c7dc47cb9c92 0x15e62d785788f9b 0x1ad2056c0af0159 0x2be35786830746)) (q (w 0x15c21d1c07f07f9 0xb6c68947d180da 0x160c1e947db81ea 0x21b40cc88d687a7) (w 0x42ec75d84968fbf 0x3efa3fcc825134a 0x1fee6bc841d0356 0x22a2067c365019d))) (q (q (w 0xf846c247fd9fa6 0x200601688c28fff 0x1ac4409c47908c5 0x3a3c435481b9a5a) (w 0x213e19e90b69047 0x377454383cb0b21 0x238e4d0886a90b3 0x18600280610061)) (q (w 0x20ec43d8e1f0fa1 0x38b430748e582e6 0x2eca307c8a710c6 0x1cb40be49498a1e) (w 0xbfc7aa472d825a 0x259e1d38ae292cb 0x11fc1cd895d09b9 0x18ba4b7cf551fce)))) (q (q (q (w 0x3a424c4973871e 0x41424bec4b912eb 0xf842034987800a 0x269e4d28824931b) (w 0x236c43d857110d5 0x1d5e3ab88208ae3 0x20d243dc4310669 0x3ecc45549b5882e)) (q (w 0x22c445788a9116a 0x22bc1e988b4936f 0x34021e9c02d1162 0x75462349c38a6e) (w 0xdfc1dd840693b3 0x1a0c7ce49dd813a 0x12dc2a149df86b2 0xd642248da28a87))) (q (q (w 0x11fc8368f4493c3 0x113c32d49e38afe 0x40f445e49eb8cfa 0x28a65f183fc93ef) (w 0x27a2516c6770cad 0x14dc63449e986b6 0x29360d28f5e945f 0x14f2528c6eb0ae5)) (q (w 0x27b41e1453d8dca 0x27b64f6906a8787 0x1824bcc51912f1 0x2be469b40618362) (w 0x1b963728c4494af 0x3092531c359126d 0x1b8c6274a6f8332 0x1c46245871094ef)))))))) (q (q (q (q (q (q (w 0x42d23e3c3590f8d 0xb40cf4a79805a 0x4761f6811c833f 0x285a546c6931995) (w 0xb466a46e78dce 0x274637589d0942f 0x249a367c6e10d9d 0x135436e46e18dd6)) (q (w 0x1bae20a8ba68dbb 0x1f1a549c1991f91 0xb45e247c786b6 0x15de2bb906c9537) (w 0xa7a2a9c02d0aa5 0x143c336429f805a 0x1c8609687208cdb 0x393a554c5c90b19))) (q (q (w 0xfe21f6c6d507da 0x51c5cf4abd98ce 0x11548138dd50956 0x31b41c18d349587) (w 0x1472a8db0958b 0x379c6ee8e0506fa 0x2b7647f8b34958f 0x371a573c64f0945)) (q (w 0xe9c1fb4aeb865e 0x1c8c3a0826a95ff 0x11d468f8ad684d7 0xf3a391c95d0836) (w 0x13c6e043cf87c2 0x208c85247418096 0x207640e865a9047 0x1efa583c4b90929)))) (q (q (q (w 0x189c5b547bf8cf2 0x2cae30a82fc964b 0x5aa599c0e31109 0xbd440f4245848a) (w 0x194609686509683 0x233444387b51135 0xa8c32f4b4590d6 0xabc14b4b4988b2)) (q (w 0x22aa14bc2d905ae 0x1c0c43188931212 0x2b6c5a84b4f9186 0x2cac5e44adb9ef6) (w 0x22dc40688b296ab 0x29a2406c8ad115e 0x21cc438882f05ea 0x29a6435886d10be))) (q (q (w 0x2d8e7bd824716a1 0x21aa5b2cf0d02f9 0x158444948239046 0xb445588a7106a) (w 0x25525bbc8630ac3 0x35a5c1c5f70402 0xd9419a40d7805a 0x19f418b86d4866b)) (q (w 0x2e46251839506ba 0x2e562818e0b0a0d 0x2e6e2f88e630bf5 0x131426682f705f1) (w 0x40c217bc6090c16 0xd3c70f42f98792 0x13365ba85f6898b 0x1ad2305c431092d))))) (q (q (q (q (w 0x27f47274b758e6e 0x2ce45cd49fd8c36 0x19ec74b4b9d8b16 0x129c5198500973f) (w 0x3ebc22a8b1f079a 0xfdc1ed89d69467 0x2e9e5cf8b9a93af 0x19fc6c3905b0cb5)) (q (w 0x5147584ba9836e 0x14961ef8524828b 0x1f1a5d5c4230ff5 0x10743eb8e5f084e) (w 0x37c4cb86fc975b 0x105c5d646fd8a8a 0x2ec64e08706975b 0x5025d9cc931921))) (q (q (w 0x44424d4141851a 0x3a825dac43b1916 0x2f160d8839d19fa 0x22cc4578ee7116d) (w 0x2f1e01690b31016 0xff25adc02d16b5 0xfe25e6c8270f02 0x3c3c4254bcf875a)) (q (w 0x2f4e77f88990232 0x2ada5eac5c71315 0x1c0c2494bd78cee 0x2f8e1058c228927) (w 0x25ec51a8a451be1 0x1b9c4574a45944a 0x3fb444246e79166 0x2f961378f6a910b)))) (q (q (q (w 0x41322b2c565114d 0x1782602c35f1ac6 0x22c41d68827149e 0x2442603c02d1156) (w 0x172e1af904d0b96 0x2a12610c7d71821 0x29ca542c8b3073e 0x1dc39d4a73800e)) (q (w 0x3bc7924c258412 0x7b40f2859a986b 0x1dfe30d877e988b 0x28c2624c3e91ced) (w 0xc8c3584c4f86b6 0x19e42278ceb0cb6 0xf1c2088a311b82 0x5c60b88e008647))) (q (q (w 0xe441c9893d0c6d 0x27145eb8bdc8727 0x162c82a493d9ef6 0x3a4c6d88c4697bb) (w 0x3c8a62ac58b06ee 0x31a62258b231afa 0x2caa635c5471f45 0x3fd43584c8b9866)) (q (w 0x326676488ac992b 0x32ae44f85831139 0x249a658ce511115 0x82c49f4cb3896e) (w 0x23f667588fc996b 0x125265bc02d0dbd 0x1c4c2658cb9805a 0x32ee45b80d70ad6)))))) (q (q (w 0x18ca65fc78307f9 0xd941fd8cc9805a 0x116c0a38a6c99ab 0x375266bc8a71392) (w 0x38ec5e64cdf9432 0x172c5e64ce3805a 0x2ac46608d1506ba 0x337c671858b1c6e)) (w 0x116c4c28507074e 0x214047800b1336 0xfcc034802d0112 0x11f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(22,129),(24,53198934889708114599313542),(25,12987016787981636984849),(44,10551749296938616569873),(45,1139534415279677585),(48,6494033124651959435403),(65,23575750664013640577925126),(71,73450914497679105153163343),(73,96217938935951),(84,6125867125761287662362824324538382),(85,65590129379347033610133647),(86,8117414166479464726673),(87,9335174025161289031864),(95,8117414157133615882380),(102,121510397894811),(103,103367400792108542871592982),(107,353),(111,1139534415279661201),(115,1504330933032574990),(130,117658348609675),(131,117659959279767),(133,13577312604388663763017),(135,15975281214589667254286),(142,586849774873455586068528357398),(144,7600774709883522072710),(153,442414),(154,27202970889757340920266758),(158,1094496220117393614),(160,37783396492986988307603485),(162,1013430325232271517),(165,15033139232),(169,8929264586899236511901),(170,2914918847612801204238),(177,1139543211641249949),(179,8670879544034477555811),(184,4722632212841926729742),(189,1288047087694594070),(190,1288047087694594062),(191,1288047087694561294),(192,1288046537603203086),(194,9335174030109896728734),(201,16175079440),(207,8855364982672240377944),(208,27506087995559712257204238),(212,1139547611097399374),(215,222104838832168),(222,1013430876934234269),(223,13208413748962376736809),(231,69823804974949733793865862),(237,1035929631336022183),(239,134155586912370),(254,15637487750),(264,17531121683048928624328710),(270,11621840609843316252698),(275,11437499272096353927190),(277,123155772473377),(289,129206173704365),(290,623988277582909994478114914452),(292,138554573168781),(309,4132304886632550826000),(315,70375254450208),(316,131953543487662),(317,131953275027600),(318,15101231311),(319,1080963428250878096),(329,17531416866987303042629638),(331,6287829244992428595538186706436102),(335,73448995856122863337988127),(351,66497856869826268782346380),(354,9663946783),(357,136904768463029),(365,1292580927314640918),(366,5111781306086415294320222111416352),(367,1292589723743281166),(372,972895730301067431),(379,4612231016112022298681),(380,986402131270672523),(381,111225344855151933680648231),(382,1062978719844090062),(384,16644513974),(385,120410080493651),(397,1288114707726852110),(398,9335174031210683580598),(401,9187573055923731259599),(410,12618036865563303231567),(412,8855473083357954695207),(426,9335174030110903435433),(432,1139534415279677597),(439,30830486416546749686562822),(451,9335137998015013953709),(452,8486466158039661658246),(457,316946805495310697931886174222),(460,75264635318065312367788238),(463,131951059410991),(464,9187577550176570228920),(465,12322780866295170981919),(466,1504258906229694478),(475,32039633624114613744893962),(479,8523382168583801094294),(481,1053963273782313099),(487,128657491869899),(489,1089999768120098866),(491,14228750535),(492,1585388573460013088),(502,9335174031760976093372),(503,1139543211977146528),(504,1504261105521385542),(506,57496048109911269118111202800784588822),(507,183623744045126),(508,183623744045070),(509,183623744012302),(510,1504245711217672206),(512,1044962122311319758),(514,3022976),(535,1080987070435524752),(538,34759827421229969580310534),(544,1540297598853333023),(552,3099395317538511470598),(558,8965694149300729634845),(574,1008927827130237128),(578,56826155070416369027793036),(585,1062178850905948235338357096462),(586,1585337444088872992),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(594,1040449725315334286),(601,1932092074401251350),(606,576524531696025650),(609,224306882355276),(610,123157584412705),(612,1121523865061081256),(614,71335294236808805858263178),(620,10551893420373029634070),(624,576511335945879578),(630,1558296054712647754),(631,1288079524898267165),(632,1558296054712582170),(633,1558295504352788506),(636,968389382498336903),(642,990912328102002771),(650,1040455772025577647),(654,1837521980522823709),(656,1139543212648104124),(658,32946770778245046251094044),(660,4722852930459380867114),(668,121510733349021),(670,12987070831177367224352),(671,9187577554025263595719),(673,106390195037559124419862560),(678,124259378307186),(679,8486322008206566809616),(680,3023201),(681,8486430115495793778730),(683,576514084724539421),(684,576519582752784426),(685,67797402372312750923445173886997069834),(686,38689205310367193228328982),(687,563013732679901244),(688,8043708259924848148511),(689,123159598186640),(690,10552465399517012033567),(691,26599578080272879938953242),(692,4722722284834474115089),(694,1585337444088905816),(695,576478346570022926),(696,326708294157513406181957256344753058005006),(697,1585337444088905760),(698,16926990841650492131688462),(699,1139543761732968663),(700,299615645461810701747874029590),(701,1094498968963555355),(733,13577348635934796931113),(734,297137346941367964621597106216),(743,104576326593708772664172570),(744,1085494518957547689),(745,626472924476808986263375249577),(746,8855486620552029077654),(747,9335169526511208628397),(762,8670987641972487217325),(764,9187577560622870315190),(773,1540347076943732758),(775,579418203895141861473017782304),(782,1058458625931321514),(785,626471413208890032881357258924),(786,623997044324487282064853745838),(789,9335174029561348718773),(793,2744448),(808,104576031409769848825667615),(809,9187573052623585460403),(810,626472924366146531820909822121),(818,623991297499098549949783703596),(822,571966081251154743316013768764),(823,2515296122368783587787465577086982),(837,9335169527061367193780),(838,626472622208523650349258932396),(840,9298276039463032750258),(842,13208904651218371756102),(844,63144699058291924528392706180692287514),(851,21269818298956882983922769333749760018),(852,1837521980254511180),(853,4722848424660730306639),(859,68725986557981),(870,4722830402015615115286),(871,563016481593196636),(878,9335110970919221928151),(879,3539072),(880,62128917250080),(882,37783211944482009621430304),(883,1080990362527006776),(884,66526963794007),(885,8892389117548709028058),(886,213856219643910),(887,13651153631026661179442),(888,216055242899462),(889,66499000698567076326113426),(890,213308745809960),(891,222652312666118),(892,224851335921670),(893,224853617901608),(894,76473598008643490063556753),(895,3449143),(896,972895731240755350),(897,3514655),(898,3547451),(899,416),(900,3350797),(902,118211594018951),(903,3514641),(904,846816880043695580120248672326),(905,15032655903),(906,3383583),(908,576490992228941846),(910,213310893555784),(911,563003285909995552),(912,427444833521999235499864098696168592367630),(913,76473450434699700440080590),(914,220455571390504),(915,3187043),(916,2990435),(917,990912328437547147),(918,18943669410329915171187442776304508942),(919,162179173138438),(920,3350823),(922,128658296430691),(923,136904298930380),(924,102261762416683),(925,4722830383870988599310),(927,17833685210871661313736710),(928,120409946185867),(929,86871888756769),(930,1040445326933483655),(932,118211594494102),(933,4722884429266077171738),(934,1044953869195321459),(935,139100906021032),(937,3547447),(938,1585329197751664672),(939,37781108803955435071840278),(940,28723617905),(941,34759864332729216101974071),(943,1693419988130209847),(946,15906717873),(947,218258695880776),(948,195168951697480),(949,3285347),(950,3318099),(951,222656742391880),(952,224306009833544),(953,299610809242095478857383075846),(955,9335174030111171772494),(957,26391433527334),(958,846853145309220564801958363154),(959,1139539913509404845),(960,3481935),(961,3514703),(962,4722776342873476685838),(963,3187027),(965,3318109),(967,3383639),(968,1058470171138973835),(969,2596433184796295188168745448374294),(971,3514711),(973,576478346570055694),(974,1292583126337929242),(975,1139543212648259791),(976,563016481593032760),(977,3514715),(978,1058470171944542347),(979,120960977133715),(980,10551929453568162258970),(981,1090000867430719627),(983,4612172460517417549853),(984,4442347877523953975019148354519062),(986,4722776342875020197919),(987,8929210537655454359691),(989,563003285842886688),(990,4722762847470307696671),(991,75264598429080764441837767),(994,1013428124396994705),(995,1080982672120594589),(996,1058466322848489614),(997,1139543212648005808),(998,14631395471),(1000,14508844000472858901004305),(1002,1010267275345448851108805279782),(1003,123709622509772),(1004,1094498418939256982),(1005,26297162157928485549760526),(1006,121510196502728),(1007,1035951070201561121),(1008,1139540462862172328),(1012,37480832969660159670714408),(1013,1824024375511933004),(1015,68727060914224),(1016,68727060914280),(1017,1094495120471548054),(1019,316950433269082905973854011442),(1020,542264285573855104046893105174),(1021,1121520015696437393),(1022,12618554848791562485782),(1023,15772262570),(1024,428),(1028,12322906983029065572431),(1030,9150666050929376559136),(1031,3449191),(1033,1103514964244193426),(1034,11585118278274758623261),(1036,563016481593065532),(1037,9187568539678109270162),(1038,9003105598140916899991),(1039,576527280542253112),(1040,10551803340134145040406),(1041,76170591758938248661172254),(1042,3440768),(1043,3473536),(1044,38689869442725882091987023),(1045,576491542320398358),(1046,9150593984536695742522),(1051,927828394320977935),(1063,1139514622124212257),(1064,576527278595825714),(1066,1139534415615697111),(1068,73148535450834849361936523),(1075,117659959279639),(1083,6715398548333900587023),(1085,1540347076943732806),(1088,3408000),(1089,117659958239255),(1090,8043618185727237677083),(1099,981871590654828571),(1117,15033679905),(1118,123155906789409),(1121,3506304),(1123,8043744286519219970071),(1124,846824135148410040490903928854),(1125,136354475982937),(1134,12766200861180406939674),(1137,67705675646060057011109910),(1138,4543690597877144389958563132596246),(1139,8560325196869628534839),(1146,100957481266341228218777670),(1147,1094495120471548102),(1148,95667176218673),(1149,1504255607157899334),(1150,1058466323519627468),(1151,113813011112078),(1152,7969961829223347151006),(1153,9298280542513307254996),(1154,11142342353119804121105),(1155,3383655),(1156,10551947470165694996502),(1157,6420237140058287759494),(1158,3449209),(1159,8264979067335235330075),(1160,1094503917638443206),(1161,1589797059895279630),(1162,38689205292352794718846998),(1163,4464634536726706454560),(1164,544999334170386520),(1165,2892063),(1166,4612122900030191558685),(1167,15033565217),(1168,3088695),(1169,9003029041347177382002),(1170,15090940898005362073618),(1171,70375254458400),(1172,3481959),(1173,4722884455657577693222),(1174,576527279736946744),(1175,1058466873409683663),(1176,9150666051479267770566),(1177,14564360395),(1178,833263249520951440),(1179,14228775057),(1180,3547423),(1181,129758144512043),(1182,9335174031209676865708),(1183,11142297321521979711530),(1184,76473524293741835720483018),(1185,576493191252230170),(1186,12214525975),(1187,8486470663288824971407),(1188,316950432567998533234344591391),(1189,977397681265098894),(1190,11142315338119512449038),(1191,1094477525801844870),(1192,14020088512500382261301),(1193,14430052502),(1194,14508844018487257410519054),(1195,837771247731761298),(1196,139104596893867),(1197,121504357154906),(1198,16175079636),(1199,1013430877135569050),(1200,1499194),(1201,1139547611231568050),(1202,75264635367613152391233704),(1203,13356357008817132494946),(1204,1121530463808848073),(1205,118761685926089),(1206,3514721),(1207,1121528813870301368),(1208,4722722293080878473238),(1209,13577380161132188737607),(1210,1540279456911376439),(1211,2892123),(1212,37782879876059936313393181),(1213,3416379),(1214,1540284404713701431),(1215,76171182126839191989092411),(1216,87421711769734),(1217,3099395317540793450536),(1218,120410617782426),(1219,1035945575932190859),(1220,123709890977999),(1221,139103322218696),(1222,113813212414094),(1223,1139531116141191322),(1224,3481903),(1225,1396217593001721878),(1226,133605495578802),(1227,123709823721632),(1228,139104059367485),(1229,120407194820742),(1230,777500098112323837167787278395),(1231,2810167),(1232,576478346570055702),(1233,9335065931624279081170),(1234,3449175),(1235,2809984),(1236,26599578080260235488083990),(1237,2547999),(1238,139104060383445),(1239,1292563332980850710),(1240,4722830383871055749134),(1241,3547439),(1242,15101190160),(1243,111834567592453645356679218),(1244,76473745663672971351752855),(1245,139103053766856),(1246,9150593984536427307062),(1247,8633913996085943459883),(1248,3416445),(1249,9335142492817743012045),(1250,1139547611231617208),(1251,1504253408134668358),(1252,87420973473870),(1253,1400652473420890154),(1254,1139547611231699122),(1255,1094504467595583658),(1256,34155733468823776454246414),(1257,139104395993309),(1258,3416411),(1259,826975986208353579166975197254),(1260,1040455772226838663),(1261,1139547611231748312),(1262,8080642292017880490119),(1263,1139547609620979900),(1264,1139531116678127770),(1265,76473598085216232627986592),(1266,1085494517078286505),(1267,3247018808625517027342),(1268,9335147007963584798933),(1269,1139544311086096562),(1270,990912328639283339),(1271,13208413754460270542886),(1272,8633787858466026315806),(1273,4722780864068108902429),(1274,972895731307700371),(1275,76472823218374094898806817),(1276,3481969),(1277,36573880323514957748928556),(1278,9335174031210683383981),(1279,138554573168812),(1280,131956429463696),(1281,1414190210337841178),(1282,6369256027706776000641441565368346),(1283,3449203),(1284,128657491845258),(1285,8634058125027579117706),(1286,123709890977992),(1287,8486484158686758821927),(1288,576524531696156754),(1289,986406530055766216),(1290,5050894460773731803735194545209366),(1291,1089999768119722022),(1292,118208171532426),(1293,963886330949066886),(1294,1918659564040838266886),(1295,32340684347767820887670790),(1296,13208332681418425950255),(1297,9298275992726473170974),(1298,3416435),(1299,11142315338119445266446),(1300,100953423491545722091954190),(1301,4722911475605000609830),(1302,1139547611231699154),(1303,9335169527061702992077),(1304,16174973135),(1305,8966176086696251818199),(1306,11585073225236054728730),(1307,129207784136843),(1308,1058466322848465038),(1309,129207784038539),(1310,13577348635934461386769),(1311,1139543212648317098),(1312,139100838338653),(1313,139104597278781),(1314,8458391268877788209022059355234330),(1315,1139544862318485724),(1316,1139531116342493384),(1317,1117027414004408500),(1318,8117283551094550700171),(1319,3481963),(1320,1585329197751697440),(1321,139104060407989),(1322,109411771653779054783848495),(1323,8929282601847367581901),(1324,139104597278829),(1325,3416427),(1326,118761685925911),(1327,1103514963975757970),(1328,9298276025712023183453),(1329,13893181585),(1330,4722848401019082522671),(1331,11437765008663691845682),(1332,614090803521236674389535227934),(1333,34457559077345613054541842),(1334,1058466323049865370),(1335,576514084724989983),(1336,14020088508102268911676),(1337,8966153565948462940307),(1338,16643465271),(1339,563013732679901276),(1340,136351656067094),(1341,1013430876934234267),(1342,85770296074299),(1343,1302582),(1344,8302003220902328230038),(1345,1094495120404332698),(1346,13577884581334025592879),(1347,1040449725315760270),(1348,15101231182),(1349,1058469622188712090),(1350,12281913441),(1351,968390482010407111),(1352,1013431426891849943),(1353,508960090314432543),(1354,1058469622188753101),(1355,8302025743845180014736),(1356,9187577558973267247304),(1357,927837191353401366),(1358,1094502817254269082),(1359,995413729243398294),(1360,121510464995478),(1361,1121515066820534441),(1362,1302574),(1363,8302025742199469367447),(1364,1121524965713928361),(1365,977398780709625990),(1366,1139539913039519898),(1367,133605831188693),(1368,1094498968963555482),(1369,1013430326775750810),(1370,1139544861244612796),(1371,136905573990569),(1372,118209782145162),(1373,309514329630174494103362068497),(1374,12323415953562860642318),(1375,124807925784691),(1376,27506272503542194532073478),(1377,8966158071747717619862),(1378,74962256293718162582790279),(1379,69823804979456633566838958),(1380,4722848418613416312911),(1381,563003285842837578),(1382,27506161805062804009533446),(1383,15503794342),(1384,1099011915513651410),(1385,1292566082363932698),(1386,1121520016703504534),(1387,8634067138824709456076),(1388,4665414777546452971113285337604128),(1389,9335174031209676570792),(1390,1067469673812541582),(1391,8855450584058294812829),(1392,7505387856700126030729720984199195),(1393,13356005721448725102666),(1394,38689205292383033905905686),(1395,9039999095636198351046),(1396,576493741612089370),(1397,114852675792886373519155245),(1398,1288061932712222749),(1399,1040449725517127830),(1400,12765709902292852490266),(1401,316941969902793790644325449754),(1402,66526963761184),(1403,32039412254177976394047494),(1404,1139539913509396685),(1405,1139539913509298381),(1406,1585335794821423189),(1407,183632065585222),(1408,26296202859679909463449626),(1409,623993417178057513059625566343),(1410,1085494518957400233),(1411,1585337444088864800),(1412,4722776342873476685846),(1413,66526963793952),(1414,86441553801710807428620317),(1415,28455182449),(1416,1121530463809020120),(1417,56221766037669437796352171),(1418,563012083009732650),(1419,63145347830456800377835441619514777626),(1420,1058459725509836934),(1421,316950431165883833704062992415),(1422,4722884455657577725994),(1423,118761685926023),(1424,508960090381549647),(1425,133605831123122),(1426,623994324019996184319509495980),(1427,8486475169637500305608),(1428,118211593576519),(1429,8892389113699881304269),(1430,75264635363109005894017224),(1431,94904624852840169098043423),(1432,7627107077052457967525339046019156),(1433,981884780364947479),(1434,15906537672),(1435,13208413754460270772294),(1436,1121523315976634537),(1437,9187577560622870356153),(1438,1121523315976364201),(1439,1121529913046130869),(1440,576527280542253111),(1441,65894353303314524758671559),(1442,554663030920027897866973085728),(1443,73450914556265487358607560),(1444,1094498968694907027),(1445,1040455772629491847),(1446,1121530463808970968),(1447,8043618172538064207894),(1448,1139547611231781084),(1449,119857237205085),(1450,9335137998015014060238),(1451,12765561280205473407007),(1452,8670983144970466771151),(1453,1657461018422198320),(1454,8855491084563197567006),(1455,9335110967620082966728),(1456,891425031574052344718489616454),(1457,1139547611231649965),(1458,38689205292352794718846990),(1459,11437373169657520209951),(1460,1139544312226996437),(1461,8707921672962785788108),(1462,1139544312227045589),(1463,1139544861982859464),(1464,23879015370781403396653070),(1465,12322888965331752706122),(1466,1121523865665241272),(1467,8043708259925788590112),(1468,1040450275608510671),(1469,10551893412126692425745),(1470,576487143736950822),(1471,1139544862251368668),(1472,9335151511563212128460),(1473,4787230559332783338437380084547598),(1474,1842020078430904330),(1475,9187573055923462799573),(1476,26297235985448724523532298),(1477,1008893188419747873),(1478,4722884447410435317786),(1479,195164521971718),(1480,5132051335081855352706084982186163),(1481,186368428949510),(1482,8929210537655118545042),(1483,827035228664883611583922954254),(1484,720663361888641039),(1485,1058470170803470504),(1486,75264598447103409489789108),(1487,1121529913650462901),(1488,916142128071627735384957280306),(1489,120960976576539),(1490,1094498419207758029),(1491,9187573052624592257192),(1492,626471110239488793536271581352),(1493,136904298438801),(1494,123709487816849),(1495,34759974995184208725999622),(1496,381),(1497,9298280542513911357661),(1498,12618090910408099020857),(1499,9298240006267967611082),(1500,76171292834334579537576138),(1501,9298240006267967471818),(1502,12323397936960294281230),(1503,1540284404713799735),(1504,27506272508047443628711954),(1505,1666466567536140370),(1506,9335156015162772258989),(1507,1117024664419205176),(1508,76473450479738995181469900),(1509,3911169165215450349574),(1511,1504261105521385486),(1512,1058466322848006215),(1513,8043618172539943247899),(1514,9335174025712856998109),(1515,1139547611231617193),(1516,576514084724908064),(1517,13577366650333239771233),(1518,1094503917570711699),(1519,76473745650166570851860680),(1520,120960977551387),(1521,4722848401019082498074),(1522,9335137998015349252265),(1523,896337203100432245440337813611),(1524,76171182131347190535807180),(1525,75264524642109967228846280),(1526,118761684885527),(1527,136903694680181),(1528,1139543212648267957),(1529,9335169527061367455956),(1530,66498742345067554189582476),(1531,837756402579759239),(1532,1062978719844114637),(1533,179771359182854),(1534,139103053611165),(1535,1666456664415027250),(1536,86867525984283),(1537,136354476007629),(1538,614091710584585824026916094023),(1539,1053962166820683855),(1540,114852565094406983399596124),(1541,8929206035155875692742),(1542,1085494518957662409),(1543,1666456664482406450),(1544,8929264583050610270409),(1545,1121523315976626377),(1546,132506990485680),(1547,76171477315286115515269330),(1548,1094504467595583690),(1549,1139544311555875029),(1550,1139544311555596466),(1551,1139544311555612853),(1552,73148535495876896238436553),(1553,576493741612023834),(1554,38689426612764127604891659),(1555,1058466873409265803),(1556,1058466873409249419),(1557,1139514621117661341),(1558,986374640459923590),(1559,37480131907821365445066780),(1560,222108463186019),(1561,1085496717980950733),(1562,11437373171306787553299),(1563,1841989291568349190),(1564,986406530055225478),(1565,7464233779847732975262145941504072),(1566,118207567044679),(1567,1630361895557636173),(1568,198465338834984),(1569,4722884429816101527578),(1570,1612345298024603689),(1571,127008761258150),(1572,1121528813870227632),(1573,1121523314097250473),(1574,1040450275608019079),(1575,16174932173),(1576,14430126281),(1577,1139544311555645621),(1578,8966176092743297212554),(1579,8929215044004330766538),(1580,8929282601297611768013),(1581,1845914700889494800027447644577810),(1582,3210102802479893921806),(1583,1657393389933232205),(1584,1085491220020125856),(1585,133055538454729),(1586,1666466566462398514),(1587,120960977158219),(1588,8966135551550423122054),(1589,1139544310683238557),(1590,1040450275608092807),(1591,972895730300870791),(1592,708167595791243854139286085654),(1593,8560329705972183711912),(1594,1139544862318362829),(1595,1121523315238314134),(1596,136905572950073),(1597,76171514204273961841918163),(1598,75264598474127207284015278),(1599,120960977551443),(1600,12618090908207934595091),(1601,1085496717980852429),(1602,136903762043084),(1603,71032730754029767500349595),(1604,1121523315976560841),(1605,1085496717980844237),(1606,8560329705974532849870),(1607,9298280542513307295960),(1608,76171514204273961841959128),(1609,1810649),(1610,75264635376617605148655798),(1611,2454453841690544221455374980022290),(1612,15033663521),(1613,1139539913106604205),(1614,1094495670428213395),(1615,9187564043226314375342),(1616,1139547610493149365),(1617,1139547609687875765),(1618,1139539913039519931),(1619,138555177189577),(1620,56831271429371022594851252093531553823),(1621,8634112156672665083962),(1622,4178636939805184104210838994542614),(1623,111229698818183583327068231),(1624,8634112154473641828406),(1625,576527279267176480),(1626,91277847448039477437923375),(1627,432),(1628,193520556769312),(1629,16643792927),(1630,139100905865373),(1631,1932087675817869326),(1632,1094498968963309715),(1633,9335174031210750632136),(1634,139104597278893),(1635,94909975052706117683920943),(1636,335),(1637,16644497505),(1638,130306826453197),(1639,9335174031209609765079),(1640,2974049),(1641,123159866687693),(1642,56630687948814),(1643,8966176086142468874318),(1644,120410617757789),(1645,1121529911972421813),(1646,9335169527061702738093),(1647,8966104026349407781002),(1648,76473745663681217957617864),(1649,1035945567341592590),(1650,819742003734659211),(1651,623994928667413969166757707983),(1652,1044962122311327951),(1653,1058466323519676623),(1654,8929237562002467578061),(1655,9335110971468507898056),(1656,972895731307503763),(1657,8670987639222433071242),(1658,9335174029561080512725),(1659,76473745650164371560169672),(1660,1058459725174284427),(1661,932325396946477190),(1662,1139547611365736648),(1663,1103511116020621519),(1665,255032272593907155633241767950),(1666,9335174027361318961352),(1667,986399382491603098),(1668,13651153627726985224245),(1669,76473708765686172778922184),(1670,9187568539678377894089),(1671,14020088512500852293692),(1673,10551929453568162258958),(1674,819750800968704143),(1675,127006881923177),(1677,1121529913046376658),(1678,1094493471136538771),(1679,1139543212648243404),(1680,86441553801713007995387935),(1681,851282596369686674),(1682,113812742193227),(1683,13355924648406880313355),(1684,1040455772629557383),(1685,1044962121035997319),(1686,1089990971155439762),(1687,75264155635160452833616006),(1688,1044962120431968425),(1689,1040449725315375251),(1690,9150666051479267909830),(1693,1139547609755197624),(1694,12618090910408166268950),(1695,5903674262249538740366),(1696,1504255607157899278),(1697,1040455773166362759),(1698,9298280541962477576307),(1699,9187568543526937108682),(1701,1139547609419415733),(1703,1139547611298889960),(1705,1139544312226742453),(1708,1950089428668301334),(1709,136904298930383),(1712,9335151511563211866289),(1713,74962367014719950362837190),(1714,116008611299462),(1715,116009685147786),(1716,972895730905047175),(1718,1094503917571096746),(1719,114852675792881974466011165),(1720,977397131509285006),(1721,968387729405624455),(1722,1842004685268148230),(1723,1824007878944710662),(1724,123709890822301),(1725,1433654),(1727,1094503917571219669),(1728,932356186829086859),(1729,981904030141407378),(1731,139102986346675),(1732,120960977551507),(1733,1139544860908757149),(1734,136905372737753),(1735,1044962122311000233),(1736,1117027412326662344),(1738,128107668996300),(1739,73450914551754191149842636),(1740,13355929156954645700650),(1741,117659959222411),(1744,8855274904080005603375),(1745,1139531116342476954),(1746,91282459710595072717611022),(1747,8080651300866537078923),(1749,1121523865061097589),(1751,38219138714800128892264596842663231622),(1753,83022926962826),(1754,9150670557278186627245),(1756,1008919579853389968),(1757,1089990971020664967),(1758,98416425255046),(1760,120410080870554),(1761,1094498968695120058),(1762,8966135548799832473746),(1764,1094498968963571890),(1765,73450582456316567458594962),(1766,8523413684433464967302),(1767,8929206034605582499975),(1768,1085490669390921744),(1770,1094495120403939478),(1771,986406526565662867),(1773,1040450824424702118),(1774,1040455773166624934),(1775,1612398074918617126),(1776,986402131404865678),(1777,73450766923757856256327884),(1779,69823804979453883109982342),(1780,1666447868322136114),(1781,616567590146571189319584022696),(1783,15052930516600733884422),(1784,111829918476942290041921591),(1786,129204025663563),(1787,72543814313632103021019278),(1790,11437499272096421175334),(1791,977399330801049742),(1792,10551803340134145040398),(1794,127008760782983),(1795,1040450275608436886),(1796,1139531115805270173),(1798,8486511180284925698087),(1799,9335146996416699236506),(1800,1121528813870399654),(1801,11585118260682304167978),(1802,123709890879645),(1803,1040450824827379878),(1804,129207784546474),(1805,4722776353871411855374),(1806,12617969311018801094687),(1807,123155906691105),(1809,8264843959344266731547),(1810,1085496717980573866),(1811,26296202859679909463449614),(1812,1657386792527921249),(1813,136905573867704),(1814,113260301246479),(1815,164378196393990),(1816,3039585),(1817,133055739748507),(1819,8523413693231168536710),(1820,1094503917571063974),(1821,126458199138375),(1822,1094503917638443174),(1823,995415378779332754),(1824,1139539913509134509),(1825,1139539913509036205),(1826,1139543212648366256),(1827,4237642543515028428393852329292736487647207468),(1828,1139543212648112304),(1830,12987016787981905813536),(1831,1139547611231781052),(1833,8966104026349072146571),(1834,8523373161384681005198),(1835,127008760971369),(1836,10551893412126692392977),(1837,896306371543924372040243961903),(1839,15101231249),(1842,139104060244156),(1844,1085496717980590253),(1845,8486430102296889712670),(1847,13577348635934797389872),(1850,16175079625),(1851,1121528814205984944),(1852,8597223194671640666322),(1854,1139547610761617589),(1855,1896078671618916402),(1856,1139547609419653289),(1858,1139544862318485692),(1859,1139547610761887925),(1860,12765628834750780792858),(1861,16174973073),(1862,13355929156955920621615),(1863,9298140884736309698590),(1864,9335142496116747722953),(1865,1094503917571219657),(1866,1121523315976298665),(1868,8892398125847945208020),(1869,139104060145757),(1870,1121524415823773900),(1871,12987052816778052313120),(1872,136355549880488),(1873,136354474958935),(1874,8302021236950171861131),(1875,131955691208848),(1876,8597218685024632193230),(1877,1085491215857999887),(1879,1139539913106628796),(1880,1013430323420307610),(1881,7600878300365559554063),(1882,1139545409590984885),(1883,8855504629451973951669),(1884,16980320444),(1886,13208386729564038815782),(1887,1058466322848104590),(1888,130305752514731),(1889,108202698242195238399959087),(1890,119860593516682),(1893,9150666051479267508390),(1894,9298276032309361516649),(1895,8707921672960638042284),(1896,29319734988405887140585478),(1897,9298240006267967209642),(1898,9335151500564874297500),(1899,1062942976655351883),(1900,8671005660219421343883),(1901,13355924648408021327914),(1904,963879732268687506),(1905,9150404784419448447030),(1908,1504245710949048351),(1910,12618117945200271351830),(1912,9298240006267967250602),(1913,8855148803289835233310),(1914,132506252452059),(1915,11437499272096421175318),(1916,12987052816778924777545),(1917,12987084341976249245728),(1918,8301994203254759858316),(1921,75264524642109965081100456),(1922,1139547611231748280),(1923,73450582442805770187129014),(1925,9150593969137224466464),(1926,1292603468309790752),(1928,963872585442344983),(1929,28110587807869520008265734),(1931,11142090152090762821673),(1932,8523382168583599734931),(1934,11437373169657520111647),(1935,133605361377481),(1936,1508776250423607328),(1939,1819518574713471015),(1942,1062225701984066208323351543830),(1943,12765628834200420605963),(1944,1080965627274182828),(1945,109412398870107956040917039),(1947,9187564045425672847533),(1948,1080950782457413665),(1949,1135026959375073312),(1950,1824026575072108616),(1951,9298240006267967193133),(1952,1837537373954220104),(1953,1058470171944239243),(1955,222109000056931),(1956,10847144907794660253719),(1957,1842038771873669164),(1958,13208337187768711438383),(1959,1914089222441812010),(1960,1058466873409659027),(1961,1751932692720738310),(1962,1121530463808970936),(1963,9187573052624927580329),(1964,576477796478664718),(1965,1139539912234213546),(1966,8966135553199758000274),(1968,1121529914053157089),(1969,1751930493697449994),(1970,792729752825872427),(1971,76171182140359338062487722),(1972,37782510941167465194053654),(1974,9335137990317962666160),(1975,109412398870107956041179215),(1976,1950076232918024206),(1977,921139219441970303187357696050),(1978,1121528813467697312),(1979,1139543212648267893),(1980,73450730016758360065032392),(1981,1139547611231649980),(1982,14314948153214964662301),(1983,13872496542763753201720),(1984,601709891971112877298493800648),(1985,1121528813869506649),(1986,891425031574052344718489354278),(1987,1058466322848104531),(1988,11437526291494759424041),(1989,6288294709540321106910483858055195),(1990,17833574498879822037737478),(1991,4722848400468722704410),(1992,9150666051479267893455),(1993,1121528813869989997),(1994,3911169165217732329512),(1995,1139547611366039759),(1996,9335174031210683621558),(1997,8195009592078595304595239553302568),(1999,1823983689688825871),(2000,950361788171845811),(2002,1657395039200321581),(2003,1139540463197847709),(2005,8670987648569691291822),(2006,11585037196439035723823),(2007,1094495670428688586),(2009,111829881547431942942285874),(2013,86441553765684210439553055),(2014,1094503917168582863),(2016,132506252451997),(2017,108202661326189092844003375),(2018,1121528813870096557),(2021,1540284404713799750),(2022,11585118260681968443421),(2023,76473745663672971553325268),(2025,12618554794363924963350),(2026,1062978719373934731),(2027,113259361722383),(2029,9298140877039728304144),(2033,138546586230899),(2035,1121528813870317752),(2037,134702188298408),(2039,284752505349182113926925770781),(2041,111829881506892948957519927),(2043,1824007880823758854),(2044,91277847339953085911261201),(2045,98967926169768),(2046,108203104088588605979025455),(2048,708177872841491411418101317646),(2049,1139547609419407541),(2053,76473450479738993033724076),(2054,8671005666816961405067),(2055,9298140900131283918875),(2056,1135030266232520916),(2057,12765664862997775466522),(2058,8117553796212875042955),(2059,18943669410329915909079727572120764447),(2060,1139547609688113333),(2061,1040450275608486038),(2062,1058470170803527819),(2063,14905478146905801613352),(2066,963872581348958266),(2068,10603995169),(2069,9664471073),(2070,132503030800430),(2071,1121530463808970977),(2074,1139544860908814445),(2075,945838393240854617),(2076,1058470171944280203),(2077,1139544310817661106),(2078,1139531116342124698),(2079,32039633624114613744893967),(2080,118211593576471),(2083,626472622208528154501192302766),(2084,1499182),(2085,76473450479738993235148974),(2086,126458200178759),(2087,138548934877277),(2089,851282596570955932),(2090,133605830647955),(2095,1058466322848481434),(2096,599234011486632664189098901639),(2097,1139544861915750605),(2099,1094498968694874259),(2100,76171514204273410408284304),(2104,1013430327111737551),(2105,8966158070098450620623),(2106,1360182748199043086),(2107,8302021240799134081227),(2108,819742003734659215),(2109,1139544312092827855),(2111,1040449725517127703),(2112,1531950),(2113,1121523865061081225),(2116,8966171583096624423118),(2117,75264524642109967430238414),(2119,75264524642109967363121334),(2122,69823804979453883109859462),(2123,70730204160229230425260170),(2124,128656686538890),(2125,73450877631245545411035336),(2127,8671010166567827783815),(2128,129207784546506),(2129,16644489273),(2130,70375254491168),(2134,12765561280206010277919),(2137,3383424),(2139,10604478497),(2141,576514084792107040),(2148,1085489020862537884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2537134 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c6718e050241 0xe9c66b83f300d2 0x24c1a58cf2811f 0x28ec047850708b6) (w 0x1e0c1fd408f8b16 0x6240478e3b1186 0x23e66b802d00d2 0x1c344cd8e5319bd)) (q (w 0x2502047c08f08aa 0x68c79d40938f9a 0x17dc30a87d7115a 0x8041cf80930f9a) (w 0xb4034873b1362 0x21e40108e39115e 0x4f404488350132 0x12a4256809b011e))) (q (q (w 0x29fc3868023003e 0x48466a88a88243 0x22bc00380691392 0x48601080231c72) (w 0x4b40d1c7330429 0x3d64116812b1aee 0x25822e5c73b1362 0x172c0c0887f025a)) (q (w 0x185601686df1272 0x1a42ed800d01ca 0x21e4454812110c6 0x840118e39115e) (w 0x18cc1d247cd9156 0x1f3404e8941914e 0x22bc01680691152 0x1f3601080231c72)))) (q (q (q (w 0x20d40cb83490ac1 0x484431808b013a 0xb407185ca8117 0x257437345619156) (w 0x224c3c28615021a 0x21e42b0887f068e 0xb42ed80690116 0x48443188af001a)) (q (w 0x1c3423a84ad1156 0x7c25484d5116e 0x840118e390f9a 0x3cec0ba86148ac3) (w 0x22ac08c884d067a 0x24c851880c8233 0x46445d8f3b1ef6 0x218c00685db00d2))) (q (q (w 0x7c25484ad0e1a 0x48443c8561115a 0xd1c3e6813d0116 0x840118e39115e) (w 0xb40348b648127 0x12a4256812110c6 0x1f342b088ad003e 0x158445d80930046)) (q (w 0x22ec5b240938242 0x1a40498893025a 0x22ac0908863005a 0x1f3400f84a9095a) (w 0x24e0118561115a 0x85208cc12d16c9 0x26cc12c8257045a 0x4ac6bb87b90e66))))) (q (q (q (q (w 0x21fc0e18b65092a 0x387c08c8893068e 0x22c43c8093011a 0x12a42568561115a) (w 0x176c03488ab0f9a 0x22bc00f800d005a 0x8c71c812110c6 0x45482f408b8042)) (q (w 0x24e256839b16ca 0xf1c28185092149 0x4660168fbd115a 0x46408a84b916c9) (w 0x22b404988f71152 0x218c01680691f7a 0x24e04580230242 0x279a19ec4550e19))) (q (q (w 0x48443180690972 0x22c19e904d1152 0x24c01080231c72 0x172e1d38ce28ac3) (w 0x185619e80690a0e 0x1b9e01689a70669 0x13f41a3853117ed 0x2dc42b383a710fe)) (q (w 0x1b9c2188615022a 0x22a443188af00d2 0x5fa2b3c8ad067a 0x218c034848f05be) (w 0x15842b388af1152 0x24c453833d209a 0x8c71c81210116 0x317443142df8042)))) (q (q (q (w 0x4542e585028acf 0x21322b3c8a90ace 0x224c2b3853102e2 0xb7c3ed887f068e) (w 0x229c8268561115a 0x218c01680690126 0x22c19e88a90242 0x24e01080231c72)) (q (w 0x60216fc531216d 0x1e5449c87811452 0x12b407284990f32 0x229c82682df0afe) (w 0x38e445488631f7a 0xcf404988bb031e 0x8401181210116 0x12c616408b80d2))) (q (q (w 0x229c0348ce28127 0x24c28383a714da 0x1a44a041218116 0x387c08c4561805a) (w 0x30a42988561010e 0x24c090845b0016 0x164c245808f0116 0x21c3a181188243)) (q (w 0x317208cc121011e 0x15864268863022e 0xd1c43f90b70fb5 0x46482685611126) (w 0x1a402785070862 0x164c245808f10c6 0x172c453404f8242 0x2c22d8a6d0a0e)))))) (q (q (q (q (q (w 0x122c0458069009e 0xb40b8404f8b26 0x1a485b88930233 0x2c0a6884d10c6) (w 0x22c090804f0096 0x6e438c404f811e 0x21fc71b828101ea 0x2f746608a6d0cbe)) (q (w 0x162c51d800b08b6 0xb4245804f115e 0x13e04788630116 0x2c0638bdd1ba9) (w 0x22c2c58a3b1b92 0x22ea090c04f1152 0x140406d856f05be 0x218c01680691baa))) (q (q (w 0x13c4548455011e 0x22e419886e482e3 0x2a544dd8509115a 0x23f41cd892f216e) (w 0x1fcc4a38661095a 0x32c06288930cb6 0x24c005884d029a 0x23c04581710096)) (q (w 0x48402788a908aa 0x23e5d690b6809f 0x604049c7031001 0x4865b1893c818b) (w 0x5363098bf91791 0x384473b81ef1e05 0x105c20a839e82e3 0x15862d78ffc83df)))) (q (q (q (w 0x19dc4e287370741 0x172e1e58d808acf 0x1a408a8ebf1155 0x344c0bd89090c2b) (w 0x3a4c1ae46e581ea 0x1b9444946e79afe 0x1c362658af48dcb 0xb240b64795916e)) (q (w 0x366004805f01b2 0x179c25c8cd10929 0xe9c10588ad1176 0x101c4498879082e) (w 0x16040168347069a 0x2341c081d70b56 0xb438982768593 0x125629c892e84ef))) (q (q (w 0xa7c7c7857b1155 0xb242c68b230502 0xd3c431802d1162 0xd3443c83471126) (w 0x113c24a8bf68af7 0x245224ac3591d7e 0xb481484b901ca 0x4b420b88ad10c6)) (q (w 0x1e6643188931156 0x1f3685b80e51611 0x24dc2bd84950f31 0xd1c1a7808d1152) (w 0x218c01687cc8af7 0x2c7445747cd9156 0x22c41d382c90416 0x2fdc3e68ebf172a))))) (q (q (q (q (w 0xd3c04688a9005a 0x22d41a688791126 0x22da3e6c3470af6 0x2e045018a110cca) (w 0x11e423a85991532 0xd7c20c81150862 0xf742038b9509fa 0x160c58e8e8d074e)) (q (w 0x22bc4948a4f12f6 0xb2410588271102 0x1e6483085391162 0x22a4016835906b6) (w 0x21e4449834f011a 0xd1c2bd88b5069a 0xb2600589370f9a 0x15ee21d812d09e5))) (q (q (w 0x33cc1e388ab074e 0x12442b746659126 0x22b42628599124e 0x17f431f84150b5a) (w 0x25347468263073e 0x293c33288b10b06 0x209c3d189911252 0xb445a858f1186)) (q (w 0x1b41a388931152 0x164c1a78863106a 0x22b2332c34d10f2 0xd3c431841504ee) (w 0x209c4c8894d073e 0xd1c449802d1162 0x20d41a6887900da 0x1e1213bc34f10c6)))) (q (q (q (w 0xf1c3ccc8ab032e 0x1b41a38893005a 0x9dc1a78863106a 0x1f36454834d10f2) (w 0xb413e84950f31 0x22c431806d1126 0x4541cf8b828f33 0x12546f08a3115ba)) (q (w 0x1e6426287851156 0x199413b808b0f9a 0xd1c44988a9005a 0x20d41a6887900da) (w 0x2e52045c34f10c6 0x1e140be88ab022a 0x230c3818197005a 0x20d443c806d005a))) (q (q (w 0xd34449834f10c6 0xe040eb85ab0b16 0x2c164808b115e 0xb140d04277868e) (w 0xe9c1e388ab0876 0x22a42c588b504ee 0x21e403683471126 0xd3c4318835069a)) (q (w 0x22bc1c081d70b56 0x68600582c90116 0x7bc6e084c50635 0x253439088ab073a) (w 0x1c0c4c8897b074e 0x230c41388810ab2 0x22c42c8820b0c82 0x34ac2d585810342))))))) (q (q (q (q (q (q (w 0x22c45781d70702 0x218c449887900da 0xb341a78347069a 0xb2441a800b005a) (w 0x68620286368117 0x21b44348fb310dd 0x2104036887084ef 0x230c4938f2c8593)) (q (w 0xfb633b83ec8637 0x125a202c3bd19e5 0x1404546658f2e 0xd3c45d4721800e) (w 0x1c8426a8d688f33 0x35a425689268e43 0x1c002808b115a 0x1c843cc8721005a))) (q (q (w 0x22b43aa88b28e43 0x40608084f88f33 0x9fa27cc46b0889 0x3d9c2f9427f8366) (w 0x24fc7cf8f468f9b 0x161a3edc20b129a 0x6bc3938f9f0e76 0x1f6c13282670dea)) (q (w 0x6323edc20b1e66 0x3712406c139010a 0x303249ecdcd0942 0x2d341ae839515ce) (w 0x25066248c85170e 0x379c68a80251ae5 0x26341ae49619bba 0x28c46499072934f)))) (q (q (q (w 0x207435849c9827a 0x20762258679094e 0x279e1ac84d11ef1 0xafa4b5c96b164d) (w 0x203215fc2a51a46 0xdf44d3480d834a 0x25de4bb84ec934f 0x28a65bc844b134d)) (q (w 0x128a29fc53f0945 0x28ee642835d0f7e 0x2b9e25185a11e0d 0x196c2d080c70955) (w 0x16845a446578cae 0x195c35284a315ce 0x212c27788608caf 0x5ec0358f5289df))) (q (q (w 0x3bd4630406b82fe 0x3bf4031862295cf 0x18e20e8e5f0dfa 0x188e134891314a1) (w 0x1b5a37ecef51ee9 0x42ca489c33b0c42 0x2dc2794b1d805a 0x230c3d181271342)) (q (w 0x142479083f89187 0x2dc62838501074e 0xe9c3d683d909f9 0x4540be81550e2a) (w 0xbd416b415596e2 0x25d625f897487b3 0xfd25b8cf6d148d 0xfea1fac43d01da))))) (q (q (q (q (w 0x130a21ec6e10922 0x7dc6984b83986e 0x2e1e096818083ef 0x2b825e6c1231099) (w 0x10e43264ae1874e 0x1f9437687670512 0x18b430887e90fc6 0xf4009823503d6)) (q (w 0x3af412c8b7d071e 0x209c49486df1366 0x15641ee8881144a 0x11544ce42898b06) (w 0xcc440c4439916a 0x1f8e331855e8ecf 0x10544ae844b12d5 0xfc631983f08fcb))) (q (q (w 0xa92319c52f1391 0x129c5c880c705ca 0x106c81d844b1b0e 0x276a172c63312ba) (w 0x2832319c12117aa 0x15142bf48819e3e 0x2df60c790b712d7 0x4f25c8c5831edd)) (q (w 0x2ef472c4bf99102 0x3a442164bbd80de 0x2ba2616c3e720d2 0x1c1a371c6e30662) (w 0x139c25e4c3793aa 0x198c14688191886 0x334671c88b498bb 0x3356285850d0e39)))) (q (q (q (w 0x36266bc0d91499 0x36609c8a4d0902 0x15b266fcd9b1019 0xfb445a4ce38a1a) (w 0xc7618e88b487db 0x1f6a680c20b1635 0x293c14682830516 0x1b7c4138d011366)) (q (w 0x1b7e6e488b48507 0xa343a58ba30979 0x21cc57a886a8fb7 0x232607488c89a23) (w 0x20ec07a806d0ae1 0x318268ac8871c1a 0x1c8a42ac3ef10aa 0x1c8e20a83ef0a5e))) (q (q (w 0x23cc47482691a05 0x14bc28048f380da 0x197e32f88b49a07 0x22d268ccc151cc9) (w 0x1cfc1874d31a136 0x1604322865e9a6f 0x368456c46458862 0xca4143831095b3)) (q (w 0x29162848a449a73 0x2e1a4b1c9631169 0x4f45a84b8780fe 0x195664286549a93) (w 0xe926a6cc851a95 0x38c4314d5180de 0xff61d683fc9aab 0x22ca539ca731169)))))) (q (q (q (q (q (w 0x1f8e45c88b10fc6 0x1e6e016807f0f35 0x6824bfc97f1125 0x8fc5fa41a1805a) (w 0x1bac5a342418482 0x198c5084d578b16 0x13ca6aec02d0876 0xfd26afc12b075e)) (q (w 0x1a5445943f5824e 0x2f065e083f88d2b 0x1a0660b868115a1 0x35ae1e485392029) (w 0x1d2c14682510e31 0x273c45a4719805a 0x2d0452090ba939f 0x21ca520c02d0996))) (q (q (w 0x115445a4d7d8996 0xaae32082aa88ab 0x22d214cc2991169 0xa7445a429b8536) (w 0x19ee33d88b4853b 0x22d233fc67f1169 0x196c45a46598cb2 0x197632e88b48cb7)) (q (w 0x1a3a2c5c58b1169 0x253c45a468f8c82 0x16463208590929f 0xaa2327c64f1169) (w 0x190423142a98c82 0x19de33b88b488c7 0x1a8233ec67d1169 0xb435146a1805a)))) (q (q (q (w 0x1a76016869c8d47 0x22d234fc02d0d3d 0x113c45a444b8896 0x114e22988b4889f) (w 0x1192230c64108c1 0x116c45a44658c82 0x116622c88b488b7 0x18ba31ac02d0c69)) (q (w 0xb4361462f805a 0x1b2601686c88d87 0x1b12318c02d0c61 0xb42b946c5805a) (w 0x15b6016856c8ae7 0xa9a363c02d0d8d 0x19e445a42a78c82 0xa8e15188b48cf3))) (q (q (w 0x18da150c2a11169 0xb42b74637805a 0x1eae32087aa8adf 0x297a541ca831169) (w 0x19042c74a5f8c82 0x292e3208a4a8b1f 0x240a572c02d15c9 0xb485d49038c82)) (q (w 0x2ac655888b49b0b 0x22d2415c02d1055 0xb44284b5196a2 0x2456016891490a3) (w 0x2bca5b6cb6d1169 0xb43de4af3805a 0x27a64f488b48f7b 0x22d25d2cba51169))))) (q (q (q (q (w 0x19045f94c17982e 0x302e3208c0a97e7 0x22d260dcc1b1169 0xb440f49119222) (w 0x20960168824903f 0x2b22413c02d104d 0xb45984ac9805a 0x250e01689429663)) (q (w 0x22d2557caaf1169 0x2da445a4b239646 0x268601689a096d3 0x22d2648c6411921) (w 0x306445a4c7d98fa 0x30463208c109833 0x22d247bc8f71169 0x267445a4ccf999e))) (q (q (w 0x315e3208c56933b 0x318a653c641194d 0x338445a4c638c82 0x31663208c5899c3) (w 0x342a414c02d1051 0x358c45a4d0b8c82 0x351e3208d469ac7 0x22d2686c6411a19)) (q (w 0x19046734d7f9afe 0x327664e88b499cf 0x22d26c9cdcb1169 0xb449345f98bf2) (w 0x2ee65dc88b4924f 0x323a6cece0f1169 0x365c45a4c8f8c82 0x367e3208e329b2f)))) (q (q (q (w 0x24aa4f9c02d13e5 0x2cec45a492b805a 0x28460168a109677 0x22d24e6c9cd1169) (w 0x2d1c45a46918d22 0x368601690a4968f 0x33722aec02d0ab9 0x393c45a4cdd8c82)) (q (w 0x36b66e188b49b53 0x28aa60ecc1d1169 0x19043454a2b805a 0x1a36320868c8d17) (w 0x22d23fbc02d0fed 0x336c45a4db19e0a 0x36de6e288b499b7 0x2ba2661ccc31169))) (q (q (w 0x2a7445a4ae9805a 0x36fe78f88b4953b 0x22d26e0cdd51169 0xb470d4c5398a6) (w 0x2c5e0168b169b87 0x22d2532c02d14c9 0x271445a4dc59ef6 0x307e60f88b4938b)) (q (w 0x22d259fcb3f1169 0x3e6445a4dc79eba 0x2c6e0168b1a9b93 0x155a676c64119d9) (w 0xb47d24557805a 0x35b66b688b49b97 0x22d22b4c02d0ad1 0xb44d84dd39eae)))))))) (q (q (q (q (q (q (q (w 0x25c601689709363 0x308a5ecc02d17b1 0xb43c94c23805a 0x29be0168a6e8f27) (w 0x310a14fc29f1169 0x2b4445a4c43805a 0x37567c088b495a3 0x24b22e9c5d31169)) (q (w 0xb46b7492d805a 0x32b60168cac9adf 0x285a52bc64114ad 0x419c45a4a178c82) (w 0x330666088b49bb3 0x411a6f2d03b1169 0xb45844ded8c82 0x1ec601687b09613))) (q (q (w 0x36ea517c641145d 0x19046e74dbb8c82 0x1f663ec88b49b9f 0x15da6f9c64120c1) (w 0x19043db45778c82 0x37e682a88b48f6f 0x1cea09ec13d1169 0x3c1c45a473b805a)) (q (w 0x380e84488b49bf7 0x22d2705cfaf1169 0xb42704de39bc6 0x347668e88b489c3) (w 0x117645a802d08b9 0x31ea329c6531169 0xb477d4c7b8c82 0x2e360168b8c9c1f)))) (q (q (q (w 0x22d2054c02d0151 0x37ac45a4e1b9f9e 0x28b651688b49bd7 0x22d24edc9db1169) (w 0xb43a549b99372 0x1a9e01686a68e97 0x22d23dac02d0f69 0xb43664e219c7a)) (q (w 0x1a6601686988d9b 0x14a22acc02d0ab1 0xb43554529805a 0x150e01685428d57) (w 0x238a3fcc02d0ff1 0xb44a448e3805a 0x2c1e0168b069293 0x22d24dbc641136d))) (q (q (w 0x190440d4e33a0f6 0xf4e32083d29037 0x25ca71acf611169 0x19044e14973805a) (w 0x34b63208d2c9387 0x22d24f1c64113c5 0xb425e4ac39586 0x27ae4f588b4897b)) (q (w 0x204a42cc64110b1 0xb457548138c82 0x1efe3df88b495d7 0x2e5268dcd1b1169) (w 0xb45b24b958c82 0x2d8e5b188b496cb 0x22d24fec9fd1169 0x2e7445a4a339466))))) (q (q (q (q (w 0x30863208c20973b 0x22d25cfcb9f1169 0xb47c74adb95b6 0x2d060168b409c6f) (w 0x2d3a3c2c02d0f09 0x2f5c45a4b4f805a 0x208e016882297af 0x22d25a2c02d1689)) (q (w 0x2d2445a43238646 0x2ea65d488b49693 0x22d21c9c02d0725 0x2e9c45a4c05980a) (w 0x30960168c24974f 0x22d24e4c9c91169 0x315445a4c6b98d6 0x159e2b388b498ab))) (q (q (w 0x2f8a5d9c6411765 0x2f7445a4be3805a 0x1b9e37388b497bb 0x22d2027c04f1169) (w 0x24f445a4a3b9476 0x28a651488b4927b 0x22d2090c1211169 0x31a445a481d903a)) (q (w 0x1fce3f988b498d3 0x22d24a0c9411169 0x279c45a4c95992a 0x125624a88b493cf) (w 0xc6e01686410635 0x22d232bc6571169 0xb40aa433d867a 0x230e01688c282ab)))) (q (q (q (w 0x54a71cc02d1e19 0xb465941538c82 0xa2601682889967 0x22d23f2c7e51169) (w 0xb41f84995932a 0xb9617288b487e3 0x22d2440c8811169 0x2fe445a46338c66)) (q (w 0x30b63208c2c97f3 0x338a62ec02d18b9 0xb46804ce3805a 0xa0e01682829a03) (w 0x2322016c02d0fb5 0x354c45a46418c82 0x23266a488b48fb7 0x22d26a4cd571169))) (q (q (w 0x23e483a46818d02 0x224c59788b0916b 0x237247cc8ab10c6 0x160c76d4b2f8862) (w 0x354e45788ab114e 0x14641988b170625 0x115c1df4b178246 0x187c75a4147828e)) (q (w 0x3d3a1dfc6d70daa 0x234a6abc8270b06 0x22b2469c8cd096e 0x25e44264e3b924e) (w 0x21c24bcc8b1114e 0xae425e4e3d8c6a 0x32dc38282871f5a 0x26be4d781809c97)))))) (q (q (q (q (q (w 0x21f2727c5af1d79 0x394644f889d1ffa 0x394e43f828d07a5 0x22bc4588ffd10fd) (w 0x3976146882a9cb3 0x207a730c28d1c6d 0x3612731c65b0cc2 0x148c3b34e658a12)) (q (w 0x13f423a8c569ccf 0x343c29286c49cdb 0x30c23045258cc6 0x69c09d8eb09ce3) (w 0x39ee4d288249ce7 0xf48094e839a7a 0x3a4e3d68cb89d23 0x28cc2678d1f0851))) (q (q (w 0x11541f08ad706ba 0xd1274bce0b1b7e 0x196a756c23f0696 0x8fc1a240cb8196) (w 0x3aee140865a9d6b 0x268275ec0690add 0x24c0be4ec7822a 0x22a41af8c0a8127)) (q (w 0x385670a857e9d93 0x368276dc34918e5 0x1aec6d04edd8a1e 0x36a411f8f6c9dbf) (w 0x12dc6c24b6396c6 0x9cc11588b7115a 0x3054297853b0a12 0x36fc4dd86211152)))) (q (q (q (w 0x8fc2eb4ee59376 0x22b448b88b68baf 0x331433090a31196 0x36e470581630456) (w 0xb344ae8a311d16 0x3b9436b823f182a 0x18845b1862116d2 0x21e403889b0922f)) (q (w 0x13225b1c26304da 0x17340d882cd1926 0x4542824b699376 0x224c1468c430c96) (w 0x2094503866107c2 0x1b5c19385cd1a0a 0x331448b89130c42 0x1b5c11f863f16d2))) (q (q (w 0x3372282c62116d2 0x173648b85050bae 0x63c39183511179 0x28d410e88a88baf) (w 0x1bcc56b81151a66 0x175c1a888631b46 0x2994662847910f2 0xa344588f6d06ba)) (q (w 0xd0419d8327145e 0x8fc31085cd182a 0x224c48b850519ba 0x245c2828cdd0676) (w 0x4546218892843b 0x2dc41ae84791b46 0xcec11f8c15043a 0x14145178cdd064e))))) (q (q (q (q (w 0x3f4a10ec621122e 0x3a477b87510f2e 0x87445488931196 0x3312282c18f07de) (w 0x6d42828a4b1926 0x6d419d868a8a0b 0x141631085050b9b 0x1c41ca8da511ad)) (q (w 0x16b441d835d16c6 0x2434350869f096e 0x98c65b88251366 0x229a2ebc26d10f2) (w 0x198445485d71462 0x141431086d30cfa 0x188436b8549116e 0x18fe3108d188baf))) (q (q (w 0x18fa2ebc22b0bae 0x19f44ae85d704e6 0x175e28286210da6 0x188431fcb6d12b9) (w 0x175c1a08c990c97 0xd0464c45058a0a 0x28c22ebc18f10aa 0x1b5c369813d0cfa)) (q (w 0x14142eb862119ba 0x3dd2282ca75043a 0x58a2ebc18f13a6 0x3264815842517fa) (w 0x141628285d7115a 0x175e1a086211f4d 0x6c473b826d1e05 0xfc44048ec88d43)))) (q (q (q (w 0x1e0446688d911ae 0x163c0a688271b42 0x14241a086211b52 0x5360d483f30a8e) (w 0x90c0ec80051d89 0x2ff41368591159e 0xfcc0a68e770d42 0x8740d882cd0352)) (q (w 0xd043108da90a0a 0x19020a6c1630bae 0x22a44128d85134a 0x15240a684ad190a) (w 0x36a42eb81630a12 0xd04282821d0c42 0x175e03689b0829b 0x1b5c2a28a411159))) (q (q (w 0x22dc28283410c42 0x9b443c414d829a 0x19067a688ae8683 0x1d462d68825101e) (w 0xe1c5e483f30eed 0xfcc1a5860e870f 0x202664981a88c1f 0xd2428488790c1e)) (q (w 0x22ac449833b0dae 0x5342828621070e 0x224a19dc21d0b1e 0xcee19d86210b9a) (w 0x28fc36986611ca5 0x1d2c6218201064e 0x188416688ab0246 0x213419d858f043a))))))) (q (q (q (q (q (q (w 0x303c3504123829a 0x18843698cdd0cc2 0xe1e5e688aa8677 0xa3419d8327146a) (w 0x1c14091814d059a 0x8744128a07196e 0x148486486d68677 0x18843508fc50b22)) (q (w 0x173419d88928c1f 0x188416681230c1e 0x3682091c14d043a 0x2d4c6d0433b8a12) (w 0x534282821d0b9b 0x1eb42b9414d915a 0x48c325814c843b 0xb547a482d28247))) (q (q (w 0xe5e1cb8dda829b 0x21e4282c7190189 0x22ac0898e828c1f 0x1d4c65b464b9dee) (w 0x29fc45480e90c96 0x151445d853b1126 0x192c1a588ba8c97 0x318c1ae464b8a8a)) (q (w 0x192c2a4853b0a8e 0x67421188348c97 0x192c64c884d1316 0x6ec13382568c97) (w 0x1a860bb8f630dea 0x1c662c28f270c91 0xfec2cb85a9115d 0x26cc3c185ad116a)))) (q (q (q (w 0xe7c65b88010342 0x27da2cbc8790c52 0x31c6e048b59a06 0x31e6c986df1bf2) (w 0x130a486c6611d75 0xe6c4b444c38df2 0x244e3098cc30cee 0xfea48bc2711891)) (q (w 0xaf4153496986be 0x27de5038824854f 0x3f9c5a682c7036d 0x1322136c26f04da) (w 0x298446f4a3586aa 0x290621d84bc91bf 0x18323f1c7e3116d 0x3512306c5850e52))) (q (q (w 0x22e2394cbeb2116 0x1afc25e4a4b94fa 0xa3421d8c43171a 0x29865d88a708d7f) (w 0x175a538c5ff1aad 0x39ec24b45d784d2 0x25de4bb857294fb 0x35a40648cfb080d)) (q (w 0x22ec75e4b53893e 0x2d8e43180db04fa 0x1a443180db0add 0x63c0b4874296d3) (w 0x2d4c025804516d2 0x1165b1847708f6 0x35a4022834d013d 0x1162038b53093e))))) (q (q (q (q (w 0x31c43cec12d0f39 0xf241a388391066 0x15ba419c3a70016 0x10c44198b5380da) (w 0x21645678a289067 0x114162883296c7 0x324431849f1ad2 0x1e74484483381b6)) (q (w 0x20ce41990488f3b 0x112c40d8ccb1159 0xb840648417126e 0x2c02283c91066) (w 0x116064849f1ad2 0x1644567844f06b9 0x7c2d58a39131a 0x114064808a85c3))) (q (q (w 0x12402981689067 0x23343ce889a8093 0x1e765f089a080a7 0x11602281051065) (w 0x3b82082c4b31001 0x11606480450942 0x20c441e8ffd107d 0x20ce47988448967)) (q (w 0x22da479c7ef1165 0x224a484c8ad1966 0x9a43e84a4b9496 0x20ce41988908fa3) (w 0x2da641d8fdb0ae5 0x9c20383a712ed 0x1140834977803e 0x2ec422589369763)))) (q (q (q (w 0x283c0cd87d09793 0x1f46434883911a2 0x387c56c8b451612 0x39040db483994d2) (w 0x314c13d830103fe 0x2392507c31d1072 0x25da472c8db1c1a 0x1f444198a698a1e)) (q (w 0x387c06d882311ca 0x1d3c36947d190f2 0x17a413d830103fe 0x276c50788390c9e) (w 0x10c406d88790fa2 0x94668801b1792 0xd741ce8a31080e 0x112c250801f131a))) (q (q (w 0x127c06480450206 0xcec368427b9762 0x2f1a3e8c64f0bd2 0x9fc15286590cc2) (w 0x1f6a419d0a304c2 0x7fc0db8c1d057a 0x390c4198ec104b6 0x28c44ed83010fa2)) (q (w 0x1ac38e41ff8896 0x403c287851f1132 0x249c2378fdb0e06 0x208c6d088011342) (w 0x387c06d8b4503fe 0x94668801b1792 0xd741ce838b080e 0x112c250801f131a)))))) (q (q (q (q (q (w 0x9ec1a48bb1093e 0x6e06480450206 0x21ac4348e8f12ed 0x22e453488ac80d7) (w 0x387c5008a471156 0x204c02284310206 0x6c60584770192 0x7fe5d8849f0942)) (q (w 0x454192816f17a5 0x9240da82a91342 0x163c2f98ed30f9a 0x147c76888988493) (w 0x3684493900f14d2 0x14c00680db1342 0x1434261405381b6 0xa140d7427b924e))) (q (q (w 0x35dc7c5826704ca 0x221c46d8e0d127e 0x22ac46184ed04f6 0x1e8c4d987530072) (w 0x200465b856f1342 0x36c029834910f2 0x29a446b4053801a 0x80402988cf11d2)) (q (w 0x11dc23d80db0492 0x7fc20c849f1816 0x128400f8407074e 0x324022810300d6) (w 0x14e2188bb10036 0x2684461803904f5 0x36c00689770ade 0x3b7c3174249915a)))) (q (q (q (w 0x235458e8a110fda 0x16b412488d1119a 0x14c6ee85a90b02 0x359c00d843100d6) (w 0x101c1d381ff0832 0x3240228103003e 0x1b42029cbb10942 0x1ae67a8ddd0bd2)) (q (w 0x35f2124ccbb10c5 0x1ac45689271976 0x7c20c840700a6 0x32440980450206) (w 0x128400d8c0b08ee 0x359c0ff8bb1093e 0x12840ff8cf91176 0x3bcc71e401b9762))) (q (q (w 0x1ecc49c89f902fe 0x2e2c2b885730f72 0x7640d889ff0a76 0x2b3c28485fd0372) (w 0x163c43c85030bee 0x172c025804d0e82 0x28e403483c70f4a 0x7c51889370016)) (q (w 0x6c22a84491472 0x128402280c901b6 0x3246d9401b9762 0x14e5d884a1080e) (w 0x70c43985ad1429 0x21b451e81a10b06 0x21bc41788711de6 0x36ac421406b90be))))) (q (q (q (q (w 0x160c72785ad1422 0x203c2eb883f0966 0x5fa0ffc1c3104a 0x210446d82c90336) (w 0x70c4c981fe84f7 0x2d4a0ffccb70ea6 0x66e41e88d70336 0x9ec0cd81ff10fd)) (q (w 0x1fb4381806b0337 0x21e46f38b1d1002 0x14c00289371b02 0x11421880db1462) (w 0x164422484a1093e 0x14e00d8bb108aa 0x10c406d819b10f1 0x1ae4008703093e))) (q (q (w 0x179c2f082310421 0x1474528419b8496 0x23ac46c81350df2 0x1934147828d0336) (w 0x20945038b1d0f5a 0x3bda0cdc70714b6 0x160c1a48cab11ce 0x268401c819b1162)) (q (w 0x36c0068e1f0ade 0x16446ee8cb70ea6 0x1ac1ce887f0016 0x138c24f80c90862) (w 0xeec1ae838b074e 0xf246b38ddd0892 0x11400d859100a6 0x11245188bb108aa)))) (q (q (q (w 0x2ec422489371762 0x2d745c0887480d7 0x104450885e10cc2 0x21b438389f114b6) (w 0x359c6ee806b10de 0x13d41dd83c906ba 0x11242c88053074e 0x6c5d8843108aa)) (q (w 0x2c00f8a0a80a7 0x2ec402984a10192 0x3240228ce50036 0x41c420490968037) (w 0x128402280c920f2 0x40a029c01b1762 0x7e064801f008a 0x9847788b7d169d))) (q (q (w 0x3bda035c58f0692 0xc9c449828d1396 0x6b4851887f02de 0x80410b80670afe) (w 0x105420b8b2d00d6 0x11e423d840f0fba 0x19e1a4827d0896 0x7dc17f86b11d41)) (q (w 0x37742f7826104fe 0xd240ab80670b52 0x105c4c684071472 0x19e13e8479082a) (w 0x7bc035c1a11165 0x40e2d485ad082a 0x1fb420a81ef16b5 0x21e40818b2d163a))))))))) (q (q (q (q (q (q (q (q (w 0x9f420a847900ce 0x359c029801f081e 0x127c02280c901b6 0x339400d8bb10942) (w 0x2a9c00dc0c9008a 0x3a4a00fc27d08ee 0xd3c00d40458f1e 0x19e27a8e3e80a7)) (q (w 0x125a081c01f1159 0x36c45488cb008a 0x22e20abc01f0862 0x22ac3ca81a91596) (w 0x10c424f8a190792 0x6c1f98103074e 0x12e40228bbe82df 0x10c443f816f1152))) (q (q (w 0x3592022c10300a6 0x26e20b7c01b01fa 0x2b2c45c80c91036 0xb5c45582ed2146) (w 0x22ba0cdc43101b6 0x1bfc43f819b0386 0x14c2c68aa5104a 0x38ac3ca419b8036)) (q (w 0x28a41a881d903e2 0x2d8c84a85910c9e 0x127c07e80530336 0xf2c00d816f012a) (w 0x40c1d3816f0792 0x941708a0882df 0x14c0848d9b004e 0x22c20cdc16f0192)))) (q (q (q (w 0x23cc47541a98fde 0x24dc1cf88b90352 0x2a620d4c44f0242 0x6a42308a5f06b2) (w 0x40c0ab8d71154a 0x9c00d809b00ce 0x1140cd80c90212 0x14c0b78d9b07aa)) (q (w 0xd6c1dd845e8337 0x11e454c81568353 0x119422f8cd106b2 0x6a40cd83c71ae2) (w 0x424012809b004e 0x324081804502de 0x286a022c0530036 0x9e02980270942))) (q (q (w 0x6cc63986391d6d 0x2c8c80e82a51a46 0x162c60c800b043e 0x101a064c3591ada) (w 0x6c02280270316 0x1e5c5df88ac804f 0x359407e88a91002 0x21fc00f801b0862)) (q (w 0x11ec024404580a6 0x326420989370fba 0x366c2508407123e 0x9c0c78053003e) (w 0x6e00d8045012a 0x322a00fc4630279 0xd6c4ae40279906 0x1bb41948f7c808b))))) (q (q (q (q (w 0xa3408f811b14ca 0x1260dd81c11cc2 0x111a029c0e907b1 0x41423480bb1726) (w 0xe403d83650d9a 0x159a081c56f1342 0x10c44b141098a6e 0x20ac3cb8281092e)) (q (w 0xfea08fc0e91002 0x142409041579782 0x1720c5c4ad02df 0x1c0c053817d02be) (w 0x1dc438488010e1e 0x11bc31a86030c02 0x1fd202ec2690726 0x1d542b9805d021e))) (q (q (w 0x29a02ec0d704d2 0x241401b873d0e1e 0x174134820d12aa 0x6c80d403780d2) (w 0x43e64280a796f2 0xc245b3415f8816 0x162c64186e68337 0x6b607a81048353)) (q (w 0x7de55080db0ab9 0x3eaa0ffc1d119a1 0x135405342118b16 0x29c2a68ac684f7) (w 0x2746b942a98b16 0xb2620487d6813b 0xb862c58349018d 0x346a180c53317bd)))) (q (q (q (w 0x14240fb4393889e 0x48463a8c8483ef 0x324c05343d58cee 0x29c267894a87b3) (w 0x19e4750440986fa 0x386430b83d104fa 0xc840db8b9b139e 0x77c32f8db70582)) (q (w 0x1c002891103e6 0xb0666881d70b16 0x2c8c32986eb1ac5 0x103e488858b06b2) (w 0x31541ae841b1ac5 0x1c160840f08be 0xb0666881d7000a 0x19e4223c3e106b9))) (q (q (w 0xb042fc85c7174e 0x75c48881f30b16 0xe741ae42c199a2 0xd2412e8dad1c32) (w 0x162c6e6891119a2 0x114c68d44638582 0x9f43758ea108cb 0x11a60f9800b07a2)) (q (w 0x246db840f08bd 0x9746b68e1908d2 0x37344888cd10692 0x103e23182c10b16) (w 0x33442c582e30cbd 0x162c1718b2288c7 0x117a24fc40f19a2 0x1b9c231849f05d2)))))) (q (q (q (q (q (w 0x103c668858b1c32 0xd5c5dc42e98012 0x307c5918e990bb2 0x30645cd8299167e) (w 0x7cc2c582e900aa 0xa662078cd11222 0xd5c1a3846919e5 0x24440f9858b0bb2)) (q (w 0x334420781d30582 0x111c5d341d38532 0xba60f9858b0b8e 0x162c17486eb03a5) (w 0x2a0e9c91119a2 0xa640e98b230542 0x74e2c582c1081e 0x74c2c58e1907ad))) (q (q (w 0x19e459d86b08533 0x162c14c8e190dce 0x2c1e58b468583 0x6c476585d90052) (w 0x2d0a174c58b0c4e 0x114c22582e9082a 0x74c70c8d6d139e 0xb042c5829906b2)) (q (w 0x1e041d188a6881f 0x218c755817f0e36 0x31841a580db031e 0xe146db8879094e) (w 0x2c0c58285c51b1e 0xd7c71284151fd6 0x1b9c6b683a7139e 0x2abc1ac81d31c32)))) (q (q (q (w 0x162c0ef82991646 0x77e160840f0d02 0x17641738edb1b6d 0xba40d884a71d96) (w 0x35b44e781df0c4e 0xd640e98e190dce 0xb042c582991646 0xffc1e841df881e)) (q (w 0x38646b681df0012 0xd0a0efc58b03a6 0x361c18b83ff15be 0x28fc30d867d0daa) (w 0xa645918aaf03be 0x273c6b68e190dce 0x3b520efc1d30b16 0x10b41ae80df0cfa))) (q (q (w 0x248a14ccd87072a 0xa6455786cb027a 0x7bc2d6806a8533 0x87c17188790b4e) (w 0x2b44229800b0192 0xdcc1ae898b0cfa 0x162c19082990702 0x1b9c30981df0bda)) (q (w 0xf5a035c1d30c32 0x162c30c806b1646 0x9f417e406b83a6 0x162c0358b6d0193) (w 0x3262c580c880d7 0x3241ad83ff16d5 0x3260e9858b1832 0x10546a483211b59))))) (q (q (q (q (w 0xd641ad8b231772 0x3242f6806b0b16 0x2cd406441d383be 0x25745dc41ef83a6) (w 0x3242f6806b06ae 0x1ae0f781d303be 0xd74064c5c70991 0x1d4095817c83a7)) (q (w 0x3a0c3308c7883bf 0x14f20f7c4bd1056 0xa7c32f42999236 0x176c39a8558853f) (w 0x2374218829e8583 0x218c2a9812d186e 0x176c2c684e307e6 0xd3c1d6820b0582))) (q (q (w 0x27cc4cc8be2853f 0xb8e271884d070e 0x3a2a17ec13d07a9 0x7ac50e43219b5a) (w 0x22a47618c350747 0x396c70988b30642 0xb042ed858d060a 0xfcc7eb83ad184a)) (q (w 0x1c143a9873b00fa 0x203c3838a5b196e 0x1dec2948235104a 0xa7c43f820b0386) (w 0x1aac45443d5915e 0x4f436b43218642 0x1aac69b88a9064e 0xc1419088b304ce)))) (q (q (q (w 0x30942ed858d09c6 0x1cec03e83f31fae 0x8d42fe8cb70e0a 0x21fc0e1877b0a52) (w 0xf5445c88af053e 0x8d61d6820b0582 0x25e445c83ad05c5 0xa7e1f985db0416)) (q (w 0x82c14f85fd0a51 0x21ac07189a0853f 0x2fa41e390a085c7 0x140c6c481508643) (w 0xf5622c800a82a3 0x5ea1ffc3c71505 0x65c431440f95a6 0x4b42074197906a))) (q (q (w 0x174c5548db0881f 0xdf43de88a8888f 0x3ec78c446386be 0x11a62c5869081f7) (w 0x11545198a950fad 0x1fcc57c86e6893f 0x1b9c70344a18b16 0x31341ea44b386ba)) (q (w 0x386402a8c03094e 0x186460c83bd1192 0x306c25984a100d6 0x2cac6b143d58b16) (w 0x1a942fc44a18b16 0x12ac0eb84550942 0x1b9c72a891119a2 0xe0c7028c551afe))))))) (q (q (q (q (q (q (w 0x12862c58005189a 0x2422c8c69182d 0x112c25344c38b16 0x12ce37384b309eb) (w 0x2c02a83e91831 0x12cc70c84a10986 0x2cfc0db40558b16 0x2e72261c58b167a)) (q (w 0x37346db849d173e 0x87c10d82210986 0x38642508009078a 0xf5402a858b0966) (w 0x7640d88b128437 0x197c710829d04ba 0x11645a48dd90cae 0x128402a821b0016))) (q (q (w 0xf542c584b31c32 0x22ac2878af280ab 0x1dc37641d9915a 0x36c252421b80fa) (w 0x69469f42219152 0xac415c8a40878b 0x49c009836e87ab 0x268408284b50072)) (q (w 0x127621d8e830ade 0x16d42cc838d0d39 0x130e2d786a28967 0x143614086610cb1) (w 0x13cc01c89c708a1 0x12c45668dc309da 0x3352228c43b0976 0xe341f8451d9ec6)))) (q (q (q (w 0x26ac0bd452999aa 0xe0c66842d585aa 0x21c3eb842e8ae3 0x15c2217c4070946) (w 0x24b2012c4a1004a 0xbd449644a19a2e 0x12b444684d511e2 0x16d66648ee88ae3)) (q (w 0x1b1a2e2c0f51341 0xa044e0865b0cc2 0x3d441087570e2e 0x71c37b45cb8662) (w 0x3d45b382d91e4e 0x176607a856e8ba7 0x179e400878302ad 0x2ffa30bc0f900a9))) (q (q (w 0x194e6f386398862 0x32da32bc1c300a5 0x223443c83391ab2 0x207c486882a8673) (w 0x1a460b98bd28d03 0x90200fc01f1c7d 0x3f047ba4241836a 0x6560ca85568d4b)) (q (w 0xbaa2abc1731959 0x3a840d981fb0556 0x22b4036805c83f7 0x17641a88b110c6) (w 0xd46b6893704fa 0x42dc45980510792 0x21e41a7844f0286 0x28c422a8987069a))))) (q (q (q (q (w 0x46442642ab889e 0x1aae43181199126 0xf24283844f1461 0x21c027805c8d97) (w 0xd3c01a90491bc2 0x1bae36588b30792 0x1c1440b86991161 0x45c65b8b1d14c2)) (q (w 0x14bc4ad884d1496 0x1424271856b0a62 0xd3c43183c90a06 0x1b2c45983471126) (w 0x22b40cc86ea8d33 0x6661a788630d32 0x23fa34cc3c91bc1 0x1b2e0cc804b0792))) (q (q (w 0x1d744b685731159 0x42dc08a88930622 0x29245258a0d0a12 0xd74241865b0502) (w 0x1bcc36583c907ce 0xd3c1a380090286 0x40520ccc1990556 0x2ecc82784ad18f6)) (q (w 0x22b44848da11972 0x22a4262880112da 0x6641e48415150e 0x37745ca42ab8832) (w 0x1a40258a270372 0x21e40cc80090556 0xf241a68cb71366 0x224c0cc85911162)))) (q (q (q (w 0x28c423a8da68557 0xaaa262c37d014e 0xaae0cc84c50f6e 0x2424589871729) (w 0x22b2365c1990792 0x226a375c4ad1972 0x1bce43588e31c46 0x1bca384ccd91b41)) (q (w 0x129c06d870901fe 0x1124400896d0dd6 0x28c42248d6b0456 0x22a42088419082a) (w 0xd1c1e482ab0d96 0x224c3d7884c81ff 0x10542fe88ad1172 0x2e540a187ab0e86))) (q (q (w 0xd3c2c784c50f6e 0x2420c80ff0f4a 0x18d207fc1990792 0x17dc70085fd049a) (w 0x20044fc88b10e06 0x21345878c2317c6 0x22cc44988b910c6 0x3fc1e4834d10f2)) (q (w 0x52402881151496 0x42da155c149216e 0x25435544c5869e 0xaac34c84c500d2) (w 0xd5c1b8842e8557 0xbe2217c3c91ad6 0x2e54217801b12a6 0x50c0cc83c90012)))))) (q (q (q (q (q (w 0x3fe1a380ff0556 0x140c00d89531375 0xf240048b950a0e 0x128a155c0ff0332) (w 0x367c4dd83710736 0x9f402e88b285f3 0x112485b8a31126e 0x163c7d582f909fa)) (q (w 0x6641e48035150e 0x21e41a380ff069e 0x176155804b0286 0x2e0420a90b71211) (w 0xb0c17585a31f56 0x1b5476a82bd2006 0x22a44e18143069e 0x101c62b84791cda))) (q (q (w 0x3fc27e801b130e 0xf240cc834700ba 0x26ea02ec2ab0096 0xaac025805d11fe) (w 0x1761a680ff0792 0x2b745298daf0dad 0x23fc52489bb0892 0x17402881430692)) (q (w 0x25c00283c9150e 0x224c621887e81ff 0xaae52581150333 0x50c02e834901fe) (w 0x189c31d82608587 0xa940d981b503ba 0x16342aa85f7132a 0x382c0638a0d07ce)))) (q (q (q (w 0x1440a180ff0586 0xd2447f8009000a 0x17404b83c9150e 0x3fe04b83c91bc2) (w 0x2a5a0eecea31351 0x283413e84fd08ea 0xf2404b88ff082e 0xaaa161c1430292)) (q (w 0x1efa175c14f0286 0xbac22783c31926 0x3d416d87a885d7 0x218c1a4c87f05b7) (w 0xd741f384fd0862 0x36041af88ff05d6 0x3fc1c4805d1152 0x4541e48005012e))) (q (q (w 0xbae0a18149216e 0x10be6708e6d0309 0x2f7c1f489c31985 0xbac52489bb085e) (w 0x3fc1e4809711fe 0x219c0ee42eb8292 0xd7c45481dd90c6 0x42dc08a83c91b02)) (q (w 0x3fc17582c30292 0x772161c14300ba 0x26ec76a827f082e 0x18ec12186ad0c4e) (w 0x2b7413088fd19fe 0x35b42d08abf07d2 0x42dc16187a50bee 0x22a46c0835f11fe))))) (q (q (q (q (w 0x4541e480970712 0x5240a7814300a2 0x378407f805d000a 0x221a04bc3c9012e) (w 0x21aa07fc88d14a2 0x65a0eec8791a2a 0x9fe34c8095010e 0x1d02161c9890e55)) (q (w 0x141c34c801b12a6 0xdc44542eb8792 0x188a01bc831111a 0x21c4417886d0386) (w 0x1a42ec442f90be 0x1a640438a31006e 0x11dc17588a904fe 0x1741e485070a06))) (q (q (w 0x221a01bc09710f2 0x1a6403480370bb2 0xbac45482c304fe 0x3684435403780ba) (w 0x9fc34c8095006e 0xf2428185090586 0x21ac518842e806f 0x11dc518442f90f2)) (q (w 0x13161e485070a06 0x87668987150439 0x3fc13485510c69 0x131410e8831111a) (w 0x10bc2fe88a910f2 0xdc02685f71ada 0x141c281850908ee 0xb0c1758009172a)))) (q (q (q (w 0x1a4043809504fe 0xf2402e80970d32 0x3fc51881dc81ff 0x2e5423b80371ada) (w 0xbac45485070a06 0x13404a827f0586 0xf240048699010e 0x26ba01bc09700ba)) (q (w 0x7dc41d8e0d00da 0x134585886a809b 0x10645888b8b05ba 0xa9406d81b513fe) (w 0x26542848a9f0502 0x33ac67f8b590a66 0xfa443f8e0b08aa 0x17dc76c858f15ba))) (q (q (w 0x1741e480090f4a 0x14408a809710f2 0x5240a7804b0286 0x1adc43a404d806e) (w 0x20f2043c86b108e 0x16441f854f1256 0x29244008703010e 0xd7c51880c70892)) (q (w 0x10545c588ff0712 0xf240028419080e 0x12c0a1811500ba 0x163401b8149029e) (w 0x16604b8879009a 0x1c0c07a887702f9 0x1634063898681ff 0x17401b814f009a)))))))) (q (q (q (q (q (q (q (w 0x1de430083b483ef 0x21f437c8e8d0ab2 0x32c4445888d137e 0x1c1c52d80f501da) (w 0xc9c17c86d684ff 0x3a3418988910bfa 0x222c4df8a0510fa 0x1c140a181151962)) (q (w 0x53c3838a5b196e 0x21e4026805d006e 0x37bc49542c3812e 0x39440e186f90b62) (w 0xb7673088a1113a 0x9fc45480e30585 0x2684381817d001e 0x138c1f981f71002))) (q (q (w 0x25c43c8115006a 0xdc0a7804d00b2 0x3c3be427f80ba 0x1bd439f878706d6) (w 0x8cc3cb82671152 0x1dec06382b10516 0x250c5f188010e76 0x21c410581c31cc2)) (q (w 0x217c437886d10c2 0x212a161c58d09c6 0x22a407a85050322 0x454161827f10fe) (w 0xd402e809710f2 0x7dc0a180590292 0x64601b814f009a 0xb74175c28f05b1)))) (q (q (q (w 0x227444f80790386 0x32dc3a98505018a 0x1a8217cc825101e 0x227c42b82651a72) (w 0x3c40bb82dd0152 0x64424582f901d6 0x20944d98705101e 0x21fc79c81f7196e)) (q (w 0x13402c82c304fe 0x21e402e803507e6 0x53c0a18115012e 0x22f201ac0370292) (w 0x13601b81490286 0x50c02684170e85 0x218a026c0370292 0x268202cc0370292))) (q (q (w 0x25c49b880101fe 0xd454388a9022a 0x17401b804b0792 0x215a07fc059009a) (w 0x38dc44588ef0b96 0x226c38f88a48323 0x255c3598191105a 0x324c241865b0502)) (q (w 0xf0c2d08509141a 0x3fc2278a491b6e 0x45404b88790012 0x101c47f814f0286) (w 0x1740258a871152 0xf246b68059009a 0x3fe01a803700a2 0x26fc43e8a431845))))) (q (q (q (q (w 0x26ec2188a5f05b6 0x25c43c80091492 0x101c1af88ff022a 0x2a1c4548059009a) (w 0x17402583c9006a 0x64601b814f01fe 0x21f444883311845 0x171443c89bf1092)) (q (w 0x50c08a80970322 0x22a402c804d029e 0x12c1e48035150e 0x1d5a0c8c05d006e) (w 0x214c44d88e1051a 0x24bc5ac85090aba 0x3d416d84311492 0x23fc0a78143022a))) (q (q (w 0x164026840706be 0x2b7454388a901fe 0xf240c880510bee 0x3fe01a80370096) (w 0x24e20b88770125 0x221c65986ad111d 0x23f467f80ff0126 0x17dc3ff85a115ba)) (q (w 0x13402c81910f4a 0xd454384071152 0xdc08a80510096 0xd61e4805d012e) (w 0xde01a8f510015 0x632025c4550a01 0x2eb466f404d946e 0x24944e386a880b3)))) (q (q (q (w 0x199202ec0ef0922 0x2d0441588010c86 0xbea049c2f501d2 0x25e58e877b0fda) (w 0x22bc4318d511069 0x53e2978bf081ff 0xc420c8c3b11a4d 0x22a20fbc30f007e)) (q (w 0x2f5c2ea427f894a 0x1ce445842c393b6 0xb762c58db685b7 0x96217cc50f0f25) (w 0x101c2d580690372 0x355a17dc51510f2 0x32fc40043318512 0x87c7ea43b186ca))) (q (q (w 0x51e07c8146843f 0xb521dac5950c91 0xa3417a82d581c6 0x77c74f851c8787) (w 0x15ca1e4c70312da 0xefa217c51112da 0x36821dfc33f17fa 0x20043c183f907b6)) (q (w 0x37606e86f687b7 0x122e455812d1125 0x4c1c686ed19a9 0x49c27483f707f2) (w 0x143c36743f783be 0x249c260871c8923 0x200438181df1ec6 0x14160718970898b)))))) (q (q (q (q (q (w 0xb62288c4d11039 0x4361468dfd021a 0xb1e16382bb0cb5 0x82610182091439) (w 0x1456422819d10b9 0x147642d819d1085 0x31ca0a0c1411099 0x410477b45338b16)) (q (w 0x36c16b454f8f42 0x3e247ca86488aa3 0x168679e81ae8b2b 0x286050833d0279) (w 0x12aa065c4590195 0x2c219ec4a91a5a 0x1e8428a43eb87d6 0x397c851851d0aee))) (q (q (w 0x63409d8c9909aa 0x168e23a84ad031e 0x16b4851892d116d 0x8448f85a909aa) (w 0x31b425685a30112 0x3f41c1833d0956 0x23722d1c34f000e 0x10c42e2c8010f46)) (q (w 0x115408a81891ae6 0x168c02a83830956 0xfb4642418981fa 0xe7c0d085708b97) (w 0x247c2d48c610b5a 0x8404d80a110f2 0x6341a783510112 0x140c785a30312)))) (q (q (q (w 0x861c18c6d01fa 0x2863eb852d1b75 0xe7c12a82010ffd 0x32dc4d980a118c2) (w 0x247c3eb8069031e 0x1a41a780a88143 0xe7c1a5809910f2 0x26cc2698a0d18c2)) (q (w 0x26443c80a1196e 0x247c0c7802318de 0x8e6dd80210112 0x21fc4498e611161) (w 0x63408a834b069e 0x3f4011835110f2 0x4ec7624099831e 0x2132054c0050143))) (q (q (w 0x2a40c4c835033a 0x2646798d73031a 0xd44010858f000a 0x63c07e80230696) (w 0x1f140508c988343 0x35cc04c8cf30342 0x8c0c683510696 0x3f4002818f0b1e)) (q (w 0x2a464c40238042 0x2246b9818d0f8a 0x2fd204cc18f01fa 0x17dc111823b036a) (w 0x10a403283e90b8a 0x10c423a8e8b12a6 0xd4400284a90956 0x326409d813d022a))))) (q (q (q (q (w 0x35cc0c6834b0f8a 0x8c07e8089031e 0x2f8c45840a18132 0x88c5fa85f7064e) (w 0xfa41f5824104f2 0x63c214835b00ca 0x2a64498c9910f2 0x196c1408a67115d)) (q (w 0x144458f90a308fe 0x68665b87530896 0xde40d08e8b0151 0x4f404c80a1003a) (w 0x1f1408a8c990276 0xd2c0c6887f1ae6 0x63c044834f06a2 0x8c01080fd000a))) (q (q (w 0x3f5c4d888ae803b 0xe7c010834f10fe 0x1f645fc8c6110f2 0x63c48f802301fa) (w 0x65a00ec351003a 0x8645d90b7175a 0x4fc27f401d803a 0x3e46eb402388ae)) (q (w 0x145440c851c8133 0x26244408e5f185a 0x15fc284852b15ce 0x3a9400540a1831e) (w 0x26400e80a10fae 0x2acc5258ab31a06 0x28600e899b1a06 0x20d2054c01d1335)))) (q (q (q (w 0x21340ce81a19cbe 0x28422480a91d62 0x7400540a1831e 0x67601080990153) (w 0x12f41768bef14e9 0x10a211dc28d1cba 0x3f9c21885c7130a 0x29d4176823b0d6a)) (q (w 0x14e406c423b9cba 0x70c457823b072e 0x32dc3a9810d0372 0x21e448f880d01b6) (w 0x8ee01a818f06a2 0x8ec0258dbf0a71 0x674449834f10fe 0x28464c80210142))) (q (q (w 0x74010899b0042 0x89411c80608143 0x4e4042805f00ae 0x6761408a6480af) (w 0x22ac45883fd114d 0x2a112c4ab06be 0x20043c18225089a 0x63403480a1003a)) (q (w 0x326400e8981031e 0x185c153816a844b 0x34c0688947153e 0x2c1e28137089a) (w 0x740c78a19044a 0x3461ad8c99069e 0x22bc6428fe70f8d 0x3bdc0e18a7905da))))))) (q (q (w 0xd6c43f810d051a 0xafc243865a844b 0x89409e844b149a 0x36c4498cb70ea6) (w 0x4e4406805f10f2 0x284068800906a2 0x1a02068cc99069e 0x144485188b70996)) (q (w 0x70c42c88ae844b 0x1d4c112810d0372 0x224c1a88879196e 0x21fc06d801b1432) (w 0x34404888ad069e 0x44b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(13,14161666199),(14,14429511713),(15,8154442781860782784658),(16,14429700129),(17,8117553798961654112403),(18,1058472920454586482),(19,132506923581645),(22,66499000275189672045895722),(24,53198934889708114599313542),(25,12987016787981636984849),(26,14698537099),(27,1058466873409659014),(34,16175079629),(36,34760565182894980355907613),(37,990912328974418034),(38,71032730551344142352498827),(39,129207314276466),(41,1396182410777255974),(42,1058472920454709362),(43,4746584031251832972515985685880971),(44,8301854575723191345291),(45,1139534415279677585),(46,826973266125254944300972040215),(48,6494033124651959435403),(49,626470204061668936626499461265),(51,995413179554685074),(53,1058472921126355058),(65,23575750664013640577925126),(67,9298167906338032844830),(69,963884131992879242),(71,1013428124262735905),(73,544998782736719927),(75,34156139364758386114945066),(76,120410952949907),(78,968387731083411591),(80,120410953170977),(83,127008090284239),(84,118207299010593),(85,65590129379347033610133647),(86,8117414166479464726673),(87,9335174025161289031864),(95,8117414157133615882380),(98,17044175241230),(99,8338914727845095194738),(100,9187518998982025461928),(101,1098996516981465202),(102,121510397894811),(103,103367400792108542871592982),(104,554662125221895468661708300321),(107,353),(108,66498926686395956645208203),(110,1823974893058867206),(111,1139534415279661201),(115,1504330933032574990),(125,8523382168583600005267),(127,12323460956023358677071),(128,968389382498607239),(129,282281462117727569246406565910),(130,47834259308566),(131,117659959279767),(132,76473745564589931191795826),(133,13577312604388663763017),(134,11437499272096353927201),(135,1121523315238363340),(140,837755294745616398),(142,586849774873455586068528357398),(143,76473745082632744527659063),(144,1139547609688113266),(145,139104395567159),(153,442414),(154,27202970889757340920266758),(158,995415378846400626),(160,47152719195987748139262007),(162,1013430325232271517),(163,1040451924875534483),(165,15033139232),(166,767611684168065468537604784168),(167,9335137998014946959541),(168,66499000662538279307149450),(169,8523409193480435769459),(170,66196436693304502038814734),(171,100948663637102303597707278),(175,1121528813870309583),(177,1139543211641249949),(179,8670879544034477555811),(183,1139547609418842205),(184,75264524664630714949877934),(189,1288047087694594070),(190,1288047087694594062),(191,1288047087694561294),(192,1288046537603203086),(194,9335174030109896728734),(196,10470162465),(197,1139547602573566041),(200,13355924648407215857675),(201,16175079440),(202,53332421107741),(203,10604380193),(204,837769593967050778),(205,767549120744280908782603853851),(206,806203161198420015),(207,8855364982672240377944),(208,15101231120),(209,14905446625006609326090),(212,8892389116448593272946),(214,391858252256043039),(215,222104838832168),(222,1013430876934234269),(223,13208413748962376736809),(231,69823804974949733793865862),(233,75264155639666801374576808),(236,67707889241833708584173594),(237,1035929631336022183),(238,39881505382408466216133134021791768608),(239,10551947481160811274251),(247,616528899539132577154924429334),(251,1414163272303001611),(253,5030631863351263253268440619827315),(254,15637487750),(255,8671010155020405497970),(260,17833574512392270791196678),(264,71032915284523648158122098),(269,1751943688910684175),(270,29319845718407726342856718),(271,1062978719373975691),(272,1040445322906222615),(274,554662125221805381825217044513),(275,11437499272096353927190),(277,123155772473377),(282,8485984209099603533871),(289,129206173704365),(290,623988277582909994478114914452),(292,16644292705),(309,4132304886632550826000),(310,9187564043225642967215),(315,7505070978810781734718419558088734),(316,131953543487662),(317,1121523315909517519),(318,15101231311),(319,1040445323443552342),(321,37783101309035419481268255),(324,2515303550009019421672902249234470),(329,17531416866987303042629638),(331,6287829244992428595538186706436102),(332,10588994101595125514272),(333,102816485367922),(334,99517816004722),(335,5755866086190589894703),(336,100617327632498),(337,102816350888050),(340,71032915266509249380204658),(341,9297996782746333306995),(351,544749839051600474697813344396),(352,1035891143395065898),(353,626472924366146531821647741042),(354,9663946783),(355,115461137539186),(356,123709622509775),(357,136904768463029),(362,2066283061724913590298),(365,128655343083563),(366,71032915243979706371031154),(367,1013431426891366433),(368,71032915284528045936205938),(369,8264852966543253045274),(370,76473450461724046782029938),(372,23021416407076794149391889443272594995096633622642),(373,11437499269896189689875),(379,4612231016112022298681),(380,309519770017737215563647942678),(381,747785607533313108377456795690),(382,76473745654661374050680946),(384,626472924366164547869290889416),(385,120410080493651),(397,67707889642668919229775894),(398,9335174026812032729202),(400,9298240006267967594703),(401,9187564045424867795058),(408,307043890308155370335036063782),(410,12618036865563303231567),(412,72544035498902454085812246),(413,14831853600),(414,8043748798918967836787),(416,132503030833198),(420,55009334895268107410202650),(426,9335174030110903435433),(432,1139534415279677597),(439,30830486416546749686562822),(451,119857236893723),(452,8486466158039661658246),(457,1121520566727778418),(460,75264635318065312367788238),(463,131951059410991),(464,9187577550176570228920),(465,31736221446968253834412038),(466,1504258906229694478),(472,463918595677175822),(474,111829918476949987696984103),(475,32039633624114613744893962),(479,1139543210299138205),(481,36574249060222102464094234),(482,5866771763054372855950),(484,71282305685716634040921000708099268631),(487,128657491869899),(489,1053968764427460658),(490,517963990765641781),(491,14228750535),(492,127008425828559),(493,436892599731879950),(502,1139547608681250930),(503,1139543211977146528),(504,58829979639878),(506,856757880895007686586643243027),(507,55501069833355360575853292354145607707),(508,183623744045070),(509,183623744012302),(511,8670956121173276180594),(512,1044962122311319758),(514,71032730763038616022532234),(516,1040455223410811022),(519,27505276271257128777539606),(535,1932097572563058717),(538,34759827421229969580310534),(540,777500097263769103972054827067),(542,826978101976098343806891646990),(544,1540297598853333023),(547,626472924144758580237777051762),(549,118211795902578),(551,120410819158130),(552,471006293541859169428238257925715126272006),(553,117112149532786),(554,120410953375858),(556,118211661160562),(557,120410684416114),(558,563012631691485213),(560,963886882650996851),(561,8523328116583991533599),(562,1121520566324584562),(564,76171477279255116050219122),(574,1008927827130237128),(578,56826155070416369027793036),(581,119859249930267),(584,4612231017211466883163),(585,1062178850905948235338357096462),(586,4766908538978287230469930816168050),(587,1540279456911474710),(588,1540279456911376406),(589,1540278906820018198),(590,2332729673507765141262236626706454),(591,8670983145520625279090),(592,8523287566047618203704),(594,1040449725315334286),(601,113652235457531251960594505),(606,63779392602162),(609,13872496541113814548536),(610,20106541055307373028807192243696033815),(612,1121523865061081256),(614,71335294236808805858263178),(620,10551893420373029634070),(624,50583642456090),(630,1558296054712647754),(631,86445059002895915083579447),(632,1558296054712582170),(633,1558295504352788506),(634,972895731307430002),(636,12470512455318239862802),(642,355814610286411807),(646,124252666609715),(656,1139543212648104124),(658,63140865400600210088290008187105935388),(660,117269752542751101043810383),(665,71032952232041246404968562),(668,121510733349021),(670,12987070831177367224352),(671,75264635322574959376261330),(673,12987052816778924843040),(678,124259378307186),(679,6288079354822128305727094372368439),(680,1396198901371297830),(681,8486430115495793778730),(683,62266542601536204991356950),(684,58830449360938),(685,67797402372312750923445173886997069834),(686,3579082699059637731350),(687,563013732679901244),(688,886401642377635721902182293551),(689,123159598186640),(690,10552465399517012033567),(691,76473745564587181741637746),(692,355801964828901393),(694,193520556802136),(695,17594266599438),(697,193520556802080),(698,16926990841650492131688462),(699,1139534415347245171),(700,299615645461810701747874029590),(701,104576326557677776622018591),(709,129208120270962),(711,15436898419),(712,15705333875),(714,4126059831970073725397927969633190445918314540),(715,59848248285538505636569102),(720,37782510950181812616658984),(730,43435407302687),(733,13577348635934796931113),(734,297137346941367964621597106216),(741,9335174016915689930866),(742,119857237205024),(743,104576326593708772664172570),(744,1085494518957547689),(745,51509958133631061579194132508788801546),(746,8855486620552029077654),(747,4169428061659701960721),(748,391843406298734606),(755,3357699280767509741582),(762,8670987641972487217325),(764,9187577556224219463794),(773,1540347076943732758),(774,33853944816855327812714540),(775,52592516170115938961801238),(778,1058459717925560335),(779,8671010164365583343730),(782,1058458625931321514),(786,623997044324487282064853745838),(789,9335174029561348718773),(791,202317723697256),(792,1657386792527921200),(793,9335174024612942643314),(794,202317723697200),(795,202317723664432),(796,1666456670857748530),(799,1139543212715417714),(800,13208904641871515934767),(802,97863179329587),(805,139103052914721),(807,134705409843314),(808,104576031409769848825667615),(809,61481480574048798025138995563043119154),(810,626472924366146531271154008233),(811,11437526317885521584175),(812,134155586650226),(813,134154512908402),(814,1099002567986659442),(815,124258908258418),(822,571966081251154743316013768764),(823,2515296122368783587787465577086982),(827,139104933027954),(828,136905641074802),(829,136905640812658),(830,139104664330354),(831,139104664068210),(832,63473070155292609173970966),(837,9335169523759611019379),(838,626472622134709627167352127603),(839,1135041810500321395),(840,981886983817388059),(842,13208949747138566045766),(846,1693419988130267224),(847,1693419988130267192),(849,1693419987324829752),(850,1121528813467205789),(851,2170366398229017461856369264246802),(852,1837521980254511180),(859,68725986557981),(863,37783175023969513712836634),(865,1711436585663037532),(866,1711436585663037500),(867,1711436585662906428),(868,1711436585126035516),(870,463919145969901590),(871,563016481593196636),(878,9335110970919221928151),(879,1017933926738837618),(880,62128917250080),(881,4612194957624229470234),(882,708172734500929640585205383199),(883,1058472920589369458),(884,66526963794007),(886,213856219643910),(887,13651153631026661179442),(888,216055242899462),(890,213308745809960),(891,222652312666118),(892,224851335921670),(893,224853617901608),(894,1121528813467689120),(895,3449143),(896,972895731240755350),(897,3514655),(898,3547451),(899,416),(902,8120967200),(904,846816880043695580120248672326),(905,15032655903),(906,3383583),(908,67133519155187911042231414372339908647),(910,213310893555784),(912,136903090692231),(913,1139543211977171104),(914,220455571390504),(915,3187043),(916,623997044324473768516387455091),(918,18943669410329915171187442776304508942),(919,162179173138438),(920,3350823),(922,128658296430691),(923,136904298930380),(925,463901001343385614),(927,17833685210871661313736710),(930,1040445326933483655),(932,118211594494102),(933,517946396431958042),(934,1044953869195321459),(935,139100906021032),(936,1049465163591639087),(937,3547447),(938,1585329197751664672),(940,28723617905),(941,34759864332729216101974071),(943,1693419988130209847),(946,15906717873),(947,4612231017210392829981),(948,195168951697480),(949,3285347),(950,3318099),(951,222656742391880),(952,224306009833544),(953,299610809242095478857383075846),(955,9335174030111171772494),(957,26391433527334),(959,1139539913509404845),(961,3514703),(962,409860003831472142),(965,3318109),(968,1058470171138973835),(969,284755528881373903497283764246),(971,3514711),(972,1585399025262854176),(973,355810211233259546),(974,8117553791803418992662),(975,1139543212648259791),(976,563016481593032760),(977,3514715),(979,120960977133715),(980,10551929453568162258970),(984,542278793642921171429886263318),(986,409860005374984223),(989,563003285842886688),(990,396364600662482975),(995,1080982672120594589),(996,1058466322848489614),(997,1139543212648005808),(998,9298240006267967348906),(1002,1010267275345448851108805279782),(1003,123709622509772),(1004,1013428127551111282),(1007,1035951070201561121),(1008,1139540462862172328),(1009,9298276037814301646908),(1010,8892366595151854493810),(1012,37480832969660159670714408),(1013,1824024375511933004),(1015,68727060914224),(1016,68727060914280),(1019,37783212025555599678210098),(1020,66194370657973198062354454),(1021,1121520015696437393),(1022,12618554848791562485782),(1024,428),(1028,1139547611097440334),(1030,716158662482206859),(1031,3449191),(1034,11585118278274758623261),(1036,563016481593065532),(1039,66528238829624),(1040,10551803340134145040406),(1041,9298167939323515895838),(1042,420),(1043,424),(1044,4243215057748501389391),(1045,30790016974870),(1046,9150593984536695742522),(1051,927828394320977935),(1063,1139514622124212257),(1064,66526292402226),(1066,1139543211977138336),(1075,117659959279639),(1085,1540347076943732806),(1089,117659958239255),(1090,8043618185727237677083),(1099,981871590654828571),(1114,9335038905074752634913),(1117,15033679905),(1118,123155906789409),(1121,409868250168680467),(1123,8043744286519219970071),(1129,9150593986729276547159),(1134,12766200861180406939674),(1135,9298276029017134923869),(1146,100957481266341228218777670),(1147,986407080079966322),(1148,94909310897861870236352559),(1149,1504255607157899334),(1150,1058466323519627468),(1152,7969961829223347151006),(1153,9298280537014675341427),(1154,11142342353119804121105),(1155,3383655),(1156,136354474942496),(1157,6420237140058287759494),(1159,8264979067335235330075),(1160,1058473471284658290),(1161,9335174030111171895410),(1162,3579064684661128249366),(1163,9187564043224904753297),(1164,544999334170386520),(1166,4612122900030191558685),(1167,15033565217),(1168,3088695),(1171,6510280736),(1172,3481959),(1173,517972787932479526),(1174,66527433523256),(1175,1058466873409683663),(1176,9150666051479267770566),(1177,14564360395),(1178,833263249520951440),(1179,14228775057),(1180,3547423),(1181,129758144512043),(1182,38386042735230309766337391595998986354),(1183,11142297321521979711530),(1184,9187564043225575850098),(1185,32438948806682),(1186,12214525975),(1188,37782510941182860168790047),(1190,11142315338119512449038),(1191,842271545871089778),(1192,14020088512500382261301),(1196,139104596893867),(1197,121504357154906),(1198,16175079636),(1199,1013430877135569050),(1200,69823804979453883109982376),(1201,1139547609016713330),(1202,75264635367613152391233704),(1203,13356357008817132494946),(1204,183631797149710),(1205,1139534415279685789),(1206,3514721),(1207,1121528813870301368),(1208,355810211233259542),(1209,1657386792527667271),(1210,1540297598853234743),(1213,3416379),(1214,1540284404713701431),(1215,76171182126839191989338268),(1217,3099395317540793450536),(1218,120410617782426),(1220,123709890977999),(1221,139103322218696),(1222,113813212414094),(1223,1139531116141191322),(1224,3481903),(1227,123709823721632),(1229,120407194820742),(1230,777500097263769101223275757627),(1231,2810167),(1232,17594266632214),(1233,9335065931624279081170),(1234,3449175),(1235,8523364152535823220878),(1238,139104060383445),(1240,463901001410535438),(1241,3547439),(1242,15101190160),(1243,111834272426527470155358258),(1245,139103053766856),(1246,9150593984536427307062),(1248,3416445),(1249,9335038907277064642675),(1250,1139547609419415666),(1251,1504253408134668358),(1252,8892371096552592826482),(1254,1139547610090455154),(1256,34155733468823776454246414),(1257,139104395993309),(1258,3416411),(1259,826975986208353579166975197254),(1260,1040455772226838663),(1261,1139547610493419634),(1262,8080642292017880490119),(1263,1139547609620979900),(1264,1139531116678127770),(1265,76473598008652290116026483),(1266,1085494517078286505),(1267,9187514494833447780466),(1268,9335133493865563725938),(1269,1139531116543623282),(1270,990912328639283339),(1271,13208413754460270542886),(1272,8633787858466026315806),(1274,972895731307700371),(1275,371),(1276,3481969),(1277,36573880323514957748928556),(1278,9335174026810422042738),(1281,1414190210337841178),(1283,3449203),(1286,123709890977992),(1288,63779392733266),(1289,986406530055766216),(1290,5050894460773731803735194545209366),(1291,1053968764359983142),(1292,118208171532426),(1294,1918659564040838266886),(1295,32340684347767820887670790),(1296,13208332681418425950255),(1297,9298275992726473170974),(1298,3416435),(1299,11142315338119445266446),(1301,544992735355396134),(1302,1139547610090717298),(1303,9335169526510470668403),(1304,16174973135),(1305,8670960626972531286130),(1306,76473745654669071705899190),(1307,129207784136843),(1308,1058466322848465038),(1309,75264155635162102235725938),(1311,1139543212648317098),(1312,522480784801194034),(1314,8458391237142673787398800298926106),(1315,1139544862318485724),(1316,1139531116342493384),(1317,138550948626493),(1318,8117283551094550700171),(1319,3481963),(1320,1585329197751697440),(1321,139104060407989),(1322,109411771653779054783848495),(1323,8670987648570161209459),(1324,139104597278829),(1325,3416427),(1326,118761685925911),(1328,563012083009683516),(1329,13893181585),(1330,481918149437308975),(1333,34457559077345613054541842),(1334,1058466323049865370),(1335,53332421566495),(1336,4612203994514123972650),(1337,8486470661086043594866),(1339,563013732679901276),(1340,136351656067094),(1341,1013430876934234267),(1342,48384350765078),(1343,1302582),(1344,8302003220902328230038),(1346,13577884581334025592879),(1348,15101231182),(1349,1058469622188712090),(1350,12281913441),(1351,968390482010407111),(1352,1013431426891849943),(1353,508960090314432543),(1354,1058469622188753101),(1357,927837191353401366),(1358,1049459124130234482),(1361,1121515066820534441),(1362,1302574),(1365,977398780709625990),(1366,1139539913039519898),(1368,1017933926604423282),(1370,1139544861244612796),(1371,136905573990569),(1372,118209782145162),(1373,309514329630174494103362068497),(1374,12323415953562860642318),(1376,27506272503542194532073478),(1377,8523382168580378509426),(1378,74962256293718162582790279),(1380,481935743771099215),(1381,563003285842837578),(1383,15503794342),(1386,1121520016703504534),(1387,8634067138824709456076),(1389,9335174018562608398450),(1390,1067469673812541582),(1392,7505387883296789250697935456788507),(1393,13356005721448725102666),(1394,3579064714900315308054),(1396,32989308665882),(1397,14020088509751536082989),(1398,1288061932712222749),(1399,1040449725517127830),(1400,12765709902292852490266),(1402,66526963761184),(1403,32039412254177976394047494),(1404,1139539913509396685),(1405,1139539913509298381),(1406,1585335794821423189),(1407,183632065585222),(1408,26296202859679909463449626),(1411,193520556761120),(1412,409860003831472150),(1413,66526963793952),(1414,86441553801710807428620317),(1415,28455182449),(1418,563012083009732650),(1419,940939013525403961419945697309),(1420,1058459725509836934),(1421,37781108826483329887191071),(1422,413),(1423,118761685926023),(1424,508960090381549647),(1425,124259109585010),(1426,623994324019996184319509495980),(1427,8486475169637500305608),(1428,118211593576519),(1430,75264635363109005894017224),(1431,12766200861180743499802),(1432,931043344219167655751412547668),(1433,981884780364947479),(1435,13208413754460270772294),(1436,1121523315976634537),(1438,1121523315976364201),(1439,1121520564311597170),(1445,1040455772629491847),(1446,1121530463808970968),(1448,1139547610761887858),(1450,9335137998015014060238),(1451,12765561280205473407007),(1455,9335110967620082966728),(1456,891425031574052344718489616454),(1458,3579064684661128249358),(1459,11437373169657520209951),(1460,106394770294026689950515216),(1462,1139540463198052466),(1463,1139544861982859464),(1464,76473561187229983072297136),(1465,12322888965331752706122),(1466,1121523865665241272),(1467,8043708259925788590112),(1469,10551893412126692425745),(1470,1139534415279669281),(1471,1139544862251368668),(1472,9335151511563212128460),(1473,29319734988390493440786438),(1474,1842020078430904330),(1475,86441553765684210439544854),(1476,26297235985448724523532298),(1478,517964540790104090),(1479,195164521971718),(1480,896306371617738378730550288463),(1482,8080637785666051260531),(1483,827035228664883611583922954254),(1484,720663361888641039),(1485,1058470170803470504),(1488,916142128071627735384957280306),(1489,120960976576539),(1490,1013430327111688306),(1491,9187537018878160076914),(1492,626464158805286995980201558130),(1493,136904298438801),(1494,123709487816849),(1495,34759974995184208725999622),(1497,9298280541963484373107),(1498,12618090910408099020857),(1499,9298240006267967611082),(1501,9298240006267967471818),(1502,827030392408698226813874462737),(1503,1540284404713799735),(1505,1666466567536140370),(1506,9335156015162772258989),(1509,3911169165215450349574),(1511,1504261105521385486),(1512,1058466322848006215),(1514,9335174025712856998109),(1515,1139547609419292786),(1516,53332421484576),(1517,13577366650333239771233),(1518,1058472916428152946),(1519,76473745650166570851860680),(1521,481918149437284378),(1522,9335137998015349252265),(1523,896337203100432245440337813611),(1526,118761684885527),(1529,9335169523761758765171),(1531,837756402579759239),(1533,179771359182854),(1534,139103053611165),(1536,86867525984283),(1537,136354476007629),(1538,614090803705659092327314899015),(1539,1053962166820683855),(1540,114852565094406983399596124),(1542,1085494518957662409),(1544,8523377665534265466995),(1545,1121523315976626377),(1547,76171477279255118197964914),(1549,1139534964968824946),(1550,1139534962686836850),(1552,69823768099480934096117875),(1553,32989308600346),(1554,3800385095994014294027),(1555,1058466873409265803),(1556,1058466873409249419),(1557,1139514621117661341),(1559,37480131907821365445066780),(1560,222108463186019),(1561,1085496717980950733),(1562,11437373171306787553299),(1564,986406530055225478),(1565,7464233779847732975262145941504072),(1566,118207567044679),(1567,1630361895557636173),(1568,198465338834984),(1569,517946946456313882),(1570,1612345298024603689),(1571,127008761258150),(1573,1121523314097250473),(1575,16174932173),(1576,14430126281),(1577,1139534963089514610),(1580,8670983144970533838963),(1581,1845914700889494800027447644577810),(1582,37783396492986988374745143),(1583,1657393389933232205),(1584,1085491220020125856),(1585,119861197480051),(1586,1666466566462398514),(1587,120960977158219),(1589,1139527816330846322),(1590,1040450275608092807),(1593,8560329705972183711912),(1594,1139544862318362829),(1595,1121523315238314134),(1597,76171514199764863649734771),(1598,75264524660127114651353202),(1599,120960977551443),(1600,12618090908207934595091),(1602,136903762043084),(1603,71032730754029767500349595),(1604,1121523315976560841),(1606,8560329705974532849870),(1607,9298280537015010918515),(1608,76171514199764863985320051),(1609,1810649),(1610,75264635300050911911919730),(1611,2454453841690544221455374980022290),(1612,15033663521),(1613,1139539913106604205),(1614,990912325082046578),(1615,9187564043226314375342),(1616,1139547610493149365),(1617,1139547609687875765),(1618,1139539913039519931),(1619,138555176853619),(1620,56831271429371022594851252093531553823),(1623,111229698818183583327068231),(1624,8634112154473641828406),(1625,66526963752992),(1626,91277847448039477437923375),(1627,432),(1628,193520556769312),(1630,139100905865373),(1632,1017933924591100018),(1634,139104597278893),(1635,94909975052706117683920943),(1637,16644497505),(1638,130306826453197),(1639,9335174018015335997554),(1640,1058472919313989746),(1641,123159866687693),(1642,1747449987975569480),(1643,544757696257681158551681245323),(1645,1121511768487010418),(1649,1585320401255989325),(1651,623994324019996184869802205299),(1652,1044962122311327951),(1654,8302021239149329752179),(1655,9335110971468507898056),(1656,972895731307503763),(1657,8670987639222433071242),(1658,9335174029561080512725),(1659,76473745650164371560169672),(1662,1139547611365736648),(1663,1103511116020621519),(1664,37782879731931553494065183),(1665,1139534415481421978),(1666,9335174027361318961352),(1667,986399382491603098),(1668,13651153627726985224245),(1669,76473708734155476956676211),(1670,9187460451637516640371),(1671,14020088512500852293692),(1672,9150593953743793029150),(1673,10551929453568162258958),(1678,972895727683526770),(1679,1139543212648243404),(1680,86441553801713007995387935),(1681,851282596369686674),(1682,113812742193227),(1684,1040455772629557383),(1685,1044962121035997319),(1687,75264155635160452833616006),(1688,70730462468694406227099762),(1690,9150666051479267909830),(1691,6368825186185023938097789209231366),(1693,1139547609755197624),(1694,12618090910408166268950),(1696,1504255607157899278),(1697,1040455773166362759),(1698,9298280541962477576307),(1699,9187491979034602586227),(1701,1139547609419415733),(1702,9335174015815440072885),(1703,1139547611298889960),(1705,109416273159295822887477290),(1706,10603651095),(1707,517973337956999210),(1709,136904298930383),(1710,4612231017210795745367),(1711,12765556771658379026443),(1712,9335151511563211866289),(1715,116009685147786),(1719,14020088505352482938909),(1721,968387729405624455),(1722,1842004685268148230),(1724,123709890822301),(1725,1433654),(1729,981904030141407378),(1730,53332488683552),(1731,139102986346675),(1732,120960977551507),(1733,1139544860908757149),(1734,136905372737753),(1735,1044962122311000233),(1736,1117027412326662344),(1738,128107668996300),(1739,71032915275520298536501362),(1740,13355929156954645700650),(1742,9335038901779036323954),(1744,6510313504),(1745,1139531116342476954),(1748,1139547610761625714),(1749,1121523865061097589),(1752,1139547610493157490),(1754,9150670557278186627245),(1756,1008919579853389968),(1757,981902925864427635),(1758,98416425255046),(1759,120410953293938),(1762,1139547609687883890),(1763,8338910223695174844530),(1764,9335174026812368273522),(1765,202317723312173),(1766,8523413684433464967302),(1767,8043748803866770071667),(1768,1085490669390921744),(1769,9187537021625127215218),(1770,581901340000777810079152406642),(1774,1040455773166624934),(1775,1612398074918617126),(1776,986402131404865678),(1777,69823546729544850863652978),(1778,1139528917520367730),(1779,69823804979453883109982342),(1780,1666447868322136114),(1781,616562451916671906465533198450),(1782,626472622171607639805522198643),(1784,111829918476942290041921591),(1785,581898014790542441863391010931),(1786,129204025663563),(1787,72543814313632103021019278),(1789,68312278770055771986509938),(1790,11437499272096421175334),(1791,977399330801049742),(1792,10551803340134145040398),(1793,8634067138824910782578),(1794,127008760782983),(1796,1139531115805270173),(1797,990912328974811250),(1799,1585320401255899168),(1800,1121528813870399654),(1801,11585118260682304167978),(1802,1013428677307007133),(1803,1040450824827379878),(1805,76473745587107379573063794),(1806,12617969311018801094687),(1807,123155906691105),(1808,1058473471284396146),(1811,26296202859679909463449614),(1812,1657386792527921249),(1814,113260301246479),(1815,164378196393990),(1816,3039585),(1817,1139539363686375538),(1818,1121528813870391410),(1819,481917599077490714),(1820,157786428866592),(1821,15033106464),(1823,995415378779332754),(1824,1139539913509134509),(1825,1139539913509036205),(1826,1139543212648366256),(1827,4237642543515028428393852329292736487647207468),(1828,1139543212648112304),(1829,4243233067197262110767),(1830,12987016787981905813536),(1833,8634112154473709068347),(1835,127008760971369),(1836,108207494967663784778072111),(1838,517946396499173398),(1839,15101231249),(1840,4243233054552609906714),(1841,7748434218219788238904),(1842,121502545149984),(1843,4612231017210728374301),(1844,1085496717980590253),(1845,8486430102296889712670),(1846,8117553800061971415155),(1847,13577348635934797389872),(1848,963886882651021427),(1849,123709756268701),(1850,16175079625),(1851,1121528814205984944),(1852,8597223194671640666322),(1854,1139547610761617589),(1855,1896078671618916402),(1856,1139547609419653289),(1857,517963990832963606),(1858,1139544862318485692),(1859,1139547610761887925),(1860,12765628834750780792858),(1861,16174973073),(1862,13355929156955920621615),(1864,104576326557677773400432651),(1866,1121523315976298665),(1867,9335043413626007961714),(1869,139104060145757),(1870,1121524415823773900),(1871,12987052816778052313120),(1872,136355549880488),(1875,131955691208848),(1876,8597218685024632193230),(1877,1085491215857999887),(1878,1135011022027235487),(1879,1139539913106628796),(1880,1013430323420307610),(1881,7600878300365559554063),(1882,1135011022429913265),(1884,16980320444),(1886,78617229123606),(1887,1058466322848104590),(1889,108202698242195238399959087),(1891,85214298890262),(1893,9150666051479267508390),(1894,9298276032309361516649),(1895,8707921672960638042284),(1897,9298240006267967209642),(1898,9335151500564874297500),(1899,1062942976655351883),(1900,8671005660219421343883),(1902,68725987041312),(1903,563014282167197728),(1905,9150404784419448447030),(1910,12618117945200271351830),(1915,11437499272096421175318),(1916,12987052816778924777545),(1921,75264524642109965081100456),(1925,9150593969137224466464),(1928,963872585442344983),(1929,28110587807869520008265734),(1931,11142090152090762821673),(1934,11437373169657520111647),(1939,1819518574713471015),(1943,12765628834200420605963),(1944,1080965627274182828),(1945,109412398870107956040917039),(1947,9187564045425672847533),(1949,1135026959375073312),(1950,1824026575072108616),(1951,9298240006267967193133),(1952,1837537373954220104),(1953,1058470171944239243),(1957,1842038771873669164),(1960,1058466873409659027),(1961,1751932692720738310),(1962,1121530463808970936),(1965,1139539912234213546),(1969,1751930493697449994),(1970,792729752825872427),(1972,37782510941167465194053654),(1975,109412398870107956041179215),(1976,1950076232918024206),(1977,921139219441970303187357696050),(1978,1121528813467697312),(1979,1139543212648267893),(1983,13872496542763753201720),(1985,1121528813869506649),(1986,891425031574052344718489354278),(1987,1058466322848104531),(1988,11437526291494759424041),(1990,17833574498879822037737478),(1992,9150666051479267893455),(1993,1121528813869989997),(1995,1139547611366039759),(1997,8195009592078595304595239553302568),(1999,1823983689688825871),(2000,950361788171845811),(2005,8670987648569691291822),(2006,11585037196439035723823),(2009,111829881547431942942285874),(2013,86441553765684210439553055),(2016,132506252451997),(2017,108202661326189092844003375),(2018,1121528813870096557),(2021,1540284404713799750),(2022,11585118260681968443421),(2027,113259361722383),(2033,138546586230899),(2035,1121528813870317752),(2039,284752505349182113926925770781),(2041,111829881506892948957519927),(2043,1824007880823758854),(2044,91277847339953085911261201),(2045,98967926169768),(2046,108203104088588605979025455),(2048,708177872841491411418101317646),(2053,76473450479738993033724076),(2054,8671005666816961405067),(2055,9298140900131283918875),(2056,1135030266232520916),(2057,12765664862997775466522),(2059,18943669410329915909079727572120764447),(2060,1139547609688113333),(2062,1058470170803527819),(2063,14905478146905801613352),(2066,963872581348958266),(2068,10603995169),(2070,132503030800430),(2071,1121530463808970977),(2074,1139544860908814445),(2075,945838393240854617),(2076,1058470171944280203),(2078,1139531116342124698),(2079,32039633624114613744893967),(2084,1499182),(2085,76473450479738993235148974),(2086,126458200178759),(2087,138548934877277),(2089,851282596570955932),(2097,1139544861915750605),(2107,8302021240799134081227),(2111,1040449725517127703),(2112,1531950),(2113,1121523865061081225),(2119,75264524642109967363121334),(2124,128656686538890),(2127,8671010166567827783815),(2129,16644489273),(2134,12765561280206010277919),(2139,10604478497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2537134 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89440683c50015 0x326400e80d10122 0x89609c8cd681a3 0x89409e864b2021) (w 0x22c211dc18f1432 0x21e4120c28d14ca 0x2fc1a88327099a 0x21fc00e800b031e)) (q (w 0x2a2153c80d069e 0x19b445c4379901a 0x30445888a712c6 0xc9c26688ab1806) (w 0x1164539835102d2 0x4dc05f88b31a3a 0xfa444982a706f2 0x1941f383e11d16))) (q (q (w 0x24dc11d880d031e 0x19664c80a101a2 0x33cc41285811cfd 0xa340b583270482) (w 0x21e421884590186 0x4dc1ae83510e92 0xf441a7887f031e 0x74005880d0142)) (q (w 0x8ec449880d126e 0x326405080d1126e 0x192c2a5401d80ca 0x24dc032801d027a) (w 0x247c45680d10142 0x9541008ed6803b 0x22ac5448fd707f2 0x200465b87831366)))) (q (q (q (w 0x11413e83e9073e 0x21e400e80a106b6 0x318c6bc406586a2 0x1f5c70a857f027a) (w 0x284032818f0312 0x1d9c45c4065803a 0x2fe449884d116e 0x1f5c72f8cf10151)) (q (w 0x2a6032801d083a 0x664225806b164d 0x2844bf8893070e 0x292c72f8423084e) (w 0x1f5c02d834f00b2 0x7403280a9083a 0x7600e8065082e 0x22ec00e8197011e))) (q (q (w 0x19e432d401d803a 0x19608a874a80b3 0x21e2047c4911159 0xd2c01040a184e2) (w 0x86c37a401d803a 0x167c1d381668043 0x12a4218835f09e6 0x20043d180fd163e)) (q (w 0x249a054c825101e 0x22c405480c1895a 0x229c45581c3046a 0x742c988ad10fe) (w 0xd4443c834b069e 0x63409d81151ae6 0x2c04481a501fa 0x12ac0128b2e8153))))) (q (q (q (q (w 0x20041c187a3067a 0x4ec05480fd115e 0x35cc0d2818d022a 0x22600580fd0112) (w 0x224a054c61916a1 0xfea044c34b0112 0x22b445386e1187a 0x22cc4008783003a)) (q (w 0xf14048806901a3 0x2242268e8b01f2 0x2ac0698e8a81fb 0x129c09b83c5034a) (w 0x1a407e80d101f2 0x22407c83c50122 0x69464980d88113 0x3460fe90828157))) (q (q (w 0x2c413a863d0991 0x397478540d381a2 0x428c06d801d0a12 0x29fc044880d069e) (w 0x11ec11240d98696 0x7a07ec1a5149a 0x3f423b80d908aa 0x22440680090036)) (q (w 0xf3c29c804a826f 0x241a782dd00ae 0xd120b3c1a50272 0x2140d28ead00c2) (w 0x291c1e7805682d3 0x5b424380d502d2 0x59c06c8a4d0a02 0x10947458419164e)))) (q (q (q (w 0xd441a581a5026e 0x34c044805f0272 0x214002834f034a 0x15e04480ab00be) (w 0x3f43e3853b003d 0x7e40680090036 0x34e58e87ed0c69 0x1b4405385fd0672)) (q (w 0x293411284870f8e 0x7c251839517fa 0x2ac06d82631d6a 0x2409c8485069e) (w 0x7e02f81a5101a 0x37944498e5d10fd 0xd140178bfd044a 0x7c03080310162))) (q (q (w 0x36c00282a5090a 0x24042813900be 0xd3c40690a3034a 0x6cc13c8030803f) (w 0x32f47988aa2805f 0x3440588eb5047e 0x15c0178485003e 0x21409c805f0156)) (q (w 0xd4404480050012 0x160d2834f0696 0x7e2548dff0955 0x1a7437486bb0c5d) (w 0x12dc58e87ed1016 0x26845f684e0805f 0x2c2470784c48063 0xb6202bcb1d0f5a)))))) (q (q (q (q (q (w 0x3e4253405f8022 0x1ec6ba406188ae 0x28ec1ac8de2810b 0xacc4154089990a) (w 0x2ae3b788070ce6 0x24aa058c1271341 0x1562068c0110026 0x3c5a06ac03f0082)) (q (w 0x171c4dd40d983d2 0x21e207cc12113b6 0xa0432240fd9896 0x4de0e18fc305b2) (w 0x2d5209cc2491159 0xbe445241678b16 0x1cbc0e441699132 0xa3421d889882db))) (q (q (w 0x69648788cc8313 0x2f648098af702f9 0x72640087a30e06 0x37f20fec9a50ff9) (w 0x8962d686a31242 0x32a2113c0f5044d 0x8ee7268365138e 0x12745ec8b850d51)) (q (w 0x1dbc793423f924e 0x22cc4b485968483 0x95c0dc88010f06 0x32dc4d98879073e) (w 0x8fc74887848493 0x1e8c443887d110a 0x12740d242719002 0x1c0c13880f50f52)))) (q (q (q (w 0x2122138c8a91002 0x3d44638887032a 0x9e634888a91342 0x3a12153c3570709) (w 0x21fa159c67f067e 0x2e3c2c442f981ea 0x22ac7dd88a68673 0x22f42e688ac867b)) (q (w 0x1e6c43c433f82e6 0x58c3f04345869a 0x347c60888a886a3 0x14242a48bfd171a) (w 0xd463098be506a2 0x228c43e8e9f0989 0xde6400896d1c1e 0x23b44938f630a51))) (q (q (w 0x200438181df111e 0x3a7c262887e870b 0x25b47078da1070a 0xd4445689a11002) (w 0xe5619f834d0916 0x237c28783c91121 0x22b440089a11b42 0xd341ca83978916)) (q (w 0xf162568bbc872b 0x18321cac3951155 0x22e40478d5d1406 0x13cc45883a906a2) (w 0x22dc21d812d0ca2 0x7445488ab1126 0xcfc3148593072a 0x23e38389d512f6))))) (q (q (q (q (w 0xcfe43c848b0f35 0x3ddc45c4351811e 0x1f0c2c28d5d1422 0x3cc28488b10df2) (w 0x2e1c85686511abe 0x224c45b843b07ea 0x164c1a8801d1152 0x1e5c381870713aa)) (q (w 0x22ac04788791002 0xd461bc889a811f 0x1c741d688c30dd9 0x200438181df1116) (w 0x142c74f805703bf 0x25b47078da1070a 0x1c0c0be807b1342 0x26841a888ad1002))) (q (q (w 0x23c0b3834d0916 0xe5a0b3c33f07e6 0x2b2219fc167069a 0x227c2a18ef9192e) (w 0x383c287853d1146 0x6940968127201e 0x1eec02a882c86a3 0x40040d2835101b6)) (q (w 0x1fc3cd89711f76 0x1c0c4b6833f10f2 0x23c0b981671002 0x59e1008c22811f) (w 0x23e4558713011d 0x21e41a680e310fd 0xd46584833f8f36 0xb121bcc893025a)))) (q (q (q (w 0x23c1bc8385884e 0xf0c43f408f9156 0x3d402a88a886f3 0x23c453439581b6) (w 0x22a411f8dd0872f 0x1a4039806d094a 0x164c584878501b6 0x21e404788930793)) (q (w 0xe5c20a8397069a 0x249c0d282e2879f 0x9c405384ad10fe 0x229c20a859302e6) (w 0x1d1a0d2c08f079e 0x1482138c2951f3e 0x151c5184295a096 0x2ea412389ac85c7))) (q (q (w 0x91e2058a311d72 0xd342c584110529 0xac405a8270852b 0x38dc5f187851612) (w 0xd3443c82951162 0x4b41cb81a5059a 0x279412342959126 0x29c1be89c90736)) (q (w 0x2c14e8c1c848f 0x39a43c88b4b036e 0x21ea14ec58b17ca 0x3d432d8797137a) (w 0x103c00482bf0eba 0x8a402880470626 0xd7c20182610402 0xc9c3b281cd13ca))))))) (q (q (q (q (q (q (w 0x58c63586d1036e 0x19f413c82e3077e 0x4b420a84111462 0xa7412388a91126) (w 0xe5c14a817306a6 0x2aec4564047834a 0x105420c88b9106a 0x29c256834d10f2)) (q (w 0x1464498047072e 0x69645480e51611 0x1572028c89300a2 0x764287843120fe) (w 0x4b405384ad115a 0x11c44984151172 0x3d45844047872e 0x11c454889310fe))) (q (q (w 0x6e4112404780a2 0x29c6ee8ce9095a 0x11e02388aa80a3 0x229c0e6c4190589) (w 0x249a023c047011e 0x22a202bc057098e 0x1a403984a5047e 0x2c241a6887901b6)) (q (w 0x23e1f985930f0a 0x12dc0ecc0a71151 0xb240534225895a 0x22ac1a888a68453) (w 0xde211fc8930916 0x122c45588ad011e 0x26d2123c23f1126 0xa563c2827980da)))) (q (q (q (w 0x22a214ec8932092 0x2c2403480f50812 0x91c14e887f0f0a 0x91e44988ab047e) (w 0x10ec40087970881 0x91c455801d1152 0x38c4454247916e 0xafe37d86a8853b)) (q (w 0x1a406d80f504fd 0x1d5213fc7851612 0x1ac3d688ad0996 0x405c7dd88b10e2a) (w 0x22ac2c982cd2092 0x1e3427c42c99126 0xa7437c88dd1d12 0x1d41ca80eb01ea))) (q (q (w 0x1e1458487a300f6 0x229c164887f1002 0x224c24588ab048e 0xa7602388b3116e) (w 0x129445680db1229 0x22c439680690812 0x29c7c884ad0b16 0x69482482cd0b26)) (q (w 0x224c24588ab048e 0x21fa0d2c29d008e 0x224c14e81a504fe 0x27a472f41a59156) (w 0x1d45c4849884ff 0x15b428585e702ee 0x2c743d684b719c6 0x20043cb87a307ea))))) (q (q (q (q (w 0x744548cb71272 0x22e42c38f6e853b 0x20d437c827f0f86 0x124c037807b00ea) (w 0x1ac45888dd075a 0x296c1fa829d115a 0x1c1c49c87970f46 0x164c4538cb71002)) (q (w 0x22cc24588ab048e 0x7445488b7008e 0x104c4984047834a 0x105c0cb424788c6) (w 0x6940238713053b 0x147c2b9404782e6 0x2dc423c8da2834b 0x28bc3e58e4906ba))) (q (q (w 0x84e71782128593 0x249c49c87830789 0x1aa2171ccb71002 0x1ec3d68d75034a) (w 0x15bc4938b1d1342 0x388451b8a9c8627 0x9436f82e71b7a 0x2062173c58b00aa)) (q (w 0x5cc09c43518a12 0xe5e65988a886f3 0x22b445b84cb0dc1 0x359c56743bf9166) (w 0x14043808d0b079a 0xf1636e89e10a06 0x10b40e780df17ed 0x10041ce8ea11b3a)))) (q (q (q (w 0xb9c2c58af90dce 0x2edc0338c1681bf 0x3b3a0e7c58b0a56 0x311c76582e90362) (w 0x2c1e081d719a2 0x162c66082e719e6 0x2f7416e42e9869a 0xf3e2c58ab1089e)) (q (w 0xe7420043e992ba 0xfae2c58af906ba 0x6c7a8841503f5 0xdc0eb8d2b125e) (w 0x1e0c55e41d79312 0x46440081150a62 0x11c0b98e2d0f36 0x343a08cc8a706f2))) (q (q (w 0x14c4297895b1496 0x7ee2b584e30a12 0x22dc1e281150785 0x4fc6a1800a8787) (w 0x160454a850113da 0x3f343248431109a 0xf0c45c86630dde 0x205c503870503f6)) (q (w 0xde458e8825196e 0x21fc14688b7008e 0xa3453c43c39126 0x22a41fdc87f01ea) (w 0x46443c90490786 0x3944b841199126 0x11c17388a92092 0x2a173c119114e)))))) (q (q (q (q (q (w 0x2a6c602903913b2 0x305c218845b020a 0xfa41ca88a907d6 0xb9c43f80c7079e) (w 0x11c1bc81190b16 0x3d43ce411982e6 0x3624454808b10fe 0xf1c01a82291312)) (q (w 0x46602383790232 0x1c0c26c81151579 0x462173c8010f06 0xba21bcc1731176) (w 0x39417340df81be 0x14c445390491c5a 0x5cc0238379216e 0xfec08c801d1152))) (q (q (w 0x46400e88a91126 0x45407a860e85d3 0xdc281887f0e8a 0x22a417483c703ae) (w 0x42dc2988893003a 0x11c08c837902e6 0x30141ce891083af 0xb74218810506be)) (q (w 0x7445480df05f2 0x75c64e83851852 0x46485b83790a62 0x2c84f804702e6) (w 0x30a40eb804f193a 0x46485b83790a62 0xc4a06fc04702e6 0x1cbc0e5411981ea)))) (q (q (q (w 0x560f180150397 0x2b5a0ebc6a91971 0x16446068a2f1426 0xf7c65789c685d3) (w 0x253400a8a2686f3 0x38b44b88129024a 0x5cc1669049068a 0x32dc4d988a70b26)) (q (w 0x213473388b8802b 0x22a460685391376 0xe7644985090a86 0x22a421884b71c39) (w 0xba651782e915ae 0x3a7c3b884c11971 0x79c0a643c3834a 0x1cc47a5869f1bfa))) (q (q (w 0x198c5758d010786 0xe74174414d851a 0x20043cb8591008e 0x5443f814d1172) (w 0x202c40b88250dfe 0x22c44538b1d0f5a 0x164c06f8893116e 0x208403a8f6285d3)) (q (w 0xe76617871d1c02 0x1b8472684c106f2 0x21fc0a682e91166 0x138c2c98e9f002a) (w 0x22dc4498591008e 0x1eb445388ad1162 0x2c7440b880b0fda 0x1bfc40087830e06))))) (q (q (q (q (w 0x5cc45d80df104a 0xd407d800a829b 0x16441cb80fb9a52 0x146851805085d3) (w 0x1441f4c9091151 0x224c0a680df0b22 0x534174887f116e 0x22b406f88b7008e)) (q (w 0x2bba028c1731176 0x53601a84551572 0x268428481150095 0x12b457780db1b0a) (w 0x21e2174c0a708aa 0x2b5a1fdc34d17c6 0x3c40bf43fd9376 0x10262c086588807))) (q (q (w 0x2bac30386610bc6 0x4543fc440f840e 0x113c4ce44239342 0x112e25b84228853) (w 0x1154454444d81ea 0x11c028890902aa 0x5cc71688a7115a 0xd9c0e54459a092)) (q (w 0x136424c8129024a 0x8cc15880008397 0x72c0ba8be31c6e 0x26cc12a825903c6) (w 0x200465b87030f2e 0x116400e88a9096e 0x164c0b988a71c5a 0xb3445688b700a2)))) (q (q (q (w 0x22c444990490416 0x22f42a1400181be 0x36242838509027e 0x20042ac896d074e) (w 0x22a422d8cc10b02 0x401a814d0116 0x11c02890490416 0x22c445b889302e6)) (q (w 0xff2000c8ad01be 0x26820a6c425083e 0x1be2042c56f010a 0x72e04280f101d6) (w 0x39342608c3f0739 0x22e40a688b30dc2 0x20d40c881cb0786 0x31c22a82e30b02))) (q (q (w 0x21fc458889309c6 0x1c1c52d88010e06 0x2c743d688a71d3e 0x5cc0009029072e) (w 0x22b402380df00a2 0x1134454414d916e 0x22b445b805105d2 0x11c0a6800110fe)) (q (w 0x8ce2c0855883c7 0x19f42fe8d230db1 0x160449b85e113d6 0x4fc27e8247074e) (w 0x22c402388b50a76 0x3874218870714b6 0x12dc20c88010f2e 0x22dc456801d1152)))))))) (q (q (q (q (q (q (q (w 0x78c45e8e1f10fe 0x37c0288001029a 0x1684361424782e6 0xbc4b9869715d6) (w 0x22cc12388b90bfe 0x1a0417982f10832 0x205c3cb8e1d0862 0x2c7440087bd0fda)) (q (w 0x37c458889300a2 0x12dc0b98e1f029a 0x22a407a88b7115a 0x443f81e3003a) (w 0x155c5d688368003 0x2004381817302fe 0x224c00a88b0805f 0x2a446f1401581be))) (q (q (w 0x2dfa028c52b0a5a 0x536297872313c6 0x3ac473681432131 0x5cc85b85310afe) (w 0x63c00080df008e 0x25aa0a1c015003a 0x740c7899709be 0x391a0f1d0b70a62)) (q (w 0x293c40b8c23065e 0x2c3c58e817513f2 0x22e41058e2d05ce 0x22c482488a71166) (w 0x380c0f18893116e 0x50c85b8531070a 0x11c2c98173002a 0x200ac00101be)))) (q (q (q (w 0x26d20a1c015082a 0x224c458820b120a 0x22cc0baccb71366 0x41a688790286) (w 0x29e200ac01501be 0x224c146814381c6 0x25720f1c01510fe 0x78c73a82479a62)) (q (w 0x95606f8001008e 0x22a20a1c14310fd 0x15a468981150096 0x14bc13f883500de) (w 0x10e4454427f90fe 0x157c3d485090cc2 0x213452581171ade 0xb9e45c85ff1126))) (q (q (w 0xc343e185871629 0x38c0a189a1010a 0x161c4b3414390fe 0x21408a87c30a06) (w 0x50c45c40859342 0x95445981e304fe 0x22c445388010e06 0x37c02385931126)) (q (w 0x382a0a1c0150002 0x146053805120ee 0x2c57185811695 0x37842988c9d074e) (w 0x1c14034811505ce 0x21e45278703102e 0x2c7465b856f1342 0x22cc1418b0f1002))))) (q (q (q (q (w 0x3d471988b9082a 0x21fc0f180511152 0x50c01a88931162 0x5400080df008e) (w 0x10c43cb8e1c80a3 0x27a425689a31002 0x2f9c69a414392d6 0x1ef470e835f0862)) (q (w 0x293c3cb857f095a 0x22e44598b0f1002 0x14c41c281431162 0x22a443f81e3216e) (w 0x54028818f003a 0x5cc02380df0002 0x56330802c8003 0x15642f088c30cdd))) (q (q (w 0xf7c5848785001e 0x21e2016c5e116ae 0x10c457040479eca 0x3b607681c880a3) (w 0x393474f84c11875 0x181c2f141438dc2 0x42c7a041c9840e 0x956210852083c7)) (q (w 0x18a13fc0e31ded 0x180431740638356 0xe5e298803685e7 0x96e51f825b0f95) (w 0xb24426826f1855 0x308c08a848b022e 0x36d4100825b064e 0x224c2c78ded147e)))) (q (q (q (w 0x3a34824425b8002 0xff411b87e887fb 0x224c8518b0b187e 0x31143838a5b116e) (w 0x44578825101e 0x319c24543fd856a 0x2f8c210c2c1022a 0x14241a688790416)) (q (w 0x224c00090a31616 0x122a212c8b1116e 0x280a226c1150a06 0x8c644982310842) (w 0x1cd445883fd0849 0x431488b904b6 0x9be13781b687fb 0x454245814f0592))) (q (q (w 0x80412a83271846 0x163c6f68a3f1b6a 0x3720a7c8930002 0x8bc4d081af01c2) (w 0x17846ab80430616 0xad4412880f188a 0x9564ad86d681bb 0x1fa41ef83dd16ae)) (q (w 0xad406e85fd046e 0x20043d188b9064e 0x203c622870714b6 0x14bc22642b5904a) (w 0xa1c35342c98916 0x10864d08ae9016a 0x122c16480511a05 0xad421082c9822a)))))) (q (q (q (q (q (w 0x53c39a88b1188a 0x22bc44983fd115a 0x281c40786291172 0x43838a5b104a) (w 0x16dc81b86a2829f 0x10c405b86f7035e 0x193406d800f0cce 0xc1c4d0817d07a6)) (q (w 0x355c021830b045e 0x202c45788930bc2 0x281c4008703163a 0x1cd43838a5b104a) (w 0x3a6c6d040439162 0x22e419380430bfa 0xad61a681988087 0xe9c6d08509089a))) (q (q (w 0x224c74685e110f2 0x22c439a870714b6 0x45c29d884c87fb 0x224c50182310916) (w 0x149c2338bf28463 0x22e4449812d022e 0xa4433744258a12 0x308c574817d001e)) (q (w 0x1f9c3c584251342 0x8c46d08c3f0c22 0x224c02183fd0bfa 0x20043818629116e) (w 0x1c1c52d8cb70e0a 0x22c40008735029e 0x229a021c8b904b6 0x198420a8ab5180e)))) (q (q (q (w 0x22bc6ab830707a6 0x53e19388b10e6a 0x354a118c2551171 0x138c01685df082a) (w 0xc9c0a785fd0462 0x20043d186291126 0x439a870714b6 0x22b445c825b1162)) (q (w 0xb24449402d8086 0x1c1c52d8825140e 0x53c1fd8198829f 0x22c402188ad005a) (w 0x4449825b0e6a 0xf7c3b9402d9172 0x24245858af50c5e 0x16bc34a859b0032))) (q (q (w 0x1fb445788b71166 0x22b4412880f163a 0x122c2e789428087 0xe9c1e382011156) (w 0x1e8c44985f10be6 0x17f4317414f9002 0x50c4538043029e 0x22cc2d7858f115a)) (q (w 0x1fb43d688af116e 0x176c000802d163a 0x22cc2d7862e84ab 0x2c743f688af116e) (w 0xb26000802d04b7 0x14bc368847917e5 0xfee08a848b1a06 0xf41ee8baf076d))))) (q (q (q (q (w 0x13845ab838b086e 0x8c436b85091316 0x15ac40087a31172 0x24ec61143b78bfa) (w 0x5f400783b7064e 0xb242fe83fb1342 0x224c2c785db04aa 0x440087031172)) (q (w 0x40f4028844c84ab 0x122c08b884d0a76 0x20945038893022a 0x4ca028c70714b6) (w 0x229c7168e9f098a 0xb2658e87ad02e6 0x335404184c70065 0x2d5c105820f0dda))) (q (q (w 0x2c743d682c11186 0xfcc69288010f46 0x22c417988930592 0x641af8b1d0fda) (w 0x22bc2d787350b36 0xce0348825101e 0xd34260839d10fd 0x1b847268e9f10f2)) (q (w 0x224c0b988a71c5a 0x9843308d608107 0x82c183887907a6 0xc9c45888930402) (w 0x1a469282c084c3 0x98415a88788593 0xcc04182c90416 0x1fb417987ad1126)))) (q (q (q (w 0x6e434a835f163a 0x22bc45985af0b36 0x1a44d08825101e 0x1cd4458805102fa) (w 0xce40087031172 0x3a346ab8263008d 0x38c0ef40479cde 0x3a2443c846b069a)) (q (w 0x229c71688dd06c6 0x1fb40b982f30f46 0x16bc2cd8019163a 0x5f4412880f115e) (w 0x1444d088010e06 0x6645587351162 0x101c4c68a811151 0x6416485df0af6))) (q (q (w 0x36c1af87a31156 0x5f403480471342 0x6e4400870300a2 0x209440785af0b36) (w 0x1fb43838a5b0e6a 0x22c444988af163a 0x1084622869e8033 0x8c436883270cc2)) (q (w 0x17f400c84e30a5e 0x1a401988ad008e 0x166c0dc805102fa 0x95439a88b10d2a) (w 0x202c381880f14b6 0x209438385af0fda 0xb44598b1d1002 0x22bc45b88931172))))))) (q (q (q (q (q (q (w 0xd4428040198002 0x284432484310612 0x4544128a070cc6 0x14241848ba0805b) (w 0x45433186cf0d8a 0x72c665887e8067 0x17f40a788a70786 0x163c094802d0066)) (q (w 0x1eb400c88b71126 0x20945038b1d102e 0x40dc65c402d8002 0x1eb43318a110862) (w 0x1a72023c0db163a 0x146c19789fb0996 0x1b3c36289510a3e 0x205c40586631126))) (q (q (w 0xa4437c4083963a 0x229c4a183c300ea 0x17f42f9814f0402 0x5f400780470106) (w 0x3b74455802d1342 0x6445788930b1e 0x1c0c58e87ad116e 0xfe2016c0011002)) (q (w 0xe9c1e388a700de 0x7ec2138503106a 0x205c45b81150916 0x11e4008783163a) (w 0x10544538b7b0325 0x1c0c01688ad008e 0xbdc019402d9002 0x2c7440b88930916)))) (q (q (q (w 0x2682019c825140e 0x24647bf80330222 0x198c457802d1166 0x2c7440588b70032) (w 0x11ac292402d8002 0x4b408b83091032 0x5cc71690488067 0xcc456841502fa)) (q (w 0x202c2598e53151a 0x28444578825101e 0x198c01683d30e6a 0x22dc00c8b1d102e) (w 0x440087031126 0x3dfc2ff80dc8067 0x22c401988b30fc6 0x202c52d802d0e6a))) (q (q (w 0x22bc4498b1d0e0e 0x6433186b90002 0xfdc7264019916e 0xec40bc8102805b) (w 0x27440bc8ae48067 0x39246ce4047896e 0x193c8254083955a 0x3763098a470dae)) (q (w 0x53e2c68c1b1461 0xdc468f84f506b9 0x7e0a7801f0816 0x2a04ec09d10f1) (w 0x330401a84550202 0x26ec3cf8e968203 0x36c44184550e92 0x12b42848a328327))))) (q (q (q (q (w 0xc20efc7551c9a 0x8c628787bb095a 0x198424f85090d8d 0xa0436f865b0b1a) (w 0x11544bd89c10622 0x66e0cd87a884ab 0x952130c0691d7d 0x4ca12ac3ff022a)) (q (w 0x15e453879b00ae 0x1a4546801f1105 0x15c584878501b6 0x224c45b88ab0916) (w 0x7e45c80010032 0x184c00f863f1159 0x22aa00fc0191172 0x39445440579dba))) (q (q (w 0x22b420a823e8267 0x335200fc01f00ae 0x131c2c480310e4e 0x2bd402188a9095a) (w 0x22dc00c81431966 0x176c24588ab115e 0x2c743f687ad1166 0xc64568001003e)) (q (w 0x393426384c1207d 0xc428787bb15e2 0x122c45b88ad17b2 0x22ac3c288b30bb6) (w 0x1e8c58e87ad1126 0x4ca00fc01f1002 0x7c11f80db0fb2 0x22ac44980191612)))) (q (q (q (w 0x10c47978f62803f 0x2a346fd871d10fe 0x22a425684c70982 0x645ec8cb315ea) (w 0x2c24458858d116e 0x20043d188931156 0x1112018c001003e 0x11ac37c878d01ca)) (q (w 0x23747448075016e 0x3c458848b114e 0x224c4558b090f0a 0x22e2021c8010f46) (w 0x22cc2d78e330fe2 0xc44568043082a 0x22dc00c801f1162 0x9ba00fc001115e))) (q (q (w 0x40f429d80dd02c6 0x21fa018c2b30106 0x22e41e18a8d0396 0x4a442680310107) (w 0x1eb44498115022e 0xf0c45c4031963a 0xd3443f81930396 0x1e6c0be887900ea)) (q (w 0x1eb438180311342 0x22dc4498b1d1002 0x229c456801f0032 0x22a482680468063) (w 0x35c0ef4047914e 0x1a52023c8a7008e 0x31c255858106be 0x21e40bd834d01b6)))))) (q (q (q (q (q (w 0x1eb47168939120e 0x11540ef81550f72 0x6400f804702e6 0x22dc00088a71166) (w 0x22dc0188cb31152 0x32c0054031915a 0xd424a8cff0712 0x11e0278ebf078e)) (q (w 0x22a404584310691 0x37dc7058f51125e 0xd7c0238a31126e 0xf1c75f8a39022a) (w 0x32e0278173006a 0x7c00080190062 0x413407281048063 0x140424f84311152))) (q (q (w 0x45408b884d0a62 0xcfc4d040d79126 0xbe206bc8a701ae 0xca06ec79b2092) (w 0x127c28188a9074e 0x45408b884d0a62 0x3752019c4e31126 0x22a2099c4550e92)) (q (w 0x268406d813301ba 0x22bc00c88a70066 0x376018801f0002 0x11e1f980471511) (w 0x40b9803101ba 0xcd2018c01f0032 0x12c21888a9096e 0x2134041853b207a)))) (q (q (q (w 0x224c08a81170252 0x1e5c58e87ad115e 0xd34063404b9002 0x22a43d48d7a8107) (w 0x12c3cd88790106 0x163400c801f116e 0x401888010e06 0x20e08080c68097)) (q (w 0x37643f8cc10115 0x22a425b842301ea 0x12c45380350106 0x163400c801f116e) (w 0x2132025c0310002 0x45408b85010a62 0x115406383450203 0x40a0a1c8a71126))) (q (q (w 0x229c0a188a901ca 0x1102072c4e3115e 0x22b408081438862 0x5543d480dc82ab) (w 0x39401a80831152 0x1c0c3cb804b115a 0x7c018858d1002 0x400c8893116e)) (q (w 0x33c07984508033 0x1c0c414836507ea 0x20043d187970f06 0xc63898018803f) (w 0x12e2788df50d91 0x1d436684bb1581 0x13cc1d8817700f6 0x316a041c01d1152))))) (q (q (q (q (w 0x139419a81050976 0xfd428b85130106 0x20043d187030f2e 0x37600e88a906ca) (w 0x10cc1d487eb1661 0x2c7440584e109e2 0x20143e088010f46 0x139419a40e58ed6)) (q (w 0x3944e380830fd6 0x1e8c3cb87830f82 0x7445483651002 0xeb44e3808281cb) (w 0x7445483651d12 0x2b0400889ee8107 0x123c25d848d0302 0x5560bb83a481e7))) (q (q (w 0x22a440087830d9a 0x3942c44163803a 0x20043d187830106 0xebc07981628107) (w 0x1fb400e88a918be 0x203c2d78703163a 0x1e8c27884e1104a 0x2bfc27e40e59002)) (q (w 0x14c424d80f38862 0x74454836502aa 0x55640087970f06 0x58e831864f15f1) (w 0x16bc04180dd01c9 0xe1440788b30d2a 0x22ac245801f104a 0xc445788b71152)))) (q (q (q (w 0x6400e904d114e 0x554457401f8002 0x3760b18a948107 0x44538083003d) (w 0xc40b98019216e 0x105c1628018803f 0x3a2a00cc031003e 0x7e3098d4f0d06)) (q (w 0x482018c07b0805 0x321203dc0a9190a 0x14042818c7b0782 0x2edc28140839766) (w 0xd6426b8de28153 0x8e43e540e586ae 0x5568258a3f2016 0x58e22484d1164d))) (q (q (w 0x15ba0b9c4d71a89 0x5de4008783087a 0x115433b8ccf0731 0x6e42188a148303) (w 0x31dc2d484a301b6 0x414a0c9c5c706ee 0x122430d86b102ca 0x1a0c4ef89e10892)) (q (w 0x5964dd835d1a0a 0x321211ccaf91826 0x10c429f84d716be 0x1644324864d0cc2) (w 0x321411c426f8b02 0x3334368423995f2 0x193433084311702 0x27b400542b38c92))))))))) (q (q (q (q (q (q (q (q (w 0x129c58f84830f4e 0x240a15ac4490a7e 0x36e215ac2b51d3a 0xf9c1a98e0b122e) (w 0x39607284551476 0xfaa0b6c1e502d9 0x2e9404442c9879e 0x7440db408988aa)) (q (w 0x4940b682d885e7 0x269a0b6c28d1dee 0x128217bc0a709a2 0x174429943078372) (w 0x36f432f43098b86 0x4a40b643118036 0xcfe3b48584866b 0x4b43dc8b331ee1))) (q (q (w 0x24ba096cb651972 0x313c5d988fd18f6 0xd264a688b0868b 0x1921a6c4ad1c29) (w 0x10fc15b8a6d0412 0x19240e081bb0862 0x1bfc50382270c9a 0x3d414688251056)) (q (w 0x14e42098e1e80cb 0xd464cb842c8413 0x80c37b87c30e31 0x7dc18781251aea) (w 0x281c1468c431f5a 0x70465b8705104a 0xc262c5830886e3 0x162c1e78c3306b9)))) (q (q (q (w 0xe16218868086ef 0x1cfa1cec6f70ec5 0x22a21d4c26704ca 0x110a1d7c9490462) (w 0xec6326864908da 0x17941d3833b0a05 0xcee2ff870714b6 0xc2c10385d30abd)) (q (w 0x209437f833b061a 0xede08a81250252 0xf7637c8f4114a1 0x1e24199842f0761) (w 0x3d8c00182b90ec2 0x160c117820f0c92 0x281c621828d0e96 0x200438187a9104a))) (q (q (w 0xe4d080f101d6 0x71c2b7801313dd 0x4e412880f01e2 0x3ac01d822f0425) (w 0xee0078c430e96 0x2992107c1c31bbd 0x5f2109c2870656 0x1c0c05a82b104e2)) (q (w 0x200471b8be31342 0x140c284821c845f 0x87675f83c700d2 0x3c40758bfb06d9) (w 0xa1450f427181ea 0xb6403c82b9851e 0xcae41286ff0ade 0xe40e18079052d))))) (q (q (q (q (w 0x8b437b81a2852f 0x5e439d89b1007e 0x35020d1c0eb01e2 0x1d603a817d0082) (w 0xb46a083db0771 0x1d458e87ad02f2 0xb640087030f06 0x1d4c0bd829702fd)) (q (w 0x4cc454417b9272 0x22a214bc0db05f2 0x17a432e41038206 0x2264067889485f3) (w 0x31c08140cf913a 0x204378870a8207 0x2f2c7f94081801e 0x373c32943b981ee))) (q (q (w 0x36c1dc88a915de 0x2c8a1dcc28d0b26 0x20449b803d0466 0x26cc1f982d1144e) (w 0xa0410580a3196e 0xa2451040818516 0x179433090348467 0x142427384e9097a)) (q (w 0x30c2144c70714b6 0xfae35f8ff31fee 0xfde1dd83e71c15 0xa1c72584eb0629) (w 0x275a143ccb70e0a 0x12d42578e4d06ca 0xfe625b86e0862b 0x26604c8ac50015)))) (q (q (q (w 0x240a483cd1729 0x1f0c7a5854e87f7 0xcbc21888a90b0a 0x31743778a410c92) (w 0x1d4c14685930cc6 0xff64128a07196e 0xffe22b87a7094d 0xe9425a80d10869)) (q (w 0x198421883991152 0x64461f86490c9a 0x1b8472689f1095a 0x21944368871051a) (w 0x20044b6878310c2 0x1c1c52d8825140e 0x8ce1198e8c8807 0xcb408d8021144d))) (q (q (w 0x299473080490652 0x8665b89b3051a 0x412194c7530cad 0x30d419c80f7026e) (w 0x70c1b28fc3184a 0x203c65b87530bb6 0x14242b94137904a 0x1b840c58da0865b)) (q (w 0xe9c6df8a488317 0x31c22a85810ab2 0x343417b43398416 0x17fc2918d6e85ef) (w 0x27347d08a2c8843 0x37f41da869e884b 0x24a1dac28d0cc6 0x16bc5154093897e)))))) (q (q (q (q (q (w 0xf1c01a8150885f 0x10d65228b8c8867 0x3182067c0e9019d 0x262421944379f82) (w 0x10f630586808867 0x21e210bc21710f1 0x92c04f41d583aa 0x1106125890a813f)) (q (w 0xd4a111c24b0445 0x97443c43538496 0x97e12f887884bb 0x76a222c5f510f1) (w 0x92c49a41db8496 0x11461258c7c889b 0x321a22bc24b18e5 0x92c64f44598496))) (q (q (w 0x11ae1258cf288c7 0x379a23cc24b1b99 0x92c781447f8496 0x12161258ece8907) (w 0x2a6a243cdd310f1 0x92c7d544898496 0x12461258df2891f 0x18920aac24b02a9)) (q (w 0x3a5443c44938496 0x12666a18878892b 0x21e224dce4310f1 0x363c43c449f8f22) (w 0x12be4ee88788943 0x25820b8c24b02e1 0x92c49e44bb8496 0x10161258404898b)))) (q (q (q (w 0x21e2136c26d10f1 0x92c15444c79696 0xb8617088788553 0x9220eec24b03b9) (w 0x87c43c42498496 0x13361258532843f 0x842268cbe510f1 0x92c1dc42118496)) (q (w 0x92e12583088773 0x22a2184c74510f1 0x25476c44d3803a 0x7be21d81ee812b) (w 0x135e2478639125d 0x1654101832f061d 0x1d4c3828a0705e2 0xa3465b88250f42))) (q (q (w 0x38dc0ad8a6489bf 0xcbc0ce840e82b7 0x162a207ce47033b 0xf42272c5811fe6) (w 0xa9e2358479054e 0x76625684b903b1 0x2f3a183c35f060d 0x64431407180e2)) (q (w 0x22b2273caa507a3 0xca465b44eb8e1a 0x134c1e888af154a 0xb4a194c8b709d6) (w 0x3dfc6fe84f38a1a 0x32dc3a98b1d1016 0x16bc0e1859b0b02 0x428c27ac825101e))))) (q (q (q (q (w 0xb3445788b309f3 0x5542c7863e8a17 0xca4449850b0c26 0x59c025450b89ce) (w 0x205c45583870a32 0x213440087a3163a 0x224c27c88ae8097 0x22a20b3c4e7059a)) (q (w 0x69c21b84f9928a 0x22a412a81328a23 0x1444525804b128a 0xb341da82d701b6) (w 0x1d4c58e880b0e0e 0x224c4128a07196e 0x70c85188b9115e 0xf4419482cd115e))) (q (q (w 0x142c27381671166 0x13f415e82f88267 0x11d45b686d51daa 0x265c06e835d1b22) (w 0x3762978e730afe 0x22aa099c133116d 0x9fc06581678f6a 0x32e65b87531126)) (q (w 0x1de4016803b02f9 0x1b8403a8ef70396 0x176c06588a70316 0x24e445988ad1126) (w 0x20043c18cb70ea6 0x19540db402d8266 0xee24d8afb1a9a 0x163c4e28c9300f5)))) (q (q (q (w 0x218c37288a90076 0xee0998cb71272 0x1ad43588c651d51 0x22a4690823a8197) (w 0x1b8414684ad0196 0xbb401d88a70316 0x218c44985db005a 0x289445988ad115e)) (q (w 0x24e458e87ad0e0e 0x20043cb8783196e 0xb643187130266 0xf1c3e4825f0bf5) (w 0x321467a835d1a1a 0x4f201dc58f15f6 0xb20c0c07b0302 0x1b94431402d954a))) (q (q (w 0x8ee16683528317 0x321467b4255805a 0x200c33a425f9a1a 0x11cc15b80f70dda) (w 0xb6461a813109da 0x10d421d8df105a6 0x22bc455828d0386 0x1d4c38386b91126)) (q (w 0x281c40087a3196e 0xbe623583a7104a 0x2bec12f88a9012a 0x4cc349858f091e) (w 0xed625687988653 0x70c2cd85ad13b6 0x203c58e87ad115e 0xca418e8581104a))))))) (q (q (q (q (q (q (w 0x4cc01682cd04aa 0xbb406588a884ab 0xb4c16c84ad00ba 0xa340e186e11c9a) (w 0x22bc45688b3114e 0x1d4c58e87ad1126 0x281c4008783196e 0x4dc453405d904a)) (q (w 0x22a409bc893115e 0x95402e818109db 0xbe202ec133005a 0x1a4c2c7848f201a) (w 0x134c00e8133005a 0xbb408f425580ba 0x134c4ed8db1095a 0xc742c08751023f))) (q (q (w 0xb409982cd04aa 0x134235425580ba 0xe9c0348e2d01b6 0x70c5b983a505b2) (w 0x22bc45688a7051a 0x1e0c65b87531126 0xb4026c58f1002 0x95402e84d3031e)) (q (w 0xe9609b84d285f3 0xb402e825505f2 0x24e4552818a805b 0x4cc01d88a9196e) (w 0x218c176827e8077 0xa3426a8aa50196 0xb344a28ef680bb 0x122c21881008317)))) (q (q (q (w 0x24e407a87a9020a 0x3ca080c893196e 0x2ed408288ab12b6 0x22a4826818b128a) (w 0xb3444988a700ba 0x1d4c016856b0d72 0x20043cb8783196e 0xec0998825140e)) (q (w 0x1ea40088f8c8077 0x65a079cd13044e 0x62e5be8737083a 0xb4099803b154a) (w 0x32dc49c84ee8077 0xb1c4fe81b684ab 0x13842788431074e 0x1e8c4558255112e))) (q (q (w 0x14242a2852f1002 0x1cdc4e2812117ae 0xec33b8aa520c6 0x8ec01dc02d0266) (w 0x13e426a80ca8477 0x37f416c82ed0197 0x95616688af0386 0x20945038cb70ea6)) (q (w 0x8ec1948893051a 0x8ee099803b005a 0x1cdc4ed85ad0c81 0x19dc18e90630b02) (w 0xec412880f0476 0xb609982cd005a 0x167425e85ad1b55 0x12a4253835f0862))))) (q (q (q (q (w 0x32dc3a982d901b6 0x268201dc825101e 0x38c2b78b090c2a 0x72c2ad423b90c6) (w 0x393403a8edd0a36 0x218c11d88a7034a 0x22bc45688b31172 0x2c743d6802d0bb6)) (q (w 0x20043c18cb71272 0xbe655282c79126 0xb6211dc23b1125 0x3cec0e18dfd0222) (w 0x123c14688af0223 0x1d4c449858f005a 0xec4544329996e 0x37f4256831505da))) (q (q (w 0x229c0e186e11dba 0xa3445788b31172 0x32dc3a98b1d0f5a 0x224c19488010f06) (w 0x4cc2ed82f9115a 0x300435f42f9805a 0xc5645c84d31156 0xe9c0828bb718fd)) (q (w 0x22b443188fb01ea 0x229c1b288010f06 0x134c00e831519ce 0x163c01687df1126) (w 0xd96552832985f2 0x10ec56583a708d5 0x163c24780951156 0xb445688b9009a)))) (q (q (q (w 0xbe4269801d031e 0x20d2026c32906ca 0x25626a8bad177a 0x2544548bab01fd) (w 0x3f34426823b114e 0x224c146804d10c6 0x22cc3ac87830e06 0x32dc382802d1172)) (q (w 0x2eac0cb42f98266 0xbe41b2d0b70653 0x1076099804d154a 0x316439b82df0afd) (w 0x385216fc01d031e 0x2134253c1a71ab6 0x123c45c88ab102a 0x37f416c82ed0196))) (q (q (w 0xa3417c88af0386 0x163c01682cd1126 0x32dc3828753009a 0x4cc20e8825140e) (w 0x22bc0e1810c809b 0x1344498cb70ea6 0x77c454404d883a 0xb1c02680468197)) (q (w 0x22bc01988a6808f 0xb3402382971342 0xce43182c7009a 0xcc023c1671125) (w 0x436552803390c6 0x22bc0278bd11441 0x134027c48f0b02 0x4340b3c825101e)))))) (q (q (q (q (q (w 0x4dc06588a683bf 0x1eb4456804d1166 0x32e0ef810d163a 0x32c086c0571171) (w 0x83a065c02d115a 0x135406388f70b02 0xb3445781371152 0x77c0998825101e)) (q (w 0x13401980cb154a 0x12e02588b883bf 0x2132107c4a71496 0x117426a813d037a) (w 0x22e409b88ab1152 0x2a9444981df041e 0xb402680330196 0x2a9445d80338266))) (q (q (w 0x13409b81670197 0x4f6065803309a6 0x15b20b3c0e909a5 0x2c743d682d70226) (w 0x143c0e18cb70ea6 0x22b445c88ab02ce 0x32c019802d115e 0x13c02540cb827a)) (q (w 0x2a94412880f1126 0xcc14e84a71496 0xb4099804d0196 0x12e5d590b6805b) (w 0x4dc4538aa501fe 0x32c01984d3009a 0xb409988010f06 0x22ac2458230805b)))) (q (q (q (w 0x55424781108067 0x22b4146823b154a 0x1d4c0168893115e 0x872026c58f196e) (w 0x1dda027c7a9022a 0xb2065c3f315f6 0x22e2088c1330646 0xb41f9840b0eee)) (q (w 0x143c2b941138266 0x1eb445681111156 0x1360268113163a 0x4464a284b90f25) (w 0x224a089c419123d 0x44c026413d862a 0x36c56a404d805a 0x105402641139152))) (q (q (w 0x1a14742404d805a 0xc3c8168ffb064e 0x28fc68282011c92 0xd720b3cc330c26) (w 0x58e6428d4502c6 0x229c43181191171 0x58c4548119915a 0x30cc65b870502ce)) (q (w 0x4cc449828d0b1e 0x59e45d802d009a 0x2d54086c10d1159 0x134016858f02ce) (w 0xb40b38b55027a 0x4f6552858f009a 0x279c1718e8b1069 0x229c43181191152))))) (q (q (q (q (w 0x2a940268893115a 0x59e099802d027a 0x4cc016813d1226 0x22a424587a8837b) (w 0x6f40b382fd10c6 0x2a940268cb71272 0x22ec099802d027a 0x1be40eb413d954a)) (q (w 0x59e0d28c3501ee 0x12b46428c331e75 0xbb40b388a90076 0x70c61282d91bfa) (w 0x22b445388b9051a 0x2c743d68893115e 0x4cc0268cb70ea6 0x4f4016858f02aa))) (q (q (w 0x22b4826897c82cf 0x134c00e88010f2e 0x26120b3c04d02ce 0x23dc2558c85030e) (w 0x11542c08a2106be 0xd4c412880f018e 0x60445c8057059a 0x22bc45681371152)) (q (w 0x4f40998167009a 0x13409e8167074a 0x1d4c449805d027b 0x1344128a07196e) (w 0x2a94431405d8266 0x22a409e810102cf 0x176026805d209a 0x32dc3a982550279)))) (q (q (q (w 0x4cc0268825140e 0x17602e8893051a 0x8fa080c4d50fc9 0x4f4026886301ae) (w 0x13b206bc05d154a 0x4cc02e80d70202 0x17609e804d005a 0x35e45583870d7d)) (q (w 0x40645c86fd0d4a 0x4044008797019d 0x134c026858f16aa 0x4f402e818f0dfa) (w 0x2a92067c133005a 0x33c35290b7026e 0x4f402e818f09a6 0xb6099802d009a))) (q (q (w 0x2a9401680df10c5 0x22b41fc88b2809b 0x2144454405d916e 0x4061048f50819f) (w 0x4ce1e286dd14f5 0xd8209bc4eb116d 0x309c04c413d8aee 0xff432488ab0b02)) (q (w 0x54c09e88b90cc6 0x281c45b828d0bb6 0x37c4318893104a 0xa340678137005a) (w 0x10b204cc893116e 0x342c1ad84cf00b6 0x30840fd813280b7 0x8a445b805b06ae)))))))) (q (q (q (q (q (w 0x14245d188aa80b7 0x2fc0a086ef0dc6 0xa34431805b1172 0x2c7440b88b7026e) (w 0x224c4598825140e 0x264426802d01be 0x224c14688b7019e 0x125c5cc8d4080b7)) (q (w 0xe9c1e38431114e 0x4ec704853b0a02 0x2fe33184de8133 0x22dc099c28d10a1) (w 0x16c09bc4d31126 0xc9c1c3819880b7 0x291c7428bfd1376 0x1924218866118a2))) (q (q (w 0x224c0aa85810c9a 0x1d7a0a0c825140e 0xb340a088b90cc6 0x224c58e880b051a) (w 0x22dc02d804d07d2 0x31b40054153915a 0x7ec0a38c270303 0xff426f88ab095a)) (q (w 0xb340a088b90cc6 0xa3401685930bb6 0x33c4498b1d102e 0x218c45b805b009a) (w 0x224c146802d01be 0x341a0a0c153019f 0x26c24841478276 0x3dc0e082d88137)))) (q (q (q (w 0x22dc7c48f9a82a7 0x7dc10181530dee 0x19847428327061e 0x281c3268649087e) (w 0x32dc41287530e0a 0xa3426985930bb6 0x224c02681550b02 0x16e016805b0282)) (q (w 0x22b445c84b7017d 0x16c45b84d30bb6 0x13401685931126 0x131202dc0cf0282) (w 0x162c01280550c2e 0x162c0aa805c804b 0x218c02680251152 0xb34016805b01be))) (q (q (w 0x1ac10882c8817f 0x218c0268025017e 0x16c166802d01be 0x9402e88a8809b) (w 0x16c43182cd154a 0xdda02ec02d01be 0x22b425b8f3b0496 0x11a205fc0251152)) (q (w 0x116c22b81b3054a 0xf3c1bb8c170b86 0x37c4318aa50b16 0x218c05f8aa4819f) (w 0xb402d805d01be 0x17645b804d059a 0xdec0e88ea11221 0x2c1e0835d188e))))) (q (q (q (q (w 0x116c0e78c2708d6 0x1ac1e780cf182e 0x134552802500ba 0xb42c580df10c6) (w 0x13ca026c05b059a 0x17665b881f0ea6 0x24b40dc85ad1c41 0x12dc851858b00ba)) (q (w 0x13426988b7115a 0x17602d82cd005a 0x1aa05fc99f05ad 0x37c431805d01ba) (w 0x740c7805b005a 0x13ec4af40dd809a 0x116c0e78c2708d6 0x1ac1e780cf182e))) (q (q (w 0x7406e8aa500ba 0x218c2c5804d031e 0xb416680df00b6 0x213429d8d8a809b) (w 0xb411c88a91fde 0x16e02686851126 0x16c02ec48b05a9 0x1b8202dc893051a)) (q (w 0xbb46a580cf895a 0x125424d81b700b6 0x40f202dc02d009a 0x3fbc580884d022a) (w 0x193413784311152 0xa34016804d13ee 0xa3402e85811126 0x33c358405d9126)))) (w 0x1344fb86490cc2 0xbb42c08893051a 0x218c459805b00ba 0x2dc2cd06a6)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354945515551),(1,20605366676720917797968311814289874970),(2,1008924524702572689),(9,36574175471404191230189575),(10,74054824005140013426073642),(12,16644522015),(13,14161666199),(14,1761313),(15,9335174030111172001937),(16,284758550716163460821070184477),(17,8117553798961654112403),(18,581901641863149195329455145007),(19,132506923581645),(22,129208052826167),(23,557138005042121663762443526166),(24,10551893424771143294983),(25,65894390106687241806151711),(26,14698537099),(27,1058466873409659014),(29,5050854846392788943917650935169062),(33,70730204155715729555193887),(34,16175079629),(35,981886977039400991),(36,34760565182894980355907613),(37,1121520012877766689),(38,136355213951031),(39,5801351044659167882822575827714079),(40,76471420797393502849982491),(41,1396182410777255974),(42,1058472920454709362),(43,119855156830240),(44,1121513419297931378),(45,5132043911973984402577459675324448),(47,11437229051168694591495),(48,986407080079646867),(49,76473413581746696365514897),(50,39050514736427039979787215294714732575),(51,995413179554685074),(53,1058472921126355058),(56,12322906976431190171665),(58,100955857912324294663462923),(61,9335174026811630346354),(64,34396715622609897603302400761547440151),(65,5111783787106236708159583228739699),(66,33068927924691641815554673181344263306316288876566),(67,9298167906338032844830),(68,9187519003931036016754),(69,963884131992879242),(71,4685749180932399450771056817864735),(73,66528171712567),(74,6775032984586063433319696501571615),(75,34156139364758386114945066),(76,465561778348699365992519241062476078055511),(77,581898014790542433616583876655),(78,968387729405567022),(79,5829819724262903169071),(80,132503030603822),(83,127008090284239),(84,76171182131347190535766170),(85,2515308503279485165888258095636502),(86,8117414166479464726673),(87,9335174025161289031864),(88,409845160357314579),(95,1544765462204956694),(96,14563418144),(98,17044175241230),(99,8338914727845095194738),(100,9187518998982025461928),(101,9335174030111171952847),(102,121510397894811),(104,517972787932028935),(105,7584186416),(106,58830448975883),(107,65892213116161468580454455),(108,1360118426701742121),(114,338961285132419011977949706181134395883634),(115,1504330933032574990),(118,156547503022194906266844678020992598204422),(121,421997657215505529257503794614824891318303),(124,9335174024612539990130),(125,8523413695980551921847),(126,1121523314097201198),(127,12323460956023358677071),(128,581899526390633384715977121825),(129,307651651085891813954608257774360625143830),(130,47834259308566),(131,117659959279767),(132,76473745564589931191795826),(133,13577312604388663763017),(134,138553499271200),(135,1121523315238363340),(136,55010367980502328143437856),(137,1121520016366944279),(140,623989487246500252725117640736),(142,586849774873455586068528357398),(143,9335174025155248054305),(144,1139547609688113266),(145,139104395567159),(150,539796866832282964988069666830),(153,544998782669381687),(154,27202970889757340920266758),(155,1116994969887236129),(156,16644833438),(158,9335065929421363060851),(161,1540347079158325279),(162,1013430325232271517),(163,986399382491619485),(165,15033139232),(166,9335106467319594090611),(167,76473450475237594376036466),(168,66499000662538279307149450),(169,11437373169107428827143),(171,100948663637102303597707278),(173,3947868971642803986461),(175,1121528813870309583),(177,5111783787106052186673450977951859),(178,5132066194895909285795033840681146),(179,376862),(180,41875103893066900871162440650368221206),(182,421969244703354975981790823339307602886662),(183,1139547609418842205),(184,75264524664630714949877807),(185,9298280541962410467443),(186,70730462414636361049301023),(187,34155733464320174276730894),(189,8782565639842110285384908540207126),(190,1288047087694594062),(191,1288047087694561294),(192,8523368657781496365194),(194,9335174030109896728734),(196,65893319875754501448589363),(197,1139547610023182369),(200,13355924648407215857675),(201,616563963000163946005651013687),(202,53332421107741),(203,10604380193),(204,837769593967050778),(205,6288255105130876414079235344564255),(206,940943842255763620476385353773),(207,8855364982672240377944),(208,15101231120),(209,262474420308425731350280232983),(210,1585335794821341216),(212,8892389116448593272946),(214,391858252256043039),(215,222104838832168),(223,13208413748962376736809),(228,13356005718149585920045),(229,123615579906902095955222538),(230,132505042952223),(233,75264155639666801374576808),(234,127004801294382),(236,127007485337689),(237,1035929631335964719),(238,39881505382408465625774246879419555872),(241,1010270297844469834767580012637),(247,75259875432023017860251670),(251,1414163272303001611),(254,15533140412437671641110),(255,8671010155020405497970),(265,4612203991212367454255),(267,129204227498030),(269,1751943688910684175),(270,4766908537162942745316768503562271),(271,1062978719373680686),(272,1040445322906222615),(273,837764100167647279),(274,1040445321497026649),(275,93695994163116321102151711),(276,127008694264015),(277,123155772473377),(279,282282669899700414925699801114),(280,64984374927203939310100506),(281,4036922185888840249218562394648995687376961574),(282,8485984209099603533871),(284,626472924181683600182006702266),(285,8670902062031539986464),(288,35364179619045444489150503),(289,129206173704365),(290,623988277582909994478114914452),(291,72846414721438230353870962),(292,1080943080708104206),(301,136355549855852),(302,11476983854),(303,5132066196407472397690141375299699),(304,1058466322848104463),(309,4132304886632550826000),(310,9187564043225642967086),(311,7505118026275152148489828236681266),(312,23576710133417695275835402),(315,7505070978810781734718419558088734),(316,1013423718766206991),(317,1121523315909517519),(318,15101231311),(319,11437499272096421175327),(321,37783101309035419481268255),(323,284758551158957378383563317290),(324,5131915129939209256279175743225883),(329,17531416866987303042629638),(330,68009714715229411669704735),(332,10588994101595125514272),(333,102816485367922),(334,123708950954017),(335,5755866086190589894703),(336,100617327632498),(337,102816350888050),(339,319903810948424822068940415737287215726639),(340,71032915266509249379713071),(341,9297996782746333306995),(345,7505118023555179703296150748282930),(346,5111783784083626957172986143670387),(348,284758549830683712087677796358),(351,29319735037954830299922472),(352,1035891143395065898),(353,626472924366146531821647741042),(354,9663946783),(357,136904768463029),(365,128655343083563),(366,71032915243979706371031154),(367,75264303254155632900464673),(368,71032915284528045935706158),(370,76473450461724046782029938),(371,34714165492930016496899826983520864225566054940703),(372,571994494771501847447356047391),(373,11437499269896189689875),(377,1040430481513177223),(379,75264155648675650097758323),(381,747785607533313108377456795690),(384,626472924366164547869290889416),(385,120410080493651),(387,8522940745992001486887),(388,1040445326933155886),(392,8338860649461973041266),(393,309514329482560009116032688150),(394,76170370127769742374002721),(397,67707889642668919229775894),(398,9335174026812032729202),(400,9298240006267967594703),(401,9187564045424867795058),(404,1121520012877864993),(405,19109822793423367188100046196108943382),(406,193528878342176),(408,307043890308155370335036063782),(410,51509917566327511716527200114661572614),(412,5131991912447705426618610010775599),(413,542264285463246707644705357856),(414,86446239810636085341716511),(415,3911169165219880075336),(416,132503030833198),(418,623997044324491785664011559027),(420,11142887295272188502030),(422,1013423726350540889),(424,72543851202616101191286928),(425,102266796490799),(426,9335174030110903435433),(432,1139534415279677597),(434,136904298446881),(439,30830486416546749686562822),(440,2332729662324020583085567151235103),(444,7464753747913861870062463093432397),(450,36574212297353739012333590),(451,119857236893723),(452,8486466158039661658246),(457,1121520566727778418),(458,8671010108833265868823),(459,8670983144970063683718),(460,75264635318065312367788238),(462,174273801043974),(463,131951059410991),(464,9187577550176570228920),(465,31736221446968253834412038),(468,279792282563706816537764642822),(471,37782510941167465194053658),(472,916177787546131378791088799762),(474,1585399025263910944),(475,2442101759200079616564388025573551380258611227),(476,276887973036918224417305723566735580994081216612417546),(479,136355549806624),(481,123323420671536547729367072),(484,328070587713935261378736514046296269783071),(487,71032915284526946693070962),(488,16644522142),(489,1053968764427460658),(490,517963990765641781),(491,14228750535),(492,127008425828559),(493,436892599731879950),(494,7139717699650942731038497636958214),(500,136354475982880),(501,61479330391011064914006987279859900422),(502,1139547608681250930),(503,1139543211977146528),(504,58829979639878),(506,856757880895007686586643243027),(507,986406529787338866),(509,8670956120620299018355),(511,990912329042026643),(512,1044962122311319758),(513,22747295638928515260835987432075865954586244415518),(514,71032730763038616022237231),(516,134152364900451),(519,517290349550174368700421426915617247027247),(528,114852565058373787259985949),(529,66192267688615845080326166),(530,76473745587089785239273586),(532,777500097263769102872543199291),(535,4464621029226292109350),(537,71032693923594763643371676),(538,1032518461565258786913173037082),(539,1085491219684130973),(540,777500097263769103972054827067),(542,846787561083497463969036558358),(544,6309498121124226056239),(546,8670987641972487200814),(547,626472924144758580237777051762),(549,66193153172863779785138198),(550,833263249386504239),(551,120410819158130),(552,75264524660127114650861615),(553,117112149532786),(555,8560329705972183662639),(556,71032730754029767500193839),(557,120410684416114),(560,963886882650996851),(561,9187564043226314375215),(562,1121520566324584562),(565,8670987639222432776239),(572,8523413684433464639535),(574,1008927827130237128),(575,69823804979453883109654575),(577,75264524642109965081051183),(578,8707921672960638025775),(579,9187537021624724111406),(580,927828387811295254),(581,119859249930267),(583,8670987648569691291695),(585,623997044324487282064853745711),(586,1121523315976249390),(587,1540279456911474710),(588,1040455773166034990),(589,1139539913509019694),(590,2332729673507765141262236626706454),(591,1058470171138678830),(592,1044962122310950958),(594,1040449725315334286),(595,1121520016166215837),(599,8080642292017880162350),(601,113652235457531251960594505),(605,69823804979453883109933103),(606,63779392602162),(609,13872496541113814548536),(611,1040455772629164078),(612,1121523865061081256),(614,71032952232041246001872943),(616,9335137998015349202990),(617,704545),(619,7505073451668582870645960121663535),(620,10551893420373029634070),(626,916146661986501892092209881143),(627,16644522030),(634,36574175471406391864254511),(642,355814610286411807),(646,124252666609715),(648,8892344053510391963671),(656,1139543212648104124),(668,121510733349021),(671,75264635322574959376261330),(678,124259378307186),(680,1396198901371297830),(681,8486430115495793778730),(684,58830449360938),(687,563013732679901244),(688,886401642377635721902182293551),(689,123159598186640),(690,10552465399517012033567),(691,76473745564587181741637746),(694,193520556802136),(695,17594266599438),(698,16926990841650492131688462),(700,299615645461810701747874029590),(709,129208120270962),(711,15436898419),(712,15705333875),(730,43435407302687),(733,13577348635934796931113),(734,297137346941367964621597106216),(741,9335174016915689930866),(746,8855486620552029077654),(747,4169428061659701960721),(748,391843406298734606),(755,3357699280767509741582),(764,9187577556224219463794),(782,1058458625931321514),(789,9335174029561348718773),(791,202317723697256),(792,1657386792527921200),(793,9335174024612942643314),(794,202317723697200),(795,202317723664432),(805,139103052914721),(811,11437526317885521584175),(813,134154512908402),(815,124258908258418),(827,139104933027954),(828,136905641074802),(829,136905640812658),(832,63473070155292609173970966),(837,9335169523759611019379),(838,626472622134709627167352127603),(839,1135041810500321395),(846,1693419988130267224),(849,1693419987324829752),(850,1121528813467205789),(852,1837521980254511180),(859,68725986557981),(863,37783175023969513712836634),(866,1711436585663037500),(868,1711436585126035516),(880,62128917250080),(884,66526963794007),(887,13651153631026661179442),(890,213308745809960),(891,222652312666118),(892,224851335921670),(893,224853617901608),(895,3449143),(897,3514655),(898,3547451),(899,416),(904,846816880043695580120248672326),(905,15032655903),(910,213310893555784),(912,136903090692231),(914,220455571390504),(916,623997044324473768516387455091),(922,128658296430691),(923,136904298930380),(925,463901001343385614),(933,517946396431958042),(934,1044953869195321459),(935,139100906021032),(937,3547447),(938,1585329197751664672),(941,34759864332729216101974071),(943,1693419988130209847),(949,3285347),(950,3318099),(952,224306009833544),(955,9335174030111171772494),(957,26391433527334),(959,1139539913509404845),(961,3514703),(962,409860003831472142),(971,3514711),(972,1585399025262854176),(973,355810211233259546),(975,1139543212648259791),(977,3514715),(980,10551929453568162258970),(984,542278793642921171429886263318),(986,409860005374984223),(996,1058466322848489614),(998,9298240006267967348906),(1002,1010267275345448851108805279782),(1003,123709622509772),(1004,1013428127551111282),(1015,68727060914224),(1016,68727060914280),(1019,37783212025555599678210098),(1021,1121520015696437393),(1024,428),(1028,1139547611097440334),(1031,3449191),(1034,11585118278274758623261),(1036,563016481593065532),(1039,66528238829624),(1041,9298167939323515895838),(1042,420),(1043,424),(1045,30790016974870),(1051,927828394320977935),(1063,1139514622124212257),(1066,1139543211977138336),(1075,117659959279639),(1117,15033679905),(1118,123155906789409),(1121,409868250168680467),(1129,9150593986729276547159),(1146,100957481266341228218777670),(1148,94909310897861870236352559),(1149,1504255607157899334),(1152,7969961829223347151006),(1153,9298280537014675341427),(1154,11142342353119804121105),(1160,1058473471284658290),(1164,544999334170386520),(1166,4612122900030191558685),(1167,15033565217),(1171,6510280736),(1172,3481959),(1173,517972787932479526),(1174,66527433523256),(1177,14564360395),(1179,14228775057),(1180,3547423),(1183,11142297321521979711530),(1184,9187564043225575850098),(1186,12214525975),(1188,37782510941182860168790047),(1190,11142315338119512449038),(1191,842271545871089778),(1196,139104596893867),(1198,16175079636),(1199,1013430877135569050),(1201,1139547609016713330),(1202,75264635367613152391233704),(1206,3514721),(1207,1121528813870301368),(1209,1657386792527667271),(1210,1540297598853234743),(1214,1540284404713701431),(1217,3099395317540793450536),(1220,123709890977999),(1221,139103322218696),(1222,113813212414094),(1223,1139531116141191322),(1224,3481903),(1229,120407194820742),(1232,17594266632214),(1240,463901001410535438),(1241,3547439),(1243,111834272426527470155358258),(1245,139103053766856),(1246,9150593984536427307062),(1248,3416445),(1249,9335038907277064642675),(1250,1139547609419415666),(1254,1139547610090455154),(1257,139104395993309),(1261,1139547610493419634),(1263,1139547609620979900),(1268,9335133493865563725938),(1271,13208413754460270542886),(1272,8633787858466026315806),(1274,972895731307700371),(1283,3449203),(1286,123709890977992),(1288,63779392733266),(1291,1053968764359983142),(1294,1918659564040838266886),(1295,32340684347767820887670790),(1296,13208332681418425950255),(1297,9298275992726473170974),(1298,3416435),(1299,11142315338119445266446),(1302,1139547610090717298),(1304,16174973135),(1306,76473745654669071705899190),(1307,129207784136843),(1311,1139543212648317098),(1316,1139531116342493384),(1317,138550948626493),(1319,3481963),(1320,1585329197751697440),(1321,139104060407989),(1322,109411771653779054783848495),(1323,8670987648570161209459),(1324,139104597278829),(1325,3416427),(1326,118761685925911),(1328,563012083009683516),(1329,13893181585),(1330,481918149437308975),(1333,34457559077345613054541842),(1334,1058466323049865370),(1335,53332421566495),(1336,4612203994514123972650),(1339,563013732679901276),(1340,136351656067094),(1342,48384350765078),(1346,13577884581334025592879),(1348,15101231182),(1349,1058469622188712090),(1351,968390482010407111),(1353,508960090314432543),(1362,1302574),(1365,977398780709625990),(1368,1017933926604423282),(1370,1139544861244612796),(1371,136905573990569),(1377,8523382168580378509426),(1380,481935743771099215),(1383,15503794342),(1386,1121520016703504534),(1389,9335174018562608398450),(1390,1067469673812541582),(1393,13356005721448725102666),(1397,14020088509751536082989),(1398,1288061932712222749),(1399,1040449725517127830),(1402,66526963761184),(1405,1139539913509298381),(1406,1585335794821423189),(1411,193520556761120),(1412,409860003831472150),(1414,86441553801710807428620317),(1418,563012083009732650),(1419,940939013525403961419945697309),(1420,1058459725509836934),(1421,37781108826483329887191071),(1422,413),(1424,508960090381549647),(1425,124259109585010),(1426,623994324019996184319509495980),(1428,118211593576519),(1430,75264635363109005894017224),(1435,13208413754460270772294),(1436,1121523315976634537),(1438,1121523315976364201),(1439,1121520564311597170),(1446,1121530463808970968),(1448,1139547610761887858),(1450,9335137998015014060238),(1456,891425031574052344718489616454),(1459,11437373169657520209951),(1460,106394770294026689950515216),(1463,1139544861982859464),(1466,1121523865665241272),(1467,8043708259925788590112),(1472,9335151511563212128460),(1473,29319734988390493440786438),(1476,26297235985448724523532298),(1480,896306371617738378730550288463),(1482,8080637785666051260531),(1483,827035228664883611583922954254),(1485,1058470170803470504),(1491,9187537018878160076914),(1493,136904298438801),(1497,9298280541963484373107),(1499,9298240006267967611082),(1501,9298240006267967471818),(1503,1540284404713799735),(1505,1666466567536140370),(1506,9335156015162772258989),(1514,9335174025712856998109),(1515,1139547609419292786),(1517,13577366650333239771233),(1519,76473745650166570851860680),(1521,481918149437284378),(1534,139103053611165),(1539,1053962166820683855),(1540,114852565094406983399596124),(1544,8523377665534265466995),(1550,1139534962686836850),(1554,3800385095994014294027),(1556,1058466873409249419),(1559,37480131907821365445066780),(1561,1085496717980950733),(1562,11437373171306787553299),(1564,986406530055225478),(1568,198465338834984),(1570,1612345298024603689),(1571,127008761258150),(1575,16174932173),(1577,1139534963089514610),(1580,8670983144970533838963),(1589,1139527816330846322),(1590,1040450275608092807),(1594,1139544862318362829),(1597,76171514199764863649734771),(1600,12618090908207934595091),(1602,136903762043084),(1604,1121523315976560841),(1606,8560329705974532849870),(1607,9298280537015010918515),(1608,76171514199764863985320051),(1609,1810649),(1610,75264635300050911911919730),(1612,15033663521),(1613,1139539913106604205),(1616,1139547610493149365),(1617,1139547609687875765),(1618,1139539913039519931),(1619,138555176853619),(1624,8634112154473641828406),(1625,66526963752992),(1626,91277847448039477437923375),(1627,432),(1628,193520556769312),(1632,1017933924591100018),(1634,139104597278893),(1635,94909975052706117683920943),(1638,130306826453197),(1641,123159866687693),(1645,1121511768487010418),(1652,1044962122311327951),(1654,8302021239149329752179),(1655,9335110971468507898056),(1662,1139547611365736648),(1668,13651153627726985224245),(1670,9187460451637516640371),(1672,9150593953743793029150),(1673,10551929453568162258958),(1687,75264155635160452833616006),(1691,6368825186185023938097789209231366),(1693,1139547609755197624),(1694,12618090910408166268950),(1696,1504255607157899278),(1699,9187491979034602586227),(1702,9335174015815440072885),(1703,1139547611298889960),(1706,10603651095),(1707,517973337956999210),(1729,981904030141407378),(1730,53332488683552),(1731,139102986346675),(1732,120960977551507),(1733,1139544860908757149),(1734,136905372737753),(1738,128107668996300),(1739,71032915275520298536501362),(1740,13355929156954645700650),(1744,6510313504),(1748,1139547610761625714),(1756,1008919579853389968),(1757,981902925864427635),(1762,1139547609687883890),(1763,8338910223695174844530),(1764,9335174026812368273522),(1765,202317723312173),(1774,1040455773166624934),(1776,986402131404865678),(1778,1139528917520367730),(1780,1666447868322136114),(1781,616562451916671906465533198450),(1790,11437499272096421175334),(1792,10551803340134145040398),(1794,127008760782983),(1800,1121528813870399654),(1801,11585118260682304167978),(1803,1040450824827379878),(1805,76473745587107379573063794),(1811,26296202859679909463449614),(1812,1657386792527921249),(1814,113260301246479),(1815,164378196393990),(1816,3039585),(1817,1139539363686375538),(1818,1121528813870391410),(1819,481917599077490714),(1820,157786428866592),(1821,15033106464),(1823,995415378779332754),(1824,1139539913509134509),(1826,1139543212648366256),(1830,12987016787981905813536),(1833,8634112154473709068347),(1835,127008760971369),(1836,108207494967663784778072111),(1839,15101231249),(1840,4243233054552609906714),(1841,7748434218219788238904),(1842,121502545149984),(1845,8486430102296889712670),(1846,8117553800061971415155),(1847,13577348635934797389872),(1848,963886882651021427),(1850,16175079625),(1851,1121528814205984944),(1852,8597223194671640666322),(1854,1139547610761617589),(1856,1139547609419653289),(1857,517963990832963606),(1859,1139547610761887925),(1860,12765628834750780792858),(1862,13355929156955920621615),(1871,12987052816778052313120),(1875,131955691208848),(1877,1085491215857999887),(1879,1139539913106628796),(1880,1013430323420307610),(1881,7600878300365559554063),(1884,16980320444),(1886,78617229123606),(1887,1058466322848104590),(1889,108202698242195238399959087),(1891,85214298890262),(1894,9298276032309361516649),(1897,9298240006267967209642),(1903,563014282167197728),(1905,9150404784419448447030),(1910,12618117945200271351830),(1915,11437499272096421175318),(1928,963872585442344983),(1929,28110587807869520008265734),(1934,11437373169657520111647),(1945,109412398870107956040917039),(1947,9187564045425672847533),(1949,1135026959375073312),(1950,1824026575072108616),(1951,9298240006267967193133),(1952,1837537373954220104),(1953,1058470171944239243),(1957,1842038771873669164),(1961,1751932692720738310),(1962,1121530463808970936),(1965,1139539912234213546),(1969,1751930493697449994),(1972,37782510941167465194053654),(1977,921139219441970303187357696050),(1978,1121528813467697312),(1983,13872496542763753201720),(1985,1121528813869506649),(1986,891425031574052344718489354278),(1987,1058466322848104531),(1988,11437526291494759424041),(1992,9150666051479267893455),(1993,1121528813869989997),(1995,1139547611366039759),(1999,1823983689688825871),(2006,11585037196439035723823),(2009,111829881547431942942285874),(2018,1121528813870096557),(2021,1540284404713799750),(2022,11585118260681968443421),(2027,113259361722383),(2033,138546586230899),(2035,1121528813870317752),(2043,1824007880823758854),(2044,91277847339953085911261201),(2046,108203104088588605979025455),(2060,1139547609688113333),(2062,1058470170803527819),(2063,14905478146905801613352),(2066,963872581348958266),(2070,132503030800430),(2071,1121530463808970977),(2078,1139531116342124698),(2084,1499182),(2086,126458200178759),(2087,138548934877277),(2097,1139544861915750605),(2112,1531950),(2119,75264524642109967363121334),(2127,8671010166567827783815),(2129,16644489273),(2139,10604478497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2537134 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59202ecafb021d 0xb40268c850326 0x6dc1c180fc819f 0x5440118c9b0016) (w 0x14dc1e0821f14a6 0xb41a980cf0c32 0x8e2c082cd009a 0x1a0c66284770a7d)) (q (w 0x33e6428c1106ba 0x3766428e8106b9 0x353a02dc05b1159 0x184c26881b70d0a) (w 0xd4c02d85c10246 0x16e016804d059a 0x22a206fc26f0471 0x1eb450380df160e))) (q (q (w 0x224c1468b1d104a 0x2ce206fc04d005a 0x6da07ec5c9191a 0x142459c877f2032) (w 0x5063708e4d095a 0x7bc09781310771 0x229c02e88a9086a 0x1c1c3d68a070282)) (q (w 0x22ac1468b1d104a 0x176c16688931166 0x2ba02ec04d005a 0x17242d385a503e2) (w 0x171c67e8958815f 0x2e6c22b85f307c6 0x6d40d8861b0efe 0x16c02e8aa4825f)))) (q (q (q (w 0xed429f405d81be 0x192445484310cc2 0x1eb450384e50c9a 0x22ac1468b1d104a) (w 0x1604026802d1126 0x321460880dc8263 0x37c098805c81bb 0x12b471d405d915a)) (q (w 0x7c2268fe701bf 0x1742e081231c8a 0xb4026805b154a 0x17655288ba80b7) (w 0x2c743f6862f1165 0x186405784570b5a 0xb416684850bfa 0xb3402e812f009a))) (q (q (w 0x4be02d802d009a 0x362a098c05d00b5 0x5063428c990c96 0x2adc25680991931) (w 0x224c14686490cc2 0x1e0c2c084d3031e 0x209450388010f2e 0xb34097813106a6)) (q (w 0x331204cc05b009a 0xa3444941318c96 0x4c4330864902a3 0x16040a08099036e) (w 0x16c0978825140e 0x13944554099809a 0x2842098c02d1126 0x209450386490312))))) (q (q (q (q (w 0x281c04c81308283 0x16c269812f104a 0x7c48f4099915a 0x13402d80990b82) (w 0x2f54356401f805a 0x2bc0db86852032 0x12540db405b8e6e 0x18642a0848514a6)) (q (w 0x2f5422b405b80b6 0x16c0d8849b0efe 0x294c30c873680b7 0x2b3c1ae4099a032) (w 0x2dd455b81f10d06 0xd0a057c5c90e6e 0x2a2c75780230276 0x16c0db80af18b2))) (q (q (w 0x7c2978099059a 0x322011c04d005a 0xf041ae80af8e6e 0x6c46628c9b0d06) (w 0x13400f852f0046 0x262a011c2cd005a 0x6dc04c8541015e 0x2be33081408133)) (q (w 0x1cdc06e8ab71152 0xb3400f805b0b02 0x326016804d0046 0x8c13d813d16ed) (w 0x150475783430ff6 0x26406483570366 0xb34016804d003e 0x16040a088a881bb)))) (q (q (q (w 0x186436886610046 0x16c04c80c90a82 0x7c166802d009a 0x26400e80dc8133) (w 0x33145e284c88133 0x26439b81230362 0x326166804d003e 0x262c2e380af0d59)) (q (w 0x1cdc06788a90192 0x13400f805b0b02 0x26401182cd005a 0x15041f08c9a8047) (w 0x7e00f80990046 0x8e00f81191125 0xc8445688fb114d 0x20043c1835f003e))) (q (q (w 0x17c412e83a70b56 0x7c7698627090a 0x28dc005405b805a 0x2ecc642808307fe) (w 0xd142d287290052 0x13402d85c11c22 0x2a014c02d003e 0x362451b84590932)) (q (w 0xf0452b80a9176e 0x7c01680291866 0x193408a83028053 0x2094503828d0e96) (w 0x10c473c86b280b7 0x192432682ed0cc2 0x1d4c2c0828d1dee 0x20e4128a07196e)))))) (q (q (q (q (q (w 0x17dc100805b1125 0x17bc02d4099878e 0x17da057c5810402 0x32601a83c70446) (w 0x8a067cc850569 0x160404c8aa51176 0xa406788a90c4e 0x8e026802d003e)) (q (w 0x12345c4851f1641 0x229c6a088fb00ee 0x10fc45688b91166 0xa34324864d08da) (w 0x88c2fb83a71126 0x8c1a980c907f6 0x20044128783140e 0x33c45486270b02))) (q (q (w 0xb4026801f0052 0x324427e4023859a 0x324c736409998f6 0xaaa04cc5e90132) (w 0x11d42408501015a 0x6dc1658687169a 0x10ac13a8bb306ba 0x17041668e77194e)) (q (w 0x13400f8023068a 0x8c0678099005a 0xa4016801f009a 0x17dc05788928047) (w 0x26601183c10052 0x209450381510c99 0x160404c8ccd0862 0xc52011c0230052)))) (q (q (q (w 0x7c0864029954a 0x321452e80828133 0xa342c0864d0862 0x262041c825140e) (w 0x8c01440ad8046 0xa60568893003e 0x22b425680690259 0xb416680a705ee)) (q (w 0x7c18a40ad809a 0x2be04c8893154a 0xb445681d91e75 0xfac45540c9803e) (w 0x281c0a980cf9172 0x134c65b88250ea6 0x43644980dd851a 0xb42c985db0192))) (q (q (w 0x43404c40c9803e 0xb42c985db0052 0x2132011c023003e 0xa3410e891d027e) (w 0x224c45688b902ce 0xf1c184800b003e 0x43c4548035005a 0x13401683c70c3a)) (q (w 0x218a014c023042e 0x224c0148aa5015a 0x2b408888a8815b 0x22b445c88ab0a1e) (w 0xa6014801f059a 0x12b426b8e311971 0x3e1a056c0a707b2 0x218c326809b1336))))) (q (q (q (q (w 0x16044128065140e 0x22a4032c28d091e 0x22b4449828d015a 0xa601680290192) (w 0x1de43b8838d11e9 0x24e403a81ca8137 0x1d64008783196e 0xcfa056c0610301)) (q (w 0x10c4454864d096a 0x218c09d8501015a 0x147c614809b00ea 0x11bc3c18a070a12) (w 0x20946d0884d095a 0x229c35b86e11002 0x176c45688b91166 0x224c14684e30b26))) (q (q (w 0x264016801f0052 0x158c34789648133 0xa404c8f3704e6 0x7c016804d059a) (w 0xa601181b1036a 0xc2445e81010015 0x134c4498065154a 0xb41e380350052)) (q (w 0x314185837080cb 0x3d458d822716ce 0x1d4c14688631c5a 0x12e45904099996e) (w 0x91423d8e708137 0x4ec04d85090a02 0x740c78023036a 0x22e404c88a7115a)))) (q (q (q (w 0x134c0328893003e 0x26e01685930052 0x46c37c86090d51 0x6640fb86c9033e) (w 0x26c525904f109a 0x1d4c382805d02a6 0xa3458e8cb7102e 0x224c45688b91166)) (q (w 0xa4269801f059a 0x36e4121409b80ca 0x26c79b8ca704e6 0x7c016804d00ca) (w 0x43405780238046 0x7c01685930bb6 0xc22011c0230052 0x15fc01b818306a6))) (q (q (w 0xf1c39b89890a06 0x22e2014c27b19da 0x224c11d84a701ae 0xa413d88a9003e) (w 0xb34016804d0046 0xa7406e8aa480cb 0x164c2ed80651126 0x1340118029003e)) (q (w 0x1ea2014c2cd005a 0x22a404c80f5066a 0xc47e6884d012a 0x24e43a987050f06) (w 0x218c1468cb71002 0x164c44988b9114e 0x8c00f804d005a 0x24cc6a340318052))))))) (q (q (q (q (q (q (w 0x14c45d5857f1d4e 0x33c07b81ee80cb 0x69c03240999156 0x31b47a1800a8137) (w 0x2832030c0610106 0x10c43a685010b8e 0x1f042c2864d0c92 0x18445481530dee)) (q (w 0x4541008a8b0e6e 0x66418781f70236 0xb3404d8a4b109a 0x8c01685930bb6) (w 0x224c146801f1172 0x281c65b87050ea6 0x1860268029104a 0xe7c7eb8b970c6d))) (q (q (w 0x22ac40a884d1756 0x1c143c18aa500c2 0x32dc40087ed1366 0x22cc453828d163a) (w 0x7c01688931172 0xc4014804d0046 0x20e26a88a88063 0x1bc71381130ae9)) (q (w 0x16047c987f680df 0x13248478a4b03ea 0xa340378863034e 0x224c45c88a7106a) (w 0x40bc3308029059a 0xbb47ba890318f6 0x7c64784271fce 0x13401685c11b1a)))) (q (q (q (w 0x1afa014c0230062 0x22e443188ab0916 0x134011889305be 0xc600f802909a6) (w 0x2094503828d0131 0x1bc0308aa480df 0x224c26985930bb6 0x13400f80290062)) (q (w 0x323c7ba4031805a 0x63c01885c11b1a 0x13400f80230052 0x3da4455401f805a) (w 0xd72011c8ad1172 0x1542328deb088a 0x131c24f800b0622 0x162c6448321090e))) (q (q (w 0xb8418988a88053 0x22e44538f691156 0xe5411d8893115a 0x7c0268dc910c6) (w 0x8ec24482cd005a 0xb400f8863072a 0x2c1a02acaa50063 0x22a44568b1d0f5a)) (q (w 0x7c0188055004a 0x74a012c2cd005a 0x3f45d383c11b2e 0x1ac1e780890642) (w 0x1342c58dc9004a 0x9600f82cd005a 0x24232840506b9 0x15631384848063))))) (q (q (q (q (w 0xa9422f81b506b6 0xa401882dd1b8e 0x162c6e483211912 0x2a9445d80248053) (w 0x14c45d5835080c3 0x2a945d390b70782 0x162c243806100d6 0x9400e8029031e)) (q (w 0xb34016804d003e 0xf340a480a880c3 0x13340d8805480d7 0x11ac1e0835d0b8e) (w 0x162c6e483cf00d6 0xd6c0da8b2480ab 0xb746e3845f054a 0x24153406b8b16))) (q (q (w 0x1e2c5806b000e 0x184003805506a5 0x3724012801d0052 0x7c166802d009a) (w 0x9c33c83d6800f 0x1c2e085f91222 0xb4026801f0b16 0xd641804007859a)) (q (w 0x1cd402887a88013 0x32dc49c88631162 0x100c437401f800e 0x961e8800710d6) (w 0x12bc00d8c850945 0x128a013c09d06fe 0xa66428009151e 0xa41ab83bb1491)))) (q (q (q (w 0xe9c09f85068053 0x1cd448e8ae3109a 0x22b445c81671162 0xa400588b3005b) (w 0x9c449828d1872 0xf44003870714b6 0x7c4544027806a 0x37a4016401f804e)) (q (w 0x296c00588b30e6a 0x281c14680350e0e 0x79437a4029904a 0x89c5b38f530cd6) (w 0x1cd472981c90f52 0xb3445c81671162 0x296c65b87531272 0xa2016c28d0e0e))) (q (q (w 0x224c00f802d001a 0x3600380271152 0x22c439a80510005 0x1ae400388af115a) (w 0x7e44980250007 0x17fc03a81e31c99 0x22cc45388631162 0x1eb445788ad1172)) (q (w 0x224c00f8b1d0fda 0x218c0238007001a 0xaca006caa51176 0x2094503852f0e6a) (w 0x224c146800d000e 0x960718ec6803f 0x2134218853109fe 0x2b8c7e6864d074e)))))) (q (q (q (q (q (w 0x22cc0b388b10e6a 0x281c65b87051172 0x1c3838a5b104a 0x7c449828d001a) (w 0x22a46868b2c803f 0x643248fb30cc2 0x218c45588b10e6a 0x1c4128a07115e)) (q (w 0xa3400f800d154a 0x13541cc40279126 0x199c1b189828053 0xa445b8b37037e) (w 0x180c300843108da 0x301c4db864d0cc2 0x229c45887351ca6 0x203c16688af1166))) (q (q (w 0x1c4128a07051a 0x9c449801f001a 0x9dc0c58018803f 0x134c449828d154a) (w 0x2094503818f029a 0x9e00f800d000e 0x2872016caa50539 0x166421f81e7038e)) (q (w 0x644326866b1256 0x1cd4729904d0392 0x22bc45c88a71162 0x1c1c52d880f059a) (w 0x11e4128a07051a 0x9c449800d005a 0x1c00f801d09a6 0x32d43168e8c801b)))) (q (q (q (w 0x22cc45887351cb2 0x26cc44982cd115e 0x296c412880f196e 0x3600680070e0e) (w 0x3e44454894514f1 0x340008166803f 0x9e1da80a68003 0x1ea4094801102d9)) (q (w 0x4611380f51a26 0x136455894503dd 0x46454801102cd 0x2c743d68593004e) (w 0x9e65b87531272 0x177c2ee805b1155 0x38a447d83f1074e 0x2c743f68391071a))) (q (q (w 0x14645988010f06 0x1443b8807502cd 0x1d54726846f06f2 0x1eb44568027114e) (w 0x20043c18b1d0fda 0x9ec00840279166 0x32dc3a989390b26 0x254576884c80ab)) (q (w 0x1e0c65b893902ce 0x9c02a88a71002 0x164c2c880010022 0x1d4c49c8893001a) (w 0x600388b1196e 0x132008c0db03dd 0x134c09b805d029a 0x224c1468001031e))))) (q (q (q (q (w 0x2f7a013c007059a 0x2026c9c31376 0x16b43f840559176 0x22cc458829d0802) (w 0x164402a801d1172 0x1c0008027001a 0x5436a4001954a 0x22e4193884d0a76)) (q (w 0x3984532811711f2 0x218c14682830416 0x1c1444988b31162 0x9e0038001196e) (w 0x2f7a02ac22515e9 0x361202dc9bb131e 0x16c455828903b2 0x45445885911912))) (q (q (w 0x30bc3008d9880c3 0x144237828902c2 0x18445387551c9a 0x1eb400688ad077e) (w 0x1ae43838a5b163a 0xc9c730820b1166 0xa3400388b114ca 0xd82028c0011126)) (q (w 0x229c010884d1d72 0xb3445b801f1f12 0xc9c65b87530b22 0x7e14688b114ca) (w 0x3224253805b070d 0x5455a4021822a 0x18c41a40158a5e 0x54455838700e2)))) (q (q (q (w 0x14400f8021114e 0x82c7308a65064e 0x1e0c00685911162 0x9c00380011002) (w 0x40f2006c893051a 0xafa00ac9df08c2 0x1fbc0d2875504ce 0x22b454280051152)) (q (w 0x9c58e87ed0f5a 0x84c65b8705198e 0x22e41468a65065e 0x224c45888b3001a) (w 0x22aa002c001000e 0x1424274843109fe 0xe9c08a8c090dde 0x865d58a84803f))) (q (q (w 0x1794002801f116e 0x331c1058e610bfe 0x1fb445988b11172 0x32dc3828b1d102e) (w 0x1c1c52d8825140e 0x224c14680070002 0x372c1994005801a 0x367fb83d50ec6)) (q (w 0x40f400a80c302d5 0x22dc00688ab0a76 0x213419381150d72 0x29940ad81530266) (w 0x22cc458828d1cc2 0x1d4c58e87ed1126 0x63c0038001196e 0x3600284d3003a)))))))) (q (q (q (q (q (q (q (w 0x25f200ac0911bc1 0xeac57e81eb0b7a 0x134c4538e290fde 0x22aa028c8b30bfe) (w 0x24400a818d0022 0x1fb43d68a8500a2 0x63c4008797163a 0x4645b83a709a6)) (q (w 0x22dc00880211159 0x331c08a85e5003e 0xa341058e610bfe 0x22cc45880271172) (w 0x2c7440b87ed1126 0x20945038cb70e0a 0x1c000870714b6 0x18aa000c00d000a))) (q (q (w 0xb344e68425057a 0x19c2002c001000e 0x3653b8d8508e2 0x461be898d021d) (w 0x2b7200ac05d077d 0x2e04368835b07ca 0x7e0488a6317fa 0x1ba431a850914b1)) (q (w 0x7e269801f073e 0x1fb400f86610ebd 0x7e4568b1d1016 0x30ba013c2691ff1) (w 0x82c52a85e50756 0x2534077821a80a3 0x180431680ab0e3a 0x207c2dc847300a2)))) (q (q (q (w 0x296c65b89b3125a 0x229c59082f50e0e 0x22c44318159003e 0x134c45684b70d72) (w 0x1e5c0408496803f 0x18b434e40519002 0x1604330877b1d1a 0x398c32f865b059e)) (q (w 0x1c1c52d8b1d1016 0xea2030c2810416 0x229c513877b00ee 0x125c02880f705a2) (w 0x21340ad80610862 0x22b425b801f0456 0x1e5c65b89b309a6 0x22dc458820b1002))) (q (q (w 0x400c8893002a 0x564598007077e 0x1e64256816f14a1 0x7e58e87ad115a) (w 0x14645980150002 0xd22030caa51176 0x6340348091073e 0x63c166801b06a6)) (q (w 0x258c5f181151366 0x36a41938fad0502 0x1c1c52d8e8d0bfa 0x1c1445880050b02) (w 0x1c0308051196e 0x14600080151126 0xeb425680f91155 0x22cc45688a71642))))) (q (q (q (q (w 0x17f45a8850900a2 0x1c1c2ac8a5b1d1a 0x163403088b10416 0x1c00a80050b02) (w 0x1fc200ac8930002 0x22bc45c88b70b5e 0x1c00a88b11166 0x22e420788b680a3)) (q (w 0x22cc45880510b26 0x1c1c3f6881714b6 0x224c00084e7163a 0xca028c007002a) (w 0xedc0114033818e 0xcc45480f50f52 0x22cc0008893059a 0x163445688b91162))) (q (q (w 0x5465b8939115e 0x8a030c167000e 0x8e00a889301c6 0xcec1ee830d00bd) (w 0x4540928039096a 0x3d43d48d13124e 0x401182e91152 0x22e445888b31126)) (q (w 0x2c743d68061115a 0x5465b87531272 0xe443b84023800e 0x2f6c0d280750a36) (w 0x8c45386e11c9a 0x22e445888b31126 0x2c743f687ad115a 0x1c4c0b38007002a)))) (q (q (q (w 0x2014006402382ce 0x9940d787251e7a 0x25c0858e1304ce 0x32dc58a87ed0e0a) (w 0x1a4c00088af163a 0x22e42ff88ad00a2 0x8c10588b3002a 0xe600388b11126)) (q (w 0x3cf4455838b028d 0xe9c402800d0a1e 0x17943e0876b109a 0x218c2c384211c26) (w 0x2c5440b870514b6 0x2c7465b87070506 0xe42c9820b0bfe 0x14434988930002))) (q (q (w 0x22e400388b11166 0x3601188ad002a 0x99450e836b12f9 0x25c61a803d04ce) (w 0x1d4c26981c30e76 0xe64008797196e 0x25f44b98f3d0ad9 0xe42c387c10972)) (q (w 0x1e5c52d8e130bca 0x2c543d687ed0e0a 0x2c7465b88010e0e 0x8c105800d09a6) (w 0x22c445c88ad0bfe 0x5444980011166 0x474455400d800e 0x38c58488a916de)))))) (q (q (q (q (q (w 0x12b426a84db0e6e 0x1634552863310c6 0x224c27380050cee 0x160068001000e) (w 0x12fc00ac30712e9 0x22aa011d0a300a6 0x442682e7162e 0x22e445888b31126)) (q (w 0x1c1449c8b1d102e 0x1c40087a3196e 0x6ac07f8a888073 0x31c7588ab11152) (w 0x1ed44d088ab022a 0xb34431803901c6 0x1e0c00688930002 0x2a94003858d1002))) (q (q (w 0x113c13e4051800a 0x14c40428501114e 0x1ed44d088ab022a 0x22cc449803901c6) (w 0x3400088b91162 0x59c003870714b6 0x1600280510b26 0xe64b1843114f9)) (q (w 0x3400380011c65 0x9e01381a080a3 0x22cc4588051114e 0x44f480051126) (w 0x32dc4d9800d000e 0x428c27a840e80a3 0x445b88b900bf 0x1c1c52d88170fda)))) (q (q (q (w 0x14458e88b11166 0x1444982cd000e 0x331c286855e80c3 0x16045428bab1496) (w 0x22cc45888b91e66 0x1fb4000800d1126 0x296c65b8705163a 0x1c00280610e0e)) (q (w 0xca41e8400580a2 0x2a94002800d216e 0x27a40138a8880a3 0x22cc00688930002) (w 0x14465b89b31162 0x17c45b4027800e 0x2c7440b87ed059a 0x17e3838a5b1166))) (q (q (w 0x21345f1815d14c1 0x17c01088b91496 0x2c743f680271172 0x224c00088b31162) (w 0x1c0288005001a 0x24b472b88ae8003 0x37f426581b90386 0x224c16685912146)) (q (w 0x139c65b8753116e 0x53c4534005800e 0x3645588b1046a 0x134c0748385177d) (w 0x428c26589270996 0x22dc16688ad000a 0x2132002c8010f2e 0x3bdc6fe85110092))))) (q (q (q (q (w 0x8665b8753059a 0x195c45483390019 0x32dc3a988b7115e 0x1416690a30042) (w 0x22c400c886309ce 0x360008893000e 0x4172857d10a9 0x251425f843c804f)) (q (w 0x8400680271152 0x20043cb80052146 0x22c445b886309ce 0x6400382cd1126) (w 0xa0420440058002 0xc9c2fe8a651d1a 0x159a006c6d50da2 0xaf46c383ed1a9a))) (q (q (w 0x9e4e684250576 0x25ba024cc410b7d 0x187c1aa81f1190a 0x17042d381710906) (w 0x224c001816680a3 0x1c166858d004e 0xbb47aa4003800a 0x6dc0dc86851bfa)) (q (w 0x48c2c884950b4e 0x37c4ed405f8b82 0x1c001805f0b82 0x44498cb70ea6) (w 0x70c1194003800a 0x22c445787350416 0x20943838a5b101e 0x224c35c800700bf)))) (q (q (q (w 0xb342c680270006 0x32013c005000e 0x296c45888ad1cca 0x19dc4ed84ad0e0e) (w 0x9c2e080510b22 0x1c16688930006 0x25f2001c0050002 0x1d6c44d80e9017e)) (q (w 0x3a1c30f8c851152 0x3d5425682ed1926 0xd7c0db8685169a 0x1442d284a10372) (w 0x1c16685910b4e 0x400285c10246 0x3bdc5528d54801b 0x17c4498cb70ea6))) (q (q (w 0x9e44986b9000e 0x81c6ab8237061d 0x3dcc62288050e4a 0xf4c4578735056e) (w 0x203c65b87051162 0xa340138825140e 0x1a4c35c80071126 0x361c2124027800a)) (q (w 0x163401389d3139a 0x140008007059a 0x1cdc51a40618006 0xc03085c10836) (w 0xe0028001059a 0xaec6c381091c35 0x27342128c9508ea 0x16340138677145a))))))) (q (q (q (q (q (q (w 0x740028007059a 0x75455540278006 0x1442d2841507de 0xb342c8800d0b4e) (w 0xc00e818f000e 0x400280270b82 0xc01385c1023e 0xf4a001c001000a)) (q (w 0x110a002c8b71fc6 0x1ed43b689a1024a 0x311407981af01c6 0x19ac0e4864d04fe) (w 0x1cd445c88630cd2 0x24e445883d3115e 0x296c4078cb70ea6 0x2094503828d0e0e))) (q (q (w 0xc449800d954a 0x1af47464027800e 0xf4c39a805f14ca 0xa343838a5b1162) (w 0x9c02fc89300a3 0x224c028805d000e 0x11c4544027800e 0xb3472986610052)) (q (w 0xa4016800c8053 0xa3432680050862 0x281c01388930e6a 0x160038003104a) (w 0x16002800700bd 0x22ac08a8ab11461 0x22a408c89490f52 0x22b445c88630066)))) (q (q (q (w 0x142c68001059a 0x1c0018cb71272 0x1054000400d9126 0x138c0718102804f) (w 0x218c01388a70086 0x1c2c682cd115e 0x36552800d000a 0xb3406386571151)) (q (w 0x32dc3a980050b1a 0x22dc0068007115e 0x22b400188b900ae 0x3b0c03e83a28053) (w 0xe4c51888a7184a 0x31c0ce88a9186a 0x2c7440b858d059a 0x296c412880f0ea6))) (q (q (w 0x70c4d98cb50e0e 0x22e465b87051c26 0x224c458820b0e76 0x340038003115e) (w 0xa402b80050002 0xa600188b9115a 0xb620a84271fad 0x22bc105873b0052)) (q (w 0x224c00380011162 0xa602e800d801a 0x1f40f5819d1439 0x10644538c251d86) (w 0x1cec61a80a5106a 0x82c65a81c31c26 0x224c45788b90052 0x2c7440b80050002))))) (q (q (q (q (w 0x32dc38287531366 0x1c1c52d8825101e 0x1c45884d30006 0x1a9400c4005801a) (w 0x455290b710c6 0x36002800d031e 0x22bc105802d0e75 0x1c00088931162)) (q (w 0x28c2002c00d000a 0x154453400d8726 0x3e2457586fb0786 0x1eb4002828d0cc6) (w 0x384c3a98b1d102e 0x224c65b87050416 0x12014c0031172 0x6ec2a8402d80aa))) (q (q (w 0x22a437d8f4b1586 0x1d4c40b8cb3033a 0x82c709870714b6 0x1eb41e18cb70e0a) (w 0x2ec7444033963a 0x130425b8ac914d6 0xcc4558f3b0a1e 0xb445381a51d3e)) (q (w 0x2c743d680050052 0x22e444988010f46 0x428c01040298006 0x218c4498001059a) (w 0x3f5c0ab40218032 0x29e421384670516 0x10dc288835d1152 0x22ac14f81a7008a)))) (q (q (q (w 0x8401388a7048e 0x22dc01488ad1cea 0x1e0c00c889310c6 0x1c00088b11002) (w 0x22da00cc4e7059a 0x1d4c00282cd0046 0x134c4008797196e 0x5402940198032)) (q (w 0x1e5c65b875305ea 0x3047f340159002 0x6e46fe802185da 0x32dc3a985911c22) (w 0x249c7c186c48047 0x2c7440b8e770bfa 0x10e421484dc804f 0xe6c33d8f3b1926))) (q (q (w 0x40b413681b7095a 0x1c1445c80270682 0x2dda013c8ad196e 0x250455280e50142) (w 0x22b401182cd02be 0x400280191126 0x840cd4029800e 0xa44548aa510c6)) (q (w 0x1400c8023004e 0x224c65b87531272 0x22b400380030002 0x2514041402180ba) (w 0x37f416c82ed1fce 0x16441468e110372 0x640108e35059a 0x224c65b8753000a)))))) (q (q (q (q (q (w 0x134a010c0070002 0x1b046d0856d0d52 0x6ec0e086fb1a6e 0x22b44a68253007a) (w 0x181473b8e3504c6 0x72474685590bfa 0x82c2c085911c26 0x1c1452d80210926)) (q (w 0x32dc38387ad1366 0x224c45888b9163a 0x1c0018001059a 0xeba000c019000a) (w 0x224c45c88ab0916 0x16000887e8007 0x12001c0031159 0xd6c0044007a092))) (q (q (w 0x32144fa835c8013 0x114c02c401982e6 0x141a783d08043 0x9e1a780048047) (w 0x22a2014c353000d 0x3c57d825f01da 0x22ac4d087850006 0xfcc431848b115a)) (q (w 0x163c24785db0046 0x7c007c893000e 0x155200fc8b30046 0x84536813f07ce) (w 0xdc00582a108b6 0x860118721006a 0x84016c00310c5 0x3e00f8029001e)))) (q (q (q (w 0x26ec3e48413013d 0x110200fc035006e 0xbdc1de8f5b1a5e 0x22aa010c01f021e) (w 0x224c43188ad011e 0x14240a540338052 0x8c0148721006e 0xdc019800e806f)) (q (w 0xc458c8b9a806f 0x162c59e8c89167e 0x1c84003800f006e 0x22aa007c0230052) (w 0x224c0038863052a 0xc41cb84328063 0x3c01180290e42 0x3c14e88bb001f))) (q (q (w 0x2449b8834801f 0x32dc45c89b3120a 0x218c45882db14e2 0x22cc003800f115e) (w 0x1e41ce40098046 0xecc30182910666 0x38dc14381950f0a 0x22ac2ac8d5717c6)) (q (w 0xb6c45687350916 0x22cc45788631162 0x24003800f1126 0x2401640318d72) (w 0x330400540098062 0x16340118721006a 0x22c4245822e8063 0xde00380011126))))) (q (q (q (q (w 0x2400780290062 0x10c47e5400990c6 0x4fc17d84ff06be 0x179442683a70a72) (w 0x22c45c85ff0842 0x3ec01a88a9009a 0xa42c880331912 0x22c445988930012)) (q (w 0x270452d88ad05b6 0x26cc40087970e0e 0x8c003800f196e 0x40f458a88b88013) (w 0x2c660845b0b02 0x45408b8035109a 0x4004822f006e 0x224c01180290e42))) (q (q (w 0x3c16d88b11166 0x38fc0904001800e 0x443140099b06 0x22cc0ba80068003) (w 0x64318001001e 0x6000829d1176 0x1c24780cb0005 0x3e2c780230002)) (q (w 0x8c00080df0309 0x27c00c83888063 0xe9c39084190816 0xd439082c10016) (w 0xa444988b10416 0x1c00780230002 0xe01880030062 0x3e1f98c4f0eed)))) (q (q (q (w 0x18847e28f970db5 0x3c2c88b3d036e 0x17040c28ca11926 0xc620c88348033) (w 0x1c4588a2700da 0x38440dc8cb71366 0xd1401188930b22 0xa400080030032)) (q (w 0x40940b440338046 0x10e454889b1e22 0x10c1f983c91155 0xa400380190066) (w 0x8c000800302be 0x8c00780008007 0x16342a68a30801f 0x40118185001e))) (q (q (w 0x41918022801f 0x64007802c8033 0x1634006400f8006 0x4001800f006e) (w 0x6a4228400d8046 0x196c33c8a30801f 0xd400582a108b6 0x3c01480370e42)) (q (w 0x1c0118001001a 0x420a88630006 0x414e88bb0003 0x12a44544001804e) (w 0x5dc06d84ad06be 0x218c24486e10b6a 0x22b40008e2d114e 0xe01380071166))))))))) (q (q (q (q (q (q (q (q (w 0x1c41b8249114d 0xc5d5800b8002 0x3804426400387a2 0x444988631c5a) (w 0x1c40087030006 0x224c19e88628007 0x1c40087030002 0x141a78002801b)) (q (w 0x8c02588bb0007 0xe013800b0006 0x249a002cbab1069 0xf6c07081291706) (w 0x229c44984890f36 0x1c0008e2d115a 0xc224895c8017 0xbc06d8ad5001a))) (q (q (w 0x2c000800707a2 0x1c0c00085648017 0x2c45480071002 0x1a9445d400190c6) (w 0xf44000818f216e 0x3bb445540018006 0x601380008007 0x39bc45b4007860a)) (q (w 0xa6c000400b9166 0x3e19b8000801b 0x200cc2190001 0xc7c0004023929e) (w 0xa61928000804f 0x2016c0070429 0x4204000402f868e 0xde1a580008067)))) (q (q (q (w 0x2021c3170001 0xa8c00040458632 0x12e6528000808f 0x2026cca30001) (w 0x336c00040519cfa 0x156629800080a7 0x202bc0070269 0x1d3c0004059a03a)) (q (w 0x17e720800080bb 0x2030c1450001 0x1c1494001909e 0x1ae00381a280c7) (w 0x1932003c00702f5 0x3ac05a80b71962 0x9c27b8dc480df 0x22447718646804f))) (q (q (w 0x1f3c5b040719962 0x3c7203acf6304e2 0x9c5164077a146 0xc45b4027939a) (w 0x18603090b680fb 0x234c4de843b0359 0x20043cb88a90e22 0x21fc58688aa8103)) (q (w 0x23bc7668ffc8107 0x1cea042c89111d2 0x22bc43f855304c2 0x17b434540898066) (w 0x27bc034835f080e 0x21fc2a981c30e76 0x24a410088af116e 0x22cc0198045104e))))) (q (q (q (q (w 0x1a2c11e868c8117 0x154a045c08b008a 0x23e019858f0642 0xbc413880b11439) (w 0x99448c8f7f071a 0x198c009807313de 0x22ac39d81c3127e 0x22bc45b887f1172)) (q (w 0x24a44c88b1d1016 0x154c1f988b3104e 0x3d4001401390c6 0x20043cb8863116e) (w 0x23c009887f09a6 0xcc00c81b703c2 0x29c445740138402 0x24a445888b3010a))) (q (q (w 0x8040198013104e 0x1ac0be40138116 0x1ae2fe825a8033 0x642b740858be6) (w 0x17cc2fe800a8033 0x22bc43f8019049a 0x200438188630bb6 0x212005cb1d0fda)) (q (w 0x22c2009c0130b1e 0x22bc45b887f0ac2 0x4c45988271252 0x195c45b40138066) (w 0xcc41286ff115e 0xa2042c87f09a6 0x29bc456408b8f9a 0x22a4586884d1756)))) (q (q (q (w 0x3afc206825f1156 0x176c00c80691c5a 0x218c40087030026 0x23e019887f115e) (w 0x16cc19880e30655 0x23c4588e59142e 0x21fc2eb81c3106a 0x24a435c8863115e)) (q (w 0x23e4598033104e 0x6bc14282ef05a5 0x1bfc3bd826704ca 0xb2048c1c3104a) (w 0x1ccc04882011e7e 0x2eec1d388c31f3e 0x1cc190840d1156 0x175c00c88351c5a))) (q (q (w 0x1c0c2ed858f115e 0x218c43f80919002 0xa143c683b0812b 0x9c450f86f91722) (w 0xcac03780f101ea 0x24ac2d885b3041a 0x396439a81c314e2 0x24a445788b91162)) (q (w 0x296c43f8097904e 0x2544318707144a 0x23e019808f1166 0x407a04ac18b1175) (w 0x1cec3bd80d91f3e 0x2660e188271322 0xa1404c82010115 0x3c7416c8281051e)))))) (q (q (q (q (q (w 0x1bfc2c788af0386 0x21fc26980f5104a 0x22e45988630066 0x16cc16c836b0571) (w 0x39640e18a711256 0x3d445788b91162 0x21fc26980330133 0x209437f88271252)) (q (w 0x22cc04a808b10c6 0x1a2a009c013011e 0x163c51f8613008a 0x199c1e940458026) (w 0x1bc0788a1f050a 0x16dc49583310656 0x21fc4588e590386 0x24a443188af116e))) (q (q (w 0x23e4128a07104e 0x23a04dc0e30add 0x11601986b9008a 0x28fc5aa82010111) (w 0x3d8c3e740898196 0x784195820d1f0a 0x48c51081b70662 0x21fc45887350386)) (q (w 0x1ae43148863115e 0x1a4c04488271252 0x4c2c78033008a 0x20043818018808b) (w 0x22ac11888ac8033 0x428c16b8179082a 0x176c00c80691d7e 0xcc41286ff0386)))) (q (q (q (w 0x22403b88a88113 0x209437f80131c5a 0x6402288b90386 0x218c45780330bb6) (w 0xbc4169407790fe 0x6fc0d74089850a 0x83410285830dee 0x1cec00c806f01e2)) (q (w 0x281c41389290ade 0x209437f81c30112 0x83437c87d4813b 0x1cec03780f103d6) (w 0x2094503856f1362 0x209c49481c30b36 0x27e0188e2c80df 0x22dc04e80a180da))) (q (q (w 0x287204ec033115e 0x15640688607007a 0x344201ec73b1aae 0x219416b84150d36) (w 0xf450f8369002e 0x28843248089051e 0x27c40e18ffd037e 0x288c439886f10ea)) (q (w 0x209c494809d10da 0xcc4128a070dfe 0x1b141ef8f128113 0x2f403182b11032) (w 0x71400b892a813b 0x15bc0be80d5013a 0x192440b88010e06 0x24a42598825140e))))) (q (q (q (q (w 0x5e58e880b104e 0x221c1588f411031 0x3acc20a80630df2 0x2f400b807900e6) (w 0x3b8c44586490966 0x1c44488cb1111e 0x281c044888910be 0x209c412880b1252)) (q (w 0x4c0198077163a 0x321401d4017808a 0xb6417680f51152 0x209437f81c305a6) (w 0x7b478e403b8066 0x166c7c2838f06da 0x2da2031c1c31442 0xcc75f8eab0832))) (q (q (w 0x25b4716807180d2 0x176c00c806d1002 0x106441e40778066 0x26c03f806d117e) (w 0x1140198077013b 0x1ba03bc8630026 0x20fa037c0190b06 0x1dd403185830832)) (q (w 0xa3c7cf86f90fa6 0x18a4518835b0076 0x1bfc41389290d26 0x1cc03f8079104a) (w 0xf201dc03300da 0x2e41578c45143e 0x1d44d082d705b2 0x160c7fe892b071e)))) (q (q (q (w 0x1cc01d88c1118a 0x70c037807900fe 0x209c49486930c52 0x27401988250dfe) (w 0x814024403b8066 0xf64d8873b03d6 0x3b7c28084311421 0x21ac04385e10a6a)) (q (w 0x101c75583a71046 0xcc4138a4f1462 0x21b44f8887510de 0x58c411404980d2) (w 0x39ac454841f1d56 0x342401e8049106e 0x3ff4510835f071e 0x21b4437887513e2))) (q (q (w 0x20944948a070076 0x18a40198077104e 0x4c00b8693008a 0x8b4135401790fe) (w 0x28c4d8873b03d2 0x229a01dc629058a 0xc603f806d0062 0xb5c16c82850076)) (q (w 0x134c43f80f50386 0x22bc01988250dfe 0x4e43180170026 0x24dc344806b0da5) (w 0xcc1cf824d0aa6 0x8040054017801e 0x4c2c780170ef6 0xcc2ed80190386))))))) (q (q (q (q (q (q (w 0x36c2ea400b915e 0x321417686ad05ae 0x5e34281b31a9a 0x34ec3578d950d61) (w 0x5c4548f1d05da 0xcc41286ff0386 0x18644578685009a 0x2e009800b00a2)) (q (w 0x6ec3bd82671165 0x2c04888b2802f 0x2e43f88630066 0x1ae4007862b011d) (w 0x281c5278096807b 0xf44598827104a 0xcc005887f10c6 0x38bc016400b8026))) (q (q (w 0x27c019402d807e 0x22bc00c806d0016 0xbaa00cc0330bb6 0x64431403d81d6) (w 0x284037401990fe 0x22434988630c52 0xcc45780190016 0x1bc03f8808807f)) (q (w 0xcc3498863009a 0xfc35c808f0c52 0x640058013115e 0x38b2005c87f0066) (w 0x1bfc78e803b039a 0xcc45781c3104a 0x2c43f84d3055a 0x2a00cc8630026)))) (q (q (q (w 0x2a01dc0190116 0x2c01d8095010a 0x209c49480988077 0x21fc26988250dfe) (w 0x218c019803b0016 0x21201fc0191166 0xec01f800f0c56 0x2e009800b0032)) (q (w 0x4e43f8863004a 0x36c45484a5114d 0x1fc03489a10f52 0x3e4200cccb71272) (w 0x78402e40258022 0xa04100832b0052 0xee65b875305b2 0xec00b901f04a5))) (q (q (w 0xb6416b8f9f055e 0x32dc4d98753007a 0xa14177882a802f 0x5e403c8073143a) (w 0x90201dc0330376 0x125c25e8471071a 0x2e405d8c811056 0x34c30186010076)) (q (w 0x20043cb8017049e 0x22cc0bc81150066 0x1a42c880251152 0x5e01980130032) (w 0x22c201dc07f114d 0x5e019803b002e 0x24e44d087a90441 0xc400b403b996e))))) (q (q (q (q (w 0x381423f40178066 0x26a012c033004a 0x5e43f8863002e 0xca00fd09f003d) (w 0x229c018c8630a0a 0xfe2ec88a8807b 0x43c010804b1b75 0x22b2010c0330022)) (q (w 0x20d4455849d082e 0x15bc034806d003e 0x3d41f985930066 0x4c00b80211152) (w 0x4e4010c03d10c6 0x11601e80130452 0x7c40087970005 0x3d401985d900d2))) (q (q (w 0xf40098017116e 0x218c02288a90042 0x1414453400390fe 0x8b401640178066) (w 0x1934168825704b2 0x9457785810862 0x3d4078817d1152 0x26cc50380db01d6)) (q (w 0x32dc412856f0e06 0x7e2ed80331002 0x7c2c88025007d 0x8a40088138803f) (w 0x860348013007a 0x12744268bab1159 0x1b441a88ab0106 0xb601988010e06)))) (q (q (q (w 0xb4400879700f9 0x84454803f87e6 0x6408a81791d7e 0x7c03485930066) (w 0x18c2010c013007a 0x93419582d703da 0xe9c2ff85e504a2 0xfcc0168de11162)) (q (w 0x1fb465b875300d2 0xcc3838a5b163a 0x1794128832a805b 0x22c445b85ff0b76) (w 0x1c1c52d8b1d0fda 0xfc1d38de0808b 0xcc034802d008a 0x22a408a81791166))) (q (q (w 0x842c880250032 0x22e42c98033003e 0x660098003007a 0x234c1c680b106dd) (w 0x7e454831b0102 0x12b42318bc31699 0x1c2010c43b1a7a 0x200401d896d022a)) (q (w 0x4c001803d0032 0xcc04d806d00d2 0x33a40f984ba804b 0x112c456402d9bba) (w 0xb445480f5116e 0x164424980330b22 0x7a01dc4150066 0x1cc45480f507e6)))))) (q (q (q (q (q (w 0x15bc01d841500f2 0xc00c84930b26 0x164401688a901ea 0xcc009803d004a) (w 0xe017887f10c6 0x162007c00f0c55 0x2cc02b40138796 0xe9c0208367172a)) (q (w 0x22b40ac8d410b6a 0x138c269801d117a 0x329c5064019822a 0x4543c1801912be) (w 0xcc04a80c51002 0xc26980f5031e 0x191c23885e6803f 0xd9c37b87c10b0a))) (q (q (w 0x49c0958a07020a 0x314412843b1d06 0x229c716801f1156 0xc26980f50066) (w 0x19485b401f8bb6 0x164c00f887e804b 0xb63898002803f 0xee001818f00c1)) (q (w 0x6426c402d805a 0x1e0c38188a71c5a 0x24c45b40199002 0x12c41fa85e6807b) (w 0x38b445b81fd1156 0x1e5c38180f5114e 0xb441288010f46 0xc269887f003a)))) (q (q (q (w 0x22ea00fc01f0066 0x62016c0030076 0xcc001818f004a 0xc269887f01ea) (w 0x134c01e887e8033 0x39a00cc0190006 0x20043c188a71c5a 0x6600c8033003e)) (q (w 0x281c40087970041 0x1e5c03e84d3104a 0x3d401988ab1002 0x21fc00c802d09a6) (w 0x38b406240198006 0xc269887f01ea 0x6400581150066 0x42dc001400b805e))) (q (q (w 0x7e45d80028033 0x63c412834d03f9 0x134c43f80f5003a 0x64001800b005a) (w 0xdc431802f003e 0x17ac06680288007 0xbfc369800d00a6 0x27145eb812100ba)) (q (w 0x1cda005c31d0cee 0x31ac72f400da0c6 0xc85b81970002 0x38c0038cb68003) (w 0x229c018887e8033 0xe8456d401f9176 0x21fa010c677088e 0x1e5c0a14017802e))))) (q (q (q (q (w 0xc25f88010d02 0x219c5d590a3116e 0x134c85b887f032e 0x218c00f8017003a) (w 0x48200bc037005e 0x19dc4e98c750e6e 0x34005401d8006 0x1ea005c0030cee)) (q (w 0x130a006c003065a 0x3485188b70996 0x38c00387b91022 0x218c43f88af115a) (w 0xcc001802f0552 0x324c161400d802e 0xcc01782a90036 0x240200fc00300f6))) (q (q (w 0x7c4b180430b96 0x22ca00fc003005e 0x2ca4351400d801a 0x16bc2bc801b1022) (w 0x22dc07187d9000e 0xaa4431887f115e 0x34001802f0066 0xbc459801f2146)) (q (w 0x38e40274007802e 0x22b454984b91156 0x22a4431887f1166 0x11e2006c017005e) (w 0x33bc1b98c4705e6 0x162c60e8b2300be 0x6e001802f0066 0x8c0db838103fd)))) (q (q (q (w 0x6c02a801300be 0x32009c0030b16 0x70c217400d800e 0x21fc45988af116e) (w 0x22a4006800b0037 0x4c0178033000e 0x10c6f24007802e 0xc2088a310a42)) (q (w 0x22b453788aa8017 0x2c20a88a910c6 0x1e00b80070f3e 0x2e00b80df014d) (w 0xc00380171c66 0x21fc00c88ae801b 0xc017803310c6 0x6602183ec8027))) (q (q (w 0x2f7a006c00d0025 0x2f5c70b8cd308fa 0xbc01082ff03e2 0x7e001800f002e) (w 0x1cdc25680190071 0x219c454801f0c66 0x1c001802f001a 0xc719800d07d2)) (q (w 0x77200cc007002e 0xac256808d0f62 0x76c17f81f917ae 0x2e04297856700ce) (w 0x8c4c7805b06ea 0x11c0048035004e 0x3c33b89cd145a 0x41c43388a90066)))))))) (q (q (q (w 0xbc00c80070b1a 0x6c0068003002e 0x3445480330032 0x10c4b14009805e) (w 0x137464984751b8a 0x340c2801d0736 0x2600b80090006 0x38cc004800d07d1)) (q (w 0x1e00b80070006 0x600380011175 0x22e4071829902fd 0x218c43f88ad1156) (w 0x29c1fb8069095a 0xbc13d810f0022 0x60008003002e 0x218c45681d90845))) (w 0xbc00088671152 0x9e42b74003802e 0x219c019800310c6 0xe00b802f0002))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1121523315237961760),(1,1121523315506397216),(2,136904298438672),(5,127008627154976),(9,15436333088),(10,1040398040282357815),(11,206),(13,9150666050926558240815),(23,183),(25,46),(27,159),(65,86446239702565086440972317),(83,127008090284239),(175,1121528813870309583),(434,136904298446881),(617,704545),(695,17594266599438),(1003,123709622509772),(1075,117659959279639),(1117,15033679905),(1180,3547423),(1222,113813212414094),(1335,53332421566495),(1353,508960090314432543),(1627,432),(1877,1085491215857999887),(1886,78617229123606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2537134 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x1b442680051159 0x22ac2b780831526 0xbc01988631166 0x219c0018cb71272) (w 0x601780011152 0x29bc2b78eab1159 0x219c00188631156 0xcc000815f1152)) (q (w 0x60098017005e 0x2c3eb8ebd1319 0x21fc07180a706fa 0xe00b8863005e) (w 0xc45484bf0029 0xbc43f8001116e 0x5443f40018026 0xd9445b84bf005e))) (q (w 0xe00084d31176 0xcc00184150035 0xd9400b802f09a6 0x1b80011176) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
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
  intro h32 h55 h59 h61 h76 h95 h96 h97 h104
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2537134 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1023,(R u104 Z1988 104),Z2756⟩,⟨⟨Z322,Z4038,Z322,Z322⟩,Z1235,(R u98 Z2158 98),Z3001⟩,⟨Z558,(R (R Z1443 u76 76) u96 96),(R (R Z2325 u111 111) u125 125),Z3335⟩,⟨(R Z750 u31 31),Z1791,Z2488,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1069,(R u104 Z2054 104),Z2794⟩,⟨⟨Z349,Z4061,Z349,Z349⟩,Z1277,Z2211,(R Z3094 u59 59)⟩,⟨Z627,(R u95 Z1484 95),Z2344,Z3488⟩,⟨Z792,(R u98 Z1839 98),Z2623,Z3738⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3914,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1114 82),Z2083,Z2912⟩,⟨⟨(R u65 Z440 65),Z4109,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),Z2235,Z3197⟩,⟨Z652,Z1546,Z2369,Z3547⟩,⟨Z934,Z1886,Z2678,Z3773⟩⟩,⟨⟨⟨Z276,Z3965,Z276,Z276⟩,(R Z1178 u119 119),(R Z2114 u97 97),Z2965⟩,⟨⟨(R u12 Z517 12),Z4140,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u95 Z1373 95),(R Z2275 u76 76),(R u63 Z3265 63)⟩,⟨Z681,Z1751,(R u63 Z2396 63),Z3598⟩,⟨Z970,(R u104 (R u98 Z1932 98) 104),(R (R Z2721 u55 55) u61 61),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,(R u104 Z2039 104),Z2767⟩,⟨⟨Z331,Z4044,Z331,Z331⟩,Z1245,Z2166,Z3010⟩,⟨(R Z562 u76 76),Z1453,Z2329,Z3380⟩,⟨(R u95 Z764 95),(R Z1796 u97 97),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1074 u81 81),(R u104 Z2058 104),Z2859⟩,⟨⟨(R Z378 u40 40),(R (R Z4068 u32 32) u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,(R Z1285 u81 81),(R (R Z2221 u111 111) u123 123),Z3113⟩,⟨Z632,Z1506,Z2355,Z3495⟩,⟨Z812,Z1854,(R (R Z2645 u119 119) u123 123),Z3747⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3944,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),Z2091,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4115,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1331 82),(R u12 Z2241 12),(R Z3201 u61 61)⟩,⟨Z659,(R u127 (R u95 Z1594 95) 127),Z2375,Z3572⟩,⟨(R Z940 u17 17),Z1893,Z2682,Z3787⟩⟩,⟨⟨⟨Z300,Z3971,Z300,Z300⟩,Z1192,(R u34 Z2119 34),Z2971⟩,⟨⟨(R u12 Z522 12),Z4157,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u95 Z1384 95),Z2285,(R u63 Z3270 63)⟩,⟨Z719,Z1765,(R u63 Z2402 63),Z3632⟩,⟨(R u18 Z981 18),(R u104 (R u98 Z1943 98) 104),Z2732,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1044 u17 17),(R u104 Z2043 104),(R Z2779 u50 50)⟩,⟨⟨Z335,Z4049,Z335,Z335⟩,Z1254,Z2179,(R Z3017 u114 114)⟩,⟨(R u12 Z575 12),(R (R Z1470 u31 31) u61 61),Z2333,Z3399⟩,⟨(R u12 Z778 12),(R u34 Z1813 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3718⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3901,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z1083 18),Z2064,(R Z2881 u55 55)⟩,⟨⟨Z400,(R (R Z4074 u32 32) u96 96),Z400,Z400⟩,(R u18 Z1293 18),Z2226,(R (R Z3120 u123 123) u128 128)⟩,⟨Z638,Z1510,Z2359,Z3506⟩,⟨(R u82 Z906 82),Z1868,Z2653,Z3760⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3951,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1141,Z2097,Z2947⟩,⟨⟨Z455,Z4129,Z455,Z455⟩,Z1355,Z2252,(R (R Z3224 u125 125) u128 128)⟩,⟨Z665,(R u127 (R u95 Z1599 95) 127),Z2379,Z3578⟩,⟨Z953,(R Z1900 u97 97),Z2692,Z3794⟩⟩,⟨⟨⟨Z310,Z3977,Z310,Z310⟩,Z1218,(R u34 Z2131 34),(R Z2989 u50 50)⟩,⟨⟨Z529,Z4163,Z529,Z529⟩,Z1398,(R Z2300 u61 61),Z3319⟩,⟨Z723,Z1777,Z2458,Z3641⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),(R (R Z2747 u119 119) u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1058,(R u104 Z2047 104),Z2787⟩,⟨⟨Z343,Z4055,Z343,Z343⟩,Z1265,(R Z2195 u59 59),Z3088⟩,⟨Z622,(R u95 Z1475 95),Z2339,Z3463⟩,⟨(R u12 Z784 12),(R u98 Z1828 98),(R (R Z2615 u55 55) u59 59),Z3724⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3908,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),Z2074,(R u104 Z2897 104)⟩,⟨⟨(R u1 Z423 1),(R (R Z4078 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),(R u12 Z2230 12),Z3177⟩,⟨Z646,Z1534,Z2364,Z3539⟩,⟨Z917,(R Z1877 u33 33),Z2664,Z3764⟩⟩,⟨⟨⟨Z249,Z3957,Z249,Z249⟩,(R (R Z1155 u31 31) u55 55),Z2106,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4136,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R (R Z1367 u31 31) u59 59),Z2261,(R Z3228 u125 125)⟩,⟨Z671,(R u98 Z1736 98),(R u63 Z2388 63),Z3593⟩,⟨(R Z964 u81 81),Z1905,(R Z2699 u114 114),Z3803⟩⟩,⟨⟨⟨Z317,(R (R Z4019 u32 32) u96 96),Z317,Z317⟩,(R Z1230 u96 96),(R u98 Z2151 98),Z2994⟩,⟨Z551,(R u12 Z1414 12),Z2311,Z3327⟩,⟨Z735,Z1781,Z2474,Z3670⟩,⟨(R u82 Z1010 82),(R (R Z1982 u40 40) u55 55),(R Z2751 u125 125),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3842,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1025,(R u104 Z1991 104),Z2757⟩,⟨⟨Z323,Z4039,Z323,Z323⟩,Z1236,(R u98 Z2160 98),Z3003⟩,⟨(R Z559 u76 76),(R (R Z1445 u76 76) u96 96),(R (R Z2326 u111 111) u125 125),Z3337⟩,⟨(R u95 Z753 95),Z1792,Z2499,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1070 u81 81),(R u104 Z2055 104),(R Z2802 u114 114)⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,Z1280,(R (R Z2217 u111 111) u123 123),(R Z3096 u59 59)⟩,⟨Z628,(R u95 Z1485 95),Z2345,Z3489⟩,⟨(R u12 Z795 12),(R u98 Z1840 98),Z2636,Z3739⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3916,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1115 82),(R Z2086 u33 33),Z2922⟩,⟨⟨(R u65 Z441 65),Z4110,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1325 82),(R u12 Z2236 12),(R Z3198 u61 61)⟩,⟨Z653,(R Z1547 u96 96),Z2370,Z3553⟩,⟨Z935,Z1887,Z2679,Z3774⟩⟩,⟨⟨⟨Z287,(R (R Z3966 u32 32) u96 96),Z287,Z287⟩,Z1182,(R Z2115 u97 97),Z2966⟩,⟨⟨(R u12 Z518 12),Z4153,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u95 Z1378 95),Z2276,(R u63 Z3266 63)⟩,⟨Z700,Z1752,(R u63 Z2398 63),Z3603⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R (R Z2722 u55 55) u61 61),Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3858,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1038,(R u104 Z2040 104),Z2768⟩,⟨⟨Z332,Z4045,Z332,Z332⟩,Z1247,Z2170,(R Z3013 u114 114)⟩,⟨(R Z563 u76 76),Z1455,Z2330,Z3384⟩,⟨(R u95 Z767 95),Z1799,Z2525,Z3704⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,Z1076,(R u104 Z2059 104),Z2870⟩,⟨⟨(R u104 Z383 104),(R (R Z4069 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,(R Z1286 u81 81),(R (R Z2222 u111 111) u123 123),Z3117⟩,⟨Z633,Z1507,Z2356,Z3496⟩,⟨Z818,Z1855,(R (R Z2646 u119 119) u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3945,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,Z2093,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1332 82),(R u12 Z2242 12),Z3220⟩,⟨Z660,(R u127 (R u95 Z1595 95) 127),Z2376,Z3574⟩,⟨(R Z941 u17 17),Z1894,Z2683,Z3789⟩⟩,⟨⟨⟨Z305,Z3972,Z305,Z305⟩,(R Z1208 u32 32),(R u34 Z2122 34),Z2972⟩,⟨⟨Z524,Z4158,Z524,Z524⟩,(R Z1391 u123 123),Z2294,(R u63 Z3272 63)⟩,⟨Z720,Z1766,Z2435,Z3633⟩,⟨(R u18 Z983 18),(R u104 (R u98 Z1944 98) 104),Z2733,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1046 u17 17),(R u104 Z2044 104),Z2781⟩,⟨⟨Z340,(R (R Z4050 u32 32) u96 96),Z340,Z340⟩,(R Z1256 u17 17),Z2185,Z3071⟩,⟨(R u12 Z584 12),(R (R Z1471 u31 31) u61 61),Z2335,Z3445⟩,⟨Z779,(R u34 Z1814 34),Z2594,Z3719⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3902,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u18 Z1087 18),Z2065,(R (R Z2882 u40 40) u55 55)⟩,⟨⟨Z406,(R (R Z4075 u32 32) u96 96),Z406,Z406⟩,(R u18 Z1297 18),(R u12 Z2227 12),(R Z3121 u123 123)⟩,⟨Z639,(R Z1526 u32 32),Z2361,Z3524⟩,⟨(R u82 Z907 82),Z1872,Z2654,Z3761⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3952,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),Z2100,Z2948⟩,⟨⟨Z492,Z4131,Z492,Z492⟩,(R (R Z1363 u31 31) u59 59),Z2254,(R (R Z3225 u125 125) u128 128)⟩,⟨Z667,(R (R u95 Z1600 95) u96 96),Z2380,Z3579⟩,⟨Z961,(R Z1901 u97 97),Z2693,Z3799⟩⟩,⟨⟨⟨Z314,Z3979,Z314,Z314⟩,Z1224,(R u34 Z2134 34),(R Z2990 u50 50)⟩,⟨⟨Z530,Z4164,Z530,Z530⟩,Z1403,(R Z2302 u61 61),Z3321⟩,⟨Z724,Z1778,(R Z2459 u40 40),Z3644⟩,⟨(R u82 Z1000 82),Z1958,(R (R Z2748 u119 119) u125 125),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1059,(R u104 Z2051 104),Z2788⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,Z1268,(R Z2196 u59 59),Z3091⟩,⟨Z624,(R u95 Z1476 95),Z2341,Z3464⟩,⟨Z786,(R u104 (R u98 Z1836 98) 104),(R (R Z2616 u55 55) u59 59),Z3733⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3909,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1107 82),Z2076,(R u104 Z2901 104)⟩,⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),Z2231,Z3194⟩,⟨Z648,Z1535,Z2365,Z3540⟩,⟨Z922,Z1880,Z2665,Z3765⟩⟩,⟨⟨⟨Z262,Z3959,Z262,Z262⟩,(R u95 Z1157 95),Z2109,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z512,Z4137,Z512,Z512⟩,(R u95 Z1368 95),Z2266,(R Z3229 u128 128)⟩,⟨Z674,(R u98 Z1739 98),(R u63 Z2390 63),Z3594⟩,⟨(R Z965 u81 81),(R u34 Z1910 34),Z2700,Z3805⟩⟩,⟨⟨⟨Z318,Z4025,Z318,Z318⟩,(R Z1232 u96 96),(R u98 Z2152 98),Z2995⟩,⟨Z554,Z1424,Z2320,Z3328⟩,⟨(R Z747 u31 31),Z1782,(R u104 Z2476 104),Z3680⟩,⟨(R u82 Z1011 82),(R (R Z1983 u40 40) u55 55),(R (R Z2752 u119 119) u125 125),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1027,Z1997,Z2761⟩,⟨⟨Z328,Z4040,Z328,Z328⟩,Z1239,(R u98 Z2161 98),Z3004⟩,⟨(R Z560 u76 76),Z1447,(R Z2327 u125 125),Z3339⟩,⟨(R u95 Z756 95),(R Z1794 u97 97),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1071 u81 81),(R u104 Z2056 104),(R Z2804 u114 114)⟩,⟨⟨Z361,Z4064,Z361,Z361⟩,(R Z1282 u81 81),(R Z2218 u111 111),Z3111⟩,⟨Z630,(R Z1498 u125 125),Z2351,Z3491⟩,⟨Z805,(R u98 Z1841 98),(R (R Z2641 u119 119) u123 123),Z3741⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3917,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1119 82),(R Z2088 u33 33),Z2932⟩,⟨⟨(R u65 Z443 65),Z4113,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1328 82),(R u12 Z2239 12),(R Z3199 u61 61)⟩,⟨Z654,(R Z1548 u96 96),Z2371,Z3559⟩,⟨Z936,Z1888,Z2680,Z3784⟩⟩,⟨⟨⟨Z288,Z3969,Z288,Z288⟩,Z1186,(R Z2116 u97 97),Z2968⟩,⟨⟨(R u12 Z519 12),Z4154,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u95 Z1379 95),Z2281,(R u63 Z3267 63)⟩,⟨Z703,Z1763,(R u63 Z2399 63),Z3613⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R (R Z2724 u55 55) u61 61),Z3813⟩⟩⟩,⟨⟨⟨⟨Z88,Z3860,Z88,Z88⟩,Z1039,(R u104 Z2041 104),(R Z2776 u50 50)⟩,⟨⟨Z333,Z4046,Z333,Z333⟩,Z1248,Z2172,(R Z3015 u114 114)⟩,⟨(R u12 Z571 12),Z1464,Z2331,Z3385⟩,⟨(R Z772 u111 111),(R u34 Z1801 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3706⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3896,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u18 Z1077 18),(R u104 Z2060 104),Z2872⟩,⟨⟨(R u104 Z395 104),(R (R Z4070 u32 32) u96 96),(R u104 Z395 104),(R u104 Z395 104)⟩,Z1288,Z2223,(R (R Z3118 u123 123) u128 128)⟩,⟨Z634,Z1508,Z2357,Z3500⟩,⟨(R (R Z824 u76 76) u96 96),Z1866,Z2647,Z3758⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3946 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1132,Z2094,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R u12 Z2243 12),Z3222⟩,⟨Z663,(R u127 (R u95 Z1597 95) 127),Z2377,Z3575⟩,⟨Z950,Z1898,Z2690,Z3791⟩⟩,⟨⟨⟨Z308,Z3975,Z308,Z308⟩,Z1212,(R u34 Z2125 34),Z2977⟩,⟨⟨Z525,Z4160,Z525,Z525⟩,Z1394,(R Z2297 u61 61),Z3317⟩,⟨Z721,(R Z1768 u33 33),(R Z2456 u40 40),Z3635⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z2736,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1048 u17 17),(R u104 Z2045 104),Z2782⟩,⟨⟨Z341,Z4053,Z341,Z341⟩,(R Z1259 u17 17),(R Z2191 u59 59),Z3083⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),Z2336,Z3460⟩,⟨Z781,(R u104 (R u98 Z1826 98) 104),Z2598,Z3721⟩⟩,⟨⟨⟨Z194,(R (R Z3903 u32 32) u96 96),Z194,Z194⟩,(R u18 Z1089 18),Z2067,(R (R Z2883 u40 40) u55 55)⟩,⟨⟨(R u1 Z420 1),(R (R Z4076 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1299 18),Z2228,(R (R Z3122 u123 123) u128 128)⟩,⟨Z643,Z1532,Z2362,Z3536⟩,⟨(R u82 Z910 82),(R Z1874 u33 33),Z2655,Z3762⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3955,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),Z2102,Z2958⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,(R (R Z1364 u31 31) u59 59),Z2255,(R (R Z3226 u125 125) u128 128)⟩,⟨Z668,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2381,Z3589⟩,⟨Z962,(R Z1903 u97 97),(R Z2696 u114 114),Z3800⟩⟩,⟨⟨⟨Z315,Z3980,Z315,Z315⟩,Z1227,(R u98 Z2145 98),(R Z2991 u50 50)⟩,⟨⟨Z531,Z4167,Z531,Z531⟩,(R u12 Z1404 12),Z2307,Z3323⟩,⟨Z725,Z1779,(R Z2460 u40 40),Z3651⟩,⟨(R u82 Z1007 82),Z1971,(R Z2749 u119 119),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1064,(R u104 Z2052 104),Z2789⟩,⟨⟨Z345,Z4059,Z345,Z345⟩,Z1271,Z2198,(R Z3092 u59 59)⟩,⟨Z625,Z1478,Z2342,Z3465⟩,⟨(R u12 Z788 12),(R u104 (R u98 Z1837 98) 104),(R (R Z2619 u55 55) u59 59),Z3735⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3912,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1109 82),Z2077,(R u104 Z2904 104)⟩,⟨⟨(R u1 Z426 1),Z4105,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R u12 Z2232 12),Z3195⟩,⟨Z650,Z1536,Z2367,Z3542⟩,⟨Z924,Z1881,(R Z2671 u50 50),Z3769⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3960,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u95 Z1166 95),(R Z2111 u97 97),(R Z2963 u125 125)⟩,⟨⟨(R u12 Z513 12),Z4138,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1370,(R Z2271 u76 76),(R u63 Z3235 63)⟩,⟨Z675,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2392 63),Z3595⟩,⟨(R Z967 u81 81),(R u34 Z1911 34),Z2706,Z3806⟩⟩,⟨⟨⟨Z319,Z4034,Z319,Z319⟩,(R Z1233 u96 96),(R u98 Z2154 98),Z2997⟩,⟨Z556,Z1429,(R (R Z2323 u111 111) u125 125),Z3331⟩,⟨(R Z748 u31 31),Z1789,(R u104 Z2479 104),Z3682⟩,⟨(R u82 Z1012 82),(R Z1984 u55 55),Z2753,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R (R Z2010 u111 111) u119 119),Z2762⟩,⟨⟨Z330,Z4041,Z330,Z330⟩,Z1242,(R u98 Z2163 98),Z3007⟩,⟨(R Z561 u76 76),Z1452,(R (R Z2328 u111 111) u125 125),Z3341⟩,⟨(R u95 Z762 95),(R Z1795 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1072 u81 81),(R u104 Z2057 104),(R Z2805 u114 114)⟩,⟨⟨(R Z377 u40 40),(R (R Z4067 u32 32) u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,(R Z1283 u81 81),(R (R Z2219 u111 111) u123 123),Z3112⟩,⟨Z631,Z1500,Z2354,Z3493⟩,⟨Z807,Z1852,(R (R Z2642 u119 119) u123 123),Z3745⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3940,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1120 82),(R Z2089 u33 33),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1329 82),Z2240,(R Z3200 u61 61)⟩,⟨Z657,(R u127 (R u95 Z1592 95) 127),Z2374,Z3560⟩,⟨Z937,Z1892,Z2681,Z3786⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3970,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1189,Z2117,Z2969⟩,⟨⟨(R u12 Z521 12),Z4156,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1381,Z2283,(R u63 Z3269 63)⟩,⟨Z718,Z1764,(R u63 Z2401 63),Z3620⟩,⟨(R u18 Z974 18),(R u104 (R u98 Z1942 98) 104),(R (R Z2726 u55 55) u61 61),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1043,(R u104 Z2042 104),(R Z2778 u50 50)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,Z1251,Z2174,(R Z3016 u114 114)⟩,⟨(R u12 Z574 12),(R (R Z1469 u31 31) u61 61),Z2332,Z3397⟩,⟨Z777,(R u34 Z1802 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3716⟩⟩,⟨⟨⟨Z186,Z3897,Z186,Z186⟩,(R u18 Z1081 18),(R u104 Z2063 104),(R (R Z2880 u40 40) u55 55)⟩,⟨⟨(R u104 Z399 104),(R (R Z4073 u32 32) u96 96),(R u104 Z399 104),(R u104 Z399 104)⟩,(R u18 Z1290 18),Z2224,(R (R Z3119 u123 123) u128 128)⟩,⟨Z637,Z1509,Z2358,Z3505⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1867,Z2652,Z3759⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3949,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1135,Z2096,Z2946⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1343,Z2250,Z3223⟩,⟨Z664,(R u127 (R u95 Z1598 95) 127),Z2378,Z3577⟩,⟨Z952,(R Z1899 u97 97),Z2691,Z3793⟩⟩,⟨⟨⟨Z309,Z3976,Z309,Z309⟩,Z1215,(R u34 Z2128 34),Z2978⟩,⟨⟨Z528,Z4161,Z528,Z528⟩,(R u12 Z1397 12),(R Z2299 u61 61),Z3318⟩,⟨Z722,(R Z1769 u33 33),(R Z2457 u40 40),Z3639⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z2745,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1053,(R u104 Z2046 104),Z2783⟩,⟨⟨Z342,Z4054,Z342,Z342⟩,(R Z1260 u17 17),(R Z2193 u59 59),Z3086⟩,⟨Z621,(R u95 Z1474 95),Z2337,Z3462⟩,⟨(R u12 Z782 12),(R u98 Z1827 98),Z2604,Z3722⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3906,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1094 18),Z2070,(R (R Z2884 u40 40) u55 55)⟩,⟨⟨(R u1 Z421 1),(R (R Z4077 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),Z2229,(R Z3123 u128 128)⟩,⟨Z645,Z1533,Z2363,Z3538⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1875 u33 33),Z2656,Z3763⟩⟩,⟨⟨⟨Z244,Z3956,Z244,Z244⟩,(R (R Z1154 u31 31) u55 55),Z2103,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4135,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,(R (R Z1366 u31 31) u59 59),Z2257,(R (R Z3227 u125 125) u128 128)⟩,⟨Z670,(R u98 Z1735 98),(R u63 Z2385 63),Z3591⟩,⟨Z963,(R Z1904 u97 97),(R Z2697 u114 114),Z3801⟩⟩,⟨⟨⟨Z316,Z4017,Z316,Z316⟩,(R Z1229 u96 96),(R u98 Z2148 98),Z2992⟩,⟨Z532,(R u12 Z1410 12),Z2309,Z3325⟩,⟨Z729,Z1780,(R u104 Z2472 104),Z3661⟩,⟨(R u82 Z1009 82),(R (R Z1979 u40 40) u55 55),(R (R Z2750 u119 119) u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1065,(R u104 Z2053 104),Z2793⟩,⟨⟨Z347,Z4060,Z347,Z347⟩,Z1274,Z2200,(R Z3093 u59 59)⟩,⟨Z626,Z1479,Z2343,Z3467⟩,⟨(R u12 Z790 12),(R u104 (R u98 Z1838 98) 104),(R (R Z2620 u55 55) u59 59),Z3737⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3913,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z2080,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4108,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1322 82),(R u12 Z2233 12),Z3196⟩,⟨Z651,Z1545,Z2368,Z3543⟩,⟨Z926,Z1882,(R Z2673 u50 50),Z3771⟩⟩,⟨⟨⟨Z275,Z3964,Z275,Z275⟩,(R u95 Z1169 95),(R Z2112 u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u12 Z516 12),Z4139,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u95 Z1372 95),(R Z2273 u76 76),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z680,Z1746,(R u63 Z2394 63),Z3596⟩,⟨(R Z969 u81 81),(R u34 Z1922 34),Z2710,Z3808⟩⟩,⟨⟨⟨Z320,(R (R Z4035 u32 32) u96 96),Z320,Z320⟩,(R Z1234 u96 96),(R u98 Z2157 98),Z2998⟩,⟨Z557,(R (R Z1441 u76 76) u96 96),(R Z2324 u111 111),Z3333⟩,⟨(R Z749 u31 31),Z1790,(R (R Z2484 u111 111) u128 128),Z3683⟩,⟨Z1021,(R u104 Z1985 104),Z2755,Z3840⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
