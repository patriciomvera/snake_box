import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2565088 : Store4 := (node (node (node (node (node (lf 90119) (lf 101167352135830) (lf 129758144512170) (lf 1876003)) (node (lf 118209782210711) (lf 56630151028807) (lf 3350935) (lf 13825212494)) (node (lf 88521290514584) (lf 53331750412305) (lf 3457359) (lf 88521290514584)) (node (lf 15906218155) (lf 14832787659) (lf 113259361976336) (lf 15906218155))) (node (node (lf 112161730035853) (lf 101716906541208) (lf 1657386792527724592) (lf 11677859886)) (node (lf 10671595675) (lf 5436416071) (lf 3522847) (lf 827488)) (node (lf 1368103) (lf 16309215443) (lf 3473761) (lf 1368103)) (node (lf 62126769446959) (lf 53332287299617) (lf 113259898847256) (lf 62126769446959))) (node (node (lf 936845490254913672) (lf 1548349) (lf 2007157) (lf 12482773050)) (node (lf 8117414157133615939732) (lf 13893214411) (lf 3326259) (lf 128658296356966)) (node (lf 11879653543) (lf 14295916693) (lf 3244397) (lf 11879653543)) (node (lf 133603213615283) (lf 893029) (lf 117658213859356) (lf 133603213615283))) (node (node (lf 1237015) (lf 1441187618913386528) (lf 2007277) (lf 1876032)) (node (lf 35736342749201) (lf 14832771277) (lf 3547567) (lf 35736342749201)) (node (lf 129205167055019) (lf 53332287348821) (lf 3449251) (lf 129205167055019)) (node (lf 16443154611) (lf 127558852591782) (lf 117658348077086) (lf 16443154611)))) (node (node (node (lf 319495) (lf 1515577) (lf 62129722712141) (lf 983075)) (node (lf 119307817394325) (lf 56630687883271) (lf 3547567) (lf 128656685744206)) (node (lf 417827) (lf 62128917192721) (lf 3293523) (lf 417827)) (node (lf 8707709976289488486540) (lf 14765670602) (lf 126453501706256) (lf 8707709976289488486540))) (node (node (lf 5301854219) (lf 4094124059) (lf 7852679251) (lf 12214337590)) (node (lf 1302683) (lf 7047028745) (lf 3260709) (lf 917600)) (node (lf 88859811084653856798556166) (lf 1744981) (lf 3162467) (lf 88859811084653856798556166)) (node (lf 62126769446929) (lf 1585320401054597152) (lf 126454038577176) (lf 62126769446929))) (node (node (lf 1269911) (lf 35738221977629) (lf 16443662549) (lf 12483035194)) (node (lf 2080595991) (lf 128656686547147) (lf 3506487) (lf 15704391786)) (node (lf 12416589993) (lf 9003002018649834406036) (lf 3375473) (lf 12416589993)) (node (lf 16308953267) (lf 1941733) (lf 126454307012636) (lf 16308953267))) (node (node (lf 30238650327047) (lf 680003) (lf 1941693) (lf 16241279040)) (node (lf 53328528777241) (lf 1695823) (lf 3260741) (lf 53328528777241)) (node (lf 128655344124075) (lf 53332287348761) (lf 3187075) (lf 128655344124075)) (node (lf 16443154581) (lf 66528037642313) (lf 126454441230366) (lf 16443154581)))) (node (node (node (lf 110511187435657) (lf 66524816023607) (lf 15906726061) (lf 11677491246)) (node (lf 7969822190145161576584) (lf 127007486189767) (lf 3522841) (lf 14362083414)) (node (lf 10773348927599370633250) (lf 114912791199944) (lf 3473751) (lf 10773348927599370633250)) (node (lf 96768768688294) (lf 1810525) (lf 9664659472) (lf 96768768688294))) (node (node (lf 5301985287) (lf 103916399648939) (lf 7718199347) (lf 12214599734)) (node (lf 33537051025429) (lf 14564335817) (lf 3211559) (lf 15704342629)) (node (lf 127005875314855) (lf 6241853525) (lf 3342691) (lf 127005875314855)) (node (lf 97318323159184) (lf 106994141370980030466244642) (lf 10201530392) (lf 97318323159184))) (node (node (lf 1728667) (lf 12685107373) (lf 1693419988130267224) (lf 128655343566906)) (node (lf 10738720918) (lf 7315529805) (lf 3277117) (lf 983152)) (node (lf 15637881001) (lf 1540279456911474710) (lf 3506545) (lf 15637881001)) (node (lf 4094074931) (lf 1612345848116297798) (lf 10469965852) (lf 4094074931))) (node (node (lf 12282175639) (lf 1679561) (lf 134156258083004) (lf 786499)) (node (lf 35736342700049) (lf 13960339658) (lf 3211591) (lf 35736342700049)) (node (lf 4094042157) (lf 53332287332377) (lf 3383707) (lf 4094042157)) (node (lf 1396146674501828630) (lf 1925227) (lf 10604183582) (lf 1396146674501828630)))) (node (node (node (lf 614411) (lf 66524816023577) (lf 62129722695729) (lf 11677769774)) (node (lf 32437673631771) (lf 126457663258823) (lf 3408159) (lf 128657222615126)) (node (lf 1482925) (lf 14430150867) (lf 3318163) (lf 1482925)) (node (lf 1450033) (lf 1810645) (lf 100065759117336) (lf 1450033))) (node (node (lf 792721505079361672) (lf 103366643826858) (lf 134156727894226) (lf 128655075131446)) (node (lf 85837127663781805736280076) (lf 8560262142083443769480) (lf 3440943) (lf 16241279077)) (node (lf 1384489) (lf 7852433429) (lf 3506535) (lf 1384489)) (node (lf 11289920815357093109794) (lf 133056612303075) (lf 102265050841116) (lf 11289920815357093109794))) (node (node (lf 46731190542357) (lf 851282596235411612) (lf 942187) (lf 548928)) (node (lf 35736342749213) (lf 14027432139) (lf 3440961) (lf 35736342749213)) (node (lf 90068884532266470469812234) (lf 118761685926038) (lf 3342709) (lf 90068884532266470469812234)) (node (lf 7852204085) (lf 128108608643239) (lf 102265185058846) (lf 7852204085))) (node (node (lf 118209782161559) (lf 1876173) (lf 3227907) (lf 917571)) (node (lf 88521357631641) (lf 53331750412365) (lf 3342667) (lf 88521357631641)) (node (lf 7315234829) (lf 119311441764505) (lf 95667175669776) (lf 7315234829)) (node (lf 101717107859607) (lf 130307900334283) (lf 524323) (lf 101717107859607))))) (node (node (node (node (lf 1161964990027087878) (lf 828762948696850582) (lf 129758144315562) (lf 15435874339)) (node (lf 31338296188951) (lf 56630687899719) (lf 3449251) (lf 13825253454)) (node (lf 88521156264080) (lf 62127843434513) (lf 3490127) (lf 88521156264080)) (node (lf 12685025453) (lf 14832787611) (lf 117657408552976) (lf 12685025453))) (node (node (lf 5301854225) (lf 1531963) (lf 1657386792259289136) (lf 133052584837166)) (node (lf 12550643867) (lf 5973352521) (lf 3178789) (lf 1876064)) (node (lf 56628540203047) (lf 1761491) (lf 3490145) (lf 56628540203047)) (node (lf 62125695688721) (lf 1585320401323098192) (lf 117657945423896) (lf 62125695688721))) (node (node (lf 7674638256168252833928) (lf 35738222026805) (lf 66528306159701) (lf 12482797626)) (node (lf 8117414155484147122316) (lf 129206509478091) (lf 3359031) (lf 15435956326)) (node (lf 12416524455) (lf 14832836821) (lf 3309933) (lf 12416524455)) (node (lf 16308936883) (lf 958565) (lf 10469769244) (lf 16308936883))) (node (node (lf 30238650343447) (lf 1441187618644951072) (lf 2007261) (lf 15435874368)) (node (lf 53328528793617) (lf 15906513101) (lf 3178821) (lf 53328528793617)) (node (lf 102266259734699) (lf 66526426882133) (lf 3473785) (lf 102266259734699)) (node (lf 12685090997) (lf 127008761233574) (lf 10603986974) (lf 12685090997)))) (node (node (node (lf 581639) (lf 35737953558581) (lf 62129722712109) (lf 100067235512366)) (node (lf 119309428072601) (lf 98530627489893313900199942) (lf 3211535) (lf 13825343566)) (node (lf 811043) (lf 101553310987325458780586000) (lf 3342675) (lf 811043)) (node (lf 1433647) (lf 14765670554) (lf 128652524994576) (lf 1433647))) (node (node (lf 5301985291) (lf 3959840811) (lf 7852679219) (lf 12214362166)) (node (lf 12550660251) (lf 14027399367) (lf 3309861) (lf 16241279072)) (node (lf 88859811120682653817520134) (lf 5973385299) (lf 3228003) (lf 88859811120682653817520134)) (node (lf 97318524526737) (lf 1859683) (lf 128653061865496) (lf 97318524526737))) (node (node (lf 1466519) (lf 35738221912093) (lf 16443662517) (lf 12483076154)) (node (lf 1288047087694594070) (lf 6241755211) (lf 3522871) (lf 133056611369066)) (node (lf 11879653513) (lf 1761367) (lf 3441009) (lf 11879653513)) (node (lf 16308986035) (lf 2007269) (lf 128653330300956) (lf 16308986035))) (node (node (lf 47832447049751) (lf 811075) (lf 1810621) (lf 983104)) (node (lf 35736342732817) (lf 1504246261309063238) (lf 3293509) (lf 35736342732817)) (node (lf 1417261) (lf 66526426882121) (lf 3219847) (lf 1417261)) (node (lf 1499191) (lf 66528037642281) (lf 128653464518686) (lf 1499191)))) (node (node (node (lf 110512261177481) (lf 66524279136281) (lf 130307900154029) (lf 113261375242286)) (node (lf 7969822190145161560200) (lf 127008023060679) (lf 3244315) (lf 14362124374)) (node (lf 1417385) (lf 114912656949392) (lf 3490135) (lf 1417385)) (node (lf 11812593834) (lf 53332555767837) (lf 85772107743256) (lf 11812593834))) (node (node (lf 5301985311) (lf 103916399648923) (lf 134706483716307) (lf 12214640694)) (node (lf 51131384569883) (lf 15638077641) (lf 3326247) (lf 15705350250)) (node (lf 127005875364007) (lf 7852466261) (lf 3359079) (lf 127005875364007)) (node (lf 1466419) (lf 133606435250403) (lf 86871887822876) (lf 1466419))) (node (node (lf 1728691) (lf 12685107357) (lf 1693419988130267192) (lf 12483166266)) (node (lf 10671571094) (lf 5436448781) (lf 3350935) (lf 16241328242)) (node (lf 15637749897) (lf 1540279456911376406) (lf 3539313) (lf 15637749897)) (node (lf 7852171315) (lf 1612345848116297766) (lf 10603487262) (lf 7852171315))) (node (node (lf 14429659287) (lf 1745097) (lf 3162371) (lf 1876035)) (node (lf 53328528744465) (lf 13960339654) (lf 3342663) (lf 53328528744465)) (node (lf 3288702989) (lf 66526963769417) (lf 83572547584016) (lf 3288702989)) (node (lf 1396146674501730326) (lf 7315742819) (lf 11677319203) (lf 1396146674501730326)))) (node (node (node (lf 24740957888523) (lf 101717107974297) (lf 62129454063665) (lf 15369355310)) (node (lf 1270046982634954762) (lf 126458200129735) (lf 3440927) (lf 14362214486)) (node (lf 1876141) (lf 133605092925651) (lf 3375457) (lf 1876141)) (node (lf 35737416622125) (lf 1810637) (lf 102264782405656) (lf 35737416622125))) (node (node (lf 936836693155217544) (lf 103366643826842) (lf 134156727894194) (lf 12214730806)) (node (lf 103914386186389) (lf 1663051) (lf 3522863) (lf 16242221170)) (node (lf 3288670247) (lf 14564368595) (lf 3539303) (lf 3288670247)) (node (lf 102816619602099) (lf 1876069) (lf 10469507100) (lf 102816619602099))) (node (node (lf 1243039680132481045) (lf 35738222010417) (lf 942139) (lf 13825065024)) (node (lf 53328528793629) (lf 14832738507) (lf 3473729) (lf 53328528793629)) (node (lf 102816082665643) (lf 118761685827734) (lf 3252619) (lf 102816082665643)) (node (lf 7852236853) (lf 127008828350631) (lf 10603724830) (lf 7852236853))) (node (node (lf 12282224791) (lf 125358554317000) (lf 3285391) (lf 16241279043)) (node (lf 88521357631633) (lf 62127843434573) (lf 3391821) (lf 88521357631633)) (node (lf 11879686315) (lf 119311441666201) (lf 102264245534736) (lf 11879686315)) (node (lf 100617327796375) (lf 130307900137643) (lf 13825064995) (lf 100617327796375))))) (node (node (node (node (lf 73735) (lf 101167352037526) (lf 129207784521898) (lf 15704342563)) (node (lf 84628054252200188107210772) (lf 56630687948871) (lf 3482023) (lf 15369617486)) (node (lf 319523) (lf 62128917192781) (lf 3539279) (lf 319523)) (node (lf 15906250925) (lf 14832722075) (lf 9664462864) (lf 15906250925))) (node (node (lf 5301985297) (lf 4094124083) (lf 1990771) (lf 11677925422)) (node (lf 1286299) (lf 7047094345) (lf 3195173) (lf 15435874400)) (node (lf 56628003266567) (lf 16309215443) (lf 3514795) (lf 56628003266567)) (node (lf 62126769446957) (lf 1585320401323098144) (lf 10201333784) (lf 62126769446957))) (node (node (lf 1237141) (lf 35738222026797) (lf 66528306159669) (lf 113262180548666)) (node (lf 1302559) (lf 15772262603) (lf 3424567) (lf 133056342933606)) (node (lf 11342766217) (lf 16443449557) (lf 3342701) (lf 11342766217)) (node (lf 12550856883) (lf 1876195) (lf 10469810204) (lf 12550856883))) (node (node (lf 47830836387863) (lf 581699) (lf 2007229) (lf 15704342592)) (node (lf 53330676293663) (lf 14027432077) (lf 3195205) (lf 53330676293663)) (node (lf 128654538801323) (lf 53332287348809) (lf 3506553) (lf 128654538801323)) (node (lf 12416622741) (lf 1908841) (lf 10604027934) (lf 12416622741)))) (node (node (node (lf 2617434119) (lf 35737953558569) (lf 13429720636300764741676) (lf 102266258800686)) (node (lf 7969714099905612644488) (lf 98531217821732469624815622) (lf 3326229) (lf 133054732320846)) (node (lf 434217) (lf 114912858316945) (lf 3359063) (lf 434217)) (node (lf 3288719399) (lf 14765605018) (lf 9664593936) (lf 3288719399))) (node (node (lf 3154370567) (lf 3959840795) (lf 64329148424243) (lf 113261912113206)) (node (lf 1532059) (lf 14564270279) (lf 3326245) (lf 983136)) (node (lf 100617059377319) (lf 6241820755) (lf 3260771) (lf 100617059377319)) (node (lf 97318524493969) (lf 63229100089443) (lf 10201464856) (lf 97318524493969))) (node (node (lf 1728663) (lf 11658617006051033448476) (lf 1103514964915290292) (lf 15369453626)) (node (lf 87971601793174) (lf 7315497035) (lf 3440955) (lf 15704457322)) (node (lf 15637815465) (lf 48934106488855) (lf 3457393) (lf 15637815465)) (node (lf 1482805) (lf 1892455) (lf 10469900316) (lf 1482805))) (node (node (lf 47832446984199) (lf 696397) (lf 16443482301) (lf 13825065027)) (node (lf 53328528777233) (lf 114912858300615) (lf 3342661) (lf 53328528777233)) (node (lf 4094009387) (lf 66526426882073) (lf 3244411) (lf 4094009387)) (node (lf 31339772698647) (lf 108807751456828358694338600) (lf 10604118046) (lf 31339772698647)))) (node (node (node (lf 221195) (lf 66524816023605) (lf 15906480301) (lf 117659421818926)) (node (lf 1269787) (lf 127008023109831) (lf 3391773) (lf 15369683030)) (node (lf 1482921) (lf 1728595) (lf 3539287) (lf 1482921)) (node (lf 11812593830) (lf 53332555702301) (lf 86871619387416) (lf 11812593830))) (node (node (lf 9961593097067841011718) (lf 103916399583387) (lf 134706483585203) (lf 15369420854)) (node (lf 85835946946058649289785356) (lf 15638143177) (lf 3326251) (lf 917605)) (node (lf 100067236446375) (lf 5973385237) (lf 3424615) (lf 100067236446375)) (node (lf 32439284441139) (lf 128658297356515) (lf 95667980976156) (lf 32439284441139))) (node (node (lf 945853788618670228) (lf 12685058205) (lf 1693419988130136120) (lf 133053390143546)) (node (lf 1318945) (lf 7315628109) (lf 3375425) (lf 1318945)) (node (lf 1400875) (lf 1540278906820018198) (lf 3277173) (lf 1400875)) (node (lf 4094107701) (lf 1612345848116068390) (lf 95668115193886) (lf 4094107701))) (node (node (lf 100615985504407) (lf 1876169) (lf 3187075) (lf 15435874371)) (node (lf 53330676293657) (lf 13893189830) (lf 3162443) (lf 53330676293657)) (node (lf 7315267629) (lf 53332287234073) (lf 85771570872336) (lf 7315267629)) (node (lf 1396146124410372118) (lf 7315742795) (lf 12214255651) (lf 1396146124410372118)))) (node (node (node (lf 42333143932939) (lf 101717107875993) (lf 1657386792527921232) (lf 126455514972206)) (node (lf 10671595675) (lf 126458200178887) (lf 3473695) (lf 133055269191766)) (node (lf 1876149) (lf 16309199059) (lf 3408225) (lf 1876149)) (node (lf 35737416622121) (lf 1810589) (lf 10201071640) (lf 35737416622121))) (node (node (lf 936845489248239752) (lf 103366643761306) (lf 134156727763122) (lf 133053121708086)) (node (lf 103914654638221) (lf 43435877294091) (lf 3277107) (lf 983141)) (node (lf 3825606697) (lf 14832804051) (lf 3211625) (lf 3825606697)) (node (lf 133602945179827) (lf 827491) (lf 10469531676) (lf 133602945179827))) (node (node (lf 10537345173) (lf 1441187618913452080) (lf 876603) (lf 14362001472)) (node (lf 35736342749209) (lf 15906480331) (lf 3506497) (lf 35736342749209)) (node (lf 129204361732267) (lf 118211594469526) (lf 3375481) (lf 129204361732267)) (node (lf 12416622771) (lf 127558852821190) (lf 10603749406) (lf 12416622771))) (node (node (lf 14429708439) (lf 1630279) (lf 3293443) (lf 983107)) (node (lf 88521357598865) (lf 53331750412361) (lf 3359055) (lf 88521357598865)) (node (lf 12684992683) (lf 119311374647496) (lf 9664200720) (lf 12684992683)) (node (lf 828762948696850582) (lf 129207851638955) (lf 14362001443) (lf 828762948696850582))))) (node (node (node (node (lf 188423) (lf 100617260679318) (lf 1941613) (lf 917539)) (node (lf 84628054252200188107210760) (lf 47834057990151) (lf 3514795) (lf 126457662455886)) (node (lf 352291) (lf 62128917192777) (lf 3244369) (lf 352291)) (node (lf 15906218125) (lf 14161633435) (lf 15369109520) (lf 15906218125))) (node (node (lf 3154370571) (lf 4094124075) (lf 7852679267) (lf 102266795671606)) (node (lf 12550643867) (lf 7047159881) (lf 3227941) (lf 15704342624)) (node (lf 88858040197222780681601030) (lf 1990867) (lf 3539297) (lf 88858040197222780681601030)) (node (lf 62126769446953) (lf 1585320401323032608) (lf 15369175064) (lf 62126769446953))) (node (node (lf 1728661) (lf 35738222026781) (lf 13724904574675183108148) (lf 117660227125306)) (node (lf 2214846487) (lf 15772278987) (lf 3473719) (lf 15436021862)) (node (lf 15637749927) (lf 16443482325) (lf 3285391) (lf 15637749927)) (node (lf 133603213631667) (lf 1908965) (lf 15369207836) (lf 133603213631667))) (node (node (lf 47832447000599) (lf 614467) (lf 1941725) (lf 917568)) (node (lf 35736342732825) (lf 15906611405) (lf 3227973) (lf 35736342732825)) (node (lf 128655344107691) (lf 66526963769431) (lf 3539321) (lf 128655344107691)) (node (lf 16443187381) (lf 66528037642343) (lf 15369224222) (lf 16443187381)))) (node (node (node (lf 4765048839) (lf 35737953558553) (lf 15906726093) (lf 11677466670)) (node (lf 7969822190145161576596) (lf 118211393167559) (lf 3490073) (lf 13825409102)) (node (lf 434221) (lf 114912858284177) (lf 3424599) (lf 434221)) (node (lf 1360113478899417126) (lf 14094516378) (lf 133050571571216) (lf 1360113478899417126))) (node (node (lf 5301854215) (lf 11584825526706189451290) (lf 7718330451) (lf 117659958689846)) (node (lf 1286173) (lf 15638012103) (lf 3162407) (lf 15436914790)) (node (lf 127005338443943) (lf 7852433491) (lf 3309923) (lf 127005338443943)) (node (lf 97318457409704) (lf 106993846205060452603936802) (lf 133051108442136) (lf 97318457409704))) (node (node (lf 1466523) (lf 12685107381) (lf 66527500640313) (lf 126456320278586)) (node (lf 10738720922) (lf 6241787981) (lf 3473723) (lf 16241279088)) (node (lf 12416524425) (lf 1540279456911474758) (lf 3482023) (lf 12416524425)) (node (lf 3825639475) (lf 57731273252903) (lf 133051376877596) (lf 3825639475))) (node (node (lf 10671562903) (lf 11953940565911115726914) (lf 15906611389) (lf 14362001475)) (node (lf 53330676293661) (lf 114363102478534) (lf 3162439) (lf 53330676293661)) (node (lf 7315234859) (lf 66526963769429) (lf 3416479) (lf 7315234859)) (node (lf 1396146674501828646) (lf 128108407095464) (lf 133051511095326) (lf 1396146674501828646)))) (node (node (node (lf 352267) (lf 66524816023593) (lf 1067481769849749676) (lf 11677728814)) (node (lf 17044376608779) (lf 117661570236615) (lf 3359007) (lf 126458199326806)) (node (lf 1876137) (lf 1522279351851835458) (lf 3244381) (lf 1876137)) (node (lf 11745444006) (lf 1567303803253391388) (lf 95667712540696) (lf 11745444006))) (node (node (lf 1187857) (lf 102816351084699) (lf 133605898215603) (lf 126456051843126)) (node (lf 85837127663781805736280084) (lf 15638012041) (lf 3359023) (lf 1876080)) (node (lf 126455515512999) (lf 7852499029) (lf 3457383) (lf 126455515512999)) (node (lf 63225878470707) (lf 133056343867619) (lf 100066027552796) (lf 63225878470707))) (node (node (lf 29139004497941) (lf 12684992669) (lf 1693419987324829752) (lf 12483231802)) (node (lf 18144022470681) (lf 100344827939109294114947084) (lf 3408193) (lf 18144022470681)) (node (lf 32438747504683) (lf 118761685926086) (lf 3309941) (lf 32438747504683)) (node (lf 3825639445) (lf 1612345298024710182) (lf 100066161770526) (lf 3825639445))) (node (node (lf 118208171548823) (lf 1745101) (lf 3195139) (lf 15704342595)) (node (lf 53330676293649) (lf 1712209) (lf 3244363) (lf 53330676293649)) (node (lf 7315365933) (lf 66526963769369) (lf 86871082516496) (lf 7315365933)) (node (lf 101717107957927) (lf 7315742763) (lf 12482723875) (lf 101717107957927)))) (node (node (node (lf 112161729937549) (lf 101717040857256) (lf 1657386792527921200) (lf 128654538260526)) (node (lf 102815008792731) (lf 1646665) (lf 3490079) (lf 14362280022)) (node (lf 125356406571176) (lf 1745107) (lf 3440993) (lf 125356406571176)) (node (lf 35737416622097) (lf 53332555800657) (lf 10201096216) (lf 35737416622097))) (node (node (lf 936845490254913676) (lf 102816283967642) (lf 133605831098546) (lf 12214796342)) (node (lf 103914386137229) (lf 12175328511995280900106) (lf 3309875) (lf 1876088)) (node (lf 7046897705) (lf 16443416787) (lf 3342697) (lf 7046897705)) (node (lf 12550840499) (lf 860261) (lf 113260167282716) (lf 12550840499))) (node (node (lf 117108525703317) (lf 1441187618913452064) (lf 207815348928570) (lf 786496)) (node (lf 53328528793625) (lf 13758980237) (lf 3522881) (lf 53328528793625)) (node (lf 129205167038635) (lf 1777753) (lf 3424633) (lf 129205167038635)) (node (lf 12685058227) (lf 127558852821158) (lf 113260301500446) (lf 12685058227))) (node (node (lf 14429905047) (lf 47834058006599) (lf 3326211) (lf 117661569302606)) (node (lf 88521223381137) (lf 62128917192783) (lf 3440975) (lf 88521223381137)) (node (lf 11611234445) (lf 119311240331416) (lf 9664225296) (lf 11611234445)) (node (lf 101167352135846) (lf 129758144512202) (lf 786467) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103236ac32106ad 0x6a430746d78782 0x6842be46d98346 0xbaa36cc6d90af2) (w 0xac413d46db85fe 0x1b7e17b82f08dbb 0x1b8617a82ab05e1 0x1354371c5710a65)) (q (w 0x125a373c3d70dcb 0x1ba626a84978ae2 0xf9c35646eb8196 0xddc2d446ed8d4a) (w 0x1352378c3e70ddf 0x1ba413046f38ae2 0xddc2d646e98196 0xbc237ac6d10d52))) (q (q (w 0x12142b146f7861a 0x137a37cc53708a6 0x1bee13184df8912 0x1bbe36386ef0d49) (w 0x1bf61ff84330711 0x136437fc5610abd 0xf72381c4530e03 0xdec13d47058766)) (q (w 0x1c262b884b68e0f 0x157e2af85610a3d 0x1c3622a870b8752 0x3941d4470f81ca) (w 0x1c4e1f384508e23 0x157238ac4970a35 0x1bfc38947178ae2 0x1c6e2b8851a8e33)))) (q (q (q (w 0xf4438ec6e30ab9 0x162238fc3e70e26 0x12aa2c4c6c30612 0x1c8608884eb0a32) (w 0xe22391c4850a6d 0x1bcc25b472588c6 0x1bce38b84c2896f 0x1184393c2c707fd)) (q (w 0x1cae16383888e53 0x1caa37cc6f907a5 0x1ca623187290866 0x802396c27d05e9) (w 0x51c1f7472f8412 0x1cce19083888e63 0x1cd6394869908c6 0xa3c1ab82b105e5))) (q (q (w 0x1b7239bc2c104f6 0x1ce617982d985b2 0x1a6422483cb0e6d 0x152239ac7350e52) (w 0xc8439a47378ae2 0x9ea39ac7290d32 0x802186c30d061e 0x1cee038830f8392)) (q (w 0x824108830f0c71 0x10fc1ed82068e7b 0x13c21f473f8392 0x9ec14883b50e83) (w 0x118c1e5838b0582 0x1c3a3a1c7250892 0x2a402485eb0e7a 0x1d0c17982f70716))))) (q (q (q (q (w 0x1b341b384630882 0x1c3e19387350d4e 0x1502250c4890941 0x103425387358ab6) (w 0x1cd427344a78222 0x65a206c26f081a 0x48c0c7473582c2 0x1d0e0e382008e7b)) (q (w 0x8e23a2c2f705e5 0x6841314747838e 0x1d2e12385cc8e93 0x1d360688049019d) (w 0x1992387c7290e1d 0xe2a387c70f0e52 0x1ce417a47298152 0xf840a881fe8e73))) (q (q (w 0x3842c2474f8262 0x113c21140e181ca 0x146c2a482630752 0x204069444f89aa) (w 0x1d4e10881ee8ea3 0x1d5615582b106b5 0x14ce20e87370a65 0xf7a3abc55b09cd)) (q (w 0x94c32047598266 0x1d7603b80d08eb7 0x13743afc5250a45 0x14023b1c3a70ec3) (w 0x149428145018a9e 0x131624184c48a07 0x9823b2c715074d 0x120427647638ec6)))) (q (q (q (w 0x1da614a82ee8ecf 0x1dae1cd82c10719 0x130a1bcc3790e0d 0x1c0422a47078ae2) (w 0x1dbe38384d48edb 0x127c0f984870991 0x127e2b0850e890f 0x1dc61a9850f8936)) (q (w 0x15743b9c5710a19 0x1dde262849a8eeb 0x13fa244c4890975 0x84434f44bb893e) (w 0x81a3bcc65d0c5e 0xe6c13d477b8266 0x18bc1b3863e8efb 0x1dcc28d477f8c62))) (q (q (w 0x197c10886ac8f03 0x11ec25e47838c62 0x47a23dc4a90372 0x138c13744bd8d2a) (w 0x44424084ac8f0b 0x9bc0eb87208903 0x8e40fb819683af 0x1bc06641f782b6)) (q (w 0x1c861e5843a895b 0x1d841304787878a 0x1e2e05580d28f13 0x100a3c6c32306b1) (w 0xecc200478f82c2 0x1e4e05480cc8f23 0x13f23cac1330329 0x1e6628d87978ae2)))))) (q (q (q (q (q (w 0xf523cdc29505e5 0x1442241c4830a6a 0x158427f479d8e46 0x1e8609981968f3f) (w 0x1e8e32782470b91 0x1e962e782470ca9 0x10e23d3c3e707a9 0x8023d4c3c50796)) (q (w 0x15323d5c071038a 0xd9c31247ad890a 0x6640ca47af8c2a 0x1ece07c80cc8f63) (w 0x87e0898119043d 0x115a3dac09d0199 0x78c11d47b78aba 0x2ac06747b983ba))) (q (q (w 0x128c2b484728f77 0x114a3dec1110006 0x110c22a47bf87ca 0x1f0e1bb84548f83) (w 0x11ce23a84730005 0x115a14dc2ab0535 0xbc223ac1f30de6 0x59a14dc2f50536)) (q (w 0x8442d8416782f6 0x84430746f3841e 0x2ac1c547c58c16 0x1f2616082f48f8f) (w 0x1f0a3e5c21308a9 0x1f406947c38426 0x1f3e03080d28f9b 0xf5a3e8c07b01a5)))) (q (q (q (w 0xf141db47d38246 0x1f5624284c6876f 0x1f5e0aa84070801 0x115a3ecc2c705e9) (w 0x1cdc27e47db87ce 0x121624284da8e6f 0x15323eec1610325 0x1f7e1318485890a)) (q (w 0x176a3f0c04d01a5 0x11bc1ff47e38422 0x1df61cc877c88df 0xc8c1c747e58712) (w 0x1dbc0f847e7815a 0xe2a3f5c25f0fd3 0xa3c3be47ed815a 0x5f40c181928fdf))) (q (q (w 0x1fce0a081928fe3 0x13d229bc7d50a6d 0xb1c1c744f58ad2 0x18840cf858c8fab) (w 0x1dcc2a4419f8db2 0x1fd6109866a8db3 0xd6a3fbc29105e5 0xc841c747f9851e)) (q (w 0x15862b085348ff7 0x9ea3fec29505e9 0x1d541ac87ff8686 0x1c5c27e480185c2) (w 0x1c5e05480d289fb 0x7ca401c0250cb5 0x114a29bc3d50a6e 0x50c09b48058882))))) (q (q (q (q (w 0x81c404c201100f 0x20361d5843a9017 0x8fa407c1c7040d 0xf141da4811838e) (w 0x45c009827a876b 0x1e263c483a48027 0x1542409c3090751 0xc841ac48158a4a)) (q (w 0xe6c162838c902f 0xe2c1a384389033 0xb1c177481b863a 0x207e1b483a4903b) (w 0x20861ae82ad06b1 0xd4223dc47b0221 0xe92411c0cb0a1e 0xb6c1c548258e2a))) (q (q (w 0x71c21f4827871e 0x20ae16483889053 0x7860f084350899 0x8ea21ac76d04bd) (w 0xff411f476d8156 0xea2416c0ab071e 0x20c61a9882f8f02 0xc2c13787570a0d)) (q (w 0x141e38a83a88617 0x115a3abc0990195 0x1c2e1f383770e16 0x10f2419c29506b9) (w 0x1fcc0cb48358e1e 0x20de20783fe8fe7 0x3f406848398586 0x148e40a85229077)))) (q (q (q (w 0x10ea37bc2c10ded 0x27c0674815838e 0x33a41fc5d5107b 0x210e07d88418142) (w 0xbaa422c1b30879 0x2112423c3a90f32 0x211622a81f10882 0x32a424c77703e1)) (q (w 0xbfc20e45078a0e 0x1ac3b880ca9097 0x213617e83a88ee3 0x165a427c141026d) (w 0x82421a485181be 0x2156291841c90a7 0xf402080ff0041 0x13b6276826e90af))) (q (q (w 0x20c06a808f0b2d 0x23e22484388107 0x1e42cb48598766 0xf4438e845680f3) (w 0x216e30e862107ce 0xf42261c71b0985 0x3d441845338a66 0xbfc299471b80ce)) (q (w 0x1494289453387ce 0x21761cc83888a27 0xfe642e83f9011d 0x21762ea80d5019d) (w 0xbba265c4e10995 0x148c1d1485f85ee 0x8dc0b14861883a 0x218e14c8356846f))))))) (q (q (q (q (q (q (w 0x186c1fc840f04f5 0x219617f842087f3 0xd3a433c0e50ba9 0xbfc142841d0db2) (w 0x82403080828db3 0x148422b83510752 0x15342a785630a22 0xbc417b8083883a)) (q (w 0x18543d786d90c26 0x9ec18d83410676 0x188431283e7081e 0xfe418a84070c36) (w 0x111a2a6c6170c3a 0xec438f885b03b2 0xbcc297855704fa 0xc1413784eb0a32))) (q (q (w 0x17cc30882f7060e 0x20c310861d0c32 0x1ebc1f386d90c26 0xfc421286210c4a) (w 0xd041948315080e 0x9ec18d86150676 0x18741fc861b05ba 0x32a041c6170a9a)) (q (w 0x15a4271432980d6 0x155a1a0c26f0a52 0x9bc22384eb0a32 0x15361f383d089c7) (w 0x153e28f849f06a1 0x3d42ea875d0b2d 0xe3236cc0d501ca 0xb9c2098405046e)))) (q (q (q (w 0xecc18e827b05ba 0xb9e273826e846f 0x104e1f2829707b9 0x139e1ee873107c5) (w 0x110422882f10825 0xb8c19082370876 0xecc18e827b05ba 0xd3c28685710aba)) (q (w 0xc5419086150f5e 0x139c13e862507f2 0x185c30d80830766 0x1cc42885d48107) (w 0x1e041d1423780fa 0x13ac13743f986a6 0x11041d584388827 0x9bc3b384b289d7))) (q (q (w 0x9ec16287e48a1b 0x5d420645718c36 0x1d762af84508e63 0xddc1ac80730b2d) (w 0x1e641d3476786be 0x216e03581f090a3 0x13f636d84fd0e25 0x1882434c07501a1)) (q (w 0x1e2435c61d0a9a 0x1e630787c50432 0x21b622b870104bd 0xbfc2da80ef108d) (w 0xaec30980bb050a 0xe2c39584710c1e 0x18841cc83490712 0x185c3d7861d0106))))) (q (q (q (q (w 0x15c422485710c2a 0x1b6c3cf85348177 0xa141a4c62110d6 0xeac30b82bb0c26) (w 0xd0c21c83890e56 0x187430a80bb068a 0x218a05dc6250ae2 0x13c1c545358e56)) (q (w 0x2ec43183430f3f 0x1caa431c43d0ae2 0x218e2b888630732 0x218c1a283470a69) (w 0x1b6a05dc5710176 0xa541ab4535850a 0x216642c80ba8ae3 0x186c42c82c504f5))) (q (q (w 0x20c05d83b307fe 0x2ee3ba834e8107 0x113242cc20f04c5 0xf2420b444d8796) (w 0xfbe1e383ee882f 0x111a0f0c3cb03c1 0x99414644478786 0xafe13382be851b)) (q (w 0xfb2083c10702b1 0x4240dc4159877e 0x49e08281268373 0x4aa18bc269062d) (w 0x414094412b820a 0xa2e132828a8253 0xec21d7c10b075d 0xda438d43b18216)))) (q (q (q (w 0x11f623e800287db 0xa23fc47f0005 0x11e4001447788ee 0x11e625181108007) (w 0x442251c4a50221 0x12ac08844a58952 0x12a6272826e8223 0xb5a137c4e904dd)) (q (w 0x15b422f42d789f6 0x12562b7849488bf 0x123a16bc56f05ad 0x1384248448f8a4a) (w 0x12ae2b485288923 0x12ba270c56909dd 0x15ac23b44af8ad2 0x128e2b584a288ef))) (q (q (w 0x14aa254c56b0951 0x156c00144e58ab6 0xb9e2ad82e68007 0x1292274c5470a59) (w 0x151c13744a58a8e 0x13be28c850884df 0x104a23ec51908f9 0x134c24644138a32)) (q (w 0x12ce26984b2891b 0x130225ac4d30969 0x134c23f44c189a6 0xebe13583ae88ff) (w 0xeba1d8c26b0761 0xef41d843af877a 0xee61e283b88763 0x104a0f0c33f03c1)))))) (q (q (q (q (q (w 0x1c4a1dec36b06c6 0x91c12f40bb8176 0x13ee026880a89a7 0x8fc11d817d02c9) (w 0x108228cc0510a13 0x12fa292c261090a 0x1dd41a8447d88fa 0x27c11d44bf88aa)) (q (w 0x98c3808456813f 0x14ae23f850a8a53 0xf94296c12107c1 0x156e0d9880c8a8f) (w 0x175225fc067097d 0x101c1ff45698102 0x15b606585d48ad7 0xe3225fc213097d))) (q (q (w 0x1c6e2ea856f8156 0xd3a3bac04906b1 0x1241c5472d8e5a 0x218e18c880d86b2) (w 0x14ba1c3c38705e1 0x1214211486f877a 0x14c27d487184c6 0x21ce30d811e89f7)) (q (w 0xa3243ac0ef0f11 0x21e636d88778016 0xf9443dc12107bd 0x21fe07a825e90fb) (w 0xbaa440c21b0401 0x1b64307487790ee 0x220e1d983fe8db3 0x221622b81d9088d)))) (q (q (q (w 0xc6e224831b0871 0x10ea442c88508a1 0xb2c17548878896 0x1c23f4889859e) (w 0x142c003c2eb0032 0x222e1a78353062e 0x20a446c2dd0591 0x223e30d827b063a)) (q (w 0xe5a448c0ef0c1d 0xafa173c2e70a2e 0x15b21cbc2eb0032 0x1cc228bc06100ee) (w 0xf9c20e842305aa 0x18641f886210e63 0x2032449c6250c22 0x120429f480d8642))) (q (q (w 0x97c3b083a48a7f 0x225e149877c912b 0x1eaa44cc3910fd9 0x227622a889b8412) (w 0xe1444fc1c50475 0x2286056838e870b 0x116c306846b070a 0xf942968752870b)) (q (w 0x1f1422a84570856 0x1fb41c2852d8c16 0x1bfc29384cb0c1e 0x183444c83a30a3e) (w 0xe1631082ff08b6 0x9f436d82bb1141 0xe8c28d8797070a 0xbfc22d860d1132))))) (q (q (q (q (w 0x2ac06643858c42 0x1c4403080d50baa 0x228e3af83510752 0x22962ae85650ee6) (w 0x1d3c0f1817d10e5 0x14c3d5823b047e 0x144c451474f80a2 0x14b6296860e8a27)) (q (w 0x116c30686250e9e 0xe4438d474f8c46 0x1b6c1d187110576 0x144424f85010a3e) (w 0x13243a7827d069e 0xe1418a88a50a26 0x18543d7862105fe 0x116c306860f0c4a))) (q (q (w 0x7416b43858c46 0x9342398395057a 0xd3c2688413050e 0xfa423c84a50222) (w 0x5c40d384190852 0x115422b87c103b6 0x1dcc37f825f04c6 0x146c28e851f09be)) (q (w 0x3d410c83a90a4e 0xbfc30783850b2e 0x17cc30886190c42 0x116c3d786150c4a) (w 0x10a4389401d8c46 0x147c3b986ff069e 0x1c8c43542878a36 0xd3c05d8511084e)))) (q (q (q (w 0xa1c1d18899062a 0x1874142862105fe 0x1ebc30a8625003a 0x76311845b0c1a) (w 0x10fa143c00709f1 0x1e7c21f42bd8396 0x7419383b305af 0xf8c15783de870b)) (q (w 0xecc23184388833 0x741c283270a27 0x11743f6860c870b 0x7419383850c3e) (w 0x36c41283288a3b 0x1c6e04a80ab0baa 0x182c38d82c9071d 0xba4231843d038e))) (q (q (w 0x183400e87af0c2a 0x16d41cd839108ba 0xe1430f851d073a 0x10f4236823a8e37) (w 0x2096235823a8e9f 0x153c1d24873838e 0x1f140cf82628a9f 0x33406a80fd0c1e)) (q (w 0x19c03585970baa 0x137c3b9835100c2 0xbfc1d185270a36 0xe0c439860b0c42) (w 0x14741c8871b062a 0xe1430f845d0c1a 0x743d786150c4a 0xd2427584fc870b)))))))) (q (q (q (q (q (q (q (w 0x18741c482bb0c42 0x741c2861d050a 0x13ae31286150f5e 0x222c1a7832f0e25) (w 0x147c3cb87730dfe 0xa1417f83a30a36 0x1476053823a89fb 0x188238dc24710e9)) (q (w 0x1874275839109fa 0x1ebc00e8425070a 0x18442f986250c2a 0xe14193801c870b) (w 0x9f4030835c803b 0x175406d88470a0e 0x29c05582bb0b6a 0xe161c58389012a))) (q (q (w 0x1fb2275c4af024d 0x116c30684fd8646 0xd72439c01d0c46 0x20c15688758092) (w 0x1882041c45d0c3e 0x20341af838505fe 0xe2c041860d0642 0x744398321101a)) (q (w 0x1b5c13688848107 0x76424085450ab2 0x1c4c22b8175027a 0x147c3d686ff0846) (w 0xf9c1d188610a42 0xe163b280ca82eb 0x1dc2ea809901b6 0xddc1ac859700c2)))) (q (q (q (w 0x188417f817506be 0x144c1ce861d0b6a 0x1174311861f0642 0xe442f9861908b6) (w 0x141c2b4852c8a27 0x21438580b10c3a 0x18403c859704be 0xd5c1ae860f06f6)) (q (w 0x1e631082ff0db2 0x21ac30e84270e25 0x1bfc03c827d0526 0x137c24884cb0dc6) (w 0xe8c293851b0a3e 0xc8c3b3862105fe 0x188c3be839d0b6a 0x7404183910c36))) (q (q (w 0x84c0f840798c4a 0x14b60d981c70c16 0x132c29684630879 0x1841d185970a4e) (w 0xd5c1ae835f06f6 0xd221abc2ff0722 0x5d443083f507e6 0xf9c17f85f30c32)) (q (w 0xa4c3b386210c3a 0x18843be835704fa 0x183403c84250642 0x186c04183910a26) (w 0x10ea00ec01d0c4a 0xe3203cc44b0382 0x13c100408380a2 0xf9413e83dc8383))))) (q (q (q (q (w 0xd5e02985188693 0x7fa00ec01d0c2d 0x11404943f5838e 0x1e12289c091008b) (w 0x108228cc39709ea 0x28442e452d8e6e 0x4d41ef45458b6a 0x1cde10482628ad3)) (q (w 0xafa16cc33b05b1 0xb8436e476589f2 0x20c1c446dd8686 0x1d9e052838a8107) (w 0x8f241bc2c5106d 0x15aa42ec239009e 0x714103456b8576 0x15b2439c07f10c3))) (q (q (w 0x10fa2b6c0610102 0x148c1d34899864e 0x2296170827a9147 0xec2453c1c70475) (w 0x20fc2da43418682 0x20fe06a80ef01ca 0x12ae1d884ab08f1 0x1752454c2c705e1)) (q (w 0x151606f80e90a8a 0x342455c29507b9 0x35406f85d5046e 0x22be19d872a915b) (w 0x1caa0c0c18102c5 0x1ff2458c347067e 0x8dc1ad48b3858e 0x22be1a188ae846f)))) (q (q (q (w 0x1cb639583150e59 0x184a45ac1e108e1 0x228a459c01d1166 0x18841f3841d0db2) (w 0x22a417b84070c3a 0xb1c45983b707fe 0x7430986250c2e 0x1cac1c3838c8db3)) (q (w 0x22a430948a3858e 0xb1c39648b7803a 0x1cb4370877c8e5b 0x146c3b982c70c36) (w 0x7430982f70746 0x1b643d78615116e 0x157c1d246d98c2e 0xb041bc82368abf))) (q (q (w 0x15142cb861b05de 0x151625484f0846f 0x1b6445bc4590c3d 0x69c24046d98c46) (w 0xb1c36f48b9834a 0x10b621681f08dbf 0x1ffa433c8670c1d 0xbdc1d142db85b6)) (q (w 0x1f1442248bb846e 0x149c28f84cb0dfe 0x22ec1d248458c16 0x20cc030807f108a) (w 0x189430b82950642 0x211600e86130db2 0xa4438282b305dd 0xecc1638837111e)))))) (q (q (q (q (q (w 0x1d4c2a3845685df 0x6cc0e3860b0f8a 0x22742cb45478c1e 0x110422a87c50432) (w 0x151c193860f087a 0x147c37f85270996 0xbbc30f845d0c1a 0x1fb2447c01d0c26)) (q (w 0xa441a7877d062a 0x1174306888f04fa 0x187c30d851b0ee6 0x223e00e861305de) (w 0x1e7e18e879f0879 0xb043be827b0892 0xbdc17982f10522 0x211430a888f0746))) (q (q (w 0x185c00e86130c36 0x5d2422c6d90c4a 0xfc4163827d10be 0x10e41d583b510d6) (w 0x1b8c37f87130882 0x17cc30c851b0a3e 0x217e30e8621084a 0xbc440682c106f1)) (q (w 0x165c11b828f0efa 0xe941d188ad05ee 0x184c190861b10be 0x20fc3074237803a) (w 0x11e40f684ea907f 0xfcc205813d07a6 0x18640ba841d0846 0xa243a283e70be6)))) (q (q (q (w 0xd441a781d904fa 0x1bfc18a871308ae 0x217c3b986e30f5a 0x184c28d85210a3e) (w 0x18741f38425003a 0x117430f41758c42 0x20fc178860d058e 0x5d41d283a305ee)) (q (w 0x8dc30a801d0c26 0x1b6430b8625108a 0xc9403f835882eb 0x7b619388a083b3) (w 0x186c36a87ef1019 0x184c0ba835f0f5e 0x5d636c8617003a 0xdf211bc6fb0a4d))) (q (q (w 0x155a13bc27104ee 0x148c1d442898826 0xea2205c41d06fb 0x9f43a244eb86ce) (w 0x146c3b9872c8a43 0x228c17b86170752 0x7430981750722 0x186619387668be7)) (q (w 0xd6c36cc04d0ae1 0x124419472d852a 0xad427347ef80a2 0x1d741d4483f87ba) (w 0x2542b681348ebb 0x9ea2b6c38b1066 0x15b418c87c98f92 0x1f222b6c2950c36))))) (q (q (q (q (w 0x146c1d4835f10c6 0xbdc159856d092e 0x22ac1f1879b028e 0x186c14a88b30772) (w 0x184c0ba83910c2e 0x1ebc2f9456d803a 0x22dc2b686150c2e 0x101c42a456d8c46)) (q (w 0xb1c17b83ff0752 0x18841f388b71146 0x185c00e86130c4a 0x18741db81750722) (w 0x9ea310c6230ada 0x128428b42e385c6 0x9ec2a980950eaa 0xb1c41b8893071a))) (q (q (w 0x184c1c8861b1146 0x218c2cb88b7003a 0x18943d7837306ee 0xedc30e86230722) (w 0x185c1cf835f0ada 0xe7e0ba86210662 0x1cac3f783b50e81 0x5d41c883210716)) (q (w 0x145e00e8613073e 0xb043b583870711 0xe1c3fb827a870f 0x184c0ba83910c36) (w 0xe443cf8387803a 0x151a2b6c39f02ea 0xc9c1c4843d05da 0x132c37f845d0c1a)))) (q (q (q (w 0xbdc1d485270a3e 0x5d41c886170ada 0xe7c17786250c3e 0x165a176c01d0c26) (w 0x8243e282190f56 0x1bfc22e84550c1a 0xe1c17b83a90a3e 0x183c17684410892)) (q (w 0xbbc30f86170c4a 0x1ebc00e8613073e 0x108a00ec5170c2e 0xbb618488130a46) (w 0x17cc1da832705ad 0x741cf81750722 0x145c3d785170c2a 0x3dc307401d8c2e))) (q (q (w 0xf9c21141758af2 0x16d4421886685af 0x5d430b801d1122 0x33200ec01d0c2e) (w 0xa3c36a417580f6 0xbbe030878a851f 0xea21c3c2ff0c75 0x75a11bc219046e)) (q (w 0x4f40b982d3066a 0xe3a05bc0b9016e 0x18fa05cc2c7064e 0x1dc2cc413d8432) (w 0x75e0b0823e82e7 0x18fc3bf837702e5 0xb4e1c3862c82e7 0x1ca219ac7db0c6d))))))) (q (q (q (q (q (q (w 0x146c1d283878722 0x18bc1b483530ee6 0x1bc026807d0b32 0x33c06a80d300c2) (w 0xbcc13e86310152 0xf7416383b8873f 0x110431b82f5087a 0x1154385827d07ca)) (q (w 0x1bfc10c883108ae 0x1f428f85990c5e 0xea4037804d0096 0xbdc31f81730c76) (w 0x3540698061073e 0x18c431480a9019e 0x10f4214863c873f 0x1bfc1a884550882))) (q (q (w 0xea428d851f0ee6 0x18fc31d821905fe 0x18a406780d500c2 0x12c026839f0c5a) (w 0x1bc2cc863102e6 0x2a4069807d0c5e 0xe7e019862c82e7 0x145e1bb82191129)) (q (w 0x66e0cd819d08f1 0x148e11e81df047d 0x12022a3c635023d 0x29c11e456d842e) (w 0xd1419d84388af3 0x32606488308677 0xcea2cbc1610479 0x1bc069433b8766)))) (q (q (q (w 0x175a306c0a90be7 0x1e04388461382e6 0x6540b381968c37 0x18763b987b682cf) (w 0x221230fc6e507a5 0x72c11d42898512 0x6841f385288c43 0x115c38e83d48a53)) (q (w 0x226238ec3e70dcb 0x155c22347418396 0xb3420e455783a6 0x14e428182fb05d6) (w 0xe2a166c6e30a92 0xd0c1c547558efa 0x1f438b478b84f6 0xe3419e88a48f37))) (q (q (w 0xbd417882ab071e 0xbcc16c835a8557 0xbd603e879285b3 0xd741ac82ad0531) (w 0xcf6190843e8533 0x64a3c5c8270f15 0x8123c9c2630332 0x51c09a479f8266)) (q (w 0xffa09ac3dd07c6 0x9ea0c0c4050302 0x151414547af8526 0xb84189454584ca) (w 0xc4e0db81ee85c3 0xf141e388ab0d5d 0x1f160d088588f6f 0xa543fe82d91065))))) (q (q (q (q (w 0x12de25b818e85b3 0x7ba1f0c29507c1 0x1e2a3e4c4d50e0e 0x1e2e1ae83590526) (w 0x1a923f0c0a90fc1 0x13421e47fd8246 0x9ec18e8754908b 0x21660aa885c90ab)) (q (w 0x102a42fc4410869 0xcc2f1440b85fe 0x1ff63fe863090c7 0x15f2433c06b06a1) (w 0x38e32f85db01c6 0x196a435c0330bcd 0x120c27f48858342 0x176a241c2850a6a))) (q (q (w 0x1b6a447c65b0066 0x100415d84070a5a 0xf42296c2ff080a 0x1dcc371834f085e) (w 0x2a425643d1850a 0x12b62f3811e885f 0x47a0fbc25103ed 0x198408f489182b6)) (q (w 0x157e2af84549127 0xa5a3f8c7f10479 0xecc1f148958832 0x198c142865c913b) (w 0x228e1d983de9143 0x642452c1e30471 0xf4a455c1490286 0x104420048ad8dc6)))) (q (q (q (w 0x1fc245bc15d1167 0x77445247f182b6 0x17441bb8592914b 0x22f639183d49177) (w 0xb2245fc3250531 0x34a164c38f104e 0xa1431648c18096 0x23160b084049187)) (q (w 0xe9a463c7c904b9 0xf9c20f48c985fe 0xbaa466c1a11197 0x15e225dc34f0976) (w 0x66437d457984a6 0xad415687048df7 0xb0c2078882919f 0x5741f785688587))) (q (q (w 0xc7404748838226 0x179c14882c304f6 0x1e2c14b408f8766 0x12b40b1812f0832) (w 0x23e04783b30bce 0x5742b482af1105 0x13c025808f0226 0xecc02981c30392)) (q (w 0x23e1d988990396 0x70e19384610871 0x23e1d9808f0802 0x10ea161c36d097d) (w 0x12fe225843900a6 0xc242f148838766 0x63c38485490846 0xadc01e85770346)))))) (q (q (q (q (q (w 0x17542f683ef0566 0x12b40bd817f02ba 0x4841f281551106 0x1c141d983e3028e) (w 0x62c09a417f811e 0x104425f84ac8567 0x23c38283e3028e 0x23e1d9817f0802)) (q (w 0x5fe32b836d0b35 0x12b61b3836d0b49 0x12b42d883690d59 0x1a441bb85a2897f) (w 0x220e1bb85948bab 0x234625f85d50d3d 0x7fa469c3b5087d 0x17ba46ac2050096))) (q (q (w 0x51c0ca408f811e 0x12c11d48d7829a 0x15dc07b85e291b3 0x3bc3b140e181c2) (w 0x3840714577848e 0x38e25685d481c3 0x145a256c42b0aad 0x193408f451781ea)) (q (w 0x175614b87048aaf 0x49a3b1c2c70555 0xa141ea48db801e 0x237e090819491bb) (w 0x5d2470c1df0401 0x3a42dd48e3813a 0xf7c20c83ee91cb 0x1ec0e0817491cf)))) (q (q (q (w 0x23a603a80cc8383 0x562093c4b1024d 0xc0c340453f8a7e 0xb1c37043038b0a) (w 0x1b141f386d291d7 0x1b041f386cc91db 0x23c635f811e91df 0x8ea44ac89507c5)) (q (w 0xf1408f48f38092 0x129625284d091eb 0x11fa268c3210871 0x29c1c648f7812e) (w 0x23ee024823e91f3 0xd641ae82ad0ffd 0x23f6203841e8fff 0x239a093c4a3024d))) (q (q (w 0x4b40ca48ff829a 0x240e03f82009203 0x177a0ffc13303fd 0xa144454905850a) (w 0xdb403384749117 0x22ac47a49078426 0x93c11d48a5914a 0x2426359811e9157)) (q (w 0x18b2485c15b10b9 0x1a32486c6870246 0x1942487c58f004a 0x168a328c45b08b2) (w 0x14da488c06b00c6 0x19431745378246 0x47a488c9110b32 0x1abc08f49138d46))))) (q (q (q (q (w 0x209c3ff838a8d5f 0xad436a49158642 0x12c21e42af855e 0x2454157827b068e) (w 0xabe190838b104e 0xcf215ac06b03e5 0x1c9421c4347809e 0xbec43783b08e4b)) (q (w 0x1bfc175854d0e26 0x133414285010e46 0xd1c1178691099e 0x100434082bb02aa) (w 0x1174353870f0e4a 0x6cc21286a10ce2 0x118404a8441087e 0x8be35486ad0872))) (q (q (w 0x1e0c266c12111a9 0x158422983d50412 0x1aa437686ad0dfe 0x35428944cf879a) (w 0x22e4088824504c2 0x114c1048215042e 0xec42a686e30aba 0xef400884ed0a5e)) (q (w 0x19c41af80e306c6 0x197c35685ff0d42 0x9ec14f83cd0dda 0x13643518449058a) (w 0x13fc175830305f6 0xa1422086a7099e 0x1aa415d86810d22 0x116c355845d0e1e)))) (q (q (q (w 0x22e436b841e8607 0x8bc2a08243048a 0xec41c5853109ca 0x2ec38f83150756) (w 0x152c17582fb0606 0x1a8415d84cf09fe 0x1bb432f86ad0bfe 0x118c22083cd0d52)) (q (w 0x1c3c3408691050a 0x2ee22d86ab08ba 0x1ab438f827d10e9 0xc841c584410d52) (w 0x118c37e83ab0176 0x1aac22e86a708c2 0x1dd41af834708b6 0x1bf405d83210716))) (q (q (w 0x116c355846108c6 0x245205dc45d0d4e 0x10f4351804f0096 0x2ec22d86ab0642) (w 0x4840c88616845f 0x9743a981990342 0x153429d84df0996 0x1a042e18285048e)) (q (w 0x1e0c16383fd073a 0x7241c7838b0c62 0x117435386ad009e 0x8bc34886a90cbe) (w 0x10f40d984390756 0xc9c05d845b0d56 0x233205dc45b0d56 0x244a0c8c1a10fbe))))))))) (q (q (q (q (q (q (q (q (w 0x64c0cb87f10282 0x50611f823d03be 0x18c43c18123118d 0x77e32f81a10cbe) (w 0x8c40ef81410c2d 0x90435481b30466 0x1fca0a0c0bb0c92 0x187c12e41df82c2)) (q (w 0x77c30b81a10246 0x50421d83ab076a 0x1aa41f3865f079a 0x9043c186310d5a) (w 0x93c128891308ca 0x9720a0c0bb0c92 0x185c0d08123096e 0x1a9c200815502c2))) (q (q (w 0x50435583b708b2 0x19241e6824108d2 0x18c4354865f0176 0x109c1e941418f06) (w 0x1bfc2b0822f88a6 0x63c3eb841e8463 0x1a9c11884b90a96 0xf3435583b708b2)) (q (w 0x197c0d086ad07ce 0x100435342338d52 0xf4c20383f70756 0x131c3d68723083e) (w 0x55411c81b303de 0x1ab41f380bb0c92 0x197c0d081410f06 0xbee31881230d52)))) (q (q (q (w 0xf4c181c4410ab5 0x13142b084530ea6 0x63c25c83478dfe 0x684091823305f6) (w 0x1ab435483e70cbe 0x1aaa119c7830c62 0x114c3a983d30606 0x1bfc26285610462)) (q (w 0x1ab435483e70cbe 0xca2118c7830c62 0x170c2f1869101b2 0x1aac05380ab067a) (w 0x2540b086a708b2 0x1a0217dc23b0472 0xbdc348828505e6 0xf9c1f9841d0daa))) (q (q (w 0xc0e13e86ad0d52 0x64c200819911f9 0xc0c35543bd82c2 0x1a9c1ea83d3084e) (w 0x114c1af83bd0e46 0x131c383855d08ae 0x192417d81b303de 0x1aa41f3865f0176)) (q (w 0x5043c186310d5a 0x152c24d82330c2e 0x6cc3a942318462 0x58429d82390996) (w 0x8c41d583b507a6 0x197c05d8649079a 0x18c435686a907ce 0x8c611986170282))))) (q (q (q (q (w 0x116435580ad0c41 0x8c409087350d4e 0x19240a082330c2e 0xc9c41441418176) (w 0x11641da86ab0463 0x50c489423387e2 0x93c12882070402 0x5840eb885d0092)) (q (w 0x8ce0e282330d4e 0xbee46880dd0a51 0x1692181c15f1165 0xef610482190f56) (w 0x1ec29480dd0bc5 0x240c10085a511a2 0x1aa411986170f56 0x5041de81c5079a))) (q (q (w 0x2ec32486ad0cbe 0x1fc17d85e287ab 0x218403885a500f6 0x185c1de83d5100e) (w 0x197c35481410466 0x2ec32483cd0d5a 0x8fc1fe88288177 0x50605681ed064e)) (q (w 0x9820f6c8630d01 0x37412f42338342 0x211410042fb841e 0x12c42243bd8392) (w 0xfce260855887ab 0x6ba260c149035d 0xee01f803b0296 0x1f1201fc1c70879)))) (q (q (q (w 0x19fa0a5c20f0fd2 0x234411b41af90f2 0x8de2d186910d3e 0x133e34d88cd0cb9) (w 0x1782272c2c70cfd 0x1f7432344ff90d2 0x150610c887e8a27 0x156e22b870104b9)) (q (w 0x35407284ff0b45 0x109c182834089ff 0x1bfc3d684530846 0xdbc12e84d909b6) (w 0x7042f0434186e6 0x70613080d501ca 0xbfc20387270cfd 0x136c3d68423083e))) (q (q (w 0x1a6c1f386990756 0x7042b0c6910d3e 0x17820e0c2090ef2 0x185e06a80e50e9a) (w 0x12aa30fc1610af1 0x191a255c45b048a 0x156a255c4ab0f56 0x1a440e083418682)) (q (w 0x1a6c1f386930cde 0x185c13141c18d3e 0x168a2adc6910ac2 0x1de410c82150956) (w 0x7042ad8209042e 0x70634f85fd0d26 0x12ae1828731074d 0x156e1b7837309da)))))) (q (q (q (q (q (w 0xec429784ab0825 0x114c1b78373084e 0x1bfc3d6875f08ae 0x97c26c84db09ba) (w 0x120410a824307ce 0x191c22d83b10a62 0x185434886170fba 0x6640d081a5034e)) (q (w 0x17f4349866f0382 0x70634d86990d3e 0x1972083c017020d 0xe8422b41c18382) (w 0x22e42ac43a184c6 0x114c1b781db088e 0x17021d8c25f08ae 0x39407785e1107a))) (q (q (w 0x12ae131842781aa 0x1de43a1804d1051 0x1214255452f8412 0x1d043234485883e) (w 0xeb434e83ab08ba 0x41c0c741c18382 0xeb607a84fe820f 0x18ba27fc3731099)) (q (w 0x15662f085c111c6 0x1e543ac813311fd 0x63c004812a8ac3 0x1a5c1d585608257) (w 0x5ac25e46fd8382 0x6cc0da88870902 0xf7c090812f0ea6 0xd0434e83e507d6)))) (q (q (q (w 0x17f4349866f08b6 0x1a7c34d86970756 0x7041d785310c5e 0x1de413184d50e0e) (w 0x5ae34886170dfa 0x4841b78313088d 0xfac473845708a6 0x91412184810272)) (q (w 0x136438386ff02d6 0x17f4349826309aa 0x1a7c34d86970756 0x1de431786910c2e) (w 0x13a42aa85310dfa 0x4a20b5c1c1075e 0x1c1c3a981f1001a 0x90c0da825f09aa))) (q (q (w 0x12cc0b581a71172 0x17f434983af0a62 0x62c34f869b0382 0x1de431786910c2e) (w 0x36323845d0dfa 0x554202852d09c9 0xf74090827d031e 0x70434b83ab07be)) (q (w 0x1b5a0b5c69b0d22 0x55c240431382de 0x85410882170256 0x1c240b583e50682) (w 0x1a442fe86930cde 0x18540d086470d3e 0x12cc34c869b001a 0xf760e083af0a62))))) (q (q (q (q (w 0x39407782110ab1 0x1354130825d01aa 0x68434f869107ba 0xf7634d800d0c2a) (w 0x13542a483a10845 0x63c25c87090dfe 0xfac4738121044e 0x90c2408139042e)) (q (w 0xebc29883dd048a 0x1a5c1d585fd0d26 0x191c34f86910382 0x1a6c00686150342) (w 0x1cd2006c64708ba 0x1c1c0d987530242 0x98c23484d50472 0x58431787790802))) (q (q (w 0x70434b83ab0ac2 0xf7634884270d3e 0x19bc1a083e502d5 0x1c2434f86910d26) (w 0x3434c83dd0c2a 0x4e4473416b8d36 0x12d408384810242 0x76c3df83de8683)) (q (w 0x12d408383410242 0x121443e818e820f 0x5ac083817702da 0x1a4c13184d90dfe) (w 0x1a7c34b83ab0bfa 0x14c434884270446 0xf7430a81c1075e 0x1c2434d800d0d32)))) (q (q (q (w 0x8643d585a2820f 0x5b6104877902d7 0x41e006869f020e 0x13540b6c16d0955) (w 0x1a44006869f020e 0x6843ee8614820f 0x1a6c34c81070332 0x1d0434e4107801a)) (q (w 0x341d5845902ef 0x3bc2ac400d820e 0x15b2083c0d501ca 0x9843a482450486) (w 0x235c47341c18342 0xcc2f041db87be 0x239c0a888d48683 0x3432e43af87be))) (q (q (w 0xb541b782e6801b 0x98446483a9048e 0x1b6c26f875f0502 0x108c3cb85530aa2) (w 0xb1c33f82ff089e 0xffc0b082bb0c8e 0x1a4c33784070802 0xa06348861707ce)) (q (w 0x98c1e982090999 0x154c2a484df0dc6 0xf9c0068281083e 0x1a5c34886170d3e) (w 0x110438143dd8ac2 0x1a7429788150956 0x1a6422e84590c8e 0x1a5c1f3869107ba))))))) (q (q (q (q (q (q (w 0xf7632e869f0ac2 0xbfc36d83490845 0xa0434b82c70cfe 0x1e5c20383ff0576) (w 0x98c26d87ad09aa 0xa0634c86910c2e 0xbdc17f88a90cfd 0xa04202c4210693)) (q (w 0x98c26d87ad0d32 0x191a140c6910c2e 0x11740bbc45902ee 0x1a7c3bc8281096b) (w 0x5aa140c65d07ba 0xf3c34b416b8412 0xbfc36d83af0846 0xb1c0c7867f0242))) (q (q (w 0x10041ff81550576 0x12f21e7c7970e12 0x1a5c0de83af0262 0x104423084cf0876) (w 0x116c34e83cf080e 0x1a421d7c69f0d22 0x10121e7c615079e 0x136c3d683cf080e)) (q (w 0x1a440f5810704c2 0x48c473869687bb 0x58c0c781130242 0x58e30a840102aa) (w 0x191c22d869d0386 0x215c2c141c38c5e 0x234417b83091072 0x1b6c22b84230cfe)))) (q (q (q (w 0x5340a9827d07ca 0x1a5c47383e307be 0xaec0c781210246 0x10041ff815502be) (w 0x1e5c384869f0d22 0x48442c818e87c7 0x101634b83e507be 0x101c23484cf083e)) (q (w 0x1bfc3d681c307c6 0x1de412e84d909b6 0x1a7c32e83dd0c5e 0x70e14086150e12) (w 0x1d41eec0cb0bc1 0x86410285a300c2 0x48426f87490412 0x89c1d7818f0aa6))) (q (q (w 0x1c2424b869f0452 0xebe34881eb020e 0x154c26f816b0955 0x1a7c34883cf02d7) (w 0x12e61638082879f 0x108417f84cd8cfe 0x101c233816b0d22 0x18541d78647079e)) (q (w 0x9ea0b5c69f0d22 0x48c18e86970832 0x1a743a984390242 0x116c112840f08c2) (w 0x185434a864702c6 0x64420241638d3e 0x1eb41f18407090a 0x12ac26c84db0dfe))))) (q (q (q (q (w 0x18bc3bc8163084e 0x1c1c0e1824102d6 0xa0430a865d0e12 0x6020b1c69f0d22) (w 0x168c3d5816b858e 0xbfc10482190cfe 0x7ac083844f04c6 0x60626a869f0d22)) (q (w 0x6043bc86170e91 0x185432e816309aa 0x58e34c86910502 0x1a5c1f3812307a5) (w 0x58e25a81628303 0x19fa0c8c1330e69 0x70e17b82ff103a 0x85410b8245024d))) (q (q (w 0x154c26f826304c2 0x9f400781c30846 0x1a5c1f3854d07a6 0x1a4c22d869d0766) (w 0x49e30b800d0bfa 0x94409088a507e9 0xedc1f3874707a6 0x191c0b081910d2e)) (q (w 0x7ac348869f024e 0x185434c86e3001a 0xa061af8710824f 0xecc21183e70d2d) (w 0xebe22d869d0692 0x138415d82c7035d 0xfa420387850f1e 0x10841d383950726)))) (q (q (q (w 0x187c1a485c10846 0x1a4c33783b7079a 0x1a4434f83af0c8e 0xc1417f8544835f) (w 0x108c007833306e6 0x15341e9845308ae 0x6bc1d9869707ce 0x137437f87ad0ebe)) (q (w 0x185c13184d909b6 0x49c348869f0ef2 0x197400686930c2a 0x1a64371879702c6) (w 0x6061d98180824f 0x12cc2a183130255 0xdbc16a84ed0826 0xea41d383eb07d2))) (q (q (w 0x1eb43af84230842 0x98a0d7c4db09ba 0xd2411b81af1136 0xedc22d83cd0c8e) (w 0x1a64349866f0d3a 0x1a440f581070d3e 0xa2c03a8340835f 0x8242798373040a)) (q (w 0x1d7c13181c10752 0x108c2a9855109be 0x17f434981c3046e 0x1a440f581070d3e) (w 0x1c446841c184fa 0x203c1fa82090a52 0x3c09081c10c8e 0x1a5c1f3854d07a6)))))) (q (q (q (q (q (w 0x7ac08381af0766 0x1a643718709001a 0x1332007c69f0d22 0x63c004828d0a32) (w 0x150c27086d702de 0xe4416a84130f0a 0xea41d383e906de 0x1a4c33784230842)) (q (w 0xf3434c87970e12 0x1eb43af8349084e 0x191c25584db09ba 0x1a6434e83b708b6) (w 0x1de40c0869f0d22 0x49c34f800f0c5e 0x1b8c0b1865d001a 0x7dc25e400f8d32))) (q (q (w 0xf52083c21b043a 0x41c07184550882 0x82413184d90dfe 0xee4099880f07ea) (w 0x109c34f8163076a 0x4aa071c6910cba 0xfac1f4836f0a1a 0x108c1d4840907ee)) (q (w 0x13743d6875f0842 0x226c255410789b6 0x1a4c3378237020e 0x109c34f83b5079a) (w 0x117432381eb0d22 0xf6c179410787e2 0x25405583dc824f 0x49c40780610a12)))) (q (q (q (w 0x41c17b82ff0cfe 0x125c0e380e30c2a 0xfc41da83b90e12 0x1174323842702c6) (w 0x41e348865d001e 0xe44093c3270fd9 0x191c1f883b9074e 0x2b442a412b88ba)) (q (w 0x160c3a286f70522 0x4ac17f83090cfe 0xfc41da83b90d2a 0x1d7c22e86470d22) (w 0x41c3bc826309ba 0x1a4422e8647084e 0x3e0b1800f0cba 0x129a083c0490a11))) (q (q (w 0x85c1d68261048a 0xc141d08779042a 0x1a5c1f38423083e 0x1a4c22d869d0766) (w 0x13540b1865d0bfa 0x1a44007855d0a92 0x191a095c6990d3e 0x1a4434f812b02da)) (q (w 0x4ae00784d50cba 0x5b6095845d0c8d 0x1d0c07181c7020d 0x5b425582090ef2) (w 0x3c26a865d0d22 0x58c09583f10772 0x153446d83d2801f 0x237c1e940e387ce))))) (q (q (q (q (w 0x41e37183e7001a 0xb54206412b8aba 0x11840ae879082c7 0x6cc443843b097a) (w 0xf7c090812f0ea6 0xdcc0b1841d07ca 0x1d7c1d383a906de 0x136c26e87070f5a)) (q (w 0x1a64349866f09aa 0x18620b6c6910c2e 0x91c2e08181873a 0x1a741a4816d04be) (w 0x1584317877908b6 0x1a4430b869f034a 0x19740d086150d32 0x12cc2ad416d801e))) (q (q (w 0x1eb43af80e308ae 0x136c26e86e30dfe 0x6be1f384d509b2 0x11e437184af01c5) (w 0x97c1d882430aba 0x69c0d081a5035e 0x156c1d441af87ce 0x1b8c3af85490383)) (q (w 0x11e425780e30a72 0x6940d782151172 0x1352071c1a70342 0x1d7c0e04107820e) (w 0x158c2b288b90f5a 0x41c12f83b10486 0x116c1a480e30422 0x19bc0b6869707ce)))) (q (q (q (w 0x66400685fd0d26 0x1a4430b869f0d32 0x197400781a10c2a 0x6be22d869c82db) (w 0x66408341c18766 0x3c0d086150d3e 0x5b40e086970cba 0x4ac1d841078d32)) (q (w 0x6642fe8693020e 0x3c0d086150c2e 0x116c34f83e70cba 0x1a440b681c10d2e) (w 0xd2407141078d32 0x1a5c22d81070422 0x1a4c337816d0382 0x1a7c34c800d0bfa))) (q (q (w 0x197400786910c2e 0x68430a81990a26 0x3634c865d001e 0x340bb800f88ba) (w 0x2b43a7812681c7 0x191c0e58327020f 0xfc407183b9001e 0xe3a006c69b001a)) (q (w 0x4840fa400f87fa 0x4ae034847281c7 0x1a620b6c0f91081 0xb84178417788ba) (w 0xbfc38541c18dc2 0x7de2aa84468387 0x17820abc157031d 0xecc44a42179222)))))))) (q (q (q (q (q (q (q (w 0x5ec0c28402846f 0xb860e488988517 0x16da189c12d11a9 0x11f40dc43338422) (w 0xc249809a8683 0x99413483548137 0xe860ca801c8693 0xeb60cc8121031a)) (q (w 0xca2084c1090681 0x9321a0c06b1092 0x6ac0c9424d894a 0xa4017809a875f) (w 0xd9417e88308763 0x130c0f8427f84fe 0xf3e019868c85fb 0xf7610780670fd5))) (q (q (w 0x16621cfc39f0bad 0x167209ec6f3027a 0x16521f1c6f30fea 0xfa61a5891100ce) (w 0x24021fec8030af9 0x22b428d4405835a 0x10363d486ba8813 0x103e34484590d19)) (q (w 0x17b220ec6bb023d 0xfec44644278066 0x114e22c86ce87f7 0x1aca23ec1a110c9) (w 0x1d843a4448588b2 0xe4c27644939192 0xcc2ec44a5872a 0xcc32244a78c8a)))) (q (q (q (w 0x12be17b87108957 0xf0e1e183bf08a1 0xad21fec0fd07f9 0x114607282630ede) (w 0x17ba259c45b0d19 0x3dc2ba44b588b2 0x1dcc44544cd81de 0x48c46e44cf8f2e)) (q (w 0x8441b3845689cb 0x13ce14283d689d3 0x1a3a199c3330ba1 0x23c2286c62d0422) (w 0x155a289c5470422 0x16ea12ac25704aa 0x116c320452d81b6 0x14c60bd811e8a5f))) (q (q (w 0x150e2ab845d1211 0x194432a845d0d95 0x1a7422c86988a8b 0x154601985e88a8f) (w 0x1556322845d0d11 0x156632b845d0d99 0x156e2f5845d0bb1 0x18e2213c4270d15)) (q (w 0x17ba2b6c62708ba 0x36c3ab457588b6 0x39406f859c8b07 0x39407a85948b47) (w 0x17f635b811e8b83 0x1a3a30ac2850d85 0x17aa30bc5a106ee 0xddc32b44b5896a))))) (q (q (q (q (w 0x161e2c3811e8c3f 0x166a317c3e70cc5 0xbfc37a461f8c3e 0x19fe1d283a70c2e) (w 0x194a349c45b0955 0x1b0234ac6c908ba 0xd7236bc64f08ba 0x20fc1ad43db87b6)) (q (w 0xa543db843706b7 0xd6a379c3cd1066 0x1b621adc2950f6e 0xf3414a87b7107e) (w 0xd6e1e6835a8db3 0xdfa0bbc1770c8d 0xdfe1ac835d055a 0x146a37bc2950e71))) (q (q (w 0xf4617f83a907a2 0xaba0d1c1a305d9 0x7ac1f442af878e 0x956129825485db) (w 0x5021f4c04b11e5 0x78c47041418396 0x14fe1df853e8dfb 0xa220b1c3c102c5)) (q (w 0xecc21c42898786 0x1c0e13e881c8e03 0x17a2387c0bb0d49 0x9f43ec4725920a) (w 0x1d0622d857a8e4f 0x1cac34647438b1e 0x1d3e22d859a8e8b 0x11742cd47598b5e)))) (q (q (q (w 0x5fc323476f8b56 0x35e06b875682ff 0x16aa1a4c3490cdd 0x192234cc69906da) (w 0x1c62323c64706ce 0x8c345471986ce 0x15462a886868eeb 0x19121adc6d906b5)) (q (w 0xd9c48944b38966 0x176236cc4bd11e2 0x116c20e45758aea 0x116c35545578aae) (w 0x116c32947798c92 0x1a6c1b386a88f1f 0x116c32b47a98da2 0x191a3dfc6d30f6f))) (q (q (w 0x1de43df8367035e 0x191e3238656835f 0x5fc2ac845d0d31 0x1f1622e86a682ff) (w 0x1bfc14447d78c92 0x1f7e22e86488513 0x1fc21e834506fd 0x1fa619281d90392)) (q (w 0x14a23c6c07f0f19 0x17042ed47f38432 0x3cc2be47f58b46 0x10405e803c81e7) (w 0x1d243178456807b 0x149c28f84df0dfe 0x3d42cd40bd8752 0x2024407462f8c82)))))) (q (q (q (q (q (w 0x3ec0ba4803838e 0x71403f880a9013 0x1eac40388609073 0x14c103480780e2) (w 0x2116163829a907f 0xf520fdc1fb032d 0x196a424c3e908ca 0x13428480330faa)) (q (w 0x1ec2ed81c50092 0x11bc041484d803a 0x2b4284823b058e 0x20e432e83d10cb6) (w 0x200c1db8669038a 0xddc33183e7109a 0x1eec3fa43d18b3a 0x227a1e8c3d101aa))) (q (q (w 0x201c1e8480384a6 0x68c10c857287a3 0x2f2426c3e70a52 0x21342d485890432) (w 0xe4402687ec817b 0x8840a780408b13 0x34c0fe81010982 0xea409082f70b12)) (q (w 0x1374384875f031e 0x2f4130878909aa 0x57c0aa824104a6 0x142411f88ab0476) (w 0x741e881a1038a 0x20e446840bd815a 0x20f42c940bd817a 0x35407780f50fea)))) (q (q (q (w 0x2f640383d1017a 0xe2a080c4850d75 0x53e28b839109f6 0x16b2110c4b704c1) (w 0x227c120814f100e 0x2f605680bd0cce 0xe3418a83910a9d 0xdf4211414f871e)) (q (w 0xe743d1878886fb 0x3cc2ce43d18722 0x121622e866481e7 0x116c33280b90cd1) (w 0x743e8888f08ba 0x1dba25bc0bd0c82 0x2e62d087590172 0x13061db816b0a89))) (q (q (w 0x224020430f861e 0x4dc0a3884f0572 0x80c14e80550022 0x24540e4832710aa) (w 0x116c344868d1032 0x1914342858108ba 0xbfc05c8071061e 0xdf4104821905ee)) (q (w 0xf9c0d085290346 0x1e340064055803a 0x15602a835f06ce 0xd7c1b381d90019) (w 0x1b14193838b07a2 0x2f402a864f08b6 0x15600e84b70342 0x2260ba81810ae9))))) (q (q (q (q (w 0x3bc07281750b66 0x2f425b805501aa 0xd9c1ac800c80ab 0x207432d40b986be) (w 0x1c7c17b82ff04fa 0x10f41d584410eba 0x116c3328669087e 0x12402880b908ba)) (q (w 0x198c1f38641009e 0x51e29685da826f 0x4de09b80a9014a 0xed422087030e3d) (w 0x130421f843d0756 0xe4c14484d882eb 0x116c123871b04c2 0x5d4322866d0b7e))) (q (q (w 0x2941f3804f00a2 0xbdc17f8305060e 0x5d60d083e706fa 0x144054872b0aa1) (w 0x6840ba86d707a2 0x14405c4175803a 0x15409b81750092 0x2942d94175817a)) (q (w 0x5d407780e50152 0x15605e8055026e 0x10f409bc4630715 0x68e0e48175864e) (w 0x80e329845b0d9e 0x1104123872f0869 0x1b3c052843d0b9a 0x12402880b908b6)))) (q (q (q (w 0x194c3338203009e 0x17b205ec055017a 0x3bc07285cd11c6 0x199c05e828981aa) (w 0x71411f405580aa 0x47a14ec161017b 0x1341e58861025a 0x19a2187c829102a)) (q (w 0x16ba1e8c66508b2 0x145c25bc5ab08b2 0x1c402687ed0722 0x7f4104886c8983) (w 0xf441b381c50982 0x151c080811f025a 0xed41208251061e 0x71414e889f1156))) (q (q (w 0x116c0d1866883fb 0xb842a244c18c82 0x14d425944fb876a 0xe441d2851b0f2e) (w 0xe3c1c582bb058e 0x211a296c0530392 0xbfc142840b0ad6 0x154622d86448a9f)) (q (w 0xedc422854f0965 0x13ec29681750967 0xf9c0fe800d06ce 0x47c187810082eb) (w 0x22ac1da8251025a 0x71414e889f10c2 0xb1c14c41fd80fe 0x7f419184fb071e))))))) (q (q (q (q (q (q (w 0xc3c36244fb80fe 0xed4360825108b2 0x71414e889f1156 0x116c0d186c48a5b) (w 0x13ec0ba852d0c9e 0xeac37c417580aa 0x10fc22081210412 0x68e21e82070402)) (q (w 0x12ce2a284b30019 0xb1c395846707fd 0xedc2a284b30532 0x68e05c83e70346) (w 0x10f4100844110a5 0x116c05286c50f46 0x2e40d186630c9e 0x13c0248051015a))) (q (q (w 0x3942d9417582ea 0x177a0a3c14701de 0xe2a0d1c65b01ca 0x3942f44467873a) (w 0x3543a644b38cc6 0x22407284c089f7 0x2940a380d51006 0x2260ba84fb028e)) (q (w 0xed4364830f08a5 0x227c14e824f04a2 0x15604480550406 0x5d61af83590f51) (w 0x10d2101c2850dcd 0x17342208209048e 0x29421e820102ea 0x1b3c027804900a2)))) (q (q (q (w 0x154056865308b6 0x199c14480890cce 0x22243b240558112 0xa14464853508fe) (w 0x1d7c422868f0056 0x49426a84dd0f2e 0x68411083f104c2 0x19f4304862502ca)) (q (w 0x8fc0aa869f0d8e 0x1b4c127830e8113 0xa741da86cd08b2 0x90411f817d0112) (w 0x1b44335889f038a 0x1e6429a408980aa 0xaec163868f1192 0xc9c1c5838f0722))) (q (q (w 0x1a7c04485590f7e 0x22602a86c70da2 0x1efa092c1fd1071 0x22403f8125122a) (w 0x2b4044c0550d7e 0x1a3c101825e824b 0x81c41a82090242 0x1b1c335869f0402)) (q (w 0x5d61cd872a82cb 0x7643f4829906f2 0x17441d5824702ca 0x12402880a5087e) (w 0x15643df845d009e 0x1afc04481250cae 0x17c2044c0550cd6 0x3bc07285d111c6))))) (q (q (q (q (w 0x154335808901aa 0x226450865a80ab 0x49636284590d81 0x5960278051087d) (w 0x7f607b80f50ae5 0x80e320845b0cd1 0x13342dd80ed0af9 0x65c0a4889081db)) (q (w 0x2ac3a84289832a 0x2b40e28508861f 0x107e0d0841e8983 0x168210bc2ed042d) (w 0xc9c39442ed86da 0x13ee3d786d4899b 0x14261e283c907fd 0x1a021f1c3e30c51))) (q (q (w 0x39433241a38346 0x153e2f5852d8d4e 0x15ae33280f50b55 0xbee17d80630dd5) (w 0x7f42d280f10b09 0x45c1e3856881e3 0x15ac35341fd878a 0x170c06c85e28ad7)) (q (w 0x32a0a3c1470cbe 0xbfc2f64487890e 0x68412e45738bbe 0x3c4079865e84bb) (w 0x3ce3a5866681e3 0xd1a2bec13d04c5 0x3bc35343478422 0x173407786a88b03)))) (q (q (q (w 0x1ab407285f08b13 0x18c407285d68c4b 0x10261d584088ccb 0x188a34fc07f040d) (w 0x85c2eb46c18066 0x1cc40b42179222 0x143e28783548daf 0xdc61b8837509d9)) (q (w 0xea21bac02f0a55 0x1e5400e44ed8ec2 0x14ae13082330332 0x1a32373c0470185) (w 0xc8c41946f99152 0x4fe09f853e8e07 0x17bc07787b50b9d 0x16bc03780d501ca))) (q (q (w 0x19a407280f50bde 0x3ec00f453f8d56 0x104422684708e37 0x1c6c060472f8232) (w 0xbfc276471b8186 0x95e12b872e8e97 0xe2418c883704f5 0x1aaa1c4c6bb0efa)) (q (w 0xfcc0dc472f85fe 0xab440e41b9888e 0x71447d43f38562 0x2b402682c8888f) (w 0x1e2604c83408ecb 0x1b9e05286e70715 0x1e662ce80670c51 0x7ca09ec13d07c5)))))) (q (w 0x37417d43e3875a 0x1e4e0b0879285f7 0xd42286c50d0cb5 0xeba3d1c36d00ca) (w 0x106c1d443af82ba 0x135428d845704c6 0x1ebe24d84970dfe 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1787965338231586822),(3,1012735900393213761054998544407),(6,1753174),(7,1058470721096081562),(9,954875282531164297),(14,1425454),(29,7674629255567074533516),(30,7674696811760307019912),(31,1099011913835569335),(34,7969822190145161584776),(42,15436537953),(60,133605830910133),(65,1802442),(68,1035945575864393792),(71,1058472916629209118),(77,19949415999091713996046342),(79,846779546229530781),(91,212523165492200682788326650029407069528578917757329434),(92,945838393240854617),(93,843872),(94,102816619511962),(100,240186967199489090452979965979),(107,10551803339584254976022),(112,10604380193),(113,1396207697397170198),(118,85771571437601),(120,10201727009),(121,85769423659067),(128,16242262245),(131,133604757168306),(132,34456821090472030252384262),(136,14905419600110310195234),(146,133056612319334),(147,16309256379),(148,10847144907794660253702),(149,117570471175457090184601610),(154,1040455772025569454),(155,16443392154),(158,12215058489),(159,297137347494716231541116469282),(160,133606434889911),(163,10604478497),(165,279794095952431733781381193750),(167,61056435924611024069853206),(171,11142099159290017587238),(172,13282196222757367775272),(177,32947139713123221101887532),(178,16309305499),(179,128655344132262),(181,1058470171139063982),(182,10671595673),(185,12215115830),(186,129206710821069),(187,128657223270486),(191,1053959973032362073),(192,1990813),(200,1058472918575931567),(205,117269494144196338226946082),(207,95667175825457),(209,113260301500449),(215,133055269781593),(220,4317051569788936421427),(224,121509928059024),(225,299615645461932311582263738393),(235,1058448728716075162),(236,133605160050871),(237,127008761045158),(239,129205167055017),(240,16443400371),(246,113260301647919),(251,1801504180029521972),(253,824257149844930711),(254,127008962429102),(255,1040432681274720431),(257,16241868864),(267,963870386419859479),(271,12416630957),(272,19647258394225192691089440),(279,931039112868091513011654033446),(280,133605830910135),(281,11806425149670160719904),(283,8966176092743230144678),(294,247606446115881701997610811420),(298,103915124400186),(299,8929282598548362600605),(302,11806425149670160793647),(311,14794739153262386675778),(315,14564376781),(319,3579060206902842753046),(320,12987485162342346924063),(323,827043987806042008848248881175),(324,8412557572458780418214),(325,129206173704365),(326,12027736550504451858438),(327,1094493471136932041),(332,1035946125889749142),(333,126458200187082),(334,1058448729051619482),(341,125358218756250),(343,133606300901530),(345,1040455772025569327),(346,11437373169657520111647),(350,133605831098555),(351,1486246156249423882),(353,4464634531228745654297),(356,128656954998938),(358,13245271208861257801798),(361,927841585306673206),(363,13577348635934461657136),(364,1040456872678252694),(365,1026942225639629000),(368,16309305527),(369,1067478470241165512),(371,30226576963107594317611036),(374,7600743172038122463310),(375,12550660119),(378,14429716639),(381,2398346975798534291481),(382,1589801458478759958),(385,129207784399021),(389,2028478670243140771177216585777168),(390,1026937277300465809),(391,118210050842783),(393,101167352111273),(395,185825116192851),(397,133605831139541),(404,10551929453568162258970),(409,819740898450939932),(410,931000429492393648415188647990),(413,1094503917571219669),(414,133605831139506),(416,26296202859679909463449626),(419,1042418959786412277015595376678),(420,188030850195478),(427,128657021952174),(429,127008761372879),(440,123314123386405014953541657),(442,12507248302631803936778),(444,1026940026482163865),(446,34155991763778153507848224),(447,968390482211307670),(450,29319845686869884500394006),(451,14094164061),(452,73148683074331435402330226),(459,100957481266335730660638790),(463,927841589400092719),(464,11812519982),(470,401447),(471,129204361732241),(472,23878720168834128027025435),(474,15705358563),(475,16242229475),(476,16242262243),(478,134156727550135),(481,206716307021912),(487,1089984367172116511),(488,16242262080),(490,16376553623),(493,8523418197380820164758),(494,26296534923593984359268377),(496,1044962121573064870),(497,1396146674501820438),(500,12617998487),(502,29319661219450040407744537),(503,15638003880),(505,129207180583113),(506,1094477526137757862),(508,29319845722928921377816598),(509,130305953980587),(510,7600783725329784504367),(514,100617059377297),(516,1589895470011703334),(517,34156139369260888915304480),(518,15369650290),(519,133056612122702),(521,14942313105852063088706),(523,130307833036972),(524,127008761258150),(526,1089970077414260850),(527,13577312604388730609711),(531,113260301778991),(534,93696068076206599713513494),(535,10738720921),(538,36574286084320138514333728),(547,102816619511959),(550,134706416484532),(551,1020099166546597742856454406176),(552,240186664156269352916145717279),(553,16241262699),(559,217710953578554),(563,14094147738),(567,1058470172078719165),(569,1751936541212622854),(570,36573843362457421347078166),(571,1769950939722104838),(572,14315123789751604543522),(573,282280554242613596177798856738),(574,111225344855148633803726895),(575,1842008533760032774),(576,15089887040847405711394),(577,279805884750272098667825020966),(578,15703998523),(579,16926990787607296603275286),(580,3547439),(582,3350805),(583,3514649),(584,3547417),(585,279803768724178326555694850080),(586,3416349),(587,3383583),(591,3449175),(592,3547423),(593,14499591230488700059682),(594,123314123386407213708361757),(595,927843788423381039),(596,14499591248083033849922),(597,927843781712404511),(598,222109201236019),(599,12987449133545864831007),(601,1035914782559707169),(602,133056611729438),(603,133056611680280),(604,15772385487),(605,26599578134329822517215302),(606,963869287847886934),(607,10201276503),(608,128655411306670),(609,2892087),(610,3449143),(613,3547447),(614,16309256351),(615,68623707732133345900019043124610875426),(616,134156727894231),(617,11806208973589243494429),(623,3547457),(624,3187015),(625,289712427268365160154757873716),(626,108202698242195238399959087),(627,1040456873416392902),(628,113643491624268673533354039),(629,12987052816778589241376),(630,1445708812606111776),(631,3318099),(633,13208332681419566997542),(634,3187019),(637,73450766964290252902662348),(638,14765711547),(639,12987052816778052313120),(640,3481935),(641,3514703),(643,29319698112917294823981078),(644,15772459210),(646,113261912113209),(647,1292580927314640918),(649,6715425585332478287929),(651,4464548965583463874585),(652,55497419007051623021921723318199173186),(654,103366643826845),(656,13892198471),(657,102816485294234),(658,34156139261156903793066016),(660,299615645461891771489036132384),(661,96722588789153246367678496),(662,128649974259743),(663,12483190848),(664,1026919682966642856),(665,299615645646426784365235789894),(666,100949475365906288218857546),(667,31435871654542306642878486),(671,16241279009),(672,11806461196059701379097),(673,1053944579467083944),(674,16242262202),(675,133056612188246),(678,13208413754460270772294),(679,128653464518689),(680,113262180851790),(682,128656686399566),(683,1089973376486047912),(684,15704998008),(685,128655343992862),(687,36574286124867380446691360),(688,127008761110703),(692,8560329705972183711912),(693,128653061865505),(694,128655344189494),(695,120959836577951),(696,1040450275608510671),(697,927828391167139870),(698,133053390503966),(699,29319845686888028321480733),(700,12550750365),(702,11806735945873540644896),(704,1053900591283314717),(705,10551974491763392094230),(707,810742502202146832),(708,85769423691809),(715,1058449279075868826),(721,83569393541151),(736,711652310518341665),(746,73450914556265487358607560),(761,10671571097),(766,98967590600816),(774,1302681),(777,12214255646),(778,1035889492785487943),(779,927825092632322126),(780,16309256349),(781,12654903332112488210463),(782,1544801199621603384),(783,837753100084912186),(784,133603280773274),(786,86869472190497),(791,837753100084658209),(803,117660227149882),(808,15704998003),(818,819741997962543137),(831,12987435652984156684320),(841,927843785537609759),(842,15704998000),(844,8634040080387332194393),(847,118209782366374),(855,1035926881885814886),(864,1089966774986334239),(874,133605160050886),(875,133605160050841),(876,963869287847886937),(877,12322934001327489499206),(878,125359158403281),(879,15772278865),(880,13893189833),(881,3383655),(882,36573843430029008950460454),(883,120958896808076),(884,19647258394216945615585302),(885,1445673074652561430),(886,126451421356128),(887,126454038577241),(888,69518842983037269615321177),(889,8966158069548157657238),(890,10201464921),(891,8523422702080295076047),(892,1090000316399501390),(893,1950155949793017888),(894,103916131229846),(895,3449209),(896,1099011915513651410),(897,127008023109782),(898,1094503917638443206),(899,3383607),(900,3383599),(901,299615645461932312132019552281),(902,36574286124865180886564896),(903,1884256),(904,12986944725439260139551),(905,13872496542763753201752),(906,2892063),(907,1302678),(908,127243907148985244444270679),(909,544755279439118145315935568020),(910,36574175471422335722389542),(911,36574286196931022469922886),(912,133606032556210),(913,3481959),(914,8486430102296889712670),(915,15772278855),(916,14765670559),(917,129207381934287),(918,127008090284239),(919,1089933789570408527),(920,500915750973232424705161973518060919259202),(921,133605428486346),(922,129205167055014),(923,1441253589946597408),(924,1026940026280861894),(925,133603012305049),(926,11142297321521979711530),(927,8966158066798841749654),(928,102264246001680),(929,133053390389264),(930,8929282598548227899470),(931,1094478076094898346),(932,11806425149669892284448),(933,11843318655411645177888),(934,1310879),(935,102264782872600),(936,118209782210714),(937,11437526296992653131814),(938,125358420066458),(939,10551803340134145040406),(940,133053390454808),(941,103914385440826),(942,36574286156395326617550880),(943,3514721),(944,2892097),(945,129207918780570),(946,128656686407831),(947,14765670557),(948,1040449725382910154),(949,13893214362),(950,103366643826847),(951,128655343943704),(952,26599578080272879938953242),(953,3383639),(954,113257214107665),(955,2547999),(956,16241868896),(957,1040432131183337622),(958,15302631624),(959,117659958714422),(960,2892119),(961,12214599737),(962,14315123807345938333762),(963,16309330098),(964,215419400557778545337688121373),(965,8523422700980447428758),(966,14497276087),(967,12483190896),(968,1094504467595583658),(969,96722736381154319414001696),(970,127005875372207),(971,3383631),(972,819738700904136727),(973,1761439),(974,2941271),(975,1040432681274695830),(976,127005875364010),(977,12618117929806504124441),(978,8929061886975671803965),(979,13208413754460270542886),(980,14362214489),(981,102816686727321),(982,3481969),(983,710614156725252678529719926816),(984,11745411121),(985,716158662750707862),(986,87971601817750),(987,12483231859),(988,102816753819802),(989,12550668447),(990,247607957051759260403119505414),(991,16241868920),(992,13872496542212319518776),(993,13872496542762679066649),(994,15704260667),(995,120960373448863),(996,1445686270402904102),(997,13872496542762075086873),(998,14429708442),(999,10671570967),(1000,12282224794),(1001,13208332681418425950255),(1002,129206710821018),(1003,15704997984),(1004,15772278982),(1005,13872496541113814548536),(1006,129205167063215),(1007,12483125344),(1008,1728671),(1009,711635265403674654),(1010,125358420082888),(1011,14430060731),(1013,19647258430258388293386262),(1014,14765670587),(1015,127008023109787),(1016,102816082665626),(1017,299615645461891771488432029721),(1018,86871619936289),(1019,127007553347785),(1020,972895730905194646),(1021,133605092835482),(1022,1035927976296177703),(1023,8412710711340798935190),(1024,8412710711340798976150),(1026,1693488158186733624),(1028,824246153520562321),(1029,1035928531555958934),(1030,133605428494551),(1031,1094477526070509718),(1032,1094477526070542490),(1033,12987016787981636993041),(1034,1099011914909311159),(1035,133605160050838),(1036,15772262554),(1037,133605831123098),(1039,12986944727638752886809),(1040,118211594494102),(1041,26599578134303431016529942),(1042,121508585685146),(1043,14094540954),(1044,1094498968359362743),(1045,1053963273178300620),(1046,8670992147220174094495),(1047,1544788004408262688),(1048,29319698144468883111936022),(1049,1040449725517127830),(1051,15772434637),(1053,87421443293329),(1054,102815075917981),(1055,116010759012502),(1056,10738720925),(1057,10671595665),(1058,129208053055695),(1059,29319698112943136233275424),(1060,16308986007),(1061,13577312604388730871887),(1064,1508759207657734176),(1069,11437373169657520209951),(1070,12617998506),(1071,74051170959814380025741344),(1072,102816619479190),(1075,12617969311018801094687),(1076,100616052662425),(1077,125904685228079),(1078,36573843362462369485094944),(1080,34155991687204313848217632),(1081,118210050842790),(1083,827042477460455760500823244872),(1085,127558852821031),(1088,824258249557745814),(1089,5829855740962542395422),(1090,927803650880184367),(1091,133605830860978),(1093,465561775529117575319551556915063255744546),(1095,113260301385775),(1097,98967590600768),(1098,1040455773099507878),(1099,1040456873080971463),(1102,1094503917571063974),(1103,103366643867802),(1105,1094503917638443174),(1107,1094478076094898330),(1108,15772287183),(1109,102816485359770),(1111,129207180632271),(1112,134705946730703),(1114,1062970472500002995),(1115,129207784300717),(1116,123616834470152191827386402),(1117,702645111263797276),(1118,1914087023149891622),(1119,1094501167718318230),(1120,12013789338),(1121,7600878270131204579382),(1122,1058470170803527855),(1124,12987016787981905813536),(1125,13577348635934797389872),(1126,111225640025577860217970735),(1127,1094503917571219657),(1128,14362542169),(1129,1094503367748239538),(1132,103366643630231),(1138,702614872478982169),(1139,127008760987814),(1140,824246703410593945),(1141,15772278985),(1142,1089997561312190569),(1143,1053968764226060393),(1146,124806650757288),(1147,123615100178952994481725446),(1148,120959836577949),(1155,4464580488031405129753),(1156,1053941280395296874),(1157,103366643802285),(1158,8486430115490425069607),(1159,1089984369185931311),(1161,98967590600800),(1162,1094500068206264470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565088,get4 s2565088 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565088 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198a3f4c2ff0751 0xcd431f48038a9a 0x201e02581d6866b 0x133c1368287072d) (w 0xea428d845d0f2e 0xab416d4287850a 0x1aa216dc2f105e6 0x81440ec13300aa)) (q (w 0x6ec40e8288840b 0x207410386b7040a 0xa22102c07b0377 0x7e60dd81f90d6e) (w 0x7e440ec1e307d1 0x1bac12f41f98376 0x199c06c86e88dd7 0x17b412081930332))) (q (q (w 0x8fc05185cd012a 0x7ec0dd8061040a 0x7ec11c40a38376 0x20a2051c1bb0146) (w 0xfd4099804d076a 0x6ec0fc845302c2 0x28e05181610d92 0x6ee32b82110c81)) (q (w 0x19a436982110e91 0x168c32f41f98c7a 0x8160d0818e83f7 0xc5a11cc8a90a89) (w 0x114e1a983550656 0x122413082270e79 0xb6434e45a389be 0xb6635d806100d6)))) (q (q (q (w 0x1ba605683570591 0x1c6a414c82f06a1 0x23e2208c4710822 0xe74041482f873a) (w 0x2941918466906b 0x188c099883e9073 0x17bc03580330c7a 0x1dcc36287e106a2)) (q (w 0xea425d851b050a 0xc5434e86ab035e 0x14fc367872f009a 0x20d4163868d0576) (w 0x29423388390a8a 0x187c10c870c9073 0x29440c483f8eb2 0xc7c233484d84f6))) (q (q (w 0x19342a2884d014a 0x1d62326c83908b6 0xbec313484d811a 0x13417d884c909f) (w 0xf431380bf0562 0x4c0d684050072 0xcc011801d0e86 0x904326827304e2)) (q (w 0x191423382550eb6 0xe74052838d058e 0x4e41c845b0a8a 0x3fc3ac8405109d) (w 0xcc011801d0e86 0x9543ad82410026 0x2941c682c70c8a 0x20e422d8545073a))))) (q (q (q (q (w 0x15043b087108027 0xf63df87590c3e 0x190c05783b10025 0xe3416386450bee) (w 0x116c2a2839d014a 0x13b42a040139072 0x1efc30f82ff0c5e 0x5b43ac86530ef2)) (q (w 0xb1c32280130aea 0x9043ad80a5071a 0x20e422d839d0a8a 0x2fe050871a8027) (w 0x191407f82ff107d 0x30c06082c7003e 0x3943df8545071a 0x1efa05fc0bf0aea))) (q (q (w 0x29405f40c3907e 0x1104320844d03d2 0x4c23886530ef2 0x95c138883908b6) (w 0xe742a2864d04e6 0x2fe47586448027 0x7a0f4c4610025 0x11c37380c101fe)) (q (w 0x294138839d08ce 0xe74326827304ae 0x7e00984690a8a 0xf43e082cf05cd) (w 0x190c325861f0a2e 0x97c26c86ff08b6 0x1d6406e87bf0432 0x137c0d28262807b)))) (q (q (q (w 0xfac2228527049a 0xbfc20580c30752 0x1efc10c85f70c96 0x2fc22d861f0eb2) (w 0x1de432080e5007a 0x193414f80af003e 0x15140098653080e 0x104200fc83908b6)) (q (w 0x1934138839d008e 0x15d4050846703d2 0x4c2348545003e 0x7e129809e8027) (w 0xb0a01ec42906a1 0x34a023c42b0862 0x10ac22a409f87d2 0xe82057c85b06ce))) (q (q (w 0x2ba05fc1990342 0x14543b984cb0aba 0xe2c1c8855e815f 0x2bc43383150852) (w 0xd9c3d78329012a 0x14ec2b3822e815f 0x178c06e81fa8187 0x1a2a07fc7f50b4a)) (q (w 0x58420041e9910a 0x50c3dc811e83f7 0x9360338352845f 0x218212bc4650879) (w 0x1fc1ae42738262 0x81a158c295064a 0x71c1ea83bd045e 0x144453881102fa)))))) (q (q (q (q (q (w 0x23d4390403f807e 0x71c408817d045e 0xfa0bec1e30286 0x229a01fc3c508ca) (w 0xfe118803f015a 0x804103817d114d 0x23a42d5417d838e 0x35406c80e70bd6)) (q (w 0x132c1f1826283c7 0x844274856709be 0xf4436988ed0176 0x494035853f0d9e) (w 0x15140c584c08177 0x8c63e48748845f 0x1cf2161c73d0249 0xbee0d088cd07ee))) (q (q (w 0x1ba41ab82910ea9 0x1eb417d8125026a 0x7e426a84db0e12 0xee4117863d0da6) (w 0x14fc36786cb0202 0x19a40c58545015a 0x12ec1428124826b 0xa5c207872f09ce)) (q (w 0x4041dc82710ed6 0xaec1c583150d9e 0x1aac1b380ad071a 0x1b4c2a284fd0a8e) (w 0x15405d863c83f3 0xa460978418845f 0x9ec06984b5045e 0x94420e86ab03f2)))) (q (q (q (w 0x1342a3823b1156 0xe2c27e8053063e 0x7405681010772 0x2ea0fcc545026a) (w 0x10743ff85470522 0x18f40df8053096a 0x242c44f823b01a6 0x2b41dc846b11b2)) (q (w 0xe6c2a28135003a 0x2ee0fc81010efa 0xf209ac3670749 0x2ac25a403d8ee6) (w 0x172c1e881e301b2 0x151405d845904a6 0xe4428b86a6837f 0xd4417784b483c7))) (q (q (w 0x13042a241f98f46 0x24240968872845f 0x8bc2a2824f04a2 0x1eaa096c0bb08b2) (w 0x11641288909043a 0xa462a2824f0176 0x10a426a877303f1 0x1a6410c843504be)) (q (w 0x4b42a38291096e 0x15141e88241037e 0x4b605d84590d9a 0x151c1ee80470d99) (w 0x172c073812d0c72 0x90405d845904a6 0x13f2023c54507a2 0x116402386cd03c6))))) (q (q (q (q (w 0x15141e882410176 0x6fe1ab87c6808f 0x10d421587cf0fd5 0x18e410880ab0482) (w 0xf4405d8459025a 0x6c05a41e38a8a 0x120447b847f00b6 0xe9415284a5091a)) (q (w 0x1a422b86a70e22 0x1fac24a86ff0ebe 0x135c26c84dd096a 0x78c21584450886) (w 0x8442c0843504be 0x19dc30286b10d9a 0x94c2e583d10482 0x93c12889090272))) (q (q (w 0x11c09686390a8a 0x3200dc0bb08b2 0x1b34353836709fa 0x11642a2801b08d6) (w 0xd6c161401b8176 0x3426a86890e12 0x14b405787490066 0x6fc1088155096a)) (q (w 0x15141dc863910ba 0x68435386cd0036 0x116436483d1003a 0x11e2a284c10176) (w 0x78423882dd082d 0x8ec1c5838d02b6 0x158402a412d847a 0x11c056812c8273)))) (q (q (q (w 0x1ffa023c01b0a8a 0x2bc00683e90646 0x1b2400d85450202 0xe742e580ef0736) (w 0x18e410886a7008e 0xf4405d84590d9a 0x12d4055809e815f 0x4e400d8545015e)) (q (w 0x2ec22c86a70772 0x492057c22f013f 0x63c39e81210832 0x5543a484d50e12) (w 0x2bc31c885d0422 0x3bc04f801d0342 0x11c3be839d0b96 0x6c2a281010772))) (q (q (w 0x1a9c36686c907a2 0x212400dc0bb08b2 0x11c056817c808f 0x121432040478036) (w 0xd9c3e28646813f 0xd7c0ec80af801a 0xf6c1da40bb8036 0x4da080c33d0642)) (q (w 0xc9c00d843d0152 0x190c04d41258036 0x5400280b10bee 0x97c04380850452) (w 0xd4428a84df0922 0x4b603280dd1046 0x1405885f70135 0x21c0428229002a))))))) (q (q (q (q (q (q (w 0x159c25084910196 0x11042ac8455086a 0x4b418a8269087a 0x156c06e801b00ca) (w 0x6a002c047024a 0x864002406583b2 0x15643b7817702fe 0x1a52002c047013e)) (q (w 0x6643ca801d0e92 0x11542b384df04c6 0xed421e835f0882 0x1419e832100ca) (w 0x156404f80dd0432 0x1dbc092855b0036 0xc7421e4005808e 0xcc2aa40658892))) (q (q (w 0x37623381468137 0x4b600280710401 0x27c29680e50fbd 0x15ec22e858a8273) (w 0x11c05d855882b7 0x5fe3fb882a8177 0x44021808b0571 0x1dec103819f07b2)) (q (w 0xd3c0c3806104fa 0x10cc0bb847106a2 0x9ec0bf83150642 0x157c1c883b5078a) (w 0x1c3417b84350482 0x6642ae87730fae 0x11542b384df04c6 0x86c2a181390176)))) (q (q (q (w 0x194104809f043a 0x1409685590036 0x4602381250ab6 0x624030877b02d1) (w 0x1f9404a82df0196 0x105423884330eaa 0x98c0cc801104e2 0x159c12084df0942)) (q (w 0x157c22a84350722 0x1f5c09c83b5078a 0x27c10e821b0a86 0x156400d812d0412) (w 0x11c092855b000a 0xc9c21e40058176 0xb8400d80050882 0x2bc41440058036))) (q (q (w 0x156a008c1770fae 0x10e00d8139099a 0x11e2dc845d0b95 0x156c074842f0edd) (w 0x10a032c0d501b6 0x1f5c0328047073a 0x196129851c8087 0x19406a87bb028d)) (q (w 0x27440440438086 0x8ec236838a8117 0x34c02682568177 0x6e206dc23b0036) (w 0x2140f881d30672 0xdb403382130f96 0x157428a84cb0922 0x2ac06d40e98ee6))))) (q (q (q (q (w 0x4b605585f281b7 0x104a09cc0a10f65 0xcdc15281110c86 0x4ec11281d1059e) (w 0xf0c22a8457020a 0x15740f981f1074a 0x14543b984cb0a36 0xd9c1a5801106a2)) (q (w 0x20ec0ad401182e2 0x1ac422e864a8223 0x97c008826282b7 0x8441a8851509be) (w 0x1174321401186ce 0x138a0bbc67702d3 0xea415082cf066e 0x1d7c1a78455074a))) (q (q (w 0x136426e87730dfe 0x6a0bfc36709aa 0xe1c2af4187864e 0xd9c0c3843d0882) (w 0x156410880430036 0x1f5c00280db0ada 0x36e06d809f01b6 0x1f5a0c4c3670abd)) (q (w 0x1ac02183150022 0x142b680db0ab6 0xd2c0574011813e 0x4140e887bc831f) (w 0x5c409d80150016 0xca40f981f106a6 0x1284265877304c6 0x11542b3855d09be)))) (q (q (q (w 0x10f4220818f086a 0x10c00d82110022 0x1ac04f817702b6 0x142b680db0ab6) (w 0x93c47a400b8ab2 0x1ce4415401184a2 0x1afc23182ad04e2 0x6a06dc01b0892)) (q (w 0x10f40058463024e 0x175a005c01b030e 0x1d8409a41718fc6 0x540048108830f) (w 0xca415a885b0492 0x137c25084cb04be 0x63e1d682b48013 0x67e22083210879))) (q (q (w 0x342ae81b988aa 0xcf20dfc01b0016 0x63409483cd076a 0x128c23d84b103de) (w 0x6c005800d084a 0x7408081948253 0x1840348129033a 0x6fc24b87070196)) (q (w 0x98c124824b0332 0x2c006804304be 0x1bfc0dc40698036 0x2c006806909b2) (w 0x2b448a40698036 0x32c0c6c0610253 0x6e62b384a1033b 0x10c034864b0786)))))) (q (q (q (q (q (w 0x6c005800d0f0e 0x91c0cf843480d3 0x6c005800d0086 0x11040dc8454833f) (w 0x1a43138321087a 0x343c38043033e 0x1a600d80050016 0xed414980490ea9)) (q (w 0xc8419e86d506b2 0x6c005800d0f0e 0x1a6034835f0373 0x117403081290bed) (w 0x4142fa8605090e 0x343c3804300d2 0x1a600d80050016 0xdec094c77d09f9))) (q (q (w 0x4f4108856d0372 0x14005800d0f0e 0x4ec23d41bf8036 0x132c09dc1f303e2) (w 0x175c0c685e50ba6 0x24520c6c4250eda 0x18409d41d18152 0x56c2ad85f703a2)) (q (w 0x132c131818d0ada 0x904124824b09be 0x67c22a84350ace 0x6e421e835f0882) (w 0x1e1c02184250642 0x6c002800b001a 0x11a034c1bf00d2 0x604023413b88ce)))) (q (q (q (w 0x6742d9415b8036 0x159c250815b00ca 0x10f41af844108aa 0x1e1c02183210372) (w 0x6fc00d800b001a 0x41a034c069024a 0x6c005800d0642 0x4a2034c069013e)) (q (w 0x10f40dc878701b6 0x2c00683210ab2 0x1a603480db8036 0x41e37082e305e1) (w 0x21432f80b104bd 0x170c2d284df0922 0x10c22a855f0ace 0x1841af846701b6))) (q (q (w 0xde41c58391122a 0x1a404a88270f0e 0xc8421e84410372 0x10e00d800b001a) (w 0x2ec2b682130edd 0x209c21e83790086 0x25419081b901b6 0x2c006878700d2)) (q (w 0x195a002c01b000a 0xaf2021c59b0432 0x73c0844069864a 0x2ee312866a8163) (w 0x189a06dc1710be1 0x84436841258376 0x1c2a094c63b0cce 0x70c333415b8432))))) (q (q (q (q (w 0x196c331866b0b3a 0x185c3f941718cbe 0x1a1c34585a10d1e 0x63610981c28303) (w 0x120cec285069d 0x2a406987d50096 0x1854345419f8fc2 0x18dc03585e88373)) (q (w 0x189c22d863c8377 0x45c08d8556837f 0x19c2d441c3823a 0x7460ce83510c6e) (w 0x170c32f80eb0b09 0xbfc32d40eb81da 0x1b7416d40ed8cce 0x78e17f865283c3))) (q (q (w 0xbac16582670a31 0x5fe0bf825e83f3 0xd3c43388c30375 0x6ee1a7872506a2) (w 0xbfc34388cb0d1d 0x1e040ce421b8842 0x8642f8421d8fd2 0xa8c05b422f8b2a)) (q (w 0xc9415888d2816f 0x1ac29b423d8392 0xb5c3354251850a 0x23212bc6670cc6) (w 0x12046c09103ca 0x8642dd41e58366 0xe9c05b83a48523 0x135428d826104be)))) (q (q (q (w 0x91c24c8497092a 0xa4e07786ac816f 0xa5e35680f70b21 0x11e2148c2910b25) (w 0x82c106819b02ae 0x1c1c216835082af 0xecc0b2419b8ee6 0x1694077859c841b)) (q (w 0x39c2e142a18b26 0x22bc1f9827a81cf 0xac60e581d68547 0xae619d88cf04f5) (w 0x1a9215ec367069d 0xb0e34b86c709d6 0x8608d82790041 0x150a16bc7d90771))) (q (q (w 0xdf216dc1170236 0x23ac3be42dd8342 0xb8e37d819485bf 0xe3a178c2c70a11) (w 0xb1c2238235009a 0x8d61f4803f0036 0xeda05ec0ad0179 0x1bf408f846f04e6)) (q (w 0x57c284838d113e 0x6c1638235017a 0x20a05ec0ad007e 0x6c0e182c705be) (w 0x23ac3f240bd817a 0xc9c00282c70f0e 0xd3a05ec0bd0392 0x1243ea42358ee6)))))))) (q (q (q (q (q (q (q (w 0x7240024273809a 0xbcc2df42df8036 0x3543a6814685e7 0xbdc45485be85f7) (w 0xc9c09b8438863b 0x6a4438413782ca 0xf7c0a888e68673 0xbdc17f82f28677)) (q (w 0xadc0a983ee85e7 0x11c0e5800482a7 0x132c0c78262856f 0x1cec199418f89be) (w 0xd5e2e882090522 0xd9c45d86d70019 0xd662e185d106be 0x48417980bf0845))) (q (q (w 0x1eb42a683d304fa 0x115c2ae85630dc6 0xeac2e883e706b2 0xbce2dd85c3026e) (w 0xade09b83b3056d 0xd5c15b82f30b91 0x1cfc1ae42b78b76 0xadc2e642f3864a)) (q (w 0x1cc19180b8856f 0x17441b388bb001a 0x116c2dc43258b86 0xd6615b85cf06af) (w 0x1d221bec0ab0fa1 0xdf41ab43878e96 0xb9a1c7c2b70b9e 0xea41d282a5060a)))) (q (q (q (w 0x1bfc3af87c108ae 0x68413184d909ba 0x170c2e682fb054b 0x173c2e885bd0b8a) (w 0xe3c1998325056e 0x201c06942fb8b76 0x6c22d85b90156 0xbec2da82b70b9e)) (q (w 0xea43f4831c85f7 0x1e4c26e85c30ebe 0xc9415b83590036 0xd5a182c5bb0b9a) (w 0x82414883330f56 0xadc2e785d1060a 0x1eac1ac43058b76 0x174410482910666))) (q (q (w 0xa942e642918b76 0x173c2e885bd0b8a 0xa442e18325056e 0x51c2dd83050b6a) (w 0x241c356429185f6 0x1d1a152c6310b4a 0x13bc18b42b784a6 0x1b7c34642fb895a)) (q (w 0xd6c14a82d6860b 0xa5636983670d3a 0x1d7c1d487e90609 0x1d2426e801b05af) (w 0x19a410c80f50c46 0x1b4c2d786cf06ee 0xc1621782198d56 0x160a18ec4b90035))))) (q (q (q (q (w 0x84414a87af05b2 0x19540b586d3076e 0x6c334853f0d56 0x1b0434680bd0c7a) (w 0x1aec0568762852b 0xa54360868d0036 0xf3c1ce831c852b 0xa5631182950b9e)) (q (w 0xb66142836706a5 0x10ba14ac2950d9d 0x17bc10c831d81fa 0xc142f74325852a) (w 0xc944874305852a 0x4b43d243578c46 0xa542f782190cd2 0xe9c1c88082825b))) (q (q (w 0x4b411984dd0ebe 0xd5c00d82c70d9e 0x19a417b853f0d56 0x17bc18280f90c46) (w 0x1be207cc219052a 0xc942c7801b004a 0x1e9207cc0f90c46 0x165c32a412d8026)) (q (w 0xa5605685968433 0x3e43348241025a 0xc9610981f2860b 0x9321abc4df09a5) (w 0x8e4346424d86da 0x173c2bb82f705fe 0x88c1c8839d0d56 0x2d21acc6690d9e)))) (q (q (q (w 0xddc0bc848d00b6 0x13fc3f48163094a 0x135c26e84950ebe 0x15dc13085250726) (w 0x19ec00985cf0f4a 0x73433486cf0d72 0x1aac11186d307e2 0x8e4346872f00b7)) (q (w 0x1a7205ac2230d9e 0xc5418c821102fe 0x1cac31e83050d56 0x16c34680bd061a) (w 0x1b4c1ac80b505ee 0x19a435d86b90cf6 0x6c420e801b039a 0x1ca42f7405b8332))) (q (q (w 0x1a342268023067e 0x100c1ac82c708e2 0x6ac0c2858f0036 0x16c08c817b0306) (w 0x16ba011c19901f2 0xcfc0d780b900e6 0x110422684350f86 0x101c23882110dfe)) (q (w 0x149412c863d09b2 0xc14009831304c2 0x1aac089811501f2 0xc2436786d30cd2) (w 0x5240cc86cf0d56 0x88c07c81ad0b1e 0x6c011819906b2 0x6c11482188047)))))) (q (q (q (q (q (w 0x16e120809501f2 0x107205ac1df0839 0x44e07c81ab035a 0x1b4a08cc1dd0ef5) (w 0x1520bcc5af06ee 0x5ee108863d0f2a 0xa3443b8001057d 0x1e1428c84e109ea)) (q (w 0x13fc1b783950e62 0x1eb43af83a9074e 0x135426d84dd0f2e 0x5ec269400185fe) (w 0x6ae29f80f902f7 0x20dc1c482a30ff1 0xb1c35d8703076e 0x1a3400d82730036))) (q (q (w 0x173c36981ab0002 0x1ae433d86550026 0x19a400d83f10a7e 0x14c3ea41ab8696) (w 0x1f740d541ad8036 0x6ae36780f90036 0x1e54346821d0d89 0x5fc108863d017a)) (q (w 0x14fc07c86b90cf6 0x1fa41c88744839b 0x77600d853f026a 0x77429384df02f5) (w 0x3e429f81cd062a 0x4c2e7812d0caa 0xb5c26e417b8da6 0x1b3c0bd821504be)))) (q (q (q (w 0x14fc09686d3035e 0x6ac34e86690036 0x4b607c801b0fba 0x44a0bdc2ff0d9d) (w 0x6c2089c12d049e 0x3e405a8183022a 0x4b408981830036 0x2d600d80f9052a)) (q (w 0x66429f82610cd1 0x1dc06940f9825a 0x1d7c1d481af02f2 0x25402d80f909ba) (w 0x8c0bd80b50a7e 0x2d432a812d0a7e 0x8e04c802280b7 0x4b429f805b0bde))) (q (q (w 0x2d400985cf0caa 0x4b429f802280b7 0x2d400985cf0caa 0x17bc05487628047) (w 0x6c02d868d0046 0x14841d440238d76 0x125c24f851b06a6 0x8c355405b8936)) (q (w 0x1d8c00788948047 0x1e8434f804d0092 0x3e3bd81330cc2 0x1de30781910405) (w 0x14c444981850f21 0x228c0de8795029a 0x1dc00781330cc2 0x1de1e8800f8c1e))))) (q (q (q (q (w 0xfd4407881d0511 0x1dc007866102ce 0x8a007c60f0266 0x3544204077913a) (w 0x2d615085a50b82 0xa9207cc33d0045 0x1ff435286a907ce 0x19c31d41138d5a)) (q (w 0x10fc01141158b5a 0x140e5801a825b 0x5ee45f802282f3 0x54c1f781510125) (w 0x5461ba84528127 0x1b220c1c0b50b39 0x200c333418591de 0x6ae44185f08333))) (q (q (w 0x8a0d8c3210045 0x112c01141bd837a 0x77621d8022839b 0x8a101c43d0045) (w 0x72c01142158766 0x86621283b88397 0x8a11cc4370045 0x71c011424f864e)) (q (w 0x7260e48022838f 0xeda12cc7fb0045 0x206c0114289884a 0xa564078022851b) (w 0x8a150c31b0045 0x1b5401142a58e0a 0x7660ec802285af 0x8a147c28f0045)))) (q (q (q (w 0x188401143058c32 0xc662ea80228627 0x8a18dc4d10045 0x221c0114321902a) (w 0xcf640b8022864f 0x8a157c2af0045 0x1e4011433f922a 0x5060a0802280f3)) (q (w 0x8a093c1270045 0x1c0401143598de6 0xdb6212877886b7 0x15d2170c2e10045) (w 0x10940d74375884a 0x5960b28022835f 0x8a1c4c7330045 0xd1c011438f89f6))) (q (q (w 0xe864518022868f 0x8a01fc03f0045 0x404011417d82fa 0x6e212801a8203) (w 0x6fa1d3c80d0045 0x109400941bf884a 0x8f611e80228027 0x70a034c0690045)) (q (w 0xadc01141c3884a 0x8361068022856f 0x8a179c2f30045 0xac401142b98572) (w 0x4de09b80228563 0x8a0d6c4250359 0x5bc39e4023846e 0x3ce079865282df))))))) (q (q (q (q (q (q (w 0x1e2a04ec09d01d5 0x211a075c0a90646 0x1994314423785fe 0x13c10143b182e6) (w 0x19ac14985d08767 0xa5e14b866a8527 0x19042dc80ef0c91 0x7bc0e9847a876f)) (q (w 0x39e07a80e683a7 0x60c07388e50cbd 0x198c07785c881cf 0x110418d43b98d4a) (w 0x18dc2a687130756 0x18d416b838f04fa 0xde409e8334871f 0xe6c31d838f0572))) (q (q (w 0x146c37186350732 0xe441d2851f0dfe 0x67219ac63f0762 0x1dcc17f84cf065e) (w 0x594025833e871f 0xef631a816581f2 0x4041cf81670c15 0xd1413d82c1058a)) (q (w 0xd7419e8203055a 0x49c0548049009e 0x6c431a83890716 0x49e31a877d0203) (w 0xd7c31883350ec9 0x40409382710ffe 0x16da156c6350362 0x35c30942c1873a)))) (q (q (q (w 0x149c250839d0b6e 0xd7c31686310fd2 0x1841bd85990762 0x40409382710ffe) (w 0xab431386350362 0x18d40f040d78c76 0xed206bc0d70202 0xef40d8857104e6)) (q (w 0xcf2093c0d7067a 0xdc20f0c0d70092 0xbe4017802908fe 0x140428d82eb074a) (w 0xb02138c49d092e 0x182c15886270eae 0x17d431982710066 0x4041c883b10c56))) (q (q (w 0xb5c316806104fa 0x1cc2cc82bb024e 0x78412c807d0bae 0x49e31880d7067a) (w 0xb5c1de88970769 0x49c080863501ae 0x146c3bf823481af 0x9b416583171192)) (q (w 0x6427c850b057e 0x18ac2fa86db000e 0xfc406b800d0762 0x1dfc3f4400785fe) (w 0xec400387970a36 0xcb40ce400781ae 0x18c4003863a8203 0x1104127835a800f))))) (q (q (q (q (w 0x18fc31882ff0eba 0xf941a683b10c76 0x341428637054a 0x1e003827d01ae) (w 0x1e7a093c7350431 0x49c2b0419d8e6e 0x49c0ed41e18266 0x11a40fd4127803a)) (q (w 0x6c0b0885d0022 0x4600e8127025e 0x61c093c21104bd 0x86617785e6830f) (w 0x144c09182850e39 0x18d435786bf0db2 0xc6c19084bd0632 0x224c1e383cb04ea))) (q (q (w 0x7408d811d022e 0x1a141e483c503f6 0x20f4010423585e2 0x169c2f380fd0076) (w 0xa142c383ed0066 0x7ac0fe86af004a 0xf241e281fb003a 0x9d413c83111126)) (q (w 0x1a8c178868505fe 0x47408d84bd0d6e 0xdf44354021822e 0xf241e281fb003a) (w 0x8431a82f10d0a 0xcc18785e68043 0xf241e281fb003a 0x30a01dc2f10d0a)))) (q (q (q (w 0x5541f3873d0912 0x48c20086bf0a26 0xec31a81fd0d5e 0x740d082350042) (w 0x224c1e483c503f6 0x1adc08d811d022e 0x70c127840c8043 0x216c10c40218042)) (q (w 0x115c2b384cb03e2 0x1afc28986d907ce 0x47408d84bd1126 0x1adc3578635022e) (w 0x46c18d80050366 0xf2c00d8321022e 0x47401082db078a 0x1c1c43d81d28077))) (q (q (w 0x5fc26a810f021a 0x171c0778127086a 0xf1c1dd824104aa 0x117435186730c02) (w 0x103418a84bd0d66 0x144c35f803b0c6a 0x1b6416d83211126 0xf2c00d831b023a)) (q (w 0x45c08d83c50042 0x11c41c183128077 0x6c16d840d0076 0xf241e5811d0042) (w 0xee30e83508043 0xd42061c0e50ccd 0x8413d410d8c36 0x45e0108378821f)))))) (q (q (q (q (q (w 0x1df208dc0211001 0x8408f411d8042 0x55601086dc823f 0x1f920bfc0210555) (w 0x843aa41c38042 0x7f601087fe83a7 0x1bda10cc021067d 0x8429842358042)) (q (w 0x97e010830c84ab 0x1d8a083c021020d 0x8415c426d8042 0x9ce01082a284e3) (w 0x592075c02101d5 0x19c19240218042 0x19bc035834882cb 0x9e615e866e84eb))) (q (q (w 0x43a13dc0330c21 0x1841c242a38832 0xf94402411b8236 0xaae0728670854b) (w 0x1d2406a87bb0bba 0x9e2156c6790cb2 0x99436d866d06b2 0x19f433c826904ce)) (q (w 0x1dcc0f880610ce2 0x9e60d987070f2e 0x84413c84d50559 0x1400d867d0cb2) (w 0x132c3a9867c84f3 0x19d409183d70a76 0x1964135826504f2 0x9e61f880050366)))) (q (q (q (w 0xab613582650fa5 0x1e5c36d826d0cd9 0x2ac06a826309aa 0x68413382650f76) (w 0x1da41af84ae8563 0x19b433a82c70e5a 0x1d7c0198275055a 0x135426e87730dc6)) (q (w 0xac42ee82ab04c6 0x84433c81a10ce2 0x9e433b86590cfa 0x1b6c33842758c22) (w 0xaae29c850304f3 0x8410a8675055a 0x19e4308826704ca 0x116c13a81690cee))) (q (q (w 0x190a158c2750c86 0xafe13a82b988b6 0x9941a783670ce1 0x9e2160c66f04d2) (w 0x19f416085110a02 0x19e413382650562 0x5ae10a816a8563 0xafc15686770cea)) (q (w 0x19b413a861102d2 0xab628887230562 0xaf613482650579 0x6c416388eb0385) (w 0x19f415e866f0597 0x5a415f82ad0cee 0x19c4158866d04ea 0xb1c14781c282d3))))) (q (q (q (q (w 0xed403442758362 0x9d613a806982ee 0x80c220871f0cf9 0x19d41358265009e) (w 0x6c413a835f0cf2 0x1a603481b10faa 0x19f42a6879d0581 0x19d433c826b04ca)) (q (w 0xb1c462406980d2 0xa2415c81690036 0xaac2a6406980d2 0x9ac13382650cfa) (w 0x1a433686790cea 0xbfc077885080d3 0xe7433885bd0db6 0x9d613382650722))) (q (q (w 0x5a4034818b0021 0x9e2008c45b0c86 0x1f520b4c26704ca 0x19b413cc20d049e) (w 0xb04288850102d2 0x19e410a867d0042 0x5a40bc817682d3 0x82008c0690022)) (q (w 0xd9c33e4069842a 0x99417f84bb02d3 0x19b20bbc26904ce 0x443158177017a) (w 0x5de33c866f0ce2 0x2a42ee828103b1 0xbfc32c82750716 0x19c436d87970a36)))) (q (q (q (w 0x18ac33c826504ce 0x7660bb81b10022 0x46a13ac21505c1 0x394454839105ee) (w 0x1f5404a80a90bba 0x6c433886590e56 0x8f40ec866d02ee 0x18ac0bb81d90cda)) (q (w 0x8542b0411b8022 0x18ac050875082ef 0x2f431540a18022 0x210c2bf41d98022) (w 0x99c13284bb0602 0x19b4050866f04d2 0x1d409c41d983b2 0x18ac0ec83690b3e))) (q (q (w 0x19c4050866f0022 0x19b411b867880eb 0x3bc1338265017a 0x5a4008862b0cb2) (w 0x116c18786428143 0x19bc008862b0236 0x19c403a85bd0142 0x19e4299867c80eb)) (q (w 0x9ac13281fb080e 0x18ac05e866d0036 0x46c22d86430022 0x177405e866d04f6) (w 0x19c4008862b00ea 0x28608d86750512 0x4e639681550ed1 0x116c32181e10141))))))))) (q (q (q (q (q (q (q (q (w 0x9ec008862b0236 0x1d42ee80bd0cda 0xa72008c0110c56 0x10a43ae4075815a) (w 0x28617f83e7043a 0x6a051c0a30ca5 0x1541b6407580ea 0x67203ac0750237)) (q (w 0x149c03084df017e 0x62c00787e90a0e 0x6ba05fc2ff0266 0xdb405f835f0f1a) (w 0x1d40c885510146 0x1d605e845b0036 0x1d400e80bd0d25 0xe9421582fc80eb))) (q (q (w 0x84c03180df0abe 0xe6c19181fc8147 0xe040fe41558106 0x2e413e823682d3) (w 0x1edc2a8832306ba 0x4c0a3836d0f1e 0xb1c38b81550576 0x13f205cc01b02aa)) (q (w 0x2e400d82c502d2 0x6aa05cc0b90fce 0x11ac1f441558066 0x28a0b4c0b909fa) (w 0x1d3c1c8836d06ee 0x1cc1c581bf0bb2 0xc8c024807f00fa 0x2e40b4845b0f6e)))) (q (q (q (w 0x1fc4291811e8147 0x7205cc16103be 0xb1c12c4161884e 0xad400a80b082d3) (w 0x1284265832903ea 0xbf440f40b18022 0xe8415281dc8323 0x6cc0908005042a)) (q (w 0x131437f81f103e6 0x140278218833b 0xcf441b827083b3 0x11ca0ecc1d9042a) (w 0x77e00880310056 0xd6a07dc0fb0f69 0x13cc30141cd839a 0x642082c1050216))) (q (q (w 0x42e31d85ad022a 0x6460f887770195 0x7861c881350d51 0x6c00281c70d29) (w 0x7ee056878e838f 0x202a10ec20d0009 0x8de02780490316 0xa2c2c682c70ee9)) (q (w 0x47c0ae8193075e 0x80410381e70286 0x57411b801c82bb 0x12417083b50406) (w 0x2a42f68051009e 0x9ca0aec0ad0f1e 0xcf40bd83b502ea 0x144027804901f2))))) (q (q (q (q (w 0x6e401481508093 0x1b440f0872b0d16 0x125c002849f0a36 0x1a6c03583290936) (w 0x13c04a86070092 0x18ec05485ed00a2 0x51c00881fb02ba 0x13c10e80a50152)) (q (w 0x157a027c0ad0f1e 0xe4436886a90dea 0x1462d686d10426 0x1442f680df0d51) (w 0x12c2d682030882 0xe2c10c807d00e6 0x3ca028c24f009e 0x18ec333818708ce))) (q (q (w 0x13c1c583910da2 0x144354869b049e 0x13c23385890c76 0x12028c667049e) (w 0xb843548055042a 0x582028c0510392 0x4b40eb87d5105a 0x13c12780510396)) (q (w 0x1e3c028c05102f2 0x209c0fe838a81bf 0x3ce029804f0096 0x1a6c0f0818f0a4d) (w 0x37441086d10252 0x17b4333863b03a6 0x13c0d68050825b 0x576235859682a3)))) (q (q (q (w 0x33407e81290215 0x3bc1c881b3025a 0x119c2e686670d52 0x57400e80250b1a) (w 0x1a2c16480f30d36 0x37c3f681c502a2 0x96027804b00a6 0x9402788250fd9)) (q (w 0x154098820681bf 0x9436881870c76 0x904191869b009a 0x1e140ef868a809b) (w 0xe441c983950972 0x17342fe86a9009a 0x8ec03288ab02be 0x7435a8607047e))) (q (q (w 0xa7c333802503ae 0x206406f831f021e 0x1360088179009e 0x13403285890ccd) (w 0x96028878f004a 0x592026c07d03b1 0x44001404f8246 0x14600887308007)) (q (w 0x9ba06fc01105cd 0x443c240ef8022 0x3f600884a881e7 0x11da085c01108e5) (w 0x4444541298022 0x4ae008812a825b 0x1292098c01102c5 0x4408441518022)))))) (q (q (q (q (q (w 0x576008830a8213 0x220b0c011050d 0x4405b40098022 0x60088000816f) (w 0x72008c011071d 0x1fc17941638f62 0x1ac287832880ff 0x5d60d8838a82cb)) (q (w 0x1152079c10b01e5 0x3a0c3c211085a 0x84c2d0400f911e 0x1bc07d418f8d1e) (w 0x30e06185ec81f7 0x64e32080e50bb1 0x3aa0d6c06103e9 0xa9c09f407d80fa))) (q (q (w 0x98413187e903aa 0x1e7a075c4d50a36 0x4840f741198232 0x564098884a827f) (w 0x42a0acc1a7034a 0x96c171410b805e 0x74e0f6801c838b 0xcf202fc05f021d)) (q (w 0x6c41d941d580e6 0x104172803883af 0x10625986a48073 0x9520c9c1930c91) (w 0x5260ca81970292 0x51c19180a501b9 0x16e406c85d8814b 0x30e06186a881b3)))) (q (q (q (w 0x5d2039c07302f5 0x35417a40dd873a 0x116c06c852e82f7 0x5ec05240d98026) (w 0xe60a68038814b 0x3542a7842f0ad5 0x14602888c8829b 0x7da0bdc06103b1)) (q (w 0x15c15482cf01de 0xe943e5845700b2 0x157404280870752 0x1324383848f0ebe) (w 0x1400d81b303e2 0x146a02bc3770426 0xf640f8189007a 0x20c202cc24504c1))) (q (q (w 0x67428f408582c2 0x2e605c801c810f 0x131424f818706a1 0x4640a440ef8dfe) (w 0x18b208cc1330f3e 0x1a3a003c06b000e 0x4aa0a4c8c9026a 0x76400640298052)) (q (w 0x72095c06100d6 0x3ac21141198232 0x5dc00e40eb85fe 0x49a0c4c033030f) (w 0x67406584d90452 0x4cc0b341958f5e 0x106402f809282cf 0x17e13882150742))))) (q (q (q (q (w 0x7fa049c24d0b39 0x98c104879f0096 0x7426f8133038a 0x2cc46480330a4e) (w 0x194c03a80130b72 0x43af84ea80eb 0x1d4295800189ba 0x192c1f880130b72)) (q (w 0x191432482ff0cae 0xbfc00040758ca6 0x2ce04b810a8003 0xe14283837302a1) (w 0x22e423c80b30052 0x98c1258249034e 0x16e40008029824e 0x1d431381250026))) (q (q (w 0x195c2fb864b07e2 0x194c322864905fe 0x2ce2a480ea80eb 0x13aa03ac45b00e9) (w 0x3ae006812b010e 0x5dc0348627024a 0x194c17f84ab003a 0x42e03a86570c92)) (q (w 0x126c09382290651 0x8440ce813389b2 0x5de03a818882a3 0x17440cbc39d0609) (w 0x16405941c58132 0x82c3f5405989aa 0x14f42518243036a 0x1640ac81a5034e)))) (q (q (q (w 0x127424b83610f5a 0x7141948507070a 0x182431f86d105fe 0x9fc1f883cd0d7a) (w 0x119c09385b68167 0x25404c822909be 0x4342838527062a 0xd9c01282ff0fd2)) (q (w 0x854010800d0166 0x5dc010800d000e 0x2ce0858075042a 0x4ac0ce81330019) (w 0x62431887830042 0x85408580b30d5a 0x1d413a40b380ea 0x341b381948217))) (q (q (w 0x18b428680210256 0x1a3c340868b0216 0x1d410a80b30c8a 0x2ce04a826c80eb) (w 0x3ba085c0bd00e9 0x23ac08e410d80d6 0x147c08681be823b 0x4e40068367026a)) (q (w 0xb1c04182c70722 0x1e241ce85c2821b 0x6dc0418139001a 0x43432486310f06) (w 0x1d4163810b0f6e 0x14bc03ac07504f2 0x1d4062800e8217 0x132c0718076801f))))))) (q (q (q (q (q (q (w 0x141c293827d045a 0x341b384eb1062 0x3c31480210256 0x1904076810b042a) (w 0x3e03a865f0cd6 0xb1c085820d02fd 0x834146400f801e 0x67426c4075842a)) (q (w 0x31406c4077824e 0xe740a340e3801e 0x3c0628147060a 0x524368400f81c6) (w 0xf0442540e3826a 0x3c00d410b877e 0x4ae0078558821b 0x129c099c1670039))) (q (q (w 0x7209cc00f018a 0x26409d409b8136 0x71c11c80bf012a 0x341b38555000a) (w 0x3c04d856100fe 0x1f5c09c812b021a 0x59c0e9407f801e 0x3c062807f01ca)) (q (w 0x26e035815080ff 0x187a05fc2190019 0x67209cc35f03aa 0x1fa40ec851f00c2) (w 0x49431381390277 0x49432982ff01d6 0x4ac08686450c4e 0x8a403b40eb80fe)))) (q (q (q (w 0x7640d980610322 0x4e606b8211000a 0x4e4006809b0ad9 0x1fc095810d01d6) (w 0x1fe00787d7001e 0x3ae0c9845d0a9d 0x1fe00780c500fe 0x130c0f94139817a)) (q (w 0xf841c88121074a 0x1843f782af02ea 0x6c41af82111066 0x15b20a4c72d01ae) (w 0x13a20a8c139001e 0x13ac383841b0aba 0x136428f885b04c6 0x194c002819d0366))) (q (q (w 0x54403582110136 0x1fc0078149001a 0x1f5c086812b0272 0x31400780eb001e) (w 0x1fc007809e80ff 0x26e0ed801c80ff 0x46c31381250051 0xbfc00985b90002)) (q (w 0x192c3db83f10c8a 0xa603f86530bee 0xffc0418399020d 0xa2401480eb858e) (w 0x6c1b6845b00fe 0xbc00140298a5e 0xfc40b4845f0c8a 0x16e404b8021076a))))) (q (q (q (q (w 0x17dc04a81b108ce 0xd9c17f80c8812f 0xa1432986490193 0x3432780bd0c8a) (w 0x1fc0148657012e 0x2423385b8820f 0x13a401d8567062a 0xf9c324806b06ce)) (q (w 0x41c31381250ca6 0x195c3278097001a 0x2604a802900fe 0xee03f80550e1d) (w 0x1fac030806b017d 0x14d204bc3330b6e 0xd5428886ad0a02 0xb1c035868f050a))) (q (q (w 0x1b1c2ac86d10c7e 0xb4c27540bf8576 0x1dcc26f851b024e 0x41e1b381bb0a2a) (w 0x18e40c2821110d9 0x1c3c1b38107058e 0x5d418a800d017e 0x25c1ce8467071a)) (q (w 0x26411682290076 0x31404a800908ba 0x142004c02900fe 0xdbc1b987ad0ebe) (w 0x49c43684db09ba 0xce2028c2ff07ce 0xd1c26c40978612 0x6f444040bf8e92)))) (q (q (q (w 0x1bac1128190820f 0x1260248218821b 0x174208dc2c50385 0xe441d340b7816e) (w 0x49e3f488c906be 0x16c408bc11b022d 0x184031833d1042 0x49c29384a10196)) (q (w 0x46e0d886d10d5a 0x43432481270ca5 0x84428d804900c2 0x18414c404981ae) (w 0x46c02484970196 0x12617481b101ae 0x38c13f82ff03f1 0x5943b8832b0d5a))) (q (q (w 0x1b1c368863f050a 0xba401d807f0d7a 0x125c28d849d0a02 0x1b0a08dc0090196) (w 0x1c3c1b382d90fd2 0x125c24f851b0236 0x3400380cb0936 0x2403f82e90092)) (q (w 0x1261f880290076 0x1af41c8839d016d 0x1c9c1aa40b78c12 0x1ab208dc72b062a) (w 0x126c24f811b016e 0xb2c006806b0652 0x2de32b863f0d1e 0xcf441081170b41)))))) (q (q (q (q (q (w 0x1914086806100c6 0x6c406b82cb0422 0x1434003810c822f 0x1e014862d0c8a) (w 0x1a086c6df09d5 0x2dc08b800d108a 0xec004807f0092 0xd0400640078052)) (q (w 0x15b401081b30422 0x1c1da8559000a 0xa403f80090076 0x32c04a814e800f) (w 0xee05983288013 0x196c00680890191 0x25404c85bb01ba 0x9f40cc40498c82))) (q (q (w 0x184010835d0756 0x146c25086e30196 0x1240d881270a4e 0x1fc32d86670052) (w 0x141a04ac0070cd6 0x3204cc36702c2 0x3b40248099012a 0x17e4014865b0cce)) (q (w 0x1fc331866b0c82 0xa6a024c0070cbe 0x9b416388b103ae 0x97c0e084b8812b) (w 0x26616388a9012a 0x27c03f80290092 0x1fc3874007800e 0x1c62014c00701ca)))) (q (q (q (w 0xd9c2a4854b0022 0x14441d688bc8023 0x22432d866305b2 0xf9c0088257018e) (w 0x196c06c866701da 0x31403f86630bf2 0x34014866b0cbe 0x22a2008c007014a)) (q (w 0x36404f809504be 0x1fc06280e10022 0x1912003c029000e 0x1c54004401183c6) (w 0x5d41a182348013 0x22014c72d0fde 0x26163810d06ce 0x9c2024c2ed0d1d))) (q (q (w 0xcc486407f84ee 0x7cc0e78108812b 0x54091802d03ea 0x2ce051800c802b) (w 0x128426580150195 0x63c02487da802b 0x12634586870d1e 0xd601a81290915)) (q (w 0x2324142810b03f1 0x2de1b2836105fe 0x31609384090041 0x2de09380b70019) (w 0x31e19782fb03e1 0x13e28a84cb009d 0x1f0a041c11d0105 0x16840c780670336))))) (q (q (q (q (w 0x21614280848193 0x84c03380c70f85 0x2140e885a90d8e 0x1b8c37f8049020a) (w 0x146c28f84cb0ee6 0x3446883a90a4e 0x31e097801c8093 0x72065c18b0ad1)) (q (w 0x62c0b5401d916e 0x376052800c81b3 0xe2c030839107f1 0x41612780a9019a) (w 0x26600383750131 0xe8c06e81010259 0x1e5c3b9875f0fd2 0xf9c22b855d0aca))) (q (q (w 0x91c1ce85b28203 0x3742f08051074e 0x15cc080835f06ce 0x17b41ba80990bbe) (w 0x17942e985d907e2 0x176c2f485f10bc6 0x1460f5800701b6 0x58a04cc28901d5)) (q (w 0xc743a040eb8242 0xedc0c680970e9e 0x194c32283e70026 0x14bc10886490c9e) (w 0x1edc04c805108b6 0x49405f86408133 0x48c32b83e703d6 0x4060cf8050817f)))) (q (q (q (w 0xa4c07a80fb0169 0x18342ce40fb852e 0x197c333865b031a 0xc742bd41098cc6) (w 0xf9c0ad80970b36 0x98a008c64f0022 0x137c265875301d6 0x13a44368567044a)) (q (w 0x8443cd800d06ce 0xd5c2e440eb87ce 0x124161816d0a4e 0x1440f580990f36) (w 0x3ac080868705fe 0x40408482110022 0x1874126401180a2 0x3ae34885a511a2))) (q (q (w 0x4601280110e1d 0x3b404483670209 0x37405280d50cbe 0x3d421780b4820b) (w 0x20ec04e40b581aa 0xa14075806f019a 0x1a9435486810dda 0x3740828211016a)) (q (w 0x26400880d5014a 0x122008c0510202 0x1a3c17f860d0f36 0x26408086d10d5a) (w 0x4432b81eb00a2 0x4433586ad01f6 0xd9c042401180a2 0xf9c09180c50cba)))))))) (q (q (q (q (q (q (w 0x197c33380ed0cb6 0x12632085f90cc6 0x2fc39e822b0461 0x135438481a10246) (w 0x49c161409d8e92 0x1d7c04e868705fe 0x40404c874909ba 0x12410880250022)) (q (w 0x2d600881010132 0x2d4352809d0d51 0x40404c80490422 0xc27b40498022) (w 0x14e41668503072e 0x120c3d380190062 0x196c04483e70246 0x198c32f866701da))) (q (q (w 0x8943a940038bf2 0x137c265864504ba 0x13a43728567050a 0xd9c10883e70246) (w 0xc60cb83b88033 0xc01880190049 0x4402480a501ba 0x661f880990202)) (q (w 0xb341b1836b01e5 0x1394372806d0056 0x1a0437682850a6e 0x1a8435286a90ffa) (w 0xc10880190bfe 0x7ac02480a501ba 0xe008810107e2 0x149c2a980b70fd1)))) (q (q (q (w 0x195c1f885a30a0a 0x1b440d086c70d1e 0x19ac35680fb0cd6 0x14408080110006) (w 0x22404940038132 0x3dc421857a8023 0x663248641076e 0x9b2015c1df02ad)) (q (w 0x3c2ec80318152 0xf2024c00308b6 0x341c580610722 0x1f8406988d10e9e) (w 0x1d04054831d00fa 0x16e400082630352 0x194c32285d90026 0x192432b8641024a))) (q (q (w 0x116c00783f10c96 0x60f580030092 0x4e001800f06e9 0x4009845b0031) (w 0x4e03380ee8003 0x4007804d011d 0x14c19340198006 0x26c063811f039a)) (q (w 0x40018215003a 0xd6c02981dc803b 0x191c37f84550882 0x194c3a4801909b2) (w 0x740f58641024a 0x660018001042a 0x77420c81b3027d 0x20dc22084cb021e))))) (q (q (q (q (w 0x1fa4386852700ea 0x199c06c865b01da 0x3432f8367042a 0x3c047801d009a) (w 0x7201ec0030002 0x126001800101b2 0x1841a9827d0565 0x1441fe80d080a3)) (q (w 0x196c3f4851b0ee6 0xd9c01e813d0092 0x3410a86670cbe 0x3c047801d009a) (w 0xf600081eb0006 0x8c4112822b0441 0xcdc06f40498342 0x4d42698455059e))) (q (q (w 0x1d7c26a855d0752 0x772028c4c90e0e 0x1d4c0d9822510be 0x1ad435487a900a2) (w 0xa7c20c81210092 0x85403a8837021e 0x23c00e804d001a 0x640018001001e)) (q (w 0xa8a00cc03d0422 0x12403a88370242 0x410a86d10cae 0xf6335801d0006) (w 0x106438481210055 0x20dc286810f00b2 0x68401e80d900ea 0x182435e86d10d5a)))) (q (q (q (w 0xf3400c86570cd6 0xc000801d042a 0x514065401983d6 0xae10a81530742) (w 0x87c01ec143023d 0x1bc024c091011a 0x6406a800f011e 0xc000801d0056)) (q (w 0x1bc048404d83d6 0x3c047804d0676 0x854015801901aa 0x7ac0018001003a) (w 0x3c0cb80e6801f 0xc00c80a500fe 0xe32880018002 0x3e1ce805d0181))) (q (q (w 0x14001804b03b1 0x12c38b40198002 0x400280070bb2 0x91c4218046803b) (w 0x25c057858b10da 0x8440c2814d0042 0x1f5c34a845d0ab6 0x41da809f0ab2)) (q (w 0x860038003003a 0x1843b788130221 0x137403b83dd0ebe 0x65c2e584d3048e) (w 0x6cc00e845d0d2a 0x84400c800d000a 0x2bc0018001013e 0x11742ad814d0032)))))) (q (q (q (q (q (w 0x1c01085590fae 0xdd2000c01d0002 0x2f40b94003800e 0x405e85d68033) (w 0x660008019000e 0x6fa00ec00102e5 0x21a407340218002 0x12e1638082808f)) (q (w 0x175c2f1808f00a9 0xe0018001000e 0xe00180070ab5 0x1e02a80810231) (w 0x284327807b0231 0x1edc22d81af0aa2 0x84003800d0032 0xa003c78f0006))) (q (q (w 0x1c1b6401d803a 0x8600c8550800f 0x6bc1c3860d0085 0x1c001802108b6) (w 0xdb43c7852f0146 0x8602a801c800f 0x8400e81870265 0x406b401d800e)) (q (w 0x10e00380550043 0xb4c31b877f0109 0x431385f50c5a 0x10c00680070032) (w 0x2040ec404380aa 0x10c00380030042 0x13610a81368043 0x1460038043013e)))) (q (q (q (w 0x8cc09082270409 0x15b438484df0742 0xb74227852707ca 0xb4c3bf863f0fd2) (w 0x1c00086270c5a 0x68401080430032 0x2a00cc01d00a2 0x34003804d0392)) (q (w 0x9402180210032 0x1f5a00ec70f0033 0x1c00e804d0032 0x35443480f0800f) (w 0x6600080070762 0xc06a808b008d 0x600080070762 0x600080190005))) (q (q (w 0x2e400040038446 0x119c1fd88b4800f 0x94c4178065073a 0x200cc001014e) (w 0x72c000401d82be 0x10e05680008043 0x2023c0a70001 0x94c00040518156)) (q (w 0x1563d5800080a7 0x202cc2950001 0x1e4000405d8af2 0x1be0a0800080cb) (w 0x203ac89f0001 0xfc00040778ade 0x1e61818000807f 0x2040c17d0001))))) (q (q (w 0xc074401f803e 0x2160bc80008107 0x2c2000c2b70001 0xc00a408b8006) (w 0x1e00380848007 0x143200ac0830499 0x132c15a808b005e 0x44335402f80d6)) (w 0x1e02180068023 0x83911e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,100616723734642),(1,1072090532207275337998464704534),(2,1917106),(3,46),(4,581894384839842749094849404950),(5,15704932439),(6,1753174),(7,846764701413228697),(8,846820508001962237848195694647),(9,1042382087327481035551121268761),(10,36574212292842992492085273),(12,13825826973),(13,1917043),(14,15772000427),(15,11946680477),(16,1466482),(17,8671010163818981802098),(18,112),(20,127008023109746),(21,8671010146222164820015),(23,8782793444687689912200258174320671),(24,15772278943),(26,2877845214379768889350),(28,8597106069191733158024),(29,86446867004453584793501727),(30,101716906573991),(31,1499250),(32,126454441230369),(33,155),(34,7969822190145161584776),(35,1286299),(36,65288709626221914680901768),(37,1925327),(38,15772475506),(39,103669853607938883508887577),(40,1302683),(41,1548445),(42,12349530265),(43,4746383458970722347661785047441430),(44,100616455241842),(45,86748064946293707244830742),(46,1392797),(47,581901641457230741620535795826),(50,15168086130),(52,129208120172658),(55,15772082290),(57,1035946125620879474),(58,12617965722),(59,14765605023),(60,15772434605),(62,15503909023),(63,1058472920589451378),(64,100615649935474),(65,13825720384),(66,234),(67,106696226521751309313826838),(68,1035945575864393792),(71,1058472916629209118),(74,8486430115488344629279),(81,1761395),(82,1761313),(89,942166),(93,10604183585),(94,1695927),(97,10604118049),(100,562208948047744981385957424722851297607735),(107,118209714733110),(109,100066161795102),(110,704545),(112,10604380193),(113,12987435622747251335200),(115,10470228001),(118,113256207884352),(119,1042382087327481035551121268758),(121,30226244885683268952866822),(124,124259243802738),(126,1769969634775760968),(127,10604445729),(131,824258247879999602),(137,8486322012607902048303),(138,819738702582046743),(152,4021867640762111950892),(157,314456632491787706380785083905768782487584),(158,12215058489),(163,10604478497),(165,279794095952431733781381193750),(170,5829855727767865909295),(174,247617025176164644919093821456),(183,91277921235013572783104045),(184,8486430098996811202592),(185,12215115830),(189,127008022347799),(192,569514683359232170312969084960),(193,10200817688),(205,1022573837773095336522956595222),(209,113260301500449),(213,711652310518538270),(214,1396198901304148006),(216,14430134386),(220,1035941171509780551),(228,12282388594),(242,1916979),(244,113254932553775),(246,113260301647919),(266,129208120270962),(267,963870386419859479),(268,118207835979890),(269,111229661834623443360555056),(279,711652308370792478),(281,11806425149670160719904),(296,257522661221303457866307723295),(310,15772278938),(316,129208120107122),(328,1277980),(336,124259244089458),(345,1040455772025569327),(357,129207046365298),(367,1917111),(398,10671562897),(419,1042382087290659613793833115686),(447,968390482211307670),(451,279803768576604373966018437152),(463,927841589400092719),(464,1058473471284396146),(472,12214255649),(474,15705358563),(527,13577312604388730609711),(531,113260301778991),(552,240186664156269352916145717279),(570,36573843362457421347078166),(574,111225344855148633803726895),(580,3547439),(585,279803768724178326555694850080),(605,26599578134329822517215302),(607,10201276503),(623,3547457),(628,113643491624268673533354039),(629,12987052816778589241376),(646,113261912113209),(660,299615645461891771489036132384),(667,31435871654542306642878486),(697,927828391167139870),(702,11806735945873540644896),(774,1302681),(831,12987435652984156684320),(882,36573843430029008950460454),(886,126451421356128),(887,126454038577241),(888,69518842983037269615321177),(895,3449209),(899,3383607),(900,3383599),(902,36574286124865180886564896),(903,1884256),(917,129207381934287),(926,11142297321521979711530),(932,11806425149669892284448),(934,1310879),(943,3514721),(947,14765670557),(953,3383639),(971,3383631),(972,819738700904136727),(982,3481969),(998,14429708442),(1000,12282224794),(1012,12987016787981637378080),(1022,1035927976296177703),(1050,1654941),(1056,10738720925),(1080,34155991687204313848217632),(1083,827042477460455760500823244872),(1095,113260301385775),(1120,12013789338),(1126,111225640025577860217970735),(1128,14362542169),(1161,98967590600800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2565088 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x3a045c0330a19 0x15cc275400f80a6 0x1d2426e875f0bc6 0x17842ed80db0be2) (w 0x12c00385ed0146 0x3b427540538036 0x3bc1b38680811b 0x98c00684d900d6)) (q (w 0x7a4347850d0146 0x1c0298033111e 0x14c025801a80a7 0x14c1cf800680a7) (w 0x1a029c01b0096 0x6402e40338066 0xe4c18380f28033 0x17607184eb072a))) (q (q (w 0x8cc120804300e9 0xb402e852709be 0x17ec32d868f004e 0xa4400380330d06) (w 0x2cc00381ed0032 0x9e003842700a6 0xe1c1048055045d 0x177c2f185f106ce)) (q (w 0x28c2f085db0bda 0x9e0038053004e 0xefc1e0841f0d69 0x14c05e8026805b) (w 0x3fc023800e804f 0x3e01380d5028e 0x230400f860d0205 0x1c3200fc00f019e)))) (q (q (q (w 0xc743cc813d0336 0x13ac1b3851b003e 0x197c31480ed0cd6 0x1bfc064401f801e) (w 0x135426c868f0c5a 0x12fc09e857d070e 0x4c2d240278342 0x9c26c86ad0c62)) (q (w 0x7c0d084bf0afa 0x1c007860d004a 0x4c3e6800c8027 0x9b400d4013801e) (w 0x4e00780510026 0x14400987d1001d 0x1d340074013801e 0xe1a007c01301aa))) (q (q (w 0x5c4387818102aa 0x3fc09e800700d2 0xe7a009c00f004a 0x9f41a98515005e) (w 0x23c01182b30242 0x340078007042a 0x6041c384268037 0x3fc09e81710226)) (q (w 0x3410b88d10036 0x4e07f80070026 0xe1a00dc00f0099 0xfa00fc5e30356) (w 0x42009c013001e 0x462ce8663009e 0x1a2c011c1e50295 0xcc2d0862d00c6))))) (q (q (q (q (w 0x20c07f8013000e 0x1c00f8024804f 0x175c10785df01fe 0xb7c01385950106) (w 0x6cc0d640138026 0x7e02880f90432 0x196c012813b02e1 0x197c3358377014a)) (q (w 0x18a4007813d0b3a 0x35442080e6804f 0x197c043808c805f 0x19ac008802f0cd6) (w 0x9c0068799027a 0x18a40038013001e 0x14403d80808023 0x44013c013001e))) (q (q (w 0xce07a81828023 0x1bc4098816f0c7d 0x21c43778331054e 0x19fc17f83870436) (w 0x1eb426a87090342 0x1d2426e875f09b6 0x1ab437683468087 0x1c31887fd0d4a)) (q (w 0x10c0c0404d801e 0x13641f8807d009a 0x1c01280a50e92 0x13e09e80110026) (w 0x16b40dc80150da1 0x3c0c080430c76 0x44c01980070226 0xfc400880070036)))) (q (q (q (w 0x56027800d027a 0x13c443b82bb00ed 0xb5419882a701fa 0x11f43f488710722) (w 0x6841a582ff0926 0x13743af84d50f2e 0x1d2426d87ad005a 0x5ec011402d814a)) (q (w 0x3c2d286310067 0x18b2021c007014a 0x10c01685a10066 0x1c0088013079a) (w 0x94052813d002a 0x48c0164033801e 0x1340c08173003e 0x13643838033076a))) (q (q (w 0x294012874909aa 0x1c0088013001e 0x8a00fc13d002a 0x1694318802380ce) (w 0x1684011862c805b 0x1732011c02d070e 0x1b4435a801900ae 0x18ec35485ad022a)) (q (w 0x3401788d10046 0x1c00a813d003e 0x4601380110026 0x4e008800f0595) (w 0x197c1b4805b0075 0x342ed859d0c52 0x3c008803f042e 0xc541c8872a802b)))))) (q (q (q (q (q (w 0x1dcc3af8351074a 0x6600684d509ba 0x1d242f680090da1 0x85c00681130032) (w 0x3c13c400991a2 0x5409e80088033 0x64007803f000e 0x42004c0130022)) (q (w 0x115a009c00f0052 0xc1f383770ace 0x197c331866b00c6 0x1c2ed859d0c52) (w 0xe007803f027a 0x1c1c1bf806103e1 0x13540d980d70362 0x1c0018749000a))) (q (q (w 0xa84007803f027a 0x240128013076a 0x840054003801e 0xc004800d001e) (w 0xc4008400381fe 0x1142001c0850006 0x109c0034005812a 0x68404580048013)) (q (w 0x3400381ed0106 0x17c41b38528800b 0x36c2f185e90bda 0x3c039400b8bb6) (w 0x1400440118006 0x44006839f0016 0x1bc02580070036 0x644474005801e)))) (q (q (q (w 0x22425d4009800e 0xc5415d81a301da 0xe743b3883504da 0x197c1b380a5008e) (w 0x140a380bb01ba 0xe402f40098012 0x2e00780030742 0x2c0a180450091)) (q (w 0xac03c80651226 0xc003821500fe 0x51c07080a501aa 0x572005c00f000a) (w 0x1eb4466842305a2 0x94414184c706c6 0x1bb429b81f308ea 0x1a8400580410ffa))) (q (q (w 0x2407282110342 0xec4070803700d6 0x1406180bb01ba 0x5c01a4009800e) (w 0x1b414284890e7a 0x13a423a86e50ace 0x6841b3812307ce 0x23c2f185e901b6)) (q (w 0x30c00485d30bb6 0xdc00780070176 0x1406e83b101c2 0x260388002800f) (w 0x16410081070079 0x724000801d0012 0x51c0038003001e 0xa000c085000a))))) (w 0x10c1a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h7 h59 h61 h73 h95 h109 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u71 := (R u7 Z300 7)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2565088 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1390 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),Z4002⟩,⟨Z557,Z1752,Z3328,(R Z4105 u112 112)⟩,⟨(R (R Z826 u96 96) u112 112),Z2020,Z3684,(R (R Z826 u96 96) u112 112)⟩,⟨(R u82 Z1109 82),(R u109 Z2307 109),Z3906,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1446 u96 96) u124 124),(R (R Z2883 u55 55) u64 64),(R Z4030 u120 120)⟩,⟨(R u109 Z648 109),(R u34 Z1800 34),Z3467,(R Z4133 u112 112)⟩,⟨Z917,(R u109 Z2102 109),Z3761,Z917⟩,⟨Z1191,Z2453,Z3928,Z1191⟩⟩,⟨⟨(R Z404 u71 71),Z1500,Z2965,(R Z4050 u96 96)⟩,⟨Z720,(R u109 Z1880 109),Z3561,Z4153⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3813,(R u82 Z997 82)⟩,⟨Z1268,(R u34 (R u18 Z2560 18) 34),Z3950,Z1268⟩⟩,⟨⟨Z512,(R (R Z1630 u31 31) u64 64),(R u128 (R u126 Z3214 126) 128),(R Z4072 u96 96)⟩,⟨Z785,(R u98 Z1942 98),Z3620,Z785⟩,⟨Z1064,Z2224,Z3861,Z1064⟩,⟨(R u82 Z1323 82),(R (R Z2645 u119 119) u123 123),Z3970,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1394,Z2756,(R Z4013 u124 124)⟩,⟨Z604,Z1766,Z3339,Z4109⟩,⟨(R u18 (R u1 Z838 1) 18),Z2031,Z3704,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1126,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3912,Z1126⟩⟩,⟨⟨(R u7 Z315 7),(R u61 Z1457 61),(R u61 Z2918 61),(R Z4035 u96 96)⟩,⟨(R u109 (R u73 Z657 73) 109),(R u34 Z1815 34),Z3493,(R (R Z4137 u112 112) u120 120)⟩,⟨Z940,Z2117,Z3765,Z940⟩,⟨Z1202,(R (R Z2460 u47 47) u64 64),Z3934,Z1202⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1512,(R u126 Z2997 126),(R Z4056 u112 112)⟩,⟨(R u7 Z735 7),(R (R Z1901 u69 69) u97 97),Z3578,(R Z4158 u120 120)⟩,⟨(R u82 Z1007 82),Z2166,Z3826,(R u82 Z1007 82)⟩,⟨(R u73 Z1277 73),(R u98 (R u82 Z2586 82) 98),Z3955,(R u73 Z1277 73)⟩⟩,⟨⟨Z529,(R u34 (R u1 Z1668 1) 34),(R u128 (R u126 Z3218 126) 128),(R Z4076 u96 96)⟩,⟨Z790,Z1958,Z3637,Z790⟩,⟨(R (R Z1075 u69 69) u81 81),Z2230,Z3866,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1334 82),Z2664,Z3975,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨Z185,Z1401,(R u126 Z2788 126),Z4020⟩,⟨Z616,Z1778,Z3439,(R Z4115 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2058 u112 112) u120 120),Z3721,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2329,(R Z3916 u124 124),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z319 7),Z1478,(R u61 Z2931 61),(R Z4041 u112 112)⟩,⟨Z677,(R u98 Z1836 98),Z3500,Z4143⟩,⟨Z952,(R u34 Z2128 34),Z3774,Z952⟩,⟨(R (R Z1234 u96 96) u120 120),Z2513,(R Z3938 u124 124),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u126 Z1535 126),(R (R Z3092 u59 59) u64 64),Z4060⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z1917 34),Z3602,(R (R Z4163 u120 120) u124 124)⟩,⟨(R u82 Z1011 82),(R (R Z2193 u47 47) u59 59),Z3831,(R u82 Z1011 82)⟩,⟨(R u18 Z1293 18),(R (R Z2615 u55 55) u59 59),(R Z3959 u124 124),(R u18 Z1293 18)⟩⟩,⟨⟨(R u73 Z541 73),(R u98 Z1735 98),(R u126 (R Z3228 u125 125) 126),(R Z4085 u112 112)⟩,⟨Z794,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3644,Z794⟩,⟨(R u18 Z1087 18),Z2236,Z3881,(R u18 Z1087 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2700,(R Z3979 u124 124),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z1413,Z2872,Z4026⟩,⟨Z621,(R (R Z1795 u67 67) u97 97),Z3462,Z4119⟩,⟨(R u82 Z910 82),(R u109 Z2091 109),Z3756,(R u82 Z910 82)⟩,⟨Z1182,(R u126 (R u109 Z2361 109) 126),Z3923,Z1182⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z1495 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4045⟩,⟨Z695,Z1850,Z3539,Z4147⟩,⟨Z970,(R u34 Z2137 34),Z3791,Z970⟩,⟨(R Z1260 u9 9),(R (R Z2539 u81 81) u97 97),Z3945,(R Z1260 u9 9)⟩⟩,⟨⟨Z472,(R Z1547 u96 96),(R u63 (R u61 Z3135 61) 63),(R Z4065 u96 96)⟩,⟨Z780,(R u98 Z1932 98),Z3616,Z780⟩,⟨Z1048,(R (R Z2219 u111 111) u123 123),Z3849,Z1048⟩,⟨(R u18 Z1303 18),Z2624,Z3965,(R u18 Z1303 18)⟩⟩,⟨⟨Z548,(R u98 Z1740 98),Z3321,(R Z4095 u120 120)⟩,⟨Z804,Z2013,Z3670,Z804⟩,⟨(R u18 Z1095 18),Z2253,Z3900,(R u18 Z1095 18)⟩,⟨Z1375,Z2732,(R Z3987 u96 96),Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z1391 u123 123),(R (R Z2750 u119 119) u125 125),Z4005⟩,⟨Z571,Z1754,Z3333,Z4106⟩,⟨(R (R Z829 u96 96) u112 112),Z2021,Z3686,(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1113 82),(R u109 Z2309 109),Z3907,(R u82 Z1113 82)⟩⟩,⟨⟨(R u7 Z309 7),Z1447,(R (R Z2884 u55 55) u64 64),Z4031⟩,⟨(R u73 Z650 73),(R u34 Z1810 34),Z3488,(R Z4134 u112 112)⟩,⟨Z935,(R u109 (R u73 Z2103 73) 109),Z3762,Z935⟩,⟨Z1192,(R (R Z2456 u47 47) u64 64),Z3929,Z1192⟩⟩,⟨⟨Z405,Z1501,Z2968,Z4051⟩,⟨Z722,Z1881,Z3572,(R Z4154 u120 120)⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3816,(R u82 Z998 82)⟩,⟨(R u73 Z1271 73),(R u34 (R u18 Z2561 18) 34),(R Z3952 u112 112),(R u73 Z1271 73)⟩⟩,⟨⟨Z518,(R (R Z1631 u31 31) u64 64),(R u128 (R u126 Z3215 126) 128),(R Z4073 u96 96)⟩,⟨Z786,(R u98 Z1943 98),Z3632,Z786⟩,⟨(R (R Z1070 u69 69) u81 81),Z2226,Z3862,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1325 82),(R (R Z2646 u119 119) u123 123),(R Z3972 u112 112),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1395,Z2757,Z4017⟩,⟨Z610,Z1768,Z3384,(R Z4110 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2033,Z3706,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1129,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3913,Z1129⟩⟩,⟨⟨(R u7 Z316 7),(R u61 Z1465 61),(R u61 Z2919 61),Z4036⟩,⟨(R u109 Z660 109),(R u98 Z1826 98),Z3495,(R Z4138 u112 112)⟩,⟨Z941,(R u34 Z2119 34),Z3769,Z941⟩,⟨Z1211,Z2488,Z3935,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1514,(R u126 Z2998 126),Z4057⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1910 34),Z3579,Z4159⟩,⟨(R u82 Z1008 82),Z2170,Z3828,(R u82 Z1008 82)⟩,⟨(R u73 Z1280 73),(R u98 (R u82 Z2587 82) 98),Z3956,(R u73 Z1280 73)⟩⟩,⟨⟨Z531,(R u34 (R u1 Z1669 1) 34),(R u128 (R u126 Z3219 126) 128),(R (R Z4077 u96 96) u124 124)⟩,⟨Z791,(R (R Z1979 u47 47) u55 55),Z3639,Z791⟩,⟨Z1076,Z2231,Z3868,Z1076⟩,⟨Z1341,Z2665,Z3976,Z1341⟩⟩⟩,⟨⟨⟨Z186,Z1404,Z2789,Z4022⟩,⟨Z617,Z1780,Z3445,Z4116⟩,⟨(R u82 Z906 82),(R (R Z2063 u112 112) u120 120),Z3722,(R u82 Z906 82)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2342,Z3918,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z320 7),Z1479,Z2946,Z4042⟩,⟨Z681,(R u98 Z1837 98),Z3506,Z4144⟩,⟨Z961,(R u34 Z2131 34),Z3784,Z961⟩,⟨Z1235,Z2525,Z3940,Z1235⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u126 Z1536 126),(R (R Z3093 u59 59) u64 64),(R Z4061 u120 120)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u34 Z1918 34),Z3613,(R Z4165 u124 124)⟩,⟨(R u82 Z1012 82),(R (R Z2195 u47 47) u59 59),Z3832,(R u82 Z1012 82)⟩,⟨(R u18 Z1297 18),(R (R Z2616 u55 55) u59 59),Z3961,(R u18 Z1297 18)⟩⟩,⟨⟨(R u73 Z542 73),(R u98 Z1736 98),Z3317,Z4088⟩,⟨Z795,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3651,Z795⟩,⟨(R u18 Z1088 18),Z2240,Z3895,(R u18 Z1088 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u61 Z2705 61),Z3981,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z255,Z1423,Z2878,Z4027⟩,⟨(R (R Z643 u9 9) u45 45),(R (R Z1796 u67 67) u97 97),Z3463,(R Z4120 u120 120)⟩,⟨(R u82 Z912 82),Z2093,Z3758,(R u82 Z912 82)⟩,⟨Z1184,(R u126 (R u109 Z2363 109) 126),Z3924,Z1184⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1496 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R Z4046 u120 120)⟩,⟨Z703,Z1852,Z3543,Z4148⟩,⟨(R u18 Z971 18),(R u98 Z2145 98),Z3792,(R u18 Z971 18)⟩,⟨Z1262,Z2541,(R Z3946 u96 96),Z1262⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z1617,(R u63 (R u61 Z3137 61) 63),(R Z4067 u96 96)⟩,⟨Z781,(R u98 Z1936 98),Z3617,Z781⟩,⟨Z1051,(R (R Z2221 u111 111) u123 123),Z3854,Z1051⟩,⟨(R u18 Z1306 18),Z2636,(R Z3966 u96 96),(R u18 Z1306 18)⟩⟩,⟨⟨(R u73 Z550 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3324,Z4097⟩,⟨Z805,Z2014,Z3672,Z805⟩,⟨(R u82 Z1103 82),Z2258,Z3902,(R u82 Z1103 82)⟩,⟨Z1381,Z2736,Z3993,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1392 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),Z4007⟩,⟨Z588,Z1763,Z3335,Z4107⟩,⟨(R u18 (R u1 Z833 1) 18),Z2025,Z3688,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),(R u109 Z2311 109),(R Z3909 u112 112),(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 Z310 7),(R u61 Z1454 61),Z2912,(R Z4032 u124 124)⟩,⟨(R u109 (R u73 Z651 73) 109),(R u34 Z1811 34),Z3489,(R Z4135 u112 112)⟩,⟨Z936,(R u73 Z2106 73),Z3763,Z936⟩,⟨Z1197,(R (R Z2458 u47 47) u64 64),(R Z3931 u112 112),Z1197⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1502,Z2969,Z4053⟩,⟨Z724,(R u109 Z1886 109),Z3575,Z4155⟩,⟨(R u82 Z999 82),(R u98 Z2157 98),Z3817,(R u82 Z999 82)⟩,⟨(R u73 Z1273 73),(R u98 (R u82 Z2577 82) 98),Z3953,(R u73 Z1273 73)⟩⟩,⟨⟨Z519,(R u34 (R u1 Z1663 1) 34),(R u128 (R u126 Z3216 126) 128),(R Z4074 u96 96)⟩,⟨Z787,(R u98 Z1944 98),Z3633,Z787⟩,⟨(R (R Z1072 u69 69) u81 81),Z2228,Z3863,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1328 82),Z2647,Z3973,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1399,(R Z2778 u62 62),Z4018⟩,⟨Z613,Z1770,Z3420,Z4111⟩,⟨(R u18 Z891 18),Z2041,Z3716,(R u18 Z891 18)⟩,⟨(R u7 Z1135 7),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z3914 u120 120),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z317 7),(R u61 Z1466 61),Z2922,Z4038⟩,⟨(R u109 (R u73 Z663 73) 109),(R u98 Z1827 98),Z3496,(R (R Z4139 u112 112) u124 124)⟩,⟨Z948,(R u34 Z2122 34),Z3771,Z948⟩,⟨Z1214,Z2499,(R Z3936 u120 120),Z1214⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1525 u62 62),(R Z3015 u124 124),Z4058⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1911 34),Z3593,(R Z4160 u124 124)⟩,⟨(R u82 Z1009 82),Z2179,Z3829,(R u82 Z1009 82)⟩,⟨Z1288,Z2594,(R Z3957 u120 120),Z1288⟩⟩,⟨⟨Z532,(R u34 Z1723 34),(R u126 Z3222 126),Z4079⟩,⟨Z792,Z1985,Z3641,Z792⟩,⟨(R u18 Z1081 18),Z2233,Z3869,(R u18 Z1081 18)⟩,⟨Z1349,Z2671,(R Z3977 u120 120),Z1349⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z1407,(R u126 Z2799 126),Z4023⟩,⟨Z618,Z1789,Z3452,Z4117⟩,⟨(R u82 Z907 82),Z2064,Z3724,(R u82 Z907 82)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2344,Z3919,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u7 Z322 7),Z1481,Z2948,Z4043⟩,⟨Z692,(R u98 Z1839 98),Z3525,(R Z4145 u120 120)⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z2132 34),Z3787,(R (R Z964 u67 67) u81 81)⟩,⟨Z1236,(R (R Z2537 u81 81) u97 97),Z3943,Z1236⟩⟩,⟨⟨(R u73 Z455 73),(R u126 Z1545 126),(R (R Z3094 u59 59) u64 64),Z4062⟩,⟨Z777,(R u34 Z1922 34),Z3614,Z777⟩,⟨Z1023,(R (R Z2196 u47 47) u59 59),Z3847,Z1023⟩,⟨(R u18 Z1299 18),(R (R Z2619 u55 55) u59 59),Z3963,(R u18 Z1299 18)⟩⟩,⟨⟨Z544,(R u98 Z1737 98),Z3318,Z4091⟩,⟨Z796,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3661,Z796⟩,⟨(R u18 Z1089 18),Z2241,Z3896,(R u18 Z1089 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u61 Z2708 61),Z3983,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z256,Z1428,(R (R Z2880 u55 55) u64 64),Z4028⟩,⟨(R u73 Z645 73),(R (R Z1798 u67 67) u97 97),Z3464,Z4121⟩,⟨(R u82 Z914 82),(R u109 Z2096 109),Z3759,(R u82 Z914 82)⟩,⟨Z1187,(R u126 (R u109 Z2365 109) 126),(R Z3925 u96 96),Z1187⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1497 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z4047⟩,⟨Z711,Z1856,Z3559,(R Z4149 u124 124)⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3794,(R u18 Z981 18)⟩,⟨Z1265,(R u34 (R u18 Z2551 18) 34),Z3947,Z1265⟩⟩,⟨⟨(R u73 Z486 73),(R (R Z1628 u31 31) u64 64),(R u63 (R u61 Z3139 61) 63),(R Z4068 u96 96)⟩,⟨Z783,(R u98 Z1937 98),Z3618,Z783⟩,⟨Z1053,(R (R Z2222 u111 111) u123 123),Z3858,Z1053⟩,⟨(R u82 Z1316 82),(R (R Z2641 u119 119) u123 123),Z3967,(R u82 Z1316 82)⟩⟩,⟨⟨(R u73 Z551 73),Z1746,Z3325,(R Z4099 u124 124)⟩,⟨Z808,Z2016,Z3680,Z808⟩,⟨(R u82 Z1107 82),(R (R Z2270 u112 112) u124 124),(R Z3903 u96 96),(R u82 Z1107 82)⟩,⟨(R Z1388 u95 95),Z2745,Z3995,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1393 u95 95) u123 123),Z2753,(R Z4009 u120 120)⟩,⟨Z590,Z1764,Z3337,Z4108⟩,⟨(R u18 (R u1 Z836 1) 18),Z2028,Z3691,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1121 82),(R u109 Z2320 109),Z3911,(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z314 7),(R u61 Z1456 61),(R u61 Z2917 61),Z4034⟩,⟨(R u109 Z654 109),(R u34 Z1813 34),Z3491,(R Z4136 u112 112)⟩,⟨Z938,(R u109 (R u73 Z2109 73) 109),Z3764,Z938⟩,⟨Z1200,(R (R Z2459 u47 47) u64 64),Z3933,Z1200⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1503,(R Z2990 u62 62),Z4054⟩,⟨(R u7 Z729 7),(R u109 Z1892 109),Z3577,(R Z4156 u124 124)⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3823,(R u82 Z1000 82)⟩,⟨Z1274,(R u98 (R u82 Z2583 82) 98),Z3954,Z1274⟩⟩,⟨⟨Z522,(R u34 (R u1 Z1666 1) 34),(R u128 (R u126 Z3217 126) 128),(R (R Z4075 u96 96) u120 120)⟩,⟨Z789,(R u98 Z1948 98),Z3635,Z789⟩,⟨(R (R Z1074 u69 69) u81 81),Z2229,Z3864,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),Z2652,Z3974,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1400,(R u126 Z2787 126),(R Z4019 u96 96)⟩,⟨Z614,Z1777,Z3437,(R Z4112 u124 124)⟩,⟨(R u18 Z894 18),Z2044,Z3719,(R u18 Z894 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3915,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u7 Z318 7),(R Z1468 u31 31),(R u61 Z2929 61),Z4039⟩,⟨Z671,(R u98 Z1828 98),Z3498,Z4142⟩,⟨Z950,(R u34 Z2125 34),Z3773,Z950⟩,⟨(R (R Z1230 u96 96) u120 120),Z2511,Z3937,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u126 Z1533 126),Z3091,Z4059⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z1916 34),Z3594,(R Z4162 u120 120)⟩,⟨(R u82 Z1010 82),(R (R Z2191 u47 47) u59 59),Z3830,(R u82 Z1010 82)⟩,⟨(R u18 Z1290 18),Z2604,Z3958,(R u18 Z1290 18)⟩⟩,⟨⟨(R u73 Z539 73),(R u34 (R Z1729 u2 2) 34),(R u126 Z3223 126),Z4081⟩,⟨Z793,(R (R Z2005 u111 111) u119 119),Z3642,Z793⟩,⟨(R u18 Z1083 18),Z2235,Z3875,(R u18 Z1083 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2699 u120 120) u124 124),Z3978,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z1412,(R Z2802 u120 120),(R Z4025 u112 112)⟩,⟨Z620,(R (R Z1794 u67 67) u97 97),Z3460,Z4118⟩,⟨(R u82 Z909 82),(R (R Z2089 u9 9) u45 45),Z3745,(R u82 Z909 82)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2354 u45 45) u62 62),Z3922,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z353,Z1490,Z2958,Z4044⟩,⟨Z694,(R u98 Z1841 98),Z3536,(R Z4146 u120 120)⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2134 34),Z3789,(R (R Z966 u67 67) u81 81)⟩,⟨Z1248,(R (R Z2538 u81 81) u97 97),Z3944,Z1248⟩⟩,⟨⟨Z471,(R u126 Z1546 126),(R (R Z3096 u59 59) u64 64),(R Z4063 u124 124)⟩,⟨Z778,Z1929,Z3615,Z778⟩,⟨Z1025,(R (R Z2217 u111 111) u123 123),Z3848,Z1025⟩,⟨(R u18 Z1302 18),(R (R Z2620 u55 55) u59 59),Z3964,(R u18 Z1302 18)⟩⟩,⟨⟨Z545,(R u98 Z1739 98),Z3319,Z4093⟩,⟨Z797,Z2011,Z3665,Z797⟩,⟨(R u18 Z1094 18),Z2242,Z3897,(R u18 Z1094 18)⟩,⟨Z1369,(R u61 Z2709 61),Z3985,Z1369⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1442 u96 96) u124 124),(R (R Z2881 u55 55) u64 64),Z4029⟩,⟨Z647,Z1799,Z3465,(R Z4122 u124 124)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u109 (R u73 Z2097 73) 109),Z3760,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1190,Z2446,Z3926,Z1190⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1499 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R Z4048 u124 124)⟩,⟨Z714,(R Z1877 u45 45),Z3560,(R Z4150 u124 124)⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),Z3800,(R u18 Z985 18)⟩,⟨(R u73 Z1267 73),(R u34 (R u18 Z2557 18) 34),Z3949,(R u73 Z1267 73)⟩⟩,⟨⟨Z498,(R (R Z1629 u31 31) u64 64),(R (R u61 (R Z3149 u45 45) 61) u62 62),(R (R Z4070 u96 96) u112 112)⟩,⟨Z784,(R u98 Z1938 98),Z3619,Z784⟩,⟨Z1058,Z2223,Z3860,Z1058⟩,⟨(R u82 Z1319 82),(R (R Z2642 u119 119) u123 123),Z3969,(R u82 Z1319 82)⟩⟩,⟨⟨(R u73 Z554 73),Z1751,Z3327,Z4103⟩,⟨Z814,Z2019,Z3683,Z814⟩,⟨(R u82 Z1108 82),(R (R Z2275 u112 112) u124 124),Z3904,(R u82 Z1108 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),(R Z3999 u112 112),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
