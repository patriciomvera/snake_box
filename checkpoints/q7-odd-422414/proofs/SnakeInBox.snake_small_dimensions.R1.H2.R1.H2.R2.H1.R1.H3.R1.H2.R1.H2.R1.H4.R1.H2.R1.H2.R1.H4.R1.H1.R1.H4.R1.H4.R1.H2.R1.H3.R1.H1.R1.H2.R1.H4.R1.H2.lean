import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 97318524510351) (lf 121510733439179) (lf 3375485)) (node (lf 5570256915) (lf 828762948696850582) (lf 7315742795) (lf 15369224222)) (node (lf 121508719763613) (lf 125358554317000) (lf 3285391) (lf 15435874368)) (node (lf 56628540203047) (lf 114363102445710) (lf 3522881) (lf 56628540203047))) (node (node (lf 1269903) (lf 97318524493969) (lf 68725987057741) (lf 113259361976336)) (node (lf 100615985504407) (lf 101717107974297) (lf 876623) (lf 16241279011)) (node (lf 87971601793174) (lf 15638012103) (lf 3490073) (lf 15369617486)) (node (lf 7046897705) (lf 1728595) (lf 3342675) (lf 7046897705))) (node (node (lf 43432789811215) (lf 133603213615283) (lf 106993846205060452603936802) (lf 113259898847256)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 1666395641519816786) (lf 11677958190)) (node (lf 53328528777241) (lf 15772262603) (lf 3260709) (lf 15435874400)) (node (lf 129205167038635) (lf 6241820693) (lf 3342691) (lf 129205167038635))) (node (node (lf 1187857) (lf 12148170901) (lf 7047274535) (lf 119857237147676)) (node (lf 120407194837147) (lf 1441187618913452064) (lf 134706483601589) (lf 113262180548666)) (node (lf 352291) (lf 14832738507) (lf 3424567) (lf 133056342933606)) (node (lf 11879686315) (lf 14497136790) (lf 3359091) (lf 11879686315)))) (node (node (node (lf 1543626759) (lf 96768768688270) (lf 120960977617050) (lf 3506557)) (node (lf 10182981059645553156114) (lf 100617260679318) (lf 129758144512202) (lf 10604183582)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 3449251) (lf 1015872)) (node (lf 127005875314855) (lf 53331750412361) (lf 3227973) (lf 127005875314855))) (node (node (lf 1663131) (lf 11879653521) (lf 121510733389981) (lf 126453501706256)) (node (lf 100066162573463) (lf 33539064422427) (lf 647215) (lf 102266258800686)) (node (lf 1318945) (lf 14564270217) (lf 3391773) (lf 13825409102)) (node (lf 15637749927) (lf 12470512450370236071954) (lf 3490139) (lf 15637749927))) (node (node (lf 43433863667727) (lf 133053390684339) (lf 133056612303075) (lf 126454038577176)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 133605898215603) (lf 113261912113206)) (node (lf 35736342700049) (lf 15772377291) (lf 3309863) (lf 1015904)) (node (lf 15772016811) (lf 16443416787) (lf 3309929) (lf 15772016811))) (node (node (lf 7674566190327676371080) (lf 16443187381) (lf 127558852821190) (lf 128653330300956)) (node (lf 12550660251) (lf 614467) (lf 1693419988130267192) (lf 15369453626)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 3359035) (lf 15704457322)) (node (lf 15906250925) (lf 66526426865689) (lf 3539315) (lf 15906250925)))) (node (node (node (lf 110511187435657) (lf 35737416622125) (lf 53332555817045) (lf 85771570872336)) (node (lf 1237015) (lf 35737953558553) (lf 129207784521898) (lf 12482723875)) (node (lf 17044242358287) (lf 5973352521) (lf 3178765) (lf 15435874371)) (node (lf 126456052383911) (lf 14027448525) (lf 3162443) (lf 126456052383911))) (node (node (lf 10537279629) (lf 63225878454323) (lf 121510263619740) (lf 9664692240)) (node (lf 48932092846101) (lf 1414163272302936090) (lf 15906513073) (lf 119858445107246)) (node (lf 53328528793629) (lf 50033081294923) (lf 3408159) (lf 15369715802)) (node (lf 1400875) (lf 16309248211) (lf 3375457) (lf 1400875))) (node (node (lf 96217938927759) (lf 7852171315) (lf 958565) (lf 10201563160)) (node (lf 50029859676187) (lf 68723839311917) (lf 133605831098546) (lf 15369420854)) (node (lf 88521357631641) (lf 7315497035) (lf 3359023) (lf 15705350250)) (node (lf 3020251149) (lf 16443482325) (lf 3309933) (lf 3020251149))) (node (node (lf 1543675923) (lf 31339772796951) (lf 1908841) (lf 95668115193886)) (node (lf 981886983952629915) (lf 630857) (lf 1711436585663037500) (lf 12483231802)) (node (lf 1482925) (lf 5436465167) (lf 3506491) (lf 1015928)) (node (lf 3288719403) (lf 14564368537) (lf 3375481) (lf 3288719403)))) (node (node (node (lf 1171597) (lf 35737416572945) (lf 68725718605909) (lf 100065222246416)) (node (lf 30238247673863) (lf 66524816023605) (lf 15906726061) (lf 14630469667)) (node (lf 1288046537603203086) (lf 5973286921) (lf 3277077) (lf 1015875)) (node (lf 3825606697) (lf 14027448465) (lf 3539279) (lf 3825606697))) (node (node (lf 918828892453732493) (lf 92487031301390908245950482) (lf 1585320401323098144) (lf 100065759117336)) (node (lf 84122774184073) (lf 103366643826842) (lf 1712305) (lf 126455514972206)) (node (lf 35736342749201) (lf 129206509478091) (lf 3522847) (lf 14630715482)) (node (lf 102816082665643) (lf 7852433491) (lf 3514795) (lf 102816082665643))) (node (node (lf 13892837519) (lf 4094074901) (lf 2007269) (lf 102265050841116)) (node (lf 50031738740763) (lf 103916332548268) (lf 66528306159669) (lf 12214796342)) (node (lf 88521290514576) (lf 7315628109) (lf 3309875) (lf 1876088)) (node (lf 7315267629) (lf 14564253847) (lf 3285391) (lf 7315267629))) (node (node (lf 1812127763) (lf 1396146674501730326) (lf 15638257865) (lf 10603749406)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 3162371) (lf 14630469696)) (node (lf 1368103) (lf 114912858300559) (lf 3408193) (lf 1368103)) (node (lf 3154468903) (lf 1558296054712647754) (lf 3506553) (lf 3154468903))))) (node (node (node (node (lf 1006706695) (lf 97318524477583) (lf 121510733373595) (lf 3391869)) (node (lf 5570453523) (lf 101167352135846) (lf 7315742763) (lf 126454441230366)) (node (lf 6936696433977169445004) (lf 1630279) (lf 3293443) (lf 15704342592)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 3547567) (lf 88859811084653856798556166))) (node (node (lf 1400975) (lf 11879702697) (lf 68725987057693) (lf 119856431841296)) (node (lf 10671562903) (lf 101717107875993) (lf 876591) (lf 983075)) (node (lf 87971601793166) (lf 14564335817) (lf 3522841) (lf 126457662455886)) (node (lf 11879653543) (lf 63228026200147) (lf 3359067) (lf 11879653543))) (node (node (lf 43433863553039) (lf 133603213631667) (lf 133606435250403) (lf 119856968712216)) (node (lf 7969714099905612644488) (lf 35738222026797) (lf 1666395641519816754) (lf 102266795671606)) (node (lf 35736342732817) (lf 129207314800843) (lf 3309861) (lf 15704342624)) (node (lf 15772000427) (lf 7852433429) (lf 3178857) (lf 15772000427))) (node (node (lf 82209907429036952849072140) (lf 16443154611) (lf 6913024039) (lf 10469769244)) (node (lf 12550643867) (lf 1441187618913386528) (lf 134705476960436) (lf 119859250413626)) (node (lf 417827) (lf 15906480331) (lf 3506487) (lf 15436021862)) (node (lf 12684992683) (lf 14094483606) (lf 3391859) (lf 12684992683)))) (node (node (node (lf 2617368583) (lf 96768768655502) (lf 120960977551514) (lf 3539325)) (node (lf 99516339658901) (lf 1515577) (lf 129758144512170) (lf 10604216350)) (node (lf 8117414155484147122316) (lf 15503794375) (lf 3514795) (lf 13825065027)) (node (lf 127005875364007) (lf 53331750412305) (lf 3260741) (lf 127005875364007))) (node (node (lf 1663147) (lf 1466419) (lf 121510666338508) (lf 128652524994576)) (node (lf 1253401) (lf 32439015923739) (lf 1648375744579616814) (lf 11677466670)) (node (lf 18144022470681) (lf 15638012041) (lf 3490077) (lf 13825441870)) (node (lf 12416589993) (lf 14698586323) (lf 3539291) (lf 12416589993))) (node (node (lf 10671497359) (lf 1482805) (lf 827491) (lf 128653061865496)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 134156727894226) (lf 119858981978166)) (node (lf 53328528744465) (lf 1053962173398221003) (lf 3244331) (lf 15435874405)) (node (lf 15772115115) (lf 14295916693) (lf 3342697) (lf 15772115115))) (node (node (lf 7674638247921714299016) (lf 12685058197) (lf 127558852821158) (lf 133051376877596)) (node (lf 14698143899) (lf 680003) (lf 1693419988130136120) (lf 126456320278586)) (node (lf 1417385) (lf 8707854109071898132620) (lf 3391803) (lf 15704490090)) (node (lf 15906349229) (lf 66526963769417) (lf 3309941) (lf 15906349229)))) (node (node (node (lf 110512261243017) (lf 35737416622121) (lf 53332555817037) (lf 86871082516496)) (node (lf 17044108140563) (lf 66524816023607) (lf 1941613) (lf 524323)) (node (lf 1288047087694594070) (lf 7047094345) (lf 3457297) (lf 15704342595)) (node (lf 126456052433063) (lf 114912858316945) (lf 3342667) (lf 126456052433063))) (node (node (lf 13758603405) (lf 63225878470707) (lf 53332555800657) (lf 85772107743256)) (node (lf 84628054252200188107210772) (lf 1414162721943142426) (lf 1908945) (lf 11677728814)) (node (lf 18144022437905) (lf 58829979639883) (lf 3440927) (lf 126458467762266)) (node (lf 58827831894059) (lf 133055538430163) (lf 3408225) (lf 58827831894059))) (node (node (lf 113810124972175) (lf 4094107701) (lf 1876195) (lf 86871887822876)) (node (lf 50031738724379) (lf 68723839311901) (lf 2007157) (lf 126456051843126)) (node (lf 88521357631633) (lf 6241787981) (lf 3211569) (lf 16241279077)) (node (lf 7315234859) (lf 16443416725) (lf 3342701) (lf 7315234859))) (node (node (lf 1812111379) (lf 30239992635415) (lf 66527500755017) (lf 100066161770526)) (node (lf 1286173) (lf 696397) (lf 1711436585662906428) (lf 12483264570)) (node (lf 1876141) (lf 5302214671) (lf 3522875) (lf 1876141)) (node (lf 26941189316623) (lf 14564270233) (lf 3408249) (lf 26941189316623)))) (node (node (node (lf 1269901) (lf 11215841098488869093392) (lf 68725718605901) (lf 102264245534736)) (node (lf 30238650327059) (lf 66524816023593) (lf 15906480301) (lf 786467)) (node (lf 88521357615255) (lf 7047028745) (lf 3277079) (lf 119860592590926)) (node (lf 3288670217) (lf 14027432081) (lf 3162451) (lf 3288670217))) (node (node (lf 1171471) (lf 92487031319405306755432466) (lf 1585320401323032608) (lf 102264782405656)) (node (lf 119307280507017) (lf 103366643761306) (lf 129757943038128) (lf 128654538260526)) (node (lf 53328528793617) (lf 13893214411) (lf 3178789) (lf 14630748250)) (node (lf 11745468587) (lf 6241853525) (lf 3539297) (lf 11745468587))) (node (node (lf 13892968591) (lf 7852236853) (lf 1892455) (lf 10469507100)) (node (lf 10404369013426366930962) (lf 103915929829532) (lf 68727329415221) (lf 12214829110)) (node (lf 88521290481808) (lf 6241755149) (lf 3326259) (lf 1015909)) (node (lf 4094009357) (lf 14161600663) (lf 3309935) (lf 4094009357))) (node (node (lf 3422740499) (lf 1396146124410372118) (lf 15638257833) (lf 113260301500446)) (node (lf 85837127663781805736280076) (lf 1876169) (lf 3187075) (lf 786496)) (node (lf 30239724216359) (lf 114363102478534) (lf 3440961) (lf 30239724216359)) (node (lf 3154468879) (lf 1558296054712647706) (lf 3539321) (lf 3154468879))))) (node (node (node (node (lf 1543577607) (lf 96768768688294) (lf 120960977617098) (lf 3416479)) (node (lf 1220629) (lf 101167352135830) (lf 59930564976683) (lf 128653464518686)) (node (lf 8117288054694580748428) (lf 43435608825863) (lf 3326211) (lf 16241279040)) (node (lf 100617059377319) (lf 1712209) (lf 3178821) (lf 100617059377319))) (node (node (lf 1663119) (lf 11879702673) (lf 105180088500219139439820828) (lf 9664462864)) (node (lf 12282175639) (lf 101716906541208) (lf 843855) (lf 1015843)) (node (lf 87971601760398) (lf 15638077641) (lf 3244315) (lf 128656685744206)) (node (lf 12416524455) (lf 63228026183699) (lf 3391835) (lf 12416524455))) (node (node (lf 25840603750407) (lf 102266796671155) (lf 128658297356515) (lf 10201333784)) (node (lf 7969822190145161576596) (lf 35738222026781) (lf 1666395641519685682) (lf 12214337590)) (node (lf 53328528777233) (lf 14698537163) (lf 3326245) (lf 16241279072)) (node (lf 12550791339) (lf 14564368595) (lf 3211625) (lf 12550791339))) (node (node (lf 82209907429036952849072136) (lf 12685090997) (lf 128108608643239) (lf 15369207836)) (node (lf 14698127515) (lf 1441187618644951072) (lf 66528305946681) (lf 12483035194)) (node (lf 811043) (lf 14832771277) (lf 3522871) (lf 15436054630)) (node (lf 15906218155) (lf 1777753) (lf 3424627) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 96218677297294) (lf 120410617757850) (lf 3383707)) (node (lf 117108525703317) (lf 35737953558581) (lf 1062978719843958954) (lf 11677319203)) (node (lf 8117414157133615890572) (lf 15503843527) (lf 3547567) (lf 14630469699)) (node (lf 100067236446375) (lf 53331750395921) (lf 3293509) (lf 100067236446375))) (node (node (lf 909820593553129612) (lf 32439284441139) (lf 121510666338460) (lf 133050571571216)) (node (lf 48929945346057) (lf 1414163272303001642) (lf 1941713) (lf 11677491246)) (node (lf 18144022470673) (lf 8560262142083443769480) (lf 3522845) (lf 14630518874)) (node (lf 15637815465) (lf 16309199059) (lf 3244381) (lf 15637815465))) (node (node (lf 11745239183) (lf 3825639475) (lf 860261) (lf 133051108442136)) (node (lf 1269787) (lf 68723570860061) (lf 134156727894194) (lf 12214599734)) (node (lf 53330676293657) (lf 1679437) (lf 3309867) (lf 15436914790)) (node (lf 1053944579064430763) (lf 14832836821) (lf 3178861) (lf 1053944579064430763))) (node (node (lf 7674638256168252850316) (lf 16443220149) (lf 127558852591782) (lf 10469965852)) (node (lf 120409073901723) (lf 811075) (lf 1693419987324829752) (lf 128655343566906)) (node (lf 1482921) (lf 1695823) (lf 3440955) (lf 16241328242)) (node (lf 8707709976289488486540) (lf 66526963769369) (lf 3342709) (lf 8707709976289488486540)))) (node (node (node (lf 109962438246537) (lf 35737416622097) (lf 68725987057755) (lf 9663963152)) (node (lf 17044108140551) (lf 66524279136297) (lf 13429720636300764741676) (lf 548899)) (node (lf 1288047087694594062) (lf 5436416009) (lf 3522833) (lf 16241279043)) (node (lf 1384489) (lf 14027448521) (lf 3359055) (lf 1384489))) (node (node (lf 95118293082253) (lf 63225610002451) (lf 53332287299617) (lf 86871619387416)) (node (lf 84628054252200188107210760) (lf 846779546229620890) (lf 1908913) (lf 11677769774)) (node (lf 35736342749209) (lf 12175328513094859710530) (lf 3473695) (lf 128657491050586)) (node (lf 10994736874783114616866) (lf 1744981) (lf 3440993) (lf 10994736874783114616866))) (node (node (lf 113811198713999) (lf 3825639445) (lf 1908965) (lf 95667980976156)) (node (lf 32437673615379) (lf 103916399665309) (lf 68727597867123) (lf 128655075131446)) (node (lf 88521357598865) (lf 7315529805) (lf 3162419) (lf 16242221170)) (node (lf 4094042157) (lf 14564352199) (lf 3162479) (lf 4094042157))) (node (node (lf 3422724115) (lf 1396146674501828646) (lf 66527500754985) (lf 102265185058846)) (node (lf 33537319477275) (lf 11953940565911115726914) (lf 1711436585126035516) (lf 548928)) (node (lf 1876149) (lf 12322785372643846045710) (lf 3350935) (lf 1876149)) (node (lf 3288719399) (lf 119311240331416) (lf 3424633) (lf 3288719399)))) (node (node (node (lf 1400973) (lf 97318524526737) (lf 68725718605853) (lf 9664200720)) (node (lf 30238650327047) (lf 66524816023577) (lf 1067481769849749676) (lf 15435874339)) (node (lf 720663361889681550) (lf 14027399367) (lf 3375385) (lf 13825212494)) (node (lf 7046832169) (lf 14027399313) (lf 3277139) (lf 7046832169))) (node (node (lf 17043571204103) (lf 102816619602099) (lf 1585320401054597152) (lf 10201071640)) (node (lf 119307280490633) (lf 102816283967642) (lf 1990771) (lf 133052584837166)) (node (lf 53330676293663) (lf 129207314784459) (lf 3195173) (lf 827488)) (node (lf 129204361732267) (lf 7852466261) (lf 3162467) (lf 129204361732267))) (node (node (lf 113811198828687) (lf 12416622771) (lf 7047274595) (lf 10469531676)) (node (lf 10671595675) (lf 35738222010417) (lf 68727597867093) (lf 12482773050)) (node (lf 88521156264080) (lf 7315496973) (lf 3359031) (lf 1876092)) (node (lf 7315365933) (lf 14497235142) (lf 3342703) (lf 7315365933))) (node (node (lf 5570224147) (lf 101717107957911) (lf 1049465172316979368) (lf 119857371365406)) (node (lf 103914654638221) (lf 1745101) (lf 3227907) (lf 827456)) (node (lf 56628540153895) (lf 936862535504150670) (lf 3473729) (lf 56628540153895)) (node (lf 3154436111) (lf 1558296054712582170) (lf 3187075) (lf 3154436111))))) (node (node (node (node (lf 2617319431) (lf 792729753094504590) (lf 990912328639266970) (lf 3441021)) (node (lf 10182981059645284720658) (lf 101167352037526) (lf 130307900334283) (lf 133051511095326)) (node (lf 8117414157133615939732) (lf 13893181639) (lf 3350935) (lf 983104)) (node (lf 127005338443943) (lf 53331750412365) (lf 3195205) (lf 127005338443943))) (node (node (lf 1400987) (lf 11879686289) (lf 121510733455517) (lf 9664503824)) (node (lf 12282224791) (lf 1531963) (lf 843823) (lf 100067235512366)) (node (lf 87421510402190) (lf 15638143177) (lf 3375389) (lf 133054732320846)) (node (lf 11342766217) (lf 12470404363979179180050) (lf 3440987) (lf 11342766217))) (node (node (lf 43432789794823) (lf 133053122248883) (lf 133056343867619) (lf 15369175064)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 1666395090623021106) (lf 12214362166)) (node (lf 53330676293661) (lf 15772278987) (lf 3162407) (lf 983136)) (node (lf 129205167055019) (lf 14832804051) (lf 3228009) (lf 129205167055019))) (node (node (lf 6493974569610265067656) (lf 12416622741) (lf 127008828350631) (lf 126454307012636)) (node (lf 120409073885339) (lf 581699) (lf 1693419988130267224) (lf 12483076154)) (node (lf 368681) (lf 15906513101) (lf 3277113) (lf 133056611369066)) (node (lf 12685025453) (lf 66526963769429) (lf 3506547) (lf 12685025453)))) (node (node (node (lf 92919001391241) (lf 1450033) (lf 1810525) (lf 83572547584016)) (node (lf 116560313417877) (lf 35737953558569) (lf 129758144315562) (lf 12214255651)) (node (lf 1302559) (lf 126457663258823) (lf 3383707) (lf 786499)) (node (lf 126455515512999) (lf 53331750363153) (lf 3342661) (lf 126455515512999))) (node (node (lf 1207006484530167821) (lf 63225610018867) (lf 121510666272924) (lf 9664659472)) (node (lf 48932092846103) (lf 1414163272303001626) (lf 1941681) (lf 113261375242286)) (node (lf 35736342749213) (lf 1663051) (lf 3359007) (lf 14630559834)) (node (lf 8560118009301034123400) (lf 133605361361107) (lf 3318163) (lf 8560118009301034123400))) (node (node (lf 13892722831) (lf 4094074931) (lf 893029) (lf 10201530392)) (node (lf 32437673631771) (lf 68723839311925) (lf 134156727763122) (lf 12214640694)) (node (lf 53330676293649) (lf 5436448843) (lf 3326251) (lf 15704342629)) (node (lf 3288703019) (lf 16443449557) (lf 3244397) (lf 3288703019))) (node (node (lf 7674638256168252833928) (lf 1499191) (lf 127008761233574) (lf 10469998620)) (node (lf 14698373275) (lf 598083) (lf 1711436585663037532) (lf 133053390143546)) (node (lf 1876137) (lf 5436465227) (lf 3473723) (lf 16241361010)) (node (lf 1433647) (lf 66526426767385) (lf 3252619) (lf 1433647)))) (node (node (node (lf 109962438312073) (lf 35737416605713) (lf 53332555816989) (lf 95667175669776)) (node (lf 30238650343447) (lf 66524279136281) (lf 15906726093) (lf 13825064995)) (node (lf 1288047087694561294) (lf 7047159881) (lf 3178773) (lf 983107)) (node (lf 3288670247) (lf 114912858284177) (lf 3457359) (lf 3288670247))) (node (node (lf 112710479126669) (lf 92484965266054652776169490) (lf 1585320401323098192) (lf 95667712540696)) (node (lf 84628054252200188107194376) (lf 103366643826858) (lf 15638077617) (lf 15369355310)) (node (lf 53328528793625) (lf 120410416455883) (lf 3490079) (lf 133055537627226)) (node (lf 10994736881380184383522) (lf 6241820755) (lf 3490145) (lf 10994736881380184383522))) (node (node (lf 11745353871) (lf 7852204085) (lf 1941733) (lf 100066027552796)) (node (lf 50029859659795) (lf 103916399599773) (lf 66528306159701) (lf 133053121708086)) (node (lf 88521223381137) (lf 5436448781) (lf 3277107) (lf 983141)) (node (lf 3288702989) (lf 14564352151) (lf 3211631) (lf 3288702989))) (node (node (lf 5570207763) (lf 1396146674501828630) (lf 13282128667113555558440) (lf 10603724830)) (node (lf 51131384569877) (lf 1679561) (lf 14020088509751603462204) (lf 13825065024)) (node (lf 125356406571176) (lf 114912858300615) (lf 3375425) (lf 125356406571176)) (node (lf 3288719375) (lf 1794139) (lf 3449251) (lf 3288719375)))) (node (node (node (lf 1663117) (lf 11879702701) (lf 68725987057749) (lf 9664225296)) (node (lf 10256632912558071889926) (lf 94300641405253634983526424) (lf 876647) (lf 15704342563)) (node (lf 720663361889681550) (lf 14564270279) (lf 3424537) (lf 13825253454)) (node (lf 3825541129) (lf 941365585509941392) (lf 3293523) (lf 3825541129))) (node (node (lf 25840603766799) (lf 133602945179827) (lf 1859683) (lf 10201096216)) (node (lf 119309428007049) (lf 1548349) (lf 64329148424243) (lf 11677925422)) (node (lf 35736342732825) (lf 14698520779) (lf 3227941) (lf 1876064)) (node (lf 12550774955) (lf 5973385237) (lf 3309923) (lf 12550774955))) (node (node (lf 927837191354318991) (lf 12685058227) (lf 57731273482279) (lf 113260167282716)) (node (lf 102815008792731) (lf 1441187618913452080) (lf 112434528969722038816768052) (lf 12482797626)) (node (lf 319523) (lf 14027432139) (lf 3408183) (lf 128658296356966)) (node (lf 7315234829) (lf 14497235094) (lf 3482023) (lf 7315234829))) (node (node (lf 3422773267) (lf 100617327796375) (lf 1925227) (lf 10603986974)) (node (lf 121506840682637) (lf 1876173) (lf 3260675) (lf 1876032)) (node (lf 30239724199943) (lf 114363102478478) (lf 3506497) (lf 30239724199943)) (node (lf 11142049619144025096206) (lf 1558295504352788506) (lf 3219847) (lf 11142049619144025096206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc023b9c3b107b9 0xc741bf47758646 0x183429747778706 0x44c3bdc5770ef3) (w 0x1dfe1f686488efb 0xb8a3c0c60d0aed 0x36408947838ef6 0x1a24378813d0f0b)) (q (w 0x14342c047878e72 0x1d023c4c2e50b03 0x15fa3bfc7630efe 0x1e2e29b82e50a16) (w 0x15ec3c6c5f70be9 0x1e4606c86e48f1f 0xc023c9c44308d1 0x18342a8479587e6))) (q (q (w 0x17d42fb85b48aa3 0x13ac3ccc43d0f2f 0x1e763bc85b08f37 0x18342f8479f822e) (w 0x1e8e30685b08f43 0x16c42b4c60d0ad1 0x16342d785428f4b 0xa123d3c2f502d2)) (q (w 0x1e842ae47a9834a 0x1eae1a184048f43 0x10123d6c28b0509 0xd7c3ba47af8762) (w 0xe023d9c3810f63 0xe5c18047b5804a 0x143429c43938726 0x1ede06c8115072f)))) (q (q (q (w 0x8323dcc1b10915 0x24414247bb838e 0x1efe06c81148f7b 0x18923d9c7b30705) (w 0x15523e0c13d0272 0x8e429d85558bfa 0x29c09347c382d2 0x1f1e14982748f8b)) (q (w 0x138a3e4c2c705bd 0xc8c1f047cb84d2 0xe4418047cd863a 0x1f4618e830f0f9f) (w 0x1f4e1048025091d 0x1f560de821f0932 0x1f5e09b8097022d 0x15da3ecc25d0489))) (q (q (w 0xb8415687db8ad2 0x16223eec13d058e 0x109417a85ad0bde 0x16b60c5846a884b) (w 0x1f7e171877b022d 0x1f8630186050b65 0x4923f1c0a30241 0x1f8c33847e58146)) (q (w 0x1fa602e81228fcf 0x1b023f5c0570d4d 0x143c30047ed80ae 0x1fc62dc85b68fdf) (w 0x1fd621d87f38afe 0x15822cbc5df0b2d 0x158613c85098a12 0x15e23fbc79d0875))))) (q (q (q (q (w 0xb8c3fcc6030c0a 0x1ff630685a28ff7 0x142c2b847ff8b62 0x15ae302856a9003) (w 0x20042d448038a62 0x38c07286e29003 0x1f8e0a887e2900b 0x1502403c7f505c5)) (q (w 0x21c0b485190bb2 0x2026186837a810f 0x15723cac3f10f29 0x1e8413c480b8c1a) (w 0x203e3c784ea901b 0x9e4408c80b0aed 0x205611582ae9027 0x9e440bc50b0ac5))) (q (q (w 0x142429948198a6e 0x14dc40b827a9037 0x20760c58288902f 0x14da40fc6050c05) (w 0xa4c3a3450b8a16 0x49a29bc6cd0df6 0x164091482180ba 0x209602e82089047)) (q (w 0x150411d85010aad 0x209e2c282f48a03 0x1512414c75d02ed 0x48a283c1690a0e) (w 0x1164266454580ae 0xe0a416c4531057 0x9c15b482f87b6 0x1fcc17148318572)))) (q (q (q (w 0x20d60e382049067 0x1bda41bc057024d 0x71c247483980b2 0x20f62b5855e9077) (w 0x122a41fc27b055e 0x18342ca48418886 0x210e30285a48b2b 0xdea422c44309a1)) (q (w 0x21261c08847804a 0x11b2425c3450809 0x62c106484d8316 0x1a0c252867a909f) (w 0x19ec250868490a3 0xb1c162866e90a7 0x19ac16286ee90ab 0x195416986c090af))) (q (q (w 0x19a4169876a90b3 0x217625486f690b7 0x1e2c08b485f8d56 0x23e130808e90c3) (w 0x218e22984590995 0x16c432c1c50411 0xe4424d84ba90cf 0x21a625187428937)) (q (w 0x1074396486b8d66 0x123a436c6630e92 0xb92437c1e303d6 0x17dc2f24871842a) (w 0x19a439c56d0bcb 0x178243ac01d0046 0x21e62bb88778c1a 0xc0243dc7f905c1)))))) (q (q (q (q (q (w 0x18142af487d8756 0x1fbc2f0487f8bc6 0x12723f7c4f30bc3 0x99415c488188ae) (w 0x1f6c157488384ba 0x17f427c488585c2 0x5a4000853b110f 0x222e23884e89113)) (q (w 0x13aa26bc4d709d5 0x1354344488d87da 0x178e30285e2911f 0x1c0a194c3290029) (w 0x1a2a448c7690526 0x13e4000488f911e 0x135426244f989f6 0x9e43d084ec89f7))) (q (q (w 0x224e1e384308f43 0x225614882930c9d 0x1afa44bc7db0561 0x1aaa0d9c6f10366) (w 0x1b0a44cc6a70526 0xe54180489b8522 0x14362868572913b 0x22322b9c49309e9)) (q (w 0x244093488d852e 0x111e2298446913f 0xabc450c5690c01 0x22961a383829147) (w 0x229e01380290921 0x1bea451c8a309e5 0x9424848a985ca 0xa4c17248ab8046)))) (q (q (q (w 0x22be3cb84ec915b 0x9d2458c1c70411 0xa4c33b483d907a 0x78c0f382089167) (w 0x22de0d18208916b 0x166a45cc233055d 0x17f42c8459b8bfa 0x22ee26a872a8b23)) (q (w 0x1c1a45ec22b0509 0xc1c1f048bf852e 0x230e1d8840c9183 0xe0a3d4c7a9031d) (w 0x841bf48c5861a 0x2326166865a918f 0xc02406c80d09d1 0x1f341ef88cb879a))) (q (q (w 0x1741bf48cd86ca 0x2346183837a919f 0xa92469c3610811 0xf1c18042a582d6) (w 0x20be02c882e91ab 0x8323f7c7ef0989 0x1741c148d78392 0x143c30084f491b3)) (q (w 0x444385848a1f 0x9b4271458585ea 0x236e0258122910f 0xaf246ec2430511) (w 0x114c22248df8486 0x20ce4198438888b 0x10b621682fd085d 0xf7a217c3b10811))))) (q (q (q (q (w 0xf4426548e18762 0xebe1d7840911c7 0x1e9a280c50102d1 0xa6c1e1835d03be) (w 0x3ec27984f50532 0x149c30082e101f2 0x1e7421c41df8aee 0x103c293c11306bb)) (q (w 0xec44618405019a 0x234e469840c91cb 0x14c2473c467088d 0x200c08a48e98c0a) (w 0x23ae1638139055e 0x11b2198c3310b09 0x1012192c325063a 0x23be20488ed8052))) (q (q (w 0x23c613b881b022d 0xb82479c2d305c1 0xda424e480f901e 0xfe428785a2893b) (w 0x169647485a48a1f 0x23a606c83fd0f0a 0x23d619980d107f9 0x23de131826d056d)) (q (w 0x45447cc79d0879 0x23f6067811291f7 0xff247fc30d07c5 0x22dc1064901882a) (w 0x231e01488c6916f 0x240e1fd87ff0871 0x16a426085b90bcd 0x14142ba8592920b)))) (q (q (q (w 0x1aa22c9c001066a 0x55409249078486 0x242e12184cc9213 0x47602581550239) (w 0x195247cc8f90225 0x504486c67101ba 0xc4016490f826e 0x244e0e588de9223)) (q (w 0x24560c4847b08d5 0x1b0248bc3890879 0x16c421c8919882a 0x1aa43c2852f0c1a) (w 0x163c17a452f8ce2 0xaf425688c68b1f 0x14ba48dc1cb0486 0x1acc297c671026e))) (q (q (w 0xfb4359491b9236 0x29405386371236 0x1afc1e783df0122 0xea448c89029237) (w 0x428285750b42 0x14bc09b80950126 0x1ab41ef83f10c6e 0x19c406c83b50d1a)) (q (w 0x14bc31b491d8d52 0x14be48e8091014a 0x247602c84ad06fd 0x29431b452f8a5e) (w 0xf941f683df123f 0x133c12186b30a5e 0x14be25e86bf1236 0x2264274846104f1))))))) (q (q (q (q (q (q (w 0x180c30285f30abe 0x1a9c249841509de 0x1b0404884d30d72 0x246e1e783df0d66) (w 0x9dc21c87a30ab9 0x248604b81370f47 0x3a4491c059024d 0x249e3fc84f4924b)) (q (w 0x1aac163814d05c2 0x248433889250d52 0x8ac24986c1082a 0x1641c14921852e) (w 0x18dc49083d90152 0x133c35383e507e2 0x4f43d140a99236 0x105435386ab1132))) (q (q (w 0x247411586710d82 0x10ea3d1c3df0122 0x24761bf85b1070a 0x23c42ae803b0c1a) (w 0x1aac44c813d04ee 0x1b0420a855d8d4e 0xfb431b80a30ce2 0x2a41ef80910f46)) (q (w 0x1afc48d84cf0456 0x2a635986b10a5e 0x482297c4a50d71 0x14bc357460d8252) (w 0x10ea054c0a90f47 0xe1416682af0f4a 0x8ac07788c70d52 0x3341ee84cf061e)))) (q (q (q (w 0x19c407286550262 0xf4435986c101d6 0x1034202840f079a 0xd1c18740a98152) (w 0x1804277491b87ba 0x132c1e7891a9243 0x23ca054c0a9090e 0x1592243c5bb0b02)) (q (w 0xb3415745658b06 0x13b423087c6924b 0x62413d86a69253 0x5dc23d846b02f2) (w 0x180c302855f0932 0x124c35b841509de 0x134c1ef86b30122 0x134411583cf09c2))) (q (q (w 0x2a422184cb0d82 0x23b41d746038d62 0x110c26583d10c06 0xc3c1ee40a98152) (w 0x185c0298670875f 0x10ec3ce81148c07 0x23b624b83008f3b 0xf7a054c6b70152)) (q (w 0x63c141492b87ca 0x134413184e2925b 0x24c6221892f8996 0xc02499c13d0ce1) (w 0x41c32a4935875a 0x4a415f80cd01ea 0x24de24b893481eb 0xbd249cc1ab050d))))) (q (q (q (q (w 0x1adc49b45898b12 0x53c30b40a98152 0x3641fe49378d56 0x16362c682f49277) (w 0x180e09e814f0c05 0x123c49ec02306fd 0xce44a0c391127f 0x250e35b83010152)) (q (w 0x4f40a3890d0fcd 0x250c3d1490d8252 0x16a62dc85a89287 0x168a4a2c0ef0819) (w 0x72c35445a38f02 0x16ec2c185390f0a 0x185c20a813b0876 0x10141a183ae8a73))) (q (q (w 0x121e24384388f03 0x251e245802b0911 0x10e448080f509e5 0x10542da85a70c0e) (w 0x1a9c44c892881eb 0x157433849298d56 0x157604880a3014a 0x15c435582c70559)) (q (w 0xfb421b85b70b72 0xdfc1c2855d0c6e 0x6c40e580230d52 0xebc1ef891b091e) (w 0x8ac35986bf0152 0xb1c483455d899e 0x17e42b182e11252 0x10e42db85b90afe)))) (q (q (q (w 0x18dc355829d029a 0x8ac2ae83e50f2a 0x250c17e86b7099e 0x1acc20a86b90d7e) (w 0xe141cc85388b6f 0x19c4247802306fe 0xfb431b80a3068e 0xa7448f45398122)) (q (w 0xdfa483c6ab1132 0x10e419783850c06 0x17dc2da80f5086e 0x14e448384eb0bea) (w 0xf441d783df0d56 0x16dc26983cf07a6 0x250c05486b3082a 0xb8207ac6c10d7e))) (q (q (w 0xf342ae43d38f1e 0x1b043d187ab081e 0x14e64a180f50d62 0x14e41e783d10f01) (w 0x3d64a180f50d62 0x210229cc30d07b9 0x157622184890056 0x13ca07ac0f50152)) (q (w 0x10408a45b79142 0x5e0d380168beb 0x138a301c4590f95 0x115423e44e388b2) (w 0x1e061e8888688fb 0x11da0dac1610369 0xba419a4477889a 0x6de0b081b6866b)))))) (q (q (q (q (q (w 0x8ea26fc45109bd 0x58c11c423b82c6 0x8de0b182368473 0xe9a24ac44f0929) (w 0xbac1d443a785d6 0x60e0af81828753 0x235a0b2c1650881 0x58c3e1444180ae)) (q (w 0x164e17485928f1f 0x2198c2e90661 0x141400045038a06 0x13f627e80008a0b) (w 0x5a2000c4ff0001 0x14f40b444ff8a76 0x14f629f81688a77 0x5a229fc54102d1))) (q (q (w 0x161c17a41698a86 0xbd62c582f48a83 0x12aa2a1c5d70955 0x177425545878bb6) (w 0x12ae2ea84aa8b17 0x147a294c6050a51 0x177c289451f8bee 0x14862dc85208a27)) (q (w 0x1452295c5b90a55 0x160c29145158b06 0x14b62c1852c8a47 0x151a2c1c5fd0b79) (w 0x17f425545478bfa 0x14ee2ff853a8957 0x171a2a0c5ff0a81 0x17bc27e45b98bde)))) (q (q (q (w 0x14f62f7853c89fb 0x22c4c5ef0b11 0x176429f40018bb2 0xbd62ec82f48a7f) (w 0x140a2cfc5af0b3d 0x16bc2c645038b5e 0x153e2ba854e8b1b 0x14122adc5750ab5)) (q (w 0xbb40b245058aea 0x114c22441658896 0x112e22c87808893 0x15d607a86b71269) (w 0x1f622d7c0d31249 0x127c35c427d84fa 0x171e45084f08b7b 0x1e9a2eac2c505c1))) (q (q (w 0xf7a2ebc47308ea 0x121427b45d98122 0x210c40f82b107fa 0x140c2ac44858ad6) (w 0x15661e388e289ef 0xf2626683c909a1 0x21222edc2d10a0d 0xe8426745dd861a)) (q (w 0x11c40bc846c8bbf 0x17de11587ac8bdf 0xfec1fe83a50661 0xb4c3fd84f28663) (w 0x1ef22fec4d5083a 0x16342e845ff8456 0x1e060ee8605892a 0x171629d85c508ed))))) (q (q (q (q (w 0x10223d1c3430815 0x5406347ad8052 0x164e1a885928f7b 0x169a3e1c3a107bd) (w 0x24141fc45a78bca 0x1f6635b81768f97 0xf7a3fdc1a108ed 0xdcc08a48878146)) (q (w 0x238e21f84c691af 0x13ba482c14d05c1 0x243431b491b903e 0xecc1ee491f829a) (w 0x13cc0ee8494924b 0x24198492989de 0x173c24a4331822a 0xc2c23c8468926b))) (q (q (w 0x36419887849287 0x235e46b89008663 0x92c16b82a30fb1 0x1a9c11b82b9050a) (w 0x8ac32a8505013a 0x33406880910d52 0x45408b83310986 0x18041cb87fd10ee)) (q (w 0x221c33889290c16 0x5943e583a1074a 0x163c2e785570b7e 0xe1c2c482f50b1a) (w 0x1ad421a836f06e2 0xf94250868d0d5a 0x72c15d4237894a 0x37c46b86708663)))) (q (q (q (w 0xb1c3548331019a 0x207c27982bf10b2 0x16c42d983970ffa 0x135411b843b0b76) (w 0x18dc35586c1121a 0x1afc1f583e707da 0x63211bc4a10d76 0x5942614331814a)) (q (w 0x141c14285c10456 0x6841458899120e 0x139c27581dd059e 0x207c3c684ef09e6) (w 0x16c42d985b510ee 0x1b0426a891f0872 0x129425082370d56 0x246435f868d0d6a))) (q (q (w 0x10d62218942846f 0x1aec35e852f0152 0xd0424445078942 0xc0425286b90886) (w 0x1af435b80f5075a 0xd0628384a10d76 0x1aec1a084350a5d 0x8de11b86bd0942)) (q (w 0x1aaa1a0c4a10d75 0x162621c8507923e 0xf823e5c4430911 0xeb426547d98616) (w 0x11b246bc3cf10b3 0x1fec275490d8616 0x20c1d347fb89ce 0x3d248cc4c30982)))))))) (q (q (q (q (q (q (q (w 0x122248fc3b1086a 0x102a4a4c497067a 0x25361a4894b81ca 0x108c32a84a10d76) (w 0x8dc360840f0d62 0x25461d888ee929f 0x24a43fd85b90b9d 0x24a417887fa8b73)) (q (w 0x207c3c685b885e3 0x162426a85b30b6a 0x24622c4c389070e 0x173c0b2892905e6) (w 0x13fc29e859f0b06 0x7740d0825302d2 0x13cc27784e709d6 0x16d443b881f0f1a))) (q (q (w 0x162421b85b10b66 0x1af434686b509aa 0x1ae425086bb123e 0x1afc36086b1094a) (w 0x230c07284308343 0x8dc4a781a084a7 0xbce3f084388343 0x1fcc21c458989e6)) (q (w 0x8cc451459f85c2 0x3bc32a86a9059a 0x1a9c20680cd01ca 0xf941ef80a50692) (w 0x16e626a83ed0c6e 0x59449485e11231 0x209c2df85d10b36 0x4ec30b459b8b1a)))) (q (q (q (w 0xcb421d8671073a 0x179c00987f10146 0x11b426080a5031a 0xc2c23c843f07c2) (w 0xd341c383011286 0x16e41d083ab0b36 0x1ab435a86b708fe 0x1ac41f383eb07ca)) (q (w 0x116c26a83ed0c6e 0x4e29786bd0682 0xd2417b82f904a5 0x25441a083b101ea) (w 0x8dc358894f0026 0x4e36086bf0342 0x6ba0d0c3490815 0x9b427141af801e))) (q (q (w 0xaec12f8246846f 0x44a129c2bd048f 0xa5c13b43418fee 0x8ac121852f8d4e) (w 0x16e601582ba8b37 0x72c2e7c0e30575 0x133c06688148ba3 0x10fc26045e18812)) (q (w 0x4e00986b28d1b 0xa0a35ac2431061 0x109c18047fb8486 0x152c0da48a38852) (w 0x52c30b491f8a7a 0x1f9c09186370096 0x92230bc1290ce2 0x1f9e144828704ba))))) (q (q (q (q (w 0x12223d8c3c50f61 0xd943ba4929892e 0xb1c1704775879a 0x254e16382e2929f) (w 0x3224aac3a1110d 0xb1c4194957801e 0x21ee43d84f292b3 0xc024adc0970225)) (q (w 0x90c15c495d86ca 0x24b6121892c92bf 0x258602981530245 0x185a4b1c30d08d1) (w 0x1eaa30bc137121e 0x14ec2a9490f878a 0x13c1c1421b8436 0x154e02788a48a77))) (q (q (w 0xcbc1c180230919 0x22961ee83a107f2 0x1ff445283770911 0x4c357843b0b62) (w 0x124c48d4377870a 0xe1421d83770b66 0x209c2c8833486ef 0x9b613682b8914b)) (q (w 0x202248dc8a30815 0x13541784965868e 0xbe4183892485e3 0xd1c49e8490924b) (w 0xdde26a8376927b 0x1aba487c3cd121d 0x23124b3c0130bba 0xf941784969868e)))) (q (q (q (w 0xe842e185cd0a72 0x207c3c684c10956 0x16cc2da843f10ee 0x12cc21d89630b62) (w 0x1abc22d8967070a 0x1354283847f0026 0x22f426142f18d82 0x117414589071132)) (q (w 0x21dc3c684e709d6 0x12ae21c85b10b6a 0x24f22e1c3391251 0x111c25583e506ee) (w 0x1b0426a82f10d72 0x4c35786b10a0e 0xbc635f86bd0d66 0xc041d5890f0a71))) (q (q (w 0x1adc4048391072a 0x4c35782f10686 0x1224256893c86ef 0xbc41a18377088e) (w 0x102a178c0130d5e 0x18da1bbc343118e 0xf941f683e10662 0x12ae1a288088663)) (q (w 0x1772283c4d509e5 0x10e2259c9630966 0x12cc35745cd8f2e 0x16f417884490026) (w 0x1e3a178c2f10d76 0xcbc1bf424d849a 0x1e3e18380f48967 0x230a44cc9330d55)))))) (q (q (q (q (q (w 0x17ac26f48bd8686 0xd8446545eb8b1a 0x19c430b88e4920f 0x2940538637068a) (w 0x239604880130d5e 0x17aa2f7c5ef09d9 0xdfa12dc25b077a 0x24a602785eb868e)) (q (w 0x96e27a825b09dd 0x1ea612187a911b9 0xdea3c7c78f07b9 0x3d619c80f507aa) (w 0x227246ec33906f5 0x2504180489d8722 0x1e3c1d686b70152 0x1e3e1ca88d08153))) (q (q (w 0x20223c4c7890b75 0x3d435d85bd0676 0x4c35782f105ee 0xc7c42387b281eb) (w 0x211e35b857505f2 0x211c468c49f0d75 0xbc407a85dd0d72 0x9e207ac0130d5e)) (q (w 0x29c35382970bde 0x23fc04887850ce2 0x239429745ef861a 0x166c35485ef0d62) (w 0x111411588ff0122 0x1e3430b84cb099e 0xeb41e783970aca 0x15d42dd85b50c6e)))) (q (q (q (w 0xe5421b87950602 0x1adc07a83850722 0x4c35782f10d66 0x48a07ac3e50d7e) (w 0x227221bc3830052 0x14be29c85dd075a 0xc1c424459b8d6e 0x2a419c85748bdf)) (q (w 0x15d61ca85ee8153 0x166c35c88d10152 0xbc407a80130d5e 0x3d61b088d48153) (w 0xbc627383850f31 0x258c237847b0661 0xe5443e4331861a 0xddc3d5859b8722))) (q (q (w 0x1054358840f0d6e 0x4c35786b30152 0x177426a82f086ef 0x16f44b184710d7e) (w 0x1abc35d86c10d66 0xcc435f42f18026 0x1abc35982f10b7a 0xddc22486bb0026)) (q (w 0x2342178c6c10d7a 0x1954070840b0686 0x1054358840f0846 0x4c35786b30152) (w 0xbc420789508663 0x2a436084150d62 0xf141d942f18d66 0x10f41c285dc86ef))))) (q (q (q (q (w 0x185e0d1818c8b7b 0x1ac231bc3670601 0x1acc05484150956 0x2262054c0130d5e) (w 0xbc405486b90662 0xe6449b40a98d66 0xbc400986af0152 0xdfa009c6b30d82)) (q (w 0x135440740a9868a 0xcc640082b085e3 0x23c2200c40107b9 0x159413c44ab812e) (w 0x1abe17984ee8d53 0x1b6a359c0dd0245 0xaec15f8833082a 0x123c25782088d6f))) (q (q (w 0x1a9c36a81c90d73 0xe0c36484a90942 0x1b2235dc40d07b6 0xd14360c6d50942) (w 0x1aec09347998692 0x1b2235dc79901d6 0x1fac02c88018952 0x1adc16386c28fd7)) (q (w 0x123c20a80291066 0x82410784af0db6 0x128435386d50392 0x10544ac48478952) (w 0x1adc36186db10fb 0x1ade0158209041e 0x12b444cc1c9091d 0xc34369849f0daa)))) (q (q (q (w 0x1b2435b837f0706 0x1ade35d86cb108e 0x105c162820f1065 0x9c32b86c30412) (w 0x1b2c35b80dd01d2 0x25a436946b78d76 0x1a9c25184a70daa 0x1b2c42386c90d6e)) (q (w 0xaea35bc7eb0d76 0x1dc04346bb838a 0x75c05883bf04aa 0x3ec07c83fb0332) (w 0x14b43fe82e105c6 0xb142dd85b10b02 0x18e44aa83fa80ef 0x1b640ef83ed0ffa))) (q (q (w 0x1dc21d83110db6 0xb1420b86b707ca 0x3ac32b86c30d96 0x1b1c06680dd01d2) (w 0x1aca03bc6cf0d1e 0x195c33980878096 0x53c0a3813d0c32 0x102c36540b18252)) (q (w 0x121a0ebc40f082a 0x108c41942558846 0xa7436c43bf85a6 0x14b60518638890f) (w 0x254a423c1c70579 0x14b2468c4150fea 0x1da296c6d907da 0x124203bc6c50162))))))) (q (q (q (q (q (q (w 0xb3427a48d58886 0x1de03b86cc91cb 0x1b24499c4a50da5 0x249e4938952926f) (w 0x1ada49ec1cb0579 0x48c09481270a5a 0x1b3436287eb00ee 0x1ade25086d480ef)) (q (w 0x1b540e284a30d4d 0x1b0c07185d10576 0xafc16982c70cae 0x1b5424988988fd7) (w 0x12a425084f50d4e 0x10ec2d9881f0fd6 0x1fc11c49418162 0x8240d882ad0562))) (q (q (w 0x2546433805b0d86 0x129c36a87cb0da5 0x1b5c4a886a70946 0x13fc2aa86d909aa) (w 0x13cc24981d904ae 0x83c367868f09ea 0xe641bf45558332 0x15543644951809e)) (q (w 0x207c17182e11282 0x16ec2d985810a1a 0x15563f580b10876 0x77a4a0c05b06fd) (w 0x77e06782b10ad2 0xbdc19588810975 0x77c32b8157002e 0x724036806b0d86)))) (q (q (q (w 0x6c400e81c50376 0x894104820b0db2 0xe2c1c48619009a 0x1a3c36389410d92) (w 0x2c403b86730d9e 0x5e2aa83850fd6 0x1ae1f6829d0b3d 0x75c00b84a90d4d)) (q (w 0xcae25386d283bf 0x1a9c0ef86c91012 0x75c2aa8385002e 0xd1c25186d483af) (w 0xb540bb41df9002 0x1b0c15d859f85ae 0x240406880d90cae 0x15dc3fe87990d96))) (q (q (w 0x83410781a305c6 0xac0ef86a70412 0x1b440eb832f004a 0x1fac05880770ce6) (w 0x195c07286ca83af 0x20020efc423082a 0x5c1c286a706fe 0x8401481df0aaa)) (q (w 0x354282401783ae 0xa6416782e083af 0xb8412b84f283bf 0x225c4a94257859e) (w 0x35c2814555858e 0x84410981688d4f 0x1fae12f82bc8f33 0x1b440bb48818576))))) (q (q (q (q (w 0x256626a84c092ab 0x1b32101c2030c2d 0x5e36d86c5002e 0x141a30bc43f12b1) (w 0x8941044967858e 0x25ae0e382ba92d3 0x8224b6c09111fd 0x110c46b496f8962)) (q (w 0x25ce10f820892e3 0x8324bac05b0705 0x7244bbc8b70322 0x25ee24184f092f3) (w 0xbc24bec18708d5 0x1741c0497f858e 0x1ffe3ff83f89303 0x61c10249838872))) (q (q (w 0x261e0688114930b 0x194a4c4c1790419 0xf34204498b828a 0x84203498d8602) (w 0xd141bd83830eea 0x2646169887a931f 0x1e824c9c39506f5 0x11a4237847102f2)) (q (w 0xdec3c787ce8f43 0x2636469898c8f9f 0x79c4cac25f05b5 0x204e40982e4932f) (w 0x103420583c712b9 0x9124ccc31d12bb 0x266e26884cb04c6 0x1ec61c087b107c1)))) (q (q (q (w 0xf8c1ef831f061d 0x267e1d884d0933b 0xec4265826309a1 0x268412284d09343) (w 0x71412949a38762 0x269e0c58286934b 0xdfc186802b12ed 0xa4440949a98702)) (q (w 0x10de02c84369027 0x11a423781a90319 0xb140a182e2831b 0x8541cc862488d3) (w 0x20f641e82ae9357 0x11ba4d6c3690861 0x26641bf49af861a 0x3ac09149998706))) (q (q (w 0x26ce186818c9363 0x5b40d282490509 0x123a0c7c7e7031e 0x21cc2624249895a) (w 0x26d6249848e90e7 0x1d324dbc23304e9 0x114c22a89b992c6 0x23143d888fe9377)) (q (w 0xf543d947b1861a 0xc3423643d5878a 0x3fe07f802c937b 0xc86193832107c1) (w 0x26324dfc22b09f5 0x26361f183df0616 0x17ba4e0c3e507c1 0x8544a945ef8f9a)))))) (q (q (q (q (q (w 0x26d60d889b48f9b 0x1d02259c3850965 0xd8c24841818302 0x12430949c38916) (w 0xfc31040438086 0x1b32021c0430cf6 0x4ec30e41818302 0x132a4e2c6fb0cee)) (q (w 0x33c32f49c78762 0x10e24e4c6e10cf6 0x126424549cb8846 0x273e281854c939b) (w 0x8224e8c75502ed 0x3a415d49d38042 0x275e4e982ba93ab 0x5da4ecc68102ed))) (q (q (w 0x87c4e949db8dfe 0x13341e4860293bb 0x17362e684ea93bf 0x11aa4f0c44308dd) (w 0x99415b49e38886 0x6ac0d2820493cb 0x6e445a82ba93cf 0x279612e89e493d3)) (q (w 0x27ae20a84170cdd 0x18ca4f6c0e90dc9 0x190a4f7c66d07da 0x17324f8c73907da) (w 0x105448149f389aa 0x1984211873a93eb 0xe2c31749eb93d6 0x27e645d872693ef)))) (q (q (q (w 0x3a409180230575 0x27f601288c293f7 0x1242130c261056d 0x134c2ef49ff838e) (w 0x21b64f5886c8bbf 0x2806111821f13b1 0x127c009818b0d05 0x6f44e64a038946)) (q (w 0x281e17e839e940b 0x6944f380230415 0xec1044a098356 0x283619983fc9417) (w 0x10221cec39d0601 0x105433e4a0f81ce 0x284e1c888dc9423 0xc9e193831f0f25))) (q (q (w 0x11ec23581890489 0x12440f281cb13b2 0x276250ac4430f96 0x19c250bc443139a) (w 0x11ec23581870952 0xeb426584e1142e 0xac4e1830b0602 0xc3433d84430d02)) (q (w 0x132c2708a14942f 0x23b422183c9075a 0xc2c50b87cb0d02 0x125c23c830091db) (w 0x276411f83c9142b 0x7240e187cb031a 0x11bc0d486810056 0x70e47687930886))))) (q (q (q (q (w 0x28544ec84e110b1 0x11bc0d48681139a 0x70c24588ed0f26 0xd0c1bf41a98886) (w 0x1e4e1f686348387 0x26a242cc0230409 0x7243e948ed80b6 0x216642c820a8fa7)) (q (w 0x8224d4c1a90d0d 0x276646380270972 0x2192095c12b12b5 0x53c33f486580ae) (w 0x123a3e0c7c10c26 0x51c403495b86ce 0x115c24e4807858a 0x1f063e089c4893b))) (q (q (w 0x24ba4b9c1bd12e5 0xba4452492f90c6 0xefe0a383be914b 0x1aa2ebc44d0bad) (w 0x138c266406b829a 0xd0c4cc44cd8792 0x1cac1c5863089c7 0x18441c5865e938b)) (q (w 0x285e12f8284942b 0x196a50cc30f07c1 0x9c4e94a1b8282 0x287e02b86b2943b) (w 0x482510c4c9088d 0xb342834a238142 0x289e0528634944b 0x269a514c75902ed)))) (q (q (q (w 0x15c3e24a2b814e 0x6f60de8204945b 0x277a517c0a50509 0x13543ae4a318486) (w 0x28ce0bb87590eaa 0x5da51ac45302ed 0x71c4eb4a37847a 0x28ee1a489449473)) (q (w 0xad616a823d0569 0xf7c1f1831f1195 0xaf401088b49197 0xad607182b4916b) (w 0xa0a45ac8b5056d 0xac1bf4a3d8316 0x62451b4a3f8046 0x19c2520c285050e))) (q (q (w 0x177c2794671894e 0x1f8428345df87f6 0x6a43424a438872 0x8cc13b4a458d0e) (w 0x27944f38a34948f 0x9b6136890a93cf 0x2926013802b1185 0x3341d088730565)) (q (w 0x1e9a439c40b080a 0x1d440bb47a7833e 0x293639081769497 0x293e25384a30ebd) (w 0x294606c80cf0cc1 0x294e0bc81b10409 0x29560a281410c1d 0x295e06980d90ca5))))))))) (q (q (q (q (q (q (q (q (w 0x5da52cc0d10cb1 0x1d340bb4a5b8e7e 0x234c465840894bb 0xc8c3b94a5f8762) (w 0x288415e4323863a 0x251407781cb0922 0xa4409a82e08ee7 0x2986257848a9443)) (q (w 0x2182531c1b50559 0x17b2532c215007e 0x94411c84df0ab6 0x12a4251872489bf) (w 0x17b612184ce8ab7 0xa92533c05112d1 0xcc41fe42a582e2 0x29ae207810894d3))) (q (q (w 0x29b606c803f0229 0x2412537c41f0b19 0xb3c2ed4905853a 0x108420f858e8bb7) (w 0x29ce1a4849094e3 0x29ba48bc3eb122d 0x11ec4be4a6f8842 0x60e006818292fb)) (q (w 0x1e8a45ac1c51169 0xe8426047a381ce 0x48e028812294eb 0x22ac53bc1c90411) (w 0x29ee02d820894f3 0xd243b94a7d8392 0x2a602780a88ee7 0x131a29ec53d1269)))) (q (q (q (w 0x210c2ef43a7874e 0x27427c45df903e 0x241888584926b 0x13cc1ab83c300e2) (w 0x45408984390876 0x1fc430080fb01f2 0x15c42b4852b0a16 0xb340678423055e)) (q (w 0x36420a834081f7 0x31419480c086af 0x23d2135c26504d6 0x151c27f43298b4a) (w 0x151e50587be8a57 0x282e2bb85691171 0x9d253fc33906fd 0x13e20bdc29502f6))) (q (q (w 0x26c49a4a8181aa 0x13fc2c18164926b 0x59426c84c28b07 0x140a541c5bf02d2) (w 0x24d427f4a85808a 0x105406c85de950f 0x22ac01389989513 0x20545444a8b8922)) (q (w 0x7a42474a8981b2 0xe6c1ce4a8d83c2 0xab403f824c873b 0xd4036424d8562) (w 0x2a460c58858951f 0x15a43c285ff055d 0x36417185770ef2 0x2a4e04581068bff))))) (q (q (q (q (w 0xa0e12f82650505 0x29b254ac0251519 0x19ba536c41506ba 0x1c9a54bc66b09aa) (w 0x195a54cc7670942 0x13dc11d4a9b8526 0x1dc420a87388477 0x22b610a88ac89ef)) (q (w 0x36a2e7c1c50b9d 0x4a06dc4fd0a4a 0x5e40f985258416 0x8ea0f9c20f0076) (w 0xb9203fc16300fe 0x22da0b1c28f0432 0x1054279423b80b6 0x2a7601f87de851f))) (q (q (w 0x1daa54fc2d30cbd 0x129425087650886 0x214c0d488509543 0x2a8e0bc87ba8353) (w 0x2a72552c23d05b5 0x123c5274a9d842a 0x12a42538722954f 0x149e06885269553)) (q (w 0x10f420a838b0e35 0x121c31c4aab8872 0x22fc31e4487912a 0x128432548bf912a) (w 0x2abe0248116955b 0x149a558c1850415 0x218c3aa4527882e 0x2ad61a4848e9567)))) (q (q (q (w 0x2ade31884150c45 0x261a508ca110d15 0x128438943298652 0x2aee1cb89869573) (w 0x15dc15881f105c5 0x2af629887790ad6 0x197a522ca450d05 0x155255fc71b01a6)) (q (w 0x2af43df81f703f6 0x139a55ec2c701b2 0x28ba560c451089a 0x67c27f4ac38456) (w 0xd543c0419f89f2 0x2a3a3c0c4ef09e6 0x7d42b04a8f844e 0xe1403745618a66))) (q (q (w 0x2b1e2ed8a70958b 0xdaa131c26302ed 0x2340824ac98052 0x22c0604acb884e) (w 0x6ce0d987688183 0x255a566c1d714e1 0x8fc51749578546 0xc40344acf8542)) (q (w 0x70424c81ec95a3 0x2b2408441ed806a 0x51c0a786109593 0x197c16a8a4c95a7) (w 0x2a6e54d866c95ab 0x2b5e36482930e51 0x25564aa82931451 0x197a08ec0dd0239)))))) (q (q (q (q (q (w 0x105439a4ad9828e 0x4c432d4adb8ed6 0x2b7e20b865a95bb 0x5da47ac41711e9) (w 0x33c08a4ae183c2 0x4c455d85aa95c7 0x1fdc4c348f591ea 0x4ec3084987882e)) (q (w 0x262c3094abb8262 0x4b4331498b9576 0x29b609d8a6c825b 0x2aee09e81370c79) (w 0x2b9609e814d0c69 0x2b9e32083ed0e51 0x1bc2574c73102ed 0xfb43074aeb87da))) (q (q (w 0x10ec573838b0c5e 0x52c3084aed8872 0x1f2a52aca550c66 0x1dc2577c8d503ca) (w 0x18ea578c65107da 0x108c3364aeb95d6 0x197c211872a95e7 0x10e420a89c495eb)) (q (w 0x10545784af7887a 0x2bcc3b84af995da 0x2be657c8af695e7 0xd7620a835d0f09) (w 0x1c6a57dc9130889 0x2aaa1aec6e106ba 0x2be455b873b13e2 0xd840164aab95da)))) (q (q (q (w 0x1cac573835c95db 0x1bcc06c873a86bb 0x2bfe1b2842a95fb 0x186a3cfc03b0f3d) (w 0x44c01f862301b2 0x3942034b01822e 0x1c9c1c5862c9607 0x2c1e18683e0960b)) (q (w 0xfd2584c1cb0921 0xc7e1ef83e3063e 0x19ea585c30d0f65 0x129c3414b0d8952) (w 0x2c4606886e2961f 0xf7c06283cb011d 0x255a047c0a5145e 0x129c3244957814a))) (q (q (w 0x2c5625186849627 0x23f647e87850cc1 0x5da58bc3431011 0x3744114b198cca) (w 0x2c7606e81209637 0x26c258fc0590bd5 0x1643d849b18096 0x3ac4318a5e9643)) (q (w 0x16c455548638762 0x21e0a980869647 0x9aa136c23d04d9 0x89c0f6426b82da) (w 0x89e1328a1683db 0x14f2302c44f0c09 0x4e454e453d889e 0x299609c8a64942f))))) (q (q (q (q (w 0x132a07dc13101f5 0x16c4ec44cb8886 0x7b616b81ec93b3 0x952293c1310a4d) (w 0x4c44c34255828e 0x281e17c8a06930f 0x2a7631184170c21 0x20d20f2c1e502ed)) (q (w 0x280c3424835830a 0x1d9c24f87609407 0x1dac24f8764964b 0x1d04252871c964f) (w 0x2cae252872a9653 0x2cb602084a50c51 0x262c312812d0cfd 0x262e20a8438825b))) (q (q (w 0x2cbe376849f0dd5 0x2cc6333849f0cd1 0x2cce399849f0e69 0x1cca59ac03f0c55) (w 0x33c1574b37882a 0x1f0a59dc2cd1673 0x107451247c387ca 0x23bc2ac892e944b)) (q (w 0x12843914b3d8762 0x2cae5958764967f 0x8220dcc1b902ed 0x124c3e94b418056) (w 0x2d160c288589687 0x292410489d313f9 0x29de0268a7693fb 0x2d1e55d8ae50ced)))) (q (q (q (w 0x13325a4c14b0c39 0x244c136c44504da 0x15c0924b4b8486 0x24260288908969b) (w 0xbce20a82f3051d 0x5725a7c0e51235 0x12c0934b5180a2 0x3a4071865296a7)) (q (w 0x2d265a4863c96ab 0x288e0948a2311b6 0x196c05081410c79 0x8409480dd024a) (w 0x2b7656e867696af 0x2d6606e80a10c65 0xff41fd83b91149 0x2bac3c289f08773))) (q (q (w 0x229604880a50c6a 0x27c1da80ab063d 0x42d0851b0752 0x1efc004807d0a0a) (w 0x16ec1d083970f0a 0x2606c84391206 0x1be203ec1c914e5 0x4f4329409f95be)) (q (w 0x19ea18fcadd028e 0x1a0a1d4c6f7027a 0x1a228dc701027a 0xe5c3c34a738022) (w 0x2421c80910b76 0x1ce437887170d46 0xcec48e40098d12 0xc1c1fd83010ffa))))))) (q (q (q (q (q (q (w 0xf7c1f083a1075a 0x23a425983408f0f 0x241f287870122 0x1bc434480d90eb2) (w 0xf942ec40098e72 0xbe41e28a188bb3 0x1ea448ec99d0766 0x1f1451680a700b2)) (q (w 0x19c633886828f53 0x29e250cc49f0d09 0x286453cc48b095e 0x111c3418671038a) (w 0x244c50c4add8f52 0x1ea63d4868315ba 0xaf415d89cd1549 0x293c0094aa58396))) (q (q (w 0x87c1c8803895bb 0xcbc1bf802d12d2 0x26741fe805b10ce 0x16c404883a10ffa) (w 0x71421c85271206 0x1c0a01cc0d1082e 0x1daa481c701093e 0x1c94433820f0bfa)) (q (w 0x30a56fc49f094a 0x25a400a83cb02b2 0x16c11d89250766 0x1284052872307be) (w 0x240c56f875f0efe 0x2c94598803907ca 0x43c5528add038a 0x25a201cc4470f52)))) (q (q (q (w 0x87c0bb40c3809a 0x1c94433823b0f53 0x71424f84a50ea2 0x8ec10f8a5c924b) (w 0x1d7c250872310ce 0x2b740e282b5124a 0x2aa400940398072 0xd1c5308209056b)) (q (w 0xe40e588ab0922 0x1cca01ccb4b088e 0x1c6a492c039094e 0x2ccc2528491068e) (w 0x111c49286b1038a 0x2cca358c0390e66 0xe601c86b11226 0x2c94358c41513e5))) (q (q (w 0x71c1364913964e 0x2292136c243057a 0x2af434148a5814e 0x4c0c78765014e) (w 0x4c25387010dd6 0xa74489418f8072 0x1922492c64b1227 0x294492849f1226)) (q (w 0x21f459349139206 0x16c51f8209041e 0x1dac56d8966924b 0xe1421e85b3103e) (w 0x12124b3c49f124a 0x2c9c163841509aa 0x24941c2843d0b66 0x280c06c89670ebe))))) (q (q (q (q (w 0x28b4489891d0fce 0x240c01c8b2f031e 0xa840bb4485964a 0x82400a821f018e) (w 0xa843de40158186 0x6ec51f81770732 0xecc1e58185002a 0x16c2f7892b0fce)) (q (w 0x192c39280a5002b 0xf9424f84a50ea2 0x5439145ef87da 0x1d7c3bf84a1014a) (w 0x12141f285ef0e9a 0x123200ac18f0072 0xd1c02d837f12de 0x2cb408b44858392))) (q (q (w 0x21442dd835d072e 0x1294573435d95ee 0x244052835d0efe 0x30c5168485123a) (w 0x111c0c780150392 0x120c48f40158072 0xa6c0ec824d02c2 0xb8427a81df1582)) (q (w 0x1604286881f0f1a 0x16cc2da887d058e 0x105421c89030b76 0x12360f78b27031f) (w 0x17be3bf849f0c95 0x3643dec05b0f0d 0x12843a686830e46 0x1ef43924913893e)))) (q (q (q (w 0x1d4434284a501b2 0x17bc05289130ebe 0xfb41f28a2d082a 0x9bc597848d164e) (w 0x5401c8add097a 0x1ef625386ea891b 0x84c12649138026 0x254c170821103e2)) (q (w 0x1c042c0850d058e 0x10e425385bb0e96 0x1643e2424d882a 0x1c8c55e8683124b) (w 0x4c25384a90e02 0x1d924b3c0391226 0x259c009896f894e 0x2504258848e92cf))) (q (q (w 0x12c60e4834714fa 0x27ce37584a50dc1 0x2d0c27a4a7d8962 0x105443e82c7041e) (w 0x2b0639586f7154b 0x12943808aa50ec9 0x2bdc2d9881f1582 0x2b061118b44954b)) (q (w 0x190253cc1c914f1 0xfb4567877f094a 0x7240618a7d154a 0x1f5453c8a350962) (w 0x5424689671582 0x61410240158072 0x129c00940398446 0x1c6a246c733030b)))))) (q (q (q (q (q (w 0x1ccc59984a50962 0x297200ac015091a 0x259e4f48a4b093e 0x29765928a43164d) (w 0x103c59284d50fdd 0x94206840b0742 0xaf4115823d12ce 0xafc5938ac1038a)) (q (w 0x1dcc00a8add0d76 0x129c38047ef802a 0x29f61638a4292cf 0x1c8a552c3490819) (w 0x115c25384a91332 0x293c1a488ab0912 0x2b7e00a8013088e 0x102c249840f0d5d))) (q (q (w 0x29e448146af8912 0xd143924af7888e 0x1c8a596c49f094a 0x2cb43af84a1068a) (w 0xb1c52e840f0816 0x1aba52ecb27165e 0x1c9a357c4d50692 0x1abc3b084a5090a)) (q (w 0x1abe57b8a5d088e 0x1d9425284850e55 0x2bdc2238a5d0d5e 0x16c2cd837e8d5f) (w 0x127c25287510e4a 0x1fbc3578ade8b37 0x250439146af802a 0x1d343af87d10942)))) (q (q (q (w 0x26fc517459b8b36 0x5dc2bb82a110ee 0x83c10f82fb12a6 0xac1a28209061e) (w 0xeac2cd8ac1004a 0x29449583e10742 0x2cbc5928b270bde 0x1abc1f283ed00fa)) (q (w 0x111c00a8adf15ee 0x54217859b8fde 0x293c45e8722885f 0x166c00984a70952) (w 0x83c4a946af802a 0x8244f98903164e 0x9401583450692 0x2d2c21c85bb0b02))) (q (q (w 0x1f4600a840d081e 0x2a9449580a50bdd 0x1f4600a87d107da 0x1f423afcb3f0ebd) (w 0x166c21786af0762 0x17f45984015802a 0x240c5998b25164e 0x9c0718209041e)) (q (w 0x10be56e80150042 0xe5c089835d0cf9 0x29c0528aab0b76 0x3344ec891d0122) (w 0x9c56e80c3085e 0x1de4591435d802a 0x276448e88a5014a 0x9c061835d07da))))) (q (q (q (q (w 0xd762178add002a 0x2cc2217c385118d 0x83c5938903077e 0x394527801313a6) (w 0xa2c047459b804e 0x108c061887b02b2 0x17bc00984d5058e 0x2c9c59789031662)) (q (w 0x3ac0728a4f164a 0x166c1f283ed004e 0x23e00a835d01de 0x23c22388a70029) (w 0x127c2528724811f 0x2864341435d8ebe 0x9c47b84cc8b37 0x23c00a82431216))) (q (q (w 0x63c59745ef888a 0x2bc20c7cb33164e 0x2342357c829159e 0x2cbc481835d085e) (w 0x83c0c786af1666 0x9c560820913ba 0x12f400a826f0042 0x17bc0478add03de)) (q (w 0x63e0478445167a 0xb6c0b689e51259 0x9c071883110de 0x25ba0b6c2430052) (w 0x1e1a126c26f049a 0x1d9439180a5082a 0xf9425384a90efe 0x114c2468913049a)))) (q (q (q (w 0x12f40668021114e 0x23c0c7816d0026 0x9c35c416d802a 0x5b4126c0290042) (w 0x70a0b6c18f002a 0xbe41e683af095a 0x125c1d884050862 0x8401380e5091e)) (q (w 0x23c0c780150052 0x534307401582da 0x28446d808f829e 0x4a409081291446) (w 0x63e253851a82db 0x10be00a801302da 0x4940a3814d16b1 0x10c6094802116ae))) (q (q (w 0x24a2246c0e3063d 0x63c00a45ef8732 0x5421784310026 0x10be2ac842a831f) (w 0x29dc036839906b9 0xc7c0948031009a 0x5b40c787c1044a 0x51430e416d802a)) (q (w 0x28720a2cad30cb6 0x5b421887c1044a 0x1bfa00ac18f002a 0xe020b6c681027a) (w 0x129c35f418f8732 0x1d8a218c0150ec6 0x28b4218460f894a 0x183e30787288d5f)))))))) (q (q (q (q (q (q (q (w 0x2a235cc4a70ec5 0xb1c54440a98732 0x127c3b446bf8ad6 0x1ca2242c4850ebf) (w 0x12143b14787894a 0x10c43b18787088e 0x16c0044485802a 0x2625e8689027a)) (q (w 0x6c42fa80c30c5d 0xccc2d58a69072e 0x2aaa199c0d9141a 0x30c51485b3159e) (w 0x1da40e487d50d7e 0x105400487290666 0x1a2409e826f0e72 0x1bc43b882c71582))) (q (q (w 0x28a2004c0150e0e 0xd2410f84451342 0x9b400488c313fa 0x542188ac1090a) (w 0x17dc15740098d5e 0x9b62bf857105c2 0x102a199c1c50579 0x14e2218c33f01de)) (q (w 0x21e42604485875a 0x1abe06688b88bef 0x25da0d0c0eb0341 0x110c4cd4787838a) (w 0x22fc36247d1875e 0x1fbe06c83fa8fab 0x1aa437c0410c61 0x1da43258879858e)))) (q (q (q (w 0x2bfa452c7430e06 0xea438e48bd940e 0x1d0c09e87028753 0x234609e86f8917f) (w 0x1ce437c88790c85 0x234433e48798e5a 0x1a1645f868491a3 0x242e381814d0c95)) (q (w 0x1df2489c581129d 0x10aa496ca21012e 0x2c7217cc2f705f2 0x26fe0a889a18146) (w 0xb1c394806b0c82 0x10b4207871d0dee 0x5444d0842c93bb 0x128445249e5885a))) (q (q (w 0x22964ee840f13ca 0x18924eec55b0025 0x23e04786450292 0x1c0a503c1291342) (w 0x15741874a0d8942 0xf841e3842b06d2 0x286617c80a707be 0x1fc42ae8af91651)) (q (w 0x253c215857f06d2 0x28643e88487078e 0xa9c20789e510f2 0x2294216808705f2) (w 0x21e40438a0690f3 0x12943804879885a 0x10ac1b4855d13cb 0x1bdc50c87d1078e))))) (q (q (q (q (w 0xbe415388a510f2 0x2296250872a90f3 0x10ac1b48aa10911 0x28643e883c701ea) (w 0xbe415388a50ed6 0x3d643c872b0eba 0x1c6a3aeca0d0ded 0x253a3e8c7350942)) (q (w 0x2b5c35f88798af2 0x14c42fa48a58e3a 0x12843a1862b0d7e 0x234439645f581b2) (w 0x1afc149887891a3 0x12843a186d50ed2 0x4c1ae8a91114a 0xda421748798ab6))) (q (q (w 0x133a217c55d0886 0xf1c1e8850d102a 0xda427a842b0c16 0x1bda40ac40f0926) (w 0x129439948a593ca 0xcc43f749e58e36 0x1afc38e433181b2 0x8944a985f50af2)) (q (w 0x156c0098879041e 0xea425088be8beb 0x17d60d4875d0bea 0x20540d88361091d) (w 0xf1c16383310856 0x10bc1d788a50742 0x103c0d480d90bea 0x1cca07ac0f505f2)))) (q (q (q (w 0x12842528735085e 0x1daa07ac0f50e36 0x1d92198c72b0942 0x1cac198842f094a) (w 0x9e207ac0f50d7f 0x2a2240ac29502fa 0x26fc2fa48798ad6 0xf341fa842f085a)) (q (w 0x10bc3e880f505f2 0x17d60e4801287eb 0xd841b48aa9091e 0x3d41e6842b06ba) (w 0x1d0a07ac6bf07ea 0x4bc33f43f59216 0x1afe18f86fb0cc6 0x22fe38e84a10e85))) (q (q (w 0x44a485c2250415 0x2d2437d48199032 0x2b6437b4a07811e 0x1c842508750941b) (w 0x288624382e49433 0x1bb2511ca9f0e55 0x4a52ec6e10942 0x9040dc4a898952)) (q (w 0x3d42e78a5c8373 0x4064ee842d0202 0x151254fc0f514b9 0x6e415c4aa181be) (w 0xb5c56a41b98576 0x3cc23d80e30372 0x293411184ba8373 0x173c16a82d7093a)))))) (q (q (q (q (q (w 0x286421688bd0372 0x45c10b8a868373 0x207c12b816305ca 0x16ec2d98581072e) (w 0xa4c1c580410876 0x1d3c3b4862b0daa 0x6e42508ab90d3e 0x103c3ae81a9117e)) (q (w 0x10b40808a9f1542 0xa940e289e682c7 0xa243fd80a51462 0xcc20d4c2430316) (w 0x58e54f81a902c6 0x292a0c3c18710b1 0x61c56a81a98942 0x173c16b82d501e6))) (q (q (w 0x10b454f8163044a 0x5dc0b68a5a82c7 0x173c16a82d7030e 0x2a840b187c1044a) (w 0x27742168101153e 0x58e06f87e28203 0x27ca080c10106b9 0x3d607a8101085e)) (q (w 0x5b61e383cd075d 0xb8410782bf13ad 0xda41b0883a830f 0x5b421580f5056a) (w 0x3d617c8101085e 0x40632d83290e05 0x1c720b6c18705c9 0x4f43444187941a)))) (q (q (q (w 0x2d4409341b98e8e 0x218433d42a58242 0x27e439442b58dee 0x1ca425087688573) (w 0x289445085ae85f3 0xabc45085068653 0xdcc1b7879c86d3 0x4541b8843a86e7)) (q (w 0x16ac3fe83970b62 0x22121b9c37307fa 0x269c144828b0456 0xb3441f43af8316) (w 0x10b60698a68879b 0x10be298884307f5 0x1276089878514b1 0x45a3cec041022d))) (q (q (w 0xcdc40447fb807e 0x20ee0188104866f 0x253a41fc7f30879 0x2182442c7bf0ef6) (w 0x2286107884f0076 0x33c234877b0229 0x22f6027838088d3 0x275e1c384130875)) (q (w 0x16124fcc02b1189 0x1612040c3b70102 0x1db21dbc3c100e6 0x140cf43c1853a) (w 0x161614d876c833f 0x10543b74a0d85ca 0x11ec15181ae9433 0x20fc43841af8312))))) (q (q (q (q (w 0x2cc0398112907f 0xe7403440738126 0x53c08e862c8127 0x53432681470cd6) (w 0x24a08ec13d0d0e 0x472049c0b9011a 0x534343864d0146 0x1dd4065411d827a)) (q (w 0x47438240cb820a 0x28962548726823b 0x1cda49ec0e91279 0x4743a24a4b81b2) (w 0x296615089d0823b 0xfe252dc1c7116d 0x177c2d94a87882a 0x81454a820c8bbf))) (q (q (w 0x2a560e2827f146e 0x5da54fc4150df5 0x2a860e289e9116e 0x822237c18b08dd) (w 0x16941ff4aa5932e 0x25ce4b981768b4b 0x2b560ee81d30561 0xdaa243c4870fa9)) (q (w 0x20f200ec01d0056 0x16943df47d58466 0x1274371483d81b2 0x127c3a1449d91fa) (w 0x23f609a892c8e87 0x1bda0b6c1c702d9 0xd0c206492d95ae 0x1e2e3c5811495b3)))) (q (q (q (w 0xde01b839b00dd 0x14021cdc0490229 0x105c1fe424f849e 0x17160ce85c48a03) (w 0xe023d1c8a30f45 0x14c1c042038406 0x13d424083fc95bf 0x23944da82b095ef)) (q (w 0x1e3c48d49b5859a 0x34c2804af98686 0x75412c88888a03 0x1cc059819b0006) (w 0x66e08b80b505ca 0x7561c6838f104d 0xb8212cc12f0ba9 0x1df4170419b8336))) (q (q (w 0x22261638a688efb 0x29a63b5841d0cd1 0x2bfe37882930db9 0x14f255dcabb0df5) (w 0x12dc5a04b1d86b2 0x29c4768963118a 0x72c1234b2380ae 0x25ec156493d927a)) (q (w 0x26124bdc56b103e 0x20444a74b2d8446 0x10f44544b3d948e 0x158c40587f10aee) (w 0x2cfe19e891a9153 0x1ec25a0c2930ed9 0x2a2a5a1c7550122 0x8340094a8b8686))))))) (q (q (q (q (q (q (w 0x2d261a18776968b 0x2d2e148809710c1 0x2d4614881350955 0x17e1ce889d00bd) (w 0x2ba24eac1cb13a9 0x1fea574c2a30542 0x224c20641398272 0x1ea410247fb8816)) (q (w 0x2aea01cc23d0072 0x191433f8893826a 0x1fe41474abb968e 0xd7c4ad47f985c6) (w 0x2d1e0e2803892b7 0x20ea5abca110cfd 0x4a435f87c101c6 0x3bc071886c96b3))) (q (q (w 0x23141a3844896b7 0x71c2454b5d935e 0x2d8625086f696bf 0x2d8e0d2888302ed) (w 0x2d961c1835f0701 0x12fe3f784bf051d 0x15ac421881f055e 0x10543df80d90a62)) (q (w 0x197c16b86b48fdf 0xa2c1518255146a 0xec45074b678dee 0x1ac20784150e36) (w 0x95432f86b5057e 0x283e37b83ed053a 0xa245b384671381 0x2b3c51780a5099a)))) (q (q (q (w 0x1ca400a8a0f0c82 0x1336121871d0e56 0x1ed644e87b50f9d 0xe1439c85df0875) (w 0x3a45ad80ef091a 0x177e3b880cd118e 0x23124e0c02313f1 0x270415e80290042)) (q (w 0x231c15e49c18486 0x129c3a04a0f947e 0xeb41e785ec947f 0x4c25387410a5e) (w 0x283c44e84b910ce 0xf222f6c243105a 0xafc44e85df15f6 0x270400a86b5141e))) (q (q (w 0x1334121882d0bda 0x133650e80128793 0x78c5b18a351055 0x9940d2824311be) (w 0x90c142828912be 0x78e22b81e4834b 0x27320f2c0ab1125 0x8a40d742438382)) (q (w 0x177e09a8b4a835f 0x11a22f6c161123d 0x11342e2412f825e 0x206175808088d3) (w 0x24a2e2c0e91541 0x11441dc409382ae 0x171602b85c48773 0xfc10a87830229))))) (q (q (q (q (w 0x83c41280128f07 0xcce07783329057 0x1f1a449c8b30ce5 0xa5c2e648b39022) (w 0x1ddc31b837e923f 0xfe40668a6a8c6f 0x2944588495f87fe 0x21be437868a9383)) (q (w 0x108c20588050cb1 0xd2a402c3f7081e 0x95c29f435f86be 0x27c08049cd8426) (w 0x27e37c86fb0dee 0x262a080c0d106e5 0x25c36548af915e 0x6c0864a0f8c86))) (q (q (w 0xa74378401b81e2 0x36437040f18c76 0x24e2086c67b0e36 0x42435f41a38346) (w 0x6e438349398252 0x29ae44986888373 0x253a550caff0d85 0x10543954afb8526)) (q (w 0x2c460c8820a95ff 0x215432c82d30de5 0x64010810a90ab 0x6e00d81069697) (w 0x1ea2083caff0e35 0xb1c49347a98446 0x2bfe0ee853c924f 0x2d8e24481e30921)))) (q (q (q (w 0x1aa25a7c345169d 0x105421d85bb090e 0xd1410686f902f2 0x1f1446286c50056) (w 0x2084048805d0146 0x11fc1c289030026 0x105438446a98252 0xb1c119876e96cf)) (q (w 0x18925b4c2b10566 0x51433186fb0286 0x5161a487ae8287 0x10e421e838914e1) (w 0xab40e785ec96d7 0x18d414e868896db 0x289e0538a268c6b 0xca2212c3590849))) (q (q (w 0x128433443298466 0x34452b865896df 0x44a528ca510dc6 0xb1437b442f885e) (w 0x941b54a578cbe 0x2dce46180f496e3 0x966162889704b1 0x225e1d683f107bd)) (q (w 0x18cc32281470c79 0x2dde02e897696eb 0x2a8e01d8aa30db9 0x15943eb878504f2) (w 0x262c3844b79872e 0x1c1c1f68b790b76 0x1b1404b81e5090e 0x2c06d4b798c7a)))))) (q (q (q (q (q (w 0x44c0398279148e 0xe5c29185650fae 0x13544e584eb0bf6 0xfb434986f50e12) (w 0x2a8a039c09703ca 0x15943eb8279148e 0x1ca4e5c097072e 0x1c1c5bc89cb0b76)) (q (w 0x1ce31e84870d8a 0x17ec44684d50e11 0x2a8e18a83b69397 0x2d405982790016) (w 0x148c2b287d70226 0x10e41a989cb072e 0x1a4c37a86fd087a 0x79604b81e507da))) (q (q (w 0x15943eb81fd04f1 0x4c0f285bb072e 0x1c1c31e809700e6 0xac2039c4870d8a) (w 0x9c53341e58b6e 0x12f412941238246 0x272e25187028b6f 0x15c00984a91071)) (q (w 0x16c45248398f8a 0x25d2533c701030a 0x2dee1868b79868e 0xc9e4b883270601) (w 0x25c62dd850d0559 0x1dee4a7877b0f09 0x1cca5bec03f0c61 0x3025bfc683157a)))) (q (q (q (w 0xd1c44c40c18542 0x24fe1a3893e9133 0x194a3c3c05b0f0d 0x102c4f54b81814e) (w 0x12c3f24b83881e 0x1afc0a6814316ea 0x1ebc33547e58252 0x22042e24b859172)) (q (w 0x21525c3c1c501d2 0x4a5c4c2bf0d6a 0x2e363348b8b8946 0x9c01088d5109e) (w 0x19b433180150052 0xd245b7865e971f 0x2e3c2058b6f868a 0x2e3e331840f13d6))) (q (q (w 0x21625c8c4a10cbd 0x197c0c589410972 0x5425184a10caa 0x2c6225cc66d0cc6) (w 0x110c5778915159e 0x1ac31984b90cd2 0x2e243368663002a 0xb6a319cb8f0cb6)) (q (w 0x2d1c41888b50506 0x254430848b58316 0x196c2548a170cbe 0x89c0488b811283) (w 0x89e00982bf05b6 0x124c3008b5b09dd 0x72c24788770576 0x245421f84490986))))) (q (q (q (q (w 0x89c418822b146e 0x18cc54b866b0cde 0x19b43318015116a 0x126424742278cca) (w 0xb6c25c866885b7 0xe6a113c227037e 0x2a4136865f0a16 0x1e0c4a086110122)) (q (w 0x84329884f0026 0x27ac5c180eb019a 0x19643368663002a 0x9b632d822710aa) (w 0x2941f088e70fcd 0xf944f786690922 0x19b41368a430972 0x18cc335866f0cc6))) (q (q (w 0x9b632d822710aa 0xa2c2868ac30559 0x290c43d860b13de 0x6c40138b8309e6) (w 0x89c32c885504da 0x19b4319866b152e 0x89e32d866f0cc6 0x12a433483470cbd)) (q (w 0x9442780130946 0x198c00a82270056 0xaec42a42278cda 0x2e1432c426d857e) (w 0x2dbc5c180cd01de 0x195c17085770ad2 0x103c32d82271536 0x1fea1cdc66313d6)))) (q (q (q (w 0x21542188b5b0b72 0x103c4f5839b057e 0x2e321cdc65b0cc6 0x196c42a81c50396) (w 0x4c2568aa68863 0x197c4ec88c7118a 0x3bc5aa866106e6 0xaec06680290042)) (q (w 0x198c15f88550862 0x197a218c39b0cb6 0x129c25486670a5e 0x72433444998cca) (w 0x2854250804d12d2 0x126432a88ed0cbe 0x15e440f85070cd6 0xf9421d83850cde))) (q (q (w 0xb842bf87f10872 0x196c1138a9b0862 0x1f94331839b0cda 0x11aa113c6630cb6) (w 0x540c8439b896a 0x112c15d4191834e 0xec4204899b138e 0x47e025811e834f)) (q (w 0xf6c4cd443181ba 0x1fcc4a7444b831a 0x17140e287ea8933 0x33430644ad8d76) (w 0x26bc25b8202896b 0xaca101c30d12c6 0x2d9418044b98362 0x16e62ee80f48a5f)))))))))) (q (q (q (q (q (w 0x16e444e87750909 0x164585448581ea 0x54c21845b988a6 0xc344dd852e8863) (w 0x171629c83ad0a5f 0x22ba306c443114d 0x209417c461187da 0xb8c408827a8c67)) (q (w 0x20840bc81290122 0x195617c820d0fd2 0x1d8a330c05d05f1 0x195424f86d9109e) (w 0x1a2410787690cc2 0x6c434487070c66 0xaa415580cd0366 0xf454041b38de2))) (q (q (w 0x2d0a154c1170226 0x18ce08981150076 0x1d8232ac4a30ecd 0x3843f14661962e) (w 0x1aee07588228cc7 0x128c25386610ecd 0x1af451283990d7a 0x2dc03880888cc3)) (q (w 0x11a418d84dd016a 0x1844275851911e6 0x1db412b89cd053a 0x1d4c35082110ede) (w 0x160422d87370d7a 0x16cc40f85bb0a46 0x53421c85b50f1a 0xf0417240718e0a)))) (q (q (q (w 0x10e42dd858100e2 0x1cdc50c8705029a 0x1c4253876080e3 0xfb43b640718d7a) (w 0x19843268071016f 0x1d9c1c2896480e3 0x1af425387610946 0xa741f6883e8637)) (q (w 0x13763b683c1829a 0x1c1432686bd0636 0xc6e39380710c5a 0x1c14316838b09b9) (w 0x1934038831b0d7a 0x17bc39340718e8a 0x1af425184a90ece 0x137623484e88637))) (q (q (w 0x19ac06682d30f05 0xd0c1ca87a312ba 0x1d543b784a90e4e 0x18b4382811d0d7a) (w 0x3343c145198636 0xe543b7895d058e 0x1bbc25487270686 0x1c1408e87550a32)) (q (w 0xe5635e831b0c5a 0xe5428cc6550d79 0x1d8458b8726872b 0x1af41ca84a70952) (w 0x17743b043958a32 0x1af42548727094e 0xb4403c819e8a33 0x45c08a806504ae))))) (q (w 0x145440f887105c6 0x16ec2d98581072e 0xfc10a84150876 0x14641c2876f033f) (w 0xc6c31683950e6e 0x1af43a987150d42 0xc6e382811d0e8a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(4,126456119378017),(9,1425454),(10,126456119107681),(11,1490998),(13,544759510679549847462653173908),(14,1062970472298815659),(27,7563957791726800871560),(28,68915671624574580175487142),(33,927828394320977935),(47,8412670175643201421455),(53,4464548965583463874585),(56,133052585148530),(57,71031107201812666079772703),(59,12215115830),(62,129207784661167),(63,34456821090472030252523526),(64,247616118444883924500303011846),(67,10671595665),(71,83572547919905),(73,564548113897937091571311820940),(79,579421832443488121039536513038),(84,14698537105),(88,819708462857895969),(91,1089933788496732185),(96,55315034689386229911437448),(97,11745443985),(101,37887237359087562859652910133361606792),(109,222849156487367541195838472198),(120,837753097937174585),(122,133605495619790),(125,2535548817783202240660741470543901),(127,66800604784014498437742734),(128,29319845736435318991872029),(131,981897974974750798),(134,8043708259925788049435),(142,16241279009),(143,720663361889681553),(145,96218006151313),(149,10551785325185745502233),(150,86871888756769),(151,19647221500728248306376718),(156,10551830369978246414353),(161,10470162465),(162,133606435160283),(177,102815008792729),(178,194620672491619),(180,14905419600110310195234),(182,96722736381154319414001696),(189,11437526291494759424041),(192,1035927976296177703),(193,10847144907794660253719),(194,1425511),(195,113260167282721),(198,1040455772025569454),(199,113812742217870),(200,1035919732711039073),(205,29233222134314316329596799643072931738253860741142),(207,1393932703973667667987760962823637930990624785),(208,129207382007967),(209,100617193595030),(210,1094477526070411414),(211,8966135553747366264986),(212,1053941280395296847),(215,1040432130579177617),(217,8633913962000344662043),(218,1342130966160048171),(219,1342130966965354539),(220,10604183585),(222,1058442681200779430),(225,1058466322915647630),(234,117269494288329120636485649),(235,123615100291544634567647238),(239,11806479223652350337056),(241,130304208887976),(242,37783211921946417352228890),(246,1058448728380383377),(249,3288653839),(257,1040455772629549233),(269,247603725700719154157431570448),(275,1277980),(283,16443408573),(284,11289920813158069854226),(285,113811198918825),(289,129207784399021),(291,8929066404873313271962),(292,129206643671210),(294,15772016795),(295,2312442301262406305528384630046738),(297,1089973926376063130),(298,4612122915974116999197),(299,114859759342597481028821024),(300,19647221536763092773609498),(301,517249969341432039186687935647780430217282),(304,846779546430947477),(305,1103507265045233832),(309,6973684499365963677840),(310,765697708895248445),(318,102266997989527),(321,103916131229862),(327,14020088509750865256508),(338,6457076583911337951382),(340,7890565457472423925014783756255249),(346,510079051633395754579089604622),(348,133054732345422),(365,129206173671594),(376,309521584070535900715876286496),(377,37783211944481459865616416),(378,14794739153262386675778),(380,15705161848),(397,133052584837151),(399,86871888371745),(400,15638012054),(401,133605361328329),(402,127007620407462),(403,8966176092744169758924),(404,37783396492986988307603485),(405,126456051449903),(408,15705161852),(409,120409074057391),(410,1486246156383649867),(411,1040451924406165709),(416,29319845686869884500394006),(427,309514329630138465305336471574),(430,15705358542),(431,1053962173599563979),(436,309521584070553912365539541018),(441,29319845736435318991872026),(443,133055538471123),(457,1026937277300465809),(459,3547423),(461,127008761061542),(462,125358554357905),(467,916177787546131378790954582034),(468,113260301500449),(471,4685689757393953241241532473016346),(475,2028471240184721324206693776793606),(476,7018003432872599576237763172302874),(479,4612122915974116933661),(480,36573585072016539659739153),(484,133603213631566),(486,309502843506551433487194472470),(489,1697892797673570336),(490,1026940026213752974),(506,128653061865505),(512,995415928669298886),(530,2211030263823540322784191168659484),(534,27808651491857247890653213),(535,27808651527870649867649046),(536,87421711728785),(538,133606435250377),(539,113812742340767),(544,129204361674911),(546,15705358563),(547,16242229475),(548,16242262243),(549,73450766955266558758600855),(564,31738066224962816346259490),(567,1040455772025577647),(571,1621353597059530792),(574,128108541313192),(578,1094501718346670298),(579,12215058489),(582,842260002139545633),(586,1639370194860736556),(588,13023964301730452537376),(589,1044948926762188973),(590,86446239720617418101612566),(597,16926990841650492131713038),(598,1026923531123024026),(600,15772278959),(601,113808983597131),(602,87421241008155),(604,1414224295198343194),(607,517286689366230118061172669833153459150879),(613,1099011915513651410),(614,11812429870),(619,13872496542212319518776),(622,62476170260686007257792003055032827938),(623,36272091640008663909163026),(625,8670996655768945770638),(635,119854821285981),(636,1751936541212688390),(637,13651153631026661179442),(638,1787965338231652358),(639,14315123789751604543522),(640,12765583798203610259485),(641,1823994135250616326),(642,1842008533760098310),(643,14020088512500852293692),(644,3449143),(645,3514655),(646,3547451),(647,37782916774058281973399612),(649,3481873),(653,1035914782559707169),(655,3449113),(656,3514649),(657,3547417),(658,96768164479022),(659,3579078226246335963158),(660,3416349),(661,10884029392041627942946),(662,6715330998190666883126),(663,8523350638987691802726),(667,12214599737),(668,127008090243279),(669,113813011087505),(670,32947139636544433371283490),(671,14794739135668052885538),(672,14499591248083033849922),(673,1765469334891249710),(674,96218006151322),(675,708154901664426648692720926751),(679,3350827),(680,3383599),(681,129206509420689),(682,37781330205425513064038426),(684,133605831188693),(685,15705161775),(686,133606502392039),(688,10588683330128273858582),(690,3547447),(692,3383611),(693,3416379),(697,1711498158918041660),(698,1695945),(704,3547457),(705,262474119626695491017844785186),(706,1089933786348986409),(707,1819512530419695662),(708,37783211944482009621430304),(709,1837526928929177646),(710,14942313105852063088706),(711,15052993570294320398402),(712,3187019),(713,32947139645564276338475014),(714,3383631),(715,3481935),(717,128658296782878),(719,1026924631440031901),(721,2842945),(722,1292583126337929242),(723,3039579),(724,3514715),(726,1044962122311065775),(727,11585118278274758623261),(731,842273197286178931),(732,8523418198480466337951),(734,12987548273211410677792),(737,129207784562893),(738,73450766910242108564684902),(739,1418702609883955260),(742,36574286124867380446691360),(743,103366643802269),(744,129205234262173),(746,11806208973589243494429),(747,2454431560583041301546289728946210),(748,14093590551),(749,123617277192009961460531234),(750,15503851727),(751,2398324453952106733582),(752,777500098112323837167787278395),(753,3416435),(754,3449203),(757,129206576603278),(758,32040223802814887383883816),(759,15772278929),(762,15771983918),(763,1445719259778662482),(766,309521584070549411513952895005),(767,3732416480631746550397719739105311),(769,16443408569),(770,32947139672586426409041964),(774,133606435250331),(775,15436726392),(779,13651613000388079149138),(793,708174851006652272158357839898),(794,711652308370792478),(795,8744783628215493673102),(810,133056611369007),(817,120407194837145),(824,126455515430942),(834,128653464518689),(838,1666456664482406482),(851,122407096840658888262115334),(852,34730280247333636208772030044398157870),(855,11585253399457786454071),(856,309521584070576447408052830240),(857,87971601817742),(858,133603280773303),(859,128655074910262),(860,15436021807),(861,120410416087199),(863,10604478497),(864,128656686366774),(929,15704318048),(942,15705161792),(943,15704457319),(953,129208053096635),(954,125359158403281),(955,113813011112078),(956,3383583),(957,309512515282083774287235506198),(958,19647258430245742634549270),(959,126454038577241),(960,63140865388218089759925032312006836290),(961,19647258389713345988214801),(962,10551947470165694996502),(963,1035941726299537583),(964,1589806406348177440),(965,19647110820264355939172366),(966,3449209),(967,13893189833),(968,837722313356206107),(969,5829855740962542395422),(970,125358889861273),(971,3088737),(972,122105197422654854925770786),(973,36574286124865180886564896),(974,10551893412126692392977),(975,1589849285690908694),(976,571996609764109550677930729494),(978,2892091),(979,16617053857906804222971016431100248073),(980,125356406612143),(981,1058466873409683663),(982,120960977617099),(983,133605428519114),(984,1040456872140914830),(985,8412692695292820635790),(986,125358554341574),(987,15975290227836303171598),(988,129758144512043),(989,1058448728514674830),(990,126456319918127),(991,10551947470165694996494),(992,10604380193),(993,10067058771),(994,100615985512590),(995,11437526296992653131814),(996,11806479192865622130736),(997,1094504467595583690),(998,96718677547955175890878481),(999,1026937277166207174),(1000,128657491869786),(1001,129758144102575),(1002,34758831188952601950732314),(1003,10551974489564368805902),(1004,127008090169494),(1005,2629947),(1006,309514328670813196232205615135),(1007,19647258394216945615552526),(1008,3121505),(1011,1089973376687325334),(1012,932341340871843994),(1013,851283146058317978),(1014,87420771991598),(1015,2535585955985303143781221217329166),(1016,3514721),(1018,1445708812874547232),(1019,1292586425543950368),(1020,309520072249192106574746091552),(1022,3383643),(1023,1589821252104241226),(1024,113261911916591),(1025,2580767),(1026,66196141946244982651985978),(1027,29319845686888028321480733),(1028,127007553347786),(1029,3383607),(1030,36574286156372784414244886),(1031,36574286084320138514333728),(1032,2629943),(1033,19647073926779507122053142),(1034,11437526317883373985814),(1035,1292563332980850710),(1036,16926990787607296603275286),(1037,2547999),(1038,1040432131183337622),(1039,3416445),(1040,932341340804694166),(1042,932341891634380959),(1043,14315123807345938333762),(1044,98967590600828),(1045,932338592024764462),(1046,16309330098),(1047,950373334385942679),(1049,29319845722916825407553568),(1050,8670811988390934077609),(1051,96217939001494),(1052,100615985512512),(1053,8117288054694580748433),(1054,27506087995559712257204238),(1056,1094504467595583658),(1057,3416411),(1058,1094503917571162290),(1059,1058448728716075162),(1060,13960339654),(1061,120960977617103),(1062,1044962120432017583),(1063,1040432130981970062),(1064,126457662914590),(1065,128656686170142),(1066,102265050898493),(1067,8929061886975671803965),(1068,11812593830),(1069,1053928081825734717),(1070,13824950319),(1071,13825851456),(1072,19647110820264355939139598),(1073,133605360918678),(1074,102816149790879),(1075,113812004274351),(1076,15704260655),(1077,15704899680),(1078,14631010397),(1079,711647914283884559),(1080,11806208971939372072977),(1081,544759813427198308464242081834),(1082,792727553399988360),(1083,3383667),(1084,1032515439619671655611281924127),(1085,37783211921949166198521888),(1086,309514329630174497402702397472),(1087,3039543),(1088,102816485294234),(1089,102816753819802),(1090,309512515282083774287235506190),(1091,118761349963929),(1092,309512818472836928721450778650),(1093,1693481561117065272),(1094,13872496542762679066649),(1095,86869271273502),(1096,128649974456375),(1097,819742001720664094),(1098,83567246254135),(1099,133604958216342),(1100,129758144356527),(1101,6863008486290155315225),(1102,125358554357967),(1103,87421510336535),(1104,38385170497530584769603518378763608086),(1105,1026942225773822109),(1106,15436726336),(1107,15772434587),(1108,11474271174598773309472),(1109,15772434575),(1110,96718529974000387191210001),(1112,1058448728581857422),(1113,11843354666614263267366),(1115,96218677321870),(1116,11585073225236054728730),(1117,927808051544481870),(1118,114363102445713),(1119,15705161824),(1120,118761148981398),(1121,133605361270938),(1122,127007486197902),(1123,13960339611),(1124,702630265642000443),(1125,1026942225169875094),(1126,1026942225169916054),(1127,936862535503962271),(1128,119857371365409),(1129,120410617782426),(1130,1094503917571096746),(1131,133605831155925),(1132,932356186829086879),(1133,87971601793169),(1134,1058460275534569670),(1135,1094477526070542490),(1136,133605361385622),(1137,1666456664415027250),(1138,14020088505352482938909),(1139,133056142303399),(1140,27808651491856696322809878),(1141,309504657042854804172140847118),(1142,114363102314671),(1143,14765744338),(1144,16926990841650492131688462),(1146,32342344752912628957028366),(1147,134702725243050),(1148,29319698112917294823981078),(1149,29319698112917294823981070),(1150,2398346975798534291481),(1151,127007687565462),(1152,12765709902292852490266),(1153,15705358400),(1154,11806461196059701379097),(1155,1026942225639629000),(1156,788217356233130129),(1157,96218408689806),(1158,127558852616358),(1159,1058466323519676623),(1160,7453250304037310570638),(1161,15975443353523980795936),(1162,127008761110697),(1163,12987052816778052313120),(1164,111838108835827811588194388),(1165,8412701696994047139994),(1166,1089997568292274326),(1167,299616551934913580619228512281),(1168,1855551773738893404),(1169,113810125045910),(1170,113811735699610),(1171,37782916774043986778521632),(1172,129206576603281),(1173,14094090329),(1174,113261912113209),(1175,133605831114962),(1176,8966176092744169717970),(1177,126456051654710),(1178,14351864157160289329175),(1179,126457663111222),(1180,8117414156033902870561),(1181,12765561280205473407007),(1182,8929282580404407361690),(1183,129758144364751),(1185,15503999177),(1186,120410617757883),(1187,15839617250),(1188,129207784661197),(1189,120960977551517),(1190,129207382007965),(1191,11806479192865622130720),(1193,11806479192865622065184),(1194,6715425585332478287929),(1195,7969817691493806317713),(1196,13651153631026661310546),(1197,129206643695786),(1198,8412701700842472407194),(1199,856711332602670283501880361034),(1200,932332544577454225),(1201,127558852821199),(1202,129208120115407),(1203,15435563055),(1205,1058449279075868826),(1206,127007687565335),(1207,15436054575),(1208,1589803657770450986),(1209,8670996634326321660046),(1210,113813011087535),(1211,1035927981598785678),(1212,1058472368484507790),(1213,126035128903319903525101618),(1214,127008761045161),(1215,309521584070535900715809177632),(1216,936862535235526815),(1217,29319845736440270149992480),(1218,1040428282691272873),(1219,3579078221848289452046),(1220,96218677100583),(1221,12987070831177367224352),(1222,8523422703179470684310),(1223,8412701705241055846598),(1224,37783211921949165929889821),(1225,113813011112134),(1226,103915862720668),(1227,103915862761628),(1228,8412701699742960402574),(1229,1094498968359354550),(1230,126457931743382),(1231,133605831172274),(1232,87971601817753),(1233,1094498968963334326),(1234,1089973926376104090),(1235,1040432681274695830),(1236,1058472916629209118),(1237,7711671320714378879023),(1238,130306960687260),(1239,127008761307302),(1240,120407261962385),(1241,1040455772629549230),(1242,7708093146764150929878369727389722),(1243,11437499272096421175334),(1244,1044961022799634534),(1245,15369625702),(1246,127558852665510),(1247,10671595673),(1248,8043618171432042995739),(1249,129207784546474),(1250,927820696397815889),(1251,134156727894235),(1252,7600896314770914394139),(1253,15703998511),(1255,1346612574749343750),(1256,1089970077414260850),(1257,96768768688283),(1258,129205234262175),(1259,12986944727088460570656),(1260,13892968603),(1261,98967590600768),(1262,15705161902),(1263,133605830893746),(1264,1094503917571063974),(1265,1094503917638443174),(1266,126458468614234),(1267,8375664084311025746090),(1268,842269349196808334),(1270,87421577068602),(1271,702645111263797276),(1272,981868288160776281),(1273,126457663143994),(1274,37782510941183411468107802),(1275,648584323549241423),(1276,127007485943950),(1277,103366643679391),(1278,133605361057967),(1279,1058470170803527855),(1280,810745251451093022),(1281,1053942929327112222),(1282,129207784300717),(1283,10201727009),(1284,12416573609),(1285,11843327642267988451354),(1286,96722994306748104269176864),(1287,8043600154838469697559),(1288,981871586695684126),(1289,129206509478086),(1291,2398346971400487747601),(1293,702614872478982169),(1294,11812593819),(1295,96218006151325),(1296,11806735945873540644896),(1297,927827290380312637),(1299,100615447625752),(1300,98967590600824),(1301,1040432681274695839),(1302,100617059295386),(1303,101167352135833),(1304,1094498966815842487),(1305,1089970077414260853),(1306,124806650757288),(1307,8412557571359201657000),(1308,1058449279075877039),(1309,129207314825403),(1310,1040432681274720431),(1311,15435825199),(1312,69823878640316744065187990),(1314,711631420401696798),(1315,11437499272096421175318),(1316,16309248171),(1317,8929205979070312210459),(1318,927840490828922958),(1319,15705358383),(1320,8043618172539943247899),(1321,96768767647783),(1322,702645114417979425),(1323,927827290380279867),(1324,73146838206245638688153714),(1325,1058448728514699406),(1326,128656686399546),(1327,1094500068474699926),(1328,129207784317098),(1329,777516413555760094553181634604),(1330,2398328957001978265617),(1331,15436210240),(1332,1053928081825964123),(1333,100066161795102),(1334,309514329630174494103362068497),(1335,122408351372412926619615298),(1336,123315045737123898500644930),(1337,62871558931738411075223692),(1338,1666447868389384290),(1339,129204428857489),(1340,15772434607),(1341,113811266068650),(1342,2535600816706162261670369016897568),(1343,1058460275534569614),(1345,549957784193497929607120731413282958934050),(1346,122406174417886809864421391),(1347,12765709902292852555850),(1348,1425487),(1349,1058471271926030543),(1350,129206173704365),(1351,7674624745370176069774),(1352,127005875372207),(1353,66497856869815823421882521),(1354,581900734135753303782763856023),(1356,133056612122738),(1358,8043483056850581823504),(1359,68725718605888),(1360,102266795671609),(1361,16617236411973846406574652797659193350),(1362,6973675500414187045006),(1364,15436726319),(1365,106393515834328600525152288),(1366,128653061644312),(1367,10551893420373096783894),(1368,824255500577480846),(1369,15369650290),(1370,129758144454826),(1371,981863890114289680),(1372,15704121411),(1373,10604445729),(1374,37782289463144991374442527),(1375,8043708243427744768027),(1376,12282355881),(1378,6493974569610130817105),(1379,20771215915288153484462613428554760226),(1380,584374197137547170308611612812),(1381,66196547657538609962229900),(1382,170157800778040553344717702170278820536326),(1384,7674566196924947480712),(1385,702640713217089569),(1386,1414190210337841178),(1387,927841584031473721),(1388,1058466323049865370),(1389,1053962166686457949),(1390,15705358510),(1391,936862535235395729),(1392,1026919682966642856),(1393,10551803340134145040398),(1394,711652310518341665),(1395,927825092632322126),(1396,8043613682685285965914),(1397,837753100084912186),(1398,8154384211972057055372),(1400,83571206004825),(1401,85769960824925),(1402,927827291655610446),(1403,940939006552453628518105317402),(1404,8670996655768945795226),(1405,96718677800160054364004384),(1406,981886981669904411),(1407,32947139636549381710479394),(1408,708167595791243854139286085654),(1409,990912328639266973),(1410,8929151952371149709393),(1411,127008090218646),(1412,129207784521915),(1414,113260301246494),(1415,126454440779806),(1416,8486322025807343845518),(1417,126454038126616),(1418,128653464035358),(1421,113810192195741),(1422,32947139713105627036581922),(1423,129206576603295),(1424,1040456872140988566),(1425,8523413689380797407383),(1426,133056612319346),(1427,15705358460),(1428,15436726368),(1429,15436726396),(1430,127005338452137),(1431,128658297012282),(1432,128658296766492),(1433,128658297274458),(1434,8633724803119682150415),(1435,8486484127351483146333),(1436,11584825526706189361181),(1437,11585118260681968443421),(1438,309519768837001462063827255318),(1439,71032804604058107328569498),(1440,1089933786348986423),(1442,93469629595694),(1444,1058466322848489614),(1445,990895282651824271),(1446,96218006151318),(1447,1026941125456887965),(1448,2398324455051618361358),(1449,87421510402193),(1451,119857371389982),(1452,990894732963119137),(1453,12550627421),(1454,1089998117309563022),(1455,1062978719843836079),(1456,13825302592),(1457,1058470170803470504),(1458,113813212414094),(1459,53332555817024),(1460,94909605356646480700850202),(1461,8276094665860160089353458796740640),(1462,52174349017582079009859655311515041832),(1464,8707854109071897649292),(1465,1094496219311980698),(1466,85772107784216),(1467,8486434619096563007647),(1468,129206509420719),(1469,129208120107183),(1470,648586519216644111),(1471,4665493998454194643506903682244640),(1475,125356876357791),(1477,1425515),(1480,113260167520284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc335815113f5 0x1c1415f82c705a6 0xe5618d868700e2 0x1cdc33581510d75) (w 0x1fc421d84150846 0x8541ca82e30afe 0x12a439383990c5a 0x4743a280710d7a)) (q (w 0xe1418d86870e0a 0x2c7c39340718ede 0x1c418d86870952 0x287a038c6bd0caa) (w 0x57218dc07102a2 0x1d54256415d9216 0x1f7a1cac0e900e2 0x20d4382803b041e))) (q (q (w 0x94c15f8a9514b6 0x2443aa896b108e 0x1c9a129c071038a 0x239c20b89750202) (w 0x38c39b87bb0cd6 0x229c01480ef0042 0x1a1c08e807104a6 0x213c1014253872a)) (q (w 0x11240388b250a2b 0x1c40e28a7b00b6 0x94e1298a9904a6 0x1d1228cc2e30e09) (w 0x1f4038425384a6 0x18465a086d68b67 0x195659d880315c5 0x174a330c4230875)))) (q (q (q (w 0x12560da84950a9e 0x273a28cc20f0a31 0xabc56a81b500f6 0x454343454f8562) (w 0x174e038803b00ba 0x1d841708a910c21 0xac42b484a50aee 0x1c42aa82c7041e)) (q (w 0x1cda35dc7270e0a 0x1af62078415129a 0x1c4592818b0c21 0x184407284e28c23) (w 0x120429e47678eaa 0x10ec27a834f03b2 0x664480841504ae 0xe14330425785c2))) (q (q (w 0x18443b381c30cd6 0xb8410582570e6e 0x1fc42bb86010ba6 0x15c42b4850b0b52) (w 0x1554163820f0562 0x1a843a286bb0e0a 0x296212bc76f00e2 0x97c4e845558546)) (q (w 0x1c40e38847130a 0x184612b86ee8ba7 0x1dba330c25d1039 0xac1c146bb858e) (w 0x5b44a786ee8ecf 0x523d1c11d00e2 0x1e8c14986d71522 0x1db43d1c0710e0a))))) (q (q (q (q (w 0x1f960c580148fc7 0xdb403882251609 0x236447384908fe7 0x1c1442b82e28ff7) (w 0x1cdc28085ab0b02 0x8343fd832f0686 0x83c08e807100ba 0x1dba280c0f3054e)) (q (w 0x1fcc38288070846 0x140610785010e4e 0x2a64592805d0a29 0x1c428085158892) (w 0x145628a80708a03 0x1dbc4a985a31201 0xd0c39b8705023a 0x17410687fb065e))) (q (q (w 0x6c428a820f00e2 0x10f228ac11d04ae 0x254c2bf87f1016e 0x1c9c3f987050ede) (w 0x19ac18d864d0a2a 0x47412b81b10a02 0x11245914515841e 0x33454c8821164a)) (q (w 0x1c41ca86ef0a2a 0x724280866a8b47 0xe5437785a30636 0x5e4220450180e2) (w 0x29c36b87051026 0x49c04885010c9a 0x145406685a300ae 0x1c410783950dde)))) (q (q (q (w 0x7244124127823a 0x1c21cac071024e 0x253c3b7450190ca 0xa4413c880b0aee) (w 0x95c066889f0e0a 0x62c36b85010dde 0x82c0bc8395164a 0x1c4412805d0362)) (q (w 0xe563268127023a 0x1c1228ac5b30e6d 0x168e08e8581129e 0x47421d80871609) (w 0xe5454c85bb0d7a 0x168c14887048b67 0x168e326876f0b66 0x1d840938a9100e1))) (q (q (w 0x21622d9c727094a 0x244405827902f2 0xa442ea82a50aee 0x1934093811d00e2) (w 0x16cc36b85a30cd6 0x274a2d1c705072a 0x168c06682570362 0x168e093811d00e2)) (q (w 0x261450e859f0549 0x1bbc1298a39038e 0x2a6425287610b46 0x1c43aa83950e4e) (w 0x49c2804253824e 0x20940d88256854b 0x49c08e80711532 0x1c21cac2a50dde)))))) (q (q (q (q (q (w 0x822280c127143a 0x1c40e4807100ae 0xac4cc459f824e 0x209402e80d30e6e) (w 0x14042cf8a99072a 0xc6c33582a50dde 0x1c43aa812704a6 0x2c9402d89f881a7)) (q (w 0x1c2093c0711532 0x49e0938a9914f6 0x4743ce8a770c59 0x2dec39380d30d0e) (w 0x1842129c12700e2 0x44410488b10362 0x1a1c08e80710076 0x228c4a642a581a6))) (q (q (w 0x33c06c866b0e6e 0x91c423431b8eaa 0xc6c3778247838e 0xf8418582a5022a) (w 0x47403882530122 0x94e09380d30d0e 0x256c0f584650975 0x71c2e982051386)) (q (w 0xa9609380711472 0x3643358b3f0e6d 0xfcc15286ef019e 0x4543eb864d0f2a) (w 0x34c343811d0eaa 0xa9612986d7024e 0x16ec3b785810f45 0xc6e08e8371087a)))) (q (q (q (w 0x1d542718a4b0c65 0xc6c3b64395823a 0x22c437783950e4e 0x94c1f282a50076) (w 0x49c069868700e2 0x49c3f1876e84a7 0x2a4412987790aee 0x543b6425380e2)) (q (w 0x221428a42a584a6 0x34c343811d0526 0xec37786d70ede 0x36412b431b8eda) (w 0x82427181b10e6e 0x1a1c08e80710eaa 0x1294393812701a6 0x1c121cac2530ec2))) (q (q (w 0x111c37783950636 0x91c152812704a6 0x28740938071054a 0xc643d3412780e2) (w 0x10ec1dd835b03b6 0x144c47d806300ca 0x4543bc85b10a6a 0x19ac2e786ee83b7)) (q (w 0x1dbc1df8953048f 0xafc10787050866 0x49c038811d0a32 0x474506870484a7) (w 0x13ba152c127041e 0x1d4c38a825b09ca 0x10e41528aff0ede 0x76c1c7838d04a6))))) (q (q (q (q (w 0x15dc2d8851905ca 0x4542988779103e 0x4743a987150d42 0x11fc10780d30d0e) (w 0x92c112862d0e0a 0x1c410f822313a2 0xb4c12341db824e 0x146415f876f12a6)) (q (w 0x1c4382820f023a 0x64414f4247824e 0x24d43dd845b018e 0x1bbc2c5808b0ace) (w 0x176c335853f09fe 0x1a8416982d1058e 0x1c40f787530e2a 0x92c23f80d30d0e))) (q (q (w 0x31e32680910516 0x64603882d50b9d 0x108c07c80850189 0x34c08e866b02b2) (w 0x2160938071044a 0x1ec1dd84e509bd 0xabc27a84f104e2 0x2140c886ef0a9e)) (q (w 0x7bc38a86a1018e 0x88c4e8870508fe 0xa2c1f2803d043e 0x15e440f85290ad2) (w 0x44c057864d0122 0x10412385770ef2 0x49c03882250c5a 0x1a1c08e81db0076)))) (q (q (q (w 0x1c142c2876f01a6 0x1ec35d82ae810b 0x95c0da854b09fa 0x1c40f787150d42) (w 0x4743bc81130ad2 0x982057c0d30d0e 0x6440ac80c504d6 0x31e0698071038e)) (q (w 0x8e422d826f12ed 0x428285570b16 0x6c416182af00f6 0x31c3778257015e) (w 0x11fc0f787150d42 0x87c11189d10496 0x76c020803d0076 0x15a41f282250c5a))) (q (q (w 0x15dc3bc81130122 0x1c4382808505ca 0x1a1c08e8127041e 0x2dc326400181a6) (w 0x29c421d40018002 0xfac1f381d50a0a 0x1b5c3b689350136 0x1dbc05b864d0aaa)) (q (w 0x1de43f881130002 0x21417285770afe 0x4743a987150d42 0xf410f8705041e) (w 0x1c4112862d03b6 0x60698687024e 0x262c1c281c30e6d 0x91a01ec11d087a))))))) (q (q (q (q (q (q (w 0x1c9c01e85bb0b02 0xec02080010ede 0x1c4112862d03b6 0x609380d30d0e) (w 0x36439b83431519 0x1c40f3896b0dde 0x33409380d30d0e 0x2be439b403d8002)) (q (w 0x1d5409780d90cd6 0x1a1c08880cd041e 0x18b4382800101a6 0x1ee0938071044a) (w 0x1bbc0e387eb12d5 0x88c4e8807b010b 0x4066812700e2 0xec3ef407b807a))) (q (q (w 0x97c4e88a5b0e0a 0x71c4b582bd057e 0x34c343811d00e2 0x40668127041e) (w 0x264a01ec07b007a 0x80424884470612 0x1cdc1a184e31236 0x1bbc06780d90cd6)) (q (w 0x1a1c0388755007a 0x4066812701a6 0xc640028acc807b 0x1fc4032843d0876) (w 0x15f42bf87df0a26 0x1a843b78953058e 0x83c08e87530e2a 0x10438287f30002)))) (q (q (q (w 0x49c03882250c5a 0xf439380d30d0e 0x88c10f89d1010a 0x49c0388001019a) (w 0xc3423782028003 0x42248a99164a 0x1252000c071024e 0x249c1fe81d306a2)) (q (w 0x164a985770ffa 0x20e2000c0010e89 0x12bc247403d81d2 0x213c012818b040a) (w 0x26ba038c6ab0392 0x11243ae807b8316 0x1aaa042c6ab00e2 0x2d2c04f40af80b6))) (q (q (w 0x18f40998b731186 0x5dc14182670542 0x21640128021043e 0x19dc03886ff1582) (w 0x1aac0c5808500ae 0x1ea2057c61d015e 0x2de51e8a91047e 0x21435586ff015e)) (q (w 0x1f1408b8676815f 0x52c21e85bb072e 0x1bdc37d838b07da 0x1c1c30e802713f2) (w 0x1bfc05b82a10c7a 0x276c11f881d0122 0x82c42781e10446 0x1aac042818b015e))))) (q (q (q (q (w 0xc3402086f6815f 0x6b4053884d0cee 0x62c01d820b0346 0x1bdc0208676818f) (w 0x8fc40e89f9014e 0x82c0f080c713b6 0x1874057803b109e 0x2be04286ab0316)) (q (w 0x213c01588c516c1 0x1aac0388703009a 0xec42f04071815e 0x133a057c00109a6) (w 0x28f2063c3d1078e 0x294c15640d38456 0x278400040f9936e 0x49e20a8888823b))) (q (q (w 0x4ce2088413104d 0x1914572808716e9 0x267c0004159811e 0x68e43c80008323) (w 0x6b630c80410d91 0x75631780410e51 0x98a0edc4a90e39 0x134400041e188b2)) (q (w 0x8e60f789b28403 0x2123c3230001 0x3ac2a2424b8aba 0xc34014897484a7) (w 0x96e3af876284af 0x111c24f89ff0ed1 0xdb401487870792 0x29ea12bc2570ec6)))) (q (q (q (w 0x220415d8a2903ce 0x183c11dc2570476 0x7ac3e982f884af 0x28a411d82bb03ce) (w 0x95c59681c71102 0x16c17c8021038e 0x95e49584388477 0x97e421881f15ed)) (q (w 0x1b82130c8470025 0x12a4395871b157a 0x99e0ac863c84c7 0xaba135c1d90a79) (w 0x132a138c0d9058e 0x2db2141c93109c2 0xa7e0cc8233051a 0x1e720dec21f0379))) (q (q (w 0x2442152c38b0fee 0x228c5814319809a 0x2104000431b868a 0xae408385cc8647) (w 0xefe3c98688872b 0x21d8c3b10001 0x904000423f847e 0xff626780008483)) (q (w 0x1122221c4430001 0x13240004449897a 0xece25e83b288b3 0x21d6c3ad0001) (w 0x12f422344659186 0x11be4978000888f 0x221ac4350001 0x1f2c00044958ab2)))))) (q (q (q (q (q (w 0x133e46b80008993 0x1f9a268c9a30001 0x12f44d244df897a 0x138e4ef800089c3) (w 0x2272ca310001 0x12f451944fd938e 0x14564cd80008a03 0x228cca490001)) (q (w 0x297c000452991c2 0x14fe46a80008a6b 0x2472265c4cb0001 0x27f4000454b897a) (w 0x3d607a80008a9f 0x22aac7af0001 0x12f415c45578d6a 0x156646f80008573))) (q (q (w 0x22aec8450001 0x12f449e456793c6 0xf261e480008b0b 0xdda0d2c1a50001) (w 0x12f45ae4377897a 0x167e41680008b17 0x2da20a2c1450001 0x121400045a3897a)) (q (w 0x16ce4318000890b 0x2193c3270001 0x112c00045cf8c1a 0x17162e280008897) (w 0x22e9c8970001 0x12f404241a7834e 0x2de05b8000810b 0x2063c0c70001)))) (q (q (q (w 0x12f41ca40018506 0xe5602e87b08507 0x13841d88ab30959 0x29e2256c0e9145a) (w 0x15c52d89e9146a 0xd2a25ec1c51102 0x25dc22982ff0406 0x12f42568b8710ca)) (q (w 0xaec07e802d145a 0x71402b80e90a8a 0xaec15e8057154a 0x1bea07ec0e9038a) (w 0x231421b80290d52 0x7bc3ae88ed061a 0xd2e02b87030e12 0x876110821d02ed))) (q (q (w 0x1be432d83290e0d 0x1b7441b80eb01ba 0xf1c4d6422181fa 0xd24205840d091e) (w 0x1c2432d85af0df2 0xca60e480fd0dba 0x3fe1a480ff0815 0x10ec1c58b7b0ded)) (q (w 0x1bec07f86f9153e 0x46c19480870c3a 0x46e0e480570e12 0x287c06683cd0cb5) (w 0x1fc42b5811b0a8a 0x24413d85630abe 0x1b7438482330442 0x46e220817901fa))))) (q (q (q (q (w 0xd2c08d844314f1 0x88602b89788237 0x89a194c0dd106d 0x28c5ba813f827e) (w 0x4a45a68129143e 0x231401588248697 0xe6c42c43cd80ba 0x18ec26a888c881b)) (q (w 0x22fc198894f0de2 0xb9410782090392 0x9e440585770be2 0x2c8c02b840d02f2) (w 0x3f441b80910146 0x17f4378440d8696 0x26dc37986e30cb2 0xb840bc85771016))) (q (q (w 0x287442a820d041e 0x103407580dd004e 0x103602b80fd0696 0x103405380a3090d) (w 0x11062e382ac881b 0x56208cc8170231 0x10942784159829a 0xb62212c4d50a0e)) (q (w 0x2c436241e783ce 0x8ac1fe40b18d9a 0x1b14243819a85b3 0x1b14243894e8337) (w 0x207c27844ad8162 0x6ec53d44bd8af2 0xf4e1e984e88a8b 0x16be49687290dee)))) (q (q (q (w 0x9d21e9c29307a5 0x1bea0c1c2770306 0x4fe133813f1436 0x171e36a849f0da5) (w 0x69a2eac0ef09a1 0x15520d3c5d50a32 0xb622eac3b10f5a 0xb342c482af09a6)) (q (w 0x195c36d80b10d86 0x44c04888cb0852 0xec406680770ce6 0x10e42dd850d072e) (w 0xf9405886d10d9a 0x1b6a157c5d5081e 0xabc4698795095a 0x16ec2c083b10d86))) (q (q (w 0x2c436886cd0872 0xabe2ea840f07ca 0x1e54048819b0c71 0x1b3c20183610a6a) (w 0xe5c2c086c70d1e 0x1b3421c85bb0a46 0x103c1f280b10da2 0x251403b86730baa)) (q (w 0x19ca0cdc3b1055e 0x231c07583850682 0x11143668ad9019a 0x69c1d880b10a72) (w 0x14a404885d5081e 0x110c499419b8336 0x1adc0cd86c9034e 0x2a820cdc19b0d92)))))))) (q (q (q (q (q (q (q (w 0x69e13d82790466 0x1d1a07cc23301f1 0x6a452642af89ee 0xa4c17041a98446) (w 0xd8626a888a859b 0xcc4534841d1721 0x216c2508a228807 0x12b61c5843c883b)) (q (w 0x14a642a88c90e11 0x4a2eac9bb0e41 0x127c253875116be 0x26da2f0c45708a6) (w 0x26e40d4460d9016 0x5cc0ba84550bc2 0x6a622b845316be 0xbec1cf85e11375))) (q (q (w 0x128439042fb85fe 0x6a425d82fb0732 0x114c5af875108aa 0x12a42ea41a988ae) (w 0xbee00984a70026 0x5443f441a98352 0x36433286470d02 0x49c216806b019a)) (q (w 0xcbc1a18731082a 0x1c842458b630362 0x114c24f84a50ea2 0x276c163873f08ae) (w 0x1ba40b9817502de 0x5cc0b788290352 0x49e0c2875902ea 0x6160ba82450b3d)))) (q (q (q (w 0x15ac3a887b90559 0x8cc4db855f12f6 0x1b444aa81850a02 0x11ac0bc82fb0b5a) (w 0x115422981270e9a 0x6a437482c708ae 0x5cc0b7882913b6 0x13c3e0412782ea)) (q (w 0x5ce02d867082df 0x184c51383c10d11 0x19dc0128809070a 0x5ce02d81730026) (w 0x105c0bac7ff0875 0xa41c281050ca6 0xe0c1c0832f003e 0xf6c1d0817302b6))) (q (q (w 0xf2c0528abb0cfe 0x5ce1d5867d078e 0x5cc0c2c3991179 0x49c3da417387b6) (w 0x5ce1ed81730353 0x916027839306f9 0x21aa17dc1270f9d 0x2e2c39a8669130e)) (q (w 0x1bec13687de85ff 0x56c082886d0876 0xe1408b87790b62 0x64052809106f6) (w 0xf2c1e380210046 0xec0b9853b0756 0x261c32d426d85f6 0x4b21bec6f90df6))))) (q (q (q (q (w 0x10ea1cfc129020a 0xdf44d58215153a 0xdec0ad8385020a 0x45c13687790b62) (w 0x8400c8013073e 0x14ec052809112ea 0xf2c1d5803b02e6 0x9b61c182fb078e)) (q (w 0x2c041bec0d90b49 0x293a1cfc6230c36 0xd1c4e5442d868e 0xc942e2445384da) (w 0xbfa192c45b0b16 0x2e2c39a815b12be 0x285c29882bf1086 0x7bc1c28139007e))) (q (q (w 0x4e415e839e8273 0xa4229832504fe 0xd141a3802b003e 0x1f0419783a1085a) (w 0xf5c052826d0702 0x1e1209cc09102e6 0x1d0c3a0415b86fa 0xa4427800902e7)) (q (w 0x4e400983470056 0x614136802504da 0x7c01481048273 0x9160938244830b) (w 0x9b60098b8b1669 0x4e213fc1571075 0x215436e413987b6 0x2adc21d42ff8a52)))) (q (q (q (w 0xeb40d443258c4a 0x13da1cfc3db06fb 0x14dc21d8b67115a 0x1bec5b3843a88a7) (w 0x1b340cf86da88ab 0x114c367868f0d8e 0x16c422a821510c2 0x45c1c287790aee)) (q (w 0x1e1a0cfc03f1092 0x1e7c1c1445396f6 0x189455b83470876 0x4c424819f070a) (w 0x67c192445388a6 0x21243bc83850b62 0x2de4009419f9602 0x1ce20cfc453033e))) (q (q (w 0x178c399818d0c2e 0xec08b8531094e 0xd1c5bc83830026 0x67e1d0819f0e76) (w 0x21dc0c6888f0d19 0x10ec25385b10d06 0x2de41bd8013070a 0x67c33f8a11068e)) (q (w 0x4e404887c10742 0x19da0cfc3db073e 0x154c0cf407380e6 0xd0c3e7419f87b6) (w 0x49c1ed819f0756 0xc963b3820c833f 0x16c3b3820314f5 0x25da1bdc4491366)))))) (q (q (q (q (q (w 0xdec0c9805b0ece 0x4e61ed819f0272 0x61609481850d7d 0xf6c56e805b0649) (w 0x67c2248139135e 0xc0209cc3db06fa 0x91419d801f14e6 0x13e0938393009e)) (q (w 0x4e20c9c3db086d 0x10340c6419f814e 0x6a41d6844902e6 0x1b3437d83db068e) (w 0x26ca122c19f0272 0xc960cf8139081a 0x27c420b810b13dd 0xb8421e843b057e))) (q (q (w 0x2d12085c5770b62 0x202c13c842d02f2 0xa400f802b0216 0xde41e583c70756) (w 0x7e0938385113a 0x7c4c0842d0025 0xf6c0488449064a 0x9141ed837d0272)) (q (w 0x1fc4296843c803f 0xb94438882a8217 0xe6430c810b0afe 0x1640158381070a) (w 0x7c0cf813907b6 0x7e0cf8487048a 0x1c1c1f687a11205 0x6a41d68449090e)))) (q (q (q (w 0x18f4122809107b6 0xd1c0cf801f0d8a 0x4e441781390146 0x7c0948192803f) (w 0xfc43d9401f8272 0xf7202cc12707b2 0x2164009410b803e 0xcc57681088273)) (q (w 0x64e09383008067 0x2332122c1270f29 0x49c0bb4301824e 0xc96093877482ef) (w 0x263a19dc1271145 0x49c3d84379824e 0xdf6093895c86f7 0x26321c0c1271331))) (q (q (w 0x49c1ea4383824e 0xf2e093889c873f 0x28da1eac127120d 0x49c46543d9824e) (w 0x10b60938a40882f 0x2c8221bc1270a69 0x49c48d4453824e 0x115e093897288ab)) (q (w 0x24a1cec1270739 0x49c0654093824e 0x122e0938ae08197 0x2a2a1c9c1270725) (w 0x49c01c4501824e 0x17e093805e8073 0x2d3a294c1270c6d 0x49c3d4452d824e))))) (q (q (q (q (w 0x121609384848a6b 0x2193c127064d 0x49c05b4001824e 0xc6e093831a816f) (w 0x8721cac1270729 0x11244d74127824e 0x14ee0bc89bc843b 0xd4c0598aa30169)) (q (w 0x646222819086a7 0x4c5c584a71489 0xbac17689588aa7 0x14e400f8b068b17) (w 0x167e250870a8a73 0x2e2c29a81c51309 0x14d42a245a58482 0x17161f285388a8b))) (q (q (w 0x16940bb85451715 0xaf22a2c59f0482 0x2e2c0e2859f13b2 0x171427545458a8a) (w 0x13542c588770be2 0x1bd438b87190526 0x1c322a2c5450b3e 0x4f419b803b107a)) (q (w 0x914387839116ca 0x14e418682eb05d2 0x1e342768716866f 0x8b410b853308d2) (w 0x2d442ef87d70c3e 0xbbc34a803b00aa 0x14e41f28b8b08b6 0x1b7c19b863f0522)))) (q (q (q (w 0x8b637a859f0a8a 0x1c3c116839f06f1 0x56c3868539061a 0x4d417582e9012e) (w 0x151436f83370c7e 0x204a09ac6f50b3e 0x26f431f822d82f2 0x12dc04880a3011e)) (q (w 0xe544c0820f044a 0xc3409a8679079a 0x23e2cf86f51716 0x1574502897d03c1) (w 0x4d61d884430996 0x7860b6894f0dbd 0x162c09a8a870e19 0x7842bb87fd10ee))) (q (q (w 0x1bd438b87190526 0x23c38982eb05d2 0x4f437a41358e1e 0xc9a09ac70f026a) (w 0xbea177c4430b86 0xbbc29c4337921e 0x64c1e8814485df 0x110c21a894909fa)) (q (w 0x14e41868336828b 0x12a438583378686 0x4d4356808f0e26 0x10d620a898287a3) (w 0x91438c870f1576 0x284c1f282eb05d2 0x23c389830d0a72 0xf461e8870d021e))))))) (q (q (q (q (q (q (w 0xf4427ec4a90e15 0x1c2a09ac1350d5a 0x3f435684a905de 0x23c38981350cf2) (w 0x2bec25a82b087a3 0x28c2c0850d0362 0x124c31f85ab0646 0x1054287806b07f2)) (q (w 0x1c5c3878719058e 0x19e417582e90dea 0x110c268870d026a 0x1b7c137808f0e26) (w 0xd2c0f043d187a2 0x14e438584a90d5a 0x16042f884eb07ca 0x162c26a85e910ee))) (q (q (w 0x1bd438b87190526 0x1c4c09a867907a2 0x12c4385408f811e 0x4d625384a50d5a) (w 0xd2e17582e9150d 0xd0c3d5878f0675 0x127c38943d18762 0x23c09ac711026a)) (q (w 0xc040488340811f 0x124406684b88603 0x26ca1bec34306fa 0x2e2c38944b58886) (w 0x103c1c283008973 0x3ac46386790603 0x14b42328ad3019a 0x15d405483451096)))) (q (q (q (w 0x143e1d8870f0dea 0x1284388853f0e25 0x2ae2014c029094a 0x146401484650692) (w 0x16ca014c50f0e16 0xba40ba450f814e 0x105438c417585d6 0x187c0a781750a5b)) (q (w 0x1c3437a839d0e1e 0x1c322a2c3850052 0x174a296c0290a5a 0x4f40ac86790142) (w 0x1b1c37a852d02ea 0x566014870d011e 0x2454271823f02ed 0x1ab422180b7140a))) (q (q (w 0x1b1c25084a90e26 0x14b629c870b011e 0x14b419384970495 0x121400e81928497) (w 0x122c0f184bb08f2 0x14b426789150052 0x73200ec08f0d8e 0x8fc271881d085a)) (q (w 0x11bc1eb801d02e2 0x14b404786c7099e 0x994216401d8496 0x5c440e81cd0aae) (w 0x155c0e641e3847e 0xf3c3018237016e 0x8fc0f183d707fa 0x6ec51a417182e2))))) (q (q (q (q (w 0x5c45c580b71412 0x14b404786c7003a 0x139200ec24b0e26 0xd2c387417193ce) (w 0x1b7c3e485770ffa 0xa2c107821f02e2 0x1bd40c580b7040a 0xa4386808f0d8e)) (q (w 0x1c4c00e8b8b0e32 0x564387401d8496 0x7600e8545070a 0x1c5c04780150d8d) (w 0x213a00ec70f003a 0xf9421a40298ece 0xcdc29c870d0e32 0x2e2c25387130e22))) (q (q (w 0xbac174805d0d5a 0xa2c48986de82b3 0x28ac07e85990e32 0xe2c38886ad06ea) (w 0x56438584a50952 0xec09481530c3e 0x29c06e87c50242 0x1b1c37a82e905ce)) (q (w 0xdea0a9c70f011e 0x12a4385815982b2 0x1b1c053881d0d5a 0xa840ae4171811e) (w 0x1f9438b415d8502 0x4940a9870f02ba 0x129c35680a700ba 0x1294385808f0d8e)))) (q (q (q (w 0x115c1118ab082bb 0x1c2c356805d02ba 0x127c25284a70e26 0x1c420aec08f0d8e) (w 0x19740a3815d02e2 0x57638786f502a6 0x23c36380a702b1 0x1c6414581e082b3)) (q (w 0x1c4c35689a702e3 0x56438584a10952 0x23c36386f5014e 0x70c1be86de82b3) (w 0xffc38680ed1692 0x29c02e8821019a 0x129c389870b0d5a 0x1c44223849f094a))) (q (q (w 0x160428685a902b2 0x8ac26385e90bce 0x54c32e814702ba 0x1bd417582ed05d2) (w 0x1c3c00e808f0d8e 0x54e1628b3881db 0x566048803b06f5 0xbac174815b107a)) (q (w 0x1bd40768679027a 0x1c320adc1350e1e 0x1b7c09a815b066e 0x5761a4845482b7) (w 0x20220adc15b09f9 0x102c0ddc539064a 0x12a438580ef0686 0x23fa0adc15b026a)))))) (q (q (q (q (q (w 0x4d400e853906ee 0x56e0ad84a90e16 0xe5c4b28aaf0e15 0xd2c0ba85ab070a) (w 0x3b433c813d082a 0x24409a870f0dea 0x1eaa0bac71902b6 0x5d438683430376)) (q (w 0x56c254870b033e 0x56e09a808f0d8e 0x56e0ad81ef0971 0x112425089af0e15) (w 0x1ab40c5801d08fe 0x23c363813502b6 0x8943ce861e82eb 0x4f44d38a910122))) (q (q (w 0x1b1c37a80ed0cf2 0x5c409a870f011e 0x1bd40768679027a 0x1c4c0ad86ad0e1e) (w 0x2dec385417182ea 0x17a42c0839702e2 0xbac176822b098e 0x4d40ad86ad003a)) (q (w 0x216200ec1750e26 0x24414581c91142 0x4f400e881d147a 0x1c3c37a80ed0cf2) (w 0x1ab404786c70316 0x5d4389813502b6 0x23e1858192803b 0xc24076c3390325)))) (q (q (q (w 0x13ac26c8468826b 0xeac0c9415b89da 0x27a4440817682e3 0x11920bac1c714b6) (w 0xf1c20b419f8686 0x5c420b41c78856 0xb9444d863a82e3 0x262c2dd858110fa)) (q (w 0x262c3f084ee839b 0x52443841e1882a 0x64c19387d88293 0x78c1d683de83c7) (w 0x125c26441e3864e 0x110c0f189c30056 0x1bec4fa86f883c7 0x8de048837a8447))) (q (q (w 0x8fe08b856110c1 0x44a125c44509a1 0x2432132c2771036 0xe4c49442818642) (w 0xb9e26984f28543 0x522174c5cb08ed 0x1fd44a741498522 0x7428142eb882a)) (q (w 0xc2600e850485db 0x163217ac01d05e9 0x744134321803a 0xce600e858e864f) (w 0x13e21a5c01d0a81 0x74353437d803a 0x75e00e81d6879f 0x18121ebc01d0bad))))) (q (q (q (q (w 0x7453743ff803a 0x10d600e8a708857 0x2a1207dc01d01f5 0x7449a4457803a) (w 0x36e00e80da88df 0x1fa242c01d0f01 0x741db407f803a 0x12e600e8b6a876f)) (q (w 0x2b1a154c01d0551 0x7409944c9803a 0x109600e84248267 0x10e200ec01d06a5) (w 0x147c2d880b301ee 0x23f409585330ef2 0x3de09e8291012e 0x2702095c7870025))) (q (q (w 0x43c528435381e6 0x1236074848c899f 0x40209dc13b0549 0x9bc08d41018262) (w 0x4c61a284648237 0x4c401083450eed 0x23bc1b288c6854b 0x70a1b2c1310762)) (q (w 0x64c24a84450492 0xd14010802706ca 0x4c41d888ef054a 0xd140988021118a) (w 0x6a41e283788263 0x2b72152c30d0a72 0xc021b2c2a500b6 0x1f142038a03019e)))) (q (q (q (w 0x201c1078a1d10b2 0x2cc400981730846 0x2cbc4818a4f164e 0xf2c1d5831b0286) (w 0x1e3c054837f070a 0xc6e1b28345054a 0x265c0b5847d0935 0x5c415d82bd132a)) (q (w 0xe0400f833b0046 0x3bc4a2840b0f1e 0x7e1a282a50636 0x7c28082a5088d) (w 0x9c4bb401f8262 0x7c02d8345118a 0x4c602d83450702 0x293a0b5c42310f5))) (q (q (w 0x102c0dd84470a02 0x4c4009834508ca 0x60401f811882e3 0x4b42a983010c4a) (w 0x105c11580910152 0x66c2aa83b1018e 0x70c223852906ce 0x7c1a28501091e)) (q (w 0x9c06681310026 0x5c4075802101ca 0x2a611a827a803f 0x4c4009801f149d) (w 0xd140b88021118a 0x31e1d88408803f 0x135c11a837d064d 0x125c49f411984ee))))))))) (q (q (q (q (q (q (q (q (w 0x1e2421e412d8722 0x4c603089c5029e 0xeda0a7ca0b05c5 0x10f418a80030826) (w 0x1fc405a80b30872 0x9dc13285630a42 0x5c604b81370956 0x10e421e80030039)) (q (w 0x1fc405a81130fae 0x25c09b85210a16 0x2241be85168007 0x2cc00380750786) (w 0x1e1288137016a 0x104c189811900fd 0x1f5c21c843d0016 0x148c3bc85bb0226))) (q (q (w 0x9e412880070a3a 0x17e42b1888d09da 0x4dc04b81710006 0x2c6c310400387da) (w 0x2e0558a06800f 0x2c09480510d65 0x2aec0a681410cb6 0x2ac55d400b8156)) (q (w 0x217c2f783f4803b 0x2c5c5814d0156 0x1440038a5480a3 0x2c00984a9003a) (w 0x1e09480ab0296 0x99c0a189bf0f81 0x48c42f400b800e 0x197c0518430803b)))) (q (q (q (w 0x4a409180130952 0x1c00e814704ce 0x1452003c1290016 0xc3456f401d8886) (w 0x1e00580070732 0x2a028cb7b0025 0x89453b40758bde 0x12a4009800b0113)) (q (w 0x1e00380750752 0x2e36e813d0ce9 0x1d6345813d0e11 0xc7c094803100d9) (w 0x1f041ce87c1009a 0x2ce0e48ab48157 0x11c426a89630661 0x202c2f884ed09d6))) (q (q (w 0x117c26140b58892 0x4de04b82648233 0x41c59584a5166d 0x4de14b8136827b) (w 0x4da0a0c661134d 0x1f6c16641378466 0x11bc09941479172 0x1a943ad87f1122e)) (q (w 0x294c1594133882a 0x52e2b185710f8e 0x1bc4575891f0c75 0xdc42378116829b) (w 0x1fc44eb843b064e 0x137417241718a16 0x5c60b8857f0bf2 0x60637c80d90db9))))) (q (q (q (q (w 0x9e2055c2250155 0x9741fe41c38a76 0x27b446d423584d2 0xf6c08e4251854e) (w 0x5ec2c184c2823b 0xdec02c853882f7 0xfec2d384fa80b3 0xf841bb83e284bb)) (q (w 0x9a625483a884cf 0x146c3a042978026 0x2e00586e4854b 0x82c10681ab0915) (w 0xc064a586be8417 0x11e4185839d0659 0x1f0455d80111652 0x12a405580128627))) (q (q (w 0x109c1d487c10626 0x2aec19d8429048a 0x2ae35f8301003e 0x2a2203ac0750e91) (w 0x22c0f34127824e 0xc06018827f0212 0x1a4033831d0802 0x2b2c12281930022)) (q (w 0x4a40188025067e 0x3943e086bf1576 0x281a055c6bf0156 0x2ac33181291362) (w 0x50c051811e8627 0x2ac0948313027e 0x61a055c0ab01d6 0x242400980530952)))) (q (q (q (w 0x49409f80a30286 0x14e09f80a30252 0x4a44d0411f810e 0x14e029811f140e) (w 0x9fa08fc2fd0765 0x47c0c981c7011a 0x2aec05287c10d7e 0x9c4278a88823f)) (q (w 0x1a140f1811f0042 0xc3c1d480ab0942 0x14c55d80a5063a 0x4962508684823f) (w 0x61e02984a10751 0x78c4a3846709bd 0x9141b381870d0a 0x2aec052811f07be))) (q (q (w 0x47e18e830f00a6 0x1f0455d83f10739 0x9c45ab8506830f 0x17a443b850d0c02) (w 0xe8411984d5098a 0x71e16383df03c6 0x157c33f856b04e1 0xa4c1198a47000e)) (q (w 0x71c04883db003a 0x2c405588d10016 0xc3c0dc805300ea 0x14c08f8187063a) (w 0x47e02983a9024a 0x1f520c3c053030d 0x6c0bc8537057e 0x2c41d683c7040e)))))) (q (q (q (q (q (w 0x24c06c839d044a 0xf841ee867f109e 0x4c00381c9009a 0x128425482a50d0a) (w 0x2c55d8129094a 0x47c1d480ab11a2 0x1f0435f8031030e 0x1c3ae401b80a6)) (q (w 0x6c37d88a5023f 0x14c1cc87c08037 0x28bc29b401b8036 0x24a434241878516) (w 0xa9400d87c1093e 0x129415241c780a6 0x71e0e380530752 0x1bc03480210601))) (q (q (w 0x122434242078062 0x21dc26184a1087e 0x12ec23884e70be2 0x2c4119822507ca) (w 0x13540dd83a9134e 0x2c654481b900ea 0x6ee25084970d09 0x6c4061c0c30025)) (q (w 0x6e426a81e50952 0xea400580750f82 0x2ac29c80f5081e 0x234406c8053038e) (w 0x2ac03a800b058e 0x1c429407580a6 0x71c29c80750cfe 0x47c37d400780a6)))) (q (q (q (w 0x1e0e38539000e 0xecc10380b907bd 0x1b41128a8880eb 0x1d208fc1050042) (w 0x2ac094811f011a 0x71c29c83a90036 0x14c3e086bf0062 0x8940094075800e)) (q (w 0x47e34284a30157 0x84013806d0a7e 0x6c0948105030a 0x1f0435f8031038e) (w 0x1d603a800700a6 0x4a405c812700dd 0x71c29c83a90036 0x1d404587c10062))) (q (q (w 0x32205cc0530d7e 0x1be007806f0356 0x79c0f58b7100d9 0xc2c0c9806f02ee) (w 0x6c09480b907c2 0x1c3e08031038e 0x1afc03a808d0116 0x7a4564406f80a6)) (q (w 0x3c00881770326 0x24e4010806900da 0x1d4045808d00de 0x1afc3e08031000e) (w 0x1e00d80530252 0x1f040b7804d052d 0x78c08f402180a6 0x6141b5406f8f82))))) (q (q (q (q (w 0x1d63e086bf0062 0x6ec03a83d50161 0x2ec05e80bf00de 0x14bc034806d0752) (w 0x2c0c980310042 0xfc41f986bf0f82 0x6c0298129000e 0x14c55d81c708b6)) (q (w 0x91c0128ad0800f 0x31c232833b0022 0x1afc55d812901ce 0x422005c0070f82) (w 0x38c150803101ea 0x2a2200dc0070252 0x863e086bf0632 0x840128a5b1511))) (q (q (w 0xb5c16a83a902ee 0x1f04005801b0542 0x1c35f80e30396 0x2d642f780f48037) (w 0x2c55d801b011a 0x6e3e086bf000e 0xb40b783a9024a 0x1c3e0803101c6)) (q (w 0xb5408140218d7e 0xe4c134402d8116 0x1a40d580cb011a 0x4c0bb800f10ea) (w 0xb40df81c50046 0x1afc07187c10062 0x14e09480071576 0x6ac1c9808d0195)))) (q (q (q (w 0x3c034806706be 0x13c183819280cf 0x40c01980f5011a 0x19c0bb82d70212) (w 0xb40298021004a 0x2c07180310036 0x1afc55d80070252 0x6fc15d400b8f82)) (q (w 0x1afc00382d701c6 0x91411480368037 0x6c0bb800f0252 0x8635f87c11576) (w 0x1afc07185b70015 0x6c0bb8957000e 0x840948abb0f82 0x2aec35f80e3005a))) (q (q (w 0x21d2005c129000e 0x5dc007800b0452 0x1c09480e3005a 0x6c3e086bf1576) (w 0x2e35f87c10062 0x28c128848d0241 0x2c094813f0286 0x21c503400f800e)) (q (w 0x1c005800f02c6 0xf841cf83e2800f 0x3e10f80128017 0x1bea00dc9e90025) (w 0x10542e6402180e6 0xce24c898a805b 0x4a01bc1750025 0x98c42f404f82da))))))) (q (q (q (q (q (q (w 0x1e4439640538026 0x1a616e829e80cf 0x18ba036c20b134d 0x1be378868911d6) (w 0xcec21d80111589 0x60a039c157081e 0x50403640758a56 0x2440f1406d8316)) (q (w 0x2c605284de811b 0x110c0f1827d09c5 0xb1c45c40b9816e 0x2ee38386d90ee2) (w 0x127405ec091075d 0x24426f40bf899e 0x62c30d813b0193 0x1bb437984150112))) (q (q (w 0xabc1b940cb8dca 0x2c455541038e8e 0x34a082c36d0e92 0x15ac3bd82710516) (w 0x412069c7850a62 0x1de42d880d30112 0x32c0c580850f0a 0x32425084a90026)) (q (w 0x22625480130316 0x32645f8adb06e5 0xdb406580d90112 0x22625480130942) (w 0xb441f583e702e1 0x105443d85cd059e 0x1b0c55086f309aa 0x1b9c34886dd0de2)))) (q (q (q (w 0x1d2065c45b0dca 0x158c17289b7032e 0xb0c16081330afe 0x8cc149814704ca) (w 0x1054352875b0db6 0x41606c84a906e6 0x1b34084c2c7028d 0x41606c81050e92)) (q (w 0x1c2408fc41506e5 0x40c08281258df6 0x116c04480cb01b2 0x2f40694089800e) (w 0xcc405ec0d9058e 0x4c03880b914ba 0x9fc01880928197 0x24409d861b009a))) (q (q (w 0xc31d80f503c6 0xdcc08080cd099e 0x1b0c55086f3082a 0x1b9c34886f10dda) (w 0x32c00984a10dca 0xc61b684a90112 0x136366811f0db5 0x5e40f1811d0a29)) (q (w 0x36404684431032 0xdb406440938526 0x24c09240c98942 0x364081804d0192) (w 0x12a404480cb0062 0x894548403186da 0xc60038030809b 0x190c4f8829d05e1))))) (q (q (q (q (w 0xec10640898e72 0x83c04881c90fbe 0x62c5748a91134e 0x109407980be8127) (w 0xfbc1f48779103e 0x253c40785770af2 0x24c3218089053a 0x6f439d84d5058e)) (q (w 0x1ce4371872f0316 0x75c21a84248127 0xc5c1dd881f06a6 0x21ec2bc809d028e) (w 0x2cf416383d3101e 0xa4c39d84d515f6 0x1cbc34c80930d96 0x234205fc7390dc6))) (q (q (w 0x47400e40c9821e 0x202c13c81e302f2 0xb34149808d0aee 0x1cec05c82c70d96) (w 0x1f4439c80c9017e 0x4c01886e30df2 0x1e1200ec36d0952 0x2bec395403182b2)) (q (w 0x1bdc37087290d92 0x2c60588ae6817f 0x1bb403dc07b1715 0x63c13640c98892) (w 0x51c36440cb8076 0x1cac02982c7017a 0x1bdc370810d0e52 0xd3429e4053821e)))) (q (q (q (w 0xb3c078829b048a 0x105417981dd0b9a 0x14e41f286e503c2 0x135423f86f10d22) (w 0x1b7437980c90de2 0x4a064c01d00a6 0x23ea05ecabd017a 0x21241c2839916fa)) (q (w 0x3645bd8013157a 0x34e29c83e5061a 0x34e06980bd0e91 0x1c2453685ef0c39) (w 0xf9406980850df6 0x2f43b540d38a72 0x34c224807b0e06 0x1ee00e80530192))) (q (q (w 0x14e41f2802d0dc9 0x2a8437984d50de2 0x1ec00e80530de2 0x142c01887be805b) (w 0xc606c80bb0ae2 0xfc412283cb11b9 0x18f2069c6510193 0x4dc06981090192)) (q (w 0x32629c830d002e 0x2d614980b50f8d 0x139c01d87b70bf5 0x1c2431e84d500b2) (w 0x258c0bc8471016a 0x11241198137135e 0x14e406483e5002e 0x1ec01680d90062)))))) (q (q (q (q (q (w 0x1caa016c01d00a6 0x1c72018c6f7017a 0x234392825f020e 0x24b405f877b0af2) (w 0x43439582c70062 0x7408786f70dc2 0x16c0144031805a 0x1bb41868b8b0053)) (q (w 0x14e016803105de 0x23fc04888f910d1 0x17741c283cb075a 0x4c29c83e501b2) (w 0xc4177830d0052 0x12ea029c053005a 0x11c41e582fb06c6 0x13b41f88245041e))) (q (q (w 0x16043c6863b05ca 0x9542dd85b50006 0x1a4437383e51316 0x1bcc3618aa10dca) (w 0x1d2202dc6dd0de2 0x23fc04888f90ef6 0xf2c12283ad090e 0xf942ee83850722)) (q (w 0xd0203dc0d90a72 0x10541d0838512da 0xf9437d82230bba 0x1ec38480d90a72) (w 0xb429c830d00b6 0x872016c0530062 0x2372018c18b0126 0x16412283f100be)))) (q (q (q (w 0x14e4186872d0112 0x14e37182c7021e 0x14c02dcb8b0e69 0xa2018c73b0062) (w 0x14e38d8029861a 0xc402982ef00b5 0xb437c801d0e36 0xb1c2e282f08063)) (q (w 0xf942de872c80a7 0x2bec2bf87f10a72 0x1ce401886cb0e76 0xb438d86e30df2) (w 0x4d200ec007003a 0x1b4009402d876a 0x16e0c584de8063 0xd242078573091d))) (q (q (w 0x10ea011c023129a 0xe7202fc3870842 0x55c01a8a8f1596 0x18243f88072806b) (w 0x6600c8023129a 0x31422a833d0489 0x10f2008c08b0022 0x1de405285b115d6)) (q (w 0x1041c58091022e 0x134370861b00b6 0x1b8437284a90026 0x245c0eb84348047) (w 0x10ec30a86270226 0x11c02087790fe2 0x1f7c2bb857f06e2 0x2ca02dc2c712a6))))) (q (q (q (q (w 0x1b60c58859095e 0x7fc2df800d05d9 0x131426082ab02ca 0x103c039c4090742) (w 0x154443b881f0a0e 0x15dc2bc80cd01aa 0xb1c3e68783142e 0x188410a82b90e56)) (q (w 0x12a402186970e52 0x116c087806d0026 0x10e011801d08fe 0x354039406d809a) (w 0x11fc08a87df019a 0x15dc43b85510ef2 0x59448c407385c6 0x75c2e085a100f7))) (q (q (w 0x1cc02281fb0562 0x207c279840f083e 0x15dc2bc856910ee 0xb1c23f83f705c6) (w 0x13cc0ef8b1c808b 0x1de440f857709e2 0x4406040738a62 0x55c00c8035149a)) (q (w 0x24141458641035e 0x24410782c7129e 0x13cc1188b1c8023 0x15a440f82ad09e2) (w 0x272400885770af2 0x1cc08a8117019a 0x84c10881f703e2 0xae439582c7008a)))) (q (q (q (w 0x12a434b87290e3a 0x8c021806d0026 0x7423f845b021e 0xdd419788048023) (w 0x16543f883030876 0x2442bb857f07c2 0x13a200cc86105ca 0x1324234843b0f2e)) (q (w 0x8e3cd83eb059e 0x10e23b842b0b91 0x86401183d310f6 0xf941f58019042e) (w 0x116c37984d50f36 0x1bc434886e7003a 0xe2c0208aa10d86 0x4430d86e50dc2))) (q (q (w 0x1b604e82ec8033 0x17c28881d1005d 0x1fc423782ad00c6 0x15f42bf85690a26) (w 0xb1c4a987df0aee 0x1dc4119838b025e 0x1a8c36c862f03aa 0x18c1ad843a805f)) (q (w 0x75c28987f10672 0x15f42bf83eb07ce 0x21841728131013a 0x18c44e282930f16) (w 0x18e36d86a50eb6 0xc842ce85bf00f5 0x107c227807b85ea 0x141c278805f122e)))))))) (q (q (q (q (q (q (w 0x15fc43b881f0fe2 0x13544a985770af2 0x16a031c063058e 0x6b443781090222) (w 0xbe087802f00c6 0x2cf42c380d500d9 0x1b24496872b0212 0xbc34b872900b7)) (q (w 0xbe00e83f708b6 0x13fc285846f0551 0x85c034828d0ae2 0xbb42a640638432) (w 0x274044c1b500db 0x18c59e87dd0117 0x8cc10b806f01aa 0x1b6431781d50ee2))) (q (q (w 0x18e08787570d46 0x1524541887f0305 0x274046c2ed00df 0x85c10c88f10136) (w 0x1d6c31882330526 0x24e22d86db0d4a 0x5a059c33b1299 0x10ac03740b58022)) (q (w 0x67418b8161039e 0x1f74178887b089a 0x2d4119829307a6 0x116c04982c709aa) (w 0x4400c802f00c6 0x44459e406f88fe 0x6b443782930212 0xbc031810f00de)))) (q (q (q (w 0x1be23f80110032 0x18c037869700b5 0x4423f845b005e 0x207c212402f8032) (w 0x16e2bc83bb062e 0x1954178887b07a6 0xb1c26a823315f6 0x1d2436685370082)) (q (w 0x1cf43a3871d0c4a 0x1cac10a80448083 0x12a434b86210572 0x116c00c8041005e) (w 0x66008801d07ee 0x17c48b83e700f5 0x21dc3c687f109d6 0xb942bb857b0afe))) (q (q (w 0x1b9c00e83f708b6 0x1bc426a86e50dc2 0xfdc16980da805f 0x10a020c6f30d22) (w 0x21ec1e983eb033a 0x10ea021c4d505e2 0xdc41848045886a 0x27448b8041022a)) (q (w 0x203429985b50136 0x6740cb84e90f1a 0x1a4437380610436 0x12a437982d1059e) (w 0x1bcc26a802f0086 0x1bc43618aa10dca 0x11fc22d86e70dc2 0xbe00c8011003a))))) (q (q (q (q (w 0x11c1c4830506e9 0x5942df82ed0856 0x102c1d0832f098e 0x10623f840f0812) (w 0xef40e9838907fd 0x20cc27989270876 0x1fc4156805f0082 0x15a42ca8877103e)) (q (w 0x15e42bf80cd01aa 0x11fc4a9814f0aee 0x13d2031c2c70466 0x179430081d90082) (w 0x15b42b4821b0b2e 0x664034828d0ade 0x334163823308fe 0x73c045404181aa))) (q (q (w 0x35402087dd167a 0x106031823308fe 0x168420f8165074d 0x26c184843b0b82) (w 0x454089804706e2 0x15b428587f10bca 0xfdc02080bb0ae2 0x1dc4351875708fe)) (q (w 0x1ca425486d90466 0xdc40eb80448083 0xa040594045808e 0x54c0bc80910cde) (w 0x202c2b487c7148e 0xa4c11982e50aee 0x20a42078a92808f 0xec1b880350876)))) (q (q (q (w 0xc2c0ae403582ae 0xd4478809107c2 0x245c0ad83e515e2 0x158c40587f10be2) (w 0x86c0ca8197136e 0x116c15f82c30582 0x1a94149823300c2 0x33c33780cd0eb6)) (q (w 0x65c0e7808c806b 0x1f1c52382ad001a 0xb342bb880b0ad2 0x11fc22d80d5006a) (w 0x1d6c35282930466 0x15ac04485a2806b 0x86c0cb89b70abe 0xb0c160809b013a))) (q (q (w 0x11c01a814704ca 0x18423f86a50eb6 0x10d201ac2930466 0xfac22680478612) (w 0x21ec06a8161013a 0x1f7459e82f107a6 0x1be16384d50212 0x5c1198293006a)) (q (w 0x18401780410952 0x116c00e80110032 0xfac2108080806b 0xbc443d809d09f6) (w 0xb1c0848b3d10ee 0xae439585770466 0x1a5c05f86c9125a 0x116c02080350e3e)))))) (q (q (q (w 0x4400c802f00c2 0x33c02d4019803a 0x2bec17883d310f6 0x14dc16384d50212) (w 0x1cf43a387490d9a 0xfdc008802f0032 0x51400e4011803a 0x2e400940118022)) (q (w 0x7400f80108033 0x17a42b281a68023 0x11b4261809102f2 0x250c185843f07c2) (w 0x196c19d847907e6 0x1a4c38484d501f6 0x1b7436282330dfa 0x3ec4a6865a805f))) (q (w 0x1a4c00e802f0e12 0x1b1411987070dfa 0x217404280210dba 0x51400886fb021e) (w 0x1c00e801f003a 0x23 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1058472920119418994),(1,164713282907300581937537245383196120678425),(2,170158797597620390137328398109107162447898),(3,33),(4,126456119378017),(5,113812742258830),(7,11879686190),(8,129208119935007),(9,1425454),(10,126456119107681),(11,1490998),(12,8671010148424275083310),(13,842268248410013742),(14,127008224264223),(15,1794255),(16,8670789456647290773568),(17,766338323979404698059998567592840815534500389121257914400),(20,127007486042287),(22,8671010159970490048597),(24,1040432129304018990),(25,309514329630174497402702463008),(27,1058448727105191982),(28,6899906540717217235110),(30,102816619421760),(33,1393961290683475173367363515274674768311623712),(34,3925101312742167678801309775330626084567998479),(35,309515236545922659103847628806),(38,127005875363985),(39,96722736381093845670412320),(40,129208120107054),(41,4685749163403196508338317940949024),(44,127007485796494),(47,12987070831176561827872),(49,1440709695088790139687676128870689772489472016629585149983),(51,981886979790856219),(52,52174531574135881825906638357912756270),(53,4464548965583463874585),(54,164379270201350),(55,170161290366622763019049973095176048214047),(56,127005874454574),(57,390664928867130291536367067595805743661088),(58,421967084667289578646179748031015021772834),(59,12215115830),(62,129207784661167),(63,4206118886174890352646),(64,247616118444883924500303011846),(67,10671595665),(71,127007821758663),(79,579421832443488121039536513038),(84,11437499269896189689875),(85,11879456814),(87,94908794393493469892411451),(88,510087517988444745259331297358),(91,1040432681274695794),(93,11585374999400195514394),(95,11806844050964147191840),(97,11409694766),(99,120960977158258),(101,8634008580482264195087),(105,8670947109575370702872),(118,1058462474557808840),(123,240186966387719739778397323289),(124,6369444191570174390306302847287351),(126,12550791327),(127,71032472341964206673969294),(131,981897974974750798),(132,309521584070432314625576140826),(133,118761148956823),(140,111829918476949987696984103),(141,8523183979404072509472),(145,96218006151313),(149,1035941726299537454),(150,15772278989),(152,510068776465049429567603081233),(156,11812519982),(158,1035947774887862365),(160,1040432131384664214),(163,299616248522722925113529073690),(164,11806208971389616201745),(165,8681307118151712408278467210526746),(166,460559638075388343017011601440),(178,194620672491619),(180,14905419600110310195234),(181,309520072249075010235386822685),(185,15705358432),(187,12081004712),(189,276895188119542529707702894009510433681369394770706466),(192,981886977643372571),(193,767611684168065468537604784168),(195,97866803314745),(198,1040455772025569454),(200,1053968771340189810),(201,14228750536),(205,120408737988662),(207,1058466322848104562),(208,129207382007967),(209,1032479775902164654429017956383),(210,842273745968218226),(212,14228775110),(217,8633913962000344662043),(219,1342130966965354539),(225,93700311349829279406284822),(230,30908242676918713102727459530913218592),(235,15089702383366206349318),(237,13825212463),(239,11806479223652350337056),(241,129208119640178),(242,37783211921946417352228890),(246,1058448728380383377),(249,3288653839),(256,124258908258418),(257,1040455772629549233),(269,247603725700719154157431570448),(272,1058472368484507807),(275,1277980),(278,50475051293364720217825302),(282,115461137539186),(283,127007485706263),(284,1040455772629549103),(285,102816082419832),(287,160949132097927575430135726094),(288,102816485367922),(289,129207784399021),(290,14564294809),(292,129206643671210),(293,8634112174819372351602),(294,15772016795),(295,2312442301262406305528384630046738),(297,120408268603551),(298,4612122915974116999197),(299,12987453666283154538528),(300,19647221536763092773609498),(301,15705358456),(302,309521584070553929409513275418),(304,1058448728715903022),(306,16926990841650492131721238),(307,119860056211571),(309,32947139636544433706827810),(312,94905288935630121780789279),(321,4422075361466498960470792552775712),(327,14020088509750865256508),(346,510079051633395754579089604622),(348,113257550340174),(358,11806461178467179749408),(364,134154512384051),(365,129206173671594),(371,1711502556964552764),(372,1837526379173314600),(373,309514329630138468605683499040),(374,222653386473478),(377,37783211944481459865616416),(380,15705161848),(383,12483526717),(388,224852409729030),(400,1824012830304206920),(401,1062978720179241074),(402,14832836817),(403,1747451636638908488),(404,96217939026070),(405,126456051449903),(408,15705161852),(409,120409074057391),(410,1486246156383649867),(411,129208120205519),(412,1837523629186318408),(421,1769969634775760968),(427,309514329630138465305336471574),(430,15705358542),(432,13873000950870357991480),(436,309521584070553912365539541018),(441,29319845736435318991872026),(449,1040451924539949206),(458,1040445325121413270),(459,3547423),(461,127008761061542),(472,14698569842),(476,7018003432872599576237763172302874),(479,711652310518538270),(480,36573585072016539659739153),(484,102816619053134),(485,14228791503),(486,1040445325188653215),(487,14942272545964605792262),(488,1058466322848129138),(489,36574286156377732552253472),(491,299613227610234533879222730786),(492,842273747646120104),(510,134154512908402),(511,4021867635813772754988),(513,1053955572972101723),(518,571996608915730494711707213879),(526,1053955572971872317),(534,8523238036351483216022),(535,27808651527870649867649046),(539,120406859235442),(544,37783211994004011390222378),(545,129208120270962),(547,15436898419),(548,15705333875),(549,69823804848835749483831410),(553,127007485845654),(554,986399382491603098),(555,14942074387581001416719),(556,124808731189362),(562,120410080493682),(567,1751930493898842135),(578,7707625169460216035147098670899272),(579,12215058489),(598,12986944725439192760337),(600,15772278959),(601,113808983597131),(602,8671010159969080557682),(604,1010265462141132823407404638240),(606,1445724207648178236),(607,517286689366230118061172669833153459150879),(613,1099007517198532722),(614,11812429870),(623,837770147146154099),(624,842273197621723251),(635,119854821285981),(637,13651153631026661179442),(639,14315123789751604543522),(643,14020088512500852293692),(644,3449143),(645,3514655),(646,3547451),(647,120408805466226),(649,3481873),(652,14698242162),(658,96768164479022),(659,3579078226246335963158),(666,12081045679),(668,15503917263),(673,1765469334891249710),(675,708154901664426648692720926751),(677,1035947774888296563),(679,120408335835250),(680,3383599),(681,95668115750942),(682,120960977551474),(684,842273747041992818),(685,15705161775),(690,3547447),(691,1058473471284396146),(692,3383611),(693,3416379),(704,3547457),(706,8670811987840037240947),(708,37783211944482009621430304),(712,3187019),(713,32947139645564276338475014),(717,128658296782878),(721,94904919883651758474739738),(724,3514715),(726,1044962122311065775),(727,62266394847470969388761120),(729,120407194779762),(731,842273197286178931),(732,8523418198480466337951),(738,15503843417),(739,128658296979510),(742,36574286124867380446691360),(743,129208119681138),(744,129205234262173),(745,117108257243250),(748,14093590551),(749,123617277192009961460531234),(757,129206576603278),(758,32040223802814887383883816),(759,15772278929),(762,15771983918),(763,1445719259778662482),(766,309521584070549411513952895005),(767,3732416480631746550397719739105311),(774,15237528551280588808230),(775,15436726392),(794,711652308370792478),(855,11585253399457786454071),(856,309521584070576447408052830240),(860,15436021807),(863,10604478497),(864,128656686366774),(942,15705161792),(953,129208053096635),(956,3383583),(958,19647258430245742634549270),(959,126454038577241),(965,19647110820264355939172366),(966,3449209),(967,13893189833),(972,122105197422654854925770786),(973,36574286124865180886564896),(978,2892091),(990,126456319918127),(991,10551947470165694996494),(992,10604380193),(993,10067058771),(994,100615985512590),(995,11437526296992653131814),(998,96718677547955175890878481),(1000,128657491869786),(1005,2629947),(1012,932341340871843994),(1014,87420771991598),(1015,2535585955985303143781221217329166),(1016,3514721),(1020,309520072249192106574746091552),(1022,3383643),(1024,113261911916591),(1027,29319845686888028321480733),(1029,3383607),(1031,36574286084320138514333728),(1032,2629943),(1033,19647073926779507122053142),(1034,11437526317883373985814),(1039,3416445),(1040,932341340804694166),(1051,96217939001494),(1057,3416411),(1060,13960339654),(1064,126457662914590),(1065,128656686170142),(1068,11812593830),(1070,13824950319),(1072,19647110820264355939139598),(1075,113812004274351),(1076,15704260655),(1081,544759813427198308464242081834),(1083,3383667),(1085,37783211921949166198521888),(1086,309514329630174497402702397472),(1088,102816485294234),(1089,102816753819802),(1091,118761349963929),(1095,86869271273502),(1096,128649974456375),(1097,819742001720664094),(1098,83567246254135),(1100,129758144356527),(1106,15436726336),(1107,15772434587),(1108,11474271174598773309472),(1109,15772434575),(1113,11843354666614263267366),(1115,96218677321870),(1116,11585073225236054728730),(1117,927808051544481870),(1119,15705161824),(1120,118761148981398),(1122,127007486197902),(1127,936862535503962271),(1137,1666456664415027250),(1138,14020088505352482938909),(1140,27808651491856696322809878),(1142,114363102314671),(1146,32342344752912628957028366),(1147,134702725243050),(1151,127007687565462),(1152,12765709902292852490266),(1153,15705358400),(1163,12987052816778052313120),(1168,1855551773738893404),(1169,113810125045910),(1170,113811735699610),(1174,113261912113209),(1177,126456051654710),(1179,126457663111222),(1181,12765561280205473407007),(1191,11806479192865622130720),(1193,11806479192865622065184),(1200,932332544577454225),(1201,127558852821199),(1203,15435563055),(1207,15436054575),(1208,1589803657770450986),(1211,1035927981598785678),(1213,126035128903319903525101618),(1215,309521584070535900715809177632),(1216,936862535235526815),(1220,96218677100583),(1221,12987070831177367224352),(1224,37783211921949165929889821),(1230,126457931743382),(1235,1040432681274695830),(1236,1058472916629209118),(1242,7708093146764150929878369727389722),(1243,11437499272096421175334),(1247,10671595673),(1250,927820696397815889),(1252,7600896314770914394139),(1253,15703998511),(1257,96768768688283),(1258,129205234262175),(1260,13892968603),(1262,15705161902),(1266,126458468614234),(1267,8375664084311025746090),(1273,126457663143994),(1275,648584323549241423),(1280,810745251451093022),(1284,12416573609),(1287,8043600154838469697559),(1288,981871586695684126),(1289,129206509478086),(1296,11806735945873540644896),(1297,927827290380312637),(1309,129207314825403),(1310,1040432681274720431),(1311,15435825199),(1315,11437499272096421175318),(1319,15705358383),(1323,927827290380279867),(1326,128656686399546),(1328,129207784317098),(1329,777516413555760094553181634604),(1330,2398328957001978265617),(1331,15436210240),(1333,100066161795102),(1338,1666447868389384290),(1340,15772434607),(1342,2535600816706162261670369016897568),(1343,1058460275534569614),(1360,102266795671609),(1364,15436726319),(1365,106393515834328600525152288),(1366,128653061644312),(1374,37782289463144991374442527),(1375,8043708243427744768027),(1386,1414190210337841178),(1387,927841584031473721),(1388,1058466323049865370),(1389,1053962166686457949),(1391,936862535235395729),(1395,927825092632322126),(1397,837753100084912186),(1400,83571206004825),(1401,85769960824925),(1402,927827291655610446),(1405,96718677800160054364004384),(1406,981886981669904411),(1412,129207784521915),(1414,113260301246494),(1415,126454440779806),(1416,8486322025807343845518),(1417,126454038126616),(1418,128653464035358),(1421,113810192195741),(1423,129206576603295),(1427,15705358460),(1428,15436726368),(1429,15436726396),(1430,127005338452137),(1431,128658297012282),(1432,128658296766492),(1433,128658297274458),(1438,309519768837001462063827255318),(1442,93469629595694),(1449,87421510402193),(1451,119857371389982),(1453,12550627421),(1467,8486434619096563007647),(1471,4665493998454194643506903682244640)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x245c20f81d907fd 0x254c28384f100be 0x17e42c0881f0fe2 0x135416385fb0be6) (w 0x269c052864a805f 0xbc274828b053a 0x11242d684710942 0x8ac4bd402f89aa)) (q (w 0x139c14585f3147a 0xbc39280b112fe 0x11c419882c709aa 0xbe422485ad0316) (w 0xbe2ad801314ba 0xd63a7869f008d 0x8cc149806f0661 0x22fc52e802f0d82))) (q (q (w 0xbe003801105f2 0x245c19c83e70971 0xbc3ae404180be 0xbe00e801f0022) (w 0x7400f801105f1 0x16e0088a5c808f 0x8d40bb821f10b1 0x4c05b818b1412)) (q (w 0x741d880110ab6 0x134009405f805e 0x75c04e8116809b 0x26c1844045808a) (w 0x104022877d013a 0x128448b874f0d3e 0x15dc3bc82c70526 0x10657d857f0fe2)))) (q (q (q (w 0x2bd4472848304b1 0x116087865f1392 0x1464012898904f1 0x39423284370122) (w 0x207c0208725008a 0x2bec2bb85791016 0x16c0cd82930662 0x11c0178011003a)) (q (w 0x22fc00889dd00be 0x7400f80070022 0x134c16c8276805f 0xf9447f84eb0122) (w 0x1d72020c5390762 0x7400f802f0022 0xbe20780ae803b 0x1e2c285820f0295))) (q (q (w 0x5f42f640458f7e 0x202c2b487c70566 0x3641498044808f 0x16e13584f0808b) (w 0x160400a8933017d 0x141c43d860b0526 0x2cac163860f09aa 0x54594405f93e6)) (q (w 0x18c149804280c3 0x12943a5869d0da6 0x202c3e34043858e 0x16bc2bb823308c2) (w 0x10c05f87230d92 0xb1c02f813d00c2 0x2cac3078b2909aa 0x22021c01d13e6))))) (q (q (q (q (w 0x254c1078209004e 0x207c25f827080bf 0x15dc2bc85690ffa 0xd3c1dc4063858e) (w 0x262c21d828f0622 0x16a43f886011276 0x17c05d85710ad2 0x3643f7803b00c6)) (q (w 0xdb400e873909ee 0x7c3788771058e 0x743b184a70026 0x176413c405f88fe) (w 0xfe427483a108c2 0x16d42b287fd0f1a 0x10ec1a885bb0b62 0xf9c277848507fe))) (q (q (w 0x1be20a85cd07d6 0x11d41eb838d0435 0x1fc43c6843b09d2 0x129c03786090c0e) (w 0x1be20a85cd07ce 0x207c3f884850875 0x1bc17285790afe 0xb3c16883e707d6)) (q (w 0x1b0c550887b0b9a 0x1a443738415002a 0x1b8a037c6eb09aa 0x1bcc037807b803e) (w 0x10c02f847f003a 0x1140f987c680df 0x6c42d1856d0a12 0x17b2022c2330922)))) (q (q (q (w 0x14343e385a3032e 0xb0c16082330aca 0xcbc0224085828e 0x11fc04285ab1276) (w 0x11c2bb40458026 0x2c42023c29305ca 0x65410c863100aa 0x13b41f5832102d2)) (q (w 0x17ec209841107ae 0x11c1078085008a 0xa4c0a382c10586 0x4c00a86db0466) (w 0x2bf43ad86a5094e 0x74223873b0eca 0x1bc021805f08fe 0x77c14d85ec808b))) (q (q (w 0x18c43d86cf039e 0x10543fc810903ca 0x11e16384d501b2 0xf4c2bb84610c19) (w 0x1ccc365829315f6 0x11a02ac2c709aa 0x11400a8055157a 0x10c02f847f003a)) (q (w 0x1e3c22a404580de 0x10c00f8044808f 0xe5c1078546808b 0x79430581b1000a) (w 0x4c16384d50a0e 0x15a4300805a800b 0x61c11585ff04e2 0xa6414582c70d36)))))) (q (q (q (q (q (w 0x1d1c14e86450536 0x1b34002841b09aa 0x129c39680670212 0x1d1c3a4801d0e82) (w 0x15623f80450dca 0x13a456a847307fd 0x15a440f878d09e2 0x253c2bb85790af6)) (q (w 0x1420d841900aa 0x135423f872d00ce 0x1b943a482c70e8e 0x740228741094e) (w 0x2c9c002c043003e 0x1412d4043803a 0x25ec01a4045803a 0x15e406a8317013a))) (q (q (w 0xf4c4bf8b3d10f6 0x8cc1498afb0212 0x11426a80150b8e 0x145978043058e) (w 0x740028173003a 0xd625e82e0800b 0x196a021c0050e11 0x6040678343008e)) (q (w 0x240c45286dd019a 0x164a022c005003a 0x44c48084ef013a 0x21dc1cb85a90c02) (w 0x11e20a85e90bce 0x13a402ac2950bd9 0x14cc2b5878d0566 0x6c44bb405b8a62)))) (q (q (q (w 0x13bc305850d0566 0xc44242405f882a 0xaca031c43b0872 0x159428689b700aa) (w 0xda416582c90b76 0xffa02ac4150466 0x10ec21c83550622 0x45401d805f00aa)) (q (w 0x130c231845d00b6 0xb2c1d283a3008e 0x8cc1b4825d0592 0x1a4c20a80150d8a) (w 0x127c26a86dd0dfa 0x1c042538013094a 0x103c2b48920808f 0x1b1411988730566))) (q (q (w 0x12240d88493002a 0x11c37c83430922 0x135436e8447008a 0x240c45287070086) (w 0x1437d801d000a 0x10e0be87c6800b 0x18ec57580f70005 0x11637886910dce)) (q (w 0x11e40a824f04ed 0x11bc03f804309fd 0x10e06b8047013a 0x156228844f09e1) (w 0x17aa02dc0150dc9 0x45c21d803b070a 0x17e20a850b0fe2 0xb840ef82d10085))))) (q (q (q (q (w 0x2cba021c57f0ac6 0xfe202fc9f300be 0xf7c19383a1069e 0xfac1f3809108de) (w 0x262c02f843b07ca 0x1a4437386e5082a 0x16a4378805b0d86 0x1b9c37180430fe2)) (q (w 0x1bac02d86c30d22 0x10e4f9801f0de2 0xb440418509008d 0x1df4132842f0a66) (w 0x1f0c4c540478226 0x1de442185b107f6 0x3b202fc4150a62 0xec005837f060e))) (q (q (w 0x174c1e5805f022a 0x11420a80470122 0x1b9437886910dce 0x16c55080430d86) (w 0x1bc44f98b2f0dd6 0x1ec00e80050de6 0x24b2021c01d13e6 0x2c9a022c2931266)) (q (w 0x129c0098b2b0962 0x2fa023c01d0eca 0xb1c00a81a30af2 0x3641b9860f000a) (w 0x7409e804313ca 0x16e00e8b29008e 0x2dfa02fca7f0325 0x23040c94067894e)))) (q (q (q (w 0x12c4009406f848a 0x17a03fc10f00ce 0x17e2e983070796 0x74021807f008d) (w 0x68c2bc405b80b6 0x5cc00a85c715f6 0x7402d825b1666 0x10c02382c7000a)) (q (w 0x1fe00f860e80b7 0x31c1fe840f05cd 0x1df413b80cd0456 0x2444ce40838762) (w 0xb1c1d8819b0106 0x15e440f85771016 0x1fc0308045129e 0x14021804700b6))) (q (q (w 0x10e02d801f003a 0x12cc47440458e12 0x18f2023c41506ae 0x24404b800b00be) (w 0x543628a67008e 0x1bec37c86dd114a 0x10c00e8707008a 0x740218903000a)) (q (w 0x10c00f88a4800b 0x160038005003a 0x4a005c4330909 0xeac047401d8a9e) (w 0x4a021c3df07c2 0x914021404580fa 0x914085806e8087 0x2dda023c193060e))))))) (q (q (q (q (q (q (w 0x18a013c7e9004e 0x238c453405b87ce 0xd24202840b0742 0xf9429c877e80bf) (w 0x1be467801280c7 0x13a203eca790025 0x8cc26a89b70232 0x20e102801280ff)) (q (w 0x4a042c1c50025 0x15c00940898316 0x17602e801280af 0x4a045c8670025) (w 0x23b4009408d916e 0x24e2708012811f 0x4a057c1ef0319 0x274c00940b19402))) (q (q (w 0x2d641080128167 0x4a05cc9d90025 0x279c00940bd9302 0x31641b80128183) (w 0x4a064c24d0025 0xccc00940cf965a 0x35e51e801281ab 0x4a01cc0390025)) (q (w 0x226400940d98a6a 0x3960f7844a81b7 0x4a076c1230025 0x2dc00940f18476) (w 0x3ce07c8012816f 0x4a07ac3950025 0x46c00940f7881a 0x3ee110801281f3)))) (q (q (q (w 0x4a07ec0fd0025 0x7bc2a941018652 0x4161e680128207 0x4a085c1ef0969) (w 0x7bc065410d8282 0x9e01380128197 0x4a014c0290025 0x124c220401384a6)) (q (w 0xd0c24884890362 0x2d5c003887a821f 0x36a088c68b058e 0x15e440f84f50926) (w 0xb1c535894f00ce 0x7c5ab80070cee 0x214400286750d16 0x2c6a033c00504de))) (q (q (w 0x9bc07d40db82a2 0x174c023411980ce 0x3ee25380fa808f 0x1c0408dc06704de) (w 0x43c1478732823b 0x111c11984d500fe 0x33420789b480ff 0xf440cf85550cce)) (q (w 0x28c023410f8686 0x43c399898b0efe 0x1fc4253807f025a 0x15a443b881f0f1a) (w 0x15e42bd857f1016 0x1ef457d82c70aee 0xa4c033811912de 0x2aa408c407f823a))))) (q (q (q (q (w 0x3ec3a0407f80fe 0x1c033826f00fe 0x19c08d876280cf 0x15a435780b480cf) (w 0x253c59e85770122 0x554076407f858e 0xab43ed82de816b 0x2d1429281b1041e)) (q (w 0x3ee447811081db 0x224c2e2897f0d15 0x19dc33a826f0d12 0x17a087c0670022) (w 0x15dc43d8877081e 0x223c07d8afb058e 0x9bc34488930d16 0x17e00382330cee))) (q (q (w 0x15340c1816714c5 0x19d207dc2ed0a92 0x17e033801100be 0xe2c371801f0dc1) (w 0x2bac0a6879b082a 0x1b94043861b137e 0x4461378aa10de2 0x44417f816b0cb1)) (q (w 0x1b7455086f309aa 0x44613786e50de2 0x46602f80f900cd 0x1fb400985f501fd) (w 0x244080401381c2 0x4e1498013167a 0x85c10c856500e9 0x1a9455581310b76)))) (q (q (q (w 0x1d657886310eb6 0x271403a84d90f35 0xa4c22d8af100a2 0x15fc3f88aaa80a3) (w 0x14457d807f00eb 0x26fc14982330026 0xd6404084fa8027 0x21ec1f7809910ee)) (q (w 0x25fc59e8577006a 0x2bec26a82c70212 0x191434d873d0e92 0x8cc04389bf0026) (w 0x1e407d40138526 0x26dc523815f001a 0x51c2bb880b0ad2 0xa4c00982ff059a))) (q (q (w 0x8cc033845b08fe 0x4e08c805f0222 0x12e403280ad0c9d 0xc2401d838b02a2) (w 0x1e4076862f0242 0x3410780ab019a 0x26dc07980bb02f2 0x202c2b485130fe2)) (q (w 0x15dc2be857f0122 0x1fc4a78b3d0e52 0x1d5c351823304de 0x2252006c771058e) (w 0x27da006c00d137e 0x1fc4079843b0156 0x15dc2bf880b0ad2 0xd603f894f0e52)))))) (q (q (q (q (q (w 0x201c21d87a500d1 0x2f4016834a80a3 0xe3c394854300de 0x1441c2838d0716) (w 0xd444a80b50c5e 0x19b4162877115e6 0x4c3ab8747001a 0x116c23f81110232)) (q (w 0x36003805f00ce 0x16c42b2887702f5 0x262c16482cb0b76 0x1c2437c84d505e6) (w 0x1a4c22d847f066e 0x21742e282330dfa 0x1c1c36e800d0df6 0x105403d401380ce))) (q (q (w 0x171437984d50b9a 0x1bc455086e50dc2 0x44087867a805b 0x7e43e3401180ce) (w 0xb1c4058569055a 0x9bc05f872b0aee 0xe1458f40358952 0xe6456f40518782)) (q (w 0x1d2406980510c62 0x14e418683e512fe 0x8cc03380350526 0x4600684a90022) (w 0x21f44c581f112e1 0x14e419b83e50e72 0x1dc416384a90e52 0xb411980110e8e)))) (q (q (q (w 0x12a4009806704de 0x103c43d400d801a 0x36003800c8023 0x4e22180e503c5) (w 0x19c009844300f9 0x14e2006c00d04de 0x73437140138b72 0xd607c8676805b)) (q (w 0xbe4028c0f701e9 0x196137824a80bf 0x96c2cd829300fd 0x293c4818b27000a) (w 0x1c006835d165e 0x23a032c00d00ca 0x19459982eb070a 0x9c09481730526))) (q (q (w 0xd7452780050b36 0x2cbc4818b2704de 0xd4013c00d04b6 0x176c1744035800a) (w 0x19dc25180f880cb 0x14013800d0e06 0x19d4251805080cf 0x1401386ed14ba)) (q (w 0x1a6033800d0892 0x112419880510d15 0x6cc1b0846a80a3 0x26dc45c82ad02f2) (w 0x15ec40585690f1a 0x14013894f0aee 0xb1c119800d0892 0x29ac149805e80df))))) (q (q (q (q (w 0x14013826f00de 0x34028800d0892 0x1a40338005004e 0x1da4448805280a3) (w 0x144251855b0ed6 0x9c006806700d2 0x31c0164051800e 0x2f419280dd041e)) (q (w 0x9bc1868539020a 0x297406d86f3004e 0x171412a8659001a 0x1bcc55086e50cea) (w 0x9c006826f14ba 0xb601a8051000a 0x83c328822d1689 0x231402c802b0122))) (q (q (w 0x1a2c02e80f5020a 0x14013800d0662 0x10433e402b806a 0x15ec019880b0f1a) (w 0x214c4a785c50aee 0x9bc53586890cfe 0x1440028027001a 0x10601a802d0056)) (q (w 0xe1425b88a90385 0x2f41f2820f090e 0x14e408280590122 0x9bc02e80f5061a) (w 0x12041b7833480a7 0xc9c1d0859107f2 0xf9c1f58355110e 0x262c17584f507ca)))) (q (q (q (w 0x28c2d987d1082a 0x2b9a02ac2c700aa 0x17e17c83ed155a 0x203c21c802f0fa1) (w 0x1fc402a805f0066 0x15fc2b487fd103e 0xa4c57d85770af2 0xb1c02988bf05f2)) (q (w 0xd4016802b0082 0xae0138051001a 0x1714019801f0e69 0x1c0c376876b1122) (w 0xac251855b10d2 0x360038027001a 0x3400b402780ee 0x1434480150057))) (q (q (w 0x1f12016c0050cfe 0xb402e802b0172 0x2c3c014c02b0052 0x1d02017c027000a) (w 0xa42538763002a 0x284453e402f805e 0x17144d483370d16 0x1a2433a86770cfe)) (q (w 0xa458a8005005e 0x114a014c007000a 0xac014802f014e 0x29c07580c48053) (w 0x29c26f80890a96 0x15c018402f8052 0xd60758b528063 0x34002804d0ce5)))))))) (q (q (q (q (q (q (q (w 0xb4014867b0952 0xa45864041800a 0x1464a7868a809b 0x29408680b10271) (w 0x1400686730112 0x14433a402d805a 0xefc25640518cee 0x1442bf87f10cfe)) (q (w 0x19ec33b802d0c6a 0x1402086130052 0x160038005009a 0x9e002802f004d) (w 0x9c014800d1001 0xb6014885c801b 0x1400680a70069 0x141c20781a0801b))) (q (q (w 0xb1c3e68579103e 0x1b84394872b0c42 0xa4016855b0952 0x36013800d000a) (w 0x295c0f281f10ff1 0x1cac38d8abf020e 0xb425486e10572 0x21c00680270052)) (q (w 0x9c01481db000a 0xb1c10a87f8805b 0xae4395871b0c42 0xa442e84a90dc2) (w 0x76c016800d004e 0x360038029004e 0xa401580610c1d 0xac006850e804f)))) (q (q (q (w 0x17c019402d800a 0x22fc1988a5d0142 0x64018828b0fa2 0x3401480b700e2) (w 0xb4002802b004e 0x173c45587c48033 0x156c002800d0886 0xac01380290032)) (q (w 0x361538005800e 0x1200cc12b0009 0x8f400240278126 0xae12080048053) (w 0x12016c1c10009 0x3bc002402f8396 0xce07380048063 0x1201ac0e90009))) (q (q (w 0x37c002404181c6 0x14615b8004809b 0x12029c2bb0009 0x340db4055857a) (w 0x176042800480af 0x1202fc2d70009 0x23dc00240618116 0x1a62e8800480cf)) (q (w 0x1200dc01b0009 0xf64002406f9106 0x1e651d800480e3 0x1203dc7730009) (w 0x304002407f885a 0x2160f680048103 0x12043cb090009 0x984002408b8ab2))))) (q (q (q (q (w 0x13e0278004811f 0x12049c5850009 0xf24002409993aa 0x2b606a80048157) (w 0x1201cc0390009 0x16dc00240b1834a 0x2de5ad8004816b 0x1205dc2430009)) (q (w 0x2204002403d807a 0x2fe0788004817b 0x12060c0fd0009 0x340014005806e) (w 0x6c04681768007 0x108c1498990801b 0x2c9c598890309aa 0xcc0b985c704b6))) (q (q (w 0x6e03d805d016a 0x64401580d90039 0x6e003807b0036 0x17d404584470089) (w 0x540b940338062 0xcc1ae401584b6 0x9a00dc01b003e 0xec0024033914e)) (q (w 0x160898117019a 0x23a019c4470065 0x24412b84590192 0x15fc3bc87f1000a) (w 0x2294149804f0aee 0x2794307807d082a 0x214449b8b2b0066 0x64594801b0032)))) (q (q (q (w 0x1406187c0800b 0x641ae40058bea 0x111c03e4005800a 0x64064808a8033) (w 0x1400a80050bea 0x2f400640058182 0xcc42018506801b 0xb342bc881f0fa2)) (q (w 0x22cc16640158eba 0x1b2c47a86cc8033 0x27c00c86d50d92 0x5e4030801d10a6) (w 0x20c19186bf044e 0xec05f81eb00be 0xafc0bb80d90456 0x14c05e8055001a))) (q (q (w 0x14013805d019e 0x3200cc031001b 0x1334006401b8192 0x11240028203003b) (w 0x107400a40278036 0x104360875d05f2 0x3400d80270032 0x2e40064015800e)) (q (w 0x110c53080b28033 0xfec3e8401b800a 0x1d7417185770ffa 0xafc1d080ad016e) (w 0xac033805107fa 0x74107800f02ee 0x1400d80cf019a 0x64006805d002a)))))) (q (q (q (q (q (w 0x5402086be802b 0x2041cd400d801a 0x20c01c800f01ae 0x14006808900ba) (w 0xa3413a40058182 0xc5c032400d845e 0x16fc1e78732801f 0x130c1d0816515b2)) (q (w 0x15dc139887709f6 0x7d417288610f16 0x1a74554847f02fe 0x5614984d5094e) (w 0xb34274800f09d5 0x3e14985770be2 0x105427f82d110f5 0x45c006874108de))) (q (q (w 0x2aa400a801f0e66 0x3c40587790526 0x1a743a5876509aa 0x7fa006c005094e) (w 0xb942bb8551002a 0x17bc31440158526 0x2aa4341803f0033 0x1b402b401b800a)) (q (w 0x540b3809b013a 0x1de400d800d022e 0x11fc00282e50aee 0x1d8c14986830d3a) (w 0x3200ac7650e02 0x1400a821303ee 0x363b187010d06 0x3200ac09b0151)))) (q (q (q (w 0x141958005094e 0x360038005149e 0x207c20a805b1315 0x6e3bc85b10a62) (w 0x229a00ec19d05c9 0x3a006c00d088e 0x34527400f89aa 0xbc247400d800a)) (q (w 0x204451040278692 0x22540fe81f704f2 0xce42e80048057 0xad43bc8213001d) (w 0xde34b871f022e 0x15dc007801d09d1 0x3e29987790f1a 0x11542058a230021))) (q (q (w 0x1cac02182f7067a 0xe842fb82e48023 0xf9416783df0f32 0x1c7420a828310f6) (w 0x1c6c1e785bf02ca 0x11fc22d80050022 0xae439586970e3e 0x3c08a80cd0e52)) (q (w 0x24404b809d0c82 0x2b5c15c8729006e 0x12a438f86970e56 0x3422d80050066) (w 0x29d2007c005161a 0xf942df83df02ca 0x9e427584570122 0x202c43b878d002a))))) (q (q (q (q (w 0x24b417285770af6 0x1a5c23f845b0dee 0x7f40fb80490e52 0x3c00680490572) (w 0x156c0028b0d000a 0xac010400f800a 0x34007800500b2 0x149c00140158076)) (q (w 0x1d243b88291012e 0x1d6c06987090e76 0x193a001c3e50d4a 0x25c50786450d62) (w 0x9140108895047e 0x14e41f280031426 0x3c0028337061a 0x8dc00a4003801a))) (q (q (w 0xc01d800f001a 0x5622482388007 0x3400780050006 0x3419b800e8007) (w 0x1a2453585cc803b 0x19fc5ab83e5111e 0xc007800d0a72 0x140078015003a)) (q (w 0x288a001c017001a 0x5da006c2bf00d2 0x1540378189005a 0xe0a007c2850512) (w 0x3c11584fb0742 0x5e2548004802b 0x1fc14384670175 0x21ec1f2828b07c2)))) (q (q (q (w 0x7626d82cf0b12 0x8c1f583e70015 0x207c3c682dd09d6 0x2e298853300e6) (w 0x84c00581f7022d 0x29457340218422 0x21dc3c6801509d6 0x1bdc17285770af6)) (q (w 0x125c01340238e52 0xa7432080a50086 0x1ca445d86f70046 0xafc03440238e56) (w 0x344013c7f9044e 0x8406680230e36 0x1ca445d872b08fe 0x116c38f86970dee))) (q (q (w 0xc4011402b800a 0x44c00d871b0047 0x116c00280210056 0x22ec37b86970e3e) (w 0x11fc00b872b0e52 0x44573401b8006 0x2bd2008c72909d6 0xb7403f8507010a)) (q (w 0x17c430080110516 0x1ca445d801510ee 0x1410a86210e56 0xa8c32040118dee) (w 0x21404a807f02ee 0x3443cc8227079e 0xa4083871b003a 0x1c7c066800f0022))))))) (q (q (q (q (q (w 0x1884048872b0d2e 0x4637b8005042a 0x2c00881f70229 0x116c00282110426) (w 0x22ec37b86970e3e 0x2e23f872b0e52 0x8c38d85fd004d 0x22ec37b801b0016)) (q (w 0xc00b872b0e52 0x5c38e80050ab6 0x1458680051552 0x111c1a380868007) (w 0xbc12488488017 0xc008c30d068e 0x21a2005c0030016 0x139c2fc87f11316))) (q (q (w 0x135439a847107ca 0x1dac00f89630a72 0x2c2248a4f0ed2 0x1c00284a30006) (w 0xb82005c0930007 0x1c414582a300ea 0x119c15f82db050e 0x22ac0178099004a)) (q (w 0xf400782670096 0xc00480a70f8a 0x12c31082150046 0xc00280930f8a) (w 0x156c38e8003006a 0x14254885d1552 0x112411c8a4e8013 0x249400480050016)))) (q (q (q (w 0xa004c0090006 0xe0038009006a 0x12004c55b0009 0x12a4055400b9552) (w 0x561d88078801f 0x1ca4083800d00d5 0x5400284a90c82 0x156c00281db0006)) (q (w 0x12006c033000a 0x7f440940179396 0x5a00dc23f03ee 0xdb405580050216) (w 0x144b3800d0006 0x32c04b823e802f 0x42c186864b0daa 0x128c001836d0156))) (q (q (w 0xdb40558487000a 0x40c0018017001a 0x6a00ec003000a 0x129c3698649012e) (w 0x7400b8487000a 0xc006836d0156 0xc0818004802f 0x5e00380170037)) (q (w 0x1fc421c801f15b5 0x258431581490afe 0x21a412a8669009a 0x1c0c325876b00c6) (w 0x1dc24380110946 0xdb4055800508b6 0x3600b8003001a 0x12008c00512ce))))) (q (q (q (q (w 0xafc04c401d8d72 0x1d94399841500d6 0xc00a8005094e 0x8651f8004803f) (w 0x5c010801f0039 0x14589800d0022 0x140068a4f001a 0xc00a4007800e)) (q (w 0x464b38004801b 0x1c74395810709dd 0x9ec2af881f0952 0x124c23d856702f2) (w 0xc8c26981770456 0xbc26580010402 0x78c04880af07b6 0xc22180bb000a))) (q (q (w 0x8e40028801001a 0x600180050886 0x299400c400d8016 0x1425387630526) (w 0x2440968046802b 0xcac0018007002a 0x3400080050022 0xc002800f0036)) (q (w 0x6a2006c0090003 0x3429c830d07e2 0x40028a4f000e 0xc05181e28003) (w 0x8e2006c001000e 0x28c2e980090026 0x340038003000a 0x248a002c00b0002)))) (w 0x400380a3006a 0xd40584005800a 0xc00080050142 0xe)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h69 h95 h107 h120 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1158,Z2307,Z3873⟩,⟨(R u1 Z424 1),(R Z1388 u95 95),(R u55 Z2703 55),Z3974⟩,⟨Z713,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3324,(R Z4073 u96 96)⟩,⟨Z935,(R (R Z2009 u111 111) u119 119),Z3619,Z935⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1214,Z2343,Z3906⟩,⟨Z544,Z1423,(R u63 (R u55 Z2820 55) 63),Z4011⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1828 98),Z3437,Z4107⟩,⟨(R u18 Z985 18),Z2064,Z3706,(R u18 Z985 18)⟩⟩,⟨⟨Z309,Z1268,Z2511,Z3928⟩,⟨Z612,Z1501,(R (R Z2933 u59 59) u61 61),(R Z4033 u126 126)⟩,⟨Z790,(R u69 Z1888 69),Z3493,(R Z4135 u112 112)⟩,⟨Z1058,(R u34 Z2135 34),Z3774,Z1058⟩⟩,⟨⟨Z353,(R u82 Z1322 82),(R u55 Z2601 55),Z3951⟩,⟨Z648,(R (R Z1629 u31 31) u64 64),Z3001,Z4053⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1936 98),Z3575,Z4155⟩,⟨(R u82 Z1103 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3833,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1179 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3878⟩,⟨(R Z484 u2 2),(R (R Z1393 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),(R Z3979 u124 124)⟩,⟨Z721,Z1778,Z3333,(R (R Z4078 u96 96) u126 126)⟩,⟨Z952,Z2016,Z3635,Z952⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u120 Z1227 120),Z2364,Z3912⟩,⟨(R (R Z559 u67 67) u73 73),Z1455,(R u63 (R u55 Z2826 55) 63),Z4018⟩,⟨Z777,(R u98 Z1840 98),Z3452,(R Z4112 u124 124)⟩,⟨(R u82 Z1000 82),(R Z2088 u43 43),Z3739,(R u82 Z1000 82)⟩⟩,⟨⟨Z320,(R (R Z1286 u73 73) u81 81),(R (R Z2539 u81 81) u97 97),Z3934⟩,⟨Z616,Z1507,Z2958,Z4038⟩,⟨Z794,(R u69 Z1898 69),Z3505,(R (R Z4140 u112 112) u126 126)⟩,⟨(R u69 Z1065 69),(R u98 Z2151 98),Z3799,(R u69 Z1065 69)⟩⟩,⟨⟨Z401,(R u82 Z1329 82),(R (R Z2641 u119 119) u123 123),Z3956⟩,⟨(R u69 Z658 69),(R u34 (R u1 Z1666 1) 34),(R (R Z3093 u59 59) u64 64),Z4058⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),Z3589,(R Z4160 u124 124)⟩,⟨(R u82 Z1115 82),Z2239,Z3841,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z185,Z1184,Z2330,Z3896⟩,⟨Z512,Z1400,(R (R Z2752 u119 119) u125 125),Z3985⟩,⟨Z735,(R u34 Z1810 34),Z3372,Z4091⟩,⟨(R (R Z967 u67 67) u81 81),(R u120 Z2040 120),Z3661,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z275 69),Z1242,(R (R Z2381 u112 112) u126 126),(R Z3917 u126 126)⟩,⟨Z581,(R (R Z1471 u31 31) u61 61),(R u120 Z2901 120),Z4024⟩,⟨Z781,Z1854,Z3462,Z4126⟩,⟨Z1023,(R u107 Z2102 107),Z3758,Z1023⟩⟩,⟨⟨Z334,(R u18 Z1297 18),(R u34 (R u18 Z2561 18) 34),(R Z3939 u126 126)⟩,⟨Z622,Z1515,(R (R Z2964 u123 123) u125 125),Z4043⟩,⟨Z804,(R u34 Z1911 34),Z3536,Z4144⟩,⟨(R u18 Z1082 18),(R u98 Z2160 98),Z3816,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z408 1),Z1344,Z2647,Z3963⟩,⟨(R Z667 u73 73),(R u34 Z1719 34),(R (R Z3199 u61 61) u64 64),(R Z4063 u124 124)⟩,⟨(R u82 Z910 82),(R u55 Z1968 55),Z3595,(R (R Z4167 u124 124) u126 126)⟩,⟨(R u55 Z1133 55),(R u107 Z2253 107),Z3858,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1199,Z2335,Z3901⟩,⟨Z520,Z1407,(R u120 Z2783 120),Z3997⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1814 34),Z3417,(R Z4101 u126 126)⟩,⟨(R u18 Z981 18),(R u120 Z2047 120),Z3688,(R u18 Z981 18)⟩⟩,⟨⟨(R Z299 u66 66),Z1259,(R (R Z2458 u47 47) u64 64),Z3923⟩,⟨Z593,(R (R Z1496 u95 95) u125 125),(R u128 (R u120 Z2905 120) 128),Z4028⟩,⟨Z785,Z1881,Z3467,(R Z4131 u124 124)⟩,⟨Z1051,(R u34 Z2125 34),Z3763,Z1051⟩⟩,⟨⟨(R u69 Z341 69),(R u18 Z1305 18),(R u98 (R u82 Z2587 82) 98),Z3945⟩,⟨Z634,(R (R Z1548 u96 96) u126 126),Z2969,(R Z4048 u124 124)⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1922 34),Z3560,(R Z4150 u124 124)⟩,⟨(R u18 Z1089 18),(R u107 Z2205 107),Z3823,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1366 u31 31) u59 59),(R u120 Z2679 120),Z3967⟩,⟨Z694,(R u98 Z1736 98),Z3317,(R Z4069 u96 96)⟩,⟨Z917,Z1988,Z3615,Z917⟩,⟨(R u55 Z1142 55),(R (R Z2297 u47 47) u61 61),Z3863,(R u55 Z1142 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1161,Z2311,Z3874⟩,⟨(R u1 Z426 1),(R (R Z1389 u95 95) u123 123),(R u55 Z2704 55),Z3975⟩,⟨Z718,Z1746,Z3325,(R Z4074 u96 96)⟩,⟨Z940,(R (R Z2010 u111 111) u119 119),Z3620,Z940⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u120 Z1215 120),Z2345,Z3908⟩,⟨(R u107 Z545 107),Z1428,(R u63 (R u55 Z2821 55) 63),(R Z4013 u124 124)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1836 98),Z3439,Z4108⟩,⟨(R u82 Z997 82),Z2070,Z3733,(R u82 Z997 82)⟩⟩,⟨⟨Z310,Z1274,Z2525,Z3930⟩,⟨Z613,Z1502,(R (R Z2934 u59 59) u61 61),Z4034⟩,⟨Z791,Z1892,Z3495,(R Z4136 u112 112)⟩,⟨(R u69 Z1059 69),(R u34 Z2137 34),Z3793,(R u69 Z1059 69)⟩⟩,⟨⟨Z377,(R u82 Z1323 82),(R u55 Z2607 55),(R Z3952 u112 112)⟩,⟨(R u69 Z652 69),(R (R Z1630 u31 31) u64 64),(R (R Z3017 u124 124) u126 126),Z4055⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),Z3578,(R Z4156 u124 124)⟩,⟨(R u82 Z1107 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3835,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1180 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3879⟩,⟨Z497,Z1394,(R (R Z2748 u119 119) u125 125),(R Z3980 u126 126)⟩,⟨Z722,(R u107 Z1780 107),Z3337,Z4079⟩,⟨Z961,Z2020,Z3637,Z961⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1235,(R (R Z2376 u112 112) u126 126),Z3913⟩,⟨Z565,Z1464,(R (R u55 Z2829 55) u56 56),(R Z4019 u96 96)⟩,⟨Z778,(R u98 Z1841 98),Z3456,(R Z4113 u126 126)⟩,⟨(R u82 Z1007 82),(R u107 Z2091 107),Z3741,(R u82 Z1007 82)⟩⟩,⟨⟨(R u69 Z328 69),Z1288,(R u34 (R u18 Z2551 18) 34),Z3935⟩,⟨Z617,Z1509,(R (R Z2959 u123 123) u125 125),Z4040⟩,⟨Z795,(R Z1899 u97 97),Z3521,Z4141⟩,⟨(R u69 Z1069 69),(R u98 Z2152 98),Z3800,(R u69 Z1069 69)⟩⟩,⟨⟨Z402,(R u82 Z1331 82),(R (R Z2642 u119 119) u123 123),Z3958⟩,⟨(R u69 Z659 69),(R u34 (R u1 Z1668 1) 34),(R (R Z3094 u59 59) u64 64),Z4059⟩,⟨(R u82 Z906 82),Z1955,Z3591,(R Z4161 u126 126)⟩,⟨(R u82 Z1120 82),Z2240,Z3848,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨Z187,Z1187,Z2331,Z3897⟩,⟨Z513,Z1401,Z2753,(R Z3987 u96 96)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1811 34),Z3395,Z4093⟩,⟨(R (R Z969 u67 67) u81 81),Z2041,Z3670,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z282 69),Z1248,Z2446,Z3918⟩,⟨Z588,(R (R Z1473 u31 31) u61 61),(R u128 (R u120 Z2902 120) 128),(R Z4025 u112 112)⟩,⟨Z782,Z1866,Z3463,Z4127⟩,⟨Z1038,(R (R Z2115 u73 73) u97 97),Z3759,Z1038⟩⟩,⟨⟨Z335,(R u18 Z1299 18),(R u98 (R u82 Z2577 82) 98),Z3940⟩,⟨Z628,Z1516,Z2965,Z4044⟩,⟨Z805,(R u34 Z1916 34),Z3546,Z4147⟩,⟨(R u18 Z1083 18),(R u98 Z2163 98),Z3817,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1355,Z2655,Z3964⟩,⟨Z671,(R u34 Z1723 34),(R (R Z3200 u61 61) u64 64),(R Z4064 u126 126)⟩,⟨(R u82 Z912 82),(R u55 Z1974 55),Z3596,(R u82 Z912 82)⟩,⟨Z1135,(R u107 Z2258 107),Z3859,Z1135⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z1205 u56 56),Z2337,Z3902⟩,⟨Z524,Z1412,(R u120 Z2795 120),(R Z3999 u112 112)⟩,⟨Z751,(R u34 Z1815 34),Z3427,Z4104⟩,⟨(R u18 Z982 18),(R u120 Z2053 120),Z3697,(R u18 Z982 18)⟩⟩,⟨⟨Z300,Z1260,(R (R Z2459 u47 47) u64 64),Z3924⟩,⟨Z600,(R (R Z1497 u95 95) u125 125),(R u120 (R Z2908 u119 119) 120),Z4029⟩,⟨Z786,(R u69 Z1882 69),Z3488,(R Z4132 u126 126)⟩,⟨(R u69 Z1052 69),(R u34 Z2128 34),Z3764,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z342 69),(R u18 Z1306 18),Z2594,(R Z3946 u96 96)⟩,⟨(R Z643 u5 5),(R (R Z1552 u96 96) u126 126),Z2972,(R Z4049 u126 126)⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1923 34),Z3561,(R Z4151 u126 126)⟩,⟨(R u18 Z1093 18),(R u107 Z2211 107),Z3824,(R u18 Z1093 18)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1367 u31 31) u59 59),(R u120 Z2680 120),Z3969⟩,⟨Z695,(R u98 Z1737 98),Z3318,(R (R Z4070 u96 96) u112 112)⟩,⟨Z922,(R (R Z2005 u111 111) u119 119),Z3616,Z922⟩,⟨(R u55 Z1145 55),(R (R Z2299 u47 47) u61 61),Z3864,(R u55 Z1145 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R Z1177 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3875⟩,⟨Z459,(R (R Z1390 u95 95) u123 123),Z2710,Z3976⟩,⟨Z719,Z1753,Z3327,(R Z4076 u96 96)⟩,⟨Z948,Z2011,Z3632,Z948⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u120 Z1218 120),Z2351,(R Z3909 u112 112)⟩,⟨(R u107 Z548 107),(R (R Z1446 u96 96) u124 124),(R u63 (R u55 Z2823 55) 63),(R Z4015 u126 126)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1837 98),Z3445,Z4109⟩,⟨(R u82 Z998 82),Z2083,Z3735,(R u82 Z998 82)⟩⟩,⟨⟨Z317,(R (R Z1282 u73 73) u81 81),(R (R Z2537 u81 81) u97 97),(R Z3931 u112 112)⟩,⟨Z614,Z1503,(R (R Z2935 u59 59) u61 61),(R Z4035 u96 96)⟩,⟨Z792,(R u69 Z1893 69),Z3496,(R Z4138 u112 112)⟩,⟨(R u69 Z1063 69),(R u98 Z2145 98),Z3794,(R u69 Z1063 69)⟩⟩,⟨⟨Z378,(R u82 Z1325 82),Z2624,Z3954⟩,⟨(R u69 Z653 69),(R (R Z1631 u31 31) u64 64),Z3087,(R Z4056 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),Z3579,(R Z4157 u126 126)⟩,⟨(R u82 Z1109 82),Z2223,Z3837,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1181 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3881⟩,⟨Z498,Z1395,(R Z2749 u119 119),Z3981⟩,⟨Z723,(R u107 Z1789 107),Z3339,Z4083⟩,⟨(R (R Z964 u67 67) u81 81),Z2026,Z3639,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z244 69),Z1236,(R (R Z2378 u112 112) u126 126),Z3915⟩,⟨Z574,(R (R Z1469 u31 31) u61 61),(R u128 (R u120 Z2899 120) 128),Z4020⟩,⟨Z779,Z1850,Z3458,(R Z4124 u112 112)⟩,⟨(R u82 Z1009 82),(R u107 Z2093 107),Z3745,(R u82 Z1009 82)⟩⟩,⟨⟨(R u69 Z329 69),(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),Z3937⟩,⟨Z618,Z1510,(R (R Z2960 u123 123) u125 125),(R Z4041 u112 112)⟩,⟨Z796,Z1905,Z3524,Z4142⟩,⟨(R Z1071 u81 81),(R u98 Z2154 98),Z3810,(R Z1071 u81 81)⟩⟩,⟨⟨Z403,(R u82 Z1332 82),(R (R Z2645 u119 119) u123 123),(R Z3959 u124 124)⟩,⟨Z660,(R u34 (R u1 Z1669 1) 34),(R (R Z3096 u59 59) u64 64),Z4060⟩,⟨(R u82 Z907 82),Z1958,Z3593,(R Z4165 u124 124)⟩,⟨Z1126,Z2242,Z3849,Z1126⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1190,Z2332,Z3898⟩,⟨Z517,Z1403,(R Z2776 u56 56),Z3989⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1812 34),Z3399,Z4097⟩,⟨Z970,(R u120 Z2043 120),Z3680,Z970⟩⟩,⟨⟨Z287,Z1251,Z2453,Z3919⟩,⟨Z590,(R Z1494 u95 95),(R u128 (R u120 Z2903 120) 128),Z4026⟩,⟨Z783,(R Z1875 u5 5),Z3464,Z4128⟩,⟨(R Z1046 u5 5),Z2117,Z3760,(R Z1046 u5 5)⟩⟩,⟨⟨Z336,(R u18 Z1302 18),(R u98 (R u82 Z2583 82) 98),Z3943⟩,⟨Z630,Z1532,Z2966,Z4045⟩,⟨Z808,(R u34 Z1917 34),Z3553,Z4148⟩,⟨(R u18 Z1087 18),(R u107 Z2198 107),Z3818,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1363 u31 31) u59 59),Z2656,Z3965⟩,⟨Z674,(R u34 (R Z1729 u2 2) 34),(R (R Z3201 u61 61) u64 64),(R Z4065 u96 96)⟩,⟨(R u82 Z914 82),(R Z1980 u47 47),Z3613,(R u82 Z914 82)⟩,⟨(R u55 Z1136 55),(R (R Z2275 u112 112) u124 124),Z3860,(R u55 Z1136 55)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1211,Z2339,(R Z3903 u96 96)⟩,⟨Z529,Z1413,(R Z2804 u126 126),Z4005⟩,⟨(R Z771 u95 95),(R u98 Z1826 98),Z3432,(R Z4105 u112 112)⟩,⟨(R u18 Z983 18),(R u120 Z2056 120),Z3703,(R u18 Z983 18)⟩⟩,⟨⟨Z305,Z1262,(R (R Z2460 u47 47) u64 64),(R Z3925 u96 96)⟩,⟨Z606,(R (R Z1499 u95 95) u125 125),Z2912,Z4031⟩,⟨Z787,Z1886,Z3489,(R Z4133 u112 112)⟩,⟨Z1053,(R u34 Z2131 34),Z3765,Z1053⟩⟩,⟨⟨Z346,(R u82 Z1316 82),(R u55 Z2595 55),Z3947⟩,⟨(R u69 Z646 69),Z1617,Z2977,(R Z4050 u96 96)⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1924 34),Z3572,(R Z4152 u126 126)⟩,⟨(R u18 Z1094 18),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3825,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1370,(R Z2697 u124 124),Z3971⟩,⟨Z711,(R u98 Z1739 98),Z3321,(R Z4071 u96 96)⟩,⟨Z926,(R Z2006 u111 111),Z3617,Z926⟩,⟨(R u55 Z1148 55),(R (R Z2300 u47 47) u61 61),Z3866,(R u55 Z1148 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z1178 u119 119),(R Z2324 u111 111),Z3876⟩,⟨(R Z483 u2 2),(R (R Z1392 u95 95) u123 123),Z2732,Z3978⟩,⟨Z720,(R u107 Z1777 107),Z3328,(R (R Z4077 u96 96) u124 124)⟩,⟨Z950,Z2013,Z3633,Z950⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u120 Z1224 120),Z2362,Z3910⟩,⟨(R u107 Z557 107),Z1447,(R u63 (R u55 Z2824 55) 63),Z4017⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1839 98),Z3451,Z4111⟩,⟨(R u82 Z999 82),(R Z2086 u43 43),Z3737,(R u82 Z999 82)⟩⟩,⟨⟨Z318,(R (R Z1285 u73 73) u81 81),(R (R Z2538 u81 81) u97 97),Z3933⟩,⟨Z615,Z1504,(R (R Z2938 u59 59) u61 61),Z4036⟩,⟨Z793,(R u69 Z1894 69),Z3498,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1064,(R u98 Z2148 98),Z3795,Z1064⟩⟩,⟨⟨Z400,(R u82 Z1328 82),Z2636,Z3955⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),(R (R Z3092 u59 59) u64 64),Z4057⟩,⟨(R u18 Z890 18),(R u98 Z1943 98),Z3585,Z4159⟩,⟨(R u82 Z1113 82),Z2235,Z3840,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z184,Z1182,Z2329,Z3895⟩,⟨(R (R Z510 u66 66) u73 73),Z1399,(R (R Z2750 u119 119) u125 125),Z3983⟩,⟨Z724,(R (R Z1795 u67 67) u97 97),Z3341,(R Z4085 u112 112)⟩,⟨(R (R Z966 u67 67) u81 81),Z2029,Z3641,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1239,(R (R Z2379 u112 112) u126 126),(R Z3916 u124 124)⟩,⟨Z575,(R (R Z1470 u31 31) u61 61),(R u128 (R u120 Z2900 120) 128),Z4022⟩,⟨Z780,Z1852,Z3460,Z4125⟩,⟨Z1021,Z2096,Z3756,Z1021⟩⟩,⟨⟨(R u69 Z330 69),(R u18 Z1293 18),(R u34 (R u18 Z2560 18) 34),(R Z3938 u124 124)⟩,⟨Z621,Z1513,(R (R Z2961 u123 123) u125 125),Z4042⟩,⟨Z797,(R u34 Z1906 34),Z3525,Z4143⟩,⟨(R u18 Z1077 18),(R u98 Z2157 98),Z3813,(R u18 Z1077 18)⟩⟩,⟨⟨Z405,Z1341,(R (R Z2646 u119 119) u123 123),(R Z3960 u126 126)⟩,⟨(R u69 Z664 69),(R u34 Z1714 34),(R (R Z3198 u61 61) u64 64),Z4062⟩,⟨(R u82 Z909 82),(R u55 Z1961 55),Z3594,(R Z4166 u126 126)⟩,⟨Z1129,Z2243,Z3854,Z1129⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1196,Z2333,Z3900⟩,⟨Z518,Z1404,(R u120 Z2782 120),Z3993⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1813 34),Z3412,(R Z4099 u124 124)⟩,⟨(R u18 Z971 18),Z2044,Z3684,(R u18 Z971 18)⟩⟩,⟨⟨Z288,Z1256,(R (R Z2456 u47 47) u64 64),Z3922⟩,⟨Z591,(R (R Z1495 u95 95) u125 125),(R u120 Z2904 120),Z4027⟩,⟨Z784,Z1880,Z3465,Z4130⟩,⟨(R Z1048 u5 5),(R u34 Z2122 34),Z3762,(R Z1048 u5 5)⟩⟩,⟨⟨(R u69 Z340 69),(R u18 Z1303 18),(R u98 (R u82 Z2586 82) 98),Z3944⟩,⟨Z631,Z1534,Z2968,Z4047⟩,⟨Z814,(R u34 Z1918 34),Z3559,(R Z4149 u124 124)⟩,⟨(R u18 Z1088 18),(R u107 Z2200 107),Z3820,(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1364 u31 31) u59 59),(R Z2670 u56 56),(R Z3966 u96 96)⟩,⟨Z690,(R u98 Z1735 98),(R Z3202 u61 61),(R Z4067 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1985,Z3614,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u55 Z1139 55),Z2276,Z3861,(R u55 Z1139 55)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u120 Z1212 120),Z2341,Z3904⟩,⟨(R Z536 u43 43),Z1418,(R u63 (R u55 Z2817 55) 63),Z4007⟩,⟨(R Z772 u111 111),(R u98 Z1827 98),Z3434,Z4106⟩,⟨(R u18 Z984 18),(R Z2059 u112 112),Z3704,(R u18 Z984 18)⟩⟩,⟨⟨Z308,Z1265,Z2488,Z3926⟩,⟨Z611,Z1500,Z2922,(R Z4032 u124 124)⟩,⟨Z789,(R u69 Z1887 69),Z3491,(R Z4134 u112 112)⟩,⟨(R u69 Z1057 69),(R u34 Z2132 34),Z3773,(R u69 Z1057 69)⟩⟩,⟨⟨(R Z351 u67 67),(R u82 Z1319 82),Z2598,Z3949⟩,⟨Z647,(R (R Z1628 u31 31) u64 64),Z2989,Z4051⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1932 98),Z3574,Z4153⟩,⟨(R u18 Z1095 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3830,(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z423 1),Z1381,Z2700,(R Z3972 u112 112)⟩,⟨Z712,(R u98 Z1740 98),Z3323,(R Z4072 u96 96)⟩,⟨Z934,(R (R Z2008 u111 111) u119 119),Z3618,Z934⟩,⟨(R Z1150 u31 31),(R (R Z2302 u47 47) u61 61),Z3868,(R Z1150 u31 31)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
