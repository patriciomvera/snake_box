import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 792729753094504590) (lf 119311441666201) (lf 3506547)) (node (lf 5570453523) (lf 1515577) (lf 127558852821158) (lf 119857237147676)) (node (lf 121506840682651) (lf 56630687948871) (lf 112434676543674628493180980) (lf 128655075131446)) (node (lf 11745435815) (lf 1728595) (lf 3359035) (lf 14630748250))) (node (node (lf 92919001391241) (lf 11879686289) (lf 53332555817037) (lf 3441021)) (node (lf 100615985504407) (lf 33539064487963) (lf 13355929156955920744490) (lf 117658348077086)) (node (lf 87971601793166) (lf 860233) (lf 3187075) (lf 12483264570)) (node (lf 11879653543) (lf 133055538430163) (lf 3293509) (lf 1015909))) (node (node (lf 1171471) (lf 1482805) (lf 6510321697) (lf 15369109520)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 876623) (lf 14630469667)) (node (lf 53328528777233) (lf 128657491853515) (lf 3522841) (lf 786499)) (node (lf 129205167055019) (lf 16443482325) (lf 3391835) (lf 129205167055019))) (node (node (lf 13892968591) (lf 12685058197) (lf 1941733) (lf 10201333784)) (node (lf 50031738707987) (lf 1441187618913452064) (lf 1666395090623021106) (lf 15369355310)) (node (lf 811043) (lf 647243) (lf 3162407) (lf 119861129461846)) (node (lf 12685025453) (lf 118761685827734) (lf 3178857) (lf 12685025453)))) (node (node (node (lf 1630345) (lf 1450033) (lf 1794139) (lf 3252619)) (node (lf 99516339658901) (lf 66524816023607) (lf 1908841) (lf 126454307012636)) (node (lf 121508719763613) (lf 13893181639) (lf 1693419988130267224) (lf 12482773050)) (node (lf 15503532199) (lf 63228026216531) (lf 3522875) (lf 15704342624))) (node (node (lf 2885787659) (lf 63225878454323) (lf 68725718605901) (lf 83572547584016)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 129758144512202) (lf 15369224222)) (node (lf 18144022470681) (lf 14564270279) (lf 3326211) (lf 14630469696)) (node (lf 15637815465) (lf 6241853525) (lf 3342663) (lf 15436021862))) (node (node (lf 43433863553039) (lf 4094107701) (lf 106993846205060452603936802) (lf 9664659472)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 647215) (lf 16241279011)) (node (lf 53330676293657) (lf 6241755211) (lf 3522845) (lf 983107)) (node (lf 128655344107691) (lf 48934106587159) (lf 3244381) (lf 128655344107691))) (node (node (lf 6493974569610265067656) (lf 31339772796951) (lf 57731273482279) (lf 133051108442136)) (node (lf 120409073885339) (lf 614467) (lf 134156727894226) (lf 11677925422)) (node (lf 1417385) (lf 5302214671) (lf 3326251) (lf 126458199326806)) (node (lf 26941189349415) (lf 66526426882133) (lf 3342697) (lf 26941189349415)))) (node (node (node (lf 1368215) (lf 35737416605713) (lf 1558295504352788506) (lf 3449251)) (node (lf 30238650343447) (lf 35737953443865) (lf 15638257865) (lf 10469998620)) (node (lf 1288047087694594070) (lf 127008023109831) (lf 68727329366109) (lf 119859250413626)) (node (lf 15503646887) (lf 102158438002440724053245970) (lf 3440961) (lf 15435874405))) (node (node (lf 2885902347) (lf 92487031319405306755432466) (lf 68725987057693) (lf 100065222246416)) (node (lf 14429905047) (lf 103916399648939) (lf 1941613) (lf 10604183582)) (node (lf 35736342749209) (lf 1663051) (lf 3547567) (lf 15435874368)) (node (lf 1400875) (lf 7852433429) (lf 3277139) (lf 15704490090))) (node (node (lf 10671497359) (lf 7852171285) (lf 133056343867619) (lf 95667712540696)) (node (lf 32437673631771) (lf 68723839311917) (lf 1941681) (lf 102266258800686)) (node (lf 88521357598865) (lf 630797) (lf 3490079) (lf 13825212494)) (node (lf 3020251149) (lf 1540279456911376406) (lf 3440993) (lf 3020251149))) (node (node (lf 1543675923) (lf 1396146674501730326) (lf 6913024071) (lf 10469269532)) (node (lf 119859250954395) (lf 11953940565911115726914) (lf 2007157) (lf 12214362166)) (node (lf 1876141) (lf 13893189774) (lf 3277107) (lf 14362312790)) (node (lf 3288719375) (lf 66526426882121) (lf 3342701) (lf 3288719375)))) (node (node (node (lf 1188989886728896521) (lf 11879702701) (lf 120960977551514) (lf 3219847)) (node (lf 47830836371475) (lf 101717107875993) (lf 7315742819) (lf 102265185058846)) (node (lf 88521357615255) (lf 598087) (lf 1711436585663037500) (lf 126456320278586)) (node (lf 3288670217) (lf 133605361361107) (lf 3178821) (lf 16241279077))) (node (node (lf 42333143965709) (lf 133603213631667) (lf 121510666338508) (lf 113259361976336)) (node (lf 84628054252200188107210772) (lf 103366643826842) (lf 15906726093) (lf 12482723875)) (node (lf 53330676293663) (lf 129207314784459) (lf 3277077) (lf 1015872)) (node (lf 90068884532266470469812234) (lf 14295916693) (lf 3424599) (lf 90068884532266470469812234))) (node (node (lf 113810124972175) (lf 16443154611) (lf 893029) (lf 10201096216)) (node (lf 50029859659795) (lf 103915929829532) (lf 64329148424243) (lf 117659421818926)) (node (lf 88521156264080) (lf 13758980237) (lf 3227941) (lf 128656685744206)) (node (lf 7315365933) (lf 118211661586583) (lf 3162467) (lf 7315365933))) (node (node (lf 3422740499) (lf 101167352135846) (lf 128108608643239) (lf 10469507100)) (node (lf 85837127663781805736280084) (lf 1745101) (lf 68727329415221) (lf 12214599734)) (node (lf 30239724216359) (lf 6510207049) (lf 3408183) (lf 126458467762266)) (node (lf 11142049619144025096206) (lf 66526963769417) (lf 3309935) (lf 11142049619144025096206))))) (node (node (node (node (lf 1171593) (lf 96768768688270) (lf 119311374647496) (lf 3539315)) (node (lf 1220629) (lf 35737953558581) (lf 1044962122311188646) (lf 10469769244)) (node (lf 86322065875085) (lf 12027736546106405347394) (lf 134706483601589) (lf 133053121708086)) (node (lf 127005338443943) (lf 50033618231379) (lf 3391803) (lf 827488))) (node (node (lf 110511187435657) (lf 11879653521) (lf 68725987057755) (lf 3506557)) (node (lf 118208171548823) (lf 33539064422427) (lf 130307900334283) (lf 119857371365406)) (node (lf 87971601760398) (lf 598025) (lf 3227907) (lf 548928)) (node (lf 12416524455) (lf 1744981) (lf 3342661) (lf 1876092))) (node (node (lf 17043571204107) (lf 3825639475) (lf 6510288929) (lf 126453501706256)) (node (lf 7969714099905612644488) (lf 35738222026797) (lf 876591) (lf 786467)) (node (lf 53330676293661) (lf 128657491869899) (lf 3244315) (lf 15435874371)) (node (lf 102266259734699) (lf 16443416725) (lf 3440987) (lf 102266259734699))) (node (node (lf 113811198828687) (lf 16443220149) (lf 2007269) (lf 15369175064)) (node (lf 85232590957988797898440714) (lf 1441187618913386528) (lf 134706483716307) (lf 126455514972206)) (node (lf 368675) (lf 647239) (lf 3309863) (lf 14362083414)) (node (lf 15906250925) (lf 118211594469526) (lf 3211625) (lf 15906250925)))) (node (node (node (lf 1237135) (lf 35737416622125) (lf 1558296054712647754) (lf 3375481)) (node (lf 117108525703317) (lf 66524279136297) (lf 66527500755017) (lf 128653330300956)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 1693419988130267192) (lf 12482797626)) (node (lf 12282355879) (lf 50033618214931) (lf 3350935) (lf 16241279072))) (node (node (lf 1812062219) (lf 63225878470707) (lf 68725718605853) (lf 85771570872336)) (node (lf 12282224791) (lf 1414163272302936090) (lf 129758144512170) (lf 126454441230366)) (node (lf 35736342749213) (lf 15638012103) (lf 3350935) (lf 786496)) (node (lf 12416524425) (lf 7852466261) (lf 3162443) (lf 15436054630))) (node (node (lf 25840603750411) (lf 7852204085) (lf 106994141370980030466244642) (lf 9664692240)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 1648375744579616814) (lf 983075)) (node (lf 53330676293649) (lf 7315497035) (lf 3359007) (lf 1015875)) (node (lf 1417261) (lf 48934106488855) (lf 3318163) (lf 1417261))) (node (node (lf 720655664502898824) (lf 30239992635415) (lf 7047274567) (lf 10201530392)) (node (lf 120409073901723) (lf 680003) (lf 134156727894194) (lf 11677958190)) (node (lf 1482921) (lf 5302181903) (lf 3359023) (lf 128657222615126)) (node (lf 3288719403) (lf 53332287348809) (lf 3359083) (lf 3288719403)))) (node (node (node (lf 1630359) (lf 35737416572945) (lf 120410684874907) (lf 3506553)) (node (lf 47830836387863) (lf 66524816023593) (lf 15638257833) (lf 10603487262)) (node (lf 1288047087694594062) (lf 14430101703) (lf 68727329235005) (lf 12483035194)) (node (lf 1384489) (lf 102158438020455122562727954) (lf 3506497) (lf 15436914790))) (node (node (lf 5033385995) (lf 102816619602099) (lf 105180088500219139439820828) (lf 102264245534736)) (node (lf 1253401) (lf 103916399583387) (lf 68726792478765) (lf 10604216350)) (node (lf 53328528793625) (lf 99740291179273090748661770) (lf 3383707) (lf 15704342592)) (node (lf 32438747504683) (lf 14564368595) (lf 3342675) (lf 16241328242))) (node (node (lf 11745239183) (lf 12416622771) (lf 133056612303075) (lf 100065759117336)) (node (lf 50029859676187) (lf 68723839311901) (lf 1908913) (lf 11677466670)) (node (lf 88521223381137) (lf 7315628109) (lf 3522847) (lf 13825253454)) (node (lf 7315234859) (lf 1540278906820018198) (lf 3490145) (lf 7315234859))) (node (node (lf 1812111379) (lf 1396146124410372118) (lf 6913024039) (lf 95667980976156)) (node (lf 1286173) (lf 1679561) (lf 68727597867123) (lf 113261912113206)) (node (lf 1876149) (lf 13893157006) (lf 3309875) (lf 14630518874)) (node (lf 3154468903) (lf 66526426882073) (lf 3211631) (lf 3154468903)))) (node (node (node (lf 10268844169) (lf 97318524493969) (lf 120410617757850) (lf 3375485)) (node (lf 47832446984211) (lf 101717040857256) (lf 7315742795) (lf 10603724830)) (node (lf 88521357615247) (lf 5973286983) (lf 1711436585662906428) (lf 128655343566906)) (node (lf 7046832169) (lf 133605361377491) (lf 3195205) (lf 16242221170))) (node (node (lf 95118293082253) (lf 102266796671155) (lf 121510666338460) (lf 117657408552976)) (node (lf 84628054252200188107210760) (lf 103366643761306) (lf 15906726061) (lf 524323)) (node (lf 35736342732825) (lf 129207314800843) (lf 3375385) (lf 13825065027)) (node (lf 102816082665643) (lf 14832836821) (lf 3490135) (lf 102816082665643))) (node (node (lf 113811198713999) (lf 12685090997) (lf 958565) (lf 113259898847256)) (node (lf 32437673615371) (lf 35738222010417) (lf 1666395641519816786) (lf 119858445107246)) (node (lf 319523) (lf 15906611405) (lf 3260709) (lf 133054732320846)) (node (lf 11879686315) (lf 118761685926086) (lf 3228003) (lf 11879686315))) (node (node (lf 5570224147) (lf 101167352135830) (lf 128108608413863) (lf 10469531676)) (node (lf 85837127663781805736280076) (lf 1876173) (lf 68727597867093) (lf 12214640694)) (node (lf 56628540153895) (lf 6510206993) (lf 3424567) (lf 128657491050586)) (node (lf 97318524510351) (lf 66526963769369) (lf 3359091) (lf 97318524510351))))) (node (node (node (node (lf 1237129) (lf 96768768655502) (lf 119311374549144) (lf 3309941)) (node (lf 10182981059645284720658) (lf 35737953558569) (lf 127558852591782) (lf 10469810204)) (node (lf 121506572230805) (lf 118211393167559) (lf 134705476960436) (lf 12214796342)) (node (lf 12282306727) (lf 63227757764691) (lf 3440955) (lf 1876064))) (node (node (lf 900812294652559497) (lf 1466419) (lf 53332555816989) (lf 3539325)) (node (lf 12282175639) (lf 32439015923739) (lf 130307900137643) (lf 10603986974)) (node (lf 87421510402190) (lf 7047159881) (lf 3285391) (lf 13825065024)) (node (lf 15637749927) (lf 6241820755) (lf 3162439) (lf 128658296356966))) (node (node (lf 25840603766799) (lf 4094074931) (lf 1585320401323098144) (lf 128652524994576)) (node (lf 7969822190145161576596) (lf 35738222026781) (lf 843855) (lf 15435874339)) (node (lf 35736342700049) (lf 1679437) (lf 3391773) (lf 15704342595)) (node (lf 1053944579064430763) (lf 9003002018649834406036) (lf 3490139) (lf 1053944579064430763))) (node (node (lf 1187857) (lf 9002857885867424759956) (lf 1892455) (lf 126454038577176)) (node (lf 102815008792731) (lf 1441187618644951072) (lf 134706483716275) (lf 128654538260526)) (node (lf 368681) (lf 647183) (lf 3244331) (lf 14362124374)) (node (lf 8707709976289488486540) (lf 1777753) (lf 3228009) (lf 8707709976289488486540)))) (node (node (node (lf 1368207) (lf 35737416622121) (lf 1558296054712647706) (lf 3408249)) (node (lf 1237015) (lf 66524279136281) (lf 66527500754985) (lf 133051376877596)) (node (lf 1302559) (lf 14430052551) (lf 1693419988130136120) (lf 113262180548666)) (node (lf 127005875364007) (lf 63228026183699) (lf 3375425) (lf 983136))) (node (node (lf 2885804043) (lf 63225610002451) (lf 68725987057749) (lf 86871082516496)) (node (lf 14429708439) (lf 11584825526706189451290) (lf 129758144315562) (lf 128653464518686)) (node (lf 53328528793629) (lf 15638143177) (lf 3449251) (lf 827456)) (node (lf 15637881001) (lf 7852499029) (lf 3342667) (lf 133056611369066))) (node (node (lf 43432789794827) (lf 4094074901) (lf 133606435250403) (lf 85772107743256)) (node (lf 1269787) (lf 68723570860061) (lf 1941737) (lf 1015843)) (node (lf 88521357631641) (lf 761933) (lf 3408159) (lf 117661569302606)) (node (lf 3288703019) (lf 1540279456911474758) (lf 3375457) (lf 3288703019))) (node (node (lf 792713258540826760) (lf 1396146674501828646) (lf 7047274535) (lf 10201563160)) (node (lf 102265185861787) (lf 811075) (lf 134156727763122) (lf 102266795671606)) (node (lf 1876137) (lf 13893189830) (lf 3211569) (lf 133055269191766)) (node (lf 26941189316623) (lf 66526963769431) (lf 3244397) (lf 26941189316623)))) (node (node (node (lf 1630375) (lf 11215841098488869093392) (lf 120960977617098) (lf 3539321)) (node (lf 47832447000599) (lf 66524816023577) (lf 1049465172316979368) (lf 95668115193886)) (node (lf 1288047087694561294) (lf 15503843527) (lf 68726792364093) (lf 12483076154)) (node (lf 3288670247) (lf 120410953392339) (lf 3522881) (lf 15704342629))) (node (node (lf 5033517067) (lf 133602945179827) (lf 121510733455517) (lf 9664200720)) (node (lf 31338296188951) (lf 102816351084699) (lf 68726792233005) (lf 11677319203)) (node (lf 35736342749201) (lf 120410416455883) (lf 3211529) (lf 16241279040)) (node (lf 58827831894059) (lf 14832804051) (lf 3359063) (lf 16241361010))) (node (node (lf 13892722831) (lf 12685058227) (lf 827491) (lf 102264782405656)) (node (lf 50031738724379) (lf 103916399665309) (lf 15839592624) (lf 11677491246)) (node (lf 88521290514576) (lf 14832738507) (lf 3178789) (lf 15369617486)) (node (lf 4094042157) (lf 119311441748167) (lf 3514795) (lf 4094042157))) (node (node (lf 3422724115) (lf 101717107957911) (lf 6912794663) (lf 100066027552796)) (node (lf 33537319477275) (lf 1745097) (lf 66528306159701) (lf 117659958689846)) (node (lf 125356406571176) (lf 113813011087502) (lf 3326259) (lf 14630559834)) (node (lf 3154468879) (lf 66526963769429) (lf 3244399) (lf 3154468879)))) (node (node (node (lf 11342585993) (lf 11879702697) (lf 1810525) (lf 3391869)) (node (lf 47832447049751) (lf 101716906541208) (lf 7315742763) (lf 10603749406)) (node (lf 720663361889681550) (lf 7047028807) (lf 1711436585126035516) (lf 133053390143546)) (node (lf 7046897705) (lf 119861130461395) (lf 3227973) (lf 983141))) (node (node (lf 112710479126669) (lf 133053122248883) (lf 121510666272924) (lf 119856431841296)) (node (lf 84628054252200188107194376) (lf 102816283967642) (lf 15906480301) (lf 13825064995)) (node (lf 53328528777241) (lf 119860593524939) (lf 3424537) (lf 14362001475)) (node (lf 129204361732267) (lf 16443449557) (lf 3539287) (lf 129204361732267))) (node (node (lf 11745353871) (lf 12416622741) (lf 1876195) (lf 117657945423896)) (node (lf 50029859659787) (lf 35738222010401) (lf 1666395641519816754) (lf 11677728814)) (node (lf 352291) (lf 1062970472097464460) (lf 3309861) (lf 13825409102)) (node (lf 12684992683) (lf 972895731106496662) (lf 3309923) (lf 12684992683))) (node (node (lf 3422773267) (lf 101167352037526) (lf 127008828350631) (lf 113260167282716)) (node (lf 88521223397525) (lf 125358554317000) (lf 68727597867061) (lf 15369420854)) (node (lf 10847144907794660253730) (lf 6510190609) (lf 3506487) (lf 133055537627226)) (node (lf 97318524477583) (lf 66526426767385) (lf 3391859) (lf 97318524477583))))) (node (node (node (node (lf 1368201) (lf 96218677297294) (lf 119311240331416) (lf 3342709)) (node (lf 10182981059645553156114) (lf 35737953558553) (lf 127008761233574) (lf 15369207836)) (node (lf 103914386186381) (lf 127007486189767) (lf 66528305946681) (lf 12214829110)) (node (lf 127005875314855) (lf 63228026200147) (lf 3506491) (lf 15435874400))) (node (node (lf 1006739467) (lf 63225610018867) (lf 68725718605909) (lf 3383707)) (node (lf 14429659287) (lf 1414163272303001642) (lf 129207851638955) (lf 10604027934)) (node (lf 1318945) (lf 7047028745) (lf 3293443) (lf 14362001472)) (node (lf 12416589993) (lf 7852433491) (lf 3211591) (lf 133056342933606))) (node (node (lf 43432789811215) (lf 7852171315) (lf 1859683) (lf 133050571571216)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 843823) (lf 15704342563)) (node (lf 53328528744465) (lf 630859) (lf 3490077) (lf 16241279043)) (node (lf 128654538801323) (lf 1761367) (lf 3539291) (lf 128654538801323))) (node (node (lf 97317584773257) (lf 1499191) (lf 7047274595) (lf 128653061865496)) (node (lf 120407194837147) (lf 581699) (lf 133605898215603) (lf 133052584837166)) (node (lf 10773348927599370633250) (lf 5302214727) (lf 3309867) (lf 15369683030)) (node (lf 1433647) (lf 53332287348821) (lf 3309929) (lf 1433647)))) (node (node (node (lf 1630351) (lf 35737416622097) (lf 1558296054712582170) (lf 3424633)) (node (lf 17044108140563) (lf 66524816023605) (lf 13282128667113555558440) (lf 10469965852)) (node (lf 17044242358287) (lf 15503794375) (lf 1693419987324829752) (lf 117660227125306)) (node (lf 15503581351) (lf 102157552558725185994768402) (lf 3408193) (lf 1015904))) (node (node (lf 5033287691) (lf 92487031301390908245950482) (lf 68725987057741) (lf 95667175669776)) (node (lf 118209782210711) (lf 1414162721943142426) (lf 129207784521898) (lf 133051511095326)) (node (lf 18144022437905) (lf 1044953874296258696) (lf 3514795) (lf 1876032)) (node (lf 8560118009301034123400) (lf 6241820693) (lf 3162451) (lf 15704457322))) (node (node (lf 43433863667727) (lf 7852236853) (lf 128658297356515) (lf 86871619387416)) (node (lf 17044376608779) (lf 68723839311925) (lf 15906709681) (lf 100067235512366)) (node (lf 88521357631633) (lf 893005) (lf 3440927) (lf 119860592590926)) (node (lf 4094009387) (lf 1540279456911474710) (lf 3408225) (lf 4094009387))) (node (node (lf 792721505079378056) (lf 1396146674501828630) (lf 57731273252903) (lf 86871887822876)) (node (lf 119857371906203) (lf 630857) (lf 133605831098546) (lf 12214337590)) (node (lf 1482925) (lf 113813011087502) (lf 3162419) (lf 14362280022)) (node (lf 3288719399) (lf 53332287348761) (lf 3309933) (lf 3288719399)))) (node (node (node (lf 891803995751956616) (lf 97318524526737) (lf 120960977617050) (lf 3187075)) (node (lf 30238650327059) (lf 101717107974297) (lf 1925227) (lf 100066161770526)) (node (lf 1288046537603203086) (lf 15503909063) (lf 1711436585663037532) (lf 15369453626)) (node (lf 3825606697) (lf 133605092925651) (lf 3547567) (lf 15705350250))) (node (node (lf 15944059559947) (lf 133603213615283) (lf 121510733389981) (lf 9664225296)) (node (lf 48932092846103) (lf 103366643826858) (lf 13429720636300764741676) (lf 12214255651)) (node (lf 53328528793617) (lf 129206509478091) (lf 3178773) (lf 983104)) (node (lf 90068884478223274941366282) (lf 16443416787) (lf 3408215) (lf 1015928))) (node (node (lf 96217938927759) (lf 12148170901) (lf 860261) (lf 10201071640)) (node (lf 32437673615379) (lf 103916399599773) (lf 1990771) (lf 113261375242286)) (node (lf 88521290481808) (lf 15906480331) (lf 3195173) (lf 126457662455886)) (node (lf 7315267629) (lf 119311441748119) (lf 3539297) (lf 7315267629))) (node (node (lf 1812127763) (lf 828762948696850582) (lf 128108608643271) (lf 102265050841116)) (node (lf 51131384569877) (lf 1876169) (lf 66528306159669) (lf 119858981978166)) (node (lf 1368103) (lf 6510207053) (lf 3359031) (lf 15369715802)) (node (lf 3154436111) (lf 66526426865689) (lf 3285391) (lf 3154436111)))) (node (node (node (lf 11342651529) (lf 11879702673) (lf 53332555817045) (lf 3416479)) (node (lf 10671562903) (lf 1531963) (lf 59930564976683) (lf 113260301500446)) (node (lf 87971601793174) (lf 729161) (lf 3162371) (lf 12483231802)) (node (lf 7046766601) (lf 133055269994707) (lf 3260741) (lf 1876088))) (node (node (lf 94568470151309) (lf 133053390684339) (lf 6510321753) (lf 9664462864)) (node (lf 119307817394313) (lf 1548349) (lf 876647) (lf 14362001443)) (node (lf 35736342732817) (lf 128656686547147) (lf 3490073) (lf 14630469699)) (node (lf 129205167038635) (lf 14564368533) (lf 3359067) (lf 129205167038635))) (node (node (lf 13892837519) (lf 16443187381) (lf 1908965) (lf 119856968712216)) (node (lf 50031738740763) (lf 1441187618913452080) (lf 1666395641519685682) (lf 11677769774)) (node (lf 417827) (lf 1695823) (lf 3326245) (lf 13825441870)) (node (lf 15906218155) (lf 118761685926038) (lf 3342691) (lf 15906218155))) (node (node (lf 5570256915) (lf 100617260679318) (lf 127558852821190) (lf 117658213859356)) (node (lf 103914654638235) (lf 1630279) (lf 112434528969722038816768052) (lf 126456051843126)) (node (lf 100617059377319) (lf 6510157841) (lf 3522871) (lf 14630715482)) (node (lf 96768768688294) (lf 119311441764505) (lf 3424627) (lf 96768768688294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152a3dcc0a707c1 0x1eee2c6854b8c4e 0xfec33247bd8222 0x1f06313858c8f7f) (w 0x4423e1c7bb05c5 0x14c42ca47c581be 0x1e1a3e3c2e50b2b 0x164a3dfc7a90f7e)) (q (w 0x1f262a882e50a5e 0x16443e5c6110c1d 0x1f3e00583728f9b 0xf943e8c31307c2) (w 0x1f5606f87128fa7 0xf823ebc44d08fd 0x1f3c1f147d98016 0x1f7620082fc8fb7))) (q (q (w 0x17422b5c6270ad5 0x1f8630787df8c22 0x182a3f1c54b0b99 0x189c2e647e58c4e) (w 0x160631385808fcf 0x172c2ae47e98b9a 0x1fae17881670b42 0x1fb628687cd05c9)) (q (w 0x121c3f7c00d06e5 0x1f963f285768fe3 0xdb23f9c33b0829 0xc441b647f585fe) (w 0x1fe61cd84148fef 0xdc23edc3110fb5 0x14c42a947fb866e 0x37c3fec1130aa7)))) (q (q (q (w 0x20060d884aa8fff 0x81a401c05506e5 0x1840c588058382 0x202611c82b6900f) (w 0xdca405c09d0f89 0x1641b9480d85fe 0x2046020880c901f 0x44a409c08d04f5)) (q (w 0x205e09c881581be 0x206609c81350c7d 0x15ba40dc18f0909 0x8bc2aa856f8c2e) (w 0x2bc092481d82ce 0x2086144826c903f 0xe5c1ef83bd09d1 0xcac23d84949047))) (q (q (w 0x209e16382de904b 0x452414c25f0a09 0x8ea415c1330122 0x16042c6482d84a6) (w 0xb1c17082a7105f 0x18242ce48318272 0x10ce21982f10b92 0x4522e4c18d0901)) (q (w 0x173a419c2e30f76 0x48241ac61d0c3e 0x18c379483780c6 0x14cc30d48398d9e) (w 0x20f614c80c09077 0x164c41fc5d50ba5 0x14b6296857a9083 0x187c2c7457b84e2))))) (q (q (q (q (w 0x211617188438c3a 0x1734423c6270b7d 0x212e29785869093 0x15342c1c61f0b05) (w 0x212e42585c4909b 0x1f72427c8470c35 0x18c36e47dd87fe 0x189c2bb48518ea2)) (q (w 0x21563f2827090a7 0x163242bc7cd0a19 0x216e138885990a6 0x15f242ec2250551) (w 0x1544138885f8a5e 0x218e30885b890c3 0x219e1e888658a9e 0x182c434c6270b69))) (q (q (w 0x21b6296854e90d7 0x1c9c37a82890edd 0x21c60c6827e90df 0x1be437a83ed0e09) (w 0x21d643485cc90e7 0x154243bc61f0c39 0xa243c6452f8a5e 0x80a2a8c6f90e56)) (q (w 0x14942b8487980c6 0x5d2292c55b0462 0x166417845718ece 0x21f63d1817490f7) (w 0x14ae0b3852b0abd 0x13aa2afc5b507a1 0x220622e887f88c6 0x492441c84105c5)))) (q (q (q (w 0x704256488581d6 0x22260318124910f 0x1702445c44d0955 0x223e2db888d8c3e) (w 0xdca448c44d09dd 0x124c24248938622 0x219c08a48958306 0x22660c68484912f)) (q (w 0x1a7a44dc18d040d 0x1de244ec6ab098a 0x22863d3889f8712 0x228e34f84c10d59) (w 0x229616382c50d21 0x229e34682c50e39 0x22a633982d30dd5 0x22ae34582d30f61))) (q (q (w 0x1b4c456c4c90e49 0x22c63e48114915f 0x22ce3a684c50ed1 0x22d622e846309d1) (w 0x1ba225ec4bd09a9 0x1e2245bc6d907da 0x22ee36e88b98986 0x1a0c3c7842b0ee5)) (q (w 0x22fe248832e917b 0xdca2f5c6270bd5 0x83c17248c1862a 0x17fe30885fe9187) (w 0x189c2fd48c58b0a 0xdca464c58d118f 0x1841b948cb8626 0x47a467c313119b)))))) (q (q (q (q (q (w 0x234e05188d1829a 0x23560b4816f0535 0x235e28d884305c1 0x187c2bc48d985a6) (w 0x20ec2fd48db8bfa 0xcbe0d6832e8bf7 0xae241dc01306e5 0xaa246ec25304b6)) (q (w 0x238617088df905e 0x1554471c6170a3d 0x142a472c1670002 0x13d428648e78912) (w 0x23ae1fd850c91d3 0x17f2476c4f30d61 0xa2439945fd8c3e 0x23b435948ef8f5e))) (q (q (w 0x148428f800091db 0x148600a83728a3f 0x492478c4f309bd 0x1f9428748f39076) (w 0x76c0e448f584e2 0x23e6290820691ef 0x23ee14382890cd5 0xb8447ec82f0555)) (q (w 0x1c7c0da86e891ff 0x1b3c14486d2836b 0x3a403081c29203 0x14c629885889207) (w 0x23aa2c4c33b0951 0x117422848eb851a 0x24162c0861a88a3 0xdd2483c05f0245)))) (q (q (q (w 0xcec1b849098676 0x243614482e49217 0x81a487c7e10a1d 0x80a488c1770362) (w 0xa2434d49138382 0x245e182836c922b 0x24660ee81e10405 0x16ba48dc22b0551)) (q (w 0x24762cc85af8c2e 0x1d7a2d5c6170b55 0xcec20d491f89e6 0x120e24484829243) (w 0x1cda491c17704e1 0xc141f04925851a 0x24a61cd841a924f 0x142a495c2cd0cf1))) (q (q (w 0x541f1485590aa 0xeec17e492d8022 0x24c60318370925f 0xbf2499c32907bd) (w 0xc4c1f14935866a 0x24e61da82fc926f 0xdba49dc3f30a19 0x186c28e493d8016)) (q (w 0x238c2cc45338a66 0x9fa2ccc2f10002 0x8e415e48e38472 0x1d8406a867e927f) (w 0x113e22e844e9283 0x10f2441c8830889 0xf7a21dc43b05f2 0x1f743dc49438736))))) (q (q (q (q (w 0x251e1e084e8928b 0xdb24a4c399082e 0x24cc1f1494b8676 0x149629281669267) (w 0x253608887e30889 0x253e20d8355082d 0x13ba4a8c0930221 0x187c2a649538472)) (q (w 0xaa4426811292ab 0x4524abc2c7026a 0xb824acc26f10da 0x215c170495b85a6) (w 0x257607582b890af 0x14ce20585330b7d 0x13a424484f10a11 0x25542e0495f88fe))) (q (q (w 0x37c20787c512ab 0x111416e850c92c3 0x258e068811085bb 0x259617e83950679) (w 0x103a4b3c31107c5 0x212422249698846 0x18024b6c40d12d7 0x25be2e284db0baa)) (q (w 0xccc294858b0b59 0x8e436849718002 0x25d60a8812292e7 0x13aa4bbc09f00b2) (w 0x39c09049798472 0x140c25d817492f7 0x217e42f85ba92fb 0x25fe36882bf0575)))) (q (q (q (w 0x11124c0c86d04dd 0x9ca3efc5b90fbe 0x174c2ea857d08ea 0x219408a4983813a) (w 0x219c0884985879e 0x124c2404867813a 0x1baa4c4c187130f 0x4cc328498b8846)) (q (w 0x263e2e78444931b 0x17344c186270abd 0x61414c827c8abf 0x2742af84449307) (w 0x168e2d182f08abf 0x2d409380c50ca1 0x143422283d10502 0x187c30685cf0b6e))) (q (q (w 0x1bac21185170c3a 0x2d627883bd0786 0x261a4c8c98b0889 0x261e0ba81898312) (w 0x11fc4c9c0150901 0x261c0b4897c932b 0x25f622684e90a06 0x15da4cbc0a90ca1)) (q (w 0x15de13784450fce 0x145a3f3c8430a39 0x13143714999906a 0x2676093811e9337) (w 0xf422ddc5d50b75 0x131436b499f811a 0x268e45b86dc9343 0x175c4d2c59512b5))))))) (q (q (q (q (q (q (w 0x15fe2cb857e934f 0x26a61ed801307bd 0x26ae1b8800f06d9 0x24f649b83131279) (w 0x1b5a4d6c2c70da5 0x26be37184c51356 0x1424235899f0169 0x187430f860d0b6e)) (q (w 0x1ba427884230a2e 0x1b8c36e80b58dd6 0xef44d486d91346 0x1b6c4d784a309d2) (w 0x188c28e499f8962 0x26824d1c5d30baa 0x1b8c4cf89af0676 0x143c2368820933f))) (q (q (w 0x26c623583d0935f 0x267a4d9c7df07a1 0x1a524bec6e112fa 0xbf24cfc62f00b2) (w 0x1b844be89b58972 0x26de008827a92fb 0x13a427782590a09 0x19ca4ddc44d1373)) (q (w 0xafc06680f50216 0x147420680f5824e 0x173430d85c31322 0x16d42dc86270c22) (w 0x26ac36b8301079a 0xee41da86d9116e 0x1bac17e8423072e 0xe0425886e10972)))) (q (q (q (w 0x42e36e86e312fa 0x17c31781370d29 0x1b5c2dac37300aa 0x11141e682ff0602) (w 0x187c2e685b7116e 0x102c2df85c10c4e 0xe5c36c86eb0846 0x42c198835705fa)) (q (w 0x1b8c4be83810dc2 0x274088410b8dba 0x1b6c1cc89b48b83 0x42e370897d0216) (w 0x14042d085cb0c09 0x69c13e450185e2 0x174443183ce8c4f 0x26d6009827e9323))) (q (q (w 0xbc24dec1c3095d 0x12244ca459d8b3a 0x270618a8486937f 0x11344e1c3150fe1) (w 0x8dc19e89bc938b 0x11344ca849302ea 0xe641db84eb138a 0x1b8425d84b905fa)) (q (w 0x42e085844d12fa 0x102c4bec3311355 0x26f62dc86110b86 0x26aa4c6c98d0d29) (w 0x146a4e2c2fd066e 0x37c20749c789e2 0x272e2d082f09393 0x267e09c814b133d))))) (q (q (q (q (w 0x48a4e2c6e11389 0x273e05689cd80a2 0x4e40a586950c5e 0x27144d049d1824e) (w 0x247417849a18dc6 0x17162ea85c4923b 0x9ba2dfc7c10b7d 0xf2c28747c1813a)) (q (w 0xf2e367890104de 0x271608f800b0241 0x4e42af49d381ca 0x275625389aa8abf) (w 0x3944e981090576 0x8e4367855f0d2a 0x1b5c11286d90dc6 0x11143f482a893af))) (q (q (w 0x241a4ecc13901be 0x5244d94907813e 0x53448349b3812a 0x26cc4eec65113b7) (w 0x40409249df8d9e 0x2786055805f0246 0xb1c4ec869513be 0x102421e89d70da2)) (q (w 0x108c36b82250db2 0xb1c4ec49d78dba 0x157c36782390da2 0x11122afc423044a) (w 0x19cc0a089a7934e 0x19444bb808b0c5e 0x1b6436789011366 0x3f407849b38da6)))) (q (q (q (w 0x2ac02f8123024a 0x275c1e289b30472 0x108c20489a105f2 0x22dc369855f0d2a) (w 0x13a44cd86d70dba 0x1b8c36c84ed0dd2 0x2540a4857681fb 0x1b4c367890113ba)) (q (w 0x89436c843d13c2 0x1b4221ec6dd0dae 0xf2c07c823901aa 0x165c309857d0a92) (w 0x11ac2e985d70baa 0x19cc4548143088a 0xf2e3698423044a 0x524222846b121d))) (q (q (w 0xf2c0458651052a 0x3f421e83c50106 0x22dc369855f0d2a 0xbe44cd86dd0846) (w 0x102437186e91342 0x3f637584ed0db2 0x14221e2c33d0951 0x135430f84890c1a)) (q (w 0x5d428d82230c3a 0x17bc25b81cb03b2 0xbc431785a10b96 0x1b5c1bc837706f6) (w 0x125c37086df0daa 0x3d428d43cb8846 0x170c310844512d2 0x3c207ac4230ba2)))))) (q (q (q (q (q (w 0x2ac0628125029a 0x254c34a865100be 0x1b4c480855f052a 0x1844307850d0502) (w 0x1394254833101ea 0x3d221ec4f10812 0x2344d844e592fa 0x1434140890104f6)) (q (w 0x18442dc860f0a12 0x2d41e5843d09ca 0xf0437586dd116e 0x3f427885030786) (w 0x1ba44d083a30216 0x26ba05ac6d90dc6 0x3f636986cf1202 0x3341e5c05f0249))) (q (q (w 0x28436882c70552 0x15f42c380fd0472 0x11142e985d50c26 0x1a544bb862f0296) (w 0x101421186d30abe 0x1ba44cd86d70dba 0x8941f286d90dc6 0x2d41de84ed0dd6)) (q (w 0xb1c4b940b59342 0x184c2be82e101fa 0x11142e985d50b26 0x194436982950292) (w 0x8944d483e50fba 0x268417c86e109da 0x1b7421186e30dd2 0xa544cb40fd816a)))) (q (q (q (w 0x26a2202c6d31202 0x2d44d080fd077a 0x1f3417040b58dd6 0x26aa21ec50f01fb) (w 0x157e36b84e58676 0x2d436d86e3098a 0x15de1dd89a8816b 0x14222d0c05f06e5)) (q (w 0x1ba44ca88b70912 0x16144d682ac8b73 0x26a42dc860f0c22 0x252406682b50da2) (w 0x13bc11284f10362 0xcf427486eb077a 0x257a156c6dd05f2 0x3d4308860f062a))) (q (q (w 0x1ba427484f1116e 0x3d418883da81eb 0x1bac156833b0db6 0x222c1de83c30782) (w 0x1134254833109d2 0x3d636e80b50216 0x26e2156c9050a35 0x2d422686e101ea)) (q (w 0x3d614a8856816b 0x20921e1c0470225 0x118c41443db88be 0x141623185048b73) (w 0x6da24ac45f0929 0x115c24741b782ba 0xcce1748332891f 0x13fa0dcc15d0371))))) (q (q (q (q (w 0x57c11844ff88b6 0x8be0af822e8463 0xe4a25bc459096d 0xbac1c7439385d6) (w 0xe461758390871f 0xc0a0bec15b02f9 0x584224430385ce 0x5860b0844a8893)) (q (w 0x260a225c307117d 0x57c40e45d3814a 0x187617489708c1f 0x2293c5270001) (w 0x148c00045298a52 0x148e2aa81668003 0x59a2aac55702cd 0x156c0b345578ab2))) (q (q (w 0x59e2ae81668ab3 0xbc22adc59b05e1 0x17d426542f18b3e 0x166e2f984ca8abb) (w 0x1512265c5f90995 0x184429e45458c3e 0x14fe2ea853e8a7b 0x15022a3c5d50a8d)) (q (w 0x165c2a445418b2e 0x165e30b85d88a93 0x15822cfc6170b49 0x18642aa45618c2e) (w 0x156e30c855a8aab 0x17922d2c6090bb5 0x182400045d58c12 0x155e30485568003)))) (q (q (q (w 0x15622cec6090b39 0x17dc17845598bee 0x149e2e5852685e3 0x15a22e5c5cb1395) (w 0x162c2ba45698b16 0x14a62c585288aeb 0x582224c2ed0891 0x1154224416185da)) (q (w 0x58622a81608893 0xf6a229c45d08a5 0x11844c343db834a 0xfc41f485ca8b17) (w 0x17660c8823a87d3 0x20b22edc3170739 0x241428c427584ea 0x17ce16282e08bcb))) (q (q (w 0x17d6245848d0fd5 0x26aa2b9c5270ae5 0x12fc37145f7866a 0x18261da89468bf3) (w 0xede27583b709dd 0xdb2308c1130d29 0x255420846178682 0x45404c85288c33)) (q (w 0x1fae168852a8c3f 0x103a40ec33106e1 0x259a412c51d109e 0x1fbc24248298702) (w 0x213e29485de905b 0x12124a3c38109d9 0xf8a4a9c48902ee 0x211428d4955862e)))))))) (q (q (q (q (q (q (q (w 0x2116279842b05a6 0x204a4afc095079d 0x4bc4c24813844a 0x17ba4b8c3f30126) (w 0x7644b9c4b70b96 0x15542f1848e92ef 0x213e427844892fb 0xf34238c47109b5)) (q (w 0x261e19d84189307 0x25424cbc4131355 0x2ac09149a1825e 0x26be1a5861c935b) (w 0x14624d8c22509b9 0x33420c49b390ee 0x275e1c083de9397 0x102a4ecc5ff0b85))) (q (q (w 0x3c1f1496f92de 0x277e0a1888293bb 0x13a21c8c91d0721 0xd8c1e649e1889e) (w 0x102a4f1c5c310c6 0x278e4f189e586c2 0x278a4f3c19d091d 0x28c1ef49e98712)) (q (w 0x12a4198840a93d7 0x27b605a844d0702 0x12da4f7c14905c1 0x27c628b851b03b2) (w 0x11fa4f9c5ed096d 0x146a4fac30b0922 0x1b4c37584f305ba 0x44c06e852885bb)))) (q (q (q (w 0x1a544f886250aa6 0x25bc1c0838d13d6 0x168c2f685dd0892 0xd941bb859d0b96) (w 0x1b5436f844306c2 0x13141f284c10d6a 0xfec32886eb09e6 0x1ba445b83f907ea)) (q (w 0x89422484dc8887 0x1014295827b0bbe 0xb3c0ce82811202 0x146c284850d03b2) (w 0x231c43b87cb0a2e 0x11142e685cf0ba2 0x1b4c37584f313a2 0x130422189e90db2))) (q (q (w 0x1ba435a86df098a 0x11344fa44439316 0x9ea4fbc10b13d3 0x27dc4cd49f9852e) (w 0x27ee26086e50dce 0x1b8c3dcc3170f71 0xf941fd8651098a 0x27fe4f4899a93fb)) (q (w 0x27f637489fd116d 0x1b4a500c4c10dc9 0x1c03549d193a2 0x49c243862f001a) (w 0x173c222831706f6 0x27b4254888d06b2 0xbf426286e3089a 0x27ec37080b5072e))))) (q (q (q (q (w 0x27fc22186e713fa 0x27ee50084430dce 0x42c17a89bb1335 0xe0422186e70dc2) (w 0x27f44fd86d913c6 0x113437149ff9402 0x2d417983c5098a 0xe04373840906be)) (q (w 0x1b644ff8a0113c6 0x110e4fe844313f6 0x12a24f1c9d10889 0x262c22149fb889a) (w 0x262e18584848887 0xe4a4fec37905e1 0x1ee1e683d100f6 0xe4e08584910fad))) (q (q (w 0xe4a4ffc42d0dd5 0x1304372810b061e 0xde448e807a8217 0xe6405a439386c6) (w 0x1f5a48ec6e105fa 0xce448e8491061e 0x1304372810b13f6 0x14244f3850c8217)) (q (w 0x18543fe8694923b 0x105c48e80cd01ce 0xf342ad83810bc6 0xd8c1b283790882) (w 0x1ff620e86d50dbe 0x178e2ad85e31239 0x1b624f3c0510241 0x13cc21788b70ffa)))) (q (q (q (w 0x10c433986e90dce 0x1b8c36d810b0dd6 0x178a3fec443098a 0x1ff4434860b06f2) (w 0x1b9c375842f09e6 0x1ba436a86df0216 0x1b6c26286e3116e 0xe3a085c9ff0886)) (q (w 0x1ff626e84db0102 0x13cc2f1860b118e 0x2d24ffc87b0b5e 0x1122501c39b13d2) (w 0x27fe2e589ff0bba 0x281625c83390951 0x1b7c217837913fd 0x280c37383c70daa))) (q (q (w 0x131437184c10dca 0x1ba4375842d0db6 0x1aa085c10b0886 0x29c4c649ff86b2) (w 0x2c44aa498d815a 0x42e21f810a940f 0x27c2504c39b1351 0x178c2f6860d10ee)) (q (w 0x17b22cec4f30b3a 0x17564f8891d0baa 0x16dc43488770c16 0xddc2ce8385079a) (w 0x1304262836306f2 0x1b5436f86eb09e6 0xe1608586d90dd2 0x13142f1886b0725)))))) (q (q (q (q (q (w 0x17a22cec37706f2 0x764124819d0a56 0x146c284850d123a 0x21a443b860b0a2e) (w 0x26ec1c083cd0b6e 0xd8c262859d0746 0x39c4f3419d86f2 0x50c09c86730d2a)) (q (w 0x174422281270da6 0x67427d839310c6 0x1b841bb837b0c5e 0x1ba435a86d50dbe) (w 0x130437286eb0db2 0x1b8c1c286e70216 0x67622186db098a 0x174443b87cb0ba9))) (q (q (w 0xddc4f184f30b9e 0x1b9450186e706f2 0x1b6c26286e30982 0x67408586e90dd6) (w 0x20d4222419d8886 0x11121c2c51b0493 0x2d21c9c2e11082 0x167637089bb05ea)) (q (w 0x11244f885fb0ff9 0x21ec2ee85ef0b5e 0x1b7c24b83770b96 0xfd41f683f90daa) (w 0x1b9c500846509e6 0xf940858a091336 0x67422186db116e 0x1212085c6eb0dd2)))) (q (q (q (w 0x67628484890322 0x5f20d7c021035d 0xc3c24344438ac6 0x11122f7c1910bab) (w 0xb144ef46b59322 0x2646131850490d7 0x11344fd83550789 0x266e18b83e0878b)) (q (w 0xaf415d82550479 0x42e08586dc847b 0x105c27680cd10b9 0x279e1c083cc93c7) (w 0x9e24f8c33f0831 0x10d417e4a018472 0x15940db4435886e 0x2b44cd4a038aae))) (q (q (w 0x9f4129823e9417 0x2ac0c8823f84fe 0x283e25c84a8941b 0x1052508c0b11335) (w 0xb1c1704a13873e 0x285e16382e2942b 0x220a010c0210191 0x6fc15b4a19858e)) (q (w 0x52450c4a1b8472 0x287e0488110943b 0xae24e5c41d1395 0xec0344a218472) (w 0x28961ce84e89447 0x289e0b085970a45 0x1fd2514c33706d9 0x211c1e6840b0662))))) (q (q (q (q (w 0xc4423f47f590d2 0x1644c681229457 0x4cc0a386950c5e 0xecc3f9498d824e) (w 0x28be19a87f6945b 0x1846020805f0c21 0x18742d482ef0605 0x103401980770a52)) (q (w 0xbbe1e783cd0816 0x15b22d4c1df0385 0xcca10ac2150aaa 0x257a2aac87b0b56) (w 0x1541b8456d87de 0x42c3e886d68c3b 0x28c64cf88c092bf 0xf8a519c4350831))) (q (q (w 0x28d620583810016 0x263422285cd108e 0xcc419b87dd0ca2 0x1b8418887f706e6) (w 0x28de1f2810b0dae 0xbba51cc3030799 0x28dc3e842ef8712 0x260a51bc10b0dae)) (q (w 0x28b24c1c869118e 0xc1c1b64a2d8776 0x28f619d87f69477 0x240426e822504f5) (w 0x14342338281080a 0x174446387cb0a12 0x283a202c4450b9a 0x1f4c2024a0f866e)))) (q (q (q (w 0x1bac2798a370dc6 0x42c36b86db13a2 0x139437486e70dba 0x1b4a202c10b0dae) (w 0x186c16e49d19462 0x1fd416ec5cd0c16 0x28c608586d70712 0xcec3f989970831)) (q (w 0x20d641a851a946f 0x1b4c4cf88a90709 0x28dc21a86eb09e6 0xcec1b68371060e) (w 0x1b9c3708a310db6 0x22a636c810b0dae 0x1bac279898305b9 0x1b6a16ec6e30712))) (q (q (w 0x22dc45482dd09ca 0x42c36b84050db2 0xb7637486e70dba 0x1fc2202c4f30a35) (w 0x1f8422247f18622 0x12244cf85090fc3 0x13cc18a847f06e6 0x42c36b86eb0da6)) (q (w 0x42c36b87f1116e 0xb7422986e90dba 0xb7437285f90dce 0x22a604e811485bb) (w 0x183a4c1c3890fe9 0xc544014a318486 0x172c30284fe947f 0x290602083728c0b))))))) (q (q (q (q (q (q (w 0x24f61cd833b1279 0x240441089530a1d 0x1b4c11282390d9e 0x14340ce890092a7) (w 0x18120cec4ed09e2 0x147428b824f0756 0x2d41ea836c849f 0xecc05a4605866e)) (q (w 0xdcc4cf84449203 0xf343fa82ff0b9a 0x26f636986d9137a 0x1fda3e3c7c70bad) (w 0x4dc2224a438682 0x223434a862f0b9e 0xe04205805f00aa 0xcd405386db12ce))) (q (q (w 0xc443fb83730662 0x101c37285f907ca 0x1b7417982f90c0a 0x181608586d705ba) (w 0x27dc4f489ed0db5 0x2c4b3462f927a 0xdcc3178a430736 0xe5c05a462f8622)) (q (w 0x28d24f4c6e105fa 0xca41b9836d0662 0x24f649e86db13d2 0x24f44f4c4bf0dc9) (w 0x1734423862f0dc6 0x1f74328898d088a 0xb7436e86e10c0a 0x18161f2810b0dae)))) (q (q (q (w 0x18be17982f90805 0x1b5c20483150c2d 0x184446046178216 0x185c36d8417019a) (w 0x1b5c1dd83b30b3a 0xca4416459d8216 0xb742ce84030922 0x1814317810b0dae)) (q (w 0x1b7422285d70aa6 0x25fc171459d87ca 0x135410486d3142e 0xcb44dc84a3094e) (w 0xe0406680b505ea 0xcec36d87f5081e 0x1bac08586d70dc2 0x27a4198884707ca))) (q (q (w 0x16542ce86e31356 0x1b7422285d70b9a 0xf9408586d705ba 0x1b722cec6050db2) (w 0x2404201461793a2 0x16d619485b49203 0x24041de83b313c1 0x167430b85b50806)) (q (w 0xb7436e810b0dae 0x1274153459d8c0a 0x1b6a2dac2c70a3a 0x22dc4d5833b137a) (w 0x42c36b80b50702 0x254c2da86d0816b 0x1b94369819d044a 0x175c298857f0dd6))))) (q (q (q (q (w 0x17443e585cf10ee 0x42c36b8315088a 0xe6449a89aa833b 0x6741c087f50db6) (w 0x1b5c37084450b9a 0x42c36b89d10216 0x17e405a88b70db2 0x1b3a05ac0b50dca)) (q (w 0x205404e86d1127e 0x17c34a419d822a 0x3344dc84a7033a 0x1b6c3fa840f0702) (w 0xdb402083310676 0x42c36b86e106e6 0x1b5c17a8309108e 0x1c242419d8216))) (q (q (w 0x1b8c24883070896 0x154c0ce86e5097e 0x1b6422285d70b9a 0x1b5c4af80b5116e) (w 0xc241b9419d8216 0x674369899f0897 0x1b742ce895f016a 0x1ba408586d705ba)) (q (w 0x6761aa8938816b 0x1734434884705dd 0x89427042dd888a 0x1b6c20e8a3685df) (w 0x1b5c36e80b50846 0x42c2af459d8216 0x142419085e28abf 0x270c36b45b58c16)))) (q (q (q (w 0x1bac2ce84530216 0x1bac2ce86e50bf2 0x178e0c889c08b3b 0x17e60c883150909) (w 0xbf418a84911059 0x106420b83350732 0x144c4f143358dc2 0x160c37485b509e2)) (q (w 0x265c308854d0a96 0x119436a86df06e6 0xc5407486d1019a 0x1674216842f066a) (w 0x108c36d84310ce6 0x2d420e86dd0dd6 0x27a2085c10b0dae 0x1b6c08586e30abe))) (q (q (w 0x2d436e86eb0846 0x42e05a86dd087e 0x28e219ac3b30741 0x112c17e455f8b3e) (w 0x2d4220810a8b3b 0xe241e740b58dba 0x11061c483cc8217 0x1102302c4f310ad)) (q (w 0xf4a308c36d05fe 0xaaa30bc40b111e 0x89413c46d19096 0x1b6e04889588daf) (w 0x1b7621881410709 0x113a36fc0a10245 0x1b860e08205031e 0x1be4371c37b0de5)))))) (q (q (q (q (q (w 0x1ba618983e08dcb 0xdcc18988731105 0x18c437287070862 0x1112372c1510df2) (w 0x10c41b9831310e6 0x1c1a375c6f90e0e 0x1c1a3fac6750862 0xafc441882d8846)) (q (w 0x1304379484b8576 0x132437948b78e02 0x24d62118a189203 0x194c028809f0245) (w 0x4e40a486310d2e 0x1bba49cc1270296 0x106437b493d841e 0x1be24a9c41d0846))) (q (q (w 0x257e379863106f6 0x269a4bfc05f00a2 0x10c4441498d8862 0xdec318499785a6) (w 0x269e14a8704933f 0x11142eb859512b6 0x194c33a86ef0862 0x18c24dec151029e)) (q (w 0x70415e49d18dc6 0x27a6008820493c3 0x27b6104893d0d9e 0x624fbc44d095d) (w 0x67c1a6855b0a6a 0x2ec2228321074e 0x20fc1e7850f0a1a 0x164c43487cb0a7a)))) (q (q (q (w 0xa54172858d0b22 0x52437d86f10e0a 0x23437c86f507de 0x6604f8653015a) (w 0x1bba0cfc21f0409 0xdcc37940198032 0x16002806e8a6b 0x1250cc2cd0a39)) (q (w 0x25fc08c80190412 0x6c410140058c62 0xfec4de40198556 0x194c09387070e0a) (w 0x48c37c89bd82a2 0x16318897f000a 0x1bae1bd86eb0de5 0xdec37988cb10e5))) (q (q (w 0x183a51ac00512fe 0xaa41088213048e 0x1c1c1638a1d0a36 0x194c4b6838b0712) (w 0x1bec072814d0dda 0x175c2988005019a 0x28d422285cf10ee 0x147c29b80848c1f)) (q (w 0xe2c1c186dd04a2 0x3ec01b80f912da 0xb4c22285d70a92 0x19d40ac80b30e0e) (w 0x1adc37886f50c1e 0x28d40028065019a 0xdc46586e2806f 0xde416800512fe))))) (q (q (q (q (w 0x6c415587e90dd5 0x82449e86cf0406 0x19d40ac82c50dca 0x1bdc07580e70dda) (w 0x194066897f006e 0x21ac3764037800a 0x27b44bd80eb0cea 0x2164bf80050246)) (q (w 0x103c19883750dc5 0x173442380850dee 0x4c00280cd088a 0x194c05686f507de) (w 0x25fc01b8123013e 0x1fd21c1c82d010b 0x2141c186f712f6 0x1be4377897f006e))) (q (q (w 0x2163f38a16806f 0x194a1c1c1450ddd 0x49c0918383013e 0x164bf8005006e) (w 0x494009837b0a69 0x18c201bc97f000a 0x140908037137a 0x1bda002c6f912fe)) (q (w 0xa541c940378676 0x131c37f438387f6 0xe4e26187008717 0x14d606b80db0a51) (w 0x183e14782cf05c1 0xb3c170824b0a35 0x82c10685228497 0xb1c47e8a168dbb)))) (q (q (q (w 0x108c01b89528dcb 0x37406c88e4806f 0x92c20782d10526 0x211c43b82e305ca) (w 0x175c2e685cf0b2a 0xf943e888728dd7 0x1adc37886ea8fcf 0x111400286970df6)) (q (w 0xcc401b87050fce 0xde49c833b0dee 0x14740cb81d711c9 0x1bc415d82bf05c2) (w 0x21dc12586fb0d6e 0x1bae2eb85950b9e 0x704367851f0db9 0x1bc401b824b0dd6))) (q (q (w 0x175c2ca86fb0d6e 0x37406685cf10ee 0x25a406f86ed01b2 0x1bdc2e688470662) (w 0x1bbc00286970676 0x1f9c22240378e0e 0x1fa625382068fcf 0x149a3fac18f090e)) (q (w 0x59a416c0d901ba 0xaf2435c20b041a 0x254e15d893d84aa 0x1bfc264881b0d9d) (w 0x25ee1968329098a 0x267a4bfc4f309b5 0x18436749bd843e 0xcec38089ed8986))))))))) (q (q (q (q (q (q (q (q (w 0x108c37b837306da 0x1c1c4bd86f30652 0x1bfc0068484943b 0xcb44bd86f306e6) (w 0xdc2224a358652 0x16c34b8631026e 0xf941b9836d1072 0x28744bd86f30652)) (q (w 0x131c36784bf0e02 0xdca41cc6f9146a 0x1c0426086f313da 0x105c06682aa92f7) (w 0xef41d984e893db 0x113450282fd143b 0x24e401b87e6946b 0x1c1c37786f90846))) (q (q (w 0x25ec4a5836d0dee 0x704375884a8fcf 0x1bb406680d901ba 0x1434b88150226) (w 0x175c2a984c90d9e 0x24e43838423088a 0x1bb2375c6f90dde 0xda410189c90382)) (q (w 0x173442386eb0082 0x1434b8423088a 0x1bbc37c89390e0e 0x212e26486cf043e) (w 0x17342da842f0889 0x1fd402081130a96 0x105c38180cd09e6 0x212c37b8a35082a)))) (q (q (q (w 0xf9437d86f10dfa 0x1434b897b1072 0x1bfc1d983bb0746 0x1c1426486cf098a) (w 0x1bbc37c89390e0e 0x1be44cf87e70de6 0x1b8a2dac7e70de6 0x25ec37e82fd1452)) (q (w 0x812371c5b51072 0x281423c87e780a6 0x87c42584d50dee 0x1bfc1f286e30c62) (w 0x12e426486cf098a 0x16d417e8a290de6 0x1be44bd86fd1072 0x16d60e082ba88f3))) (q (q (w 0x80a371c44d1439 0xecc1ce497b8432 0x111401b89aa933f 0x1c1c21186ef1272) (w 0xc5437f403787ca 0x28b418984029273 0x11e441c80370dee 0x127428c40378df2)) (q (w 0x81447b8206946b 0x20d6279883491ef 0xdc38084bf1271 0x24c44b403788f2) (w 0x10542518994912f 0xdec318884b0dee 0x1c041f289bd09aa 0x1b3c26286ff0982))))) (q (q (q (q (w 0xeec01b86f30992 0x1bf441c82fd0766 0x20e60c184808947 0x812425c2c70c09) (w 0x128c4de847b001e 0x1b3c26286ff08f2 0x128e01b86f30992 0x81437b80410dd5)) (q (w 0x135423d8477140a 0x132436784c50dfe 0x26f426087010972 0xf9425184c90d9e) (w 0x1be401b86f308f2 0x11de0318372806f 0x11e622288490815 0x128e208888f0799))) (q (q (w 0x1b3e25583570679 0x1bf40ba46eb895e 0x265419682fc9093 0xf8249cc44d0dc6) (w 0x7fa4dec123001e 0x1541b74a378306 0x122426a436f8626 0xc4c4014a458412)) (q (w 0xbf41dd8416948f 0x292e00883e09493 0x121c244817711e9 0x23f41714a4d88fe) (w 0x293e12a82d891fb 0xf8242dc85b05c9 0x96411d4a51866a 0x13ba529c4ef09d2)))) (q (q (q (w 0x29561cd84e904b2 0xe6c52a823b09dd 0x29264a78a4894af 0x232a52cc18d04f9) (w 0xa1c42d4a5b80c6 0x2976056812290b7 0xc4c49b83b307c1 0x298602f89ac94bf)) (q (w 0x12a2531c05f1181 0x121a2d4c4af0b52 0x231426f4a658622 0x137e11584de918b) (w 0x299e19884b10959 0xdca534c22b04d9 0xc4424243d587aa 0xcb419583e094d7))) (q (q (w 0x1634429826c8657 0x29be006823e94db 0x29c6006800f090d 0x29ce1c0822511e1) (w 0xf8c1ef830b1491 0x29d61078a169493 0x9f253bc013090d 0x54431f4a798156)) (q (w 0x29f6279878094f7 0x29fe10382b504fd 0x2a062558357095d 0x126024804f0c59) (w 0x12434f80450c71 0x2a0e04e83ce8093 0x1cac34d81370c69 0x2a162188444826f)))))) (q (q (q (q (q (w 0x2562543c4bb0955 0x13c34d4a89813a 0x149c2b34a8b8e4a 0x2a3e3cd8174951b) (w 0x27c548c05d0245 0x80c00681fe9527 0x2a5e1bd8632952b 0x6ec54a4a998e1a)) (q (w 0x2a7635481749537 0x16e254fc72f02e9 0x1012550c4eb076e 0x1f8428645fb8bf6) (w 0x2a8e18a80168fc3 0x1202552c44d090d 0x96c15b4aa7889a 0x69c0d181fe9553))) (q (q (w 0x2ab60a889cc9557 0x18cc389837b0e19 0x2ac602e8124955f 0x24660dd89190575) (w 0x1a42554c2531551 0x1932559c423084a 0x197a55ac68f07f6 0xcfa55bc77f07f6)) (q (w 0x2ac255cc41b129e 0x13cc3f04abb815a 0x2afe0c5827e957b 0x2772560c42312d9) (w 0x1912528c00f14a2 0xdec3244ac386f6 0x1a042188780958b 0xdec3a74ab39566)))) (q (q (q (w 0x2b2648f875a958f 0x2b2e32584f30c8d 0x1baa3efc7df0215 0x4409146eb8382) (w 0x12ba567c805159b 0x13c44a34ad18382 0x2b4e1bd863a928f 0x2b5631e8ac70ee5)) (q (w 0x81245ecab31179 0x2b665388ad7831e 0x27a2536ca6d05bd 0x6f454349e98016) (w 0x2b7621186a295b7 0x2b7e2648a290d3d 0x26e2570c1ad04f9 0x1aa419e82f90bb6))) (q (q (w 0x1a52571c44d062a 0x2b8454e81bd0992 0xe6427485030476 0x2654571833905fa) (w 0x1aa418780150026 0x2b8618a869f089a 0x8dc0df81891539 0xe720c4c44d15c2)) (q (w 0xc5c18782fd0672 0x1aa40c484ef076e 0x2a1c2c54189889a 0x12ac1cc84e90a06) (w 0x624540830f05fa 0x2a0419e844d0d52 0x62618a844d0312 0x2b86226839d1371))))) (q (q (q (q (w 0x133c11b82050385 0x12bc4fd81df0b16 0x2b8422683b714e2 0x1aa418b899508f6) (w 0x162a23dc189089a 0x133e1cc84e90a06 0x1aa42678a0505f9 0x62425789fb03be)) (q (w 0x626187847b089a 0x13ac11b818f0385 0x124456f82fc88f7 0x140c3eb86950d52) (w 0x624243816f08f6 0x1134243818f089a 0xedc282447b8312 0x2a740df85d909d6))) (q (q (w 0x113424381a508f6 0x1f5a23dc1890fae 0x11ec2558189099a 0xe2430b4189889a) (w 0xfb41f9866088f7 0x19ac1f7878c899f 0xfec32e458b899e 0xfec32745d98ec6)) (q (w 0x162c2ec876e8d2b 0x2b7e1bd869e953b 0x812570c1890d5d 0x287a571c1a9034a) (w 0x105c45e41298252 0x15a42d64a1f883a 0x18b40a586a48b5b 0x22406548199032)))) (q (q (q (w 0xefc044840695cb 0xf5e1eb899e877f 0x176209bc819026d 0x27c55644cf899e) (w 0x25ee0de897a8bb3 0x26e24cfc0b1157d 0xbac1c849b9916a 0x155617485548723)) (q (w 0x17d24cbc143132d 0x5241c145f588ae 0x2ab600589dc8707 0x105a55fc18b047d) (w 0x11344c94ae7883a 0xdec32549938fae 0x19f2575c75f15d3 0x190a576c62b06f6))) (q (q (w 0x2c13e4aef86f6 0x4f609e867895e3 0x112a579c37b0eb9 0x62c53c4af580be) (w 0x2be6030883a95ef 0x1dc257dc79f02e9 0x81257ec76d09e6 0x6f40ff4aff8016)) (q (w 0x8141ed83729603 0x2b7e56f86a487b7 0x8e45504b038c5a 0x2c1e1c484da960b) (w 0x1e7c3cd84f30f45 0x5d2585c1751613 0x8cc0ba4b0d88ba 0x1a34215877c961f))))))) (q (q (q (q (q (q (w 0x2c4e27987049623 0x2a5258ac1fb06e1 0x18447c4b178382 0x2c6e1cd84e89633) (w 0x80a58ec0e90831 0xb5c5874b1f843e 0x81a590c2bd0576 0x4c13e4b2380a6)) (q (w 0x8e44db8a00964b 0x614587827a936f 0xca44974a018022 0xada497c3df07c6) (w 0x1212593c225057e 0xbfc2414b29862e 0x2bc60068af08907 0x2b9a13cc18d04f1))) (q (q (w 0x61c5874ae78702 0x146a595c27b04fa 0x11124a3c40d128e 0x6243564835906a) (w 0x25447a4b2d8d5e 0x9ba47ac28d07e6 0x2aac5864b2f8456 0x210c2024aab9552)) (q (w 0x23141574b3185c6 0x106420a80cd0702 0x2cce3cb8174918b 0x1e9259ac75502e9) (w 0x1a0259bc4c70986 0x17fc2a74b3981a2 0x2ce606f8b389677 0x2cf60bb81b103fd)))) (q (q (q (w 0x2cfe04e80910cb9 0x2d0606a80df0cdd 0x1bd25a1c0d30ced 0x2cfe59f86530126) (w 0x5d25a2c78502e9 0x24bc20b4b478f26 0x9c24a7c39b129e 0xcec30e4b49813a)) (q (w 0x2ab449688048c3b 0xce42564b4b8736 0xa1c09882e0969b 0x2d4626884aa969f) (w 0x6da500ca0104f9 0x2d4e15382a90062 0x22c25aac04f0ea1 0x137a5abc20f008a))) (q (q (w 0x15d430344df8712 0x8be123822f09fe 0x13fe26484c30eb1 0x2c7a303c23909d9) (w 0x1b442074b5980ae 0x2d760c0820496b7 0x2a4a5afc0450225 0x129426a4b61829a)) (q (w 0x16c101837107b6 0x84c31d88b307b7 0x1296104872708ca 0x289a5b1c0630245) (w 0x1c3a513c4f309fa 0x1c9c3b882c7162e 0x59c1be85ca96cb 0xfe41fa88d7051e))))) (q (q (q (q (w 0x210c3074b678296 0x172c4b981670a32 0x8445138b67085e 0x22cc1ed863b0296) (w 0x1dc435f87650e7a 0x1dac1048b650e4e 0x1dbc3b183f907ea 0x14740eb8a2696cf)) (q (w 0x12945b34b698a36 0x1dac26386d908ca 0x2dae21685ca96cf 0xdfc43b816716d2) (w 0x215c306828f06fa 0x52c1088a270a12 0x22cc23383db0c76 0x119435f87650e7a))) (q (q (w 0x1c9c3b887630ede 0x1b64252820916ca 0x27ba252c76b098e 0x2d9c2524b69852a) (w 0x8d453686f4894b 0x13c457e84eb044a 0x16443e584730a16 0x1234149817505be)) (q (w 0x1dbc22387670326 0x10bc25a851c96cf 0x289c0b085dd0b96 0x5861fc83f509e6) (w 0x12a45b6c33b0ec1 0x146c5b7c4b10846 0x21dc0b08b718a32 0x18ec0a582e30b1e)))) (q (q (q (w 0x1afc3b2873d07b6 0x1c9c3b887630ede 0x22cc223876b16ca 0x1c9c2328b6516ce) (w 0x1dac2238adb094a 0x27245b086a096cf 0x242c3b089410846 0x1b942c688b3108e)) (q (w 0x1c3c0a58331142e 0x7ec0e0863b0952 0x2d4410f84d10362 0x11942238a9d16ce) (w 0x1c9c3b887630ed6 0x240c4854941894a 0x1d8419d84af0832 0x52c441841d0846))) (q (q (w 0x19fc56d83db0c76 0x1dc43b18727132e 0x22ca481c8b316ca 0x52c49a87610676) (w 0x70431d84a90e1e 0x240c5a8821f09a2 0x1dac23284471282 0x129439387710ec6)) (q (w 0x214c03c8270894b 0xb7c536858d0462 0x1fae16787ea9207 0x129625284c70db1) (w 0x1f3628787cd05bd 0x7044a0cb511529 0x2d46163870f14db 0x49c09c8a930d41)))))) (q (q (q (q (q (w 0x2bf25b3c1490cba 0x19fa5b9c4f112f2 0x4e40a186a113a6 0x1c3c1728b75824e) (w 0x12fc2524b77904e 0x2db64b48b6c894b 0x2de6217842d0b45 0x2daa5bdcb05136d)) (q (w 0x13ec2e54b6b885e 0x2dac28e851b069e 0x1d9439e855d06f2 0x14625bec2c70ec6) (w 0x2dbe279840516de 0x1bd40c982350ae1 0x6cc54388210a56 0x89415381b103e6))) (q (q (w 0x1d9427884fd09d6 0x1db45b882c70d7e 0x2df4264874d16de 0x214c2c088770ede) (w 0x1dac223858d0b1e 0x11242d285df0bba 0x64e1638763094a 0x197435085d90c75)) (q (w 0x6ce0a481390296 0x1c3c3b18193142e 0x1dac2238a6c96fb 0x12243e64a6d96fa) (w 0x5dc0bc848102c2 0x2dcc37a886f1206 0x1afc3b2873d09fa 0x177c2ba8769088e)))) (q (q (q (w 0xa7c3b184a50892 0x1dbc53686d916fa 0x1d343b78b6f16e2 0x1d8c3b584470992) (w 0x163c43b8a6d0db2 0x172c1a7851682c3 0x14341fa83f916d6 0x1dbc3b187650e7a)) (q (w 0x8940bc88208aeb 0x2bf45b984eb0dea 0x1dbc149857509e2 0x21dc2c688530bba) (w 0x1b642c887cb0b1e 0x1dac5be844716a2 0x177c3b282d10a56 0xb3c35f84a50892))) (q (q (w 0x29413e416182c2 0x1bd432e85758322 0xb4429582850522 0x2ddc14082e3059e) (w 0xa465ba86bf0eca 0x1da43b18b7d02c2 0x58625284490bbe 0x157428e837916d5)) (q (w 0x1b640e084ab0962 0x1dac22387650e7a 0x129422485a50bba 0x142c1fc848e8abb) (w 0x1b74513828f10ae 0x1d942ae820d0416 0x11242cb85e10d7e 0x1f2c2c78877094a))))) (q (q (q (q (w 0x1d8c5ba876f0b22 0x64e0c9870f02c2 0x2d9416786dd0db1 0x1dac35f87650326) (w 0x82425284490b2e 0x29dc52c419382c2 0xb84140886f031a 0x111c36c876316ce)) (q (w 0x12940c982c70ed2 0x19742ec86a08abb 0x183c3b18b690272 0x157410786dd0c76) (w 0x1afc3b282c70ede 0x58425284490b2e 0x634437455d8326 0x7045b281ff05c2))) (q (q (w 0x2dd430786dd0db2 0x157438787630ede 0x1da435f87650326 0x129422485970ed6) (w 0x27020b0c1610412 0x1d3436c8193831e 0x1da422384c10986 0x21ba0b0c161094a)) (q (w 0x2d9c170828104f2 0x15764f48a58894b 0x20e22f0c4c30db1 0x5843b8465d8926) (w 0x1fc1c841618e4e 0x1f3607489868d7f 0x136a41cc0411215 0x18440249038702)))) (q (q (q (w 0x1d843e6867e930f 0x1f3620e84230862 0x129c15d80cd16d9 0xa044db4a278662) (w 0x6344c34a6d85ca 0xb94536886e930f 0x15c0904a6d8e4e 0x2dbe2b0817c96db)) (q (w 0x2de23f3c18f0fcd 0x27f43a64b718a52 0x1d841c787f30b62 0x1074211842f085a) (w 0x137428d83810102 0x1cf43b68afd09b6 0x1dc43b181610eca 0xc3c17e438f8ede))) (q (q (w 0x1d845028a710fea 0x13ac278851b0846 0x6c41538225076e 0x1d8c3b3888b0952) (w 0x1fd63b88727058e 0x1fd4266818f0901 0xfe41c8840a8feb 0x108c070834f07ea)) (q (w 0x6c43b086e5126a 0x12a425583310676 0x1dbc3b187650962 0x1dc450b858d108e) (w 0x1842ce40e18e4e 0x108c27487610732 0x38428c851d09e2 0x1d9c3fa88b3141e)))))))) (q (q (q (q (q (q (q (w 0x21dc2c68581058e 0x2d9c3b88a170b1e 0xe4626b87270ec6 0x26aa4fec0610409) (w 0x23323f4c0610fd2 0x113445987e9002a 0x163c43b838f0722 0xb1c50b858d118e)) (q (w 0x1c9c3b18b670ee2 0x108c27287608723 0x25a435f840a8fd3 0x12b4198833b0ec2) (w 0x1d8c3b284b1069e 0x134444346bf8ee2 0x147415f8b65144e 0x11141fa83f90d7e))) (q (q (w 0x1dbc3b888b30f9a 0x704393876316ce 0x164c4238877107e 0x1134536858d0b1e) (w 0x1c3c393876316ce 0x7044a084d70722 0xada35fc3910e1e 0x163415f88c71362)) (q (w 0x261c4378b7711ae 0x1d8c5b381610f9a 0xe4438781c10e4e 0x1dc43b6876f15fa) (w 0xe3a4a0c6bf08a2 0x231c43b8821164e 0x2ddc2c6858f10a6 0x5dc0c686f510de)))) (q (q (q (w 0x70439387630ede 0x1dc435f83910e1e 0x7fc10f8ad28deb 0x11444a0874d0dea) (w 0xe4438781c10ec6 0x26cc2c746f58d7e 0x12ac17184b11283 0x1afc57e86f516a2)) (q (w 0x2d9c1c8870f0382 0x1dbc39387710ec6 0x1afe26387688723 0x1bd61c886d9089a) (w 0x1d841cc8a710b39 0x1474278842309d2 0x3842c788770a32 0x135c3b18767142e))) (q (q (w 0x283c3b88727058e 0x38639387630366 0x3842cec4c90e99 0x1bd41c886d90d7e) (w 0xe4435f86d881c3 0x1d9e02088c08d7f 0x6c44e0817703f2 0x12ac2668994930f)) (q (w 0x15ac1c886d9130e 0x2dec4378b770b1a 0x1c9c37a80e10e1e 0x167435f87710ec6) (w 0xe3a070c3910db2 0x16342c788c710ee 0x1c9c1638a17071f 0x1c9c3b181b30ee2))))) (q (q (q (q (w 0xd3c25b41b381c2 0x186c14885170be2 0x1dc430188c70b2a 0xa463b18727092e) (w 0x137411289d5056d 0x2cc415f82d10522 0x1dbc57e81610f9a 0x2dd43b880e10eda)) (q (w 0x1d8c39381b30e1e 0x13243a689c30d7e 0x3861c886d90d7e 0x6ce3b584bf0ed1) (w 0x18447b429181c2 0xdca2cec18f0723 0x167235fc20708fa 0x1b643a6829101c2))) (q (q (w 0x3843b584c30982 0x1b8426984848deb 0x1f360c78061062a 0x64c3e680610d7d) (w 0x1dac26086bf8e9a 0x178414886f501c2 0x1b5a070c0e10ed6 0x25ca148c18d0502)) (q (w 0x147427d834f06fe 0x17862c788770a36 0x1b5e3b887e90ec5 0x18437ac18b0409) (w 0x1784170886f0f9b 0xf6c31d82110dae 0x1dbc3b2873d0ed6 0x2d9c3b882c70412)))) (q (q (q (w 0x1da21edc7270ec6 0xf6c24b84bf0b3a 0x21dc3fa43db8e1e 0x11342c6858f0b02) (w 0x129411a886e8b3b 0x19742b8859d05c2 0x13043b5844d15b6 0xb1c1ed874d1166)) (q (w 0x1d8c5b387710e1e 0x2bc437a43db8e4e 0xf6e1ed80e0894b 0x1dc439382c7071d) (w 0x21bc10484a4871f 0x1dac1c782e10502 0x2d9c3b882c701c2 0x1d821c7c7270ec6))) (q (q (w 0x1074211849d13da 0x136c28d85190702 0x163c2c088c710ee 0xb1c3b181610b1a) (w 0x2bf43b687710e4e 0x157443741618ede 0x1da40b082e10502 0x384104838f097e)) (q (w 0x1d8c5b38771058e 0x58638783db0e4e 0x13243b48a3f0e99 0x1b64107863b098e) (w 0x1c9c0708161071f 0x82458b876a82c3 0x1da21edc16101c2 0xf6c25f84c10d7e)))))) (q (q (q (q (q (w 0xe3c393416182c2 0x147a070c0e102c2 0x155c4f9416181b6 0x12e419b84ac871f) (w 0x155e25c8b4c87b7 0xe722cec0631215 0x103a2f0c4ef076e 0x251a24fc51d093e)) (q (w 0x81231dc877111a 0x5dc41046bf8082 0x8060d882008daf 0xec4038831f0b31) (w 0x111428d8351004e 0x3ec07c81130222 0x151c297883f0c36 0x10c415485870b02))) (q (q (w 0x302013c2cd01a2 0xd4612d8261000e 0x148a100c0410401 0x10410145478ac2) (w 0x160448d4561902a 0x160c48d46d98b1a 0x1d8e19d85a88deb 0x5e6145817904d9)) (q (w 0x147a0b0c0d702c1 0x165c224476b812e 0x13dc26e476f8a46 0x1fa62ee81670892) (w 0x1a823fac04b0a4d 0x37c31d486f967e 0x18ee06f885d0846 0x22ce0ed81e30959)))) (q (q (q (w 0x16043e288130551 0x37c171858d0a96 0x251e14b8ae49027 0x261e34684f30d21) (w 0x26c63d684c10eb5 0x2bca4d9c2890ce9 0x15cc11849c187da 0x1edc211877e8ae7)) (q (w 0x2756289850c9387 0x16344f6c60b05c2 0x289e00380c693e7 0x1112486c20f1219) (w 0x150c07149c19382 0xd3c28e40e38002 0x150e141886b0b96 0x29b617382eb07a5))) (q (q (w 0x7b4569c2050169 0x7b6104804102ee 0x1f60af807d0ae5 0x17020afc06115ad) (w 0x146a2b9c09d1302 0x11441949818846 0x2bce169867c95cb 0x13043d5844d0f61)) (q (w 0x62444e4afd898a 0x121c34441899146 0x2c8e0e08b22964f 0x81a598c1771009) (w 0x83c5724b4d80c2 0x2d46264875095cb 0x270422283ed0c91 0x2bb42188aea9383))))) (q (q (q (q (w 0xdec32349c19382 0x131c3ab4b658eb6 0x34c4a64b678992 0x11142118ac6929b) (w 0x2dce21187de958f 0x2dd60dd82170405 0x269e47d89a70ca5 0x249647d89250cad)) (q (w 0xf1c59f80950c9d 0x2df6260866696ef 0x8125bfc04f0229 0x86e10d8b8182fe) (w 0x2e0e110822302e9 0x1e6a4a6c4251299 0x219445448b5916a 0x192c211863c970b))) (q (q (w 0x2b7656e86b28c7b 0x163415581eb05c5 0x2e1e2a6854b0b06 0x1b92596cb2d0d55) (w 0x2e1c40a81f103ea 0x14225c4c2c701be 0x1bda5c5c45b08ae 0x25da3b0c761013a)) (q (w 0x25de28b851b069e 0x2e3617288591691 0x7bc2bd4b8f8272 0xec035457b8a9e) (w 0x1540c88aa29723 0x2de2551c01b014a 0x9640ba4b938fd6 0x2e5604480c084b3)))) (q (q (q (w 0x820dac1b50f5d 0x12ec0f240218532 0x18aa0f2c03b037e 0x143a5cbc1430296) (w 0x4725ccc28907da 0x1a3a08ec09f00a2 0xa243ae49b39366 0xa2457d4b9b8de6)) (q (w 0xe2427048499092 0x108c3bd4b9d8456 0x4b433c4b9f8f62 0x2e8e0ed81749743) (w 0x195a5d2c3b30805 0x193a5d3c1390266 0x1d725d4c1390292 0x1c7a5d5c65b07f6))) (q (q (w 0xfec3144bad87f6 0x11145d5837b0c92 0x19b41fd87b6975f 0x2eb65d686549763) (w 0x1d7a5d9c4310d1d 0x2baa5dac67d0862 0x2ec25dbc4450846 0x1eda5dccbaf0846)) (q (w 0x2ee45db4bb39766 0x2eee40683d09773 0x26e25dec00b11c5 0x2adc5634a1d943a) (w 0x2ebc5dc863d0f02 0x1c8406f87808c7b 0x2c40c888e2958f 0x2efe18883e0975f))))))) (q (q (q (q (q (q (w 0x2f0650d844f1609 0x1c425e1c4c70d55 0xb3441a4bc581a6 0x131c3324bc78862) (w 0x258c3e286809793 0x61c0d4848092c7 0x29e60c88a789797 0x2ab24e6c0ab1399)) (q (w 0x99c5bb4bcd8736 0x79611081e496ef 0xe3a110c45912e5 0x4d4572438f88b2) (w 0x2b9609a8b5692e7 0x13a2013c12d004d 0xb5c0f24b57889a 0x2536096894c83cb))) (q (q (w 0x27c24c6c1431319 0x2ae41cf83b505f2 0x77e0ef817485f3 0xe7e34480d50ef1) (w 0x1c3e38783ed0e25 0x27c63d884bf0f55 0x2f3e3d684bf0f4d 0x2f463c384c50ea1)) (q (w 0x190a5e9c4c50ebd 0x1dc25eac047098a 0x11123b8c78f07da 0x12fc38c4bd78846) (w 0x12fc3454bd98e36 0x12fc3bd4bdb8d12 0x108c3bc4bdd8ef2 0x2f8655a868297bf)))) (q (q (q (w 0xb345f1c0d10551 0x275e1f289d697cb 0x1eaa5f3c4c10ead 0xfb45a24bd397a6) (w 0x24225f4c57115f6 0x1c3c38f4beb8082 0x2fbe0dd817497db 0x2fc65d38ba90d35)) (q (w 0x19520a3c1470c69 0x25d25f9c7090292 0x9244c0497580ae 0x2a407042498846) (w 0xe0420e86b497eb 0x195a20dc41b0832 0xf7c0704147828e 0x1a6a35ac3e507da))) (q (q (w 0xe9c2aa4ba19742 0x128a1d3c40f081a 0x128e1b88331101a 0x2e840a181390cdd) (w 0x1c9409c869e9743 0x1cc409c86aa97ef 0x66298801897f3 0x2d240ec81d12c1)) (q (w 0x12fc3564bfb966e 0x1cc425f873297fb 0x30065b380b497ff 0x2af2601c4c70ef1) (w 0x131c3d54abd8846 0x301e2638718980b 0x128a604c4c50cb5 0x186440a4c0b8082))))) (q (q (q (q (w 0x8740bf81fe8c33 0x303626380b482ff 0x1cc2607c4c70f4d 0x304e05a8c11898e) (w 0x305638c84c50e19 0x1e9260bc20f0c85 0x13143ac4be797ce 0x1aaa5f3cbe7097e)) (q (w 0x5243144bfd97fa 0x182421c46298296 0x306624a84d48c13 0x2e5c33c81410c69) (w 0x1aa409c872e8283 0x307625f87ae9837 0x18ea60fc4c70f51 0x1142610c583058e))) (q (q (w 0xcec48485a9062a 0x30960c583909847 0x81410381a717dd 0x297c1d08936984f) (w 0x297e46484da8743 0x2552614c0cd1235 0x2ddc4374c2b811a 0x2dde051897490df)) (q (w 0x26f2479c05f11e5 0xbb44274c2d815a 0x30be49286ee909f 0x18aa3ecc00f0fb1) (w 0x1032315c1350256 0x11c3254c3181be 0x30d616383829867 0x1e2439987af0cce)))) (q (q (q (w 0x2fde5fb8750986f 0x30e63c481390e65 0x197a61dc1390e51 0x1dcc3bf8729186a) (w 0x1c940a58638987b 0x52c3224c3f8ea2 0x30ee61d86a29883 0x199a621cc390d59)) (q (w 0x2932622c7330292 0x2443de4c47851a 0xbd421c4b4f969e 0x28c4de4c4985e6) (w 0x1d741c1865b029a 0x10743a88725058e 0x31043c449bd8876 0x312e5b0843a9883))) (q (q (w 0x107462584c1186d 0x13fc05a49bd937a 0x18fa4dec9bd186f 0x5163148661028a) (w 0x267a314c4c10e65 0xd6c1aa84a909ce 0x2bc1ef83b50872 0xf145dc8bd0989b)) (q (w 0x10e42c9835b107e 0x26a44d383b5142a 0x10746258c3d189a 0x10e41ad83c51802) (w 0x30b25dcc9a9076a 0x26f421d8bb9029e 0x2ee40938c2c9773 0x30b626287309773)))))) (q (q (q (q (q (w 0xed421c835b078a 0x26f45dc87251352 0x2ee6260875e937b 0x10e41ad8afd0951) (w 0x1ec44d483b5033a 0x1d7c3d18c491772 0x18a4392419d937a 0x1dec260874e8c53)) (q (w 0x2bf62c78a14937b 0x2ee63a88b9b1842 0x1914610854d0785 0xf0e06f84c10f12) (w 0x2bf261dcc3b0ee5 0x1c043d78c210512 0x2bf65dc84c10f12 0xa040ff81b111fd))) (q (q (w 0x2f9c57e855d031a 0x37c16384ff016a 0x11341ad860891ff 0x217427643c5878a) (w 0x18941da83c10a62 0x12c41ad851d0872 0x30b439243c1883a 0x1d3c26287788c13)) (q (w 0x37c3688c3090bb 0x163c61087508da3 0x82410f8a170786 0xf0e27f80b511fe) (w 0xf0c5fb84c11871 0x12b21e1c1890c52 0x10e41e081b106aa 0xe041da82c70da2)))) (q (q (q (w 0xf0c1e289a90c12 0x67420e818901be 0x1dec1e28778833b 0x6743a784c1098a) (w 0x1d7c26087b0833b 0xf1426287aa8783 0x674368c75f0782 0xa2c0bd8270833b)) (q (w 0x18ee2c1863a91ff 0x186c4c04afd8a9a 0x30b65b080b49773 0x1d6426183c38786) (w 0x30e426483c29873 0xeec20383c50876 0xf144de819d1892 0x30e654980b48787))) (q (q (w 0x263a61ec14d16ce 0x1a7c5fb898f9842 0x10743a88725187a 0x30413f88d49843) (w 0x174001800d0386 0x48c08289dd09ce 0x53425484ad023e 0xeec203829f0146)) (q (w 0x22745fc898e8007 0xc30484c517a2 0xd6c1f2841d1842 0x21741dd840706aa) (w 0x10e4624843b17ce 0xe1e1819d0776 0x2722082c1b10959 0x1b420cec13912d6))))) (q (q (q (q (w 0xc344a240038006 0x1b4622f89948787 0x1a924b5cc450f11 0x2e8439586830256) (w 0x1d442608788931f 0x2186430811093bb 0x51e0a281470e55 0x2e863aa84c10f2d)) (q (w 0x1d7a610c9a705c9 0x130438d4af395e6 0xeec2034c3d8e1a 0x53450584079892) (w 0x8dc5f74c458876 0x55e3dc815697df 0x87c624c9e91335 0x5d20abcc4502ae))) (q (q (w 0x6ec11b8317112a 0x30da622c2bb0572 0x3114557415782ae 0xbec08081090006) (w 0xeec21c840702a6 0x40661b81570876 0xae2084c0031879 0x4520abc2bb17de)) (q (w 0x15fc13882e503da 0x175c04885950aa6 0x1ee41ddc63d0cb6 0x2b0a203cb9b0de6) (w 0x29142874ac38982 0x17442ca87cb05ca 0x1f745db835b0bae 0x1bcc20383bb07ca)))) (q (w 0x2e84561875d1736 0x274c314818913ba 0xeee21d81010212 0x4241dd8239133d) (w 0x101e2608b328777 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652362),(1,8966113035201688485947),(2,12215115830),(12,130872714015405558066536474),(16,65288746528717261354746001),(19,2535548817783202240660741470543901),(27,14564114486),(36,927828394320977935),(61,846853145309220565352855535686),(62,34456821090472030252523530),(66,309517654212968340240143351840),(90,1425454),(112,1753174),(113,222849156487367541195838472202),(122,36574286084320138514137113),(126,1697892797673570336),(128,601709589776533446840353931425),(130,129758144315435),(132,73450877613230597279957178),(133,12618090910408166268950),(142,720663361889706129),(148,10551785325185745502233),(155,10604380193),(158,702614872478982169),(160,85771571437601),(162,83572547919905),(163,10201727009),(171,73450656103665879947215002),(175,127007485984943),(176,14351864159359312584731),(179,14905419600110310195234),(188,11437526291494759424041),(190,1324114368627277863),(191,100617059385513),(196,133604488495134),(201,127008761307311),(206,240188176272918688670088126495),(207,96218408689806),(215,70124486732194071539032209),(217,128658297241686),(218,1053944579064004651),(219,10994736874783114616842),(220,10994736881380184383498),(239,1067478468093370536),(242,1058448728380383377),(246,3288653839),(256,792729752825061391),(266,247603725700719154157431570448),(269,824254950418817166),(272,32947139672586426409041964),(279,36272091640008663909163026),(280,11289920815357093109778),(286,1089973926376063130),(287,1089973376687325334),(292,37783211944481459865616416),(293,114859759342597481028821024),(295,517249969341432039186687935647780430217282),(300,1103507265045233832),(314,102266997989527),(316,1040432681274720431),(328,1040432130981044275),(342,1418702609883824188),(366,1282437145588709876344517400990511179273355296),(375,1666430276136091730),(376,14794739153262386675778),(380,8929278094399113904282),(385,1468229558850879559),(405,128107534688406),(407,7969898772231695442056),(409,12175328513094859710474),(410,133055538471123),(424,6973684503214724161686),(439,118211393175697),(449,4464548965583463874585),(450,37783211944482009621430304),(453,126456051449903),(455,32947139636544433371283490),(456,1053956124741853350),(457,128655074705455),(463,8486484144393913065499),(464,1089990971021189270),(467,470970237928200221631537325737655631298570),(475,133605831123122),(477,330793345251812749110972757580237660446752),(479,977391082450165909),(480,15705161852),(481,1026938926232314009),(482,8966176092743700005070),(485,113810125045910),(490,977399330801049742),(491,119861331779735),(493,129206509478058),(500,122408203798455938494070850),(514,14020088512500852293692),(515,1053941280395296847),(525,542278793642921171429886263318),(537,2028478672963555933725056765018140),(538,1026942225773822109),(541,14832844956),(542,36573843362462369485094944),(544,12618090910408166268998),(545,1819510327638032423),(548,194620672491619),(549,13893181582),(551,15705358563),(552,16242229475),(553,16242262243),(568,13651113095330674655303),(571,113812742463647),(572,29319845736440270149992480),(573,34760011924705551143452694),(577,1040455769877454919),(583,1621353597059530792),(586,128108541313192),(591,7708172341677700124820318760296474),(593,62567150450249943745183770),(594,101167352119471),(603,1639370194860736556),(606,127557107581101),(613,1819512530419695662),(615,117657945710681),(623,111829918476942290041921591),(626,15772377295),(639,15705161775),(640,2515308503280075497729613917339700),(642,16443408564),(655,1751936541212688394),(656,13892903054),(657,14315123789751604543522),(658,2312442300355490579888528234397714),(659,1823994135250616330),(660,1842008533760098314),(661,15089887040847405711394),(662,3449143),(663,3514655),(664,3547451),(665,37782916774058281973399612),(666,15089733922307694649371),(670,3449113),(671,3514649),(672,3547417),(673,284361177655804617240669902433188085618758873109618722),(674,3416349),(675,10884029392041627942946),(676,3547421),(677,3383583),(680,12214599737),(681,3547423),(682,262473514573395310948597170186),(683,129207314784426),(684,14794739135668052885538),(685,14499591248083033849922),(686,1040432681274704047),(687,963220717485135060304172531784),(688,708154901664426648692720926751),(692,3350827),(693,3383599),(694,12618009843415447429145),(695,3186995),(696,963869287847886934),(697,26296202859679909463449626),(698,127005942538393),(699,121510465020114),(701,10588683330128273858582),(703,3547447),(704,3383611),(705,3416379),(708,1062978719844098255),(709,10201276503),(714,3547457),(715,3187043),(716,247613398103517356855681761290),(717,1765469334891249710),(718,1058466322848276639),(719,3187015),(720,13893157023),(721,15052993570294320398402),(722,3252579),(724,1058470170803519662),(725,3187019),(726,2711851),(727,3187027),(730,1058449279075868826),(732,16443408569),(733,3514711),(735,2842945),(736,10551929453568162258970),(738,3514715),(740,1044962122311065775),(741,14942313105852063088706),(745,12282306713),(746,127008761258150),(748,10671562897),(749,1040451374918820039),(752,1094498968896454834),(753,127008761307319),(754,1418702609883955260),(757,3383659),(759,127008761258167),(761,11806208973589243494429),(762,2454431560583041301546289728946210),(763,14698537165),(764,127558852665527),(765,13688047119174080364604),(766,3416435),(767,3449203),(770,309521584070535900715876286496),(771,1099011913835569335),(772,15436726336),(775,11806479223652350337056),(776,103370795438887662946811991),(779,27808651550416138681237526),(780,225329872859625162811017216014),(782,129207314800785),(783,8296213655892576140887563882840074),(787,824256049930616982),(788,15705161792),(789,702640711069343775),(791,14564376781),(797,1032515439619671655611281924127),(798,106393515834328600525152288),(814,127008761045161),(842,5829855740962542395422),(858,945838393240854617),(863,96768768655375),(871,8670987648019868508330),(872,15504023778),(875,11437733493362508881970),(876,11843327642267988451354),(877,16926990841650492131713038),(878,117269494144196338226946082),(879,824246703410585742),(880,8375664079363223412878),(881,1094503917571219669),(882,37781330205425513064038426),(884,118761685901462),(885,8670987648019868377263),(890,15385102504420222361626),(903,963872582959571002),(944,8043744286519219970071),(945,8670987648569691291822),(947,15503843343),(949,117570471175457090184601610),(951,262474119626695491017844785186),(952,117656066662489),(988,127008090284185),(989,2629919),(990,1445673074652561430),(991,126454038577241),(992,11437373169657520209951),(993,1292568831210160160),(994,10551947470165694996502),(995,1589806406348177440),(996,1292568830941724704),(997,3449209),(998,113811735838895),(999,13893157015),(1000,14497276111),(1001,14430101593),(1002,837722313356206107),(1003,1094503917638443206),(1004,14497276047),(1005,127008023134415),(1006,1026940026482163865),(1007,284755528881373903497283764246),(1008,36574286124867380446691360),(1009,2892063),(1010,3088695),(1011,127005405601937),(1012,549957784193497929607120731413282958934050),(1013,123617277192009961460531234),(1014,36574286084320138245832736),(1015,13893157031),(1016,127008761372879),(1017,1058466873409683663),(1018,122406174417886809864421391),(1019,127008023109834),(1020,1094495670428688586),(1021,129206509478030),(1022,916177787583101432530488442964),(1023,15975290227836303171598),(1024,129758144512043),(1025,13893157009),(1026,1058448728514674830),(1027,1058459724436398255),(1028,1094478076094898346),(1029,86441553801713007995387935),(1030,13892698183),(1031,113812742332561),(1032,13892116495),(1033,3732416480631746550397719739105311),(1034,10551947470165694996494),(1035,86441775180659589822799886),(1036,86871082803233),(1037,127558852591791),(1038,512550096525354522710328467478),(1039,968374535870169230),(1040,11437526296992653131814),(1041,1094498968695120022),(1042,37782916774058281436413978),(1043,11806479192865622130736),(1044,1040449725315334227),(1045,10551974489564368805902),(1046,14942272563556993196059),(1047,2629947),(1048,309514328670813196232205615135),(1049,19647258394216945615552526),(1050,309521584070576447957808676896),(1051,932341340871843994),(1052,129207314800655),(1053,13892771982),(1054,55314591967526261657600136),(1055,3514721),(1056,2892097),(1057,3121473),(1058,309521584070549411513952895005),(1059,3383643),(1060,6715425585332478287929),(1061,309521584070535900715809177632),(1062,2580767),(1063,3911169165216524156938),(1064,716150962276384814),(1065,3383607),(1066,36574286156372784414244886),(1067,36574286084320138514333728),(1068,2629943),(1069,19647073926779507122053142),(1070,126458468614234),(1071,2810167),(1072,16926990787607296603275286),(1073,3449175),(1074,2810143),(1075,26599578080272879938953242),(1076,3383639),(1077,122105197422654854925770786),(1078,2547999),(1079,7896026205551489114135),(1080,1040432131183337622),(1081,117659958714422),(1082,2892119),(1083,3416445),(1084,932341891634380959),(1085,14315123807345938333762),(1086,98967590600828),(1087,133606032556210),(1088,16309330098),(1089,29319845722916825407553568),(1090,986391133402873998),(1091,1062978718233223343),(1092,932341340804694166),(1093,1094504467595583658),(1094,3416411),(1095,2842967),(1096,1094503917571162290),(1097,127008023109774),(1098,127006881996969),(1099,26599578080260235488075790),(1100,1044962120432017583),(1101,1040432130981970062),(1102,126457662914590),(1103,8486484121853924925523),(1104,8929260079443331440723),(1105,128656686170142),(1106,85766269542459),(1107,8929061886975671803965),(1108,10551929453568162258958),(1109,1053928081825734717),(1110,13824950319),(1111,13825851456),(1112,19647110820264355939139598),(1113,129206173704365),(1114,15369650290),(1115,128656686366774),(1116,15704260655),(1117,15704899680),(1118,14631010397),(1119,1040450274668888200),(1120,15503843470),(1121,11806208971939372072977),(1122,544759813427198308464242081834),(1123,3383667),(1124,3039553),(1125,14430101646),(1126,13893157039),(1127,14430101679),(1128,716158662750707862),(1129,968361341596418201),(1130,12416630957),(1131,37783211921949166198521888),(1132,37783211921949165929889821),(1133,3039543),(1134,102816753819802),(1135,1445688469694595098),(1136,19647258443769736931311642),(1137,1094477526070509718),(1138,247607957051759260403119570954),(1139,1693481561117065272),(1140,13872496542212319518776),(1141,13872496542762679066649),(1142,86869271273502),(1143,128649974456375),(1144,13651153631026661179442),(1145,13892837530),(1146,4464580488031405129753),(1147,1053944579131490446),(1148,113811198918798),(1149,83567246254135),(1150,19647258443765338347929626),(1151,11437526317883373985814),(1152,113261911916591),(1153,1666447868389384290),(1154,3121467),(1155,113810192195737),(1156,1058466322848465038),(1157,129207314800782),(1158,96718529974000387191210001),(1159,1589837195895308344),(1160,96216797241383),(1161,1058448728581857422),(1162,711635265403674654),(1163,118211393175753),(1164,842269349196808334),(1165,11585073225236054728730),(1166,113652309244507546731610184),(1167,927808051544481870),(1168,1058466323049865370),(1169,1396207697464320022),(1170,10201014327),(1171,972895730905194646),(1172,1094495120404332698),(1173,702630265642000443),(1174,14430126247),(1175,8412710711340798935190),(1176,113813010899103),(1177,118211594494102),(1178,309514329630174497402702397472),(1179,118211594543254),(1180,8966176092744169758924),(1181,13872496542762007986201),(1182,851283146058317978),(1183,1094477526070542490),(1184,1445724207648178236),(1185,1094495120471548054),(1186,1026938926232289433),(1187,65288746582760457151651976),(1188,1094498968963555482),(1189,129207314800838),(1190,3579078226246335963158),(1191,8966144560948835467414),(1192,10551929440923711389721),(1193,102816485294234),(1194,127008023134358),(1195,309504657042854804172140847118),(1196,16926990841650492131688462),(1197,11806479192865420607517),(1198,986391685037965471),(1199,113261912653878),(1200,27808651491856696322809878),(1201,86446239585456102966550550),(1202,68916704768358342830153928),(1203,1040449725517127830),(1204,12765709902292852490266),(1205,128653061865505),(1206,29319845736440270149648410),(1207,35063091961364546388115530),(1208,36573216146123571549315086),(1209,2398346971400487747601),(1210,788217356233130129),(1211,7707625169460216035147098670825538),(1212,1099011914909311159),(1213,129204361732238),(1214,259998239548003133278107533346),(1215,13651153631026661310546),(1216,14020088509750865256508),(1217,124829228345221518832894039),(1218,26599578134303431016497166),(1219,1089956879851757596),(1220,127008761110697),(1221,1044962121573015718),(1222,4612122915974116999197),(1223,10604478497),(1224,16443408573),(1225,133606435258599),(1226,15571149026),(1227,4612122915974116933661),(1228,1589839395724034140),(1229,127008090284182),(1230,87421510402081),(1231,118209782366383),(1232,10551929440373620023313),(1233,1589839395187032124),(1234,15975443353523779272733),(1235,100065759207481),(1236,14497276114),(1237,1695946),(1238,100616052662414),(1239,32947139645564276338475018),(1240,133056612122738),(1241,819740898450939932),(1242,109413689344166),(1243,133603213639863),(1244,133605831114962),(1245,8966176092744169717970),(1246,128657491869786),(1247,15503999081),(1248,106393072887286448926679072),(1249,119854821285981),(1250,10738720922),(1251,1711502556964552764),(1252,12765561280205473407007),(1253,120410079993883),(1254,100616052662417),(1255,118208238706833),(1256,927841588460920886),(1257,102815075917981),(1258,113643639274780257918885944),(1259,118207567044691),(1260,3039579),(1261,113810125070489),(1262,15705161824),(1263,29319845722916825407553565),(1264,1058448728716075162),(1265,777500098112323837167787278395),(1266,1558296054712647759),(1267,1540347076943732806),(1268,11812593815),(1269,972895731106177177),(1270,8357145076113027251948350610014240),(1271,11806353092076122865689),(1272,15705358460),(1273,1020100375767547252664519032864),(1274,127008761372873),(1275,1094503917571096746),(1276,824258249557745814),(1277,1094504467595583690),(1278,113811266068646),(1279,7564079388915934544008),(1280,8412557571909225906326),(1281,2150183021712667094620374800023562),(1282,129207784661197),(1283,127008023134391),(1284,133605361385687),(1285,127008090284191),(1286,1089998115900416159),(1287,129207784562893),(1288,127008090284215),(1289,8929215044004330766538),(1290,11806479192865622130720),(1291,11806479192865622065184),(1292,14020088505352482938909),(1293,8966176069101918019757),(1294,133605831155922),(1295,115459191160925),(1296,1094478076094898330),(1297,53199119357155448965939336),(1298,9003105606939157643476),(1299,7969822193993452273812),(1300,129206509478086),(1301,1044962122311327951),(1302,1058466323519676623),(1303,1040451924875927757),(1304,282280554205729115229634494482),(1305,8412701696994047139994),(1306,14020088509751536091179),(1307,1040428282691272873),(1308,846849518089030855946956030024),(1309,127007486197961),(1310,1058472920723677391),(1311,15503843473),(1312,13893156879),(1313,8634116677871190270156),(1315,14430101649),(1316,69823878784448976383066262),(1317,118761685827751),(1318,571996609764109550677930729494),(1319,103915862720668),(1320,1089990971020722319),(1321,1094498968359354550),(1322,1094498968963571893),(1323,8966135553749580988598),(1324,1040432681274695830),(1325,118211392954527),(1326,118208238706830),(1327,1445719259778662482),(1328,113811735707807),(1329,15503843487),(1330,1040455773166624934),(1331,129204025663563),(1332,11437499272096421175334),(1333,1044962121573064870),(1334,188022327369750),(1335,1089973376687194255),(1336,15503999119),(1337,13651540972481123655795),(1338,96718677547955175890878481),(1339,127008760971415),(1340,127005942538399),(1341,725166961449500688),(1342,981851247072927834),(1343,56524034363536096271450254),(1344,129207784546474),(1345,12617969311018801094687),(1346,12987070831177165439005),(1347,129207784284330),(1348,26296202859679909463449614),(1349,927828388952268815),(1350,1346612574749343754),(1351,1089970077414260850),(1352,96218006151318),(1353,96218006151321),(1354,11812593834),(1355,837748702038319162),(1356,927843787484176442),(1357,102816149790893),(1358,14362542169),(1359,98967590600768),(1360,133605830893746),(1361,1040445325658235025),(1362,1094503917571063974),(1363,1094503917638443174),(1364,102816753819818),(1365,8375664084311025746090),(1366,14430126223),(1367,113262181089338),(1368,96217939001494),(1369,119857237205085),(1370,702645111263797276),(1371,981868288160776281),(1372,1053962723422486682),(1373,118209245339802),(1374,309521584070576447408052830240),(1375,1089973376687399062),(1376,37782510941183411468107802),(1378,79172891058255),(1379,981886981669904411),(1380,1089984367642452046),(1381,1089950282781990928),(1382,91819959640206),(1383,8670811983991813693582),(1384,1058470170803527855),(1385,96768164479022),(1386,119860593033306),(1387,127005405601934),(1388,127008761053359),(1389,129207784300717),(1390,981871586695684126),(1391,113260301107217),(1392,1058472916629209118),(1393,128104850071694),(1394,2398328957001978265617),(1395,120406858768467),(1396,79173159493711),(1397,113259362353249),(1398,927827294809759772),(1399,1035907085978312783),(1400,12349530255),(1401,927827290380312637),(1402,13893181599),(1403,101167352111263),(1404,13892968599),(1405,98967590600824),(1406,710651029405472784137509625887),(1407,96768768655511),(1408,1058442681200779430),(1409,113260302041118),(1410,1094498966815842487),(1411,13651113095330339184727),(1412,16242221173),(1413,1089970077414260853),(1414,124806650757288),(1415,8412557571359201657000),(1416,8929206002164486258781),(1417,819723859510845494),(1418,932356185419800747),(1419,129205167063215),(1420,13892968618),(1421,1099011914909573335),(1422,990912328102273181),(1423,96218677125262),(1424,68915671624569631903293594),(1425,1058448728514674833),(1426,109413756493990),(1427,8338820125312871612444),(1428,127558852731046),(1429,69823878640316744065187990),(1430,711631420401696798),(1431,11437499272096421175318),(1432,1058448728514478119),(1434,927840490828922958),(1435,15705358383),(1436,981870484633411611),(1437,3039519),(1438,96768767647783),(1439,963870386016215063),(1440,711654509138894875),(1441,6862891406993494630427),(1442,98967590600800),(1443,1035926881885814886),(1444,11437373169657520111647),(1445,8966176086146227331247),(1446,113811198918822),(1447,19647258425742143007178777),(1448,13825212463),(1449,777516413555760094553181634604),(1450,927794302950825999),(1451,1099011915513651410),(1452,96218677239953),(1453,27808651491857247890653210),(1454,96768768680078),(1455,10551749296938616569873),(1456,96217939026073),(1457,932341340871843990),(1458,1089984369185931361),(1459,15436726319),(1460,11806461196059701379097),(1461,122408351372412926619615298),(1462,788217906391629969),(1463,1751956333227474983),(1464,2535548817784198423396313035063306),(1465,309519770017737215563647942678),(1466,842269349196734606),(1467,968370137823649937),(1468,123315045737123898500644930),(1469,133605830910135),(1470,128653061644312),(1471,10551893420373096783894),(1472,824255500577480846),(1473,125356406612113),(1474,12654858277971051143182),(1475,86742825904327641916506138),(1476,37782289463144991374442527),(1477,206716307021912),(1478,215421213946507966182341214239),(1479,240186664156269352916145717279),(1480,6383294111765278867592),(1481,20771215915288153484462613428554760226),(1482,55617266144289887205113992),(1483,702640713217089569),(1484,113643491624268673533354039),(1485,927841584031473721),(1486,111829881506892948957519927),(1487,1053962166686457949),(1489,1026919682966642856),(1490,119311374639304),(1491,83569393541151),(1492,711652310518341665),(1493,927825092632322126),(1494,837753100084912186),(1495,1094501717473976503),(1496,83571206004825),(1497,85769960824925),(1498,927827291655610446),(1500,15200680130468276559932),(1501,12618505269611430862870),(1502,1094477526070509711),(1503,1040450275608486038),(1504,73450729890642175456633005),(1505,126454440779806),(1506,8043618117555973234715),(1507,309521584070576445756839034909),(1508,126454038126616),(1509,1040455771018895529),(1510,133605361377423),(1511,133056612319346),(1512,15436726368),(1513,15436726396),(1514,1035907084434268175),(1515,12987070831177367224352),(1516,128658297012282),(1517,128658296766492),(1518,128658297274458),(1519,8486484127351483146333),(1520,85772108242972),(1521,11584825526706189361181),(1522,11585118260681968443421),(1523,15705358542),(1524,963869287847886937),(1525,1058466322848464911),(1526,117660227149882),(1528,86871619936289),(1529,837753100084658209),(1530,100615582834774),(1531,113260301500449),(1532,1035914782559707169),(1533,15705358510),(1534,128658296782878),(1535,15705358400),(1536,15436726446),(1537,126458467663919),(1538,15436054575),(1539,126456319918127),(1540,113259899052056),(1541,62565268868843076396990479),(1542,1425511),(1543,133056342933551),(1544,15435563055),(1545,15436464192),(1546,126457663143994),(1547,8486150848332190588975),(1548,1062975969319846056),(1549,125904685375521),(1550,15704457319),(1551,15436021807),(1552,11806735945873540644896),(1553,73148683042801838890270862),(1554,1053956124741918895),(1555,68915671633582329186009230),(1556,11585253399457786454071),(1557,127008023134231),(1558,87421711753262),(1559,100065759199289),(1560,12765561280206010277919),(1561,648586521364127759),(1562,37783396411922745173434393),(1563,15705161902),(1564,87971601784878),(1565,119857371365409),(1566,128656686399546),(1567,113259361976353),(1568,1053921484755968033),(1569,128653464518689),(1571,571996609764109550677863374870),(1572,1040450275608232111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeec522c21f0fcd 0xeec52281368777 0x10ec080810913a6 0x4045228ad48203) (w 0x3944694101986e 0x4060808be68213 0x121a1ddc3171035 0x2aea21dc317031e)) (q (w 0xf1460a48d381ca 0x2d2001c0030202 0xed42bb49d38992 0x15de1048a94876b) (w 0xd561ad8355110d 0x4041aa83b50871 0x4041e28c010006 0x19bc09f862c8007))) (q (q (w 0xd562bb82e48203 0x1ac21adc5a50bd9 0x1a5a1dac78d0272 0x216a1e2c6f90272) (w 0x22c434f44398412 0x18ac08045778e4a 0x1696564875c8203 0x17b63ae84c10f5d)) (q (w 0x18ae15489050809 0x154c443c3650225 0x24161b0840f0b8e 0x9fc140822511c1) (w 0x2d2470c18d14b2 0x21bc34b4ac38406 0x54592486f967e 0x2b5657883731593)))) (q (q (q (w 0xf4a592c0d516b5 0xb3438c4b3390ca 0x22342064b3f8d12 0x1f145a14ba18a9a) (w 0x11c08a4b438222 0x29460058a50976f 0x2fbe40a87bb1429 0x1ba210bc2170fcd)) (q (w 0x34408946e98162 0x2c860748b209803 0x1fe1d2807f0b31 0xe961d780730b31) (w 0x1eca1d7c2950f65 0x1ed22ccc2e50526 0xa640d74c378846 0x4420d7c1870926))) (q (q (w 0x1ce04780b900e6 0x19a40a585d90c8d 0x1cd409c86af0292 0x3116264875a811f) (w 0x2712625c0df0ef9 0x298c3d34c4d824e 0x23c3c54c4f8eb6 0x314614b8a8e811f)) (q (w 0x314e2a7852d1691 0x1faa194c3291295 0xb94170894b832a 0x315e1f9873698ab) (w 0x1ca262cc4230815 0x62c13e4c5b8216 0x317e279873898bb 0x31862db888d0815))))) (q (q (q (q (w 0x24ea243c18d090d 0x2ccc08b4c6389e6 0x319610e80b4822f 0x71a4bdc97b02e9) (w 0x2c560ed8341162a 0x319e32b80950ddd 0x31a60ec81d30555 0x14aa4d3c9a7185d)) (q (w 0x37c30c4c2f8422 0x31ae1c4840c8c33 0x1c42636c84d0555 0x8fa4b1c9631686) (w 0x86454d4b438156 0x2d3e0988b4e9537 0x1c92637c1c106a9 0x16b40db4c719736))) (q (q (w 0xd41a485ad8666 0xaa46188411039e 0x180429885c5055e 0x73e06f84e10c06) (w 0x2d21a4c13112a1 0x31ce461895198de 0x1be029801b00dd 0x7e00f80a51079)) (q (w 0x14923e4c7c90225 0x10942074245848a 0x31d60c78b4c907b 0x1b5a4bec19b12f9) (w 0x126c2074c77844a 0x141c26f4c798a3a 0x15fc04e8a83165e 0x170c2ff88630b8e)))) (q (q (q (w 0x12c40824c7b8712 0x4161668a190556 0x28661f383eb0b45 0x20f263ecaf91111) (w 0x17452e483d81aa 0x75412688e494bb 0xb9403980b90332 0xdfc43d41998176)) (q (w 0x29c444d41d586fa 0x6660cc82e0849b 0x2d6a3dec7bd05c1 0xe2463048e5858e) (w 0x10ac3454b5b8882 0xa243844c618f62 0x23c4544c7f8e3e 0x1caa640c7030d5e))) (q (q (w 0xd4c1c74ba7974e 0x21dc51a82a69907 0x87451b4a358b06 0xf4442f8b2e946f) (w 0x2852643c095190b 0x28ca644cb2f10b2 0xdac1e84c8b8672 0x323e449876c991b)) (q (w 0x323a648c2890f65 0x18c6404c8f813a 0x80c0d088049927 0x49c0914c958382) (w 0x326604580c6992f 0x326e14b823304f5 0x327604e8b331151 0x7fc64fc21902e9)))))) (q (q (q (q (q (w 0x2e9a650c23302fe 0x198435281318262 0x210c4c04ba797e2 0x316c393484385c6) (w 0x316e56e86a497e3 0x38260dcc1b0f09 0x25cc3214ca38622 0x12aa652c7310d56)) (q (w 0x23740ba4ca78382 0x2541e84ca98346 0x2be40914cab87de 0x2dce5b98720995b) (w 0x26023f7c0150fdd 0xaa4618cc3109b2 0x15342c1888d10ee 0x32be211881501be))) (q (q (w 0x64433e82d71781 0xa5c13f898d161a 0x174c4db80a50502 0x1d7c392823916f6) (w 0x1d743a8874d07da 0x32c626180b49783 0x2d9a4f3c2ff13cd 0x27a400980b5090a)) (q (w 0x6140d381ad11c6 0x2b043a74cb3936e 0x181c06680e90702 0x32cc14e825f11ba) (w 0xa544c6867d136e 0xfb45e0865b0292 0x1d7c39287510e9a 0x30343ab4ac18eba)))) (q (q (q (w 0x2b0411c8baf133e 0x2ebe26387869583 0x2f0600a801311c5 0x1fbc13f47cf8f9e) (w 0x2b043e7c2390f9e 0x2b060068bbc8fdf 0x7746548b0d10fd 0x96c0d18239127e)) (q (w 0x8e413d827f1442 0x21fe1598a9483bb 0x492510c3ed0889 0x2ef6075805d0156) (w 0x2940c2829904ed 0x77e23081de9953 0x2a1a098c0b30261 0x88c0d74a87837e))) (q (q (w 0x88e17983c2835f 0x25f21e1c15d1405 0xbac03f497d88ae 0x280e0ad8c5480ff) (w 0x150a1d3c45b074d 0xbdc111454385b6 0x83c3e181128447 0x170407042f7808a)) (q (w 0x2d760308b5c8f87 0x2712468c0e711a1 0xfb43f049c581ce 0x32ce18a88cc98ab) (w 0x25f248ac9150d2d 0x21045104cb58416 0x1a6c35282e1196f 0x204640883d09973))))) (q (q (q (q (w 0x1afa65dc1ed1691 0xe6c4aa46bf8412 0x32f602088ca92ab 0x1a0a65fc28d0fc1) (w 0x2ce45e24cc181aa 0x30ce61986b2978b 0x1566106824b0ab1 0x2f5a5f9cbf30e25)) (q (w 0x2bf440b490f921e 0x24437b4817858e 0x23ac3834afd8cbe 0x330e3c787b70cda) (w 0x331632a82950e3d 0x1a7c3a780df0e19 0x189e0d08626998f 0x1cda121c24300f9))) (q (q (w 0x245435843b5876a 0x31fe63f86ec9993 0x2852282c3bd0a09 0x2d543524ccb8512) (w 0x3336211875e96ab 0x229433b82d30e41 0x3336666874e999f 0x1ea264fc21d193d)) (q (w 0x2732668c75d098a 0xb1c0424cd3829e 0x15561a38554810b 0x12ba66ac1d9071d) (w 0x23da0efc4a903be 0x31f407580630a42 0x32b263ec0631216 0x544024cad80c6)))) (q (q (q (w 0xb1c11587b499af 0x1ed266cc2ab055e 0x2743554b119622 0x4fc31f4cdb8dfe) (w 0x4fe0a086830e56 0x242a0a0c09d01c1 0x7341e14cdd80c2 0x337e15482a70062)) (q (w 0x3820e3c1c71011 0xf941f68ce19412 0x10ce1a9843299c7 0x1ba672c18f040d) (w 0x2e9c0938ce7843e 0x32412e80c299d3 0x34c5a0867684bb 0x44259ccb390e22))) (q (q (w 0x4d43184b419742 0xa5433c4ba18dde 0x218c1b183d099d7 0x52c3244ced8a9e) (w 0x33ac3264cef8f1a 0xe5c1ff83de99d7 0x33c64208bd687ff 0x19ac39b892513dd)) (q (w 0x19840a18656924b 0x4ec341464d8c9a 0x1be42b986a48277 0xcec26884ac93df) (w 0x23e603188f899e7 0xca6516832905f9 0x28b60208b310e11 0x15fc41587c504e2))))))) (q (q (q (q (q (q (w 0x2f5c39c4b318aa6 0xfec59885d719eb 0x24409889a70e6e 0x38a598c6570dde) (w 0x4440398b2f0056 0x154c2a0857f1056 0x13cc542850d0c2a 0xfec35d87230e72)) (q (w 0x28b2039c0910262 0x15fc4158271165e 0x1ca071c0910aa6 0x1cdc59880e30bae) (w 0x1ce32b89a70dde 0x38e30a8c5f11d5 0x12c516c3230749 0x20ac08880bb0172))) (q (q (w 0xd3407185530a82 0x1aec391872d088a 0x38e048813107f6 0x15fc41581f704e1) (w 0x2d407185d70aa6 0x1cdc32b809100e6 0xaaa039c9a70dde 0x18405a40e3855a)) (q (w 0x1cc426386090263 0x340078aa5055b 0x33de23286089663 0x1a5a67ccb0f04fd) (w 0x13cc26f4ba19742 0x175c29882a689bf 0x131c0cf80b499f7 0x200c18a80150e62)))) (q (q (q (w 0x29845d3480380aa 0x37c2084cfd824e 0x340661280b499ff 0x3404681c4c30e65) (w 0x341e05583ca9a0b 0x342606680df0d36 0x33d2685c9690e71 0xfbc68588470b9a)) (q (w 0x3c40a686570e56 0x2ac5308889024e 0xcec3948d090662 0xa5c5d14cf58e12) (w 0x8940528ca904ee 0x14c44d082af0cae 0x26860d8872f0aa6 0x13bc654c235193d))) (q (q (w 0x10441c083890e6a 0x33d434d89a10b8e 0xcec25387291a12 0x1c2431a872f0662) (w 0x62c5a68061040a 0x304a4d0c9ab1a0a 0x2cc411f4c139182 0x2684609800b001a)) (q (w 0x317c28549a19a0a 0x1cdc27088c70c16 0x12242238281044a 0x17e45388af104fe) (w 0xe24005800d055a 0xd7c4d087ef0e6a 0x304c4608c109827 0x1ca43938803016a))))) (q (q (q (q (w 0x200c4d0880709ca 0x178c5ff4c138e4e 0x304c1af87ef08a6 0x200e39388031342) (w 0xd2433384bf0cc9 0xb945fe858d0a96 0xa5c06680e90202 0x8241408c2711ba)) (q (w 0x2be45004101840a 0x4040c58b4d0376 0x178c030818b177a 0xd7c3f7880708a6) (w 0x1e4c25f87968203 0x1fbc40384530bc6 0x404070434986be 0x3ac68341018692))) (q (q (w 0x26862f18b368693 0x40405a87ef08a6 0x406272835f1006 0x1e1a1d9c3b30185) (w 0x2fea500c789097e 0x1541b98015033e 0x1fbc30e84530bc6 0x1a22080c10106be)) (q (w 0x142a30ec7ab05a6 0x16543058c731596 0x29f2565c603118e 0x2b2c27084dd0712) (w 0x230c2df840a94fb 0x19243c689c30712 0x33c253eca7d0efe 0x1e2c3da88c307da)))) (q (q (q (w 0x29f43be86470f66 0x9fc14082251032 0x26ac0058af10662 0x2d407088c114c6) (w 0x12242238453100e 0x200c0c885f90bc6 0x201e080835f0fde 0x1dd43cc8b070ec9)) (q (w 0xf323b2c45b08aa 0x108c62a481987da 0x1e8c3cf8b090296 0x190632087770f0a) (w 0x175c5e7859518e5 0x1e8e62a8a2109e6 0x309c1b982331369 0x1ea2461c0610316))) (q (q (w 0x108c26386430f46 0x49c53081368f47 0x30143d18c02936b 0x230c05a89b5175e) (w 0xa041af87ef0c82 0x40440180e115aa 0x2c41d4641900e 0x9fc0d68b0e8f47)) (q (w 0x1102403c45f04fa 0x318c602480d901a 0xa5440688690c16 0x2a7460180e1181e) (w 0x2f24080864100aa 0x1f3c05a8c1f1006 0x11e421187aa901b 0x1e1c45083ed17f2)))))) (q (q (q (q (q (w 0x26ac1988c1f098e 0x300c08086410bb2 0x1f3c05a80e10202 0x190402a88c1101a) (w 0x2be417d8cf88f9f 0x86c5918b4d162a 0x1545ba818b040a 0x4063e786410202)) (q (w 0x1f1210dc4c7168d 0x1de23e7ca150f76 0x1682406c6ab1712 0x27fc1b745a18626) (w 0x6c02a8313128a 0xdbe09389cd1836 0x100a41dc2971729 0x8400b808b0612))) (q (q (w 0x2e440ba8185003e 0x29844c78c1b1076 0x26d402a801b06de 0xeca00fc0a5024e) (w 0x2c449b40218772 0x7e00f8cfc8613 0x3d21b7c2390bc1 0x176432640f5899e)) (q (w 0xece4c78149027e 0xee64f08a4f0b69 0x2aca201c5c10cdd 0x287a326c41d0832) (w 0x1a0a41dcab30736 0x130433e48a18766 0xafc15d8cce9187 0x26d64d480e0928b)))) (q (q (q (w 0x19f2527c4c70d11 0x26a44d5838113ca 0x111451083e501c2 0x16342c98847107e) (w 0x1a3c34183b305c2 0x1a2c22685a893cb 0x2d426384c30d12 0x27964f286808b53)) (q (w 0x1a3c4c388a111ad 0xf946704a7d8d22 0x164c41f84451442 0x1a3c34183b305c2) (w 0x12024f2ca7d13ca 0x29c41028a7d89a6 0xdbc4d94ab3831e 0x22f41248c55199e))) (q (q (w 0x19e41d986910d02 0x1a3c34183ed078e 0xc645018b7886df 0xe0411283cd1042) (w 0x19ec3428a1f0572 0x1a3c34183ed0d22 0x33407584029407 0x154c2bf88691406)) (q (w 0x185430582bf0b2a 0x26cc62a850d10ae 0x19e41d98b7b0cea 0xdbc347868307da) (w 0x1a240c58c0c86df 0x100e052857504fa 0x215c1408ceb1366 0x19e41d9836f199e))))) (q (q (q (q (w 0xdbe347868307da 0x1a3c140840319d5 0xc6403b8b708807 0xf341e78a210062) (w 0x21a441f82a9054e 0xfb42c685930b02 0x100e20189b29407 0x19dc6678a03142a)) (q (w 0x1a4433d86710d0a 0x1a3c33c86830766 0x13a41c084eb044a 0x2c9a501c36f09e2) (w 0x2e640bb846f05fe 0x21a43e58821079a 0x19e42c6859110a6 0x2b2e347868307da))) (q (q (w 0x2e64237831d12f9 0x21a43e58821079a 0x175c2e685d10afe 0xb941688513088a) (w 0x19d44d98acb05c2 0x8941c08a0316f6 0x13c427e84eb09d2 0x1a3c33883ed06de)) (q (w 0x19e434183b30d22 0x1dc019851e86df 0x1a0445e896d08f2 0x148c41189b90736) (w 0x20841378195011a 0x1a3c33d86710d0a 0xdbc07086830766 0x19d434882d1059e)))) (q (q (q (w 0x19e46678b7b1366 0x182c4ea844488df 0x11bc2be8853107e 0x1a0c1d986910d1e) (w 0x19e46678b7b1366 0x19f4262868888df 0x29c465899b09d3 0xf945f085138fb2)) (q (w 0x26e650e89a89047 0x1a4423787c717ad 0x1a041c086830766 0xdbc07089b90736) (w 0x19e46678b7b1366 0x11bc019807c88df 0xb3c411896d08f2 0xecc26b867b114a))) (q (q (w 0x22f41c086790d06 0x3844dc839b0d02 0x2792237c69106de 0x1634423840b0662) (w 0x22f4237838105c2 0x26e41cd86810766 0x1a0c33c836f01c2 0x29da1b7c6790806)) (q (w 0x131433e44038022 0xa0413e89b288df 0x208e26386728f8f 0x15fc1728cbb1151) (w 0x18544dcc5950aa6 0x19cc1c8867c93ab 0x1a2c47184c30982 0xe461b7844d0322)))))))) (q (q (q (q (q (q (q (w 0x19f43398c9f13f9 0x9fc11a84c5098e 0x27961c886890d0e 0x1a244f2818b1045) (w 0x1e8c33e43918722 0x2f5433e48238992 0x134c45883731036 0x19cc4f4819f0412)) (q (w 0x2ac675866f1046 0x4400580a50026 0x1a3c1d98391011a 0x19e21c8c6790d06) (w 0x128434548239142 0xcc425381b10943 0xafc2f58415056e 0x182c20e88bd0a2a))) (q (q (w 0x1a3c28687e110ae 0x1a44341836f088e 0x13c433c83911366 0xfb44da451589da) (w 0x145466748a187ca 0x13b427888a110ae 0xe444d986830d1e 0xdd433e48a18cf2)) (q (w 0xf3402e82ff06c6 0x163433f85a910d2 0x2854671839b0826 0x1a3c33b80ed01e2) (w 0xe444d986910d06 0x2a0a2d4c3810cf2 0x25b24dac9b90b7a 0x1a063418681117a)))) (q (q (q (w 0xe6c33789b50cfd 0x26cc33a868101d6 0xe0406686790722 0x1a24189846e8d03) (w 0xfb4070899b07c2 0x16a4340846f87ca 0x208c341868f1142 0x1a0c237868e8b53)) (q (w 0xcc425384a088df 0x20fc22285110c9a 0x215c2c685930bd6 0xae40d882bf05c2) (w 0xdbc223868f057a 0xe444d986910d06 0x11ac18144a18cf2 0x19fc2d383cd06c6))) (q (q (w 0xc84217883b0ab6 0x1f2c41f850f088a 0x16442c984fb10d2 0x333c50a88570b1a) (w 0xe0423784a10cee 0x1a0c347867b0d0a 0x19e41c889b30d22 0x208c45085a91046)) (q (w 0x1740f786728607 0xb94410866f024a 0x175c2ca857f1372 0x26cc33a8a1f088a) (w 0x89441186790722 0xdbc18184e70d6a 0x2dba237c68f0d06 0x66c291846d03de))))) (q (q (q (q (w 0xb94410850f05a2 0x16542bf87cb05c2 0x1f842eb85d109fa 0x237c50a44a1888a) (w 0x22f40758677199e 0x3342b9866f0942 0x1a44338868508de 0x19e41c889b30cea)) (q (w 0x139c35a82251046 0x1a3c341836f0606 0x24dc18b84e888df 0x139c23780e107c6) (w 0x1282181c36f0606 0x9bc1d9885313e6 0x1a3c3388685044a 0x26cc33a86910d06))) (q (q (w 0xc0c04686790722 0x21a42ca89ec86df 0x1a0428a43b38b7a 0x19e415f8ccf0572) (w 0xf3c33f446f86de 0x1a4445e83b30736 0x13b41c08303011a 0x1a3c237885709e2)) (q (w 0xdbc33c83911366 0xb842c9883f088a 0xe444d9868308de 0x29c070436f8cf2) (w 0x208c1b783ed156a 0xc0e34786830606 0xfb455a851301c1 0x23c21b7c3e50d1e)))) (q (q (q (w 0x32242c683c9118e 0xdbe1b786828723 0x1740c58a7f0249 0x19f2250c0ab08df) (w 0xd241d044a78992 0xc0c264867d0202 0x11bc33943498156 0x1a0a1a4c0ab0692)) (q (w 0x2ac55f44e795da 0x1812288c3030692 0xdbc3478691199e 0x2bc2289c3030d1a) (w 0x47c09385130502 0x139a28ac0ab024a 0x34564868b1212 0x1f1c07884c30bb2))) (q (q (w 0x2ac347828119d6 0xd2428886730a2a 0x164253400d8cf2 0x144c0938123027e) (w 0xd242888673001a 0x105a006c0ab0cf2 0x257407588c714e6 0x333c305841d117a)) (q (w 0x181428687e1057e 0x1a0c4118691130e 0xdbc34783030d1a 0x3633c800d1366) (w 0x2f6a02cc90b0cf9 0x165463784531566 0x18142868ccf0c2a 0xc0c3468691130e)))))) (q (q (q (q (q (w 0x19e41a4c36f0d1e 0x139e0528c5c894f 0x26ca288c0a5157d 0x129c1408ceb09ce) (w 0x293a253c6790d1e 0x33ac14086730aea 0x129c33c89b30d1e 0x22f402c868a89cf)) (q (w 0x261c3f084c30992 0x129c33984e70d06 0x1661b7868f0606 0x22f434584e50cf9) (w 0x261c3f084c30992 0xdbc34783030d06 0xc0c1a486728607 0x2bc44d943038cf2))) (q (q (w 0x19e402c83030502 0xc0e651837280b3 0x36006898f00b1 0x267202cc8411429) (w 0x17c4494349819a 0x129e031889286df 0x121c009846f1419 0x144e1fd890e89cf)) (q (w 0x9ca28ac8790bd9 0x49c04682e310b2 0x81c41b888902ee 0x18c2f645a78bda) (w 0x1c1444d87a88b53 0x1ebc2d485a7097e 0x1cdc28a86b10412 0x3340da81b10d62)))) (q (q (q (w 0x6d638f82a3054a 0x2a12151c1610221 0x130c3d642a587da 0x311437384e50a2b) (w 0x1c404345a78dce 0xc9c27d80bb017a 0x143429c895b12fa 0x92c2ac82950a26)) (q (w 0x1b2410587b50f66 0x11943be86e70f32 0x21dc2eb85410b2a 0x11142e887cb0b9e) (w 0xb92038c7350292 0x175c2ca8071075e 0x30dc39a8149088a 0x1c63738c0f0efa))) (q (q (w 0x1c405ec3fb0f65 0x1c63c585a70cd2 0x1eca1d7cbbf0ed9 0x13943be455987da) (w 0x1e2c1f6808f17ae 0x17ae0fb8b8e8b53 0x13243d38a3f0eb5 0x142a326c6e7098e)) (q (w 0x1454373466f92fa 0x13244d5875a8a2b 0x154c64046718dce 0x1db42d485d70c82) (w 0x1c743d98045021a 0x14543be87b51712 0x191c2d384c90eb6 0x1b9c39a808f0c9a))))) (q (q (q (q (w 0x169c3ee87d08b4f 0x1c43cd8671066e 0x1b9c264875b0a2a 0x131c2648c4e80e3) (w 0x1c637380710d5e 0x1456038805d159d 0x5622d3cb6100e1 0xb8c39a45a9833e)) (q (w 0x193610f8b648c83 0x1e8c4d8467195f2 0x4400588048ce7 0x19ce33980710017) (w 0x1d6a33fc28d04e1 0x10ec3d34681898a 0x3244381468580e2 0x1c466e86808d17))) (q (q (w 0x1aba340c76d0d0a 0x21c404680ab022a 0x152c2c082a7044a 0x1040d882e10b1a) (w 0x157410281ff0502 0x1a160388451031a 0x114c32e8219151d 0x213460046e780e2)) (q (w 0xd943ad47ad97ca 0x12dc2b485f08f8f 0xe424e8569836e 0x3ec28e81d10052) (w 0x1ed4218878a893b 0x82432045f18d1a 0x208e485877c8c83 0x74401480390b59)))) (q (q (q (w 0x223407d82ab081e 0x2a32014c5450b06 0xaa463481b700f2 0x2c4441240398556) (w 0x13143ad833b0efa 0x329c25887a70f6a 0x1c42288ad10662 0x3ee07f82bf019a)) (q (w 0x3fc0c78b2302a9 0x1baa07dc0fb00e2 0x540c7845106e6 0x3ec08d80eb040e) (w 0x1aba07dc0710382 0x1c402080630226 0xa042ae868a8237 0x13142c687a705c2))) (q (q (w 0xb1c10482ab0b02 0x1d6c39a80710dca 0x46c647811083a3 0x2f3c0c6868a8b5b) (w 0x722345c071037a 0x126c1c748259216 0x92c28e834703ae 0xb840cb89690846)) (q (w 0x92c412877c8497 0xb8410282030d16 0x17142c6861b0236 0xaac2c385810a5e) (w 0x1cd437282c70412 0x1c4364878b03a2 0x1db20e8c7b5053e 0xa64628424b812a))))))) (q (q (q (q (q (q (w 0x33b41b281148d17 0x1c0c3458a58904b 0x234049809d0cd2 0xa245c7483b80e2) (w 0x22861298870909b 0x1c7246fc2c70f69 0x23c0388c6f142a 0xa2425287029213)) (q (w 0x1c439a89090502 0x243e1448908894b 0x1c41428c5d0e05 0x81249bc6730502) (w 0x2c5c038495b8a42 0x1c40208c92930f 0x26ce0af8070933b 0xd7c326c64d00e1))) (q (q (w 0xc4c0308374936b 0x229c17143758676 0x20f42e385950e6a 0x24c4198833b0efa) (w 0xa7c104808f00e2 0x277a41ec64d01e6 0x1db445385590be2 0x26c45e787f10e6a)) (q (w 0x824079883d08a6 0x92c42d45f1853e 0x5dc38187f10e6a 0x2f3c03182071136) (w 0x23c03884531362 0x16fc4b4424b8412 0x1cd404787b5142e 0x24c4198833b0efa)))) (q (q (q (w 0x19a4125820900e2 0x6c42f8868d0b4e 0x92e326808f03a2 0x169e16a80e50b69) (w 0x265c40283e5144d 0x95c3da805d02b2 0x1cd433982b70a2a 0x169c34681c11552)) (q (w 0x3ec548415980e2 0x2a3c2d381590772 0x1c410e8219043e 0x230207dc6730412) (w 0x3ec4d88bcf00c6 0x19c409240fb80e2 0x1c7412580cd00ba 0x27a407dc07101f6))) (q (q (w 0x3340e8415980e2 0x70438e81b1011e 0x2222125c07110f2 0x3ec038824b02b2) (w 0x57e0af8bce82b3 0x56607d807102b2 0x3ec03889e91561 0x6c45ac8b648497)) (q (w 0x1c412580cd03a2 0x1c72125c159011e 0x5644d8824b162e 0x263207dc0fb00e2) (w 0x57c4d841598512 0x242c3e3415f80e2 0x244c38e80df0efa 0x1c42e08c810082))))) (q (q (q (q (w 0x57c07d86af011e 0x3124038424b8e06 0x57a1dcc24b0eda 0x322c3be4515930e) (w 0x1c7406880df0d1a 0x19a43ee84010a2a 0x23c3cd81131056 0x1c0c0af80fb0d5e)) (q (w 0x92e1dc824b0eda 0x23c4858c4b0b59 0x104489871d0f8e 0x3ec35780710496) (w 0x1eca125c70302be 0x57c1dcc7b5094a 0x92e125854b0b1a 0x152c340883b0229))) (q (q (w 0xb1c3be858d0d0a 0x7443da80df1212 0x1cd407d86af011e 0x814020855d0502) (w 0x70438e81bd0362 0x57c125818d03fe 0x1f343ad41bd80e2 0x1c40de87a7098a)) (q (w 0x1df44ce86808497 0xa242c68bef0a96 0x3ec357808f121e 0x10438e87030f6a) (w 0x37c0e844a58f66 0x80c48581b10efa 0x3ec357808f00e2 0x1e9c262875b02be)))) (q (q (q (w 0x129439a4515837a 0x1d6c228871d0a2a 0x57c0de87a7098a 0x70411e41bd8496) (w 0x57c038824b037a 0x152c2c683b882bf 0x334047811b037b 0x1e9c262875b02be)) (q (w 0x74438e411b979e 0x1c410189130362 0x3345e7811b011e 0x219a08dc9b302be) (w 0x6f4089420386c6 0x3ec357808f06ca 0x26c43ad815f019a 0x24dc38e411b8236))) (q (q (w 0x1b243da8a171726 0x1cd417287990e8e 0xdfc04786410412 0x46c038821f0c8e) (w 0x23c2cc873482bf 0x145a0dec11b0412 0x1e643a3824f0a0e 0x11140de8cd50f6a)) (q (w 0xb941bf837d02be 0x21dc2c685cd0c82 0x1b24089854d0a96 0x82407d86af011e) (w 0x87c3238735092e 0x86410e8a8f0482 0x20120afc11b00e2 0x1ed450b871d0a42)))))) (q (q (q (q (q (w 0x1c439a8209011e 0x20120dec75b0236 0x1c74125c089144e 0x1c416982c70d1a) (w 0x93e334808d0502 0x10c407c80830189 0x3ec047868d02aa 0x20e08d8071043e)) (q (w 0x8ba07cc24b00e1 0x9a403c83a90a0e 0xe4154851d0a32 0x93c04180f90e3a) (w 0x125c0f387470d92 0x86410e8a8f0e6a 0x160414083e50086 0x2342c788770a8a))) (q (q (w 0x152c08880b70cd2 0x191c02381bd0b1a 0x10408d8071043e 0x3ec357808f02be) (w 0x237c15440398f6a 0x6dc2b2800100f2 0x79c3a386c903a2 0x152c088858100e2)) (q (w 0x607d86af011e 0x3141a88257056d 0x70440280f902aa 0x31a05bc0fb00e2) (w 0x1ed400380830112 0x40d882c3040e 0x125c05b871d03a2 0x10410c821d151e)))) (q (q (q (w 0x87c323815f0086 0x2342c7854507ca 0xb942c6854b0222 0x82403887350072) (w 0x3ec357808f0236 0x405e86688003 0x1dac1fa81d48003 0x19a434587030f66)) (q (w 0x152c0888001017a 0x1b2401c82e50b1a 0x82404787990e8e 0x57c02182190e6a) (w 0x46c038821f0c8e 0x208a000c0fb0d5e 0x6f201cc08f17ae 0x1d6c01c85d70b2a))) (q (q (w 0x10402380010f6a 0x1c410f864702be 0x608d80fb0d5e 0x37c3be833b1165) (w 0x1c40f085b50e3a 0x33408d80fb0d5e 0x7ec67940398002 0x1abc06f877d1216)) (q (w 0x46c038800101f6 0x70449e85b48087 0x87454780430e3a 0x4066811b00e2) (w 0x26d408d40018072 0x2302000c0010eb6 0x26c4038895303f6 0x408d8bcf0dce))))) (q (q (q (q (w 0xf942ac83ae8073 0x10e0008bcf1362 0x20e44981fd14c9 0x403880611361) (w 0x153c4318bba816f 0x4440668038817b 0x1db441d80b7017a 0x1c433980430106)) (q (w 0x114c07d86af011e 0x2f3c373816f1362 0x75201cc0010236 0x10e1638883085a) (w 0x1b2405e82a30f6a 0x82404787990e8e 0x87c32387351362 0x156401c871d00e2))) (q (q (w 0x46c373816f1076 0x45e780fb0d5e 0x10446f8832816f 0x1abc047883b016e) (w 0x1b9c0b7820901f6 0x46c0008735179e 0x1db201cc0390e3a 0x26c45e780390106)) (q (w 0x1c408d800108a6 0x68424240018f16 0xd2c2b440398352 0x21420781d3006a) (w 0x1c650b858d108e 0x86413c8aa9153d 0x7fc3978ca1146e 0x452041c1c1031a)))) (q (q (q (w 0x87c1b58635025e 0x182c2a9886907a2 0x1cdc1f9850f0c2a 0x1c9c60984890e4a) (w 0x267c242869b0cae 0x27a400980ab014a 0x21c413c808d0502 0xd8c44b408f831a)) (q (w 0x87c31a8047025e 0x8fc60989e90e4a 0x2de3938083031a 0x20c05b8a0d0d35) (w 0x195a05bc72718ae 0x1b4c04180b70a22 0x2a7c0f1888a816f 0x8d456c81a91746))) (q (q (w 0x6343978aa7089a 0x2c411f408f811e 0x2dc0478083031a 0x29c2041c6d3011e) (w 0x63447b808308a6 0x27a2047c6d30106 0x6ec58788071796 0x17240c6872f011e)) (q (w 0x23e369808308a6 0x121c047801310e1 0x23e369808308a6 0x23c04184530499) (w 0x184369408f8da6 0x2dc0418628816f 0x9e4654855c816f 0x1c9c1c08970818b))))))))) (q (q (q (q (q (q (q (q (w 0x2ac4cf86070d36 0x21c439b865711ee 0x2a7c11a825f052e 0x8140ed80c5043a) (w 0x63439780b71136 0x18d404780830da6 0x31e0238724816f 0x238c055869b1006)) (q (w 0x23c041804111ee 0x1b4c0c680b70c6a 0x1a6c18880c681f3 0x189c0d480af1132) (w 0x31e0c68041040a 0x31c54f8235133d 0x226c10281db01f2 0x63431a80b70082))) (q (q (w 0x1b4a05bc08f0da6 0x18a2063c0b7043e 0x2dc063820500b6 0x20e369818d0106) (w 0x278a05bc0d50cf1 0x3e627880c78736 0x2063c0c70001 0x281449c40f981f2)) (q (w 0x2cf415340fb889a 0x15fc298811b94d2 0x28fc32d412f8456 0x194426384c90cca) (w 0x48c10f89e882bf 0x20afc15f00ae 0x108c47241a1954a 0x107c210887a8353)))) (q (q (q (w 0x19840af8ba8837b 0xa9a0afc127028a 0x7461158a6903d2 0x19920edc9391411) (w 0x18ec00041e39812 0x18c402386f283d3 0x1924023875c845f 0x93623182588497)) (q (w 0x2127c0910ca9 0x1ad4222425789de 0x21a464688a884b3 0x2742eb85cd0aa6) (w 0x223443b8c7884bf 0x1d3c5c4870c84d3 0x195a169c4c90ebe 0x75c1c7435182be))) (q (q (w 0x37c16382a886d7 0xee616a8b0c875f 0x12964dd850316ad 0x2b4454080e90679) (w 0x327c11b84510c3a 0xafc58b82b70b6a 0x1e9219ec1c10f26 0x2d426084c5162e)) (q (w 0x4d432144ef8992 0x13bc104821f05c6 0xd7c26480b5067a 0x164c26084c50f4a) (w 0x8ac1418cde867b 0x62c05a44ef832e 0x2c02283c4c90a07 0x87c57745158432))))) (q (q (q (q (w 0xd7c5e884c9016a 0x14c5774545898a 0x132405a8545040a 0x141c262835f17a2) (w 0x151644580008a0f 0x15662d28ccd0fc1 0x22b2c6950d61 0x8d4000439b8736)) (q (w 0x8de11b8000846b 0x2275c4eb0001 0x113400044ed89da 0x114e26b8452889b) (w 0x2271c4e30001 0xe640004397872e 0x8e611c80008733 0x11422b4c9290001))) (q (q (w 0x2524000445189ae 0x169e47180008b33 0x22d6c9bb0001 0xedc00045b58fae) (w 0x16fe4fd8000876f 0x22f8c4d71419 0x135c509462793c6 0x190651280008c77)) (q (w 0x2323c6e30001 0x2954000464d94ae 0x8fe26b823e8ca3 0x2334c4d714dd) (w 0x2a8400046719272 0x1a0658280008ce7 0x2342c9930001 0x2c6c000468b9412)))) (q (q (q (w 0x1a564db80008d1b 0x2357c4d71615 0x202400046b592f2 0x181e30380008d93) (w 0x2369ca530001 0x286c00046e39696 0x1c0e4a180008dcf 0x238ec94f0001)) (q (w 0x27dc00045e18bc2 0x6260c480008e4f 0x2942397cb570001 0x135c1d0473589ae) (w 0x1d1e26b8c228743 0x23adcb7b0001 0x1fe400040038006 0x55e0ab80008edb))) (q (q (w 0x2d0a2d2c4d70b49 0x24fc000477d89ae 0xbe626b82f88f17 0x23ccc8910001) (w 0x1fbc000479b954e 0x7760ee80008f4f 0xcd211ec4d70479 0x2b04000433589ae)) (q (w 0x1ed644080008f67 0x23e3cbc10001 0x135c66c41c7838e 0x1fbe67180008faf) (w 0x23fcc8170001 0x2cc4000480992aa 0x1d9626b8764902f 0x139a411c4d7157d)))))) (q (q (q (q (q (w 0x135c28844e789ae 0xffe1ff80008a23 0x23a415cbcd0001 0x314000408f89ae) (w 0x3ee07d8000818b 0x20edc1db0001 0x135c2ac4001894a 0x135e52d8bd0894b)) (q (w 0x31ba237c0ad08dd 0x1dfc5ee85950512 0x11144b685d70e52 0x1409380cd09ae) (w 0x48c1f2818f08de 0x24b41c0805d015a 0x545258abb01d6 0x2aec07588d3117a))) (q (q (w 0x2f9c26983ba88df 0x11bc102880514b6 0xe6c55c446f80ba 0x192c1bd878e89af) (w 0x2e6c2d2850a8ab3 0x127c155483b8e4a 0xb3606a842b059a 0xe405f80670049)) (q (w 0x81400b8485065a 0x63c18b8a0b0246 0x2972012c0ad00ba 0x642eb4039824e) (w 0x6644184450412 0x19e2c68853165d 0x2fe3b983ed0efd 0x57a196c5e5054d)))) (q (q (q (w 0x1434b449f8292 0x101421985188bcb 0x4cc2f2443389e6 0x1bbc09585e4907b) (w 0x40c08e412b8cea 0xdc093809f0186 0x1ac37783c50256 0x1441e24103824e)) (q (w 0x40e00d86ef0206 0x2e8208ec25b0535 0x1be2081c103000a 0x40e0818653107a) (w 0x2c72095c3411355 0x16c4ad429b8672 0xd06677873680b7 0xf1630a850f0bd9))) (q (q (w 0x1dca05bc0b70e51 0x3543bf45e59982 0x3f607e850a81ab 0x194e638875d0e4a) (w 0x1a3a07ec28901f9 0x5f413640d581aa 0x4ee0a4813a82fb 0xd4409d813d0e55)) (q (w 0x4f601b868a8277 0x44a33ac4c50dfd 0x16bc026807b10ca 0x168c43d85350a52) (w 0x10b438340998132 0x28841bc834d0132 0x40c37886b70df6 0x26609e80e10812))))) (q (q (q (q (w 0x13c428484890d09 0x1f2c1e683810e5e 0x2642e685d110d2 0x4f4070870510e6) (w 0x26637c86ed0cea 0x124417e83990da5 0x1bfc22685b5140a 0x1bf404c82ff0602)) (q (w 0x247204cc13d01c2 0x1bec5b58b130bce 0x31fa180c7050de2 0x20f613982710456) (w 0x219653488db1739 0x46a2fdc5fb09bd 0x704229411b8456 0x2206402845290f3))) (q (q (w 0x222e4ee83ed0bd9 0x15b2448c05d19c9 0x270c3c6456d8712 0x226e0e08890912f) (w 0x101e10e84071669 0x64a453c28905c1 0x239a43ccc7510f2 0x10ac46148d389e6)) (q (w 0x18a2215c3c118c2 0xacc44848c39136 0x10ac17c89bc91bf 0xb8c2c78877080a) (w 0x230c4f085ed0782 0xb5412a8ad70412 0x237c0908127057e 0x3d4331425590f2)))) (q (q (q (w 0x2a7c3578afb02ea 0x60c203820485f3 0xb640a682f9192a 0x237c090812704aa) (w 0x120212ac879057e 0x32540c18ae308a6 0x2c34368817485f3 0x25744de42f985f2)) (q (w 0x137426d82250712 0x1434192897c880f 0x165430582df1076 0x12642038603118e) (w 0xf0427986290966 0x130463886bd0bda 0x1266445850c8857 0x1b4628c86210f96))) (q (q (w 0x13cc2608c710856 0x17b2215c5ed0782 0x1262368c3c10da2 0x12da24cc5ed09e6) (w 0x101c0eb844906b6 0x182c2ca88c705be 0x13cc1a984990c2a 0xfc44be435b8bda)) (q (w 0xb7c286850b03ae 0x189431085950f96 0x23bc368835b080a 0x13cc21587010d8e) (w 0x11942f683c10c52 0x38443c82f90482 0x142a12ac2551136 0x21a43e583d30906))))))) (q (q (q (q (q (q (w 0xb7e172858d0b22 0x26f217cc09f134d 0xb7c1c083891572 0x46622981270232) (w 0xb7e45584c115e5 0x48417c808d0231 0x13cc16f80e5024a 0x8242f683c10c52)) (q (w 0x226c070818f040a 0x46602e887904aa 0x4640c6888109cd 0x1ce208cc0b500ba) (w 0x229a12acccf1256 0x329c05a42df996e 0x12fc263879705f3 0x29a21adc46108ba))) (q (q (w 0x11742c443d390a6 0x265410d440788c2 0x5b422f845d016a 0x1e4a10dc17102e6) (w 0xf341ad82ff08fe 0x117c22e857d0b76 0x1aa446886628857 0x9bc3e0808d012a)) (q (w 0x2fa44c686870856 0x8943c28a9f1092 0x15c445a83810f6a 0x5b40b981710d1a) (w 0x117423186b50dfa 0x1e5c20387548857 0x101e05a8cb10992 0x1d52231c9d50a19)))) (q (q (q (w 0xd6c260879310f2 0x118422e8ca70f2e 0x5b40b9887d0856 0x1d521adc40702e2) (w 0x329c3cb84c10256 0xbec22e835b0436 0x53441b412b88c2 0x37c34386630d52)) (q (w 0x6a45928383019a 0xcc419d87770846 0x1d5425581df0362 0x117425f84c50f2e) (w 0x2a7c163878508c2 0x1c5c0b8817302da 0x5c40b6887d0256 0x6a6606879f02e6))) (q (q (w 0x77e0b9823b0f69 0x160c3cb8801054d 0x8ac5348579146a 0x1bf442481df0d5e) (w 0x12040bb821b0b92 0x117c22e81a90f26 0x4ac38b82c708c2 0x5c40b6887d153e)) (q (w 0x2c4411412b82e6 0x5c605883a082db 0x1eda0b9cd030105 0x333c38441a98ee2) (w 0x13cc0d441df84aa 0xbf210dc50b0a1e 0x4ac3ee423b8256 0xbee095896484ab))))) (q (q (q (q (w 0x5d217ec12b0b59 0x4ac21a41758256 0x101e0958a4886b7 0x2c3a215c12b0ce1) (w 0x4ac49744358256 0x117e0958b2a88bb 0x28ca230c12b0e39 0x4ac0ab447f8256)) (q (w 0x12660958b8282af 0x2c82255c12b12f5 0x4ac5d144b78256 0x15c60958ca089cf) (w 0xca22c4c12b193d 0x4ac0ed43298256 0x6095800083b7 0x3ea062c12b0189))) (q (q (w 0x94c33940fb8256 0x16b604a867e8257 0xd3405c8a2d0175 0x32c42638b2c8cc7) (w 0xbb44bf4671816a 0x130439d467f85d6 0x1a366598cb08d0f 0x108c3a046878d0e)) (q (w 0xba4173809d0c2e 0xb1433d46a985d6 0x48c066814d1236 0x1a7432c80631112) (w 0x29b4046809d012a 0x180c30085310b76 0xbac176822b09c2 0x170415082e08d5f)))) (q (q (q (w 0x1c8c3e087410272 0xa8414487488543 0x16f42ca85530afe 0x932150c09d14da) (w 0x1cbc3cc8adb0cba 0x1c2a126c39b089a 0x1cfa32ecc6f142a 0x231c33f824d18b2)) (q (w 0xa2432e858d108e 0xba439187490e96 0x1d04343874505d6 0x1ad609c8722849b) (w 0x1d2c3918ccb0e91 0x18dc10f89130e16 0x16f402080470b2a 0x1cf404e8a6d193a))) (q (q (w 0xb9c3a086b5049a 0x936343874505d6 0x1c8c3e882a10e79 0x1134507842a8543) (w 0x1cf451e873e8d6b 0x1ad411586af039e 0x1d1417582ed0542 0x93439d81e70d0e)) (q (w 0x2c5c38541cf8e46 0x9363438745039e 0xa2433f88c90cb9 0x13443a4874b0a8a) (w 0x4d434387450382 0x934391821f0c6e 0x4d40e7870a826b 0x73e264873a826b)))))) (q (q (q (q (q (w 0x93617582e919fd 0x327433d812d0e81 0x1fdc183873d06b6 0x242c20c804106da) (w 0x1d1417582e70676 0x28140ed412d8d0e 0x2fac08b41db889a 0x28f439e809d062a)) (q (w 0x132439d812d019a 0x1a1c3a282eb05ce 0x1d2a096c1350daa 0xa86096873f0d52) (w 0x2e9c354c42308f1 0xba412a874b0e82 0x1f4451483e505d6 0x1d14150873d0622))) (q (q (w 0x4b439f810d0d0e 0x4b609a86d5039e 0x13c43cd8c7709d5 0x182c5cc850d0912) (w 0xf342de88690afe 0x1d243a0828907da 0x113417582e70e46 0x4d639e86870e8a)) (q (w 0x1cec150c6b50fa1 0x4d423786d50992 0x1a1c3a2812d0d3a 0x332c1a482aa8d5f) (w 0x28c2ca85310362 0x12c432c85c70a8a 0x108c29983830816 0x1d243a0874b058e)))) (q (q (q (w 0x1a7417582e90e46 0x1134326873f025a 0x1c2c13386870e8a 0x197209ac1350d5e) (w 0x1cec26486d50072 0xf941f6873d0fa2 0x231c2ca860b0a1a 0xa2433f84f30c06)) (q (w 0x1c8c3a487410e96 0x1d14096869d026a 0x42433d40398d0e 0x4e40a1870b0d3a) (w 0x196432e873d14d2 0x1d1436a83ed08da 0x131c286850b11d6 0x16542bf860b097e))) (q (q (w 0x19fc2798603118e 0x296c39d41098512 0x4b626384c50daa 0x4d617582e918b1) (w 0x211c09a868b0e7d 0x131c36a865d0b1a 0x4e43a587410e46 0x1c8c1f2812d0d3a)) (q (w 0x245c1ad412d8e82 0xd261cd833b0fe6 0x127c34e8b770c6d 0x108c23c81390296) (w 0x1b5439d83490e7e 0x263433d84c7098a 0x1c8c17582e9025a 0x1d12096c74b0e82))))) (q (q (q (q (w 0x1d0c096849f897e 0x2340938b628a67 0x2d24138865d0d3a 0x131423686d50e76) (w 0x2e6425f8745098e 0x21a42ca857f0c16 0x1cf41f683cd0b7a 0x1d2c14481090a66)) (q (w 0xb9c39187490e82 0xe601c874305d6 0x2062084c90b0e7d 0x64a299c2eb05ce) (w 0x32c43a24545889a 0x196414a812c8d0f 0xce43a182550e92 0x1db439181db0d16))) (q (q (w 0x18dc24c806c825b 0x19441bd800906b2 0x113c1f1873b067e 0x20ac50380b10612) (w 0x1db43a080390de2 0x3b2036c12d0736 0x11842d3845d086e 0xe4378892d0162)) (q (w 0x1d2a036c06d0736 0x2b2433d8281131a 0x1c0c1f180e707ca 0xe6c03680af08c2) (w 0x1d0401c86f10e46 0x4b607581dc80db 0x23445cb82a50cf5 0xb1c5b486590bb2)))) (q (q (q (w 0x1734055812d0e16 0x14cc2de88690b2a 0x1d0439187490e96 0x1b439e80390de2) (w 0x14cc43a8a20825b 0x1d2a19fc7490613 0xc241f687230766 0x139439d43098a66)) (q (w 0x127c3a184c506b3 0xc2414080c50e86 0x1a74036873d0272 0x1bc43918741025a) (w 0x13241ac406d8072 0x1b436a8687025b 0x874102406d8e92 0x19cc11a817486b3))) (q (q (w 0x11340628adb1312 0x130426487450daa 0x117639d80390de2 0x1d0409a888f0a65) (w 0x1d24036873f0e96 0x11743e8849f8e7a 0x176c0c881a088bb 0xe4378864705fa)) (q (w 0x117a2edc45d00da 0x21c40e281c704b6 0x71212dc23502de 0x16e44c880c5038e) (w 0x96c1eb84ed077a 0x1bc20b7c16f046a 0x181a0e2c039184a 0x6340e285a707ae)))))))) (q (q (q (q (q (q (q (w 0x14142608cb10e76 0x1b401c86f102de 0x5be2ed874508ba 0x1d020e2caab0d01) (w 0x209c2c68847026a 0x82410c81c50e16 0x63406281ff0502 0x1cfc01c86f10e46)) (q (w 0x5bc658874b00da 0x1b52036c5db0e8a 0x1314263873b119e 0x1b624f806d0e86) (w 0x24b400a833507c1 0x1b407380e5047e 0x5be01c86f1015e 0x1cfc3a583e50d51))) (q (q (w 0x1d143a18a3d0fa2 0x18c36a8cb1098e 0x1cea0e3c2eb05d2 0x53c31b81c706f6) (w 0x5bc40f811f024e 0x47e01c86f1015e 0x63428a81190ef9 0x13243a187450daa)) (q (w 0x1bc403684c50982 0x2984378416f8072 0x19fc3a5425b8072 0x16dc2fe874900da) (w 0x53432c83ef079a 0xb9c0b7873b04b6 0x1d0408f873d05d6 0x5be0a78b6c823f)))) (q (q (q (w 0x1cec0e3c1c71125 0x2bc43886d50992 0xcfa12dc0390de2 0x1c8c0a1874b0862) (w 0x19ec0a1825b0e7a 0x96e3a08723023e 0x62c13b82970b51 0x2ac0318123023e)) (q (w 0xe437884c70daa 0x2e0219fc4c50e76 0x18c19f84ab043a 0x131c3a2873b0daa) (w 0xe437884bf098a 0x87412d8742843b 0x1cf42998748843b 0x1d2c140865c84b7))) (q (q (w 0x1d1436a8a59067f 0x71c39d84c10992 0x1bc4391825b015e 0x104408440af8072) (w 0x2ac0318889019a 0x131c3a2873b0daa 0x2bc3a184bf098a 0x18042ca85bb0b8a)) (q (w 0x87411284e10c06 0xba408f867b0286 0x1bc439182eb05da 0x2be3a0806d0072) (w 0x1d22084c2c517c5 0x1d2c211896f09e6 0x1b417582ed05d2 0x2b44411411f8e82))))) (q (q (q (q (w 0x114408f873f0676 0x1cec25f874500da 0x1d0c26386d5098a 0x1cec3d180390de2) (w 0x96a08fc743098a 0x170c02088631126 0xbac174824d0c32 0x1c8c057869d0272)) (q (w 0x11fa0a1c11f0e82 0x19ec06681c79476 0x154c41c8c010226 0xcec51e825b0b7a) (w 0x1a7409c81430e7e 0x47c3a08723015e 0xbec20b41438e16 0x11fc1ad821d8672))) (q (q (w 0x50e0a181ce849b 0x1b20e7ca3d0201 0x40437843a18742 0x132439d83a10072) (w 0x1cea096c143025a 0x1cf42a987d116fe 0x11e423d85c707ca 0xba41738423026a)) (q (w 0x1a7409c806d05d6 0x2343a08723015e 0x1cfa096c74b025a 0x132439d812d039e) (w 0x47c01c86f10286 0x9e2096c1e70d0e 0x16dc14085fd05de 0x1d2439e825b0612)))) (q (q (q (w 0x114c260873b14ca 0x1b417582ed092e 0x1c8c057869d0272 0x4b436a818d0e82) (w 0x4d601c86f1023e 0x2c4287828114b1 0x1f4453583e50912 0x2edc31b4143831a)) (q (w 0x29642ae808d043e 0x1c8c057869d0272 0x47c3a080390de2 0x2bc34e8139067e) (w 0x4b436a87410e46 0x1d2209ac1350e8a 0x96c09a873b0286 0x16542a985bb0c16))) (q (q (w 0x13843018601118e 0x1b417582ed044a 0x47c09686d50e82 0x452036c0390de2) (w 0x16542a982e50d7e 0x16f44cf825a826b 0x9e40468281026a 0x1a7409c806d10e2)) (q (w 0x6343a08723015e 0x4b436a80390de2 0xe7417e4039823e 0xcdc11d406d85ea) (w 0x37408940af860e 0x60c1ac411f809a 0x4d63f18bd6825b 0x5d20a1c3b902ad)))))) (q (q (q (q (q (w 0x131c6524183852e 0x11342d38069011a 0x6140d381ab016a 0x1a540ba81c50d02) (w 0x1a636482bf0f66 0x2d422785f909fd 0x1a40e28681035a 0xb5416b869502ea)) (q (w 0x39436480ff020e 0x143427b897c80d3 0x124424240ff8a1e 0xc5c4cd801105f6) (w 0x14409241079352 0x5d20d5c0ad030b 0x70464a891912a6 0x716111823a835b))) (q (q (w 0x4420e7c33b0ad1 0xac121422398da 0x170445482731692 0x90e01c85530afe) (w 0x2f5a12dc0df0445 0x1402173c4231332 0xba601c8421083e 0x132466684790e9d)) (q (w 0x48c09b42eb96a2 0xcc4175812713fe 0xe6c05a84b90b7e 0x6841f180070702) (w 0x10ec1f2842b1126 0x11344cd831714e2 0x214c5a48302800f 0x7dc0f882e50b1a)))) (q (q (q (w 0x28a412a42eb8082 0x4542bd88b085db 0x22c42bd88a885df 0x13aa175c09d05d6) (w 0x6b217dc22509e2 0x22a42e08041019a 0x9bc436811085fb 0xc26195898a860f)) (q (w 0x1c00883170341 0xc4439a83728657 0x1f8c510433f8542 0xe762f4848e86b3) (w 0xd8c1b28b8507a1 0x19c2f943a1813a 0x229c3dd88a880cf 0xef6134854c8773))) (q (q (w 0x11145eb824705d1 0xc643e585cd0a1a 0x219c2b9854f0a96 0xc8417443d78b82) (w 0x143c2228bd7048e 0x152c3e585cd0a1a 0x117608883070a9e 0x149a1f4c03907d1)) (q (w 0xe4294447b8072 0x12ae01c861e893f 0x172a178c03905e1 0xe443d44b98072) (w 0x140601c85a289ef 0x147a282c0390ab5 0xe4416451f8072 0xb7601c82dc8a4f))))) (q (q (q (q (w 0x17d2294c0390a69 0xe411045338072 0x14d601c8b6a8443 0x9a2adc03916f1) (w 0xe43fa40278072 0x15ce01c876a8ad3 0x150a0b0c03902c1 0xe44bb45438072)) (q (w 0x1f601c807c8af7 0x6621d2c0390749 0xe450c41998072 0x75601c81d48b47) (w 0x10a151c0390545 0xe40de40438072 0x10ce01c8432837b 0x1e2a01cc0390cc5))) (q (q (w 0x894137406980d2 0x2e407b84448b53 0x153c2a5853d0b9a 0xa1c0488b4f0252) (w 0x233c05a40f78272 0x14f60798bc48253 0x1cca2dbc10d1671 0x16e6356864505ee)) (q (w 0x170224ac4950979 0x235a25ec09d1666 0x32e435845bb8862 0x130c35645bf9992) (w 0x172e11682728b87 0x13da2edc39b082d 0x9bc474822d0a3e 0x17a647b80b4845b)))) (q (q (q (w 0x70c0b488b30929 0xcdc17983db0fee 0x143426c826e82d3 0x73451841c38512) (w 0x14c0cf4337832e 0xa9c01882a8833f 0xf6e36c82e28553 0x147224ac02d0785)) (q (w 0x11122f9c2cb18d2 0x21a441f83cf15ce 0xe922fac58d0b26 0x2e422283230842) (w 0x15f429f883f0176 0x1b6c13783070056 0xe2015c0910266 0x20fc088844501ba))) (q (q (w 0x244099853f0a5e 0x108426c896c8073 0x147c178823101ba 0x21c29b85390ade) (w 0x2e419380750762 0x1d612381330176 0x1084190822d00f9 0x175c088844501ba)) (q (w 0x1d429d85410a96 0x15f4475850f048e 0x24401580390c26 0x51a015c3fb0266) (w 0x1f9c30440398166 0x87c01c814906be 0x32b439240398072 0x2e9c0a481270072))))))) (q (q (q (w 0x2cc5d340398166 0x22bc531873080eb 0x1d405a84c70292 0x49c54940398072) (w 0x49c4834075826e 0x2d42648639026e 0x1d601c835100ea 0x4dc0938a93115d)) (q (w 0x1822043c13714c6 0x1d40a58087120e 0xe40938351026e 0xe42ec835080eb) (w 0x1134369408780ea 0x4ce51f80748167 0x1324116cce70169 0x1d4093813317ee))) (w 0x4ce043803906a2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1058472920119418994),(1,995415378846400626),(2,12215115830),(3,1058472920454709362),(5,129205167054999),(6,1277980),(12,29079742750146929419105613692732178458),(15,13893034017),(16,7859263322892843270280),(18,127008022847647),(19,309515236545769524621889232925),(20,4649849668905177246855952763819621033412083729),(21,164713282907300581937537245383196120678425),(27,14564114486),(28,6509830169),(33,64470093344386203849759068954793607185),(36,927828394320977935),(44,13023964301730452537376),(45,113811266068625),(51,284745856257174233466464870422),(52,842273747042017394),(54,8671010166018542215282),(55,792729752423309457),(56,170158797597620390137328398109107162447898),(57,71031107201812666079772703),(58,9664471073),(61,846853145309220565352855535686),(62,4206118886174890352650),(63,247616118444883924500303011850),(65,127005874454574),(66,37782916774043986778521632),(67,10671104033),(71,1040432126954569774),(76,4766908530817115286564888622915607),(87,8671010162719537586375),(89,8671010161618616500338),(90,1425454),(91,981870484969185307),(94,10589363421503380185110),(95,119852807954519),(98,1040432681274695794),(99,777500097263769103972054827067),(106,981870488727281691),(112,1753174),(113,37783211921946417352228890),(122,529884280459922632698105167897),(123,240186966387719739778397323289),(124,777492843671939859775008243771),(125,1058472920723693682),(126,36574286156377732552253472),(127,62476170258210127769589112657001414690),(128,117661637238967),(129,12214255649),(130,7708093146764150929878369727389722),(131,8523368657784650957003),(132,11584848044704326213661),(133,12618090910408166268950),(139,26297162157915291007500302),(140,69823362131476081516896302),(141,6369444191570174390306302847287351),(142,103916265455784),(143,10551947481160811274251),(148,14430101550),(149,124257230561394),(150,127005338443918),(151,1072109273214080734491128037431),(152,13892706350),(153,15502942241),(154,10588994101595125514272),(155,10604380193),(157,10470228001),(158,986406528108871734),(159,10470162465),(160,117651435413527),(161,562081301574764766021884788850),(162,83572547919905),(163,10201727009),(171,6936818041063652671602),(172,37783396411920546150146077),(175,83567246057496),(176,1751932692922097691),(179,14905419600110310195234),(180,8670938102376586231982),(182,968376186748395635),(183,788217356501598353),(184,981902930159788147),(185,128658364096576),(186,12081004712),(188,11437526291494759424041),(190,767611684168065468537604784168),(191,100617059385513),(193,833266547921584281),(194,87421510402193),(196,113260301795358),(201,127008761307311),(204,29233222134314316329594321042099601097795785900042),(206,240188176272918688670088126495),(207,11745411217),(208,1058472919313989746),(212,14362312793),(213,118208171557009),(214,1058448728514576526),(215,1040432130579177617),(217,128658297241686),(218,8633913962000344662043),(219,10994736874783114616842),(220,10994736881380184383498),(222,14315123814493904920648),(225,7626953570371634206016490975977494),(226,118211728736409),(227,8523382164185217736858),(231,8670956121173276180594),(232,6369444173129812637842476311650351),(234,1747451637511389201),(237,1058472920723677298),(238,842273745968218226),(239,12483526717),(241,126457662865432),(242,1058448728380383377),(244,1032479775902164654429017956383),(246,3288653839),(256,792729752825061391),(257,26599578120805276585287706),(266,247603725700719154157431570448),(267,127005338476689),(269,13872915380278011953208),(270,581898317464849825275187888282),(272,4021867635813772754988),(273,18136064199188913963876374),(278,87971199066158),(279,7600878292668978028559),(282,100617462112370),(283,102816485367922),(284,102816619585650),(285,14228750536),(286,842273197286178931),(287,837770147146154099),(289,8782565635006407006921444039057430),(290,2312442301262406305528384630046738),(292,37783211944481459865616416),(293,927820696128839695),(294,71032472544650931802972314),(295,6862873374452841963543),(298,119311441690777),(299,124258908258418),(300,106393220434204796455190560),(301,27505276271257128777539606),(302,7969808679346279465096),(303,106690950599804599530684447),(308,126035128862779262621941786),(314,102266997989527),(316,1040432681274720431),(328,1040432130981044275),(333,8670960626971792859293),(336,1058472920455176306),(337,117578587760863920963969046),(338,106390084357094681826557981),(340,1414163272303001611),(342,15436210240),(358,940939013525403961419945697309),(361,65894058065260926329946143),(366,156547503123621811077211596800599508926496),(367,299610809352780439751368302624),(371,37783211994024354503131168),(372,2515308503280075556285756197109812),(373,4685749151916334920945208932958239),(374,8670947113974021800089),(375,160949132097927575430135726094),(376,1805998431794724936),(379,19647258389713345988214801),(380,1062978719843835950),(381,124252666609715),(382,708172733763010338040922243103),(384,62477407509958680832727770880264437814),(385,127007485706326),(387,16926990841650492131721238),(388,1040449724912812182),(404,1058466323519627468),(405,129208120172658),(406,37783211994004011390222378),(407,7969898772231695442056),(409,12175328513094859710474),(410,119861331779699),(411,282280554205729115229970063378),(414,15791448857819310727199),(415,1058472920656568527),(416,9664659489),(420,8670956121173276205170),(426,11806704430571753766944),(428,10588976087196683132960),(429,121510733349021),(437,32947139636544433706827810),(439,127008023109791),(442,1058466323385409711),(449,4464548965583463874585),(450,37783211944482009621430304),(453,126456051449903),(455,32947139636544433371283490),(456,3579439765654531617179110517549393493321203744),(457,128655074705455),(459,118211795902578),(460,120410819158130),(461,120410953375858),(462,1837526379173314600),(463,8486484144393913065499),(464,3247018813574862864415),(467,57491484122092335728539755907505143818),(471,94905288935630121780789279),(473,849264650346164774728439889952),(474,10604183585),(475,124259109585010),(476,299607786041985620508739362830),(477,127558852731055),(478,86745039725303814443991066),(479,977391082450165909),(480,15705161852),(481,262473513392659557448776220682),(482,15939040835254534996024),(485,113810125045910),(489,15237528551280588808230),(490,977399330801049742),(491,1349350269887736214376939605601358411091664922),(493,284745856294081232413839851546),(500,14942407690241203429452),(511,968391028141899890),(513,15503999127),(514,14020088512500852293692),(515,8523382168583801094294),(525,542278793642921171429886263318),(533,1058472920589369458),(537,517249969361716922252418954640481151582236),(538,842273747646120104),(540,53497365842395795596451862),(541,127008761372847),(542,36573843362462369485094944),(544,12618090910408166268998),(545,1819510327638032423),(548,194620672491619),(549,13893181582),(550,129208120270962),(551,15705358563),(552,15436898419),(553,15705333875),(558,1349350269887736214376938461898709597021224982),(559,8523238036351483216022),(560,986406526230118514),(561,2454458790730544387276827103854623),(567,118210050777247),(568,13651113095330674655303),(571,113812742463647),(572,29319845736440270149992480),(573,222653386473482),(575,986399382491603098),(577,1040455769877454919),(579,1040455772025577647),(583,1621353597059530792),(586,262473513392659557448776220687),(588,12081045649),(590,517276387849205828537089389757512491941905),(591,224852409729034),(592,102816619552927),(593,62567150450249943745183770),(594,4422075361466498960470792552775712),(595,1040449725315539103),(597,1012721393541430119660534218762),(603,8080516178031825715357),(604,1824012830304206920),(606,26297162157928485549760538),(613,1819512530419695662),(615,117657945710681),(619,8634062633025789968498),(623,916113412467674390415538610231),(625,134705409843314),(626,15772377295),(627,98967926169768),(628,126457662898204),(629,134155586650226),(630,134154512908402),(631,427413762655321143917864083924467887513646),(635,1747451636638908488),(639,15705161775),(640,1837523629186318408),(641,12282290222),(642,1769969634775760968),(643,15436537935),(648,837770147750158451),(649,309521583664748077784295014425),(650,129204361732262),(656,13892903054),(657,14315123789751604543522),(658,2312442300355490579888528234397714),(659,1824007879146070043),(660,1842004685469507611),(661,15089887040847405711394),(662,3449143),(663,3514655),(664,3547451),(665,299613227610234533879222730786),(666,14942425704640249831496),(670,981886975428763675),(672,3547417),(673,4237311745521495003114192187113910479922520098),(674,1058472919918043250),(675,10884029392041627942946),(676,3547421),(677,3383583),(680,12214599737),(681,3547423),(682,32040223946947669726396426),(683,129207314784426),(684,9664692303),(685,15053106169082507141192),(686,1040432681274704047),(687,963220717485135060304172531784),(688,708154901664426648692720926751),(690,711652310518538270),(692,14942074387581001416719),(693,3383599),(694,103367400765086945107173401),(696,6899906540717217235110),(697,14351814606019314769930),(698,127005942538393),(699,510079051633395754579089604622),(701,940872213068874027727917318216),(703,3547447),(704,3383611),(705,3416379),(708,12081045679),(709,10201276503),(714,3547457),(715,3187043),(716,1017933926604423282),(717,1765469334891249710),(718,1058466322848276639),(719,3187015),(720,14430101663),(721,15052993577442018517068),(722,113257550340174),(723,842273746773524594),(724,1396214294534086678),(725,3187019),(726,11437526309087280939033),(727,3187027),(730,1058473471284658290),(731,981886983817388059),(732,579403696268572454282546380826),(733,309520072249075010235386822685),(735,55011954377971918168129566),(736,10551929453568162258970),(737,128653464035358),(738,3514715),(740,1044962122311065775),(741,11437499269896189689875),(745,12282306713),(746,127008761258150),(748,10671562897),(749,990912328974418034),(752,1017933376915914866),(753,127008761307319),(754,981870487116668955),(756,1053944578527313966),(757,1967609152768158539089066319929359),(758,15705161848),(759,127008761258167),(760,1040433780786192499),(761,114859537981668596111482906),(762,794823699591872109683300106262),(763,14698537165),(765,2535600816705977789725482202652727),(766,3416435),(767,3449203),(770,309521584070535900715876286496),(771,1098993770350174322),(772,15436726336),(775,11806479223652350337056),(776,103370795438887662946811991),(779,27808651550416138681237526),(780,27506087995559712257204238),(782,1035913683047817277),(787,777500097263769101223275757627),(788,15705161792),(789,309521584070553912365539541018),(791,14564376781),(797,8117553798412569755763),(798,106393515834328600525152288),(800,9003029041347177382002),(806,8338914727845095194738),(809,62266394847470969388761120),(820,837770146072354931),(823,62476170260686007257792003055032827938),(824,95668115750942),(825,124257230536818),(826,126456051654710),(834,129208187412594),(838,15503843435),(842,102816686727282),(858,1058472920589394034),(871,8670987648019868508330),(873,1017928976990388338),(875,11437733493362508881970),(878,117269494144196338226946082),(879,824246703410585742),(880,8375664079363223412878),(881,8670956121171934175346),(882,37781330205425513064038426),(883,8670816494190054449266),(884,118761685901495),(885,8670987648019868377263),(890,15385102504420222361626),(897,986407080079573106),(903,963872582959571002),(915,1058472919582457970),(919,1099007517198532722),(922,119861197004915),(931,71032472508611137922777203),(941,124257364795506),(944,8043744286519219970071),(945,8670987648569691291822),(946,1666451723256750181),(947,15503843343),(950,990912328974811250),(951,262474119626695491017844785186),(952,117656066662489),(965,842273747041992818),(973,1058473471284396146),(977,1695895),(979,102816619053134),(982,37781108803955435071840270),(988,127008090284185),(989,2629919),(990,19647258430245742634549270),(991,126454038577241),(992,11437373169657520209951),(993,10552501410720838311962),(994,10551947470165694996502),(995,109413957820530),(996,19647110820264355939172366),(997,3449209),(998,113811735838895),(999,309512515282083774287235506198),(1000,14497276111),(1001,14430101593),(1002,837722313356206107),(1003,94904919883651758474739738),(1004,14497276047),(1005,127008023134415),(1007,284755528881373903497283764246),(1008,36574286124867380446691360),(1010,3088695),(1012,549957784193497929607120731413282958934050),(1013,123617277192009961460531234),(1014,36574286084320138245832736),(1015,986354846498824281),(1016,127008761372879),(1017,1058466873409683663),(1019,127008023109834),(1020,309519467786282299260091490318),(1021,129206509478030),(1022,916177787583101432530488442964),(1023,15975290227836303171598),(1025,117661637206080),(1026,1058448728514674830),(1027,8597025012095827361942),(1028,1040451924875460722),(1029,86441553801713007995387935),(1030,4665493998454194643506903682244640),(1031,113812742332561),(1032,12618505239924549271567),(1033,3732416480631746550397719739105311),(1034,10551947470165694996494),(1035,129202213765184),(1037,127558852591791),(1038,512550096525354522710328467478),(1039,968374535870169230),(1040,11437526296992653131814),(1042,3247018813573319352342),(1043,11806479192865622130736),(1044,1040449725315334227),(1045,120410952818802),(1047,2629947),(1048,309514328670813196232205615135),(1049,19647258394216945615552526),(1050,309521584070576447957808676896),(1051,932341340871843994),(1054,93698614028647538784256022),(1055,3514721),(1056,2892097),(1057,309520072249192106574746091552),(1058,309521584070549411513952895005),(1059,3383643),(1061,309521584070535900715809177632),(1062,299610809168213914324107051039),(1063,3911169165216524156938),(1064,716150962276384814),(1065,3383607),(1066,36574286156372784414244886),(1067,36574286084320138514333728),(1068,2629943),(1069,19647073926779507122053142),(1070,126458468614234),(1071,2810167),(1072,16926990787607296603275286),(1073,3449175),(1074,284755831075917288663650066470),(1075,26599578080272879938953242),(1076,3383639),(1077,122105197422654854925770786),(1079,963870386419859479),(1081,117659958714422),(1083,3416445),(1087,851283145722814619),(1089,29319845722916825407553568),(1090,986391133402873998),(1091,1288072926284996634),(1092,932341340804694166),(1093,128656685604951),(1094,3416411),(1096,127005338452127),(1097,127008023109774),(1098,127006881996969),(1099,14630715485),(1100,1044962120432017583),(1102,126457662914590),(1103,8486484121853924925523),(1104,8523229028602338467990),(1105,128656686170142),(1106,85766269542459),(1107,11806461178467179749408),(1108,10551929453568162258958),(1110,13824950319),(1111,13825851456),(1112,19647110820264355939139598),(1115,128656686366774),(1116,15704260655),(1117,15704899680),(1118,14631010397),(1119,1040450274668888200),(1120,15503843470),(1122,544759813427198308464242081834),(1123,3383667),(1125,14430101646),(1126,13893157039),(1127,14430101679),(1128,986375740105891990),(1129,13873000950870357991480),(1130,12416630957),(1131,37783211921949166198521888),(1132,37783211921949165929889821),(1133,3039543),(1134,102816753819802),(1136,4685689757393953241241532473016346),(1142,86869271273502),(1143,128649974456375),(1144,13651153631026661179442),(1145,13892837530),(1146,4464580488031405129753),(1147,1053944579131490446),(1148,113811198918815),(1149,83567246254135),(1150,19647258443765338347929626),(1151,11437526317883373985814),(1152,113261911916591),(1153,1666447868389384290),(1154,3394610780561505247258),(1155,113810192195737),(1157,129207314800782),(1158,96718529974000387191210001),(1160,96216797241383),(1162,819742001720664094),(1165,11585073225236054728730),(1167,927808051544481870),(1168,1058466323049865370),(1169,1396207697464320022),(1170,11806600820294681067575),(1171,972895730905194646),(1176,113813010899103),(1177,118211594494102),(1178,309514329630174497402702397472),(1181,13872496542762007986201),(1184,1445724207648178236),(1186,765697708895248445),(1187,65288746582760457151651976),(1189,1012672734756945604285275889698),(1190,3579078226246335963158),(1192,96722736381093845670412320),(1193,102816485294234),(1195,309504657042854804172140847118),(1196,16926990841650492131688462),(1199,113261912653878),(1200,27808651491856696322809878),(1201,86446239720617418101612566),(1203,1040449725517127830),(1204,12765709902292852490266),(1205,128653061865505),(1209,2398346971400487747601),(1210,788217356233130129),(1214,31738066224962816346259490),(1216,14020088509750865256508),(1217,124829228345221518832894039),(1218,26599578134303431016497166),(1220,127008761110697),(1222,4612122915974116999197),(1223,10604478497),(1224,16443408573),(1226,15571149026),(1227,4612122915974116933661),(1229,127008090284182),(1231,118209782366383),(1232,1053966571511668783),(1233,1589839395187032124),(1234,15975443353523779272733),(1235,12215058489),(1238,100616052662414),(1239,32947139645564276338475018),(1244,130869429999517199419834399),(1246,128657491869786),(1247,15503999081),(1248,106393072887286448926679072),(1249,119854821285981),(1250,120407261962397),(1251,1711502556964552764),(1252,12765561280205473407007),(1253,120410079993883),(1254,100616052662417),(1255,118208238706833),(1256,927841588460920886),(1257,1425487),(1259,118207567044691),(1260,3039579),(1261,113810125070489),(1262,15705161824),(1267,1540347084392824919),(1268,11812593815),(1269,972895731106177177),(1271,450657930411919904025178538010),(1272,15705358460),(1274,127008761372873),(1276,824258249557745814),(1278,113811266068646),(1280,15705358432),(1282,129207784661197),(1283,127008023134391),(1285,127008090284191),(1287,129207784562893),(1288,127008090284215),(1290,11806479192865622130720),(1291,11806479192865622065184),(1296,12987052816778924843040),(1297,53199119357155448965939336),(1300,129206509478086),(1301,1044962122311327951),(1303,1040451924875927757),(1306,126035128903319903525101618),(1308,846849518089030855946956030024),(1309,127007486197961),(1310,1058472920723677391),(1311,15503843473),(1312,13893156879),(1313,8634116677871190270156),(1314,15503581329),(1315,14430101649),(1318,571996609764109550677930729494),(1324,1040432681274695830),(1325,118211392954527),(1326,118209245347999),(1327,1445719259778662482),(1328,113811735707807),(1329,15503843487),(1330,1040455773166624934),(1331,129204025663563),(1332,11437499272096421175334),(1333,1044962121573064870),(1336,15503999119),(1338,96718677547955175890878481),(1340,127005942538399),(1341,725166961449500688),(1342,127008761061542),(1345,12617969311018801094687),(1347,129207784399021),(1348,26296202859679909463449614),(1349,927828388952268815),(1353,96218006151321),(1354,11812593834),(1355,837748702038319162),(1356,927843787484176442),(1357,12550791341),(1358,14362542169),(1361,1040445325658235025),(1364,102816753819818),(1365,8375664084311025746090),(1366,14430126223),(1367,113262181089338),(1369,15503999151),(1371,981868288160776281),(1372,1053962723422486682),(1373,118209245339802),(1374,309521584070576447408052830240),(1377,96768432914478),(1378,79172891058255),(1379,981886981669904411),(1382,91819959640206),(1385,96768164479022),(1389,129207784300717),(1390,981871586695684126),(1391,113260301107217),(1392,1058472916629209118),(1394,2398328957001978265617),(1396,79173159493711),(1397,113259362353249),(1401,927827290380312637),(1402,13893181599),(1403,101167352111263),(1404,13892968599),(1406,8043600154838469697559),(1407,96768768655511),(1409,113260302041118),(1414,124806650757288),(1420,13892968618),(1423,96218677125262),(1428,127558852731046),(1431,11437499272096421175318),(1434,927840490828922958),(1435,15705358383),(1437,3039519),(1438,96768767647783),(1439,8486340029207381065789),(1440,27808651527870649867649046),(1442,98967590600800),(1444,11437373169657520111647),(1446,113811198918822),(1449,777516413555760094553181634604),(1450,927828391099752463),(1453,34760011924706101771714630),(1454,113811266068649),(1455,10551749296938616569873),(1459,15436726319),(1465,3772812941808055165758188019777558),(1470,128653061644312),(1475,86742825904327641916506138),(1476,37782289463144991374442527),(1477,206716307021912),(1478,215421213946507966182341214239),(1479,240186664156269352916145717279),(1484,113643491624268673533354039),(1485,927841584031473721),(1486,111829881506892948957519927),(1487,1053962166686457949),(1490,119311374639304),(1491,10604445729),(1493,927825092632322126),(1494,837753100084912186),(1496,83571206004825),(1497,85769960824925),(1498,927827291655610446),(1500,15200680130468276559932),(1505,126454440779806),(1507,309521584070576445756839034909),(1508,126454038126616),(1512,15436726368),(1513,15436726396),(1515,12987070831177367224352),(1516,128658297012282),(1517,128658296766492),(1518,128658297274458),(1519,8486484127351483146333),(1523,15705358542),(1526,117660227149882),(1527,309512515282083774287235506190),(1528,103371201321300479883870230),(1529,102264782405665),(1530,100615582834774),(1531,113260301500449),(1532,1035914782559707169),(1534,128658296782878),(1535,15705358400),(1538,15436054575),(1539,126456319918127),(1541,62565268868843076396990479),(1544,15435563055),(1546,126457663143994),(1547,8486150848332190588975),(1548,1062975969319846056),(1550,15704457319),(1551,15436021807),(1552,11806735945873540644896),(1554,1053956124741918895),(1556,11585253399457786454071),(1557,127008023134231),(1558,87421711753262),(1559,1012665177679242374300435759121),(1560,517286689366230118061172669833153459150879),(1561,711647914283884559),(1562,37783396411922745173434393),(1564,87971601784878),(1565,119857371365409),(1566,128656686399546),(1567,113259361976353),(1568,1053921484755968033),(1569,128653464518689),(1571,571996609764109550677863374870),(1572,1040450275608232111),(1574,10671570977),(1577,10588822942266880737311),(1578,36574286124867380379582496),(1581,119857371389982),(1582,101167352111254),(1586,11879653422),(1587,819738700904136727),(1588,1414190210337841178),(1589,12765664863547799822362),(1591,96722736381154319414001696),(1592,113261912113209),(1597,859166961513258265664530341919),(1598,120410416210079),(1599,102266795671609),(1601,32947139713105627036581922),(1602,284752808613717738307371589654),(1603,284752808613717738307371589657),(1604,309519768837001462063827255318),(1611,87421241901089),(1612,65289853400914029070958728),(1613,842273747780182166),(1614,26297162157928485549760526),(1621,12618009843414642122777),(1622,113811198836895),(1623,2535585955985303143781221217329166),(1624,1425515),(1625,15503843503),(1626,259998238514953939953316651042),(1630,14430101519),(1631,299616551934913580619228512281),(1633,1693453525650997364),(1634,837753097937174585),(1635,8043708259925788049435),(1636,100066161795102),(1637,96718677800160054364004384),(1638,981897974974750798),(1640,15436726392),(1641,100615985537169),(1643,1058455326389821582),(1645,8486322015906839584791),(1646,129207314800815),(1652,96217871818785),(1656,11843372698607375024160),(1659,13825269824),(1661,1589803657770450986),(1664,1053956124741918766),(1665,15703998511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c638481390d31 0x91e35981390e71 0x12242798a2b0781 0x214c305850f0a1a) (w 0x11a426e432788a6 0xe96048830686a3 0x33345e984c517bd 0xe9614683a48763)) (q (w 0xaba234c8a114b1 0xe9226cc8211222 0x20bc45343a58456 0x15cc0de451f9236) (w 0x1e84297811f06f2 0xaba08fc4230d9a 0x15f42c38821167a 0x2eb465f8654837b))) (q (q (w 0x15cc08a45378e3e 0x14bc1bb84f706ca 0x184c33782e48a73 0x13da29cc5390b26) (w 0x37c384453b8b3e 0x6c12e453f8e52 0x32cc05a456f814e 0x17e639a832a8b3f)) (q (w 0x13721ecc3d90341 0x8ea0bcc1790ede 0x276447846138616 0x132461f461f881a) (w 0x49c54980b50c6f 0xf8a323c05f00a2 0x1e1a19ac3e1066a 0x52e39886430296)))) (q (q (q (w 0x2b409386470245 0x325c02881468c8f 0x2fda323c0ad0c8e 0x14c02a80b50992) (w 0x49c12a803d00d6 0x2e9c09b801b131e 0xc3419740558c8e 0xf401d823b02ea)) (q (w 0xec3ec806a8077 0x15bc06180c90116 0x4dc053801b00aa 0x191c0938ba7131e) (w 0xf65fc87868077 0x8c43894055898e 0x81c0d384e680d7 0x91c3c7408b840a))) (q (q (w 0x69e10f80b48187 0xf8a118c14f139d 0x3102123c3e107aa 0x1ccc621896b0bb2) (w 0xcbe24e82aa861b 0x10fc1b982ff1909 0xf4418c807e87ab 0xc641e843e39506)) (q (w 0xc66217855b0b46 0x9ba24ec5a909d9 0x8ac13944e78afe 0x86610c80b484e7) (w 0x137a0ddc1bb0169 0x1dfa2b7c80b1676 0x1cc34d410b8216 0x108c3f040738e56))))) (q (q (q (q (w 0xec461a8bd28b53 0x19461b18c868c8f 0x305202cc05917ad 0x11d447a46478c8e) (w 0xc8c174447588d6 0x2f5c5c5893b04a2 0x182c05c80bb088a 0x16f443485410b9a)) (q (w 0x2d205cc0951956 0xd5405a40bb85fa 0x6b60d680b484a3 0x50e0a182d702ad) (w 0x13cc16e84710881 0x231c43484230712 0xf3a16bcbd70b9a 0x1f2c29688630386))) (q (q (w 0xba65b987108387 0xb4e05a82d3115d 0xc8e03d85af09ed 0x1dca174c2e90e25) (w 0xb6c27743558faa 0x2fb4412870c8883 0x1eec6374471813a 0xba65f682e889df)) (q (w 0x2fc443181c30215 0x13bc17e410b90c6 0x143c3f28a6885fb 0x27413944ef8912) (w 0x92416386ba84e7 0x19661f684f305ae 0x1c0232ecc1d0f51 0x336c04e8663897e)))) (q (q (q (w 0x22c52c466f97fa 0x2fb417387208cf7 0x202a33fc7130e22 0x1a06211835986b2) (w 0xf8a343c28907ad 0x1ef41d9842f01b6 0xf8e14482c705be 0x1c7c35889570c91)) (q (w 0x1d4c35e83e28d17 0x22dc61e809d104a 0x62444586290bda 0x1aa64d18a208d3b) (w 0x26604e80990de5 0x5f21f1c3ed07c5 0xcf430445478a8e 0x1ab662988a8867b))) (q (q (w 0x11a60c684690cf5 0x113400382750ce5 0x19ce2268ab284eb 0x1c143db82c71235) (w 0x234470467b8e6e 0x16de2db89630d5f 0x1afe3898a45152d 0x8fa364c8971209)) (q (w 0xa441d746d18152 0x1f142a685830f9e 0x3fc4cf87708523 0xb9415782c3044a) (w 0x7fc14081b105c2 0x15641bc821f0aba 0x1634148878f0d9a 0x153c2a585830f96)))))) (q (q (q (q (q (w 0x23c23287c50a9a 0x1afc06f86c9031a 0x8fa2acc4c9016a 0x2d40c68559011a) (w 0x2e7c48245598992 0xfd429c46bf93ba 0xb3c16880dd07f2 0x108c46b89050fc2)) (q (w 0x1bb463f872109e6 0x1c5435c87090e3e 0x151a29cc4650e26 0x15f41728a69032a) (w 0xb0c160811f0b26 0x8ac144851f060e 0x108c36687a10e0e 0x47e06f84c9120a))) (q (q (w 0x1be42a3c2c70a3d 0x47e06f811f0f1e 0x1ce436ac4231209 0x1b2408f86d98e56) (w 0x11942ac853901be 0x157410b8182823f 0x45a0c1c21f035e 0x31ec208836906ce)) (q (w 0x37c0c18103013a 0x2e9c03583b50712 0x47c01d80e1026e 0x45e26480b5021a) (w 0x37c16386af0521 0x19cc61e83c1023f 0x38210bc0b50106 0x1bb4195829188e2)))) (q (q (q (w 0x45c10b84c10e36 0x1c1a1b3c35f0992 0x1b4a1b4c6f90daa 0x1dc40bb800707b2) (w 0x1e3c226845d10c2 0x1c07043d98f42 0xf62003c08d013a 0xa2406f80070f9e)) (q (w 0x13041af86be87b3 0x10441ec86d88823 0xd9c06f86c906d2 0xd7c2648117042e) (w 0x2e9400d80ca842f 0x5d400080890256 0x2b6c03686850926 0x49c5d38c43089a))) (q (q (w 0x85c09b898f0076 0x2d4260810d022e 0xa54302406d8992 0x2263bf865f156e) (w 0x21dc21980f30b6d 0x163c1fe83f70a96 0xa5450a88570b1a 0xb1c288865f0112)) (q (w 0x1c443ba878109e6 0x156c21940cb8efe 0xea443b853d0a52 0x235c2c7851f064a) (w 0x332c16380fd10ae 0x1bdc144878109e6 0x1c443ba86c10196 0x43461d40f38efe))))) (q (q (q (q (w 0x45c0798672822f 0x2d40368729137a 0x1d7a036c35f0992 0x1c343ae86f31996) (w 0x1b445d540f38e4a 0xcc44318610822f 0xe2440a86190a9e 0x8ac14489ee842f)) (q (w 0x85a1b3c87307da 0x4341b383699816 0x1bca1b3c38901be 0xb4c163811f0a3e) (w 0x1c34663875d0ebe 0xe3a1fbc10d0e4a 0x33141498255068a 0x9240ec87e1059e))) (q (q (w 0xf9438982e70846 0x125c38f86b90fa2 0x2fb421182dc83b3 0x76407086b90e26) (w 0x1c7c2798465092e 0x108c24d8b5a83b3 0x2fb433f82ff01c2 0x6342438a650e26)) (q (w 0x764229871b1962 0x1c2438f872109e6 0x2d20ecc06d07ee 0x1edc1a2cb89023e) (w 0x2c44b344118e6e 0x37c1f6836888bb 0xd143c743698712 0xcfc07083690e56)))) (q (q (q (w 0x1ccc1a287b0867f 0x814020821686d3 0x299426981a901c2 0x23c0c6811f0b92) (w 0x114c1b484c31962 0xfdc0ec8411067e 0x16a4389411f80da 0x76638f87d107ca)) (q (w 0x764070809d05d1 0x1bb463f872109e6 0x47c03683f70e3e 0x202c020830283b3) (w 0x19ec2c3852f102a 0x19b2102c0df0e0a 0xbb432b421785da 0xdc1d282170a8e))) (q (q (w 0x1ce2174c7d10622 0x3841b386ef0ade 0xa2419388208607 0x1043ff8614864f) (w 0x1ce427988930a12 0x28ac0bb8489064e 0xdc229822b14ca 0xc0c3e882e907ca)) (q (w 0x47c0ec80df040a 0x219a08fc06d07ee 0x1ebc380878907da 0x1c941a2875e83b3) (w 0x9a46668750840b 0x1f3c2c780070eb2 0x8143798c7101e6 0x1c34663875f058e))))))) (q (q (q (q (q (q (w 0x47c036810d0e4a 0x81622685e2800f 0xba638d8c251961 0xc9e08f8007040a) (w 0xcfe3898bed17ad 0xc9c6128cb106d1 0xc9e08f8007040a 0x12241b6835709a9)) (q (w 0xb9428782550412 0xac2ca87cb0caa 0x2f5c4c685d70ba2 0x1c4c35c871507ca) (w 0x1c7c39086ed18fe 0xc4446643458e12 0x66c2924367800e 0xb4417287c11732))) (q (q (w 0x13f42ca857f0f96 0x175c2e882df01b2 0xcfc21183d718aa 0x1c54070871317da) (w 0x31fc1b4c71f0d72 0x47c38487210dda 0xf6438343a5864e 0x1a1c38343d78f6e)) (q (w 0xf663d081a90f1e 0xf645f789690aa1 0x153444689c9112e 0xdb40208331102a) (w 0x1eda1fbc0df06e6 0xef440543d987b2 0xef606f8705112e 0x108c5eb82690b9d)))) (q (q (q (w 0x9a606f88730df2 0xa24208c09d0f9d 0xf6416383bd04d2 0x37c1fb82ff03b2) (w 0x1cdc340872a83b3 0x764134c6ef0e72 0xe9419380e103b3 0x47c00383670a8a)) (q (w 0x18641c08aac86cf 0x1fdc1b983310082 0x1f4418883450622 0xf5a1a2c327000e) (w 0xe940ec82691712 0xd9c05a834501c2 0x1e1938007023e 0xc443b982ed0111))) (q (q (w 0xa042ba411f8fa2 0x1dcc04482c70c0a 0x1dfc08f80e1017e 0x1dea08fc711058e) (w 0x1e04065811f1962 0x32c1028c248197 0x8143bd8cb10e9e 0x1ca4036874f0196)) (q (w 0x5dc27740cb800e 0x1f445328a2b07ca 0x18143e98760823f 0x1d3c3c082c71912) (w 0x1bdc144871100da 0x1c394877f0196 0xd5c0fe84d483b3 0x29ac52187f706e6))))) (q (q (q (q (w 0x143c3bd84891962 0x1f4418883e50d6a 0x1d841f1877283fb 0x16443e581fd01c2) (w 0xa240ec87811996 0x1ca43bf80cb0dee 0x1b043ba874f0e22 0x2fda003c06d000e)) (q (w 0x28fc09b40cb821a 0x1b4065810d03b3 0x87c02d4007800e 0x32c20fec8bb00db) (w 0x1f445f6420580da 0x1f44070426987ca 0x2ba176c3e507da 0xe2425140af8746))) (q (q (w 0xd1628880b4864f 0x168a1abc4690169 0x64c05a43678a56 0x4ce099872a874b) (w 0x67a11fc18d047d 0x67c54c43bd831a 0x1c4c26480b5031a 0xd9441943d78e1a)) (q (w 0x4c44c43f7858e 0x63411f8aff09a6 0xe0442784da847f 0x101420e8469882e) (w 0x36c06b88c710ee 0xbdc2c6858f019a 0x16943af82c714ea 0x132435e875d0c72)))) (q (q (q (w 0x125c232823f016a 0x8fe1de83d7000e 0x33406d80d708d1 0x231c2a584970226) (w 0x1ff217bc2e30b1a 0x16cc18c83bd8892 0xaac08785290bbe 0x107421682f703ea)) (q (w 0x21a446388770a36 0xb8c2c6858f0b02 0xbde16384970812 0x146428d860f1905) (w 0x15342a588770b1a 0x183c23d886a88d3 0x11c635e8753016a 0x146428d82291905))) (q (q (w 0x163c2c08877054e 0x36c06b84710b1a 0x7c40f584690226 0xb1c17b820d0416) (w 0x1d743a885a50ebe 0x2d426487530d7a 0x125c23283d7047e 0x14d42f34229800e)) (q (w 0x17741de423f891e 0x12e40b185b10956 0x116411082f10a02 0xddc1bc80db085a) (w 0x21dc08984050a32 0x16342c7854b118e 0x2bac16384f3142e 0x151c08783f682c7)))))) (q (q (q (q (q (w 0x2b140b1822f1866 0x35c23d410f821a 0x132c2c082a902c7 0x16341158547058e) (w 0x1d7407986f30ebe 0x1024232810f0d7a 0x15cc151410f800e 0xa0c2c385230a5e)) (q (w 0xf5e10982110882 0x6dc1fbc47b0acd 0x35c1eb8831036f 0x8ac108868b01b6) (w 0x1c14324824b0f6e 0x92e086879d0d96 0x158c3f488db02f9 0x11c611489d087af))) (q (q (w 0x5740e6853507ad 0x235c22b819b064a 0xa2407e88310c0a 0xb1c27984710456) (w 0x43c125846515d2 0x11c624b8229155e 0x151c26580db02c5 0x11c435e86f30ebe)) (q (w 0x125c232810f0496 0x10ca087caaf0452 0x163c1d4832510ee 0x181446b80fd02c7) (w 0x13cc1158ccb0f5a 0x1be42a88047058e 0x1e343a8863f0f1e 0x13243ae40478f06)))) (q (q (q (w 0x1d7c10782f68497 0x1d4c35e86390b4a 0x2abc023810f0992 0x8a4003840908ca) (w 0x17742d783bc808f 0xde41fa84b909ee 0x231c3e5850d06ee 0xa442c68591078e)) (q (w 0x1c204846505ca 0x13cc389870d0e2a 0x54c037410f8e3e 0x66c11f406f83be) (w 0x181446b80fd07f2 0x1bc32a415389e6 0x66c0ca88550122 0x1c5403280b5042a))) (q (q (w 0xb4416782090d72 0x43c0a984c90e42 0x31fc389872109e6 0x1c54386871f0dda) (w 0x11c114849708ca 0x17741bc853480df 0x105c1c084e10892 0x882087c497083a)) (q (w 0x2141d581d306f2 0xddc08788830a36 0x16044638877054e 0xf6c2c6858f019a) (w 0xb1c1158497142e 0x75c087851c83a7 0x160410a85ff0c36 0x65c22082830b0a))))) (q (q (q (q (w 0x334163822b092e 0x20c40e681b6821f 0x125c06d80d7021e 0x221a087c1d30456) (w 0x43c33d85870a5e 0x1c143db86cb0f3a 0xef2087c75d0992 0xbc41f685dd0b62)) (q (w 0xde421683010a6a 0x21dc3e5840506ee 0x16342c78591118e 0x288211fc4f30df6) (w 0x266c07088730602 0xde41b28115011a 0x18842a9883f0f96 0x75c28c86250c46))) (q (q (w 0x285c50a8197042a 0xb1c279823f0c1e 0x1bec35b80370e0e 0x65e24b840908ca) (w 0x1f5a10ec21d08fd 0x87406687c90402 0x384348830906b6 0x1f040848177011a)) (q (w 0x214c2c08821165e 0xa2411582e50b1a 0xf84185824c8213 0xf941b28959011a) (w 0x182c1bc80ff0436 0x66c0ca8a6910a6 0x119416182c1042a 0x1b34144822b00ca)))) (q (q (q (w 0x34434880cd0f42 0x73423d83d681ff 0x160441082a7032a 0x3fc453858d10a6) (w 0x125c23280db01ae 0x1e8436682890456 0x1f5c02681b681ff 0x15e429785830226)) (q (w 0x8540ca8a690afa 0xc1c16182c1012e 0x1e8408480ff0a3e 0x87c03284970d9a) (w 0x136144822b016a 0x115c07fc49f0ab5 0x36c06b815d07f2 0x20c430280fd11ae))) (q (q (w 0x42616384f30a8e 0x65c1158289009a 0x194037810f0992 0x11940038229008e) (w 0xfe4217807e809b 0x181446b80db11e2 0x8ac1638547118e 0x31c42d2875f0b1a)) (q (w 0x1d4c35e80f30de6 0x194232810f009a 0x1c114804700de 0x235c0688162808f) (w 0x151c665860501fa 0x1be42a882c709e6 0x11c3c1878d0f1e 0x1c204822900de)))))))) (q (q (q (q (q (q (q (w 0xa54288865a808f 0xfb408b80e0809b 0x19cc4e940658eba 0x19cc05a406f808e) (w 0x17d406688fc81a3 0x43e41982e303ea 0x7ac36e81610445 0x326411d410f821e)) (q (w 0x6440d085d50012 0x113421589970cfa 0x5845c38112822f 0x23408b81f10dba) (w 0xa54147865b021e 0x1d7c1f682c70502 0x43e3a986bd0eba 0xc841a6853b1471))) (q (q (w 0x1cbc2878a210702 0x13ec43487cb107e 0x16342c8859309e2 0xb1c2328a1510ae) (w 0x43c068411787da 0x1d7c070811718e2 0x11340038a0503b6 0x1d443ae870d0ea6)) (q (w 0x1a023c04700de 0x1c1a023c04709ca 0x1be1f6883505be 0x43e3c7809d1911) (w 0x20f20aec09d0385 0x2340bb86030afe 0x111c1f0848509ba 0x124420089f50616)))) (q (q (q (w 0x13cc013867906b6 0x8ac39686bb0e72 0x712013c7090dde 0x13cc46281b10aae) (w 0x9c20a83950e72 0x1bbc1158737000e 0x33410140278e12 0x3841f6809d0836)) (q (w 0x23c3778073004e 0x1cdc003810d115a 0x9e02387250e56 0xe82083c255020d) (w 0x1cc08380e107da 0xce4456808f0dde 0x1cdc003810d004e 0x9e02387250e56))) (q (q (w 0xd8c27b816110cd 0x97c5108377085a 0x22b404186ef06f2 0x76c39c80e107da) (w 0x1cb435d8007004e 0x1c9439587370e12 0x9e00384e5008e 0x274a023c3990165)) (q (w 0x2fdc09b8ba70306 0xfa2047c027021a 0x14340e683d706a6 0x66c20282a70a32) (w 0x86c16384f3104e 0x21dc2c6860b0186 0x13242bc88530b06 0x40c2a8822b0f82))))) (q (q (q (q (w 0x125c2328bf7011e 0xec1da806b01c2 0x43409c87830d86 0x6c010408f804e) (w 0xd6c3f9863b0f46 0x1c047833b1476 0x263c5d3803b024e 0x860868027026e)) (q (w 0x251c5a284991445 0x1134538801b035e 0x8ec18788be811f 0x281404780470167) (w 0x1c00d844d01f6 0x4dc4c78ba7024e 0x840138139021a 0x2d2010c0270266))) (q (q (w 0x75c1104027890e 0x14641bb8379085a 0x165443b8a17080a 0x13cc16386150c1a) (w 0x29645fa8666811f 0x1424140829507da 0x1224260808f0a16 0x23e27984530b92)) (q (w 0x183413c82251469 0x19442585090502 0xb1c279808f0eb2 0x17240c684890782) (w 0x2d461e85ed08a6 0x1b1c07f406589fe 0x4241e0408f8f2a 0x19445b822b0512)))) (q (q (q (w 0x842f689dd187a 0x310c2608bf680cb 0x84086806501f7 0x47a032c0210c52) (w 0x3fe3e880370512 0x9ca083c4530bc5 0x36c429847b0886 0x42617183db0b1a)) (q (w 0x14741a784b306cd 0x16c324411f8c4a 0x111202dc2090422 0x218c2e68319023e) (w 0xa8c2a7854b0aa6 0x1e7402d852b0a46 0xb1c04e87af0d96 0x1c1414182850f6e))) (q (q (w 0xf6c06b810880b7 0x1c14365828500b6 0x1edc64487b7058e 0x32c421d80e1013a) (w 0x1e343d787050986 0x41c22984650e3e 0x293202dc02100ca 0x1f441888255049e)) (q (w 0x252c18c4109945e 0x424070809d1692 0xecc2ca857f05ca 0x181428687e10c2a) (w 0x1bb463f872109e6 0x1c5435c871304d2 0x84032810708a6 0x2882084c05b000e)))))) (q (q (q (q (q (w 0x1744020811f87aa 0x8ac04e815d1512 0x5760c98cb08267 0x16c08382890e02) (w 0x58e010845300ca 0xfb442581330e0d 0x4cc08786f88267 0x42407f80e102c6)) (q (w 0x194083845300b6 0x814032405b8042 0x840868c43026e 0x28bc12a405b80b6) (w 0x194229815c820f 0x16e02d80210e66 0x1172032c0210bd9 0x1a343d741098736))) (q (q (w 0x30f2032c0650042 0xe6c503410f8042 0x57602d80070267 0x189a0b1ca450169) (w 0x122420e889913ce 0x21a441f83c51442 0x164c2ca84f10b02 0xb1c50a88570b1a)) (q (w 0x2d406282810782 0x8400383ed09fe 0x574070810f00b6 0x3ec01089dd00ca) (w 0x1ef20aec021021a 0xb1c26b80cd1856 0x4f41cd82890782 0x38434e83c08307)))) (q (q (q (w 0x1c086810f0306 0x574032805b0042 0x43407d802113ba 0x28fc32240fb8042) (w 0x43e65880b512e6 0x16e410781610085 0x24c3338aa30c8a 0x1b1c3d882c7021e)) (q (w 0x309405a8cb10f2a 0x38401083ed05d2 0x10e003810d0212 0x840218c251175) (w 0x7c07d806500b6 0x1a34380404381f6 0x43e1cd87da8213 0x18406680bd0b81))) (q (q (w 0xbac05a40bd882e 0xa2408780e11966 0x10c07d80210212 0x10e003805b00ca) (w 0x143404684f10939 0x1f441cd83e512ce 0x4340fe813680cb 0x8407d80430272)) (q (w 0x10c01081728087 0x10c010862881f7 0x1c02d810f0213 0xe043b3898480b7) (w 0x21a44088114821f 0x28842eb85cd0aa6 0x43c05e83ed083a 0x16c07083ed013a))))) (q (q (q (q (w 0x8439987371962 0x10c07d86ef0e56 0x4da003c0070212 0x1ccc0848007040a) (w 0x1e010810d0086 0x1f2429782090379 0x5ec24a4043902a 0x214c2c08821055e)) (q (w 0x2f633186fe80b7 0x10e06f82890085 0x3ee429858109b1 0x3840b6867501e5) (w 0x189414483ed0b2a 0x2d420288d7106a 0xb1c66884f316ce 0x1812084cc1517a6))) (q (q (w 0x38428383ed009a 0x2d9c05a8bd102da 0x13660a8bd3058e 0x1bfc0e9828902a5) (w 0x43e16384c50f22 0x8ac23688531041 0x1d5c37986530b1a 0xec4026810f01e6)) (q (w 0x2f4427982c70212 0x1c60a8bd319a2 0x43e10487cc809b 0x30c41d74139942e) (w 0x163c2c0884710ee 0xe9a0a9c2c70b1a 0x2604017831f068e 0x20fc30d89c917ae)))) (q (q (q (w 0x19ec2c385810b8a 0x37c65781530272 0xb1c1af877f1386 0x1472017c71f0f6e) (w 0x160443b82ab1396 0x1f0a0aec58d0b1e 0x107420c8375019a 0x1604297861b0a3a)) (q (w 0x4e438284410b0e 0x6c40ae8a15142e 0xcec25484af0962 0x131c16380b5005e) (w 0x1e743d4871f0f6e 0xbe24b800708a2 0x1ae40708bed05ad 0xfe41fa857a82c3))) (q (q (w 0x8520b9c4230fc2 0x142c246853306fa 0x131c0b986210f96 0x5ce21187e107ea) (w 0xb942c788770af5 0xb441fa83f902e6 0x31fc46b87e1059e 0x1c54211816102da)) (q (w 0x131c05a84f30d72 0x139438841738e32 0x1c39081730307 0x134017835f092e) (w 0x3840d483268327 0x2b1c3c0816d00c2 0x10c0f68820832f 0x6c43eb85850a5a))))))) (q (q (q (q (q (q (w 0x1252021c22b095e 0x205441087d7032a 0x8ac2a9857f0a62 0x65628f82c30582) (w 0x171c4e483310085 0x10e05a8497032a 0x1f24172805b0b19 0x291c325405b8512)) (q (w 0xfe425c81670426 0x108420f85330a1e 0x16c0ca80430c2a 0xa2428f82c10586) (w 0x65c18187070456 0x1e8436684c7016a 0x11443c087ab158e 0x1340178497000e))) (q (q (w 0x131c1a240438326 0x38432c87790112 0xb1c1af849702e2 0x183c14983c280b7) (w 0x235c37d802d039a 0x210c2a380e302a6 0x13cc06f8423195e 0x11b41e94089858e)) (q (w 0xa2466580fd0b1a 0xb1c27987790dee 0x54c5c4808882a7 0x125c003804300b6) (w 0x13940c9804d005e 0x8242b0402f809a 0x18940d880710aa6 0xb1c279840501c6)))) (q (q (q (w 0xb1c4094043816a 0x1be40268281021e 0x1dcc1aa80b50a8e 0x1e3c0038787098e) (w 0x16e01787130f1a 0x142c634848b0441 0x160443b87cb0a32 0x28542c6858f0b22)) (q (w 0x10c214842700b6 0x13cc24b877306aa 0x1c4c3c782c70f1a 0x1c0178787098e) (w 0x285409c85508087 0x12bc25881b102ba 0x2d4021833b0952 0x1e1c3c784c7058e))) (q (q (w 0x1144026802f0e26 0x1c4f8802f800e 0x1c017865c8087 0x2f9c59b8d00809b) (w 0xc9451a808e80b7 0x235c2c780db01ae 0x332c2a380fd1096 0x16c05e822b0512)) (q (w 0x10c163804d09e6 0x2804003802f17b2 0xb82017c007005e 0xbc39c40439282) (w 0x14fc156890a809b 0xbc0038bff0c12 0x145c01689ae8113 0x186c08982af12d2))))) (q (q (q (q (w 0x231c2a985310b8a 0xb621186030c02 0xd601a828b0785 0x1f2c15789690a16) (w 0x15342a78583111a 0xf9418983dc811f 0xc7c2bd40d785ce 0xd44b440db888a)) (q (w 0x14c44238a69055e 0xb242eb85cd0afe 0x108c115862b0596 0xd3c18f8220806b) (w 0x23406b8035088a 0x11cc233808f0222 0xe341c3802d09ba 0x187c16482cb0702))) (q (q (w 0x5b4377822b0c56 0x1aec211865901c2 0x182427987090e5a 0x131c05a84c5097e) (w 0x1394394402d8e62 0x1cdc0268089005a 0x1c0178bff0c12 0x2082016c02f0e56)) (q (w 0x29432d402f82f6 0xd6140829518ba 0x19545d680f70055 0x13638f86b90e2a) (w 0x267c13e82350115 0x8ea044c0b10316 0x91c182808f8ff6 0x31740c5808a81af)))) (q (q (q (w 0x38c11a827e81c7 0x8d44fc40e38316 0x3f6415808881ef 0x1f142a681e90f19) (w 0x1e419b410f858e 0xebc1558a15142e 0x15342a585830b1a 0x44a03cc0df058e)) (q (w 0x1e740878079197a 0x99c38f877f01be 0x14e02980b480f3 0x2d2047c3ff011d) (w 0x91413741538f9a 0xbc291415d91fe 0x3640ae857300fa 0x22405a402f81ba))) (q (q (w 0x116c22c851881b3 0x18457c80e282cf 0x20fc3e98bd680c3 0x183c168802e81c7) (w 0xbe2c9857d05c2 0xcfc38980e31829 0x1c54388802f107e 0x2d403086ed0d72)) (q (w 0x1c7c60a8719098e 0x2d45ec8c1519ba 0x572017c719098e 0x153c16880810a5a) (w 0x4443de83071682 0x10344eb8bd68103 0x15342a5888d0b9a 0x10406b40e38846)))))) (q (q (q (q (q (w 0x2341ff80e30226 0x1c5402684230102 0xda4389871f0d72 0x18463f802f0dda) (w 0x2f6438c84c7016a 0x1c0168721182a 0x1c60a8bd90306 0x1360588c5c805f)) (q (w 0x206144867518e1 0x131c05a88cf17a5 0xf6407040d78f56 0x1843c08ac701ae) (w 0x2f4c3d584c7016a 0x17d206bc007005a 0x13944f840e3819a 0x35e00380d717a6))) (q (q (w 0x5d45f782990cbd 0x145414082530082 0x62c0268089133e 0x7a42c780f2809b) (w 0x2f9c16982c7009a 0x24146688647005a 0xec4017885d01be 0x162026c0d7000e)) (q (w 0xb7c1f686f3006a 0xec4482804d01c2 0x35c1698cd1058e 0xbc003885d01be) (w 0x23a026c00717a2 0x91c4928089860a 0x1c14046858f0082 0x1e408781e90ff2)))) (q (q (q (w 0x13401780d7058e 0x4e203cc77f005a 0x1dfc16381e90b1e 0xd1c1c7851c811f) (w 0xa141418071039a 0x1f3c12d896110ee 0x1c14405809d0a9a 0x2d403c80e1011e)) (q (w 0x1e3444b84c701be 0x1c36587a90efe 0xbc06b82c7005a 0x2032038c497009a) (w 0x249c11d4079898e 0x1e4094408f84aa 0x1c01780d7021a 0xd2c1b540df809a))) (q (q (w 0x108c49a86a9033a 0xa2414786f70d6e 0x43e1f682c70526 0x1dd437b876107c5) (w 0xfb408780590d82 0x1be42a88410821f 0x1c4030810f0ee6 0x1e405a802d092e)) (q (w 0x434003802f01ae 0x13606f80e1009a 0x108c02d82df0179 0x13432e8bdd1402) (w 0xb1c00380df01c2 0x2d2026c02f01ae 0x3344263807199ba 0x75203cc7a90cba))))) (q (q (q (q (w 0x13ec434807b0b5e 0x285442b846b0b1a 0x1d4c01a8639087a 0x3f407085070eae) (w 0xb1c0c587ef033e 0x271a01acbd10812 0x8942ed84ed083a 0xe6c3de826f019a)) (q (w 0xd6c07c885681bf 0x1c0c49980ed07ca 0x4f406f808d08c2 0x214c163810d0736) (w 0x163c43b858d0b02 0x38c3de40df942a 0x38404c83ed01c7 0xd40408a1501be))) (q (q (w 0x13403c82c717a2 0x1c016802f01ae 0x2d9a01ac04d09ca 0x13401a80b509ca) (w 0x19bc0714035800e 0x332c14480e107da 0x280402d80bd0c9a 0x43403c8035089e)) (q (w 0xbc06b82c7000e 0x1ce4017c02d009a 0x136211881c806b 0x24412380890cad) (w 0x13640b804d011a 0x1bbc026835901c1 0x182426380b500c2 0x1ca439887090846)))) (q (q (q (w 0x1c39b80350e56 0xbc5ff802d005e 0x205c4854035800e 0xbc01680070c12) (w 0x1c0178bff006a 0x4dc263822c805b 0x43401e8ba7005f 0x1e0168127000e)) (q (w 0xb62078a670a39 0x15ea01ac1911651 0xe54309404d887e 0x16e12a83df07c2) (w 0x13743c084f30efd 0x206317842a80f3 0x8ea044ccb10619 0x11e2268047140a))) (q (q (w 0x16b2047c7a3011d 0x213c5ce409982ee 0x37e2d6865e81af 0x38e0318acd11ed) (w 0xb2076c3ed05ad 0x2cfc1cf82ab0362 0x2d2016c7790e32 0xfb45e34025804a)) (q (w 0x36e1fa80da81f3 0x1e61158b9d00f1 0x3f62018a710245 0x4363ae8ccd1441) (w 0x1942087c9310169 0x11b45344139851a 0x1eac3db828d0a1e 0x1f2c2eb857f0cda))))))))) (q (q (q (q (q (q (q (q (w 0x15b43c0413d8ba2 0x4e43af415d8cda 0x2a7209cc66d0f6e 0xd44285417b8fa6) (w 0x62e11584f314d2 0x2d20c9c0f1106d 0x63c05a41958382 0x6060c080b4831f)) (q (w 0x2d20cbc81b0169 0x7fc05a405d80ba 0x6de10380b4833b 0x2d20c6c18d0169) (w 0x18c05a405780ae 0x6f60fd80b480c7 0x2d20e0c8950169 0x296c05a41c58dc2))) (q (q (w 0x74e23b80b4839b 0x2d20eaca950169 0x201405a41d78dd6 0x7a644480b483b7) (w 0x2d20f6caf70169 0x27a405a41f5963e 0x7f637180b483f7 0x2d20ffcaab0169)) (q (w 0x79c3b14201969a 0x5fe0bf80b48407 0x2d2102c1e70e8d 0x312405a415782ae) (w 0x8461dd80b4840f 0x2d2109c87f0169 0x15c405a421584f2 0x8764ba80b48437)))) (q (q (q (w 0x2d210fcb5d0169 0x31f405a422399d2 0x8b665680b48453 0x2d211fc5890169) (w 0x23e405a424599ae 0x93625080b4848f 0x2d2127cab30169 0x2c05a425393fa)) (q (w 0x96e55d80b48017 0x2d212fcb190169 0x31405a412f825e 0x46e08d80b4818b) (w 0x2d200cc0190169 0x2a6c05a426f894e 0x9e644880b484e7 0x19c2145c46f0169))) (q (q (w 0x4b405a428d83ce 0x50e0a180b4825b 0x5a20b7c16f0169 0x22c05a416983ce) (w 0x67e0cf80b48117 0x2d2147c2fd0169 0x297405a416d82da 0xa4e2ce80b48523)) (q (w 0x2d2044c1e70111 0x18405a40e381c6 0x1b603680b480c3 0x2d207dc0fb0169) (w 0xec07040b58326 0x4bc30a850c8327 0x111c5ce844c825f 0x6c4258832c83cf))))) (q (q (q (q (w 0xa6619d84af0952 0x316c46b85fb0325 0xa8e35982c70d46 0x16fc1f287d10d41) (w 0xb1c3518cc900b2 0xba155c69b0d4a 0xe0c32782ab024e 0x1ac435284e518b6)) (q (w 0x1a6435982c70d56 0x99c44e80070d36 0x3340f4402f800e 0x2cbc07d82ab811a) (w 0xabe02f890a855b 0x49c0a48c3902bd 0x23e1ff808e85a7 0x19e405b81df0051))) (q (q (w 0x23410e89db0c6a 0x11b42d682710cae 0x1ca41af87090a1e 0x18d210ec4c70452) (w 0x19e405b81df065e 0x8744d389db02a2 0x15fc29888770f96 0x175c2e785d10a92)) (q (w 0x73407083ed1442 0x8b411487290846 0xbc24b8267098e 0x1c2439c872b0e62) (w 0xdf429940b78c12 0x2ec432584f50a1e 0x182c4ed82311986 0x3ec0ef82c30582)))) (q (q (q (w 0x2b40f480cd0a3e 0x1b34031828904ce 0x147a07dc7210456 0x1a4445280670556) (w 0x25408f40678512 0x19c4ed866d027a 0xa2407d80e10352 0x3ee3d5872100c6)) (q (w 0x229416f84e51179 0x1e0423a80b8823f 0x47c4ed866d0526 0x3ec0e680e10352) (w 0x2dc14487210f56 0x242c38840fb805e 0x18c1af849702e6 0x144c23580b8827b))) (q (q (w 0x276c14986550e22 0x384387898d0cee 0xa2438c813d039a 0x4f607d802f016e) (w 0x62c14c89810ef1 0x5ce228822b09e6 0x1de44ed846d01bd 0x2e642728059117a)) (q (w 0x73407083ed05be 0x16342c888530f96 0x3ec09e8ccb058e 0x37e05b8289005e) (w 0x1a24066841d0209 0xcec1a481cf0eda 0x1efc051808e81f7 0x5a407d877917ae)))))) (q (q (q (q (q (w 0x1643bc40fb81c2 0x5cc07d83ed09ca 0x21dc3e5883f098e 0x164c4298581118e) (w 0xb1c2c6858f0b22 0x37c6028c071996 0x37e05b8289005e 0x1b1403f40fb97a6)) (q (w 0xaa4478842f07f2 0x4242a3884b0316 0x160442982890456 0x16443e5858d118e) (w 0x332c2c7887702ce 0x2b412c4105858e 0xe6c12d80e7176a 0x31a4066825a827b))) (q (q (w 0xd3c1fa83f90442 0x1d3c6668bd70a3a 0x4f61638497027a 0x39c34487ef1319) (w 0x8c4321416984b6 0x5a41d8802d06f6 0x1d5a016c13d098a 0x16bc03d846b06c6)) (q (w 0x10bc216832109ee 0xfb45108b9900b2 0x59c082802d01c2 0x211c43b87cb107e) (w 0x16442c9858110d2 0x332c163858d0b1e 0x37c60a828901f6 0x37c5b3802f016e)))) (q (q (q (w 0xeb44348322805b 0x229c16f88570b1a 0xa453d407b8512 0x1a0c45e85e5016a) (w 0x1dcc389849713b6 0x16b4236843c816b 0x242c05a8661099e 0x131442881cd01c2)) (q (w 0x163c4298bd1098e 0x1e3c66582c70b1a 0xa2401687130f0e 0x33da016c02f016e) (w 0x131c3988127045a 0x2d6016802f0e62 0x57c093890716cd 0xb405a82d30292))) (q (q (w 0x49c61c40b5805e 0x2b4c00a880e816f 0x13140d380570ea2 0x1e1c39580b7028a) (w 0xb405a8787098e 0x7346684015805e 0xb600a802f01c2 0x276c11080d50be5)) (q (w 0xc7c1f3858b069e 0x1dfc44b8bd70a3a 0x21dc41f80631216 0x163c2c98cd10b02) (w 0x1e3424b82e10b1a 0x168a05ac7b7058e 0x163c1be8a17185e 0x242c3bf80d50052))))) (q (q (q (q (w 0x2ecc61c81510c92 0x131403189db0d1e 0x1b2c3c6849719a2 0x1edc16387a90f3a) (w 0x6448580d48053 0x334403189db1766 0x23ec14282830052 0xbc169802d016a)) (q (w 0x1edc38f82c70f1a 0x1ea426380150e6e 0x115426e4015802a 0x30a40f4401988b6) (w 0x32242c6808d0b02 0x2fca014c2c7142a 0x1552016c1271872 0x254273402f81ba))) (q (q (w 0x57433685bd050e 0x319c1f787de816b 0x35633c89db0cae 0x37e3d180f10795) (w 0x1f0207dc1511871 0x1a6a082c2e110b2 0x23b4151413d8452 0x212c35941458d62)) (q (w 0x1ac448a82ed02bb 0x8434d869904ce 0x1ee42b2415f802a 0x2454359884b07ca) (w 0x1a9434d82670d62 0x5761f6815c82d3 0x24540ae816901c1 0x1a9434d82670d62)))) (q (q (q (w 0x23b4163812e82bb 0x4dc1f681a70d66 0x2454352815d0326 0x4be34d82670d62) (w 0x159c0be816516a5 0x1a620aec47b0ac6 0x4be00a8021025e 0xdec38884e50e19)) (q (w 0x18cc61685370846 0x2a5a0b4c7130462 0x1394073870d02de 0x38462a84230e22) (w 0x31fc38f871302d2 0x16ec33b416984ce 0x1c84279816903be 0x1c4c38f870918fe))) (q (q (w 0x30b4633416984ce 0x143430a857f165e 0x1ce407084f307da 0x269a0b7c267004a) (w 0x1cdc133816f185a 0x1ce407c80e082df 0x1cac0b78679004a 0x4bc0b480150e6e)) (q (w 0x5ce0a6829082df 0x2baa0bec0e704b5 0x20fc31e418b84de 0x62c66580290b26) (w 0x5f60b9828902fa 0xd4c154807f11e1 0x235c1fe8581118e 0x151c425858d0086))))))) (q (q (q (q (q (q (w 0x1e3c66584f3058e 0x5f433086c30f06 0xa24115823102e6 0x4e414980b482e7) (w 0x8ac1f6884b185a 0xe4442540b58512 0x38405a878f1996 0x2d6144822b02e6)) (q (w 0xaa40ad807702b9 0x214c2c08a69165e 0x77c453851f0b1a 0x119424b8289016a) (w 0x4bc0b4822b002a 0x69c562407782de 0x163442985810236 0x2d60148a150eba))) (q (q (w 0x23ea08dc7b7058e 0x141208dc11b185a 0x166c08781d3015e 0xdf41bd837f0eba) (w 0x2d447d80fb0c92 0x46c34782c50f6e 0x5bc03b879d0f1a 0x54232849702d2)) (q (w 0x21c3954077825e 0x2dc0b18146815f 0x1de097801500ee 0x79c5cc81770905) (w 0x231c3e58821079a 0x16342c8885310d2 0x11240f78864816b 0xb9416086dd0b2e)))) (q (q (q (w 0x125c1c480b5114e 0x2d6144822b08ca 0x15fc29881d1104d 0x80a05bc2c70b2a) (w 0x231c0bc410f888e 0xb2c2eb85cd0afe 0x13cc1248bd70592 0x125c51e87390e52)) (q (w 0x8ac39686bb08ca 0xcec07381c68237 0x2f1c3948679025f 0x46c07087390cb2) (w 0x1cac26488ad05da 0x1cdc3848077092e 0x46e00a80210d36 0x13cc3f084230305))) (q (q (w 0x1c4c38682690e42 0x1a7a09cc71f18fe 0x5401086a502be 0xa9c0f9882082bb) (w 0x163416388530b02 0x132413380f30ebe 0x1384056882881e7 0x57e486858d118e)) (q (w 0x212c0af880f0c95 0xc4407f83e5088e 0xa2411582670fa2 0x2d4097878081ff) (w 0x1b343d081a9023e 0x23c205ac0e10f1e 0x322405b83c90c06 0x3fc07080b51096))))) (q (q (q (q (w 0x8ac00a828901e6 0x2d603b84c902ba 0x24d45eb81eb19f5 0x1f4451e83e50efe) (w 0x3ce16384c90eba 0x35a07fc05f0409 0x26c30185810552 0x285464480b70b1a)) (q (w 0x21204dc2c70456 0x12e429586dd096a 0x2162ee85df0b2e 0x165430d8543142d) (w 0x112403c8603118e 0x26c1428283010a 0x225c16e83e707d6 0x3cc07080ff0efe))) (q (q (w 0x1e743c6875d0f6e 0x8ac0ae80b50d96 0x119424b82670272 0x1dc264811b002a) (w 0x21620e88d680f3 0x26e03580870e25 0x2fda057c0af0d35 0x1dca05ac14509ca)) (q (w 0x180c26f84dd021e 0x1d443c784f3016e 0x64c14480b5010e 0x26c05784c90456) (w 0x54010807900ee 0x1ac4043878c80ef 0x1e400a802100ee 0x1e6367872680ef)))) (q (q (q (w 0x113402384911329 0x34453188ac808f 0x2e6204dc02115c2 0x113419580e1137e) (w 0x9b2057c077002a 0x16542bf82e503de 0xedc11280af0c2a 0x5403b80d1089a)) (q (w 0x298c66640af8512 0x2bc32084f118aa 0x11c19580e1089a 0x2b8413380d10992) (w 0xa2400a80770042 0x2be5318750808f 0x344264809b008e 0x5403b802115c2))) (q (q (w 0x186c2a182e2808f 0x298c3ae409b8b1a 0x2b8406880470992 0x11e00a80770042) (w 0x1f2c13682fb0a19 0x2d62eb85d10afe 0x2de0bb84890f35 0x235406bc1a302e9)) (q (w 0x9c2064c0c904ba 0x132405740f390be 0x8457080d1010e 0x5600a8077008e) (w 0x23b2010c02d00d5 0x114c1d2402d800e 0x23449185e8808f 0x49c00a805d0246)))))) (q (q (q (q (q (w 0x1de0c785e880d7 0x2b0a043c015008d 0x17a40e481770872 0x214c15640af802a) (w 0x3fe03182890456 0x195404a80f31955 0xa2401440f38e26 0x27c4003865d17fa)) (q (w 0x2f9c5ec8b3717fe 0x3ec3324029802a 0x12fc0a4807517f2 0xc340448a0117fe) (w 0xd02014c0150052 0x1ac14488fb01f6 0x11ac245807a80d7 0xb7c5cc83ed085e))) (q (q (w 0x113c204864d01c2 0x16443e58a010052 0x332c2c7887702ce 0x1c5fe80e3024e) (w 0x19741338be7166e 0x27c45ff8bd9058e 0x734070410f802a 0x1e940878b9f1442)) (q (w 0x332c2c9883f1402 0x1c5fe80e3024e 0x2ffc4f88be7166e 0x43e00a865d17b2) (w 0xc8403d82ff03a5 0xb7c5cc83ed085e 0x113c204864d01c2 0x16443e58a010052)))) (q (q (q (w 0x332c2c7887702ce 0x1c5fe80e3024e 0x19741338be7166e 0x27c45ff8bd9058e) (w 0x5345ed4029802a 0x2f745eb82cd02f6 0x21dc41f810f0052 0x163c2c98581108e)) (q (w 0x49c5008ccb0b1a 0x1c32e8bfd01c6 0x2f6459b8bff13e2 0xe72014c01517ce) (w 0x108c06a410f8fd6 0x945e3872901c2 0x1cac26182ed027a 0x18a439c87370d36))) (q (q (w 0x5413387090e66 0x21a06ac0070052 0xa438d8c3d0986 0x2541ea4087802a) (w 0x276c2e68a210cda 0x18c14480ff01c2 0x1edc359826f00ce 0x1202033c78f0782)) (q (w 0xa9c0bb81b511a6 0x16043e58a691236 0x28542c6859110a6 0x5422980070052) (w 0x17b207fc2c70456 0x3fc664828904de 0x54003802904ce 0xd4c1f8807e81ff))))) (q (q (q (q (w 0x101442588f10086 0x640ad81b509e6 0x29a448d82a70552 0x214c2c088c710ee) (w 0x5450a858d0b1e 0x66163822b000e 0x6414480470bd9 0x5403380ff01c2)) (q (w 0x21c06a80070052 0x23bc176884a8033 0x13fc45c87b10f5e 0x35404380190986) (w 0x3ec32b4019802a 0x1a6c395803900ea 0xf0407180c28073 0x10e00a8089024e))) (q (q (w 0x22409b806d1145 0x15e406686f4808f 0x11c035805d0242 0x8401c8043058e) (w 0x5400c81270112 0x2642f44019800e 0xb3433c89db0cae 0x15fc298884710ee)) (q (w 0x2f5c2eb85cd0b9e 0x18c012872901c2 0x1a6c39582ed027a 0x1ccc31487390e6e) (w 0x1c01480150e12 0x30f413780288043 0x183c4be4025802a 0x216c429831d0b1a)))) (q (q (q (w 0x72c2d680f311ea 0x2542f480af02ee 0x276c32a802501c2 0x9a4031898d0cee) (w 0x1c7c63f87130d32 0x99c35c8c3d0e42 0x1c0148465002a 0x167c01440258042)) (q (w 0x10e00a83c10073 0x1ec17f813106e5 0x1114070834d0642 0x20fc351850f00ca) (w 0x164c02c88530f96 0x2854176858d0b22 0x1ac435386a51146 0xa400a82671992))) (q (q (w 0x10c1638019000e 0xcca032c021004a 0x102c019849b06c2 0x13dc1c085ab081a) (w 0xfd41fc834f13d6 0x108c5eb851d07ca 0x59c0518809137a 0x2df45d54033858e)) (q (w 0x31a033c5ed07f6 0x11144de84f1083a 0xcc033805910ae 0x16044238877107e) (w 0x332c2c6858f0b26 0x9bc4ee85ed0512 0xd8c2af4033858e 0xe0419083cd09ee)))))))) (q (q (q (q (q (w 0x13c42c083c50c4e 0x10b421789bd08b6 0x16342ca841d0766 0x332c16f805910ae) (w 0x27742f6888b0512 0x19401980e10072 0x840128043058e 0xa400c8465002a)) (q (w 0x13fc531828c8043 0x6400380150042 0x17403b40198052 0x5400c8089008e) (w 0x1a5a00ac0070052 0x6600380151a02 0x26b2010c0150009 0x1742f4402580ba))) (q (q (w 0x5400386968053 0x1a8a019c015000a 0xfb435982d71216 0xd7c09480e10262) (w 0x1c34986b1092e 0x6600c80070d4a 0x1c4c38881610e41 0xc9c3c040398e3e)) (q (w 0x276c0d88a9d0dca 0x3c440181b70412 0x38401c850302a6 0x33424b806306be) (w 0x6405581e90526 0x6414981710066 0x1840198d010066 0x7c08140198066)))) (q (q (q (w 0x3c200cc0150032 0x7e055818519a6 0xe60038bc30031 0x301c00c40438042) (w 0x334c60b8934808f 0x139406f87790f56 0x131c3d4878707da 0x200c0708019008e)) (q (w 0x2cdc01c80430b42 0x298401c40438032 0x5402181270206 0x20d42728adc8073) (w 0x1a9417686b3058e 0x1a64358803915c2 0x642e180070d36 0x260c5dc4043800e))) (q (q (w 0x1acc56e802d058e 0x1a9427282ed0d46 0x64c34d86990d62 0x1c01c8ae10086) (w 0x6600380190b86 0x6600c8a630071 0xd5a016c05d01b1 0x8d4045403980ba)) (q (w 0x2ac02e81ed04fe 0x2ac01c40438a06 0x1c00c889c808f 0x184264816280c3) (w 0x18600c80070d3e 0x184316801915bd 0x132434f4007800e 0x18240848bd080c3))))) (q (q (q (q (w 0x140c0104065917a 0x69c003805715a6 0x6400a895e8043 0x2f4c07c84e880af) (w 0x38460a8cd117a2 0x28400c816d11a2 0x30b4032406780ae 0x3d2032c01900ce)) (q (w 0x2f4c0f182c709e6 0x643048c1519a2 0x84032805702da 0x645b34021800e) (w 0x19a436f40218042 0x19600c88ac80af 0x1c01985f10041 0x5401281028043))) (q (q (w 0x15a012c127000e 0x5408181270142 0x49c4e6814680af 0x84081800700ae) (w 0x2d9c0214021802a 0x6400380210066 0x7e00f80068087 0xb600380210059)) (q (w 0xcc0c680d10051 0xa600380210086 0x28142cc85ef0475 0x10c01980e7089a) (w 0x6427f80070042 0x11c00340298052 0x20fc4e08750808f 0xa742c984c902a2)))) (q (q (q (w 0x3f4140812b05c2 0x64226898914f2 0xa4023806503be 0x10c010813301c2) (w 0x6427f80070066 0x11e0198043008e 0x27741e080591879 0xa040508a9d137a)) (q (w 0xb404180d10072 0x10c0038019018a 0xb601980470042 0x29e4003403980ca) (w 0x9d408b80e0808f 0x1d7c3a880470502 0x13fc386875d0ea6 0x6401680390992))) (w 0x8601980430042 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1058472920119418994),(1,995415378846400626),(2,12215115830),(3,1523870),(5,129205166858286),(6,1277980),(10,1523767),(12,1695930),(15,119859251175569),(16,1523744),(18,12482625569),(19,1040455772025577518),(20,14698365085),(21,164713282907300581937537245383196120678425),(23,2150183033501095941552592843431963),(26,127558852731063),(27,14564114486),(29,1761313),(30,126454441230369),(36,927828394320977935),(38,7707625169460216035149847785537608),(41,9731956782),(42,126454440779809),(45,8523382168583398432918),(46,10671480878),(48,113260301246494),(49,113810124955694),(52,842273747042017394),(54,13892722734),(55,3691698164114307475834812584394784),(56,129207314800686),(57,8670789456647290773568),(60,71032915316054894205812850),(62,4206118886174890352650),(64,1058472920589451378),(66,66797763742179984220291104),(68,15703859233),(71,7933032308978427805810),(77,37635061093973892901918832062380410165777196662816),(89,1040450275407134856),(90,874053976508912225204654497830),(91,1058472913676345383),(92,164715609056293214608402239853931062886425),(93,708172733762614003680923615263),(94,128658296979510),(95,119852807954519),(100,65288709626221914680901768),(101,113254932422687),(104,129208119345198),(107,101716906573991),(109,517287686287241817771462964808039732551712),(112,1753174),(118,20771641890459601515178759533948583968),(123,824258247879999602),(128,117661637238967),(129,12214255649),(130,215421214094086426220741001247),(131,8523382169683648700569),(133,1042411407431183614644270325782),(134,106393515834298360130027552),(135,2535561198696006806133832484716578),(140,69823362131476081516896302),(142,103916265455784),(148,14430101550),(150,127004935569454),(152,13892706350),(154,10588994101595125514272),(155,10604380193),(157,10470228001),(159,10470162465),(160,117651435413527),(161,68613440102104832433602606),(165,126453501706273),(171,6936818037214422122542),(172,37783396411920546150146077),(184,981902930159788147),(186,12081004712),(191,100616723832878),(192,11342766126),(194,87421510402193),(196,113260301795358),(198,127005875298350),(199,15503515694),(202,129205167022126),(203,127558852591662),(204,29233222134314316329594321042099601097795785900042),(206,96768433111086),(207,11141259310),(208,1058472919313989746),(211,11879456814),(212,14362312793),(213,118208171557009),(214,1058448727105191982),(215,1040432130579177617),(217,128658297241686),(219,93469629595694),(220,10994736881380184383498),(221,102815948431406),(222,97318255845422),(224,127006881947694),(225,1042382087327481035551121268758),(226,8375664079362954739758),(233,113812742332462),(234,11812552750),(235,8670987648019868377134),(236,127007485837345),(237,1058448727910498350),(238,842273745968218226),(242,1058448728380383377),(244,932332544376094766),(250,93468220309550),(253,11812397102),(254,8670956121171933675566),(255,8375664084310824402990),(256,113810863341614),(259,1040450275608231982),(264,127558852730926),(265,851283145722650670),(266,1040432681274720302),(267,71032398757675186586091544),(268,11879686190),(269,6899906540716881657902),(271,113811266019374),(273,86871149756449),(276,120410416078894),(278,113810192195630),(279,7600878292668978028559),(283,102816485367922),(284,102816619585650),(285,14228750536),(286,842273197286178931),(287,12081045550),(289,8782565635006407006921444039057430),(290,1058455326389551150),(291,113810863284270),(293,13825409071),(294,102816619421742),(295,15503999022),(296,11806681854848652394528),(297,113811265994798),(298,119311441690777),(299,124258908258418),(303,13892927534),(313,12550774830),(316,127005002817582),(325,118210050646062),(326,86869069389854),(327,4766829272729370187430001906024479),(333,8670960626971792859293),(336,1058472920455176306),(338,106390084357094681826557981),(343,129207314800799),(366,156547503123621811077211596800599508926496),(367,299610809352780439751368302624),(375,160949132097927575430135726094),(380,1062978719843835950),(390,15704342561),(404,1058466323519627468),(405,129208120172658),(410,981902929555538035),(414,15791448868271919063071),(439,127008023109791),(450,37783211944482009621430304),(453,126456051449903),(457,128655074705455),(459,118211795902578),(460,120410819158130),(476,299607786041985620508739362830),(479,977391082450165909),(480,15705161852),(482,15939040835254534996024),(485,113810125045910),(507,164379270201354),(513,15503999127),(514,14020088512500852293692),(515,8523382168583801094294),(538,842273747646120104),(548,194620672491619),(549,13893181582),(550,129208120270962),(551,15705358563),(552,15436898419),(553,15705333875),(559,8523238036351483216022),(561,2454458790730544387276827103854623),(564,390664928867130291536367067595805743661088),(572,29319845736440270149992480),(575,986399382491603098),(594,4422075361466498960470792552775712),(603,8080516178031825715357),(606,26297162157928485549760538),(619,8634062633025789968498),(625,134705409843314),(626,15772377295),(628,126457662898204),(629,134155586650226),(630,134154512908402),(639,15705161775),(641,12282290222),(649,309521583664748077784295014425),(656,13892903054),(657,14315123789751604543522),(659,1824007879146070043),(663,3514655),(672,3547417),(677,3383583),(680,12214599737),(681,3547423),(692,14942074387581001416719),(693,3383599),(697,14351814606019314769930),(698,127005942538393),(699,510079051633395754579089604622),(703,3547447),(714,3547457),(716,1017933926604423282),(719,15503843374),(720,14430101663),(722,113257550340174),(723,842273746773524594),(730,1058473471284658290),(736,10551929453568162258970),(737,128653464035358),(741,11437499269896189689875),(745,12282306713),(746,127008761258150),(748,10671562897),(752,1017933376915914866),(757,1967609152768158539089066319929359),(758,15705161848),(762,794823699591872109683300106262),(763,14698537165),(764,1058472920656568463),(766,3416435),(770,309521584070535900715876286496),(771,1098993770350174322),(772,15436726336),(779,27808651550416138681237526),(782,1035913683047817277),(788,15705161792),(795,113259361722401),(814,15705358456),(834,129208187412594),(842,102816686727282),(854,26296202859673312393682958),(875,11437733493362508881970),(883,8670816494190054449266),(884,118761685901495),(941,124257364795506),(946,1666451723256750181),(965,842273747041992818),(977,1695895),(979,102816619053134),(995,109413957820530),(996,19647110820264355939172366),(997,3449209),(1000,14497276111),(1004,14497276047),(1008,36574286124867380446691360),(1014,36574286084320138245832736),(1016,127008761372879),(1027,8597025012095827361942),(1039,968374535870169230),(1045,120410952818802),(1050,309521584070576447957808676896),(1055,3514721),(1056,2892097),(1057,309520072249192106574746091552),(1058,309521584070549411513952895005),(1059,3383643),(1062,299610809168213914324107051039),(1065,3383607),(1069,19647073926779507122053142),(1070,126458468614234),(1076,3383639),(1077,122105197422654854925770786),(1079,963870386419859479),(1083,3416445),(1090,986391133402873998),(1093,128656685604951),(1094,3416411),(1097,127008023109774),(1099,14630715485),(1102,126457662914590),(1103,8486484121853924925523),(1105,128656686170142),(1107,11806461178467179749408),(1108,10551929453568162258958),(1110,13824950319),(1112,19647110820264355939139598),(1115,128656686366774),(1116,15704260655),(1118,14631010397),(1120,15503843470),(1123,3383667),(1125,14430101646),(1131,37783211921949166198521888),(1132,37783211921949165929889821),(1134,102816753819802),(1142,86869271273502),(1143,128649974456375),(1144,13651153631026661179442),(1145,13892837530),(1149,83567246254135),(1152,113261911916591),(1153,1666447868389384290),(1157,129207314800782),(1158,96718529974000387191210001),(1167,927808051544481870),(1168,1058466323049865370),(1186,765697708895248445),(1190,3579078226246335963158),(1192,96722736381093845670412320),(1193,102816485294234),(1203,1040449725517127830),(1218,26599578134303431016497166),(1222,4612122915974116999197),(1223,10604478497),(1224,16443408573),(1227,4612122915974116933661),(1232,1053966571511668783),(1234,15975443353523779272733),(1235,12215058489),(1244,130869429999517199419834399),(1246,128657491869786),(1248,106393072887286448926679072),(1250,120407261962397),(1262,15705161824),(1272,15705358460),(1280,15705358432),(1282,129207784661197),(1285,127008090284191),(1287,129207784562893),(1288,127008090284215),(1296,12987052816778924843040),(1300,129206509478086),(1310,1058472920723677391),(1311,15503843473),(1312,13893156879),(1315,14430101649),(1318,571996609764109550677930729494),(1327,1445719259778662482),(1329,15503843487),(1336,15503999119),(1342,127008761061542),(1347,129207784399021),(1349,927828388952268815),(1358,14362542169),(1364,102816753819818),(1366,14430126223),(1372,1053962723422486682),(1374,309521584070576447408052830240),(1392,1058472916629209118),(1394,2398328957001978265617),(1401,927827290380312637),(1402,13893181599),(1406,8043600154838469697559),(1409,113260302041118),(1414,124806650757288),(1434,927840490828922958),(1435,15705358383),(1440,27808651527870649867649046),(1444,11437373169657520111647),(1450,927828391099752463),(1455,10551749296938616569873),(1459,15436726319),(1478,215421213946507966182341214239),(1479,240186664156269352916145717279),(1485,927841584031473721),(1487,1053962166686457949),(1491,10604445729),(1493,927825092632322126),(1498,927827291655610446),(1505,126454440779806),(1508,126454038126616),(1512,15436726368),(1513,15436726396),(1515,12987070831177367224352),(1517,128658296766492),(1518,128658297274458),(1523,15705358542),(1534,128658296782878),(1535,15705358400),(1544,15435563055),(1548,1062975969319846056),(1551,15436021807),(1552,11806735945873540644896),(1571,571996609764109550677863374870),(1574,10671570977),(1578,36574286124867380379582496),(1581,119857371389982),(1586,11879653422),(1589,12765664863547799822362),(1592,113261912113209),(1613,842273747780182166),(1614,26297162157928485549760526),(1621,12618009843414642122777),(1626,259998238514953939953316651042),(1636,100066161795102),(1638,981897974974750798),(1640,15436726392),(1656,11843372698607375024160),(1665,15703998511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb609f85d90275 0x1e01080070052 0x1c00c801f0c6d 0x8401280150206) (w 0x1a00ac29f000f 0x8cc0034019847a 0x8611b8006803f 0x1a012c2d5000d)) (q (w 0x6540034029837e 0xe607480068067 0x1a021c0eb000d 0x3940034047856a) (w 0x16615b800680af 0x1a032c2bb000d 0xaf400340678572 0x1d600a81b880d7))) (q (q (w 0x1a03bc239000d 0xac4003407b8376 0x20e159800680ff 0x1a043c5a7000d) (w 0x75c003408b838a 0x2660ed8006812b 0x1a050c8dd000d 0x10d400340a39552)) (q (w 0x30e3038006815f 0x1a062c45f000d 0x1b9c00340c783fa 0x3660ff800681ab) (w 0x1a03ec01500f9 0x1d6c00340df83ca 0x3960ab800681c7 0x1a073c78b000d)))) (q (q (q (w 0xbe400340e9896e 0x3c64a8800681d7 0x1a079c7a7000d 0x86c00340f58426) (w 0x3ee0ee800681f3 0x1a07eca87000d 0x1f1c00340ff9936 0x42612280068207)) (q (w 0x1a08bc807000d 0x404003411b849a 0x2e00580068203 0x1a08fc953000d) (w 0x9cc00341218d2a 0x4ae14580068247 0x1a08cc119000d 0x50c003412f8536))) (q (q (w 0x1a603480068267 0x1a09cc885000d 0x54121413d835a 0x2ee05d8006827f) (w 0x1a00ac0150055 0xcf4003402b851e 0x50e0948100800f 0x1ba0a2cc65043d)) (q (w 0x19744f88bff0862 0x5140ba8025001a 0x48c09888cb01c2 0x2f9c03382bf0066) (w 0x2362037c0331402 0x2ffc27984310512 0x2f432e89f117b6 0x1bc0a3c0391402))))) (q (q (q (q (w 0x17dc11d406f8066 0xe645f381310896 0x113c037814984ae 0x13cc231406f8066) (w 0x19744f8828907da 0x232c0708bfd017a 0x2f9c098803317fe 0x2f9a0a6c0331402)) (q (w 0x1fc0a680e5028a 0x1be019806f008e 0x114407584d103a9 0x170434d40eb80de) (w 0x16542a982e30dde 0x1544015872a828b 0x175c4e086f90d4a 0x69c06380e1028a))) (q (q (w 0x33401c80f50412 0xae02c806b057e 0x8fc0ba81810339 0x1c4075802b0042) (w 0x62015c06f0246 0x1c6015806f028e 0x752063c44f0291 0x1c40638021047e)) (q (w 0x7d2015c06f0056 0xcc029c13700a6 0xc3425f803c80df 0x9da015c02b00de) (w 0xb64051800b0a06 0x75410c80af00b2 0x2e019817f01d2 0x2c5f381430055)))) (q (q (q (w 0x1484129400b8056 0x4241f0402b8262 0x10409e406f8fb2 0x1c60888115019a) (w 0x97a051c0330031 0x114404a40af8066 0x2341f2806e818f 0x152c41f807117ae)) (q (w 0xa24078858d0b26 0x1be42e8cd10c12 0x14bc2e680070219 0x1bc07080bb0a96) (w 0x1314379400797a6 0x2bc44e80070dfe 0x14c0578bd10016 0x6f446540078066))) (q (q (w 0x214c36b40538056 0x1642c682250402 0xafc029828904a2 0xa2462a88d70366) (w 0x27c4279842317fe 0x6ca029c65d17ba 0x16632e83ed0252 0x165417282090055)) (q (w 0xa245ee8bd70bae 0x19744f88bff00b2 0x1c05e80070016 0x1b409b80071402) (w 0x50c003c00717ce 0x2c22880950057 0x39c03480ee80b3 0x1c005803300b2)))))) (q (q (q (q (q (w 0x1c0158be6800f 0x2e02180a2800f 0xae5f38229000d 0x74a005c0070016) (w 0x31c02cc0630212 0x18c029800480c7 0x18c50080070016 0x18c5f380070016)) (q (w 0x2f9a029c0070016 0x18c0298127045a 0x4f2005c0070016 0x1e8c0f4405380ba) (w 0x10c029802a80c7 0x164003402b800e 0x13a41f6899680b3 0x2f445e9860919a2))) (q (q (w 0x15c0ea820900b2 0x4ac070803300a6 0x11c2f04053800e 0x4ac00981e9089e) (w 0xac029824703a6 0x14c5f380070016 0x140c04c8be68017 0x2c003814300ba)) (q (w 0x1fc4c884ea800f 0x44c2e0822e8017 0x14e2cf80068057 0xa9202cc18f0339) (w 0x1ce433c872b0b9a 0x17645483b90a96 0xcc0038453049d 0x1ab200cc01900db)))) (q (q (q (w 0x88c09b406f8512 0x18a44d3810480e3 0x12f406080cf00fa 0x65c17f80130012) (w 0x174020808b09a6 0x55445b800d0066 0x474099824104c2 0xafc451807b02ea)) (q (w 0x67c070803300ce 0x3c0e04009831e 0x242f6405d825a 0xe041cc800b00ba) (w 0x14c0038ab909ae 0x2600c80670066 0x133401f835d0475 0x63c108819f0922))) (q (q (w 0x9413184ed072e 0x5d2005c07b000e 0xc005803f80ba 0x64033807b000e) (w 0x2772001c0330686 0x18a445b85ed05be 0x9401f400b917a 0x2400180e10016)) (q (w 0xcc0038067057e 0x392001c05300f6 0x26003807f00ba 0x6400480710005) (w 0x47c11f80588007 0x22a001c0070006 0x93c415821109a6 0x277444581588013))))) (q (q (q (q (w 0x22dc2f686290782 0x3400480e10017 0x14c01980030072 0x622004c00700da) (w 0xa041e285530226 0x10455684e304ca 0x81c04583e5077e 0x5d4244849109a6)) (q (w 0x334127805d0422 0xc023808300f6 0x1c03680530066 0x66004800301de) (w 0xf044ee888b0269 0x67c581802b137a 0xcc00180cd031e 0x384004800700a6))) (q (q (w 0x67c09b40038032 0xe0038003031e 0x3c004c4d3032d 0x1c0ea818f036e) (w 0x4c08b40038006 0x1ec2298481004e 0x1c001818d0066 0x85406c8a7c801f)) (q (w 0x3c0ce80f90432 0x3e0038003031a 0x21c081800903f5 0x1c001818d001e) (w 0x4ac09181188007 0xfa004c0070006 0xc13c800700f6 0x18c005400f800e)))) (q (q (q (w 0x5ac0728025001a 0x344007812b01c2 0x3e00180070012 0x15c006859f0015) (w 0x38400480d1001e 0x46c001812b000e 0xa0c13640038006 0xc940874007844e)) (q (w 0x177429387788013 0x13741c084491242 0x163413588c711e2 0x7bc17288b10f92) (w 0x131c3628b67092e 0x1f62005c28909e6 0x1432007c90b0652 0x182c453850b0012))) (q (q (w 0x235a004c2890b1a 0x15cc211852305a2 0x45400380dd0f0e 0x38400787790226) (w 0x2d9c507800b00de 0x214c2a5828908a2 0x1e443d584f30012 0x1e00184c70d8a)) (q (w 0x190c007ca4701c1 0xa009c0451692 0x9601e8019898e 0x16342b5800b03f1) (w 0x4a005c28905ca 0xc5b386ab03ee 0xa24172858d10a6 0xc41fb80748027))))))) (q (q (q (q (q (q (w 0x1f240058165012e 0x152c0098007022a 0x125c00182e50b1a 0x1ea414486ab0d8a) (w 0x1a005c7ab0e62 0xc005820d03e2 0x1e3d487310d56 0x1a005c0970b95)) (q (w 0xc1c58003098e 0x1e0128003166e 0x21dc21180db17ad 0x4e2a585cd0a9a) (w 0x24012c19b05c9 0x1ea427982890a16 0x153c2a587cb0b1a 0x1eac3c886c50226))) (q (q (w 0x9e00380cd0e62 0xbfc007889f0979 0x114321890b06e6 0x13243ab80270082) (w 0x1e00380cd0006 0x1a004c4f30011 0xc5e18003098e 0xc59b80030716)) (q (w 0x3e4568002800f 0x15dc2a5820d0011 0x9e35e8753022a 0x163400480250a15) (w 0x262a7854b0f96 0x11fc20c8af30109 0x1d7c02d82f30672 0xe0452f82e4804b)))) (q (q (q (w 0xf9416783df10d6 0x1d4421184a511ae 0x1d3c29385dd0892 0x125c2328003004a) (w 0x16943af86bd0ea6 0x50408980cd0eba 0x234048865b0012 0x2e6c2d2875d004e)) (q (w 0x13243a986bd0ebe 0x1c2328003001e 0x240a004c00300c2 0xf942ee83df0892) (w 0x9c42868569011a 0x214c46387cb0016 0x31c4172858d0b22 0x1af424b84650e4a))) (q (q (w 0x2e32005c04f0eba 0x2c070872518e2 0x13c2d281f703e2 0x1840018009000e) (w 0x13fc00140098006 0x102a004c0090017 0x108c1f38b41005e 0x1c4498008804f)) (q (w 0x253400a402b8082 0x1e3c3db82870122 0x1e8410b87390f02 0x19aa00ac3e50d9a) (w 0x24457e8661157a 0x95403988fb05de 0x1f441f280151452 0x240018a3d0622))))) (q (q (q (q (w 0x70c3db4015800e 0xbba017c7390352 0xc6c013872b0aa2 0xbc05f8389193a) (w 0x15342fe8765111a 0x22a42a7809d0216 0xc00a84e501c2 0x56004849706be)) (q (w 0x9e020890b0011 0x1ce43c7884d0f6d 0x1cac0768736805f 0x1dfa018c6bb0e52) (w 0x185a019c773109a 0xdc41b9833105fe 0xa245c6403d8082 0xcc1c4803d112e))) (q (q (w 0x2741af802f0062 0x7c401580e1004e 0x125c001801503ee 0x28fc32440158012) (w 0x1ccc47782ee804f 0x23bc5c7402b8986 0x7dc0f888b90e66 0x38404e802b0986)) (q (w 0xc22987f1005f 0x1e0038009002a 0x1f8200ac4e50011 0xf9447686b11992) (w 0x243e886a518b6 0x1ac2018c015000e 0x241af86a501da 0x1a8424b86b30d26)))) (q (q (q (w 0x1c00a86a30062 0x1e00180070b86 0x2600389010005 0x139437b80ed0e09) (w 0xd7c38386b70df2 0x125c01b87d101c2 0xc00380090726 0xa542ba865a800f)) (q (w 0x5d2004c7250502 0x1ac05081870052 0x101a00ac27b04fe 0x5411288f10702) (w 0xc62648002802b 0x31413e847d01f9 0x235c1f2828107c2 0xce27c82cf070a))) (q (q (w 0x14341fc83f50099 0x11a443b87cb05b6 0x45201bc54d0a9e 0x82c106803703e2) (w 0xfe0048576807b 0x5428680a91755 0x16342c888c70f96 0x243ae872505ca)) (q (w 0x1363af875d123e 0x17d4029c00905c9 0x1c94026874d07da 0x7400b40598eba) (w 0x5d40c883170162 0xafc06f8067003e 0x34c42180e1001a 0x33402c874f01da)))))) (q (q (q (q (q (w 0x247c3af8497007a 0x1d4c35e87250eba 0x163402940178006 0x12400b81110a96) (w 0xc01e803f0082 0x247c39286bd0ea6 0x125c018875f0eba 0x945d54017800e)) (q (w 0x2ed200ec75d0a1a 0xb6c062840501be 0x182c30d801d0502 0x1d7448f8015118e) (w 0xc10786390ebe 0x2ed441a40158e4a 0x2cd401480df128a 0xfb432d81af01fe))) (q (q (w 0x2343af87250126 0xcc293886a803b 0x38400a8ccd0e9e 0x1af43a980cd003a) (w 0x18e4046875f0eba 0x563928003041e 0xdc00a81f10225 0x1d4c001820b041a)) (q (w 0x1d7448f87250d7a 0x1fb200ac4970ebe 0x763a683ed0012 0x1d7448f8725009a) (w 0xd200fc0cd002a 0x1940148191022e 0x3b442180e1057e 0x1af4066801f0e9e)))) (q (q (q (w 0x1d7c3ae891f0e4a 0x7e00a808d092e 0x2457983e50c09 0x1c9402680391422) (w 0x74012c75f0eba 0x763ae891f0e4a 0xa0425283e51421 0x3431c80df018a)) (q (w 0x4c42280e116be 0x7c00e874f01da 0x125c00b808d002a 0x1c9435e87530006) (w 0xc43af875d123e 0x1d4400184ff000e 0x360018b670062 0x3600680610005))) (q (q (w 0x4e374832902e1 0x340038a3d02e1 0x11445078012802b 0x4e0068007002a) (w 0x1c00984531341 0x340808003001a 0x13240654007800e 0xa006c0070006)) (q (w 0x764006401396ce 0x1c0018055000e 0xc51f8060801b 0x2f0c0038137001a) (w 0xcd2003c00d0006 0x360568043062e 0x5631c820f0fd9 0x2e6c50581ab07ca))))) (q (q (q (q (w 0x17e200bc5a50eba 0x14431c820f004a 0x1c0018017103e 0x18e2006c007001a) (w 0x19f410789c5029e 0x1d7c2d2898d0fda 0x5e3ae8b9b094a 0x242d281850029)) (q (w 0x1d341f680170156 0x1c3ae88ad001a 0x13243a88b6709fe 0x109416e40098006) (w 0x10c02b874f0cfa 0x343a683ed0012 0x13fc35e87510eba 0x131c00388ad16ce))) (q (q (w 0x2600184c90986 0x3600488f3000d 0x560038a630011 0x269200bc5a1000d) (w 0xfac2e388470136 0xb7463587ab0c3a 0x5c08087690dfe 0x283c212823b0746)) (q (w 0x1b1439887870d12 0x5422887790f22 0x2bd402b8043019a 0x131c26184c9001a) (w 0x3600380090006 0x17c00688c1166d 0x2600380030012 0x2462680570059)))) (q (q (q (w 0x13240794007800e 0x3600180070013 0x560ba84930d09 0x622680fd0002) (w 0x1d4c35e81990cb5 0x13c2ca85530a82 0xf3c4c285bd0096 0x2a7400780010702)) (q (w 0x2b840018ba7134e 0x1c195886f01c2 0x38a007c00316ce 0x3a00bc007089a) (w 0x3600184ff001a 0x143a007c0070655 0x15fc3058271016e 0xbfc65585bd10d2))) (q (q (w 0x761f7844d188e 0x4942f0804700f1 0x113453884030272 0xcac5b3401f800e) (w 0xc27f80070006 0x8ec2488684804b 0x11340218599140a 0x8400a402d800e)) (q (w 0x3f401685e1002b 0x945b38007089a 0x360058003001a 0x17aa012cd030005) (w 0x7dc42d402d83e2 0x92018c2ef03e2 0xce00680070542 0x130c399801d0e55)))))))) (q (q (q (q (q (q (w 0x269c001803301c2 0x3cc37780910e6e 0x195c003800d06be 0x760018c110d36) (w 0x1c2268a711215 0x840d281748067 0xc542f085b50342 0xbba01ac0fd0043)) (q (w 0x199c3808a410122 0xd7c07982a10622 0xde00184c3000e 0x130c33380310e01) (w 0x11340198034807b 0xc01b886f007a 0x341af80f3134e 0xc1468007003a))) (q (q (w 0x2440184033800e 0xc26386ff0cca 0x3cc019801d134e 0x76003800d06be) (w 0xc6003828d0005 0x298c00ecba7003a 0xc6088033801a 0xde60f8002806b)) (q (w 0xf600685a10039 0x13f42ca8cb51841 0x2e462a85d7063a 0x1de4211851317ae) (w 0x1c00186c50f56 0xc263878707e6 0x7401e82af01c2 0xcc4d38035006e)))) (q (q (q (w 0x1c006835f01e6 0x1401980031792 0x341af80f3003a 0xc0198b37000e) (w 0x313402b813a801b 0x4ba006c01d001a 0xe04000401d886e 0x1cdc1f68033930a)) (q (w 0x2b84001872b1516 0xf4201ac0e1000e 0x29344dc82ff0b7a 0x92c04e828907da) (w 0xde003844d0006 0xdc2a88b5505dd 0x2b84001809d006a 0xd600780e1000e))) (q (q (w 0x384003803315c1 0x6c1cc80b28067 0x1bcc1bd86310002 0x20450280350df2) (w 0x34003844d001e 0x3062000c4e50026 0x104c061899105ea 0x12ec06a84ad03c2)) (q (w 0xa5c07d8b0d0052 0x48405285d301c6 0x340038001002e 0x5e00c87308003) (w 0x43401981f70169 0x1d44638875d07da 0x3c070809d0992 0x1c22680010006))))) (q (q (q (q (w 0x8200dc0031202 0x113407e801b0fe2 0x4c00dc001000e 0x2b9452386428043) (w 0xc26387a90512 0x23c1898a288067 0x1c0068033011a 0x6c00180170716)) (q (w 0x7dc09f40218042 0xfb45eb82ef0bae 0x1e1c3bc87ab0512 0xc04e80190f52) (w 0x38400b838b000e 0x4001801b0042 0x1c00180090062 0x8c00880c88003))) (q (q (w 0x742cc823b0baa 0x263c093800d0072 0xec040844d026e 0x1782008c0070002) (w 0x4400a8007089a 0x1c4c7803b01be 0xc02a8001026e 0x29400640118002)) (q (w 0x9ec07b80d6802b 0x1a40148015010e 0x44006800700ee 0x13fc000c001131e) (w 0x41c3e840118006 0xa00ac00d0022 0x9c45c8289005a 0xac0228011004a)))) (q (q (q (w 0xc00a80e1013a 0x400183930002 0x1dec5cf8478802b 0x259c1c088b90986) (w 0xf941b68331014e 0xc00887d10622 0xbc0008015001a 0xc1c980010006)) (q (w 0x40018b370002 0xc00380090062 0x600080030112 0x7a008c09f0795) (w 0x3e0008a63001e 0x9200ac8411219 0xdbc0054019801e 0x762ec800c8037))) (q (q (w 0x3600680430021 0x2e7c32280151441 0x3426188b90f5e 0x6c070800b003a) (w 0xc002800f0032 0x3c04440058002 0x4c002c003000a 0x3600e80008017)) (q (w 0x2432007c005002d 0x190c3bc83ed19e2 0x1bfc3d487870f56 0x168407082af098e) (w 0x140008003001e 0xc59b800b001a 0x131c0a54001800a 0xc002800d0002)))))) (w 0x380030012 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h40 h55 h59 h61 h67 h95 h120 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z1178 u119 119),Z2258,Z3840⟩,⟨(R u1 Z426 1),Z1394,(R (R Z2642 u119 119) u123 123),Z3951⟩,⟨Z701,Z1763,Z2990,Z4045⟩,⟨(R u67 Z949 67),Z2064,Z3589,(R Z4132 u126 126)⟩⟩,⟨⟨Z184,(R u120 Z1224 120),Z2331,Z3876⟩,⟨Z544,Z1453,(R Z2725 u61 61),Z3970⟩,⟨(R (R Z774 u95 95) u111 111),(R u40 (R u34 Z1811 34) 40),Z3318,(R Z4064 u126 126)⟩,⟨(R u82 Z997 82),(R (R Z2115 u73 73) u97 97),Z3639,(R Z4151 u126 126)⟩⟩,⟨⟨Z300,Z1288,(R u40 Z2450 40),Z3911⟩,⟨Z612,Z1501,(R u63 (R u55 Z2820 55) 63),Z3997⟩,⟨Z792,(R (R Z1903 u69 69) u97 97),Z3439,(R Z4085 u112 112)⟩,⟨Z1064,(R u98 Z2160 98),Z3735,Z1064⟩⟩,⟨⟨(R u67 Z345 67),(R u82 Z1331 82),(R u98 (R u82 Z2586 82) 98),(R Z3931 u112 112)⟩,⟨Z637,(R (R Z1629 u31 31) u64 64),(R (R Z2938 u59 59) u61 61),Z4027⟩,⟨(R u18 (R u1 Z840 1) 18),(R u55 (R u40 Z1961 40) 55),Z3498,Z4114⟩,⟨(R u82 Z1113 82),(R (R Z2221 u111 111) u123 123),Z3793,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1182,Z2276,Z3854⟩,⟨Z497,Z1401,Z2647,Z3955⟩,⟨Z713,(R u67 Z1779 67),(R (R Z3092 u59 59) u64 64),(R Z4050 u96 96)⟩,⟨(R u67 Z953 67),Z2076,Z3596,(R Z4136 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),Z1242,Z2337,Z3895⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3974⟩,⟨Z778,(R u98 Z1827 98),Z3327,(R Z4069 u96 96)⟩,⟨(R u82 Z1009 82),(R u34 Z2128 34),Z3651,(R Z4156 u124 124)⟩⟩,⟨⟨Z310,(R u18 Z1299 18),Z2511,(R Z3916 u124 124)⟩,⟨Z616,Z1507,(R u63 (R u55 Z2826 55) 63),Z4011⟩,⟨Z796,(R u34 Z1910 34),Z3458,(R Z4099 u124 124)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2174,Z3745,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z400,Z1344,Z2598,Z3937⟩,⟨Z654,(R u34 (R u1 Z1666 1) 34),(R (R Z2959 u123 123) u125 125),(R Z4032 u124 124)⟩,⟨(R u82 Z906 82),(R u55 Z1974 55),Z3525,Z4118⟩,⟨Z1130,Z2226,Z3800,Z1130⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1196,(R (R Z2302 u47 47) u61 61),Z3861⟩,⟨Z518,Z1411,(R u120 Z2679 120),(R Z3960 u126 126)⟩,⟨(R (R Z747 u31 31) u47 47),Z1789,Z3194,Z4055⟩,⟨(R u67 Z963 67),Z2088,Z3616,Z4141⟩⟩,⟨⟨(R u1 Z211 1),Z1260,Z2345,Z3901⟩,⟨(R u67 Z558 67),Z1478,Z2753,(R Z3979 u124 124)⟩,⟨Z783,Z1852,Z3339,(R Z4073 u96 96)⟩,⟨Z1023,(R u34 Z2137 34),Z3703,(R Z4161 u126 126)⟩⟩,⟨⟨(R u67 Z331 67),(R u18 Z1308 18),(R (R Z2538 u81 81) u97 97),Z3922⟩,⟨Z621,Z1515,(R u128 (R u120 Z2900 120) 128),Z4018⟩,⟨Z808,(R u40 (R u34 Z1918 34) 40),Z3465,(R Z4105 u112 112)⟩,⟨(R u18 Z1082 18),(R (R Z2195 u47 47) u59 59),Z3760,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1366 u31 31) u59 59),(R u55 Z2606 55),Z3941⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 (R Z1729 u2 2) 34),Z2965,Z4036⟩,⟨(R u82 Z912 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3559,(R Z4123 u126 126)⟩,⟨(R u55 Z1139 55),Z2231,Z3817,(R u55 Z1139 55)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u120 Z1212 120),(R (R Z2326 u111 111) u125 125),Z3868⟩,⟨Z525,Z1428,(R u55 Z2701 55),Z3965⟩,⟨Z751,(R u40 (R u34 Z1800 34) 40),(R (R Z3199 u61 61) u64 64),Z4059⟩,⟨(R u18 Z982 18),Z2096,Z3632,Z4147⟩⟩,⟨⟨Z262,Z1274,(R (R Z2376 u112 112) u126 126),Z3906⟩,⟨Z588,(R (R Z1496 u95 95) u125 125),(R u120 Z2782 120),Z3985⟩,⟨Z787,Z1886,Z3417,(R (R Z4078 u96 96) u126 126)⟩,⟨Z1048,(R u98 Z2152 98),Z3719,Z1048⟩⟩,⟨⟨Z335,(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),Z3926⟩,⟨Z631,(R (R Z1552 u96 96) u126 126),Z2922,Z4023⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1938 98),Z3491,Z4109⟩,⟨(R u18 Z1094 18),Z2211,Z3765,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),Z2624,(R Z3946 u96 96)⟩,⟨Z694,(R u98 Z1739 98),Z2972,(R Z4041 u112 112)⟩,⟨Z922,(R u40 Z2016 40),Z3574,Z4127⟩,⟨(R Z1150 u31 31),Z2240,Z3824,(R Z1150 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z1179 u95 95) u119 119),(R (R Z2270 u112 112) u124 124),Z3841⟩,⟨Z459,Z1395,(R Z2643 u119 119),(R Z3952 u112 112)⟩,⟨Z702,(R Z1769 u3 3),Z3001,Z4047⟩,⟨Z950,Z2065,Z3591,(R Z4133 u112 112)⟩⟩,⟨⟨Z185,(R u120 Z1227 120),Z2332,Z3878⟩,⟨Z545,Z1455,Z2732,Z3971⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 (R u34 Z1812 34) 40),Z3321,(R Z4065 u96 96)⟩,⟨(R u82 Z998 82),Z2117,Z3641,(R Z4152 u126 126)⟩⟩,⟨⟨Z302,(R u18 Z1290 18),(R u40 Z2453 40),Z3912⟩,⟨Z613,Z1502,(R u63 (R u55 Z2821 55) 63),(R Z3999 u112 112)⟩,⟨Z793,(R (R Z1904 u69 69) u97 97),Z3445,Z4091⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2163 98),Z3737,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z346,(R u82 Z1332 82),(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨Z643,(R (R Z1630 u31 31) u64 64),Z2946,Z4028⟩,⟨(R u18 Z886 18),(R u55 (R u40 Z1964 40) 55),Z3505,(R Z4115 u112 112)⟩,⟨(R u82 Z1115 82),(R (R Z2222 u111 111) u123 123),Z3794,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1184,(R (R Z2297 u47 47) u61 61),Z3858⟩,⟨Z498,Z1403,Z2655,Z3956⟩,⟨Z720,Z1780,(R (R Z3093 u59 59) u64 64),Z4051⟩,⟨(R u67 Z960 67),Z2077,Z3613,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1248,Z2339,Z3896⟩,⟨(R u67 Z555 67),(R (R Z1471 u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3975⟩,⟨Z780,(R u98 Z1828 98),Z3328,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z1010 82),(R u34 Z2131 34),Z3661,(R Z4157 u126 126)⟩⟩,⟨⟨Z314,(R u18 Z1303 18),Z2513,(R Z3917 u126 126)⟩,⟨Z617,Z1509,(R (R u55 Z2829 55) u56 56),(R Z4013 u124 124)⟩,⟨Z797,(R u34 Z1911 34),Z3460,(R Z4101 u126 126)⟩,⟨Z1076,Z2179,Z3756,Z1076⟩⟩,⟨⟨(R Z401 u104 104),Z1355,(R u55 Z2600 55),(R Z3938 u124 124)⟩,⟨Z660,(R u34 (R u1 Z1668 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4033 u126 126)⟩,⟨(R u82 Z907 82),(R u55 Z1977 55),Z3536,Z4119⟩,⟨(R u55 Z1133 55),Z2228,Z3801,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1199,Z2320,Z3863⟩,⟨Z519,Z1412,(R u120 Z2680 120),Z3961⟩,⟨(R (R Z748 u31 31) u47 47),(R u67 Z1790 67),Z3196,(R Z4056 u112 112)⟩,⟨Z970,Z2089,Z3618,Z4142⟩⟩,⟨⟨(R u1 Z212 1),Z1262,Z2351,Z3902⟩,⟨Z565,Z1481,Z2762,(R Z3980 u126 126)⟩,⟨Z784,Z1875,Z3341,(R Z4074 u96 96)⟩,⟨Z1025,(R u98 Z2145 98),Z3706,(R Z4165 u124 124)⟩⟩,⟨⟨(R u67 Z332 67),(R u82 Z1316 82),(R (R Z2539 u81 81) u97 97),Z3923⟩,⟨Z622,Z1516,(R u128 (R u120 Z2903 120) 128),(R Z4019 u96 96)⟩,⟨Z814,(R u34 Z1922 34),Z3467,Z4106⟩,⟨(R u18 Z1083 18),(R (R Z2196 u47 47) u59 59),Z3762,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1367 u31 31) u59 59),(R u55 Z2607 55),Z3943⟩,⟨Z671,(R u98 Z1735 98),Z2966,Z4038⟩,⟨(R u82 Z914 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3560,(R Z4124 u112 112)⟩,⟨(R u55 Z1142 55),Z2233,Z3820,(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1214,(R (R Z2328 u111 111) u125 125),Z3873⟩,⟨Z528,(R (R Z1442 u96 96) u124 124),(R u55 Z2703 55),(R Z3966 u96 96)⟩,⟨Z752,(R u34 Z1801 34),(R (R Z3200 u61 61) u64 64),Z4060⟩,⟨(R u18 Z983 18),Z2102,Z3633,Z4148⟩⟩,⟨⟨Z287,(R (R Z1282 u73 73) u81 81),(R (R Z2378 u112 112) u126 126),Z3907⟩,⟨Z590,(R (R Z1497 u95 95) u125 125),(R u120 Z2783 120),(R Z3987 u96 96)⟩,⟨Z789,Z1892,Z3432,Z4079⟩,⟨Z1051,(R u98 Z2154 98),Z3722,Z1051⟩⟩,⟨⟨Z336,(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),Z3928⟩,⟨Z632,Z1617,(R (R Z2933 u59 59) u61 61),Z4024⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z3493,Z4111⟩,⟨(R u82 Z1103 82),(R (R Z2217 u111 111) u123 123),Z3769,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),Z2630,Z3947⟩,⟨Z695,(R u98 Z1740 98),Z2977,Z4042⟩,⟨Z926,(R u40 Z2020 40),Z3575,Z4128⟩,⟨Z1158,Z2242,Z3833,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z1180 u95 95) u119 119),(R (R Z2274 u112 112) u124 124),Z3848⟩,⟨(R Z483 u2 2),Z1399,(R (R Z2645 u119 119) u123 123),Z3953⟩,⟨Z704,Z1777,(R (R Z3017 u124 124) u126 126),(R Z4048 u124 124)⟩,⟨(R u67 Z951 67),Z2067,Z3593,(R Z4134 u112 112)⟩⟩,⟨⟨(R Z193 u66 66),Z1235,Z2333,Z3879⟩,⟨(R u67 Z546 67),Z1464,Z2736,(R Z3972 u112 112)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1813 34),Z3324,(R Z4067 u96 96)⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3642,Z4153⟩⟩,⟨⟨Z308,(R u18 Z1293 18),(R (R Z2458 u47 47) u64 64),Z3913⟩,⟨Z614,Z1503,(R u63 (R u55 Z2823 55) 63),Z4005⟩,⟨Z794,Z1905,Z3452,Z4093⟩,⟨(R Z1071 u81 81),Z2166,Z3739,(R Z1071 u81 81)⟩⟩,⟨⟨Z353,Z1337,Z2594,Z3934⟩,⟨Z647,(R (R Z1631 u31 31) u64 64),Z2947,Z4029⟩,⟨(R u18 Z890 18),(R u55 (R u40 Z1968 40) 55),Z3521,Z4116⟩,⟨Z1126,Z2223,Z3795,Z1126⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1187,(R (R Z2299 u47 47) u61 61),Z3859⟩,⟨Z512,Z1404,Z2656,Z3958⟩,⟨Z724,(R u67 Z1781 67),(R (R Z3094 u59 59) u64 64),Z4053⟩,⟨Z961,Z2083,Z3614,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z1251,Z2341,Z3897⟩,⟨(R u67 Z556 67),(R Z1472 u61 61),(R (R Z2750 u119 119) u125 125),Z3976⟩,⟨Z781,(R u98 Z1839 98),Z3333,(R Z4071 u96 96)⟩,⟨(R u82 Z1011 82),(R u34 Z2134 34),Z3670,Z4159⟩⟩,⟨⟨Z315,(R u18 Z1305 18),Z2525,Z3918⟩,⟨Z618,Z1510,(R u128 (R u120 Z2896 120) 128),(R Z4015 u126 126)⟩,⟨Z804,(R u40 (R u34 Z1916 34) 40),Z3462,Z4103⟩,⟨(R u18 Z1077 18),(R (R Z2191 u47 47) u59 59),Z3758,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z1363 u31 31) u59 59),(R u55 Z2601 55),(R Z3939 u126 126)⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 (R u1 Z1669 1) 34),(R (R Z2961 u123 123) u125 125),Z4034⟩,⟨(R u82 Z909 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3546,Z4121⟩,⟨Z1135,Z2229,Z3813,Z1135⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z1205 u56 56),(R (R Z2323 u111 111) u125 125),Z3864⟩,⟨Z522,Z1413,(R Z2697 u124 124),Z3963⟩,⟨(R (R Z749 u31 31) u47 47),(R u67 Z1791 67),Z3197,Z4057⟩,⟨(R u18 Z971 18),Z2091,Z3619,Z4143⟩⟩,⟨⟨(R u1 Z213 1),Z1265,Z2362,(R Z3903 u96 96)⟩,⟨Z571,Z1490,Z2773,Z3981⟩,⟨Z785,Z1880,Z3352,(R Z4076 u96 96)⟩,⟨Z1038,(R u98 Z2148 98),Z3716,(R Z4166 u126 126)⟩⟩,⟨⟨(R u67 Z333 67),(R u82 Z1319 82),(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨Z628,Z1532,(R u120 (R (R Z2908 u104 104) u119 119) 120),Z4020⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1936 98),Z3488,Z4107⟩,⟨(R u18 Z1087 18),Z2198,Z3763,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z414 1),Z1370,(R u55 Z2613 55),Z3944⟩,⟨Z674,(R u98 Z1736 98),Z2968,Z4039⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2010 u111 111) u119 119),Z3561,Z4125⟩,⟨(R u55 Z1145 55),Z2235,Z3821,(R u55 Z1145 55)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R u120 Z1215 120),Z2329,Z3874⟩,⟨Z531,(R (R Z1446 u96 96) u124 124),(R u55 Z2704 55),Z3967⟩,⟨(R Z771 u95 95),(R u34 Z1802 34),(R (R Z3201 u61 61) u64 64),Z4062⟩,⟨(R u18 Z985 18),(R (R Z2112 u73 73) u97 97),Z3635,(R Z4149 u124 124)⟩⟩,⟨⟨Z288,(R (R Z1285 u73 73) u81 81),(R (R Z2379 u112 112) u126 126),Z3908⟩,⟨Z591,(R (R Z1499 u95 95) u125 125),(R u120 Z2795 120),Z3993⟩,⟨Z790,(R (R Z1900 u69 69) u97 97),Z3434,Z4081⟩,⟨Z1053,(R u98 Z2157 98),Z3724,Z1053⟩⟩,⟨⟨(R u67 Z343 67),(R u82 Z1328 82),(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨Z633,Z1618,(R (R Z2934 u59 59) u61 61),(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1955 u104 104),Z3495,(R Z4112 u124 124)⟩,⟨(R u82 Z1107 82),(R Z2218 u111 111),Z3773,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1392 u95 95) u123 123),Z2636,Z3949⟩,⟨Z698,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2978,Z4043⟩,⟨(R Z940 u3 3),(R u40 Z2026 40),Z3578,Z4130⟩,⟨Z1161,Z2243,Z3835,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1181 u95 95) u119 119),(R (R Z2275 u112 112) u124 124),Z3849⟩,⟨(R Z484 u2 2),Z1400,(R (R Z2646 u119 119) u123 123),Z3954⟩,⟨Z705,Z1778,Z3087,(R Z4049 u126 126)⟩,⟨Z952,Z2070,Z3595,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),Z1239,Z2335,Z3881⟩,⟨(R u67 Z547 67),(R (R Z1469 u31 31) u61 61),Z2745,Z3973⟩,⟨Z777,(R u34 Z1815 34),Z3325,(R Z4068 u96 96)⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3644,Z4155⟩⟩,⟨⟨Z309,(R u18 Z1297 18),Z2488,Z3915⟩,⟨Z615,Z1504,(R u63 (R u55 Z2824 55) 63),Z4007⟩,⟨Z795,(R u40 (R u34 Z1906 34) 40),Z3456,Z4097⟩,⟨(R (R Z1072 u69 69) u81 81),Z2170,Z3741,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z396,Z1341,(R u55 Z2595 55),Z3935⟩,⟨Z648,(R u34 (R u1 Z1663 1) 34),Z2958,Z4031⟩,⟨(R u18 (R Z900 u2 2) 18),(R u55 Z1970 55),Z3524,Z4117⟩,⟨Z1129,Z2224,Z3799,Z1129⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1190,(R (R Z2300 u47 47) u61 61),Z3860⟩,⟨Z513,Z1407,(R Z2670 u56 56),(R Z3959 u124 124)⟩,⟨Z735,(R u67 Z1782 67),(R (R Z3096 u59 59) u64 64),Z4054⟩,⟨(R u67 Z962 67),Z2086,Z3615,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),Z1259,Z2343,Z3900⟩,⟨Z557,(R (R Z1473 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z3978⟩,⟨Z782,(R Z1850 u104 104),Z3337,(R Z4072 u96 96)⟩,⟨Z1021,(R u34 Z2135 34),Z3697,(R Z4160 u124 124)⟩⟩,⟨⟨Z320,(R u18 Z1306 18),(R (R Z2537 u81 81) u97 97),Z3919⟩,⟨Z620,Z1513,(R u120 Z2898 120),Z4017⟩,⟨Z805,(R u40 (R u34 Z1917 34) 40),Z3463,Z4104⟩,⟨(R u18 Z1081 18),(R (R Z2193 u47 47) u59 59),Z3759,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z1364 u31 31) u59 59),Z2604,Z3940⟩,⟨(R (R Z666 u69 69) u73 73),(R u34 Z1719 34),(R (R Z2964 u123 123) u125 125),(R Z4035 u96 96)⟩,⟨(R u82 Z910 82),(R (R Z2006 u104 104) u111 111),Z3553,(R Z4122 u124 124)⟩,⟨(R u55 Z1136 55),Z2230,Z3816,(R u55 Z1136 55)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1211,(R (R Z2325 u111 111) u125 125),Z3866⟩,⟨Z524,Z1423,Z2700,Z3964⟩,⟨(R (R Z750 u31 31) u47 47),(R u67 Z1792 67),(R (R Z3198 u61 61) u64 64),Z4058⟩,⟨(R u18 Z981 18),Z2093,Z3620,Z4144⟩⟩,⟨⟨Z249,Z1268,Z2364,Z3904⟩,⟨Z575,(R (R Z1495 u95 95) u125 125),(R Z2776 u56 56),Z3983⟩,⟨Z786,Z1881,Z3412,(R (R Z4077 u96 96) u124 124)⟩,⟨Z1046,(R u98 Z2151 98),Z3718,(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨Z334,(R u82 Z1322 82),(R u34 (R u18 Z2557 18) 34),(R Z3925 u96 96)⟩,⟨Z630,Z1534,Z2912,Z4022⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1937 98),Z3489,Z4108⟩,⟨(R u18 Z1089 18),Z2200,Z3764,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1388 u95 95),Z2623,Z3945⟩,⟨Z690,(R u98 Z1737 98),Z2969,Z4040⟩,⟨Z917,(R u40 Z2013 40),Z3572,Z4126⟩,⟨(R u55 Z1148 55),Z2239,Z3823,(R u55 Z1148 55)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u120 Z1218 120),Z2330,Z3875⟩,⟨(R u67 Z543 67),Z1447,Z2710,Z3969⟩,⟨(R (R Z773 u95 95) u111 111),(R u40 (R u34 Z1810 34) 40),Z3317,(R Z4063 u124 124)⟩,⟨(R u18 Z986 18),(R (R Z2114 u73 73) u97 97),Z3637,(R Z4150 u124 124)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z1286 u73 73) u81 81),(R u40 Z2446 40),(R Z3909 u112 112)⟩,⟨Z609,Z1500,(R u63 (R u55 Z2817 55) 63),Z3995⟩,⟨Z791,(R (R Z1901 u69 69) u97 97),Z3437,Z4083⟩,⟨Z1058,(R u98 Z2158 98),Z3733,Z1058⟩⟩,⟨⟨(R u67 Z344 67),(R u82 Z1329 82),(R u98 (R u82 Z2583 82) 98),Z3930⟩,⟨Z634,(R (R Z1628 u31 31) u64 64),(R (R Z2935 u59 59) u61 61),Z4026⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,Z3496,(R Z4113 u126 126)⟩,⟨(R u82 Z1109 82),(R (R Z2219 u111 111) u123 123),Z3774,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3950⟩,⟨Z700,Z1746,Z2989,Z4044⟩,⟨Z948,(R u40 Z2029 40),Z3579,(R Z4131 u124 124)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2253,Z3837,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
