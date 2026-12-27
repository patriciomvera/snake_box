import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 15369175064) (lf 548875) (lf 548875)) (lf 434221) (lf 696393) (lf 132507057627309)) (node (node (lf 43432789811215) (lf 16107462768) (lf 43432789811215) (lf 43432789811215)) (lf 15906218155) (lf 7583948817) (lf 9150688575524852891828)) (node (node (lf 30238650327047) (lf 639043) (lf 30238650327047) (lf 30238650327047)) (lf 133603213631667) (lf 16711950489) (lf 3326245)) (node (node (lf 103914386137229) (lf 133056611369066) (lf 103914386137229) (lf 103914386137229)) (lf 1414163272303001626) (lf 1089999767986790562) (lf 3342691))) (node (node (node (lf 4764917767) (lf 119857237147676) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 1646665) (lf 7584194665)) (node (node (lf 3288473609) (lf 126455514972206) (lf 3288473609) (lf 3288473609)) (lf 97318524510375) (lf 133604958691475) (lf 1711436585663037500)) (node (node (lf 7896026205551422750854) (lf 15704342606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16443154611) (lf 120960977551514) (lf 3506487)) (node (lf 720663361889681550) (lf 33539064438813) (lf 128108608643239) (lf 3309941))) (node (node (node (lf 900812294652502150) (lf 10603839518) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879653543) (lf 129207314784459) (lf 1666395641519816754)) (node (node (lf 5570224147) (lf 128655075131446) (lf 5570224147) (lf 5570224147)) (lf 35737416572945) (lf 16443416787) (lf 3227907)) (node (node (lf 32437539397651) (lf 14630559834) (lf 32437539397651) (lf 32437539397651)) (lf 100617327796375) (lf 123709890978005) (lf 3195205)) (node (lf 53328528777233) (lf 139101174472861) (lf 136905372803241) (lf 3383707))) (node (node (node (lf 11476885643) (lf 12482723875) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 13758980237) (lf 68727597867061)) (node (node (lf 10182981059645284720658) (lf 133053390143546) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 132503030800529) (lf 118211661586583) (lf 3490073)) (node (node (lf 120409073901723) (lf 15436914790) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 9298167940976811344076) (lf 3359067)) (node (lf 123708011454621) (lf 1581121) (lf 129758144512170) (lf 128652524994576)))) (node (node (node (node (lf 1335431) (lf 133051108442136) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 1876169) (lf 925803)) (node (node (lf 25840603750407) (lf 16912449571) (lf 25840603750407) (lf 25840603750407)) (lf 15906349229) (lf 63227757764691) (lf 206716307144808)) (node (node (lf 100615582834835) (lf 827459) (lf 100615582834835) (lf 100615582834835)) (lf 8929061901273753084066) (lf 1117010369560772760) (lf 3244331)) (node (node (lf 8117288054694580748428) (lf 136355548954736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685107371) (lf 958565) (lf 3309929))) (node (node (node (lf 11208302727) (lf 128653330300956) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 860233) (lf 7584161841)) (node (node (lf 97316510998665) (lf 136351119769646) (lf 97316510998665) (lf 97316510998665)) (lf 11879702671) (lf 133605361344659) (lf 139104664527037)) (node (node (lf 10330428900450345598984) (lf 16912449614) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16443220149) (lf 53332555817037) (lf 3440955)) (node (lf 35736342749213) (lf 35738221912093) (lf 127558852591782) (lf 3408249))) (node (node (node (lf 2885804043) (lf 10604027934) (lf 2885804043) (lf 2885804043)) (lf 12416589993) (lf 119860459298954) (lf 134706483716275)) (node (node (lf 10403094675) (lf 138550679928886) (lf 10403094675) (lf 10403094675)) (lf 97318524526737) (lf 1745045) (lf 3350935)) (node (node (lf 32437673615371) (lf 131956025983066) (lf 32437673615371) (lf 32437673615371)) (lf 35737953558581) (lf 139103053766869) (lf 3342661)) (node (lf 53330676293657) (lf 9298023808194401697964) (lf 9150666052578913616040) (lf 10939924496))) (node (node (node (lf 86321394720907) (lf 639011) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 1062970472097464460) (lf 139104933028083)) (node (node (lf 117108525670547) (lf 12885540928) (lf 117108525670547) (lf 117108525670547)) (lf 32439284441139) (lf 14430150809) (lf 3391773)) (node (node (lf 8043618172539944263818) (lf 16108003440) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 136901614297241) (lf 9298154428528259072156) (lf 3539291)) (node (lf 123708011454609) (lf 1441187618913452064) (lf 129207784521898) (lf 138548129792016)))) (node (node (node (node (lf 89070240874630) (lf 10940022812) (lf 89070240874630) (lf 89070240874630)) (lf 1482925) (lf 1630279) (lf 876647)) (node (node (lf 87420906365067) (lf 105564793733166) (lf 87420906365067) (lf 87420906365067)) (lf 26941189349415) (lf 63228026183699) (lf 1693419988130267192)) (node (node (lf 118207768879239) (lf 16643981379) (lf 118207768879239) (lf 118207768879239)) (lf 3825639475) (lf 1558296054712647706) (lf 3211569)) (node (node (lf 8117414157133615890572) (lf 138555109113976) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12550758555) (lf 2007269) (lf 3309933))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 3288670247) (lf 15638012103) (lf 132506990739632)) (node (node (lf 792713258540826760) (lf 12214362166) (lf 792713258540826760) (lf 792713258540826760)) (lf 1450033) (lf 1089990970819895442) (lf 139104597409980)) (node (node (lf 101715094446217) (lf 15369683030) (lf 101715094446217) (lf 101715094446217)) (lf 31339772796951) (lf 68725718605901) (lf 3350935)) (node (lf 53328528793625) (lf 106115557187741) (lf 108807751488355205487820872) (lf 3539321))) (node (node (node (lf 5033517067) (lf 131951999451166) (lf 5033517067) (lf 5033517067)) (lf 15637749897) (lf 630859) (lf 134156727763122)) (node (node (lf 12013723795) (lf 117660227125306) (lf 12013723795) (lf 12013723795)) (lf 106114751783057) (lf 1761367) (lf 3383707)) (node (node (lf 87421711769747) (lf 15033213024) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023607) (lf 139103053766813) (lf 3162451)) (node (lf 123705863954585) (lf 1581215) (lf 59930564976683) (lf 105562780467216))) (node (node (node (lf 112710479126669) (lf 14630469667) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 5302214727) (lf 139104664576181)) (node (node (lf 954862087519248530) (lf 12885729344) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225878470707) (lf 16711868617) (lf 3440927)) (node (node (lf 85837127663781805736280084) (lf 16912449637) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288604825) (lf 193520556802080) (lf 3408225)) (node (lf 417827) (lf 12953460897) (lf 139104396091627) (lf 100065759117336)))) (node (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 127007083520135) (lf 843823)) (node (node (lf 783713206178758790) (lf 119858445107246) (lf 783713206178758790) (lf 783713206178758790)) (lf 3154468903) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 118208171532423) (lf 15033172046) (lf 118208171532423) (lf 118208171532423)) (lf 4094074901) (lf 121510733439131) (lf 3309875)) (node (lf 1288047087694594070) (lf 35738222026805) (lf 6913024071) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 100066161770526) (lf 40134926082057) (lf 40134926082057)) (lf 3288670217) (lf 15638012041) (lf 132506990739632)) (node (node (lf 1812111379) (lf 123157516910646) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 6241820693) (lf 1139544861982818492)) (node (node (lf 6789122479188201341064) (lf 133055269191766) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396146674501828630) (lf 68725987057741) (lf 3506497)) (node (lf 18143888220177) (lf 106115557138589) (lf 132506789404841) (lf 3391869))) (node (node (node (lf 13624254603) (lf 11677319203) (lf 13624254603) (lf 13624254603)) (lf 90068884478223274941366282) (lf 893005) (lf 68727597867123)) (node (node (lf 14161436819) (lf 15369453626) (lf 14161436819) (lf 14161436819)) (lf 132504104607917) (lf 1540278906820018198) (lf 3227925)) (node (node (lf 120407060603019) (lf 131956428636256) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023593) (lf 123709890863261) (lf 3408215)) (node (lf 106113677893785) (lf 1499311) (lf 130307900334283) (lf 119856431841296))) (node (node (node (lf 1171471) (lf 15436374118) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 6510207049) (lf 136905641074869)) (node (node (lf 47830836387863) (lf 131954281152576) (lf 47830836387863) (lf 47830836387863)) (lf 92487031319405306755432466) (lf 15101239449) (lf 3195173)) (node (node (lf 103914386186389) (lf 133056342933606) (lf 103914386186389) (lf 103914386186389)) (lf 9150449853405433594024) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 1466531) (lf 614467) (lf 139104127639725) (lf 10201186328))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 11953940565911115726914) (lf 139104127393965)) (node (node (lf 43433863553039) (lf 16241680498) (lf 43433863553039) (lf 43433863553039)) (lf 12685025453) (lf 6510157841) (lf 9298262528114529304756)) (node (node (lf 47830836371463) (lf 14362001475) (lf 47830836371463) (lf 47830836371463)) (lf 133602945163411) (lf 16711753881) (lf 3162407)) (node (node (lf 121508719730837) (lf 136355146301546) (lf 121508719730837) (lf 121508719730837)) (lf 1414163272302936090) (lf 827491) (lf 3178857))) (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 598087) (lf 925805)) (node (node (lf 79724190736521) (lf 128654538260526) (lf 79724190736521) (lf 79724190736521)) (lf 11879702699) (lf 133605361377491) (lf 1711436585662906428)) (node (node (lf 1253401) (lf 16107044942) (lf 1253401) (lf 1253401)) (lf 12685090997) (lf 120410617757850) (lf 3522871)) (node (lf 1318945) (lf 68723570860077) (lf 128108608413863) (lf 3342709))) (node (node (node (lf 1138699) (lf 117658348077086) (lf 1138699) (lf 1138699)) (lf 12416524455) (lf 120410282221707) (lf 1666395641519685682)) (node (node (lf 3422773267) (lf 131953610063926) (lf 3422773267) (lf 3422773267)) (lf 62126769446953) (lf 14295916693) (lf 3260675)) (node (node (lf 32437539397643) (lf 15369715802) (lf 32437539397643) (lf 32437539397643)) (lf 12282290327) (lf 123709890977997) (lf 3227973)) (node (lf 53330676293661) (lf 139100905971869) (lf 132506789159081) (lf 83572547584016))) (node (node (node (lf 13624369291) (lf 12483584058) (lf 13624369291) (lf 13624369291)) (lf 129204361715851) (lf 15906611405) (lf 112434528969722038816768052)) (node (node (lf 10182981059645553156114) (lf 136351925076026) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607889) (lf 118211594469526) (lf 3522841)) (node (node (lf 120409073868947) (lf 15704342629) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 8265136760400524181660) (lf 3391835)) (node (lf 106113677861009) (lf 35738222010417) (lf 1062978719843958954) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 1745101) (lf 925799)) (node (node (lf 43432789794823) (lf 16912769148) (lf 43432789794823) (lf 43432789794823)) (lf 15906218125) (lf 63228026200147) (lf 1693419988130267192)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 8929061900174174208146) (lf 1117015867118911640) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 138554572243056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648939) (lf 1876195) (lf 3342697))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 598025) (lf 925745)) (node (node (lf 97317584773261) (lf 138550143057966) (lf 97317584773261) (lf 97317584773261)) (lf 11745452199) (lf 1089990970954121427) (lf 139104664395965)) (node (node (lf 84122774184073) (lf 119861129461846) (lf 84122774184073) (lf 84122774184073)) (lf 16443154581) (lf 68725987057755) (lf 3506491)) (node (lf 53328528793629) (lf 68723839311917) (lf 127008761233574) (lf 3424633))) (node (node (node (lf 5033287691) (lf 15369224222) (lf 5033287691) (lf 5033287691)) (lf 11879653513) (lf 128656552321162) (lf 134706483585203)) (node (node (lf 12013707411) (lf 105565599039546) (lf 12013707411) (lf 12013707411)) (lf 132503030849709) (lf 16443482325) (lf 3449251)) (node (node (lf 50029859659787) (lf 133055537627226) (lf 50029859659787) (lf 50029859659787)) (lf 66524279136309) (lf 121510733455517) (lf 3211591)) (node (lf 53330676293649) (lf 1581243) (lf 1925227) (lf 95667175669776))) (node (node (node (lf 95118293049483) (lf 1335374) (lf 95118293049483) (lf 95118293049483)) (lf 3288703019) (lf 647243) (lf 136905641320661)) (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (lf 63225610018867) (lf 15101255881) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 16242221170) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 106115288703129) (lf 9298167940976408625308) (lf 3244381)) (node (lf 1335331) (lf 1441187618913386528) (lf 1941613) (lf 85772107743256)))) (node (node (node (node (lf 1105927) (lf 95667980976156) (lf 1105927) (lf 1105927)) (lf 1876141) (lf 47834058006599) (lf 876623)) (node (node (lf 96216999387275) (lf 11677491246) (lf 96216999387275) (lf 96216999387275)) (lf 3288719403) (lf 102157552558725185994768402) (lf 16712114409)) (node (node (lf 118209782161559) (lf 16912449603) (lf 118209782161559) (lf 118209782161559)) (lf 4094074931) (lf 1558296054712582170) (lf 3244337)) (node (lf 1302559) (lf 102816351084699) (lf 1892455) (lf 3285391))) (node (node (node (lf 11208417415) (lf 10603487262) (lf 11208417415) (lf 11208417415)) (lf 3825541159) (lf 13490512009) (lf 132506990739632)) (node (node (lf 792721505079378060) (lf 12214452278) (lf 792721505079378060) (lf 792721505079378060)) (lf 35737416622125) (lf 1744981) (lf 139104597278908)) (node (node (lf 10268876937) (lf 126458199326806) (lf 10268876937) (lf 10268876937)) (lf 30239992635415) (lf 68725718605853) (lf 3375425)) (node (lf 35736342749201) (lf 139100906021045) (lf 108807456308923179341512744) (lf 3187075))) (node (node (node (lf 9597722763) (lf 133051511095326) (lf 9597722763) (lf 9597722763)) (lf 8560118009301034123400) (lf 6241755211) (lf 1099011914909499570)) (node (node (lf 14161207443) (lf 119859250413626) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 188022327492678) (lf 3211535)) (node (node (lf 87421711769739) (lf 15369764960) (lf 87421711769739) (lf 87421711769739)) (lf 66524279136297) (lf 139103322218709) (lf 3277139)) (node (lf 123705863954577) (lf 1532087) (lf 7181459531) (lf 9664225296))) (node (node (node (lf 774704907479523466) (lf 14631067738) (lf 774704907479523466) (lf 774704907479523466)) (lf 4094042157) (lf 5302214671) (lf 134706483601589)) (node (node (lf 1237015) (lf 15369502784) (lf 1237015) (lf 1237015)) (lf 63225610002451) (lf 14430052505) (lf 3490079)) (node (node (lf 85837127663781805736280076) (lf 16913309820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136902151184553) (lf 15101304993) (lf 3440993)) (node (lf 811043) (lf 106115557171377) (lf 132507057873101) (lf 102264782405656)))) (node (node (node (node (lf 2617368583) (lf 10469531676) (lf 2617368583) (lf 2617368583)) (lf 30239724216359) (lf 127008023044231) (lf 647215)) (node (node (lf 1187857) (lf 123156980039726) (lf 1187857) (lf 1187857)) (lf 3154468879) (lf 118211795902611) (lf 2072701)) (node (node (lf 118209782210711) (lf 827470) (lf 118209782210711) (lf 118209782210711)) (lf 12416622771) (lf 120960977617098) (lf 3359031)) (node (lf 1288047087694594062) (lf 35738222026797) (lf 6913024039) (lf 3424627))) (node (node (node (lf 84122371432583) (lf 102265185058846) (lf 84122371432583) (lf 84122371432583)) (lf 7046832169) (lf 1663051) (lf 1990771)) (node (node (lf 3422724115) (lf 12214640694) (lf 3422724115) (lf 3422724115)) (lf 62125695688721) (lf 7852433429) (lf 3162371)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 1396146674501730326) (lf 53332555702301) (lf 3522881)) (node (lf 35736342732825) (lf 139101174472885) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 10403045515) (lf 11678277678) (lf 10403045515) (lf 10403045515)) (lf 129204361732267) (lf 7315628109) (lf 66528306159701)) (node (node (lf 7748434236364146507923) (lf 126456320278586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 14430134471) (lf 3277077)) (node (node (lf 120409073885339) (lf 133055940280416) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023577) (lf 139103322218653) (lf 3424599)) (node (lf 123705863938201) (lf 1499295) (lf 130307900137643) (lf 123154966773776))) (node (node (node (lf 17043571204107) (lf 15704342563) (lf 17043571204107) (lf 17043571204107)) (lf 7315234829) (lf 7583948873) (lf 139104664330421)) (node (node (lf 47832447000599) (lf 133053792796736) (lf 47832447000599) (lf 47832447000599)) (lf 133602945179827) (lf 16711852185) (lf 3227941)) (node (node (lf 103914386186381) (lf 136354877866086) (lf 103914386186381) (lf 103914386186381)) (lf 1531963) (lf 133606435250403) (lf 3162467)) (node (lf 1859747) (lf 680003) (lf 130307900154029) (lf 117657945423896))))) (node (node (node (node (node (lf 1138823) (lf 128653061865496) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 1679561) (lf 9298226494919463764140)) (node (node (lf 25840603750411) (lf 16643981347) (lf 25840603750411) (lf 25840603750411)) (lf 15906250925) (lf 7584096273) (lf 9298276040562678857908)) (node (node (lf 47832447049751) (lf 14630469699) (lf 47832447049751) (lf 47832447049751)) (lf 133603213598867) (lf 1117015867253227720) (lf 3309863)) (node (node (lf 121508719730829) (lf 138554169589866) (lf 121508719730829) (lf 121508719730829)) (lf 1414162721943142426) (lf 860261) (lf 3211625))) (node (node (node (lf 9597689991) (lf 15369207836) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 7047028807) (lf 7584194609)) (node (node (lf 97316511015053) (lf 131953073193006) (lf 97316511015053) (lf 97316511015053)) (lf 11879702695) (lf 120410953375891) (lf 1711436585126035516)) (node (node (lf 10330428900450345598996) (lf 16241279054) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16443187381) (lf 1810525) (lf 3359035)) (node (lf 18144022470681) (lf 68723570860061) (lf 127558852821190) (lf 3252619))) (node (node (node (lf 1006739467) (lf 119857371365406) (lf 1006739467) (lf 1006739467)) (lf 11342766217) (lf 129206375243915) (lf 1666395090623021106)) (node (node (lf 5570256915) (lf 133053121708086) (lf 5570256915) (lf 5570256915)) (lf 62126769446929) (lf 1810645) (lf 3293443)) (node (node (lf 50031738724379) (lf 126458467762266) (lf 50031738724379) (lf 50031738724379)) (lf 828762948696850582) (lf 139103322218715) (lf 3260741)) (node (lf 35736342700049) (lf 139100905906333) (lf 8855486620552901755048) (lf 85771570872336))) (node (node (node (lf 13624500363) (lf 12885426211) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 14832738445) (lf 112434676543674628493180980)) (node (node (lf 86321931657363) (lf 138550948364346) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 15101255893) (lf 3244315)) (node (node (lf 6862900449933387776138) (lf 15705350250) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 101717107875993) (lf 9298167940976811344028) (lf 3440987)) (node (lf 123705863905425) (lf 11806208974138999439392) (lf 129758144315562) (lf 133050571571216)))) (node (node (node (node (lf 1335435) (lf 138548666662936) (lf 1335435) (lf 1335435)) (lf 1482921) (lf 1876173) (lf 925775)) (node (node (lf 43433863667727) (lf 100067235512366) (lf 43433863667727) (lf 43433863667727)) (lf 8707709976289488486540) (lf 63228026216531) (lf 206716307144760)) (node (node (lf 87421443301511) (lf 15704342595) (lf 87421443301511) (lf 87421443301511)) (lf 8929061901273685835922) (lf 1794139) (lf 3326251)) (node (node (lf 8117414157133615939724) (lf 136355683172466) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550824107) (lf 1908965) (lf 3178861))) (node (node (node (lf 10134610055) (lf 133051376877596) (lf 10134610055) (lf 10134610055)) (lf 6715398561535624495238) (lf 7047028745) (lf 132507057856689)) (node (node (lf 6493974569610265067656) (lf 102266795671606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745452175) (lf 981902380739747986) (lf 139104127525053)) (node (node (lf 101715094462613) (lf 123159664394326) (lf 101715094462613) (lf 101715094462613)) (lf 9002857885867424759956) (lf 53332555816989) (lf 3522875)) (node (lf 18144022437905) (lf 68723839311901) (lf 1908841) (lf 3449251))) (node (node (node (lf 2885902347) (lf 126454441230366) (lf 2885902347) (lf 2885902347)) (lf 15637815465) (lf 128657491845258) (lf 134156727894226)) (node (node (lf 14161191059) (lf 12482797626) (lf 14161191059) (lf 14161191059)) (lf 97318524493969) (lf 14832803989) (lf 3514795)) (node (node (lf 50031738740763) (lf 136354072559706) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 139103053766861) (lf 3342663)) (node (lf 88521357631633) (lf 1581239) (lf 7315742795) (lf 100065222246416))) (node (node (node (lf 112710479093899) (lf 14362001443) (lf 112710479093899) (lf 112710479093899)) (lf 4094009387) (lf 647239) (lf 136905641320629)) (node (node (lf 117108525703317) (lf 119859653066816) (lf 117108525703317) (lf 117108525703317)) (lf 63225878454323) (lf 16711950551) (lf 3359007)) (node (node (lf 8043618172539877081226) (lf 16643981413) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136902151184565) (lf 1843297) (lf 3318163)) (node (lf 319523) (lf 1441187618644951072) (lf 68726792233005) (lf 86871619387416)))) (node (node (node (node (lf 1006706695) (lf 100066027552796) (lf 1006706695) (lf 1006706695)) (lf 1876149) (lf 98531217785703672605851654) (lf 876591)) (node (node (lf 87420906365063) (lf 11677581358) (lf 87420906365063) (lf 87420906365063)) (lf 3288719399) (lf 102158438020455122562727954) (lf 136905641238713)) (node (node (lf 118208171532435) (lf 14362001486) (lf 118208171532435) (lf 118208171532435)) (lf 7852171315) (lf 1558295504352788506) (lf 3162419)) (node (lf 18144022454295) (lf 846779546229620890) (lf 7047274595) (lf 3309935))) (node (node (node (lf 13355901063) (lf 10940039198) (lf 13355901063) (lf 13355901063)) (lf 7046766631) (lf 1908937) (lf 16175169712)) (node (node (lf 792721505079378056) (lf 117659958689846) (lf 792721505079378056) (lf 792721505079378056)) (lf 35737416622121) (lf 6241820755) (lf 139104060407996)) (node (node (lf 12416393365) (lf 128657222615126) (lf 12416393365) (lf 12416393365)) (lf 11437233557518980268054) (lf 68725987057749) (lf 3408193)) (node (lf 53328528793617) (lf 139100906021037) (lf 136905372803303) (lf 3219847))) (node (node (node (lf 10403029131) (lf 136350046027806) (lf 10403029131) (lf 10403029131)) (lf 1400875) (lf 7315497035) (lf 133605831098546)) (node (node (lf 12013756563) (lf 123157785346106) (lf 12013756563) (lf 12013756563)) (lf 132503030849681) (lf 188022327492630) (lf 3244303)) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136281) (lf 123709890928797) (lf 3342675)) (node (lf 123708011454623) (lf 1532079) (lf 7181459499) (lf 9664315408))) (node (node (node (lf 918828891648401546) (lf 15033172003) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702989) (lf 5302181903) (lf 139104933028053)) (node (node (lf 17044108140563) (lf 126456722931776) (lf 17044108140563) (lf 17044108140563)) (lf 92484965266054652776169490) (lf 16711868569) (lf 3522847)) (node (node (lf 88521223397517) (lf 128658296356966) (lf 88521223397517) (lf 88521223397517)) (lf 136901614182553) (lf 15101296800) (lf 3490145)) (node (lf 1368227) (lf 869298094524989600) (lf 132507057873069) (lf 105563317338136)))) (node (node (node (node (lf 4764852231) (lf 10469621788) (lf 4764852231) (lf 4764852231)) (lf 30239724199943) (lf 117661167575174) (lf 13503521123394619293742)) (node (node (lf 9346855575561) (lf 11677769774) (lf 9346855575561) (lf 9346855575561)) (lf 3154436111) (lf 133605361361107) (lf 68727329235005)) (node (node (lf 118209782145159) (lf 1876046) (lf 118209782145159) (lf 118209782145159)) (lf 12685058227) (lf 990912328639266970) (lf 3408183)) (node (lf 1288047087694561294) (lf 35738222026781) (lf 6912794663) (lf 3506547))) (node (node (node (lf 92919001391241) (lf 105563719991326) (lf 92919001391241) (lf 92919001391241)) (lf 7046897705) (lf 58829979639883) (lf 64329148424243)) (node (node (lf 1812127763) (lf 15369420854) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 1745107) (lf 3187075)) (node (node (lf 32437673631771) (lf 138552827412566) (lf 32437673631771) (lf 32437673631771)) (lf 1396146124410372118) (lf 68725987057693) (lf 3547567)) (node (lf 53328528777241) (lf 106115557073053) (lf 136904835915945) (lf 3441021))) (node (node (node (lf 11476787339) (lf 12214255651) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 14832738507) (lf 66528306159669)) (node (node (lf 29139004497941) (lf 128655343566906) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 14430134423) (lf 3375385)) (node (node (lf 120407194820755) (lf 136354475212896) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 139103053717661) (lf 3490135)) (node (lf 106113677893777) (lf 1433759) (lf 129207851638955) (lf 15369109520))) (node (node (node (lf 17043571204103) (lf 15704809578) (lf 17043571204103) (lf 17043571204103)) (lf 11879686315) (lf 7584096335) (lf 9298276040563618513108)) (node (node (lf 30238650327059) (lf 136352327729216) (lf 30238650327059) (lf 30238650327059)) (lf 133603213615283) (lf 16711950537) (lf 3260709)) (node (node (lf 121506572230797) (lf 138553901154406) (lf 121506572230797) (lf 121506572230797)) (lf 32439015923739) (lf 1053968771944571042) (lf 3260771)) (node (lf 368675) (lf 811075) (lf 139104396091597) (lf 119856968712216))))) (node (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 1745097) (lf 9298240007367613317292)) (node (node (lf 43432789794827) (lf 16644333688) (lf 43432789794827) (lf 43432789794827)) (lf 12684992653) (lf 1728595) (lf 2039929)) (node (node (lf 87421443301523) (lf 15033172035) (lf 87421443301523) (lf 87421443301523)) (lf 6863008549520194945170) (lf 1008923978503880856) (lf 3424553)) (node (node (lf 6936696433977169445004) (lf 133057014022256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685107379) (lf 893029) (lf 3228009))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 4899528713) (lf 925801)) (node (node (lf 97316511015049) (lf 133052584837166) (lf 97316511015049) (lf 97316511015049)) (lf 97318524477583) (lf 133605092909203) (lf 139104664527069)) (node (node (lf 10330428896601853558792) (lf 16643981390) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12685058197) (lf 53332555817045) (lf 3391803)) (node (lf 18144022470673) (lf 68723839311925) (lf 127558852821158) (lf 3375481))) (node (node (node (lf 1812062219) (lf 123155906297886) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 129207314768011) (lf 134706483716307)) (node (node (lf 5570453523) (lf 136351656640566) (lf 5570453523) (lf 5570453523)) (lf 91882494582086001678942224) (lf 2007253) (lf 3326211)) (node (node (lf 32437673615379) (lf 128657491050586) (lf 32437673615379) (lf 32437673615379)) (lf 1515577) (lf 123709890977949) (lf 3293509)) (node (lf 53328528744465) (lf 7084401006900703232156) (lf 9150634525732254580904) (lf 86871082516496))) (node (node (node (lf 1155085) (lf 12886237248) (lf 1155085) (lf 1155085)) (lf 6862972516324592599178) (lf 15906480269) (lf 112434676557187076642734132)) (node (node (lf 117108257235091) (lf 12885450816) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 16711868629) (lf 3375389)) (node (node (lf 8043618172539944263826) (lf 16107044965) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 136901614297257) (lf 9298167940976811278492) (lf 3490139)) (node (lf 123708011454617) (lf 1441187618913452080) (lf 1062978719843958954) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 86871887822876) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 125358554317000) (lf 925743)) (node (node (lf 81605370723237347941498886) (lf 102266258800686) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1433647) (lf 63227757748243) (lf 206716307046456)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 1558296054712647754) (lf 3359023)) (node (node (lf 8117414155484147122316) (lf 138554706460786) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12550824091) (lf 1941733) (lf 3244397))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 1646791) (lf 16175169768)) (node (node (lf 720655664502898824) (lf 105565330604086) (lf 720655664502898824) (lf 720655664502898824)) (lf 792729753094504590) (lf 1089988771796639890) (lf 139104597410012)) (node (node (lf 101715094462601) (lf 14362124374) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 68725718605909) (lf 3277117)) (node (lf 35736342749209) (lf 95509714816837451367415836) (lf 66528037642343) (lf 3506553))) (node (node (node (lf 5033385995) (lf 128653464518686) (lf 5033385995) (lf 5033385995)) (lf 15637881001) (lf 1679437) (lf 134156727894194)) (node (node (lf 10403111059) (lf 12482887738) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 16443416725) (lf 3547567)) (node (node (lf 85232590957988797898440714) (lf 138553095848026) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953558553) (lf 121510733389981) (lf 3342667)) (node (lf 123705863954589) (lf 1581231) (lf 7315742763) (lf 102264245534736))) (node (node (node (lf 95118293082253) (lf 14362632278) (lf 95118293082253) (lf 95118293082253)) (lf 3020251149) (lf 647183) (lf 139104664576213)) (node (node (lf 954862087250813074) (lf 123158187999296) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284424723) (lf 15101255833) (lf 3408159)) (node (node (lf 1286173) (lf 16644874360) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 6510321697) (lf 3375457)) (node (lf 352291) (lf 12953559201) (lf 110016382146554406048989228) (lf 95667712540696)))) (node (node (node (node (lf 2617319431) (lf 102265050841116) (lf 2617319431) (lf 2617319431)) (lf 1026919682631073954) (lf 127008023060679) (lf 843855)) (node (node (lf 96216999387271) (lf 117659421818926) (lf 96216999387271) (lf 96216999387271)) (lf 3288719375) (lf 120410953392339) (lf 16712114361)) (node (node (lf 118209782145171) (lf 14630469710) (lf 118209782145171) (lf 118209782145171)) (lf 4094107701) (lf 121510733439179) (lf 3277107)) (node (lf 17044242358287) (lf 1548349) (lf 7047274535) (lf 3359091))) (node (node (node (lf 13356032135) (lf 95668115193886) (lf 13356032135) (lf 13356032135)) (lf 3825606697) (lf 1646729) (lf 16175136944)) (node (node (lf 792721505079361672) (lf 119858981978166) (lf 792721505079361672) (lf 792721505079361672)) (lf 35737416622097) (lf 7852433491) (lf 1139544861982818492)) (node (node (lf 12416393353) (lf 131955757547606) (lf 12416393353) (lf 12416393353)) (lf 1396146674501828646) (lf 53332555767837) (lf 3440961)) (node (lf 53330676293663) (lf 139100906021021) (lf 132506789404873) (lf 3375485))) (node (node (node (lf 11476770955) (lf 138549069316126) (lf 11476770955) (lf 11476770955)) (lf 58827831894059) (lf 761933) (lf 2007157)) (node (node (lf 14161240211) (lf 12483076154) (lf 14161240211) (lf 14161240211)) (lf 106114751766673) (lf 188022327394326) (lf 3178773)) (node (node (lf 120407060603027) (lf 128657893703776) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 139103322218701) (lf 3359063)) (node (lf 88521223381137) (lf 1532063) (lf 7181262891) (lf 117657408552976))) (node (node (node (lf 918828892453707914) (lf 15033720928) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315267629) (lf 6510207053) (lf 139104933028021)) (node (node (lf 30238650343447) (lf 128655746220096) (lf 30238650343447) (lf 30238650343447)) (lf 92487031301390908245950482) (lf 16711950549) (lf 3178789)) (node (node (lf 121506840682651) (lf 131956831289446) (lf 121506840682651) (lf 121506840682651)) (lf 7084382990303170461848) (lf 1859683) (lf 3514795)) (node (lf 1400995) (lf 581699) (lf 139104127639757) (lf 10201096216)))) (node (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 88859811084653856798556166) (lf 126457260597382) (lf 1974385)) (node (node (lf 3288473615) (lf 15369355310) (lf 3288473615) (lf 3288473615)) (lf 11142049619144025096206) (lf 120410819158163) (lf 1711436585663037532)) (node (node (lf 6715326495144419672198) (lf 15435874382) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170901) (lf 120960977617050) (lf 3424567)) (node (lf 1288046537603203086) (lf 68723839311931) (lf 128108608643271) (lf 3539315))) (node (node (node (lf 110511187435657) (lf 10603749406) (lf 110511187435657) (lf 110511187435657)) (lf 89464347826477860678582280) (lf 99740291179273090748661770) (lf 1666395641519816786)) (node (node (lf 3422740499) (lf 126456051843126) (lf 3422740499) (lf 3422740499)) (lf 62126769446957) (lf 14832804051) (lf 3195139)) (node (node (lf 50029859676187) (lf 123159932829786) (lf 50029859676187) (lf 50029859676187)) (lf 12282388647) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 35736342732817) (lf 139101174472877) (lf 136905372803273) (lf 3539325))) (node (node (node (lf 13624270987) (lf 12215148598) (lf 13624270987) (lf 13624270987)) (lf 129204227498123) (lf 15906480331) (lf 68727597867093)) (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 14430036119) (lf 3424537)) (node (node (lf 120407194820747) (lf 138553498501216) (lf 120407194820747) (lf 120407194820747)) (lf 101717107974297) (lf 139103053652125) (lf 3539287)) (node (lf 123705863938193) (lf 864793395251757214) (lf 129758144512202) (lf 126453501706256))) (node (node (node (lf 25840603766799) (lf 16107044899) (lf 25840603766799) (lf 25840603766799)) (lf 12684992683) (lf 6510206993) (lf 9298276040563618513076)) (node (node (lf 47830836371475) (lf 138551351017536) (lf 47830836371475) (lf 47830836371475)) (lf 133602810945683) (lf 15101141145) (lf 3309861)) (node (node (lf 103914654638221) (lf 131957099724906) (lf 103914654638221) (lf 103914654638221)) (lf 1414163272303001642) (lf 1089997568963535010) (lf 3309923)) (node (lf 368681) (lf 630857) (lf 139104396091565) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaee15d82c51121 0xaec3e582b90fa1 0x182c306891e8577 0x25dc30788a09327) (w 0x182c30c88a4932b 0x1f043764995932a 0x6644cbc7330ddb 0x266e3e087329333)) (q (w 0x1cea4cec14d0331 0x267e1f6873b8d9e 0x1bcc1f686cd0e71 0x268e3d687aa9343) (w 0xfb434589a58e6e 0x26a60a688d4934f 0x103a4d5c57b0b49 0x1f0438749ad89e6))) (q (q (w 0x1eac3d687728e1f 0x26be376876e8f57 0x1c924d8c7c10f4d 0x1db437f49b38f82) (w 0x26d620182030e8e 0x1c6a4dbc9a507d9 0x91c2e449b19362 0x1bd636786f49373)) (q (w 0x4144ce49bb8336 0x20aa4dfc1b7137b 0x98441d49c1873a 0x5340cd49c3906e) (w 0x6dc0d987da938b 0x7e41828010938f 0x1c563d987149393 0xf9a4e5c351066d)))) (q (q (q (w 0xc9434249cd873e 0x6c407b819c939f 0x274e18d830693a3 0xdfc4eac9b30e65) (w 0x275e0db839f07d2 0x23b4477854511fd 0x276e2f8862e93b3 0x15d236cc7a50db1)) (q (w 0x89c2d349dd83ce 0x2786334865093bf 0x278e1f589970339 0x27963dc87bb0ee1) (w 0x279e1e883cf106d 0x1eda4f4c1db108d 0x1ddc3ba49eb8da2 0x1c7a4f6c7390eeb))) (q (q (w 0x1eec39a46cb8d96 0x27be1f5871f8f72 0x1dbc4f8c7c10ec1 0x27d6366872a93e7) (w 0x1bbc393c7bb0e4d 0x27d64fa876693ef 0x1eda439c8730021 0x222c00849f993e2)) (q (w 0x219e433801093f7 0x4243bc8770021 0x155c2ba486390c6 0x13fc27c840f13fb) (w 0x155c2a9840e93ff 0x26b627489ac9403 0x1ac2501c5450ae9 0x8542c78591078e))))) (q (q (q (q (w 0x2c0b34a058426 0x1f0438d416782d2 0x281e4d8833a82d3 0x1cca504c9a50d19) (w 0x283619d8a0b82d2 0x1c82507c2e70701 0x16443574a118d9a 0x1eb43ad4a138b1e)) (q (w 0x135c50ac6f10eb7 0x28663e08756942f 0x1b2c3784a1b8f4e 0x287e0678120943b) (w 0x24ea42fc85f0021 0x288647588b506a2 0x1ee2511c54d081d 0x1b343794a258f76))) (q (q (w 0x1bce4cd87568d9b 0x22e4477835112b9 0x24c443782168eaf 0x289e39f840290df) (w 0x28a62c785910d61 0x222e4b9888b042d 0x28ae428860d1081 0x28b630786190b65)) (q (w 0x23e4517c60d11d1 0x80c36487009463 0x1c064f683ea8d93 0x193a130c2610bc9) (w 0x15ec2f049ed8cd2 0x28d63dd87629467 0x16d44994a378eb2 0x17f431a4a39926e)))) (q (q (q (w 0x8842dc85a89477 0x22842da88a4947b 0x13340c180f0947f 0x285c0ce40f1864e) (w 0x21020c1c837112e 0x213a266c84d0c2e 0x20c2520c8410c26 0x22aa521c39f073a)) (q (w 0x2612522c813075a 0x23a2523c829075a 0x292e4488a498c36 0x42526c9a10339) (w 0x185c4994a4f90b6 0x21ac0084a51922a 0x162c2c8864c90d7 0x904123863694a7))) (q (q (w 0x213409e882694ab 0x164434c4a5791b6 0x10d431b4a598b1a 0x25fc30a88a494b7) (w 0x183c30488a294bb 0x17942c04a5d94ba 0x18544ab4a5f80c6 0xa242f24a619136)) (q (w 0x16b431b4a6384fe 0xe9412b838294cb 0x1e6e3d6879a94cf 0x1f043cb4a698e52) (w 0x1e9c532868a94d7 0x1a8c38f83e894db 0x29c624b840e94df 0x29ce3cc87bb0e39)))))) (q (q (q (q (q (w 0x24da4f5c9eb0f2d 0x163c3024a75890a 0x29e60b487b694ef 0x1aea53dc9d50701) (w 0xc37b8a7d8f66 0x16b43454a7f8406 0x196e32d868c9503 0x1e62541c65910a9)) (q (w 0xac431a47998f76 0x1b443cb8640950b 0x2a1e2f5862e8f2f 0x2a264c1835111ed) (w 0xa541ca8310ad 0xce235dc6bd0d76 0x18da35ec6d10e36 0x196432146d185a6))) (q (q (w 0x2a2e0ae88768e37 0x2a361a783511015 0xfa4547c9d50705 0x238c12b88a89523) (w 0x22341a888909527 0x2a5e1a788ac952b 0x1a32367c6cf0e59 0x162c2bf472d86aa)) (q (w 0x26cc3db457f83f6 0x18403185e89533 0x17402f85e89537 0x2a7e1a883ec953b) (w 0x1782550c4851245 0x195c3204aa38be2 0x17c43574aa58d62 0x2aa61a8883c954f)))) (q (q (q (w 0x1912555ca750fad 0x15245114aad85e2 0x2abe26386809447 0x1aba558ca0b0671) (w 0xe02559c6b50652 0xb740564ab585e2 0x2ae62db862e956f 0x1d4255dc4cb0d69)) (q (w 0x2af639f87518f66 0x23f255fc6591251 0x12f42074ac186aa 0x2b1625185229587) (w 0x103a563c5430a41 0x150c28d4ac98a86 0x2b361d288189597 0x138a503ca070d15))) (q (q (w 0x103a567c033006e 0x9342e34ad1898a 0x103a569c62f0c6a 0x15d256ac4e509d6) (w 0x131428f4ad7839e 0x13f42074ad9881e 0x2b76217840e95b7 0x147a56fc5eb1509)) (q (w 0x15045644ae188ba 0xc53e873e9593 0xca4342473f8806 0x8140084a7d8d56) (w 0x2b8e26386ae840b 0x1fba572c4bd0a35 0x15f2573c88d069e 0x10bc20e457d8b16))))) (q (q (q (q (w 0x1c06380857095d3 0x15962b2840b0acd 0x19322b3c4811149 0x127428f8aeb8996) (w 0x2bbe2a286b295db 0x15c2578c42f09c5 0x2b8429149af935e 0x2bce07c819895c3)) (q (w 0x66a57ac7bb0ddd 0xe7c0d9838113ee 0x2be60f4857495ef 0x112a57dc57b0c99) (w 0x2bf628f851b00c6 0x2bfe19c8a1d0339 0xfa2580c3ad07d1 0x118c3024b039412))) (q (q (w 0x16b432b86888c0b 0x2c1e16f8630960b 0x2c2601584330081 0x1d8a585c5b50c6d) (w 0x13e4207476395ea 0xac45324af589fe 0xfb4586c68f14cb 0x13dc56d4b0f86b6)) (q (w 0x18bc142860495b7 0x4f40cc46058c6e 0x103c24b84489623 0x1f0c0d387ea9627) (w 0x2cc0128040962b 0x14ac2894025816e 0x14444f98570962f 0x1b1c398874e9633)))) (q (q (q (w 0x177a58dc003087e 0x28443ae4b1d8bee 0x2c7e31b88a49423 0x66450eca1d0671) (w 0x135450a819c9643 0x2c9623e88a49647 0x285e0828a170331 0x88c593c5b90b4d)) (q (w 0xe5c0c788129653 0x2cae34f86a10a66 0x100a596c7710ae1 0xec09c47498e92) (w 0x181c1128b26965f 0xdc2d34b27842e 0x1c7e38f86a49663 0x223a599c9e71121))) (q (q (w 0x2cde4488b35873e 0x1d7259cc6171141 0x9944e4475d8eee 0x228430b88949677) (w 0xc1c0058266967b 0x2d061eb8836967f 0x2d0e3bc873b1601 0x1c8a5a2c47d1129)) (q (w 0xf5c59b47238e7a 0x224259bc83713ce 0xe941c04b47873e 0x2d2e1c982669693) (w 0x16925a6c1a30ae9 0x1c8c19e4b4f883a 0x2d4e263864c96a3 0x26525aacb3d0af6))))))) (q (q (q (q (q (q (w 0x227c5aa840f0be6 0x2d2e0308b4a96af 0xdc1118b3b167d 0x1a142de85a50b4e) (w 0x19542f48321042e 0x17ec5ab857b0c9a 0x2d54207845f0bee 0x226a59fc89f10b6)) (q (w 0x6625abc8a5168a 0x2d144524b59820a 0x1d1c3b687a0968b 0x1352332c4030cca) (w 0x2d763b98b5b8eb6 0x19b420785fb042d 0x99c2f44b5f8982 0x16f411185a696c3))) (q (q (w 0x19b417d864e96c7 0x17a45a5852096cb 0x103c22f84630bf6 0x2d3a5a5c57b093a) (w 0x2d7c25685bd000e 0x2cf42bd885b0982 0x227c59f84ed0a1a 0x2d7e25e84ac969f)) (q (w 0x14345a7864f01b2 0x226c2768b3d0af6 0x99a5a2cb3f168a 0x17a429080610722) (w 0x103c22f84630bf6 0x216c5a28899093a 0x2cf42bd8b3f113e 0x1d0e3a184028723)))) (q (q (q (w 0x2d162d380370839 0x26e42d54b4f8b4a 0x195c59549b98b4a 0x36406688ab0c9e) (w 0x17dc231846701ae 0x17ac44f840f095a 0x143459e857b167e 0x2d9e26d8b3e9657)) (q (w 0x1ee43dd875909a5 0x104459f84871656 0x15ec4dc8b67112e 0x12f41c88b3d113e) (w 0x172459847b9967e 0x1a14030820d0022 0x118c32785e90a42 0x103c5a5845f0bee))) (q (q (w 0x1ee444c849d0952 0x227c42d83911372 0xe4659e857b167e 0x16aa3dcc44916c1) (w 0x1ee4002841d045a 0x16e410b82fb05fa 0x1304327857b169e 0x17cc207849d0932)) (q (w 0x227c42d83910bea 0xe4659e857b167e 0x2a541aa81e70fdd 0x53459b47b9911a) (w 0x2cc633486ae9657 0x2cfe447814d0709 0x2b2a5a5c3d7111d 0x195c3514acb8882))))) (q (q (q (q (w 0x2d9e0a6851296c3 0x1a123a3c7470805 0x2da632686550642 0x2cce0d881c91665) (w 0x223255ecabd0805 0xb8c3e54b6b87a6 0x2db60db81b51122 0x1d9a5b7c5ad0c5d)) (q (w 0x2d044474b718eee 0x1d864cd87609683 0x2cfa4cdc1050671 0x2cfe1738255071a) (w 0x2cfc4478b3706fd 0x2cfe1738255071a 0x2d0609f81451681 0x15c25b9c5490d5d))) (q (q (w 0x1942244b439686 0xfa25bac5e10bbe 0x2de63478b77934a 0x2dee33785530d5d) (w 0x149429586af1155 0x2dfe082888c96fb 0x15d25c0cb6d0c69 0x70c5bc4b83898a)) (q (w 0x18c25bcc891152a 0x28043574b858b5a 0xe2c13f8266970f 0x13b43498b4e9713) (w 0x117435a8b691717 0x193444f8b53081e 0x19542ef80651712 0xe4459e8a330af6)))) (q (q (q (w 0x16b43444b5390b6 0x1a8c5958b16971b 0x1f043bb87b70ece 0x2cfc44787250e56) (w 0x1ad4455852b071a 0x103c220845d1132 0x227c5a9889b16aa 0x2e2421d864d0cae)) (q (w 0x15ec32a85df00ca 0x216c1c88b3d1466 0x1d9e2da862e8e4b 0x204a3e0c0810335) (w 0x15f242dc5111682 0x7e4185457d83f6 0x8b60fa822c8617 0x1a0233ec5910cf9))) (q (q (w 0x164434146818b22 0x16060fd85808d07 0xc32133c1f704cd 0x164433f430d83f2) (w 0xc260fc83088cff 0x273a183c1f9060d 0x164434249cf8b22 0x17162c685c48d0b)) (q (w 0x181a2e4c58d0b91 0x16342e346078b1e 0x274e0fc89d28b8f 0x29f2557c591155d) (w 0x7e45c44a7d8996 0x9660f782589657 0x16ca2d8c5850b61 0xfe421f45b38b0a)))))) (q (q (q (q (q (w 0x199e2c48666887f 0xbe2331c5890cc5 0x7c417b42f983e2 0xbd60f882f485ef) (w 0x12522f7c5870bdd 0xfec249449587f6 0x7b60f6821e8927 0x15e210fc3f70829)) (q (w 0x1614516441583e6 0xfe61fc8b1a8af3 0x2c9a516c1fb14bd 0x1b140014a5f8012) (w 0x1b1e36380028d8b 0xa35fc6bf0005 0x1b0c00146c18d82 0x1b0e37b82028007))) (q (q (w 0x80a37bc6f90405 0x1bf410146f98df6 0x80e37f82028df7 0x100a11fc707047d) (w 0x1d1420146fd8e82 0x18763ca861c8807 0x1b7a374c7bb0dd1 0x1eb411f46df8f5a)) (q (w 0x1b863bb86e0847f 0x1b8a375c7770dd5 0x1ecc3bd46e38e7a 0x1c0e3d987028dff) (w 0x1bda35fc7b50d7d 0x1ed437e46f78f6a 0x1c1e3d287868dfb 0x1be2360c7a50d81)))) (q (q (q (w 0x1e943a146f98f4a 0x1d063c9877c8e7b 0x1bea001c7930005 0x1e4c20146fb8f26) (w 0x1b163b686c48807 0x1c323a1c76d0e8d 0x1cc4363470d8e62 0x7d60fa80108d8f)) (q (w 0x42104c2090021 0x7ac00841fb83f6 0x7de0fb801083d7 0x420fcc1f90021) (w 0x20d40084207840e 0x1d1643c80108e63 0x423a3c8830021 0x2044008476d9102))) (q (q (w 0x1dee44380108eef 0x423bec87d0021 0x2410b40118f92 0x3600682168013) (w 0x1052007c00f042d 0x160210bc58307fa 0x164453e44158b16 0x1e1e0308a2c8b03)) (q (w 0x216a3c9c58f14bd 0x99a3cac5250ab2 0x8ac18347a585b2 0x99c2d582110f5b) (w 0x7e41c684ad0836 0x2d044dd47b381b2 0x20dc40987b10102 0x7440ed86890f96))))) (q (q (q (q (w 0x2d3c28485ad03ca 0x1ed645481a3112a 0xfc434589b71121 0x8ac31a87b90562) (w 0x16942d589b90b5a 0x1ed425384db03ee 0x193c32b8b8b1152 0x1942ba81a30f66)) (q (w 0x110444c845d0816 0x227c3928a331586 0x2cf41c8857b0bbe 0x7e420d84ac8f6b) (w 0x1c9c1c047bb81b2 0x82c2e386368f93 0x2d22408ca77050a 0x46c4464835828a))) (q (q (w 0x3400481f88237 0x21e62ac857490b7 0x2c0243ec39d07d1 0x364327488186b6) (w 0x118c31a4883895a 0x26de2fe8b86910f 0x2b4a4ddc35b07d9 0xf6c41b4a2d8bfa)) (q (w 0x29f61ed888c94bf 0x135407c80fb106e 0x2c6e36287189587 0x1352593c39f0701) (w 0xe0259ec68d1436 0x2d261ce8b3f827a 0x2d623e4c7c90ddd 0x12fc5754b53827e)))) (q (q (q (w 0x193c260865495d7 0x2e265a0851296ab 0x1ed45c5c6131145 0x18dc1428a768f6b) (w 0x1ed444a4b8f8c5e 0x40c07f86c68f6b 0x27e428940ff833a 0xe9429981450d4a)) (q (w 0x46e08d88369723 0x12b238fc71f07d5 0x77c2ba4b9381a6 0xf4c59a4b958ab2) (w 0xfb44d2868e966b 0x18bc15885ad172f 0x245274b998c6a 0x19425cdc00d001e))) (q (q (w 0x2e7e1738b9d890e 0x2bca5d0c5fd14b9 0x7843f78813027e 0x18ba5d1c1a303ce) (w 0x16d43024b05960a 0x17ac158871e8c0b 0x1c7e2da862f0c6e 0x2dfa5adcb5b0de1)) (q (w 0x22925bfc9e7079a 0x56c4474ba58c5e 0xfa44098ba7873e 0x55441b4ba99602) (w 0x2ea40dd81af1026 0xf344464bab86b6 0x2ebe20d84e2975b 0x14425d8c5eb0d3d)))))))) (q (q (q (q (q (q (q (w 0x17ac5ba49f993f2 0x1edc31f869f0aee 0x14443b289f10f36 0x2cf607d8b3c9767) (w 0x22525dac89f15a1 0x14425dbc8a50c1a 0x27e43514bb98ec6 0x46a4fcc3a5028a)) (q (w 0x20d423982f1033e 0x1bd436789f10a26 0x51435187bf0f6e 0x3cc32c888f074a) (w 0x20d431e85108237 0x265c1f44bbb8d46 0x135437983ec977b 0x1fbc41b835b01f2))) (q (q (w 0x76c0e782bb1122 0x1bce0d181df03c2 0x3dc5dfc2f11641 0x1fbc44687b9111e) (w 0x79c4f383cd0796 0x27bc35147b98346 0x27be32c8533075a 0x181a5e0c3b70d65)) (q (w 0x2f162f48bc38502 0x79439d88810fdd 0x27bc35182bb0f7e 0x19644488533075a) (w 0x3e45ad42bb8346 0x75441b848d1746 0x15d2440c1e70fde 0xd5459e49ef976a)))) (q (q (q (w 0x1ccc50c8ac2967b 0xd6c359839707d2 0x220415d88911156 0x123437988130346) (w 0x225c3f789ef114a 0x103c27284f9098e 0x229c4548bb5113e 0x6b459142bb8f6a)) (q (w 0x2cd444646f381f2 0xd6c32c8b3d1606 0x2cd62f88b8a9587 0x2dd25adc8ab0d5e) (w 0x1d0c3c84ba38be2 0x4fc3dc4bc78bde 0x7840ea8813106e 0x2f2e3c285b29793))) (q (q (w 0x2b0c5ad4bcd8dee 0x134c2cc863e96b7 0x22445ad88948b33 0x225c3f7848d1102) (w 0x68c27284f9098e 0x227c20782bb13de 0x1ed445388a9176a 0xce431e868c8577)) (q (w 0x1bce04086f29103 0x79c0ea87ef106e 0x4ec3dc857483ab 0xd6c5048baa8f73) (w 0x22ac32c87b91122 0x1ee628f8afd154e 0x1bb44d18733161d 0x1ee45db49ef8de2))))) (q (q (q (q (w 0x12f427c84c70fde 0x227c20782bb1132 0x1ed445388a9176a 0x46e299811a8577) (w 0x27e227cc45507f1 0x57452749f98a66 0x28943504b5b82be 0x227c27b840e9757)) (q (w 0x4ec28f4bcf8576 0x2f4e33a86ae97a3 0x2eee29981451775 0x2f5609f85330a21) (w 0x1fba5ebc3290d69 0x77c0ed87cb0de6 0x2f6619486808de7 0x1a225edc60d1149))) (q (q (w 0x2dbe3b289a316de 0x118c32c8bdb0f2a 0xf5c0cf88368f2b 0x1ec4079811b0dea) (w 0x167c239868909c6 0x18bc2ef85130b5a 0x22944518b4116de 0x185c30686131142)) (q (w 0x1e54243848d112e 0x118c22e85591026 0x22542ba86590a4a 0x46e3da88a7179e) (w 0x143c3bf852f0e85 0x18fc2388413042e 0x1e9c50c8a6b09a6 0x2b4c2d685930d12)))) (q (q (q (w 0x172c2f98b6f0c5e 0x104e2468659089e 0x1ad208dc11b1151 0x2f3a3cac6af17b2) (w 0x226408d88ab13fa 0x27f622e85de8237 0x18ba5a0c89f1735 0x2e6e1e28b410b72)) (q (w 0x17f45be86b50ce2 0x2df629688130a4a 0x2d025ecc1c30e01 0x18bc55385b90ce2) (w 0x178422e825d15a6 0xe4444f8b750bbe 0x1d6c23684d297bb 0x11ac2874bdf8eca))) (q (q (w 0x19ec5cd4bdf97be 0x17c455387950d6a 0x185c30988a11146 0x2f8611e85b29737) (w 0x103a5f1c48d17bd 0x1ad45f2c55d0abe 0x2fa62cf862e97cf 0x121c2ef843b0a1d)) (q (w 0x1ad25f5c7250af6 0x99c5f6c6350506 0x17842ef844508ba 0x15ec1c88b7517ba) (w 0x184c45088a51146 0x229c44a86170c1a 0x2fbe59a88aa97bb 0xd12571c4c515c5)))))) (q (q (q (q (q (w 0xc741dd8b790226 0x2e22089c3970646 0x1ac432b846b16de 0x2de4089850496f3) (w 0x9f42d685b91682 0x179431a862f0b42 0x157c22e88130bbe 0x2b8c20787950a16)) (q (w 0x185c30988a11146 0x226c44f863b17de 0x2d02089c8ab1152 0x44c5ee45a185b6) (w 0x22645ab88ab112a 0x2cd457187948227 0x44c2928bdd0c76 0x44e455889516ae))) (q (q (w 0x17ba59ac1c907d1 0x2d5e34f86a304f2 0x16925bcc78f0bdd 0x2f7620b8b898b6e) (w 0x1a2434f85ad150d 0x2fbe2438510950f 0x15b431785b70225 0x229428688ab0be2)) (q (w 0x228c30b88a108fa 0x1bf45e541138c26 0x1a24346848b047a 0x1ef44f889a30a1e) (w 0x122c2874bcb8f6e 0x17ac3c78b6f0e7a 0x11dc5e5869f16ae 0x184c30b846b08f2)))) (q (q (q (w 0x224c44e81130cb2 0x44e23e88a51152 0x204a5b7c2170c81 0x14ac29688ab1736) (w 0x11f445281130a4a 0x15ec5ee41138c76 0xe445e5cb391737 0x2fc630988a3114e)) (q (w 0x18da5f9c4310c5d 0xa40574bf585c6 0x68c2d587cb005e 0x293c2b8841b08fe) (w 0x28d422284610ee2 0x22842bd8beb0bbe 0x1264253840f0c2e 0x229c5f8889f0e4a))) (q (q (w 0x2f2c23e88a50226 0x44c23e88a5114e 0x15ec5b44bcb9716 0xe442038b3917d7) (w 0x44c453889f0be2 0x2f7c243847d114a 0x2fc65c58bcb112e 0x2dd430b857b1141)) (q (w 0x229c2868725080a 0x2fc45c58bdf090e 0x2f2e0898bcb112e 0x19325efc57b0bbd) (w 0x2e8a5f8c66f0932 0x2df430988a30af6 0x2294453850d1142 0x14ac455811308fa))))) (q (q (q (q (w 0x16a2089c6171796 0x19c43274b7d882e 0x2fde5bf88909797 0x2c164548b050d5d) (w 0xc3c1d483590405 0x22445a083eb07da 0x227415882e305c2 0x30424a435990b2)) (q (w 0x26aa1d4c4d309ae 0x148224ac3910b6e 0x2fcc4d54bf982aa 0x11045a0840f0b72) (w 0x2f7c13f83290cde 0x17c435a86af1466 0x111c2904bfb913e 0x293c5ffc15917fb))) (q (q (w 0x101c20c8b690952 0x15ec44f8391092a 0x300630988a317f6 0x11b423c8abd0751) (w 0x103c24e87248753 0x10645274abd913e 0x16dc5b489ab0952 0x1942208abd080e)) (q (w 0x204c6008a3317be 0x15ec5fd88ab0a7a 0x184c4518525113e 0x1f2c16d83589807) (w 0x14fc23f856f0c6a 0x227439e87430ed6 0x1cec23c84571126 0x22ac2f88b050f62)))) (q (q (q (w 0x1a321acc5251152 0xbd2582c68917c2 0x22441cf83ed0662 0x2f8618982b105c6) (w 0xcc45bf8b4705e9 0x2ea428f4b478626 0x121c2478b4717ee 0x11b42b784d309ae)) (q (w 0x2eb44484b478a4a 0x19045a386a096ff 0x1cec50c8a6b144a 0x2c143d887a70f52) (w 0x1e143bf8719042e 0x224c44e86fd0e86 0x17ac32c85390c3e 0x229c44b84790c26))) (q (q (w 0x226460183591152 0x185c45086131146 0x2f843204b478226 0x1e9c39d8a6b07d6) (w 0x1a2410b88910f62 0x123c3bf871905c6 0x1d0c3e585ad0562 0x18bc31a84d309ae)) (q (w 0x11b423c847f0ade 0x14e43098893113a 0x22a445388970cb2 0x228c44c8c0306b2) (w 0x44c30b88a10c26 0x1e14582448f968e 0x1e9c23c856f8dfa 0x14e432c848f1432))))))) (q (q (q (q (q (q (w 0x227460188a706b2 0x228430f88a91126 0x226430988a30c2e 0x2fec3ca43598226) (w 0x12cc29a88ab0be2 0x228430988a306b2 0x149408988990c2e 0x1cf43b5853e86b3)) (q (w 0xd661ac8b24891f 0x190431f80c70925 0x15bc3d38a6b018f 0x14fe51387510cb2) (w 0x1c662518b9b0e49 0x1d0c29f877f042d 0x17cc22085de8a7f 0x106c56785a88ea3))) (q (q (w 0x147c2238157149e 0x11e429f476b8a36 0x1344449889d0a72 0x184c4518719114e) (w 0x185c450860d114a 0x131c3ca453f9132 0x14fa3c2c5f1154e 0x1c643c288ab0a6a)) (q (w 0x184c45088a51146 0x226445486170c1a 0xd661ac85250226 0x2ba29fc3b90019) (w 0x1e144514acf88c2 0x1e163068613114a 0x1e3c3d48a2516ad 0x1cf632c873d0ade)))) (q (q (q (w 0x2d5c58287070f1d 0x286451287a70e0f 0x1cf424484d30eb2 0x185c236847908ee) (w 0x168239ec6590c26 0x276c31a87cb0b72 0x2a9c3ca867b08fe 0x228c39e88ab0be2)) (q (w 0x227430b86131142 0x18ec45288a91126 0x16861ac847d112e 0x2d1e51185b713b5) (w 0x1cf445088a31156 0x227444f86170c26 0x44c44c88a91126 0xd6423e88a5112e))) (q (q (w 0x286c1d445a18b42 0x11dc23c86170ade 0x8f4364878a8adf 0x1a345828279062e) (w 0x1e9c34f86a30d12 0x134c3ac8a19144a 0x15bc2598beb090e 0x8f623c846d0c2e)) (q (w 0x1941c682db04cd 0x12ce5198bdf0c6a 0x1a9440981ab166d 0xd6425985eb1802) (w 0x184c4518bfb1156 0x44c44c86171142 0x1d6c51287730ae2 0x197c32783a90eb2))))) (q (q (q (q (w 0x11fc3e5823d0cae 0x224c44e889f08ee 0x15ec44b88a910b2 0x184c4518bfb1156) (w 0x229c1ac847d114a 0x226430b88a10b42 0x110455e423d8226 0x26ac24a85b717be)) (q (w 0x17405787ca8753 0x293c23f81a300ae 0x1dcc21984190ae2 0x2f7c2f4875b0722) (w 0x121c254851709a6 0x2fca02ec4110af6 0x1745f587250be2 0x15ec1d4823d15d6))) (q (q (w 0x185c30988a11146 0x11f44528897113e 0x22642d088a706b2 0x297c54a405d8226) (w 0x16b431b8bf516da 0x28944d18706847b 0xe4632c87710ee6 0x8f6344823d0d19)) (q (w 0x1a7c59b85eb1701 0x8f43d48a250d46 0x11fc3e583910ae2 0x1964452847908ee) (w 0x184c4518719114e 0x226445286171142 0x22ac5a38784847b 0x22844518719047a)))) (q (q (q (w 0x22a444f86170c26 0x18ba11ec8a51132 0x11f411e43918d4e 0x176089805d06b2) (w 0x44e35189e50ae1 0x8f63a1879116ad 0x94a1acc27f04cd 0x2540d04253807a)) (q (w 0x204c3e5810d02aa 0x2ccc0e181cb0fde 0x279c44888370346 0x148403085e88753) (w 0x10c42d34433888e 0x2d742b844b38b56 0x16861ce8bd88adf 0x15ec5ef845d16e9))) (q (q (w 0x1c6621a89da8e0f 0x1cf629080d7095d 0x102c2a184411596 0x13fc3dc87ee8f0b) (w 0x226c15d8bb70f17 0xfaa3dcc8a900ba 0xf6c44888370352 0x1e0c5824859879a)) (q (w 0xbc432082170dfe 0x18dc1588859111a 0x183445088a50b6e 0x1cec53589a30c2e) (w 0x1a8c3df87b70f7a 0x14942a38813074a 0x17444d88a90cb2 0x7543e548598842)))))) (q (q (q (q (q (w 0x1fbc561889103d2 0x22a42ba81a309fe 0x121c02e889b112e 0x19f442c87b903ab) (w 0x226c3c282bb080e 0x172c45588a700ba 0x227444f84128577 0x2f3c44c88a91126)) (q (w 0x20da209c05d1136 0x12342ba81cf0de6 0x17444d88971132 0x22ac32c89f91026) (w 0x22a444b8899091a 0x20dc59e8a7c8de7 0x2ecc27f814d0fde 0x2ed444c848d0cb2))) (q (q (w 0x204c37985250ab2 0xaec44c848d13f2 0x196444b805d1136 0xaee45488ab114e) (w 0x2e2a379c1e10ae9 0x283a15dc88f0576 0x1ee628f86510276 0x10d431784951671)) (q (w 0x26aa24ac7b5085e 0x125444d4859885e 0xaee5c582bb00ba 0x223e224800b0959) (w 0x104a15dc2bb17b5 0x2f3c45388970f0a 0x104e5c5805d1136 0x226c45481d50f15)))) (q (q (q (w 0x75620288a700ba 0x1fbc1aa835b16fd 0x1ef44d184ff0d1a 0x16dc31785eb0d3e) (w 0x226c0ea85251672 0x22a4453865900ba 0x22ac20984070cfa 0x1fbc59e8b6a83ab)) (q (w 0x75444c848d09fe 0x22a44538659112e 0xaec209805d1136 0x295411641d59156) (w 0x226c24a81d48577 0x18ba0eacb8b00ba 0x7545ed44139762 0x2ac13e807283ab))) (q (q (w 0x18d42ef878702ea 0x17cc29084690bca 0x227c2ba8ad50882 0x226c0ea8bdb00e7) (w 0x2b520bacb8b00ba 0x227c0ba84958a86 0x5d602e889b03aa 0xd6c45185f31731)) (q (w 0x2b5427787ef0c26 0x75444f85750346 0x2f6c454805d1136 0x13ac08d478b9122) (w 0x226c0ea889d8ae6 0x5d60ba878b00ba 0x1e2e20285b7171d 0x5d44f2c4eb0f69))))) (q (q (q (q (w 0x5d602e889b03aa 0x2e2a50dc4870c85 0x17444d81d500e6 0x28944d18a8680e7) (w 0x1cc5e48898949f 0x5d445488a70aea 0x2272039c05d1136 0x7545e780730a86)) (q (w 0x754275805d1136 0x1f2c2b3805d1136 0x17444d817515f2 0x150c2b9811a80e7) (w 0x17444d8bcf00e6 0x17444d81d509d6 0x17444d81d513ca 0x1e542fb8ba080e7))) (q (q (w 0x1e5208dc40b00e6 0x46c5e741758bfa 0x148208dc05d1136 0x12bc00580d70896) (w 0x1c645c541d595fa 0x2f6c2b3c0730897 0x16dc2bf411b8236 0x15ce2f889db16ea)) (q (w 0x151430988a317b6 0x227c08d8a010aae 0x1ce02e889b00e6 0x226c03985670f69) (w 0x229202ecbdb00ba 0x204a039c60d0896 0x18bc29e85d917f2 0x46e2da871f169e)))) (q (q (q (w 0x1104225c4fb081d 0x2cdc08d44fb8a42 0x228441b89e71122 0x46e02e84d10c2e) (w 0x1ccc17880fb0d79 0xfac4468ae70fde 0x224459b83db0a06 0x229c455883713ce)) (q (w 0x1742df86370562 0x20dc5a588ab0236 0x46e44d8b251136 0x1fbc5ad850309f5) (w 0x17444f8b330752 0x46e44d811b106e 0x279c4488b370e3d 0xea6592805d1672))) (q (q (w 0x153c2a58503081d 0x2ccc0e187ef1026 0x13ee44f89e71122 0x159e2a7854b081d) (w 0xea427dc4fb00b9 0x2f0a35ec8ab0a4a 0x22762ef85e908c6 0x46e44d86bd0235)) (q (w 0x148422084f1081d 0x227c3b58155092e 0x14f438f46bd8b6a 0x1af645586bd1026) (w 0x1dae37c870904b1 0x224459b86bd1671 0x174455883713ce 0x13d43f746bd964a))))))))) (q (q (q (q (q (q (q (q (w 0x1af602e86bd1666 0x1af429283a91155 0x13ec44d811b112e 0x226c08d88970d7a) (w 0xea62f887668237 0x2ce427dc05d164a 0x226444d811b0d7b 0x204e01b822c8237)) (q (w 0x1692454c5fd0d5d 0x2e2a409c5a71026 0x136c574411b8236 0x169440985a70456) (w 0x279628f85210bb2 0x1ccc1f58ba71489 0x279409d819b0dda 0x2db417182e11122))) (q (q (w 0x18bc31b87cb0562 0x16d4455846f08fe 0x228402e860d114a 0x17cc31748a18c2e) (w 0x2286450889a93cb 0x103a52fc5bf081d 0x46a273c4f109ce 0x99a450c8991142)) (q (w 0x177c2f485fb00c2 0x16942178b4e8bf7 0x112e281844a94fb 0x2a1e2438bd116b1) (w 0x3e4236846f0305 0x140c27387ef112e 0x224438f8a450ace 0x1f2c2318b6d05c6)))) (q (q (q (w 0x227c23f862f0c6e 0x16d429288ab0326 0x226c5928b3900ba 0x46e44c811b1142) (w 0x1ad20c1c73d0a35 0x103a39ec5f914c6 0x1af444d47cb8bee 0xe7c1f4411b8236)) (q (w 0x22860ab851e8d7b 0x1a62522c39f07d5 0x2e2a54ac67706c2 0x110458e411b8236) (w 0x2b0e1d986b2957b 0x1e145c54ae78cee 0x226408d8adb09da 0x18da08dc05d113e))) (q (q (w 0xca434148998492 0x2c761e286b4960b 0x16b44ed4b338bf2 0x2d1e13e82e4966f) (w 0x28fe30b860d147d 0x2c9602e85b51649 0x16d430989e51145 0x227c273847d114a)) (q (w 0x46c2958be3112e 0x1c0208dc05d114e 0x13ec45548a3873e 0x180c5d244fb8236) (w 0x2a545b18b4108fa 0x22ac02e889f09ce 0x29f208dcb250236 0x180e27d8415164a))))) (q (q (q (q (w 0x204c120847d163d 0x1054301811b0b4e 0x2ce444d8b2509f6 0x13ee51f805c8237) (w 0x227c56d89e517b5 0x2e2c27d805d0236 0x29f426d87248237 0x13ee4d5857b085e)) (q (w 0x2cc2301c4a90ca9 0xb6c31c47259446 0x227e1cf871e9137 0x662452c2890d65) (w 0x117c28d48ab81ee 0x15345984b1f88c6 0x128c58f84e6964b 0x2d6e29286a49697))) (q (q (w 0x2e2c51f84fb1671 0x104a02ec11b00ba 0x2d2c592411b8f6e 0x14ac08d441389ce) (w 0x13ee2ff86b08237 0x28fe20785fd1661 0x2eea441c8830c99 0x17cc2074b25874a)) (q (w 0x1d341ff821e9673 0x13c05e86c707f2 0x134c28785110042 0xa04133404f89aa) (w 0xb1c37b871087ff 0x1d362fc86b08e23 0x103a5a5c2db0c69 0x14825aeca2317a6)))) (q (q (q (w 0x8410f4b6b8ace 0x1e525b6c4d509a6 0x13a5bfc40f0bee 0x2e3408d404f891a) (w 0x1dc452787728237 0x1e9c08d4a4f8ae2 0x286453585988237 0x166624686590236)) (q (w 0x15c25c0c6590d45 0x1bf43a547ab8f56 0x2e3620385629717 0xafe15f82c30d91) (w 0x8b2161c1050339 0x1e843314ba1805e 0x117456846638e86 0x2e9622f862e8f43))) (q (q (w 0x17c438c8ae3081d 0x267e4cf8778974f 0x1ac25d4c8990d31 0x2eb62ff86350506) (w 0x2ec6202840b0a09 0xe7c35285cf06fd 0x204622f88109767 0x2e3a5dac31d060d)) (q (w 0x20445694ba5974a 0x2c1e2dc8b069023 0x5342898763033d 0x2eee2f88634976f) (w 0x22825e1c22b0b51 0x12f425848a18952 0x2f3e12085a89793 0x5d25e9c75d0f39)))))) (q (q (q (q (q (w 0x29542d341758816 0x2f6e120822c97b3 0x6825f0c48d09a9 0x12342694bf782a2) (w 0x2fe632c8b0289a7 0x2fee07c848d1645 0xe0a600c3b9030d 0x28045bf4c0393ea)) (q (w 0x17602e889496ff 0x15d427ec4fd1401 0x301607b8afe912b 0x1ac2603c6710d65) (w 0x118c3174c098ce2 0x1a4c3574c0b881e 0x1a0a606c5fd0c5e 0x1722341c699098e))) (q (q (w 0x1d2607c435049a 0x5142884c1188c2 0x26e62bd89b89827 0x22ca60ac47f1165) (w 0x22b260bc8c10c26 0x14ac4514c19873e 0x2d0e29e8b429147 0x231a60dc47f0f99)) (q (w 0x30543e64c1d86b6 0x307e2bd85e8982b 0x1b1a610c3a50d49 0xfa2611c1470292) (w 0x2912612c357074e 0x103a613c39f151e 0x16822aac5590aaa 0xad410145a18a5a)))) (q (q (q (w 0x3442f4c298566 0x2e2a42fc8bd001e 0x13c5b685310a5e 0x13e24689f11432) (w 0x306a297c6590c7d 0xa9452d453185aa 0x185c45f842f0b52 0x1834461861b111a)) (q (w 0xa942d44b6d886a 0xbc1538bda9717 0x2db65b688b2854f 0x293e32c852b149d) (w 0x18da42fc00910bd 0x27f45534bdb8a62 0x2e9c2da86930afe 0x223260dc9db0be2))) (q (q (w 0x18642f08c2b8546 0x18d42da88bf0afe 0x2f8c4594c2d8c5e 0x139c45c88b50a56) (w 0x232461685f315b6 0x231460b88bd1836 0x16645f1804e9837 0x13e32c811b0a56)) (q (w 0x7243e68bf5115d 0x22d44d687f1038e 0x1a242d68429009e 0x293c34f87bd1346) (w 0x217445888bd0a56 0x22ca027c6591176 0x27c4269850f08e2 0x123434f87b71432))))) (q (q (q (q (w 0x166604088b28237 0x73c3e6883917f6 0x46c299881503be 0x15d43f888b50346) (w 0x13c45c8af515aa 0x103c46484c50cb2 0x22f42f585f30be2 0x231460b85cb16da)) (q (w 0x205456b8838809f 0x14ac299814b1172 0x1b1428785150a4a 0x2fc2ef877f0876) (w 0x190c0108577042e 0x123426984d50c7e 0x862e5885d1162 0x68c3f889bb115d))) (q (q (w 0x20542ba84ef03c2 0x149429585331172 0xe407181268237 0x1be40798b2506ba) (w 0xc4c271823d05ea 0x190424384910916 0x1c5436c82170c7e 0x2d5c3c6878f0dfe)) (q (w 0x2b54277844f0fe2 0x22ec42e88b1117a 0x1964351869f04f2 0x1f3417188ae8073) (w 0x8f417a8483073e 0x1904248848b0626 0x1bfc38a82170c7e 0x22e422c8b570f1a)))) (q (q (q (w 0x46c34f86a30072 0x29ac5128021116a 0x1b8c3678a1913e2 0x1ec43d387a90e76) (w 0x22ec45886590d12 0x231430f8c170b96 0x18d4158862f0b5a 0x231c0278ad30b26)) (q (w 0x865b688bd1836 0x1794459861b1855 0x23245d3817508ba 0x231c02786350042) (w 0x8660b88bd1836 0x291201cc6171165 0xf5441c88ad0366 0xb5445787cd07ba))) (q (q (w 0x223431a82b105a6 0x3064457404f8c36 0x17ac35083cf07aa 0x1ea439d8a25009e) (w 0x223432c86890f62 0x5d2027c5ad0c36 0x18da08dcba71446 0x8f62da81279716)) (q (w 0x46c464804f024d 0x22fc446823d118e 0x22dc45986170c36 0x2db445e88c50042) (w 0x12f43264021982e 0xe445f411b898e 0xa8430d888c8073 0x17cc31a8a331166))))))) (q (q (q (q (q (q (w 0x15ec2d5811b081e 0x2db445e80210072 0x18344594021982e 0x8601081279186) (w 0x18d211ec57b0235 0xc4e2f282798546 0xd763528adf07d5 0x4e222cc5cf0d41)) (q (w 0x35c28d448b8646 0xf0c35944918a42 0x1e364f28ada8db3 0x16d43c68bdb1171) (w 0x22fc30988c1117a 0x223430688c30c2e 0x230a3c7c8b30c36 0x186c446860d17b6))) (q (q (w 0x8842d348bb9166 0x2bec02788c49377 0x1e3c4638617117e 0x2a9c46488bb097a) (w 0x2db420784c5098e 0x230430688c3117a 0x2fe2027c8b30c26 0x17cc31a48bb873e)) (q (w 0x230430688c3149f 0x186c44685310c26 0x22cc027860d1186 0xa8c5f485e0809f) (w 0x22fc30988c10042 0x223430688c30c2e 0x230c31a88b30c36 0x22ea010c8b30c1a)))) (q (q (q (w 0x22bc45681af06b6 0xf741e783d51072 0x232411e87f1118a 0x17cc2f8840f15ea) (w 0x231c02788b90042 0x22fc461888d0f1e 0x185c306861b1182 0x22f45b688b30c26)) (q (w 0x13e25e8b928043 0x14c62b889f30a1d 0x2bd23c7c8bd10bd 0x3240c8485f972a) (w 0x10e401240c9831a 0x1ad2012c0b704a2 0x2f12446c283050a 0x103a45ecbdf0af6))) (q (q (w 0x8f453e89f3886a 0x19b43274ad78af6 0xa0c31a4adf85fa 0x299e0a28a66964b) (w 0x203a5abc13f0335 0xbc43204b6d8382 0x2f1616586349727 0xfb25edca8f07d5)) (q (w 0x3440fc4a0d941a 0x1934190830697d3 0x10bc20f4bfb8caa 0x1f6a60cc4e3083f) (w 0x128c32a4c1b8902 0x193419086549857 0xc1c32a4c2d8946 0x2b62616c4a3185a))))) (q (q (q (q (w 0xd3c5064ad995c2 0x16ac123822c941b 0x6fc1f54c2f8b4a 0x57c5454c31873a) (w 0x30ce5788ad89517 0xffe2f483ff0bbd 0x158a61ac4350b51 0x30de35986b108c6)) (q (w 0x190a61cca690c85 0x29644b74c3b85e2 0x30fe1788336987b 0x31061fe858314fd) (w 0x2c12148c29106fd 0xc420f46ab8d56 0xc42d5441f89c6 0x105c56c402f805e))) (q (q (w 0xadc522403189c6 0x12be25f84ae95b3 0x2bd2582c5b50b4d 0x16fc3174c4390f2) (w 0x145c2738882988b 0x17842f486b30b1e 0x1934327838d070e 0x27cc34c43878cd2)) (q (w 0x27ce18389d3042a 0x193c32680d9070e 0xe2c18343878cd2 0x1ac422e831d0bce) (w 0xe1a2f3c5f70d5e 0x193406c85e70236 0x181a1c3c6690c9e 0xddc10582490c6e)))) (q (q (q (w 0x112c20784350d32 0x2b7c1e585e10b1e 0x3641c389f3071a 0xdde08d864f0c9a) (w 0x179e2f0845f0bd1 0x23e44c5808115ed 0x248c3f188df10a2 0x24a41628c2693e7)) (q (w 0x1f3a623c60d0faa 0x28ba624c8cf0902 0x68c4f98c49188e 0x2c42ba813b13e7) (w 0x1eec58485070a42 0x8a41ee85ab0836 0xb9c0fb8267005e 0xc1c108820d04aa))) (q (q (w 0x1072584c0d9071a 0x141318c2f09b6 0x2c244f98138988f 0xc7c4e9825505ce) (w 0xa8c01580b1006a 0x1eec290813b005e 0xf740fb82290b56 0xe34183821104ce)) (q (w 0x311c13383cf01b2 0x117c23385f30b8a 0x844106840508c6 0x3642f3838d060e) (w 0x18d42d585c493e7 0x99c26d82a30556 0x177c22084451106 0x834108869913e6)))))) (q (q (q (q (q (w 0x179c1c6830713a6 0x3641c38377080a 0xdde08d864f0c9a 0x23bc2e2c47d11d1) (w 0x20c04687c693a7 0x210403f87d48107 0x11f447740838106 0x2c2608284d493e7)) (q (w 0x23e2623c071016d 0x6d43e849d393a6 0x2b1a624c8ef107a 0x4f440e4ac78882) (w 0x20aa625c8cf1082 0x313646f8851027a 0x2932627c53d0ae1 0x17d42f04a4d81ee))) (q (q (w 0x314e0828afe98a3 0x3156428847d1081 0x315e474808d1079 0x25ac00680090e8d) (w 0x34004886298b3 0x11f44b44c5b91b2 0x11fc3e74c5d923a 0x316e0078c5a98bf)) (q (w 0x146628c84bf0961 0x212c004800d0e61 0x1f1a630c84b001e 0x3c4334c638902) (w 0x31964798009001a 0x273e3278b55139d 0x10723d5c7ab0d19 0x15ec2d54c678966)))) (q (q (q (w 0x31ae2bd85a698d3 0x1a02636c4bf0959 0x22943574abb9576 0x235423f88ce914b) (w 0x17fc5e24c6f8f9e 0x31ce2fc85e098e3 0x2aec33f4c7584b6 0x2a8623f8aa08cff)) (q (w 0x245c55dc47d1291 0x2354296881698ef 0x31ee2f8863098f3 0x1f8a63ec5c511f1) (w 0x1a5431c4c7f88fa 0x320623f87e68d2b 0x2afc4924c83924e 0x321633486b0957f))) (q (q (w 0x2d2643c5770b55 0x195c5ce4c89807a 0x246460d8958973b 0x2a8463f87d49837) (w 0x101c2b44aa19836 0xa046304c1b880a 0x322e12d8c5098ff 0x2f62646c1590a41)) (q (w 0x9046304bd98b86 0x323e31786370bfe 0x2f5e2f88bd7154d 0x1ac2648c5b50c61) (w 0x213a649c6770766 0x13142b14c958c22 0x5bc2b6850d192f 0x5bc500884682df))))) (q (q (q (q (w 0x288c5f28845101e 0x118c42586370b7e 0x15c20b7cc9315ce 0x1fb441e81c9133e) (w 0x1a64225834706da 0x267e29286771096 0x18b44cf84fd108d 0x324c231816f0562)) (q (w 0x22620b7c84b15ce 0xe4434c44fd8b82 0x2ea21c8c5c109fa 0x169c42644fd8b82) (w 0xcec26b859d0432 0x26d244cc1691432 0x9cc25c831908ae 0xfa41f681250ae2))) (q (q (w 0x226439986dd0ede 0x10841a780fb0392 0x112c20788430fda 0x17c42fe841509ce) (w 0x212441f88331096 0x19d41e9862f1072 0x8bc2e084fd0cd2 0x13f616786368843)) (q (w 0x1084424c3cb1079 0x211c6068ada8843 0x31841c8884b0842 0x1844426416f82de) (w 0x17c435844218b4e 0x212c4db8ada9133 0x1a4c5538c94936b 0x16824dbc5b5109a)))) (q (q (q (w 0x1ac41dd883d150a 0x2114407840f0bfa 0x26dc5118be5098a 0x1a4c63089b5108e) (w 0x20ec42585c10b7e 0xac44cf416f82de 0x17f456d88470c6e 0x31824cfc62f1096)) (q (w 0xe460b7899f0722 0x19a420a8c8f0841 0x31844ed884f1752 0x19dc357442182de) (w 0x1acc1918698933f 0x5bc1c884210cee 0xe4621e851282df 0x193c06c84e716bd))) (q (q (w 0x2112210c5d908be 0x10d442c49b58a56 0xc1c00583fe90b3 0x169a4dbc2230442) (w 0x183c4284ae78b7a 0x16e44db85a696bf 0x22f41408b3b18c2 0x26de2bd8bdf0bd2)) (q (w 0xa2c144818f101d 0x215c2f586071722 0x96c2e488129723 0x16e45154ba98416) (w 0x318413382210b4e 0x2da2606c0650af6 0x1c1c22486b50816 0x204c218841d0062)))))))) (q (q (q (q (q (q (q (w 0x3034105827f04b6 0xbfc18180d501a2 0x15ec425800701b2 0x3182606c0650bb6) (w 0x16e435a86350506 0x82c1ec8266991f 0xc1c64785c91927 0x1eec5b488830ce2)) (q (w 0x212c38384490816 0x106420d8b4f0bb6 0x15ec0328c0d0e62 0x325630d8836991f) (w 0xc1c6498c6104b6 0x103c24e864d0ce6 0x1cc420c8c8f0882 0x21042bd884b181a))) (q (q (w 0x2bb42074c0d80ca 0x323e2bd884b0882 0x102c3dd86b516d1 0x106464787070892) (w 0x30341c589c90726 0x1942ed857b1096 0x107400384ac8717 0x106c25387308727)) (q (w 0x103c22083928f77 0x2dd42548730981b 0x1eec60684050832 0x1941c5865516aa) (w 0xe2e2bd884b0bb6 0x323e25484470e61 0x17c4515488f911e 0x10644478b691927)))) (q (q (q (w 0x17844258407082e 0x32662bd838b0bce 0x35406880310839 0x31442e44c9b800e) (w 0x106c3c98b4f0416 0x19cc3378c9b0e62 0x1784223849d0c9a 0x179c64c840f16aa)) (q (w 0x326e2bd884b0716 0x20ec1ea83011025 0x318462885c91722 0x103c5aa8aeb0bc2) (w 0x32762bd884b0bce 0x16e42d382211929 0x133c64e820b0c0e 0x12645f8864d0ce6))) (q (q (w 0x11240028063083a 0x32642078c9b108a 0x10ec1c585e10bce 0xe2e420857b1096) (w 0x2fc43268673136d 0x15ec2058b550932 0x17dc26d8b688933 0x1420e8499081e)) (q (w 0x15ec1c58bdf1096 0x12643e58b68899f 0x15ec425841b0f76 0x2da224cc38b17be) (w 0x15ec20783930bee 0x212c2678499047a 0x1e4a267c38b17be 0x127432686730cde))))) (q (q (q (q (w 0x2c463147938816 0x119c42885c9049a 0xac3c9840f0ea2 0x212c5a7841d005e) (w 0x17a45ef82811082 0xae267857b0716 0xac56280610931 0x15ec1c585e9099e)) (q (w 0xe2e31b88508057 0x120605887c70902 0x31fa015c42f0055 0x2d3c2f38bdf0b7a) (w 0x1eec217840f181a 0x19b4335857b1096 0x2cec13344998056 0x16f42d380370442))) (q (q (w 0x133e015857b18c2 0x204c01b83030e61 0x82c12d86930b4e 0x212c20785e7099e) (w 0x1954015866d0cd6 0xde24c842f0af6 0x126632782fb06ed 0x8f460644cf8af6)) (q (w 0x36418383d907fe 0x1e4e2bd864d0c9e 0x133c3c9830106ed 0x1eec06c87310832) (w 0x212c01b864d0c9e 0x193201bc02b0af6 0x17a4223884b0842 0xac01b825f0bc2)))) (q (q (q (w 0x19ac56e44198af6 0x318412f85e70832 0xdc42582fb16c6 0x2b7220cc57b0056) (w 0x19b41838b3b0bce 0x142bd884b0cd6 0x106401580370016 0xac2bd841906ee)) (q (w 0x90412284808833 0x2104140805718c2 0x103c20b888e8843 0x1442585e90bce) (w 0x10645aa8655006e 0x2a7421044818af6 0x16f42d3806517be 0xdc240825f18c2))) (q (q (w 0xac20c864f0cda 0x16dc207402b8af6 0x101445e40378be6 0x106633880370b92) (w 0xbec3278b550cda 0x97c5ef8c2f18c2 0x212c002806504c6 0x26ac2bd85ab048e)) (q (w 0x8a439844218056 0x1934327826701b2 0x99a240c66d15be 0x36417e87310452) (w 0x1062267c64d0c9e 0x318424084cf0ce6 0x91c42582810bb6 0xac4d5857b0b56)))))) (q (q (q (q (q (w 0xf4c13344198842 0x186c4204793844e 0x62a3e5c8370f77 0x1494295880f13d2) (w 0x223e28a850f028a 0x223c3b289a30d11 0x21144218b3d0fda 0x1cc464784a701ae)) (q (w 0x1f2c14782291386 0x215c24387931072 0xca4195867116d2 0x133c42a86570ce6) (w 0x16ac42582110902 0xac4d585ad0af6 0x10645ef843b0842 0x12063d687308843))) (q (q (w 0x12040038303185d 0x18d45af44818b56 0x318413e825b106e 0x16ac12384190842) (w 0x106601589ab0af6 0x15ec20c8c930bc1 0x89c1ea83068843 0x183c41b44cf8422)) (q (w 0x101c342864f099e 0x26ac2d582470b92 0x181c10888510056 0x10642f084210bce) (w 0x19ac1bb47ad8af6 0xac4d585bb081e 0x212c2bd84190bce 0x12040318b90906f)))) (q (q (q (w 0x211441b83011076 0x1934267849d0986 0x103c3358aeb16aa 0x181c10887ad0b76) (w 0xac2d589ab1096 0x17a421d85e70bc2 0xc06210857b0832 0x212c180823d006d)) (q (w 0x10642f0802b1356 0xbfc5aa43018af6 0x212c628803718c2 0xac4d585ab048e) (w 0xc042bd84190bc2 0x101c33589b88843 0x2da42dd840e8903 0x193463085f90902))) (q (q (w 0x91c42580d905fe 0x178401589ab0b56 0xc042bd84190bce 0x17e434243018842) (w 0x19c4303448198c2 0x103c2dd84810422 0x1084180864f16aa 0x91c20c85e10bce)) (q (w 0x15ec01589ab0b56 0x364185402b9096 0x2572180c3210c96 0x2dc4609430b9906) (w 0x11fc4204419890e 0xef41dc8c608843 0x119e23380748903 0x1912261c02b10a5))))) (q (q (q (q (w 0x133e2468be117a6 0x22aa325c5c10c6d 0x1c343a7466b834a 0x1f1c0e588468e1b) (w 0x17dc35a474f938e 0x20de2a385748f5b 0x22ca447c55915e9 0x186c45948ab811a)) (q (w 0x19ee33d840e936f 0x141a0e9c1d30ae9 0x13a4e1c4050816 0x132c355404f89ba) (w 0x146606b851889bb 0x82355c0591821 0x1d3c62449c7879a 0x27a63378b728e9f))) (q (q (w 0x216a039c61b00e5 0x162c3c3485b801e 0x7ce0f98c408f0f 0x2da201bc58f006d) (w 0x16243314adf94a6 0x2cee10a844a8cc7 0x15ca3c9c7930689 0x1b540474573880a)) (q (w 0x236462d46d58d82 0x2d54342864e96bf 0x14003816496c7 0x2dce292851e96d3) (w 0x2d164d5857b1689 0x24a45c8c47f0fd1 0x1f1423f881c981b 0x31062c78b749823)))) (q (q (q (w 0x18c2624c58b081a 0x206262dc58d0b1e 0x12cc2e44c63837a 0x1941334c7f8b4e) (w 0x99a641c5e10bbe 0x28cc5ef806504fa 0xca61948698991f 0x181a649c3a51701)) (q (w 0x1dea64ac5e10bce 0x25bc004800d001e 0x319e63385aa9933 0x326e49c86591279) (w 0x13ea64ec5ff0c69 0x2b5227dc5ff0cfe 0x19644b9467f8ab2 0x31624b9c96f12d6))) (q (q (w 0x3c3bd89fb0cb2 0x1dee4b98009001a 0x24006800f03f5 0x3c0fa49738b16) (w 0x262c32c898693f7 0x20bc299894c993f 0x1bee37d872e9943 0x1d22397c15b0a41)) (q (w 0x2b4223dc47b057e 0x18d2651c4e3085e 0x1e643204ca58c02 0x2dce2438b72994f) (w 0x1a8a4f5c9eb1701 0x18da5cec511173a 0x16e431b4ca985be 0x32b6015884e9957))))))) (q (q (q (q (q (q (w 0xbc419c4caf90a6 0xd841b389729963 0x1840328ac49967 0x121c61c8384996b) (w 0x30e6290851b0276 0x3c00680090ef9 0x240fb4cb792ca 0x244354cb9801e)) (q (w 0x32ee48e800f001a 0x103a65ec2df0c95 0x2b4265fc6751476 0x32fc35886b30bfa) (w 0x1a1c61e86370b7e 0x1ac43168698997f 0x186430a89749983 0x331609e88209987))) (q (q (w 0x32fa663c19b138a 0x16d44094cc19982 0xb6430a8b409993 0x240fb8aa3196e) (w 0x19dc4b9800f001a 0x32f41e78cc10b22 0x2d0265eccbf05b2 0x32dc30a8b41879e)) (q (w 0x244b981f71546 0x1a1c61e800f001a 0x30f665e83bb077e 0x32fe2c6858f0c5d) (w 0x18e2660c79b0de1 0x32f42e086990d52 0x1a6261ecc3d05be 0x10f449f4cbd8cd2)))) (q (q (q (w 0x5346624ccb9232 0xdb42ff8b40998b 0x32dc30a8c3d06e6 0xdcc1b685f10bfe) (w 0x18643a24ccd987a 0x334630c8960999f 0xdcc1b68ccf0012 0x33440064ccf987a)) (q (w 0x30f41b68373199e 0x16341f98630999f 0xdcc6668ccf001e 0x16443588c3d06da) (w 0xdb46668ccf001e 0xa3c6648c3d06e6 0xdb41b9897306c6 0xdcc1b68b41187a))) (q (q (w 0xb6431a4363987a 0x41407b87fa86db 0x30f434a86b087e7 0x33341b183bf05b2) (w 0x3c004887686c7 0x5344074695801a 0x3e445a4b41828a 0x1f6a61ec3f30fe2)) (q (w 0x42666c1ad0362 0x254c34a4ccf801a 0x3c00487448d2b 0x31623a2c961001a) (w 0x128c6194961801e 0x2b1421a87a098b3 0xcea3d0c4a30a3e 0x4f43354ac5820a))))) (q (q (q (q (w 0x31ce12e8c7299a3 0x334e1a781af07d1 0xdfc1c0804d04b1 0x335e3b18bd499ab) (w 0x30ea33ec4c70cf9 0x18544904c3b891a 0x2c1834cd98c36 0xdbc1ba8cba99b7)) (q (w 0x3376601851286eb 0x337e45a8c3d177d 0x338649a8609126d 0x17ba671cb330bfe) (w 0x1cec59a45ef8f22 0x339629a87428f23 0xf9a673c35b1669 0x1d22674c68f134a))) (q (q (w 0x3392675c5390a6a 0x8c40f64ce58a72 0x33540ff81ec99db 0x32c41788c3f003e) (w 0x7b2677c9b302d2 0xd2c3644cf1803e 0x326c5c94cf386a6 0x15ec4994b939272)) (q (w 0x1b0c38181ec99eb 0x28ca67cc01f19ef 0x8445b14cfb84b6 0x33fe0a486ba99fb) (w 0x24da680c5b50d31 0xac4225862b149e 0x6dc4eb83eb1442 0x1ccc66987fb1262)))) (q (q (q (w 0x23ac1cf837f1366 0x326c3464d03916a 0x140434d893b1442 0x268c681892d1a0b) (w 0x1ccc66987fb0e52 0x24e4178837f1366 0x24d445a88eb073e 0x193c2bd8a509a0f)) (q (w 0x28845814d09926a 0x6dc1cf8d0b9276 0x8845734d0d91d6 0x2944687c57b15cf) (w 0x195c686866d10de 0x343649a825b1a12 0x340a5bcc6f916f1 0x22d4686893905e2))) (q (q (w 0x18d2681c93504aa 0xa8c2d38c7f006e 0x24d4528857b0556 0x3436106866d0ce6) (w 0x29442bd8d0f16c5 0x96c34d8d0d10de 0x3412684c9351a12 0x334c3fd87291346)) (q (w 0xbc41bf89b30e66 0x22d4475839f1272 0x210c681892d1a12 0x184c48a4d0384aa) (w 0x34260ed85749a0b 0x340e4688d051a05 0x1cec31b82b11399 0x195c01b86a10f7e)))))) (q (q (q (q (w 0x15ec2f5864f16aa 0x3436528839f1466 0x24ca67eccfd1929 0x33f42bd8d118c16) (w 0x1a6c5108d0d126e 0x14945374cfd91d6 0x344e30689369a1b 0x21bc2fa8d15922a)) (q (w 0x15ec68783770cda 0x24d467e8a511466 0x85c611878099fb 0x32c41c08b93003e) (w 0x5a44d98a6b1396 0xe7c34d886d1206 0x1a325c9c93905e2 0x326c5c98d178f4e))) (q (q (w 0x23ac34d893b1442 0x124c3224b93916a 0x169c61185770eaa 0xe0410c801f01fa) (w 0x26cc53583371962 0x14d4295873302d2 0xe7c0db871f07d2 0x24b2249c5b505e2)) (q (w 0x240c2da84930f1a 0x24e449a886d1262 0x1c143858cee8927 0x7c07e804d0d8a) (w 0xcdc6588c9b8702 0xfa439981691366 0xbc41cf81b713ae 0x32c464d837e99df)))) (q (q (w 0xbc40b489b3066e 0x18945ad85749937 0x1edc1f489cd0346 0x33bc4968c9b0e66) (w 0x21b44818493126e 0x29442c98939073e 0x17cc22085e48927 0x14ac225892b0c4b)) (w 0x6dc68a89310e3e 0x71f873e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,1490998),(18,8596975459854200217740),(21,1094503917570736158),(23,127008760782983),(24,69823878784448976383066262),(27,8892398125847945208020),(28,15436529718),(39,14631461015),(46,1425454),(57,139101711220815),(65,86871082655759),(99,916177787583101432530488442964),(100,8117414157133615882380),(120,121508719665298),(127,8296213655892576140887563882840074),(137,4612208489316651335712),(141,16309305557),(147,16107618358),(179,981886983952629915),(180,3383607),(183,9335174030106943537182),(186,9335169527061703000269),(193,8929215044004330766538),(233,123709823377553),(234,73148646153823890047664332),(245,80273610948643),(246,10847144907794660253702),(249,29922832695026112912244742),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(257,14905419600110310195234),(258,92918531571846),(259,95117554827398),(260,99515601338502),(267,194620672491619),(271,12027736546106405347334),(278,819750800968704134),(286,133606435250389),(287,127243279689435022388150280),(297,70124486732194071539032209),(300,10994736874783114616842),(304,1062978718233223343),(307,837765199746654346),(316,132506990272683),(328,94902890714777104454901799),(339,100067437764751),(349,1085467577432727686),(351,123616834470152191827386402),(353,10551929453568162258958),(378,11289668611578937106450),(379,11289920813158069854226),(380,11289920815357093109778),(384,134704335896755),(387,837769598330101906),(388,1089973376620331187),(389,136354475409528),(390,1089973376620322962),(393,1085497268340605103),(404,1121523863249158325),(428,851282595832750218),(430,940931152814351823320633540640),(433,139104932995265),(438,132506990420141),(442,1121498023584800846),(443,9187577560622870315190),(451,9335174031210683580598),(453,1044931881177317406),(456,12765628834750780792858),(457,8043744303020015943879),(468,1139547611097555175),(505,963853886832238615),(508,262466865186225991416331452422),(511,8670987639222433071242),(513,14794739153262386675778),(521,9335174031210213761239),(522,16242262243),(524,15828256725347812728861),(527,1035946125889290383),(528,86867928399889),(537,1058470172011749515),(543,12175328513094859710474),(549,136904500150425),(556,14020088509751536091179),(563,1067447679351627914),(573,18777373889420107560892317077718048802),(576,7121294485151041167390),(581,57128423418805974448898184),(583,2515266406971510306941989988876316),(584,120960977551507),(585,2776772206107626500470068162509352784177250335),(586,1026944424931451095),(588,9187577560622870315189),(599,1089992620221554834),(601,127008761258150),(609,1058472916629209118),(614,15436333086),(615,4243192539750297124886),(617,1540294300586926150),(622,134706416558269),(627,136904500240588),(636,269902967976462551764787347462),(637,76473708765689468830515373),(638,132506721837225),(652,133055739748507),(663,13651153631026661310546),(664,3579082731498653696032),(671,68915893012521213693763723),(682,1026944424931295389),(690,1135030266232520860),(691,1026942225773822109),(695,3579082729299630096406),(697,9335142504913780293833),(700,1621353595046060072),(702,15705358563),(703,16242229475),(704,136355885326525),(716,819684821075894287),(720,3579078213603831447581),(728,13282196226605860044872),(729,13282160193960348811304),(738,105560700362816),(739,1117020816129196200),(740,1117024664621220008),(755,129207784546474),(759,14905473674646081077292),(765,71032730754029767500349595),(769,1094498968963268755),(770,76171514199766513923948765),(771,1135039063399170220),(782,14905473672996545216558),(786,1085496717511073962),(805,136905372336297),(813,1693419988063002680),(817,297140974714950986839901093940),(818,2515308503280075497729613917339700),(819,13724936103172250435636),(821,10551785325185745502233),(829,9335156008563756302517),(830,138555110105330),(831,1026944424931418269),(832,1117027414004367540),(833,9298280542513306992820),(834,1135043461982617780),(842,1008905284121591904),(853,111611974123661),(861,14351864145614343323654),(862,11806479192865622130720),(863,14499438098204019736582),(864,14647012050793696149510),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(870,3514655),(871,3547451),(872,132506721984687),(874,1582191371073917348503010435743750),(876,1139544860908757149),(879,3449113),(880,3514649),(881,3547417),(884,3416349),(885,3514653),(886,3383583),(889,123709823656093),(890,3547423),(891,14499591230488700059682),(892,14647165183078376472610),(893,11695686131284848214050),(894,14499591248083033849922),(895,3187043),(896,3579082717203525926944),(897,3186983),(899,8966180598543021744346),(902,2711851),(903,3383599),(904,2271877479334687806636249575604240),(906,3186995),(908,139104396075209),(909,13651153631026661179442),(911,2776762681027767498167339166396328353223630879),(913,3547447),(914,76473745663678469782593736),(915,3416379),(918,1693419988129865753),(919,990912328102273181),(920,711649014735487006),(925,3547457),(926,1139539913106604205),(927,2028448957264014187361744988487686),(928,3285347),(929,14942313105852063088706),(930,1035926881885814886),(931,1089951383434608754),(932,15052993570294320398402),(934,1139544861915447469),(935,1008911880251637793),(936,1085496717980950733),(939,9150593972441799458873),(941,3449175),(942,3514711),(944,2842945),(945,2842911),(947,136905372827879),(949,2150183021712667094620374800023562),(950,1080944184179867760),(954,3514721),(955,702641815480746012),(957,76171477310752275358351477),(958,1053922586415644778),(962,8929282601297611768013),(963,1090000867430719627),(965,1135039612953878729),(966,9187564045425740382433),(967,819754099772031030),(968,15975317252734481530905),(969,571983915489858026226276548746),(970,9335169527061367455956),(971,1860050425496748082),(972,3416435),(973,3449203),(976,8966167083895043580058),(978,72844901912760708811284618),(981,4464634536726974890016),(982,1139539913106628796),(985,4685796233235572398658551666794634),(986,1094498417932353582),(988,777500098112323837167787278395),(989,10603585566),(992,10551893412126692425745),(996,1292566082363998234),(997,11678236702),(1032,623996742093032377857938645192),(1033,8560329705972183711912),(1050,11585118278274758623261),(1051,123709756276893),(1060,102814940921886),(1068,133606435250377),(1069,1026919683100868776),(1071,1026944420635943057),(1073,837749804301860922),(1075,864771402066083904),(1077,80273610948686),(1079,963869287847886934),(1081,981864992377716826),(1083,1008886590141939808),(1084,123708816752797),(1086,11806208973589243494429),(1088,931024605758256125913531342870),(1089,9003105606939157643476),(1091,132505983885488),(1093,1135006073687965820),(1094,139102986313901),(1095,1026944424930943129),(1098,1139547610225057952),(1100,1139544862318485692),(1101,1085497268139040913),(1102,9298240006267967611082),(1103,616566985867709920896671506464),(1104,1094495670428213395),(1105,37782510941170765541015584),(1106,139104597278893),(1108,1139544862318362829),(1109,819684822149750799),(1117,37783396492972694656450592),(1118,76171292834334579537576138),(1200,8929251051358054056050),(1209,124806650757288),(1225,1884273),(1226,16108011694),(1227,2629919),(1228,1445673074652561430),(1229,11437373169657520209951),(1230,10551947470165694996502),(1231,1139547610761887925),(1232,1292568830941724704),(1233,3449209),(1234,3088705),(1235,36574286156377732283760672),(1236,8264979067335235330075),(1237,1094503917638443206),(1238,125358755643545),(1239,157786428899360),(1240,3088695),(1241,3383611),(1242,8043492053604476100638),(1243,12214255663),(1244,614091710584585833374241325254),(1245,1044962122311000233),(1246,86441553801713007995387935),(1247,708131022280062442320593084447),(1248,8855139778499468304443),(1249,123159665287320),(1250,10551947470165694996494),(1251,1581110),(1252,1094477525801844870),(1253,11437526296992653131814),(1254,11806479192865622130736),(1255,9298276039463032791218),(1256,10551974489564368805902),(1257,131956429291584),(1258,2629947),(1259,309514328670813196232205615135),(1260,8154325639884241059904),(1261,139104396075240),(1262,123709823656089),(1263,1044962122311065775),(1264,1139547611231568050),(1265,19647258394216945615552526),(1266,132506923630797),(1267,12952387614),(1268,1139544312226996437),(1269,13688047119174080364604),(1270,1139547611231699122),(1271,10589516532344294735897),(1272,3383643),(1273,1008911877231206464),(1274,2842939),(1275,2580767),(1276,4612208486017445355549),(1277,68915413320611904489603206),(1278,1062978719844114637),(1279,1139536065151107225),(1280,1139536065151606984),(1281,139103322202272),(1282,1139536612692541596),(1283,36574286156372784414244886),(1284,176479737380920),(1285,2629943),(1286,19647073926779507122053142),(1287,1414228693312036890),(1288,2810167),(1289,16980418780),(1290,2810143),(1291,3210048751038095417370),(1292,3383639),(1293,1666447868389384242),(1294,1292563883072307222),(1295,7896026205551691227270),(1296,9150548936445525671993),(1297,1139536064883155144),(1298,3416445),(1299,14315123807345938333762),(1300,16980418748),(1301,16107421726),(1302,76473708761179824573751496),(1303,12885827648),(1304,16107700288),(1305,1094504467595583658),(1306,3416411),(1307,2842967),(1308,9187528005075795230806),(1309,139104395829424),(1310,1085494517078286505),(1311,626472924476876542457211945160),(1312,15704768542),(1313,1134992872366907451),(1314,11806479192865622065184),(1315,9298212941231439749181),(1316,12885426223),(1317,12886327360),(1318,160949132097932079029763121166),(1319,132506923409584),(1320,15436791894),(1321,16309330130),(1322,16174620839),(1323,8486340030308973068315),(1324,16711983288),(1325,16174882992),(1326,16108044462),(1327,9187564044325960188108),(1328,128657894260832),(1329,129206173802669),(1330,16174096433),(1331,94905289007702009469853725),(1332,3039547),(1333,3383667),(1334,15201202581012011188280),(1335,37783211921949166198521888),(1336,8412701704141611303112),(1337,3039543),(1338,1080981564823355409),(1339,1135037413930401964),(1340,3121463),(1341,1445688469694595098),(1342,127558852821206),(1343,2028404384168011861222355525255174),(1344,1693481561117065272),(1345,9298275992726473170974),(1346,16175169585),(1347,708168201471382084932696539167),(1348,9150639008432972570679),(1349,8265127720761850642528),(1350,1116976274834137143),(1351,1445688469694529562),(1352,19647258443769736394440730),(1353,9150422825756194070571),(1354,1139547610493149365),(1355,6863008486290155315225),(1356,3121467),(1357,129207784136843),(1358,129207784038539),(1359,11806461178466844147744),(1360,16107962512),(1361,1139543212648317098),(1362,111834973429807369564209202),(1363,1139544862318485724),(1364,7084261359569871495198),(1365,1080981567977562198),(1366,13651108582383788974135),(1367,136355885498548),(1368,1445686270402904086),(1369,139104060407989),(1370,11585073225236054728730),(1371,58336906516558436010918024),(1372,132506990731465),(1373,1080983763846643791),(1374,1139539913509396685),(1375,1135040155125456974),(1376,9150449786876590481433),(1377,1139544860908806325),(1378,11437373169657520111647),(1379,1058469622188712090),(1380,1026944424931451080),(1381,1058469622188753101),(1382,7084252354570109820987),(1383,7564079388915934544008),(1384,125359158296776),(1385,9150670557827942875336),(1386,125359426822348),(1387,8966176092744169734348),(1388,96718677547955175890878481),(1389,136904500322508),(1390,125358554316999),(1391,9298276039463033012434),(1392,120410617782426),(1393,16980476117),(1394,120960977641674),(1395,1121523315976298665),(1396,14362927238),(1397,133605831188693),(1398,1094498968963555482),(1399,1139544861244612796),(1400,118211594494102),(1401,10551929440923711389721),(1402,125359426732185),(1403,309504657042854804172140847118),(1404,123709823656081),(1405,1099011915513651410),(1406,1053963273782313164),(1407,16926990841650492131688462),(1408,11806479192865420607517),(1409,4464634519132641361952),(1410,1121528813870399654),(1411,1085497268072095913),(1412,1540278906819895327),(1413,136905372786864),(1414,1693485959163084849),(1415,113650834045416351547523097),(1416,10551803340134145040406),(1417,68916704768357243251392650),(1418,5756068777307792465944),(1419,12765709902292852490266),(1420,3579082731498653351962),(1421,11326598117525976858630),(1422,1139540462862180509),(1423,130306826453197),(1424,16926990841650492131721238),(1425,3210102781589172961294),(1426,132506990387373),(1427,11585118263981107462170),(1428,1085494518957400233),(1429,851278747542053002),(1430,228704928890912),(1431,55616491349509745386070151),(1432,1139547611231781084),(1433,1139539913106366621),(1434,11806353092076122865689),(1435,139104396075113),(1436,8892398125847609508040),(1437,136902889349273),(1438,4464634531228745654297),(1439,11584825526706189361181),(1440,711654509138894875),(1441,4612122903329129103389),(1442,8966176093294126874824),(1443,7084346957107501006992),(1444,11584848044704326213661),(1445,132506990256273),(1446,15101296673),(1447,1044962122311319752),(1448,1950088878576943126),(1449,86441553801710807428620317),(1450,133605831123122),(1451,10551947455322220896270),(1452,10551929453568162258970),(1454,76473745632148873740386504),(1455,837768498281513018),(1456,1711502556964552764),(1457,9298276039463032750258),(1458,1121529913046130869),(1459,12765561280205473407007),(1460,837756402579759239),(1461,8412701696994047139994),(1462,5829873742162616893457),(1463,111838699131638170830815282),(1464,3514715),(1465,120406858768467),(1466,1062978719844090060),(1467,1697892797673570336),(1468,2271899778577775211286597128749090),(1469,1139544312227045589),(1470,1044962121573015718),(1471,626472622208501129055070486728),(1472,14020088512500852293692),(1473,15101239456),(1474,132506990280809),(1475,9335151509363786260680),(1476,1085494518957547718),(1477,1044962120431968431),(1478,8265136760399987286172),(1479,1135039612953886924),(1480,1134986279256858703),(1481,337600321473354528628102963407856788267039),(1482,123708816728209),(1483,4464580475936844415008),(1484,8892393559564879331360),(1485,8966203116541158547657),(1486,7708172377343631389729685710012442),(1487,134156726722611),(1488,819750800968704143),(1489,9335137998015014060236),(1490,1135039612953886923),(1491,1139543212648333516),(1492,5030631863957386563715866889134251),(1493,1878069771875745852),(1494,139104597450925),(1495,1040449725516660871),(1496,136354475983053),(1497,940929335145896711482962829362),(1498,851282596369686674),(1499,27808651491856696255627278),(1500,1292583676697788442),(1501,139104396075184),(1502,1292568831210225696),(1503,284744042757759830836367278102),(1504,1139544860908806301),(1505,1044962120432017543),(1506,132506990272685),(1507,2271899778577775247328590166507564),(1508,133055538421906),(1509,1139544311555596466),(1510,2271889873848535090615370251567138),(1511,1044962120431968425),(1512,120960977616923),(1513,3039575),(1514,12765709898993713274909),(1515,1139543212648267957),(1516,1085494518957547689),(1517,19647258443765338347929626),(1518,1085494518957662409),(1519,1094504467595583690),(1520,1540294300586926102),(1521,517964540790104143),(1522,1139536064882999453),(1523,9335115476166841434269),(1524,98416425255046),(1525,623996742166823858302160109778),(1526,1139543212715376813),(1527,1558361475721682970),(1528,1139544311555875029),(1529,132506990485703),(1530,132506721984657),(1531,5903674262249538740366),(1532,37783396492972694723559456),(1533,8966135548799832473746),(1534,1058466873409224843),(1535,1058466873409249419),(1536,58337349238422802915295372),(1537,1562782060006162458),(1538,16926990841650492131713038),(1539,1139544311153000629),(1540,1139544312226742453),(1541,8892375604000712196296),(1542,138548129792097),(1543,136355549880497),(1544,85771571437596),(1545,12765561280206010277917),(1546,100065222598710),(1547,15704965174),(1548,1035946125889290374),(1549,1135028616763613340),(1550,9150404751430072582169),(1551,1094503917571096746),(1552,14020088505352482938909),(1553,123615100291544634567647238),(1554,11806479223652350337056),(1555,37781330205425513064038426),(1556,122105197422654854925770786),(1557,1094498968963571890),(1558,73450582456316567458594962),(1559,8523413684433464967302),(1560,11806208973588706598929),(1561,8412701704141543784598),(1562,127007083511974),(1563,76473561110659443088392348),(1564,544759813427198308464242081834),(1565,111829918476942290041921591),(1566,963870386016215063),(1567,11437499272096421175334),(1568,1058471821681836236),(1569,1026944420837302425),(1570,136905372827849),(1571,7563957791726800871560),(1572,15772459226),(1573,837756402579128347),(1574,8855274911783164182555),(1575,1585335794820972573),(1576,1085496717980573866),(1577,26296202859679909463449614),(1578,131951999328286),(1579,864777994169081871),(1580,8966144560948835467414),(1581,16175112368),(1582,16108003425),(1583,837748702038319162),(1584,810742502202261534),(1585,7084252339176946802713),(1586,864790096045736000),(1587,1040455773099180166),(1588,1094503917571063974),(1589,1094503917638443174),(1590,995415378779332754),(1591,123157785739322),(1592,139104395583661),(1593,1139539913509134509),(1594,1139539913509036205),(1595,131956025860186),(1596,8264979100320718872634),(1597,1139543212648366256),(1598,131954281029696),(1599,9150666051479267508390),(1600,1116971880478941263),(1601,8707921672960638042284),(1602,1139547611231781052),(1603,127006881923171),(1604,6494015110253986848910),(1605,1085496717980590253),(1606,990912328102027403),(1607,73450951463264431780536494),(1608,1121528814205984944),(1609,114852565094406981989916701),(1610,9298240006267967209642),(1611,1008927827197264028),(1612,1116991675178483832),(1614,139104395591853),(1615,9298249016208954138736),(1616,9150566931049000927325),(1617,8412710711340798935190),(1618,132504909906093),(1619,1878064824006230066),(1620,132506721984681),(1621,132506654736553),(1622,1094501713648107550),(1623,1040418382992457758),(1624,11437499272096421175318),(1625,1121521114201645228),(1626,1094495120404078731),(1627,1053941280395296874),(1628,8412526040113959207050),(1629,98967590600782),(1630,1139547611231748280),(1631,1974501),(1632,3039519),(1633,15705358383),(1634,981870484633411611),(1635,86446239585456102966550542),(1636,75264524642109965081100456),(1637,1008926170479853643),(1638,1008885483583037465),(1639,564555065922452710034360025104),(1640,10551803352778528759833),(1641,11806208974138932191257),(1642,777516413555760094553181634604),(1643,10588994098295986184221),(1644,1916975),(1645,837769598330101899),(1646,27808651491857247890653210),(1647,35560540662162895937369245264870891546),(1648,131957100560470),(1649,76473302838225811004432470),(1650,122408351372412926619615298),(1651,11806461196059701379097),(1652,4464580475937112916016),(1653,123315045737123898500644930),(1654,10847144909444330348550),(1656,10847144907794660253719),(1657,123617129618052973334986786),(1658,8966176090544206037078),(1659,2069053383298060412922936460328966),(1660,2069053383298060412922936460328983),(1661,8966180598543021367469),(1662,330790021390712740865076994037936590340155),(1663,963137300016918435382201303046),(1664,1121530463808970936),(1665,35560743570459108027681278818908086358),(1666,14362173526),(1667,40213487783572872435352826744817401887),(1668,123709823361177),(1669,5030567478077582886706445944324128),(1670,66797763742179984220291104),(1671,9187573052624927580329),(1672,126458199416918),(1673,131955757334607),(1675,226507516444728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7c5adc5011259 0x2e4c249834f0ff6 0x24d44758a510b26 0x33f44218493916a) (w 0x217c40f471f851e 0x341438f4b938fae 0x24b238fc8d11a06 0x6dc0d981a91726)) (q (w 0x2e4e0d787fb1262 0x326e32a8b550959 0x174635285d10a25 0x2e7238fc3dd0e3d) (w 0x1bca5ceca25146a 0x17341fc4cef8a8e 0x404239804b08a2 0x271458b86a501fa))) (q (q (w 0x1b345b887b7133a 0x5341c0872b1366 0x27dc0cf43f98a56 0x1c7a67ec38308a3) (w 0x28cc528471f879e 0x1a945d985eb126a 0x2ac3554bb3873e 0xc7418f818b031e)) (q (w 0x228429083070422 0x28941518bb30a4a 0x534495813b0e6a 0x26cc1c0813d103e) (w 0xac45c983eb0e66 0x1c7c17388eb073e 0x341424940ab91a2 0x26cc1bf80ab04aa)))) (q (q (q (w 0xac45c983eb0e66 0xe7c38f82e7051e 0x2ae42188d111d6 0x103c18fc5b70c6d) (w 0x4ec3a88aed1767 0x24d449b8af70af6 0x2944309860d0102 0x1f5c1fc892b122a)) (q (w 0x24c40ed81d7125a 0xe7c17388b510da 0x2d6a681c8d111d6 0x1ccc1f48a21189e) (w 0xe0439589b30eea 0xb9c681881f027a 0x2d6e46888eb073e 0x30f41a78ab119a5))) (q (q (w 0x23aa681c8b50ff6 0x1d4456b4d159726 0x24d449b8d198af6 0x245452886130c1a) (w 0xe7c1fc892b1262 0xb9c4218d1511d6 0x21b446888b50e3e 0x1cac3ba8c4e87f3)) (q (w 0x29fa68dc13d0702 0x3f41a68349057a 0x1ccc0cc83e907d6 0x26cc03e807b0d9a) (w 0xe7c1c08af70e56 0x53441b892a9a3b 0x240c42f87d71a3a 0x34764368931125e))))) (q (q (q (q (w 0x1ccc1f485011441 0x207c09e83811366 0x2d6c1fc892d1a3a 0x340c05588b51a2a) (w 0xb9c475839f1086 0x341a055c8d10e3e 0x2ac682849304aa 0x2ae42188d1051e)) (q (w 0xaba1fcc1010d75 0x1e410c849384aa 0x26cc0ce833506fe 0xcd639986ed02d2) (w 0x15c2055c3dd0155 0xe04395871f8eea 0x341e1d28d1a96b7 0x2aa68ac0811229))) (q (q (w 0x31ac49940ab879e 0x24dc304860b126a 0x346e167824d0482 0x34761e183c510dd) (w 0x31ea68fc5c1126d 0x17e467d4d218b72 0x182430589351266 0x29d267dcc9d126e)) (q (w 0x29d649e8d1d059e 0x24ec51086571501 0x2a0659886af0c62 0x1942691c5c30c6d) (w 0x53439989f117de 0x15441a3892b07da 0x3ac359832d0a4a 0xac4165886f0ce2)))) (q (q (q (w 0x12ca5f7cd1b1a3a 0x349649982210af6 0x23a693c5fd15e9 0xa3c04d82d51a26) (w 0x1ab63568634811f 0x27b42da8bbb0af9 0x344e1a38a21197a 0x34741668a750fad)) (q (w 0x24ea53ac92d127a 0x1acc32b86690e5a 0x2674495855114ea 0x1ccc39b86ed1346) (w 0xac41a7893d07da 0x15ec4f68c7e94eb 0x182430589351266 0xa9468d8bef126e))) (q (q (w 0x23ac055893d11a2 0x341449a4bef9086 0x3416357864f0bb2 0x16b42d789bb1265) (w 0x24ec540868b126e 0x195c33486a90c8e 0x24ac290851f1a0a 0x24d22d7c13b029a)) (q (w 0x182c49b8c7b0c22 0x2a0611082471266 0xe0c249c0790925 0x31ee4d986ed0336) (w 0x5342d785511255 0x1ccc39b89a318f6 0x347454088eb07d2 0x24dc2de8d108b5f)))))) (q (q (q (q (q (w 0xd1c5108d13197a 0x29422d7cd1d0b5e 0x24ac28f86470b4e 0x16b463d813b029a) (w 0x24ec437868b1502 0x1acc32b86690ce2 0x191c29285708c8f 0x1cdc39c89a30eea)) (q (w 0x191e67d83e90e66 0x1acc682c50317c9 0x16bc3238a210cd2 0x103a2d7c8eb1262) (w 0x191e49885fd1a46 0x24d469287ad081d 0x191c49b86090c16 0x1ad4337867110de))) (q (q (w 0x2d2688c9310d66 0x34a63eb81d7007e 0x18243058d251269 0x1a9c4378635126e) (w 0x121c58c4d258ce2 0x24ac0a68d250ca2 0x3444292855117ca 0x24c42d7839719f6)) (q (w 0x34262ad8d088b5f 0x23445f785af125a 0x16be055893d1086 0x346c68e8c0710dd) (w 0x24f453a855b111a 0x2942446c8b51086 0x1c140f68a518b26 0xcec0a4801b0d8a)))) (q (q (q (w 0x1bb40b48c7b13a2 0x8bc540873305de 0xe5c68e8cd31a06 0xa3c468886d1206) (w 0xd3c61e80ab127a 0x34420f6c8b50ff6 0x34543eb42ef99f6 0x6742ba81df14eb)) (q (w 0x334c49687330dda 0x22d4177839703da 0x30f43fd80ab127a 0x1fec4218c3d111a) (w 0x26720f6c8d10156 0x156c495892d135e 0x7b45f7c5250aa2 0x23ac46885af187a))) (q (q (w 0x7b6055893d1086 0x1afc369808f14e9 0xe0c07e81010092 0x1bb44d98b110336) (w 0x21b448183eb0e66 0x207c09e88eb073a 0x27fa2d7c2b11086 0x19a468549ff83ca)) (q (w 0x16bc45a4a758cae 0x304a2d7c8d103da 0x2ecc2be4c078a5a 0x2ece4988aa70bfa) (w 0x18243058cf51269 0x24ac4f88c0699eb 0x2ecc1f4849d0e66 0x121c67a89371a26))))) (q (q (q (q (w 0xe74328864f0d5e 0x23ac1ce8a7511d6 0x33d469389369767 0x29d4498864f0d5e) (w 0x23ac1ce8bb3125a 0x2344055893d103e 0x8fa2d7c1ed0b5e 0x1f5c581809d0b62)) (q (w 0x100425d86090c22 0x1b4c0708259011e 0x1b5c3c186c30e16 0x9bc35d86c50d7e) (w 0xccc02482e90662 0x5cc0b880fd0202 0x2c440cd83810706 0x1cdc37689b30dd2))) (q (q (w 0x240c1f587330e6a 0xe74147886d125e 0x23ac45a82b1027a 0x24b2047c5251086) (w 0x304c49585450ae2 0x1ccc39c89f10eea 0x33d449b8d1307d2 0xe74328864f090e)) (q (w 0xa3204ec52511d6 0x2a040b9886f00ce 0x1cd463d86e90556 0x1a9c51083e90e66) (w 0x27433486710b02 0x149409e88eb073a 0x24f409185af011e 0x7b440f88430156)))) (q (q (q (w 0x1bb4335406791a2 0x1ccc669408f827a 0x207c3fd839d011e 0x7b403388eb1086) (w 0x199a033c8b511a2 0x1acc49e408f896e 0x1c0c361409d872e 0x165c11a8cf881c3)) (q (w 0x288434589cb1962 0xbc4436892f1276 0xe641cd88b51272 0x2ccc49a41ed91d6) (w 0x93451c886f0c12 0x8642cd89330b4e 0x1240cd423f8aee 0x4040f98149070a))) (q (q (w 0x30fc19e834d01fa 0x19040f68677047e 0x29ac4d1809d0cae 0x1cdc37681691366) (w 0x24e4178893d0e66 0x23ac1cc839b116a 0xb3c1668aaa813b 0x2ccc670423f925a)) (q (w 0x8fc437426f8596 0x2884359867704de 0x24f4147809d07da 0x27647583970562) (w 0x24d41678bd710dd 0x9bc3068613126e 0x18c211fc93d122a 0x9be68e86a90b82))))))) (q (q (q (q (q (q (w 0x1b143bf8a51042d 0x67432281010baa 0xabc28f8079090e 0x5340a482551256) (w 0x31ec1bf813b028e 0x240c37689b314d6 0xba649c82f110da 0x288434c862b1a3d)) (q (w 0x1ccc1f483eb068e 0x1acc68e8a8105d2 0x24aa174c8eb116a 0x4ec0a684870a3e) (w 0x26cc53583810c86 0x3274323886e8667 0x18ac49b826f0d6a 0xfac51086770cea))) (q (q (w 0x195c199873307d2 0x23ac055893d05d2 0x234445a893905e2 0x1e9c10b879684df) (w 0x18a415f868b0f02 0x24bc49d8a2107da 0x182c30488eb10da 0x1824305821685d3)) (q (w 0x1b0c32386ff126e 0x19dc33a886f045e 0x29ac4d1864103da 0x24bc399873702d2) (w 0x24e4178828f10da 0x23ac1cc839b116a 0x8c467b41ed8cae 0xbc44e58cb1003e)))) (q (q (q (w 0x29b2199c3990736 0x24d4308833302d2 0xba41f689370be2 0x21b4497893b1442) (w 0xe6445a893905e2 0x1acc32b86b511d6 0x1eb422542e9872e 0x191c49b8609126a)) (q (w 0xba433b867510de 0x1acc35a8ce303da 0x2344498826f072e 0x7b6055893d051e) (w 0x7b2174c5fd0895 0x19c42180ab047e 0x17f4315893683db 0xcce49886af0896))) (q (q (w 0x1ec49a8609058d 0x1be40f985e10e26 0x1ad41e3826904fe 0x7ce2bb886d125e) (w 0x85a163c93105d1 0x182430582bf0f02 0x19040f982c7126e 0x40419986570cee)) (q (w 0x28841a6834901fa 0xfa41f58b110336 0x24f4147886d125e 0x1ccc394879b0156) (w 0xe0439586cd1366 0x4f445a893905e2 0x2344475881f073a 0x19c42181ed03e7))))) (q (q (q (q (w 0x4f411f881e83db 0xfac39989b30702 0x8fe42188eb0562 0xbbc45083c3060d) (w 0x26cc1c0814d1256 0x234451083e90e66 0xb9c47580ab127a 0x24dc67a864c85d3)) (q (w 0xf0c18382c701b2 0xba43348b310d66 0x366055893d04de 0xfac51086690665) (w 0xe044d9873307d2 0x36440f81f3027a 0x2ac49e88d1047e 0x7b4173884311d6))) (q (q (w 0xc7419086b281b3 0x1ae40eb846683e7 0x844190818b031e 0xc2400580d50196) (w 0xa2c233423f861a 0x32c0c5818f03ae 0xc045fd800b01aa 0x8fc35986b50c92)) (q (w 0x3641cb839d103e 0x2ac49e88d103da 0x19c49c40cb91d6 0x22d446882e705e2) (w 0xac455883e480cf 0x1fec1a78843187a 0xcd466940d9916a 0x1fec45a8c3d069e)))) (q (q (q (w 0x334206cc84301b2 0x286a0c7c13d0f92 0x24ac577851f0cae 0x1c7409d814d0f32) (w 0x24e404e8cb119be 0x210c61e893d111a 0xe5c45a87fb069e 0x23ac06c839d103e)) (q (w 0xe5c177893c813b 0x32c04e88eb01b2 0x27646880ab00ce 0x190c2438bd119bd) (w 0x267449586b30cae 0x1c8438e86cd0f32 0xe5c04e89391962 0x1fec61e834f01b2))) (q (q (w 0x24f445a88d10196 0x19c42188eb0156 0x24b40a68b5a813b 0x210c2a8855b1256) (w 0x4f453d40cb8a4a 0x40402286ba81b3 0x4f4588819b01fa 0x1b340b982750d86)) (q (w 0xd241c0872b0dd6 0x240c1f583e9069a 0x23ac45a886d125e 0x207c06c813d0a4a) (w 0x1ce2022c8430196 0x27d45b340cb8e3e 0x1aec024804b070a 0x6640cd80fd0202)))))) (q (q (q (q (q (w 0x140c51040d9829a 0x1b0c1608d2883db 0x240c0cd80d900f2 0xac40a6886d125e) (w 0x32c0f683ed135e 0x2f942ad892b125a 0xe741cc881f0aa2 0x22d449880450736)) (q (w 0x116292884311d6 0x2fbc40f839d031d 0x27402287fb187a 0x24f445a88d100ce) (w 0x2e4c42188eb0156 0x642022c8eb1086 0x19a435940678992 0x1161ee8044813b))) (q (q (w 0x2ae39989b31569 0x2452022c3cf0089 0x11406cc8970c36 0x63e2f98766808b) (w 0x18d452d8463081d 0x1194012863883db 0x18b4409402588c6 0xd4c10d8336847f)) (q (w 0x9be0a38cfe8437 0x2b6a13ac0fd07f1 0x156456d428b8a86 0x1bfc10b42c78aea) (w 0x17f420742e98d86 0x1904047864485df 0x1bfc047c7a3042e 0xe1a180c6c30d92)))) (q (q (q (w 0x197432043338af6 0xcd63bf8203042e 0x1aca1c3ca230d65 0x1e0404743e58cde) (w 0xfe661e8842811f 0x2e720f6c4c503d9 0x112200c52b029a 0x319a232c0d907b2)) (q (w 0x283c20044678af6 0xa142f24401829a 0x180452f44c984fa 0x1ac22c0c6350c6e) (w 0x276a2cdc3250646 0xbec5e545af849a 0x2eea300c57b0b63 0x17fc3b346478562))) (q (q (w 0x1a9e21785a88ccf 0x18d2354cab917cd 0x2344e246b99672 0x180e18186028d7f) (w 0x15d2364c5731401 0x184c49246d383ca 0xd4440a46eb9302 0x1bfe58d82f88df3)) (q (w 0x1c0e4c8852b1299 0x1a32389c0810585 0x1e0e3d383e90d3a 0x53e36086e5029d) (w 0x1362372c9970335 0x1bfa3cbc3f707f6 0xfb237fc1f10186 0x2d623d1c34d0582))))) (q (q (q (q (w 0xeba3e4c105143a 0x14ac35143af8df6 0x1f5e03f89e28df7 0x2c2a3fdc3ad1039) (w 0xac266486d85aa 0xa0c648486f9482 0xadc3eb488d8512 0x225e30d89188faf)) (q (w 0x182630986091245 0x247a45ac2d31615 0x16a2468c61b0c32 0x10d4283492d8b7a) (w 0x24a2283c699098a 0x20e2497c98b08fa 0x30743f848ab9156 0x2b043fa47f1951a))) (q (q (w 0x3ec3f64931951a 0x2012499c4d1187a 0x24f63fc893b8c26 0x32e212ec25d18a1) (w 0x14b44d74981801a 0xb6c64e4a0f96a6 0x287620884d29437 0xb0a510c3511731)) (q (w 0x25ac4b04a39942a 0x186c307892292c3 0x1f9c1a887cc94a3 0x29b622385e494bf) (w 0x247c53ac2e11a41 0x336430c8a511976 0x26d442b4a7b8c36 0x123e4a0848e936b)))) (q (q (q (w 0x2a0629d85370e91 0x2a3619e82990709 0x1ccc1c1829307d5 0x2aae37786ed0e4e) (w 0x2072558ccaf1099 0x309a560c917028a 0x2aac4e282970536 0x1a2258dc39f029a)) (q (w 0x23e22c4c5890b0a 0x41445b4b37966e 0x2d443af492b9256 0x2d4603880ae9673) (w 0x2da5a9c03d0159 0x3c6674b5b8262 0xc8442d4b678012 0x26542bd8a5c9767))) (q (q (w 0x152c07681889797 0x2fbe075813897cf 0x301e0ac815710d5 0x33aa549ca931305) (w 0xb846554c1d88f2 0x31ee1708d2298a3 0x2ba648c03d0271 0x72c3e24cb98256)) (q (w 0x11f446f4ccf8386 0x33861a8868e99bf 0x249a37cc6f9105d 0x3262671c8b306a2) (w 0x20aa3c7c78f06a2 0x3c3bb4cf588fa 0x1db267bc00d0012 0x33e60068009001e)))))))) (q (q (q (q (q (q (q (w 0x191267dc1c31039 0xa3267fc2f1091a 0x14ac4a3428d80de 0xa1c0c44d03930a) (w 0xa0c64e4d0b8792 0x344e23e89249a23 0x206268ac5fd0ecd 0x27cc47c4d1b8356)) (q (w 0x347613e898093e7 0x6ac40e4d1f849a 0xeec4b94d259082 0x6d43e243bb877e) (w 0x216c64d4d278356 0x141625e85049a53 0x2db66938b6d0f8d 0x349e467808d1075))) (q (q (w 0x208a695c1ab1621 0x1b2c5464d2d834e 0x2a3637786f10e4e 0x23e2507c1ab141d) (w 0x1fd2697c8070392 0x1fb2698c1b70362 0x34a2699c1b70392 0x21ca694c00f12e6)) (q (w 0x21ce007800d0012 0x34d60d881ab0fd5 0x34d43f681bd101d 0x2c1e2f88b069a6b) (w 0x21ca67cc96919f1 0x1f745b348739286 0x207429e892896cf 0xb5c1718cf89a6f)))) (q (q (q (w 0x6d40e387ec9a73 0x1f1c0d887c29a77 0xb5c1fa4d3b9a76 0xee44b04d3d83ba) (w 0xef41dc88729a7f 0x350e42d89ec9a83 0x26726a2c5f11905 0x34f26a3cbe1142a)) (q (w 0x1a40594d3d877a 0x14fe1de853e9a93 0xfd222fc45f0a41 0x27ea6a5c3b103ba) (w 0x245a4fdc00d0012 0x6640468d27029a 0xefc3a64d27833a 0x1d3663c88d2877f))) (q (q (w 0x137e01a84df15d1 0x2ba60ec853f07e9 0x60a67bc82519ed 0x35362058441113a) (w 0x128c0af8a5318b1 0x1e862c687a09a9f 0x34e2499c32f1265 0x84427d4d3985ba)) (q (w 0x2f1e2c38bc689f7 0x123a5bcc58716f1 0x6cc3eb448f920a 0x341e0d58d068faf) (w 0x7b22c0c2130b01 0xb6c2c041ed98b6 0x2d0e0e18b428b03 0x26026a6c7511a99))))) (q (q (q (q (w 0x5d433d4d518502 0x354e10a8a230d66 0x14226aac27106fd 0x14cc40b45099706) (w 0x6b43e24d5791a6 0x2c5658a87ec9ab3 0x356e42b81a51061 0x357642881a51055)) (q (w 0x2bd26afc3b90d29 0xee41fa4d618a86 0x2c540d28d589ac7 0x3c0fa8c669ab3) (w 0x25120fac009001a 0x248a6b2c827028a 0x25de4c989770c2e 0x264e4c2861112f9))) (q (q (w 0x359e4aa86171231 0x1f7a6b4c6171251 0x211a6b5c0810c2e 0x2db65b687db1a5a) (w 0x34b646e861111b5 0x35b64a28611128d 0x208a6aecd5d100d 0x14ac4a24d6f834a)) (q (w 0xe045cf8c129ae3 0x2cfa6b9c9b313e2 0x14cc6494b3f874a 0x35d617181ec9927) (w 0x184c48f4d778aea 0x25f66b4897c9af3 0x25cc2c7885b0c9d 0x1f1a1dfc3bf0d62)))) (q (q (q (w 0x356458a880f0372 0x237c30588da962b 0x35a616e83f49ab3 0x35ee4c4860b12f5) (w 0x2da6bec1f71929 0x34cc41e4d7f80de 0x71c3e84d819a62 0x2d40bf80b0838f)) (q (w 0x121c292856e82ff 0x1fd22b7c5230a42 0x75c09c41c7838e 0x346c41e4d8381ca) (w 0x36160eb81869a37 0x2e5e3158627172d 0x346c0e181b7101d 0x23a40db88409a37))) (q (q (w 0x36262a8851e9b0f 0x213647a81b71099 0x1cc643381b70e61 0x20ba6c5c03f015d) (w 0x75c0594d8d8aa2 0x3646661805c9b1f 0x172516ca2d081d 0x36561ec8d9391a2)) (q (w 0x13ea6cbc6151009 0x36666a28aa304fe 0x8240fc8aa316c5 0x1726cdc1fb03ee) (w 0x9fc6a24d9d87b2 0x19640894d9f9546 0x368630c88f48227 0x368e46d8617119d)))))) (q (q (q (q (q (w 0x44a4bacd7912e9 0x185c4904d79874a 0x1724bac9750c22 0x35c32a4da587ba) (w 0x7243e140d781aa 0xe444204da78396 0x6dc6324da9909e 0x1dde0e187769b57)) (q (w 0x1f426d6caeb0ac1 0x70666788190382 0x333e42581b711e5 0x36be393839f0801) (w 0x1fe26d8c61912f5 0x17dc5c34db3835e 0x129c32a4b87880a 0x110c28d43038606))) (q (q (w 0x13942758a2c9b6b 0x20442c68ba49b6f 0x2e962768db69023 0x2ad26dacdb515f9) (w 0x3cc5d74a6994d2 0xfe649983f8975f 0x2e62499c9b11961 0x6fc3e149b18bfa)) (q (w 0x2b542518aca9b6f 0x2b2e2728a1316fe 0x36e6205849d15f9 0x36ee0dd81c50f89) (w 0x35f26dbcdb70fd5 0x19645374207840e 0x81a6dec3ad1afb 0x57c5fe420783f6)))) (q (q (q (w 0x36fe2da8a7c97fb 0x16d42d382410c95 0x2b246dc464b9992 0x36de6dd8db69b83) (w 0x23a2498c931115d 0x25fa6ddc8f70c26 0x24826e1c6090c1a 0x95c37689470d7e)) (q (w 0x309e1f58c270e66 0x1bbc5128a4306b9 0x1f121aec6ed0e66 0x14423e2c1b30352) (w 0x2043f44dc5829a 0x3726606895e9b8f 0x34ec3ff8ccd108d 0x34ee6c38918999b))) (q (q (w 0x361e4ab81b711ed 0x1f526e5c1b711d9 0x373648c88e90396 0x213a6e5cdcb1089) (w 0x11f44c54dcf9b0e 0x27c451285d09ba3 0x2a4435e87330e6a 0x1fe42aa835b1582)) (q (w 0x13bc275839f124e 0x247448b88e909da 0x149448c89211252 0x17416a87d09523) (w 0x206441e8a670f82 0x299e5a082b1148a 0x20c447f839d07d5 0x1cec37a86cf14ce))))) (q (q (q (q (w 0xac45a083910ed2 0x17416a87d88723 0xe7c1ae8c270f82 0x21144a788ed198a) (w 0xb543f047d98562 0xd7461387c100ba 0x213c4c288f7073e 0xac43ec8b410722)) (q (w 0x13ac65f81ed0aaa 0x6ec40e435d8a4a 0x13bc27585550ff2 0xe4648c891d11d2) (w 0x1f6621e8b4119b9 0x299e42281a91041 0x20f23ecca430fb2 0x309e40c87f5034a))) (q (q (w 0x20a23ecc2570fb1 0x309c3ec884f0352 0x155458a82d500ba 0x13bc2758cbf03da) (w 0x95c02e47d98a4a 0x5340f68cdd05aa 0x332c423874f073e 0x257c49f895711de)) (q (w 0x95e1c885250fb2 0x34ba3ecc1af0fd5 0x34ec4514ccb88fa 0x15b4494891711d2) (w 0xf416e80b69a5f 0x375623e88d49ba7 0xf746ebccd900b9 0x118c57585689bb3)))) (q (q (q (w 0x3672575c7070af6 0xf3c6eb4ddb9636 0x334c07b89989bbb 0x31062c58c409333) (w 0x25126efc61711e9 0x186c02e49458c2e 0x101420385609bc3 0x1ffc0e287da9bc7)) (q (w 0xf745254da79b4e 0x379e1ee8de09bcb 0x37a64a38613122d 0x36bc6f5c7350d79) (w 0x24fa6f6c91919c6 0xd446f54dcb9b96 0x255c46089831b5e 0x1741ec8ded0c26))) (q (q (w 0x118c6d64deb99b2 0x23a26d6c7070af6 0x251448b4ded9bbe 0x5346018dc4928b) (w 0x37c63098d869bdf 0x21bc6dd8deb1a76 0x37ce1e7805c9bd7 0x221a6fac46315a5)) (q (w 0xc1a264c45d0992 0x23446f94887879a 0x26126fccdad1bef 0x22ca6fdc9290c26) (w 0x370c4904dfd87b6 0x31dc49f46098c12 0x8542c58b6298ef 0x252430689169b87))))))) (q (q (q (q (q (q (w 0x3806048877c9bff 0x24a2200c7270801 0x262a701c98b0c1a 0xe445484e058c1a) (w 0x15b45758de70723 0xe4412b835c9523 0x2bac54886090ada 0x294c26d85a484af)) (q (w 0x95c33f858b0b1a 0x13ac2768ad284af 0xe460d487d886bb 0x1034231835d12ed) (w 0x95e12b84c50ad2 0x24743098c4112c9 0x95e12b867f0ab2 0xf3c02e8aeb19b1))) (q (q (w 0x129c443435d84ae 0x8545298dc30ad3 0x221e56989768fb3 0x19fc56a835d08c6) (w 0x13b427582570fb2 0x3764697425786f6 0x246430481ed0562 0x37aa1aec2571b5a)) (q (w 0x95c6d6861b1b4a 0x95c6d68de906ba 0xd74302860886bb 0x13142b0840d1b5a) (w 0x1034443435d84ae 0x36bc59647d988c6 0x1f62443c8411a76 0x95c26285611bc6)))) (q (q (q (w 0x221c4744a9186ba 0x7b2443c919122e 0xd744ba4b2d8562 0x2cd41a78dfc9a5f) (w 0x7242b887790e76 0x246447487f9073e 0x370e151805c9b5f 0x25dc30d85e503da)) (q (w 0x149427a8daf1bd7 0x11741ae8a911a5e 0x131412b856108c6 0x2a446f588869523) (w 0x118c292835d1a5e 0x131412b856108ba 0x2464309895686bb 0x37e46ee835c910f))) (q (q (w 0x211a1aec25706ba 0x25f235fc93f0d7e 0xd7412b8dfb1b5a 0x21040d987d484af) (w 0x6a4423435d91d2 0x2a4668d88ef1046 0x364a697c2d5063d 0x2fc42b14daf87ba)) (q (w 0x37ae383857b08c6 0x2e326fcc60d12b1 0x1f642b14b8d880a 0x2f9438c89768fb3) (w 0x382604987309c0f 0x382e1ce8bbd1621 0x71e6d381c711dd 0x162c52985690c9d))))) (q (q (q (q (w 0x103a2b4ca01042a 0x154c2ab85690b22 0x83c2c883be8ad3 0x294402e43bf842a) (w 0x383e5a083809c1b 0x2072708c4eb1401 0x331c6dd84730b42 0x1bd44f88da90a26)) (q (w 0x221c2b887790ede 0x22da663cb411522 0x331c4a688ed1442 0xac45488a2d0e0e) (w 0x14941ee83d903da 0x118c5c6837b140a 0x23a2510c4c50ac6 0x37ac6fa4a2d99f6))) (q (q (w 0x17466c8cc7971a 0x281470885631442 0x288612b84c506f6 0x33ee48e861312c9) (w 0x7b42d482a500b9 0x10d4217897519b2 0x288412b8cfb17ca 0x36a66208ba699f7)) (q (w 0x95c510855f19f6 0x28165028e109443 0x18224e0c9c111f1 0x37ac4bb4cfb9442) (w 0x95c5028a2119f6 0xf6445b4a0586f6 0x256430689189c27 0x28142ad8a211c2b)))) (q (q (q (w 0x21644bb4e1784ae 0x26b2285c50b1c33 0x385c67d850b18ba 0x157c2ad8a21098a) (w 0xfb2285c257140a 0x37742854a058fe2 0x15a627585689443 0x37e45d3855f198d)) (q (w 0x28842b4891912a6 0x15a61bd82570a16 0x95c6f58b8d0fb1 0x28842b4856d098a) (w 0xefc70c8be48ad3 0x15a42af83c11b52 0xefe28582571442 0xc741e3828303d9))) (q (q (w 0xdec3b3857d13da 0x118c12b8669186e 0xefc27684c50ac6 0x15c46658a2c8a17) (w 0x383c5cf85108ad3 0x27c43bc86cf1682 0x142c304457d8ede 0x1f660a28d728a17)) (q (w 0x95c28583630c11 0x2cb4380450b877e 0x24fc2928821037a 0x19a42628c37072e) (w 0x13d43fe84ed04ae 0x2aea4f6c8ed077e 0x1e443b44a2186c6 0xe5c1e0850f11e6)))))) (q (q (q (q (q (w 0x28a42438347087a 0x294c52c89651002 0x2f944a98943123a 0x13b412b85250a16) (w 0x142e1df84f109ea 0xe0c32884190e55 0x298c34a8255063a 0x19a44ed85c10bca)) (q (w 0xfaa20cc145072e 0x37c20c895908f6 0x1ccc373817101ba 0x23bc0a281bb1ae6) (w 0x21d448c87ff1046 0x19a42768951120e 0x304a06ec39709ea 0x1c0440c81451806))) (q (q (w 0x24403081a10346 0x5bc15182e504ce 0x1944243804f1bde 0xac44b98255063a) (w 0x17042ef85e514c6 0x19a41bd89db1776 0x35cc40e404f872e 0x72438040df9582)) (q (w 0x1fac40c882b0572 0x15f41ee805d0fb2 0x37402785690ede 0x13e1cb84f50cd2) (w 0x28d47078b9f1b89 0x69435f86ef0e4e 0x246402e83d1108e 0x19a43ff83cf1046)))) (q (q (q (w 0x37c3ec8cf481bb 0xf4469a857081bf 0xd8c06e80df0ede 0x13d433484ed009e) (w 0xd3c709404f872e 0xae439d805d166a 0x15a438089490ef2 0x6f41cb88ed13da)) (q (w 0x24fc27a87fd1042 0x113c231845d009e 0x19a42628c370ac6 0x13b429282570a16) (w 0x245c49f8a21077e 0x113c231845d009e 0x13142928563186e 0xefc12b866909da))) (q (q (w 0x31045f2404f8a16 0x13c4285804f0abe 0x2372027c257077e 0x1ed206ec8cf0c26) (w 0x159406e83d519b2 0x203a06fc04f1836 0x309c1c887ed0376 0x6f63fd892882e3)) (q (w 0x25dc6248df515a9 0x306c2b280df15d6 0x37206fc56509da 0x95e6eb804f07aa) (w 0x18121c8c04f01b9 0xb845af43bf997e 0xb5462f441985b6 0x233c6ea88de88f7))))) (q (q (q (q (w 0x1596110892c8a17 0x15a620d82290b55 0x368a2bec8d90cfd 0x95c06f857d1b5a) (w 0x183446f457d809e 0x13c6f088ce8c0b 0x118c22e82608d7f 0x95c620867e84c3)) (q (w 0x364a06fc0df0ab2 0x13142b0857d04c2 0x37e12b80df1b5a 0x95e02788d91c22) (w 0x1de41cb834f0f21 0x13d42b88c370fe6 0x205c0e18525098a 0xd8c66f426191aa))) (q (q (w 0x23646638cde8ab3 0x13c06f88d5119e 0x15f61c88257192e 0x2f944678b9b19bd) (w 0x1b9e06f804f11b2 0x1b9c06f88d91c0d 0x95c46a83910afa 0x4b40c34391809e)) (q (w 0x232c33482608afb 0x9842af84e684c3 0x2352130c8ad11b2 0x95c1c882610ab2) (w 0x13e06f804f119e 0x95e02783d51bad 0x163c130c859081d 0x37ac3838bf10aae)))) (q (q (q (w 0x1f1a1c8c0df0af6 0x364a2acc80f037e 0x95c1c8804f07aa 0x1b9e51689188723) (w 0x23423c8c2b1063d 0x95c1ea805d10b2 0x13c1db8a2917ca 0x2152027c0df0722)) (q (w 0x292a06fc95d036e 0x25cc6a1425787aa 0x1f6630d88ce8723 0xf4c02783d90d7d) (w 0x1f142ac404f809e 0x1afe55f89268ab3 0x1f1649386131305 0x1fae6498a991069))) (q (q (w 0x1fee1c08a991701 0x1bd443ac46f0335 0x11ae23585130ed2 0xac403c8219055d) (w 0x1c8c1f6819d0676 0x214a46cc73b0dea 0xdcc341492d87a2 0xdce1b1820d0b82)) (q (w 0x20e24a1ca13147d 0x1721fccc3d07f2 0x285426c495185a6 0x220c2c58ada92cb) (w 0x19a42a985570a8a 0x314c420455389da 0x304a48ac9151166 0xf3402249ed93ea))))))))) (q (q (q (q (q (q (q (q (w 0x2856040819c93eb 0x1af2510c0690311 0x30c2516c9c5132e 0x15d251fc13d0dca) (w 0x4f40cd4a5383da 0x12d4062873e94b3 0x12e405c873e818b 0x16e41b282528973)) (q (w 0xa1458542238446 0x2e40cc42538ece 0x249205cc0f5024a 0xf7407ac8a70c36) (w 0x6dc1b2c853050b 0x5f60be80ae8e7f 0x2f92531c60f130d 0x2adc4b04a999b16))) (q (q (w 0x2ade1de83b902f6 0x23ea55dc60f114d 0x23ea55fc73f07a2 0xb744b04ac1879e) (w 0x4b407580ad1a7a 0xb8c531412b8256 0x4bc5744a6391f6 0x229c53180ad007a)) (q (w 0x25ac034805b1582 0x2b63f2880911f6 0x25e2097c36b12c1 0x2cec60785a90c16) (w 0xb8c16e898712c2 0x298e416807100de 0xfd4097c371025d 0x2adc057806f14c6)))) (q (q (q (w 0xb40198027006a 0x23ec06780ad0e8e 0x9e41687e51012 0xfd41dc8c8912c1) (w 0x261a01ac06f025e 0xd4056c2e31a26 0xb745a94035905a 0x61c1de83b912c2)) (q (w 0xd641680350256 0x1d6c26b84711249 0x5345db819f0de2 0x147c49c894b0a56) (w 0x6143a380d30216 0x263c01e80b700a6 0x23841dc83c112c2 0x1e40798d4b07ea))) (q (q (w 0x3002095c12f005a 0x29416e896101d6 0x15f469e412b8256 0xd4095806f077a) (w 0x20243f2882d004e 0x214c0d881b50356 0x1cfc47d81a3157e 0x34f45ad8186804f)) (q (w 0xd616b806f077a 0xd40758dd312c1 0x61c01e8d3e8257 0xd4097812b0272) (w 0x6046b489608257 0x25822bec12f01d6 0x4e401e80a91ac6 0xd4097812b0afa))))) (q (q (q (q (w 0x6d40d587e5105a 0x23ec0d183d110a6 0x26201ac0270e7e 0xec0c980b300b6) (w 0xf3c16b806f016e 0x5e464889608257 0xfd22bec12f0772 0x4ac097857d015a)) (q (w 0x6d40d587e5105a 0x9c39f88fb0346 0x1cfc47d892d006a 0x20240d8892c804f) (w 0x9e39f88fb004e 0x68c013857512b5 0x261c1e78aba806b 0x256c0d18d77015b))) (q (q (w 0x6b4496412b804e 0x4ae404812b0fca 0xb8c3f281a71259 0x15d42aa882d03da) (w 0x256c0d184ff12d6 0x2b6056812b004e 0x256c4b584ff1401 0x223c416412b804e)) (q (w 0x9c4ad896b037e 0x4be3f280ad11f6 0x6a442983dd1575 0x256c4b5885f105a) (w 0x4bc05688fb004e 0x16b41a88ce88afb 0x18d431788c50562 0x263457a846307b6)))) (q (q (q (w 0x4ac4c783ad0a02 0x217c41681a910a6 0x9c4ad857d130e 0x4bc05688fb12d6) (w 0x62409980b6804f 0x9e01380348257 0x9c40481af06c9 0x622013c0ad11f6)) (q (w 0x2c2201ac06902a6 0x6b43fa40ad950e 0x46408a8866825f 0x15f64b2819e86cb) (w 0x1cfe178813d0f91 0x13623a3c75d09a5 0x29a461d488f97a6 0x5be0b78854925b))) (q (q (w 0x14524b0c2cf00b9 0x117422447638ec6 0x29a617888de94c7 0x2ade3fa80fb115d) (w 0x143a3f8c7f11261 0x155c0ba49318a4a 0x2afe65387589577 0x172560c2f10679)) (q (w 0x15143644aeb87aa 0x2cb62ff8c448d93 0x1ad258ec5ff1639 0x17fc55184c904fe) (w 0x3dc0d78a0c966b 0x26660d78998941b 0x135259dcce311d1 0x1c3412c4b5381f2)))))) (q (q (q (q (q (w 0x9b40288453087e 0xe141c08dc50a2a 0x1e7c3ce86cf16e2 0x2e72028c14d0c8a) (w 0x6a440e443f8a66 0x19ae09f866a88a7 0x1c3604b803b0169 0x2e4c23283d71085)) (q (w 0x23ac1e589f4971b 0x14ac2b848eb971a 0x2e3614a8aea93eb 0x1125c9c0e50311) (w 0xa7419d404587aa 0xca61918328973b 0x310a5cfc23b1799 0x16b44d34bb783b6))) (q (q (w 0x269e31a862f0562 0xbba022c04501b1 0x92425e863114b6 0x19a42e08cbd0ca2) (w 0x9263a0871681b3 0xbbe35285cd0a25 0x12343b2875b1611 0x1ccc3d38b0e8b9b)) (q (w 0x1d0632c89f88c63 0x54139831914fd 0xfb405c81250472 0x214211cc19d0252) (w 0x13ac565431987a2 0x29fe1cb8cfc93f3 0xfa2565c1a910f9 0x4743b642398472)))) (q (q (q (w 0xe7c66e4117822e 0x299e53388ec823b 0x134c26b892b1089 0x238c1a888ca89a7) (w 0x214c01382c2961f 0x53446f4bcd918a 0x34c44774bd39292 0x116e22d8b7897e3)) (q (w 0x1c9c512845906fd 0x19ae66b866a88b3 0x3344600c9f7167d 0x28446584c0385e2) (w 0x306e07d8c0f89ae 0x309e6588a0b0d79 0x20b44a5844116d5 0x2d0c09d814d0dd6))) (q (q (w 0x256c404834f1332 0x13b427a84f109ce 0x23146f3885312d6 0xf3c47d839f07b2) (w 0x135a5a1c61b114e 0x28645e68c3788ea 0x214c46281050dda 0x11f45858986987b)) (q (w 0xac4404850112b6 0x30f43998a4519a6 0x2d0c49c861712f2 0xf6447d88c5073e) (w 0x214c30d88a7079e 0x2eea453c0271bce 0x256e5518d4504fa 0x9fe35a827f0bc1))))) (q (q (q (q (w 0x1722f0c60d1249 0x185402e4b438c1e 0xd44453898c987b 0x263c1ec88c5114f) (w 0x24e44d68808931b 0x31065e6880981ee 0x252c3768625033a 0x263435e8a2d0e66)) (q (w 0x214c013896b131e 0x1e41ec88c5050a 0x24941548bbb055a 0xaa62f88ae280f3) (w 0x103c22e87670f29 0x17c42f2896b0552 0x2e2a154caa30afe 0x17c45f98bbb0b6e))) (q (q (w 0xaa6551857f0552 0xaa615482a31775 0x24e4208810509b1 0x11042438b130b56) (w 0x159c5b5851f0bba 0x4f44bc894b105a 0xe0c30b813b029a 0x214c4b589b31432)) (q (w 0x177612a8925050a 0x9c39988a70d79 0x98c15585dc905b 0x29c22eec3d9118a) (w 0x252c49c8c330c4a 0x27145e680f30276 0x25ac0408a150f82 0x1f061428853004e)))) (q (q (q (w 0x86456288090675 0xb5435c82af0816 0x17744c687c10fca 0x2314142885312d6) (w 0x263c1cf807907b2 0x24940b486ed0552 0x2046208a1480f3 0x1e42028d2f0fca)) (q (w 0x20b4376861712f2 0xf6446282a9131e 0xa14429802712d6 0x24946f08925130e) (w 0x9e47085e10dd6 0x249403cc3cf1bc1 0xfaa013c02711f6 0x16bc5dd42858dca))) (q (q (w 0xabe20289ac8553 0x30122d7c34f1499 0x2b422eec34f035e 0x5f22f0c139086e) (w 0x19d456e417782ee 0x78c05b417d8d32 0x4144b282c28ceb 0x1b960d78bf08d73)) (q (w 0x1bae6c087ff108e 0x254a3e0c9b5108d 0x19b468047e5999e 0x3ec26b480986c2) (w 0x229e06a81f6905b 0x2102462cc011621 0x170427e48e19b66 0x23ee1678caa8b83))))))) (q (q (q (q (q (q (w 0x5d2492ca5b081d 0x163c6a841758a9a 0x19bc24e86508b1f 0x252e6c48a909273) (w 0xfd24b2c5ff17d9 0x1f424b5c2dd06e2 0x156440c883d034e 0x25e66b085748ab3)) (q (w 0x25aa372c1230dc9 0xb8411141e383c6 0xd60e680348447 0x16ba206c40d170d) (w 0x32fc56945af835e 0x261e0c98d2692d7 0x1daa4c6cabd1a99 0x6a451f41ef83de))) (q (q (w 0x16162c28b9e8ed7 0x1ad24dac3551835 0xfec0624a3f8bfa 0x134626884d2818b) (w 0x2a62269c1d71971 0x10241574a4d83ae 0x27e627689f8855f 0xa1206cc20f01b1)) (q (w 0x22107c07f056e 0x1362142c37106d6 0x2aa441c4a718822 0x57420d81fa9533) (w 0x128c6a78c5909c6 0x2154246871a9553 0x371c42b4ad1908a 0x2b7630d891695a7)))) (q (q (q (w 0x2b8e69a8d6f0ffd 0x216a5c3c13f08d5 0xf3c6c341f383e6 0x5341ea88dc9717) (w 0x1743098de908d6 0x32746814b9f8c36 0x1741658b8b173e 0x221c30986090c36)) (q (w 0x2e7e3038b749717 0x17cc31a8d1f0c5d 0x1540c84bcd8bce 0x62a02ac16d02ce) (w 0x53446741679a16 0x99a5f8c841122e 0xc1432a4c0199b6 0xc4437f4305894e))) (q (q (w 0x37e06f88fc8623 0x22b2620ca9910a9 0xd444c44b0f961e 0x2e8a621c8c311f2) (w 0x2c45504c49979a 0x131e26386848163 0x27604e82891661 0x360a144c3510d79)) (q (w 0x14ac49446858216 0x317608580da9543 0x290c40b83ad11c9 0x317e33886d89487) (w 0x245a02ac0550315 0x185c4bd4aa19542 0x12bc2914c91924e 0x163c2f444af8a42))))) (q (q (q (q (w 0x13ac4b545238bbe 0xcf450884d88bd3 0xe7c178898e9927 0x17924c7c383070a) (w 0x1314605435986b2 0x23bc0df87da9817 0x12620e0c1c11046 0x21e40b844998cda)) (q (w 0x12642914c978346 0x307660e8570994f 0xdfc026826b03dd 0x28fc2074cb98702) (w 0xb346304a3f97ca 0xf3c3754cc78592 0x2e565ca8ad49997 0x20f440781711601))) (q (q (w 0x33462da8c0a9603 0x214466bc60f1b39 0x2c0266dc84b19a2 0xd6e41e87ed06b6) (w 0x174c10b824905e9 0x1444287863f0186 0x21142468ad10e82 0x13bc42140c390aa)) (q (w 0xcbc2c983570186 0x2e043db8a6b13e2 0xf3441e83ad10aa 0xac4314838a8187) (w 0x92634583e70b5a 0x1cec4d1835b0186 0x2a0c5c087bf0f7a 0x203c1e6883d075a)))) (q (q (q (w 0x30f2061c85510ae 0x30c4298cad07b2 0x2b24500855519b6 0x2902061c5251096) (w 0xbc43f5402b8056 0xd5e1d6884885eb 0x20f42d686d10f95 0x1cec54182490d16)) (q (w 0x2e043de89a30f7e 0x334442a852510a6 0x280442b8a2b0056 0xf2c62042499096) (w 0xe2e2468b3c86b7 0x20ec1ad83570491 0x28ac668885505ea 0x30c41c802b10a6))) (q (q (w 0x280442b8ac9108a 0x13344258555101e 0x30e1ea8d2c8057 0x25d2124c6170ff1) (w 0xd5e2a285571b52 0x25da1adc7610a25 0xdac1fa435786ae 0x230454f898287cf)) (q (w 0xd444d3450f91ee 0x174e30988288a23 0x234c09f8b41102d 0x2ee40cc413f998a) (w 0x1b462ff8ab88c53 0x23a22e9c5d31039 0x202a3a0c81d073a 0x23b23b0c8fd19a6)))))) (q (q (q (q (q (w 0x32da3f5c7fd069e 0xb3c69048438c26 0x21440d4882a9093 0x2a7e4f28ad490a7) (w 0x135a470c8e111d1 0x1bc43ad8ad188da 0x2f8451b8c129603 0x27fc4ae4a37891a)) (q (w 0x6fc0e1880b0fce 0x9fa0dfc96f0376 0x1dac46a427f8bf2 0x25be411884711de) (w 0x2b2a5dcc57b01ad 0xf92547c39d151e 0x6ec41143e58aba 0x31060ba8ba69827))) (q (q (w 0x2674656c3d51195 0x189c3474cc58dea 0x23f43f88cc50f62 0x23fa66dc60f00ba) (w 0x27d43478cdb166e 0x23f466287790f62 0x3dc2b686e50fe2 0x53a59bc7f5115e)) (q (w 0xcec658801b008e 0x1c8c4e881990172 0x1a343d886f50dc6 0x276c47f8659189e) (w 0x15b4372886511ce 0x32c465640b981ee 0x31f2627c0f70e46 0x1ec434785ad0172)))) (q (q (q (w 0x23f459b8c4f0ef2 0x2e63fa87f1115e 0x23fc4ed862711f1 0x1cb434786590b5a) (w 0x10ac25c46278f62 0xcec00d8085166f 0x27440cc8129024a 0x189c37a86e30e46)) (q (w 0x239c478857108ae 0x3dc2b686e510ca 0x1c8c5ce89d08c4f 0x17431387790dea) (w 0x23f43fa80f70172 0xb9205cc7f1115e 0x23e2154cbbb0552 0x27f45d146278c1a))) (q (q (w 0x6cc42846e58be2 0x4ba432c8f90fc6 0x4be47987d1176e 0x6cc3e187dd176d) (w 0x15643a7812f035e 0x12342e68dc4825f 0x23c632c8c3a8fbb 0x3372130c23d04c1)) (q (w 0x4340d0443d887a 0xc9c0c649fd812a 0x3be005806901de 0xc9e246814d0a29) (w 0x2e7640286111005 0x26720f9ca1303e5 0x2fba4cbc6bd132e 0x6a4412435f86be))))) (q (q (q (q (w 0x2a4427781709427 0x23cc509884a9747 0x2fbe30d881c9427 0x1e0a61dc5f50bc9) (w 0x1e0e3af8a190e76 0x30b2627c60d1039 0x3164554815d02c2 0x54c04881a082c3)) (q (w 0x260c549843c9553 0x13845fd443d91c6 0x25cc5824a93985e 0x1bc6c74b0593f6) (w 0x7345544cad85b6 0x331630a877c9553 0x336e1dc83bd001d 0x19442cf80d109c5))) (q (q (w 0x9ba2cfc6930c9a 0x1f60ce819900fa 0x9be2928bd70e05 0x15d2013c3d5004d) (w 0x284094428b8516 0xed42ff86b48143 0x4ae0eb812a99bb 0xaa61548d1109f5)) (q (w 0xcea013c02701e9 0x27dc52c40f586aa 0x11bc0ce4b3f967e 0x285a674cb0119bf) (w 0x9345e74cf588da 0x10142fe896a979f 0xf341ec889092d7 0x33ee0d68a149123)))) (q (q (q (w 0x20621e4c88d0791 0x18344034cfd828a 0x24f2689c7f91a17 0xf543f94d1f93ca) (w 0x17416987f5073e 0x17ac31a87f90c36 0x1a243d48a250d3e 0x200456a8d1f0b5a)) (q (w 0x182c40142d39a26 0x201c2f985e89a3f 0x200456a84ed1a3e 0xa8c30d87b48bd3) (w 0x1fd23dac5f31466 0xac41e983f1140a 0x25443fa4a058346 0x28143f98a450c36))) (q (q (w 0x196434487b10e76 0x1ed40138b7f101a 0x202c27585750346 0x27942d687f909da) (w 0x2b542f986350562 0x17a62f4880109ca 0x1ea451282d31701 0x13c01386590d12)) (q (w 0x14945008ac9101a 0x13ac4f285ad0bd2 0x13b4405880115aa 0x1ee2169c7f91a16) (w 0x13ae01386570946 0xb4e3fc82d31275 0x201a124c2491005 0x7bc1c145e98c1e)))))))) (q (q (q (q (q (q (q (w 0x1fbc30d87f88f53 0x9a3dcc3dd0f6b 0x24ee20887ef98d2 0x289a08ec52b0239) (w 0xd24a8c5270a52 0x1ee4699403581de 0xa4461f40ef8ffe 0xf3c3da429185e2)) (q (w 0x1ee661580268f6b 0x1f32200c401004d 0x20449345998b32 0xf4442747cd8fce) (w 0x2dfe07b82d2940b 0x147a2c8c5911765 0x19540134bb38a8a 0x30ae6e080268cab))) (q (q (w 0x320a383c707004d 0x112634c3cb0af6 0x33040cf4d0b820a 0x3306082814d19fe) (w 0x2cc24f0c9e1004d 0x16ec3534d1f809e 0x2dfe5bf83f28d4f 0x292c693c2d514a5)) (q (w 0x15640d18a2f11f2 0x114c4744a2f9522 0x156401586d288a7 0x5c4548802b89fe) (w 0x6a4627885289ff 0x172698c4ff1462 0x118c31a82d517de 0x13fc0d486d315ea)))) (q (q (q (w 0x2a4469881711426 0xb0a27fca2f0ab2 0x1dbc37a8a19186e 0xbba509c1050ef2) (w 0x233a177ca35144a 0x186c49489171636 0x17062e0805c9637 0x331a61bc0ef0fe9)) (q (w 0xb2616482cd1b56 0x22cc4678c031039 0xb3642089290ff2 0x1f0e3e381af0f85) (w 0x1f0c0e281b30fd9 0x7160a68b268367 0x19ce5f5867315f5 0x8dc17883491971))) (q (q (w 0x2c9e07c8ce88f87 0x9a601c61b1b39 0x15ec24c4a339466 0x331e55087aa9973) (w 0x128c0134d318d7e 0xbee17d80268947 0x9a17ec2fd004d 0x19b401342ff85fe)) (q (w 0x19c633880268cdb 0x9a327c64f004d 0x1944013464d8c9a 0x194e32980268ca3) (w 0x1a022bdc57b004d 0x272401346818c76 0x105631d84149393 0x12c2324c649004d))))) (q (q (q (q (w 0x19a401344b18c76 0x19be33780268cd3 0x9a24ec49d004d 0x18ec25544a18942) (w 0x12a625480268957 0xc32253c4a7004d 0x18ec184430d8c76 0x1e1e31d87868613)) (q (w 0x2aba2bfc63b0afd 0x2bb40134aaf8c76 0x2b7e56f802695db 0x9a598cb31004d) (w 0x2fac0134b7b96f6 0x1e5631d879497d7 0x9a5cdcb9b004d 0x2d5401349ab9356))) (q (q (w 0x27a64f4802696ab 0x7525efcbdf004d 0x104c01341d58c76 0x60e31d81828827) (w 0x15ca441c883004d 0x18ec3c245738c76 0x26e64dc80268f0b 0x9a08dc11b004d)) (q (w 0x2284013423d847a 0x30b661680269143 0x9a1bbc377004d 0x18ec26e48bd917a) (w 0x2b5e56b802689bb 0x9a28cc63b0a31 0x273c013485990b2 0x2d8e5b18026939f)))) (q (q (q (w 0x13ea5a2cb45004d 0x18ec64f44fb8c76 0x1dee31d877a993f 0x9a642cc85004d) (w 0x2fec0134cbd997a 0x32d665a802697f7 0x9a392c725004d 0x316401347a18f42)) (q (w 0x323e647802698b3 0x9a300c601004d 0x2d9401345b18b62 0x326e64d802696cb) (w 0x9a199c333004d 0x343c0134c1f983e 0x21be43780269a1f 0x9a5e5cbcb004d))) (q (q (w 0x18ec6a94afb95f6 0x263631d898c9a67 0x9a181c303004d 0x18ec6cc46038c06) (w 0x5d631d81749a7f 0x9a6a1cd9b004d 0x13c01340d781ae 0x35166dc8026809f)) (q (w 0xdca35fc63b0d7d 0x18ec55d43738c76 0x34a669480269577 0x9a2a9c553004d) (w 0x18ec36449439286 0x36606c80268d93 0x9a635cc6b004d 0x18ec33e48099012)))))) (q (q (q (q (q (w 0x1a0e31d86828cfb 0x2f2221fc43f004d 0x24e40134bc98c76 0x12be31d84ae9273) (w 0x9a04ec09d004d 0x317c01343918722 0x126624c802698bf 0x9a4c7c63b131d)) (q (w 0x329c0134305860a 0xf961f28026994f 0x9a0b0c161004d 0x9840134bb99772) (w 0xaa631d82a884c3 0x3102549ca93004d 0x167c0134c418c76 0x119e23380268b3f))) (q (q (w 0x9a68ccd19004d 0x31a40134c099812 0x347e68f802698d3 0x9a339c673004d) (w 0x18ec69840279972 0x297e52f87d08c77 0x237a369cd610da5 0xd446de4cb99382)) (q (w 0xe942e883829a63 0x20d22e8c1450a66 0x5a4658483593da 0x352e06e89ed8e66) (w 0x1ad435985fd0cf5 0x5b40c64215842a 0x724077467b8192 0x20a40d5884e81df)))) (q (q (q (w 0x2b9657281829a9b 0x102c220854d0305 0x35460e788369a9f 0x2bd21bcc32306f1) (w 0x182c4614d5380e2 0x14b42e94d61917e 0xa0c35645d39bd2 0x297a356c09d190a)) (q (w 0x297e3d58b3b08fe 0x297c4778757134d 0x1ac432b830b14bf 0xb6c16c82830382) (w 0x14942ff832f0c6a 0x23da185c5450aa2 0xc2c5f64d63987a 0x16fc31c430b8bfe))) (q (q (w 0x32142a6828316ba 0x17fc109830b013a 0x84c5968a22813b 0x344427d430b92ca) (w 0xc2e04e830b12cb 0x20ba596cb4b0381 0x13ea0dfc8fd037e 0x2ae46d044fb878a)) (q (w 0x1ac433781cb081e 0x2ae430c89549697 0x18643ef4d69881e 0x35a45a5840f1572) (w 0x17fc358866f0426 0xb64165805d12ca 0x32742ff86b50abe 0x35a62ff836c9697))))) (q (q (q (q (w 0x286c6b48b4b0381 0x2d2e2ab840e9437 0x2d2c38c86d112e9 0x1ad4358866f1436) (w 0x2c944b285ff0426 0x68c44a4a1b8bfe 0x286c1b18b2c912b 0x16fc44d4b258bfe)) (q (w 0x16fc5f28b1c8b7f 0x36922dfc5ff0426 0x341458e489b8c2a 0x84c0e48c37165b) (w 0x2d2e50d8363164a 0x84c622cc4517c9 0x341650d85ff164a 0x3414599889b11ed))) (q (q (w 0x2c942df874f1696 0x369a44dca1b06c6 0x16fc44d88ef165a 0x286c1b18213164a) (w 0x16fe1098a1b112a 0x17fc1098c451639 0x226e5f98b88912b 0x364227dc89509f5)) (q (w 0x2ae451f4b2598e2 0x13ec1f28213164a 0x23d2592c5ff078a 0x36c451986190a22) (w 0xb2c68e805d1466 0x82c1088b251776 0x195c44a85bf0426 0x17fc1e284fb0d62)))) (q (q (q (w 0x20ea1b6c5ff06da 0x205c46988d5141e 0x2aa27dc32f008a 0x23740a2887d073a) (w 0x14464a3882911ee 0x1a3a44acbc500b9 0xb2c61e4a0f8b5a 0x31cc6618aea964b)) (q (w 0x322c06148db91b6 0x15fc46d861900ba 0x17fc30c88948187 0x1ccc54283ea912b) (w 0xe7455a89b311b7 0x22546b2882711ea 0x35a41b685bf0bfe 0x23b2061c0c30616))) (q (q (w 0x5144a6489599fa 0x23d65bb868a828b 0x2a1659d892711d2 0x30e061866712c9) (w 0x20ba333c35111e9 0x10f20a2c667028a 0xdec5428add14be 0x16fc31785ad00ba)) (q (w 0x14946b482cb05b6 0x158c0618c850992 0x1ad418586b10996 0xdb42ff8c9d0506) (w 0x51444a443d865e 0x16fc31785ad087a 0xc2c0618c851ad2 0x17fc64e828306da))))))) (q (q (q (q (q (q (w 0xa0c5c28666828b 0x17fc66e86b511c6 0x2c945c242838b7e 0x10f647188dd0cce) (w 0x16b461e86671305 0x17fc21e83d50c5e 0x226221ec1450b7e 0x13242b1866f1a22)) (q (w 0xdb41858283087a 0x358a141c1450186 0x1ac426585630992 0x232c1da86b507aa) (w 0xdb418585ff0506 0x17fc35681451ad2 0x195c5d641458186 0xa0e1ab8145828a))) (q (q (w 0xa0c10986d11401 0x5162ff8bed028a 0x84c5008ab906ad 0x17fc0a283970d6a) (w 0x35a461e8a888427 0x158c31a82cb0992 0xc2c10986b10996 0xe5c642836d0d6a)) (q (w 0xa0e06185ff028a 0x298461e87ab1305 0x18d416582830a4a 0x132c10985630992) (w 0x1ad43588c850cae 0xdb40618145072e 0x30e2ff830b0b7e 0x1bdc1d185ed0d49)))) (q (q (q (w 0x8c10f874b0dfa 0xcda0a2c235084a 0x25d2109c33919e2 0x87e1e18c090ae6) (w 0x34ec141cdf11481 0x87c1b6c5f106af 0x87e3f28be50aa2 0xf0c10f836d0d51)) (q (w 0xb6c6bf421f8fca 0xdb463d800e86db 0x1bac5f2803f043e 0x87e0d1874f0fca) (w 0x2fd421c80990169 0xb8c1e78c5b147e 0xdb61e0800b000e 0x17841b58371001d))) (q (q (w 0x61c0678a29076b 0xdb4666807501ca 0x87c1b183c11436 0x2c0d1855d0abe) (w 0x212c0d58824819f 0xfc33a421f92a6 0x19421b6c2e3081e 0xf2c40b84258fba)) (q (w 0x2fa408580d3103e 0xed221cc00b000e 0x1524410843901ce 0x149403b836d0996) (w 0xb8c51d44398016 0xf2c21284fa887b 0xed45f4810b11d6 0x12fc2658549127e))))) (q (q (q (q (w 0x10e41b681ab01ce 0x87c003852515c6 0x68c5b6843d00ee 0x841b18a1b0016) (w 0x10960678a91079a 0xf2c27d8a370ca1 0x3cc5f4810b11d6 0x132c2a483b5108a)) (q (w 0x34d41b680e7097e 0x1dc2128847101e 0x8450d821f087a 0x2a445b683cd06c6) (w 0x68c003800b019e 0xdc400640778a4a 0x35d45b640cf86d6 0xa1466240e79522))) (q (q (w 0xf3c5dd83f500ba 0x6d4008421f85c6 0xb7c1fa401190ee 0x3ac00882850012) (w 0x5b410f8075030e 0x157c2a880770346 0x286c07383cb0782 0x26b4090401186c6)) (q (w 0xb7c00680eb0bc2 0x4400280cf03da 0x39c2af80770346 0x461e683631436) (w 0x1574207831f1985 0x2eec1e7805d0abe 0x440738ccd05c6 0xc7c6ef8d3a8023)))) (q (q (q (w 0x1c6466c4075836e 0x1d3c03a82d500ba 0x296c16a8a6080eb 0x1d3c20780750e32) (w 0x39c2af855d0022 0x1d3c16a8c3c8023 0x103c52d8719109e 0x44073855d0abe)) (q (w 0xb8c21087c680eb 0x44423807503da 0x333c1e08a288023 0x46073801112a6) (w 0x2d0a03ac42f1869 0x1bac4ac8077879e 0x39e0c9855b0022 0x5b641087dd102d))) (q (q (w 0x6943f98a370ff9 0xf340108b7f02da 0x5c41e588eb15c6 0x2b8c2a285250326) (w 0x694412416d8326 0x2b540b641a59002 0x64c5718557034a 0x5b40d880e682db)) (q (w 0xf3c02e80110bd2 0x64c0b6855b0dd6 0x156c1e8801081cf 0xc6430789e682db) (w 0x1baa0b6c0e702da 0x1ca0d2c55b1bca 0x254c207891907ba 0x1bac61b81a50392)))))) (q (q (q (q (w 0x156c2ae855f02da 0x5b60e48c1280e7 0x30dc0b68c6311dd 0x28dc12b88ca82db) (w 0x2b5447583db156e 0x1a6c479881913b2 0x155c2b681710a4a 0x33620d2c07302da)) (q (w 0x174528821f93b6 0x1a1c284843507ba 0x20040dd882484af 0x2b6c12b81be850b) (w 0xa140b681710346 0x155c0d2828515aa 0x28da0d2c07302da 0xf440d241bf81f6))) (q (q (w 0xf2c0df883a84af 0x21144078ad511d6 0x155c12b884b0fda 0x1cc07385250a8a) (w 0x6fe0d283cd0042 0xf4412bcd35108d 0x6940738073037e 0x39e5d9894a80e7)) (q (w 0x1ee406b80d118b1 0x185c45f40d7985a 0x27a444d840e834b 0x6fe2bd87510be2) (w 0xa162f887190e49 0x2aba16fc60d1185 0x12f425543198d2e 0xc2618e830886db)))) (q (q (q (w 0xed6204858d169d 0x2392204c6591679 0x23244068991136a 0x10964f588f08843) (w 0x219a21cc52b17c5 0xbc459c443d8eee 0xed225fc02117c2 0x1c0c4ae43b58b16)) (q (w 0xd8465981f48993 0x32ea0fac3b506ce 0xd8630482cf1086 0x23fa1b3c35107d1) (w 0xd9a1daca43159a 0x183448e40cb8196 0x2e5a27dccbf12d2 0x1cc443b454986a2))) (w 0x26740a687628abb 0x16403181888ac7 0x15ce0eb8a2080b3 0x2c5c1b711f1)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,9335137991967364071457),(16,1490998),(18,72845935015996678770720913),(19,1121525515335147634),(21,68009161614701708844474398),(23,127008760782983),(24,69823878784448976383066262),(26,4462655047742924050855373231497355),(27,8892398125847945208020),(28,15436529718),(34,14362787926),(39,121510666362994),(40,19109802617489906538005272892369387551),(42,4462669911486872350414054800654482),(44,8117481711128026448011),(46,1425454),(51,8117526762517664342156),(57,1139532211961094177),(58,15503794342),(59,1581169),(60,1581135),(62,7890565457472423925014783756255249),(65,86871082655759),(71,8276139231400080858977336694308914),(78,9335137989215363416119),(80,84626873629054273304313873),(85,11843327642267988451354),(86,846837433184856282600036368415),(88,8855446058463669616776),(92,5030619471559233034823523358998559),(97,139104395567159),(98,2028471242300489109506482273075206),(99,916177787583101432530488442964),(100,8117414157133615882380),(101,36573585126059736060846112),(103,8412584594056007590027),(107,68917110632761708053446770),(108,9335174030107346280562),(110,15704997946),(111,9150593972440189042721),(112,10884029392041627942946),(115,76472638710391065552306209),(119,1008889885924794401),(120,121508719665298),(122,11437526291493953937430),(127,8296213655892576140887563882840074),(137,37783396492990289057120288),(139,8855405529915917942896),(141,15168348274),(142,309514329630111447007919161370),(147,16107618358),(149,66497414039868364532359308),(151,864777999537676319),(159,8043618172539943247899),(162,284361177711570094190534982157241524557111771856691234),(167,1825580289944514897476308764278790),(176,571997215002205999137251573874),(179,5111711971772808855189187672096916),(180,3383607),(182,1008911880117485601),(183,9335137963375833579550),(184,864778000343957537),(186,9335169526510470668403),(187,8154168030943002083464),(190,76473745614134474224230584),(191,6973661979718022447240),(193,8117553798412569755763),(199,1121528814138876109),(210,126456051654710),(217,711652313672458273),(222,1134992873239355453),(223,76473450479741744631734386),(224,1008911880117420065),(226,94905288935630121780789279),(227,1008911879848984609),(233,123709823377553),(234,70730278001254219290083443),(241,869298093518168209),(245,80273610948643),(246,16175046832),(247,262473513392659557448776220682),(249,1139531664017686696),(250,9187518997881440100524),(251,94018043199622),(252,98416089710726),(253,124804368777350),(257,14905419600110310195234),(258,92918531571846),(259,9298240006262598221958),(260,99515601338502),(263,19647258389713345988214801),(265,767611684168065468537604784168),(266,9335137989766931775669),(267,194620672491619),(269,11437526291494759424041),(271,139104396050479),(273,8892371075658583056529),(278,819750800968704134),(284,29233222134314315883381309761762851770956257607690),(286,129208120156274),(287,596758736313779134917015617704),(292,15436283928),(297,136905372786861),(299,8264852999535111446558),(300,10994736874783114616842),(302,1085496717980688557),(304,1058472921327566962),(307,837765199746654346),(311,614091105937131996633853861981),(314,117570471175457090184601610),(316,132506990272683),(319,1139539913509404845),(321,8634085138376321261601),(322,76473745654670720772038770),(324,96718677800160054364004384),(325,1121521666642108576),(326,71333560125763489681875089),(328,6369444173129812637842476311650351),(339,100067437764751),(340,626472622171607621113018974323),(343,14430052505),(349,1085467577432727686),(351,123616834470152191827386402),(353,10551929453568162258958),(355,1121521666641625245),(356,475423383278404302773246763041),(358,623978001565770236149292228686),(361,123709487775768),(367,131953609793590),(372,262474119626695491017844785186),(375,126035128862779262621941786),(378,37783396492986988307603485),(379,11289920813158069854226),(380,11289920815357093109778),(381,100617462112370),(382,102816485367922),(383,99517816004722),(384,4125806661722910743014263376384913609589063714),(385,1017931725567844466),(386,1017931725836279922),(387,837769598330101906),(388,851282596369686643),(389,1139543211574140983),(390,837769598262722675),(392,282270278373169389826809610246),(393,1085497268340605103),(396,134702591017075),(399,132506654941360),(403,104576326557677776622018591),(404,136904768463029),(409,9335174026812368273522),(410,549957784193497929607120731413282958934050),(427,1053965470993203233),(428,71335294236808805858263178),(429,1445706064028319770),(430,864777999538044961),(431,55315034689386229911437448),(432,1053941280730898604),(433,139104932995265),(434,7932964730244871307328),(435,11806461178467179749408),(438,119861130453107),(441,1121528811319795827),(442,1121498023584800846),(443,9187577556224219463794),(444,9150449855604658192552),(451,9335151504965135564988),(453,36574286205931623916429337),(456,76473745596093685287944306),(457,8043744303020015943879),(468,1139547611097555175),(471,2515266397298923014271456770277404),(474,9298023806543120015419),(477,1139535513248047272),(479,9298280541963685781725),(484,623997044324473749823011897524),(498,1139527816330846322),(499,7121289988699447361689),(505,963853886832238615),(508,963870386419859479),(511,8670987639222433071242),(512,1032479775902164654429017956383),(513,14794739153262386675778),(516,37783396492984790827851801),(518,1139544861915750605),(521,9335174022963272540274),(522,15705333875),(524,8892168412026620747834),(527,1035946125889290383),(528,5111781294601472406989464989786182),(530,2535600816705977789725482202652727),(537,1058470172011749515),(540,4612203985716957077583),(542,58034195383254618657792033),(543,1032495794575179479080858001434),(549,136904500150425),(552,1418650926796947470),(553,864776895596863519),(556,126035128903319903525101618),(557,277331515939638287204440408098),(559,1067474072664383642),(562,14362820694),(563,8671010163816297185394),(565,3394610780561505247258),(573,72844643617810175551463482),(576,7121294485151041167390),(581,57128423418805974448898184),(583,539779337260333621221463228444),(584,120960977551507),(585,792729752825061391),(586,1026944424931451095),(588,1121525514999603314),(590,120410819158130),(592,117112149532786),(593,120410953375858),(595,118211661160562),(596,120410684416114),(597,981902380739747955),(599,8080637785666051260531),(600,981901281160478835),(601,127008761258150),(604,16617236399593237087901235419493253126),(607,55010367953477979452260374),(609,1058472916629209118),(611,138555110105268),(612,9298276029017134923869),(614,15436333086),(615,4243192539750297124886),(616,103371201177208933120139334),(617,47455983803686217311174796),(622,134705007009907),(623,1630359),(627,136904500240588),(629,777492843671939859775008243771),(636,269902967976462551764787347462),(637,229),(638,132506721837225),(639,105563720744993),(642,1117015867253219528),(643,75264635291046463315312792),(644,9150598488137263218840),(645,131956429242426),(647,792356587177400500631468638240),(648,38884340917427581238689006064270499872),(652,121510196109427),(657,1058470170803470504),(663,13651153631026661310546),(664,3579082731498653696032),(671,8412584596254762442891),(676,544997681681326112),(681,1139547610023698546),(682,1026944424931295389),(684,864778000343892001),(686,67706930159792552986853409),(689,27506087995559712257204246),(690,1121523314097250473),(691,1026942225773822109),(692,1040455773166362759),(695,66196141802114400741752854),(697,66496713050082214595928203),(700,1621353595046060072),(701,129208120270962),(702,26297162157915291007500302),(703,15436898419),(704,1121528812594897041),(706,277330306866150144393750085666),(708,25233924197),(709,8855301908088200896543),(711,130304208887976),(712,134702188298408),(716,819734300642762767),(717,139104060121269),(719,75264229494198740293148786),(720,3579078213603831447581),(727,2398324453952106733582),(728,1139534962821079154),(729,13282160193960348811304),(736,136905372278830),(738,105560700362816),(739,1117020816129196200),(740,1117024664621220008),(742,12802558351145194414111),(744,940939013525403961419945697309),(745,1053962170041901149),(750,2398324455051618361358),(752,564567458592767445992035500180),(755,129207784546474),(759,14905473674646081077292),(765,71032730754029767500349595),(768,9335110974215340597362),(769,1017933924591100018),(770,131953878229050),(771,1135039063399170220),(772,1966314),(782,14905473672996545216558),(786,1085496717511073962),(787,131954280882240),(788,27808651527870649867649046),(792,15201202550771682639897),(797,5111781304270628294481473719173152),(803,139104396075057),(804,134705409581170),(805,9187564043226314096814),(806,134155586912370),(807,134155586650226),(808,134154512908402),(809,1099002567986659442),(810,124258908258418),(813,1693419988063002680),(817,297140974714950986839901093940),(818,2515308503280075497729613917339700),(819,36574286156377732552253472),(820,139104933027954),(821,37782289539703984942719001),(822,136905640812658),(824,139104664068210),(825,623996741871657937073822146674),(826,7121235930108675588232),(829,4462669911486872350414054800588938),(830,138555110105203),(831,1026944424931418269),(832,1117027411990839411),(833,9298280537012527595635),(834,64986551913254707258335368),(842,1008905284121591904),(851,136904701452454),(852,76473450484245344258850973),(853,111611974123661),(860,26297162157928485549760526),(861,14351864145614343323654),(862,11806479192865622130720),(863,1135043453391888462),(864,14647012050793696149510),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,76473450479740095162982515),(869,3449143),(870,3514655),(871,3547451),(873,1026944424796692625),(874,1582191371073917348503010435743750),(876,1139544860908757149),(879,3449113),(880,3514649),(881,3547417),(882,9335137998015014084826),(883,1008911880116879393),(884,3416349),(885,1008911880251703329),(886,3383583),(889,123709823656093),(890,3547423),(892,9150404801458388541468),(893,14020088509750865256508),(895,282270278373146871828672757766),(896,3579082717203525926944),(899,8707921675711766282354),(902,6494042131851751071879),(903,3383599),(904,2271877479334687806636249575604240),(905,86441406191729420733243409),(906,3186995),(909,13651153631026661179442),(911,235851754471456),(913,3547447),(915,3416379),(918,1693419988129865753),(919,990912328102273181),(920,58034269170230913495998497),(925,3547457),(926,1139539913106604205),(927,284752505349182113926925770781),(928,864776895597092923),(929,14942313105852063088706),(930,1035926881885814886),(931,1932107468168159302),(932,15052993570294320398402),(934,8265123232005697019962),(935,1008911880251637793),(936,1085496717980950733),(939,9150593972441799458873),(941,3449175),(942,3514711),(944,792356585627693820366824071199),(947,136905372827879),(949,19647221500728248306376718),(950,1080944184179867760),(954,3514721),(957,76171477031524700146016371),(958,1053922586415644778),(961,103670001262959565684015136),(962,8670983144970533838963),(963,1062974317032202355),(965,1135039612953878729),(966,9187564045425740382433),(967,74960116241692341310070841),(968,132506654941233),(969,571983915489858026226276548746),(970,9335169523761758765171),(971,188022327369750),(972,3416435),(973,3449203),(976,1049459124130234482),(977,11806208971389213605905),(978,72844901912760708811284618),(980,427412267152032391248770278294783531368458),(981,4464634536726974890016),(982,1139539913106628796),(985,4685796233235572398658551666794634),(986,12953255960),(988,1017933926738837618),(989,10603585566),(992,9298167939323516395550),(993,427413762655321143917864083924467887513646),(994,16644915320),(996,26296202859679909463449626),(997,11678236702),(998,1116971880478400527),(1003,2398346971400487747601),(1004,12482723887),(1013,8043645190834743615543),(1015,1058472919313989746),(1016,1116998272919207993),(1021,309521584070553912365539541018),(1028,9187564043223428407410),(1032,76171477306278366437531848),(1033,8560329705972183711912),(1046,1540278906014588953),(1050,37782326473739374294351901),(1051,123709756276893),(1060,9335137998015349252265),(1062,8486367051903113371681),(1065,8855148809891133005857),(1068,129208120057970),(1069,1026919683100868776),(1071,1026944420635943057),(1073,837749804301860922),(1074,8855301933380123099169),(1075,864771402066083904),(1077,80273610948686),(1078,1121528813869981841),(1079,10604134430),(1081,981883686357368922),(1082,1288072926284996634),(1083,1008886590141939808),(1084,123708816752797),(1086,11806208973589243494429),(1088,931024605758256125913531342870),(1089,9003029041347177382002),(1091,15705309280),(1093,1135006073687965820),(1094,1121528813870096557),(1095,1670883296013762582),(1096,12281446446),(1099,15033172015),(1100,1139544862318485692),(1102,9298240006267967611082),(1103,616566985867709920896671506464),(1104,990912325082046578),(1105,37782510941170765541015584),(1106,139104597278893),(1107,806238351946498182),(1108,1139544862318362829),(1109,819741997224288271),(1114,1121528813870129327),(1117,37783396492972694656450592),(1118,76171182131349938308202610),(1122,37781108803955435071840278),(1128,1884207),(1132,8782716688776668839248514517295126),(1133,15201202613993601466400),(1136,864778000074915873),(1141,14362001441),(1149,132506654728361),(1162,529893348768457662137108791310),(1170,1085492868750606512),(1173,8043744286519219970071),(1174,287236849089221411937397956634),(1175,138554572243041),(1176,1558366973212639306),(1177,13909362977973501091862),(1180,1139531116543623282),(1181,1058472917166080071),(1182,15704719384),(1185,76473745654662473360932978),(1186,15436824666),(1192,117269494288334069109948482),(1197,9335137998015013798062),(1200,132503030800430),(1205,1139547061341700301),(1207,4543735176413940246811616043212814),(1209,124806650757288),(1210,1917158),(1211,1966310),(1212,1026944424796749977),(1214,16913318012),(1216,1026919682631098536),(1219,86446239720557494717898774),(1222,8670987648570161209459),(1223,777502511240898437642916806682),(1225,138554170458236),(1226,16108011694),(1227,309512515282083774287235506198),(1228,2398346975798534291481),(1229,11437373169657520209951),(1230,10551947470165694996502),(1231,1139547610761887925),(1232,1292568830941724704),(1233,3449209),(1234,3088705),(1235,72846488039983529633185824),(1236,8264979067335235330075),(1237,1058473471284658290),(1238,125358755643545),(1239,157786428899360),(1240,76473450344573271731011616),(1241,3383611),(1243,12214255663),(1244,614090803705735665615608791154),(1245,1044962122311000233),(1246,86441553801713007995387935),(1247,708131022280062442320593084447),(1248,8855301932278463569979),(1249,123159665287320),(1250,10551947470165694996494),(1251,1581110),(1252,842271545871089778),(1253,11437526296992653131814),(1254,11806479192865622130736),(1255,9298276030114432434290),(1256,10551974489564368805902),(1257,131956429291584),(1258,2629947),(1259,309514328670813196232205615135),(1261,139104396075240),(1262,123709823656089),(1263,1044962122311065775),(1264,1139547609016713330),(1265,19647258394216945615552526),(1266,132506923630797),(1270,11843327641718031310870),(1271,10589516532344294735897),(1272,3383643),(1273,1080987068756779072),(1274,1585335794821455904),(1275,2580767),(1276,9335110970919289053399),(1277,1026919682631073959),(1278,5903674260600472608903),(1279,1139536065151049873),(1280,1139536065151606984),(1281,139103322202272),(1282,128655813328926),(1283,36574286156372784414244886),(1284,176479737380920),(1285,2629943),(1286,2398324453952576544793),(1287,206723823378488),(1288,2810167),(1289,13023793172640925220895),(1290,10551893412126692392977),(1291,3210048751038095417370),(1292,3383639),(1294,1540340481685938263),(1295,7896026205551691227270),(1297,1139536064883155144),(1298,3416445),(1299,14315123807345938333762),(1301,16107421726),(1302,309512515282083774287235506190),(1303,864778000343236641),(1304,16107700288),(1305,1062978720179241074),(1306,3416411),(1308,12654858277971051143182),(1310,1085494517078286505),(1311,76473450448206100000374941),(1312,15704768542),(1313,1135009371148263485),(1314,11806479192865622065184),(1315,9298212941231439749181),(1316,12885426223),(1317,12886327360),(1318,626466576804288482805405565068),(1319,132506923409584),(1320,1966127),(1321,132506252083360),(1322,16174620839),(1323,8486340030308973068315),(1324,10551803340134145040398),(1325,16174882992),(1326,16108044462),(1328,128657894260832),(1329,121510666264714),(1330,16174096433),(1331,8043645194137707954209),(1332,8855274888140710928435),(1333,3383667),(1334,1062978719373934731),(1335,37783211921949166198521888),(1336,1540340479806816278),(1337,3039543),(1338,9335137998015349203089),(1339,1135037413930401964),(1340,3121463),(1341,1139509673315147823),(1342,127558852821206),(1343,57123921881760154756759566),(1344,123314123386407213708361757),(1345,9298275992726473170974),(1346,614076294640027436117242904608),(1347,708168201471382084932696539167),(1348,9150639008432972570679),(1349,8265127720761850642528),(1350,86742604520875811462660118),(1351,19647221536763092773609498),(1352,1008911880251736097),(1353,38386042735230309766337391595998986354),(1354,1139547610493149365),(1355,6863008486290155315225),(1356,7084369466306188484638),(1357,129207784136843),(1358,129207784038539),(1359,8892389116999087431895),(1360,1135026959375114318),(1361,1139543212648317098),(1362,111834973429807369564209202),(1363,1139544862318485724),(1364,716158662482206859),(1365,86742825904327641916506138),(1366,13651108582383788974135),(1367,136355884990579),(1368,711631420401696798),(1369,139104060407989),(1370,11585073225236054728730),(1372,132506990731465),(1373,9335169526510873321587),(1374,1139539913509396685),(1375,1544798451580813362),(1376,11437499272096353927190),(1377,1139544860908806325),(1378,11437373169657520111647),(1379,1058469622188712090),(1380,1026944424931451080),(1381,11806208973589243486237),(1383,7564079388915934544008),(1384,188022327468054),(1385,9297870661063897899023),(1386,125359426822348),(1387,8671010171516100378738),(1388,96718677547955175890878481),(1389,136904500322508),(1391,9298276030116244635762),(1392,120410617782426),(1393,8264852999535111446559),(1394,990912328907702387),(1395,1121523315976298665),(1396,564558995374124356240726499467),(1397,1531950),(1398,1017933926604423282),(1399,1139544861244612796),(1400,118211594494102),(1401,10551929440923711389721),(1402,125359426732185),(1403,309504657042854804172140847118),(1404,123709823656081),(1405,1099007517198532722),(1406,1053963273782313164),(1407,16926990841650492131688462),(1408,157785757704214),(1409,4464634519132641361952),(1410,75264524642111064458494120),(1411,9335137998015349399721),(1412,1540278906819895327),(1413,136905372786864),(1414,1693485959163084849),(1415,9150449853955188408377),(1416,10551803340134145040406),(1417,68916704768357243251392650),(1418,711654513233231905),(1419,12765709902292852490266),(1420,3579082731498653351962),(1421,76170370253843043344187423),(1422,1139543211641249949),(1423,130306826453197),(1424,16926990841650492131721238),(1425,3210102781589172961294),(1427,391856600438267929),(1428,1085494518957400233),(1429,851278747542053002),(1431,55616491349509745386070151),(1432,1139547610761887858),(1433,1139539913106366621),(1434,9335137998015013953709),(1435,16617236399591422518548664261655207942),(1437,1116998272918601785),(1439,37781108803955435071840270),(1440,711654509138894875),(1442,8671014676764995158130),(1443,7084346957107501006992),(1444,11584848044704326213661),(1446,15101296673),(1448,7563885732482690171016),(1449,1540278906819698713),(1450,124259109585010),(1451,10551947455322220896270),(1452,10551929453568162258970),(1453,55919313131750608111542412),(1454,76473745632148873740386504),(1455,837768498281513018),(1456,1711502556964552764),(1457,9298276030114096889970),(1458,1121520564311597170),(1459,810742502202146832),(1460,837756402579759239),(1461,8412701696994047139994),(1463,111838699131638170830815282),(1464,3514715),(1465,120406858768467),(1466,1062978719844090060),(1468,277331515939561726010775109666),(1469,1139540463198052466),(1470,1044962121573015718),(1471,1013393482733314071),(1472,14020088512500852293692),(1473,15101239456),(1475,3394610780561505247261),(1477,8634085152670979055647),(1478,12549759015),(1479,1135039612953886924),(1480,1134986279256858703),(1481,66496823744058005826723980),(1482,1026944424528289937),(1483,544997681681334304),(1484,8892393559564879331360),(1485,8892389116448459006066),(1486,128658296733720),(1487,76171182131347190468673708),(1488,819750800968704143),(1489,968379483605401633),(1490,9335137995266369265879),(1491,1139543212648333516),(1492,5030631863957386563715866889134251),(1493,1878069771875745852),(1495,1040449725516537879),(1496,136354475983053),(1497,1139534415481421978),(1498,851282596369686674),(1499,125359426347161),(1500,1058472916428152946),(1501,139104396075184),(1502,1292568831210225696),(1503,284744042757759830836367278102),(1504,1139544860908806301),(1505,1044962120432017543),(1507,277331515939597768003812868140),(1508,119860928594035),(1509,131956630470770),(1510,8892389114799929794740),(1511,127006882013353),(1512,120960977616923),(1513,8855419042361449373723),(1514,12765709898993713274909),(1515,1139543212648267957),(1516,1085494518957547689),(1517,19647258443765338347929626),(1518,1085494518957662409),(1519,1062978720179503218),(1520,1540294300586926102),(1522,1139536064882999453),(1523,66196547657538609962229900),(1524,98416425255046),(1525,623996741871657937073956601970),(1527,10469367836),(1528,981886983951990811),(1531,5903674262249538740366),(1532,37783396492972694723559456),(1533,8338874179505261527154),(1534,1058466873409265803),(1535,1058466873409249419),(1536,56221766037669437796352171),(1537,1499215),(1538,16926990841650492131713038),(1539,986374640459890766),(1541,1085495068847743176),(1542,138548129792097),(1543,34759827362673827502284822),(1544,85771571437596),(1546,100065222598710),(1547,15704965174),(1548,1035946125889290374),(1549,34759827362673827502284825),(1550,1010265462141132823406800551968),(1551,1058472919582457970),(1552,14020088505352482938909),(1553,123615100291544634567647238),(1554,11806479223652350337056),(1555,309519768837001462063827255318),(1556,122105197422654854925770786),(1557,70730573176183745253277810),(1559,8523413684433464967302),(1560,11806208973588706598929),(1561,8412701704141543784598),(1563,1008911879848075288),(1564,544759813427198308464242081834),(1565,1085496716369961130),(1566,1425515),(1567,11437499272096421175334),(1568,76473708761182573352935539),(1569,9150666030035837517881),(1571,7563957791726800871560),(1572,76473450479740095230066868),(1573,837756402579128347),(1574,8855274911783164182555),(1575,10469908508),(1576,132506654679185),(1577,26296202859679909463449614),(1578,131951999328286),(1579,864777994169081871),(1580,8412701704137785655410),(1582,64987511238522682488291475),(1583,1139531664151781490),(1584,810742502202261534),(1586,864790096045736000),(1587,1040455773099180166),(1588,71335294367415393269940338),(1589,1058473471284396146),(1590,995415378779332754),(1591,123157785739322),(1594,1139539913509036205),(1595,131956429504602),(1596,8264979100320718872634),(1598,131954281029696),(1599,9150666051479267508390),(1600,1116971880478941263),(1601,8707921672960638042284),(1602,1139547610761625714),(1603,127006881923171),(1604,6494015110253986848910),(1605,1085496717980590253),(1606,990912328102027403),(1607,71335294367411545180586098),(1608,16644882552),(1609,26297162157928486757777430),(1610,9298240006267967209642),(1611,8301958176656629891105),(1612,1116991675178483832),(1613,8338910223695174844530),(1615,9298239943588489093232),(1616,9150566931049000927325),(1617,8412710711340798935190),(1618,132504909906093),(1619,9187537018878160076914),(1620,132506721984681),(1621,132506654736553),(1622,8892109852585470599310),(1623,1040418382992457758),(1624,11437499272096421175318),(1626,986406527370879090),(1627,1053941280395296874),(1628,8855301948774091194429),(1629,98967590600782),(1630,1139547610493157490),(1632,284755831075917288663582760974),(1633,15705358383),(1634,1053922586415644719),(1635,623987670721635192565215461408),(1636,75264524642109965081100456),(1637,1008902534402867233),(1638,1008893188151312417),(1640,9187564043226448634056),(1641,11806208974138932191257),(1642,777516413555760094553181634604),(1643,1499249),(1644,1916975),(1645,8412584596254762442899),(1647,1288072926284996630),(1648,1693419987324641335),(1649,1116992768381034553),(1650,122408351372412926619615298),(1651,11806461196059701379097),(1652,391856600438267926),(1653,123315045737123898500644930),(1654,10847144909444330348550),(1655,123709756547229),(1657,123617129618052973334986786),(1658,3210089283434741751834),(1659,810742502202245148),(1660,1080962878159519856),(1661,10551893411576533925905),(1663,111829881506892948957519927),(1664,1121530463808970936),(1665,9298212975316300472413),(1667,4612122900030191558685),(1668,139103321694361),(1669,963870379506655255),(1670,66797763742179984220291104),(1671,9187537021625127215218),(1672,139104395698349),(1673,16107372568),(1674,1139547611097522381),(1675,226507516444728),(1676,72846451641952924212052082),(1677,864778000343506977),(1678,1026919682966642856),(1679,9335174027361251942514),(1680,9335137998015349260457),(1681,132504641470633),(1682,711654509541703713),(1683,1085491216999776401),(1684,68916815462319288170643570),(1685,10551974491763392094230),(1686,128658297012282),(1687,1085494517279613073),(1688,309521584070553915114050027549),(1689,626472622171535567917967384691),(1691,1134992874514653262),(1692,869293696008462448),(1693,1008911880251097121),(1694,869295894763380881),(1695,626472622171607639805522198643),(1696,8043649714780571410522),(1697,74962293205176722878677106),(1698,1053963273782337650),(1699,34759975013187609233186838),(1700,6493974576207536177291),(1701,97024930938033243708383254),(1702,8633787881006215995425),(1703,9335110967620351402099),(1704,123709756268701),(1705,8412728693849645523085),(1706,11585046203638290464813),(1707,8043618171438351753274),(1708,131956831895610),(1709,9297870667660967288857),(1710,8855148809893817745441),(1711,67706967192906584519057504),(1712,131956831862838),(1715,15436873824),(1717,1035907084434268175),(1718,128658297274458),(1720,8486484127351483146333),(1723,1085491218207735953),(1724,309521584070576447955862290461),(1725,136355549855864),(1726,309521584070553915114385768480),(1727,6494033124652764766344),(1728,864778000075071521),(1729,55616380669045303061651592),(1730,56825306493165181198278796),(1732,1139531116342124698),(1733,7416311777693990502540),(1734,9335169515515353694236),(1737,1884334),(1738,1884343),(1739,128653061382168),(1742,1499182),(1743,76473450479738993235148974),(1745,15436562490),(1746,1302574),(1751,1884319),(1754,1053963273782313099),(1755,702645114417717281),(1757,15705047104),(1759,1121528813870399702),(1761,11879669806),(1762,12765561280206010277919),(1764,138553498665084),(1765,8265123235304366096417),(1766,1008911879311573025),(1767,8634085138376321482785),(1768,1135039055814991951),(1769,7121204408760111603852),(1771,1917102),(1772,1917087),(1773,55312968343251016309014559),(1774,1917121),(1776,1425487),(1777,1135030266232520905),(1778,12886204480),(1779,1302607),(1780,15705260122),(1782,15436611648),(1783,27808651527886044909617183),(1785,1581102),(1787,1884353),(1788,131956428505167),(1789,16913350780),(1790,10670948406),(1791,16107913306),(1792,70728027169676516144496746),(1793,16913399932),(1794,138554572243023),(1796,3894655970672827581642032573849633),(1797,19647221536757595215470614),(1798,1966254),(1802,16107962464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed61da8a431195 0x163642281b10ff9 0x1660d180591521 0x14fa28bc51718d9) (w 0x12c4027453f89f6 0x16fe27d8b948963 0x23422f4ca511be5 0xf3c02e8ca90b72)) (q (w 0x1e1c0ac804e8bdb 0x1b461781870322 0x13d44d684f30b8e 0x3ac002862d09be) (w 0x1b40c845c789f6 0x13ec07589ad1816 0xb6400685c709e6 0xf3c0ec83cd15d2))) (q (q (w 0x3362036c4fb0a7e 0x61c03180611876 0x1b409680cf00d6 0xf3c02e85ed0a7e) (w 0x48408f81d90bd2 0x18627d83cd000a 0x3292031c4fb1799 0x11040c1406b85b2)) (q (w 0x13ec207406d8816 0x4b627d8a00819f 0x288a0c1c4fb1359 0x13ec56a42d989f6) (w 0x171e27d8b12881f 0x2bd22f6c4fb15b5 0x13ec5f5462d89f6 0x3e27d800e8cdf)))) (q (q (q (w 0x22006c4fb0019 0x13ec5ae400989f6 0x139e27d84e68d2f 0x104a356c4fb174d) (w 0x13ec2b3441389f6 0x112e27d844a8acf 0x26e2368c4fb0f19 0x13ec61946f789f6)) (q (w 0x1c0e27d8be48dfb 0xc238cc4fb10b5 0x13ec56b403189f6 0x1d2e27d8ca28e4b) (w 0x1aa23b1c4fb18b1 0x13ec42f46a989f6 0xb1e27d82c68eef 0x2daa3c3c4fb1301))) (q (q (w 0x13ec5d2478d89f6 0x1f7627d8ac88f8f 0x155233fc4fb0cfd 0x13ec1c3455589f6) (w 0x1f9627d8d28870f 0x1b22400c4fb1499 0x13ec5db46c989f6 0x209627d89fe903f)) (q (w 0x1782421c4fb1a39 0x13ec4fd45e189f6 0x5f627d817c9097 0x28fa1c8c4fb0721) (w 0x13ec605485b89f6 0x225627d8a9e90bf 0x334244dc4fb1891 0x13ec0b048f189f6))))) (q (q (q (q (w 0x98627d826082c3 0x336a479c4fb1609 0x13ec4bc48f589f6 0xa2e27d828a923b) (w 0x1b4a4a5c4fb1881 0x13ec61546d389f6 0x249627d892492a7 0x3462339c4fb0ce5)) (q (w 0x13ec6a9496589f6 0x35e27d80d692d3 0x6fa24ac4fb0929 0x13ec14241bf89f6) (w 0x3d607d80f4850b 0x13ee0d481051c15 0x115c0928b370251 0x30f430c8ab092f3))) (q (q (w 0xff4297498180ba 0x184c480452f87f6 0x159c0ab818a935b 0x26e65858910936b) (w 0x1bd458883d51199 0x276608287970ebe 0x2824f3c1df1a4d 0xf3c47385af069e)) (q (w 0x6b467d86f10dbe 0x2dfc4f387d30102 0x1ea2050c81f0fee 0x2b2c1ce82bd0692) (w 0x1ccc4738c310f46 0x1bbc37683cf0e4e 0xf54466813d14b2 0x44848081034e)))) (q (q (q (w 0x125c28f4001851e 0x2414481813b0fba 0xeb433589d91332 0xdc48988e70fee) (w 0x2eec0d181e903ca 0x34bc52986350c6e 0x206c00087d305aa 0x26b448683fb0142)) (q (w 0x14ac12a8dee8003 0x33c482839f0bce 0xf3c08d80d711ce 0x23341fd857b1736) (w 0xf3c47340a187aa 0x1e7c39d828903cb 0x1f0c52241e98a5e 0x22d4473839f0d7a))) (q (q (w 0x24443cf873b0d9e 0x28417881e90c8a 0xcbc1fd890907fa 0x241c1ea88cd051e) (w 0x2864d6890d0002 0x7a61a8864707d9 0x2eec1518aad1465 0x24440f4873314d6)) (q (w 0x17c41e788e70752 0xf5446680a11226 0x26b448683fb07fa 0x7960db81e48143) (w 0x23341fd83fd1559 0x239c14489b88547 0xa8c0df83cf1226 0xf5446689bd120a)))))) (q (q (q (q (q (w 0x1bd43cc87d305aa 0x1d7c3ac80810e76 0x240c08287970d72 0x448381e50142) (w 0x26b448683fb07ee 0x186c48040019202 0x15ec3a882608143 0xa8e050889283cb)) (q (w 0xf7415140018002 0x2402000c001107e 0x6000890b0c2e 0x4487860d1201) (w 0x15ec1ea80d68003 0x41ec88b08547 0x2a8c4218bba8003 0xfde2bd8b290c02))) (q (q (w 0x84417d89cf0f25 0x19a445484e687f7 0x6000889287fb 0x14be22085c70a3d) (w 0x1122000c0a10001 0xe3429180a18bce 0x193432a8bfb0642 0x1c00289ab048e)) (q (w 0xc863f7822b0af6 0x186c52581bd1509 0xb9432781df0cae 0x1ecc13e81a307e2) (w 0x179c2ba80370c6a 0x13c42c80cf0dee 0x16b4190823d095a 0x1c2bd89ab048e)))) (q (q (q (w 0x8ac114805d000a 0x1a4c1bb427d8fde 0x26ac2bd827d06ef 0x212a13ec7ef0456) (w 0x216413f86f717ae 0xc8411e84ad009e 0x1c115827d0666 0x1fbc4d582470af6)) (q (w 0xc862f3826084fb 0x15ec61787ef0556 0x15ec190427d84fa 0x172420288bc8643) (w 0x2d942d88b55006e 0x1945ef852305f6 0x26ac123857b0642 0xffa17dc27d0fde))) (q (q (w 0x172420283d30892 0x89c4d582470af6 0x89e17d87ef04fa 0x15ec19f86930c9d) (w 0xfdc1fd8b62848f 0x91c1138343067e 0x9f44d587ef0af6 0x28460f422785f6)) (q (w 0x2862bd82fb044e 0x181c10585c91689 0x91e2fb8260844f 0x101413ec4db0725) (w 0x2841238b7b16ea 0x18345e942fb8af6 0x1d8219fc19917e2 0x1bb44d187330d22))))) (q (q (q (q (w 0x130c5bf833f0de2 0x8468487f10b5a 0xf1c1ec89bb07ba 0xfbc595889b0346) (w 0x195c2c883970712 0x9fc55985750caa 0xbec20686b51662 0x2f7c0328b750e0e)) (q (w 0x91e190857b048e 0x19bc27686931689 0x2842bd827d0c9a 0x2dd4202827d848e) (w 0xbee2bd811b0af6 0x99a13ec23d04f9 0x204c64d83d30016 0x220c12082a10b22))) (q (q (w 0x10c420b88bd0c6e 0x2842bd84050966 0xbec14085db048e 0x28613e823d0642) (w 0x91e043814b0335 0x662133c04f07f9 0x26840cd427d977a 0x1a3432e85848503)) (q (w 0x129437e42a18d1e 0xc8624b80ce85f7 0x596290849102c9 0xc4219fc2af019d) (w 0xb0c19e8ac5008e 0x437a872316b2 0xd0e2de8c6a8623 0x1fd43e881ad1079)))) (q (q (q (w 0x2a5c3f9438d8366 0x1de439d88a307da 0x149c332439393ea 0x2d8a1f7c0010a52) (w 0x16fc3f443f18af6 0x356c0d881ad12be 0x186c49443f790ae 0x15ec55e826087f7)) (q (w 0x2a84298891687fb 0x31a2206c8970c36 0x18d2035c5f300d6 0x10340d18acf168e) (w 0x17cc5ef843b00d6 0x2842bd85e70dee 0xe246cf406b80ba 0x1bdc03585f10d6a))) (q (q (w 0x121c25184b106ee 0x179c1158029044a 0x9844d587ef09c6 0xbc2b48859047a) (w 0xa62bd80070836 0x2ea464182210f0d 0x2ea2017c5a313b6 0x2c2035c405166a)) (q (w 0x16e4128824d055a 0x31ac0358c830f0e 0x195427182ff005e 0x7dc25383050606) (w 0x2f7c23084451a3e 0x28420285e70bee 0xa42bd83fd04c2 0x129c08d866e805f))))))) (q (q (q (q (q (q (w 0xa2446f406b8af6 0x262c47c88c31312 0x1742f98a508237 0x7dc032826317be) (w 0x9842f3802900d6 0x91405842218af6 0x28400683430482 0x17cc24c857b153a)) (q (w 0x15c222825f0bbe 0x8842bd82610bce 0x82c6004057805e 0x31ac17f82ab045a) (w 0xc14181859f0caa 0x88402b81f7094e 0x15ec13085e70052 0x229c3dc402f805e))) (q (q (w 0x179c0178cb50ec6 0xbe2bd802904c2 0x2f5a02bc1cd17ed 0x19c457d40b18dca) (w 0x195c32741cd8ce6 0xa32112c2e70443 0x14f46bc423d878a 0x1d6c236882c848b)) (q (w 0x2c444d424d8de2 0x94621a8b7c8163 0xa4019841b0fdd 0x9ec36285ee8053) (w 0x30400c84550096 0x2f5428981730d4a 0x27c43748a250332 0x14cc39987350dda)))) (q (q (q (w 0x32e44cc40338002 0x30642883cf11f2 0x2b2c49b84f51885 0x26cc366873316b2) (w 0x23e44298b490e56 0x4ec0608807079e 0x55c415815d10a2 0x230c0b188df05e2)) (q (w 0x256436987e282c7 0x21446ae81ab034e 0xf3c47c41739056 0x25dc5dc860884bf) (w 0x38341ec816284f7 0x6c43d5416384f6 0x12544c4895906aa 0x256213dc52509e2))) (q (q (w 0x21440b981b10a8e 0x132c13d80ce851b 0x214440386510cae 0x1d8c08a810b01a2) (w 0x12a40b1851f15c2 0xbfe5288da4855b 0x2142181ca131245 0x14942b8830305fe)) (q (w 0x24dc25481630a3e 0x248a181c8c3055a 0x25621a1c7e308fe 0x2d8432843038606) (w 0x231437782e7144a 0xdde1d281051622 0x58c57085ed0605 0x112c40343038952))))) (q (q (q (q (w 0x2b8418182ff051a 0xc0e25481630a3e 0xdc469c8d7f19f1 0x19421c4c1dd06d6) (w 0xb445e543a5898e 0xe941dc83f515be 0xfc1c485e101a2 0x5120eec1dd01ca)) (q (w 0x3d426b868f0b3a 0x1c8c50c8a251346 0x1dcc509865f0cc2 0x1eac3bc876f0ee2) (w 0x21fc14683550ae2 0x2144082852512ce 0x7741a140f58002 0x159c4c580f5100e))) (q (q (w 0x147c5708d890a96 0x262446f84a902c6 0x3d61568959126e 0x20ac0b989af1621) (w 0x147c292895901ea 0x41446f84a902c6 0x3d6156893710a2 0x20ac0b983771315)) (q (w 0x237c29285471766 0x36244c5414590a2 0x6dc0658cb9073e 0x5144ac80f511f2) (w 0x58c28f852510a2 0xab449b88df0952 0x230c18182ff1312 0x180c1ec8bca81eb)))) (q (q (q (w 0xf545e540f581ea 0x3d400389c90caa 0x201a07ac00b0952 0x25640db8937164e) (w 0x2dc01f8566828b 0x7761ec8e0c816f 0x214441581731189 0xab630d8aea851b)) (q (w 0x309a181cc9f1311 0xd0e1a780f7035e 0x1d2a1bbcc4d0181 0xf5470643898216) (w 0x10366018922874b 0xa1c4b486ab0a41 0x76c2a3818b0312 0x79c47c41db81ca))) (q (q (w 0x151439385751692 0xa34588898b0dde 0x76c428882b02e6 0x5ce1d288df02c6) (w 0x23e43f180810bb9 0x248c41b81e103be 0x1720edc8c305e2 0x76c626861b0182)) (q (w 0xbc40828173100e 0x237c491840d1186 0x24dc42880f5074a 0x93423789d08183) (w 0x51447c83cd1186 0x24dc4288923100e 0x127c067414592b2 0x5ce2b3851f00da)))))) (q (q (q (q (q (w 0x76e69589f71691 0x41458081b719bd 0x11bc51c84d683cf 0x97a126c10508da) (w 0x24dc428892303ce 0x294402e80c112b2 0x3040ee88c28183 0x13c4181827a8183)) (q (w 0x230c1bb8d890ace 0xc41c48117100e 0x294402e851f15c2 0x2c06084a512ee) (w 0x21441d280f502c6 0x3d64f6887c8183 0x30ba060c2ff0181 0x454017411787ba))) (q (q (w 0x25dc050860882c7 0x237c5e98bbe83cf 0x310c082827c84bf 0xfba13dc8f91186) (w 0x15c44fa83150852 0x268c3b7868d0d1e 0x66459086f10dda 0xc0e00086c0850f)) (q (w 0x1b12001c0010005 0x436343778002 0x3fe00080fe8713 0x1d0a1d2c0010805) (w 0x451343ef8002 0x103600087488807 0x198a20bc0010d75 0x461144318002)))) (q (q (q (w 0x11560008bc6888b 0x33aa230c00119c9 0x413a446d8002 0x12660008a8084eb) (w 0x1bfa0a7c001029d 0x425c449f8002 0x8e60008238894f 0x3072258c0010da9)) (q (w 0x403e44b98002 0x132e000895080fb 0xc62000c00112f1 0x64c5714319864a) (w 0x4fe0c9813e864b 0x95a030c00b00c1 0x15b40774257864a 0xc960d58b8681df))) (q (q (w 0x23dc46e82891305 0x20da26dc9851182 0x150c31645238346 0x21c1c4452793ba) (w 0x14f6251851e8a63 0x196c17984170805 0xb8c52742f38672 0xfdc277880c8807)) (q (w 0x23fc2018dd08a87 0x257c0da87e9036e 0x24a46fd854310ae 0xfdc0c1880c8807) (w 0x106c5e143f78806 0x150e1a888808807 0x312a0e8c1d11239 0x2f6c2c2ca570c2e))))) (q (q (q (q (w 0xe022c8cded1b46 0x201a026c37f009a 0x6dc0d789590eee 0x23e4428885310ca) (w 0x2ae05583ea8b3f 0x23e465c8c4d10a6 0x3dc12f45a391be 0x13b470a45b1869e)) (q (w 0x11cc1c4808f023a 0x641788617048e 0x248c0cc80fd0336 0x1e6c4a4887f04d6) (w 0x2d6423283670e52 0xd241f0832f1886 0x1b344d9873307d2 0x237c0558ab50e56))) (q (q (w 0x1ec13a408f97a6 0xd2404786c30e22 0x6641f48297069a 0x26cc36687330336) (w 0x259c55a80ab0e56 0x1ee5e988df10fe 0x23e5ac84f508c9 0x1e64180859312ed)) (q (w 0x310c1a8808f0dde 0xcbc43f8967069a 0x16c44038bd305e2 0xe7c1f0839b0732) (w 0x23e46f85cb00f6 0x1dd426a8b730ae1 0x47639987391432 0x10ac00a8529094d)))) (q (q (q (w 0x1dd409481250ae2 0x2c8402387210dc2 0x3dc0d88c050672 0x540a58000808f) (w 0x4a40cc89d10ae2 0x6c437086cd0eea 0x18f458c400181ee 0xe9417c814b0a52)) (q (w 0x1b5c36d8715082e 0x5c05d84bb01c6 0x6c40948125085a 0xbcc24f4015862a) (w 0x52c00d85290852 0x1de40cc89d10ae2 0x5436e86e30dda 0x1cb4347833b062a))) (q (q (w 0x11c00087af0e42 0x1fe2000c1b101ee 0x332a00ac92706aa 0x5e091856d07ba) (w 0x5c023c3d10f95 0x5c0e48a4b0362 0x11e1e78046802f 0x2ee2bd823f191d)) (q (w 0x186c02381b50fa9 0x172071c3cf00ba 0x1d3a091c37f0532 0x1234447412587ba) (w 0x7262bb857b19fe 0x49402e861b0fa9 0x1d3a092c56d01c6 0x38c09281cb1bca)))))))) (q (q (q (q (q (q (q (w 0x2f6420e41258ada 0x58c23381171742 0x29c34241178af6 0x16d46c2863506f2) (w 0x33c4f280710be6 0x29e072825109d2 0x12ac6c2830901b5 0x1014205807102e6)) (q (w 0x1ab41e441cb81ca 0x6242f0832306f2 0xdb406d423f9b0a 0xc7c09c831b02e6) (w 0x1bc05280a3001e 0x8b405381cb047e 0x15c08b8c5101ca 0xf5c40e815107b6))) (q (q (w 0x41c1ee805d0c36 0x29e6f3886a8147 0x249c6588a791701 0x22341ba41079676) (w 0xe5c26e81071a02 0xaec23341078a4a 0x20044678929020e 0x6241eb80f3021e)) (q (w 0x1a455484d3030e 0x8430d881d02a6 0x68c1ee83db00ba 0x68c05180a70122) (w 0xe7c3fd40a3986e 0x226449389291542 0x4e418c832306ea 0x2ec00482f101d6)))) (q (q (q (w 0x233c01d82e105b6 0x186c40e8155016a 0x8402e83d70276 0xec1ed83dd13fa) (w 0x70c0518095021a 0x15b400b8c371bca 0x2fea051c1a3024a 0x28c17f40bb8af6)) (q (w 0x41e2c588508147 0x3302086c0971c11 0x15dc08281c908ea 0x352439841178af6) (w 0xb540868d1b0346 0x174092860d020e 0x28c2b68d3b0c36 0x17408382d50e1a))) (q (q (w 0x68c69d861b0c1a 0x15b400b8c37024a 0x6dc41d41c38146 0x6dc47f41cb9196) (w 0xf140c8423f90ae 0xf540b342bb80de 0x13143568109143e 0x1d3a084c0ed1b06)) (q (w 0x68c6c0856d1912 0x42408642db859e 0x83412782db012e 0x346c6c0803d188e) (w 0x68c2b6874f059e 0x4266c084e909fa 0x311c0848d23019d 0x1d3c6c08d1b007a))))) (q (q (q (q (w 0x4262b681a3059e 0x29b2086c4510709 0x24cc346424f84c6 0xb6e53488c284c7) (w 0xe7c0a6846b11d1 0xbce07b8b2085c3 0x2a844be86171ae1 0x14ac7028aa085f3)) (q (w 0xd5417943159bfe 0x11fc388431985e2 0x2ad44ea83668637 0x11e413a84ca8647) (w 0x22244b886cd048e 0x14b438f42478a56 0x14ac5eb88e486ab 0x1c0c10a436d8a4a))) (q (q (w 0x53446543758786 0x5c3da437991da 0xf1616987fe8713 0x357a1e4c89700b9) (w 0xf2220bc3f51a7a 0x16fc1c4842b879e 0x10b627087ee8713 0x103a228c57b1025)) (q (w 0x1dc6ae82e3004a 0x68c1c4825715f2 0x19fc58a402587a2 0x15d41e88025199a) (w 0x68c1e88025199a 0x1de627882a804b 0x81212bc4ef0049 0x4aa030c11100c2)))) (q (q (q (w 0x4e40bc80f10302 0xf41b8868500c2 0x68c01282dd03c6 0x15409880b480c3) (w 0xaec00740b587ea 0x4d402a400f81ca 0xf041fa836b001e 0xee41de888a801f)) (q (w 0x18400783f680ab 0x2d2007c1a3004a 0x63433d80c900b6 0xdac439805b80de) (w 0x16a05acd4107ea 0x105c1b58695077a 0x95c00780b50a56 0x149403081a3004a))) (q (q (w 0x1bc09a8190801f 0x2d65ad819080b7 0xfd405a80710305 0x2d601281a30a4a) (w 0x173c310827116f1 0x1a24350834b06a6 0x1e9c3db837f0d1a 0x1c6c3cf8a6b0d9e)) (q (w 0x13d41788c990ef6 0x169c3a240f1890e 0x1a2432085ad0b2a 0x1e6c27a8c990ef6) (w 0x4ec55a87291346 0xbc40f580f10a3e 0x212c34a853901ae 0x1544b98b5f0012)))))) (q (q (q (q (q (w 0xee41de853f11ea 0x3c05a83970782 0x941e680210a4a 0x48a007c06104ae) (w 0x1c8c367833d079e 0x2e043fd87bf032a 0xf3401082f1016b 0x13d405a8c9881e3)) (q (w 0x25cc5af80d705e2 0xee41de848100aa 0x8401283970782 0x2d60078061079a) (w 0xf3c02e861b1975 0x2d41fa836b00c2 0x16a091c0250346 0x9409182af0ace))) (q (q (w 0x16e0d180b507ea 0xfd40c18137188d 0x1bea05ac1a3004a 0x1b3c3db8ab50442) (w 0x25cc6e2876913e2 0x194a091cb5f029a 0x13d42638c9901e2 0x2d7c34a8123090e)) (q (w 0x35045da805512e6 0xee41de848111ea 0x16c05a83970782 0x941e68021001e) (w 0x3e1e5806104ae 0x13a02ac111165d 0x157c06a832d0cfa 0x60c4da80c9030e)))) (q (q (q (w 0x1a1401f80a909ea 0x19f4196405b81d6 0x564381804f061a 0x61c0c884f509e6) (w 0x15402d820900d2 0x1561e6836b01d6 0x15402dc60f1a71 0x1740d180250796)) (q (w 0x1952012c00f05a2 0xee402d4055890e 0x3c168805d004a 0x186c69283c8801f) (w 0x95c00783cf00ba 0x86c1748640801f 0x38c12b83c8804b 0x60a007c3cf001e))) (q (q (w 0x3a02dc4a3163e 0x186c6e6400f87a2 0x3c04a84ef00c3 0x138a054c3dd00ba) (w 0x18402e40b59792 0x5aa030c00f07ba 0x1c002816116a2 0x18401d83db0342)) (q (w 0xf5c6d7818309de 0x1608c81a30152 0x554064c61b0dcd 0x36bc20d8005016a) (w 0x17405481a109de 0x1c00781a307ba 0x15d40b640058232 0x68c0d0851902aa))))) (q (q (q (q (w 0x12542ba40a9801e 0x68c0548095038e 0x2d42718005001e 0x1600381190836) (w 0x1408c802f1bb1 0x21344aa40059b5e 0x2a60e588d4812b 0x2bc69d80971bc1)) (q (w 0x60c03881a30076 0x13bc007874f1522 0x16fc1c6403b800a 0x1bac05ac171012f) (w 0x14007803b01ab 0x12940ab851c800b 0xec646855c8077 0x3c60078a91000a))) (q (q (w 0x1bac088c54f0305 0x3c60078a9101e2 0x12940ab80e707ed 0x257a073c00f1522) (w 0x362c0674119847e 0x17c22180ed0247 0x15742a8806900b2 0x140d180e70232)) (q (w 0x3c3a78a910dd6 0x2f9c09140e781e2 0x68c034805f0886 0x3c3a78a910dd6) (w 0x62c18e816681db 0x3942528c5d0222 0x140d180ed0aba 0x1a6c0078a910dd6)))) (q (q (q (w 0x5640ab855c81db 0x2a4407880e701da 0x13bc073c005001e 0x25e073800f012e) (w 0x3b60b886d30ab1 0x25e0738097001e 0x39e08a815d05f5 0x36dc078c49503a5)) (q (w 0x3c43e8411589de 0x206427782d30372 0x3c66a8800f022a 0x25c0738005014d) (w 0x17c279878c822b 0x17e0d1810f0342 0x17461b8017112d 0x3c08a805f07ba))) (q (q (w 0x21da02fc09701e2 0x43c0d08091087a 0x3c02f816d0382 0x3c40d180e7000a) (w 0x10f4545405f812e 0x3c402f815f02aa 0x14007809701ce 0x17400780c880bf)) (q (w 0xf741e4409787ba 0x43c07783648193 0xc240c540e7801e 0x36c20f874b02c6) (w 0x15c0a8849b01d2 0x376427480ef10ce 0x1400781a301ce 0x324205809707b6))))))) (q (q (q (q (q (q (w 0x5e00b8c3681b7 0x3c06d8aa9021e 0x10206dc0c9012e 0x10605780b30496) (w 0x10201ac1530069 0xd402780731bc6 0x43c073809100d2 0x5a01ac0050346)) (q (w 0x5445c94017801e 0x179c309877c8083 0x1040fd81f710d6 0x1c455480050346) (w 0x7dc2f18cc48083 0xd6466c409183f6 0x2440a880e51b0a 0x1740208a6308c6))) (q (q (w 0x2aa4002801707ba 0x1c402f80db006a 0x18dc5284017812e 0x1740668189014a) (w 0x33c1ee8af1086a 0x29c0d1805702a2 0x36c01a8aa9000a 0xd600b809700be)) (q (w 0x13c2b0818300e5 0x36c02f8017006a 0x2fba00bc0610192 0x2d3433f8a4b0376) (w 0xb4c1ee805d001e 0x256200bc01709de 0xd6007860d020e 0x352020c1c31b75)))) (q (q (q (w 0x15e2778017001e 0x18602e83d90041 0x34ec048c6170129 0x5c0078057012b) (w 0x167c16a81ec80af 0x37840078d3b0c1a 0x3c2aa8d3b012f 0x2ee414140a5802e)) (q (w 0x17cc6e740a79a76 0x2ce0078613006a 0x1a22064c00f1a76 0x18e408c85ad0cb2) (w 0xd44d182d51776 0xf640108ab50e52 0x11a4226861b00ba 0x37c69d80a70192))) (q (q (w 0x13d409d83970152 0x1c40c4819109de 0x68c27980cf014a 0x2c00b805f001e) (w 0xd6072805709d2 0x3c01a84ef0e9d 0x5c0078ba3002e 0x15e164805c806b)) (q (w 0x17202fc60d1a75 0x378469d40a585aa 0x1401a855d0126 0x3c00b84ef0e9e) (w 0x1a402c8468814f 0x2cc04b874f1522 0x29c0578d3b0266 0x1d3c2ae80cf00d2))))) (q (q (q (q (w 0x13bc27484f31522 0x1400781a3006a 0x3c00b80d5002e 0x141568d3a800b) (w 0x2d42778017801e 0x141eb8017001e 0xae431b897e800b 0x37646e7400f8562)) (q (w 0x380409040178ada 0x374c65b402d805a 0x68c00b83bd0772 0x251c6818424806b) (w 0x5fa02cc51f0ca2 0xb741e68005005a 0x5c1de83b9196e 0x3440698058805b))) (q (q (w 0x112c4c184c7005a 0x6040bd80710272 0xdc401e8035030a 0xef446e8985196e) (w 0xe5c1d883c10772 0x230400288eb0346 0x2972016c017079a 0xd61fa82d105c6)) (q (w 0x68c0378cb706d6 0xf600b802d03c6 0x5c01681a30069 0xf409b8674806b) (w 0xd41b58cb705ae 0xb600b802d03c6 0xb440281b11409 0x6d4502402d802e)))) (q (q (q (w 0xb600b802d0fc2 0xb46a683d1002d 0x11b421184d6805b 0xb0c00d833c806b) (w 0x6e08286ed02d2 0x195c32c8bc11309 0x1c442418460807b 0xa541188203075e)) (q (w 0xce419d827305d6 0x1ec439d87230a1e 0x237401e8b030d1a 0x1494197896310f6) (w 0x23dc0168b970d0e 0x143a01ec8291bba 0x16639987a7161a 0x1a1c1978cb102d2))) (q (q (w 0x23dc0168b9712fe 0xb402c40979bba 0xcea02cc6871bba 0xcbc02c8169171a) (w 0xfbc3c485b2814f 0x1a3c21482350b2e 0x29c1f687371346 0x14ec02c81690676)) (q (w 0x25c46e803d0a6e 0x2e5c4bf832f12c6 0xf66ee88f7005a 0x8bc167857900b9) (w 0x8d42cb85b2812f 0x32dc56188dd187e 0x30c3c48637012e 0x10a422b898507de)))))) (q (q (q (q (q (w 0x196c32b86590b5a 0x5a44d1868d0d1e 0x14944b187330e6e 0x23dc0168b9712fe) (w 0x5a402c40979bba 0x25fc52d821480b3 0x377447b802d172e 0x117c53b40a78562)) (q (w 0x291c26d815b1732 0x149410880a71a06 0xd9c1cb8b9712fe 0xcbc04b850f11ee) (w 0x29e6ee802d0d0e 0x942c782e70729 0x1745358b990c32 0x56c34683d50f4e))) (q (q (w 0x291c26d8659074e 0x32dc06189851a06 0x9cc1cb896310f6 0x1a1c04b850f06ce) (w 0xb45cb897f00b2 0x29c1978ddd11ee 0x136c408872e80b3 0x23dc0168d03148e)) (q (w 0x60a053c5251bba 0x201449a80a70bfa 0xf7442780f7020a 0x32ac2e18cc300ba) (w 0x143c15886371732 0xb41b38687065e 0x25fc02c8ddd11ee 0xb404b803d172e)))) (q (q (q (w 0x17201ecddd11ee 0x2e441e40598aca 0x11d457f409791de 0x2c2053cc1b05e2) (w 0x317c2e940af8af6 0x268c2c440b38a4a 0x26740a686f1050e 0x2e610c893a816b)) (q (w 0x1b2c3ad854309a9 0x2945dd40c99346 0x17458d8a4a819b 0x2bcc0a5823881a3) (w 0x1cec37a86e3069e 0x22b4465886111ae 0x3e45f08d470ebe 0x1b34399823881ab))) (q (q (w 0x1c840b481490dc2 0xd3c1788cb11642 0x250447688b711a6 0x35607c80d510e2) (w 0x19a06dc01d0961 0x1bc2c0888d098a 0x1be45a805c80cf 0x18fc178848d11a5)) (q (w 0x26a449f40e78c82 0x3be1f187c281d3 0x33a446740f19962 0x27c258410f820a) (w 0x740a3814907da 0x3246078b210e6e 0x21a44938b3b122a 0xbc4022810519d2))))) (q (q (q (q (w 0x1ccc00d8444803b 0xbc415f8a450156 0x3c4522401b873e 0x27e39d87230d9e) (w 0x12140a3814901b5 0x3c65eb8c6081b7 0x1f7a08ac1051581 0x351a090c8bf0e26)) (q (w 0x18444c14123820a 0xc8c010412b92f6 0x24b2099c39f0263 0x31e43144135873e) (w 0x10043774137827e 0x8c0624139873e 0x135c584833b0846 0x1e0c29c814902d2))) (q (q (w 0xa24065827d0e66 0x1072011c351073e 0x2bdc3f340c5880a 0x159a065c8e310aa) (w 0x21a4011414b8f16 0x3740828ce91236 0x21bc6dd87c5182e 0x2de0eb80b682a3)) (q (w 0x84a0a9c1050041 0x17c435440e181c2 0x2c74559897282b3 0x26441cf8ab482b7) (w 0x2dfa0aec8fd118e 0x13bc2324161903e 0x5c64de8b7f02d7 0x299c0d7881f0ff9)))) (q (q (q (w 0x11aa0bcc8ed0326 0x340c235417b8992 0xdb438f417f910e 0x21240f48b5f0e72) (w 0x237430d805d0186 0x14ac3d541818c26 0x2c3c0c088e50cb2 0x235446588e3115a)) (q (w 0x30c1378c988303 0x1f14463846b1092 0x61630d805d12ba 0x56c67b80c31029) (w 0x11ac292852d17ae 0x13cc1ba41878be2 0x1ffc4b984651046 0xc640618117073a))) (q (q (w 0x21240c388b90646 0x53430d805d0162 0x11ac1a8803c822f 0x184c08b8887182e) (w 0x1494559403d829a 0x11ac2f8884918ca 0xf44578dbb0186 0x53430d805d030a)) (q (w 0x38201ecc030302 0x1c841f68c3f0462 0xe6c1cc82470e72 0xbc41a883231642) (w 0x14ac44489711192 0x3860a6861b08d6 0x22e408bc39f0645 0x3860a680e112be))))))))) (q (q (q (q (q (q (q (q (w 0x23fc0c2c52b08d5 0x5ec070818791de 0x300c0c0814d007a 0x11c42be403d8b26) (w 0x4142e6851508e6 0x12340a683d90042 0xf400288eb0152 0xf630d805d0326)) (q (w 0x1ccc3e786ed1429 0x25cc3648bd68303 0x62605888490186 0x285437889a30d19) (w 0xe2c23285bf0f9e 0x63640f87f316fe 0x63440b8d571a61 0x2c3c0c488e50cb2))) (q (q (w 0x232c47188dd115a 0xf430d805d0c26 0x624463418d9806 0x62401041958f8a) (w 0x144440f88048313 0x62460b8a890632 0x186c02e8613032a 0x328423985128313)) (q (w 0x1b345b8881f138a 0x5741a1872b1016 0x53447e88c71322 0xd4409988c8832b) (w 0xcc5164133829a 0xfa442e88c9102a 0x6860a683b50646 0x8417881611641)))) (q (q (q (w 0x184c30f81330342 0x2062099c195029a 0xc6417a87f5103e 0x65409988af11fe) (w 0x300c0c6814d0312 0x349c0974133807a 0x64c01e81330346 0x119201ec61b00ba)) (q (w 0x1a4269410f821e 0x350c3e780930ae6 0xbc014810b08fe 0x43f9810f009e) (w 0x11ac192813b027e 0x2c3c05788e50a56 0x218447188dd115a 0x17430988d511ae))) (q (q (w 0x630d803d1b3a 0x1a665b83611955 0x2e2c443846b0166 0xf402e8613015e) (w 0x24e000814d0c36 0x2ce45c81851191 0x42e4b8828712bd 0x3cc082802f08c9)) (q (w 0x4cc4cb810a8267 0x5fa085c351029a 0x42c0c341618c26 0x24c0bd80b302c2) (w 0xf46ce8001029a 0x1bb40b840018c36 0xe74565827d0e66 0x317c0344093829a))))) (q (q (q (q (w 0x30c04988290ab6 0x207c414406981ba 0x265c5168b7f0066 0x1a46fd84db073e) (w 0x21ec60b8a89029a 0x40508dbb01ba 0x174309861f1b3a 0x255a000c03d0c36)) (q (w 0x68c057801714a6 0x1f9428281cc802f 0x322c42c8b450b72 0x1a60028dcf0af6) (w 0x21e43c58b83019d 0xb5400b80690142 0x40d1812f09fe 0x1743098193007a))) (q (q (w 0x9441ba40018c36 0x2d2449582191042 0x5a44d98cb1187e 0x21240f489730e66) (w 0xd4417880b10186 0x22ec4a74017916e 0xf6445b8351002e 0x372a00bc94d11a6)) (q (w 0x2ea01ec19302f2 0xbc0358219085a 0x8c0b484650676 0xd9c1a881330e66) (w 0x253c1ec839f116e 0x5c05080af127e 0x23b46f4894d007a 0x4438894111a6)))) (q (q (q (w 0x22ca000c61b00ba 0x5e474892703d2 0x249c45982891251 0x1d02011c8e9119e) (w 0x271455583970d52 0xf602e85f111d2 0x2f6c40e839702b1 0xf414b829b0b42)) (q (w 0xf6402e891911d2 0x40c98bf1119e 0x1a666c8d9c807b 0x2aec356403d807a) (w 0xf6402e8cd900d7 0xdd4557403d807a 0x10545ee87030d66 0xe5c3a0846502b2))) (q (q (w 0x2cec17883230f92 0x233c5f889271166 0xf4000819311d2 0xf6419188b2807b) (w 0x249c49480d1073e 0x64c47488cf17e2 0x25ca01ec001007a 0xd6a049cb1d18be)) (q (w 0x20745478acb0bae 0x32ea059c9210ba6 0x42e62f83611956 0x248461e89190166) (w 0x13e02780c3015e 0x249c02789b1081d 0xf943c8885a809f 0x2074399839707da)))))) (q (q (q (q (q (w 0x41427d86ed04fa 0x2cec0278465137a 0x2bc66c8d9d1166 0x64c47488cf17e2) (w 0x24a2027c03d0002 0x2462059c8e91bb6 0xbbc40e8aa1103e 0x27c451289210ba2)) (q (w 0x1cd43fc81331366 0x8c4cc89970e66 0xe7c05988b31676 0x23a44678bf11252) (w 0x13c01e80010326 0x29144d28688807b 0x18d431782b10b5a 0x2994344404f8cb2))) (q (q (w 0x1ef439d89a3148a 0x13c2f586a10f7e 0x245a027c659073e 0x114a01ec001007a) (w 0x64c4708d3b103e 0x17c40ad8d3e8167 0x4059803c825f 0x262201ec1dd0003)) (q (w 0xcac340415b8c1a 0x17dc03886b70322 0x1f8c0eb818309d2 0x1194235852508fe) (w 0x1f2440383971382 0xb6c2d883230c12 0x56c0a688c31886 0x56c070847d0002)))) (q (q (q (w 0x2e5a070c0010b26 0x5c649381619676 0xf428580e11246 0x31dc0008e150002) (w 0x300c46740e18002 0x5ee66b892282f3 0x262a0bfc605119d 0x45c40389c11a12)) (q (w 0x53446185b10646 0x4070803d02fe 0x61e000815b0c1a 0xc643e4816b0ff1) (w 0x249c4598b3b05e2 0xf40bf814d030e 0x46ff80e10002 0x40c9859e807b))) (q (q (w 0x64c02f40e1807a 0x233a02fc0e1007a 0x335c070416b8c1a 0x1afc09a8928830f) (w 0x1834470835d104a 0x23ac0c9816b029a 0x61c0108dff000a 0xf400080e100be)) (q (w 0x2d201ec0011462 0x230c62186090266 0x237c49189591806 0xf400089891292) (w 0x17e01e800103ce 0x17c66b81710c1a 0x34ea02fc0011462 0x6dc0c980a11bf2))))) (q (q (q (q (w 0x17c01e80010c12 0xf40008a30807b 0x14c05b8bfe8003 0x11040c1403d8132) (w 0x278a029c03f0f1a 0xdda02fc39f08de 0x85c14f877f003e 0x121c321863f06fa)) (q (w 0x2e0429280998a3e 0x51c3878a6b144a 0x1ccc39a813b0292 0xe7c56c820f0fae) (w 0xadc15486bf1252 0x20c43489270faa 0x64c1ec805d0c36 0x5e400085cb0b26))) (q (q (w 0x1ad46888a7a816b 0x17c455c82d917ae 0x5240a38098816f 0x172c0cd89e30276) (w 0x1ccc535870f0dda 0x85c063409987d6 0x1e043aa8035018f 0xa6c1c18197088a)) (q (w 0x149429a80990112 0x28645358a250d46 0xfac39987351366 0x2261cf85cb0a1a) (w 0x1a843518c2508b5 0x1bbc3768a250e66 0x32ec029835e8133 0x40c01e8465195a)))) (q (q (q (w 0xddc11181d70026 0x30946738c290ff2 0x21a448d805d0326 0xf607982b1073e) (w 0x1a8435182ed08b5 0x1cd44d98a2506fe 0x51c625803d0e66 0x66c0ce813b0292)) (q (w 0xacc14b82930132 0x24a41cf8089056a 0x249c48c80b70d7e 0x17430d891b10d2) (w 0x64c0bc80b507b2 0x187c00085cb0b26 0x1dac6c68bd6807b 0x14e3f387cd1932))) (q (q (w 0xe7435a85511821 0x2d9a04cc5f1072e 0x11fc6088ab906ea 0x65c19c40b594b2) (w 0x166417883510646 0x3860808376816f 0x524434861d1166 0x278c0cd80b5017a)) (q (w 0x1ccc3768169016e 0x172c2c9809907d6 0x14e02985f10c3e 0x2044b7855117ad) (w 0x14c48c87db0d2a 0x64c14788490596 0x18d41588c6f007a 0x14e15480010be2))))))) (q (q (q (q (q (q (w 0x1d4c07f877f018d 0xe9420683ef03fa 0x52429a858708aa 0x2e04350847708f2) (w 0x1bb45358a250336 0x196452287330e6a 0x17a040cc0d073e 0x16645698117032e)) (q (w 0x17e0c98c810102 0x134040c14701c1 0x309c1cf861d1366 0x24a439982f1022e) (w 0x249c01188b31676 0x14342c9805f10d2 0x9d403e404d8002 0xd2439586c30d9a))) (q (q (w 0x17e16082bd01de 0x1f612c83770e15 0x309c4eb80b58202 0x32c0a4814700be) (w 0x1f344c882f1057a 0x25b444288c70fce 0x29cc109405f8326 0x305205bc705066a)) (q (w 0xd445fc40bd807a 0x2e441cf80bd018f 0x14c30f804d00be 0x2f62e5803d18de) (w 0x309c30e81490101 0x22cc59d8929022e 0x13402f80bd10d2 0xf430f85cb0b26)))) (q (q (q (w 0x22ea026c05318de 0x17e4ae895f0eae 0x222040c61b124d 0x1f5435f8929056e) (w 0x13430d891b10d2 0x164c637805300be 0x2d7a026c03d0002 0xb645eb84191a42)) (q (w 0x14e2f8830b1572 0x1964044ca0907d9 0x1c3443140bd91c6 0x53c0218031094a) (w 0x14341da83ad03ae 0x21d409d88e510c2 0x3f408080f70fe6 0x268c50386f101e6))) (q (q (w 0x1c4411d82310d16 0x235c04d861f00ba 0xeac1d382b110c2 0x43c5fc861b11ca) (w 0x14c4728659017a 0x233c47188ad161e 0xc6026803d0002 0x174021c8491931)) (q (w 0x249c463861b0616 0x22cc30d80cc817b 0x147c09d80bd0646 0x2f5c35a84c1072e) (w 0x2ae416c80cf154e 0x118205ec1750be2 0x191410b877f08f2 0x172c292851f090e))))) (q (q (q (q (w 0x4ec53587010197 0xbc452280ab0e66 0x32c35240cd873e 0x1c443cd87b704ee) (w 0x3bc1a487291366 0xe7c17885cb046e 0x9ac05a40cb8276 0x51c06589d7184e)) (q (w 0x33417885cb0292 0x1cac3668874816b 0x22144b680b502ba 0x249c30d88c71322) (w 0x2ffc297878c816b 0xa04249898e8197 0x9442b380cb0276 0x2d2410c84651062))) (q (q (w 0x5a44d989cb1336 0xd4417883ed0e66 0x1e9c23c82a081c3 0x1c441188c3f02d2) (w 0x187c2c9839b0732 0x25c444483510136 0x9ac1bb80b681df 0x32c41bf801f0462)) (q (w 0x1ccc0b489b31396 0x5240a380ef06ce 0xd4417885cb0b26 0x1f205bc9711112) (w 0x1c9c0cd898f010e 0x30fc390871d0d9a 0x3f408087110462 0xc8c590839b0732)))) (q (q (q (w 0x22244b880e1016e 0xb5404d861f0b96 0x22ec1a882f100ba 0x2d430d802106a2) (w 0x13404d8031017a 0x164c000861f007a 0x2cec45d892880fb 0x187c2c980b500fa)) (q (w 0x13401880bd0136 0x2f402f8001007a 0x401e804d0062 0x77201ec50b0063) (w 0x283c2d4404d8062 0x8a44cd84650836 0x1db402e81691346 0x2ffc52887330e6e))) (q (q (w 0x64c2d183ed0aa2 0x2944676405f8182 0x19143cf87231396 0xddc3c08705042e) (w 0x121c3b68013088a 0x31346c4855117fe 0x64c09d8149028e 0x4e060887f0b96)) (q (w 0x11942a887ad0305 0x1f241cb89c1100e 0x17c00983230632 0x416d88c31886) (w 0x13423e859302b6 0x582026c03d0062 0x249c528805d07b2 0x136018804d1246)))))) (q (q (q (q (q (w 0x56c62188bb1315 0xf40188c0308fa 0x18845d5407d809a 0xf640118a850e6a) (w 0x24a4528839f00ba 0x13403e89230d7e 0xc470a803d0062 0xf60f280008063)) (q (w 0x35c232815319d1 0xc42bd80011806 0x31ac54d87a0809b 0xa43dc834117d2) (w 0x5ea03ec57b005e 0x21e018804d007a 0x248c04385491165 0xc40268927007a))) (q (q (w 0xf60828c268063 0xc4a026c1050191 0x44440c40878be2 0xbc404388ff1a0e) (w 0x1e52043c8cb115e 0x189419f409b8be2 0x23fc32c8c3904aa 0x21c28d84970136)) (q (w 0x22bc17888fd0002 0x4ec67a40879196 0x21c23281050ade 0x17444888af012e) (w 0x23bc00081931492 0x1192043c03111d2 0x22bc04b8183049a 0x21c2208a491122)))) (q (q (q (w 0xc447480010326 0x23bc63e800103ca 0x13c49440318062 0x2040bc861b1296) (w 0x77400083d900ba 0xdc13c8624810f 0xf7c2728895081e 0x26443e68b3e806f)) (q (w 0x151c2a28d2f105e 0x4f419140978fba 0x2e0447288c91062 0xac41f58735144a) (w 0x15142db83b50c6e 0x26e29287dd0a8e 0x10e1858bd70085 0x2314405881f105d))) (q (q (w 0x25c02189910686 0x20408282f100ba 0x10e23288e3118e 0x25e47283b517f1) (w 0x13420486f1150d 0x239404b881f0fe6 0x7a40298180809b 0x22b45878105009a)) (q (w 0x10c04d8465119e 0xc40c98087006e 0xf4418404d8002 0x4c2029c8150df2) (w 0x14e1da8053027a 0x314c49484750841 0x1fc41f982f1184e 0x252c029881f0042))))) (q (q (q (q (w 0xdc2328043009a 0x21c0c980010062 0x1360ad89268087 0x49a029c04302fd) (w 0x1dc1da813d0646 0x1de00085470a8a 0x2dfa04bcc271c09 0xd4404b809b89de)) (q (w 0x1a8205ac0310042 0xe7c51286670c42 0x8c35f89290e6a 0x27e405a89231166) (w 0x4018805300ee 0x14e0438043009a 0x1f24306801300bd 0x5fc16f835105e2))) (q (q (w 0x164c026805308ca 0x4e00080870086 0xfb40ef82c50fa9 0x20740b48733106e) (w 0x2cec082873f1962 0x5fc00989231166 0x21c021805308ca 0x25a009c0010062)) (q (w 0x17e010810506a2 0x22cc59d803d1251 0x11940bf801300be 0x21c021804d00a6) (w 0x4c03e89648027 0x145c337403d8002 0x10e2bd8541113a 0x31fc113820b1905)))) (q (q (q (w 0x81c220822b0966 0x15ec301807d07fe 0xff4021843307b2 0xc403e8603007a) (w 0xf6009857b0002 0x2bb424e8bb90175 0x35c4b2404d8af6 0x313413d40538af6)) (q (w 0x17e0c983b50c1a 0x1ccc3f78a1914e1 0x183402e811b0452 0x17c5ff820714a2) (w 0x19bc24384a90086 0x54c026805307fa 0xf42bd80d708ca 0x17e01880010026))) (q (q (w 0x286456280b909b1 0x2cec011873302d2 0x19bc243805f1166 0x11940a9804d07fa) (w 0x4c2bd803d01ae 0xf652480138002 0x401880370c4d 0x206201bc0130326)) (q (w 0x1fc4053405f918a 0x1de45781050fea 0x252c40f805f11fd 0x189c46588af05e2) (w 0xdc232810500ee 0x401e8891115e 0x4c47488cb0062 0xde30d88908063)))))))) (q (q (q (q (q (q (w 0x189a01ec01311d2 0x23a4018803d00a6 0x2e02009c0130002 0x14940088119073e) (w 0x64c6018d3a8063 0x212434a403d8026 0x1a32029cbd7163a 0xc402981190cb2)) (q (w 0x256402e8a250f4e 0x183430d871d02d2 0x843ab82f11336 0x2a44758d3b007a) (w 0x6dc0028a9101be 0x37e2018c0130326 0x64c0008d3b12ca 0xc40098005036e))) (q (q (w 0xc429180ec8063 0xc600981930002 0x1a7c3db8a1915a1 0x292c16a86330bd6) (w 0x16dc01b8021020a 0x11f447f81070cb2 0x1d3c29285670aa2 0x1447588ef0326)) (q (w 0x29d4632403791d2 0x122a01ecbd7163a 0x59c0c580d3007e 0x55c072851f02e6) (w 0x140d1803d0082 0xdc477874f0dd6 0xc447e8193145e 0x23bc63e80010026)))) (q (q (q (w 0x12a402040378062 0xf62a585510cde 0x401e88a10081 0x4c4778193145e) (w 0x28ba01bc0370062 0x64c00080370a46 0x1a4009c0130062 0x305c66c801c8063)) (q (w 0x35f201ec193006f 0x305c3e28dfb06a2 0xf45ee82d9076a 0x1494009841501ba) (w 0x4c30480310002 0x16dc4ef8dd6807b 0xdc06e403f882a 0x10540c98bdd007e))) (q (q (w 0xf42b386090026 0x64c1ab80130002 0xc8457e40378026 0xf620a8bdd02ea) (w 0x37ea00ec1930039 0xd4400e803d1176 0x37466c8069182e 0x4c00086090f8a)) (q (w 0x4c0c98357006e 0x126200ec0131b76 0x2ad42b883a119e6 0x1bb421187270ede) (w 0x1cfc6958a170dde 0x1f1201bc105027a 0x28f4049403f8026 0x372020c55107be))))) (q (q (q (q (w 0x7ec3dc40538026 0x15444508db503f2 0x11bc52c405f8946 0x20a443e87330dda) (w 0x102034c61306a2 0x10606b805f0836 0x26643fc805b1731 0xd440c98c4b0e82)) (q (w 0x840c9804100d2 0x16e080819c8083 0x14c202fc46f088a 0x9f40cd810101fa) (w 0x258c43d84b900be 0x1bb41cf83510c26 0xa2439c87750e66 0x30842e78a8e80bf))) (q (q (w 0x64c40e8c4b1a6e 0x1de0a5853c80d3 0x4ec6038baf04f9 0x17c490806900ee) (w 0xe7c1448735144a 0x128c1a880411bf6 0x154408540418042 0x27427d8ce9103a)) (q (w 0x119460b8351020a 0x7401880530082 0x17e01f80010026 0x119402f81511bf5) (w 0x40c980530082 0xc401f801d0026 0x221c018819307be 0xd5c00986090026)))) (q (q (q (w 0x1e3a00ec0130326 0x1ad435985ff0ce2 0x19c445480ce807f 0x34440f9878f1272) (w 0xfe16c88fb007e 0x7600e80131b75 0x42a2878b0fb9 0x752020c013003a)) (q (w 0x5d401e8afd097a 0x14e02080130002 0x1cd409e84591051 0xbc41b383230cb2) (w 0x1f1406e8c171bf6 0xc40098053076a 0x17e6a583e880a7 0x2bbc57e84c103a9))) (q (q (w 0x37ea01ec175007a 0xe5c01e80dd184e 0x207c3f88b7f00be 0x7400080530042) (w 0x182402080310026 0xa9403a403d8026 0x3262020c925019e 0x2acc35a8b991a22)) (q (w 0x10420285fd007e 0xfe2a28d4511f6 0x128c50c8b0908c9 0xa2458f8733090e) (w 0x305c6fd83511732 0x254c06787c501ba 0x4c1ef803f0f16 0x401e8031003a)))))) (q (w 0x36ec00986090326 0x20dc27f40318026 0xc40d18193007b 0x34fa000c001003a) (w 0xe4000857f07b2 0x7600089750002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019714067316767),(1,1805962143481282566),(2,1761313),(4,98967590600839),(6,98967590600843),(7,8634121119888098861103),(8,9335137991967364071457),(9,9150643533478849101855),(10,1116976275706552375),(11,6490997545790706143284233966829600),(13,37361029557394780168056576227783341733437218488351),(14,626472622171413963026546999327),(16,1490998),(17,792357796619728951528634564640),(18,276895188119542529707702894009510433681369394770706466),(19,1121525515335147634),(20,1058472920454586482),(21,68009161614701708844474398),(22,128649974784033),(23,1058472920454709362),(25,3579439764158967585178246059538173872339894287),(26,1010262439826583786834803482646),(27,164715775270654771511048248527078530736157),(28,15436529718),(29,8117553798961654112403),(30,8302021227051547344929),(33,343045836792535510081774765780566616981618),(34,14362787926),(35,1581086),(38,71032915284526946693070962),(39,72842392862798616356937760),(40,19109802617489906538005272892369387551),(42,124256760250451),(43,475423383278327734429534240801),(44,1121523314097201198),(45,10551785325735635435527),(46,1425454),(48,442414),(49,1085496717980836020),(51,75264524642080826546430097),(53,9335169526511544574067),(54,8670960626972396986483),(55,1121528813870129198),(57,1139532211961094177),(58,15503794342),(60,1581135),(61,326707297479799010224456539914513796038687),(64,16643981359),(65,86871082655759),(68,4464634519132372860960),(71,326710122738502948880034163708071736770591),(72,8486511185786644848673),(74,1035951072483721249),(76,5132046387855280395386581768708155),(77,1013428117349589015),(79,589389831027239135962893374267281216110614),(80,1058472921126355058),(81,8671010151721199214625),(82,132503030603822),(84,8265006138415519318049),(85,284745856294081232413839851546),(86,846837433184856282600036368415),(87,9335137998015349604466),(88,1139543212648317146),(89,105558351028255),(93,71032915243979706371031154),(97,139104395567159),(98,117661503119494),(99,37783396492972694723551264),(101,71032509456158425533882522),(102,21468247400057168896312655938725021071575165042720),(103,14228750536),(104,76170370280931170084716575),(106,4422040718792915483330936995831833),(108,9335174030107346280562),(109,18777313027333597655537865136313425935),(110,15704997946),(113,106112536551457),(115,916141522391061676920597569591),(116,8265123232001669980187),(120,626470506329994801637519245342),(122,284745856257174233466464870422),(132,596758130411793599123986063393),(134,17833500702891379806879758),(137,37783396492990289057120288),(138,93695994163116321102151711),(142,97024377391585950821515286),(144,5801338654073886930349219314401311),(145,34759975013187610776698911),(146,9664471073),(147,16107618358),(149,136355147202680),(150,139103322218696),(151,42041866001037801539708846796757508211),(153,71032915135853724371771415),(155,37222805907832086584262199461485469718),(156,710615365687965782955581202463),(159,981886983817388059),(162,8855446079355464384624),(169,100061396852759),(172,9335137998015349358749),(177,8671010164365583343730),(178,66499000662538279307149450),(180,3383607),(182,1008911880117485601),(183,9335137963375833579550),(185,581898015048859899945064489075),(186,9335169526510470668403),(187,8154168030943002083464),(190,9335174025161289031864),(191,16107651130),(193,14430077081),(194,37782510941178460310331418),(199,1121528814138876109),(210,126456051654710),(217,711652313672458273),(222,1134992873239355453),(223,9335137998015349612658),(225,8671010151720326799393),(226,94905288935630121780789279),(228,4766938253766190357717882698653718),(230,9150643533480057020530),(232,123709756268697),(237,29318849468124207614500886),(243,131956496613490),(244,792358098593123057195991621664),(246,16175046832),(247,262473513392659557448776220682),(250,9187518997881440100524),(251,94018043199622),(253,124804368777350),(265,767611684168065468537604784168),(271,139104396050479),(273,8892371075658583056529),(274,124252666609715),(278,819750800968704134),(284,3568508561317665510629469065947051408496967690),(286,76473265746556739791331473),(290,37783396492990286842298397),(292,15436283928),(294,391856601981779999),(295,1062978719373975691),(297,136905372786861),(300,10994736874783114616842),(302,1085496717980688557),(303,39881261899389527615064919489227513878),(304,129208120082546),(305,36574286205914029650010134),(307,9335174030110031011954),(318,19647258430245742634549270),(319,1139539913509404845),(322,9335174030111171895410),(325,136904298946720),(326,4868320570371933720248125938352150),(328,6369444173129812637842476311650351),(337,71032915284528045936205938),(339,100067437764751),(353,10551929453568162258958),(355,136904298463389),(358,623978001565770236149292228686),(368,475406757412059753390685814815),(377,16926990841650492131721241),(379,11289920813158069854226),(380,1135033564565086301),(382,102816485367922),(383,1966239),(384,4125806661722910743014263376384913609589063714),(385,1787947744971800582),(386,1017931725836279922),(387,837769598330101906),(392,71946777681972486200700469567958466566),(394,1135039062123225181),(396,299616248301339463385859964953),(397,18611220422133433212678941164939051042),(399,132506654941360),(401,299616248522722925113529073690),(403,104576326557677776622018591),(404,136904768463029),(409,9335174026812368273522),(417,37783174906860529969782809),(426,1932097572563058717),(432,1053941280730898604),(433,139104932995265),(441,1121528811319795827),(443,1823976541990764550),(444,8043645209524696244251),(451,1139544860841803964),(454,864778000075456545),(456,9335173996571838972018),(457,3772978842397303845547784043626528),(468,1139547611097555175),(477,1139535513248047272),(479,9298280541963685781725),(482,118207701319704),(499,7121289988699447361689),(504,76171477279255116050219122),(508,963870386419859479),(509,16912449583),(511,8670987639222433071242),(512,1032479775902164654429017956383),(513,1044962121572868231),(518,1837523629186318408),(521,1139547609620996210),(522,15705333875),(530,2535600816705977789725482202652727),(533,15033966688),(536,36272091640008665385730100),(540,4612203985716957077583),(543,1032495794575179479080858001434),(546,15089702383366206349318),(549,16711778457),(552,71032952232041246404968562),(562,14362820694),(563,8671010163816297185394),(565,3394610780561505247258),(573,72844643617810175551463482),(583,539779337260333621221463228444),(584,120960977551507),(592,117112149532786),(593,120410953375858),(596,120410684416114),(599,8080637785666051260531),(601,127008761258150),(607,55010367953477979452260374),(609,1058472916629209118),(614,15436333086),(615,4243192539750297124886),(616,103371201177208933120139334),(623,1630359),(627,16711868620),(629,777492843671939859775008243771),(636,269902967976462551764787347462),(637,26296534919090934823247901),(639,105563720744993),(643,75264635291046463315312792),(644,9150598488137263218840),(645,131956429242426),(659,123709756547225),(670,990912328974418034),(681,1139547610023698546),(689,27506087995559712257204246),(691,121510733349021),(692,1040455773166362759),(695,66196141802114400741752854),(701,129208120270962),(702,26297162157915291007500302),(703,15436898419),(706,1035930179481075739),(710,8043492068447883051041),(712,4665429634035850269335508341833760),(717,139104060121269),(727,2398324453952106733582),(736,136905372278830),(738,105560700362816),(750,2398324455051618361358),(752,66800678634040638034854036),(755,129207784546474),(756,1966273),(758,16711950540),(765,71032730754029767500349595),(771,1135039063399170220),(772,1966314),(786,1085496717511073962),(788,27808651527870649867649046),(790,15101165721),(792,15201202550771682639897),(797,5111781304270628294481473719173152),(804,134705409581170),(805,9187564043226314096814),(808,134154512908402),(810,124258908258418),(820,139104933027954),(822,136905640812658),(823,76171477279255118197964914),(831,123709890945181),(833,9298280537012527595635),(842,1008905284121591904),(843,9335174027361318961352),(851,136904701452454),(862,11806479192865622130720),(863,1135043453391888462),(869,3449143),(870,3514655),(871,3547451),(872,1121528814138884321),(876,1139544860908757149),(879,3449113),(881,3547417),(885,1008911880251703329),(886,3383583),(889,123709823656093),(890,3547423),(897,139103053611165),(902,6494042131851751071879),(908,98968060395688),(913,3547447),(914,1058472920388042866),(915,3416379),(925,3547457),(926,1139539913106604205),(931,1932107468168159302),(934,8265123232005697019962),(935,1008911880251637793),(936,1085496717980950733),(941,3449175),(942,3514711),(945,986406526230118514),(947,136905372827879),(954,3514721),(962,8670983144970533838963),(963,98967590625448),(965,1135039612953878729),(966,986399382491603098),(972,3416435),(978,72844901912760708811284618),(982,1139539913106628796),(989,10603585566),(992,9298167939323516395550),(995,1139543212312764631),(996,26296202859679909463449626),(1004,12482723887),(1013,8043645190834743615543),(1016,1116998272919207993),(1028,9187564043223428407410),(1033,8560329705972183711912),(1039,15100780697),(1046,1540278906014588953),(1050,37782326473739374294351901),(1051,123709756276893),(1057,98967926169768),(1060,9335137998015349252265),(1071,132506722214088),(1078,1121528813869981841),(1079,10604134430),(1081,981883686357368922),(1086,11806208973589243494429),(1089,9003029041347177382002),(1091,15705309280),(1099,15033172015),(1100,1139544862318485692),(1102,9298240006267967611082),(1103,616566985867709920896671506464),(1106,139104597278893),(1108,1139544862318362829),(1109,819741997224288271),(1114,1121528813870129327),(1117,37783396492972694656450592),(1122,37781108803955435071840278),(1128,1884207),(1132,8782716688776668839248514517295126),(1133,15201202613993601466400),(1141,14362001441),(1144,1121528813870358728),(1145,9187564043223227007144),(1173,8043744286519219970071),(1174,287236849089221411937397956634),(1175,138554572243041),(1176,1558366973212639306),(1182,15704719384),(1185,76473745654662473360932978),(1186,15436824666),(1189,9335169526511544524915),(1197,9335137998015013798062),(1200,132503030800430),(1205,1139547061341700301),(1209,124806650757288),(1210,1917158),(1211,1966310),(1214,16913318012),(1216,95668115750942),(1219,86446239720557494717898774),(1222,8670987648570161209459),(1225,138554170458236),(1226,16108011694),(1227,309512515282083774287235506198),(1228,2398346975798534291481),(1229,11437373169657520209951),(1230,10551947470165694996502),(1231,1139547610761887925),(1233,3449209),(1235,72846488039983529633185824),(1241,3383611),(1243,12214255663),(1245,1044962122311000233),(1246,86441553801713007995387935),(1247,708131022280062442320593084447),(1249,123159665287320),(1251,1581110),(1253,11437526296992653131814),(1254,11806479192865622130736),(1257,131956429291584),(1261,139104396075240),(1264,1139547609016713330),(1266,132506923630797),(1271,10589516532344294735897),(1273,1080987068756779072),(1274,1585335794821455904),(1275,2580767),(1281,139103322202272),(1285,2629943),(1286,2398324453952576544793),(1288,2810167),(1291,3210048751038095417370),(1292,3383639),(1294,1540340481685938263),(1298,3416445),(1301,16107421726),(1302,309512515282083774287235506190),(1304,16107700288),(1305,1062978720179241074),(1306,3416411),(1312,15704768542),(1314,11806479192865622065184),(1316,12885426223),(1320,1966127),(1322,16174620839),(1328,128657894260832),(1329,121510666264714),(1333,3383667),(1335,37783211921949166198521888),(1338,9335137998015349203089),(1342,127558852821206),(1343,57123921881760154756759566),(1345,9298275992726473170974),(1346,614076294640027436117242904608),(1350,86742604520875811462660118),(1352,1008911880251736097),(1353,38386042735230309766337391595998986354),(1354,1139547610493149365),(1356,7084369466306188484638),(1357,129207784136843),(1360,1135026959375114318),(1361,1139543212648317098),(1362,111834973429807369564209202),(1369,139104060407989),(1370,11585073225236054728730),(1372,132506990731465),(1374,1139539913509396685),(1375,1544798451580813362),(1378,11437373169657520111647),(1379,1058469622188712090),(1391,9298276030116244635762),(1394,990912328907702387),(1395,1121523315976298665),(1397,1531950),(1398,1017933926604423282),(1400,118211594494102),(1401,10551929440923711389721),(1405,1099007517198532722),(1407,16926990841650492131688462),(1409,4464634519132641361952),(1411,9335137998015349399721),(1412,1540278906819895327),(1413,136905372786864),(1419,12765709902292852490266),(1423,130306826453197),(1425,3210102781589172961294),(1432,1139547610761887858),(1433,1139539913106366621),(1437,1116998272918601785),(1440,711654509138894875),(1442,8671014676764995158130),(1449,1540278906819698713),(1450,124259109585010),(1451,10551947455322220896270),(1452,10551929453568162258970),(1456,1711502556964552764),(1460,837756402579759239),(1463,111838699131638170830815282),(1464,3514715),(1471,1013393482733314071),(1479,1135039612953886924),(1484,8892393559564879331360),(1486,128658296733720),(1487,76171182131347190468673708),(1496,136354475983053),(1497,1139534415481421978),(1501,139104396075184),(1511,127006882013353),(1512,120960977616923),(1515,1139543212648267957),(1516,1085494518957547689),(1520,1540294300586926102),(1528,981886983951990811),(1534,1058466873409265803),(1535,1058466873409249419),(1539,986374640459890766),(1543,34759827362673827502284822),(1548,1035946125889290374),(1549,34759827362673827502284825),(1555,309519768837001462063827255318),(1559,8523413684433464967302),(1564,544759813427198308464242081834),(1566,1425515),(1567,11437499272096421175334),(1573,837756402579128347),(1575,10469908508),(1576,132506654679185),(1578,131951999328286),(1579,864777994169081871),(1584,810742502202261534),(1586,864790096045736000),(1587,1040455773099180166),(1589,1058473471284396146),(1594,1139539913509036205),(1601,8707921672960638042284),(1602,1139547610761625714),(1603,127006881923171),(1608,16644882552),(1609,26297162157928486757777430),(1610,9298240006267967209642),(1611,8301958176656629891105),(1613,8338910223695174844530),(1619,9187537018878160076914),(1623,1040418382992457758),(1624,11437499272096421175318),(1629,98967590600782),(1630,1139547610493157490),(1632,284755831075917288663582760974),(1635,623987670721635192565215461408),(1636,75264524642109965081100456),(1641,11806208974138932191257),(1642,777516413555760094553181634604),(1644,1916975),(1648,1693419987324641335),(1649,1116992768381034553),(1652,391856600438267926),(1655,123709756547229),(1657,123617129618052973334986786),(1663,111829881506892948957519927),(1664,1121530463808970936),(1667,4612122900030191558685),(1669,963870379506655255),(1670,66797763742179984220291104),(1671,9187537021625127215218),(1673,16107372568),(1674,1139547611097522381),(1675,226507516444728),(1683,1085491216999776401),(1686,128658297012282),(1687,1085494517279613073),(1689,626472622171535567917967384691),(1691,1134992874514653262),(1693,1008911880251097121),(1695,626472622171607639805522198643),(1696,8043649714780571410522),(1697,74962293205176722878677106),(1703,9335110967620351402099),(1706,11585046203638290464813),(1708,131956831895610),(1712,131956831862838),(1715,15436873824),(1717,1035907084434268175),(1718,128658297274458),(1723,1085491218207735953),(1725,136355549855864),(1737,1884334),(1738,1884343),(1739,128653061382168),(1742,1499182),(1745,15436562490),(1746,1302574),(1751,1884319),(1757,15705047104),(1759,1121528813870399702),(1761,11879669806),(1764,138553498665084),(1765,8265123235304366096417),(1774,1917121),(1778,12886204480),(1780,15705260122),(1782,15436611648),(1785,1581102),(1787,1884353),(1789,16913350780),(1790,10670948406),(1791,16107913306),(1793,16913399932),(1802,16107962464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x233c46a847b1775 0xc6000857f1a7e 0xb546b380990b21 0x34fc0c98bbb0562) (w 0x15fc55182550162 0x2eea018c0310002 0x15445eb8787059e 0x34fc55180b10062)) (q (w 0x7406180010afe 0x144a00ec00112ea 0xc6469813f0e9a 0x7401fc00112ed) (w 0x185c06388be803b 0x5a44e54041873e 0x2a1439982f10b2e 0x104011891f1166))) (q (q (w 0x324432c839f1b2a 0x740008da312fa 0x74035812a803b 0x46bd89910002) (w 0x209c40f88028083 0x25f4035801c80a7 0x121c5d9405f8002 0x4ec0a684d51ada)) (q (w 0x27bc57980f91432 0x18b42328b9d0c62 0x4696896b0f8e 0x264c02f8041003a) (w 0x44bb800100be 0x1060008c90803b 0x13c02fc0011b45 0x3582020c041003a)))) (q (q (q (w 0x26546bd835107b2 0x1046bd8d591176 0x37b200ec001003a 0x7600e80418002) (w 0x1a7c080804909f1 0x6640cd8385162e 0x1bd43678b710f6e 0x14ac3cf879d14d6)) (q (w 0x1a640f8816809f 0x1de40e881f0ff1 0x1f61a881a51675 0x36544ba85f11732) (w 0x4648803f0002 0x47201fc00112fa 0x17c45cc40878276 0x100439a80228127))) (q (q (w 0x74068839f07b2 0x17c4a2814d08d6 0xfc34d800105f2 0x207c30b881c812f) (w 0xbdc4cc8b7f00a6 0x1c2438b82590402 0x12401983030006 0x7141c181f1017e)) (q (w 0x265c39980191366 0xf6403e86bd145a 0x25140a680971ace 0x324446880d10b96) (w 0x1a6c00e800112ea 0x187c02f803f073e 0x2d82001c00112ee 0xb9c29e86510a4a))))) (q (q (q (q (w 0x128c13e83390276 0x159c2758b028033 0x1d8c5788c1916d2 0x128c010801901e6) (w 0x26cc0b4839f0326 0x1af439a8a250e66 0x54c043827c8033 0x1f435e801908ca)) (q (w 0x32441cf8d6707b2 0x7402f803f0006 0x4ec2b740338002 0xcc6c940498332) (w 0x2d4c3fc40338002 0x77c28f8d6b090e 0x161441b881f0a8e 0x54c13e819d0276))) (q (q (w 0x1ccc23286ed1432 0xf6403e86bd0032 0x464888d100ba 0xc02f803f073e) (w 0x1040198193003a 0x6dc0008d668007 0x6a402940198006 0x349c403401d835e)) (q (w 0x17440f81a3071a 0x6400e860b0c32 0x6bc000819309fe 0x60008ded0006) (w 0x2c2c52a82a505c9 0x2a54664400384a6 0x2c2c62888f305aa 0x98200cc5b504a6)))) (q (q (q (w 0x9c2bd801d80c6 0x19b41b786988067 0x106045805a807f 0x139a02dc4450819) (w 0x2cc202fc6350be6 0x13c447840638be2 0x148422084e680fb 0x100c603408b80fa)) (q (w 0x1482045c5b50116 0x32c6254097913a 0x2c7c3b340998276 0x276c20a8018813b) (w 0x2af427340198b6a 0x128c04e84e6814f 0x115c02d8384813b 0x15c414c821d0846))) (q (q (w 0x1d6c3b7811509ae 0x1bb424487270d96 0xb0c59186ef0de2 0x2b202dc2f1020a) (w 0x159c39086cd0eba 0xa74171831f067a 0xbc440e805b0106 0x22cc4938037020a)) (q (w 0x186c528891b10d2 0x11946f98193079a 0x233c12688ac806f 0xde23283cd006e) (w 0x1fe418c8cef1895 0x186c49389190a4e 0x16e4e38df30326 0x16c056c079119d)))))) (q (q (q (q (q (w 0x2f642284037806e 0x1d44067805b8b6e 0x336405ac57b009a 0xf342f483cf00ba) (w 0xe8c6aa86a0816f 0x1bbc6798727144a 0x30e205cc19d15fe 0x3774312844104aa)) (q (w 0x24a4122881d0a9e 0x1fe40c181750d7e 0x22cc178892701ee 0x1e645b740bd879a) (w 0x67405c86ef0f02 0x2640cc40b985e2 0xc7c39085670d9a 0x20c14e82e3067a))) (q (q (w 0x24a4122881d0172 0x21a448d85930d7e 0xf3445982f1124e 0x2dc01b85e9017a) (w 0x17466c8c3d0326 0xeec55c8d328133 0x17c469f8b071976 0x17466c80990186)) (q (w 0xf3445985e9016e 0x26603c88cf079e 0x312c05cc67f0de5 0x246429383c50632) (w 0x2641e688b3124e 0x1e40c980b7006e 0x2ec41304037815a 0xe8c39180248133)))) (q (q (q (w 0x44c027834b0ef2 0x1afc494863b0ae2 0x249c434891b1542 0x1782012c2f1122e) (w 0x4bc2cd80eb0abe 0x30c2f88b071976 0x164c07980fd004a 0x1fe40ec8cd9187a)) (q (w 0xdc0c98bf10632 0x233c49383cd1166 0x13e02e861b14a2 0x2fc44678a8d130d) (w 0x2a9205bc1930c36 0xd542bb83bb0f3a 0x20742f88b070162 0x30f42c9804f004a))) (q (q (w 0x64c5f8891719b2 0xbc405b80fd14a2 0x186c4598037119e 0xe12012c3cd00ba) (w 0xf3c012404f8536 0xb9c02a8628804b 0x4cc05780b71542 0x22cc48b8bf10af6)) (q (w 0x64c30d8a5119b2 0xdc1e680251be6 0x37ca02ac42b004b 0xbc401b8105016e) (w 0x26c05b40bd938e 0xbc405e84651be6 0x2b401b8055138e 0x26e0f38e1480ab))))) (q (q (q (q (w 0x15421580a11bb9 0x1b2012c037004a 0xde225850310be 0x15c202ac5d90ecd) (w 0x1dbc55a86410d3a 0x1bbc37687270f32 0x1542b780490276 0xd8c49485771232)) (q (w 0xf34459810505e2 0x1240f0828a8093 0x119408288c5103a 0x33641b985b51026) (w 0x942f483631252 0x233c1e688b305e2 0x1892024c05d0c36 0x2ffc0678b0b0f4a))) (q (q (w 0x341c28d881d092e 0xbc4494891900aa 0x1f446783cd1166 0xb3203ec36309e2) (w 0x12403e85270172 0x174409861b19b2 0x16d41b18193079a 0x22d401285e906e6)) (q (w 0x1fe2024c0250bd2 0x3dc232807d89ea 0x22cc17880b7020a 0x1bc1e6861b119e) (w 0x12601285e90092 0x174037c03319b1 0x9402485e9116a 0x15f414e8c92804b)))) (q (q (q (w 0x14cc41a4049820a 0x9b42ea81ee816f 0xc9c0258233062e 0x67c6588ab5070a) (w 0x1bd439186cf146a 0x133c3af87590b06 0x23ac08284bf17c2 0x53401082f1000a)) (q (w 0x69c03487f28097 0x2982034c7cf035a 0x147a05ccc3d005a 0x13c0cf40bd897a) (w 0x1c8438e86cd0e4e 0xa7453f83f4809f 0x32c408a83470532 0x2f409d80bf809e))) (q (q (w 0xc7c2b3806d019e 0x38c0d582e3103a 0x23ac08281a31232 0xf3401082f1000a) (w 0x17a405c805d0c36 0xf9c2c640bd804a 0x53407488731a82 0x2fa060c1a30326)) (q (w 0x1447581050346 0x2fe1e6802105e2 0x17d405f80c1027d 0x17462882e30c6a) (w 0x2f401285e90172 0x104410c8c86817f 0x1fc02481151982 0x3a43ed848d009e))))))) (q (q (q (q (q (q (w 0x23ac0828125127e 0xf3401082f1000a 0x2fc05e805d004a 0x98a024c0ad079e) (w 0x149c49386bf002a 0x840d18a030516 0xa740864015879a 0x41402781150532)) (q (w 0x245c5f8804b05e2 0x4140c98079002a 0x1447583cd0042 0x1a200ac049004a) (w 0x12400a81a31aee 0x255a00ac0250bd2 0x15ec02d402d805a 0x1343a880ce8093))) (q (q (w 0xcc04c404b8af6 0x5401280050172 0x15d2012c3cf0bd2 0x13e33784a90086) (w 0x37741e780b50141 0x9400a83cd0bd2 0x15c200ac0471bee 0xa3c11640259542)) (q (w 0x16e12d805c808f 0xf7a034c28f05c9 0xaac02e4079851e 0x266147881280ff) (w 0xffa056c28f0bf5 0xa3c61740b5851e 0x2fe1478c82817b 0x256a060cd0f00b9)))) (q (q (q (w 0xa3c32540c7851e 0x32e46c805c8193 0x172069cae700b9 0x34bc02e40d78ad2) (w 0x386386805c81bf 0x172071cc7500b9 0xa3c54940e59376 0x3b6436805c81d3)) (q (w 0x2602077c36100b9 0xa8c02e40f9851e 0x34614780d081fb 0x114207fc24f00b9) (w 0x42402e4101851e 0x176424805c8207 0x12205cc28f0171 0x144754049851e))) (q (q (w 0x15dc67f857a820f 0x2f406284488213 0x426640c5816a 0x1094083410b802a) (w 0xe7c42287c114de 0x544e9410d90ae 0x23446d2810a821f 0x44600a80788217)) (q (w 0x44e2808c970bd9 0xb1a055c62b0155 0xd3c1794115839e 0x26f44fb81c4822f) (w 0x1cac3ba89f48233 0xe5c33b88988237 0xdfc4b08843023b 0x49655182551776))))) (q (q (q (q (w 0x4ae5518dc31775 0x33a4097c44b0ff1 0x1141a18131820a 0x133409584e712fa) (w 0x42c00a8da31bda 0x25dc2bf8751065e 0x37b2095c015012a 0x46c0e24135802a)) (q (w 0x359c266894512fa 0x2c46d182f1026a 0x2544bb857f0256 0xe5c44c40b1802a) (w 0x210c08e83ea8257 0x2eec39982b112c2 0x47655181251366 0x4961a780fb184d))) (q (q (w 0x266a058cda50161 0x135a09ec3e91416 0x5a450c8ac50b3a 0x4fe08283e90e66) (w 0x18942f98dc30c69 0x42c4bb844b028f 0x370c31284e68293 0x21c4cc405f80be)) (q (w 0xfe467487f919a6 0xe7c0a4805f008a 0x359c197828512fa 0x13346d180151bda) (w 0x42c4bb80b11b4a 0xe5c37688da80bf 0x17c40228c85137e 0x662043c32f04ce)))) (q (q (q (w 0x1cd437786bd0662 0xe7c08d84010702 0x25140a6808712fa 0x37b46d184cd00be) (w 0x2c46d280151ace 0x369404a810b12ee 0x1da02fc8d1002a 0x2312029c0530c2e)) (q (w 0x7442668077820a 0x14a043c24900a6 0x21c4a2848d016e 0x25f42768045024a) (w 0x4d46d182f1023a 0x17c4bb810b065e 0x18a043c8d10afe 0x77c09040638aa6))) (q (q (w 0x1ccc48f88270dda 0xcbc1f4813f09f6 0xd3c2258248812b 0xe7c1458147012a) (w 0x3694437806312fa 0x266421f8052812b 0x26f40a682e70dde 0x11404a89450232)) (q (w 0x21bc4be839f09da 0xcbc00a8da51bda 0x25dc02f808700c6 0x14e4688da30216) (w 0x68c1638daf09fd 0x54085805f00a6 0x540098a2a80a7 0x43202fcda500a6)))))) (q (q (q (q (q (w 0x215a031c8551506 0x24c42b40879176 0xcbc42a8a991176 0x440784093907a) (w 0xc7c0b940118186 0x70c008806302ae 0x1d3c5488103014a 0x2a644238093000a)) (q (w 0x4641e832f10aa 0x30c2ad805d01e1 0x335202ec855010e 0x1c14385821303fe) (w 0x26cc4e5801f06ee 0x1ccc0a1814102d2 0xe7443e80f50646 0x164c2e5805d101e))) (q (q (w 0x7e178883310aa 0x68c0d980df0a11 0x207c015405d800a 0x20f4008801f00ba) (w 0xcbc42a8a991076 0x17c00a80530026 0x7e52880119b4a 0x1c8c36782911399)) (q (w 0x42015c39f0e76 0xdfa02ec0151492 0x190414c86570256 0x5a44d98a6b1396) (w 0x249c17881e90e66 0x233c02e80c70aee 0x17e008801f0c36 0x26cc1bf82991395)))) (q (q (q (w 0x24a4399839f02d2 0x186c19780150046 0x17c493801105e2 0x4430d805d119e) (w 0x1763ec80108047 0x186c69d80a31231 0x14c011801100bf 0x1ec43464023802a)) (q (w 0xd4449486590056 0x249c035861b1492 0x7c011805d0c36 0x130a008c011002a) (w 0x14c00a80131b4a 0x58c074401f8022 0x8e2bd8029005e 0x7c2bd80c714a1))) (q (q (w 0x130a00fc0530022 0x14c009801105fe 0xc1c1f8402b802a 0x16dc2548099041a) (w 0x15ec026804b0cde 0x5400984c31b4a 0x4c6f284c28097 0x1284183405d802a)) (q (w 0x195c04c8afb041a 0xd44670868d0b5a 0x14c2bd8b55065e 0xa5419b40638022) (w 0x1ec439d872307da 0x15ec5aa82e700c6 0x4400984c31b4a 0x18e1a8801500a6))))) (q (q (q (q (w 0x18c4418657198d 0x186c02580230af6 0x130c197801f1b4a 0x5402980110026) (w 0x186c02e891906a2 0x5400984c31b4a 0x20402980110056 0x5400984c31b4a)) (q (w 0x1c92015c0530022 0x2ff405a805d8882 0x12c33784a90086 0x8c01580a1009a) (w 0x4c261801f1b4a 0xcbc029857b002a 0x89434640238022 0x1dcc39189a3066e))) (q (q (w 0x284419d402b8ef2 0x369405188968087 0x8c00a80130986 0x13a009c0530022) (w 0x4c050804d0096 0x8c0d18005003e 0x46029832f0022 0x5447c80150b89)) (q (w 0x45c06d85dc8027 0x21a43fc82f1181e 0x7e674850b028a 0x1e400981050896) (w 0x440538045157a 0x8e515832f002a 0x53417881171a25 0x446ff817f09ea)))) (q (q (q (w 0x37fc091817e8097 0x5406a87f2809f 0x13c0224063808a 0x28ac027c32f0096) (w 0x42011c0130046 0x112c3f6406b8262 0x29c55e804500d6 0x3152040c32f0022)) (q (w 0x8c1a78081009e 0x139c00840238026 0x25cc20d8058809f 0x59401d873d03f6) (w 0x153422080ff1566 0x14c03c804f0bee 0xee19780150022 0x7a027c44b0021))) (q (q (w 0x13c1978045020a 0x4c011803b1a9e 0x7e197801500f2 0x4c00f834f00d5) (w 0xec6a7832f008a 0x344a00fca2b0046 0x2fc43e4404f89ea 0x4dc2af86d880d7)) (q (w 0x234c031848d0896 0x1aa031c677008a 0x1ae082825f0c1a 0x48c41087030db1) (w 0x1ac1a386990b76 0x19dc03182f103b6 0x7c0258045020a 0xcbc00880530026)))))))) (q (q (q (q (q (q (q (w 0x12344988b3280c7 0x1aa018c8d30062 0x32c3b4803105e2 0x179421d8045020a) (w 0x7c025805b0bf2 0xcbc00a80790026 0x1d943ad8be080d7 0x2072018c8d30062)) (q (w 0x158a040c45d1666 0x20422587eb091a 0x183401882f103b6 0x179421d806b011e) (w 0x11408285f900b6 0x1e4009801f0096 0xc619780150022 0xe6c1cc87990601))) (q (q (w 0x4f438e894110e2 0x5fc1788cb10392 0x1a6c34385930b96 0xcbc0258045020a) (w 0x4402c8411045e 0xbc455f406b80a6 0x1a6432b817f09a2 0x164208806b068e)) (q (w 0x18c01889730b7a 0x14c03c804b008a 0x4c19780150022 0x4e00f80230aee) (w 0xf0c22585f70d61 0x287402c401f8cee 0x38540098a2a8047 0x4e02980110752)))) (q (q (q (w 0x4a018c5bd14f9 0x90c0be401385fe 0x12e2de85a70b4a 0x14c00883a90025) (w 0x18e05180788027 0x7c63281b718c1 0x34c07186eb1522 0xcbc031406b9b4a)) (q (w 0x540358053002a 0x1ae00980530022 0x2060028d4f0895 0x25cc2fc805b0479) (w 0x4243ce875d0046 0x7c02b80811b96 0x2a43a786eb1522 0x14c00880151b4a))) (q (q (w 0x1b6200fc013020e 0x19dc225816d00e6 0x1ac031801e8047 0x4c029832f002a) (w 0x2642dd8696803f 0x8c34a80e30bf2 0x12e002898d0096 0x177c559806514c5)) (q (w 0x8e01185f70bce 0xc434a860f01c5 0x44197804b0046 0x54009800500a6) (w 0x1baa011c01f12b2 0x4c00882ff0102 0x144423404b802a 0x1234307860d1b4a))))) (q (q (q (q (w 0x8c2bb804b127e 0x7c46a895905e2 0xea400981070b96 0x4b2009c0530022) (w 0x34c3c3401f8b76 0x155c2f380bf1566 0x262011c5ed0bee 0x82c071827f003e)) (q (w 0x17dc2f6401f8046 0x5541e340239566 0x1e1456387ad0076 0xcbc00f80150bda) (w 0x14c00985450046 0x11042f6403b8022 0x4c2a2803b0e7a 0x155c2f6403b8022))) (q (q (w 0x4a011c9730046 0x4a025c0110bda 0x1342028c01109da 0x5403c80590822) (w 0x114073879d0eba 0x155c2fb86af0cae 0x7c2bb803b0096 0x4419780530026)) (q (w 0x8343d683c7022a 0x7c011804b0aae 0x5419780530022 0x24b200fc0510026) (w 0x37fc0bf8da51682 0x195c276804514a2 0x1eb459988a5072e 0x7c061804b0aae)))) (q (q (q (w 0x4419780130076 0x1bac0708c668027 0x7e0d180050e9e 0x2f42011c347181d) (w 0x112c25e8a170a0e 0x139c02281050046 0x19e400f817f1456 0x16ac2598411019e)) (q (w 0x34c03f8dc30f0e 0x325430380bf1b4a 0x4c008832f002a 0x139c6df401f80a6) (w 0x7e0298011003e 0x2a6c05680d703ed 0x263404b889d0922 0x7c3a884410bce))) (q (q (w 0x344a00fc01300a6 0x28c451583430896 0x546d28e0302fe 0x8e52880110026) (w 0x217c06f80030d4d 0x16d43b385d915ca 0x1d9c011400389ce 0x12ba01dc0530022)) (q (w 0x15ac0238177000e 0x10dc52a8069054e 0x217c0f684c50d4e 0xc01d85d915ca) (w 0x5401185b509ce 0x14c0098011065e 0xd0c0274003803e 0x5fc518801f9456)))))) (q (q (q (q (q (w 0x4400a8da51c06 0x313c14640238026 0x28ac178810500ee 0x36945488e0302fe) (w 0x8c022806d0a9e 0xc009832f002a 0x44001818f14a2 0x534055400380a6)) (q (w 0x28ac18a82e100f6 0x37fc70a8e031462 0x4c28585cb002a 0x5451840239b4a) (w 0x38540db8a2a8077 0xc0118da50076 0x13d41c9404794a2 0x239446a8b0b0562))) (q (q (w 0x112025c0151196 0x234c467804b0872 0x4c19788d511ca 0x14c00880470006) (w 0x23a41bc81848097 0x20f447788ff11da 0x3b46e4404f802a 0x440098053008e)) (q (w 0x1144958ce880a3 0x245c1a187fd09ea 0x227a02bc32f108a 0x13d402240598a56) (w 0x211c1a181190ffe 0x13c028805700b2 0x11c0018013065e 0x12c178801100a6)))) (q (q (q (w 0x3b43a7404b9b4a 0x11c00a804b1b4a 0xfea025c01100a6 0x227a027c04b0026) (w 0x1f6430d89191542 0x14c00a804f1492 0x11c00180130022 0x54025805f0096)) (q (w 0x369400f400380a6 0x142c4978a5113a6 0x7e00a80110026 0x1efc01a86230d49) (w 0x21a404f801b0ebe 0xd24082860d1236 0x6e178839f027a 0x259c491831b0199))) (q (q (w 0xd241a6801b10fe 0xe7c17885cb027a 0xd66d28a2a8037 0x7c02282690036) (w 0x274c70a892f065e 0x4c00185930a16 0x6e528801500a6 0x94c00d8a510045)) (q (w 0x6e00180530022 0x385452881b70069 0x44129801b021e 0x344a001c00300a6) (w 0x380c51583430a02 0x44001801302fe 0x1b42009c2ff0076 0x4c00880530b6a))))) (q (q (q (q (w 0x17465340038006 0x3f4060857b0027 0xcbc02980030022 0x380c09c899c8037) (w 0x274c00d809b1bfe 0xcbc0088333002a 0x172c657817f0266 0x369452880530006)) (q (w 0xc4009401b94a2 0x15ec00d80a109da 0x4e00180530022 0x34ea00dc607017d) (w 0x7e009801513e6 0x32bc00f81b71c29 0x4c02980030b96 0x369401e401f9b4a))) (q (q (w 0x68c00a801f0142 0x7e02980030026 0x8e223815f012d 0x16ec080820b0035) (w 0x8c05a8441019e 0x6e2bd8333009a 0xc1c2058211173d 0x15ec05d8c9b095a)) (q (w 0x1c00580c48047 0x1e2003c57b0046 0x1400f80070036 0x4419980150026) (w 0x1e001832f00a6 0x15ec00380270039 0xe02980110006 0x452040078c12)))) (q (q (q (w 0x2e6d28003002a 0x2e005800319b1 0x3402008c41304cd 0x86433b8c3f068e) (w 0x105406985a711e6 0x25d2009c5b50186 0x10c416401b8006 0x1ff200ec7f301f6)) (q (w 0x4c60d87210e8e 0x17f42738045003a 0xdbc1c3885f133e 0xca4680842f068e) (w 0x86420888f30cee 0x169c06485a501ca 0x30c001832f082a 0x4e003800b0b6a))) (q (q (w 0x36ea00ec00301b9 0x250a00fc003002a 0x278403a84bd10be 0x266c56282e70432) (w 0x1142da8cbd068e 0x123a011c32f0022 0x108c29284570a3e 0x15c409d8487096a)) (q (w 0x26f45ac8b0909ae 0x1c84366875d0eea 0x7c08284fb0046 0x30c34d8da502de) (w 0x11444383470d0e 0xc00e832f0022 0x6c2da8013197a 0x365a00ec00b000e))))))) (q (q (q (q (q (q (w 0x22a450c844b105a 0xfb4208885f0e66 0x86414a85a900ea 0x16d465e83470cd2) (w 0x7e1978011008a 0x201406c836f0721 0xcec19b80fb05ce 0xfb2011c3470186)) (q (w 0x8c0b48733001e 0x7430a88f7003e 0x32f41a38011008a 0x5400d85b50026) (w 0x2c0038003065e 0x6c68a85ec801f 0x3e0058007001e 0x22a2008c0130035))) (q (q (w 0x1baa009c40510be 0x112c2f680b91b4a 0x16d400886690026 0x54005800f0036) (w 0x270a007c0070006 0x17045c788f3007e 0x24f2008c5b504a6 0x10541a18dbf09ea)) (q (w 0x37ec003801b0016 0x546dd8a41001e 0x42009c00301ba 0x1646f48013013a) (w 0x37ec6dd888701ba 0x3c0038003002a 0x466d2800b0036 0xb43098da51a75)))) (q (q (q (w 0x336400180150022 0x13b46df40118006 0x109c2184013882a 0x1a8409484d7096e) (w 0x286451286df09aa 0x291439987350e6e 0xd3c07d81a3073e 0xc3c2f58045127a)) (q (w 0x15d422784ed0a02 0xac40778767077e 0x94c27b8637019e 0x37ec6dd80dd0026) (w 0x16d4008878b19b2 0x3c00d800b0d0e 0x541978003000e 0xc6ce88388007))) (q (q (w 0x182003c0150002 0xc093400b8006 0x1a007ca511b3a 0x5400088410c36) (w 0x367400180388003 0x54524400791a2 0x16d410f40118016 0x4003800b001e)) (q (w 0x36fc02a8ae48027 0x227c69b85250116 0x186c45989191252 0x440098cd901a2) (w 0xc00a800b0fb2 0x4600780070002 0x3c008806f0015 0x13b4008c0070002))))) (q (q (q (q (w 0x1b4420a40138002 0x42da80131b7e 0x4e008800f000e 0x170447988090041) (w 0x400782530006 0x192426f83448037 0x23cc6808241179e 0x6c088880903ea)) (q (w 0x94c31b84ed14fa 0x42da80110026 0x2a008c00f000e 0x4600888410c36) (w 0xca407580710321 0x140c34188f10896 0x543758a9106d2 0xc00880210346))) (q (q (w 0x3c00380190b6a 0x36fc20a86d10002 0x42da8011000a 0x1d3a002c00f000e) (w 0x23ca003c0150226 0x24440480670446 0x13fc1638d3b0dd6 0x68c0108007000a)) (q (w 0xc00a80010022 0x186c6fe4001801e 0x600080030016 0xf2c000400386f6) (w 0x1e17e8000800b 0x2005c3b30001 0xedc000400f84ca 0x4e1e980008023)))) (q (q (q (w 0x200acaeb0001 0xe3c000401987ae 0x7612e80008037 0xc42000c3050001) (w 0x10459d40038006 0x4143918ac50006 0x7e1a88d168007 0x269a011c8d10029)) (q (w 0x9e2f888990cae 0xd3c2d782950675 0x196400f402d81ee 0xc666c8014803f) (w 0x56201ac7bb0029 0x1bb45ab881d0022 0x1400b89170e66 0x8c00a894b0c36))) (q (q (w 0x32ea008c031006a 0x2cec013800b14ea 0x23462b8083124e 0x8c00280150022) (w 0x1d9c01880c3006a 0x294401180310be2 0x294400a400b802a 0x2e00580208023)) (q (w 0x1bc4365802d00f9 0x3dc03e40178c36 0x5430d8017033a 0x9e2da8036802f) (w 0x1fe40138be1122d 0x1b2c3ad861b005a 0x11408282c30de2 0x540028a49002e)))))) (q (q (q (q (q (w 0x540028a48802f 0x7e376801e804f 0x6f4686402d833a 0x1014220878d0a42) (w 0x246201bc9290306 0x2d5c40e881f0c76 0x249c35f8037122e 0x7c685819b0276)) (q (w 0x249c01680f70ff2 0x9c30d892919c6 0x2c0118015002e 0x5e00a87bb0022) (w 0xa7414b8a0d025d 0x23a452885b513ca 0x540468023000a 0x2cec044401f802e))) (q (q (w 0x234493800511d2 0x23400f86bf052e 0x1eec00a80170016 0x4c0108031002a) (w 0x5e52480148017 0x9c1f0861b0165 0x6401a800b002a 0xbc000811e8017)) (q (w 0x22ac0ce401f8af6 0x135c3af86f50006 0x119c05e82190822 0x2c00a857b0986) (w 0xa400f4003808a 0x2c0df80ae803f 0x8600a801111a2 0x7c2bd8dbf0021)))) (q (q (q (w 0x16e45a240278016 0x2b7c0e684070012 0x1fe2004c57b003a 0x1b8c48d88690472) (w 0x214046873b0dea 0x121c26a8b230ebe 0xc52880170012 0x5437580270fe2)) (q (w 0xfe402284c30042 0x1c62013c00b003e 0x33c2dc8b55000e 0x743a88049168a) (w 0x7c01380a10022 0x234400580150af6 0x5466c8013002a 0x2d52003c0050032))) (q (q (w 0x33a00dcaed0036 0x6c00a87510092 0x6e008800b0af6 0x2200fc0230026) (w 0x130c0018b23090e 0xca001c0450016 0x5400888d10016 0x24a4550869e8013)) (q (w 0x1c74512861b1232 0x16e46358219067a 0x195c00682e70bd6 0x2bec0e686551466) (w 0x2f46a184e1001e 0xbc014800101e6 0x2c2bd801d002a 0xc14e802a8003))))) (q (q (w 0x246459d8927004a 0x402281050c36 0x84008801f002a 0x26dc005857b0012) (w 0x4c01a8023002a 0xe00d80228003 0x2c00180a10045 0x52000c0130002)) (q (w 0x400b81b7112e 0xe005801501f2 0x13fc001881f000d 0x1400c80310002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h95 h97 h103 h108
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u44 := (R u108 Z2223 108)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3933,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z894 18),(R u34 Z1720 34),Z2795⟩,⟨⟨Z309,Z4010,Z309,Z309⟩,(R u82 Z1109 82),(R u40 Z2021 40),Z3015⟩,⟨⟨Z529,(R Z4079 u103 103),Z529,Z529⟩,Z1274,(R u108 Z2268 108),Z3496⟩,⟨⟨Z714,Z4159,Z714,Z714⟩,(R (R Z1470 u31 31) u61 61),(R Z2539 u97 97),Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,Z950,Z1799,(R u55 Z2860 55)⟩,⟨⟨(R u40 Z372 40),Z4028,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1156,Z2100,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z564,(R Z4109 u103 103),Z564,Z564⟩,(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨(R Z772 u111 111),Z1508,Z2624,Z3848⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3969 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z997 82),Z1886,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4045,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1199,(R u98 Z2151 98),Z3321⟩,⟨⟨Z624,Z4125,Z624,Z624⟩,Z1381,Z2356,Z3633⟩,⟨Z792,Z1542,Z2691,Z3881⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3985,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,(R u98 Z1938 98),Z2978⟩,⟨⟨(R Z483 u2 2),Z4062,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1227,Z2211,Z3437⟩,⟨⟨Z660,Z4142,Z660,Z660⟩,Z1424,Z2376,Z3733⟩,⟨Z819,Z1606,(R (R Z2748 u119 119) u125 125),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),(R u98 Z1737 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z317,Z4015,Z317,Z317⟩,(R u82 Z1120 82),Z2067,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨Z541,Z4087,Z541,Z541⟩,Z1283,(R u108 Z2273 108),Z3521⟩,⟨⟨Z719,Z4163,Z719,Z719⟩,(R u95 Z1475 95),(R u34 (R u18 Z2561 18) 34),Z3799⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,(R u40 (R u34 Z1811 34) 40),(R u55 Z2866 55)⟩,⟨⟨Z391,Z4032,Z391,Z391⟩,(R u95 Z1163 95),Z2109,Z3221⟩,⟨⟨(R Z590 u44 44),(R Z4113 u103 103),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u82 Z1332 82),Z2331,Z3593⟩,⟨Z780,Z1514,(R (R Z2645 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3973,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1007 82),(R (R Z1900 u97 97) u103 103),Z2947⟩,⟨⟨(R u65 Z437 65),Z4049,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1211,(R u108 (R u98 Z2158 98) 108),Z3328⟩,⟨⟨Z632,Z4129,Z632,Z632⟩,Z1395,Z2361,Z3641⟩,⟨Z796,Z1548,Z2699,Z3899⟩⟩,⟨⟨⟨Z275,(R Z3993 u103 103),Z275,Z275⟩,Z1076,(R Z1955 u104 104),Z2992⟩,⟨⟨Z492,(R Z4067 u103 103),Z492,Z492⟩,Z1236,(R u108 Z2253 108),Z3452⟩,⟨⟨Z668,Z4146,Z668,Z668⟩,Z1430,Z2380,Z3741⟩,⟨Z823,(R (R Z1629 u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3942,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z910 82),Z1746,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z328,Z4019,Z328,Z328⟩,Z1130,Z2083,(R (R Z3097 u44 44) u64 64)⟩,⟨⟨Z547,Z4099,Z547,Z547⟩,(R u18 Z1290 18),(R (R Z2299 u47 47) u61 61),Z3546⟩,⟨⟨Z723,Z4167,Z723,Z723⟩,(R u95 Z1487 95),(R u98 (R u82 Z2587 82) 98),Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z971 18),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z402 u104 104),Z4036,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1182,(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z605,Z4117,Z605,Z605⟩,Z1344,Z2337,Z3613⟩,⟨Z784,Z1529,Z2668,Z3864⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3977,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1012 82),(R u40 (R u34 Z1906 34) 40),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),Z4054,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1216,Z2170,Z3341⟩,⟨⟨Z645,Z4133,Z645,Z645⟩,Z1401,Z2365,Z3697⟩,⟨Z810,(R u127 (R u95 Z1589 95) 127),Z2710,Z3903⟩⟩,⟨⟨⟨Z288,Z3997,Z288,Z288⟩,(R u18 Z1083 18),(R u55 Z1970 55),Z2998⟩,⟨⟨(R Z510 u66 66),Z4071,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1248,(R u108 Z2257 108),Z3463⟩,⟨⟨Z694,Z4151,Z694,Z694⟩,Z1437,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),(R u95 Z1640 95),Z2781,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3946,(R u1 Z99 1),(R u1 Z99 1)⟩,Z917,Z1782,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R Z352 u103 103),Z4024,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u55 Z1142 55),Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z556,(R Z4105 u103 103),Z556,Z556⟩,(R u18 Z1305 18),Z2309,Z3560⟩,⟨(R (R Z747 u31 31) u47 47),Z1501,(R u55 Z2606 55),Z3835⟩⟩,⟨⟨⟨Z161,Z3964,Z161,Z161⟩,(R u18 Z982 18),(R u98 Z1841 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u1 Z411 1),Z4041,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,(R u34 Z2135 34),(R Z3229 u128 128)⟩,⟨⟨Z612,Z4121,Z612,Z612⟩,(R (R Z1364 u31 31) u59 59),Z2343,Z3618⟩,⟨Z788,Z1538,Z2680,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3981,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1046,(R u40 (R u34 Z1917 34) 40),Z2966⟩,⟨⟨(R u65 Z452 65),Z4058,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1223,(R (R Z2196 u47 47) u59 59),Z3415⟩,⟨⟨Z653,Z4137,Z653,Z653⟩,Z1412,Z2370,Z3718⟩,⟨Z815,(R u127 (R u95 Z1597 95) 127),Z2732,Z3908⟩⟩,⟨⟨⟨Z300,Z4006,Z300,Z300⟩,(R u18 Z1094 18),(R u40 Z2016 40),Z3007⟩,⟨⟨Z519,Z4075,Z519,Z519⟩,Z1260,(R u108 Z2262 108),Z3489⟩,⟨⟨Z703,Z4155,Z703,Z703⟩,Z1442,Z2511,Z3764⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),Z2788,(R Z3928 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),(R u34 (R Z1729 u2 2) 34),Z2799⟩,⟨⟨Z310,Z4012,Z310,Z310⟩,(R u82 Z1113 82),(R u40 Z2029 40),Z3016⟩,⟨⟨Z530,Z4081,Z530,Z530⟩,Z1277,(R u108 Z2269 108),Z3498⟩,⟨⟨Z716,Z4160,Z716,Z716⟩,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,Z952,(R u40 (R u34 Z1800 34) 40),(R u55 (R u40 Z2862 40) 55)⟩,⟨⟨Z380,Z4029,Z380,Z380⟩,(R u95 Z1157 95),Z2102,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z565,(R Z4110 u103 103),Z565,Z565⟩,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨Z777,Z1509,Z2630,Z3849⟩⟩,⟨⟨⟨Z194,Z3970,Z194,Z194⟩,(R u82 Z998 82),Z1887,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4046,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1200,(R u98 Z2152 98),Z3323⟩,⟨⟨Z626,Z4126,Z626,Z626⟩,(R u95 Z1384 95),Z2357,Z3635⟩,⟨Z793,Z1545,Z2692,Z3895⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3986,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1065,(R u98 Z1948 98),Z2989⟩,⟨⟨(R Z484 u2 2),Z4063,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1228,(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨⟨Z663,Z4143,Z663,Z663⟩,Z1427,Z2377,Z3735⟩,⟨Z820,Z1617,(R Z2749 u119 119),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3938,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),(R u98 Z1739 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z318,Z4016,Z318,Z318⟩,(R u82 Z1121 82),Z2070,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z542,Z4091,Z542,Z542⟩,Z1286,(R u108 Z2275 108),Z3524⟩,⟨⟨Z720,Z4164,Z720,Z720⟩,Z1478,(R u98 (R u82 Z2577 82) 98),Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,Z963,(R u40 (R u34 Z1812 34) 40),(R u55 (R u40 Z2869 40) 55)⟩,⟨⟨Z393,Z4033,Z393,Z393⟩,(R u95 Z1166 95),(R Z2111 u97 97),Z3222⟩,⟨⟨Z593,Z4114,Z593,Z593⟩,(R u82 Z1334 82),Z2332,Z3595⟩,⟨Z781,Z1515,(R (R Z2646 u119 119) u123 123),Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3974,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1008 82),(R (R Z1901 u97 97) u103 103),Z2948⟩,⟨⟨(R u65 Z440 65),Z4050,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1212,(R u98 Z2160 98),Z3333⟩,⟨⟨Z633,Z4130,Z633,Z633⟩,Z1398,Z2362,Z3644⟩,⟨Z797,(R u127 (R u95 Z1583 95) 127),Z2700,Z3900⟩⟩,⟨⟨⟨Z281,(R Z3994 u103 103),Z281,Z281⟩,(R u18 Z1077 18),(R u55 (R u40 Z1961 40) 55),Z2994⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,Z1239,(R u108 Z2254 108),Z3456⟩,⟨⟨Z669,Z4148,Z669,Z669⟩,Z1432,Z2381,Z3745⟩,⟨Z830,(R (R Z1630 u31 31) u64 64),Z2753,Z3918⟩⟩⟩,⟨⟨⟨⟨Z88,Z3943,Z88,Z88⟩,(R u82 Z912 82),Z1751,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z329,Z4020,Z329,Z329⟩,(R u55 Z1133 55),Z2086,(R u108 Z3111 108)⟩,⟨⟨Z548,Z4101,Z548,Z548⟩,(R u18 Z1293 18),(R (R Z2300 u47 47) u61 61),Z3547⟩,⟨Z724,Z1490,Z2594,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3961,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z972 18),(R u98 Z1829 98),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨(R Z403 u104 104),(R Z4038 u103 103),(R Z403 u104 104),(R Z403 u104 104)⟩,Z1184,Z2117,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u108 Z606 108),Z4118,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1355,Z2339,Z3614⟩,⟨Z785,Z1533,Z2670,Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3978,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1021,(R u34 Z1910 34),(R Z2963 u125 125)⟩,⟨⟨(R u65 Z447 65),Z4055,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1217,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3384⟩,⟨⟨Z646,Z4134,Z646,Z646⟩,Z1403,Z2367,Z3703⟩,⟨Z812,(R u127 (R u95 Z1592 95) 127),(R u55 Z2712 55),Z3904⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3998,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1087 18),(R u55 Z1974 55),Z3001⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,Z1251,(R u108 Z2258 108),Z3465⟩,⟨⟨Z695,Z4152,Z695,Z695⟩,Z1438,(R u108 Z2474 108),Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),Z1643,Z2782,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3947,(R u1 Z100 1),(R u1 Z100 1)⟩,Z922,Z1792,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z353,Z4025,Z353,Z353⟩,(R u55 Z1145 55),Z2094,Z3177⟩,⟨⟨Z557,(R Z4106 u103 103),Z557,Z557⟩,(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨(R (R Z748 u31 31) u47 47),Z1502,(R u55 Z2607 55),Z3837⟩⟩,⟨⟨⟨Z172,Z3965,Z172,Z172⟩,(R u18 Z983 18),Z1852,Z2912⟩,⟨⟨(R u1 Z414 1),Z4042,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1192,(R u34 Z2137 34),Z3317⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,(R (R Z1366 u31 31) u59 59),Z2344,Z3619⟩,⟨Z789,Z1539,Z2681,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3982,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1053,(R u34 Z1922 34),Z2968⟩,⟨⟨Z455,Z4059,Z455,Z455⟩,Z1224,(R u108 Z2198 108),Z3417⟩,⟨⟨Z654,Z4138,Z654,Z654⟩,Z1413,Z2371,Z3719⟩,⟨Z816,(R u127 (R u95 Z1598 95) 127),Z2736,Z3909⟩⟩,⟨⟨⟨Z302,Z4007,Z302,Z302⟩,(R u18 Z1095 18),(R u40 Z2017 40),Z3010⟩,⟨⟨Z522,Z4076,Z522,Z522⟩,Z1265,(R u108 Z2265 108),Z3491⟩,⟨⟨Z705,Z4156,Z705,Z705⟩,Z1447,Z2525,Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),Z2789,Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3935,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),(R u98 Z1735 98),Z2804⟩,⟨⟨Z314,Z4013,Z314,Z314⟩,(R u82 Z1115 82),(R u40 Z2031 40),Z3017⟩,⟨⟨Z531,Z4083,Z531,Z531⟩,Z1280,(R u108 Z2270 108),Z3505⟩,⟨⟨Z717,Z4161,Z717,Z717⟩,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,Z953,(R u34 Z1802 34),(R u55 Z2863 55)⟩,⟨⟨Z382,Z4030,Z382,Z382⟩,(R u95 Z1160 95),Z2103,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z588 u44 44),(R Z4111 u103 103),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u82 Z1329 82),Z2329,Z3589⟩,⟨Z778,Z1510,(R (R Z2641 u119 119) u123 123),Z3854⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3971,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z999 82),Z1888,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4047,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1202,(R u108 (R u98 Z2154 98) 108),Z3325⟩,⟨⟨Z628,Z4127,Z628,Z628⟩,(R Z1391 u123 123),Z2358,Z3637⟩,⟨Z794,Z1546,Z2696,Z3896⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3987,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,(R u98 Z1949 98),Z2990⟩,⟨⟨Z486,Z4064,Z486,Z486⟩,Z1229,(R u108 Z2250 108),Z3445⟩,⟨⟨Z665,Z4144,Z665,Z665⟩,Z1428,Z2378,Z3737⟩,⟨Z821,(R Z1627 u31 31),(R (R Z2750 u119 119) u125 125),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3939,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z907 82),(R u98 Z1740 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z320,Z4017,Z320,Z320⟩,Z1126,Z2076,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨Z543,Z4093,Z543,Z543⟩,Z1287,Z2276,Z3525⟩,⟨⟨Z721,Z4165,Z721,Z721⟩,(R u95 Z1484 95),(R u98 (R u82 Z2583 82) 98),Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,Z964,(R u34 Z1815 34),Z2898⟩,⟨⟨Z400,Z4034,Z400,Z400⟩,(R u95 Z1169 95),(R Z2112 u97 97),Z3223⟩,⟨⟨Z594,Z4115,Z594,Z594⟩,Z1337,Z2333,Z3596⟩,⟨Z782,Z1516,Z2647,Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3975,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1009 82),(R (R Z1904 u97 97) u103 103),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4051,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1214,(R u98 Z2161 98),Z3337⟩,⟨⟨Z634,Z4131,Z634,Z634⟩,Z1399,Z2363,Z3651⟩,⟨Z805,(R u127 (R u95 Z1586 95) 127),(R u55 Z2703 55),Z3901⟩⟩,⟨⟨⟨Z282,Z3995,Z282,Z282⟩,(R u18 Z1081 18),(R u55 (R u40 Z1964 40) 55),Z2995⟩,⟨⟨Z498,Z4069,Z498,Z498⟩,Z1242,(R u108 Z2255 108),Z3460⟩,⟨⟨Z670,Z4149,Z670,Z670⟩,Z1433,Z2435,Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1631 u31 31) u64 64),Z2773,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3944,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z914 82),Z1769,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z331,(R Z4022 u103 103),Z331,Z331⟩,(R u55 Z1136 55),Z2089,Z3112⟩,⟨⟨Z551,(R Z4103 u103 103),Z551,Z551⟩,(R u18 Z1297 18),(R (R Z2302 u47 47) u61 61),Z3553⟩,⟨Z725,(R Z1498 u125 125),(R u55 Z2595 55),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3962,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z974 18),(R u108 (R u98 Z1839 98) 108),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z404 u104 104),Z4039,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1187,(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u108 Z607 108),Z4119,(R u108 Z607 108),(R u108 Z607 108)⟩,(R Z1362 u31 31),Z2341,Z3615⟩,⟨Z786,Z1535,Z2678,Z3868⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3979,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1023,(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4056,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1218,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3385⟩,⟨⟨Z648,Z4135,Z648,Z648⟩,Z1404,Z2368,Z3706⟩,⟨Z813,(R u127 (R u95 Z1594 95) 127),(R u55 Z2713 55),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3999,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1088 18),(R u55 Z1977 55),Z3003⟩,⟨⟨Z513,Z4073,Z513,Z513⟩,Z1256,(R u108 Z2259 108),Z3467⟩,⟨⟨Z699,Z4153,Z699,Z699⟩,Z1440,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3762⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1658 u128 128),Z2783,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3949 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,Z934,(R (R Z1794 u97 97) u103 103),(R u55 Z2829 55)⟩,⟨⟨Z354,Z4026,Z354,Z354⟩,(R u55 Z1148 55),Z2096,Z3196⟩,⟨⟨Z558,(R Z4107 u103 103),Z558,Z558⟩,(R u82 Z1319 82),(R Z2324 u111 111),Z3574⟩,⟨(R (R Z749 u31 31) u47 47),Z1503,(R u55 Z2613 55),Z3840⟩⟩,⟨⟨⟨Z184,Z3966,Z184,Z184⟩,(R u18 Z985 18),Z1866,Z2922⟩,⟨⟨(R u1 Z417 1),Z4043,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1196,(R u108 (R u98 Z2145 98) 108),Z3318⟩,⟨⟨Z621,Z4123,Z621,Z621⟩,(R (R Z1367 u31 31) u59 59),Z2345,Z3620⟩,⟨Z790,Z1540,Z2682,Z3876⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3983,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,(R u98 Z1936 98),Z2969⟩,⟨⟨Z471,Z4060,Z471,Z471⟩,Z1225,(R u108 Z2200 108),Z3432⟩,⟨⟨Z657,Z4139,Z657,Z657⟩,Z1414,Z2374,Z3722⟩,⟨Z817,(R u127 (R u95 Z1599 95) 127),Z2745,Z3911⟩⟩,⟨⟨⟨Z305,Z4008,Z305,Z305⟩,(R u82 Z1103 82),(R u40 Z2019 40),Z3012⟩,⟨⟨Z524,Z4077,Z524,Z524⟩,Z1268,(R u108 Z2266 108),Z3493⟩,⟨⟨Z706,Z4157,Z706,Z706⟩,Z1464,(R Z2537 u97 97),Z3771⟩,⟨(R u18 Z886 18),(R u34 (R u1 Z1669 1) 34),Z2793,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),(R u98 Z1736 98),Z2805⟩,⟨⟨Z315,Z4014,Z315,Z315⟩,(R u82 Z1119 82),Z2064,Z3071⟩,⟨⟨Z539,Z4085,Z539,Z539⟩,Z1282,(R u108 Z2271 108),Z3510⟩,⟨⟨Z718,Z4162,Z718,Z718⟩,(R u95 Z1474 95),(R u34 (R u18 Z2560 18) 34),Z3795⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3955,(R u65 Z116 65),(R u65 Z116 65)⟩,Z961,(R u34 Z1803 34),(R u55 (R u40 Z2865 40) 55)⟩,⟨⟨Z385,Z4031,Z385,Z385⟩,Z1161,Z2106,Z3220⟩,⟨⟨(R Z589 u44 44),(R Z4112 u103 103),(R Z589 u44 44),(R Z589 u44 44)⟩,(R u82 Z1331 82),Z2330,Z3591⟩,⟨Z779,Z1513,(R (R Z2642 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3972,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),Z1898,Z2946⟩,⟨⟨(R u1 Z426 1),Z4048,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1205,(R u108 (R u98 Z2157 98) 108),Z3327⟩,⟨⟨Z630,Z4128,Z630,Z630⟩,Z1394,Z2359,Z3639⟩,⟨Z795,Z1547,Z2697,Z3897⟩⟩,⟨⟨⟨Z247,Z3988,Z247,Z247⟩,Z1070,(R u98 Z1950 98),Z2991⟩,⟨⟨Z489,Z4065,Z489,Z489⟩,Z1235,(R u108 Z2252 108),Z3451⟩,⟨⟨Z667,Z4145,Z667,Z667⟩,Z1429,Z2379,Z3739⟩,⟨Z822,(R (R Z1628 u31 31) u64 64),(R Z2751 u125 125),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z323,Z4018,Z323,Z323⟩,Z1129,Z2080,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨Z545,Z4095,Z545,Z545⟩,Z1288,(R (R Z2297 u47 47) u61 61),Z3536⟩,⟨⟨Z722,Z4166,Z722,Z722⟩,(R u95 Z1485 95),(R u98 (R u82 Z2586 82) 98),Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,(R u108 (R u98 Z1827 98) 108),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z401 u104 104),Z4035,(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1178 u119 119),(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z599,Z4116,Z599,Z599⟩,Z1341,Z2335,Z3602⟩,⟨Z783,Z1525,Z2652,Z3863⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3976,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1011 82),Z1905,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z443 65),(R Z4053 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,(R u98 Z2163 98),Z3339⟩,⟨⟨Z643,Z4132,Z643,Z643⟩,Z1400,Z2364,Z3670⟩,⟨Z807,(R u127 (R u95 Z1588 95) 127),(R u55 Z2704 55),Z3902⟩⟩,⟨⟨⟨Z287,Z3996,Z287,Z287⟩,(R u18 Z1082 18),(R u55 (R u40 Z1968 40) 55),Z2997⟩,⟨⟨(R Z509 u66 66),Z4070,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1247,(R u108 Z2256 108),Z3462⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1436,(R u40 Z2450 40),Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),(R u95 Z1635 95),Z2776,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3945,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R Z916 u66 66) 82),Z1780,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z332,Z4023,Z332,Z332⟩,(R u55 Z1139 55),Z2091,(R u108 Z3113 108)⟩,⟨⟨Z554,(R Z4104 u103 103),Z554,Z554⟩,(R u18 Z1299 18),Z2307,Z3559⟩,⟨Z735,Z1500,(R u55 Z2601 55),Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3963,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z981 18),(R u108 (R u98 Z1840 98) 108),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z405 u104 104),Z4040,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1190,(R u34 Z2125 34),(R Z3228 u125 125)⟩,⟨⟨(R u108 Z611 108),Z4120,(R u108 Z611 108),(R u108 Z611 108)⟩,(R (R Z1363 u31 31) u59 59),Z2342,Z3616⟩,⟨Z787,Z1536,Z2679,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3980,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1038,(R u40 (R u34 Z1916 34) 40),Z2965⟩,⟨⟨(R u65 Z450 65),Z4057,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1222,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3412⟩,⟨⟨Z651,Z4136,Z651,Z651⟩,Z1407,Z2369,Z3716⟩,⟨Z814,(R u127 (R u95 Z1595 95) 127),(R u55 Z2716 55),Z3907⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4000,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1089 18),(R u40 Z2013 40),Z3004⟩,⟨⟨Z518,Z4074,Z518,Z518⟩,Z1259,(R u108 Z2261 108),Z3488⟩,⟨⟨Z701,Z4154,Z701,Z701⟩,Z1441,Z2488,Z3763⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),Z2787,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,Z940,(R (R Z1795 u97 97) u103 103),Z2859⟩,⟨⟨(R u40 Z363 40),Z4027,(R u40 Z363 40),(R u40 Z363 40)⟩,(R Z1150 u31 31),Z2097,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z559,(R Z4108 u103 103),Z559,Z559⟩,(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨(R (R Z750 u31 31) u47 47),Z1504,Z2623,Z3841⟩⟩,⟨⟨⟨Z185,Z3967,Z185,Z185⟩,Z995,Z1875,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4044,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1197,(R u98 Z2148 98),Z3319⟩,⟨⟨Z622,Z4124,Z622,Z622⟩,(R u95 Z1378 95),Z2354,Z3632⟩,⟨Z791,Z1541,Z2690,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3984,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1059,(R u98 Z1937 98),Z2977⟩,⟨⟨Z472,Z4061,Z472,Z472⟩,Z1226,(R u108 Z2205 108),Z3434⟩,⟨⟨Z659,Z4140,Z659,Z659⟩,Z1423,Z2375,Z3724⟩,⟨Z818,(R u95 Z1600 95),(R (R Z2747 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨Z308,Z4009,Z308,Z308⟩,(R u82 Z1107 82),(R u40 Z2020 40),Z3013⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,Z1271,(R u108 Z2267 108),Z3495⟩,⟨⟨Z711,Z4158,Z711,Z711⟩,(R (R Z1469 u31 31) u61 61),(R Z2538 u97 97),Z3773⟩,⟨(R u18 Z890 18),(R u34 Z1719 34),Z2794,Z3931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
