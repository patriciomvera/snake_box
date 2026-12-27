import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 15704342630) (lf 2751782921) (lf 2751782921)) (lf 13490512009) (lf 1062978719843958954)) (node (node (lf 25840603766799) (lf 15369207836) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688270) (lf 53331750412305) (lf 991335)) (node (node (lf 1253401) (lf 117659421818926) (lf 1253401) (lf 1253401)) (lf 3825655847) (lf 14497276102) (lf 3162383)) (node (node (lf 157232243359758) (lf 1876035) (lf 157232243359758) (lf 157232243359758)) (lf 106115557187765) (lf 139103053717661) (lf 3260741))) (node (node (node (lf 2617319431) (lf 9664225296) (lf 2617319431) (lf 2617319431)) (lf 58827831861259) (lf 120410282221707) (lf 132507057873069)) (node (node (lf 113810124972175) (lf 119857371365406) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849709) (lf 8855446076609906966672) (lf 66527500640313)) (node (node (lf 50029725442067) (lf 117659958689846) (lf 50029725442067) (lf 50029725442067)) (lf 35737953542169) (lf 123709622509769) (lf 3359007)) (node (node (lf 15100780697) (lf 119860592590926) (lf 15100780697) (lf 15100780697)) (lf 1441187618913452080) (lf 15101305049) (lf 3277139))) (node (node (node (lf 92919001391241) (lf 10939990040) (lf 92919001391241) (lf 92919001391241)) (lf 8633913990596238000266) (lf 5436448781) (lf 1085497268139327664)) (node (node (lf 14027202705) (lf 12885426211) (lf 14027202705) (lf 14027202705)) (lf 102816485367955) (lf 133605092909203) (lf 16980484317)) (node (node (lf 120409073885339) (lf 119859250413626) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 121510733373595) (lf 3244331)) (node (node (lf 1368227) (lf 131955757547606) (lf 1368227) (lf 1368227)) (lf 1646787) (lf 1941733) (lf 3473761))) (node (node (node (lf 11476787339) (lf 136349643374616) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 1504246261309063182) (lf 68727597867123)) (node (node (lf 14161436819) (lf 15704342563) (lf 14161436819) (lf 14161436819)) (lf 3825639445) (lf 14832836821) (lf 3162371)) (node (node (lf 51131384569883) (lf 12885729344) (lf 51131384569883) (lf 51131384569883)) (lf 103366643826858) (lf 68725987057749) (lf 3391803)) (node (node (lf 1026919682631073954) (lf 128657893703776) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 98531217821732469624815622) (lf 62129453998121) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 16912449638) (lf 7046897705) (lf 7046897705)) (lf 14564270217) (lf 1941613)) (node (node (lf 43432789794827) (lf 133051376877596) (lf 43432789794827) (lf 43432789794827)) (lf 62125695688745) (lf 62127843385361) (lf 942167)) (node (node (lf 10330573011789929414664) (lf 15369355310) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11437233557518980268054) (lf 53332287348809) (lf 3178773)) (node (node (lf 10671595673) (lf 1597542) (lf 10671595673) (lf 10671595673)) (lf 103916399599773) (lf 9298167940976811344028) (lf 3211591))) (node (node (node (lf 2617434119) (lf 119856431841296) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 129206509461643) (lf 9298240007368016167084)) (node (node (lf 113811198697611) (lf 10604036126) (lf 113811198697611) (lf 113811198697611)) (lf 106114751766673) (lf 50033618231379) (lf 136905641107641)) (node (node (lf 32437673615371) (lf 15369420854) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023577) (lf 119311441666201) (lf 3490079)) (node (node (lf 12953264273) (lf 13825261646) (lf 12953264273) (lf 12953264273)) (lf 1581241) (lf 1859683) (lf 3178841))) (node (node (node (lf 2885787659) (lf 105563317338136) (lf 2885787659) (lf 2885787659)) (lf 3020251149) (lf 14832738507) (lf 64329148424243)) (node (node (lf 1812111379) (lf 13825761358) (lf 1812111379) (lf 1812111379)) (lf 133603213631667) (lf 8929206032956583854226) (lf 1139544861982818492)) (node (node (lf 120407194820747) (lf 12483084346) (lf 120407194820747) (lf 120407194820747)) (lf 33539064487963) (lf 120960977617050) (lf 3408175)) (node (node (lf 434217) (lf 123159932829786) (lf 434217) (lf 434217)) (lf 1745097) (lf 7047274567) (lf 3309923))) (node (node (node (lf 13624500363) (lf 10940022812) (lf 13624500363) (lf 13624500363)) (lf 8707709976289488486540) (lf 114912858300559) (lf 68727597867061)) (node (node (lf 46732801155093) (lf 16241279011) (lf 46732801155093) (lf 46732801155093)) (lf 12416622771) (lf 14832803989) (lf 3260675)) (node (node (lf 10537361557) (lf 131954281152576) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 68725987057693) (lf 3277117)) (node (node (lf 56628003266567) (lf 138553498501216) (lf 56628003266567) (lf 56628003266567)) (lf 927851487757353094) (lf 1925227) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 83572547584016) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 138554169589866) (lf 15637749927) (lf 15637749927)) (lf 58829979639883) (lf 68726792478797)) (node (node (lf 81605370723237347941498886) (lf 95668115193886) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35737416605713) (lf 132505178595533) (lf 712759)) (node (node (lf 119309428007061) (lf 133052584837166) (lf 119309428007061) (lf 119309428007061)) (lf 12349530290) (lf 66526426882073) (lf 3375385)) (node (node (lf 10671562897) (lf 16107724912) (lf 10671562897) (lf 10671562897)) (lf 9298023808194401697964) (lf 1843297) (lf 3342667))) (node (node (node (lf 11208351879) (lf 128652524994576) (lf 11208351879) (lf 11208351879)) (lf 129205167038635) (lf 8634058123378647646346) (lf 62129722499121)) (node (node (lf 113811198828687) (lf 136350046027806) (lf 113811198828687) (lf 113811198828687)) (lf 8855301943827363070096) (lf 102158438002440724053245970) (lf 68726792364093)) (node (node (lf 87421711769747) (lf 133053121708086) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297269) (lf 9150593986187708924056) (lf 3227941)) (node (node (lf 1008911880251736216) (lf 136353267253326) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 614467) (lf 1089996469384528034) (lf 3391835))) (node (node (node (lf 5033287691) (lf 117657945423896) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 15906513101) (lf 134706483716275)) (node (node (lf 3422740499) (lf 14631067738) (lf 3422740499) (lf 3422740499)) (lf 8929043885775664726162) (lf 6241853525) (lf 2072769)) (node (node (lf 6862900449933387776138) (lf 136351925076026) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1414163272302936090) (lf 1810525) (lf 3522863)) (node (node (lf 1417379) (lf 128657491050586) (lf 1417379) (lf 1417379)) (lf 1026937276964864194) (lf 6912794663) (lf 3211625))) (node (node (node (lf 86321394720907) (lf 105563585773596) (lf 86321394720907) (lf 86321394720907)) (lf 1360113478899417102) (lf 936862535504150670) (lf 136905641320661)) (node (node (lf 954862087250813074) (lf 16912449571) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685090997) (lf 5973401671) (lf 3449251)) (node (node (lf 121508719730843) (lf 13825065027) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311931) (lf 139103053766869) (lf 3440961)) (node (node (lf 96218610196615) (lf 16107044965) (lf 96218610196615) (lf 96218610196615)) (lf 4899528713) (lf 1630362445917470794) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 95667175669776) (lf 1597587) (lf 1597587)) (node (lf 58827026571307) (lf 136355683172466) (lf 58827026571307) (lf 58827026571307)) (lf 120410416455883) (lf 110016382146554406048989228)) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446953) (lf 114912858284177) (lf 8121131065)) (node (node (lf 17044376608787) (lf 105565330604086) (lf 17044376608787) (lf 17044376608787)) (lf 1515577) (lf 103972048106303450790821912) (lf 3375389)) (node (node (lf 15100797073) (lf 16644595832) (lf 15100797073) (lf 15100797073)) (lf 1441187618913452080) (lf 193520556802128) (lf 3490127))) (node (node (node (lf 9740205152083120300038) (lf 138548129792016) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129204361715851) (lf 6241755211) (lf 1657386792527724592)) (node (node (lf 26939175854093) (lf 12214255651) (lf 26939175854093) (lf 26939175854093)) (lf 92487031319405306755432466) (lf 133605361361107) (lf 1711436585126035516)) (node (node (lf 102814874558611) (lf 12482797626) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 12765561280206010400794) (lf 3162407)) (node (node (lf 319523) (lf 14362124374) (lf 319523) (lf 319523)) (lf 1663171) (lf 893029) (lf 3318163))) (node (node (node (lf 10403029131) (lf 15369175064) (lf 10403029131) (lf 10403029131)) (lf 12684992683) (lf 8707854109071898132620) (lf 134156727894194)) (node (node (lf 5570453523) (lf 1335397) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 14564368595) (lf 1974497)) (node (node (lf 8043618171440365453450) (lf 113262583201856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 103916399648923) (lf 53332555816989) (lf 3326259)) (node (node (lf 1876137) (lf 138553095848026) (lf 1876137) (lf 1876137)) (lf 56630687948871) (lf 62129454243913) (lf 3391851))) (node (node (node (lf 918828891648401546) (lf 117658213859356) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524477583) (lf 1712209) (lf 9150688575524852891828)) (node (node (lf 17044108140551) (lf 105564793733166) (lf 17044108140551) (lf 17044108140551)) (lf 16443220149) (lf 12617969311018801217558) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 14630469699) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311925) (lf 139103053766813) (lf 3547567)) (node (node (lf 819747502366670982) (lf 16643981413) (lf 819747502366670982) (lf 819747502366670982)) (lf 5973286921) (lf 130307900334251) (lf 3252619))))) (node (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 16107044966) (lf 7046766631) (lf 7046766631)) (lf 14564335817) (lf 129758144315562)) (node (node (lf 43432789811215) (lf 10469818396) (lf 43432789811215) (lf 43432789811215)) (lf 96768768655502) (lf 62127843434513) (lf 991319)) (node (node (lf 48929945346057) (lf 119858445107246) (lf 48929945346057) (lf 48929945346057)) (lf 3825655831) (lf 14430126278) (lf 3244303)) (node (node (lf 157232243326990) (lf 1597541) (lf 157232243326990) (lf 157232243326990)) (lf 106115557187757) (lf 139103053652125) (lf 3293509))) (node (node (node (lf 1543626759) (lf 13087408144) (lf 1543626759) (lf 1543626759)) (lf 90067113590792198824411146) (lf 129206375243915) (lf 139104127639757)) (node (node (lf 113811198713999) (lf 123155906297886) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 8855446076609906933904) (lf 13872496542763149099064)) (node (node (lf 50031738724379) (lf 119858981978166) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023605) (lf 136904298930391) (lf 3408159)) (node (node (lf 12953297041) (lf 123159127523406) (lf 12953297041) (lf 12953297041)) (lf 12953559225) (lf 1843421) (lf 3342675))) (node (node (node (lf 900812294652502150) (lf 95667712540696) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 7315628109) (lf 1990771)) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133603213615283) (lf 133605361344659) (lf 16980484285)) (node (node (lf 102815008776339) (lf 123157785346106) (lf 102815008776339) (lf 102815008776339)) (lf 7084382990303170461848) (lf 120410684874907) (lf 3309867)) (node (node (lf 1400995) (lf 133055269191766) (lf 1400995) (lf 1400995)) (lf 1679555) (lf 2007269) (lf 3490145))) (node (node (node (lf 13624270987) (lf 138548666662936) (lf 13624270987) (lf 13624270987)) (lf 12684992653) (lf 1504246261309030414) (lf 68727329415253)) (node (node (lf 945853788618653843) (lf 15704809578) (lf 945853788618653843) (lf 945853788618653843)) (lf 7852204085) (lf 16443449557) (lf 3187075)) (node (node (lf 51131384569877) (lf 15369502784) (lf 51131384569877) (lf 51131384569877)) (lf 103366643826842) (lf 53332555767837) (lf 3473723)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (lf 118211393167559) (lf 108807751456828358694338600) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 131957099724906) (lf 11879653543) (lf 11879653543)) (lf 1663051) (lf 68727060930667)) (node (node (lf 25840603750407) (lf 136349911810076) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622097) (lf 62128917192721) (lf 942135)) (node (node (lf 10330573028832560988180) (lf 11677777966) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 101717107957927) (lf 66526963769431) (lf 3277077)) (node (node (lf 10671595665) (lf 15704342595) (lf 10671595665) (lf 10671595665)) (lf 139100906021037) (lf 9298167940976811278492) (lf 3162443))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (lf 96218878664843) (lf 129207314768011) (lf 8855504637150434525356)) (node (node (lf 96217938911367) (lf 128653464518686) (lf 96217938911367) (lf 96217938911367)) (lf 132503030833297) (lf 50033483997203) (lf 16711884985)) (node (node (lf 50029859659787) (lf 12214648886) (lf 50029859659787) (lf 50029859659787)) (lf 94300641405253634983526424) (lf 136903762043033) (lf 3522847)) (node (node (lf 15100747921) (lf 128656685744206) (lf 15100747921) (lf 15100747921)) (lf 1581233) (lf 63229100089443) (lf 3211609))) (node (node (node (lf 5033271307) (lf 10201096216) (lf 5033271307) (lf 5033271307)) (lf 7315234859) (lf 15906480331) (lf 7718330451)) (node (node (lf 3422724115) (lf 14362001443) (lf 3422724115) (lf 3422724115)) (lf 133602945163411) (lf 1744981) (lf 2072825)) (node (node (lf 120409073901723) (lf 128655343566906) (lf 120409073901723) (lf 120409073901723)) (lf 33539064422427) (lf 120960977551514) (lf 3440943)) (node (node (lf 434221) (lf 14630559834) (lf 434221) (lf 434221)) (lf 1876169) (lf 7047274535) (lf 3342691))) (node (node (node (lf 7453250302387237781643) (lf 95667980976156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1433647) (lf 114912858267791) (lf 112434528969722038816768052)) (node (node (lf 10182981059645284720658) (lf 16241680498) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12685058227) (lf 16443416725) (lf 3293443)) (node (node (lf 12684861595) (lf 133053792796736) (lf 12684861595) (lf 12684861595)) (lf 35738222026805) (lf 123709890978005) (lf 3350935)) (node (node (lf 88858040197222780681601030) (lf 835685) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 963880284776317062) (lf 59930565173291) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 85771570872336) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 133057014022256) (lf 12416589993) (lf 12416589993)) (lf 99739700883462732043010058) (lf 68726792478765)) (node (node (lf 87420906365067) (lf 100066161770526) (lf 87420906365067) (lf 87420906365067)) (lf 62126769446957) (lf 114912858316945) (lf 2039929)) (node (node (lf 14564139161) (lf 136351119769646) (lf 14564139161) (lf 14564139161)) (lf 101167352135846) (lf 53332287332377) (lf 3424537)) (node (node (lf 12953313433) (lf 16241279043) (lf 12953313433) (lf 12953313433)) (lf 9298023808193998979228) (lf 53332555800657) (lf 3359055))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (lf 129204227498123) (lf 8634058124478159274122) (lf 62129454063665)) (node (node (lf 6420178585566483398790) (lf 138549069316126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1466419) (lf 120410953392339) (lf 1711436585663037532)) (node (node (lf 87421711769739) (lf 136351656640566) (lf 87421711769739) (lf 87421711769739)) (lf 106115288719529) (lf 1794139) (lf 3260709)) (node (node (lf 1008911880251736208) (lf 138552290541646) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 680003) (lf 1876069) (lf 3473755))) (node (node (node (lf 2885902347) (lf 119856968712216) (lf 2885902347) (lf 2885902347)) (lf 7315365933) (lf 15906611405) (lf 134706483585203)) (node (node (lf 5570224147) (lf 15033172003) (lf 5570224147) (lf 5570224147)) (lf 8929061900174174208146) (lf 7852466261) (lf 2040049)) (node (node (lf 8043492070650799079562) (lf 138550948364346) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 11584825526706189451290) (lf 53332555817045) (lf 3162419)) (node (node (lf 1482915) (lf 131956025983066) (lf 1482915) (lf 1482915)) (lf 1630279) (lf 13208337187768711561254) (lf 3309929))) (node (node (node (lf 112709673787531) (lf 10469531676) (lf 112709673787531) (lf 112709673787531)) (lf 1360113478899384334) (lf 114363102478478) (lf 136905641320629)) (node (node (lf 954862087519248530) (lf 16912769148) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 5973401623) (lf 3482023)) (node (node (lf 12684861589) (lf 13826023502) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 121510733455517) (lf 3473729)) (node (node (lf 100616656707719) (lf 16108003440) (lf 100616656707719) (lf 100616656707719)) (lf 5973352521) (lf 1630362445917470762) (lf 3178869)))) (node (node (node (node (lf 873787397950750854) (lf 100065222246416) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 58827831877675) (lf 138554706460786) (lf 58827831877675) (lf 58827831877675)) (lf 129206509478091) (lf 110016824868412175078228012)) (node (node (lf 96216999387271) (lf 13087522846) (lf 96216999387271) (lf 96216999387271)) (lf 62125695639569) (lf 123709085573265) (lf 8121032793)) (node (node (lf 32437673631771) (lf 12214362166) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558569) (lf 123709622509781) (lf 3391773)) (node (node (lf 15101075615) (lf 16912449603) (lf 15101075615) (lf 15101075615)) (lf 175926223011896) (lf 193520556769360) (lf 3539279))) (node (node (node (lf 9740205152083657170950) (lf 85772107743256) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129205167022219) (lf 7315497035) (lf 1657386792259289136)) (node (node (lf 10035389090457605750796) (lf 12215148598) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 102816619602099) (lf 133604958691475) (lf 16980549869)) (node (node (lf 120407060603027) (lf 13087752250) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 1558296054712647706) (lf 3211559)) (node (node (lf 352291) (lf 15369683030) (lf 352291) (lf 352291)) (lf 1728707) (lf 958565) (lf 3375457))) (node (node (node (lf 11476770955) (lf 10201382936) (lf 11476770955) (lf 11476770955)) (lf 11611234445) (lf 1695823) (lf 134156727763122)) (node (node (lf 12013707411) (lf 1876131) (lf 12013707411) (lf 12013707411)) (lf 3557187605) (lf 14832804051) (lf 1974465)) (node (node (lf 8043618172539877081226) (lf 117660629778496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 103916399583387) (lf 68725718605909) (lf 3359031)) (node (node (lf 1482925) (lf 15033213024) (lf 1482925) (lf 1482925)) (lf 47834057990151) (lf 62129454243881) (lf 3457387))) (node (node (node (lf 1171471) (lf 119857237147676) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 53331750412365) (lf 9298262528114529304756)) (node (node (lf 30238650343447) (lf 11677491246) (lf 30238650343447) (lf 30238650343447)) (lf 9002857885867424759956) (lf 119311441748167) (lf 3211529)) (node (node (lf 1302559) (lf 14631329882) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 123709890928797) (lf 3178821)) (node (node (lf 1384489) (lf 16644874360) (lf 1384489) (lf 1384489)) (lf 14027399367) (lf 129207851638955) (lf 3424633))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 16241279078) (lf 3825606697) (lf 3825606697)) (lf 15638077641) (lf 1062978719843958954)) (node (node (lf 43433863553039) (lf 128653330300956) (lf 43433863553039) (lf 43433863553039)) (lf 96218677297294) (lf 62128917192781) (lf 991287)) (node (node (lf 48932092846103) (lf 123156980039726) (lf 48932092846103) (lf 48932092846103)) (lf 3691405335) (lf 1777753) (lf 3490065)) (node (node (lf 10671579279) (lf 1876163) (lf 10671579279) (lf 10671579279)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3342661))) (node (node (node (lf 2617368583) (lf 113259361976336) (lf 2617368583) (lf 2617368583)) (lf 90068884478223274941366282) (lf 129207314800843) (lf 130307900154029)) (node (node (lf 96217938911371) (lf 10604027934) (lf 96217938911371) (lf 96217938911371)) (lf 132503030849705) (lf 8855446076609772716176) (lf 16712114393)) (node (node (lf 32437673615379) (lf 123157516910646) (lf 32437673615379) (lf 32437673615379)) (lf 35737953443865) (lf 123709622509721) (lf 3440927)) (node (node (lf 15100780689) (lf 13825253454) (lf 15100780689) (lf 15100780689)) (lf 12953559225) (lf 1843417) (lf 3359063))) (node (node (node (lf 1138699) (lf 100065759117336) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 7315496973) (lf 7852679251)) (node (node (lf 1204243) (lf 1335363) (lf 1204243) (lf 1204243)) (lf 133602810945683) (lf 8043744303020015894674) (lf 16980353213)) (node (node (lf 120407194820755) (lf 12483076154) (lf 120407194820755) (lf 120407194820755)) (lf 9150449853405299277976) (lf 120960977617098) (lf 3326251)) (node (node (lf 1466531) (lf 136353804124246) (lf 1466531) (lf 1466531)) (lf 1745091) (lf 7047274595) (lf 3514795))) (node (node (node (lf 11476885643) (lf 86871887822876) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 1504245711217672206) (lf 68727329415221)) (node (node (lf 15944596496403) (lf 16107044899) (lf 15944596496403) (lf 15944596496403)) (lf 7852236853) (lf 14564368533) (lf 3195139)) (node (node (lf 10478164998020038606868) (lf 12885737536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 103366643761306) (lf 68725987057741) (lf 3506491)) (node (node (lf 56628003282983) (lf 133055940280416) (lf 56628003282983) (lf 56628003282983)) (lf 118210990497927) (lf 1080992018976014504) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 133056611369066) (lf 12416524455) (lf 12416524455)) (lf 50033081294923) (lf 62129722712141)) (node (node (lf 43432789794823) (lf 138548935098396) (lf 43432789794823) (lf 43432789794823)) (lf 62126769446959) (lf 101553310987325458780586000) (lf 843863)) (node (node (lf 10330573028832560971784) (lf 128654538260526) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 101167352135846) (lf 53332287348761) (lf 3162391)) (node (node (lf 12953313437) (lf 15705071722) (lf 12953313437) (lf 12953313437)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3244363))) (node (node (node (lf 11208302727) (lf 9664503824) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 8043708269824413548682) (lf 9298240007367613317292)) (node (node (lf 113810124955783) (lf 131951999451166) (lf 113810124955783) (lf 113810124955783)) (lf 106114751733905) (lf 63228026216531) (lf 1121530463204868280)) (node (node (lf 50031738740763) (lf 128655075131446) (lf 50031738740763) (lf 50031738740763)) (lf 106115288719541) (lf 136903762026649) (lf 3178789)) (node (node (lf 15101075609) (lf 131955220676686) (lf 15101075609) (lf 15101075609)) (lf 1597507) (lf 106994141370980030466244642) (lf 3277145))) (node (node (node (lf 1812062219) (lf 13087473688) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 13758980237) (lf 7718199347)) (node (node (lf 5570207763) (lf 14362632278) (lf 5570207763) (lf 5570207763)) (lf 133603213598867) (lf 5973385299) (lf 2072817)) (node (node (lf 120409073868947) (lf 131953878499386) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272303001642) (lf 990912328639266970) (lf 3457327)) (node (node (lf 10773348927599370633250) (lf 15369715802) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1745101) (lf 6913024071) (lf 3359079))) (node (node (node (lf 15944059559947) (lf 100066027552796) (lf 15944059559947) (lf 15944059559947)) (lf 26941189349391) (lf 113813078204559) (lf 112434676543674628493180980)) (node (node (lf 86321931657363) (lf 16643981347) (lf 86321931657363) (lf 86321931657363)) (lf 12148170901) (lf 1761367) (lf 3326211)) (node (node (lf 14832345243) (lf 136352327729216) (lf 14832345243) (lf 14832345243)) (lf 35738222026797) (lf 123709890977997) (lf 3375425)) (node (node (lf 88859811120682653817520134) (lf 1876070) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1646665) (lf 59930564976683) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 86871082516496) (lf 1597579) (lf 1597579)) (node (lf 11879653513) (lf 136355548954736) (lf 11879653513) (lf 11879653513)) (lf 99740291179273090748661770) (lf 68727060930637)) (node (node (lf 96216999387275) (lf 102265185058846) (lf 96216999387275) (lf 96216999387275)) (lf 62125695672337) (lf 123709085573321) (lf 8121131113)) (node (node (lf 972878684850651272) (lf 138550143057966) (lf 972878684850651272) (lf 972878684850651272)) (lf 12349530278) (lf 53332287234073) (lf 3522841)) (node (node (lf 15100797081) (lf 16241942642) (lf 15100797081) (lf 15100797081)) (lf 1581121) (lf 1585320401323098192) (lf 3408207))) (node (node (node (lf 13356032135) (lf 133050571571216) (lf 13356032135) (lf 13356032135)) (lf 102816082649227) (lf 1679437) (lf 1657386792527921232)) (node (node (lf 7600770206283894702214) (lf 11677319203) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 63225878470707) (lf 133605092925651) (lf 1711436585663037500)) (node (node (lf 102815008792731) (lf 138550679928886) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719513) (lf 51133398212635) (lf 3309861)) (node (node (lf 1008911880251703440) (lf 119861129461846) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 811075) (lf 827491) (lf 3490139))) (node (node (node (lf 5033517067) (lf 123155503644696) (lf 5033517067) (lf 5033517067)) (lf 7315234829) (lf 14832738445) (lf 133605898215603)) (node (node (lf 3422773267) (lf 15033720928) (lf 3422773267) (lf 3422773267)) (lf 1482805) (lf 5973385237) (lf 2040033)) (node (node (lf 8043618172539944263826) (lf 12885450816) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1414162721943142426) (lf 53332555817037) (lf 3277107)) (node (node (lf 1417385) (lf 133055537627226) (lf 1417385) (lf 1417385)) (lf 47834058006599) (lf 1908841) (lf 3342697))) (node (node (node (lf 112710479093899) (lf 13087506460) (lf 112710479093899) (lf 112710479093899)) (lf 1360112928808026126) (lf 114363102445710) (lf 139104664576213)) (node (node (lf 954862087519273109) (lf 100067235512366) (lf 954862087519273109) (lf 954862087519273109)) (lf 16443187381) (lf 5839151127) (lf 3514795)) (node (node (lf 14832345237) (lf 14362001475) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 139103053766861) (lf 3506497)) (node (node (lf 100617059360903) (lf 16241279077) (lf 100617059360903) (lf 100617059360903)) (lf 7047094345) (lf 1630362445917274154) (lf 3309941)))) (node (node (node (node (lf 1105927) (lf 102264245534736) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 138555109113976) (lf 58827831894059) (lf 58827831894059)) (lf 113813212455051) (lf 139104396091627)) (node (node (lf 113809185431687) (lf 113260301500446) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446929) (lf 132505178595473) (lf 8121032761)) (node (node (lf 50029859676187) (lf 13087719478) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558553) (lf 136903762043093) (lf 3490077)) (node (node (lf 10537345169) (lf 16913031292) (lf 10537345169) (lf 10537345169)) (lf 175926223011888) (lf 1585320401323098192) (lf 3342673))) (node (node (node (lf 84122371432583) (lf 86871619387416) (lf 84122371432583) (lf 84122371432583)) (lf 6862972516324592599178) (lf 6241787981) (lf 16175177905)) (node (node (lf 10035389090457605750792) (lf 12482723875) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 100617462112403) (lf 133605361377491) (lf 16980549853)) (node (node (lf 102814874558603) (lf 113262180548666) (lf 102814874558603) (lf 102814874558603)) (lf 136901614297241) (lf 1558296054712582170) (lf 3309863)) (node (node (lf 417827) (lf 14362132566) (lf 417827) (lf 417827)) (lf 1859779) (lf 1876195) (lf 3408225))) (node (node (node (lf 13624254603) (lf 131951596797976) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 44535523139599) (lf 133605831098546)) (node (node (lf 12013756563) (lf 835619) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 16443416787) (lf 1843393)) (node (node (lf 1286173) (lf 119859653066816) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 68725718605901) (lf 3211577)) (node (node (lf 1876141) (lf 15369764960) (lf 1876141) (lf 1876141)) (lf 56630151012359) (lf 66528037642313) (lf 3506539))) (node (node (node (lf 43431850270731) (lf 123155772080156) (lf 43431850270731) (lf 43431850270731)) (lf 792729753094504590) (lf 53331750412361) (lf 9298276040562678857908)) (node (node (lf 47830836387863) (lf 13087653934) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 118761685926086) (lf 3293449)) (node (node (lf 17044242358287) (lf 15033172035) (lf 17044242358287) (lf 17044242358287)) (lf 68723839311901) (lf 123709890863261) (lf 3195205)) (node (node (lf 3288670247) (lf 16912449637) (lf 3288670247) (lf 3288670247)) (lf 14564270279) (lf 129758144512202) (lf 3449251))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3416479) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 3825541129) (lf 16643981414) (lf 3825541129) (lf 3825541129)) (lf 15638143177) (lf 129207784521898)) (node (node (lf 25840603750411) (lf 131951865233436) (lf 25840603750411) (lf 25840603750411)) (lf 1450033) (lf 62128917192777) (lf 942183)) (node (node (lf 48932092846101) (lf 11677769774) (lf 48932092846101) (lf 48932092846101)) (lf 3691307031) (lf 53332287348821) (lf 3522833)) (node (node (lf 10671571086) (lf 835651) (lf 10671571086) (lf 10671571086)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3162439))) (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (lf 90068884532266470469812234) (lf 120410416439435) (lf 132507057627309)) (node (node (lf 113810124955787) (lf 15369224222) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849681) (lf 1728595) (lf 16712114361)) (node (node (lf 50029859659795) (lf 12214640694) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023593) (lf 136903762043081) (lf 3473695)) (node (node (lf 15101075613) (lf 15369617486) (lf 15101075613) (lf 15101075613)) (lf 1581245) (lf 1843409) (lf 3424599))) (node (node (node (lf 1006739467) (lf 102264782405656) (lf 1006739467) (lf 1006739467)) (lf 4094009387) (lf 14027432139) (lf 7852679219)) (node (node (lf 1543675923) (lf 1597603) (lf 1543675923) (lf 1543675923)) (lf 102816619585683) (lf 8929188018558074372242) (lf 139104664395965)) (node (node (lf 102815008776331) (lf 15369453626) (lf 102815008776331) (lf 102815008776331)) (lf 1531963) (lf 990912328639266970) (lf 3359023)) (node (node (lf 1859747) (lf 138552827412566) (lf 1859747) (lf 1859747)) (lf 1679561) (lf 57731273482279) (lf 3539297))) (node (node (node (lf 13624369291) (lf 10469269532) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 114912858300615) (lf 68727597867093)) (node (node (lf 46730922074131) (lf 16107462768) (lf 46730922074131) (lf 46730922074131)) (lf 7852171285) (lf 16443482325) (lf 3227907)) (node (node (lf 10478164998020038606860) (lf 128655746220096) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 102816283967642) (lf 53332555702301) (lf 3522875)) (node (node (lf 56628540203047) (lf 136354475212896) (lf 56628540203047) (lf 56628540203047)) (lf 118211393151111) (lf 1117020815994978472) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 11342766217) (lf 136355146301546) (lf 11342766217) (lf 11342766217)) (lf 58829979623499) (lf 62129722712109)) (node (node (lf 43433863667727) (lf 10940039198) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688721) (lf 123709085573325) (lf 843831)) (node (node (lf 14563877013) (lf 131953073193006) (lf 14563877013) (lf 14563877013)) (lf 101167352135846) (lf 48934106505241) (lf 3277079)) (node (node (lf 15100797085) (lf 16107044931) (lf 15100797085) (lf 15100797085)) (lf 139100905906333) (lf 9298167940976408625308) (lf 3293515))) (node (node (node (lf 13355786375) (lf 9664512016) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 8634004080183119200394) (lf 1974385)) (node (node (lf 113811198697607) (lf 133051511095326) (lf 113811198697607) (lf 113811198697607)) (lf 132503030800529) (lf 50033618214931) (lf 2072701)) (node (node (lf 85232590957988797898440714) (lf 131953610063926) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 101717107974297) (lf 136903761928345) (lf 3195173)) (node (node (lf 15101075601) (lf 133054732320846) (lf 15101075601) (lf 15101075601)) (lf 581699) (lf 1053967672365564066) (lf 3359067))) (node (node (node (lf 2885804043) (lf 113259898847256) (lf 2885804043) (lf 2885804043)) (lf 3288702989) (lf 14832771277) (lf 134706483716307)) (node (node (lf 1812127763) (lf 14630469667) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 7852433491) (lf 2072801)) (node (node (lf 120409073868939) (lf 133053390143546) (lf 120409073868939) (lf 120409073868939)) (lf 1414163272303001626) (lf 120410617757850) (lf 3506479)) (node (node (lf 1384611) (lf 14630568026) (lf 1384611) (lf 1384611)) (lf 1876173) (lf 6913024039) (lf 3178857))) (node (node (node (lf 9887797121271134789642) (lf 102265050841116) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1360113478899417126) (lf 114363102478534) (lf 139104933028083)) (node (node (lf 117108525703317) (lf 16644333688) (lf 117108525703317) (lf 117108525703317)) (lf 16443154611) (lf 5973401683) (lf 3350935)) (node (node (lf 103914386186381) (lf 138551351017536) (lf 103914386186381) (lf 103914386186381)) (lf 35738222026781) (lf 123709890977949) (lf 3408193)) (node (node (lf 100617059377319) (lf 15705350250) (lf 100617059377319) (lf 100617059377319)) (lf 5973286983) (lf 58830516477995) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 10939924496) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 138554572243056) (lf 1400875) (lf 1400875)) (lf 99740291233316286277107722) (lf 68727060930605)) (node (node (lf 113809185431691) (lf 105563719991326) (lf 113809185431691) (lf 113809185431691)) (lf 35737416572945) (lf 132505178595529) (lf 8121131097)) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (lf 12282380454) (lf 66526963769369) (lf 3277083)) (node (node (lf 12953313425) (lf 16643981379) (lf 12953313425) (lf 12953313425)) (lf 35738222010417) (lf 193520556802136) (lf 3457359))) (node (node (node (lf 891803995215036551) (lf 136349106503696) (lf 891803995215036551) (lf 891803995215036551)) (lf 129205167055019) (lf 5436448843) (lf 1657386792527921200)) (node (node (lf 1187857) (lf 11678277678) (lf 1187857) (lf 1187857)) (lf 92487031301390908245950482) (lf 118211795902611) (lf 1711436585662906428)) (node (node (lf 120407194837147) (lf 105565599039546) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 1558296054712647754) (lf 3326245)) (node (node (lf 1008911880117485712) (lf 123159664394326) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 1630403) (lf 860261) (lf 3539291))) (node (node (node (lf 9597722763) (lf 10201374744) (lf 9597722763) (lf 9597722763)) (lf 11879686315) (lf 15906480269) (lf 134156727894226)) (node (node (lf 5570256915) (lf 1876003) (lf 5570256915) (lf 5570256915)) (lf 3825639475) (lf 7852433429) (lf 2040001)) (node (node (lf 8043618172539944263818) (lf 13087801408) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 103916399648939) (lf 68725987057755) (lf 3309875)) (node (node (lf 1482921) (lf 136354072559706) (lf 1482921) (lf 1482921)) (lf 56630151028807) (lf 66528037642343) (lf 3359083))) (node (node (node (lf 774704907479523466) (lf 113260167282716) (lf 774704907479523466) (lf 774704907479523466)) (lf 97318524510375) (lf 113813011087502) (lf 139104664576181)) (node (node (lf 17044108140563) (lf 102266258800686) (lf 17044108140563) (lf 17044108140563)) (lf 12685058197) (lf 5839052823) (lf 3547567)) (node (node (lf 14832607389) (lf 14362894422) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 121510733389981) (lf 3522881)) (node (node (lf 783718705347707014) (lf 16242221170) (lf 783718705347707014) (lf 783718705347707014)) (lf 7047159881) (lf 1630361895557480490) (lf 3342709)))) (node (node (node (node (lf 1543577607) (lf 105562780467216) (lf 1543577607) (lf 1543577607)) (lf 58827026554891) (lf 129207314784459) (lf 132507057873101)) (node (node (lf 96217938927759) (lf 117658348077086) (lf 96217938927759) (lf 96217938927759)) (lf 97318524526737) (lf 8855446076609906966728) (lf 8120901689)) (node (node (lf 32437539397651) (lf 113261912113206) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023607) (lf 119311441764505) (lf 3522845)) (node (node (lf 12953297049) (lf 117661569302606) (lf 12953297049) (lf 12953297049)) (lf 175926222979120) (lf 15101305049) (lf 3162451))) (node (node (node (lf 110511187370119) (lf 10200834072) (lf 110511187370119) (lf 110511187370119)) (lf 8633859947400709554314) (lf 7315529805) (lf 132507057660081)) (node (node (lf 114910844559497) (lf 12483584058) (lf 114910844559497) (lf 114910844559497)) (lf 133602945179827) (lf 120410953375891) (lf 16980549821)) (node (node (lf 120407060603019) (lf 117660227125306) (lf 120407060603019) (lf 120407060603019)) (lf 136901614280857) (lf 1558295504352788506) (lf 3162411)) (node (node (lf 811043) (lf 128657222615126) (lf 811043) (lf 811043)) (lf 11953940565911115726914) (lf 1908965) (lf 3440993))) (node (node (node (lf 10403045515) (lf 133051108442136) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 1504246261309063238) (lf 2007157)) (node (node (lf 14161240211) (lf 1335398) (lf 14161240211) (lf 14161240211)) (lf 4094107701) (lf 14295916693) (lf 1135043461647171776)) (node (node (lf 51129237069837) (lf 123158187999296) (lf 51129237069837) (lf 51129237069837)) (lf 846779546229620890) (lf 68725718605853) (lf 3359035)) (node (node (lf 1876149) (lf 15033221216) (lf 1876149) (lf 1876149)) (lf 98530627489893313900199942) (lf 66528037642281) (lf 3539307))) (node (node (node (lf 43431850270727) (lf 10469810204) (lf 43431850270727) (lf 43431850270727)) (lf 96768768688294) (lf 62128917192783) (lf 991347)) (node (node (lf 84023517546404981246148614) (lf 113261375242286) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825655859) (lf 14497276114) (lf 3326221)) (node (node (lf 157232243359766) (lf 15033983072) (lf 157232243359766) (lf 157232243359766)) (lf 95509714816837451367415836) (lf 139103322218653) (lf 3227973)) (node (node (lf 3825541159) (lf 16913309820) (lf 3825541159) (lf 3825541159)) (lf 15638012103) (lf 129758144512170) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e250fc4bd09f9 0x207a510c28f053a 0x28865108819051a 0x13fa511c47f08bd) (w 0x280a512c3110ca6 0x28a650a8a278d02 0x106c515c40307a1 0x11ca516c47708ea)) (q (w 0x2712517c47707f6 0xf8c2804a318d1a 0x28d620d83d11467 0x24ca51bca210c75) (w 0x28ee5038a398d1e 0x1f3251ec08104e1 0x203c39047cd901e 0x216a520c76d147f))) (q (q (w 0x203c3b64a438a2e 0x291e520839c948b 0x28544f1851710b9 0x292e096817e9493) (w 0x29364eb88b112a2 0x279a527c68110b5 0x2ca528c9df0d02 0x124c2394a5380c2)) (q (w 0x1dda52bc0a314ab 0x296e1cf8a598dee 0x290e5038a4313bd 0x1ca41cf86f50ee9) (w 0x17f432784fe94bb 0x170c1f183d10836 0x297e28286750d76 0x5fc526811706c5)))) (q (q (q (w 0xe7c3b686f90e42 0x218441b831d053a 0x1fea390c9331162 0x297c2804a618ffa) (w 0xa741cf4a5f8a0a 0x2996096894294c7 0x13f4533c4030a61 0x1b2c2fe846f0c9e)) (q (w 0x29a633a86bb0d9e 0xf42535c64f0a05 0x106c51a85298a52 0x170c281864f0bfa) (w 0x1d1a51ac6750d76 0x175c4854a6d901e 0x1d1c3fd82710d46 0x1db43b886f90de2))) (q (q (w 0x1bc65278329073e 0x22c443080fb0e41 0x28a451086f11266 0x2740568031062e) (w 0x170c516807b015e 0x4b44a446f18cbe 0x1bc42804721939e 0x1b2c26086530036)) (q (w 0x297c35f86d10d9a 0x29a42148675084a 0x1aec2ff8217146a 0x28fc3dd46f18a06) (w 0x28b63408a388ff7 0x22c251ac6811429 0x1a144954a398d02 0x1bc2516ca2d140e))))) (q (q (q (q (w 0x1fec2cd46f194d6 0x1d7e407875e94bf 0x122c4174a698f76 0x122c40a4a6b9406) (w 0x1ee439a4a6f915a 0xefc538c1cd0f06 0x29d63658a2c94e7 0x7da53bc20d0621)) (q (w 0xc4410681e1045a 0x297c0bf4a79862e 0xf9c53c8a7494f7 0xf4420d86bb0c06) (w 0x277a53cc5c307c6 0x194453c4a7d8d02 0xf8c1e8841b0bfa 0x19d435d85c30de2))) (q (q (w 0x71c2ff46518cee 0x1a044de46f18386 0x1bc432886cb138a 0x29143a346518d76) (w 0x1d1e21285448de3 0x19441dc83bd0bf9 0xc6418846518d76 0x29fe3408a0094f3)) (q (w 0x19443658a81941e 0x2a0e25e85448ca3 0x11d4542c4471455 0x2a2640787e6950f) (w 0x2a2e249849907a1 0x28ea546c2cb0621 0x1bdc3954a3b8d06 0x1f863fc87e08e57)))) (q (q (q (w 0x2a3e0e6861b0e62 0xefc30d87e10efd 0x1c163e287048c37 0x8dc14247e18fde) (w 0x2a4e0f3826e9523 0x1944365868d140d 0x2a5e1648310952b 0x17f254cc1f50629)) (q (w 0x1f9a54dc5450c9e 0x1a0c54a4a9d94da 0xa341cf46518ca2 0x274c2ac8886952b) (w 0x1d343f68726953f 0x252434089509543 0x2a963418a149547 0x2522553c1e3062d))) (q (q (w 0x122c2cd4aa98d1a 0x2ab634089649557 0x2ac63658aaf92da 0x26f2328c6d10ca2) (w 0x281a559c6810d06 0x602518cab31462 0x1a144904ab5825a 0x11da51dca3b138a)) (q (w 0x175c51b4a87950e 0x2ade10e8270946f 0xe7c2cd86a10c75 0x1a863b687bb0fce) (w 0x2ae60e282cd0035 0x1d4a55dc681139d 0x73415b872d0ffe 0x13fc27186568ea7)))))) (q (q (q (q (q (w 0xdc41cc4abd896a 0x2b0617a867c957f 0x2b0e33483730d69 0x2b161fd84030a01) (w 0x180a563c03503ed 0x1884564c28100c6 0x602565c22d0542 0xba41674acd9542)) (q (w 0x2b463af876c959f 0x21ec43b84251109 0x1bcc3a6827295a7 0x2b5e0c1872715ab) (w 0x60a56cc66f0cb5 0x1ef256dc39d1482 0x166456ec805100e 0x25dc466801a95bf))) (q (q (w 0x23d4058891e95c3 0x22ec052801a95c7 0x1f0a572c8f5123a 0x2ba63ba8ae78f8a) (w 0x2bb61ce8aeb8b32 0x1e623cbc7ed0f2d 0x2bbe3a787998f8a 0x1662578c27308c6)) (q (w 0x201c3b74af38ff6 0x2bde1ce8af5900a 0x1f0c37a87750739 0x4ec09f801a95f3) (w 0x2bf640787ae95f7 0x1bd43b24aff8f76 0x2c0e40387609603 0x2c043da4b058e46)))) (q (q (q (w 0x22fc57d89409603 0x234400d4afb9276 0x4e409e88d192f6 0x200a4bdcafb0282) (w 0x267400d4afb95fa 0x230c00d4b0791e6 0x25fc00d48c392ae 0x22fc00d48d591aa)) (q (w 0x1f9439948bf9276 0x1c2e07581cd0e16 0x2c262ba84190a95 0x1d32294c51f0a51) (w 0x2b543b9474d8de6 0x55c008815495ab 0x55e24783d082ab 0x2c2e00a801902a1))) (q (q (w 0x6a46dc8db0035 0x1512586c1450292 0x1d6a587c3b90776 0xacc1a7475b901e) (w 0x1e9e3fe87a69623 0x1fc23d2c80f0f49 0x1ddc589c63b0dee 0x26c4342891e8eef)) (q (w 0x247445d801a962b 0x2c5e37b87509177 0x24d258cc22b0501 0x15d41e84b1b8d22) (w 0x24842858932963b 0x1e943dd4b1f924a 0x2c8640388048f4b 0x279a37ac6f50e51))))) (q (q (q (q (w 0x1ca6492895f063e 0x782591c33d0621 0xefa466c9bb119a 0x23cc0f04b258ef6) (w 0x1a1445848f393fe 0x1bbc39b4b279126 0xb8453846ef839a 0x17c1424737877e)) (q (w 0xd8406e830b0036 0x1962185c22906ca 0x2ca62de8a718b86 0x2cae1b1806506c1) (w 0x1eea596c06106cd 0x2cc61398b2f94da 0x13fa599c14b030d 0x29c4614b35897e))) (q (q (w 0x7040e28316966f 0x2cee11b827e9673 0x51c59ec0a5030d 0x2cde59b8958967f) (w 0x2d061db83bb0a05 0x2d0e37c879308c5 0x1eea5a2c2370c05 0x2d1e2cc8b439686)) (q (w 0x25b25a4c0b1030d 0x279a5a5c9190d0a 0x24925a6c9250d0a 0x2b742ce4b4f8d22) (w 0x2d4e337865896a3 0x1e4a5aacad50739 0x2d663dd8b57901e 0x11d25adc8070f61)))) (q (q (q (w 0x1e5c3934b5d87c6 0x60c5b0c46316bf 0x11bc03180b296c7 0xedc1f54b6588ea) (w 0x2da6213854496cf 0x2dae1b8836f1119 0x2db64a4836f1105 0x2dbe444836f129d)) (q (w 0x6a5b8ca5d0305 0x6a5b9c8b711fa 0x2dd65a08b399672 0x23264b988c90035) (w 0x195a5bbc2ed01e5 0xa025bcc5bd0b86 0x2df60548b7b846a 0x106c11686250c01))) (q (q (w 0x124431386408c03 0x7de0e081f68c4f 0x2dfe34686871385 0x2524454811b1105) (w 0xe0415d83609703 0x2e1616383109707 0x11dc20184470949 0x1bcc3f54b8788ea)) (q (w 0x27225c5c63b1713 0x2e3643e89e90abe 0x2e3e12c82650c05 0x2e462e084510c59) (w 0x2e4e1e483cd0949 0xd425cac80f0fad 0xe7a5cbc377043a 0x2b541cf4b998516))))))) (q (q (q (q (q (q (w 0x18dc54487d69737 0xf9c01b47d78be6 0x2e7e57a839a973b 0x2e8617482f106c5) (w 0xd3a5d1c76d0735 0x1b825d2c39b15a2 0x1c3968ba78ffe 0x86410f8ba9839a)) (q (w 0x2eb610e82749757 0x2ebe13886f10739 0x1a5d8c2b30619 0x2d9a370c6e30dc2) (w 0x2c843f446e387f6 0x1d8c3a6826e9767 0x11dc3718472976b 0x2ede12b82408dc7))) (q (q (w 0x1d863b088070e91 0x21825dcc4db0b1d 0xd425ddc31d063e 0x8744894ad195a2) (w 0x125c1e84bbd92a2 0x1bde37b8766977f 0x16c60e385bd0b61 0x181a3b3c75f1005)) (q (w 0x17fa5e0c06500ce 0x1ad25e1c2170c12 0x109423b4bc58c12 0x1840318606978f) (w 0x2f2e30e85fe9793 0x1dca544ca890f25 0x8dc14046f38de6 0x82c10a8b9c979b)))) (q (q (q (w 0x1bce37987ea842b 0x1ec1384b9d873e 0x15c62b88b1c979f 0x5342a44b1d8a8a) (w 0x2f4e3f687da97a3 0x2f5612c825f0501 0xd3a5ebc20b0501 0x201c3ec42b5856a)) (q (w 0x18ae31f862a8fb3 0x153a54eca9d04e1 0x1e7a5ecc3b90776 0x1e2a3cfc77b0ffe) (w 0x104c3bd878b8ffe 0x2c45b94413877e 0xa2c4194bdb815a 0x2f76135828d121e))) (q (q (w 0xc425efc60b0d71 0x169c23a4be18566 0xf8c28d83d08b4f 0x28ca5f1c50309fe) (w 0x12f42a74be58a42 0x2fa6305863897cf 0xf4253bca7703ed 0x15b41e84beb87c6)) (q (w 0x15ae2b5854497db 0x140a5f7c37710e1 0x13841e84bf1806a 0x113c56284ff17e7) (w 0x2fde058847297eb 0x2cda5fcc3e308dd 0xa0259bc959015a 0x76c1584bfb80ca))))) (q (q (q (q (w 0x146c29083d097fb 0x30061f3850297ff 0x1402601c2b3062d 0x7541a24c058b4a) (w 0x302610e8936980f 0xa12605c4db07a1 0x12540ab4c0d8472 0x1256058847682af)) (q (w 0x7da3a8cb130ea1 0x29dc18b4b13841a 0x2134420801a981f 0x1be440186b89083) (w 0x1c5d3877a8df3 0xbe433e477b877e 0x73c00d484d8d8e 0x2e9e1648316839f))) (q (q (w 0x16ba608c2c906cd 0x2be42cb45af8b7a 0x16241e6858a95f3 0x162e3e287ee8b13) (w 0xbc4118820d03c1 0xd8c1b38311062e 0x12f427f4c138592 0x305e2948500982b)) (q (w 0x152460cc4e70cad 0x10942374c1b8972 0x140c1fe84fe983b 0x3086040881a983f) (w 0x308e22784550185 0x135c222825514e5 0x1adc35c8323064e 0x200c1cd816502ce)))) (q (q (q (w 0x165a222c76d0e32 0x1544612c17f0ff6 0x12f45f38545022e 0x153c2248548984f) (w 0x30ae07e817e9853 0xc42616c2c90cb9 0x201c3914c2f857a 0x30ce58283509863)) (q (w 0x10ba61ac52309fd 0x30de2a4854500ce 0x19e261cc37d0735 0xd8a33cc2ef0ca6) (w 0x1be43d74c3b8296 0x182c2f846f98a6e 0xbc2008042987b 0x24641b889348087))) (q (q (w 0x1ec261fc6d70d96 0x14f452587b19862 0x12a43bd4c31825a 0x1fb43d94c41895e) (w 0xbe41b047db8fb6 0x297c0c04c4385de 0x3116041848114bf 0x14f2623c11b02fd)) (q (w 0x194432d4c498aae 0x2f5e5eb82849897 0x3136033805f08e5 0x14ec627caff0b2d) (w 0x162e2c587c298a3 0x18d2629c2c90cb1 0x240a62ac5d9090e 0x2d6422f4c57897a)))))) (q (q (q (q (q (w 0x1a3c4854c598b36 0x11fc31a4c5b91ea 0x317e34788f498bb 0x242a630c23b1821) (w 0x31964898c638d02 0x319e480868d1215 0x244a634c68d1201 0x1ef42cb4c6b8d02)) (q (w 0x31be402880718db 0x31c60f983390629 0x31ce2cb858b0c69 0x13fa3c2c785077d) (w 0x31de6328c758a3a 0xe6c63ccaf50d71 0x11e42cc4c7b86e2 0x31fe23987bb18fb))) (q (q (w 0x31de4858c7718d1 0x1ae2640c23b1571 0x1fec0bf4c838ece 0x1f1c52c8c38990b) (w 0x322623c846e990f 0x322e239803308dd 0xd3a643cc870b2d 0xd8447b4c8d86ee)) (q (w 0x324623f8598991f 0x1b5c47c4c9391fe 0x11bc64583ea992b 0x325e3fd818087d7) (w 0x2064096848b0b32 0x6c05380971122 0x22dc2398c8b00f6 0xc5264cc8f711fa)))) (q (q (q (w 0x140c1f48c9b806a 0x242c63588fd0676 0xb240f08c9918d2 0x22dc62d82cb057e) (w 0x155c485890f1212 0x13fc2828596993b 0x1ef464988fd07d6 0x197c3598805100e)) (q (w 0x112c3048c9d0cb6 0x187c487862508a2 0xf4431189150aae 0x201648488fd18ee) (w 0x2242649c47f0c71 0x31aa64ec86b0316 0x241464fc90b0daa 0x15144814805900a))) (q (q (w 0xf44229844b100a 0x201648488fd18ee 0x326400d8c4d1825 0x22dc64583eb0982) (w 0xd32609c8fd1212 0x85c47c83711906 0xb2430388f70dae 0x201430482b30caa)) (q (w 0x320e57f859898ef 0x1aca64cc12d0a76 0x32862ab865f15be 0x323e1b48371191d) (w 0x323c651cadf0d71 0x23e465086590bf2 0x23fc23f8c770dae 0x24542ab8c5b1826))))) (q (q (q (q (w 0x2014304862308a2 0x12d46344c13921e 0x24246098c7787a2 0x304e485880511fa) (w 0x1fac3f687c10b31 0x31aa3f6c6350fd7 0x304e482890b1826 0x2424609861f18ed)) (q (w 0x304e485880511fa 0x242447e844b18ed 0x304e609890b100a 0x304c48184bd18d1) (w 0x31ac36a890b100a 0x84c18a48059216 0x31de36589149827 0x323e33982bf0cb1))) (q (q (w 0x165a3bfc77f077d 0x313c29b4ca18f76 0x18d45d986b2989f 0x1ad2652c69b0d2e) (w 0xc423a4ca78d32 0xd341b88c949953 0x1d4c06c853a992b 0xdd41b9834903f6)) (q (w 0x197c33986b703c2 0x1ebc64a82b30cb6 0x1f1440787651016 0x155c2ca87c30f76) (w 0x242448388b7116a 0x1b2c48a868f0c86 0x18447b847308f2 0x180c10b823b0466)))) (q (q (q (w 0x1a9427f42338836 0x317c1a4c2cb0cb6 0x23f445b82330036 0x13fa119cc011216) (w 0x20141198c5f8a0a 0x23f41f485028467 0x196c35483129957 0x85c2058602995b)) (q (w 0x1e4c64a8a23195f 0x1eec3e2880f0eca 0x11fc2ab85950f86 0x23dc65682b318ee) (w 0x2fc428183d3174e 0x201434788f51956 0x13fc28288ff1216 0x242447e83d10466))) (q (q (w 0x3ec4214233921e 0x141429588f5184e 0x6c44884ff0692 0x22dc6008c4d161a) (w 0x30e447c434991fa 0x2fc418a8319066e 0x242c34788f51956 0x16543e187c50eea)) (q (w 0x23fc27f847f0a0a 0x15c443589150692 0x15142a88577089e 0x8cc4818c29083e) (w 0x243c48488fd07a2 0x8cc61a89048467 0xd2609683548467 0x15123c9c33d0629)))))))) (q (q (q (q (q (q (q (w 0x31a22b6c41f0ada 0x1792119c90b0466 0x197c35b42118422 0x19cc15f865a8f87) (w 0x210e32f86b2901f 0x14f245bc2cb062d 0x1e0c1df4b0d825a 0x309e20f85448f07)) (q (w 0x195c32e82ef0cf9 0x32ae379839c992b 0x8ce485823318d5 0x8ca656c6730cb5) (w 0x1662119cc650da6 0xefa658c46116b2 0x2d0c2cd479f8f3e 0x1ed63e287b49687))) (q (q (w 0x8cc4858c7518d1 0x31a60a7854e8467 0x1eba659c5510b31 0x28425247af948a) (w 0x32d6534834e948b 0x8ce485823318d5 0x8f2635c1170a75 0x1ada65bc35704b2)) (q (w 0x20c0c04cb98ece 0x32f601a83169977 0xe7a65fc3d308c5 0x2d840c04cc1863a) (w 0xef42d84b618106 0x2dde06d8b768b63 0xb4a2d7c1c70b5d 0xeec26242d3838a)))) (q (q (q (w 0x19ee2e1867a898b 0x1322168c1c505a1 0x70c11e44c98776 0x9060e18240847b) (w 0x10b211fc1c3047d 0xeec263442d8772 0x7e60e081f8898f 0xb3a1f4c3b707d1)) (q (w 0x170c56042cf838a 0x19f62e1867c9583 0x10ba218c3b90861 0xee4219442f8772) (w 0x2a161dc8a848867 0x18b22f2c5bf0bc9 0x1704314462d8b82 0x179e2df85e68c53))) (q (q (w 0x2f6a567c1c5159d 0x70c5db4bdb814e 0x19e62e18678976f 0x32da426c4e71099) (w 0x6ec1124cb7838a 0x2b1e0e08ac6844b 0xf82336c5bb0cd9 0xec420b43e1875e)) (q (w 0x10561d88414882f 0x178a113c1bb044d 0x16ec33545e38b6e 0xae60de82b88cd7) (w 0x7aa15bc1bd056d 0x16e430c41eb8372 0x12c61d984b08c33 0x7b2111c1bb0445))))) (q (q (q (q (w 0xebc1ef41ed8372 0x6fe0df85ac87bf 0x30322d6c5c10c55 0x6f43a9462b814a) (w 0x2fd65a08bf48ea7 0x2eaa5f1cb4117c5 0xecc6204bab8376 0xc2e0e8830a981b)) (q (w 0x1a375c6eb000d 0x1b9400346ed8dda 0x1b9e37380068dcb 0x732003c6e9000d) (w 0x1cbc0e646e98e5a 0x1cbe39881cc8e5b 0x732398c7330399 0x1df41df41cd8e6a))) (q (q (w 0xefe3c083be8e67 0x1c4a38dc8070e35 0x1f1438e47138ffa 0x1c1e3bc87068e3b) (w 0x1c7a38ac7790e29 0x1ffc3c3471f8ef2 0x1c063ff87008e6b 0x1ce2386c7ff0e19)) (q (w 0x1ffc39f47398ffe 0x1b9640086e48e7f 0x1cca396c8010e59 0x1fe437347339002) (w 0x1cbe3fc872e8dcf 0x1a3bcc7f90efd 0x1f9439840078fca 0xefe3f283be8e63)))) (q (q (q (w 0x1e3a37ec7b90df9 0x1ee4375477d8f72 0x1dfe3dc87828dd7 0x1d1237fc76b0dfd) (w 0x1dac3ac47458ed6 0x1bb63b586ec8eb3 0x6a0e0c1c10035 0x71c00d41d383a6)) (q (w 0x70e0e1801a838f 0x6a0e2c1c50035 0x231400d41d183a2 0x1e0646c801a8ed7) (w 0x6a3c1c88f0035 0x23ac00d478791be 0x1ee6473801a8f1f 0x6a3e2c8690035))) (q (q (w 0x238c00d47e591de 0x6e40b801a8ff3 0x782006c00d03c1 0x5c0f040138026) (w 0x78646381e0802f 0x6fe2da83b5037d 0x16ba3fec98511b5 0x137433c47ff877a)) (q (w 0x20062e1884c8cf3 0x1daa0e3c3bd038d 0x260c3c0476b875a 0x7864c281e08f03) (w 0x1e0a2d6c4510b59 0x26243c347839136 0x1e3e4ca878e8f0f 0x1f123dcc9910f71)))))) (q (q (q (q (q (w 0x26643f247c590ea 0x1fe64c687f88fcb 0x15aa00dc8230035 0x2d6c3ca456b8966) (w 0x205e0918c8c900f 0x1ad2411c5af0cad 0x7da426c34f0ece 0xc418b4869805a)) (q (w 0x4c00681c4911f 0x23161b7839a9137 0x8fa463c329073d 0x2c60748d980ca) (w 0xd8c12c823e91b7 0xd2c2fa48df86ce 0xe74379863891c7 0x23ae0f1831491cf))) (q (q (w 0x30621f5c41907d5 0x137432e48ef89b6 0x2d7c0c049838cb2 0x10c260cc465130b) (w 0x310623a846f00c6 0x1bba646c7b10a7d 0x2bec29e4cc386f6 0xddc2af81230d72)) (q (w 0xf6c1ea877a998b 0x32ae1b88caa87b7 0x331e2ef85dd14e5 0x1312664cb890c71) (w 0x16a432e4ccb81c2 0x8fe030823e999b 0x2dca667c2050ea5 0x33460098017001a)))) (q (q (q (w 0xacc669c4a70cb5 0x26164c2846099ab 0x261266bc00b02b1 0x333266cc0830906) (w 0x602666c2b3094e 0x337651f8cdb80f6 0x14ea66fc2b314f1 0x104437c4ce195f6)) (q (w 0x1ec429d4ce38c16 0x2444343890a99cb 0x48c67086b699cf 0x1e5c2324ce186ee) (w 0x203452c83a099d3 0x5fc520839a99d7 0x18d4544845e99db 0xdf457b86b699df))) (q (q (w 0x18b257bc6610abe 0x17f43038cf184ba 0x33d601881c099e7 0x33de30c877f0fc5) (w 0x338267cc4250a95 0x18545394ce18abe 0x182c31a4cfb8c2e 0x191465c881699fb)) (q (w 0x205a326c55f0c9a 0x151267fc7b70dee 0x10946794d018816 0x340e25384fe99e7) (w 0x14ea3bbc777073d 0x236a682c11d0abe 0xcc28148db81c2 0x33464848cd09a0f))))) (q (q (q (q (w 0x14da3cfc79f0961 0xf82684c4a70822 0x160c1e84027804e 0x2c8435945818b02) (w 0x343630586b29a17 0x14dc1e984a709f9 0x129c29d4d0f9446 0x117a689c1171a23)) (q (w 0x165a013c461004e 0x12d432b4d1595ce 0x19dc32c46758cea 0x105a68bc2bf0cef) (w 0x146231845f00a2 0x17c268cc47f0b35 0x1f5268dc4430872 0x31bc35b47d58dde))) (q (q (w 0x347e57485969a3b 0x4fc5f34d218736 0x3496215854a9a47 0x15360a7842b0a99) (w 0x2be2693cb770229 0xbe433e4d2986de 0x34b62b485969a57 0xd92697caf302fd)) (q (w 0x34ce11d8d31827a 0xc4269ac0ed01c5 0x45c5884d3781ba 0x243269cc5490cb6) (w 0xa641cc4d3b8c16 0x19a43338cfb064e 0x18b2334c6b90d6e 0x34f630385fd0462)))) (q (q (q (w 0xc3a69fc6150c69 0x340c29d4d418592 0x3396672817e9a87 0xe6a6a2c6ef0fed) (w 0x15cc1e84d478632 0x114c67845738aee 0x892678c5fd0c0e 0x2c92397c72f0e82)) (q (w 0x14023a0c0510f16 0xddc6514d4987ca 0xba41694ca38ad2 0x166a6a5c317062a) (w 0x1ec65f4d4d8a0a 0xf426a7c1870a02 0x16526a8c5270a3a 0xf426a9c5610a0e))) (q (q (w 0x28aa296c52f0a5a 0x60a297c4e1089e 0xe6a081c0bd0206 0x4ec2a44a2b86e2) (w 0x355e1b8839c9aab 0xf4c27d8d0118b1 0x28846ab4d018a0a 0x344c6a74d5991f2)) (q (w 0xf4c5114d1389fe 0xb1c18b4d5b89fa 0x2d5c57e8d129abb 0x357e580853a9a27) (w 0x30f2655ccab0c75 0xaec1884d61972a 0x35961b88af89ac7 0x14da6b3c4a70a7d))))))) (q (q (q (q (q (q (w 0x17f43dd840b15fa 0xc4423f86550b2a 0x155c36986ab121e 0x201434788f50a0a) (w 0x24042938233094e 0x339c632890b0d1a 0x2404293823318ae 0x3194673890b0d1a)) (q (w 0x315e23f8c82900b 0xd826b4cb9f0d6d 0x23dc6b5c2c90462 0x35a46b6c36906e2) (w 0xcdc19d88f919a2 0x351c1884d6f8632 0x23dc164836306d2 0x22446a18117025a))) (q (q (w 0x316c57e8ce71a26 0x16643e387bb14b2 0x243c47c847f18ce 0x31942ab86d30dae) (w 0x197262dc915100a 0x30546334d138986 0x201462d89031a8f 0x1b2c6738905122a)) (q (w 0x182c639480598ca 0x35843dd4c5b88fe 0x11fc62d85950b8a 0x31ce369890e98b7) (w 0x1044632890b18b6 0x24542ab8505121a 0x319262dc905100a 0x316e62d8d618d96)))) (q (q (q (w 0x1fb26b8cc831891 0x343a3f6c47f0c16 0x16643dd8b5715fa 0x3194369890f08fe) (w 0x24542ab890d0822 0x319462d86cb18ce 0x208a62dc805120a 0x1ef459086b30cbe)) (q (w 0x208e23f860b0b2a 0x1512687c0fb02fd 0x31ca6b9c4530896 0x3194282890d1046) (w 0x31dc67384bd11fa 0x20144828c6718ca 0x140a402cc5b1206 0x11fc63948239a02))) (q (q (w 0x1f72411c4bd1046 0x208c6334c7395ce 0x240c4828c6519ce 0x2016402855118b6) (w 0x166a411c44f07a1 0xb241b14c778a1a 0x20146a38ce69a03 0x33f2402cc5b1206)) (q (w 0x332c32c4c5b88fe 0x5f429d4ccb8cae 0x319436a880499fb 0x4b40918c9c900b) (w 0x327626c874698cb 0x14026a3c25d0479 0x25c5b94d7587ce 0x1e2c20a4d77813a))))) (q (q (q (q (w 0x13743a3478b964a 0xbe41b14d7989ce 0x35ee2c5863885f3 0x11ca6bec5730a95) (w 0x10a43038d7f80c2 0x32762708c9c9b03 0x1bba6c1c3c90b0d 0xe7c6c2c2930532)) (q (w 0x362616b87529b0f 0x305425e85270465 0xc441988d6e8467 0x1adc1b888f70592) (w 0x2f841a74d6f922a 0x3564632837117c3 0x1bdc52c8a9711ee 0x35b46684c6591f2))) (q (q (w 0xc64198833b0736 0x1a3c47c88f518ca 0x8cc481890b0dae 0x1f1c52c8ce7122a) (w 0x11ca668cc67121e 0x33442cb4d598816 0x2f6c0c34cd1920a 0x314408b812d1122)) (q (w 0x1304164890311ee 0x196447a84a7097a 0x242c2d7868f0cae 0x2c84359865f11fa) (w 0x319c486860b0f7a 0x224648a880511fe 0x1fd63bf87f50cd5 0x241466888910b2d)))) (q (q (q (w 0x1b2c489890f19ce 0x11245f948919226 0x2246631889091ef 0xa645edcd450cd5) (w 0xe6c1cf837906f6 0x35bc2698c650632 0x22d448386d711f2 0x1f1c52c89150c86)) (q (w 0x1a3c47a87bd1642 0x2f6a668c9131216 0xb9426985db049a 0x1ae435986350c72) (w 0x241c668890d0c16 0x242c48a8643116a 0x1ef459087c11712 0xc64172839a916b))) (q (q (w 0x241c2698c650fea 0x23d452c864311f6 0x241e47c890b0d1e 0x241c3598d6f1a75) (w 0xfcc24286d711f2 0x1f1c48a8913116a 0x1a3c47a87bd1642 0x134c3fa48b59216)) (q (w 0x182c42142e585ca 0x12f448685af0cae 0x240445a89030466 0x244c48788fd0d1a) (w 0x339c448890b122a 0x8ce3de8b21120a 0x11ba421c14f18c1 0x10a423948b587fe)))))) (q (q (q (q (q (w 0x241e6bb8b7311f3 0x2062486c4c109fd 0x11e42458d75120e 0x19c432b49078b32) (w 0x10745f54c65896a 0x2dcc6bb847308ea 0x11e42458d751032 0x206648488fd0b32)) (q (w 0xb9635c82e50d65 0x24261648a77174d 0x241c2d78c651031 0x23f43468901121a) (w 0x242c4898505121e 0x130c0a6854e9033 0x23fc119881891fb 0x22446738905100a))) (q (q (w 0x2952119c9130d96 0x318c11948198836 0x106c23742338da6 0x241e2488bbe9123) (w 0x332a24bc49717f1 0x8cc48947c38f86 0x242e52d87c68467 0x3102119cc630465)) (q (w 0xb341b3490f87c6 0x16bc33a83d094ab 0x29de2248c0a94b7 0x151a5dfc2b30cb1) (w 0x2dca5f5c50308da 0x2da42a4813b1802 0x15a44358551097a 0x240c673880511fe)))) (q (q (q (w 0x241411989150aae 0x20162618d548467 0x1322119c23318cd 0x624298486b89b2) (w 0x241622883d091ff 0x18ea119cd610465 0x122c55589158b16 0x2fe62eb863a96e7)) (q (w 0x8ca605cab906c5 0x2c041a84233993e 0x122c6bd8aaa9883 0x319e2b48d1c98c7) (w 0x1e264fc9150b35 0x48c29d4079889a 0x339e26f80f299a3 0x24aa2d7c2370b5d))) (q (q (w 0x24cc4978bf997f2 0x24d436586cd1a77 0x247c24085990ad2 0x1dd457387731712) (w 0x175c4954d45924a 0x24d4365863b1266 0x2e2424585990ad2 0x24943ba8ae70ee6)) (q (w 0x2c7c57c4d559036 0x166423c847507ce 0x1b3436989350ad2 0x206c6a28d55125e) (w 0x2b9c0ca8191124a 0x165a6a2c39d0eea 0x11e423a83e7163e 0x249449a85690b32))))) (q (q (q (q (w 0x355636c86cd0da6 0xf9c495868d1241 0xa0c47a4d6188ea 0x2fe26b6c287051a) (w 0x166c3e08d6f9712 0x21b42b489349af7 0x206c497818b0d9a 0x245a6c5c48108fe)) (q (w 0x21b26c6c36906ca 0x155c2ac8935071a 0x23d457282809b1f 0x2be26c8c287051a) (w 0x363e1b283691b1e 0x364e301863d0501 0x24b26cac5571ac9 0x245c436860b1a66))) (q (q (w 0x355c31c836906fa 0x24bc49a828d073a 0x11e451686d30d96 0x2e243e38a5908e6) (w 0x155c57c4d338f82 0x365e3658c3f126a 0x3666194890b0b35 0x363c48b8d971459)) (q (w 0x1b4c5164d8f9246 0x36446cec92f1b37 0x1a403384271b1e 0x328c4364d8f9176) (w 0x245c496818b0c16 0xa745be82391036 0x367e45d82871b22 0x245c0a3823506c9)))) (q (q (q (w 0x367c1ce8d5706d2 0x24bc49a8a5911ea 0x1b4c36587c71a66 0x11cc23c8a2d0b36) (w 0x34ce45d80a71b1e 0x51c1b2823b1259 0x30fc49a89170c16 0xda434e89330d96)) (q (w 0xe741cf863b0c72 0x24d42a886b6987f 0x1d4c365854b0c8e 0x48c08f89331246) (w 0xd441a683210652 0x21b4422836f0736 0x8d40c58191122e 0x19403488f51036))) (q (q (w 0xa741498299042e 0x2c8461f8d91051a 0x1ef452c86f71712 0x11fc2cd87c70f82) (w 0x34cc48f88bb124e 0xe6c34c86b6823f 0x296459089351266 0x1f1c3de86cd0da6)) (q (w 0xdbc08f8597125e 0x248c2ac8147122e 0x22ec099886d0292 0xb84066870a987f) (w 0x814127810709aa 0xe740b381650a76 0x296438f8afd0736 0x41e1b787c70f76))))))))) (q (q (q (q (q (q (q (q (w 0x1114170cafd1a85 0x1b4c49a8933163e 0x247c23f892f0d9a 0x166423c83f3189a) (w 0x156461f8505020e 0x21b448b892306de 0x45c09981470292 0x164449388b91236)) (q (w 0xb746b444459176 0x1b2c15b893505ae 0x248458f8755095a 0x129c26684ff077e) (w 0x14f429d80d9086e 0x246c3af8afd069e 0x1c2e1f98505124e 0x93c22084d50e6d))) (q (q (w 0x93e0b38165040a 0x1db438c839b073a 0x22e448d81230e16 0x24d226ac3f3124e) (w 0x4c445d470b8d9a 0x182c301892c8e6f 0x355c6c64c3f8c12 0x85c1384d33873a)) (q (w 0x34ce52c8b171a66 0xa2c49786db1231 0x152c4914d43851e 0x321a6c6c5510aae) (w 0x196c4984c878ad2 0x15a457c4d8f8cbe 0x1a344954d9186fa 0x1b2c3678b1e9b3f)))) (q (q (q (w 0x368e1be886c9b43 0x24b26d2c18f10d9 0x50c48b4da7846e 0x1b5c48c8d571a66) (w 0x2e2431d85d71266 0x2aac3e387c114b2 0x1ec6a1892b0916 0xca44994da99b3a)) (q (w 0x24bc61c86d31b57 0x2be43e3828d14b2 0x24641be85690b2e 0x62c0cb884510da) (w 0x36a440d8dad8322 0xc9c16f81cc9b53 0xe7c31c86eb04a6 0x2e2402a802b073a))) (q (q (w 0x9cc231846114b2 0x2d5c3e387c104e2 0x11fc350859b14da 0x249c45c891b123e) (w 0x845d4402b851a 0x2f419382df0092 0x92c1ce839f0176 0x9c41398a590e0e)) (q (w 0x318c5558a6d0f8e 0x206c245828d0d42 0x24bc48c802b0142 0x1b2c36686d11266) (w 0x22e448d8da9126a 0xae062807b124e 0x64c49985171089 0x1a1c49540498dae))))) (q (q (q (q (w 0x13fc2608da99262 0xac6cf89210a0a 0x24c457b89228057 0x13fc43684c1097e) (w 0x1b7448c85a5031e 0x1b5449986cf126a 0x2bdc6c78d689b5f 0x36ba6c7c8450652)) (q (w 0x1b6448c892f051a 0x248401589250dba 0x120c31c402b9b3e 0x29c031891f187e) (w 0x36ce0198c049b63 0x1846d88d330fe1 0x36cc45d81991036 0x24d4497828d030a))) (q (q (w 0x1b7436786d91232 0xac6cf892100f6 0x1f1c6c685989b63 0x14146a74d339a66) (w 0x24bc350811f16ae 0x24d436586cd1266 0x367c490807b1a66 0x12046a1805f00c6)) (q (w 0x36c449280a7123e 0xac45d80931036 0x30fc0248c62823f 0x1b4436d8935125e) (w 0x206c6a1811f1232 0x22ec049806300c2 0xae0158db1124a 0x12636b86db1a75)))) (q (q (q (w 0x24bc39a8a3707c1 0x1b2c36686e91266 0x24d412382df03fe 0xe741cf827104e6) (w 0x102c02489191a66 0x2f4231846107e2 0x2c5c3838b571712 0x1f1c3dd87c114b2)) (q (w 0x1ec49388b90b36 0x1404282801d04d6 0x12040198d9f1242 0x36c449280ad123e) (w 0xac04c881b1a86 0x1cd42e883e08057 0xb7c0ff83f10dd2 0x9cc05e8463048e))) (q (q (w 0x2d5c1ce839f04e2 0x1eec52c8b170e0e 0x249c45c859b0f8e 0xaa024cd430902) (w 0xf4c5a3402b830a 0x21b449185030ab2 0x1ec098814501be 0x367c4908ae30902)) (q (w 0x2ac572809f1036 0x2d0a08fc02b11ea 0x13fc281850507a6 0xfc611b836687c3) (w 0x1044091892d122e 0x2d5c57e84610a76 0x2d1e2ac85990f76 0x1b4c6cb829d125d)))))) (q (q (q (q (q (w 0xfc448b867f1266 0x353c2088505125a 0x24643dd8b5708c2 0x24c45a3886d031a) (w 0x38425f89230982 0x206c24083e1094e 0x47c03d8ae3013e 0xac47a80ab15ca)) (q (w 0x24d2699cd9f1242 0x36364998d3b8d96 0x166c2cc85170aae 0x21b40c488451a66) (w 0x38425f8923168e 0x120408f83e1094e 0x27c40d8ae300f6 0xac47a80ab15ca))) (q (q (w 0x2b9208fcd9f1242 0x367c49080ab1b5e 0x24bc36e8919053a 0x206c08f89250db2) (w 0xae01588f5013e 0x1ba43c285e10c75 0xb9c26780b90c32 0x319c0b3816504aa)) (q (w 0x1f1c38f83771946 0x2e62cd87c11712 0x246414e836f0739 0x24d436686d1125e) (w 0x1bb452c87e30172 0x104420686eb0dc2 0x1fc03e8c510f8e 0xf842ac859b18b2)))) (q (q (q (w 0x14142d283d3124a 0x248c48b84ff0a06 0x5140a180df10da 0x22e448d80c50262) (w 0x35ea03ec117124e 0x2e627f807f8a0a 0x75c1098ce70229 0xa1414182570562)) (q (w 0x1fc2808035005e 0x1fe015892f0172 0x2d5c062ccbf0a01 0x1243508505023f) (w 0x7403f88f5010a 0x24640db829d088a 0x1b44499892f124a 0x2dc36586cd0d9e))) (q (q (w 0x24ca024c07d09da 0x1adc48c86610dae 0x245c49883771aae 0x14ec491814b097a) (w 0x24ba03fc117094e 0x1b5c36d89330172 0xa9417d800c8173 0xd74114835b0cbe)) (q (w 0x319c36f82850506 0x44c0878bf1122e 0x11146ab837d0a56 0x23d405c8919036e) (w 0x13fc1f08505010a 0x296457e8b2100fe 0x16643e387bb0f7a 0xac49489250ad2))))) (q (q (q (q (w 0x24d4436807d016e 0x35bc3b9407f8092 0x21141be83290742 0x65448c8933125e) (w 0x1fc36e86d50db2 0x1fe024893510da 0x248c25e86871261 0x1694492856918a2)) (q (w 0x129c280892b0a0a 0x19445d8bf1006a 0x350c47a82810506 0x12449a807f050e) (w 0x1f4015811710da 0x1f614e8d9c8093 0x1fe2ab8aeb1aad 0x1b2c49985171b31))) (q (q (w 0x211403e807f126a 0x249448c8923122e 0x63409b81350312 0x248a024c049031e) (w 0x247a05cc86d026e 0xbee205841108ee 0x11d423b84930861 0x249436789348743)) (q (w 0x1ae2206c5590abe 0x85c14045e186ee 0xa3430cc8f506a2 0xca449986d3125e) (w 0x45c52c86f70736 0xdbc1438191108a 0x24640c5886d122e 0x1a8640d802b032e)))) (q (q (q (w 0x166428b85691b19 0x15a435c47e38b36 0x1b2c49789350c62 0xdbc0cc89250da6) (w 0x24640c5886d122e 0x1a84406881b032e 0x362c6b0891e95c7 0x2b8c49985170b2e)) (q (w 0x64442287e308f2 0x6644928145088a 0x65c48c818b10da 0x1a843e3881b0056) (w 0x13645434ae58296 0x2a1e60083e70a02 0x24bc1468bcd11e9 0xa1c23a83a1093a))) (q (q (w 0x24bc6d6870a8743 0xd41418d6d11ea 0x2a1c490850d0742 0x65c48c8929123a) (w 0x24941438191108a 0xe86004802b0332 0x24d449985171b59 0x23d449786cd0da6)) (q (w 0x246401582831ada 0xa1c0c88845032e 0x16bc1ae865c8e17 0x129c47a89310502) (w 0x145c6288dad0cfe 0x1b3436989351266 0x6444228117123a 0x10340cc8925050e))))))) (q (q (q (q (q (q (w 0x240ac886d1246 0x2b9440d802b0316 0xbec29e45af8016 0x1eec11b8afd125a) (w 0x11fc47a87e30502 0xd42d7892f051a 0x2c0ac83a1123e 0x65c48c81170012)) (q (w 0x10341438191108a 0x248c385818b10da 0xac0cc892515ca 0x145c49943a19036) (w 0x1f1c3f1859715c6 0xe8422281430d42 0x24945728923081a 0x21140cb89190332))) (q (q (w 0x206c0c5886d0322 0x143427f89208743 0x245c2068d290a0a 0x5140a180df1246) (w 0x65c48c8199124a 0x62c4368191108a 0x1f8a2d7c3a11036 0x129c23f853b15fe)) (q (w 0x2a1c27f892f123e 0x143449989210da6 0x24a448e85050a2e 0x11140c88845022e) (w 0x24940cb89190b5e 0x62c436840d0332 0x30fa350c81b0056 0x1ae447a860b1b4e)))) (q (q (q (w 0x24bc49a837d1b5a 0x231c49986d30d96 0x2bf4590853d0816 0x1f1c3dd87bd14b2) (w 0x10340ac86a10b2e 0x64442281170a66 0x241d0818b10da 0x65c48c85af088a)) (q (w 0x1a8640d8199124a 0x24bc28b86d31265 0x247c6c5847f1a52 0x2b9c3f184791ac2) (w 0x245c1b7839d0eea 0x211435089230296 0xe840c5886d0322 0x65c48c85af088a))) (q (q (w 0xac40d8199124a 0x350c37b86188743 0x165c69487c7050e 0x41c2cc45af86de) (w 0x10341b785af09aa 0x50c4368923122e 0x249c45c8131028a 0x16441d081170056)) (q (w 0x24bc6aa891e89ab 0x16be2cc848b0902 0x247c3698a87163d 0x24742458481125e) (w 0x247a30cc5911252 0x24a448e8a870092 0x3032350c3a10056 0x14ec0b3804b0c2a))))) (q (q (q (q (w 0x2c841be8c490d72 0x1eec3de871f15fa 0x249c45c85af0f8e 0x4d448b404b803a) (w 0xa74025807f10da 0x14243698935125e 0x1a844908b1f1b42 0xe8408b802b0c32)) (q (w 0x12e26a84450b22 0xa4414b82dd0ea5 0xdc46b286b7069e 0x24bc1948a628523) (w 0x24d436586cd1266 0x314425784ad0522 0x4d40c48917108a 0x29641d08117124e))) (q (q (w 0x1ef459087c70dee 0x28ea148c04b0b2e 0x1c2407542978d96 0x12a463382e70dc2) (w 0x1b40b28c51095e 0x165c3e3871f02ce 0x40414b893506fa 0x2484148886d036e)) (q (w 0x2dc08b88b91236 0x741ca85910742 0x12e02584d5088a 0x2a1c48f84810091) (w 0xac494891d0096 0x12626a84450742 0xca414e890b1555 0x2114499892f0a2e)))) (q (q (q (w 0x24d40c486cb0d9a 0x1242ac855710da 0x29a42d740498742 0x85c49a856906a2) (w 0x23d449782810d9a 0x35141438d43053a 0x245c43681b706de 0x124491814b026e)) (q (w 0x45c01584d5088a 0xe542c883a1016e 0x15a42ab80b88093 0x17742ef8cfa8097) (w 0x1bac0728844816f 0x18ec14d81cd0326 0x1b426b82e7016e 0x59c0b286b704aa))) (q (q (w 0x21b400e83771946 0x52c09b88bb122e 0x22e448d81450292 0x1b5c4998117124e) (w 0x1f045c487c70e3e 0x12c2cc87bd1642 0x24bc24586d1126a 0xe8402489190db6)) (q (w 0xb6c3248752803b 0xd4c0b286b701b2 0xd417d406d86ee 0x50c11b88bb125a) (w 0x85c032806d122e 0xa6c47a82830502 0x249c1438d43052a 0x1f1c37b871f0056)))))) (q (q (q (q (q (w 0x14ec29e87bd1642 0x2bf408b801d1246 0x24bc24585990f76 0x24d402583a10db6) (w 0x2fe402489190da2 0x1f045c486d71266 0x1b6c497848b0b32 0x1b4449a804b0742)) (q (w 0x21b200ec0491232 0x12448c801d031a 0x150c61f8638803b 0x169448f84ff0906) (w 0xac494891d150e 0x24bc14e86cf126a 0x1b7448c83a10db2 0x28ec0a481451176))) (q (q (w 0x1d7c5c48351042e 0xdbc6ab876d0ee6 0x52c09b891710da 0x1b3c49a86d5022e) (w 0xe8436c892f053a 0x7449286dd1232 0x30fc1ae865a8093 0x1ae420584a70cbe)) (q (w 0x2c8429e853b0d6e 0x1db43b7893115fa 0xa7408b839d15ee 0x5740ac837d081a) (w 0x1b3c49a86d51266 0x24641d086d9125e 0x248c00e89250dba 0x369400580090092)))) (q (q (q (w 0x1cda025c01d124a 0x31e46ab406d8266 0x19c48b8c3f016f 0x24bc14e814700ca) (w 0x248c20683a10db2 0x1b7448c837d0092 0x7449286cf126a 0x37c0ca8d8e8173)) (q (w 0xdf405c88bb01ba 0x24cc036886d081a 0xa7436789350daa 0x24641d086d9125e) (w 0x248c00e89250dba 0xac0c3804b0092 0xae11d8366803b 0x2fa2024c6d51459))) (q (q (w 0x2a4239404b8de6 0x145c1948d2080db 0x49409486ec8173 0xe6c17186b681d7) (w 0x2b446ab415d86f2 0x28c140429186e2 0x49c09586ea852f 0x15f42bd83d085cf)) (q (w 0xd4e2ac8d2885f7 0xe861b583210735 0xd9a206c41b14ad 0x22ea222c36505d6) (w 0x3449480170026 0x138c26c8656895b 0x15ee04d828289ab 0xd922bec23900d5))))) (q (q (q (q (w 0xa2c03f45a5846e 0x177e15082808b5f 0x18665eb81f90509 0x2fb2350c0d90ea5) (w 0x2edc142470989c2 0x37c2a2470b8506 0x111c21847378a96 0x51c0a188ba8fc7)) (q (w 0x17fc225842c918f 0x2d642304a3b8c0e 0x12b649484ac94c7 0x344a534c2cd06c5) (w 0x2b8e48e88bb1572 0x2b9616186730cb1 0x2bde1b280dd06c1 0x2c7e140803104fd))) (q (q (w 0x14025a3c11d0301 0x21525acc3150d56 0x1ca618e87290a56 0xddc5cb876717bd) (w 0xf9c04e8470972f 0xf9c04e847497db 0x30362b8854897f3 0x30fe2458b5117bd)) (q (w 0x2a723a8c75104e5 0x61a54ecbe9043a 0x2b441ce4c67828a 0x32fe175839295a3) (w 0x21ac2804ce784be 0x152c26d88229a67 0xbbc16748238a9e 0x11d26a1c65d0cae)))) (q (q (q (w 0x351624a87e38fc6 0x13fc6aac3fd07d1 0x359625f8d618a06 0x19726b6c4bd0cb9) (w 0x35be25e865705de 0x19726bdc2471751 0x362e25e8d6f059e 0x12e14e804b1aad)) (q (w 0x36360e181c10509 0x12561db83b90929 0x34d23b0c76106a1 0x1ca44924d358982) (w 0x300426c85008e53 0x114c3164d8f87ce 0x181c6a385fc9b2f 0x11cc1fd88229a8f))) (q (q (w 0xb4c1884d9988ee 0x352c0fb81d7041a 0x7a40f28ba89b3b 0x2fa42c5859c83d3) (w 0x2e5e2b48b968b3b 0x1ba25d4c6090c05 0x2c5c137473f8e7e 0x33061468cc09b43)) (q (w 0x11ca378c6f104dd 0xffc2804da5883a 0xddc4434407880e 0x974133806a9b4f) (w 0x13fc0198d549b5b 0x9943164d558a06 0x36740188d4a9b5f 0x36ce1b48bae9b63)))))))) (q (q (q (q (q (q (q (w 0x36d61e38ac5121d 0x152a6dbc28b1aad 0x2ea26dcc1370af2 0x136c2a54dbb842e) (w 0x3562263cc69098e 0x85c5e74dbd88f2 0xd340f18bb0979f 0x36fe58b86f704de)) (q (w 0x152c2a784531771 0x78c6014dc18c06 0x370e13480129807 0x39609080e502c9) (w 0x181a090c66f18a5 0x2592225c5ff0896 0x371e4ad8dc58d1a 0x37264e0868d1405))) (q (q (w 0x372e042808f1029 0x372c44e80811049 0x373e34789189b9b 0x1a3c4d44dd192ca) (w 0x1a3c4ef4dd3923e 0xf642314dd5924a 0x3766241863a9baf 0x376e497868f1405)) (q (w 0x11fc531ca630b35 0x377e1be887c9bbb 0x3786494868f13d9 0x1a346f1c68f1241) (w 0x26f4348892a9bcb 0x46c4434de79bca 0x2dc26f4c94d115a 0x1a444da4deb81f6)))) (q (q (q (w 0x2c6c4e34ded9246 0x2e761468b9c9637 0x224c6f7c68f1151 0x282434789349be3) (w 0x37d623f84609be7 0x26da6fbc68d1351 0x36bc1b24df98d1a 0x1ab26d7c44b0bfe)) (q (w 0x225a6fdc403080a 0x1d0a6fec959011e 0x1e3a111c2230dd6 0x37fe4fb8013001a) (w 0x251c009800d117d 0x380e0a583669c03 0x340e181c104fd 0x33d2702c1e10026))) (q (q (w 0x33d6140827f00be 0xd92700c0171c01 0x2bdc67a4e07828e 0x381600b8e049c13) (w 0x8a4704ce0906c9 0x3400987829c17 0x229e4538017114e 0x3400980171185)) (q (w 0x7d418b4e0d92c6 0x19644c18ac09c1f 0x384e05588c29c23 0x385605280ab03a5) (w 0x230a709c0a51c25 0x256a70bc143028e 0xd821ecc96507b2 0x83413f4e1985e2))))) (q (q (q (q (w 0x136c2624e1b8426 0x30a4058842e9c3b 0x8b43854e1f8a9e 0x2f541b24e21850a) (w 0xba470c4e238452 0x84c106827c9c33 0x120424589ac9c4b 0x155c2ac888c9c4f)) (q (w 0x38ae3f5863a9c53 0x38b60db85230689 0x38be44585171075 0x38c64eb851710a5) (w 0x195a719c2e9062d 0x118271ac4ff0d52 0x104422f4e3796ae 0x38ee20884609c73))) (q (q (w 0x34ca71ec4c11ac1 0x10ba71fcbf1006a 0x61a720c54f1852 0x387c6334e438156) (w 0x2f6472181c3097e 0x319e11b82350296 0x14dc1e98ce90f65 0x387e2ab8c5099d3)) (q (w 0x2dd225bc4b707a1 0xd92722c0930132 0x15cc0bc4e478296 0x21ec2b489d89c93) (w 0x18c5f34e299c52 0x39361c383609c97 0x28ea727c20d0505 0x8dc3034a3b846e)))) (q (q (q (w 0x334e32f8cd29ca3 0x16361e383c90b19 0x196a5c6ce291719 0x22aa729ca6901be) (w 0x145c6314e558c16 0x15ee0f8857a9caf 0x152a72cc09b04f9 0x17f272dc42b027e)) (q (w 0xea72ec5ff00d2 0x128a010c3f90042 0x1e0a01dc4a1078e 0x902250c097013a) (w 0x386c251c28300c2 0x397e109820d03aa 0x22a2730c5d70c6d 0x48c6af4e638d0e))) (q (q (w 0x399e03381509ccb 0x22a2734c4110a79 0xd42735c89f0d1a 0x29b43af8271009a) (w 0x8742f94e6d843a 0x39c62ab88a09cdf 0xc42577caef04e5 0xf342164e739c22)) (q (w 0x39de3698dae9ceb 0x11ca0adc06702b5 0x28c2394e79884a 0xda73ec49b1cf7) (w 0x215273fc0ab03ea 0x279a288c50b0a22 0x144628888610a1a 0x3a064db851710a1)))))) (q (q (q (q (q (w 0x194c741c0e105a5 0x3a044e24e8585de 0x104450845118a22 0x213c286899e9d03) (w 0x3a265ba8ae09d0f 0xc4405280e116e9 0x3a2e0c38e4309fe 0x2b22746c06104fd)) (q (w 0x3a341414ac98472 0x3a3e34088a89d1b 0x61c0a381431d11 0xf1c2188a2e9d23) (w 0x15442a48b8c9d27 0x1ccc00181ec9d2b 0x178c3e787d10e72 0x247a001c5b70406))) (q (q (w 0x180a74bc92f08fe 0xab42564e99842e 0x114430142a98552 0x12b6047891e855b) (w 0x1c22576c36f15d9 0x9842d645218a42 0x1e602e80788b5b 0x35da108c5bf0421)) (q (w 0xee447b47098146 0x86100802091ef 0x128253bc3bb14ed 0x5c44d44a18142) (w 0x2a1e0078a869137 0x305a394c3950e51 0x2c3c61b4c17801e 0x32565bc8c94986f)))) (q (q (q (w 0x1fd23cfc3b30f3d 0xec43c547f58b76 0x208e5ec88228f17 0xfaa111c1bb0445) (w 0x16e467d43eb878e 0x7a60dc81e899f7 0x10b26bbc1131c59 0x38b62fe85ff00d2)) (q (w 0x394a44dc1e11135 0xddc3264e53859a 0x35160588d448c9b 0x242083c123020d) (w 0x3802373c6e70e06 0x19f432c4703928e 0x7d46a54e019306 0x2400581509d37))) (q (q (w 0x3a7e1be8d689d3b 0x61c66bc00919ad 0x3a8e2128d989d43 0x3a964d984811071) (w 0x9fc746825d0481 0x3aa62538d609d4f 0x2f7a755c3e90a01 0x3abe3de8ead9642)) (q (w 0x2d9a758c18f10e1 0x35166a28e939d26 0x33d2759c13712b9 0x175c50e4eb580ca) (w 0x19542d84eb79412 0x17f4034823c9d73 0x1f542f14ebb8bfe 0xc540fa81c08fab))))) (q (q (q (q (w 0x20ac24189a29d7b 0x17fc225862c9d7f 0x3b0e00b8d8c9d83 0x3400980170fc9) (w 0x10a43714ec593f6 0x34dc5a44ec78012 0x318a764c4951d7a 0x2d045704ecb8c16)) (q (w 0x104429f4ecd801e 0x341457d86b69d9f 0x3b4e05180c29da3 0x76c5c188d906c5) (w 0xb2470843818702 0x1f6e3ed85f691b3 0xb245c1c7ff1c01 0x1f863f080bc9dab))) (q (q (w 0x340098017038d 0xaec44d4ed78b7a 0x3b6e00b81c09db3 0x19ea76ec1e10026) (w 0x1984509467b89ba 0x1cc43b44661942e 0x179420288b49dbf 0xee41e18d3c880b)) (q (w 0x12f432b48b5877a 0x3abe7578c909a7b 0x3e43764ee18ad2 0x181a772c7851dc7) (w 0x2ecc5f44ee78852 0xa9c1404bb397be 0xd941c48ed89dd3 0xaec1af4eeb86ce)))) (q (q (q (w 0x26c142435f870a 0x3bb62d886048137 0xc42777c2c906c1 0x3bce0f98ef19db2) (w 0x2fca77acd850f09 0x13fc2818b4107fa 0x3bde018831497e7 0x3be61b3805f17a9)) (q (w 0xd821afc13d06bd 0x9842ff4ef99df2 0x28e44544efb9d82 0x22a436b8a389dfb) (w 0x14ec66986b69473 0x3bfe0a68cf499a7 0x386e70c8e1b1dad 0x3c06198833b1dad))) (q (q (w 0x314a781c38706c5 0x1a45f342f985f2 0x5c4204f0580ca 0x216400688590026) (w 0x13de27b818290b3 0x2d845c485c91bb1 0x120c55a812d0e4e 0x8a457b4f078106)) (q (w 0x5c00681c29e13 0xccc76b8e009e17 0x344644f0d866e 0x269e4d380170026) (w 0x3c3e3c3868f1175 0x21ea788c687139d 0x3c4e0c08ab50236 0x26f278ac6871291))))))) (q (q (q (q (q (q (w 0x272278bc9c30d0e 0x118a78cc9a30822 0x1a1c5004f1b8ba2 0x3c7e2088c309e3b) (w 0x2812790c68f0f0d 0x26ba791c6890d1a 0x1a3c5024f25810a 0x36a66d48f278d16)) (q (w 0x216a794c68f1379 0x1a3c4e74f2b8d1e 0x1a1c345892a9e5b 0x5c00688d49e5f) (w 0x1a2c4994f318026 0x1a144984f339432 0x279a799cf330cfe 0x4b44324f358cfe))) (q (q (w 0x2a8455a4f378246 0x27747984aa184e2 0x2cbe59782709e63 0x4c00b800d0f0d) (w 0x5c6ff4f3993da 0x3cee20585f49bff 0x2ad279ec0811541 0x87479e4f3f8102)) (q (w 0x30a45f985489e83 0x100c50f4f43897a 0x23c23243fb87f6 0x9bc0278d7a943f) (w 0x1b042a24f4584e6 0x12f4782842b0c06 0x181c75c83669e8f 0x3ae6634814f0476)))) (q (q (q (w 0x130c1b385fb1859 0x314a7a4c14d11fa 0x196a7a5c8d90d4e 0x138c5604f4d8d4e) (w 0x341c5f88a909e9f 0xa341ce4f51897a 0x3d5618e839a9ea7 0x18f62ff863d1df5)) (q (w 0x89258fcefb163d 0x8961a6834f00a6 0x178a22bc4570c59 0x268a101c5cb0406) (w 0x23c56b4f57811e 0x3d6e04781829eb3 0x3d76145808116e1 0xadc33587590fed))) (q (q (w 0x1a444e1475985ba 0x15c6e14f5f8d16 0x28844b4405780c2 0x31e455f4dc397ba) (w 0x3d863058e6e98f3 0xef41dd83c51929 0xdf42af8ed09ec7 0x3d96164865a9da3)) (q (w 0x301a7b3c0e109fd 0x310429e4c0783b6 0x3dae6ab89c69ed3 0x6020f8c1f10505) (w 0x173c5da4f6d8102 0xb2449f8371069a 0x25c2394bb58566 0x196435383109edf))))) (q (q (q (q (w 0x1b2c4e385a9176a 0x256c36989c1051a 0x181c4df4bb58dae 0x102c2d482170bde) (w 0x3dc45da8de29ee3 0x267c1f58cf2976b 0x27044bb847908fe 0x17f4212899e87d7)) (q (w 0x3dc62b0877e9bc7 0x330a7b9c4251369 0x18f47044cc386f2 0xda41b8893f046e) (w 0x3bc27bac6af12ee 0x39741188ae118e2 0x3bc65c289bb0bfe 0x382269fc4851a7d))) (q (q (w 0x17fc760863d04ca 0x85c79d4f77846e 0x3cee051828108e6 0x1f0a7bccd850fed) (w 0x26d43bf85570996 0x18ec69f83eb090e 0x270c0df85c50f92 0x26e44ba83710d0e)) (q (w 0x256c36a89b70b52 0x270436589c70dae 0x2c844df8a310da6 0x1f0e3b98b890ede) (w 0x9bc027c04f044d 0x18e42e382730c2e 0x30b449045c78c76 0x155c29b868f094e)))) (q (q (q (w 0x1d142e383eb136a 0x190c5da81bf0f96 0x24fc7bb890116fe 0x29b457e8b890f86) (w 0x16a44bb876d0ee6 0x1b2c4e386d5136e 0x26fc51886d31382 0x171e6248f7287d7)) (q (w 0x1a3c5bf8a971241 0xe7c18c8f6b127e 0x1b2c36b895b07d6 0x1446f143eb9462) (w 0x155c3048631136a 0xb7435b80518d6a 0x1df43a28d85044a 0x173469f87c90f96))) (q (q (w 0x2c845c481bf0b8a 0x1dcc3af8b570d0e 0x232c4dc876d0ede 0x3dd414986d5136e) (w 0xa344808f77127e 0x1b5c4ad89c107d6 0x25dc2d489bf0da6 0x1f0e51886cb138e)) (q (w 0x200c69f805102b9 0x1d8c3af8b890f2e 0x361416b82e3044a 0x1f243e5877d0e8a) (w 0x1a1c2e285cd037e 0x3ddc49f87c30736 0xa3414989011eea 0x232c4dc89bf07d6)))))) (q (q (q (q (q (w 0x1b544db85a912ee 0x1b2c4e386d712b6 0x14651886d31382 0x24fa0dfc76d1aad) (w 0xe7c18c8d57152e 0x248431b87f114b2 0x1b5c4ad868f0b8a 0x270436589c70c16)) (q (w 0x16ac4e18a310da6 0xb8c3fa422580a2 0x1ad41cd85650ac2 0x1e121f5c60b17be) (w 0x3cea3a2c5650ac2 0x316c31a899f08f2 0x1db43b98b951712 0x3de4335477d8c16))) (q (q (w 0x166435a856105c6 0x1fbc3f48ae71642 0x2e5479d47c38c6a 0x11fc1f5899f1006) (w 0xe6c3e18479090e 0x182c46589b912ea 0x240414e88270efa 0x2a5a1f5c287051a)) (q (w 0xdc449f877d9e96 0x1a3c2e2892107d6 0x1442d589c3044a 0x1b544db86930b52) (w 0x1b2c4e386d712b6 0x14651886d31382 0x181a112c65f177d 0x13c13945ab8856)))) (q (q (q (w 0x236454b404f84de 0x1f262b28f708f87 0x7b2028c0511379 0x1f2e1378271004a) (w 0xb0609c82c106c5 0x121c31a83f70b35 0x2b8410b8ee6976b 0x195c15980e1069a)) (q (w 0x1f243594bbf8cb2 0xc3c0f788cc9a7f 0xacc32c86a70ce6 0x378e10b822d069a) (w 0x1ad44cf865f177d 0x1ec20586091bea 0x2c7c14086070bfe 0x26f45bf8de30c7a))) (q (q (w 0x1dbc3af8b571642 0x3dd449f839d0eda 0x271c31789771eee 0x2efe36a89b70d96) (w 0x15942b0847f0825 0x315402a84138aae 0x30f42f98bdf17d2 0x1dcc5ca8b211712)) (q (w 0xdc46ab81bf0ede 0x8d477c4ee78c16 0x24fc3be8b7e9df3 0x2efc4df89bd1dce) (w 0x1b5436589b7138e 0x28c402889b912ea 0x3ca44904bbf92b6 0x2fa45da84129dcf))))) (q (q (q (q (w 0x2b9c02a841397be 0x30f42f98b211712 0x2e543b787730eea 0x25d41b881bf1aae) (w 0x1b544db80511372 0x6fe36589c70c16 0x2c845c48ae70825 0xe743b787730eea)) (q (w 0x199c66344138c16 0x1ad456186370436 0x2c845c485f31a36 0x1db43b78773172a) (w 0x182c1b88abf18f2 0x2afe5df8ee68ccf 0x23c0968f73133d 0x45c03d8187113e))) (q (q (w 0x2efe1b88291175e 0x133c32280d70f3d 0x155c62485370d6e 0x11fc4cf8425136a) (w 0x2bf420589b9090e 0x31e63b78b210eda 0x1dea663c5cb1379 0x14dc02680d7099a)) (q (w 0x10942cb89b51892 0x11fc63c899f0d62 0x94663863b090e 0x2e24573826f04e2) (w 0x1dcc3ba8a6d15fa 0x232c4dc89750eda 0x102c2ff82170c2a 0x2dfa012c6090bfa)))) (q (q (q (w 0x9bc3e581e31a82 0x33ea026c2fd14da 0x1eec2cb85150a26 0xc943748739009a) (w 0xde43588ef110a2 0x941cf839d0632 0x17f410b8bbf127e 0x25d430486170bfe)) (q (w 0x26dc48088cb1372 0x19143fa40258daa 0x14dc1bc86b3099e 0x26d42058c790aae) (w 0x85c03d8e790c0e 0x11fc1378273133e 0x2ed46638479090a 0x2e2457386370c72))) (w 0x1dd45368afd1642 0x25d43b6876f0ee6 0x1af 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,12215115830),(16,1188999232510689289),(18,2776762680197000032994554627876383130923835440),(19,827042477460455760500823244872),(21,1058448728715903115),(29,1080987069898670224),(33,109412682498185),(36,1843382),(37,37783101309046965024546833),(38,68627358840714616415199425797950881832),(39,747805852612901954708832616486),(40,14362107990),(43,584376614251204040031361687691),(54,936862535503962251),(60,111611974123661),(62,819690869933613073),(63,37782510941179012280967216),(77,788223404419457159),(91,37782916774043986845720624),(92,4464548965583463874585),(98,12323397936960361848846),(107,29323997244162886225694515095784918210529928282159),(114,85837127803408787347546131),(117,123615100291544634567647238),(129,5801442612927300169785577878724622),(131,7159938205905548295122350609023005),(143,15237983500606471004174),(144,9335174031210079281335),(170,981886983952629915),(171,8412728724089973891266),(173,8043694749126906568850),(174,14020966716625669070901),(223,616558821264914852662460506160),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,124804368777350),(230,14905419600110310195234),(231,873791246241448070),(232,873793445264703622),(233,873797843311214726),(240,107214464712872),(244,2089335797133173826439968242941962),(245,10846928735012546469894),(246,10847144912192706764806),(248,792729753027199111),(251,95668787273862),(252,100066833784966),(257,1621361843598065703),(264,131957033336999),(266,7933032294136094507143),(273,163425616307353245215308726278),(274,133605830336563),(275,10994736881380184383498),(281,1425454),(286,837765199746654346),(287,1053937981860438159),(288,1053944578930204810),(295,25942769225122153660684405521167855167062856146970),(328,4611978784841981575194),(331,932341891634380945),(340,7121262966551994310710),(342,1058460825156141226),(346,11585073225236054728730),(347,11289920813158069854226),(348,11289920815357093109778),(352,846779546430840979),(359,837769598330101906),(360,1089971177462849682),(361,1089973376486105234),(368,15237983500607276408858),(370,517249969341432039186687935647780430217282),(371,122407096840658888262115334),(380,73450582312183786861117594),(381,8412728729037172129949),(389,480377561656164984347566645382),(420,11584965138294637936671),(425,29319808829428677921341469),(431,6899906541816393212043),(448,70729281732942006387622062),(464,1441187618846318617),(479,14794739153262386675778),(492,963875878675734592),(493,16617114724944771795730637837180223498),(495,12027664488512367419398),(496,7933045760948538302478),(500,113263121064070),(501,2386349897366969556651399407992823692527108145),(504,1058448728716075162),(509,1094495120404390089),(514,1080992017566744744),(515,15638126793),(518,1058459725644292241),(521,170159960976375138586196315947073758691338),(522,12175328513094859710474),(523,12175328519691929477130),(534,981897982156300426),(535,1053955576194228362),(536,1053962173263995018),(537,1053962173398212746),(546,102816485294234),(549,129207784546474),(555,1135039063398908045),(586,113812541137055),(587,1085485721589465289),(592,932325396946477086),(593,70729023428980979902275750),(598,7600878243190485016591),(600,12470512451469814947858),(603,68916704768357243050016915),(610,981902380739747986),(611,599229175598864247485581377675),(612,1089990970819895442),(618,133605831155925),(635,1288077326948753422),(648,1117015867252736089),(656,68917073748282960992985282),(660,8412692696941886718105),(662,9187505488733100589209),(663,1026942225639678146),(678,8670960626972128403595),(693,1013430327111753930),(694,1058469622188753101),(696,9335079443522806939842),(697,8412710713539151020189),(701,792729753027223687),(702,71031845175179849388621963),(704,9335079443521531822237),(708,1135030266232520860),(709,3023201),(710,1135028616763613340),(718,309519165923789313520106602544),(722,1058449279075868826),(723,123708951281806),(725,1058470171944239243),(726,130307833077937),(727,309514329630138468605683425297),(728,1982691),(739,57493877713855375860888194889378512922),(751,1085463729074946190),(752,14020088505352482938909),(753,13282196222757367775272),(754,131957033337000),(755,136355079848104),(768,8670987641972487217325),(780,819751350858530950),(781,2515288693821595292415957181939756),(787,8892375592454766067885),(788,1135039063399415980),(789,1058442130840871051),(790,1135039063399170220),(798,1135036313881682090),(806,4612203982417885093917),(808,1139545412208287850),(816,9298249016208954138736),(819,1393961290351269586469455073771754191682142242),(820,4237577169922119083631047376055497164277121058),(821,13724918087124272185396),(822,13724936101522781667380),(826,1139544311555875029),(827,1139544311555596466),(828,136355885244595),(829,1135041812513841332),(830,1135043461982617780),(848,282280555164959807612756787240),(880,14351864145614343323654),(881,963884133267914886),(882,14499438098204019736582),(883,1582191371073917348503010435743750),(884,14315123789751604543522),(885,14942159955973048975366),(886,15089733908562725388294),(887,15089887040847405711394),(888,1445681871819456550),(889,3023169),(890,3514655),(891,3547451),(892,37782916774058281973399612),(894,3318025),(895,3350797),(896,3186959),(897,837768498281513018),(898,3514641),(899,3547409),(900,932325396946477102),(901,8633913992245169733770),(902,3186967),(905,3449113),(906,3547417),(909,3416349),(910,3514653),(911,3547421),(912,981886980193509403),(916,67707852753721205614714937),(917,3547423),(918,14499591230488700059682),(919,2150183021712667094620374800023562),(920,14794739135668052885538),(921,14499591248083033849922),(922,3187015),(923,120960977551507),(924,3186983),(927,11031603344631304355874),(928,454634856505781752285016908601761049657410),(930,123315045737123898500644930),(931,1058466873409683663),(934,3481903),(936,34155991687194967395319822),(937,282280554095039643588122443794),(940,36272091640008663909163026),(941,3383607),(943,3383611),(944,1364623676401860634),(947,3121467),(949,80273610948675),(955,4169432579004432842800),(956,14647165200672710262850),(957,2028448957264014187361744988487686),(958,1135040711928275127),(959,14942313105852063088706),(960,80273610948709),(961,711649014735487006),(962,15052993570294320398402),(963,80273610948710),(965,262473514573395310948597170186),(967,1089951383434608754),(969,136901479940249),(971,3481935),(972,3514703),(975,282280555275775397087943393298),(978,2892119),(979,3449175),(983,2842945),(984,2842911),(986,3514715),(988,1080944184179867760),(993,9298276039463032807607),(994,702641815480746012),(996,122408351372412926619615298),(998,3383655),(1002,2434149150677748454006948261855266),(1003,34156139382775536758947882),(1004,3416427),(1005,1562807901146923050),(1008,13614057440757258764296),(1009,70730204160228680669446282),(1010,1116972981198831736),(1013,202866405638224),(1014,37783101309060161311834191),(1018,297140974714950986839901093940),(1020,1053922586415644778),(1021,2892063),(1022,125903880405126),(1023,1917155),(1024,136355885326525),(1026,1094495670428213395),(1027,2842959),(1031,1121529911972389045),(1035,11585118278274758623261),(1036,1058459725644046478),(1041,8412701700842472407194),(1056,684627416971264024),(1057,8966176086144348250251),(1062,37783211994004011390222362),(1068,810742502202212376),(1076,95668787273865),(1077,1089990971155439762),(1095,100617260490887),(1096,1058460275534569670),(1101,1026919683100868776),(1107,810742502202261534),(1114,1135039063264878779),(1115,133602945056915),(1117,819735405792378934),(1119,837749804301860922),(1121,864771402066083904),(1122,1441187618846343197),(1123,6899902026121131114550),(1124,927821796849270862),(1126,963869287847886934),(1128,981864992377716826),(1130,1008886590141939808),(1132,76171477315281164759933111),(1133,116010759078035),(1135,8633918497494601515146),(1137,109411771653769707727052827),(1139,4169450593402942357552),(1141,12349530151),(1143,133605831188693),(1145,1135006073687965820),(1147,1026942225639629000),(1148,1058460275534053515),(1150,1094495119531794579),(1151,74961665934849711505924253),(1154,8744783628215627874498),(1155,8892357580805304344770),(1156,1094477526070575238),(1157,194068164837424),(1158,133605160050835),(1159,70730204196260227071967433),(1162,1589832797848731696),(1213,707150362641645626),(1217,133605831123122),(1218,2951834876848101343246),(1235,927840490828922958),(1295,12322780866295170981919),(1296,864786795631353905),(1297,12322934001327489499206),(1298,9039999089588817035447),(1299,16107118704),(1300,16644964464),(1301,1441220604597854264),(1302,2031798),(1303,113813011112078),(1304,2031830),(1305,118761685901513),(1306,136355548889191),(1307,911181903773496907051444265040),(1308,12953305118),(1309,71032730812578761746538634),(1310,11142049619144025038865),(1311,3383583),(1312,2629919),(1313,1117015863091576921),(1314,594278926414552331282430550159),(1315,157784281153584),(1316,9150666047626010296409),(1317,1288079525166702614),(1318,86447346669393529881427990),(1319,10201538584),(1320,16644833376),(1321,6420237140058287759494),(1322,1094477525197996179),(1323,932357836364963985),(1324,3547457),(1325,626471110756047173243622719682),(1326,157784281120816),(1327,3579064711049407315982),(1328,3449209),(1329,3579064711052628934670),(1330,8264979067335235330075),(1331,9150593986187708997784),(1332,1094478076094660755),(1333,1080943082252017745),(1334,3383599),(1335,8855148803293056737310),(1336,133606032556210),(1337,2028448957264014187371642338213922),(1338,2072758),(1339,1026942225236975816),(1340,12282380345),(1341,3579064711049407315990),(1342,15033376864),(1343,15704465514),(1344,16644915306),(1345,1094495670428688586),(1346,1026940026280878283),(1347,1026938926433157255),(1348,3023183),(1349,8412670175645416308881),(1350,133603012305043),(1351,2515288693821595256373964144181282),(1352,1058448728514674830),(1353,11142297321521979711530),(1354,1441214007528063023),(1355,133603213639863),(1356,101167352111239),(1357,74055672631994579234283722),(1358,309519165923712734181814820878),(1359,8855419025868775497821),(1360,27505239328232134907518990),(1361,16644522042),(1362,136355548889175),(1363,12282380327),(1364,12482961466),(1365,1585329197751664657),(1366,12885893184),(1367,16644571200),(1368,16980115520),(1369,1753209),(1370,1288079525166702606),(1371,11142315338119512449038),(1372,8965991420966902775942),(1373,14630723674),(1374,133605831139541),(1375,68312204879477439365562416),(1376,1135043461982617785),(1377,14020088512500382261301),(1378,14430118089),(1379,109413085282471),(1380,1062978716488294539),(1381,1085496714558021771),(1382,166578092195854),(1383,837771247731761298),(1384,2398346977998698528794),(1385,7490080713748104462364),(1386,1445681871819423758),(1387,1771099121151404851214),(1388,1139547611231568050),(1389,2398346971950243561486),(1390,3121505),(1391,209463475404880),(1392,963850593868234838),(1393,601707171482019217629267410998),(1394,1121529913046163637),(1395,3514721),(1396,2892097),(1397,176478126571600),(1398,29319845686888028321480733),(1399,1508732266602610702),(1400,24181431293134594952708110),(1401,157786428899408),(1402,3121473),(1403,103366643761299),(1404,3579082729848245289008),(1405,3121499),(1406,3383643),(1407,2892123),(1408,2842939),(1409,3416379),(1410,2580767),(1411,1134987379708313724),(1412,1139531116141191322),(1413,878304192523108507),(1414,12765561280205473407007),(1415,14765744323),(1416,1414228693312036890),(1417,101716503879814),(1418,136353267761230),(1419,3547439),(1420,792729753295634571),(1421,138552827887740),(1422,76472970792326687528386754),(1423,76171182131347187582713991),(1424,3416445),(1425,136901480038553),(1426,14315123807345938333762),(1427,136351656951838),(1428,16309330098),(1429,103366643826827),(1430,842270997189091467),(1431,1589797059895312398),(1432,1589797059895279630),(1433,120409073901710),(1434,120411020517523),(1435,7084265876919165763648),(1436,873798942822842502),(1437,1058448728581857446),(1438,96217939001483),(1439,102816082550923),(1440,1761475),(1441,3579064711052628901902),(1442,1062978718233223343),(1443,1288079523287638030),(1444,113811198828698),(1445,136352328237120),(1446,136354475720800),(1447,123157516910679),(1448,1715924790516842576),(1449,1139547611231699122),(1450,2398346971951317434382),(1451,3383631),(1452,1121514518004293798),(1453,3416411),(1454,968388282987126926),(1455,2744607),(1456,2951834874649078087697),(1457,2951834874649078054926),(1458,62871780463815627174445190),(1459,117661167575174),(1460,990912328639307915),(1461,1134992872366907451),(1462,837755299443515453),(1463,8929061886975671803965),(1464,2398328957551734079502),(1465,4169432588351825117201),(1466,968374534997622918),(1467,116560246309013),(1468,16309330130),(1469,842269899086741643),(1470,932347939015483531),(1471,16242098279),(1472,837756402579324955),(1473,9298276039463569621170),(1474,102816686727315),(1475,72543814295617704243101838),(1476,3481969),(1477,1914091971019407408),(1478,1135030266030686301),(1479,129206173802669),(1480,1135039063399211180),(1481,1080987070167130256),(1482,3383659),(1483,309519165923789295375412863002),(1484,1441187618644942865),(1485,2398328957552807952398),(1486,1661890389269217327),(1487,209461327659064),(1488,102816753819802),(1489,226503757889592),(1490,2398346977999235465242),(1491,133603213631654),(1492,129206173646957),(1493,2170465435547780508135207559380998),(1494,11142315338119445266446),(1495,2398346971951317467150),(1496,101167352037427),(1497,37783101309053563100954672),(1498,13578388967448719925321),(1499,1053944579265749130),(1500,9298167940976341516444),(1501,1116976274834137143),(1502,9150422825756194070571),(1504,129207784136843),(1505,129207783759915),(1506,1711498158918238268),(1507,1058466322848465038),(1508,129207784038539),(1509,1139543212648317098),(1510,1058448728581857422),(1511,1360181105307025455),(1512,990912328639144083),(1513,3481963),(1514,103915594293390),(1515,96218677321870),(1516,14698438810),(1517,2434178864865468816020628893401122),(1518,1080943079768596527),(1519,14020088508102268911676),(1520,11585384041230375542810),(1521,8412728725739308441804),(1522,123709488226505),(1523,1094495120404332698),(1524,13577366650333239574576),(1525,66499000721098271890817167),(1526,7933036814230610911367),(1527,7084252354570109820987),(1528,118211594215559),(1529,1026942225505468620),(1530,1026942225505468625),(1531,936862535503962271),(1532,968388282986668167),(1533,792729752087675019),(1534,8855301946026721869968),(1535,8412728726839155589314),(1536,118211594543239),(1537,12281339943),(1538,15101255878),(1539,1116998273120706712),(1540,7084387452663326171179),(1541,73449401725068866288173190),(1542,76472970792326687394119834),(1543,100617260744838),(1544,1094477526070542490),(1545,100617193595046),(1546,133605361385687),(1547,8412683683694915035271),(1548,2914918868503522131982),(1549,1094498968963555482),(1550,1058466322915647686),(1551,14430126281),(1552,6715263390866586460175),(1553,8154384215269987958920),(1554,3579082729845963309078),(1555,1058466873409683661),(1556,120410617782426),(1557,1288077324264357913),(1558,1094498968359362743),(1559,101167352160403),(1560,3394610777814538117142),(1561,1292566082363932698),(1562,136904298914002),(1563,8634067138824709456076),(1564,1441220604597829661),(1565,986391685037965471),(1566,13356005721448725102666),(1567,309519165923789313520106438673),(1568,1562782060006162458),(1569,134702725243050),(1570,3579064710499651502097),(1571,1288061931101593622),(1572,12765709902292852490266),(1573,9335146991469098057834),(1574,114363102093451),(1575,3579082731499056414794),(1576,3579082731499056414746),(1577,1099011914909311159),(1578,13577312604388663763017),(1579,1562811199614845007),(1580,3579064711052628934726),(1581,111225787599529900205940815),(1582,13577312604388730871887),(1583,14430126169),(1584,8966176068551893532811),(1585,4169450602750334599185),(1586,1121529913046393045),(1587,8080642281020750913695),(1588,986403780672577675),(1589,1558330689396105298),(1590,228704928890968),(1591,209463475404888),(1592,100616656593031),(1593,2974049),(1594,136903627808978),(1595,1585320400987488281),(1596,436961609539799465611248144405375297880124),(1597,4612172457769041354808),(1598,193528073035868),(1599,15201049472919740883036),(1600,73450914385104509913620614),(1601,190771777732688),(1602,194065882890262),(1603,4612122915974116999197),(1604,113813011087441),(1605,114363102478471),(1606,1292583126337929242),(1607,1121529913046130869),(1608,1585329197751697487),(1609,13577312604388260962352),(1610,9298276039463033012434),(1611,194065882890254),(1612,29319845736436971480768543),(1613,109413756493959),(1614,1058466323519676623),(1615,4169432588351825379376),(1616,226505905635416),(1617,4612172460518827057181),(1618,37783396483989137116569680),(1619,14020088512500382269497),(1620,936862535235461255),(1621,37783101295536166142435376),(1622,1121529911972372658),(1623,129758143275051),(1624,3579082725451138416654),(1625,193528878342224),(1626,1589803657770450970),(1627,851278747542053002),(1628,1418702609883824188),(1629,1288072926217846801),(1630,109413689344135),(1631,9298023808193931870364),(1632,11806425149669825175577),(1633,123617277192009961460531234),(1634,4612172457219889520669),(1635,117654791307303),(1636,1914091971287842864),(1637,9003105606939157643476),(1638,133597307232307),(1639,2312442300053332916468614301057042),(1640,12765561280206010277917),(1641,7708172377343631389729685710012442),(1642,134156726722611),(1643,981886983818403975),(1644,4169319985712931749905),(1645,157239759593498),(1646,227058747957274),(1647,12281389107),(1648,4612208486017445355549),(1649,309519165923766794971811274812),(1650,3394610782210705539094),(1651,9298023808193931911324),(1652,60147454136610015368790030),(1653,1715907196183052336),(1654,2398346976348290105366),(1655,34156139369251542462447686),(1656,9298240006267967611082),(1657,76171182131347190535807180),(1658,7158129430352400441490),(1659,2271899778577775247328590166507564),(1660,1058466873409659034),(1662,104575478007447634317598735),(1663,12802603387139589029917),(1664,1094478076094898330),(1665,14497275987),(1666,12765709898993713274909),(1667,118211594018951),(1668,12766097217358431739983),(1669,1878069771875745884),(1670,14020088509751939129436),(1671,1288059732078313497),(1672,1558361475721682970),(1673,1094498968963268755),(1674,235851754471512),(1675,1139544311555612853),(1676,1585329197751664719),(1678,4612208489316651565116),(1679,176478126571608),(1680,3579082729848245289016),(1681,8966104026352293486731),(1682,1058466873409224843),(1683,65289816507437976481112200),(1684,29319845722916825340444701),(1685,1135043461982617789),(1686,1585335794821431325),(1687,3579082725447916797974),(1688,846779545692643467),(1689,8929206034605851328658),(1690,73450176443267473141342355),(1691,101167351947411),(1692,777500098112323837167787278395),(1693,136901412487222),(1694,1099011914909573335),(1695,8215316761691995404733564278341698),(1696,1094477526137757862),(1697,8966135548799832473746),(1698,4746623653796788394650044915073158),(1699,8670987639222433071242),(1700,118761685852295),(1701,1089973376687325330),(1702,193528609906768),(1703,100953275899622720008749135),(1704,9187505488733838868674),(1705,12987070831177098764368),(1706,118211594535055),(1707,1441220604597854256),(1708,114363101986891),(1709,827009236169938983353821290570),(1710,102816619479187),(1711,1418684466264162330),(1712,118211594535046),(1713,102816686727349),(1714,986406529719754886),(1715,1558361475654434842),(1716,4612208486566060326968),(1717,8966176069101918019757),(1718,1094498968963571890),(1719,1094498968963571893),(1720,37782510945688660229046298),(1721,130306826453197),(1722,118761685901447),(1723,537330963897042314827213799568),(1724,1103511116020621519),(1725,16616688737389691836617105506075492358),(1726,68916852301775236653883546),(1727,936862535503929483),(1728,1058470171206344843),(1729,8265136760399987286172),(1730,123616834470152191827386402),(1731,1012731670370424791560442249250),(1732,282280554205729115229634494482),(1733,73450582456316567458594962),(1734,7158124910807975280774),(1735,118211795869831),(1736,4612122915974116933661),(1737,8892389100502855794830),(1738,37782510941183410327478320),(1739,1135039063399309484),(1740,68916852324294334302339214),(1741,1974454),(1742,8929061901823105974406),(1743,12214526006),(1744,1950085030084952102),(1745,6715317473095985897526),(1746,936862535705018507),(1747,8855139785649448001595),(1748,1982646),(1749,9150404751430072582169),(1750,8744666513181148037259),(1751,76171182131347188388020378),(1752,8929061901823105974415),(1753,6973162020229423120398),(1754,1053962174002225353),(1755,11806479192865622056977),(1756,1139531115805270173),(1757,129206173147179),(1758,113808983597131),(1759,1072111691360620170398830813226),(1760,623992812456861762415530049690),(1761,8855301942176215605295),(1762,12885614656),(1763,14362869824),(1764,16107880560),(1765,711647911263723535),(1766,927828394320977935),(1767,105565330923584),(1768,12886392896),(1769,13825917006),(1770,15033876576),(1771,12322888959833724805134),(1772,13577312602188029493265),(1773,16107618416),(1774,4169401058206027431950),(1775,8264843975289668640829),(1776,1876150),(1777,3501555957786828385767977112555383699397902395),(1778,14362787943),(1779,1753270),(1780,8855274911783164182555),(1781,19647110851798349423779854),(1782,119861130215514),(1783,10603651102),(1784,12215107614),(1785,16912924796),(1786,12322934001327489499150),(1787,13825138766),(1788,123159664451680),(1789,1121530461661241528),(1790,7600923336362504347663),(1791,8929251051358054056050),(1792,9298276039463032750258),(1793,986391134678106271),(1794,8412526042313250930856),(1795,846779545692659851),(1796,7158183480145401471146),(1797,7158183480145401471149),(1798,864790096045736000),(1799,100617260753031),(1800,9298276039463032791218),(1801,7084337941660231131200),(1802,7158151948349799022735),(1803,7084391984856363483200),(1804,102816753819818),(1805,8375664084311025746090),(1806,995415378779332754),(1807,4612122917624928157722),(1808,6862977020473640075402),(1809,842269349196808334),(1810,833262149740863630),(1811,1080977166776803345),(1812,1135026963334570077),(1813,4169432588352093814832),(1814,8707921672962785788108),(1815,9150287705671201398812),(1816,9150566928848098377817),(1817,101717107974310),(1818,9187573047676051800249),(1819,1860030631871332366),(1820,12322906976431257542726),(1821,12322906976431257542670),(1822,1094492920776646790),(1823,8929206034602898112647),(1824,8634062630277010899082),(1825,96217939001479),(1826,7932924197847889485967),(1827,986391685037899935),(1828,4624931667823237017415489095368844),(1829,8966104026349072146571),(1830,1139513522210095274),(1831,833262699832221838),(1832,1058470170803527855),(1833,1099011912359174291),(1834,8633787863964255625246),(1835,36574175493945280184918033),(1836,6494042137350181625991),(1837,1058466873409249419),(1838,129758144512139),(1839,1053944579802652841),(1840,13577348635934797389872),(1841,10604142622),(1842,11621863147636018077725),(1843,7490215850328657715346),(1844,12765628834750780792858),(1845,14362591262),(1846,124825538748690652589318155),(1847,13355929156955920621615),(1848,8043492053604476100638),(1849,9298276039463032774834),(1850,981901830581215370),(1851,76171514172740515159949466),(1852,1058466322915647630),(1853,936862535503962257),(1854,1013423729169260689),(1855,7305734908138730094727),(1856,9298212923638247186507),(1857,1089987120784113843),(1858,134704335896755),(1859,7896134288640320413774),(1860,824239005419749462),(1861,65289927187904619036795034),(1862,96768768655499),(1863,10604191774),(1864,6899906529719886069846),(1865,579421832738865784024302960774),(1866,9298167934925336166493),(1867,8855364996965891448886),(1868,129758144315435),(1869,8929061901823173083271),(1870,837756402579759239),(1871,4612208486566060294173),(1872,8043618173089699971207),(1873,71032804604059206437519502),(1874,9298086833846011830353),(1875,8744810635517526139046),(1876,118211325509715),(1877,972895730838077574),(1878,15385147569556775731260),(1879,37783101309056312685486140),(1880,1013415479945461788),(1881,7084265882967285121088),(1882,7158129430351393734795),(1883,1135043453861634153),(1884,1058466322512830603),(1885,8707921672960638042284),(1886,7158165463547801387146),(1887,8265069165717538734161),(1888,9298240006267967209642),(1889,4624869764775942602002249773301894),(1890,1116991675178483832),(1891,1058463574068936843),(1892,7637780809464249835658),(1893,37783101309056312416796689),(1894,107212182732886),(1895,12765628834200420999194),(1896,37783211917454912755327005),(1897,62871780364736984255660168),(1898,76171477315285562806427828),(1899,124806650757288),(1900,8412557571359201657000),(1901,564559297457987292910505246854),(1902,8412526040113757872262),(1903,11695686131284848214050),(1904,37783101309056311812915229),(1905,1012654900665982928595003260938),(1906,136126905203972540193729921790144319471626),(1907,14362787926),(1908,1085463728873414798),(1909,68915671624569631903293594),(1910,1090000867967975594),(1911,1094478076094898346),(1913,68915671629080378624761991),(1914,18777373889419200718953653516160606242),(1915,101167351849095),(1916,842270998598623371),(1917,9298240006267967250602),(1918,16644292638),(1919,66195846802871445708161179),(1920,1121521114201645228),(1921,1139513522210095258),(1922,1094495120404078731),(1923,279805582076014257052965920785),(1924,846779546028318867),(1925,68915929865476964667949194),(1926,623995229164649726271867469996),(1927,100065357152390),(1928,14630674522),(1929,10552519480646496935950),(1930,12483190842),(1931,16242098262),(1932,8265123242997524987979),(1933,12322888955985366671374),(1934,15704416362),(1935,32342160285471893740576790),(1936,80273610948663),(1937,1982551),(1938,8929151935873978343439),(1939,1982519),(1940,14362001463),(1941,10200997912),(1942,14630469687),(1943,1491059),(1944,1008905284121591904),(1945,16644980918),(1946,136354475171936),(1947,711654509138894875),(1948,98967590600806),(1950,27505239328232134907518993),(1951,10551947470166701629457),(1952,32342123247851515010080785),(1953,1094500068475199642),(1954,3367548648892260790728930442054176270729756678),(1955,9335147005213799014539),(1956,73450914497694500866375827),(1957,9298253512116429856951),(1958,1121529911972405426),(1959,1135043461982658745),(1960,73450914497709894297575559),(1961,1441214007528095791),(1962,1441187618913443865),(1963,8265069139324829949967),(1964,2914801762269296582678),(1965,1288072927291629590),(1966,2398328957001978265617),(1967,16242098231),(1968,109412398870107956040917039),(1969,138555110088899),(1970,1099011913835569335),(1971,118761685672083),(1972,27808651491857247890653210),(1974,1288055334031802385),(1975,936862535503716491),(1979,76171182131347188857921711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c0a08c491369 0x1abc3038e770816 0x132322c6d5136e 0x9bc0ff86e90e72) (w 0x29b457e8645042e 0x13618c88cb1372 0x1dfc35984d30b2d 0x82424281cd0f92)) (q (w 0x200c5da86370c72 0x21e402687bb0fce 0xde41be837b127e 0x35c1cf839d1aae) (w 0x1a4c36a89b7004a 0x240446589b912ea 0x9655f895b1462 0x3b9a026c14119f1))) (q (q (w 0x3c5a012c9bf004a 0x85c20983691dde 0x25d461e85f300aa 0x24fc30580511372) (w 0x15636a89b7037e 0x2dfc06bc2171ddd 0xdec66387d504de 0x2ed4104836906f2)) (q (w 0x1f9c1cf839d0c6e 0x2e5452c8b1715ce 0x24fc02a87df0fba 0x1a4c36a89b7037e) (w 0x15630588cb1372 0x314c1648c431c01 0x3d842f9893f042e 0x6fe30586af00a2)))) (q (q (q (w 0x9bc1b480d7127d 0x1a7466386b50cce 0x1f9c40186370d2a 0x6fc3ef8b95162e) (w 0x1544e2867f1386 0x14446589b912ea 0x182c55f890112b6 0x28c2012cee7004a)) (q (w 0x9402ac9c70d96 0x26d40268878804b 0x1362a885570ad2 0x122c23a80a3104d) (w 0x8b478040d788f2 0x2a6c30186ad037f 0x15843a0899f084a 0x182430a85050aa2))) (q (q (w 0x26d42ea85d90b92 0x32ac31c859b0b32 0x26f44dc897500fe 0x1dd457387731712) (w 0x28c436a89b71aae 0x39ec4134645937e 0x11fc2458c79133e 0x1914333c479090a)) (q (w 0x1b544db83711aae 0x267a322c9bf1462 0x155c2b0804d0e82 0x16642ec85c90c2a) (w 0x26e44ba863b0c72 0x2b9c3338739937e 0xe743b987751712 0x24fc11b8eef06d2))))) (q (q (q (q (w 0x28c436a89b70c8a 0x26fc5ab85b1137a 0x45c2e346459202 0x171e20585fb06ca) (w 0x85c4cf84250c05 0x18542b0826f0e82 0x172c2ec85c90c12 0x32ac31c8599136a)) (q (w 0x29b44dc897500fe 0x1dcc5c489bf16ae 0x199e6ab877515ce 0x9cc0e381e3116d) (w 0x322c239807b012e 0x122c63c899f104e 0x199c23c848508fe 0x191453683711aae))) (q (q (w 0x1b544db89bd1242 0x26fc79485b11462 0x2e2457387388ccf 0x2a5a39cc7730eea) (w 0x180a3bfc39f0632 0x171a3e4c473179e 0x18243e48c7906d2 0x267c026859705ca)) (q (w 0x11e4242848708fe 0x1dd439c8b2115ce 0x199c49f877f0ede 0x28c455986d5136e) (w 0x19142d88643137a 0x2d5c53689b912ea 0x26fc794892115fa 0x136012895b00aa)))) (q (q (q (w 0xe6202ac4c317a1 0x1fa452c8b21194e 0x33ac35a45c78fe2 0x171c31b86950d3a) (w 0x19162f487fe8b8f 0x16c2026c025009a 0x24846ab893f0efe 0x3ca451886cb138e)) (q (w 0x1343b6802512b6 0x1365cf86b4804b 0xa0230dc4430c35 0x1ce65e486678472) (w 0x15a44da880510f1 0x16623bfc5510aae 0x1ae23e4c6b90c62 0x17fc57086090efe))) (q (q (w 0x1d7c5908de3163e 0x1b544db876d0ede 0x2b823e5c6cb138e 0xc6418a81f5151a) (w 0xdc439c87cb0736 0xc523e5c6cb138e 0x15f20dfc27f037e 0x4fc215809500e2)) (q (w 0x1dfc4da887915c2 0x1f222bec5570ad2 0x1dbc3ba8b2115ce 0x2b2454681c68f93) (w 0x174a428c6b90c12 0x267c31980d707a6 0x1f345738c910b32 0xc6442888031016)))))) (q (q (q (q (q (w 0x7d42be87c90736 0x24843e581bf03c6 0xdc44de868f16fe 0x209c143862f00a2) (w 0x1b2c4e389bf053a 0xa3448086d5136e 0x325a06bc95b004a 0x1dfc52a8599022e)) (q (w 0x227c0e385b108fe 0x28c04f8095133e 0xa0449081f500f6 0x3ddc11b8f2904fe) (w 0x26dc4e380d7127e 0x18bc4bb86d50d96 0x209c1468901050e 0x26fc4ad8025053a))) (q (q (w 0x2545bd40d79462 0x85c67a854a837f 0x30f42f989b50816 0x2e542a885570efe) (w 0xdc41cd876d0f92 0x1b2c4db89c70c16 0x26f45188b7f0daa 0x2404143805112ee)) (q (w 0x35c4ad8025051a 0x15f604a8b1880a3 0x2b843bf8adf17bd 0x7bc64788cd0afa) (w 0xfac319831503ea 0x1b2c49089b7138e 0x1a3c5bf86870daa 0xe5c4de8a311566)))) (q (q (q (w 0x240414380510632 0x9414e8827051a 0x17a43ff80d712b6 0x1df4490402581ae) (w 0x1b2c4de868f16fe 0x9449f87ff1462 0x1662012c0d70bd2 0x2a414040518aae)) (q (w 0x28c21f5c23901af 0x9601286338dae 0x322a3bec42b1d71 0x7d4141477f88f2) (w 0x1f223e5c0af0f93 0x109464547c99dee 0x202c34f8d1490a3 0x3482465c6b71ad2))) (q (q (w 0x1a5e46586990d2e 0x25c465c42708e5 0x24063698a30919b 0x1b82012c0251382) (w 0x106c30149218252 0x107c30149b98c3e 0x11e45fb4a9b8c3e 0x19744c184c4957f)) (q (w 0x2c66143828095bf 0x2c7e35c85ed0a79 0x2e7e5908b5b19a5 0x1dea028c48b00a1) (w 0x135c063802307e6 0x166435b8441008e 0x5940c0817f0b2e 0x1bd4573880302ce))))) (q (q (q (q (w 0xd3c3b2875f0e3a 0x11e1bb811b0ad2 0x31e09685571a5d 0x3d52220ca3f0301) (w 0x1dee6878a3f0eda 0xd3a5dfc55919a1 0x122c31c4bcf8236 0x31e62ac8aec97a3)) (q (w 0x322e1cd82ff069d 0x1ada490c1251241 0x21c3754c978aae 0x3841674ca78116) (w 0x155c0968b9e998f 0x33ae2ab869699a7 0x181c5e480651b31 0x4b45888cd299f3))) (q (q (w 0x33ee2088b0c99a7 0x146268ac22d0c05 0x180a68dc7330f56 0x17d2690c25704c2) (w 0x8743058e6d0826 0xa341ce876d172a 0x8741a6441386e2 0x72c16e8cf71bc7)) (q (w 0x1adc21f84d30fea 0xfcc3af8b210d72 0x1fc6ca876d0ede 0x72e2ab8371073a) (w 0xd441a680d51b11 0xf5c23e845e81ab 0x33de3c88785082e 0xe743b6875f17c1)))) (q (q (q (w 0xbc41874be1825a 0x23c55a4e6d85d6 0x39ee2af8b9e9cef 0x344a350c2d70d41) (w 0x7bc18a4d138596 0x3bc62e286369d73 0x2ada78bc5cb04e5 0x9c23b0c21d0ec2)) (q (w 0x275a794c28b010a 0x34c279dca1d0aae 0x9641c94d31846a 0x281a7b5c36306ce) (w 0x14146504f718d0e 0x165c27a8c849943 0x13cc6724c8598a2 0x118a642cc8509de))) (q (q (w 0x1eec3958b5709ee 0x13c45b144f78f8e 0x13de27b859b09e6 0xdfa5b1c6911b3d) (w 0x122c50b4ce59dbe 0x3b7e3448a049b3f 0x2b6a7b9c0a917ad 0x18943014f758102)) (q (w 0x3dde71182328c4b 0x222204dc2370135 0x8c43124f798d12 0x3df605782849ef7) (w 0x20ca7bac28b1ee9 0x389e713882508fe 0xb9a612c11d1849 0x5b41b14f7f8116))))))) (q (q (q (q (q (q (w 0x84418a4f8182ee 0x3e16348892e9f07 0x166c2ab84811341 0x1a444224f878b2e) (w 0x3e2e14f82809f13 0x12b44494f8d8452 0x2eec6d58844895b 0xa8c0f782829777)) (q (w 0x7840098f0a9b57 0x1041a081149e17 0x5c00981528083 0x3e4637986369f1f) (w 0xaae15582af1135 0x27da157c5591849 0x27dc6ff4c2596f2 0xa2c0428bae9bff))) (q (q (w 0x332666487269f27 0x180a649c28d1925 0x7041874f958856 0x324c2c58c90861f) (w 0x11fc48a8c909f2f 0x20e42ab8828922b 0x39c673888b29f33 0x9ca7cdc55102f1)) (q (w 0x3e763b68a6d060e 0x3e7e443837d142d 0x32447d0cae91529 0x206c347882e9f47) (w 0x3e9e34789649f4b 0x3ea64eb86851245 0x3eae50e86851269 0x158e2b385630f09)))) (q (q (q (w 0x11022b3c6851115 0x3212220c76d022e 0x12042d74c85825a 0x79c5778dd69f5b) (w 0x375e3468a0895df 0x273a7d7c68d105d 0x48c43b4fb18d1a 0xb5c1a74fb39342)) (q (w 0x3ede18c83149f6b 0x3ee6139839f03c6 0x3eee581837119a5 0x3ef641b8681105d) (w 0xd427dfc68f1291 0x1dd43b2839d04da 0x21b4347888284db 0x159e2b3886c9f83))) (q (q (w 0x81e37082070dd1 0x3f0e004800b02a5 0x3e7e1cd8a951f3d 0x3c0e0098ed91e05) (w 0x245a134c36904d1 0x7141874fc5825a 0x32162ab8c84861f 0x283a7e3c9d7143a)) (q (w 0xc0c7ac4fc9977a 0x241f44f598602 0x2c0c3b68c8a9f97 0xc42645c723147e) (w 0x26b27e6c32f057e 0x32427e7c9ab0c16 0x324450a4fd195d2 0x3400b87c49fa7))))) (q (q (q (q (w 0x3b7c4de4fd58026 0x3de443c4b7f96fe 0x3400b87b89dbf 0x154c3c24f798026) (w 0x21a610788689faf 0x3f66508855713a1 0xef400a83b91a8d 0xd2610e83489fb7)) (q (w 0x2c327eec55910e1 0x3c2a3edc21d0fb6 0x46c0c0425784ae 0x226c00b8ade9fbf) (w 0x22ac79f88309fc3 0x23c7894fe39296 0x3f964a089a11142 0x3f927f3c89b15bd))) (q (q (w 0x8745054fe9968e 0x2ad44594feb929a 0x349c1884fed92a6 0x2d862408b609a4f) (w 0x3fbe49e808f1129 0x3c4c7f4cfe910dd 0x3fce2e08eba9fe3 0x20f27f1cfe313a1)) (q (w 0x213c42988471cee 0x3cae79588449feb 0x3f9e00b8ed71fcd 0x5c009800d11a1) (w 0x275c157888a9fef 0x3de64f98f78855f 0x3fe642785171361 0x26a254fca9f0b2d)))) (q (q (q (w 0x26ba7fdc9b10d02 0x20a27fec9a90d0e 0x274a7ffc81d1cee 0x3fda800c94d1cee) (w 0x145c4a84ff7939a 0x3fe47fa8e772007 0x145c4084ff59c62 0x16647fc8481106e)) (q (w 0x1c1c08148118b2e 0x1a1c4b241038e56 0x25b4341895aa00b 0x218c28b8a1ca00f) (w 0x22547f78fe8a013 0x400e80188469fd3 0x3a92805c5691115 0x40362cd85970aae))) (q (q (w 0x221a7d8cfb11369 0x4022807ca170ad2 0x2872808c8110aae 0x4044806500ba016) (w 0x40463ff88d8a01b 0x2aec4eb50139ad6 0x405e01c8108a02b 0x16647fc847f1491)) (q (w 0x283a7fcc5910b2e 0x406641b8a15187e 0x216a6ebcdd7138d 0x3f3c4d9501b8a1a) (w 0x2a9655289c0a03b 0x407e4d98fcf0d71 0x18ca810cc610ffd 0x31343f2463389da)))))) (q (q (q (q (q (w 0x3b2e1478ecaa047 0x155c7cc8fd913a6 0xe0c6b550258d5e 0x153c32a8cf0a04f) (w 0xd46b050298a96 0x12f4815c3150a06 0x40b61d48633004a 0x204245828f1539)) (q (w 0x40be0fb8314953b 0x3132818cd791581 0x196c16581d117ea 0x40bc1968ed72062) (w 0x2f9c36b8cf11ec6 0x1b6c21287471802 0x3252817c4bd16f2 0x40d63ff9033957a))) (q (q (w 0x40be25e902f0dae 0x180a33ecd790cf9 0x71c7828c4d1722 0x2f9c6008cf1151a) (w 0x40d425e84250e8e 0x40bc0ea83330dae 0x40b436d8025097a 0x2702816c63304d6)) (q (w 0x28fc3dd8c910db6 0x24fc4cf85571cee 0x3f9249fc9b5138e 0x1f1c3958fe91496) (w 0x267e2c88b8d1ff2 0x9cc7ff828f2001 0x166c3e38b170e56 0x26d66e68e271ff6)))) (q (q (q (w 0x2bf47f88cfd1fc9 0x3fe43e387bb0e56 0x267e2c88b8d133e 0x3e1a67ec68113d9) (w 0x40347cc89d91c62 0x3fb44ec48119022 0x78c7fa89b49b9b 0x20443e383150e56)) (q (w 0x1b5c080899f0346 0x129c815499f8db6 0x18cc816893f133e 0x40946cf493f8752) (w 0x267e2cd85971f32 0x20a440e83491061 0x1cac37b81830102 0x27624dac99f0f8e))) (q (q (w 0x20da6cfc953025a 0x145c5248a0f153a 0x16444da90032012 0x311c71749b58202) (w 0x1a041574a9da006 0x195427e42af953a 0x11dc5c98bc914ce 0x29aa54ec42916ca)) (q (w 0x28d62cd8aab146a 0x38c45248051106d 0x4042c890090a2e 0x140453384749493) (w 0x7dc1f38ef71b1e 0x9ac01283150dae 0x24fc31981010b22 0x274c147882896cb))))) (q (q (q (q (w 0xd540be812d04e2 0x267a623cb170dee 0x874623499f9492 0x1f1c3958fe31546) (w 0x39cc15989b5133e 0x2a1a4cfc7ff205a 0xea45b249b5813a 0x2e0439582ae9493)) (q (w 0x2e342cc8d2f0f8e 0x195427f42af8b22 0x2e4c5c885311d76 0x311e1e6853096cb) (w 0x195430184ff0c5a 0x2d9447c8d8114a6 0x18b62148a9d07c6 0x9d40be83551545))) (q (q (w 0x166c3e38b170dee 0x13fc0d18505055e 0xf4430184b5042e 0x206451784791722) (w 0x10a4316809711f2 0xb2c0f181f30382 0x9ac18883150566 0x24fc81681010b22)) (q (w 0x292419981d903aa 0x3d8c31980250db6 0x75c5c142af8dae 0xf442498da48c5b) (w 0x1ffc4cf8abd012e 0xc546da81f30382 0x3d8c157862d0596 0xccc36d80250dae)))) (q (q (q (w 0x40b449f8a4903b2 0xcb478642af8c66 0xb2481383110667 0xc4419b90108c5b) (w 0x1b5c76a46338592 0xabc164862d0702 0x1a0450242af84d6 0x1a0441b43818cfe)) (q (w 0x1eec2cd8a3514d6 0x4fc2a3462d947e 0x26bc24088348a8f 0x2874023888a927f) (w 0x25444cb88ed13f2 0x29260478ddc933f 0x155c8058e5b13ad 0x286254eca1d0aa2))) (q (q (w 0xabc5b2c3811ee2 0xd46ce42af8dae 0x2d925c1c8db1a96 0x1a1c5014d818dae) (w 0x38da75dca131bbb 0x282271bc7bb0902 0x346074ed58d0e 0x3476d4f0d9136)) (q (w 0x14c276dc01303c2 0x3dc627f850307fa 0xaba7c3c33716c9 0x172423142af8da2) (w 0xabc51c4fe38c76 0x2aac1478b30855f 0xacc0234b318102 0x285459888369fcb)))))))) (q (q (q (q (q (q (q (w 0x2cc42e58b729fd3 0x2d5c78d82729fdb 0x3c6e3f887e7162e 0x21827f8c28f1bb2) (w 0x3fd61578a4f949e 0x1a045018b31105d 0x2cc618a81e31fd2 0x3fa636b819f1fe9)) (q (w 0x2cc636b86db1661 0x942808ac70629 0xc44159899f0a16 0x83c693499f8a0a) (w 0x28c427f8315096a 0x3fa45988505133e 0x2d9436b8ff504d6 0x1b5c7fa420f8dae))) (q (q (w 0x6a610781a9133f 0x261c4f580471105 0x83e4a48a0911ba 0x235c4c080471101) (w 0x226c38188f30b66 0x122c5f448d78566 0x6a60d48a389663 0x6a419a8337149d)) (q (w 0x21820d4c6d1055e 0x2a5a157c2af0dae 0x1b5c5b28335866a 0x181a157c1a9055e) (w 0x2b3413843378386 0x2b364408fd49473 0xabc4cf83350701 0x2f4450a41a98352)))) (q (q (q (w 0x6340d442af906e 0x280434689be866b 0x26fe0048158933f 0x369a5e8c60b1cad) (w 0x369e10e8dbf17d2 0x270642e850d1381 0x36fe409848b110d 0x21e27eacbdf13a5)) (q (w 0x209a7f4c8830d1a 0x267c6e4868d187e 0x29ac6df856906ee 0x3fd63058ca2987f) (w 0x30fc4cf8dc91fd2 0x252c765894c987f 0x30fe6eb8c3f103a 0x21e641d850d10f1))) (q (q (w 0x30fe2c88511187d 0x15a41bb86812031 0x369a765ca6b1b7e 0x204c4428887051e) (w 0x40646f18a7e9b4f 0x2e246d3856906ee 0x166c3e387c10dee 0x1a045044a7f9d96)) (q (w 0x2f42765ca1d1b4f 0x252c4a68951051e 0x2efa423c847103a 0x23e25e8ce3119fe) (w 0x2e4c1878cff814e 0x3fe68158f711802 0xa3c6318bc304dd 0x204c66888289787))))) (q (q (q (q (w 0x2c5c57e8bc3103a 0x2e342cb87c70f76 0x3fe425384bd0caa 0x28a4188831503c6) (w 0x6a454685911462 0x1b6c19a86d71ec6 0x129c1598bd09787 0x14447fc8311182a)) (q (w 0x14148048e2f2006 0x2a3436d85911786 0xcd436b8f630352 0x2f4673288169787) (w 0x211c53f8e2f1c62 0x129c25e8ecb171a 0x2af41888c950566 0xcd45e18c3f0ffe))) (q (q (w 0x360436b86db0b22 0x6a40c981a9032e 0x5245bc8f428327 0x1a044414335897a) (w 0xea40c948479116 0x20dc04289b08327 0x2f0e792883494ff 0x115a61fc0a7030d)) (q (w 0x9ac6e1426784ce 0xb061c282c088af 0x3b321c2c29f0af9 0x13b4748457d802a) (w 0xbe615d82f898c7 0x1f526c0c2cd1e91 0x16e430d47d58b6e 0x35f65ec8d7c8c37)))) (q (q (q (w 0x18ca2bec0190af9 0x2a5c19983a31ad6 0x64c5bf83a38592 0x1841d383648c67) (w 0xc441638ef70382 0x61c276857d062a 0x52c71f8c629b87 0xb1c6e18185830a)) (q (w 0x6a47c383150622 0x34ca0d4c6330326 0x6a2319cd070066 0x3c2a0c9c1930746) (w 0x1b440c941a984ba 0x35547508d608327 0xc44741902a84bb 0x34ce30589e08747))) (q (q (w 0x15242a282cb1ccd 0xeec32b4dc38cba 0x38c6091888c9c5f 0x273a71fc2651d81) (w 0x2cea732c8830246 0xb1c0e24b3b83de 0x8dc45a8e089d07 0x3a460548ec6916b)) (q (w 0x3a864a18aab1039 0x1402766c5570b2d 0xb245b24f2587a6 0x176c2ec8a729e93) (w 0x273c32f8d3c94e7 0xddc2f0855f0d6a 0x20bc72b89de9f0f 0x67c0d181a710b6)))))) (q (q (q (q (q (w 0x3e1c56e8d2c9caf 0x177469f81cc9f0f 0x2c8431a8ac30d2a 0xa6c3e087bd1712) (w 0x20bc5358a35052a 0x3e1c4418e570346 0x261c46e89df1486 0x334214ac68113d6)) (q (w 0x1d7c57e834f19aa 0x15b45ff84fe8537 0xddc5e74695897a 0x2b0e0408a38946b) (w 0x325266ac5051a05 0x34fe25e8dc311de 0x1d4c39d800103d9 0x39ba000c1bd0e5a))) (q (q (w 0x7f400085b50b72 0xd4413a824d05b2 0x1d3410e8ab70692 0x1c8c3938b030fb2) (w 0x64c5284001825a 0x7f6251827e837b 0x39a2126cea11299 0x48c2ac8c9115fe)) (q (w 0x128e0918e6885b3 0x39da0dec1bd0465 0x6f2000c08f0002 0x8a478541bd8dba) (w 0xe9480983328b6b 0x2d9436882c9152e 0x18d430480568667 0x1f041158b890502)))) (q (q (q (w 0x93438185d70916 0x251c4a68949103a 0x12d42008d26849b 0x13fc0cf80a907d2) (w 0x141480182810a02 0x1b74381824d0456 0x3a340f786db1462 0x3d8c3e482cb038a)) (q (w 0xeac5b282bf0da2 0xa52126c1bd0666 0x35541078655033e 0x15c0548efd0c12) (w 0x3ce41158281014a 0x1a0450489ed1406 0x28c415986dd049a 0xccc15f8e8d03de))) (q (q (w 0x3d8c3e482cb038a 0x6f41d586d116ca 0x1fec55a40578db6 0x22c44eb820f80a2) (w 0x33d403d80a51e86 0x20dc762822b0502 0x27ec50e8a1512a2 0x3a340f78a3100ae)) (q (w 0x1b6c16582bf038a 0xeac0de87c90666 0xc443688b651ec6 0xe1446b88a680af) (w 0xc4416582bf038a 0x68c0cb831503de 0x1f245b28f6300ae 0xccc0de86d10756))))) (q (q (q (q (w 0x65e0f78e8c80af 0x3c141408cf51c95 0x6f604a86668347 0x1b7452883a700ad) (w 0x9360e18ec080af 0x196c14ac4e31ee1 0xcce260890d0596 0x1e1a02bc3a900ad)) (q (w 0xca442043a58d02 0x74c1c943a79186 0xbe470043a983a2 0xb2463087ff05f3) (w 0xc4c0eb81f68757 0x303a200d0310cfa 0x164436f44e3858e 0x9845c8466780ae))) (q (q (w 0x2a4140860308e6 0xc3a33ec2390852 0x1b767b181c711b2 0x325a39dc4250e6d) (w 0x352a3fdc55718de 0x22a2420c31701c2 0x35f2453c82f0322 0x33ac4e748d7827e)) (q (w 0x2a8c34088d986e2 0x152a57fcaad1b4e 0x1a46298adf0d8e 0x31841b183670ffe) (w 0xd941c58f028d8f 0x349e24a8d8c9723 0x3502725c09f036d 0x17c7c781ef1c4a)))) (q (q (q (w 0xd9c1c3838b029e 0x395e16482351dde 0x3c0a363c2c90d8d 0x2ab25c8cb91045e) (w 0x443634e6f80ae 0x3a864848b648d8f 0x2c261f18b0907a1 0xd8c6d9c2171b65)) (q (w 0x3edc54a4f0386ce 0x10ac7764f8783c6 0x1bc6378839c9f1f 0xca45258a411529) (w 0x1a0477e885b139e 0x175c7f84fb79546 0x1ec4b28b37103e 0x3ffe52c8a949ff3))) (q (q (w 0x216c2cd83291f41 0x3e862c886811486 0x25244e78c791105 0x3fe47d081890d02) (w 0xe727d0ca210466 0x2e2451b896516da 0x16643e387c114b2 0x3e846dc854b0aa2)) (q (w 0x29c0318a211c4e 0x4402b81870126 0x1bb42438fd6946f 0x145c07b859b0b2e) (w 0x2b9c2cd84851b73 0xca407c8a950eea 0x290c42d88a9139e 0x1a0446e898713d6))))))) (q (q (q (q (q (q (w 0x11411985911f6e 0x3ede04b88f89f43 0x29aa7ebc19d105d 0x1a747ff4ff9833a) (w 0xa342cd8c9f0f8e 0x220c800cff91fff 0x400e119828d06a6 0x28043da826d0ec1)) (q (w 0x3fe47db853b16da 0x252423c859314d6 0x1a7c5ce863a8ec3 0x26a25cec28d0d36) (w 0x129c5ce847f0ec2 0x1414285802509fe 0x22a44e7812d2006 0xa347d086811292))) (q (q (w 0x28dc1198057155a 0x2be23b0c6671d42 0x3fe62a8857916da 0x102c2138a491351) (w 0x29261468ff90a96 0x2c244d4847f1739 0x9427f85010966 0x22a452485050a16)) (q (w 0x1d84556868113da 0x8cc3338057146e 0x351a3b0c0151d42 0xb2c69a4a37884a) (w 0x164455983810666 0xe04282890c9493 0x292444183531566 0x29264a4828d139e)))) (q (q (q (w 0x3fe42a484c316c9 0x2cd40124b09851a 0x292458485050a16 0x3a8433386810f0e) (w 0x1d861198e6f0ec2 0x220c09990011f41 0x252414689cf06a6 0x15c3b08aad0d02)) (q (w 0xe02524cea10466 0x3fe42a28ab3097a 0x1a04033828d1492 0x15c7508761155a) (w 0x273a524c6670466 0x19e469e83551abe 0x303c6ce821d0566 0x129c7db87ff1402))) (q (q (w 0x29ac2c984ff1352 0x2e74012847908fe 0x252452485050a16 0x2ab408b82330d02) (w 0x4402b8ea10ec2 0x142c27f80248cf3 0x3746074a498a0a 0x1d8434087871613)) (q (w 0x5145ba46798cf2 0x14ec267878a8ec3 0x19e4513478b8a7a 0xd9a69acb3d0cf3) (w 0x2c926afc2351e92 0x4047b84e6f8e02 0x1c3c25880ff0996 0x34c37680070f46))))) (q (q (q (q (w 0x1cac5258ab50046 0x165c62887c7094e 0x361a265c12d0b22 0x121c3b687850742) (w 0x361e0bf8a7b147e 0x17741d0866d0d45 0x1fcc5928a5914c2 0x36e437087c70f7e)) (q (w 0xca46c380f701f2 0x67431645dd825a 0x2dcc7eb462d82fe 0x19b6340839f0d3a) (w 0x242351c29d1fad 0x2aac23f84871cde 0x19b43ba8ae70b36 0x11413580230d46))) (q (q (w 0x1efe34089eb130e 0x28fc3b686a30cd9 0x216c31687bf156a 0x15642a988830bba) (w 0x273c09684cb0aaa 0x2acc02286af05fa 0x261c46e86830cfe 0x3d0a2eec68113d6)) (q (w 0x1c04374462d93da 0xa4c1b580230122 0x2ad4648829d0532 0x1eec1cf839b1496) (w 0x1edc57e8a590e56 0x1dda048c12d0a76 0x164c2ac88830d46 0x290c52484a70122)))) (q (q (q (w 0x273c2ee869b0d3e 0x3bf446e89eb0c5a 0x2acc1c08aa30d02 0x9ac2c88057155a) (w 0x16aa2c9cd5f008a 0x34d42c945ab8472 0x216a2c9c6790cce 0x156414e80b9114e)) (q (w 0x220c5b689cf06a6 0x15c5568aa30d02 0x29ac08385988bbb 0x220c4e781910ab2) (w 0x23744f589491486 0x5242ee8aad0d02 0x15c0bd81470266 0x31344d441078b22))) (q (q (w 0x2d922eec47908fe 0x4f434089ed1cae 0xe7c34e863a8c5b 0x1c061438cf48cdb) (w 0x1f0452c8b890cda 0x5523dfc59b0f8e 0x1a7c25e87770d46 0x9427f83810d36)) (q (w 0x1efc282850b1486 0x18b455686810bba 0x199c2c88057020e 0x19400880150cf2) (w 0x44407141078b26 0x13044868a8d0666 0x164451883810596 0x55608386810f0e)))))) (q (q (q (q (q (w 0x8dc285c2c706cd 0x17767ee895c8b27 0xe0432e86451895 0x37406f8a311ac2) (w 0x5540838667074a 0x5562bc8548820f 0x259c4ae8ecf12b1 0x18b60838a26874b)) (q (w 0x11e42458fb7106d 0x2a7464885991362 0x104c3ba8a0f15ce 0x27e44cb8a1d1aae) (w 0x3f241a84645851a 0x20dc4d8875f1f6e 0x11e4245847f0eda 0x15640918aed073a))) (q (q (w 0x2544489828d06de 0x17242e58af08ccf 0x122c4d88ff10cf3 0x61c41b807b014e) (w 0x15c4b6828d0316 0x173c6d087b68d3f 0x11c420587db0a7a 0x15442c083e30932)) (q (w 0x1c40ce80f102f2 0x3d04550883700f6 0x283c7e486751a2e 0x281c4cc89fb0ffe) (w 0x25b450a8913051a 0x4b45b28a310022 0x1824157449992a2 0x1c9c10b8b890c06)))) (q (q (q (w 0xabe41b8f3f1e7a 0xf4436485f90ce9 0x20640358a2f0b02 0x19441578071012e) (w 0x27ec24c85e90852 0x22c45b2828d1332 0x28c4333888b0d3e 0x15c4b689510c8a)) (q (w 0xabe50a8a071226 0x1c9c5c487971fc5 0x126623f8e77011e 0x1d7c1a782b3181d) (w 0xabc1b4839d0eda 0x22c409684991362 0x244c4a8828d0d3e 0x275c333888b140e))) (q (q (w 0x285402b896d1d42 0x28c45b28f430c5a 0xcca157c62d13f6 0x275c1a9888b01da) (w 0x13047a1850501c6 0x28c45b2890d0596 0x3a844a882af0fca 0x27ec2c88913051a)) (q (w 0x15c316896d142a 0x5a157cd5f01db 0x2e9c5d0822903de 0x1f945b28b8514aa) (w 0x3b431689fb055e 0x1334069879e855f 0x121c51f8091149a 0x2bb43b68319090a))))) (q (q (q (q (w 0x23b41ce835317c2 0x25441b788b113f2 0x6c2048c9d70ab2 0x7bc1158ec51f9a) (w 0x2441438e8d0502 0x9ac4b685911116 0x23b42654091808a 0x22c44eb8951132e)) (q (w 0x2bf420e8c7e86a7 0x12d41f1853b07a2 0x141427f8501094e 0x1144cc89fb06a6) (w 0x275c4a888b1025a 0xdb41b58a7286a7 0x12665c4839d0c76 0x166c3e387c114b2))) (q (q (w 0xf8c20e8a5a8c8b 0x1a7e23a847311f2 0x4c0f78e5f0629 0x8ac11c87ff1a2e) (w 0x119c1e8807500d6 0x2b1427f8501096a 0x191428280a90d3e 0x25b44fc899711da)) (q (w 0x11e44a88a0700ae 0x27ec4cc80a90d3e 0x1ffc68b8ec480eb 0xa041f581ef0456) (w 0x287403a82871d1a 0xd4c2ab85550aa6 0xbf405481870122 0xabc0768057142a)))) (q (q (q (w 0x1a1c3468b651462 0x1d631689d7140e 0x1eec57e8d111ac1 0x8e450740919922) (w 0x14fc205841100d6 0x2bf46b08071094e 0x166c62287bb106e 0x126439344679362)) (q (w 0x3bd224cca3f0eda 0x218234fc5150742 0xa7441b869f033a 0x23b451f876d0932) (w 0x11fc50389f9132e 0x3dc28c469f9362 0x1ccc3c287ab0dda 0x23428083e907da))) (q (q (w 0x141434f8a4d156a 0x27e44cb88ed08ce 0x1a34022805712da 0x154c2aa847f140e) (w 0x4b404885591116 0x2cf445880751362 0xabc4a88a3101da 0x119e31689d7142a)) (q (w 0x2ad441b829d0931 0x154c233807b012a 0x11fc09680910aaa 0x23b44eb80751362) (w 0x281c50a89f9132e 0xabc4a8805712da 0x3b45188b3d1162 0x28c45b28f430c5a))))))))) (q (q (q (q (q (q (q (q (w 0xd1203ac62d13f6 0x38c0f782f30222 0x1304546890d062e 0x28c45b281118596) (w 0x15c07680750fca 0x1b1c1d540758c5a 0x244c52c8f5281db 0x380429d8e570f6e)) (q (w 0x314c6168c43094e 0x3bbc1b482c913f6 0x180c36186de855f 0x119e04889b085e7) (w 0x3bbc15782f30ffd 0x222c4eb855916ca 0x16440a3813d029e 0x18b450a805712da))) (q (q (w 0x1d40328067022e 0xa041438aec855f 0xb644d88bf708f2 0x25b4099888b0cce) (w 0x19402f806700ae 0x13b41a942f392a2 0x283c179846788ce 0x275c3438b6500be)) (q (w 0x45c15782fd1462 0x18b45038a1500ea 0xe7414d876c85e7 0x180c36f82870d76) (w 0x222c1b786670502 0x25b450a85910266 0x17c033811700ae 0xbcc233895100ca)))) (q (q (q (w 0x45c5038b650d0e 0x1d41578a3100be 0x18b44eb82fd142a 0x1db47c3826e85e7) (w 0xd243b1875f0e9a 0x3f241468c0f0566 0x4cc45889511226 0xbcc50785591116)) (q (w 0x25b403a82af13ae 0x119e3168a1500ae 0x1ddc08085d91a35 0x14145128319180e) (w 0x11e41c786c90c8a 0x313476282870b5a 0x265c4768f730502 0x17c02b896d13f2))) (q (q (w 0xe3e276895100ca 0x14fc2d6c8071c71 0x13fc28084a707a6 0x265c47686450a0a) (w 0x104423f895113f2 0x1a7c53d466793ae 0x11fc4588951149a 0x1c04333469f9362)) (q (w 0x345c233838f1362 0x281c4cc87ff141e 0x28c40328011022e 0x285402b896d055e) (w 0x222c2aa85530aa2 0x28745b280750ab2 0x18b44eb82f30aae 0x191425a8c5e871f))))) (q (q (q (q (w 0x28bc311847907a2 0x265c4768603189a 0x19c4cc89fb13f2 0x119e4a8806500be) (w 0x26c423f84991ced 0x265c476828d08ce 0x22c44eb895113f2 0x145407b8ee48933)) (q (w 0x3f3423f88610c8a 0x119c76b89b10d3e 0xa141438d2103de 0x126448986070502) (w 0x4cc4588b65071e 0x15542ab888b143a 0x275c17985530ab2 0x281c4fc899711da))) (q (q (w 0x17c0338045022e 0xabc518895100ca 0x285402b896d00ea 0x1af46e142f38c5a) (w 0x2d9425e8d3d1a7e 0x3d1c36f438f8ffe 0x4fc1c786070b62 0xabc51882f30292)) (q (w 0x15c2c8806700ca 0x312c36f42af80ea 0x2d9432e87ff0bd2 0x15c2c88a311ac2) (w 0xabc3f280df01ba 0x3aaa03ac62d00ea 0xabe26483c909b2 0x2cf405389091aaa)))) (q (q (q (w 0x35fa179c011030e 0x254774438f80d2 0xd9c11a890888cf 0x2dd224ccb650592) (w 0xee40e2462389c6 0x164c11b83670c0e 0x1ffc36682f88c5b 0xbe61648367046e)) (q (w 0x2d9417c86231461 0x213a24cc49900ea 0xabc6b046238312 0x19163668a08855f) (w 0x155c333c3710d2d 0x1a044b286450d3f 0x191603a80571546 0x18fc30144998932))) (q (q (w 0x8e421483eb00da 0x65e152819680db 0xfae11c863d0e71 0x74c0e28bcb1c01) (w 0x303a31ec1c70386 0x102c644463f8596 0x4460888b748d47 0x9fa35dcb651462)) (q (w 0x2aea152c2a503de 0x38418844998932 0x1b0e46d8d9c81c3 0x25621d5c3ab0db9) (w 0x12f451843d987b2 0x1b1e24c8b650a92 0xd8c26188011ec9 0x2822380c2c90756)))))) (q (q (q (q (q (w 0x2a8c34089650cce 0x1b1c2a887010e73 0x126624c8b6500ae 0x1264363c6cd00e9) (w 0x25bc2b488708933 0xcde58783368e03 0x1eae033805f0dc5 0x38023b0c1490ec1)) (q (w 0x2dd40328c430d9a 0x314c4c180df098a 0x126403a82c9185a 0x2aea262c7ff16ca) (w 0x1972262c4c50c8a 0x2fca322c0dd01be 0x151469f87bf8aea 0x2de40e28067027e))) (q (q (w 0x12f46b68761185a 0x13143228a311682 0x131624c8b650ffe 0x2e3c1c98e19152d) (w 0x19c032813d1656 0x1f6e16486cd0dba 0x187457f47f389c6 0x18f403380650c06)) (q (w 0x131451887f31682 0x15c03a849916ca 0x364a3f9c4991612 0x201e033805f00ca) (w 0x190430184690859 0xa84310822d0502 0xf241e68ed70bce 0x196c17a8ac103de)))) (q (q (q (w 0x37c3228311062e 0x3d8c403863d01ba 0x1d424c87f30d9a 0x13fa234cb65098a) (w 0x15142c7864189c2 0x187430f8a31097a 0x19c032813f0c06 0x15c3ed8fdb0c7a)) (q (w 0x131403a84990b22 0x28c230fc46916ca 0x1b3420087db9ac2 0x187c06e80df0cb6) (w 0x2d94262849900ea 0x40c43ed440188d2 0x37406f865b0622 0x1b344038f630c7a))) (q (q (w 0x2d9426284690802 0x3eda200c0750932 0x18743014469893a 0x3b617980ec8933) (w 0x72c179c6cd1439 0x2d9432180ed12a2 0x1d431788370516 0x1f944eb89f9132e)) (q (w 0x15c200896d1226 0x24e049818681db 0x2cf420087e501da 0x2d92076c4010fca) (w 0x1aec07684c58c7e 0x3b602b80ed0022 0x18767238061030d 0x2d9430fcf431461))))) (q (q (q (q (w 0x3b620080ed13f6 0xeaa31fc49d1199 0x10a424c43ab8d9a 0x72c5078217143a) (w 0x2041458f411472 0x4b44fc89970c5e 0x19d450e44999162 0x10741f1855707a2)) (q (w 0x11cc23a83530ffe 0x20dc24e809708d2 0x190c4cc89fb0932 0x3062234c95113ae) (w 0x3eec17944998816 0x11a44d88e770e46 0x28c434683ab12a2 0x281c03a82fd13ae))) (q (q (w 0x15c4b680ed1162 0x2d9420089130fca 0xbcc4fd861e85e7 0xd4a179c40116ca) (w 0x20da1a9c6430152 0x1cac10b8cbb08ce 0x39a420887b71ed2 0x3f3440843ab825a)) (q (w 0x3eec2338ec50f7a 0xeac50782391596 0x3f1c51883531362 0x22c417e89d70aae) (w 0x1b3450e8371032e 0x100402b896d12a2 0x35bc762435380ea 0x68c21582a10ffe)))) (q (q (q (w 0xbe41a98a3117ce 0x1f94179819716ca 0x3b4200899900ea 0xd3a1a9c4c505e7) (w 0x1dd43b2839b19be 0x25447e389c48757 0x2d9417c81110d9a 0x15c20080ed1162)) (q (w 0x1d41a982f30022 0x7d4057870a81db 0xa1410985b48223 0xd428042f38506) (w 0xd4e005863285f3 0x119e2de81dd1fe5 0x349a234c149187d 0x8d41b344c58162))) (q (q (w 0x55c25a8be28b6b 0x130432e448f891e 0x53c263461f8596 0x12dc5f144c78022) (w 0x151225bcbe50032 0xee423746338842 0xedc27e446f876e 0x31342a546758776)) (q (w 0xa3456a46bb884e 0x18cc61b47db952a 0x1fce14686368c67 0x318c16481471659) (w 0x229e25981569023 0x23361dc841917fd 0x9ba263c427098d 0x148c33a45eb8bd6))))))) (q (q (q (q (q (q (w 0x27163058d0a91f3 0x932512c4830095 0xa745d9424d83a2 0x9360e3824c944f) (w 0x1dba521c1491a49 0x197c6b44a499d5a 0x296e30585f4949b 0x29860a181470f71)) (q (w 0x253a539c2350c31 0x2a7641a8a0d0096 0x2eca562c37d144d 0x99c3014acb86e2) (w 0x114622885fc95ab 0x27622d6c5ad1cd1 0x2bc650889b31cd2 0x245a584ce3113b1))) (q (q (w 0x3f544e84b2b9f7e 0x2d6c578853b165b 0x8143984af19642 0x57412285bb0f42) (w 0x1adc26784b11aae 0xcc28047a18736 0x2ece06c87a096f3 0x14ea5f1c685141d)) (q (w 0x20c41c4be5825a 0x292c3d88be497ef 0x310e1b880b88f63 0x61c2808b7907d1) (w 0x31fe796892298bf 0x27a25f1cbe31259 0x1a3c5004c898b32 0x4b42d64cdf925a)))) (q (q (q (w 0x257462188528b5b 0x289a621c9c913ae 0x278441583711d7e 0x1d4a513c95f13c6) (w 0x2bec5ef4d0b81a2 0x3c644518371161a 0x257c4f189c913c2 0x349e3da83aa9a4b)) (q (w 0x34d657e84a717c9 0x104409183771ed1 0xdc4637901e9a7f 0x11fc2ce4c6f92b2) (w 0x2f6a2cecd9512d2 0x23944f884cf0c26 0x2f7c64b86b9040a 0x133e1b8815d1456))) (q (q (w 0x25a45ef860b11c5 0x104429b859d099e 0x2bf43e38a591cd2 0x1ef459087bb172a) (w 0xdc459644cf8b2e 0x62c418459d92ba 0x11fc5a84831853a 0x225a471c9d30b3a)) (q (w 0x10442678b0d0d3e 0x2cb62cb87bb15fa 0xdc41a880d30f41 0x259c0968a4b17ca) (w 0x2c8459688ab11c2 0x296439586f715fa 0x165c3e387bb0f7a 0x1b5c29847a191c6))))) (q (q (q (q (w 0x16141e38589033e 0x274c67d88ac965b 0x33ee150823296a3 0x248a6afc6851175) (w 0x2c445cf4d698d1e 0x72e34f81ca9aff 0x361e1e383c90b09 0x1b4c4d880b90c45)) (q (w 0x15444d1895906e2 0x14da05cc6d90b12 0x8746f185f7199a 0x2e5457e875f0822) (w 0x27844c581ca8c47 0x2c8435b85bb0c46 0x190c6ab876d0ede 0x38dc2cc41cb86e2))) (q (q (w 0x279a311c481010a 0x1dd45738685201a 0x1a1600e8bbb1456 0x61c72f8e150689) (w 0x5b40c486851d16 0x33364868589068e 0x33326c9c1890b11 0x1b4c36c85890316)) (q (w 0x20ac34f8836999b 0x8cc0e5828b0316 0x16243178551199a 0x72e36980b90db2) (w 0x15440e58d931885 0x21220e5c6d30db2 0x129c62785170312 0x10444b6895f09fe)))) (q (q (q (w 0x72c4b3884992ba 0x16242a880b90da6 0x195465e40b98db2 0x114c22485fd07d2) (w 0x13fc28084db0b0a 0x1a1462141cb9b0e 0x72c2c485510312 0x1b642c486d30316)) (q (w 0x72c5a546858172 0x1b6405c86850da6 0x2e636c8589031a 0x1eec57e8d030a6d) (w 0x10444f48ea51912 0x3eaa342c18b1366 0x1b4c3428a110396 0x276436c85890aa2))) (q (q (w 0x1a5c4d840b98172 0x1a161b881cb9346 0x1a7e451869f1161 0x1ed4395826d1569) (w 0x2d2e0968be50f6e 0x296451586f701a9 0x1bdc588865a9887 0x161440684db09ce)) (q (w 0x154430484530d72 0x1dbc3af8d7e9623 0x2bcc65d4c4f8eda 0x349c7344c898902) (w 0x4b44f08b4d197b 0x1ed41d58932969b 0x3c7c7348a2b0606 0x1a5c7dd8a0f0ede)))))) (q (q (q (q (q (w 0x1a7c09681cb169a 0x1b4c557855106e2 0x4b46208be48397 0x2abc1b88efd0d3f) (w 0x114c2248603042e 0x13fc25384db0b0a 0x1b6405c85510396 0x199c4eb40b98da6)) (q (w 0x1b4c05c89c912ba 0x2e636d86d90aa2 0xd1c3698aff1439 0x1b4c50e41cb93d2) (w 0x72a333ca090d02 0x2e636d80b90db2 0x163462f89bf07d1 0x1b6e0c781cb8a02))) (q (q (w 0x8961a782250d6d 0x200c1128371155d 0x2f943db8afd0dee 0x130436d8efd025a) (w 0x1ffc4778c95094e 0x89680a83470aa2 0x13f45ab83d31c71 0x338c5ef84a71006)) (q (w 0x5b462f44fd88fe 0x182c23f8ca4937f 0x2d3645588ad1162 0x3eec34b87bd1fa5) (w 0x26fc69287a1169a 0x190c27683710d0a 0x1a162a88d870b12 0x182c4248ca50f41)))) (q (q (q (w 0x25a44b6896708fe 0x13b4342895912be 0x1a162c486430aa2 0x20245c4869b18b5) (w 0x16744eb89d111c6 0x1a144e489a113a6 0x89605c8551044a 0x894342c0571459)) (q (w 0x3b4434c8a2a844b 0x1b6c3db8e8f14b2 0x259425384c119a2 0xd1c2a884ff1106) (w 0xb8440146978d02 0x261c4f5866905c3 0x313c4b2812d11ba 0x1b6c1f68e8f025a))) (q (q (w 0x15444f6890d05f6 0x1a0434b8a03068e 0xdc44b242fb8172 0x342a17dc68105f6) (w 0x28ac6ab8a4b040a 0x1cac37b834f05ba 0x13fc2538be50f6e 0x313c17e89f90c86)) (q (w 0xb762a88371025a 0x2bf41a88caf0a79 0x1adc40688030dee 0x1544304861705ba) (w 0x1ae216ec12d06e2 0x22c409682dd05c2 0xdc4516890d0db6 0x154417d8a1512da))))) (q (q (q (q (w 0x89611280b9068e 0xd1c3408aff13bd 0xb863de8c9085bb 0x25b44df88b11f76) (w 0xb744f389b1142a 0x154411285891b0e 0x16f470042258172 0x1a1411242dd83be)) (q (w 0x2ecc1a74225a02a 0x1ef437b8af106a2 0x324456e8c910f8e 0x185e23e879e85f7) (w 0x2bf457385370b32 0x2f6a334c76d0eea 0x28ac6ab815d040a 0x104426784d30cd2))) (q (q (w 0x1ae435b86110c26 0x133423d861689a7 0x2bf457385370b32 0x133c26988031016) (w 0x3441a744d38822 0x1c8c52584d30dee 0x2d440968fbb0f6e 0x190c47289f1115a)) (q (w 0x134e27684fd12d2 0x22ac0968c4f05f5 0x190c4708a0b12ce 0x13f636a822485f7) (w 0x26fa308c29d105d 0x184e27e85891b0e 0x414412819d109d 0x28ac525859700a2)))) (q (q (q (w 0x3eec62787230f7a 0x256444e8371025a 0x185e2a889a3135a 0x13b469284d305f5) (w 0xa6462144d38d26 0x11fc648807f0f8e 0x37bc23f807f0526 0x1a7c45688a51146)) (q (w 0x114c2248603042e 0x13fc25384db0b0a 0x894321855109a6 0x13f42c486130c2e) (w 0x2bec73444d38172 0x2b9c648466997be 0x29dc74c869e8d2f 0x19a417d84ff094e))) (q (q (w 0x225c4af812d1622 0x13b4269896312d2 0x184c30b8d870aa2 0xbee05c84fd0b12) (w 0x129c269cc5717c9 0x25a444b895f09fe 0x184c30b82fb06e2 0x2e42a884fd0b12)) (q (w 0x184e5818cd285f7 0x395445646178e46 0x1b6e04782328d33 0xbee11286d705f5) (w 0xa641498e9901a9 0x2c846ab8a2b0b3a 0x1ef43478a590dee 0x274c4e585990f8e)))))))) (q (q (q (q (q (q (w 0x1614229895d06e2 0x154427f84db14ee 0x361c4e789cd0c86 0x268427e89c908fe) (w 0x1b5c05c82fb13a6 0x320c5864225844a 0x13f6707823285f7 0x140445983e91696)) (q (w 0x1a3c15989350396 0x33443db86f7069e 0x2dac27f84a70982 0x15442c6888d1612) (w 0x28244b789d9068e 0x16360c781cb844a 0x69441c829d1e0d 0x26cc0e5858d1166))) (q (q (w 0x2e450b896f13b2 0x22ca0e5c2251412 0x11fc25389bf1932 0x16246c389e909fe) (w 0x26cc4ec85510396 0x72e05c8225142e 0x1cac4598cbb1071 0x33443db819b035e)) (q (w 0x223458484ff094e 0x69c4ec89b30aa2 0x22ca0cdc1cb044a 0x13fc253818d09a6) (w 0x15440cd858913d2 0x26cc05c8a1713b2 0x168405cc1cb044a 0x66e1468aca831b)))) (q (q (q (w 0x31b20d7c7a11a49 0x279c45881cb9f76 0x31bc4d1422592da 0x163669989e289a7) (w 0x289a2d0c8e31391 0x72c44e47a18316 0x209627088fe8397 0x89453e83470e71)) (q (w 0x40542828551104a 0x63405c8d870b12 0x134e36984d2844b 0x133c57c88311415) (w 0x1414321855106e2 0x133c4b347398d26 0x190c36987a10e72 0x89426986930b12))) (q (q (w 0x154405c8505031a 0x133c36985a0899f 0x634282855109a6 0x2562267c0b9044a) (w 0x72e4d189a10396 0x133c0e586d3035d 0x1414321855109da 0x6be05c8225031a)) (q (w 0xc4410b86550c09 0x94448f80d52056 0x1ae418c831d064a 0x296437b8b210736) (w 0x165c57c87c70f7a 0x26944ac884f06e2 0x2a9a0e5c6431346 0x1ec6aa8b550caa))))) (q (q (q (q (w 0x24946278117030e 0x277c146868f1aae 0x2a3475e44cf86e2 0x1aac11c868f003a) (w 0x391441544d38c06 0x187c08b8f93030e 0x18144928c4f042e 0xa34267868f1aae)) (q (w 0xdc44ef84d30466 0x72c4af86d313c6 0x133e2a885050a56 0x3a641a682ff01a9) (w 0x28ac35c820504a2 0x16ec52c86f71642 0x2be468e87c70f7a 0x1544128c3710b2e))) (q (q (w 0x8e475e44d38a0a 0x168630186ab151a 0x9ca302c16d030d 0x13042e88e451442) (w 0x181403d8d5508c6 0x25a423f85a10466 0x246458b8b570da6 0x165c34787c70f76)) (q (w 0x259405c85050aa2 0x162432184cf09a6 0x1544282852b0396 0x114c2248225035e) (w 0x2e4270818d0b0a 0x8cc14689d28397 0x2be449185a10da6 0x273c4e483710d1e)))) (q (q (q (w 0x14142a881cb12ba 0x13842c2844908a6 0x6bc05c8225031a 0x1f24546824c8397) (w 0x278c14682331592 0x28ac14383190da6 0x1dec62789251aae 0x228c42a8371025a)) (q (w 0x114c2a889c912be 0x133e29584e10b0a 0x1414224845304a1 0x1aac81542518aa2) (w 0x2f9434784a71232 0x9444ae889712ca 0x133c2cb87bb15fa 0x154411281af0396))) (q (q (w 0x6342c285050c86 0x14c20d7c0b909c2 0x13846c38589033e 0x1b5c0d780b9031a) (w 0x11fc4e9419f835e 0x85c79e41af9342 0x13840c68b2c8397 0x2d4450542258172)) (q (w 0x133e2088c3c84a3 0x134e4e48e771145 0x140a39cc19f1d95 0x285c51187a187a6) (w 0x104429b84a70da6 0x2d5c4ec89b31422 0x14142cb87bb15fa 0x3c5c31d48258aa2)))))) (q (q (q (q (q (w 0x1814119807b051a 0x388447945a18b42 0x129c0fa880f1b56 0x1ec00488390466) (w 0x24465d8e7717ca 0x16844598dcd025a 0x27643698a1708fe 0x2c5c6c388f70b12)) (q (w 0x1eec57e87c70e56 0x24d42cb87c11712 0x15441a389b30d1e 0x1ce44128a090a0a) (w 0x13842c2845312de 0x63405c89ff13d2 0x222a048c225033e 0x2db41b780b98d02))) (q (q (w 0x28b41a383ab031b 0x305a0cfc53b0f6a 0x128c5f1422587ca 0x128e57e8fa90ace) (w 0x317c0ac8fcb0a01 0x16861b783aa8acf 0x21da39ccb9d1ffd 0x242412c9a1177e)) (q (w 0xdbc65e48318d9a 0x219444b88ab164e 0xa9c14148499e6e 0x48c05c8e6491c7) (w 0x2abc27f84a7033e 0xd1c0c640b98aa2 0x23fe2bf8a50831b 0x2e680a80b90122)))) (q (q (q (w 0x159a510c3c71b05 0x16445108347121a 0x67c55745678172 0x129c2b390151e6e) (w 0x22b20cfc55109fe 0x27ea2b3c89d08fe 0x35243634a2799fa 0x67c5168a270b02)) (q (w 0x32d205cc0b90122 0x8e4119419f8566 0x1b1e19e81b08b03 0x1b4404886cb0171) (w 0x128c3dd40b98122 0x2942251cb150b2e 0xeaa368c0b90b3e 0xdbc2cb8a7795ce))) (q (q (w 0x2a9e4ac8fb310ee 0x2bf45408d0904b9 0x64471385950f76 0x2384265425d8a0a) (w 0x2bf47898e690112 0x1f1c3dd83b30e56 0x3cdc2cb8c511092 0xd1c32184ed04ba)) (q (w 0x14142518aa705fa 0x14c441885510da2 0x2e42cf84e11442 0x180c116889a84bb) (w 0x128e7078fcd18e2 0xe6431d869d1115 0x128c119828d15da 0x1f1c3e08a591712))))) (q (q (w 0x63403a847f0b2a 0x28b45578a291ff6 0x14142a8825d14a2 0xf3c51085311062) (w 0x167c2c3844908a6 0x41a12ec0b909c2 0xc7c491831503ea 0x8cc52c839b0632)) (q (w 0x34a42cb828d0f8e 0x272443d89d306de 0x167c12e89d712ba 0x20c405c85050aa2) (w 0xe6604888ff04bb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663563120083932143647),(1,297137347494770285183347638311),(3,14794586003383372562438),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,12215115830),(16,1188999232510689289),(18,1753174),(19,827042477460455760500823244872),(21,1058448728715903115),(29,1080987069898670224),(32,9187451419145870147729),(33,109412682498185),(35,2535548817783202240660741470543901),(36,1843382),(37,37783101309046965024546833),(38,4612208495362153349176),(39,747805852612901954708832616486),(40,12987070839973862924305),(42,1094495670428459155),(43,16644579511),(54,1085496716705521803),(58,1117024661265236065),(60,111611974123661),(62,819690869933613073),(63,37782510941179012280967216),(72,623995230197816030781236592699),(73,87421510361227),(77,8670811983992216232071),(91,37782916774043986845720624),(92,601705660287981833731079422011),(98,12323397936960361848846),(99,37782510941179011878084630),(106,52174511276858908223245567086349860904),(107,932341891634380939),(112,116010826260627),(114,85837127803408787347546131),(117,123615100291544634567647238),(118,9150566945894354174049),(129,1072082975572320985181528924174),(131,74962256077494796625518689),(136,70729798237272470224715911),(143,15237983500606471004174),(144,9335174031210079281335),(170,1139531116342124698),(171,8412728724089973891266),(173,8043694749126906568850),(174,14020966716625669070901),(194,599227965676834873488390185106),(198,1116978473857425467),(201,106115153797167),(203,1085468127255666827),(205,309519165923766788923356307503),(207,1589869078779486234),(209,601705055714292461339875098763),(212,1067478468093370536),(215,8855419053355559501905),(222,1058442681200550027),(223,842269899086766219),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,124804368777350),(229,51684936361685581805379601),(230,14905419600110310195234),(231,873791246241448070),(232,873793445264703622),(233,873797843311214726),(240,107214464712872),(244,2089335797133173826439968242941962),(245,10846928735012546469894),(246,10847144912192706764806),(248,792729753027199111),(251,95668787273862),(252,100066833784966),(254,8633913992795529773222),(257,1621361843598065703),(259,16616688727486171559200521059907477510),(263,309519165554827392302383767566),(264,131957033336999),(266,7933032294136094507143),(273,163425616307353245215308726278),(274,8412683683695116361863),(275,10994736881380184383498),(281,1425454),(286,837765199746654346),(287,1053937981860438159),(288,1053944578930204810),(294,76171182131329593450250374),(295,25942769225122153660684405521167855167062856146970),(296,7018308004812538888719964559761467),(299,1026919682966642856),(302,41210997042101471170265916730047168571),(307,138554573168781),(308,8707655931444491026493),(310,129357461045743320324849679),(328,4611978784841981575194),(330,74962440729628754484805784),(331,932341891634380945),(333,8377239354492949303023205873852442),(338,1085468127255675049),(340,7121262966551994310710),(341,8892357563211104788625),(342,1058460825156141226),(343,8929206034605515358342),(346,11585073225236054728730),(347,11289920813158069854226),(348,11289920815357093109778),(352,102816485187731),(359,837769598330101906),(360,1089971177462849682),(361,1089973376486105234),(364,34156102444244244965580829),(366,1135043461848539314),(368,1873559573903409231),(370,517249969341432039186687935647780430217282),(371,122407096840658888262115334),(377,68915671633582329186009230),(380,118761685573767),(381,29319845736435871566487583),(389,480377561656164984347566645382),(391,7158165463545855164550),(409,74962366942651357987012755),(410,1094495120403980427),(411,581900130890490747562029564038),(420,94904624852840169098043423),(425,1089990971020664967),(431,6899906541816393212043),(448,1982585),(450,96218878451851),(455,114363102224523),(460,41210997042101471170265916730046677051),(464,1441187618846318617),(465,73147945114480550346154164),(466,856725237389638869256136818714),(467,58034047809302028981575737),(468,623980419786483958469878694022),(469,15791237121565339901978),(479,14794739153262386675778),(492,963883582840430656),(493,16617114724944771795730637837180223498),(495,12027664488512367419398),(496,7933045760948538302478),(500,113263121064070),(501,1135036313881665675),(504,1058448728716075162),(509,1094495120404390089),(512,1116993321895403617),(514,1080992017566744744),(515,15638126793),(518,1058459725644292241),(521,2535581007247792759327058047754287),(522,12175328513094859710474),(523,12175328519691929477130),(534,981897982156300426),(535,1053955576194228362),(536,1053962173263995018),(537,1053962173398212746),(544,176482018385934),(546,102816485294234),(549,129207784546474),(552,1058470171273437386),(555,1080969473349263407),(563,129207985717422),(564,120410416078987),(567,13960339651),(583,73450656270314461604733122),(586,113812541137055),(587,1085485721589465289),(588,7489733916781627785230),(592,932325396946477086),(598,7600878300365559554063),(600,12470512451469814947858),(603,8412728725739107090579),(610,7637740263871517638790),(611,8929210537655454359691),(612,1089990970819895442),(615,109412398870107956041179215),(617,708169410360627974136431861807),(618,133605831155925),(625,842273747310370950),(635,3579060207453001211918),(638,100617260425262),(645,842273747041992851),(648,1117015867252736089),(656,68917073748282960992985282),(660,8412692696941886718105),(662,9187505488733100589209),(663,1026942225639678146),(675,8117553796212875042955),(678,8670960626972128403595),(689,123314123386407213708361757),(691,8855364983771751915550),(693,1013430327111753930),(694,1058469622188753101),(696,9335079443522806939842),(697,8412710713539151020189),(701,792729753027223687),(702,1597526),(704,129204093018158),(708,1135030266232520860),(709,3023201),(710,8855491120847081283680),(713,8670811988390866796691),(718,7707909931336695836263705259753531),(720,15791237121565272547354),(722,1058449279075868826),(723,123708951281806),(725,1058470171944280203),(726,264946977058590268120166260767),(727,309514329630138468605683425297),(728,1982691),(730,842270998598467723),(739,37783396483989135304392752),(750,8043645193034236928064),(751,1085463729074946190),(752,14020088505352482938909),(753,13282196222757367775272),(754,131957033337000),(755,136355079848104),(757,91277921253052160548397094),(768,8670987641972487217325),(770,121506706464910),(776,648580475593957425),(777,1032515439619671655611281924127),(779,710651029405472784137509625887),(780,819751350858530950),(781,307042076882487431396084695084),(782,8080520683829738029195),(783,1094498968694874259),(785,3579082724901046837265),(786,1058458625931321514),(787,8892375592454766067885),(788,1135039063399415980),(789,1058442130840871051),(790,581900129672843494267743715462),(793,8634067138824709456011),(798,614091710621479301175191879814),(799,1085487920612253835),(800,121510465020114),(802,133605830647955),(806,4612203982417885093917),(808,1139545412208287850),(816,9298249016208954138736),(819,16913408124),(820,309519165923766794971609792538),(821,13724918087124272185396),(822,111232981865750740874043440),(826,14497276099),(827,1139544311555596466),(828,31738103154494604124217358),(829,1135041812513841332),(830,9298240006266692165771),(834,2031809),(842,73450914538247790649860290),(843,1932106369059225679),(844,8855491084563197567006),(847,27808651527886044909617183),(848,282280555164973319511150526504),(849,113812741693515),(861,990912328505090187),(865,8929174493463661887622),(867,75263897277148533567504540),(877,95662813470735),(878,623996742166607659126263726214),(880,14351864145614343323654),(881,963884133267914886),(882,14499438098204019736582),(883,1582191371073917348503010435743750),(884,14315123789751604543522),(885,14942159955973048975366),(886,15089733908562725388294),(887,15089887040847405711394),(888,2398346971951317467174),(889,3023169),(890,3514655),(891,3547451),(892,37782916774058281973399612),(894,3318025),(895,3350797),(896,9298023790046486437952),(897,837768498281513018),(898,3514641),(899,3547409),(900,932325396946477102),(901,8633913992245169733770),(902,3186967),(905,3449113),(906,3547417),(909,3416349),(910,3514653),(911,3547421),(912,981886980193509403),(916,67707852753721205614714937),(917,3547423),(918,14499591230488700059682),(919,2150183021712667094620374800023562),(920,14794739135668052885538),(921,14499591248083033849922),(922,3187015),(923,120960977551507),(924,4464621025927287545903),(925,1058466873409659027),(927,11031603344631304355874),(928,454634856505781752285016908601761049657410),(930,123315045737123898500644930),(931,1058466873409683663),(934,3481903),(936,34155991687194967395319822),(937,282280554095039643588122443794),(940,36272091640008663909163026),(941,3383607),(943,3383611),(944,8080642278820653785222),(947,3121467),(949,80273610948675),(955,4169432579004432842800),(956,14647165200672710262850),(957,2398346975798534291481),(958,129207314636939),(959,113813010571345),(960,80273610948709),(961,711649014735487006),(962,15052993570294320398402),(963,80273610948710),(965,470970237928200221631537325737655631298570),(967,1089951383434608754),(969,136901479940249),(971,3481935),(972,3514703),(975,282280555275775397087943393298),(976,14430126151),(978,2892119),(979,3449175),(981,963884130113773702),(983,2842945),(984,3394610782212584628246),(986,3514715),(988,1080944184179867760),(991,9335079443522807062738),(993,9298276039463032807607),(994,702641815480746012),(996,828762948562706567),(997,932345739992227975),(998,3383655),(1002,297137347494716228791800496162),(1003,34156139382775536758947882),(1004,3416427),(1005,4169256925423617753102),(1008,13614057440757258764296),(1009,70730204160228680669446282),(1010,1116972981198831736),(1013,202866405638224),(1014,37783101309060161311834191),(1017,13577312604388730609711),(1018,297140974714950986839901093940),(1020,1053922586415644778),(1021,4612208489316584456252),(1022,125903880405126),(1023,1917155),(1024,136355885326525),(1026,1094495670428213395),(1027,1085496714557874315),(1031,1121529911972389045),(1032,73450176483814163774267526),(1035,11585118278274758623261),(1036,1058459725644046478),(1041,8412701700842472407194),(1042,856720401243413320762238025787),(1048,601711705027769378518465003579),(1056,1089987120784138406),(1057,8966176086144348250251),(1059,16644276252),(1062,37783211994004011390222362),(1064,1058466322915647623),(1068,810742502202212376),(1076,11678310537),(1077,1089990971155439762),(1084,7895909108658951888924),(1095,100617260490887),(1096,1058460275534569670),(1101,1026919683100868776),(1107,564568668072129022462250311874),(1114,76171182131326297667141807),(1115,133602945056915),(1117,819735405792378934),(1119,837749804301860922),(1121,864771402066083904),(1122,1441187618846343197),(1123,6899902026121131114550),(1124,927821796849270862),(1125,986402681496125579),(1126,68917073739274662092333259),(1128,981864992377716826),(1130,1008886590141939808),(1131,8412701696994047139979),(1132,65891069400007353924329531),(1133,116010759078035),(1135,8633918497494601515146),(1137,1085463728604979342),(1139,4169450593402942357552),(1141,12349530151),(1143,133605831188693),(1145,1135006073687965820),(1147,1026942225639629000),(1148,136904298913987),(1150,1094495119531794579),(1152,1974486),(1154,8744783628215627874498),(1155,8892357580805304344770),(1156,1094477526070575238),(1157,194068164837424),(1158,133605160050835),(1159,70730204196260227071967433),(1162,4169432588352093806640),(1168,117570471193471488694116358),(1183,8929151952371149709393),(1213,707150362641645626),(1217,133605831123122),(1218,2951834876848101343246),(1231,15705227370),(1235,927840490828922958),(1242,1026938926433181831),(1244,1085496716705767594),(1247,66801121495535287434207389),(1248,8855401009271242760281),(1250,15385147571206445949020),(1295,12322780866295170981919),(1296,1008927827197239452),(1297,12322934001327489499206),(1298,37783101309046415268732945),(1299,2031845),(1300,16644964464),(1301,1441220604597854264),(1302,2031798),(1303,113813011112078),(1304,2031830),(1305,118761685901513),(1306,11585118260681968443421),(1307,71032730817082911062605962),(1308,1771099123350428139534),(1309,71032730812578761746538634),(1310,11142049619144025038865),(1311,3383583),(1312,2629919),(1313,1058466873409265803),(1314,594278926414552331282430550159),(1315,157784281153584),(1316,11843372707404541820988),(1317,1288079525166702614),(1318,9039467596652999049272),(1319,16644243480),(1320,16644833376),(1321,6420237140058287759494),(1322,1094477525197996179),(1323,932357836364963985),(1324,3547457),(1325,13356005721448724906026),(1326,157784281120816),(1327,3579064711049407315982),(1328,8855279415932480438384),(1329,3579064711052628934670),(1330,8264979067335235330075),(1331,9150593986187708997784),(1332,1094478076094660755),(1333,1080943082252017745),(1334,3383599),(1335,8855148803293056737310),(1336,133606032556210),(1337,6899902034916351762566),(1338,2072758),(1339,13024225510508907159578),(1340,12282380345),(1341,3579064711049407315990),(1342,15033376864),(1343,9150512881256066572303),(1344,16644915306),(1345,1094495670428688586),(1346,1026940026280878283),(1347,1026938926433157255),(1348,3023183),(1349,8412670175645416308881),(1350,133603012305043),(1351,2515288693821595256373964144181282),(1352,1058448728514674830),(1353,11142297321521979711530),(1354,1441214007528063023),(1355,133603213639863),(1356,101167352111239),(1357,1085496717511073962),(1358,4908922536242453637950005744107585),(1359,106394327545113236149641304),(1360,27505239328232134907518990),(1361,16644522042),(1362,136355549724784),(1364,12482961466),(1365,1585329197751664657),(1366,12885893184),(1367,16644571200),(1368,16980115520),(1369,1753209),(1370,1288079525166702606),(1371,11142315338119512449038),(1372,8965991420966902775942),(1373,14630723674),(1374,133605831139541),(1375,932356185285451857),(1376,1135043461982617785),(1377,1771099123350428139537),(1378,309519165923766788923356061713),(1379,109413085282471),(1380,1062978716488294539),(1382,810742502202245148),(1383,837771247731761298),(1384,2398346977998698528794),(1385,7490080713748104462364),(1386,9298240006266356580493),(1387,1771099121151404851214),(1388,1139547611231568050),(1389,2398346971950243561486),(1390,3121505),(1391,8966135553199758000274),(1392,963850593868234838),(1393,601707171482019217629267410998),(1394,1121529913046163637),(1395,3514721),(1396,2892097),(1397,176478126571600),(1398,29319845686888028321480733),(1399,255041945181199821217651351566),(1400,69291121041790809157195973726378098714),(1401,157786428899408),(1402,3121473),(1403,103366643761299),(1404,3579082729848245289008),(1406,3383643),(1408,2842939),(1409,3416379),(1410,2580767),(1411,1134987379708313724),(1413,878304192523108507),(1415,14765744323),(1417,101716503879814),(1419,3547439),(1420,96218677100593),(1421,138552827887740),(1422,76472970792326687528386754),(1423,7708172341677700124820318760296474),(1424,3416445),(1425,136901480038553),(1426,14315123807345938333762),(1428,16309330098),(1429,12483739706),(1431,1589797059895312398),(1432,111225787599529899735777297),(1433,120409073901710),(1434,120411020517523),(1435,7084265876919165763648),(1436,873798942822842502),(1437,8670811988390934077609),(1438,96217939001483),(1439,102816082550923),(1440,1761475),(1441,3579064711052628901902),(1442,1062978718233223343),(1443,1288079523287638030),(1444,113811198828698),(1447,123157516910679),(1449,1139547611231699122),(1450,2398346971951317434382),(1451,3383631),(1452,1121514518004293798),(1453,3416411),(1454,968388282987126926),(1455,2744607),(1456,3579024173155202842641),(1457,1491031),(1458,2031858),(1459,117661167575174),(1460,990912328639307915),(1461,1134992872366907451),(1462,837755299443515453),(1463,8929061886975671803965),(1464,2398328957551734079502),(1465,4169432588351825117201),(1466,968374534997622918),(1467,116560246309013),(1468,118761685377159),(1469,842269899086741643),(1470,932347939015483531),(1471,1982678),(1472,837756402579324955),(1473,8929174500610688868526),(1474,102816686727315),(1475,72543814295617704243101838),(1476,3481969),(1477,1914091971019407408),(1478,1135030266030686301),(1479,129206173802669),(1480,76472970648196653763477643),(1481,1080987070167130256),(1482,3383659),(1483,309519165923789295375412863002),(1484,1441187618644942865),(1485,2398328957552807952398),(1487,1032515441575152628765896966170),(1488,102816753819802),(1489,226503757889592),(1490,2398346977999235465242),(1491,133603213631654),(1492,129206173646957),(1493,2170465435547780508135207559380998),(1494,11142315338119445266446),(1495,2398346971951317467150),(1496,101167352037427),(1498,13578388967448719925321),(1499,1053944579265749130),(1500,9298167940976341516444),(1501,1116992773347090489),(1502,9150422825756194070571),(1503,12765583798204147130397),(1504,129207784136843),(1505,8929151952371149299727),(1506,1711498158918238268),(1507,1058466322848465038),(1508,129207784038539),(1509,1139543212648317098),(1510,1058448728581857422),(1511,11584825526706189361181),(1512,37782326473739374294351901),(1513,3481963),(1514,103915594293390),(1515,96218677321870),(1516,14698438810),(1517,2434178864865468816020628893401122),(1518,1080943079768596527),(1519,14020088508102268911676),(1520,455617246170867498827846647839),(1522,12765561280206010277919),(1523,1094495120404332698),(1524,13577366650333239574576),(1525,66499000721098271890817167),(1526,7933036814230610911367),(1527,7084252354570109820987),(1528,118211594215559),(1529,1026942225505468620),(1530,1026942225505468625),(1531,9297807599670978142223),(1532,968388282986668167),(1533,792729752087675019),(1534,8855301946026721869968),(1535,8412728726839155589314),(1536,118211594543239),(1537,12281339943),(1538,15101255878),(1539,1116998273120706712),(1540,7084387452663326171179),(1541,73449401725068866288173190),(1542,76472970792326687394119834),(1543,100617260744838),(1544,1094477526070542490),(1545,100617193595046),(1546,133605361385687),(1547,8412683683694915035271),(1548,2914918868503522131982),(1549,1094498968963555482),(1550,1058466322915647686),(1551,14430126281),(1552,6715263390866586460175),(1553,8154384215269987958920),(1554,15369650290),(1555,1058466873409683661),(1556,120410617782426),(1557,1288077324264357913),(1558,1094498968359362743),(1559,101167352160403),(1560,3394610777814538117142),(1561,1292566082363932698),(1562,136904298914002),(1563,8634067138824709456076),(1564,1441220604597829661),(1565,986391685037965471),(1566,13356005721448725102666),(1567,113810125045899),(1570,3579064710499651502097),(1571,9150593986187239162008),(1572,12765709902292852490266),(1573,9335146991469098057834),(1574,114363102093451),(1576,3579082731499056414746),(1577,1099011914909311159),(1578,13577312604388663763017),(1579,1562811199614845007),(1580,3579064711052628934726),(1581,111225787599529900205940815),(1582,13577312604388730871887),(1584,8966176068551893532811),(1585,7932942225441410891910),(1586,1121529913046393045),(1587,8080642281020750913695),(1588,986403780672577675),(1589,1558330689396105298),(1592,100616656593031),(1593,2974049),(1594,136903627808978),(1595,1585320400987488281),(1596,29319808793399880902377501),(1597,4612172457769041354808),(1598,193528073035868),(1599,14631223386),(1600,73450914385104509913620614),(1601,190771777732688),(1602,4612122917624860860447),(1603,4612122915974116999197),(1604,3579082724898160984081),(1605,10588723865274370416666),(1606,1292583126337929242),(1607,1121529913046130869),(1608,1585329197751697487),(1609,111225344855148633803726895),(1610,9298276039463033012434),(1611,14020088509750865256508),(1613,109413756493959),(1614,1058466323519676623),(1615,4169432588351825379376),(1616,226513958740060),(1617,4612172460518827057181),(1619,122406174417886809864421391),(1620,936862535235461255),(1621,37783101295536166142435376),(1622,1121529911972372658),(1624,3579082725451138416654),(1625,193528878342224),(1627,851278747542053002),(1628,1418702609883824188),(1629,1288072926217846801),(1631,9298023808193931870364),(1632,11806425149669825175577),(1633,123617277192009961460531234),(1634,4612172457219889520669),(1635,950361788171845811),(1636,1292595222710714416),(1637,9003105606939157643476),(1639,2312442300053332916468614301057042),(1642,14429134931),(1643,981886983818403975),(1644,4169319985712931749905),(1645,157239759593498),(1646,227058747957274),(1647,15704965226),(1648,4612208486017445355549),(1649,309519165923766794971811274812),(1650,2515266397298923014271456770277404),(1651,9298023808193931911324),(1652,60147454136610015368790030),(1653,4612231007314721120316),(1654,2398346976348290105366),(1655,34156139369251542462447686),(1656,9298240006267967611082),(1657,76171182131347190535807180),(1658,7158129430352400441490),(1659,4549806655356813774617112663118893514687528970),(1660,581900735574761486513669161099),(1661,132503030833198),(1663,1058460275534192779),(1664,1094478076094898330),(1666,12765709898993713274909),(1667,118211594018951),(1669,282280554095039643588122443799),(1670,14020088509751939129436),(1671,1288059732078313497),(1672,1558361475721682970),(1673,1094498968963309715),(1674,1062978718233125037),(1675,1139544311555612853),(1676,1585329197751664719),(1677,2434136767347830231678982132613144),(1678,4612208489316651565116),(1679,176478126571608),(1680,129206173704365),(1681,8966104026352293486731),(1683,12802864581624392540186),(1685,1135043461982617789),(1686,1585335794821431325),(1687,3579082725447916797974),(1688,846779546028187787),(1690,15237960914989107077151),(1691,101167351947411),(1692,777500098112323837167787278395),(1693,136901412487222),(1694,1099011914909573335),(1695,309517351981630540618521722909),(1696,1094477526137757862),(1697,8966135548799832473746),(1698,4746623653796788394650044915073158),(1699,8670987639222433071242),(1700,118761685852295),(1701,1089973376687325330),(1702,193528609906768),(1703,100953275899622720008749135),(1704,9187505488733838868674),(1705,12987070831177098764368),(1706,118211594535055),(1707,1441220604597854256),(1708,114363101986891),(1709,827009236169938983353821290570),(1710,102816619479187),(1711,819735405792379001),(1712,118211594535046),(1713,102816686727349),(1714,986406529719754886),(1715,1558361475654434842),(1716,119858982084698),(1717,8966176069101918019757),(1718,1094498968963571890),(1719,1094498968963571893),(1720,37782510945688660229046298),(1721,130306826453197),(1722,118761685901447),(1723,537330963897042314827213799568),(1724,1103511116020621519),(1725,16616688737389691836617105506075492358),(1726,8412701696994047139994),(1728,8966176086144348250259),(1730,123616834470152191827386402),(1731,1135030266232520905),(1732,282280554205729115229634494482),(1733,73450582456316567458594962),(1734,7158124910807975280774),(1735,118211795869831),(1736,4612122915974116933661),(1738,37782510941183410327478320),(1739,1135039063399309484),(1740,68916852324294334302339214),(1741,1974454),(1742,8929061901823105974406),(1743,9298140900131283918875),(1745,6715317473095985897526),(1746,936862535705018507),(1747,16912449657),(1748,1982646),(1749,824254950418817166),(1750,8744666513181148037259),(1751,76171182131347188388020378),(1752,8929061901823105974415),(1753,6973639411135840378894),(1754,1053962174002225353),(1755,11806479192865622056977),(1757,129206173147179),(1758,113808983597131),(1759,8855139796093801996316),(1760,623992812456861762415530049690),(1762,12885614656),(1763,14362869824),(1764,16107880560),(1765,711647911263723535),(1767,105565330923584),(1768,12886392896),(1769,13825917006),(1770,15033876576),(1771,16913186940),(1772,13577312602188029493265),(1773,16107618416),(1774,16107069552),(1775,8264843975289668640829),(1776,1876150),(1778,14362787943),(1779,1753270),(1780,8855274911783164182555),(1781,19647110851798349423779854),(1782,119861130215514),(1784,12215107614),(1785,16912924796),(1786,12322934001327489499150),(1787,13825138766),(1788,123159664451680),(1789,1121530461661241528),(1790,7600923336362504347663),(1791,1089970077414260850),(1792,9298276039463032750258),(1793,986391134678106271),(1794,8412526042313250930856),(1795,846779545692659851),(1796,7158183480145401471146),(1797,7158183480145401471149),(1798,864790096045736000),(1799,100617260753031),(1800,9298276039463032791218),(1801,7084337941660231131200),(1803,7084391984856363483200),(1804,102816753819818),(1805,8375664084311025746090),(1806,995415378779332754),(1807,4612122917624928157722),(1808,6862977020473640075402),(1809,842269349196808334),(1810,833262149740863630),(1811,1080977169931051089),(1812,1135026963334570077),(1813,4169432588352093814832),(1814,8707921672962785788108),(1815,134156727894211),(1817,101717107974310),(1818,9187573047676051800249),(1820,12322906976431257542726),(1821,12322906976431257542670),(1822,1094492920776646790),(1823,76171182140359338062487722),(1824,8634062630277010899082),(1825,96217939001479),(1826,7932924197847889485967),(1827,986391685037899935),(1828,4624931667823237017415489095368844),(1829,67706930236360894685839503),(1830,1139513522210095274),(1831,833262699832221838),(1832,1058470170803527855),(1833,1099011912359174291),(1835,5132051337498636936644635561001099),(1836,6494042137350181625991),(1837,1058466873409249419),(1838,129758144512139),(1840,13577348635934797389872),(1841,10604142622),(1842,981870487519322139),(1843,7490215850328657715346),(1844,12765628834750780792858),(1845,14362591262),(1846,103916131229862),(1848,9298140884736309698590),(1849,9298276039463032774834),(1850,981901830581215370),(1851,10551947481162623344671),(1852,1058466322915647630),(1853,1032515441575152628214060523546),(1854,1013423729169260689),(1855,7305734908138730094727),(1856,9298212923638247186507),(1857,7158178974346951868550),(1858,134704335896755),(1859,7896134288640320413774),(1860,824239005419749462),(1864,1058463574069207179),(1865,579421832738865784024302960774),(1866,9298167934925336166493),(1867,8855364996965891448886),(1869,8929061901823173083271),(1870,837756402579759239),(1871,4612208486566060294173),(1873,71032804604059206437519502),(1875,8744810635517526139046),(1876,118211325509715),(1879,37783101309056312685486140),(1880,1013415479945461788),(1881,7084265882967285121088),(1882,7158129430351393734795),(1883,1135043453861634153),(1884,101167352111273),(1885,16242311280),(1886,7158165463547801387146),(1887,8265069165717538734161),(1888,9298240006267967209642),(1889,4624869764775942602002249773301894),(1890,1116991675178483832),(1891,1058463574068936843),(1892,7637780809464249835658),(1893,16913465468),(1894,1585335794821455960),(1895,12765628834200420999194),(1897,62871780364736984255660168),(1898,16912449651),(1899,124806650757288),(1900,8412557571359201657000),(1901,1026919682631073959),(1902,8412526040113757872262),(1903,133055269535772),(1904,37783101309056311812915229),(1905,1012654900665982928595003260938),(1907,14362787926),(1908,1085463728873414798),(1909,68915671624569631903293594),(1910,1090000867967975594),(1911,1094478076094898346),(1912,13577312604388663779376),(1913,68915671629080378624761991),(1915,101167351849095),(1916,842270998598623371),(1917,9298240006267967250602),(1918,16644292638),(1919,66195846802871445708161179),(1920,1121521114201645228),(1921,56523849801464234482458638),(1922,1094495120404078731),(1923,279805582076014257052965920785),(1924,846779546028318867),(1925,1026919682631098536),(1926,8412539555311089189032),(1927,100065357152390),(1928,14630674522),(1930,12483190842),(1931,11142306355109513519118),(1932,8265123242997524987979),(1933,111527207249060129654824974),(1934,15704416362),(1936,80273610948663),(1937,1982551),(1938,14497275975),(1939,1982519),(1940,11142189240628413808657),(1941,12215058456),(1943,1491059),(1944,1008905284121591904),(1945,16644980918),(1946,136354475171936),(1948,98967590600806),(1949,9298276025712023183453),(1950,27505239328232134907518993),(1951,10551947470166701629457),(1952,32342123247851515010080785),(1953,1094500068475199642),(1954,3367548648892260790728930442054176270729756678),(1957,9298253512116429856951),(1958,1121529911972405426),(1959,1135043461982658745),(1960,73450914497709894297575559),(1961,1441214007528095791),(1962,1441187618913443865),(1963,8265069139324829949967),(1964,2914842299064660647967),(1965,1288072927291629590),(1966,2398328957001978265617),(1967,16242098231),(1968,109412398870107956040917039),(1969,138555110088899),(1970,1099011913835569335),(1971,118761685672083),(1973,76169411027718040785748122),(1974,1288055334031802385),(1975,936862535503716491),(1976,9150593985088197378200),(1977,932341341543014539),(1978,2398346971400487747601),(1979,842268248410013742),(1980,1080962878159519856),(1981,1058458625931436205),(1982,932341341542989959),(1983,1002758937318736161087940681743),(1984,121508585685149),(1985,1080992017096835255),(1986,131953610063959),(1988,100065759387672),(1989,788225053955334286),(1990,842269349196734606),(1991,8929287110394796916875),(1992,1445717610041507888),(1994,1062978719373934731),(1995,34156139337732942140547119),(1996,9298140877039728304144),(1997,6936682921528617173085),(1998,11843057419692470886414),(1999,96723363809133160428929071),(2001,34155733486838174628380719),(2002,12214992912),(2003,12885426231),(2006,309514329630133965006056054801),(2007,9664389136),(2008,14631485530),(2010,11584825526706659303450),(2011,1058460275534078091),(2012,96725208226785323703984142),(2014,16644177936),(2016,12215091228),(2017,981871590655615111),(2018,6863008500583537827867),(2020,9150639005139001606187),(2022,133602945179801),(2023,8855491110951476633678),(2024,1445717609303212111),(2028,9298212975316300472413),(2031,1288061931101593614),(2032,601707776203323071159241900200),(2034,3630860834290194806941325063348253),(2035,73450656238788712510881960),(2036,14362574876),(2037,8855491099955487432747),(2038,279805582297415712286745813009),(2039,7600896314764337471503),(2040,279805884750195533073965260814),(2042,37783101309056311880015901),(2043,981883686357368922),(2045,16644685902),(2046,16242032718),(2050,12885844032),(2051,136353804714048),(2053,9298275991627162722397),(2055,9298239962829606887517),(2058,16644784218),(2059,46528334626506628647457288874960748550),(2061,684603224963620951),(2062,9298240005716868702286),(2064,8966140039754874568843),(2065,74961075593972016821092472),(2068,623995230898868868974619549850),(2069,968389382431506615),(2073,9298276039463033037010)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165457c834b165d 0x129c22b8e2718a2 0x18145f9807b1c8a 0x39fc11944a38aa2) (w 0x2bf45f28efd0946 0x16545f987bb094e 0x3fec199807508fe 0xff45168aaf1452)) (q (w 0x154429883cb0812 0x14a2199c4e10a0a 0x2e41cc8333144e 0x9742c1857f1062) (w 0x2e634290150122 0x2e212ec1230535 0x1612048c0910d96 0xf0c1e28f6311f2))) (q (q (w 0x2465a080908173 0x162214dcb9f0edd 0x24455143338b46 0x2e9c17c89088733) (w 0xf1657a8f5285f3 0x33a2251cd311815 0x132e27f8501094e 0x340403281390385)) (q (w 0x1f0c51644e19dde 0x15fe3ff80911546 0x11fc50545838da6 0x181634b87dc8b3f) (w 0x2ae409c81c306c1 0x3302251cd310946 0x26b448f884f1a3e 0x167a34bc9a312b2)))) (q (q (q (w 0x167e23284630822 0x2f7a2c6c58d13d1 0x23c6f543c5878a 0x1ca44518855051a) (w 0x1a764af892513c6 0x390a368c135030d 0x17342674729826a 0x1eec5ab8b951446)) (q (w 0x252c20885511922 0x250c4a9894d127a 0x70a2e6c9490daa 0x1b542bf4235846a) (w 0x14dc62b8dda9063 0x27143de48498822 0x197c28285971bb6 0x2124253865709fe))) (q (q (w 0x1ffc6ea8df319be 0x160c41885511ba6 0x5c411a83669063 0x21261648e0f09c2) (w 0x173441882c91f01 0x24419985830afe 0x35a430f88488b9b 0x17344a089cf0666)) (q (w 0x2722418c7ff0122 0x15444ae86d51f2e 0x1b5c4ec860b1342 0x27444e988311206) (w 0x15fe2c1857f0b9a 0xe6c14383691c11 0x114c2248b448b07 0x190626d86408b9b))))) (q (q (q (q (w 0x136e26d84e71ec9 0x28b41648f810665 0x24459544e78732 0x212636a84e69063) (w 0x238609a817706c9 0x1d3c5738c911ba9 0x85c368807b04e2 0x8cc2a8828d11c2)) (q (w 0x2cba470cddb1ba2 0xc747d148f9811e 0x3c0c08b8a3891ff 0x376c1468df1011e) (w 0x2de43688dd11ba6 0x13fc26086550386 0x240e11d82170466 0xa346f888f91921))) (q (q (w 0x23846ed8dd10d3a 0x240c282852b0d2e 0x180c10b82330aa2 0x20c42e686d30bfa) (w 0x112422984e70666 0x21242bf86410b0a 0x9c234bc4e70dae 0x3a2234ec28d1fde)) (q (w 0x1a7411982391c1e 0x13fc4df890d0caa 0x1a7649b821709da 0x13b411c8a991d11) (w 0x9bc2e58c9e9063 0x2a344188233051a 0x2c5c34e85050d56 0x2534648847f0f8e)))) (q (q (q (w 0x24f44a489371286 0x1a5c19980910aa2 0x85c2fe84e70da6 0x161422484530c06) (w 0x21246c3857f0c82 0x1a767808a968667 0x11242fe83331ef6 0x139c320858508a6)) (q (w 0x1b5c34b857f1092 0xa745b8433389ce 0x2143a844498106 0x25a440f84570906) (w 0x139e2c1839e88a7 0x3bba2bfca750665 0x314a2c1cd0100ca 0xccc1cc86bd0ffe))) (q (q (w 0x29047a945858afe 0x1a5e36783328c83 0x35aa17cc53105f1 0x3448446bd8716) (w 0xbe47e683110672 0x28842c383cf0b9a 0x1af426d82c90d2e 0x15fc1cc85850666)) (q (w 0xe340b68d0085f3 0xccc2bf839905f2 0xbe63ff861e82db 0x5b619986cb02d9) (w 0x5400c8c2d1abd 0x26641de83bb001e 0x24ec05c86570cde 0x2440b683bd0776)))))) (q (q (q (q (q (w 0xc641598ba48123 0xa0411940b9862e 0xcce1de8e2e82db 0xe3666586731fc1) (w 0x25221ccc691123d 0x2f6226dc88306ee 0x3e745b8457f9616 0xa347ac828d152a)) (q (w 0xdf435b4585811e 0xc141818ba48b0f 0x17367ce839e860b 0x2b6a337c55713a9) (w 0x1e1234bc083053a 0x22223a8c5130a2a 0x1dda418c5690316 0x12a43ac48498632))) (q (q (w 0x1d6636a8b648953 0x25aa470c6f50755 0x3c9c4988193051a 0x1e7a47cc75913ca) (w 0x286a266c4cd09de 0x110c31c44ef8d96 0x12143dd87e70b32 0xa406780fe8887)) (q (w 0x1e7e0c182730302 0x137c35680410bc9 0x26bc1f183d109ba 0x1e7c040808f106a) (w 0x10d42218a3f14da 0x1ea43d6870d077e 0xcf428c84ff0a02 0x27d44ca89f70202)))) (q (q (q (w 0x3c8c4e185051326 0x27944578f271262 0x106349862f0eb2 0x78c1dfc33b0629) (w 0x85c117826f1e1a 0x1b2c33d422f84d6 0x137618a82110d5a 0x14ea26fceeb0361)) (q (w 0x4f44ea88890ab2 0xcec26f8117029e 0x1e3c15d822f09ba 0x64c13584e3181e) (w 0x24c46ba875913ca 0x27dc57e8a6d1e4e 0x14041f184ff094e 0x1466457808f135e))) (q (q (w 0x35d413584ff0d86 0x24c4457808f135e 0x1b0e4e1862f1e4e 0x1e141928cc309dd) (w 0x1db42218a951ea6 0x25ac474899313ea 0x279479389310326 0x12145c5470d8eb2)) (q (w 0x1f3c59287730406 0x41402986e1073e 0x60413880f701f2 0x29b4361818304e6) (w 0x10442f870d147e 0x23a44c989f50d26 0x64c4b58f230a0a 0x27944578f271262))))) (q (q (q (q (w 0x118a020cb650eb2 0x15542cc4193811e 0x1b4c5b246c388f6 0x1060208a130e1b) (w 0xc4427f82ef0cf5 0x25aa177c6ad0d96 0x6d233dcb650dae 0x172462e479f8a56)) (q (w 0x200c2a88bde8f53 0xd34444875f02f2 0x16c0328371008e 0xa0450d8a0d042e) (w 0xbac17686cb07d6 0x264c4fa894f05a6 0x19ec3ac89e511d2 0xacc3698a130b62))) (q (q (w 0x4479389310622 0x2b1444447ad96f6 0x152c5068eeb0aa2 0x2e441578a1b1b5e) (w 0x3c9c498867b13ee 0x445098b7f0b62 0x1b2c54e8a1a8f9f 0x253c78389d50b56)) (q (w 0x24fc4d7829d0f9e 0x2a402f8063106a 0x16c43d68061012a 0x7bc3698a13140a) (w 0x3c9c498831503ea 0x1eb63ac89e50cf6 0x180441a848b1539 0x3d9c1d18d510146)))) (q (q (q (w 0x284c2d889f71436 0x1d644f2867b0da6 0x70415e8dff170a 0x2dfc18881f50f5a) (w 0x24c418a81ef132a 0x37d2300c6cb1e4e 0xe8c5bf47cf96be 0x20d21d1cf271262)) (q (w 0x166c55584791da6 0x2752481c75913ca 0xd340968b6f1c92 0x240c3e386f706aa) (w 0x141429585270086 0x96c1d184ff0a06 0x18041408bd5042e 0xaf406d894f1bfe))) (q (q (w 0x7045c280e101ba 0x284c33d89f70f5a 0xc540fa81ef0da6 0x26545bf83110566) (w 0x2d22021cf271262 0x36e76480b117f6 0x1e3c15787611679 0x22bc06d8d6101c2)) (q (w 0x2dfc18a81f50086 0x31e2021cf271262 0x4cc626888908f2 0x1d843c789d5055e) (w 0x318c0c3894f1a6e 0xc540fa827916fe 0x24c433d875913ca 0x36e02182871e4e))))))) (q (q (q (q (q (q (w 0x3e6a13cc0c9202d 0x27540388bdf027e 0x1dbc5f088891642 0x28346ab8371008e) (w 0x253c36583eb1436 0xbac17682b10f1e 0x27d40ed8c2f0576 0xa1c1ca88e91326)) (q (w 0x19ec06d88af0086 0x7d40f7875913ca 0xc4415985b1062a 0x1b4c5098f271262) (w 0x175428282ee808f 0x2e24573863b0b36 0x2222038c7730eea 0x1b2c6988a1b06fa))) (q (q (w 0x97c188801105a6 0x20d42458071073a 0x7bc0238dff053e 0x2dfc3698a13062a) (w 0x10c1438f271262 0x36e33d875913ca 0x2e144a78d5709dd 0x122c03880db0382)) (q (w 0x11c6ff829f106a 0x7d45bf86d31426 0x10c143831503de 0x19ec3ac89e5132a) (w 0x24c2021cf271262 0x1792023cf27062e 0x3dc3764071880e 0xac65c6859881b7)))) (q (q (q (w 0x10c19882d3008d 0x3c9c498878f03ea 0x31ec59a866e808f 0x11c506860b16fe) (w 0x8ac114822d129e 0xc6433d875913ca 0x24c419d83311bfe 0x284c02186ab1e4e)) (q (w 0xaf63658a1b0da6 0x20d44d7829f052d 0xa5e2ab80511922 0x18e454e86091f1d) (w 0xe1441a829d0916 0x27545bf8b35008e 0x1dd45c48ae7052e 0xc644a78a2b0ee6))) (q (q (w 0x24c419d83311bfe 0x19ec3ac89e51e4e 0x1b4c50980430d56 0x11e15e86cb1436) (w 0x20d2175c1411dd5 0x28344d78e790146 0x2f7c64884790916 0x22241be85690b32)) (q (w 0x2b9c14b89d505d6 0x139c3b787751642 0x284c50d82bd008e 0xcec6ff86d30d96) (w 0x27dc02183190662 0x19ec3ac89e5132a 0x10e5b28f271262 0x279428a85130081))))) (q (q (q (q (w 0x10602189110eb2 0x91c1a5811919c9 0x9bc5f482df1e8a 0x2c5c5c4839f073a) (w 0x1f042e585db14b2 0x166c53d8c9f0f8e 0x1bf413c8ca6808f 0x3bc42f941198116)) (q (w 0x81a13cc2190c1e 0x7fc6bd401f803e 0x9c406780530052 0x2c5c0c1818104e6) (w 0xcaa0ffc2df0e56 0x1b843ae80f70702 0x264c4fa86e90e5a 0x9ba103cf2711d2))) (q (q (w 0x3c9c498824711d6 0x4ba14bc0431222 0x1c5c3c285630aa6 0x1bb2097c0070dda) (w 0x9c4067802900a6 0x29b47ad818104e6 0x1e3a15ec08f147e 0x24c42718c63014e)) (q (w 0xcae5bf80431e4e 0xd2e00588db1ac1 0x1f521c0c319190d 0x1ac427742098412) (w 0x303c15d8b828747 0x101e27f850109ba 0x217c020832b1705 0x13fc1f18407067a)))) (q (q (q (w 0x24c42828d750a02 0x1c3450988f91e4e 0x2dfc5b280431222 0x60408b84de89bb) (w 0x1e3c4578519045e 0x27dc5c188db0656 0xcec27f88f9072a 0x1db45368a3f0662)) (q (w 0xf8c2038319152a 0x2dfc5b28d750a02 0x10c4888f271262 0x1d643868a130cf6) (w 0xe7c0ff839c845f 0x1bd40bf41ff94b2 0x1ba4103874f1242 0x27d410e836d04de))) (q (q (w 0x23e433d88e91326 0x10c488870d1426 0x46608c817e8657 0x166c0e68207090e) (w 0x1bd457387e704f2 0x1d3c53687d90e26 0x264c4fa87490e96 0x281426e8fed11d2)) (q (w 0x27943868a1311f2 0x2444043808b0eb2 0x19ec19283210086 0x5843a28ce489bf) (w 0x28fc3e3817f0b2e 0x39c08487110e2a 0x11c24387850072 0x1bbc0e682070dfa)))))) (q (q (q (q (q (w 0xcac26f82971e8a 0xc84192831503c6 0x27d41cf839d0632 0x3c9c49888e91326) (w 0x21c04584350cf6 0x3fb441a8819141a 0x23e450284dd10be 0x10c488870d1426)) (q (w 0x8bc6a8875913ca 0x1ec5b2899513ee 0x81c08c404796fe 0x27d41908325039a) (w 0x3fb433d88e91326 0x284c47c8a0509ba 0x22c3ac89e50e1a 0x39e0218911010e))) (q (q (w 0x1e1401c80e90219 0x1b9437681cd0df6 0xe6043808b194e 0x3dc08580c902fd) (w 0x174c2f586368193 0x1e242ed81e507be 0x39c06486e50072 0x2b9c13c859b090e)) (q (w 0x1f345ca87131712 0x1dcc3ba8a3f14da 0x2834023876d0ee2 0x22c04388351032) (w 0x23a44c989f51fda 0x284c47c875913ca 0x1a3402189110e1a 0x217c26e845b140a)))) (q (q (q (w 0x27dc1178d51086a 0x1ec5b2899516fe 0x1d8420c8bec8073 0x62c444855913aa) (w 0x165c5558479106a 0x279479389310b36 0x2dfc3868a130eb2 0x2a1c6ce404789ba)) (q (w 0xc6418a8d37030a 0x11c3e38a59073e 0x1ec01c88af030e 0x23e433d8f271262) (w 0x10c488870d1426 0x2dfc4fb822f1aa2 0x3ee201ccb65132a 0x61a043ca59162e))) (q (q (w 0x8bc6a880a1008e 0x2d944ca8b7f13ee 0x21c3e38aab106a 0x10c48888f90072) (w 0x137479389310cf6 0x1d644f2870d1426 0x3262e58636808f 0x1db4139839d0746)) (q (w 0x6043938a3f0e9a 0x1c3450988f90cf6 0x2d9450280431222 0x3e4094820681cf) (w 0x1da43a28ad706fe 0xc5439886ef03c6 0xc64190832502c2 0x264c4fa839f073a))))) (q (q (q (q (w 0x166c243885f11d2 0x39c50287df04f2 0x8bc6a88819141a 0x20d45b2899513ee) (w 0x11c4578b7f1556 0x279426e87c70b2e 0x23e404387f10eb2 0x10c488870d1426)) (q (w 0xe479389310cf6 0x3dc10f812e81d3 0x60c1388ab701f2 0x3a43b68a3f14da) (w 0x27d440c8a0d01ce 0x10d442f88e91326 0x2dfc4fb822f1aa2 0x165c3f88b65132a))) (q (q (w 0x2aac41a859b090e 0x23e401c80870f8e 0x24c433d80431222 0x1c3450984dd1e4e) (w 0x11c457875913ca 0x275409680e681d3 0x138c06e8beb129e 0x274607878f11b6)) (q (w 0x11c45780e9012e 0x165c5558551106a 0xe404387c70fe2 0x1d644f28f271262) (w 0x1c3450988f90cf6 0x13745bf80431222 0x14041f184068073 0xe4295833d1aea)))) (q (q (q (w 0x1c340218f271262 0x3e0a01ccb6516fe 0x11e28082ef07fe 0x186a073c52b067a) (w 0x22bc2f685131062 0x64c649859b1786 0x2b9c5cd826f1446 0x90c5368b571712)) (q (w 0x1dcc3ba85d90b96 0x3e8c3bb8dff0eda 0xc64198833b152a 0x264c28083d3008e) (w 0x281448888f90cf6 0x279401c89af08fe 0x2d94073885f1426 0x1d64021870d16fe))) (q (q (w 0x166a023cf271262 0x23c0ff80e98f8e 0x264c4fa88af0082 0x244447c867b11d2) (w 0x279401c89af08fe 0x2d94073885f1426 0x1d64021870d16fe 0x2dba020cf271262)) (q (w 0x61c18a818b030a 0xe7403d8bc30632 0x1f1c52c8087073e 0xd2c02385050b36) (w 0xe44d7847f0082 0x1c3450988f916fe 0x1d644f28f271262 0xe602189110cf6)))))))) (q (q (q (q (q (q (q (w 0x3ad2015c1470055 0x23c60c40418022 0x11e23f8b428087 0x3072073c37d1ea5) (w 0x28f2084c40307fa 0x52c2a5410d851e 0x4be2ab85368233 0x1ef20b0c88f181d)) (q (w 0x2a40e24193973e 0x1f8c23b42079efa 0x90e200896c845f 0xc440fa82c70381) (w 0x157c7584279862a 0xc4214bc55712be 0x61418a432b8676 0x133a0c2c143152e))) (q (q (w 0x34761437f98e6 0x8b42ef43a38026 0x3d0445143df8746 0x1012201c82b13c2) (w 0x2a403544058816 0x101e2138c4d071e 0x25da21ac1171691 0x45c60c44dd8cea)) (q (w 0x2c3c2a28c0d0816 0x4b46468ab489bf 0x13be3438f3889cf 0x232a289c1471721) (w 0x9745d14515814e 0x158e09c8ade8a33 0x3e2a2efc29d0c71 0x13d40bf45eb845a)))) (q (q (q (w 0x1806212854e89eb 0x173230dc3191f45 0x14146c845cd8606 0x19d62ab8c908cdf) (w 0x14f233dc48b0b31 0xa7459845598ab2 0x109429e895c8d63 0x1b54557453d8816)) (q (w 0x17846dd83508dc3 0xd470b46e986ee 0x2c843748937174e 0x16643e387bd0dee) (w 0x45c239847708f2 0xd463e84748dd3 0x2bf43dd8ba71c2e 0x45c43886e90a7a))) (q (q (w 0x1b844af8701030e 0x3d34557453d92de 0x5641658a8d01be 0x1ba421284290a7a) (w 0x1b844af8701030e 0x371a29ec96f10e2 0x4c409988c3150e 0x14f629e818712c6)) (q (w 0x141e28385090f09 0xb4625f84bd05a1 0x23da25fc1230ab1 0xff6239847507fa) (w 0x15662a28e670a91 0x278a374ceef1d75 0x7d436586cf00ea 0x3de417883108dfb))))) (q (q (q (q (w 0x1c060f789f31db2 0x28fc0c0807b17a9 0xc4418c8c390eda 0x45c1ac8a61115a) (w 0x25a437e8a1703ea 0x1c041c488870706 0xe0c6088eba8707 0x3aea1c1c70104b2)) (q (w 0x1ee2380c3831a02 0x1ba209cc139027a 0x1ba2386c3830452 0x198474f46e980ca) (w 0xcc44b48e53142a 0x285c18c832d05ea 0x274c2af8279110e 0x3de437487b9029a))) (q (q (w 0x285c0f789910e1a 0x4e444383830dfa 0x3aea09cc1f50e02 0x3de209cc139174e) (w 0x2532196c32f0672 0x15a1c1c9d3025a 0x12f46d440578dae 0x1ba6146826e8cc3)) (q (w 0x324a37ec6870071 0x8e430346f38de6 0x33240c047018852 0x33e2386c0810916) (w 0x1bcc7a94711884a 0xfe01f81148de7 0x2a4238ac31d1bd5 0x1c5e11b82810416)))) (q (q (q (w 0x2722396c23b1c0d 0xcbc6b147318b32 0x152c5dc854e8e97 0xa745238cba8eb3) (w 0x9fc150889a8ebb 0x3fc2150c2bb054a 0x2bd464b47698906 0x27044f14771873a)) (q (w 0x1e3e1be83c48f13 0x1eb650b828d12dd 0x257a3eace711145 0x3afc4f147e39bbe) (w 0x4f45c648319c4e 0x3dd44174835829e 0x36ba42fc9651152 0x11a11dc23b1782))) (q (q (w 0x10444c2488f8b92 0x47427a8d04915f 0x22a427acafd147e 0x2f6a465c68d0eda) (w 0x57435c825509ae 0x200c0b381650b0e 0x27ac08e84f50e32 0xe7410288dd1152)) (q (w 0x1a34344837d1872 0x232c4b2855f0d06 0x10c119411d8d1a 0x34043ff85628087) (w 0x13b47f483891ad6 0x4742998f230592 0x135e241846284ab 0x13d631b83f50411)))))) (q (q (q (q (q (w 0x95627682551bcd 0x384560832b0719 0x30b456f89830b86 0x28c2195c2c918a6) (w 0xcac79184ed0d3a 0xcae2768f230d5e 0xe361068ba11e15 0x14cc12a832b16c5)) (q (w 0x1ada12ac68d1292 0x39451a8d050952 0xd1c7f484db0abe 0x1a34344869109da) (w 0x2d6c581871b0d06 0x4b461587231642 0x277c0d6885b034e 0x1052072c68d190a))) (q (q (w 0x143c2f684f907aa 0x157433587850d6a 0x12bc5f2853f0ab6 0x1d4c3c887f7000a) (w 0xe8410282450dde 0x1e9c3b68a2b1aae 0x1c9451f8b5b1642 0x1a4407e8c2b0e46)) (q (w 0xdc409686830d12 0x1c8c5818351069e 0x3fa40d0885b1856 0x3944b2811d06e2) (w 0x13b40968c8513be 0x27ac454898711ba 0x243d540e58d1a 0x1040608c4c823b)))) (q (q (q (w 0x38140f781fc8183 0x3ec40728a08834f 0xee423b40e58d1a 0x111c23a41ad876e) (w 0x2b1c65441fd88ee 0x46c561432b83ee 0x2f943248c96876f 0x2d6c590834f07ab)) (q (w 0x2ad409687231606 0x1b4c7fd44158aae 0x4c77c8c0e8953 0x21847e683110672) (w 0xb7448686dd0802 0x1a46cc44af8592 0x1eac60880ed00c2 0x402c14d839a8a1f))) (q (q (w 0xe241b4811713ae 0x3b5c18585931b02 0xcbc19c89090ffe 0x1b7454683191e96) (w 0x3d8c16482dd0a1e 0x166214dca1d12da 0x53c23c89d70326 0x287408b8c4d106a)) (q (w 0x1ffc11b89b88327 0x3f342948e01181e 0x1004430829b095e 0x1b347b182c905ba) (w 0x29347b2429b8da6 0xda40a680df171a 0x1b41f8863d0712 0x83476e83190616))))) (q (q (q (q (w 0xc44484874b0ffe 0xb2416e8e73062e 0x257c36986cd1ec6 0xa6c42a86cd13d2) (w 0xe3c62683668537 0x12be3698a508617 0xb24546838d062d 0x143e6808c1104b2)) (q (w 0x20043fd805513ad 0x143a02ac3690cbe 0xc42287cf6501be 0x154270888b0702) (w 0x243428840558592 0x1b7428780550a0a 0x28747b182c905ba 0x64c810898280ab))) (q (q (w 0x160c1858369120e 0x12bc121840100aa 0xb2416e829b0202 0x15636986cd1ec6) (w 0x383c0b08a871461 0x2e9a0c9c2c905ba 0x1b4c0c9429b806a 0x1b6425480550d9a)) (q (w 0x1afc680405580ae 0x30b432c8f4b0a86 0x2416484310ffe 0x14e43984193952e) (w 0x1db43ba8afd15ce 0x14f47b28f9f094e 0x1b7c7e18b8d0d4e 0x45c76b86bd0712)))) (q (q (q (w 0x17ec77783671c32 0x8cc0f98a970632 0xc45e3840b03ea 0xb7614d82c9062e) (w 0xb7432c86511e95 0x11dc0c984790bd2 0x7d4018832b03fa 0x2a5c164831703e6)) (q (w 0xa6c2d341938536 0xc45d341938326 0x35ac1c4887685bb 0x14044d98e87190e) (w 0xcf436589a3134e 0x3fec36a83310d56 0x256454b83190536 0xb740c98ba703e6))) (q (q (w 0x3fea185c05500ae 0xc2c3ff86590d4e 0x15c54b82dd0326 0x29c202ac0550592) (w 0x9641c681939dae 0xbc410682c91822 0x196435f8f4a8617 0x3be458943818592)) (q (w 0x83417883811dae 0xb242c183170622 0x3b5c5ea89088953 0x143c18b820d05ea) (w 0xb2418885bd038e 0x219473d88b2895f 0x1dbc51f81811142 0x39ec39144e18eda))))))) (q (q (q (q (q (q (w 0x21c44ae896f0302 0x1ec270839b112e 0x45c0a68143095e 0xda418586bf0712) (w 0x143c17a8ed70632 0x8342de84a9038e 0x12be16483170622 0x3b5c2578f091211)) (q (w 0x16f40e3850f05ea 0xc5c188820d0952 0x19140e044af8592 0x30b41c083bb1a02) (w 0xb2418b8311095e 0x15602b80550952 0xc4418b830b1a01 0x1545bf430b8592))) (q (q (w 0xcf4296803e8703 0xd6e1ad8efe807f 0x390a254c0ad030d 0x35446a444af8296) (w 0x7cc1df44e187a2 0x30c01e81b0877f 0x6a62e081a88a1f 0x35b20c9c1931e15)) (q (w 0xa347f545118ffe 0x14f61978c2e8a73 0x3592271c00b09c5 0x54020455d8016) (w 0x158e5b486328083 0x34fa2c3c0091021 0xf1c11245938abe 0x7860f083a2844b)))) (q (q (q (w 0x3021d1c1bb0e5d 0x2c46a240c1802a 0x68e00a81a28b4f 0xfa2fdc1470c39) (w 0x16ec3c5403f8782 0x18ce147870c8c3b 0x1002324c0850ed1 0xf2c11244018d26)) (q (w 0xf2e00a8710844b 0x41a0d1c0110345 0x291c0c041078d26 0x3052328c0810516) (w 0x2bc0f8466b8a56 0xe2c1c38ed683e3 0x16d60a785b4870f 0x60a079c16901e5))) (q (q (w 0x2a2c5fc41698f9e 0x1845bc81d08d3b 0x241423946dd847e 0x46c619470d945e) (w 0xffc10847119fbe 0x1c665fb88b287ff 0x2aa2397c68713bd 0x62c417473181ca)) (q (w 0x1da634687868e97 0x2ad23c5c4b509fd 0x248a30bc3710c2e 0x8ca3d3c85301f6) (w 0x1fc41447ab9f1a 0x1f3e40e881f1072 0x2254459807f112d 0x4b476747f79142))))) (q (q (q (q (w 0x1304166865c8ff7 0x82e1058c129003 0x2762408c41109cd 0x23c3d548619d02) (w 0x25a418f8a149197 0xc0c515431f925e 0x20ac71387ce91b7 0x22b414e88148f9f)) (q (w 0x1fde3fb88e9912e 0x7bc59d82131a81 0x23e67ab88a291d7 0x26b2481c5571365) (w 0x254a482c8ad011e 0x24465b5886f06fa 0xa12481c9031341 0x25c0d94207840e))) (q (q (w 0x18dc23f901c8367 0xdc405b49318c76 0x17f40d48606816f 0x235e21388d68353) (w 0x24fe0a481451185 0x25624a7c68d12b5 0x348a4bbc96908fe 0x11fc4a649938856)) (q (w 0x18961168624932b 0x280a01fc0f3007d 0x1d12079c9ad15de 0x269e2cb859b08fa) (w 0x14a46a88bff0529 0x35b43ff8c15083e 0x34e408b834f0566 0x26244f68a830a92)))) (q (q (q (w 0x45c7a14295897a 0x197c32d82b3069e 0x12f414a85510d6e 0xa565908b0313da) (w 0x346465583f70e89 0xa3423f82bd1922 0x3d4c3ba8ae70eda 0x9141d149af86e2)) (q (w 0x14e1a7834d00a6 0x163a980050745 0xd42127c3f3049d 0x3bf21a6c6b90ece) (w 0x1a1c4c443a38daa 0x232e03d88ca8ecf 0x248a4dcc6890049 0x120c2ef49bf9f8a))) (q (q (w 0x270e14686389383 0x98e131825b1ddd 0xe6c2cc824f0b2d 0x1c6c3b687bb073a) (w 0x1c6e1b78723147e 0x92406582db199d 0x59c0b2839b073a 0x242065c71f14b2)) (q (w 0x2c71e416797ce 0xb6e02b8fa48493 0x207c41682fd0195 0x205c35b86471f4a) (w 0x1edc57e86f71006 0x157c2c981231cd2 0x32e16d881f06fa 0xb6e21b843f0be1)))))) (q (q (q (q (q (w 0x18ea21bc69b0405 0xfe61fb83f90fc2 0x2b9c33d815f0175 0x13fa2c9c48b0e0a) (w 0x316228fc4b50a3e 0x154433d45f188fe 0x4241e8469b95ce 0x32e41a846b7993a)) (q (w 0x1f866268c3e8e3f 0xe32416c68b1231 0x9ec589438d8462 0x1840e18b851aba) (w 0x190c416835312ae 0x25b2416c1870a66 0x257c29189c58cfe 0x104414b86230996))) (q (q (w 0xa5e4b3896b12ba 0x384c01881d503ed 0x32fa265c1870a16 0x17ec1b381770d8a) (w 0x17ee0c380630232 0x230c61f84cb055e 0x61c18580310a16 0x142e19d89c48997)) (q (w 0xa5c461896f0a26 0x25ac03d896306a6 0x207c59b8e130466 0x1b540db42979c8a) (w 0xbac33f896d067a 0xc5472282970a16 0x61c4b184cb1aba 0x230a14bc30b12d6)))) (q (q (q (w 0x35dc7768b7900c6 0x8c41b282eb04ca 0x132e15d89631db2 0x25ac265850b0629) (w 0x391418a83170616 0xaba265c1871aba 0x2cdc22d84cb06a6 0xd4e18581871aba)) (q (w 0xb1c59b845b055d 0x25ac4ae882d06ce 0x61c1a980310616 0x1cb41328eec8997) (w 0x61c03080630bf6 0xd9a132c4cb0616 0x230c5c282c7071a 0x258c1a9803104ca))) (q (q (w 0x15dc0bc4265830e 0x136460380f109c2 0x341c77b81131aee 0x96c72288c30dba) (w 0xb1c15d835703aa 0x257463388df047e 0x99414b8061105a 0x258c0c3830b12d6)) (q (w 0x1b4c557423f92ae 0x148c447895e84b7 0x25a4556864912da 0x8cc4b2807b04b6) (w 0x2ac01985010a0a 0x26440f800b166e 0x2aba132c965129e 0x371c28082978a46))))) (q (q (q (q (w 0xb746e742bb8066 0x25ba1abc96506a7 0x31444bb85570d9a 0xd5c49b812d14be) (w 0x2574132889700f6 0x341c25385010a0a 0xcc15d895f1b8e 0x139c3518a5e86af)) (q (w 0xd4c49b438d825a 0xaec4af8357071a 0x14046838505094e 0x259403d895d1b8e) (w 0x9960198265112e 0x253c15dc4bd1a0d 0x230a132c96504ca 0xfc21a9c05f0276))) (q (q (w 0x157446143579572 0x9945f3860100c6 0xe366e2895b097a 0x257c4b783771a39) (w 0x1d1c2b685710aa2 0x197c28286b70212 0x24dc32d8c151aaa 0x230c438814d01ba)) (q (w 0x258c1c6805f06a6 0x256c25e826512ae 0x30d455741099b8a 0x14c43548a8c86a7) (w 0x246426082cb0cb6 0x2abc295851d0d1e 0x13fc1a988c312ca 0x13046aa850307c6)))) (q (q (q (w 0x37421a9c2651186 0x257a1c6c05f18c2 0x14042828c45052e 0x24dc096881f12b2) (w 0x257a14bc89712ba 0xa5c1e986e116c2 0x207c1c68937025a 0x29404a8959112e)) (q (w 0xd4c084895d0152 0x24dc02a8dd0852f 0x25744b48633025a 0x207c14b82330212) (w 0x1824370895f04b6 0x2cc52980630c06 0x116c44b829704ca 0x2cc04b83528167))) (q (q (w 0x96e02b8dc68167 0x12e474e85730e8d 0x14fa132c3c91d46 0x12a444b4297825a) (w 0xd4e02b8117025a 0xe36145808103fd 0x1ab225cc14b0951 0xf419e811509d6)) (q (w 0x28241be8882807b 0xe0622d83808997 0x261c46e89eb0719 0x22b21c6c8a9105e) (w 0xf226cc8330102 0xcac0fe8a8b0a5a 0x179201ec09d001e 0x6745bb83c90da6))))))))) (q (q (q (q (q (q (q (q (w 0x36547fb44eb822a 0x1b4c3658cf311e6 0x1c0c76b83cf0a1a 0x96c0068f3110b2) (w 0xe043858e21004a 0x7d414182870012 0x99c2fe450b815e 0x84c75e407980f2)) (q (w 0x24005800f0a16 0x142e05781f50506 0x7d4289c3310629 0x142e0fa87930a16) (w 0x92201c4031285 0x1524398456d8e62 0x5d4365858e8bcb 0x3c296811509d2))) (q (q (w 0x66c4f74175867a 0x1b2c2ff89f313fe 0x17044a3823d0da6 0x15440ba85bd03ba) (w 0x8cc1c0800904b6 0xd401881fd005a 0x1e4c0f9832b08f2 0x1a344f641758a16)) (q (w 0x13ac01e419b804a 0xb401a81f3067a 0x37ec32985e4807b 0x12945bb803f0312) (w 0xbb4169803d1726 0xcac01286d30622 0x66c296811502ea 0x7f4005838103e6)))) (q (q (q (w 0x3c28580350062 0x1b2c19e8793005a 0x25242098a08805b 0xf64c389eb13be) (w 0x946e4899f0d1a 0x5ec36580e4807f 0xdc4545885e822b 0xfc5048e7904ca)) (q (w 0x18bc4f681150d96 0x3c8c12d800f00ae 0x142c119817b0d1a 0xe0401280fd0b22) (w 0x28ac5208a4a822b 0x66e0058e9a82eb 0x35d4012802d2035 0x36da0fec6d50a0a))) (q (q (w 0x1b2c3e38a0914b2 0x20bc4a481fd0b36 0x1f1a11ec6d314d6 0x13242cd84b9071a) (w 0x30046c780550a0a 0x29ac11e83811aea 0x8f6369800b08b6 0x2e1a132c45b00a9)) (q (w 0xf9c36986d5015a 0x1e7c6ba42d39aea 0x9416986d500ae 0x3ec211ec23d0d1a) (w 0x282401f8ecd1cf2 0x2b9c2cd84790d96 0x2a54346877503fa 0x1b541c08dc9004a))))) (q (q (q (q (w 0xc6411e809d0da6 0xe6c143826883fb 0x1aac6ba4269873e 0x2f1c66b41fd83fa) (w 0x22a4254818b1936 0x1a3442d8949022a 0x26d40168dc9004a 0xb604e86d30daa)) (q (w 0x2740168a870701 0x2a5c4358502805b 0x119c64d8cf30702 0xf3c2df86ad0d96) (w 0x2c01685bd0b86 0x34f41c0402d8da6 0x104c21889470dfa 0x1b2c64d89ff08ee))) (q (q (w 0x26044f689f313de 0x242e183cf0b66 0xb43ff809d0da6 0x456135823d03fa) (w 0xfa176c9b50701 0x45417689b50d96 0x9ac11e81fd005a 0x11d2016c6d30daa)) (q (w 0xf9c5c38037017e 0x7d4141850b1aea 0x2fe36986d5015e 0x8cc01689dd1369) (w 0x100a08ac6d5017e 0x21ac4e4826505a6 0xb44f1828d0016 0x2fc11986d30daa)))) (q (q (q (w 0x7f608a8c011aea 0x35d41f386d3170d 0xab211ec1150daa 0x3cf4448841b042e) (w 0x12f44a189c903fa 0x2b445186fd04ca 0x354408a882b047a 0x3c6ba83e71802)) (q (w 0x278c14689df13ba 0x8cc36986d5005a 0xb44ef8df9017e 0xb605f82330daa) (w 0x31442ab86cb12dd 0x12f449b895d06a6 0x257c22d86fd00aa 0x141402b89650daa))) (q (q (w 0x96c60084a71aea 0x2047de402d805a 0x2408841159dfa 0x2b7c06f830a8223) (w 0x180a0fec2c9185a 0x29ca11ec429071e 0x243212dc0090152 0x382a132ca8d0d56)) (q (w 0xda44888233050e 0xab61cd8f9f073e 0x30f42d48d131e45 0x154439b840b15a6) (w 0x3464766859710f6 0x1db43ba8b9515ce 0x21c44468875055a 0x21e4566888700ae)))))) (q (q (q (q (q (w 0xc6419e83310676 0x220a169c6d309da 0xcae16482ed8dfa 0x11e423f8c4d10ed) (w 0xcae195831086a7 0xe3618882cb05d9 0x8cc0fa8041061d 0x1db41ce8f53050e)) (q (w 0xc54159834f0ebe 0x1b4c44388750622 0x21bc36b88711222 0x45c1c686cb0656) (w 0x11d605282328807 0xc414e87c516aa 0x61c40981e300f6 0x1b4c4438191062a))) (q (q (w 0xe34365832b1222 0x11de36b88710806 0x100c1c680930f89 0x12e677b81868127) (w 0x11dc25c8093036d 0x24e36a86d70806 0x1fc4428dc110f5 0x204c6df829d0096)) (q (w 0x1b4c44386d510fa 0x1b5c43886cb111a 0x21dc4d7823288ef 0x18423b8097012a) (w 0x21cc433887f00c6 0x1b4c44386d510fa 0x1b5c43886cb111a 0x12e658c823288ef)))) (q (q (q (w 0x21ec5c683c517c2 0x1cc3018759110a 0x1b4c443806b04ce 0x11dc3658911111a) (w 0x1b5c438809310ca 0xcac43784030daa 0x1ffc64786fc80e7 0xe1411c80131106)) (q (w 0x219423b88811b56 0xcac43784030126 0x21dc6cc887a84cf 0x8cc14689af17c2) (w 0x21d4440807304ce 0x221c439886710fe 0x1b2c488888d0da6 0x21c4049886508ee))) (q (q (w 0x100c36a86d710fa 0x2b4a039c32b10de 0xa3420989af17c2 0x221c439886710fe) (w 0x1b2c488888d0da6 0x21f4438832b10de 0x24c43286d50dae 0x3fa425e880e84cf)) (q (w 0x220c5f086fd10f6 0xe141408013050e 0x1a413382331b56 0x1b2c488888100e6) (w 0x21c4049886508ee 0xcac43784030dae 0x10ac34d854a80e7 0x355c442887b0eea))))) (q (q (q (q (w 0x36fc14e804b17c2 0x1b4c44380731026 0x21bc3658911111a 0x21f443884030656) (w 0x24c43286d50dae 0x26bc54c823280e7 0x1cc3e2802d10ee 0x21bc1c6809310ca)) (q (w 0x21cc433887f0656 0x1b4c44386d510fa 0x1b5c43886cb111a 0x24e793886c80e7) (w 0x32b2039c0731f81 0x3b9c44484c1058a 0x99e43686910d16 0x1414162cf2510f1))) (q (q (w 0x1b5443e8d191446 0x1692195c6d3110e 0x3daa1c6c3f1197e 0x21d479382671572) (w 0x2c43686d70d96 0x36fc5fc887684cf 0x100e443847908fe 0x11de71484bd1d29)) (q (w 0x1326143828d02d9 0x221c36a835310f9 0x6fc40943538da6 0xa1c14e823310de) (w 0x221c1cf8f9f1456 0x21c4365888d0da6 0x6fe03983190dae 0x21dc23c8f6f1b7d)))) (q (q (q (w 0x1dd45738c910b32 0x221c36a887d037e 0x2afc43b44e98da6 0x1dd45738c910b32) (w 0xcc419d8acd055a 0x1b5443e86cb10ea 0x1b5c43886d3110e 0xbca275c0730632)) (q (w 0x2b341a0820d1c96 0x1cc36b86d51102 0x13ae2758fc08a17 0x1cc296c3311f81) (w 0x21dc22488128b4b 0x3ec10981f10af6 0x1b4c443886d0686 0x1cc18c86d710e2))) (q (q (w 0x3f4415641f19076 0xcec0168acd10ee 0x1b5443e86cb10ea 0x1b5c43886d3110e) (w 0x21da1a1c0730632 0x2b9c64885990efe 0xd0456682ad0eea 0x1b2c43a834303e2)) (q (w 0x21c4369888710fa 0x1b542d280730632 0x7c627588650dae 0x2c841a0cbdf1109) (w 0x3c243b78369171e 0x1b4c4438875055a 0xc6443886cb111a 0x7c43e286d700e6))))))) (q (q (q (q (q (q (w 0xcec049444989d2 0x11241c98acd1ca6 0x1b2c2d281f10f8a 0x13a403986a70dae) (w 0xe4c5c783408127 0x9c410b8af706d2 0x166423c847300f6 0x1dd45368b2115ce)) (q (w 0x2a5443b876d0ede 0x223436a887d1f46 0xa3403983190d96 0x24c11986d710e2) (w 0x3f020f8c6d3110e 0x7c43e283438686 0x2a4c44141f189d2 0x20ec660876d14da))) (q (q (w 0xcc419f821710da 0x8cc14681f11c32 0x21c436988870126 0x8ca049c0730dae) (w 0x85c03d80a304e2 0x36fc318860308e6 0x2214304887708f2 0x2f7c35c8c910b32)) (q (w 0x1dd45368b2115ce 0x21f41cd876d0ede 0x223436988870daa 0x21c448880730632) (w 0x24e36580930dae 0x1a444448a831dcd 0x3fa20f8c86d056a 0x7c418b80350a02)))) (q (q (q (w 0x1db43af834f0566 0x464488886f0736 0x1aac18c86d710e2 0x1f142a5811700e6) (w 0x21f43658e290e6e 0x7c604985510daa 0x1db451f88cb0301 0xb40068877055a)) (q (w 0x21d444083310676 0xc6436b88710da6 0x21943e2811700e6 0x152c39b81f102a2) (w 0x1b5443e86cb1c52 0x7c67e080930aa2 0x9415a8a831111 0x1c3c3a8850701fe))) (q (q (w 0x8c06880070dda 0x6040bf834f0b36 0x1dd451f875f15ce 0x244443781bf0eda) (w 0x5240a7835310ca 0x21cc433887f008a 0x22342b286d710e2 0x1b2c714854b022e)) (q (w 0x24c2a886d510fa 0x180c30488e6867f 0x24444378351042e 0x1544714854b022e) (w 0x1db43af8dbf0126 0x1dcc5c486b1110a 0x1cc18c829d073e 0x1b2c44686d710e2))))) (q (q (q (q (w 0x21f419f81f11026 0xd4e36988870daa 0x32ec7e0802d10ed 0x28fc1a9811910ca) (w 0x204c14e839f0eda 0x45c19f87c503e2 0x1544714854b0e6e 0x221c36a887d0126)) (q (w 0x1b5c43886cb0da6 0x3f02049c0730632 0x2b3208cc8770702 0x7c67c682f3041a) (w 0x1ec04782330b4a 0x46466c89851026 0x22047e1854309fe 0x1cc35586d3110e))) (q (q (w 0xbce04988650816 0x53443d8b8d1ae1 0x1b5443e82f30f8a 0x19c20586cb111a) (w 0x13fc76f42f38126 0x1a9c06e80df0cb6 0x46219fc0730d56 0xcfc3e283538806)) (q (w 0x21f403382f308fe 0x24c36988870daa 0x21f423f835285e7 0xcfe36988870daa) (w 0x46401682d109fd 0x2e847b586ab10ee 0x1b5c17986cb00e6 0x23c0f882328233)))) (q (q (q (w 0x33644c2881300f6 0x102c440833f0232 0xbcc5d088650126 0x466369888700e6) (w 0x1b5408c8b8d0685 0x1cc1798ba10d96 0x2b3403d8e4e8233 0xab40c082870466)) (q (w 0x2964395839f1f3e 0x21c436586d310ea 0x7c603983190dae 0xab47118cdd0ed9) (w 0x221410b8a5a85a3 0xb441c9838d06ca 0x2234369888710ea 0xc6436b88710d96))) (q (q (w 0x7c43ef80930816 0x219403982f31742 0x1f14163826685a3 0x6040478877084e) (w 0x8cc54a876d147e 0x1edc624887b05a2 0x2e847b5811903e2 0x1b5443e886505e6)) (q (w 0x1b2c44686d3110e 0x1cc18c86d710e2 0x204a08cc0930816 0x21dc56980a10d62) (w 0x2ccc205807b1bea 0x2bf45c48c4910f6 0x21f43b6877316ae 0x223436988870daa)))))) (q (q (q (q (q (w 0x102c36b88710d96 0x142c11941f18126 0x21d40f88f9f055a 0x1b5c43886cb0da6) (w 0x14b408c80730632 0x2ac711411980e6 0x46408b8ba10a16 0xcac43b41f180e6)) (q (w 0x2b9c7e0833d005a 0x2a543b6877516ae 0x221c3e281f10466 0xc6436b88710da6) (w 0x7c6049840b00e6 0xb347b38f5f10d9 0x1b2c7b586ab058e 0x1cc08c81171742))) (q (q (w 0x18c0c342678dae 0x45c049826703e2 0x1b1c7e041198232 0x46403986d70daa) (w 0x100c23b85988233 0x150c69c888883e3 0x45c0ac82b50a82 0x244404980730d4e)) (q (w 0x46443786d710e2 0x7c401242678d96 0x1b5443e86d30d22 0x24441cd877515ce) (w 0x1b5c43881190d96 0x1f1413380730632 0x1a2c0128889121a 0x1db43af86ab0d22)))) (q (q (q (w 0x46436589110736 0x1cc18c86d710e2 0xb1468c41f190da 0x1aac36988871446) (w 0x1db45ab80930816 0xcf41cd877515ce 0xc6436a887d03e2 0x21c408c891100e6)) (q (w 0x220a133c6cb0dae 0x99417642ad8d0e 0xb43e282d3004a 0x21f40f8826710ee) (w 0x1ce36580730daa 0x109c2148b8d0681 0x171401341f1911a 0x221439a8c3d18b6))) (q (q (w 0xfbc278842b164a 0x346471485650ac2 0x21dc23f8c911446 0x2c845c48ae703e2) (w 0x1dcc3ba8b57172a 0x1cc0df876d0ede 0x24c20581191222 0x21f4443888d10e2)) (q (w 0x1b5436986cb0dae 0x9e423887310fe 0xa12039c1d717f9 0x7d40c3831706ba) (w 0x2ba468c40938156 0x38fc2ff4119952a 0x945438618837f 0x1ec10b892916c6))))) (q (q (q (q (w 0x32ec0c08351123e 0x8cc3b68a3f0ebe 0x355a0f8c3710ca2 0x5fa03ec1f100fa) (w 0xdc403e8c8b060a 0x7c617e8a2c80fb 0x1ef2133c3711915 0xad626d8295852a)) (q (w 0x350a162c2fd1b35 0x14743c542d18492 0xbb61b88f5485a7 0x15442bb82b50b29) (w 0x1b2c20f8a091506 0x26244f685051aa2 0x376c34789a908fe 0x12f416887ff058a))) (q (q (w 0x1a2c01c8347145a 0x305417e86911dce 0xe417e86911dce 0xad634789df0d16) (w 0x220c26d82951a59 0x10645048a830ae6 0x14142938d510d96 0x28b41a382b5182a)) (q (w 0x1a44773898913da 0x277c345803905fa 0xbf451686d50d1e 0xad617e8048852b) (w 0x2f7c14c82ff00a5 0x1fc1cd815d1ea6 0x27ac1628ddb06e2 0xa5463f85570d1e)))) (q (q (q (w 0x1b5c4b2405385fa 0x1bdc590805305a3 0x14e3e387bd14b2 0x277c23f85571922) (w 0x376c3658a09056a 0x1a3c4d48c7f058a 0xbce17e8a2d052a 0x292a17fc2fd14e9)) (q (w 0x184c133876f11b6 0x1a2c01c88a9025a 0xdc417e829518fe 0x1a3c17f8a0912ca) (w 0x9340998c3e84cf 0x1ab2182c50107ce 0x2b3c37c81d7080a 0x350c32c84a7059e))) (q (q (w 0x376c66f87ff0c16 0xbcc36a89df0aae 0xa5463f8347058a 0x3b9c3458039121a) (w 0x1b5c4b283710d22 0xbfc50482fd145a 0x62c53541d78d1e 0x9745c488830c6a)) (q (w 0x376c35c88031012 0x277c1338c7f0aae 0xe416282950daa 0x1b5c4b283710d16) (w 0xbfc50482fd145a 0x19461f425d8d1e 0x180c28083e7049a 0x99c2ea825d0c12)))))))) (q (q (q (q (q (w 0xbfc36a89df0dae 0x24340eb868f1312 0x3b9c1628a2d05e6 0x1a2c01c82fd0d22) (w 0x1464182888284bb 0x155c12e86ad0632 0x277c133890d18fe 0x262414a82f30daa)) (q (w 0x3b9c3458039058a 0x1b5c4b283710d22 0xbfc50482fd145a 0x1e1a12ec1d70d1e) (w 0x75c12e84291aea 0x1a2c01c82f3121a 0x1a3c17e86911dce 0x296417682d083af))) (q (q (w 0x14ac2cb8f2b0f8e 0x277c2ab81d70a0a 0x28b43488ee70daa 0x282417e829518fe) (w 0x36920ebc68f05fe 0x9764868787014e 0x1e1c1e88cff121d 0x35d4133890d04ba)) (q (w 0x3b9c15a89df0dae 0x1a3c4c489ed0d22 0x75c33882f3052a 0x1a2c01c82fd145a) (w 0x11e4029859884bb 0x9740ab89df0aae 0xe451681d70ce2 0xbcc4f689890d16)))) (q (q (q (w 0x282417e829518fe 0x75c352868f05fe 0x230a029c2fd145a 0x1e043b587f90826) (w 0x20aa0ebcb070f72 0x9760c588310096 0x32e41480cb1025 0xc5c10582e904ad)) (q (w 0x3762105c2771d7a 0x1b6450a42679512 0x4b420889e719b2 0x2f9c4a889d701da) (w 0x17c4d888371822 0x1f940548063012a 0x22c43ff8a0f0c3e 0xbe405487e480c7))) (q (q (w 0x18e0318a18812b 0x18c05282490fc9 0x275a031ca19012a 0x25444d884a71022) (w 0x2bc6aa82bb1162 0x1ec03180ab05ba 0x1c2a031ca0f1432 0x25600481f5174e)) (q (w 0x2ef414380630501 0x1db41a8839d042e 0x283c3918a3f1606 0x9de1a3805712da) (w 0x129c25e87fb13ad 0x2541d58d610f6a 0x25b44d8808f0466 0x1ec50780571162))))) (q (q (q (w 0x285424e8c4c852b 0x35c4898f53022a 0x25b41ce828700ca 0x36945ff411580ae) (w 0x45407689e7091e 0x26641a7875f0eda 0xad627f807b13f6 0xad615a82b30cb9)) (q (w 0x2ef47b983450621 0x1db43af8351042e 0xadc08082d50742 0x1c387875501fe) (w 0x265c47682b301a2 0x15c4b682fd09da 0x3562003c045068e 0x129c4f3853f091e))) (q (w 0x3d0c4eb82b501da 0x1d7c3da876d022a 0x1f94003834f0eca 0x1ec32189fb1332) (w 0xa5417c8a870046 0x9dc0c0817f00f6 0x22c43ff89fb0c86 0x3cb65141e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459644815663563120083932143647),(1,297137347494770285183347638311),(2,18943649122957368540276134029824450600),(3,5030617002630514847359582794637338),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,12215115830),(15,16616688727486171559200523809223426057),(16,1188999232510689289),(18,1753174),(19,1277980),(21,1058448728715944075),(22,136903090692231),(28,1982578),(29,1080987069898670224),(30,623989486508427838791505944623),(31,623994323983093686772469080111),(32,96768768565387),(33,6419822762708114333722),(35,4169401058206027399182),(36,1843382),(37,37783101309046965024546833),(38,4612208495362153349176),(39,747805852612901954708832616486),(40,12987070839973862924305),(41,483383),(42,133603213631566),(43,1581239),(49,5030617002630514923948269821165682),(54,1085496716705521803),(56,131957033459880),(57,1080969475833340048),(58,1117024661265236065),(60,76171182131347187381174413),(62,55010736771250468289724433),(63,37782510941179012280967216),(67,15975704562301630013454),(72,1094496220117393614),(73,842273747377578119),(74,8966171562752705937543),(77,8670811983992216232071),(89,601709891417629475446681886784),(91,4612172457769041354800),(92,55919571413140853324472346),(95,1121510118951084167),(96,932341340536184971),(98,12323397936960361848846),(99,37782510941179011878084630),(100,13577312604388663361575),(101,539789010548616072404778049552),(106,52174511276858908223245567086349860904),(107,932341891634380939),(109,1012654900665982928595003195398),(112,116010826260627),(114,9298140915526728867899),(115,11806479219254303776797),(116,237501021880400),(117,123615100291544634567647238),(118,9150566945894354174049),(121,4868288370025719521417251082592270),(129,1072082975572320985181528924174),(131,8855261387787793735777),(132,8966176086144683466816),(134,11142342353119804121105),(136,8634008573885799587975),(140,34155733468823776118898735),(142,117661636976779),(143,15237983500606471004174),(144,9335174031210079281335),(151,12765709902292852555850),(156,1080966727188471920),(170,1139531116342124698),(171,8412728724089973891266),(173,8043694749126906568850),(174,14020966716625669070901),(176,100617260744847),(179,8966113033551817031834),(180,34155733428288628411514894),(182,96768432914478),(186,37782289463144991978414102),(194,7932942225992777457819),(198,1116978473857425467),(201,8965928365623847772328),(203,1085468127255666827),(205,1089973376687399047),(207,1589869078779486234),(209,8966104026350548803723),(211,579424854020289055635369484460),(212,1058470170803470504),(214,13893132430),(215,8855419053355559501905),(217,67707483715243749881798795),(222,1058442681200550027),(223,9298240006267967348906),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,124804368777350),(229,51684936361685581805379601),(230,14905419600110310195234),(231,873791246241448070),(232,873793445264703622),(233,873797843311214726),(235,41875550224943698609341980537870835759),(240,8412526041763293757582),(244,2089335797133173826439968242941962),(245,10846928735012546469894),(246,10847144912192706764806),(248,2031671),(251,95668787273862),(252,100066833784966),(254,8966135553199758074039),(255,8782530966338704686193726175043598),(257,1621361843598065703),(259,62569069307998211073687698),(260,297137347494716231541116469282),(261,564559297568690279199458607242),(263,309519165554827392302383767566),(264,131957033336999),(266,7933032294136094507143),(273,163425616307353245215308726278),(274,118210990121095),(275,10994736881380184383498),(279,8634058125027579117706),(281,1425454),(282,7158178969948368552070),(285,9298240006267967332491),(286,1062978718636040331),(287,64986847196284368912072768),(288,1053944578930204810),(289,9150449852302700060736),(292,133605092868243),(294,76171182131329593450250374),(295,3166841946426044148030950735741819418986127386),(296,7018308004812538888719964559761467),(298,7084261361771176714298),(299,1026919682966642856),(301,932347939418136715),(302,326708294806552993308968402850947722125371),(305,1094477526070567053),(306,1121529912307933331),(307,12359827493323199086609),(308,96722773211589328304087096),(310,129357461045743320324849679),(316,7158178974896976421002),(328,4611978784841981575194),(331,12765556771658043711519),(333,1094484123408851079),(336,596756014607177867081553363110),(338,1085468127255675049),(340,7121262966551994310710),(341,8892357563211104788625),(342,10469924892),(343,8929206034605515358342),(344,106394770294026690756354128),(348,11289920815357093109778),(349,1094495120403849351),(350,1022662088029662530512739385375),(352,102816485187731),(361,136905506873557),(364,34156102444244244965580829),(365,1630361895557537869),(366,1094477526070321287),(368,1873559573903409231),(370,517249969341432039186687935647780430217282),(371,122407096840658888262115334),(373,68916852234211894783967389),(375,75264561540096216784109751),(380,1094503366741385363),(381,29319845736435871566487583),(389,133603213631642),(391,7158165463545855164550),(399,9150666030035837517881),(406,8855270421928506237040),(409,16376553667),(410,1094495120403980427),(411,581900130890490747562029564038),(420,94904624852840169098043423),(421,968387181864665235),(422,37782916774041237999403034),(427,601709890642776143012215996550),(429,66195846811884692344004763),(431,6899906541816393212043),(447,106692315775975040398090319),(449,8855419042361449373723),(450,96218878451851),(451,1139535512979595432),(455,114363102224523),(460,113261912186958),(465,15100788766),(466,856725237389638869256136818714),(467,58034047809302028981575737),(468,623980419786483958469878694022),(469,15791237121565339901978),(475,17833426938439130755080209),(479,136901479964807),(482,37783101309053562094321711),(485,8670996659618042208395),(490,517286689366230118061172669833153459150879),(492,963883582840430656),(493,16617114724944771795730637837180223498),(495,596758131740044746872449204366),(496,7933045760948538302478),(500,113263121064070),(501,1135036313881665675),(504,1058448728716075162),(508,34155438284886500071055374),(509,1094495120404390089),(510,8412710712440176369806),(511,131957033328807),(512,100614307520609),(515,8080610766818475344011),(518,1058459725644292241),(521,2535581007247792759327058047754287),(522,309519770017737200168606097422),(523,12175328519691929477130),(534,981897982156300426),(535,1053955576194228362),(536,1053962173263995018),(537,1053962173398212746),(538,113811198828571),(539,1621353596187115559),(544,176482018385934),(545,1855545175393804336),(546,102816485294234),(549,129207784546474),(552,1058470171273437386),(553,594269252609454745176567570470),(555,1080969473349263407),(563,129207985717422),(564,120410416078987),(567,13960339651),(570,87420772114478),(583,73450656270314461604733122),(586,113812541137055),(587,1085485721589465289),(588,7489733916781627785230),(592,932325396946477086),(593,73449401725068867697614982),(596,113810125045895),(598,7600878300365559554063),(599,986391134476689543),(600,12470512451469814947858),(603,8412728725739107090579),(604,93468018221102),(607,12765583798203610259485),(610,7637740263871517638790),(611,8929210537655454359691),(612,765690009562390577),(613,1134992874849968189),(614,34458075608697675058839570),(615,109412398870107956041179215),(617,708169410360627974136431861807),(618,133605831155925),(619,12322933991431280402446),(620,8855148803294063091727),(622,14497112150),(623,42041460300847410784164054476481880078),(624,75264044954698759489994887),(625,102816619544723),(627,3357676757270472679438),(631,98967590600819),(634,500915584819737903047902408737638804979746),(635,3579060207453001211918),(638,100617260425262),(643,123314123386405015691821122),(647,37222603098597377640277616519279640711),(648,1094503367010082994),(649,136901480063142),(650,986402681496264843),(652,4949509609958751729581581532594205),(655,133605092925593),(656,68917073748282960992985282),(660,8412692696941886718105),(663,1026942225639678146),(668,72544183090809514660061227),(670,100617461899411),(675,8117553796212875042955),(678,8670960626972128403595),(684,66499000698567076326113426),(686,120410953334931),(689,1053963273782313099),(691,8855364983771751915550),(693,1013430327111753930),(694,1135026967227613342),(696,9335079443522806939842),(697,8412710713539151020189),(702,1597526),(703,986395533261389980),(704,129204093018158),(705,1094478076094898315),(706,4169319980766740209695),(707,8966085996559346163851),(708,1135030266232520860),(709,3023201),(710,9298240005718076661856),(713,1062186709440144928164131512334),(718,7707909931336695836263705259753531),(719,827016490425324027076103684110),(720,15791237121565272547354),(723,579421832738865770831304278150),(725,1058470171944280203),(726,264946977058590268120166260767),(727,309514329630138468605683425297),(728,1982691),(730,986391134678147211),(739,37783396483989135304392752),(742,2398324453953180459022),(750,8043645193034236928064),(751,13577312604387119996945),(752,14020088505352482938909),(753,13282196222757367775272),(755,136355079848104),(757,1058442131310518414),(760,4169401058206027432006),(768,1058466323049865370),(770,1634868793652772943),(776,648580475593957425),(777,1032515439619671655611281924127),(779,601676641603635984366515249166),(781,55916988558237004380774447),(782,57491484122092335728539755907505143818),(783,1094498968694874259),(786,1058458625931337901),(787,8892375592454766067885),(788,1135039063399415980),(789,1058442130840871051),(790,581900129672843494267743715462),(793,34156139337708199907377169),(798,614091710621479301175191879814),(799,1085487920612253835),(800,1292595219824869423),(802,133605830647955),(804,4169432591649756012561),(806,4612203982417885093917),(808,2398346971400487780369),(816,120410953375926),(819,16913408124),(820,309519165923766794971609792538),(821,1121529912576630937),(822,111232981865750740874043440),(823,8006449931274043129885),(826,12987070839973862924367),(827,1139544311555596466),(828,31738103154494604124217358),(829,1585329197751697425),(830,9298240006266692165771),(834,2031809),(842,73450914538247790649860290),(843,34155069282443883503075345),(844,8855491084563197567006),(846,68916704772862491541774471),(847,27808651527886044909617183),(848,282280555164973319511150526504),(856,111225787599529899735916561),(861,990912328505090187),(862,9335147005211651268781),(865,1585320401255915597),(872,102815008792718),(877,95662813470735),(880,15101067328),(881,963884133267914886),(882,14499438098204019736582),(883,1582191371073917348503010435743750),(884,11142342363015744405542),(885,14942159955973048975366),(886,15089733908562725388294),(887,15089887040847405711394),(888,2398346971951317467174),(889,34156139337725794375401519),(890,3514655),(891,3547451),(895,3350797),(896,1058470171138973835),(897,837768498281513018),(898,3514641),(899,3547409),(900,932325396946477102),(902,71637267482341324170477710),(904,2213875024314985848846),(905,3449113),(906,2398324453952106733582),(907,1058448728514699406),(908,9297870661063897899023),(909,47688082829932397457944366957449158682),(910,3514653),(911,37783211921946417352228890),(912,981886980193509403),(916,842269348257308807),(917,3547423),(919,15033327712),(921,14499591248083033849922),(923,120960977551507),(924,4464621025927287545903),(925,1058466873409659027),(927,11031603344631304355874),(928,454634856505781752285016908601761049657410),(930,123315045737123898500644930),(931,1058466873409683663),(933,87421711335440),(934,3481903),(936,123314123386405014953541657),(937,282280554095039643588122443794),(941,3383607),(942,34155069282443883503108113),(943,3383611),(944,8080642278820653785222),(947,1597555),(948,80273610948695),(949,80273610948675),(952,37783211944481458322112560),(955,4169432579004432842800),(956,14647165200672710262850),(957,2398346975798534291481),(958,129207314636939),(961,711649014735487006),(962,15052993570294320398402),(963,80273610948710),(964,8855446079355061403737),(965,133605160050901),(967,37783101309053562094215197),(969,136901479940249),(971,3481935),(972,3514703),(976,14430126151),(978,2892119),(979,8043600154838469697559),(980,111225344855151933546684487),(981,842268247806033966),(982,9298239982621621100591),(983,2842945),(984,3394610782212584628246),(986,3514715),(988,1080944184179867760),(991,9335079443522807062738),(993,9298276039463032807607),(996,828762948562706567),(997,932345739992227975),(998,3383655),(999,41875550200192758055314381945004490768),(1002,9298167939323516395550),(1003,34156139382775536758947882),(1004,3416427),(1005,4169256925423617753102),(1008,114363102126219),(1009,8265006121920630620221),(1010,1116972981198831736),(1013,202866405638224),(1014,37783101309060161311834191),(1017,13577312604388730609711),(1018,297140974714950986839901093940),(1019,41875550185329618828039415127968710686),(1020,1053922586415644778),(1021,104576031409769848825667615),(1022,125903880405126),(1023,1917155),(1024,1094498968694907027),(1026,1094495670428213395),(1027,1085496714557874315),(1031,1121529911972389045),(1035,11585118278274758623261),(1036,1058459725644046478),(1041,8412701700842472407194),(1042,856720401243413320762238025787),(1048,1080987069696835665),(1050,9298167922280885215325),(1056,1089987120784138406),(1057,8966176086144348250251),(1060,6825804271210400849968),(1062,37783211994004011390222362),(1064,1058466322915647623),(1072,9298212975317508284491),(1076,11678310537),(1077,1089990971155439762),(1101,1026919683100868776),(1107,564568668072129022462250311874),(1111,32342123342444148541308942),(1114,76171182131326297667141807),(1115,133602945056915),(1117,819735405792378934),(1119,837749804301860922),(1121,864771402066083904),(1122,1441187618846343197),(1123,6899902026121131114550),(1124,927821796849270862),(1126,68917073739274662092333259),(1128,981864992377716826),(1130,1008886590141939808),(1131,8412701699742826209419),(1132,65891069400007353924329531),(1135,8633918497494601515146),(1136,10589255292779246346266),(1137,1085463728604979342),(1139,4169450593402942357552),(1140,8855301933380122583070),(1141,8966176068551893704873),(1143,133605831188693),(1145,1135006073687965820),(1147,1026942225639629000),(1148,8265069173412978876431),(1150,1094495119531794579),(1151,279803768724178326555627741209),(1152,1974486),(1153,9298140911124588765262),(1154,8855364983772758269967),(1155,8892357580805304344770),(1156,1094477526070575238),(1157,194068164837424),(1158,133605160050835),(1160,1135009371148263485),(1162,4169432588352093806640),(1168,117570471193471488694116358),(1176,7464550728467797728579036809797680),(1183,8080538682834816122944),(1211,8855365002463449587776),(1213,707150362641645626),(1217,133605831123122),(1218,2951834876848101343246),(1225,8966176086146227085451),(1226,8855274878243026100282),(1231,15705227370),(1235,1010265462141132823407404638274),(1244,1753203),(1247,8043618185727237677083),(1248,13577312604387052888081),(1249,13577312604387119996975),(1295,12322780866295170981919),(1297,12322934001327489499206),(1298,37783101309046415268732945),(1299,2031845),(1300,16644964464),(1301,1441220604597854264),(1302,2031798),(1303,113813011112078),(1304,2031830),(1305,118761685901513),(1306,11585118260681968443421),(1307,71032730817082911062605962),(1308,1771099123350428139534),(1309,71032730812578761746538634),(1311,3383583),(1313,1058466873409265803),(1314,594278926414552331282430550159),(1316,11843372707404541820988),(1317,1288079525166702614),(1319,16644243480),(1320,16644833376),(1322,1094477525197996179),(1323,932357836364963985),(1324,3547457),(1326,157784281120816),(1327,3579064711049407315982),(1329,3579064711052628934670),(1330,8264979067335235330075),(1331,9150593986187708997784),(1332,1094478076094660755),(1333,1080943082252017745),(1334,3383599),(1335,8855148803293056737310),(1338,2072758),(1339,13024225510508907159578),(1340,12282380345),(1341,3579064711049407315990),(1342,15033376864),(1343,9150512881256066572303),(1344,16644915306),(1345,1094495670428688586),(1346,1026940026280878283),(1347,1026938926433157255),(1349,8412670175645416308881),(1350,133603012305043),(1351,2515288693821595256373964144181282),(1352,1058448728514674830),(1354,1441214007528063023),(1355,133603213639863),(1357,1085496717511073962),(1359,106394327545113236149641304),(1360,27505239328232134907518990),(1361,16644522042),(1362,136355549724784),(1364,12482961466),(1365,1585329197751664657),(1367,16644571200),(1368,16980115520),(1369,1753209),(1370,1288079525166702606),(1371,11142315338119512449038),(1372,8965991420966902775942),(1373,14630723674),(1374,133605831139541),(1376,1135043461982617785),(1379,109413085282471),(1380,1062978716488294539),(1384,2398346977998698528794),(1386,9298240006266356580493),(1387,1771099121151404851214),(1388,1139547611231568050),(1389,2398346971950243561486),(1390,3121505),(1391,8966135553199758000274),(1392,963850593868234838),(1393,601707171482019217629267410998),(1394,1121529913046163637),(1395,3514721),(1397,176478126571600),(1398,29319845686888028321480733),(1400,69291121041790809157195973726378098714),(1401,157786428899408),(1403,103366643761299),(1404,3579082729848245289008),(1406,3383643),(1408,2842939),(1409,3416379),(1410,2580767),(1411,1134987379708313724),(1415,14765744323),(1419,3547439),(1421,138552827887740),(1422,76472970792326687528386754),(1423,7708172341677700124820318760296474),(1424,3416445),(1425,136901480038553),(1426,14315123807345938333762),(1428,16309330098),(1429,12483739706),(1433,120409073901710),(1434,120411020517523),(1436,873798942822842502),(1438,96217939001483),(1439,102816082550923),(1440,1761475),(1443,1288079523287638030),(1444,113811198828698),(1447,123157516910679),(1449,1139547611231699122),(1450,2398346971951317434382),(1451,3383631),(1452,1121514518004293798),(1453,3416411),(1454,968388282987126926),(1458,2031858),(1459,117661167575174),(1460,990912328639307915),(1462,837755299443515453),(1464,2398328957551734079502),(1465,4169432588351825117201),(1466,968374534997622918),(1468,118761685377159),(1470,932347939015483531),(1472,837756402579324955),(1475,72543814295617704243101838),(1476,3481969),(1478,1135030266030686301),(1482,3383659),(1483,309519165923789295375412863002),(1484,1441187618644942865),(1485,2398328957552807952398),(1487,1032515441575152628765896966170),(1490,2398346977999235465242),(1491,133603213631654),(1492,129206173646957),(1493,2170465435547780508135207559380998),(1494,11142315338119445266446),(1495,2398346971951317467150),(1496,101167352037427),(1498,13578388967448719925321),(1499,1053944579265749130),(1501,1116992773347090489),(1502,9150422825756194070571),(1503,12765583798204147130397),(1504,129207784136843),(1506,1711498158918238268),(1508,129207784038539),(1509,1139543212648317098),(1510,1058448728581857422),(1511,11584825526706189361181),(1512,37782326473739374294351901),(1513,3481963),(1515,96218677321870),(1516,14698438810),(1518,1080943079768596527),(1519,14020088508102268911676),(1520,455617246170867498827846647839),(1522,12765561280206010277919),(1523,1094495120404332698),(1524,13577366650333239574576),(1527,7084252354570109820987),(1528,118211594215559),(1529,1026942225505468620),(1530,1026942225505468625),(1532,968388282986668167),(1536,118211594543239),(1537,12281339943),(1538,15101255878),(1539,1116998273120706712),(1540,7084387452663326171179),(1543,100617260744838),(1544,1094477526070542490),(1546,133605361385687),(1547,8412683683694915035271),(1548,2914918868503522131982),(1549,1094498968963555482),(1551,14430126281),(1552,6715263390866586460175),(1553,8154384215269987958920),(1554,15369650290),(1555,1058466873409683661),(1556,120410617782426),(1558,1094498968359362743),(1559,101167352160403),(1560,3394610777814538117142),(1561,1292566082363932698),(1562,136904298914002),(1563,8634067138824709456076),(1564,1441220604597829661),(1565,986391685037965471),(1566,13356005721448725102666),(1567,113810125045899),(1570,3579064710499651502097),(1571,9150593986187239162008),(1572,12765709902292852490266),(1573,9335146991469098057834),(1574,114363102093451),(1576,3579082731499056414746),(1577,1099011914909311159),(1578,13577312604388663763017),(1580,3579064711052628934726),(1586,1121529913046393045),(1588,986403780672577675),(1589,1558330689396105298),(1592,100616656593031),(1594,136903627808978),(1595,1585320400987488281),(1599,14631223386),(1600,73450914385104509913620614),(1601,190771777732688),(1602,4612122917624860860447),(1603,4612122915974116999197),(1604,3579082724898160984081),(1606,1292583126337929242),(1607,1121529913046130869),(1608,1585329197751697487),(1610,9298276039463033012434),(1611,14020088509750865256508),(1613,109413756493959),(1615,4169432588351825379376),(1616,226513958740060),(1617,4612172460518827057181),(1619,122406174417886809864421391),(1624,3579082725451138416654),(1625,193528878342224),(1627,851278747542053002),(1629,1288072926217846801),(1631,9298023808193931870364),(1632,11806425149669825175577),(1633,123617277192009961460531234),(1634,4612172457219889520669),(1635,950361788171845811),(1642,14429134931),(1643,981886983818403975),(1644,4169319985712931749905),(1645,157239759593498),(1647,15704965226),(1648,4612208486017445355549),(1649,309519165923766794971811274812),(1651,9298023808193931911324),(1653,4612231007314721120316),(1654,2398346976348290105366),(1655,34156139369251542462447686),(1656,9298240006267967611082),(1657,76171182131347190535807180),(1658,7158129430352400441490),(1659,4549806655356813774617112663118893514687528970),(1661,132503030833198),(1663,1058460275534192779),(1664,1094478076094898330),(1666,12765709898993713274909),(1669,282280554095039643588122443799),(1670,14020088509751939129436),(1671,1288059732078313497),(1672,1558361475721682970),(1673,1094498968963309715),(1674,1062978718233125037),(1675,1139544311555612853),(1676,1585329197751664719),(1677,2434136767347830231678982132613144),(1678,4612208489316651565116),(1680,129206173704365),(1683,12802864581624392540186),(1685,1135043461982617789),(1687,3579082725447916797974),(1690,15237960914989107077151),(1691,101167351947411),(1693,136901412487222),(1694,1099011914909573335),(1696,1094477526137757862),(1699,8670987639222433071242),(1701,1089973376687325330),(1702,193528609906768),(1703,100953275899622720008749135),(1704,9187505488733838868674),(1705,12987070831177098764368),(1706,118211594535055),(1707,1441220604597854256),(1709,827009236169938983353821290570),(1710,102816619479187),(1712,118211594535046),(1715,1558361475654434842),(1717,8966176069101918019757),(1718,1094498968963571890),(1719,1094498968963571893),(1721,130306826453197),(1722,118761685901447),(1724,1103511116020621519),(1726,8412701696994047139994),(1728,8966176086144348250259),(1730,123616834470152191827386402),(1732,282280554205729115229634494482),(1733,73450582456316567458594962),(1734,7158124910807975280774),(1735,118211795869831),(1738,37782510941183410327478320),(1739,1135039063399309484),(1740,68916852324294334302339214),(1741,1974454),(1742,8929061901823105974406),(1743,9298140900131283918875),(1745,6715317473095985897526),(1747,16912449657),(1749,824254950418817166),(1750,8744666513181148037259),(1751,76171182131347188388020378),(1752,8929061901823105974415),(1753,6973639411135840378894),(1754,1053962174002225353),(1758,113808983597131),(1762,12885614656),(1763,14362869824),(1764,16107880560),(1765,711647911263723535),(1768,12886392896),(1769,13825917006),(1770,15033876576),(1771,16913186940),(1773,16107618416),(1774,16107069552),(1776,1876150),(1778,14362787943),(1779,1753270),(1780,8855274911783164182555),(1782,119861130215514),(1784,12215107614),(1785,16912924796),(1786,12322934001327489499150),(1787,13825138766),(1790,7600923336362504347663),(1792,9298276039463032750258),(1793,986391134678106271),(1798,864790096045736000),(1799,100617260753031),(1800,9298276039463032791218),(1801,7084337941660231131200),(1803,7084391984856363483200),(1804,102816753819818),(1805,8375664084311025746090),(1806,995415378779332754),(1807,4612122917624928157722),(1808,6862977020473640075402),(1809,842269349196808334),(1810,833262149740863630),(1812,1135026963334570077),(1813,4169432588352093814832),(1814,8707921672962785788108),(1817,101717107974310),(1818,9187573047676051800249),(1820,12322906976431257542726),(1821,12322906976431257542670),(1824,8634062630277010899082),(1825,96217939001479),(1826,7932924197847889485967),(1827,986391685037899935),(1830,1139513522210095274),(1832,1058470170803527855),(1835,5132051337498636936644635561001099),(1836,6494042137350181625991),(1837,1058466873409249419),(1838,129758144512139),(1840,13577348635934797389872),(1841,10604142622),(1842,981870487519322139),(1845,14362591262),(1846,103916131229862),(1850,981901830581215370),(1851,10551947481162623344671),(1852,1058466322915647630),(1853,1032515441575152628214060523546),(1854,1013423729169260689),(1857,7158178974346951868550),(1858,134704335896755),(1860,824239005419749462),(1864,1058463574069207179),(1865,579421832738865784024302960774),(1867,8855364996965891448886),(1870,837756402579759239),(1873,71032804604059206437519502),(1875,8744810635517526139046),(1876,118211325509715),(1879,37783101309056312685486140),(1881,7084265882967285121088),(1883,1135043453861634153),(1884,101167352111273),(1886,7158165463547801387146),(1888,9298240006267967209642),(1890,1116991675178483832),(1891,1058463574068936843),(1892,7637780809464249835658),(1893,16913465468),(1894,1585335794821455960),(1898,16912449651),(1899,124806650757288),(1900,8412557571359201657000),(1901,1026919682631073959),(1904,37783101309056311812915229),(1905,1012654900665982928595003260938),(1907,14362787926),(1908,1085463728873414798),(1911,1094478076094898346),(1913,68915671629080378624761991),(1917,9298240006267967250602),(1918,16644292638),(1919,66195846802871445708161179),(1920,1121521114201645228),(1921,56523849801464234482458638),(1922,1094495120404078731),(1925,1026919682631098536),(1927,100065357152390),(1928,14630674522),(1930,12483190842),(1931,11142306355109513519118),(1932,8265123242997524987979),(1933,111527207249060129654824974),(1934,15704416362),(1936,80273610948663),(1938,14497275975),(1940,11142189240628413808657),(1941,12215058456),(1943,1491059),(1944,1008905284121591904),(1945,16644980918),(1946,136354475171936),(1948,98967590600806),(1949,9298276025712023183453),(1951,10551947470166701629457),(1953,1094500068475199642),(1957,9298253512116429856951),(1959,1135043461982658745),(1960,73450914497709894297575559),(1961,1441214007528095791),(1964,2914842299064660647967),(1965,1288072927291629590),(1966,2398328957001978265617),(1968,109412398870107956040917039),(1969,138555110088899),(1970,1099011913835569335),(1971,118761685672083),(1974,1288055334031802385),(1976,9150593985088197378200),(1979,842268248410013742),(1980,1080962878159519856),(1982,932341341542989959),(1983,1002758937318736161087940681743),(1986,131953610063959),(1988,100065759387672),(1992,1445717610041507888),(1994,1062978719373934731),(1996,9298140877039728304144),(1999,96723363809133160428929071),(2001,34155733486838174628380719),(2002,12214992912),(2003,12885426231),(2006,309514329630133965006056054801),(2007,9664389136),(2008,14631485530),(2010,11584825526706659303450),(2011,1058460275534078091),(2014,16644177936),(2017,981871590655615111),(2020,9150639005139001606187),(2022,133602945179801),(2023,8855491110951476633678),(2028,9298212975316300472413),(2031,1288061931101593614),(2034,3630860834290194806941325063348253),(2035,73450656238788712510881960),(2036,14362574876),(2037,8855491099955487432747),(2039,7600896314764337471503),(2042,37783101309056311880015901),(2045,16644685902),(2046,16242032718),(2050,12885844032),(2051,136353804714048),(2055,9298239962829606887517),(2058,16644784218),(2065,74961075593972016821092472),(2068,623995230898868868974619549850),(2069,968389382431506615),(2073,9298276039463033037010)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b3c366807513cd 0x15c4b68371143a 0x306c0aa8c9481ff 0x4b444589d7097a) (w 0x1b22080c1170236 0x2edc74280911d4e 0x7d40318d550576 0x2404a81111c1e)) (q (w 0xda41a3864301fe 0x4040038371143a 0x15c4b688b10ffe 0x6fc77d88b4800f) (w 0x1b9437d4063846e 0x3fe1e58a36812b 0x32c2073ca5901cd 0x153c2a4840b0aa2))) (q (q (w 0x1eec65985448203 0x6044c28a3f0816 0x7a080c101022e 0x5741bd80cf0256) (w 0xe740c18181017a 0x1cac3838b211732 0x16643e387bd14b2 0x7e040828b0aae)) (q (w 0x3f7a08ac43f151d 0x1d420aeca35160a 0x7d420040db81b6 0x355c3d78c48837f) (w 0x15c70b823e84ef 0x99e13384d6847f 0x293a14ac12310e1 0x20c06242b58daa)))) (q (q (q (w 0xade6b68038818b 0x247a162c6130071 0x26c2167c81b0106 0x3942168c8370106) (w 0x3ca16ac3bd0772 0x116c4978833010a 0xbb607d82b481e7 0x1c42179cd55030d)) (q (w 0x197401c42ff8102 0xcae56c8038860b 0x2d92079c0f31359 0xcfe22d8a2d00aa) (w 0xe21a0c1a51115 0x92401c434394aa 0x4b41b8834e8493 0x12cc58e867c86a7))) (q (q (w 0x28bc4f680090dc6 0x151a1c0c989084e 0x220a1c6c4270ae6 0xe04500838d1fea) (w 0x31a458e89491412 0x28bc23c8a8b0966 0x39f44ef86e308e6 0x25c00489ed1312)) (q (w 0xe0631f8a03084e 0x16c432d8fe51151 0x3a8c6798d790292 0x261c46e8b971402) (w 0x25241e68a0313d6 0x12cc58e8a0918d2 0x262421383c913da 0xe342b589de871b))))) (q (q (q (q (w 0xe3631f8427012e 0x282434186cb140d 0x53c4ef89491fea 0x11c441184790936) (w 0x26f47638b671402 0x244f683c9071a 0x18fc5018427012e 0x15121c0c3810466)) (q (w 0x168c21386bb114e 0xe8638080fe871b 0xe21e4c4bd0071 0xb0c01c42bf857e) (w 0xfbe33980388587 0xe2201c6590071 0x196c01c44058cae 0x112655c8038887f))) (q (q (w 0xe223bc6550071 0x12d401c449b8c9e 0x12ee25d8038896b 0xe225ec4c30071) (w 0xb2401c44c18982 0x130e33880388593 0xe2166c2cd0071 0x2af401c42cb8596)) (q (w 0x136e5f3803889af 0xe2274c6430b61 0x325401c44eb985a 0x14b664080388a17) (w 0xe22a2cba70071 0x312c01c4547901e 0x15ee54680388ad7 0xe22cac8ef0071)))) (q (q (q (w 0x319401c45a39306 0x16c648680388b4b 0xe22d9ca970071 0x135401c45e591fa) (w 0x17ee402803889ab 0x36722fecd8b0071 0x35bc01c45ff8c86 0x18663218d4a8c27)) (q (w 0xe2090c1210071 0x190c6d8462395ca 0x18d657180388c63 0xe2327ce350071) (w 0x384401c465394d2 0x195e5a980388cab 0xe232cce010071 0x34f401c465b982a))) (q (q (w 0x19c662980388cbb 0xe2339ceef0071 0x19dc01c467f9a82 0x1a467b180388cef) (w 0xe234dcf650071 0x3d4401c46a39e0a 0x1aee6b580388d6f 0xe21fdc3fb0071)) (q (w 0x3d2c01c46c59e86 0x1b766c080388d8f 0xe2372cc8f0071 0x2b7c01c46f99a2e) (w 0x1bf65cf80388df7 0x2d92380cfcd0071 0x190c7fe470b8c86 0x1a5634a80388e1f)))))) (q (q (q (q (q (w 0xe2388d0290071 0x242401c4335866a 0x187e30f80388e5b 0x2102398cd130071) (w 0x18f401c47358c86 0x123e24780388c7b 0xe2157c643055d 0x395c01c47558f86)) (q (w 0x68e0d180388eb3 0x131a2c3c5870071 0x191401c44c78c86 0x1d963218f328c8b) (w 0xe2048c0910071 0x2a0c01c44a38946 0x160e2c180388eff 0xe235ec6bd0071))) (q (q (w 0x190c17747819822 0x1e7e7f3803885df 0xe2199c3330071 0x15401c47af9a02) (w 0x1ede73d803880ab 0xe20c9c1930071 0x190c435430b8616 0x144628880388f87)) (q (w 0xe23c5c78b0071 0xb7401c466b8cd6 0x1f16594803885bb 0xe214dc29b0071) (w 0x264c01c416782ce 0xbe617c80388fbf 0xe2400c8010071 0x23ac01c426384c6)))) (q (q (q (w 0x185e30b8038900b 0xe228cc5190071 0x1c01c41098212 0x66e321819a800f) (w 0xe21abc3570071 0x147c01c46439086 0x99613280388a3f 0xe2404d0330071)) (q (w 0x7f401c42d385a6 0x203e45b803883fb 0xe2059c0b30071 0xd244b340398576) (w 0xaee4ae8897126e 0xd2618b80dd030d 0x1a1c2f582f9136d 0x61c09881b70d1a))) (q (q (w 0xcc400b89df00ae 0x7bc0c38d37067a 0x26da1a4c9dd0692 0x277c34686870492) (w 0x31fa1a4c3490162 0x102401b481198a2 0xde7b8853109f6 0x1ffc79786230325)) (q (w 0x3cbc26b83d08327 0x1ffc219822508b2 0x85401d81b700ee 0x18a40c981d90546) (w 0xa0c548822906ba 0x1b4c0078009050a 0x1b2c36a87290b12 0x390c0a580930156))))) (q (q (q (q (w 0x1a3c40889de8077 0x2fc428284a7003a 0x2e3401d80350a02 0x45c39486cb0daa) (w 0xee0498e430296 0x1de1c386bf0805 0x7c20c9c4a70749 0xee049801d0076)) (q (w 0xec04986d71459 0x24e36b86848077 0x50c5ba8f21118d 0x39020f8c1470076) (w 0xbdc07a42158792 0x38c08784e502e6 0x141435640e389fe 0x194c26080e281eb))) (q (q (w 0x1a2c3c380e3859a 0x43e0f8803b0d1e 0x38a0b9cb751175 0xd9a071c1f11e5e) (w 0x38c1638d5d04f6 0xec0878173030e 0x7c459e403b83e2 0xa7c009403b8076)) (q (w 0x4cc59e40e38546 0x2d0459e81c0821f 0x13d431c41f19c86 0xb3602b8f2e858f) (w 0x127a17bc3c7188d 0xf4432d851b0d9a 0xd763bf83fb088e 0xe421d2c0dd087d)))) (q (q (q (w 0xacc21f439184be 0xfee2538404878f 0x312204c609016d 0x1a0449540c596ae) (w 0x127e36a84339266 0x257206bc22b01ad 0x48c4eb422b852a 0xa347c842959116)) (q (w 0x191436244d79ea6 0x354451644e58bfa 0x30a4494891d09eb 0xaac06144fb8792) (w 0x11fc240892f1036 0x13ec32d44819252 0x14c6367850a89f7 0x162626a83c90a46))) (q (q (w 0x6c22fec3c90a05 0xbc16780c30552 0x60403d85031802 0x1eec0a58a3f1126) (w 0x196c33585050b2e 0x163c31a844f08aa 0x13ec08b8141029e 0x139430983c90a16)) (q (w 0x16542a885911252 0x196c2c489250f7e 0x3162154c9290792 0x247c492844d0902) (w 0x13542c48a8507a2 0xf941f3802f0a0a 0xf4c31a80390cb6 0x15242fe840b029e))))))) (q (q (q (q (q (q (w 0x184c27282a90efe 0xf24494891d056e 0x1ffc20f84f48553 0x1dfc1548929123a) (w 0x197c1e343e58cb6 0x245c1bb8d1d069e 0x26c3ff4377926a 0x11c25682cf11ea)) (q (w 0x140c449891f07a6 0x53c0a581c717e2 0x59c08b83770bca 0x15cc2b888f710da) (w 0x1bdc2a882a90792 0x14844928d190f8e 0x247c48e892907ca 0x149c21942cf8a0a))) (q (q (w 0x21b2167c92f059e 0x2fcc2bb857506ee 0x1f1c37b83c9022e 0x24a429089250b2e) (w 0xf942a88505123a 0xf1e00e889286ef 0xdde49483770d89 0xf9449485410d89)) (q (w 0x12b447188f48867 0x60401c8bf11036 0x31a408b81c71912 0x224c21981670bca) (w 0x247c1678377003a 0x1f1c39582a90792 0x24a429089250b2e 0xf942a88505123a)))) (q (q (q (w 0x71c0a2889282cf 0x136c08b8c4d0302 0xff403d80390866 0x1f1c395852f0552) (w 0x24a429089250b2e 0xf942a88505123a 0x24920b3c65b02ce 0x59c6f242a9893e)) (q (w 0x3cec4f342cf9256 0x24445f7896e86ef 0x1abc1b88eb307cb 0x10ce36a8a2687fb) (w 0x13fa113c24b044d 0x764277424b8a4a 0x27ea22ac1df03ba 0x3092240c6d30d02))) (q (q (w 0x13560ef87c5198e 0x289a240c48113d9 0x66c03a44ef8d96 0x26ec32e8e2c89eb) (w 0x289c3fe868d017e 0x3b0416582391e72 0x119c22a84d50f8a 0x170c0ec85bd03be)) (q (w 0x12042e083cf03ba 0xc6407a40bf89de 0x29645738a2b0b2e 0x155c5ef880d1016) (w 0x1a344dd865d139a 0x170c2de8f39144e 0x27cc21989dd0b7e 0x13bc47983710902))))) (q (q (q (q (w 0x7740ef81d91c1a 0x115405f89ef128e 0x16f422a8670817f 0x2fe6f080bf0b86) (w 0x378207ac48b0bbd 0x285a05fc0bf00ae 0x87478e41d98d96 0x13a434389490742)) (q (w 0x4b464641dd817e 0x244449b41df9496 0x3e642cc43a187ca 0x77c4a943cf9056) (w 0x14c59543e593b2 0x1b3c36c824c8867 0x24dc7fa896e88ab 0x21c44af896712d2))) (q (q (w 0x166c3d284f888cf 0x2fa42c580508903 0x13be3308de689ab 0x37cc26ac48b09a9) (w 0x376c66f8c7f1f4a 0x16c56a44f99baa 0xf4605f83d080b7 0x2fd227dc0bf0a51)) (q (w 0x2fc0ab450b817e 0x14a605f8c1682af 0x4a00bc0bf002d 0x2fc0064013817e) (w 0x150605f8d50801b 0x15ca297c0bf0a5d 0x2fc5434571817e 0x162e05f8d988ae7)))) (q (q (q (w 0x2c722cdc0bf1135 0x2fc48345bd817e 0x170605f8ed88b7f 0x2fca2e1c0bf1de5) (w 0x2fc36245df817e 0x18d605f8f0a8bfb 0x35f2329c0bf0d29 0x2fc2474661817e)) (q (w 0x12de05f84b6891f 0xaaa342c0bf1199 0x2fc1ef42ab817e 0x137e05f84de87bf) (w 0x1e7a0f0c0bf03c1 0x2fc175468b817e 0x95e05f825685d7 0xf2a34ac0bf1515))) (q (q (w 0x2fc34e43cb817e 0x69e05f81a68d3b 0xa8235fc0bf1db5 0x2fc38642a1817e) (w 0x138605f84e08d8b 0x3a8a386c0bf11ad 0x2fc1054729817e 0x3fe05f80fe8417)) (q (w 0xe323acc0bf0eb1 0x2fc071438d817e 0xd7605f835c81c7 0x1482272c0bf09c9) (w 0x23a41ce40bf817e 0x170c18a4521912e 0x1ba2e1c1db0662 0x1bd405d818102be)))))) (q (q (q (q (q (w 0x10dc139406f8e0a 0x1bfc3e8806f0e9e 0x183c30687850e66 0x134431c863b0b72) (w 0x82037c28f07f2 0x6e401480cf012a 0x9cc0c18181017a 0x2c5c39587070206)) (q (w 0x2aac2cc806f0fe2 0xc1c0f64021851e 0x804375873d0b96 0x18ec0dc8029019e) (w 0x9cc0c18181017a 0x2c5c39587071712 0xa3c01087c70f82 0xecc1d882968043))) (q (q (w 0xecc1d8812e8053 0x14fc21a889880df 0x2561d983b10052 0x208205dc68f130d) (w 0xbf421940bd8332 0x40e3658062819f 0x4be091818f10e5 0x21cc10e836f15a1)) (q (w 0x45c0a7813f1272 0x2ec48d805712aa 0x1b2c4cd415f9316 0x806340899683db) (w 0x2f214bc681130d 0x2f63cb845f0906 0xfe614b86d5132d 0x10ce4ba868d130d)))) (q (q (q (w 0xebc32d85050be1 0x10cc1fc897d0762 0xa5c4cb4435931e 0x16c451f8ca0886f) (w 0x313403d876b0302 0x1d8444c850b1cf2 0x18046008551022e 0x25f405d891b0e8e)) (q (w 0x25c421983c907f2 0xa340af445f886a 0x164285840711f6 0x1dac213856309b6) (w 0x25c422f82f91802 0x263c21983c9086a 0x2ec48d805712aa 0x136c2858c4c82bf))) (q (q (w 0x10d61e4842716d2 0x30640478ee911f5 0x45c02f8c891042 0x22640af83b1075e) (w 0x1a8c2fe83f912fa 0x156221ac43512e2 0x15442b18e5b0a9a 0xf240088335086a)) (q (w 0x261c2a08200886b 0x1dfc1d6865b083e 0x208415580c28403 0x31140178447089a) (w 0x25c421782b70c26 0x30043ff85050a06 0xfe44be80390cb6 0x1dfc0af8899086a))))) (q (q (q (q (w 0x8041e48549022e 0xaac17c876a8557 0x10d405d891b0402 0x2ec17c891a8403) (w 0x177c2bb81508557 0x1dac5f885fd0a8a 0x10d41e480bb1236 0x1c7c4cd41518402)) (q (w 0x2a6c2ba836f042e 0x45c49c88730cbe 0x4ec155843f0bbe 0x54416585fd029a) (w 0x15c4aa82010aa2 0xf240af80bb1236 0x321c366899a82a3 0x141464d88730632))) (q (q (w 0x196c2818761026e 0x25541e481510bfa 0x25f405d891b00ae 0xc2a0a8c15f07f2) (w 0x544219415f8296 0x8063108d1482a3 0x80430382a51dad 0x1bc2ab8c828403)) (q (w 0x10be36589968557 0xa5e14b86d3132d 0x10d61b481170f5d 0x25f44cd847f0555) (w 0x25e402a86d50d96 0x246c14b898f02a2 0x2262155c4370176 0x16bc0f6444789ce)))) (q (q (q (w 0x55c34a897d1042 0x25541d6847308f2 0x25e405d891b00ae 0x25c4155893902a2) (w 0x1ec053844682af 0x5444bc83b30762 0x111e4b882ab1272 0x10cc22382650ed5)) (q (w 0x25c405d891b005a 0x1dac2a085b088bf 0x117c0ab84290836 0x2ec48d802d075a) (w 0x55e21982d312e2 0xa408b81871131 0x111c3ee87b50a7e 0xbe410e876b0bee))) (q (q (w 0xed41d881571316 0x25e415589390766 0x246c016843302a2 0x21ca0abc9710176) (w 0x43c08b87b50b42 0x15c4aa8b3d012a 0x5444bc82ab1272 0x25605d891b12e2)) (q (w 0xec44c58c3d03d9 0x7b614b898f076a 0x2f4c0f686cb0cf9 0x25444c80290f66) (w 0x25e41558939052e 0x55c47d897102a2 0x246c01682650ed6 0x10dc21989710176)))))))) (q (q (q (q (q (q (q (w 0x288c1fc897c812b 0xebc01487b30f2e 0x24e40a889790762 0xa5c4c780950556) (w 0x14fc08b81868177 0x25f4511879516b6 0x25e41d983b1075e 0xa5c4c7809502a2)) (q (w 0x25e20abc0bb1132 0xaac49c8151025e 0x7b60ab80bb1132 0x7b429f80bd0f65) (w 0xebc05d889902ae 0x5444bc83b30762 0x2ee14b898f012a 0x22641d9812f0a7d))) (q (q (w 0x11943ca8b5b0052 0xebc04a80bb00f6 0x24e40a889790762 0x145c21740bd8556) (w 0x266c0c4884b0be2 0x21cc05e897d00de 0x14fc01481231132 0x1ec232879516b6)) (q (w 0xaac49c80950176 0x5444bc8297131e 0xa61d983b1075e 0x2f3a037c687130d) (w 0x1bc014409586de 0x18b40a681c08053 0x1be0fa85ab05aa 0x2ee2e183bf0c69)))) (q (q (q (w 0x60205ec58f186d 0x3b8a097c0890256 0x320a8c02901ee 0x5ac3394157877e) (w 0x7b614f8e5882d7 0x214214bca5d0301 0xaae679842508a2 0x61a16ac4b307a1)) (q (w 0x363436d40998132 0xeb603d88c90f06 0x7e6548871703f1 0x1c5c711844503c1) (w 0xf8c12443af846e 0x15ca1d8c4c10a06 0x109426d43b3815a 0xf8e24e8bf8876b))) (q (q (w 0xfe62ef8b4105a9 0x1f8a217cc3302fd 0xda44bf89e90946 0x10de53787f68867) (w 0x5fa223c90b0cf5 0x114601481831efe 0x55a22fc1a51065 0xe2c1b244658b86)) (q (w 0x128e261843e8717 0x7121edc02907b5 0x940b382b70c3e 0x130e34686870d1e) (w 0x134600685c11c99 0x285a285c6951f6d 0x1af44f189d31c3e 0x141429184a70792))))) (q (q (q (q (w 0x14042818157022e 0x376c14d85c30616 0x53c3dc41579bba 0x9ac6074517829a) (w 0x158e06e800b0a9b 0x20cc2128cbb1359 0x1ec14085eb1a42 0x8b43b68a3f1fbe)) (q (w 0xbd410686bf118a 0x25a418883170632 0x158c11945a180ae 0x1cc43ff843f0b42) (w 0x22b406f80dd022e 0x514443814d129a 0x376c50186870276 0xec421285bc8ac7))) (q (q (w 0x37246ee85fc8763 0x81406a45638ac6 0x296437b839d0736 0x1686591807481ab) (w 0x16be2ab8aeb1455 0x17a4132856b1e9d 0x15ec16582f9087e 0x376c2b5c4c10b62)) (q (w 0x2a7a2f8cdc91bba 0x9222fbc9e30f12 0x17c66e485f11bba 0x183e32b86770689) (w 0x8ca30fc6d51451 0x15c6ed462d8ca2 0x19de1658b228c73 0x1baa37fc0291755)))) (q (q (q (w 0xa437646eb8052 0x1c1601487788ddb 0x1e12383c0291649 0xa417247178052) (w 0x1cce01487f485cb 0xb9a3a0c0290e81 0xa407542e78052 0x88e014822281d7)) (q (w 0x1d120f4c02903d1 0xa420947458052 0x1dae0148cf68827 0x24823bcc029194d) (w 0xa40ff47858052 0x1d46014875083ff 0x346a15ec0290579 0xa428347898052))) (q (q (w 0x1b9e01486e68a0f 0x269a127c029049d 0xa438d47958052 0x7e014801e8e37) (w 0x8206dc02901b5 0x55c39640218052 0x325a014cddb0ffe 0x129c32f853b086a)) (q (w 0x376c2ab84eb0ce2 0x2c843dd8afd0052 0x37240ec8ecd0f7a 0xa409c8dda8053) (w 0x55e0b587808053 0x140460781f3158d 0x376c09c82c9062e 0x42c0b1859682d7)))))) (q (q (q (q (q (w 0x1c9451f87130f76 0xc7407d877b1a1e 0xa8c3098f788217 0x143c3ff8233053e) (w 0x137c226841f120a 0x15d41ae85bd1066 0x26b41e98a17188a 0xc7c6008503190e)) (q (w 0x2174112866b09f6 0x45c0a088870216 0x25a44c8817b0bfa 0x141401c89e30c72) (w 0x2fc42a2892f0cb6 0x2ccc456410b8792 0x376a085c0390216 0x158c3dc86a30f02))) (q (q (w 0x1ffa085c10b0a2e 0x196c2c481418ca6 0x28a2085c9910216 0x274c0b585050052) (w 0xa630f89e30216 0x11c2085c0a90f71 0xff2018c0350062 0x18bc0834163868e)) (q (w 0x3960728024820f 0x225c4af80810041 0x472010c81f12ce 0x19447d7416b8792) (w 0x3fa4554811b06de 0x946e28e6b004a 0x136c48042258466 0x136c6e3429f884e)))) (q (q (q (w 0x162a151c057084e 0xfa18fc427002a 0xfe119845b00aa 0x2a401f871102c1) (w 0xa7c26d8579063e 0xfe213854b0546 0x11a401f81b3063d 0x2a4112403f80ae)) (q (w 0xfc2b7831f012e 0x15c213854b09b6 0xfe234845b00aa 0xfc02f8427145d) (w 0x254c1e2894a82c3 0x31320d9c937129a 0x11a40088559089e 0x4fc22d805502d6))) (q (q (w 0x177c7634225807e 0x8941e885950ffe 0x4fc2ac816100be 0x15401f816b0022) (w 0xfe00a846908b6 0x125c38641618d12 0x2a4316416b884e 0x145423988a91702)) (q (w 0x12cc63a4225884e 0xdc40b582250b7e 0x25244b2882f1412 0x58401286870e16) (w 0x18fc01f8057002a 0x7542f3862682c3 0xd941b38cbf19ce 0x162c2b8806107f2))))) (q (q (q (q (w 0x53c369854b092e 0x109c00a8161098e 0x228a0b0c03f00ae 0x5ae4af882b0ca2) (w 0x25bc41c86511165 0x2074651881283ab 0xa7e0ee8ad0844b 0xfc02b8897112a)) (q (w 0x2072151c149022e 0x45c01f8651053e 0xa7e02b84570546 0x2c843238bc50c05) (w 0x874391815d12ce 0x21c417f8f6d0102 0xa8c14f8937103e 0xfc21381d508ae))) (q (q (w 0x45c02b83a102c2 0x28220aec14900ca 0x1a1c78e882f0096 0x11e48028f151bba) (w 0x57411984070cfa 0x16402b8161007e 0xab4343838080b3 0x5452b8a2f07a2)) (q (w 0x17c08b803f084e 0x2824146829082bb 0x1a1c6ee81dd1292 0x8cc0b0803f022e) (w 0xfc802805902ba 0x7745d7405980ae 0x7741db415d807e 0x57449b881f10e2)))) (q (q (q (w 0x115c731803f00ae 0x25c05380a90466 0xe840b0803f00f6 0x242ff415d80ae) (w 0x162a008c03f0022 0x109c00a805902ba 0x576054858a80b3 0x16409f8427002a)) (q (w 0x122c4af40118022 0x3b52010c81f0042 0x37741198021078a 0x1841b283691e3a) (w 0x1142c5838d012e 0x5842a8846900ae 0xfc26380150efa 0x440a784270a96))) (q (q (w 0x54008814f02ba 0x1b2c3854011884e 0x4601f80110043 0x206a01fc4ef0a9d) (w 0x16649789250cf6 0xfe0088427007d 0x27a443e85e11285 0x33c0b3415d8b1a)) (q (w 0x441e58ec709d2 0x17e01f814f00be 0x58679784e51bcd 0xfc0a7805f0ffe) (w 0x1cec19b40118022 0x1cdc00881c70022 0x17e3468024807f 0x15ca0eac3c90a91))))))) (q (q (q (q (q (q (w 0x38842cd41dd815e 0xafc18a80330676 0x383c0fa8a1d16b2 0x245048df30d02) (w 0x3c6c33c863a853f 0x3c0c08b82968547 0xbfc33387ac85ff 0x15c4b782c90632)) (q (w 0x16cc4a98055011e 0xac44f442ff92a6 0x30e06184790332 0x20e4145808516a9) (w 0x8cc43481e30186 0xb744d98bcd0a8a 0x380c0a18b07005a 0x15c4b782c90056))) (q (q (w 0x152061c1570f02 0x60403d8bcd0db6 0x28fc57380c31166 0x45c1cd876d0eea) (w 0x1aec3c0836904be 0x98c02b896f0462 0xd1c17f82328187 0x27644308d668563)) (q (w 0x271c0fa85111ac2 0x1db407e8afd0a8a 0xda408b839b19da 0x8a406183610f02) (w 0xcf419d88f310c6 0x16cc18c8ecb0662 0x15c4b782c908b6 0x140207ec0550562)))) (q (q (q (w 0x19c40fe82b18d52 0x50c58387ff0536 0x3f4459830b028e 0xcec19888f30186) (w 0x22cc0af83191d96 0xe82061c5b301fa 0x20e207ec1470266 0x38c4f48b8d0cf6)) (q (w 0x287450b86e50daa 0x1a1c340866715ce 0x3f408b87ff0756 0x10402b896f1412) (w 0x51c4a981490266 0x285c75b863682bf 0x1dcc40383311712 0x3f44b7839d0622))) (q (q (w 0xafc143860900ae 0x10430182611dae 0x19c30384e917ae 0x1060af8065014a) (w 0x24d40a3805312a5 0x9146c440418082 0x15ac1244053840a 0x1b546028a3082bf)) (q (w 0x1b5451842058066 0xd3c18c8bb0848b 0x28fc581876d0736 0x782130c1810e46) (w 0xbfe14183150426 0x7d40048e211c66 0x7d41028a91062a 0xc7e32f83fa840b))))) (q (q (q (q (w 0x259a19bc7511d99 0xacc37e435d9812 0xe063448ae086df 0x26621c6c47f0201) (w 0x1a0420284dd0d4a 0x71c1dd83b78d1a 0x2ad20e1c1c30f0e 0x70a1e5c55715e6)) (q (w 0x26620e1c7870d0e 0x1a343408ae1186a 0x15fa1fcc7870776 0x3e521fdcb0f0af2) (w 0x1b046cb43fd8472 0x10ac0a480a51b5a 0x822052ca4307fa 0xe7c68c82df07ee))) (q (q (w 0x5263b687bb073a 0x36a104c5eb0465 0x6bc23143f781f2 0x4b449b44078b3e) (w 0xba421f441f92ba 0xad442a42e985ea 0x10862108660856b 0x196a211c4231a41)) (q (w 0x13041d2442789f6 0x71c0e28658874b 0x11b423584588857 0x14043e18502886b) (w 0xa141098256889b 0x1a5423942138506 0x2d0460f83d084af 0x9f613e82328507)))) (q (q (q (w 0x8ca142c4b50945 0xffc30c40a38146 0xffe280833d05de 0x3c92215c1d30855) (w 0x8a411944598a0a 0x11a61b6839c8453 0x27221d7c3af0465 0xa444f4446b94ca)) (q (w 0x70c303446d88d6 0x1ee224bc0190772 0x6e413a44b38ac6 0x14e413944c78376) (w 0xf4c60c44dd84ea 0x25b430b8a1c89bf 0x9b6573826c89cb 0x2e1c245807b14bd))) (q (q (w 0x13be28289e7106e 0x52623f81490c75 0x1662085c0af0215 0x1e5223dc47b0aca) (w 0x1dd41cf450f8ea2 0x20c14e82970b26 0x11a43f381488a2b 0x108416a41498eda)) (q (w 0x1c6a16ac13f0a92 0x37a42ac8fdf0aa2 0x23944f88563110e 0x5ec047810108fe) (w 0x10861468ad08203 0x6e60dc86e911c9 0x196a234c3fb0d21 0x1a143bf45178a4a)))))) (q (q (q (q (q (w 0x2742b984008a73 0xa74223409d820e 0x2c841ea8352820f 0x1db43b7875f15fa) (w 0x94c08a43d586e2 0xc9c1cb8e610c76 0x20fc42d85d70646 0x456194885d10ae)) (q (w 0x2a8c129c12d2029 0x15e40ea8a308647 0x46c08b8a1d1116 0x28240aa8b808237) (w 0x45c55986810792 0x5ec1918aa30236 0x2d741e8411b8e16 0x141452f41558d2a))) (q (q (w 0x84a191c07b16f2 0x7d47078315057e 0xa3404782a2864f 0x111e4d88a15072f) (w 0x111c2a5c3270465 0x281c03a847f0646 0x279a223c9b1142a 0x158e223854f8d9e)) (q (w 0x28544cc869d09dd 0x30046ba84b507ce 0x158c2a7859100ea 0x28745168a310d9a) (w 0x273a25ac11b0e16 0x1a047fd8a810002 0x11fc191832689df 0xc8e36789df0802)))) (q (q (q (w 0x45423f81a113bd 0x3d4c54a866d031a 0x4565148681051a 0x4540d0c3230465) (w 0x1db43408a291ff6 0x17a43938a3f1712 0x3fec04781a0822b 0x4540c086811452)) (q (w 0x306425387a0822b 0x38820d0c41109ce 0x277c79c81bf070a 0x1ec191c6cf1b56) (w 0x104466c882f0342 0x28a47fd8a81139e 0x8cc3ff86f90d02 0x1b3408a82fd09de))) (q (q (w 0x1c2c08d8aa3096a 0x29aa0d0ca2d1462 0x7741198739013a 0x1a045148ab30802) (w 0x27436789de813b 0x36ac345409d8d02 0x1b3404e43858bd6 0x8ca04ec1a1096a)) (q (w 0x27451641a183ba 0x12c437687a2813b 0x12c610b84c883bb 0x27625a809d1b4d) (w 0xf2460081c5056d 0x279a25ac7310022 0x194c08a8447888e 0x23c51c41159462))))) (q (q (q (q (w 0x1c1198fc9051a 0x137c28144e782f6 0x220c2bc877f0816 0x6043918b03012a) (w 0x1ffc15b82b30792 0x8cc191882e812b 0x25403d808f0106 0x1ffc37c84e70d02)) (q (w 0x5ec2348ffb022a 0x25651886cd1452 0x12d43ff83b1038d 0xf2404a80111802) (w 0x2560bd84691462 0x3b2a08ac1110465 0x46c3858aa3012a 0xc9a04aca2d013a))) (q (q (w 0x12643bf409d8072 0x307c281857107a6 0x5ec20085fd1d3a 0x141432d411b8792) (w 0x70a1d8cd190647 0xc64774857b037a 0x8cc1538a2b064e 0x1ec04782d10ede)) (q (w 0x1b644f384e5058a 0x116c1b889d70d5e 0xa4c14c8004854f 0xd4c6ab8f5305ae) (w 0x1c8c51f8b030eda 0xdc40ba8a4b085e 0x34141a04005825a 0xeac6b087b5094e)))) (q (q (q (w 0x238473b8233040a 0x2854223875d106e 0x4b404a8371054e 0x1c2c22d895113ae) (w 0xb1436c89e6854f 0xb461b88a4b0e46 0x28ac6ab80d100a5 0x2c0c3b6835306a2)) (q (w 0x4b41b88723147e 0x11e42d8902280a7 0x1ef476685990a0a 0x279c1bb82c501da) (w 0x1b641a0c9d70d5e 0x14c0c0807b0ae6 0x4b41b889f905a2 0xb4617e895113ae))) (q (q (w 0x10a420d84b70499 0xd04247835188e6 0x14c0c0807b0ae6 0x26c41688a15000a) (w 0x27e438585e9054e 0x4b451682fd1332 0x1abc4a8837113ae 0x5ec4a880e5012a)) (q (w 0x2aea153c0950d5e 0x29f2168caa3025a 0x2aec1a0c37119d6 0x111e55186d906ef) (w 0x23c51486410301 0x102c5d485c68933 0x1ec11c853f0992 0x60422a87b5094e))))))))) (q (q (q (q (q (q (q (q (w 0x14c12483ab1ac2 0x28a434089eb000a 0xbf435786910bd2 0x1a044e7820506e2) (w 0x111c24c82330dbe 0x1abc22d8aa306e2 0x1c2c04a82a705a2 0x1ec2b983508933)) (q (w 0x14029848f0302 0x28a43408ffb13d6 0xbf435786910bd2 0x2a8c22383771576) (w 0xa9c04a82d10932 0x8ca153ca2d0e16 0xa9c51842d18f96 0x1b6407689e6854f))) (q (q (w 0x12741f187e5189a 0x28a473b89b105f2 0x19441468053106e 0x2ef41198291085e) (w 0x5ec4fc89d7000e 0x1e540837105fa 0x331441781a51105 0x1b64514860b0eba)) (q (w 0x1a044e783710822 0xa040348d8c81db 0x8cc38481111cfa 0xa1c14e828d105e) (w 0x1b64514860b0b8e 0xd040768ffb05f2 0x1c3408989139e 0x2a8c12983711502)))) (q (q (q (w 0x28c438582a7012a 0x45c2fe4007945a 0x1c3858a3101db 0xc9c20580428223) (w 0x3a742b883d30efe 0x358460f8d550a06 0x5ec234845b0bfa 0x197c68e40438792)) (q (w 0x196c1d285510a0a 0x1ffc3f283b50e8e 0x26c400884b51802 0xdc40bd84690086) (w 0x50415b40438792 0x506581834f0566 0x26c20d2c45b2055 0x196c05f81a50a72))) (q (q (w 0x5043b78a2b0632 0x5ec234804313ce 0x1b6a021c3c906e2 0x30047fd811b064e) (w 0x5ec23484010072 0x145c15a40bf8792 0x5043b78a2b0652 0x11a434080bf13be)) (q (w 0x28c4021837102f6 0x2543858aa30222 0x3b32003ca2d000e 0x2d6c3dd853b19aa) (w 0x10e2ab8723147e 0x1afa04ac71b0301 0x28cc1e840bf85d2 0x7bc2cd411189f6))))) (q (q (q (q (w 0x46e1888315057e 0x155c0638dbd1861 0x10a425b8454818f 0x15cc24784730836) (w 0x1e0038aae8283 0x69658b84c703fd 0x27a44f183710eb9 0x250c4d1846b1056)) (q (w 0xa0614c839e84a7 0x3ac0a8808d0305 0x265449e42a78252 0xca6162876e857f) (w 0x1672140c31b0501 0x30ba18dc59915ba 0xb143de43418662 0x1b4c00343518b32))) (q (q (w 0xe961f683e886ef 0xf8e06d85010f12 0x3242223c6cb1da9 0x155c6ee846994ee) (w 0x3c54096844706e2 0x3aa43fd44478e1e 0x111c003449995fa 0x1eea223cf1106ee)) (q (w 0x175448a411f823e 0xcc411c86ad0992 0xc9c381824d07de 0x207403d85eb1b56) (w 0x1b2c49d80c5023e 0xfbe4a68c910f76 0x118420586250235 0x20742f5811a896f)))) (q (q (q (w 0x1aac25b807b0106 0x1eec5ab83ef0a82 0x1b2c4a985571922 0xfbe4a6893b000e) (w 0x3fbc25bc28d0545 0x137e4a6893d02f6 0x1b2c2b6824907dd 0x24f415f84df0466)) (q (w 0xfbe003817b1292 0x9dc12682870379 0x185c03d845d064e 0x20c423f8991142e) (w 0x18243d4445d825a 0x2e243cb860308c6 0x2ad44c287270816 0x3c0408d44df825a))) (q (q (w 0x137c03d87190bd6 0xa7c126823907d6 0x26745048a1702f6 0x155c1a844df8d96) (w 0x92422e84df06e2 0x8e426443518d96 0x1dbc1938d57049a 0xdc430b82c500f6)) (q (w 0xd444d689731366 0x52211cc2490d96 0x76423f828d0546 0x28fc30b874d098e) (w 0x1a4c73b808f0e4e 0xdc41948d5683b3 0xa3436589b30653 0x8e411981d9135a)))))) (q (q (q (q (q (w 0x1b2c6428dd683b3 0xfbc0ec8239804a 0x7662238377000e 0x1fb42cc85c506fd) (w 0x252c36589530aae 0x252449e894d057e 0x129c3cb8d5a857f 0xf8c52583e50e4e)) (q (w 0x12643dd8d190a0a 0xa7c47889fd09da 0x154c2aa8089011a 0x285c23f82fb130a) (w 0xd460968a1110c2 0x4b40bd8d2704a1 0xd441b8855708d2 0xafc09686930d96))) (q (q (w 0x17440008a0084a3 0x1d343cb84dd0b3e 0x8cc73b808f0e4e 0x615f82fd04a2) (w 0x292c1a982d71a15 0x296439586f71456 0x2dc40682990526 0x240c1b88fcf17be)) (q (w 0x26ac4d689a51366 0xafc17e80010d96 0x1c0ec82bf0472 0x2342000c44706ee) (w 0xc6430487c91592 0x355c51586b9050e 0x1f1c3de8a591642 0x46a0ecc3711922)))) (q (q (q (w 0x76e0ed82398662 0x1e3423183d70e09 0x5a439384170f2e 0x36ac0f041698306) (w 0x5a403d82518bd6 0x272c34b882903b6 0x214a0b4c3710bd2 0x346470785a107ee)) (q (w 0x5f41f0811f08ee 0x274c4e588cf02d2 0xa9c3b541698252 0x1f1c3dd872b16ae) (w 0x14142958d1910a6 0x272c467812902d2 0x5fa0b4c5e913a6 0xe920edc37111c2))) (q (q (w 0x1e6423b87411c1e 0x14041d584ff07a6 0x15941b885e91396 0x268412481d90ac2) (w 0x3462153c6cb13b2 0xa9c28282bf94ee 0xdc40d789cf02d2 0x9240ec85610aca)) (q (w 0x1b2c4ec89a113a6 0xc9c0198b5882d3 0x5a41f588d103ea 0x1b2c07286cb0492) (w 0xe5c119894102f6 0x273c0d789a113a6 0x28ac17187328067 0x2e243b686b5176a))))) (q (q (q (q (w 0x1c8c3938a3f1642 0x5a61b88183023e 0x3543e685ef0ba5 0x7ac67787f10fce) (w 0x1cf42ec83d718aa 0xe5c3c286eb0e0e 0x4a447382930532 0x2ed43c440d5824a)) (q (w 0x5a408f87e701f2 0x101c023850516ae 0x11e276808d07ba 0xcf41f68c9b07d1) (w 0x36c28088530f12 0x2b9c0448d190a0a 0x76c47083ab0302 0x15942b0804701aa))) (q (q (w 0x27641b8831b0c16 0xbf434984ed0d96 0x6bc4d089d31282 0x27444e788cf1396) (w 0x47d880070066 0x3cc2000c377088e 0x1ec2f58dab0472 0x14c2698ab50466)) (q (w 0x1b2c4f48253000a 0x17a41bb89e30d0e 0x250c17e800702f6 0x27244d189db13be) (w 0xa6435040058002 0x86c5818be106a6 0x10bc0ef87230632 0xdc417e8a4b02ea)))) (q (q (q (w 0x1fec06981dc8067 0x2ad409787b5011a 0x156c01980530756 0x1b2c4f483710cd2) (w 0x13b44ed88d305fa 0x17c78c89c91346 0x2784397837713c6 0x250c4ef846b000a)) (q (w 0x3cbc000c0070002 0x155c16282e0800b 0x374c6ed8df306e2 0xddc63f8b2b0d96) (w 0x37540008007000a 0x25444340018002 0x23940bd8de9201e 0xc84026400593e2))) (q (q (w 0xffc6c2885b0cca 0xb541f685270e8a 0x11e19d8eb88067 0x239c44185510065) (w 0xdc43058ff51d5e 0x16ac78e86cb1412 0x13a4003819b0f0e 0x27ac000855d1e2a)) (q (w 0x377423f868711ba 0x10e420b403386ee 0x37d43c88c910252 0xaf43e38181156e) (w 0x69451f8a6d16ae 0x8cc047828d0292 0x37744f588dd0066 0x14cc00386930d0e))))))) (q (q (q (q (q (q (w 0x26e400083771e2a 0x40aa019c7670e1e 0x94404ac7ff0c9e 0xe3403d8083103a) (w 0x1a3401283c90a8e 0x1c3698949129a 0x12cc0fa826081ab 0xdc42fe8117027e)) (q (w 0x1b4c1c68005142e 0xcc00083c90d96 0x1f7c1d64005800e 0xff4304822481b7) (w 0xeb406d88311072 0x36e03d809d04a2 0x197432d86a92055 0x1404180db0ffe))) (q (q (w 0xf2412485470d96 0x35400386d302f6 0x8e2002c0010066 0x213208fc2510bd6) (w 0x1524159865f022e 0x1202094c305080a 0x5f407583db0a0e 0x226044808d024a)) (q (w 0x1c8c6c28b031f69 0x29ec0bf8ced0a0e 0x3ac27982be81d7 0x159409484a70112) (w 0x3abc47385510ac2 0x47c3ff8a010c16 0x20bc3658dd706e2 0x237427b807b0106)))) (q (q (q (w 0x3724346847f13d6 0x1b4c06a8005004a 0x1600380010066 0x15441b88eaf1319) (w 0x264458381c30c0e 0xee449d8b0f07f6 0xef400780150032 0x1c0bd86d3000a)) (q (w 0x1aa418a40058002 0x1b4c4a6408997e2 0x252402f83c9071a 0x102c50f40d5811e) (w 0x140c2bb83d30efe 0x40409f84b309c2 0x60439387970da6 0xb4c1c685fd022e))) (q (q (w 0x35606a808f0792 0x13dc23f86d31b91 0x35606a8025011e 0x154410e83710e3d) (w 0x1fe4583865f022e 0x2f6458783fb1a8e 0x641dc893b0666 0x3541de800f002a)) (q (w 0x1c0bd80050466 0x8ca002c0010066 0x2746b040d58346 0x22421f40eb8792) (w 0xd3c1598d6109fe 0x8cc7a9876d0ebe 0x26cc1b880ed01d6 0xf2436989ad0d96))))) (q (q (q (q (w 0x26a402f893d000e 0x160008033000a 0x108c6cb40338e5e 0x68c1fe85590b1e) (w 0xf2404e88d50fbe 0x13418c902a8113 0x1ffc2c6865d0cbe 0xb4c12483c90112)) (q (w 0x250c36589e906e2 0x17f42208f52809b 0xdc4026823311f2 0x250c0bd86cb13d2) (w 0x277c1bb805f13c6 0x400380050066 0x42748160800b 0x191c5e84033800a))) (q (q (w 0x109a026cce10abe 0x5424b40899536 0x14450440eb801e 0x254c028894c81db) (w 0x1352028c941103a 0x21478b4101851e 0x6b208fc649051e 0xf0c1e0846f148a)) (q (w 0x182c2b485e0824b 0x5d60f7823282d3 0x8ca0bdc22d0465 0x7d411941a3846e) (w 0x2be0578232835f 0x8ca055c0ab0465 0x27c11941c384fe 0x76613d8232813f)))) (q (q (q (w 0x8ca054c0a90465 0x2df411940b18162 0x77613581f683b7 0x8ca0efc62b0465) (w 0x9ac65b41eb97ae 0x7d6206823283df 0x8ca0fbc26b0bfd 0x9ac318421b9b1a)) (q (w 0x8b624a8232844b 0x8ca11bce210465 0x384c119423999ea 0x98651d823284a7) (w 0x8ca13dca910465 0x2d24119427f9c4a 0xa4e75e8232851f 0x8ca14ccec90465))) (q (q (w 0x1adc11942a78b4e 0xb5670d8232857f 0x8ca16bceff0465 0x3df411942e38f92) (w 0x26e04d8232860b 0x138a18dc26b0e59 0x9ac07f432784d6 0xa96152823281ff)) (q (w 0x8ca19dc67d0465 0x201c1194351967a 0x1b6036823286ff 0x8ca1cbce910465) (w 0xfac1194197832e 0x6f60de8232874b 0x237a1dccb3f0465 0xf7c11943c184d6)))))) (q (q (q (q (q (w 0x9ae135834a8787 0x8ca13cc2790465 0xfc411941e183c2 0x4e609c82328697) (w 0x8ca1e9c5b50465 0x12bc11940c18182 0xd6e1ad823287af 0x8ca0d3c1a70465)) (q (w 0x81c11942a18542 0xf6e4028232840f 0x8ca105c20b0465 0x96c119435786ae) (w 0x18e031823284b7 0x8ca1eece430465 0x6fc11943df8eb2 0x8d611a8232837f))) (q (q (w 0x8ca0f8c1f10465 0x35c11940e381c6 0xd261a4823281af 0x8ca1f1c4c50465) (w 0x43c119403b8076 0x40e0818232821f 0x8ca100c2010465 0x7b4119406f80de)) (q (w 0x7e60fc823283db 0x8ca1f2c4330465 0xa7c11940418082 0x2960528232853f) (w 0x8ca17fc2ff0465 0x81411942138426 0xfa627a8232840b 0x8ca085c10b0465)))) (q (q (q (w 0x9441194385870a 0x11e023823284a3 0x8ca08dc11b0465 0x36c119419b8336) (w 0x27604e823281b7 0x3aa119c0a71d8d 0x193402640eb877a 0x3d630480f4809b)) (q (w 0x16621f5c51f0221 0x33c401f424f849e 0x14a2155c4250556 0x1ec06343ed87ce) (w 0x51414743ef8c2e 0x24c21b88a2828b 0x22cc1b8852087e3 0xff60dd81b887ef))) (q (q (w 0xb1e305837b058d 0x21424185ed08c1 0xbfa1ffcf291382 0x6bc168823700e6) (w 0x24c0c5813107c6 0x3bf2098c28f0162 0xbfe0498237800e 0x6bc168820b0609)) (q (w 0x4c2105c0090016 0x1d45284131821e 0xbfc00e820b05a3 0xb42202c0cf01d6) (w 0xb462028a2d022a 0x1ec6ab817b0971 0xd0420a83d5002e 0x273c3c383710aae))))) (q (q (q (q (w 0x25244b28a091152 0x1b2c02380930d0e 0xcec27482ab005a 0x1cbc79782d10d96) (w 0xcc412881b6802f 0x4c419d8299067a 0x5c0588f2f0d96 0xb4200bc2d10126)) (q (w 0x12c417417b8d96 0x1064239825708f2 0x86c59a851d0a82 0x9464c4802d0022) (w 0x155c1a684b1016d 0x182c12889cf0e42 0x25944a48a0906e2 0x29ac02542518126))) (q (q (w 0x22a412880a3105e 0x25244b28a0913be 0x3c746ee89b90d0e 0x5c168809302f6) (w 0x51410d40179e5e 0x51611680b10022 0x273c098804d004d 0x51434389491412)) (q (w 0x3cbc01680170d96 0xfac422401785a2 0x3b3402c810503ea 0xb143b787bd1456) (w 0x59c49183ef0aae 0x249448e80171bce 0x5ec49a83711126 0x33c0498919122e)))) (q (q (q (w 0xd4c06c8be4809b 0x8c37b8afd0dce 0x2ad440688030442 0x1f40298bdf069a) (w 0x248c4df80c70aae 0x1ffc49681610c16 0x22e400b845b009a 0x224c492892f124e)) (q (w 0x245c0bd893506e2 0x8e06780931232 0x379c03f81671245 0x28c40d829d0916) (w 0x24940bd89350046 0x24c48c8917125e 0x15b2011c017019e 0x93413286e3084a))) (q (q (w 0xb400b86cb0676 0x1360d6802305a2 0x6b400887310435 0x38c26a881c80a7) (w 0x35c0d34059850e 0x250c02c894080fb 0x1664a5894d12a6 0x31e5c68aed1119)) (q (w 0x5e40da80ef0221 0x17420e82fb0aa2 0x176049840b02b6 0x13fc1088e850d59) (w 0x2c8c19e852b062a 0x17451781b501af 0x276441c848b018e 0x1760d6809312de)))))))) (q (q (q (q (q (q (w 0x259c40f84d512b9 0x27443588828818f 0x10ec1f9861c81df 0x1fc3b880b717be) (w 0x155c09682771b2a 0x2bf45908b8901de 0xdc43b6876f0ee6 0x24c02e80c71aae)) (q (w 0x1761f8804508b6 0x9dc14885ed016d 0x274c50b83830aae 0x24c02e89691416) (w 0x54415a405d87e2 0x10f42ad871719da 0x2dc2448319067a 0x20ac1b88be111ce))) (q (q (w 0x27242c689e908d6 0x257c4f188d313b6 0x38c1f8805900ba 0x11403e82870722) (w 0x1b2c04982f90436 0xb402986e5035a 0xb4400b804d0ffe 0x1ffc029856d0046)) (q (w 0x8c365802d009a 0x10fa026c2d1002e 0xb2c25e83110d4e 0xb4075824d00a7) (w 0x122c02540598d96 0x2c1c46a801b1186 0x1ffc39887f9117e 0xb404984b300b2)))) (q (q (q (w 0x9942b640598d96 0x16401680eb049a 0x5c01186cb0152 0x17602680a305a2) (w 0x22fc05bc2f90ad9 0x2354107801a818f 0x1ec08588d1160e 0x31c05b80a90146)) (q (w 0x2a402c83f100ba 0xb4365804d0146 0x6e16880170046 0x6c011c0cf0039) (w 0xcc41c281b6809b 0x19dc14c856b0262 0x2c4049833b049a 0xb40a286cb045a))) (q (q (w 0x30406b81b680b3 0x61c1f181311b6a 0x51405880930ad6 0xa3a02ec059005a) (w 0x16402e82a7023a 0x6c026802d028a 0x355a00bc2d1002e 0x1b54003401b87aa)) (q (w 0x33c1e380170126 0x16636a870a809b 0x1b5411b405d802e 0x2de00b80a98126) (w 0x37c603820d017d 0xe5c2158299101e 0x1740a086cf0daa 0x2c4116828f032a))))) (q (q (q (q (w 0x24c0268205016e 0x3a4c11740bf802e 0xf8c24787e0818f 0x2dc122822d0ad6) (w 0x5c026811500ba 0x24c1bb8017817e 0x1c2a026c0cf078e 0x2de00b805d8da6)) (q (w 0x65c0098cfb00f9 0xbe410d4013802e 0x128a03ec1ad018e 0x1b4c17f40bf8976) (w 0x5d41e140c7802e 0xa6406f880f05d2 0x1b4147820b0c7a 0x6da036c22d0162))) (q (q (w 0x61c380810f0182 0x51403e80130162 0x24c03681150db2 0x31c36980b1002e) (w 0x4e0268017016e 0x7da00bc18b19ad 0x1360c3854d01ba 0x502036c093155d)) (q (w 0xb2c2a6407d81d6 0x8cc05bcb390163 0xbfc03a8a5100fa 0x1c2c0758a2d0026) (w 0x3061d98a3080fb 0x2da03ec2ff00fa 0x3ac03e80ad014e 0x28b400982ff0e16)))) (q (q (q (w 0x2de049835c80fb 0x45c099818d15a1 0x8742b58173187e 0x28a45518a31051a) (w 0x2a0438582ff019e 0x4c03e8a2d00da 0xdc2188030818f 0x6240c782f714ce)) (q (w 0x35d46c784b502b2 0x3c05684a91462 0x1c2c06380090016 0x28b403e87ff05fe) (w 0x12441f581b68017 0x1f8409986d9093a 0x15ac5a08173187e 0x33c049870b1462))) (q (q (w 0x30417f8a2d0016 0xb14491400b85fe 0x355c6f3876f02ce 0x3cbc365893506e2) (w 0xa3444989170016 0x33c0498919125e 0x1b2c00540318026 0xc436a8924806f)) (q (w 0x2a018c0cf0016 0xc6018807d8da6 0x6a060c0932009 0xa344e78a090aae) (w 0x13a407f8ddd0d0e 0xdc731872f0026 0x21ba00dcf150182 0x22fc4bd8b350cde)))))) (q (q (q (q (q (w 0xb42998011076a 0x31e04989370016 0x16945e486c51cb9 0xf4206bc42901d6) (w 0x2c2a08a2f0f16 0x6943e3805081bb 0xa344a2807b012e 0x4c0498937129a)) (q (w 0x124c00f881c80a3 0x14423980dd08f2 0x251445e80eb0852 0x25040098093126e) (w 0x99445f405192a6 0x1a3401280c700a2 0x250c146803712a6 0x24dc4a68949112a))) (q (q (w 0x2c018802d0126 0x422028c01b0026 0x180c23982170842 0xe842c78d73089e) (w 0x2fc30081170276 0x12cc12682cb097a 0x24c0088425007e 0x3ac005802d0026)) (q (w 0x15043c58154807f 0x207c063c819017f 0x39405980431e7e 0x257c4b7841f12ba) (w 0x2c0098093112e 0x2fc25240b381d6 0x3be0058a2f08e6 0x25c30180f51051)))) (q (q (q (w 0x1dcc5c480ef00c2 0x10a407589d91aae 0x18ca07ac013051a 0x25c30188390c12) (w 0x10a400980dd00c2 0x16c412680f5025a 0xfc075802d0a82 0xfc07a83290016)) (q (w 0xb42a085b1049a 0x4c14680eb0016 0x3bc04b816a80c3 0x18423589e906e2) (w 0x16c412684290126 0x4c05980e50a82 0xc40168051007e 0x6c07580370016))) (q (q (w 0x1ec05f84d880c3 0x278c50b89d30c2e 0x394075800b00c2 0x6c01f80130166) (w 0x18601b80510062 0x228c21b84a101dd 0x16c4126842900c2 0x2c01680930a82)) (q (w 0x6c01f80e501d6 0x18601b80510062 0x1b1441c81cb0c05 0x106c1e680eb1032) (w 0x18240648272812f 0x1fc439386030e9a 0x2a840d28ab5042e 0x27f44ec809700f6))))) (q (q (q (q (w 0xa3420d88b31412 0x180c10b810c812f 0x3ac40c86c51052 0x135a05fc41b079a) (w 0x85c2e586030c12 0x2fc03d8baf16aa 0xdc420d82c5139e 0x355c3b68a6d0ede)) (q (w 0x16c425040bf851a 0x10dc6ca88190a0a 0x39404980bf1142 0x2fe0098097051a) (w 0x2ad40b5807b1031 0x2fc45189c908d6 0xdc46ab876d147e 0x2cc049828d012e))) (q (q (w 0xdc018803f0026 0x25e030801b00a2 0x185c03d881909b1 0x22b44f18a1713a6) (w 0xfc0598061012e 0x4c00d8051006e 0x6e00586d50062 0xf201fc4131411)) (q (w 0x3046ee8f1d0d0e 0xf601b801b0026 0x1e1c0eb83fb0985 0x4439888d5117e) (w 0xc401680130126 0xf400d87ff0016 0x1de414481cc80a3 0x1860f48bad04de)))) (q (q (q (w 0x3445f28b010575 0x24c4ae893701a6 0x36458182ba812f 0x25c0bf87b10e46) (w 0x24c4ae841f126e 0x315420784cc812f 0x1f9c29d8c490b2e 0x1d3c5368b5b15ce)) (q (w 0xdcc04b80610e92 0x182c2ab834d06ea 0x230c022803712de 0x2574346802505f2) (w 0x259c05b895f083e 0x23044b0896912ca 0x2c0168093126e 0x6c01e80510026))) (q (w 0x173c3eb40978062 0x2ce14686e90b96 0x2c8405bc2e50b2d 0x1fa4243848515ce) (w 0x2fe31b8e2b0fde 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67707889606682459985420319),(1,297137347494770285183347638311),(2,67707446821770997436784671),(3,136352328269855),(5,16644694202),(6,98967590600839),(8,14698537099),(9,13893058606),(11,8043618173089632886919),(13,1080993117078241438),(14,12215115830),(15,20771215915287549316696197796276199441),(16,2072691),(17,12483739807),(18,1753174),(19,1277980),(20,1080982120619196528),(21,1058448728715944075),(22,136903090692231),(24,113811937214622),(25,67707446821770992873381919),(27,16980238522),(28,986406525491798130),(29,118210050646062),(30,8855446075509052784755),(31,5111447026911628703672495111626799),(32,9297875170711846223918),(33,10589399440955154325530),(35,136901479964718),(36,1843382),(37,37783101309046965024546833),(38,56221802836561649390739503),(39,747805852612901954708832616486),(40,8855446082107532066974),(41,1121516716020621426),(42,102816619053134),(43,1581239),(44,1843315),(45,9298240006266356342923),(46,1974387),(47,1753191),(48,225993552219197263399292880055195889720324450831974410),(49,9298240006267967332398),(54,2031680),(55,71032730817071915744944174),(56,131957033459880),(57,1080969475833340048),(58,1117024661265236065),(59,9334903784442890092658),(60,76171182131347187381174413),(62,16174932154),(63,37782510941179012280967216),(67,15975704562301630013454),(68,596758131408097936834097782898),(72,995415378846400626),(73,193),(74,75264266315626544627114098),(75,72543814250570160412295199),(76,87421510361223),(77,8670811979043004538926),(78,8080642278819042836526),(79,87420906364974),(81,113809185431598),(82,8855495621700211531822),(84,15101018270),(85,87420772081710),(87,113809051148334),(88,824239554906964015),(89,747749939867752461023859564586),(91,517287686287239341286995271216470185050184),(92,55919571413140853324472346),(93,9187320822454533054599),(94,5111746643766533032005462230925468),(95,20771621605576233811008824202821861424),(96,942144),(97,1135009922716500082),(98,124829560836968210466332689),(99,616565171889054039844110581874),(101,539789010548616072404778049552),(103,1523767),(106,8080642274971020574766),(107,75264303258657036793110642),(109,849337062091008968321012761952406895770603979274885208504268750979087),(112,116010826260627),(113,810745249437671470),(114,1135026967227383867),(115,15975443379912662442013),(116,237501021880400),(117,1925315),(118,106394769794063356484345873),(121,4868288391184024437630446938226735),(126,9298023791699646570557),(128,37783101309056312618115089),(129,9187559541825710022702),(131,4169401060404111015953),(135,87421711638574),(136,7933054828629255012505),(140,34155733468823776118898735),(141,828762948293771310),(143,11142342383908612857873),(144,9335174021861613166706),(146,1080987069764362399),(148,4584369330238999902557572564484155),(151,1288079526508879883),(156,1080966727187955758),(164,68457675951880885720917222854052151330),(168,15089589791725851959306),(171,842273747042017394),(174,7707939643711617854771332781965404),(175,118209782112370),(177,58034306104244307782770747),(179,986406528108871734),(180,114852565058373787259985949),(182,96768432914478),(185,968354193495605302),(186,100616656707630),(194,7932942225992777457819),(198,1116978473857425467),(201,856725237389661394958237040666),(205,837770145065492526),(207,1589869078779486234),(208,118211392626734),(209,129205167022126),(210,130869909614858717284786190),(212,1058470170803470504),(215,100616522227758),(217,5111761502068322764266882344632367),(220,11142914320168420458531),(222,1058442679187234862),(223,824250549150687278),(224,873790146729820294),(225,96768433111086),(226,873796743799586950),(227,124804368777350),(230,14905419600110310195234),(231,873791246241448070),(232,873793445264703622),(233,873797843311214726),(234,990912328974418034),(235,41875550224943698609341980537870835759),(236,94019452526638),(237,932347939015188526),(238,92370185011247),(239,1058437182568620078),(240,810742502202130478),(245,93469830922286),(246,6383339152709354840110),(247,851278747340455983),(248,7932852140254388437038),(251,6863013034425104359471),(252,8670811987838896226350),(254,8338910223695779127410),(255,1072086299564922611997169934350),(256,72846451511323793389076526),(257,1621361843598065703),(258,1058469619772219438),(259,62569069307995462026018862),(260,1058441029919817774),(265,833264898251276334),(266,70730241089747271422132338),(269,7157994304219489812526),(273,17531121683048928624328710),(274,6863013034425708339247),(275,10994750418568285085706),(276,102815948431406),(277,8043645193032022056987),(279,8634058125027579117706),(281,1058463574069076107),(282,7158178967747667476526),(284,7158129427602614665262),(285,9298240006267967332491),(286,1062978718636040331),(287,7932942225441410826304),(288,1053944578930204810),(289,9150449852302700060736),(292,118211325616242),(293,123709488251033),(294,76171182131329593450250374),(295,3925317732327529427855651474731282295419019290),(297,7084265876919165648942),(298,7084261361771176714298),(299,7822351843439410290830),(301,932347939417841710),(302,326708294806552993308968402850947722125371),(304,71032730812578761746235438),(305,842273747243212914),(307,34155991682703462462791694),(308,96722773211589328304087096),(309,968387181864443951),(310,106690101927969023299108879),(316,7158178974896976117806),(317,1058448727910498350),(318,792727004046802990),(319,833259400894464046),(320,1441214007528054825),(321,118211728785612),(322,1121514519010885746),(329,7158165463545855164462),(330,9150566931048664883227),(331,2398328957551734112270),(333,896319142465953906),(335,76170259573417089161904174),(336,72844680538322124657705006),(337,34155954793723862473629710),(338,1085468126920122414),(340,12214599734),(341,9298240006267967594703),(342,10469924892),(343,8043748803316745814131),(344,1121531011819684025),(347,1017933926738837618),(348,11289920815357093109778),(350,124836680667673518697365535),(351,71032472544640482080079918),(352,102816485187731),(353,102816485367922),(355,4103507277653807241283252995609058716256960546),(356,102816619585650),(357,100617327632498),(358,1581171),(359,120408737988662),(361,136903627808882),(362,8375664084310824402990),(363,66195846802871445372493870),(364,34156102444244244965580829),(365,1630361895557537869),(366,842273745229897842),(368,1873559573903409231),(369,828762948562378798),(371,14942272545964605792262),(372,115461137539186),(373,8080516178031825715357),(374,1013393482733314071),(375,75264192533156596718952563),(377,968389382431301786),(380,1053960522586808434),(383,16644522142),(386,932338592495231022),(389,102816619380850),(391,7158165463545855164550),(397,842273744625745967),(399,124252666609747),(401,120410952581209),(403,102816619323439),(405,1139547609016713330),(406,8855270421928506237040),(409,16376160370),(410,986406526565572722),(411,1010265462141132823407605940249),(415,16644694203),(416,136901480063123),(417,842266599142613106),(420,75263897236601840853581870),(421,1058448728715903022),(424,87421510311982),(427,581890458266155952502844833838),(429,66195846811884692343840814),(431,6899906541816393212043),(439,1032479775902142136430881038362),(447,1085496713215565870),(448,963850593868234867),(449,8855419042361449373723),(451,1139535512979595432),(453,1139513521673158810),(454,66196436765371994835509262),(455,114363102224523),(460,113261912186958),(464,1135012671697158205),(465,15100788766),(466,1135036313881370670),(467,58034047809302028981575737),(468,623980419786483958469878694022),(469,15791237121565339901978),(470,62266837758503016538882063),(471,1058448727105191982),(472,106393552768328251789287503),(473,118211392823431),(475,1017928977593811047),(476,102815008645166),(479,136901479964807),(480,8633918497493259206703),(482,37783101309053562094321711),(484,120410953375858),(485,37782510941179011878084622),(487,106394770294026689950908432),(488,116561924391106),(489,986391134677852206),(491,986391133402751022),(492,963883582840430656),(493,8670811988390463815726),(494,87421510279214),(495,626454183912689388502930833454),(496,7933045760948538302478),(498,5111721875293159824528658563309614),(500,74962256091032533139726382),(501,7933032308981179293810),(502,968387733029593223),(507,6490995067490967805571634844622878),(508,1013417128341094534),(510,1360219033223684131),(511,7464753769368126177029977337618449),(512,100614307520609),(513,134155586650226),(516,8744319691473646215216),(521,309519165923802827066224107567),(527,8043645209524696244251),(534,981897982156300426),(538,71334740857013389673750668),(539,5111761497232619485844655166988318),(543,134154512908402),(545,1855545175393804336),(546,102816485294234),(548,7158178972145177116786),(549,129207784546474),(550,981902929555505267),(552,122414291183444772698447894),(553,594269252609454745176567570470),(554,8670983131222074540166),(555,1080969473349263407),(556,14429134919),(559,1080987616164053008),(562,1121499123834781831),(563,5111761502069503382960881009295424),(566,41875225666774143691750395262588502047),(570,87420772114478),(571,124808731189362),(573,1585335794821357645),(589,134705409843314),(591,15100985398),(598,7600878300365559554063),(603,34155954793723863614480398),(606,120410684416114),(607,12765583798203610259485),(608,118211661160562),(612,765690009562390577),(613,1134992874849968189),(614,34458075608697675058839570),(615,109412398870107956041179215),(616,76471457997162163891142791),(618,37783101309056312618123281),(621,986406529451376754),(622,747788327911460495553596801038),(628,1859699),(629,1017928977057505394),(635,3579060207453001211918),(636,623994323983093688971224547376),(638,100617260425262),(645,8670924591576965587083),(647,1010265462141132823406800633881),(648,1053962723757801586),(649,136901480063142),(650,279803768244499925294983127057),(652,4949190221428616101470657558544413),(655,118211795427442),(662,71031550081331611405697138),(663,121510599205058),(664,9150602997785010258034),(670,100617461899411),(672,1121515618656944322),(674,102816619479154),(675,1121511768218574962),(677,824236806195003438),(678,100617260417071),(686,120410953334931),(691,8855364983771751915550),(693,968387731620257906),(694,1135026967227613342),(702,1597526),(704,129204093018158),(705,846779546564911218),(706,4169319980766740209695),(707,7932942225441410867314),(710,9298240005718076661856),(721,124259109585010),(726,264946977058590268120166260767),(727,37782510941179012280967224),(728,118761685409906),(729,102816686727282),(736,842273747646120104),(737,1121499123834855559),(742,2398324453953180459022),(750,8043645193034236928064),(753,13282196222757367775272),(754,986399381619105906),(760,16107331696),(763,871582331471207838678326116464),(765,990912325082046578),(766,120410952908914),(770,1634868793652772943),(775,626465971271593633750669525106),(776,648580475593957425),(780,837770147146121331),(781,55916988558237004380774447),(782,57491484122092335728539755907505143818),(785,1121520564580032626),(788,1135039063399415980),(794,98967590625448),(798,614091105937023891002551746674),(801,8670956105778502656114),(802,124255217016946),(807,9187496480434736799858),(809,8670983144970600857714),(810,9298276030114432434290),(811,1139547610090455154),(813,120411020517490),(814,1099002568590942322),(821,1121516718168154226),(824,1099002566443196530),(825,846779546565165170),(826,12987070839973862924367),(831,842274297670320242),(837,8043744285425212391538),(844,8855491084563197567006),(845,1098993770350174322),(847,27808651527886044909617183),(862,9335110950026084720754),(865,1585320401255915597),(866,8744711567872341065870),(867,9298176929482153582706),(872,102815008792718),(878,8670956105778502721650),(880,15101067328),(882,1121520564311597170),(884,11142342363015744405542),(887,15089887040847405711394),(888,2398346971951317467174),(889,34156139337725794375401519),(890,3514655),(891,3547451),(893,8338910223695174844530),(894,1032495794575179479632694444058),(895,264949393471234821048244518918),(901,2031731),(903,13825368142),(906,2398324453952106733582),(907,1837523629186318408),(910,3514653),(911,37783211921946417352228890),(916,8670956116774357254286),(917,3547423),(919,15033327712),(920,1017933924591100018),(922,950361788238839923),(924,4464621025927287545903),(927,11031603344631304355874),(928,55497419007053436558229603100800909382),(933,87421711335440),(934,3481903),(936,15052993577442018426905),(937,282280554095039643588122443794),(938,9298276030114566692978),(941,3383607),(943,3383611),(944,8080642278820653785222),(946,16644489331),(948,80273610948695),(952,37783211944481458322112560),(955,4169432579004432842800),(956,14942074387581001416719),(958,129207314636939),(959,990912328974811250),(960,842273747041992818),(961,711649014735487006),(963,80273610948710),(967,37783101309053562094215197),(969,136901479940249),(979,8043600154838469697559),(981,842268247806033966),(986,3514715),(987,1032495794575179479080858001434),(988,1080944184179867760),(999,41875550200192758055314381945004490768),(1002,9298167939323516395550),(1004,3416427),(1005,4169256925423617753102),(1009,8265006121920630620221),(1010,1116972981198831736),(1013,202866405638224),(1014,37783101309060161311834191),(1017,13577312604388730609711),(1020,1053922586415644778),(1023,1917155),(1024,1017931725836279922),(1028,9298276030116445962354),(1035,11585118278274758623261),(1036,1058459725644046478),(1042,856720401243413320762238025787),(1048,1080987069696835665),(1050,9298167922280885215325),(1060,6825804271210400849968),(1111,32342123342444148541308942),(1119,837749804301860922),(1121,864771402066083904),(1130,1008886590141939808),(1132,65891069400007353924329531),(1151,279803768724178326555627741209),(1176,7464550728467797728579036809797680),(1183,8080538682834816122944),(1211,8855365002463449587776),(1231,15705227370),(1244,1753203),(1249,13577312604387119996975),(1298,37783101309046415268732945),(1300,16644964464),(1301,1441220604597854264),(1302,2031798),(1304,2031830),(1311,3383583),(1316,11843372707404541820988),(1317,1288079525166702614),(1320,16644833376),(1324,3547457),(1329,3579064711052628934670),(1333,1080943082252017745),(1334,3383599),(1338,2072758),(1340,12282380345),(1343,9150512881256066572303),(1344,16644915306),(1354,1441214007528063023),(1361,16644522042),(1362,136355549724784),(1367,16644571200),(1368,16980115520),(1376,1135043461982617785),(1384,2398346977998698528794),(1387,1771099121151404851214),(1389,2398346971950243561486),(1395,3514721),(1400,69291121041790809157195973726378098714),(1403,103366643761299),(1404,3579082729848245289008),(1406,3383643),(1409,3416379),(1419,3547439),(1421,138552827887740),(1423,7708172341677700124820318760296474),(1424,3416445),(1425,136901480038553),(1433,120409073901710),(1434,120411020517523),(1436,873798942822842502),(1443,1288079523287638030),(1447,123157516910679),(1450,2398346971951317434382),(1451,3383631),(1453,3416411),(1462,837755299443515453),(1464,2398328957551734079502),(1465,4169432588351825117201),(1466,968374534997622918),(1476,3481969),(1478,1135030266030686301),(1482,3383659),(1483,309519165923789295375412863002),(1484,1441187618644942865),(1485,2398328957552807952398),(1490,2398346977999235465242),(1498,13578388967448719925321),(1501,1116992773347090489),(1503,12765583798204147130397),(1504,129207784136843),(1508,129207784038539),(1509,1139543212648317098),(1518,1080943079768596527),(1522,12765561280206010277919),(1524,13577366650333239574576),(1528,118211594215559),(1536,118211594543239),(1537,12281339943),(1539,1116998273120706712),(1552,6715263390866586460175),(1553,8154384215269987958920),(1555,1058466873409683661),(1556,120410617782426),(1564,1441220604597829661),(1565,986391685037965471),(1566,13356005721448725102666),(1567,113810125045899),(1572,12765709902292852490266),(1576,3579082731499056414746),(1589,1558330689396105298),(1592,100616656593031),(1595,1585320400987488281),(1599,14631223386),(1603,4612122915974116999197),(1608,1585329197751697487),(1615,4169432588351825379376),(1617,4612172460518827057181),(1632,11806425149669825175577),(1633,123617277192009961460531234),(1634,4612172457219889520669),(1643,981886983818403975),(1645,157239759593498),(1647,15704965226),(1649,309519165923766794971811274812),(1661,132503030833198),(1663,1058460275534192779),(1670,14020088509751939129436),(1672,1558361475721682970),(1676,1585329197751664719),(1683,12802864581624392540186),(1685,1135043461982617789),(1687,3579082725447916797974),(1690,15237960914989107077151),(1693,136901412487222),(1702,193528609906768),(1703,100953275899622720008749135),(1705,12987070831177098764368),(1706,118211594535055),(1707,1441220604597854256),(1712,118211594535046),(1741,1974454),(1743,9298140900131283918875),(1745,6715317473095985897526),(1751,76171182131347188388020378),(1753,6973639411135840378894),(1754,1053962174002225353),(1762,12885614656),(1763,14362869824),(1764,16107880560),(1765,711647911263723535),(1768,12886392896),(1769,13825917006),(1770,15033876576),(1771,16913186940),(1773,16107618416),(1774,16107069552),(1779,1753270),(1782,119861130215514),(1784,12215107614),(1785,16912924796),(1787,13825138766),(1790,7600923336362504347663),(1793,986391134678106271),(1804,102816753819818),(1806,995415378779332754),(1812,1135026963334570077),(1813,4169432588352093814832),(1820,12322906976431257542726),(1821,12322906976431257542670),(1826,7932924197847889485967),(1827,986391685037899935),(1841,10604142622),(1842,981870487519322139),(1845,14362591262),(1846,103916131229862),(1850,981901830581215370),(1857,7158178974346951868550),(1860,824239005419749462),(1867,8855364996965891448886),(1879,37783101309056312685486140),(1890,1116991675178483832),(1894,1585335794821455960),(1899,124806650757288),(1904,37783101309056311812915229),(1907,14362787926),(1918,16644292638),(1920,1121521114201645228),(1927,100065357152390),(1931,11142306355109513519118),(1932,8265123242997524987979),(1934,15704416362),(1941,12215058456),(1943,1491059),(1944,1008905284121591904),(1946,136354475171936),(1948,98967590600806),(1961,1441214007528095791),(1964,2914842299064660647967),(1965,1288072927291629590),(1966,2398328957001978265617),(1968,109412398870107956040917039),(1971,118761685672083),(1979,842268248410013742),(1986,131953610063959),(1988,100065759387672),(1999,96723363809133160428929071),(2001,34155733486838174628380719),(2002,12214992912),(2003,12885426231),(2006,309514329630133965006056054801),(2011,1058460275534078091),(2014,16644177936),(2017,981871590655615111),(2028,9298212975316300472413),(2036,14362574876),(2037,8855491099955487432747),(2045,16644685902),(2050,12885844032),(2051,136353804714048),(2069,968389382431506615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bf422880d30a75 0x22c1738779147e 0x200c22180b68117 0x22c26e40b78f76) (w 0x17640e680b714da 0xde405f85cb0bb6 0x182c2ab81b306f6 0x2504146803712a6)) (q (w 0x252c4a689491286 0x1a4c04988bd128a 0x1872064c0130016 0x1dc4243848515fa) (w 0x1fc022812d0eda 0x3f644e88d5706e2 0x34e4f08a110ff2 0x2d6c2a984ab17c9))) (q (q (w 0x5fc24387230e2e 0x218c3a880f7193e 0x172c0f286ef0f26 0x1ba4030860d03c6) (w 0x27f447880450166 0x772022c28d043a 0xc64189875303f6 0x292c54a82b301a2)) (q (w 0x2c0c37a876d06aa 0x1143a4874f14da 0x2764568836b06da 0xb40678d9f13fa) (w 0x4c10e828d0016 0x16ec3b889ca808b 0x75c022841306e2 0xa34005802d0126)))) (q (q (q (w 0xfa022c2f90026 0x874236804513d6 0xdc2b682f901a6 0xb4009845b051a) (w 0x14404b80c90016 0xc6018801b007a 0x155c38f831f0d3d 0xe0c3658a1706e2)) (q (w 0xc44f18feb13a6 0x4c02880970192 0xf400d87ff0016 0x104c36588b28063) (w 0x225c45688a31156 0x24c0188895114a 0x6e009801b0016 0x343443885510bf5))) (q (q (w 0x3d845ca880302d2 0xcac21f896f0cbe 0xb2c39884bd0b52 0xc601680111186) (w 0x100a01ec2df058d 0xfe19981c7038a 0x2a022c1d711a9 0x6e03e801b0daa)) (q (w 0x21c535850501d1 0x153403d80a11ece 0x2594146804d03ee 0x1a1c6ee89b913be) (w 0xb400d80130126 0x6a026c00b1e5e 0x147436240518046 0x11dc032860309fe))))) (q (q (q (q (w 0x30fc21480a701ae 0xb42b581730a9a 0x8cc058824c80c3 0x14401686cb00c2) (w 0x6c00980cf024a 0x34ea028c00b009a 0x2494497892d0826 0x24c48c8917124e)) (q (w 0x1440058013019e 0x45c5cb887080c3 0x5cc40f8c3f0316 0x257401281010ad6) (w 0x25944b780310d1a 0x24dc4b4896712be 0x6c00980cf0126 0x18401b800b005a))) (q (q (w 0x6ca018c04d00a2 0x61c4a080fd0aae 0x254c45f80a70022 0x6c00980931286) (w 0x18401b800b005a 0x93c2cb409780a2 0xe740ae89f1110e 0x200c1fe8f9f1ea6)) (q (w 0x1d8c3af874d0eda 0x2e341a7871d15ce 0x4cc07e82b30756 0xc40c3854d022e) (w 0x114008801b014e 0xb40288037012e 0x24c009800b00c2 0x134030802d0162)))) (q (q (q (w 0x1b5403e800b0026 0x1b2c17f400b8016 0x246401988928027 0x6e00580cf0126) (w 0x2c04980051cc5 0x200dc0c10036 0x24c48c8893059e 0x36a000c00b019e)) (q (w 0xf242a3838d0106 0x3ac34680250492 0x256444b89690dbe 0x2594009895f0016) (w 0xc6049801b0002 0x1eec2a58d351ac1 0x155c1e58c9100f6 0x25dc01880e512ba))) (q (q (w 0x225c4ac895f12de 0x2c049893712d2 0xc600d80010026 0x3540718a5907ed) (w 0xec43c185470f8e 0x39ac124809d0792 0x2c44e88950126 0xb8c1874033915a)) (q (w 0x9241438319037a 0x10dc072807f0b5e 0x22cc23f80331142 0x225444e88ad1146) (w 0x1b7c075800b000a 0x4c049801b0002 0xf241c640138062 0x25bc1e5895d0063)))))) (q (q (q (q (q (w 0x1c27b80250d96 0x25644af89771bfa 0x24c49b8969112e 0xce00d800b0026) (w 0x1dd44508ae70761 0x22cc7358d5700fe 0x11fc14682ff0d96 0x225444e88ad1146)) (q (w 0x6c0008033000a 0x4e00580930026 0x256420f88af12b9 0xc52019c0930016) (w 0x4fc46181af0c9e 0x92400383c90bfa 0xde0058093000a 0x155c3f685c90b59))) (q (q (w 0x1a34012803712ba 0x1ffc365896f08ce 0x257c4b3897712ca 0x1449b896912b2) (w 0x2c0098093000e 0x3bf4003c01b0002 0xf243ff8128806f 0x15443ea8e6b06e2)) (q (w 0x22cc34c83711d5e 0x228c45580370d96 0x225444b889d115a 0x2c0098093000e) (w 0xc401240078036 0x25dc6fe84f70066 0x25a44ac895f12ce 0x2c0098093000a)))) (q (q (q (w 0x6003801b0002 0x1ce445986cb1161 0x228c455847f0826 0x229444b889d115a) (w 0x4c0038001112a 0x1d92000c00b0126 0x2cd45ba400587d2 0xc642d789cf074a)) (q (w 0x1b2c50484e905de 0xc6407081f0800f 0x29641d58a2b022e 0x141468c87c715ce) (w 0x25245048371000e 0x1c439a870f0d0e 0x11c060800b1ac2 0x40cd80050d96))) (q (q (w 0x11fc38740079e5e 0x1e4dc800b000e 0x2d5c0c586110291 0xb6446e8e39055a) (w 0x4c22c8a628027 0x104406f818700f6 0x4e6b089cf055e 0x6e2ae876103e1)) (q (w 0x1a1c78e80131291 0x61c04f88310e1e 0x1cd400d82af01be 0x1434980c11ac2) (w 0x40cd800b000e 0xaba002c9b91e5e 0x2c0cd86190036 0x142f889b9000f))))) (q (q (q (q (w 0x3cd2002c0011e5e 0x33c49280070692 0x1600080051372 0x9cc68c8b6d04d9) (w 0x45c5368505026e 0x5240f18501089a 0x237430c8035030e 0x7dc112870f1292)) (q (w 0xa34343800b04d6 0x129c412893c800f 0x2bf457384ff1922 0x2be43b687750a0a) (w 0x24c5c683a11ea6 0x302009c28d0016 0x143858693000e 0x164dc80011e5e))) (q (q (w 0x1ec7228457010d 0x1cbc0028ddc800f 0x43c2a58b74800b 0x2464005824904a6) (w 0x24fa00dc0cf0126 0x92412981870a96 0x24c48c800b000a 0x2efa018c001019e)) (q (w 0x324425387bb15fa 0x257466b85dd1ac2 0x61c00d88710062 0x24dc000824904a6) (w 0x14049800b12b2 0x6e049896500be 0x9fa011c0230001 0xc660383450482)))) (q (q (q (w 0x1d4019c0ab0a95 0x35846aa854a806f 0x31ac1a840458792 0x13b46b08e89094e) (w 0x1eec57e8033009b 0x254c4a085571922 0x1460af800b127a 0x2e3430184c90811)) (q (w 0x43c03380650082 0xcc744847506a2 0x2682030c15f09da 0x1ed4573804d1922) (w 0x3f408b8b8d0756 0x24c7448351021e 0x2e92032c4ed0016 0x45c15983710632))) (q (q (w 0xf7427e829f0526 0x1b2c02880650012 0x6c005815f008a 0x8c01b84ed0afa) (w 0x379c011c001000a 0x1960118a3080a3 0x6bc05583310425 0x29402987870526)) (q (w 0x27c104405381d6 0xa7418c882f0236 0x14c4e7807f0b5e 0x375c4a489a908fe) (w 0x2c012801b0d1a 0x8c02880650d96 0x3fa2028c001000a 0x11fc651804b0e96))))))) (q (q (q (q (q (q (w 0x375c4a489a90c16 0x6c005868d133e 0x8c03286cb004a 0x34ea00dc0510002) (w 0xa344918a2d00fe 0x246448b8e9702ce 0x8e00580cf0126 0x141418c81191ff5)) (q (w 0x12e1e4865b2056 0x1ec53f8017030d 0x11fc39c8a070546 0x1b4146804b1ff6) (w 0x4002802300ea 0x346200bc00b0036 0x45c0b18317033e 0x25bc6b08bf10a0a))) (q (q (w 0x1b2c1e4865b0bfa 0x2c4ac89370a66 0xdbc40b404b8126 0x62c438822b0742) (w 0x2c5c37b811f103e 0x155c64887c70f7a 0x12c4ae86cb12de 0x24c49b895912ca)) (q (w 0x6c011800b0002 0x2be2025c017000a 0x1ffc61383a10aa2 0x193c1418505026e) (w 0xf2432d85fd2056 0x2c16980930d96 0x268403f89b280a3 0x273a029c00b127a)))) (q (q (q (w 0x21c15187c701da 0x20c43e78053010a 0x14436580130316 0x8c00b804b051a) (w 0x6c00280010126 0x5e51880138016 0x4c01280931b89 0x12e0058df68047)) (q (w 0x354c28484f10e81 0x1dd430a8ae71a32 0xdc46ab8b570de6 0x27ac209807f0292) (w 0x1a346eb894911ba 0xa34025847f0d96 0x9400b86930046 0xda009c01b0026))) (q (q (w 0x33c009892f000a 0xc6428c40178002 0x126c2ab88870622 0x274c1d2810f08ee) (w 0xcc02287b91ac2 0x1b2c50b83710be2 0x25a4002800b1b92 0x4c497894d0126)) (q (w 0x6e00b8001019e 0xa4c57e80090099 0x16bc2cc83190f76 0x349c25f40098aae) (w 0x62c0c38887022e 0xdc40048831013e 0x274c3658411142e 0x26b42f88991008a))))) (q (q (q (q (w 0x253404989691b92 0x14067892f0002 0x6c505800b002e 0x4c51440098026) (w 0xbc6118c26802f 0x3554141828717ba 0xf2402885031ac2 0x4004809312d2)) (q (w 0xb4c0678013125e 0x6e0058017000a 0x2c418845700fd 0x4c4a6809312d2) (w 0x1ed468840098012 0x48c66b83ab1ac2 0x62c7228887030e 0x17c44e985570012))) (q (q (w 0x5c3658a1706e2 0x2c067892f0002 0x24c0098969129a 0xf2400d80948013) (w 0x24bc002800b0012 0x372400b80cf0026 0x17c4ef40098026 0x97443e40138012)) (q (w 0x27842c68f19198a 0x272436589e900c2 0x2944009804513c6 0x2c049895f1286) (w 0x33c00489250002 0x245284013800a 0x2fc41e48cd6802f 0xd3c15983170a9a)))) (q (q (q (w 0x62c7228187022e 0x29b43af811f1056 0x27a41b88d570eda 0x268c4a186cb04d6) (w 0x33c49280010016 0x4c14689df000a 0x24c004895f13c6 0x277c3468025002e)) (q (w 0x1602c80018012 0xc2004c0a90001 0x3554329833505d2 0xf242be824b2056) (w 0x33c04984ed02ce 0x140008a310016 0x4e00086d50012 0x5b418880730689))) (q (q (w 0xe9423b819502ea 0x358423a81df0b02 0x24c10284550d9e 0x13b42be815f0016) (w 0x5641ee40178332 0x6e276857d1672 0x102011ca250195 0x6c1a880230d9e)) (q (w 0x6640c780171502 0x2abc5148aa302be 0x24c5168ffb1462 0x2400280010016) (w 0x1600086d50026 0x3c00a801907f1 0x5e02480008027 0x194c28d87ff0a61)))))) (q (q (q (q (q (w 0x2200dc3c90cb6 0x20da011c001031e 0x2d52017c681023e 0x3994042834f1806) (w 0x29b43af802f105e 0x8c0c68f530eda 0x2a8c00d828d0332 0x28c47fd8aaf1452)) (q (w 0x2c00080930e16 0x1b5400b8009000a 0x600080130002 0x2617f80058da6) (w 0x2352009c47b0a1d 0x1438540178802 0x4dc2fe8a30800b 0x2e200dc009000a))) (q (q (w 0x40ac6b08bf1022e 0x28c40c683c90bfa 0x24c00d8aaf1546 0x6e51680050016) (w 0x2ce2011c6cd0001 0x24002810f0066 0x1a0446c8a08805f 0x28747d689d68063)) (q (w 0x3fec0118031106e 0x2a8c0498aaf0016 0x28c40af802f0316 0x28b400280090036) (w 0x33423e84cc8013 0x2efc36185991d9a 0x1c743da8ae702ca 0x222c4eb82950756)))) (q (q (q (w 0x2e3401889f9143a 0x2944004818d0046 0x6c7fd8aaf1546 0x28b4002800b0126) (w 0x436980010db2 0x2dd43b480248003 0x247400780150032 0xd1c000c001019e)) (q (w 0xf6428280c4800b 0x18ec1338b730fce 0x25dc40f807b050e 0x26c13d81c312b2) (w 0x175c03a81bf060a 0x225c4b6895f12ca 0x68c51680570272 0x1dc36f40098002))) (q (q (w 0x1c2c33983db0592 0x68c0048395145a 0x13a408140098002 0x379a005c0010012) (w 0x1df41d783570072 0xafc6f3400f8002 0x1df4007814d049a 0x400580090d96)) (q (w 0x97c232824c8017 0x19cc3c086dd06b6 0x1b2c3be806309d2 0x40d180090016) (w 0x2e16180008013 0x2007c2310001 0x112400040158346 0x6e0a780008033))))) (q (q (q (q (w 0x2011c14d0001 0x51c00040258296 0xc61ac8000805f 0x2019c13d0001) (w 0x50c0004037826a 0x1161b080008083 0x2025c3650001 0xd9c000404d86c6)) (q (w 0x14e00282b880a3 0x202fc2c90001 0xe2400040618452 0x19e0ed800080cb) (w 0x2036c4eb0001 0x151400040718a5a 0x1de2d9800080e7 0x203ec5e50001))) (q (q (w 0x484000407f8686 0x21e57b80008107 0x2049cdaf0001 0x1411140958c46) (w 0x26e7238000812f 0x204ec2610001 0x3ddc000409f84f6 0x29670c80008143)) (q (w 0x2053c5c10001 0x19cc00040a98ce2 0x2e633f80008163 0x2027c005009d) (w 0x1b1c00040c18d36 0x32616a8000818b 0x2065c2c10001 0x1b7400040cd86be)))) (q (q (q (w 0x34616b8000819f 0x2069c7ab0001 0xc9c00040d58636 0x3663aa800081af) (w 0x206dc3b90001 0x160c00040dd8da2 0x38e1e0800081c3 0x2072c7810001)) (q (w 0xac00040e984f2 0x3ae1a580008057 0x2076c2eb0001 0x4e400040ef830a) (w 0x3f6002825481eb 0x202ac0550001 0xe1c00040ff87a6 0x40e1eb80008203))) (q (q (w 0x2084c2a10001 0x20d4000410b8616 0x43e61d8000821b 0x208ac2dd0001) (w 0x2004000411d8536 0x4861318000823f 0x2091c3db0001 0x96c00041258c86)) (q (w 0x18e03180008253 0x2096c1fd0001 0x8fc00041318b0e 0x4d622280008267) (w 0x209bc6bd0001 0xcfc000413987be 0x4f670180008277 0x89a09fc2350001)))))))) (q (q (q (q (q (q (q (w 0xec0004005800a 0x5062e180008077 0x2037c06f0001 0x2ec00041439d06) (w 0x51623280008177 0x20a3c1570001 0x7e400041499666 0x5361d780008297)) (q (w 0x20a7c3e50001 0x134400041558716 0x56611d800082af 0x2061c0c30001) (w 0x7ac0f040018052 0x2022050c0a10053 0x1a9432d415b8792 0x243ff865d02b6))) (q (q (w 0x56e6f38a751e5e 0x1c2c02f82b71461 0x576004815b0ffe 0x18d4065853d0361) (w 0x15c03080bb027e 0x32e0ad815d008e 0x11402880230751 0x4401681430d96)) (q (w 0x57e02380ed00ae 0x8c34384fd0f0d 0x56c065805101fe 0xda47708a0882c3) (w 0x20ba0aac04b02aa 0x6bc0f683190a2a 0x55400d814301d2 0x3c744b288a91106)))) (q (q (q (w 0x58405386870e1e 0x3b407a80570012 0x574065815f008e 0x9f20aac72f02b6) (w 0x74412f81af022a 0x2c437280ff0726 0x55402f80830e62 0x57402380cb01da)) (q (w 0x56c02b80090ffe 0x32e0808bca8013 0x3fe51686d30011 0x39408484e900dd) (w 0xc32037c01501d6 0xe4c05281d3035e 0x33ec05380450196 0x1bc00d802301a2))) (q (q (w 0x15c00a82a501da 0x5e00b87e480df 0x362052c05d0011 0x1bc3ff80a50d9a) (w 0x2600480ff0da6 0x28201ac035045d 0x4d402881c5015e 0x68409f406f80fe)) (q (w 0x2bc01a407f823e 0x1140438019040e 0x1165e0809c806b 0x25a043c1a10295) (w 0x336c0434097848e 0x379c6f98c7f0086 0x5403781171be2 0x3cbc0948a750012))))) (q (q (q (q (w 0x1fe03f8de68087 0x14046da843507a1 0x19435286290052 0x1bec2d1817102de) (w 0x191401881530806 0x1fc04a806f006a 0x4a479780430ffe 0xa653a8a2d0012)) (q (w 0x60c08b807b0299 0x11dc1f0403182fe 0xd608b817d01d6 0x129c0a58bf1013d) (w 0xd40c0853b00f6 0x1eec3958afd0062 0x11fc2ab85990f8e 0x379c6e98df318fe))) (q (q (w 0xa479780631bb6 0x25a018c00914ea 0x31242fa808d024e 0x2bf45ca812f1c76) (w 0x1f1c3dd872b16ae 0x10442ab85991d5e 0x37cc63f847f0c16 0xc46ed8dd319be)) (q (w 0x2453a80291be2 0x802014cd9b1baa 0x3041788ac11cea 0xdfc31e80df0622) (w 0x3f0c02281010dbe 0x48c058814708b6 0x1c2c02a805f01ca 0xa402b8009002a)))) (q (q (q (w 0x51c09c8d2a8063 0x92400b813f01c2 0x2a422d85a309fa 0x1c2c02a805f025a) (w 0xa400480310ffe 0x1b2c36980628063 0x132c524839c806b 0x4fc03380cd050e)) (q (w 0xb41988341061e 0x15c4b286cb1412 0x18e05180d28087 0x18c417829d09a9) (w 0x25942ab80431e72 0x1a1c78e89cf1412 0x13a401a804700ae 0x18d2021c0f50d96))) (q (q (w 0x11c03081d90a26 0xc4369804280c7 0x10e39780090052 0x19603080bb027d) (w 0x133c57e864b0a6d 0x155c64886050f76 0x3c744e78a090822 0x3d436586870e1e)) (q (w 0x13a401a80430012 0xc436980290062 0x1ec26440438e5e 0x25740c0839d00cf) (w 0x296439587b71142 0x2e3464887c70f7a 0x30c013811706d2 0x1b2c07580b1028e)))))) (q (q (q (q (q (w 0x17c02a8057002a 0xb82037c6d301ea 0x45c1b48b8d15e2 0x19407280b1028e) (w 0x4b40368249094e 0x2403787ff0cae 0x3d402a845b00be 0xa401880430da6)) (q (w 0xe740338b4680df 0xda43db876f0e46 0x51c0618027022e 0x5436580eb0162) (w 0x19e36980f500be 0x53c072810d19c5 0x13f4253806103a2 0x1b479880c30492))) (q (q (w 0x278404a8657025a 0x27244af80670ffe 0x15c004806f1146 0x15422d805f008e) (w 0xc402186d301ea 0xec51840098052 0x50a018c0090053 0x53407580ab08ea)) (q (w 0x2401d8de68087 0x18e031814880c3 0x18c09e80db0285 0x26e409640638206) (w 0x18c01d80430ffe 0x10e004803100c2 0x8e2033c03b1371 0x19c058868b04be)))) (q (q (q (w 0x10407480650662 0x11c01d8043005e 0x24018806100c6 0x5412482388013) (w 0xee02480088063 0x15427480350275 0x2f22021c03b08b6 0x3ac072814309d2)) (q (w 0xec0048205029a 0xe9c14b4047802a 0xa1c01a8ec50356 0x73c461821b016a) (w 0xeb40e381d103a6 0x8c00d80d10f06 0xec004820500ae 0x11c08b8043002a))) (q (q (w 0x97c064811a8037 0x2c436a8a310062 0x2400d804509d2 0x11c02180150076) (w 0x6e36a8008802b 0x362011c6cf0011 0x1ffc01d80230e16 0x1b54014801b002a)) (q (w 0x3f46f640098012 0x13a00acee71636 0x1ba47a982470e7e 0x230200dc28d0502) (w 0x4012011c1bb0372 0x150c27f402980ae 0x24c2258541085a 0x5040a281a9001e))))) (q (q (q (q (w 0x1b2c0ac824d077e 0x3cbc00480d709d2 0x1f6a018c9b90e16 0xd61468b55007a) (w 0xc33185610d65 0x270c5da8035090a 0x1f1c3f8880d1262 0x28244ef860b034a)) (q (w 0x3c7434388dd13d6 0x1c3c14682fd011e 0x3cbc02b8693200a 0x1c2c01080310012) (w 0x398c38586d51bba 0x932001c70b0da6 0x1b4c27480d702b2 0xc01680090d96))) (q (q (w 0x1fcc4f840219e5e 0x270a018c5b70b72 0x12c1c784790fd6 0xf141b484cb0066) (w 0x182c36a89df0aae 0xa450186cb1412 0x444e780211e3a 0x1a1c00480d70f0e)) (q (w 0x1b4c0018f2f005a 0x15c121895e8007 0xe001870a8043 0x353a014c5690f1d) (w 0x1c3cd87c71a9a 0x277c23f80d7030e 0x1c3c4dc8ddd12ca 0x3cbc00180090d0e)))) (q (q (q (w 0x277c30d80ee800f 0x1c3c4dc8ddd12ca 0x9401b8b8d0d0e 0x243658f2f000e) (w 0x35c5ba40078006 0x26e40168009187e 0xce00180071e5e 0xbc0208b750701)) (q (w 0x1c797802d0066 0xb3402e870b0006 0xc6403b400380b2 0x60408b810a800f) (w 0x154004808f0006 0x28fc77e802d8006 0x1c0048a950eda 0xc36680011562))) (q (q (w 0x1b2c51886cb14ea 0x213c18e891e8067 0x28fc7ad8dd2806b 0x4a01dca950eda) (w 0x37cc6ea8f2b057a 0x2b9c3b6828d1ba6 0xc46f88a950eea 0x1dcc5368b890046)) (q (w 0xcc6e88a950eda 0x4e00180010012 0x37544958e970545 0x4146808f1eb2) (w 0xc601a80090006 0xc441e831d1125 0x379c6cd80131ba2 0xec36c8dda8027))))))) (q (q (q (q (q (q (w 0xbb424f40318012 0x37c40098dd10062 0xc436a8bba8063 0x2572009c0131ba2) (w 0x256c00083b10cea 0x1eec557868d0da6 0x257c4b2802d147e 0xc0618055112e)) (q (w 0x1da018c0330026 0x78c03940358006 0x2c410b82750077 0xd418c839b06d2) (w 0x1c9c51f874d0eda 0xc02a808f005a 0x1b4c458403d8012 0x143408c8683115a))) (q (q (w 0x10e004800300aa 0x3e8c08c83230fa9 0x227c77e86d30002 0xc02a80090086) (w 0xf400388a3107a 0xcc00980030062 0x3e7a018c6e1000f 0xc6454a8b9908be)) (q (w 0xb451f876d006a 0xcc01883a30012 0x1e00980070db2 0x4e00187ff0105) (w 0x9cc18c81e30171 0xc004828d152a 0xc36680008063 0x1ffc32a80348067)))) (q (q (q (w 0x1d343b68030807b 0xb40478727147e 0xc600180550012 0x17742828c5112b9) (w 0x140408b8025094e 0x45408e8bf101ba 0x1c09980730216 0x10e4af80031ba2)) (q (w 0x4dc0418f0100ed 0x9408540458006 0x10c6e340478006 0x6640f184528087) (w 0x175c4ac800900e6 0xc36c896912ca 0x374402186d512da 0x942fe4043800e))) (q (q (w 0x14403d8db28093 0x12e0048187009a 0x7bc0db807902f1 0x9340498099001e) (w 0x11dc0058bc901e2 0xb4c0c382f30096 0x10c000828d0d96 0x92402480910012)) (q (w 0x21b2005c003000e 0x324447f87c701ce 0x2e346ea8f2b1be6 0x10c004800b006e) (w 0x1c02486cb0002 0x28b46f38dd30006 0x62c1ff83ce8017 0x29b45ab8b8915ce))))) (q (q (q (q (w 0x1dcc3ba8fd91c52 0x11fc54a8fa30eda 0x2f40bb809a8097 0x75410a8c2900d2) (w 0x13601283c909b6 0x374c025831d1e55 0x1b2c00e804d1baa 0x10c003800105a6)) (q (w 0x12e001800b0012 0x2e244968be91269 0x31dc08c87c1063a 0x3e2423f828d0a1a) (w 0x1b2c7c28b4f0732 0x24021804b1dce 0x132a005ca2d0016 0x1b4c005404b8e96))) (q (q (w 0x2e51686d5145a 0x1360058047000d 0x55c53682170dd1 0x2a540f181f30eda) (w 0x9ac0008b7500e6 0x17c015800914f2 0x1b22027c003026e 0xbd417485f91c3a)) (q (w 0x7cc1a281570202 0x1d4039831101ae 0x114027812d14a2 0x10c0038009026e) (w 0x134001800b00be 0x1ffc106860e808b 0x2c02f80730622 0x1ffc096404f8006)))) (q (q (q (w 0x116022804e80a3 0x21f44e487e30f6d 0x2e343b78fa3009f 0x45c01b8319073e) (w 0x40858311051a 0x30c02a805f0012 0x324402740598006 0x1dbc3ba8ae70bee)) (q (w 0xdc18c8b8d1f3e 0x240858311022e 0xc061805500be 0x2c026804500b2) (w 0x2722022c0070086 0x14143b78c870dfa 0x9c2808c3906fa 0x45c01b811d171a))) (q (q (w 0x2453c810b01aa 0x11c00180c300be 0x1952013c6d31462 0x1ffc08e80a90562) (w 0x1cc18880410382 0x17c004813101c6 0x9c00340378006 0x2c02286cd0086)) (q (w 0x3ef2022c6cf004f 0x1f6c28080850a46 0x6640f18319023a 0x9ac03983111d12) (w 0x17c00484ed0002 0x209a023c00300aa 0x9cc042882f0d1a 0x6643b6845714da)))))) (q (q (q (q (q (w 0xc440f183191f3e 0xac0238073031e 0xc004805500be 0x1bc40f18e6c8057) (w 0xda40c784570726 0x43c0cc821704b2 0x24001805f027a 0x114015803700a2)) (q (w 0x2c02180070006 0x1b640134007804e 0x1545164007800e 0x1c365800308b6) (w 0x116c02a8dd08017 0x3002013c003000e 0x1f41268de70792 0x2c22d8055084a))) (q (q (w 0xae00380110006 0x1064238852f0efd 0x642a083e70072 0xc1e482b709fe) (w 0xac3ff8de70022 0xc003845b00aa 0x31c417402b8da6 0xc7438a8f5d00f6)) (q (w 0x15479580090d1e 0x31a01bc00308b6 0x3d745b8881b00f6 0xc22d80550012) (w 0x1f1c22183368073 0x2b6c0ff8a3f1986 0x3082021c28d0306 0x154004807b018e)))) (q (q (q (w 0xaa2022c00308b6 0xe419280450086 0x31fc01b88b9124e 0x116c02a8df31e56) (w 0xde004828d0006 0x1fcc3a1800504e1 0x172c09582e714da 0xe7c3ed82970eda)) (q (w 0x3b341544005851a 0x1f1c3f88005020a 0x249c495804503fe 0x3cac07c80fb1172) (w 0x15401b87a71be6 0x17a4015800b08b6 0xc000828d000e 0x1546f88009004e))) (q (q (w 0x16001800708b6 0x178c18481c900a5 0x1d5c3e983f50406 0x11445f487f3024e) (w 0x28fc3ad8b8902fe 0x330446e876d0ee6 0xc07d868f063a 0xde3058009051a)) (q (w 0x30f41bc85350789 0x8642e285db039a 0x5fc22880b30fe6 0x28fc5368b951712) (w 0xe6305876d0ee6 0x2fc04585d9016d 0x24940e685570086 0x127c192832106f6))))) (q (q (q (q (w 0xc01c839f073a 0x22e43058009051a 0x158458f4039924e 0x2040be8379091a) (w 0x2e6c37f879d0e2e 0x172c2ed815105b6 0x1fcc10f85d90b8a 0x2c845c480b317d2)) (q (w 0x1dcc5368afd172a 0xa341cf876d0ede 0x10e07b80f90c16 0x1f9c2f985c50fe5) (w 0x2cc3a48a6d0fb2 0x10c19283210dfe 0x24ac01c80f901ee 0x182c01b88b9124e))) (q (q (w 0x337c6f98f2b18fe 0xc003845b00aa 0x40028df10012 0x116c02a80271bce) (w 0x1a4c0058003000e 0x15451686d30056 0x16001800708b6 0x1ca403e80ad038d)) (q (w 0x9400884250556 0x8f401f400b8006 0x182428284790b62 0x1ae457c85990cbe) (w 0x12c5908ae70ee2 0x3304083876f0eea 0xecc2ab831d051a 0x3cac3478dd51bb6)))) (q (q (q (w 0x2c63f8de71be6 0x1b4c36a801d1f4e 0x116c02a80090d96 0x2e0018005000e) (w 0x13542ab804b0789 0x337c3658df31baa 0xa340158c7f0016 0x1b4c22d80551bb6)) (q (w 0x9c0018007000a 0x4634786d50012 0x155c0c58da30789 0x1b2c6f98dd509f2) (w 0xac63f800b19be 0x116c02a8ddb051a 0xc00380050da6 0x127c0088009004e))) (q (q (w 0x1c22d80550022 0x116c02a8a2d0006 0x1b5c002c003000e 0x160028057145a) (w 0x11e42d88cff0499 0xc3358004800f 0x28b4008cde70017 0x17c5918004804b)) (q (w 0xcbc00640278006 0x4dc00b807718e2 0x1400180270dbe 0x3c0448a30801b) (w 0x31c406c832f1dae 0x1b34369863d00ee 0x940678125001a 0x374a006c0050006))))))))) (q (q (q (q (q (w 0x40048fa70b0a 0x3a5c25b40178006 0x246448f84ad1256 0xc0008dd5002e) (w 0x2dc200bcdf10012 0x34ba012cad70602 0x3edc0358479022e 0x1c400c842900b6)) (q (w 0x20641f68111050a 0x9403d80811f4a 0xa346f38003000a 0x3e9200cc0091bb6) (w 0x41c20d807b04ae 0xc1c1f5851f0fb6 0x1400480190606 0x666ed8de70006))) (q (q (w 0x142c7d2848b003d 0x147c1f384c11e1e 0x22e4493850109fe 0x5c2ab8dd10032) (w 0x376c6ea8c7f0a56 0x140048de71be6 0x37c43658003001a 0xc45574017945a)) (q (w 0xc19680768033 0x212403b401f800a 0x22c42b3828d0bae 0x6444b88a31152) (w 0x116c09b86cb003e 0x24001801700aa 0x6401386de8033 0x28b43698017802e)))) (q (q (q (w 0x51c7e180208033 0x3c310826901ca 0xcbc0628ed70242 0x1db401a83190672) (w 0x34002802d147e 0x5c00186cd0da6 0x5c3698efd0032 0x3e51686d5001b)) (q (w 0x9ca00bc1ab0009 0xb4393874d0076 0x115c00180551b96 0x29e43bb40198012) (w 0x120c36a88b10bae 0x225c45488ad102a 0x140d584570032 0x15400686d900be))) (q (q (w 0x360048003001e 0xa4441819d0009 0x375427c8df30d1e 0xc000828d19be) (w 0x543658dd10012 0x3e00680110d96 0x3a00ac5cd0049 0x22c78b400f8da6)) (q (w 0x176c05b81cd14da 0x2fc1bc837b0bb2 0x24d42ab860b078a 0xc49786cb051a) (w 0x248c49388b90d26 0x24b4369892b0012 0x440078919124a 0x3e5168df1001a))))) (q (q (q (q (w 0x2ac401880331461 0x46006800f0026 0x4e001805f0a21 0xf200cc027001d) (w 0x4400c800300be 0x3bf2008c00f001a 0x3e0078011004e 0x5424f4011802e)) (q (w 0x37447d280810516 0x37c4004800f0022 0x401c0188aa48023 0x56008800f0daa) (w 0x13fc01881170325 0x149400980010216 0xb43918b5b002a 0x116c006800f000a))) (q (q (w 0x1b64001801100aa 0x3c36a8efd001e 0x340c88004801b 0x740f3801a801f) (w 0xe7401184cb05be 0x16dc52c8b171f3e 0x242cc8e2b0f8e 0x3754002800d0312)) (q (w 0x140c48049171a 0x115c00185e9001a 0x37440048a75001e 0x3c4188de70023) (w 0x40798ee68027 0x115c00188310026 0x1a000c009001e 0x1429580110766)))) (q (q (w 0x40018a75001a 0x65168ddb1bce 0x29d46f3800b09f1 0x2400784570002) (w 0x140ca8d9b145a 0x14045184001801a 0x10459c811d0226 0x42c1888b23005e)) (q (w 0xc006800100be 0x28b436b8001800a 0xef4000c00100ae 0x161dd80008007) (w 0xc0028687076d 0x89890002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h75 h80 h95 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z973 18),(R Z4153 u115 115),(R u18 Z973 18),(R u18 Z973 18)⟩,(R u98 Z1829 98),(R Z2749 u119 119)⟩,⟨⟨Z308,Z3954,Z308,Z308⟩,(R (R Z1179 u95 95) u119 119),Z2020,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z565,Z4023,Z565,Z565⟩,(R u59 Z1350 59),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3382⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4088,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,Z1527,Z2374,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3904,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1043,Z1887,Z2783⟩,⟨⟨Z335,Z3971,Z335,Z335⟩,Z1212,Z2061,Z3091⟩,⟨⟨Z625,Z4039,Z625,Z625⟩,Z1406,Z2254,Z3460⟩,⟨⟨(R u80 Z816 80),Z4104,(R u80 Z816 80),(R u80 Z816 80)⟩,(R (R Z1632 u16 16) u64 64),(R u80 Z2474 80),Z3703⟩⟩,⟨⟨⟨Z184,Z3921,Z184,Z184⟩,Z1074,(R u34 Z1918 34),(R Z2908 u119 119)⟩,⟨⟨(R u80 Z399 80),Z3987,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1267,Z2106,(R u128 Z3217 128)⟩,⟨⟨Z654,Z4055,Z654,Z654⟩,Z1440,Z2311,Z3521⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4120,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1730 98),(R u98 (R u82 Z2586 82) 98),Z3761⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3938,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),(R (R Z1982 u47 47) u55 55),Z2966⟩,⟨⟨(R u65 Z452 65),Z4007,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1302 18),(R u98 Z2154 98),Z3317⟩,⟨⟨Z681,Z4071,Z681,Z681⟩,(R (R Z1495 u95 95) u125 125),Z2341,Z3591⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4136,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,Z1770,Z2666,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z985 18),(R Z4157 u115 115),(R u18 Z985 18),(R u18 Z985 18)⟩,(R u98 Z1840 98),Z2753⟩,⟨⟨Z315,Z3958,Z315,Z315⟩,Z1189,Z2030,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R Z587 u16 16),Z4027,(R Z587 u16 16),(R Z587 u16 16)⟩,(R Z1362 u31 31),Z2228,Z3412⟩,⟨⟨(R u80 Z804 80),(R Z4092 u115 115),(R u80 Z804 80),(R u80 Z804 80)⟩,Z1534,Z2378,Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,Z1894,Z2801⟩,⟨⟨Z342,(R Z3975 u115 115),Z342,Z342⟩,Z1222,Z2065,Z3113⟩,⟨⟨Z632,Z4043,Z632,Z632⟩,Z1413,Z2258,Z3465⟩,⟨⟨(R u80 Z820 80),(R Z4108 u115 115),(R u80 Z820 80),(R u80 Z820 80)⟩,(R u128 (R u80 Z1651 80) 128),Z2488,Z3725⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3925,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1082 18),(R u98 Z1936 98),Z2922⟩,⟨⟨(R u1 Z411 1),Z3994,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1274,Z2115,(R Z3228 u125 125)⟩,⟨⟨Z659,(R Z4059 u115 115),Z659,Z659⟩,Z1453,(R (R Z2325 u111 111) u125 125),Z3538⟩,⟨⟨(R u18 Z891 18),Z4124,(R u18 Z891 18),(R u18 Z891 18)⟩,(R u98 Z1736 98),(R u59 Z2602 59),Z3773⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3942,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1126,Z1988,Z2978⟩,⟨⟨Z475,Z4011,Z475,Z475⟩,(R u82 Z1316 82),(R u98 Z2161 98),Z3323⟩,⟨⟨(R u80 Z698 80),Z4075,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1500,Z2345,Z3602⟩,⟨⟨Z936,Z4140,Z936,Z936⟩,(R Z1795 u115 115),Z2700,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3895,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1000 82),Z4161,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1866,Z2761⟩,⟨⟨Z323,Z3963,Z323,Z323⟩,Z1196,Z2040,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z607,Z4031,Z607,Z607⟩,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2233,Z3432⟩,⟨⟨(R u80 Z808 80),Z4096,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1548,Z2435,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3913,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1058,Z1903,Z2875⟩,⟨⟨Z346,Z3979,Z346,Z346⟩,Z1234,Z2088,Z3197⟩,⟨⟨Z645,Z4047,Z645,Z645⟩,Z1424,Z2275,Z3491⟩,⟨⟨(R u80 Z826 80),Z4112,(R u80 Z826 80),(R u80 Z826 80)⟩,(R u34 (R u1 Z1666 1) 34),(R Z2538 u115 115),Z3735⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3929,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),(R u98 Z1943 98),Z2947⟩,⟨⟨(R u1 Z420 1),Z3998,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1285,(R u34 Z2128 34),(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z665,Z4063,Z665,Z665⟩,(R (R Z1471 u31 31) u61 61),Z2329,Z3543⟩,⟨⟨(R u82 Z902 82),Z4128,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u98 (R Z1745 u66 66) 98),(R u59 Z2614 59),Z3794⟩⟩,⟨⟨⟨Z275,Z3946,Z275,Z275⟩,(R (R Z1153 u31 31) u55 55),(R Z2006 u111 111),Z2994⟩,⟨⟨(R Z509 u66 66),Z4015,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1325 82),(R u59 Z2178 59),Z3333⟩,⟨⟨Z707,Z4079,Z707,Z707⟩,Z1504,Z2361,Z3616⟩,⟨⟨Z949,Z4145,Z949,Z949⟩,(R u34 Z1803 34),(R (R Z2721 u55 55) u61 61),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,Z4165,Z1027,Z1027⟩,Z1880,Z2776⟩,⟨⟨Z331,Z3967,Z331,Z331⟩,Z1200,Z2044,(R u59 Z3075 59)⟩,⟨⟨Z619,Z4035,Z619,Z619⟩,Z1394,Z2247,Z3451⟩,⟨⟨(R u80 Z812 80),Z4100,(R u80 Z812 80),(R u80 Z812 80)⟩,(R (R Z1628 u31 31) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3686⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3917,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1065,(R u34 Z1910 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z356,Z3983,Z356,Z356⟩,Z1260,Z2096,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z650,Z4051,Z650,Z650⟩,Z1428,(R Z2298 u47 47),Z3498⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4116,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2560 18) 34),Z3756⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3933,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1107 82),Z1955,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4003,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),(R u98 Z2145 98),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨Z669,Z4067,Z669,Z669⟩,Z1479,Z2333,Z3561⟩,⟨⟨(R u82 Z909 82),Z4132,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1763,Z2653,Z3803⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3950,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1161,Z2011,Z3015⟩,⟨⟨Z517,Z4019,Z517,Z517⟩,(R u82 Z1332 82),(R Z2192 u47 47),Z3341⟩,⟨⟨Z722,Z4083,Z722,Z722⟩,Z1513,Z2365,Z3620⟩,⟨⟨(R Z967 u115 115),Z4149,(R Z967 u115 115),(R Z967 u115 115)⟩,(R u34 Z1814 34),Z2733,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z974 18),(R Z4154 u115 115),(R u18 Z974 18),(R u18 Z974 18)⟩,(R u98 Z1836 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z309,(R Z3955 u115 115),Z309,Z309⟩,(R (R Z1180 u95 95) u119 119),Z2021,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z574,Z4024,Z574,Z574⟩,(R u59 Z1351 59),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3385⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4089,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,Z1528,Z2375,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3905,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1044,Z1888,Z2787⟩,⟨⟨Z336,Z3972,Z336,Z336⟩,Z1214,Z2062,(R Z3097 u64 64)⟩,⟨⟨Z628,Z4040,Z628,Z628⟩,Z1407,Z2255,Z3462⟩,⟨⟨(R u80 Z817 80),Z4105,(R u80 Z817 80),(R u80 Z817 80)⟩,(R u80 Z1644 80),(R u128 (R u80 Z2477 80) 128),Z3706⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3922,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,(R u34 Z1922 34),Z2912⟩,⟨⟨Z402,Z3988,Z402,Z402⟩,Z1268,Z2109,(R u128 Z3218 128)⟩,⟨⟨Z656,Z4056,Z656,Z656⟩,Z1441,Z2320,Z3524⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4121,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1731 98),(R u98 (R u82 Z2587 82) 98),Z3762⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3939,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1119 82),(R (R Z1983 u47 47) u55 55),Z2971⟩,⟨⟨(R Z455 u75 75),Z4008,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u18 Z1303 18),(R u98 Z2157 98),Z3318⟩,⟨⟨Z690,Z4072,Z690,Z690⟩,(R (R Z1496 u95 95) u125 125),Z2342,Z3594⟩,⟨⟨Z917,Z4137,Z917,Z917⟩,Z1777,Z2671,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z997 82),Z4158,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1852,Z2755⟩,⟨⟨Z317,Z3959,Z317,Z317⟩,Z1190,Z2031,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R Z588 u16 16),(R Z4028 u115 115),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1369,Z2229,Z3417⟩,⟨⟨(R u80 Z805 80),Z4093,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1535,Z2379,Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3909,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1052,Z1898,Z2802⟩,⟨⟨Z343,Z3976,Z343,Z343⟩,Z1224,Z2071,(R u128 Z3116 128)⟩,⟨⟨Z633,(R Z4044 u115 115),Z633,Z633⟩,Z1418,Z2259,Z3467⟩,⟨⟨(R u80 Z821 80),Z4109,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u128 (R u80 Z1652 80) 128),Z2499,Z3726⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3926,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1083 18),(R u98 Z1937 98),(R u59 Z2926 59)⟩,⟨⟨(R u1 Z414 1),Z3995,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1277,Z2117,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,Z1455,(R (R Z2326 u111 111) u125 125),Z3539⟩,⟨⟨(R u18 Z894 18),Z4125,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u98 Z1737 98),(R u59 Z2603 59),Z3774⟩⟩,⟨⟨⟨Z244,Z3943,Z244,Z244⟩,Z1129,Z1991,Z2989⟩,⟨⟨(R Z483 u2 2),Z4012,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1319 82),(R u98 Z2163 98),Z3325⟩,⟨⟨(R u80 Z700 80),Z4076,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1501,Z2356,Z3613⟩,⟨⟨Z938,(R Z4141 u115 115),Z938,Z938⟩,(R Z1796 u115 115),Z2707,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3896,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1007 82),Z4162,(R u82 Z1007 82),(R u82 Z1007 82)⟩,Z1874,Z2762⟩,⟨⟨Z328,Z3964,Z328,Z328⟩,Z1197,Z2041,Z3071⟩,⟨⟨(R u80 Z610 80),Z4032,(R u80 Z610 80),(R u80 Z610 80)⟩,(R (R Z1391 u75 75) u123 123),Z2236,Z3434⟩,⟨⟨(R u80 Z809 80),Z4097,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1552,Z2446,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3914,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1059,Z1904,Z2878⟩,⟨⟨Z347,Z3980,Z347,Z347⟩,Z1235,Z2091,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z646,Z4048,Z646,Z646⟩,Z1425,Z2276,Z3493⟩,⟨⟨(R u80 Z827 80),Z4113,(R u80 Z827 80),(R u80 Z827 80)⟩,(R u34 (R u1 Z1668 1) 34),Z2541,Z3738⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3930,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1094 18),(R u98 Z1948 98),Z2948⟩,⟨⟨(R u1 Z421 1),Z3999,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1286,(R u34 Z2131 34),(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z666,Z4064,Z666,Z666⟩,(R Z1472 u61 61),Z2330,Z3553⟩,⟨⟨(R u82 Z903 82),Z4129,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1746,(R Z2617 u55 55),Z3799⟩⟩,⟨⟨⟨Z277,Z3947,Z277,Z277⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),Z2995⟩,⟨⟨(R Z510 u66 66),Z4016,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),(R u59 Z2180 59),Z3335⟩,⟨⟨(R u80 Z709 80),Z4080,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1507,Z2362,Z3617⟩,⟨⟨Z951,Z4146,Z951,Z951⟩,(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3842⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3901,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1032,Z4166,Z1032,Z1032⟩,Z1881,Z2778⟩,⟨⟨Z332,Z3968,Z332,Z332⟩,Z1201,Z2046,(R u59 Z3079 59)⟩,⟨⟨Z621,Z4036,Z621,Z621⟩,Z1399,Z2250,Z3452⟩,⟨⟨(R u80 Z813 80),Z4101,(R u80 Z813 80),(R u80 Z813 80)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3688⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3918,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1069,(R u34 Z1911 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R Z377 u16 16),Z3984,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1262,Z2100,(R u128 Z3214 128)⟩,⟨⟨Z651,Z4052,Z651,Z651⟩,Z1429,(R (R Z2299 u47 47) u61 61),Z3500⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4117,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2561 18) 34),Z3758⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3934 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1108 82),Z1958,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z440 65),Z4004,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1296 18),(R u98 Z2148 98),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z670,Z4068,Z670,Z670⟩,Z1481,Z2335,Z3572⟩,⟨⟨(R u82 Z910 82),Z4133,(R u82 Z910 82),(R u82 Z910 82)⟩,Z1764,Z2654,Z3806⟩⟩,⟨⟨⟨Z300,Z3951,Z300,Z300⟩,Z1167,Z2013,Z3016⟩,⟨⟨Z518,Z4020,Z518,Z518⟩,Z1337,Z2198,Z3352⟩,⟨⟨Z724,Z4084,Z724,Z724⟩,Z1515,Z2368,Z3632⟩,⟨⟨Z970,Z4150,Z970,Z970⟩,(R u98 Z1826 98),Z2745,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z981 18),(R Z4155 u115 115),(R u18 Z981 18),(R u18 Z981 18)⟩,(R u98 Z1837 98),(R Z2751 u125 125)⟩,⟨⟨Z310,Z3956,Z310,Z310⟩,(R (R Z1181 u95 95) u119 119),Z2025,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z575,Z4025,Z575,Z575⟩,(R u59 Z1357 59),Z2223,Z3397⟩,⟨⟨(R u80 Z752 80),Z4090,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1532,Z2376,Z3641⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3906,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1046,Z1892,Z2789⟩,⟨⟨Z340,Z3973,Z340,Z340⟩,Z1215,Z2063,(R u128 Z3109 128)⟩,⟨⟨Z630,Z4041,Z630,Z630⟩,Z1411,Z2256,Z3463⟩,⟨⟨(R u80 Z818 80),Z4106,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u128 Z1645 128),(R u128 (R u80 Z2480 80) 128),Z3716⟩⟩,⟨⟨⟨Z194,Z3923,Z194,Z194⟩,(R u18 Z1077 18),(R u34 Z1924 34),(R u59 Z2915 59)⟩,⟨⟨Z406,Z3991,Z406,Z406⟩,Z1271,Z2112,(R u128 Z3219 128)⟩,⟨⟨Z657,Z4057,Z657,Z657⟩,Z1446,(R (R Z2323 u111 111) u125 125),Z3525⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4122,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1732 98),(R u59 Z2596 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3940,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),(R (R Z1984 u47 47) u55 55),Z2972⟩,⟨⟨Z460,Z4009,Z460,Z460⟩,(R u18 Z1306 18),(R u98 Z2158 98),Z3319⟩,⟨⟨(R Z694 u16 16),(R Z4073 u115 115),(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1497 u95 95) u125 125),Z2343,Z3595⟩,⟨⟨Z924,Z4138,Z924,Z924⟩,Z1781,(R Z2696 u115 115),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z998 82),Z4159,(R u82 Z998 82),(R u82 Z998 82)⟩,Z1854,Z2756⟩,⟨⟨Z318,Z3960,Z318,Z318⟩,Z1191,Z2033,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨(R Z591 u16 16),Z4029,(R Z591 u16 16),(R Z591 u16 16)⟩,(R (R Z1388 u75 75) u95 95),Z2230,Z3422⟩,⟨⟨(R u80 Z806 80),Z4094,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1536,Z2380,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3910,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,Z1900,Z2805⟩,⟨⟨Z344,Z3977,Z344,Z344⟩,Z1225,Z2076,(R Z3121 u123 123)⟩,⟨⟨Z634,Z4045,Z634,Z634⟩,Z1421,Z2265,Z3488⟩,⟨⟨(R u80 Z822 80),Z4110,(R u80 Z822 80),(R u80 Z822 80)⟩,Z1659,Z2513,Z3729⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3927,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),(R u98 Z1938 98),(R u59 Z2928 59)⟩,⟨⟨(R u1 Z415 1),Z3996,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1280,(R u34 Z2119 34),(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z663,Z4061,Z663,Z663⟩,(R (R Z1469 u31 31) u61 61),(R Z2327 u125 125),Z3540⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4126,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u98 Z1739 98),(R u59 Z2608 59),Z3784⟩⟩,⟨⟨⟨Z249,Z3944,Z249,Z249⟩,Z1132,Z1997,Z2990⟩,⟨⟨Z486,Z4013,Z486,Z486⟩,(R u82 Z1322 82),Z2170,Z3327⟩,⟨⟨(R u80 Z701 80),Z4077,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1502,Z2357,Z3614⟩,⟨⟨Z941,(R Z4142 u115 115),Z941,Z941⟩,Z1799,Z2710,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3897,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1008 82),Z4163,(R u82 Z1008 82),(R u82 Z1008 82)⟩,Z1875,Z2767⟩,⟨⟨Z329,Z3965,Z329,Z329⟩,Z1198,Z2042,(R u59 Z3073 59)⟩,⟨⟨(R Z615 u75 75),Z4033,(R Z615 u75 75),(R Z615 u75 75)⟩,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2241,Z3439⟩,⟨⟨(R u80 Z810 80),Z4098,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1606,(R (R Z2456 u47 47) u64 64),Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3915,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1063,Z1905,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z348,Z3981,Z348,Z348⟩,Z1248,Z2093,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z647,Z4049,Z647,Z647⟩,Z1426,Z2285,Z3495⟩,⟨⟨(R u80 Z828 80),Z4114,(R u80 Z828 80),(R u80 Z828 80)⟩,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2551 18) 34),Z3739⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3931,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1095 18),(R u98 Z1949 98),Z2958⟩,⟨⟨(R u1 Z423 1),Z4000,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1288,(R u34 Z2132 34),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z667,Z4065,Z667,Z667⟩,(R (R Z1473 u31 31) u61 61),Z2331,Z3559⟩,⟨⟨(R u82 Z906 82),Z4130,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1751,Z2647,Z3800⟩⟩,⟨⟨⟨Z282,Z3948,Z282,Z282⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),Z2997⟩,⟨⟨(R Z511 u66 66),Z4017,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1329 82),(R u59 Z2186 59),Z3337⟩,⟨⟨(R u80 Z710 80),Z4081,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1509,Z2363,Z3618⟩,⟨⟨Z960,Z4147,Z960,Z960⟩,(R u34 Z1811 34),(R (R Z2724 u55 55) u61 61),Z3848⟩⟩⟩,⟨⟨⟨⟨Z88,Z3902,Z88,Z88⟩,⟨Z1038,Z4167,Z1038,Z1038⟩,Z1882,Z2781⟩,⟨⟨Z333,Z3969,Z333,Z333⟩,Z1202,Z2047,(R u59 Z3080 59)⟩,⟨⟨Z622,Z4037,Z622,Z622⟩,Z1400,Z2252,Z3456⟩,⟨⟨(R u80 Z814 80),Z4102,(R u80 Z814 80),(R u80 Z814 80)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2461 u16 16) u64 64),Z3696⟩⟩,⟨⟨⟨Z172,Z3919,Z172,Z172⟩,Z1070,(R u34 Z1916 34),(R u128 Z2900 128)⟩,⟨⟨(R Z378 u16 16),Z3985,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1264,Z2102,(R u128 Z3215 128)⟩,⟨⟨Z652,Z4053,Z652,Z652⟩,Z1430,(R (R Z2300 u47 47) u61 61),Z3505⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R Z4118 u115 115),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2577 82) 98),Z3759⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3936,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),Z1962,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),(R Z4005 u115 115),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),(R u98 Z2151 98),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z671,Z4069,Z671,Z671⟩,Z1490,Z2337,Z3582⟩,⟨⟨(R u82 Z912 82),Z4134,(R u82 Z912 82),(R u82 Z912 82)⟩,Z1765,Z2664,Z3808⟩⟩,⟨⟨⟨Z304,Z3952,Z304,Z304⟩,(R Z1176 u95 95),Z2016,Z3017⟩,⟨⟨Z519,Z4021,Z519,Z519⟩,Z1341,(R (R Z2217 u111 111) u123 123),Z3357⟩,⟨⟨Z735,Z4085,Z735,Z735⟩,Z1516,Z2370,Z3633⟩,⟨⟨(R u18 Z971 18),Z4151,(R u18 Z971 18),(R u18 Z971 18)⟩,(R u98 Z1827 98),(R (R Z2747 u119 119) u125 125),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3875,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u18 Z984 18),(R Z4156 u115 115),(R u18 Z984 18),(R u18 Z984 18)⟩,(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z314,Z3957,Z314,Z314⟩,Z1182,Z2028,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z581,Z4026,Z581,Z581⟩,(R u59 Z1361 59),Z2224,Z3399⟩,⟨⟨(R (R (R Z776 u75 75) u95 95) u111 111),(R Z4091 u115 115),(R (R (R Z776 u75 75) u95 95) u111 111),(R (R (R Z776 u75 75) u95 95) u111 111)⟩,Z1533,Z2377,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3907,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1048,Z1893,Z2795⟩,⟨⟨Z341,Z3974,Z341,Z341⟩,Z1218,Z2064,(R u128 Z3110 128)⟩,⟨⟨Z631,Z4042,Z631,Z631⟩,Z1412,Z2257,Z3464⟩,⟨⟨(R u80 Z819 80),Z4107,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z2481 80) 128),Z3719⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3924,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1081 18),(R u98 Z1932 98),(R u59 Z2916 59)⟩,⟨⟨(R u1 Z408 1),Z3992,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1273,Z2114,Z3222⟩,⟨⟨Z658,Z4058,Z658,Z658⟩,Z1447,(R Z2324 u111 111),Z3536⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4123,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 Z1735 98),Z2598,Z3764⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3941,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),Z1985,Z2977⟩,⟨⟨Z463,Z4010,Z463,Z463⟩,(R u18 Z1308 18),(R u98 Z2160 98),Z3321⟩,⟨⟨(R Z695 u16 16),Z4074,(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R Z1499 u95 95) u125 125),Z2344,Z3596⟩,⟨⟨Z935,Z4139,Z935,Z935⟩,Z1790,(R Z2697 u115 115),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z999 82),Z4160,(R u82 Z999 82),(R u82 Z999 82)⟩,Z1860,Z2757⟩,⟨⟨Z320,Z3962,Z320,Z320⟩,Z1192,Z2039,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨(R u80 Z604 80),Z4030,(R u80 Z604 80),(R u80 Z604 80)⟩,(R (R Z1389 u95 95) u123 123),Z2232,Z3427⟩,⟨⟨(R u80 Z807 80),Z4095,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1546,Z2381,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3912 u115 115),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,Z1901,Z2859⟩,⟨⟨Z345,Z3978,Z345,Z345⟩,Z1227,Z2077,Z3177⟩,⟨⟨Z643,Z4046,Z643,Z643⟩,Z1423,Z2269,Z3489⟩,⟨⟨(R u80 Z823 80),Z4111,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u34 (R u1 Z1663 1) 34),(R Z2537 u115 115),Z3733⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3928,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1088 18),(R u98 Z1942 98),Z2946⟩,⟨⟨(R u1 Z417 1),Z3997,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1282,(R u34 Z2125 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z664,Z4062,Z664,Z664⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3542⟩,⟨⟨(R u82 Z901 82),(R Z4127 u115 115),(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 Z1740 98),(R u59 Z2609 59),Z3793⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3945,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2005 u111 111) u119 119),Z2992⟩,⟨⟨Z498,Z4014,Z498,Z498⟩,(R u82 Z1323 82),(R u59 Z2173 59),Z3328⟩,⟨⟨Z705,Z4078,Z705,Z705⟩,Z1503,Z2359,Z3615⟩,⟨⟨Z948,Z4144,Z948,Z948⟩,(R u34 Z1801 34),Z2719,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z4164,Z1023,Z1023⟩,Z1877,Z2768⟩,⟨⟨Z330,Z3966,Z330,Z330⟩,Z1199,Z2043,(R u59 Z3074 59)⟩,⟨⟨Z618,Z4034,Z618,Z618⟩,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2242,Z3446⟩,⟨⟨(R u80 Z811 80),Z4099,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1617,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3684⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3916,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1064,(R u34 Z1906 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z353,Z3982,Z353,Z353⟩,Z1259,Z2094,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z648,Z4050,Z648,Z648⟩,Z1427,(R (R Z2297 u47 47) u61 61),Z3496⟩,⟨⟨(R u80 Z829 80),Z4115,(R u80 Z829 80),(R u80 Z829 80)⟩,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2557 18) 34),Z3741⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3932,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1103 82),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4002,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1290 18),(R u34 Z2137 34),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z668,Z4066,Z668,Z668⟩,Z1478,Z2332,Z3560⟩,⟨⟨(R u82 Z907 82),Z4131,(R u82 Z907 82),(R u82 Z907 82)⟩,Z1752,Z2652,Z3801⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3949,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1156,(R (R Z2010 u111 111) u119 119),Z2998⟩,⟨⟨Z513,Z4018,Z513,Z513⟩,(R u82 Z1331 82),(R u59 Z2190 59),Z3339⟩,⟨⟨(R u80 Z713 80),Z4082,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1510,Z2364,Z3619⟩,⟨⟨(R Z966 u115 115),Z4148,(R Z966 u115 115),(R Z966 u115 115)⟩,(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3903,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1039,Z1886,Z2782⟩,⟨⟨Z334,Z3970,Z334,Z334⟩,Z1211,Z2058,(R u59 Z3081 59)⟩,⟨⟨Z624,Z4038,Z624,Z624⟩,Z1401,Z2253,Z3458⟩,⟨⟨(R u80 Z815 80),Z4103,(R u80 Z815 80),(R u80 Z815 80)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u128 Z2473 128),Z3697⟩⟩,⟨⟨⟨Z176,Z3920,Z176,Z176⟩,Z1072,(R u34 Z1917 34),Z2901⟩,⟨⟨Z398,Z3986,Z398,Z398⟩,Z1265,Z2103,(R u128 Z3216 128)⟩,⟨⟨Z653,Z4054,Z653,Z653⟩,Z1436,(R (R Z2302 u47 47) u61 61),Z3517⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4119,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),Z3760⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3937,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),(R (R Z1979 u47 47) u55 55),Z2965⟩,⟨⟨(R u65 Z450 65),(R Z4006 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1299 18),(R u98 Z2152 98),(R u128 Z3316 128)⟩,⟨⟨Z680,Z4070,Z680,Z680⟩,(R Z1494 u95 95),Z2339,Z3589⟩,⟨⟨(R u82 Z914 82),(R Z4135 u115 115),(R u82 Z914 82),(R u82 Z914 82)⟩,Z1768,Z2665,Z3809⟩⟩,⟨⟨⟨Z307,Z3953,Z307,Z307⟩,(R (R Z1177 u95 95) u119 119),Z2019,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z536,Z4022,Z536,Z536⟩,(R u59 Z1345 59),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3380⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4086,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1525,Z2371,Z3635⟩,⟨⟨(R u18 Z972 18),Z4152,(R u18 Z972 18),(R u18 Z972 18)⟩,(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125),Z3866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
