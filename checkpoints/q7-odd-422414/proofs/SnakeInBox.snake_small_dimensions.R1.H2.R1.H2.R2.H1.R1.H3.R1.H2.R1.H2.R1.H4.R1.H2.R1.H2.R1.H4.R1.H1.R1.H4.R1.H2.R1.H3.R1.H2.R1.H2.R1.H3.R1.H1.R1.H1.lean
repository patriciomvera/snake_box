import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (lf 155659) (lf 8855234388183685070992) (lf 1585320401054597152) (lf 117658348077086)) (node (lf 7674638256168252833928) (lf 139100906021021) (lf 132506990543024) (lf 138552290541646)) (node (lf 10551681742394114621454) (lf 1053962173263995018) (lf 3350935) (lf 10551681742394114621454)) (node (lf 15637881001) (lf 7852499029) (lf 3391851) (lf 15637881001))) (node (node (lf 109962438189190) (lf 12416622771) (lf 62129454243913) (lf 16107044899)) (node (lf 1237015) (lf 1581121) (lf 136905641320629) (lf 16107044965)) (node (lf 35736342749201) (lf 1504245711217672206) (lf 3309861) (lf 35736342749201)) (node (lf 4094009387) (lf 118211594469526) (lf 3416479) (lf 4094009387))) (node (node (lf 95118293082253) (lf 66524279136281) (lf 130307900137643) (lf 16107044918)) (node (lf 1269787) (lf 1745097) (lf 843831) (lf 1269787)) (node (lf 123708011454621) (lf 62128917192721) (lf 3506491) (lf 123708011454621)) (node (lf 1360113478899384334) (lf 1810525) (lf 131951059927056) (lf 1360113478899384334))) (node (node (lf 113809185431691) (lf 12550758555) (lf 139104396091597) (lf 12885737536)) (node (lf 120409073868939) (lf 13490512009) (lf 1711436585663037500) (lf 120409073868939)) (node (lf 1417385) (lf 132505178546321) (lf 3342673) (lf 1417385)) (node (lf 62126769446957) (lf 123709890928797) (lf 86871887822876) (lf 62126769446957)))) (node (node (node (lf 1335431) (lf 92487031301390908245950482) (lf 15101198496) (lf 128653464518686)) (node (lf 5570224147) (lf 139101174472861) (lf 134706483716307) (lf 123159932829786)) (node (lf 1288046537603203086) (lf 7315628109) (lf 3383707) (lf 1288046537603203086)) (node (lf 58827831877675) (lf 16443482325) (lf 3408241) (lf 58827831877675))) (node (node (lf 2885902347) (lf 12416622741) (lf 136905372803241) (lf 11677777966)) (node (lf 47830836387863) (lf 1441187618644951072) (lf 139104933028021) (lf 16643981414)) (node (lf 53328528777241) (lf 114363102445710) (lf 3359023) (lf 53328528777241)) (node (lf 11879686315) (lf 53332287234073) (lf 9663873040) (lf 11879686315))) (node (node (lf 17043571204107) (lf 94300641405253634983526424) (lf 1062978719843958954) (lf 105565599039546)) (node (lf 50031738724379) (lf 118211393167559) (lf 8121131097) (lf 50031738724379)) (node (lf 352291) (lf 114912858316945) (lf 3408193) (lf 352291)) (node (lf 11879702671) (lf 68725987057749) (lf 10603446296) (lf 11879702671))) (node (node (lf 113811198713999) (lf 35738222026797) (lf 1135037413930401964) (lf 136352327729216)) (node (lf 1286173) (lf 58829979639883) (lf 139104664395965) (lf 1286173)) (node (lf 56628003282983) (lf 8855446076609772716176) (lf 3473755) (lf 56628003282983)) (node (lf 132503030849709) (lf 139103053717661) (lf 113260167282716) (lf 132503030849709)))) (node (node (node (lf 89070240874630) (lf 133603213598867) (lf 893029) (lf 1335350)) (node (lf 10403094675) (lf 9298023808194401697964) (lf 134156727894194) (lf 136354072559706)) (node (lf 720663361889681550) (lf 14832771277) (lf 3359007) (lf 720663361889681550)) (node (lf 90068884478223274941366282) (lf 5973401671) (lf 3539313) (lf 90068884478223274941366282))) (node (node (lf 11476787339) (lf 3825655847) (lf 1925227) (lf 548918)) (node (lf 84023517546404981246148614) (lf 12953460897) (lf 991347) (lf 84023517546404981246148614)) (node (lf 53330676293657) (lf 53331750412361) (lf 3522863) (lf 53330676293657)) (node (lf 12685025453) (lf 1558296054712647706) (lf 9664118800) (lf 12685025453))) (node (node (lf 43432789811215) (lf 1531963) (lf 68727060930637) (lf 123157785346106)) (node (lf 85231410240267290920763402) (lf 113263121064070) (lf 16712106216) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 132506252353743) (lf 3547567) (lf 1466531)) (node (lf 35737416622125) (lf 139103322218715) (lf 13825064984) (lf 35737416622125))) (node (node (lf 6420178585566483398790) (lf 68723570860061) (lf 1657386792527921200) (lf 15704342595)) (node (lf 121508719763613) (lf 120410416455883) (lf 139104597278908) (lf 121508719763613)) (node (lf 92370185240710) (lf 133605361361107) (lf 3375457) (lf 92370185240710)) (node (lf 132504104607917) (lf 9298167940976811344028) (lf 128653330300956) (lf 132504104607917)))) (node (node (node (lf 10134610055) (lf 7852171315) (lf 7047274535) (lf 12886237248)) (node (lf 12013756563) (lf 1532079) (lf 2007157) (lf 131956428636256)) (node (lf 35736342749213) (lf 1695823) (lf 3522847) (lf 35736342749213)) (node (lf 129205167022219) (lf 14430126278) (lf 3187075) (lf 129205167022219))) (node (node (lf 13624500363) (lf 11437233557518980268054) (lf 1630362445917274154) (lf 15033172022)) (node (lf 117658348609682) (lf 614467) (lf 942183) (lf 117658348609682)) (node (lf 123705863954577) (lf 62128917192781) (lf 3359031) (lf 123705863954577)) (node (lf 15906218125) (lf 120960977617098) (lf 119856431841296) (lf 15906218125))) (node (node (lf 25840603750407) (lf 1414162721943142426) (lf 132507057873069) (lf 138550948364346)) (node (lf 102814874558603) (lf 7047094345) (lf 16712007864) (lf 102814874558603)) (node (lf 10773348927599370633250) (lf 123709085556881) (lf 3162443) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 139103053766861) (lf 835608) (lf 35737416622097))) (node (node (lf 7674566190327676371080) (lf 106115557187741) (lf 132507057856689) (lf 13825261646)) (node (lf 8117414157133615939724) (lf 120410416439435) (lf 3195139) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 133605361344659) (lf 3539297) (lf 15637749927)) (node (lf 132503030800529) (lf 1843297) (lf 10603642910) (lf 132503030800529))))) (node (node (node (node (lf 9518817198302440800262) (lf 1466419) (lf 123709890896033) (lf 119857371365406)) (node (lf 1204243) (lf 139101174472885) (lf 132506722107568) (lf 14362132566)) (node (lf 1288047087694594070) (lf 1679437) (lf 3482023) (lf 1288047087694594070)) (node (lf 15637749897) (lf 14832804051) (lf 3457387) (lf 15637749897))) (node (node (lf 1138699) (lf 12685058227) (lf 62129454243881) (lf 16241680498)) (node (lf 17044108140563) (lf 1441187618913452080) (lf 139104664576213) (lf 15704342630)) (node (lf 53328528793617) (lf 114912858300615) (lf 3326245) (lf 53328528793617)) (node (lf 7315234859) (lf 53332287348821) (lf 3506557) (lf 7315234859))) (node (node (lf 112710479126669) (lf 35737953542169) (lf 129758144512202) (lf 16241279030)) (node (lf 32437673631771) (lf 1745101) (lf 712759) (lf 32437673631771)) (node (lf 123708011454609) (lf 101553310987325458780586000) (lf 3522875) (lf 123708011454609)) (node (lf 1360112928808026126) (lf 68725987057755) (lf 136349106503696) (lf 1360112928808026126))) (node (node (lf 87420906365063) (lf 846779546229620890) (lf 139104396091565) (lf 128655746220096)) (node (lf 6862900449933387776138) (lf 15638077641) (lf 1711436585662906428) (lf 6862900449933387776138)) (node (lf 1482921) (lf 132506252353681) (lf 3162451) (lf 1482921)) (node (lf 35737416572945) (lf 139103322218701) (lf 10469425180) (lf 35737416572945)))) (node (node (node (lf 1204363) (lf 92487031319405306755432466) (lf 1859683) (lf 131951999451166)) (node (lf 5570256915) (lf 139100905971869) (lf 134706483585203) (lf 14630568026)) (node (lf 10805829783) (lf 14027432139) (lf 3211543) (lf 10805829783)) (node (lf 58827831894059) (lf 14832803989) (lf 3457393) (lf 58827831894059))) (node (node (lf 11476770955) (lf 16443187381) (lf 136904835670185) (lf 131953073193006)) (node (lf 47832447000599) (lf 12953559217) (lf 136905641074869) (lf 16912449638)) (node (lf 35736342732817) (lf 113813011087502) (lf 3408175) (lf 35736342732817)) (node (lf 12684992683) (lf 66526963769369) (lf 85771570872336) (lf 12684992683))) (node (node (lf 17043571204103) (lf 136902151184565) (lf 129207784521898) (lf 12482797626)) (node (lf 50029859659795) (lf 113812943986823) (lf 8121131065) (lf 50029859659795)) (node (lf 417827) (lf 123709085573321) (lf 3473729) (lf 417827)) (node (lf 11745452175) (lf 68725987057741) (lf 1335320) (lf 11745452175))) (node (node (lf 113810124955787) (lf 35738222026781) (lf 1135039063399170220) (lf 138551351017536)) (node (lf 85837127663781805736280084) (lf 58829979607051) (lf 139104127525053) (lf 85837127663781805736280084)) (node (lf 30239724199943) (lf 1728595) (lf 3490139) (lf 30239724199943)) (node (lf 132503030849705) (lf 139103053652125) (lf 119857237147676) (lf 132503030849705)))) (node (node (node (lf 2617434119) (lf 837768498751226002) (lf 958565) (lf 12482723875)) (node (lf 10403111059) (lf 1581243) (lf 134156727763122) (lf 138553095848026)) (node (lf 1318945) (lf 15906513101) (lf 3408159) (lf 1318945)) (node (lf 90068884532266470469812234) (lf 5973401623) (lf 3309941) (lf 90068884532266470469812234))) (node (node (lf 13624270987) (lf 3825655831) (lf 59930564976683) (lf 13825065014)) (node (lf 118208171532435) (lf 106115557171361) (lf 991335) (lf 118208171532435)) (node (lf 53330676293649) (lf 62128917192783) (lf 3162419) (lf 53330676293649)) (node (lf 11879686285) (lf 1558296054712582170) (lf 102264245534736) (lf 11879686285))) (node (node (lf 43433863553039) (lf 1414163272303001642) (lf 110016382146554406048989228) (lf 12483084346)) (node (lf 87421711769739) (lf 117661167575174) (lf 136905574121656) (lf 87421711769739)) (node (lf 1859747) (lf 123709085573265) (lf 3178821) (lf 1859747)) (node (lf 26941189365777) (lf 123709890977949) (lf 14362001432) (lf 26941189365777))) (node (node (lf 7600842271574514024582) (lf 68723839311925) (lf 1657386792527724592) (lf 119860592590926)) (node (lf 6936696433977169445004) (lf 129206509478091) (lf 139104060407996) (lf 6936696433977169445004)) (node (lf 3825541159) (lf 133604958691475) (lf 3408225) (lf 3825541159)) (node (lf 132503030833297) (lf 9298167940976811278492) (lf 131951865233436) (lf 132503030833297)))) (node (node (node (lf 13355835527) (lf 4094107701) (lf 6913024039) (lf 15033720928)) (node (lf 14161436819) (lf 1532063) (lf 112434528969722038816768052) (lf 133055940280416)) (node (lf 18144022437905) (lf 1504246261309063238) (lf 3178789) (lf 18144022437905)) (node (lf 6862972516324592599178) (lf 14430126230) (lf 3219847) (lf 6862972516324592599178))) (node (node (lf 7453250302387237781643) (lf 1515577) (lf 1630361895557480490) (lf 827446)) (node (lf 117657878806662) (lf 680003) (lf 942167) (lf 117657878806662)) (node (lf 123708011454623) (lf 53331750395921) (lf 3211577) (lf 123708011454623)) (node (lf 1433647) (lf 120960977617050) (lf 123154966773776) (lf 1433647))) (node (node (lf 43432789794823) (lf 12685107379) (lf 139104127639757) (lf 113262583201856)) (node (lf 120407060603019) (lf 7047159881) (lf 136905574121656) (lf 120407060603019)) (node (lf 1384611) (lf 132505178579089) (lf 3359055) (lf 1384611)) (node (lf 62126769446959) (lf 121510733389981) (lf 15704342552) (lf 62126769446959))) (node (node (lf 7674638247921714299016) (lf 139100906021045) (lf 132506789224625) (lf 128656685744206)) (node (lf 8117414157133615890572) (lf 129206509461643) (lf 3227907) (lf 8117414157133615890572)) (node (lf 12416589993) (lf 1744981) (lf 3309929) (lf 12416589993)) (node (lf 132504104607889) (lf 1585320401323098192) (lf 102265185058846) (lf 132504104607889))))) (node (node (node (node (lf 1138823) (lf 32439284441139) (lf 15101296848) (lf 123155906297886)) (node (lf 1812127763) (lf 106115557073053) (lf 1990771) (lf 136353804124246)) (node (lf 1288047087694594062) (lf 5436448843) (lf 3514795) (lf 1288047087694594062)) (node (lf 1400875) (lf 16443416787) (lf 3309933) (lf 1400875))) (node (node (lf 1812062219) (lf 16443154611) (lf 108807751456828358694338600) (lf 11677384750)) (node (lf 17044108140551) (lf 1441187618913452064) (lf 139104664576181) (lf 16107044966)) (node (lf 53330676293663) (lf 114363102478534) (lf 3244331) (lf 53330676293663)) (node (lf 4094042157) (lf 53332287348809) (lf 3539325) (lf 4094042157))) (node (node (lf 112711552966797) (lf 35737953443865) (lf 129758144512170) (lf 16643981366)) (node (lf 50029859676187) (lf 14228750536) (lf 2039929) (lf 50029859676187)) (node (lf 864779649745649808) (lf 123709085573325) (lf 3350935) (lf 864779649745649808)) (node (lf 11879702699) (lf 53332555816989) (lf 138548129792016) (lf 11879702699))) (node (node (lf 113809185431687) (lf 1548349) (lf 132507057627309) (lf 131954281152576)) (node (lf 8043492070650799079562) (lf 15638012041) (lf 1711436585126035516) (lf 8043492070650799079562)) (node (lf 1482925) (lf 8855446076609906966728) (lf 3359067) (lf 1482925)) (node (lf 62126769446953) (lf 123709890863261) (lf 102265050841116) (lf 62126769446953)))) (node (node (node (lf 1335435) (lf 133603213615283) (lf 15705333922) (lf 138549069316126)) (node (lf 5570453523) (lf 139100905906333) (lf 133605898215603) (lf 128657491050586)) (node (lf 10671579287) (lf 14832738507) (lf 3244315) (lf 10671579287)) (node (lf 58827026554891) (lf 1761367) (lf 3482023) (lf 58827026554891))) (node (node (lf 13624254603) (lf 12685058197) (lf 131957033337000) (lf 12482723894)) (node (lf 47830836371475) (lf 12953526449) (lf 1135041812513849524) (lf 138554169589866)) (node (lf 35736342700049) (lf 1712209) (lf 3457327) (lf 35736342700049)) (node (lf 11611234445) (lf 51133398212635) (lf 86871082516496) (lf 11611234445))) (node (node (lf 43431850270727) (lf 136902151184553) (lf 1941613) (lf 113262180548666)) (node (lf 50029859659787) (lf 118210990497927) (lf 8120901689) (lf 50029859659787)) (node (lf 1368227) (lf 132505178595529) (lf 3506497) (lf 1368227)) (node (lf 792729753094504590) (lf 123709890978005) (lf 442392) (lf 792729753094504590))) (node (node (lf 113811198697611) (lf 68723839311931) (lf 1974385) (lf 13825065027)) (node (lf 121506840682651) (lf 99739700883462732043010058) (lf 139104597410012) (lf 121506840682651)) (node (lf 56628540203047) (lf 102158438002440724053245970) (lf 3539291) (lf 56628540203047)) (node (lf 132503030849681) (lf 9298167940976811344076) (lf 123155772080156) (lf 132503030849681)))) (node (node (node (lf 9597689991) (lf 1482805) (lf 7047274595) (lf 12483584058)) (node (lf 12013723795) (lf 1581231) (lf 1099011914909499570) (lf 15033221216)) (node (lf 18144022470681) (lf 14027432077) (lf 3473695) (lf 18144022470681)) (node (lf 129205167038635) (lf 5839151127) (lf 3342709) (lf 129205167038635))) (node (node (lf 11476885643) (lf 3691405351) (lf 1630362445917470794) (lf 14362001462)) (node (lf 118208171532423) (lf 106115288670369) (lf 991319) (lf 118208171532423)) (node (lf 88521357631633) (lf 53331750412305) (lf 3309875) (lf 88521357631633)) (node (lf 15906250925) (lf 1558295504352788506) (lf 105562780467216) (lf 15906250925))) (node (node (lf 25840603750411) (lf 1414163272303001626) (lf 139104396091627) (lf 128655343566906)) (node (lf 120407194837147) (lf 1646665) (lf 16712106168) (lf 120407194837147)) (node (lf 434217) (lf 132505178595473) (lf 3293509) (lf 434217)) (node (lf 35737416622121) (lf 139103053766869) (lf 14630469656) (lf 35737416622121))) (node (node (lf 97317584773263) (lf 68723839311917) (lf 1657386792259289136) (lf 123159127523406)) (node (lf 8117288054694580748428) (lf 113813212455051) (lf 3162371) (lf 8117288054694580748428)) (node (lf 7046766631) (lf 133605361377491) (lf 3490145) (lf 7046766631)) (node (lf 106114751733905) (lf 9298154428528259072156) (lf 138548935098396) (lf 106114751733905)))) (node (node (node (lf 13355901063) (lf 7852204085) (lf 6912794663) (lf 835619)) (node (lf 15944596496403) (lf 1433759) (lf 139104933028083) (lf 136354475212896)) (node (lf 35736342749209) (lf 1504246261309063182) (lf 3195173) (lf 35736342749209)) (node (lf 8633913990596238000266) (lf 118211594469526) (lf 3375485) (lf 8633913990596238000266))) (node (node (lf 86321394720907) (lf 35737953558553) (lf 130307900334283) (lf 835638)) (node (lf 117658348609670) (lf 11953940565911115726914) (lf 942135) (lf 117658348609670)) (node (lf 106113677893777) (lf 62128917192777) (lf 3359035) (lf 106113677893777)) (node (lf 1360113478899417126) (lf 120960977551514) (lf 9664512016) (lf 1360113478899417126))) (node (node (lf 43433863667727) (lf 12685107371) (lf 139104127639725) (lf 119859653066816)) (node (lf 120407194820747) (lf 14027399367) (lf 2072701) (lf 120407194820747)) (node (lf 1417379) (lf 132506252353737) (lf 3457359) (lf 1417379)) (node (lf 62125695688721) (lf 139103053766813) (lf 16643981336) (lf 62125695688721))) (node (node (lf 7674638256168252850316) (lf 103916399599773) (lf 132506990739664) (lf 131955220676686)) (node (lf 1302559) (lf 129207314768011) (lf 3293443) (lf 1302559)) (node (lf 15637815465) (lf 5973385299) (lf 3342697) (lf 15637815465)) (node (lf 7084346957107568115856) (lf 1585320401323098144) (lf 105563719991326) (lf 7084346957107568115856))))) (node (node (node (node (lf 1204359) (lf 32439284424723) (lf 15101296800) (lf 10604036126)) (node (lf 3422740499) (lf 139101174472877) (lf 7852679219) (lf 138552827412566)) (node (lf 1288047087694561294) (lf 7315529805) (lf 3547567) (lf 1288047087694561294)) (node (lf 58827026571307) (lf 14295916693) (lf 3375473) (lf 58827026571307))) (node (node (lf 5033287691) (lf 12685090997) (lf 136905372803273) (lf 105564793733166)) (node (lf 30238650343447) (lf 1441187618913386528) (lf 139104933028053) (lf 16241279078)) (node (lf 35736342732825) (lf 114363102478478) (lf 3309867) (lf 35736342732825)) (node (lf 7315365933) (lf 53332287332377) (lf 3383707) (lf 7315365933))) (node (node (lf 1171471) (lf 66524816023577) (lf 129758144315562) (lf 16912449590)) (node (lf 50029725442067) (lf 1630279) (lf 8121131113) (lf 50029725442067)) (node (lf 319523) (lf 132505178595533) (lf 3375425) (lf 319523)) (node (lf 97318524510351) (lf 68725718605853) (lf 10469212184) (lf 97318524510351))) (node (node (lf 113810124972175) (lf 35738222026805) (lf 1080994218401956012) (lf 133053792796736)) (node (lf 8043618172539877081226) (lf 1663051) (lf 139104664527037) (lf 8043618172539877081226)) (node (lf 98967590600866) (lf 8265082710607389065360) (lf 3391835) (lf 98967590600866)) (node (lf 62126769446929) (lf 139103322218653) (lf 105563585773596) (lf 62126769446929)))) (node (node (node (lf 1335443) (lf 133602810945683) (lf 860261) (lf 442403)) (node (lf 10134659219) (lf 7084401006900703232156) (lf 134156727894226) (lf 131956025983066)) (node (lf 10671546511) (lf 15906480331) (lf 3522845) (lf 10671546511)) (node (lf 58827831861259) (lf 5973401683) (lf 3506545) (lf 58827831861259))) (node (node (lf 10403045515) (lf 3825655859) (lf 136355079848104) (lf 12885426230)) (node (lf 47832447049751) (lf 12953526433) (lf 1135043461982617780) (lf 138555109113976)) (node (lf 53328528744465) (lf 53331750412365) (lf 3506479) (lf 53328528744465)) (node (lf 15906218155) (lf 1558296054712647754) (lf 95667175669776) (lf 15906218155))) (node (node (lf 25840603766799) (lf 105565532881064) (lf 68727060930667) (lf 119859250413626)) (node (lf 50031738740763) (lf 118211393151111) (lf 136905641238713) (lf 50031738740763)) (node (lf 1400995) (lf 114912858284177) (lf 3522881) (lf 1400995)) (node (lf 1450033) (lf 123709890977997) (lf 12885426200) (lf 1450033))) (node (node (lf 113810124955783) (lf 68723570860085) (lf 1657386792527921232) (lf 835651)) (node (lf 121506572230797) (lf 99740291233316286277107722) (lf 139104597409980) (lf 121506572230797)) (node (lf 56628003266567) (lf 133605092925651) (lf 3318163) (lf 56628003266567)) (node (lf 106114751766673) (lf 8265136760400524181660) (lf 10469818396) (lf 106114751766673)))) (node (node (node (lf 13355786375) (lf 3825639475) (lf 7047274567) (lf 12885426211)) (node (lf 14161207443) (lf 1581215) (lf 133605831098546) (lf 128657893703776)) (node (lf 18144022470673) (lf 15906611405) (lf 3490079) (lf 18144022470673)) (node (lf 129205167055019) (lf 118211661586583) (lf 3252619) (lf 129205167055019))) (node (node (lf 13624369291) (lf 3691405335) (lf 1630362445917470762) (lf 14630469686)) (node (lf 86871553228934) (lf 869298094524989600) (lf 991287) (lf 86871553228934)) (node (lf 123705863954589) (lf 62127843434513) (lf 3326259) (lf 123705863954589)) (node (lf 15906349229) (lf 121510733373595) (lf 113259361976336) (lf 15906349229))) (node (node (lf 43432789794827) (lf 1414163272302936090) (lf 132507057873101) (lf 136351925076026)) (node (lf 120407060603027) (lf 5973352521) (lf 136905574121656) (lf 120407060603027)) (node (lf 434221) (lf 132506252353741) (lf 3342661) (lf 434221)) (node (lf 26941189333009) (lf 121510733455517) (lf 15033171992) (lf 26941189333009))) (node (node (lf 6493974569610265067656) (lf 68723839311901) (lf 132507057856721) (lf 13825253454)) (node (lf 8117414157133615939732) (lf 129207314800843) (lf 3187075) (lf 8117414157133615939732)) (node (lf 7046897705) (lf 133605092909203) (lf 3514795) (lf 7046897705)) (node (lf 132504104607913) (lf 9298167940976408625308) (lf 10940039198) (lf 132504104607913)))) (node (node (node (lf 13356032135) (lf 7852236853) (lf 1908841) (lf 1335398)) (node (lf 116560313360530) (lf 105565599940766) (lf 136905641320661) (lf 835685)) (node (lf 53328528793625) (lf 1504246261309030414) (lf 3227941) (lf 53328528793625)) (node (lf 3288703019) (lf 14430027926) (lf 3391869) (lf 3288703019))) (node (node (lf 112709673787531) (lf 66524816023607) (lf 130307900334251) (lf 15704342582)) (node (lf 48932092846103) (lf 1679561) (lf 843863) (lf 48932092846103)) (node (lf 123705863938193) (lf 53331750363153) (lf 3391803) (lf 123705863938193)) (node (lf 1360113478899417102) (lf 120410617757850) (lf 128652524994576) (lf 1360113478899417102))) (node (node (lf 87420906365067) (lf 12550824091) (lf 130307900154029) (lf 123158187999296)) (node (lf 120409073868947) (lf 15638012103) (lf 1711436585663037532) (lf 120409073868947)) (node (lf 1482915) (lf 123709085524113) (lf 3490127) (lf 1482915)) (node (lf 35737416605713) (lf 139103322218709) (lf 16912449560) (lf 35737416605713))) (node (node (lf 7674638256168252850312) (lf 139100906021037) (lf 132506990739632) (lf 136353267253326)) (node (lf 17044242358287) (lf 981897982156300426) (lf 3326211) (lf 17044242358287)) (node (lf 12416524425) (lf 7852466261) (lf 3359083) (lf 12416524425)) (node (lf 8855301943827497320616) (lf 1585320401323032608) (lf 113260301500446) (lf 8855301943827497320616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189a358c3750731 0x16d2313c1dd03ce 0x16be31385af03b6 0xc9a313c3330635) (w 0x1a12359c32b05ba 0x169c2884685897e 0x40c35ac5470a23 0x1ae62d385468d6f)) (q (w 0x40a35dc6b5054d 0xc403846bd819e 0x1afe1a4832680e3 0xaa42a7c5070a9d) (w 0xaa4282854c8d83 0x169c29446c38a2e 0x1b1e28885708d8b 0x16f229ec5a70a79))) (q (q (w 0x14a2364c6a50682 0xbdc1dc45298d72 0x1b3600c83288d97 0xb12367c5a70b0d) (w 0xb12368c349069e 0x141c28c46d385ea 0x1b5624484428a33 0x145236bc1db0551)) (q (w 0x173a36cc52d0b1a 0x12d434146db825e 0x1a1435444b58966 0x33c08244b5896a) (w 0x18f236ec1250d0b 0x1aa2259c4b3096e 0x12ce25986450982 0x16ea354c18b037d)))) (q (q (q (w 0x4236fc1250242 0x14ca370c1510422 0x82428d85338b32 0x9b415146e382b2) (w 0x1b9e16e839e8dcb 0x84a374c6d90209 0x6bc27746eb8442 0x14f42a346ed8356)) (q (w 0x1bc622a847c8ddf 0x41a379c49d0925 0x196237ac2a70d6a 0x192213cc66b04f2) (w 0x9e613c82890502 0x15d2144c3510811 0x1be62a686f78aee 0x16342ae46fb87fe))) (q (q (w 0x1bf61ae84088abb 0x14be29785770abd 0x4042afc6c707fd 0x167c2d085488203) (w 0x1c062d385648dff 0x14142a047038ae2 0x1c1e2d0853e8e0b 0x1c142b547098a26)) (q (w 0x1c2e380859c8e0b 0x4230cc6190021 0x1854008461b8c36 0xf7c1a582c48c2b) (w 0x1c36203840907c6 0xf7e1f183df0589 0x14b21f1c6f9054d 0x152c0e0852d8a06))))) (q (q (q (q (w 0xd161a282c48e1f 0x95229cc5a70a71 0x12dc31947118406 0x130c31747138cfe) (w 0x184630880108e2b 0xb12298c5070a61 0x16842cf43d987b2 0x141628285168b3f)) (q (w 0x18e432f823f0d39 0x1c5e2a982bc8a2f 0x14060ac85010a45 0x111a291c49d09a9) (w 0x12dc3344197832e 0x12dc34e47198c5e 0x1274248469d8c72 0x1c7638782a68e37))) (q (q (w 0x15c42adc5a70ab5 0x1c862d085668e3f 0x1342391c2c90651 0x157428a4725893a) (w 0x9b413585f48e4f 0x1cae36181068e53 0x1cb60e086d9020d 0x111a397c5030b15)) (q (w 0x15fa0d5c1ab036e 0x62c12b45a78b4e 0x764154473184e2 0x1cd638782a88e67) (w 0x10dc23886cf0afd 0x1b3e0bd81fc8aff 0x167239bc6ff0549 0x1bbc12a47398b4e)))) (q (q (q (w 0x166427a473b854a 0x1cf60ac80030a36 0x120239fc187031a 0x62c0e14741839e) (w 0x6fc29482a68e87 0x13dc27a80028e8b 0x13de16e82d289eb 0xca23a3c59f0b11)) (q (w 0x13dc1934749803a 0x168429544f78656 0xe0c1fb453f8a7e 0x8f411f85dc8e97) (w 0x1d3637782568bbb 0x150a3a7c34d0589 0x113427245078a0e 0x1d4629e859c8a87))) (q (q (w 0x152a3a9c2f70655 0xf62281c58b0a06 0x62c21c43d587aa 0x16062d0858087b3) (w 0x158e2a985990ac5 0x154c2acc5990ab1 0x1012176c2bd05da 0xbdc1df455386a2)) (q (w 0x18ac0ec85c08b17 0x13922ccc1bb03b6 0x1ce4272462b889e 0x90612086688e73) (w 0xe7a334c2c9073d 0xb141c184050646 0xefa191c6690736 0x113c239475586ea)))))) (q (q (q (q (q (w 0x1d6601783268eaf 0xc923adc3cf0589 0xc341dd475d8592 0x12040be842e8ebf) (w 0xb3c1d0442f88fa 0x1d0622687408ec3 0x12b23b1c3830589 0x12b626884d90456)) (q (w 0x10221e6c3cd0eb5 0x42c203475b8216 0x8ec20f84d88ecb 0x1da6110824e8ecf) (w 0x134426a81810859 0xd161a583448ed7 0x13921a5c5cb0021 0x1cf2284c5090b3a))) (q (q (w 0x42102c205040e 0xd74162415b82b6 0x10241888406840f 0x1db604b80ba8b97) (w 0xfca1f1c3e307f9 0x163a1f8c3f10586 0xdd41cd43f38aee 0x1dc61c4848e8edf)) (q (w 0x13423b9c3710776 0x60426a442b8856 0x13c2d8418189a2 0xff23bbc6250eeb) (w 0x1d7c1df47798d8e 0x16862d085128ebf 0x48412a87090209 0x1c2412b477b84da)))) (q (q (q (w 0x1dfe13b82a48efb 0x15923c0c31708d1 0x10d2284c3af0a12 0x16842b34783889e) (w 0x33c1d986bd0acf 0x81e1ab82068b43 0xd5e17480c50765 0x120c23e81b50f01)) (q (w 0x160c2c685688f03 0x163606181028b07 0x20403e80150041 0x1e161e183b2802b) (w 0xff23acc0370eb1 0xca23c3c3b10e06 0xfcc2ba406780ce 0x15d638f831a87e7))) (q (q (w 0xaf21cec2d10739 0x130431445578aae 0x11dc26846298c4a 0x1b1e36381028f13) (w 0x1e2e1cc801d0735 0x1e36193801b0649 0x1d8416780190655 0x1e3e13882548ec3)) (q (w 0x1e463c582d10731 0x1e4e192878d05a5 0x10123cac33308e5 0x137a3cbc3170626) (w 0x13b23ccc46f0e8e 0x33c12c479b893a 0x1e7e17987928f3b 0xaf23d0c0cf0765))))) (q (q (q (q (w 0x89425745558aaa 0xffa257c48f092e 0x1c7e028831d0e3e 0x15aa15ec5630579) (w 0x3841df45638aee 0x159635c85648ad7 0x1114221803905fd 0x1ae602881048aef)) (q (w 0x10323d1c23d0551 0x53c0cd440d82a6 0x6760a7819c8337 0x84a0a6c14d02e1) (w 0x544375417182a2 0x6460a481908427 0x64a15cc2b905dd 0x103c21241938292))) (q (q (w 0x1096209849a85df 0x822105c14b0415 0x104422942098296 0xdb615d836c88a7) (w 0x1cfa24dc14b0dc5 0x13f400146e38292 0x13fe27f800289fb 0xa27cc4f90005)) (q (w 0x146c0ac400389f6 0x146e28e815889f7 0x56228ec51f02b1 0x154428741598a42) (w 0x13e62cd84f88a1f 0xa28dc59b0a35 0x165c28e40038b2e 0x13f62b784fc8a3b)))) (q (q (q (w 0x14da28fc56f0aa9 0x151427f45218a8a 0x57e0af801089ff 0x420a9c1530021) (w 0x544008414f829e 0x5760ae801082a3 0x4229bc5f70021 0x188c00845458c3e)) (q (w 0x2600481668023 0x59a006c00d02cd 0x3243c7400f801e 0x34004815082cf) (w 0x155618b84808aa3 0x4122b7c461085d 0x9b412a45978ace 0xbc617887928b37))) (q (q (w 0x125a2fbc3830ee1 0xc0230fc491070a 0xc0619483250066 0x11f424181b508d1) (w 0x1bae13a85008c47 0x324272870b0765 0xd5a39fc271078e 0x1cbc2394357878e)) (q (w 0x102e20584968ee3 0x124a3a3c74709c1 0x1e96101878f86d6 0x102e101836b0815) (w 0x10141ba830b0771 0x167c27143cf879e 0x1ea62a782a48f4f 0x144a3d5c70b0761))))))) (q (q (q (q (q (q (w 0x14223d3c2710f4e 0xec2284c44f05d2 0x113424047ad8ace 0x138a3d7c1cf09ca) (w 0x1ec606487ab8f56 0xa923d9c55d0641 0x6bc23547b58d6a 0x1ee6050839e8f6f)) (q (w 0x114e229851f0b09 0x167c27041a7834e 0x1eee25384ec8b0b 0x13523dec36b0735) (w 0x1f0611d87bf8932 0x1f0e154850308e9 0x1f1606283c70761 0x3ec07c8091013d))) (q (q (w 0x3ee00d83a08123 0xb1215ec2bd06d9 0xa921b6c3e907d6 0xb7423e43a18262) (w 0xdbc24747c785be 0x9c15c47c98946 0x15f2013c31f0636 0x1be41fe42b98a02)) (q (w 0x36c3aa457d854a 0x1be63e3839881b7 0x1be23e3c55f0205 0x1c843e246f988aa) (w 0x1eb408147cb8a26 0xf6c1eb82c48f5b 0x112c18b87b687af 0x14940c843db8886)))) (q (q (q (w 0x156438b41918a3a 0x109c1624027804e 0xf241d183fa8a3b 0xb0421384ac8747) (w 0x12b622b847c87f7 0x9b427187c10549 0x156613682a48a4b 0x7f238bc26d054d)) (q (w 0x9b41f141fd8352 0x12b610384ac87c7 0x125a39bc73709c5 0xfcc1ff47b786f2) (w 0x26412f81708f83 0x29c081425f8442 0x1f3e16f87908f9b 0x1e423e8c3110589))) (q (q (w 0xa041f747d386d6 0x1f5624e879b09de 0x1e6a3ebc46309dd 0x1cda3ecc2c508c2) (w 0x115c16247db8226 0x1f7e17982c48fbb 0x1b3616786cd073d 0x1f8616084a70ed5)) (q (w 0x13ba3f1c3850589 0xb8c26847e588ba 0xf543dd82c48fcf 0xc601883268f77) (w 0xc9a3f4c2c107dd 0x164c21247eb85ce 0x87c1bf851f8a3e 0x164e16f8324843f))))) (q (q (q (q (w 0x123a3f6c2fb064d 0x1fc61b787ef893e 0x87e272821f09bd 0x37e1bc80df077d) (w 0x11f21bcc2f30d7d 0xd1c3a746bf861e 0x1fce21386228e9f 0x1d723fac2c5069a)) (q (w 0xddc1cd475d869a 0x1e7e15f879e8fef 0x120a360c6c10af1 0x88c0b847f982f6) (w 0x1afe35f86228ff7 0x1ff60ef81e30935 0x12423ffc30d0ec5 0x1c4424948018406))) (q (q (w 0x20161f984749007 0xe62165c2cb0651 0x1012403c2c906ee 0x1c1412b4809868a) (w 0xdd416483988e0b 0xabe15784d89017 0xf8a406c0c90761 0xeac2e643e38786)) (q (w 0x111c31f480f8c8a 0x91e12386449023 0x19161e186fb0e2d 0xe7a409c27109c9) (w 0x140c3ab4815859e 0xa9410e84e2902f 0x1d3438b421d84e6 0x33427e474d84da)))) (q (q (q (w 0xf8416248198196 0x2076202881b87ca 0x99e13382430549 0x24007800d0c21) (w 0x208614e85f8903f 0x1912054c0a90b99 0x18ba411c13303b2 0xa9a412c5f9052e)) (q (w 0x17e23a0c4e50e82 0x1c0c1d74827852e 0x60c17280148e07 0x5e40a640818102) (w 0x194030861082f3 0x184437087b69053 0x20ae0d884808f6f 0x1cc2416c00b0175))) (q (q (w 0x1d64308482f8192 0x31408248318126 0x1cc43a8862a9067 0x194194483584e2) (w 0xc2c1b34065859e 0x20de04a8150859f 0xefc1de83830fa1 0x20e611281708fa3)) (q (w 0x125a41dc497091e 0x89424b483d86ea 0x1cf2112c375091e 0x5c424b41a18342) (w 0x1c5a41fc375044a 0x175240bc1e7102e 0x4ac15348418262 0x14fc129412b84d6)))))) (q (q (q (q (q (w 0xd2e11e834a8a7f 0xcac19382dd0fa1 0x5bc0b4873c9087 0x13bc18b83ee82d3) (w 0x1d1c238416f89e2 0x136426a841f0932 0x1d1e18883688e7b 0x6f23d1c1db0f45)) (q (w 0xb7c1cf45298a52 0x89c159824e908b 0x1c5a159c4d50302 0x14416484783b2) (w 0x1fae19687ea905b 0x212620483e10689 0x3aa425c2f5064d 0x11f204ec0c7013a))) (q (q (w 0x9fc27740c7884e 0x84c110855108ba 0x123c04d84d50302 0x112a075c49d0922) (w 0x16b2426c445061e 0x16da427c05300ba 0x213e42785ff009e 0x16d2428c33708e9)) (q (w 0x214e32f85fd0246 0x93a42ac0a70e55 0x135411082130526 0x1244247809b0302) (w 0xccc0ed865a90af 0x17f242cc46f08e2 0x4242dc65b00ba 0x14da008c00d0012)))) (q (q (q (w 0x14de0078009001a 0x24006800f0c31 0x120c189846890bb 0xd0433e485f88fe) (w 0xeac2ea4861866a 0x81c24146918d22 0x21962ad831c90c7 0x15a2433c2e90635)) (q (w 0x1ece1d782c70f66 0x21a6125824d0011 0x172e20385cb07e9 0xd12435c49d09dd) (w 0x167c2a1486d893e 0x119e18b84668a87 0xfd23c7c4990f1d 0x13c2437c2bf0582))) (q (q (w 0x2da233c4ef08ce 0xb12438c39b0f16 0xd921acc35906be 0xd7e18982e308ee) (w 0xc441ef83d507dd 0x10221b2c38906da 0xd9a439c113065a 0x5ec23f48758586)) (q (w 0x21e619983fe90ef 0x21ee11582210921 0x13ca43ec1430811 0x20aa1b2c4ef06ca) (w 0x8f42e444f388c6 0x10a43fc482b8bf2 0x21fe09885c88ff3 0x602440c2070809))))) (q (q (q (q (w 0xba41d94883894e 0xd861b082c4910b 0x14f40df802504ad 0x15b2443c18b0d8a) (w 0xbdc19348898a62 0xd4c03483269117 0x22361b5849686a7 0x14da3e7c7cf0731)) (q (w 0x181a447c1f703e2 0x213a448c5f90982 0x20e2449c35106c6 0xdbc1cd848f012a) (w 0x92c29b461f8c3e 0x2ac2e44537849a 0x20e6214885e8157 0x13623e6c1150f99))) (q (q (w 0x181242fc39905be 0x1b7e36f85ad0266 0x22560fb81f1103d 0x225e32083330c65) (w 0x18ca44cc4bf0c79 0x189402e87770692 0x6140c588108693 0x11d42c88531037e)) (q (w 0xd24196830b0626 0x7bc1b443138c4a 0xe242558407103e 0x11ec3208313058a) (w 0xa5415881cf05c6 0xa4c31682970bf2 0x13640be841f09aa 0x3e42f14313855a)))) (q (q (q (w 0x146408280c10186 0xd040d984750b22 0x1ddc2d882010246 0x190a0d9c641039e) (w 0x207c25082018972 0x1f0423a43498c7a 0x48c1a083c106d3 0xd240f785b10366)) (q (w 0xa5415581cf0c82 0xa4c31682970bf2 0x13640be841f09aa 0xc4c2048639055a) (w 0x12ac16241b38562 0x13540d98895084e 0x18f20d9c2ad09b2 0x80644a84a10402))) (q (q (w 0x5f40d982bf0859 0xab426a84d90402 0x7bc0fa881e8367 0x8061e9840683df) (w 0x19020d9c1b30965 0x17431942ab906a 0x2a60548634855b 0x214a189c3330801)) (q (w 0x3c2a843498dbe 0xaee15d82bc8957 0x20e215ec4130a3d 0xafc178451f82c2) (w 0x5a60a3816885e3 0x2e605c80070179 0x38a05ec01901f5 0x1cda07dc005000e)))))))) (q (q (q (q (q (q (q (w 0xbdc421455184ee 0x7e00f81788dbf 0x17120bcc6f707f9 0x1cfa3e0c681066a) (w 0x4a42f3481185d2 0xae615c82ee9073 0x210e2dd83370ce9 0x11aa429c12f0b91)) (q (w 0x13da222c445109a 0x138a426c00505f6 0x226e3e288958e16 0x54a010c2e50041) (w 0xb96004800d001e 0x164e21682e30b25 0x1e2a44ec375091d 0x29427f489f86ea))) (q (q (w 0x15ae17e856a9143 0x1362451c4a709a9 0x1e3c27148a585c6 0xbdc3c9478f8762) (w 0xd401c87548f27 0x3c004814e806b 0x134c273847e914f 0x22ae21484d89153)) (q (w 0xb1423083650901 0x228c16248ad894e 0x109c45684ef08c2 0x11e4269446189b2) (w 0x30c2f5447989de 0x13be082868509a7 0x6ca23cc47908c1 0x12a40078011097a)))) (q (q (q (w 0x7c44558479093a 0x12f4008446188c2 0x3c17284ab0e36 0x1184141828708f3) (w 0x11841418287103e 0x62c06185f09157 0x144c383825304aa 0x33c26948ad89de)) (q (w 0x7dc21488a889a7 0x1682230c4611156 0x11e440f48a985d2 0x92c455c46308f3) (w 0x1512457c461049a 0x93440f88b18982 0x92c00484610496 0x9340068461049a))) (q (q (w 0x92c00784610496 0x1e2a459c461049a 0x133c3eb47638ec6 0xa1c0f8846108fe) (w 0x1a9a230c8af1166 0x29c2e9447f8982 0x62c31f45d3815e 0x2430d46a78c5a)) (q (w 0x178230dc00d001e 0x17923ebc0c9019e 0x174c05448af818a 0x46c08f85ba8153) (w 0x6fc36c86848ba7 0x3c00485449167 0x3c0084009801a 0x22d60b6872c8023))))) (q (q (q (q (w 0x120a45bc04f1165 0xb7c35848b986aa 0x22f616e86b09177 0x2540a882f90f9d) (w 0xb141c4889f0926 0x1d7c3b787551176 0xa9a45fc3750776 0x4742eb48c183b6)) (q (w 0x8f408e82a49187 0x10640ba82ee918b 0x1cb602e872c82eb 0x3dc079804307d9) (w 0x764027872a81ef 0x10942908594918f 0x1992290c2190412 0x1a8a2ccc5990b5e))) (q (q (w 0x704354863f02da 0x23260bd81fe8d53 0x226e13b83c71135 0xeca465c0950735) (w 0x6d403e47058e0a 0x13c08248cd8372 0x22da468c0cf119f 0x9cc37548b78316)) (q (w 0xf2c1e485568dd7 0x200624c880091a7 0x100229fc53f0379 0x235619e846f05b6) (w 0xbb2300c0a90c01 0xf0c1e583c90666 0x1bdc315875711aa 0x152c2a6859f0e5e)))) (q (q (q (w 0xbb622782a70a92 0x1a0a46ac03d01e5 0xf0c1ff46838982 0x16162c2854891af) (w 0x5e246cc2f70f19 0x138c39b85a3099a 0x132c264857c82f3 0x1a0c31a417982f2)) (q (w 0x132e17984468993 0xf841ac44cd88ae 0x21422bec409080e 0x10cc1d9463583ce) (w 0x12643d5468389ca 0x1c843c747ab86d6 0x504203478f8b3e 0x95c384810891b7))) (q (q (w 0x128412584d491bb 0x235e1a088d691bf 0x1f1a470c1cf054d 0x218a471c0cf0786) (w 0x127427848e5884e 0xa94117825491cf 0x1acc3a3832691d3 0x6f411a82528e8f)) (q (w 0x14fa11ac6c50a7a 0x151c372822f0462 0x102211ac26d046a 0x129c3a7453f86c6) (w 0xf561ea84f08dcb 0x15602c805509f9 0x1e3a36cc6d9037d 0x33c38883c3019e)))))) (q (q (q (q (q (w 0x1e8617487a091d7 0x23b60d481b5088d 0x113c44382ed0871 0xa9c2a385a70316) (w 0x1472176c26d03b6 0x1196240848308ca 0x11941adc35b06c1 0x14760c5825286c3)) (q (w 0xaf40ab821908a6 0x1394271830706fe 0x152416b853d0b3e 0xa9c32283e30a8e) (w 0x119a0abc3c304da 0x17434242198952 0xf8e1e3878e86ff 0x7021ecc2e907b1))) (q (q (w 0x81c20444538832 0x1de4468488787c2 0x1e3c28947798786 0xff41ca86c691df) (w 0xe4c3d643958f0e 0x1bd21c9c395071e 0x117c2234395809e 0x1b1e24484d488bf)) (q (w 0x215a3c3c2770bd1 0x117a245c48b091a 0x7641ca4195832a 0x16dc19985c0872b) (w 0x16440c445f90c2 0x130e2618898891b 0x10041e183350ce5 0x7e424145c187fa)))) (q (q (q (w 0x17e23d6c3550852 0x91c2e642ad855a 0x9042e742478bba 0x2a405542418bba) (w 0x17408340ab871a 0x3600688a6871b 0x186a22dc45b0995 0x12aa265c27f04f6)) (q (w 0x1d122eec1f303f2 0x16c23a2c1d900a6 0x1452430c5c3047e 0x76c3ca47718ee2) (w 0x1e541f988788f2b 0xccc40288789133 0x17141e185b8900b 0x23c628c8832914f))) (q (q (w 0x208a1c9c0cf0725 0x208e2d88647066a 0x23ce33980c90bd1 0x137c2718307034d) (w 0x1400380e4834f 0x1400380e681cb 0x23d6067862c81cf 0x8c611882330e59)) (q (w 0x1444383854711d1 0xa3443548e98a26 0x143406848f788ba 0x1902001c08b0006) (w 0x128426a408b90f2 0x19ec227867c81a3 0x18cc11f867e8a1b 0x19f626184c8847f))))) (q (q (q (q (w 0x123c248809b0425 0x9e613c85e691f3 0x137a3cec18b0f39 0x6a4006470b8e16) (w 0x12f425c863c8353 0x23ec23f864291f7 0x190e478856c88ff 0x195430488d10b7d)) (q (w 0x594141846691e3 0xd5e32183568507 0x195a233c5430901 0x1a322a1c62d096e) (w 0x48c3bc464391e2 0x49408f85ce8caf 0x21fe092887e8ef3 0x23c62e684c10bb1))) (q (q (w 0x19fe2e883ab0cfd 0xcd42e183ab0b51 0x170e1fe83ff0cfe 0xeae2ef83ab0d5d) (w 0x10041fe83c30f81 0x170c1e183aa8bbf 0x48c42943ab8bbe 0x16b408f85a88bbf)) (q (w 0x12fc35545df8bbe 0x1434272467f8d0e 0xe2c04f46878d02 0x1c6a357c0f301f2) (w 0xbfc22444ab8956 0x1160d680450372 0x229c34986910b81 0xfb20d6c5c30756)))) (q (q (q (w 0x62c35641b98622 0xcd443243ab8cb2 0xa1c3f245c18ae2 0x1ce039807c850f) (w 0x156c0e0841d063d 0x1f62c885870a62 0x17aa2e1c1dd10a2 0x6fa348c58d0d7a)) (q (w 0x60c01046e98dd2 0x60e0dd85988043 0x239215cc40f0571 0x4841ca45998582) (w 0x1f0609088c6872b 0xd820a5c14b0409 0xb0443a420583e6 0x1f960d7800c86c3))) (q (q (w 0x20ca428c0c90be9 0x1a4c2fa804f022e 0x1a2a429c60d0b8a 0x1ee2432c5ef0192) (w 0x1c043e247b9858e 0x111c0e3832690eb 0x9543d2880c838f 0x1e423d2c53d0e02)) (q (w 0xdd41dc48a786de 0x224e4498408918f 0x17942d9804f1065 0x16342f748338c9e) (w 0x20cc2fd48e58c0e 0x23f6049814e9067 0x17f20a7c14f0889 0x16d2222c77910fe))))))) (q (q (q (q (q (q (w 0x14a41534779825e 0x21fe03087ec8a53 0x124a3bcc7790b9d 0x49430348ff86de) (w 0xe401849018cc2 0xe62b782c48063 0x5e61e1826d02f1 0xc9415f830f085d)) (q (w 0x1d3c19243018602 0x15be14e8628864b 0x240e09981310b51 0xe32482c35510fd) (w 0x80c44649078142 0x23fe25188fe911b 0x1daa484c0330651 0xdbc1cd490b893e))) (q (q (w 0x1bfc38b490d868a 0x1b5c0ed870e921f 0x1fb603587ec8e1f 0x93a055c0ab0c01) (w 0x1364268822b02fe 0x180616483de82ff 0x16c43168337102d 0x190432386330c7e)) (q (w 0x1fde05987f6902f 0x53e0a9815d029d 0x134411d84990e6d 0x1da4248491189b2) (w 0x1902489c4d50302 0x245631985b10c6a 0xe62294c16d0a51 0x904317491785ba)))) (q (q (q (w 0x18fc15585e28483 0x214434942ab8c8e 0x198445a862e90a3 0xe7a42dc5fd10b6) (w 0x19ea00dc01b0032 0x62c288868d06fe 0x22d6153874d0a8e 0x19ac408c44f1021)) (q (w 0x179c32e86630cb6 0x22142f846658cca 0x95c13885e90bd6 0x1a4428987070e42) (w 0x2044305491989a6 0x180c2ff86090bc2 0x167c39487409023 0x1d0628885470a26))) (q (q (w 0x159c48dc0cf0761 0x109c2a1491d8d7a 0x206c1f082070f02 0x1bdc0d6869c8a87) (w 0x15220d6c7170a9a 0x6b415281cf08ce 0x6b638c826d048e 0x1a7631784c10cc1)) (q (w 0xebc2b6854f0e2e 0xcd4322491f85d2 0x248634b86630b7e 0x18120dcc3610371) (w 0xd862ef85d70ba6 0x174e31f84c10d45 0x16d22efc1330b7d 0x20bc35c862903da))))) (q (q (q (q (w 0x73c38b85e70bfa 0x7b42dc46a38fae 0x1d0445a86b90c52 0x1a4c32e84d304da) (w 0x1c12417c1cf0c06 0x17f245ac2e90fae 0x248e2f385cf022a 0x1c12492c11d0b8d)) (q (w 0xba4493c0c904e2 0x23c4098869c9253 0x2106420865c9257 0x182a2edc1310bb5) (w 0x1ff2347c68f0f42 0x99c04e81670982 0x153c28785070256 0x16dc1b5880d0ada))) (q (q (w 0x4e43c886790ba2 0x17a445385cb0226 0x19dc24283c110de 0x276340826d0ce6) (w 0x4ae40d81370df9 0x143e31984c10cf1 0x4ac14b809d0cb5 0x249c3a285aa813b)) (q (w 0x16ae13682e90316 0x16de20483630b71 0x16fc4068565108d 0x24a22b2c5ab0be2) (w 0x159433185e70316 0x62c13687448acb 0x1594346865d0b72 0x44c09c879106d6)))) (q (q (q (w 0x2741e088a70b96 0x1596437829d0c52 0xeac17487290e09 0x1ab4349866b10a2) (w 0x18a404e83c10aca 0xa5c0958251053a 0x120421481fc813b 0xc34256842f088e)) (q (w 0xfd420181390f2e 0x21bc3c883830b96 0x4ac1d5c297053a 0x12643d2409d813a) (w 0x9c42ac87370a8e 0x12643e9889a8257 0x4ac11d823f09aa 0x44c449412b8232))) (q (q (w 0xe6c050891911ba 0x15042b1880d06d6 0xa5431487310316 0x19ec138812b0cb6) (w 0x19cc2ff85e911e6 0x62c45a412b8d02 0xdfc10188ee847f 0x17c402e8119115a)) (q (w 0x9b43eb823f0c12 0x247c35c85be895b 0xdac0e781ed1122 0x1e5c3c887410902) (w 0x81c2e583f50226 0x4ac2568629114e 0x2743eb83c110de 0x1e5c3518480895b)))))) (q (q (q (q (q (w 0x81c2e583f50226 0x153c28c8507114e 0x12b433188850ada 0x274437812b0fae) (w 0x1c2427744ad8782 0x13be269805d0e62 0xfd441787970901 0x17ac08c88a7040e)) (q (w 0x4ac25686030cba 0x12b61e0809d10de 0x190c1bf87310bc1 0xec42b685190a0e) (w 0x44c0a1879106d6 0x9443eb88a70b96 0x18a41e0886f0256 0x159604e84ad052a))) (q (q (w 0x13bc08981170b6d 0x1594301868d0bd6 0x4ac25682950c52 0x12b61e0809d10de) (w 0x7b43c0801f0399 0x2842e2839f06c6 0x1ae40c28629008e 0x22d411f86851152)) (q (w 0x17d430687290232 0x1ab4442856d0a32 0xd8c43e423f8782 0x19ac14a862910a6) (w 0x22142b68519047e 0x12b4356869310a2 0x21bc04e83c10256 0xac40e2829e8257)))) (q (q (q (w 0x1e5c18684470902 0xe0c2e583f50806 0x944437812b0f22 0x29c35b412b813a) (w 0x1284127423f918a 0x166426884d903d6 0x7ae40d84b3084e 0xac634584c10c6d)) (q (w 0xa7a1b1c7110f1d 0x4ac04e825103d6 0x4ac40d86fd0282 0x233402f815c813b) (w 0x120418b84690ec6 0x5760bc81568257 0x5e615f82c107d9 0x120427181cf121d))) (q (q (w 0xfb448983170932 0x6b41cd8383081a 0x6e413683c10216 0x1d120d6c3f1026a) (w 0x7ae34685b90316 0x16c20d6c09d0359 0x24840c58745046a 0x1ce41ec446984da)) (q (w 0x76424085bf089a 0x7ac1368469039e 0x7ae13683c10372 0x147421d840b075d) (w 0x1c0429e82e90316 0x19c40ae43d98b4e 0x138c20983d90d2e 0x1c5c2a385490b3e))))) (q (q (q (q (w 0x2352205c26d090a 0x54c08681710446 0xe242fb839b0926 0xfb43b183830716) (w 0x5e41f8812b0622 0x62c11a410d8fee 0x102c34686370257 0xf040f5810d039e)) (q (w 0x18a4287809d08da 0x6b60d68251053a 0x135443081330a2d 0xa8c271823b0932) (w 0x1a5a0f5c5470b3a 0x1ebc0f5438b8bbe 0x6e41c583d90b3a 0x91a0f5c26d0782))) (q (q (w 0x138c11d849909aa 0xa8e2a3859d0546 0xa8c1ec85db0d2d 0xf040f5810d039e) (w 0xa74314850f013a 0x6b4089826d04a2 0x8d60e7823483d7 0x6b40f588410d11)) (q (w 0x17041ff41ad813a 0x21ea0f5c33500a6 0x217425084d5081a 0x4d408681f903e6) (w 0x4362da871907e2 0xa7431483c103d6 0x198c174865f04a2 0x1b6c08641eb8cba)))) (q (q (q (w 0x9440d6865f03d6 0x16ea086c50f013a 0x6b648185d7025a 0x18ec31b815d0c71) (w 0x6140e782350c62 0xc5c18684470902 0x1e441c183ed0622 0x11b4242829d0c52)) (q (w 0x576086809d02f2 0x61411a892b0c71 0xc5c18684470902 0x1e441c183ed0622) (w 0x2740bc829d0c52 0xa5c34e815d021a 0x191c26086aa821b 0x2212086c10d02bb))) (q (q (w 0x111430241eb8ace 0x73c233857283e7 0x16b419a864507fe 0x8d613686050bfe) (w 0xe0c1c485071005 0xc5c27283ed0b4a 0xd8a151c3c1089a 0xd8e2a385490a7a)) (q (w 0xa8c24081cf0e2e 0xf040dc8235019e 0x14441bf41b984da 0x7b438b86290a8e) (w 0xe0c3c84235839e 0xc441ecc3ed0717 0x5e438982350902 0x19b40ab440b813a))))))))) (q (q (q (q (q (q (q (q (w 0x8d431486750cee 0x55e23681cf03da 0x8ec12a86ef0ab1 0xe2424984d50406) (w 0x120418883ed0706 0xa8c20584c502ae 0x12140dc8891019e 0x55e136809d021a)) (q (w 0x6e604e810d03e6 0x55c0dc81251185 0x157c35c4125813a 0x1c8448d4157866a) (w 0xdfc3c8851306d6 0x49434e41b98c52 0xc442aa41258562 0x34211ac3d903e7))) (q (q (w 0xa8e0f8888f0a6e 0x10ba205c2950c51 0x18e2209c311062e 0x104c1ec443b8982) (w 0x8d21ecc09d02f2 0x4340bc83d90546 0x1a52086c09d024a 0xa8e04e82358876)) (q (w 0x6e61e082950371 0x143c0dc811f11e1 0x4940bc810d0546 0x344172409d813a) (w 0x110c0fb81f1056a 0xe72068c31703e6 0xac2003c007012a 0x84a04ec15d013a)))) (q (q (q (w 0xe2424984d5000e 0x9b434340078706 0x4742d4410d8cb6 0x95440084e2824b) (w 0x7de2b988788373 0x1022151c37702e1 0xad63b581370fce 0x15641cec1130811)) (q (w 0x1aba1ecc23b05c6 0x8f439b44138942 0x4e424c88f1102e 0x19942e5876b0226) (w 0x10ee12883c110de 0x1c041d782e90ba5 0xad424c84e30b3a 0x17dc41d836b0876))) (q (q (w 0x143c04e83c1081a 0x10ee12884b30fee 0x1dac3ff848907b5 0x12cc04e886f0f22) (w 0xac22444678876 0x11ac06982e70826 0x5840ad83af0522 0xdac244824f0e02)) (q (w 0x138c1cc80b50b3a 0x128445282dd0dce 0x4dc15a84090932 0x10ec23383e51036) (w 0x12cc3fb809d0782 0x9b434e402b84a2 0x246a015c02b056b 0x1dac1b58499112a))))) (q (q (q (q (w 0xf0443788110f22 0x954446891a8827 0x167406785070e02 0x43608685ff0b4a) (w 0x1c04283859d0371 0x1a3c06781b98ada 0x254109443b8c16 0xe6c42f84970427)) (q (w 0x10ee284843a8893 0x182406781b91235 0x434224836b0876 0xf0420684131036) (w 0xac259809d04a2 0xdac24c889a821b 0x21bc2f487910ed6 0x13541ec84d08373))) (q (q (w 0xb741ce86bc87b3 0xdac1cd83990142 0x167428c87011236 0xe7624c84e30b4a) (w 0xd8c0dc881b07b2 0xf0432d85ff019e 0x6e601584b3013a 0x1f5c3c887ab0ed5)) (q (w 0x16b2209c3c110de 0x33c09f860b0c6a 0x152c1b184090e5e 0x13441ec841f05c6) (w 0x8ec3ed840886c7 0xf661cc885f05ba 0x12241d782e707b5 0x167438083d906d6)))) (q (q (q (w 0xf041b1849909c6 0x44c48e43639036 0xb8c050836b0812 0x13421ecc8450f9e) (w 0xd8c2fe83d9073a 0x4340dc84131036 0xac259809d0782 0x113c38588848057)) (q (w 0xae15a802a821b 0xebc17483db0ba5 0x1224271859d0e02 0x1dac1b583c10932) (w 0xfb418684b3013a 0x5e428787910706 0x172a015c2b50056 0xaa0dcc86f000e))) (q (q (w 0x1c1c47542b5852e 0xa8a1cec51306c7 0x135424784910496 0x17cc08685f08547) (w 0x1f5c20982710bd2 0x17431443d98782 0x1464084850f052a 0x224448d80cf0ada)) (q (w 0x1124373836b0142 0xf640a0881b0812 0xf0420682a30932 0xad4259802b04a2) (w 0x50420443d9813a 0x1dac268886f05c6 0x171c05385e28877 0x44c1b585e1123a)))))) (q (q (q (q (q (w 0x104c0dc879104e2 0xad412883c110de 0x1aba0dcc09d0966 0x39c4348045050a) (w 0xddc24480b7000a 0x229416e86e70732 0x6e40a0881b0812 0x9441ec843b0942)) (q (w 0xad4259802b013a 0x1434385891a8057 0x130432040458bfe 0x174c08680e78d4a) (w 0x110c0228891019e 0x12643c8836b0912 0x13042d840458ed6 0xc5c1868044821b))) (q (q (w 0xac0bc8007058a 0x27412883c1056a 0x1e0ae82b10966 0x111a015c1191249) (w 0x9ac38240458336 0x25424b409d8192 0x181208cc39b1076 0x6e6222865f1186)) (q (w 0x244a142c2bf0fd1 0x12cc15ac49d081a 0x1ea2209c00707b3 0x17842fe856d04d6) (w 0x10ee3eb891d0762 0x180c13587b50b19 0x42c21d865d0bd6 0x211420480a10226)))) (q (q (q (w 0x13441e083df05c6 0x10ee291823b093a 0x1ffc11381ab051d 0x94421d828502de) (w 0xe0c1b58523093a 0x1a6442187c28357 0x2014287443b8cbe 0x197a222c43b01ce)) (q (w 0x11140d6c1ad0ef2 0x34c079803d0306 0x93c0a9828b0452 0x2d4314810b01d6) (w 0x3ce1bb823b053a 0xac4050891d1121 0x109c42280f30372 0xdac0d583e706da))) (q (q (w 0x148c1e084130f9e 0x1274268841f0302 0x2162079c0070966 0x10ba0d5c6d70a06) (w 0xa1c206428b86ca 0xa8c12582e5050f 0x12cc24e85230302 0x1e003825101e6)) (q (w 0x1e92079c2470551 0x13042f142a38192 0x49c2f044138bde 0xae491802b0b92) (w 0x1dfa222c7870d01 0x138c24c84d50476 0x15b4380854f0b3a 0x19241748277075e))))) (q (q (q (q (w 0x193432a86590bca 0x1ee419044498c9e 0x15a428c855d071a 0x17417483af0ada) (w 0xa6c448850f0ba6 0xdac45385cb0226 0xac414c86290f22 0x44c3c8836b0892)) (q (w 0xf0400388a70b96 0x112643783f10966 0x17942fd87cb1065 0x18a4149864f0cb2) (w 0x112414a82970286 0x172c089879106d6 0xfc44378007114e 0x1114062823e8893))) (q (q (w 0x17a42e885ff0c66 0x1bfc46044458cb6 0x17e413b852888cf 0x1ba2234c5fd0c0e) (w 0x11a4242c05d018a 0x1832209c4450826 0x104c34085f5090a 0x1740b6871c8827)) (q (w 0x1a2c301863704ee 0x19cc34985eb0cba 0x73c0e286290826 0x34422381f3030a) (w 0xc5c3c887ff0756 0xe2c2e5811307ea 0xfc4259886f0892 0x34436a876a81a3)))) (q (q (q (w 0xe2c3ff83f5062e 0x21bc25984490f22 0x5b619a871e81a3 0xa0e2c8cb10e1) (w 0xebc4428025009a 0x15c42ad8701063a 0xe174833507fe 0x1eca012c1eb0209)) (q (w 0x1361cd839f06d6 0x16cc099816d0005 0xfb432881f303da 0x192c32482e90a86) (w 0xf04309864d0caa 0x17dc06880e9000e 0x18b2001c299081a 0x1c074c6530982))) (q (q (w 0x206c10387f282db 0xa6c0b641eb87ca 0x13428c89068757 0x22441d7805d0ada) (w 0x143c2e982e90fa6 0x7ac0bc83c10c52 0x10342fb80d10966 0x7ac0dc80030756)) (q (w 0x10342fb80d10966 0x3a2001c2b10756 0xc0f5c0070526 0xeae233862a8007) (w 0x21e21f8c0a70719 0x21cc1c644138dee 0x14642ae80a1063a 0x1742b68569009a))))))) (q (q (q (q (q (q (w 0x125a222c891075e 0xba4222836b038a 0xa64314829b0ba6 0x1c074850f081a) (w 0x105c48044458782 0x15c4433846f07fe 0x113c199872f0aba 0xebc07385690e02)) (q (w 0x5742e987d305d2 0xf0428782350536 0x11140bc800701d2 0x1c07482930006) (w 0xc340cb40038562 0x11643674007862e 0x31c2cc84d9027e 0x65e10384270dfa))) (q (q (w 0xaa411d86c710bd 0xbfc36283db0a8e 0x6140cc869d037e 0x4fc1318183109e) (w 0xf9408980f101da 0x36413e826281e3 0x15dc17f846b035e 0x13441cc848907b6)) (q (w 0x3c420482e305ba 0x65c14d862907ca 0x5b414c83e11036 0x71206cc0d10006) (w 0x5b414d80d90916 0x3660b682930966 0x1b140df805d1121 0x3dc08982a90a8e)))) (q (q (q (w 0x1a7411d82290a1e 0x7f400684a109aa 0x10a40c2825d04c2 0x65422381cf0536) (w 0xc5c18881f308fa 0xfb40038629061a 0x1e44244876a800f 0x12cc06880070886)) (q (w 0xfb40b6830d062e 0xc06c81790716 0x79c395400383d6 0x1154145400780a2) (w 0x34624e8180801b 0x12aa06cc3d90005 0x39413140f185ca 0x42c43580b7087e))) (q (q (w 0xddc24584090566 0x13443e782e3108a 0x3ac24e816d07be 0x39600184b301b2) (w 0xb92085c42908f9 0x5bc13d827f0302 0x5b407282850716 0x12cc06c80eb093a)) (q (w 0x3660b682930006 0x117c0d581010c15 0x60c427885b0876 0x211404080a10692) (w 0xa6c06080ed01de 0x834464862904c6 0x117421f82e50532 0x11341e082b501d6))))) (q (q (q (q (w 0x107c291823b0856 0x134421383e706be 0xa4c140836d093a 0xfac1f483e70faa) (w 0xc0b684b301b2 0x2063c484ec8007 0x2ae05480ab0bf1 0x36622c88ed0901)) (q (w 0xe0c26a87690925 0x9c432940e5893e 0x1af445740eb8bde 0x7cc1fa40ed8206) (w 0x14408340ef9102 0x5b602781068203 0x60e11b82330e75 0x155a0cac7b9063d))) (q (q (w 0x93a0cbc3a70752 0x1ad408241998456 0x7ae297831e8357 0x7f61be838f0575) (w 0x161c1ff830908e5 0x1f8a106c3390ae2 0x8a626c84d5084e 0x41211bc8450859)) (q (w 0x1b64083425d8186 0x4c0b981a084c3 0x7040df80850052 0x14642988107020a) (w 0xa427f41738436 0x7040df80850026 0x1444362838d020a 0x109c241401380ba)))) (q (q (q (w 0x5de0bb82b8810b 0x153c1548173054d 0xf406980f482e7 0x70c0b5814a8343) (w 0x75c383852d0f3a 0x22dc289851503a6 0x52e0c5804f11a2 0xed20b5c23d0549)) (q (w 0x2cc30c426385ce 0x31413c427b816a 0x1fe426c4279819e 0x906123824084fb) (w 0x1342140c137080d 0x129c3c442858f9e 0x1014196831c8517 0x9428a83c10aba))) (q (q (w 0x22012c2e9020a 0x1fe425480110972 0x11f426c84d108c6 0x10a445540118e4a) (w 0x10a423c42b38022 0x21ac23f42b58022 0xacc15a84f30573 0xad625c86668567)) (q (w 0x5ba15dc6a901d1 0x239c072836d07be 0x135411383d508fe 0x109c21482b30952) (w 0x1e9415a40118022 0x9e41ff86490ae2 0x19742f3865f04fe 0x13742fe885d0cc2)))))) (q (q (q (q (q (w 0x1a6a072c2650692 0x17b432882a30972 0xffc26586890d2a 0xa942a3854d0dee) (w 0x129c132834901ca 0xd34196874f0f76 0x441aa8351068e 0x11dc27384d081cb)) (q (w 0x186c37d82a482df 0xcb4072828d10ba 0xd541a4816f04ca 0x1d3a072c01106a2) (w 0x44072823b1146 0xd94145874e81cb 0x11dc435416f869a 0x3940b742798e4a))) (q (q (w 0x220c3a740e58022 0x193a072c01101ca 0x89c26a40ed81da 0x3b2145c4a904ff) (w 0x9e423f40ed8d22 0x39600880e50516 0xf04040c6e50101 0x136a072c01101ca)) (q (w 0x2213cc42910ee 0x9e413f881f0982 0x148a13fc4eb09d2 0x5942758279049e) (w 0x5bc23f84e904fe 0x143c008c0110102 0x5be08e823e8103 0x18a211fc3550901)))) (q (q (q (w 0xf0c1fe42798532 0x58c0b281fe84ff 0x13440cc84d883ff 0xa2e1a083fe8333) (w 0x18ba10cc1650431 0xdd423f428d922a 0x6f60ed81bc8547 0xc40d784410339)) (q (w 0x140c3ca419d839a 0xca400f819c835f 0x1a445c823f064e 0xa9a00fc35503da) (w 0x1dc4082419d8356 0x23020d5c04f0682 0xbdc35941af835e 0xad611e88548567))) (q (q (w 0x5b216ec05d0641 0x1d2c1df416d8242 0x1aec35c42ff877a 0x47c2ec430983ce) (w 0xb72186c6070d2a 0x1f1a16ec38d0e4e 0xe4a18ec6070d92 0x21b440e431f8786)) (q (w 0xc2c194434189a2 0x1e3c2a4430b8656 0xd7e24e848e8693 0x682040c4610101) (w 0x47415a41a1826a 0xd96160890a856b 0x6420abc12302ad 0x26c1cd41918292))))) (q (q (q (q (w 0xe2e19b85c28137 0x1a0d5c1dd0355 0x25404d40078242 0xe2e029838a8137) (w 0x67602781d90339 0xe3e278831710d5 0x124a1c9c6d100c9 0x165c1d843bd8426)) (q (w 0xd261a482a687ab 0xe76136839d0db9 0xf662ea80a70c6d 0x125a086c10d0b79) (w 0x125a04dc3770136 0x1e6a1edc3770422 0x15620dbc8e7036e 0xdac3e243df8466))) (q (q (w 0xf96300839887c3 0xf9e22187e50895 0xfa614e81db0c51 0x5c206dc2fd01b5) (w 0x124c216809902c6 0xbfc1b8838909ae 0x26617b83d7058a 0xdd43aa88fd0735)) (q (w 0x1e7c223878d0062 0xbdc04c83170622 0x42e22b810a8133 0x125a0b1c4a110ad) (w 0xeec41b809302a6 0xdd43c582fd0736 0xcc446942ff918e 0x103218bc3fd0802)))) (q (q (q (w 0x80c41e833185fe 0xdd41dd80c104aa 0x25444f81508713 0x3043aa876f05fa) (w 0x124c206820304aa 0xf042718499091e 0x167c38383750712 0xfb613689108713)) (q (w 0x94c014819f0321 0x40c8402984aa 0x24243ae40018936 0x95a0c8c2c90e9e) (w 0x18a20cfc4e50ea2 0x11ec21641c98392 0x5ec007425385c6 0x3143eb85e4801f))) (q (q (w 0xc221fac4d30c9e 0x23d431b43098242 0x10ee06880f08857 0x1f8421fc2c90fbd) (w 0xc640408329064e 0x110e3aa80028883 0xc1618283070869 0x216162874f0109)) (q (w 0xdc4249825f09a9 0xd343a787d1093e 0x89c078425f85ee 0x3c6473852301a2) (w 0x13520b7c0cf02dd 0x49c2f6422791f2 0x3c60db80f0860f 0x116421ac17b0011)))))))) (q (q (q (q (q (q (q (w 0xafc06388630c46 0x128426c82c1040e 0xfee1fd842709a2 0xd9c16783110771) (w 0x3e2167c8bd06ea 0x2c01e809f045a 0x3ec1eb86ca81f3 0x3ee16086df06e2)) (q (w 0x8b60ec804f02e5 0xd9e35582770bdd 0x1af21c7c49d071d 0x1d221dcc5590d6a) (w 0x1d3c18044458032 0xbec01884468603 0x25c049858a8893 0xe1417a83248897))) (q (q (w 0xea1c2c3990452 0x1d6417a803f0062 0x294124403b80c2 0x126c27e853b0962) (w 0x21c10b81590a36 0x99c26180b0807f 0x13d427c84fb0a16 0x78c318860f0c76)) (q (w 0x147c259406183be 0x2b42648815029a 0x734319854700c2 0x11c028804b0a7a) (w 0x63c01f877b04aa 0x18a426e8431030a 0x183c31d826d033a 0x78c0e780a10c62)))) (q (q (q (w 0x28c2e640ad83be 0x414024804b00c2 0x150429e85050a8e 0x12613680ad04ae) (w 0x142c10484bb0161 0x13f427c82450a6a 0x12c0438217007e 0x144429e810504aa)) (q (w 0x1d342a3818f0312 0x18ec1368049054e 0xc9a01fc6310c1e 0x1d3c1b582b104c6) (w 0x11fc30f8497107a 0x80c26184c9081a 0x11c426385208093 0x1384243838103ce))) (q (q (w 0x124320844f0c56 0x9543198047010e 0x167c39786b9020a 0x152c288853d0e02) (w 0x10c412885470a92 0xfc320404984da 0x12438b82a503ce 0x10cc270403f84da)) (q (w 0xac424883b50932 0x11fc206867d107e 0x824041808d0862 0x78c27d853311f6) (w 0xa940c48203042e 0x151c12b82550e2e 0x144438387210b3e 0x183c01f81030a26))))) (q (q (q (q (w 0xfe13682510c76 0xfc47481830205 0x9b4474403f84da 0x12e09488f08093) (w 0x120c2a281b5001d 0x46420680db018e 0x217c268822b113e 0x3e1ba83d7084e)) (q (w 0x1861e683d107f5 0xafc16086f907ed 0x43c01780e2810f 0x1e44445858b0896) (w 0x4642068061010e 0x94400783750ede 0x11fc33e84b30982 0x1e4412f840c801f))) (q (q (w 0xdd400788bd0232 0x12cc128847f0cfa 0x1861de84d4801f 0x21e1cd874f093e) (w 0x7cc266810b0351 0x18424f84a1058a 0x18a40958660815b 0x73c26081e903e2)) (q (w 0x135410984948163 0x2405881f281c7 0x38c24f84a1058a 0x174c20687810852) (w 0x20416486ab015a 0x21c18c83990736 0x12cc260800f0006 0x21e33e847f04a2)))) (q (q (q (w 0x18a448d88890575 0x11c035806d0c0e 0x1ffc0f98327039e 0x64401882c5099a) (w 0xdbc3a786cd0a8a 0xc043836b06ee 0x19f41e0800f0562 0x3e260825108fe)) (q (w 0x181c31481230295 0xac4035806d0ba6 0xc9c0868695099a 0xec2028031118e) (w 0x11fc33e834705ea 0x3c260869f0cde 0x1841cd40238046 0xb14018c36f093e))) (q (q (w 0x21e17d875d00db 0xdbc24f80e30735 0x204043840d0fea 0x94423f867d0046) (w 0x1512011c3190966 0x1d3c16286cd100e 0x71c0cd40878062 0xbcc22b80d90902)) (q (w 0x1512056c347099a 0x10341a3878d0136 0x8c2608087015a 0x12cc23f867d04a2) (w 0x2425082268137 0xc3c21484810162 0x1f64355809b0d7e 0x3c1a382bf0586)))))) (q (q (q (q (q (w 0x21c056840d0ba6 0x94425980230982 0x10d2011c47f0cfa 0xa1426c84830942) (w 0x10a413e40878f9e 0xe9c1d482bc8137 0x1cdc2a686f707fa 0x23c449583a10606)) (q (w 0x109c11d826d058a 0x237c26884d50cc2 0x26c00482150942 0xdd41b782b10786) (w 0x8c33784b7010e 0x1aac33e84050d2a 0x3c25e847f01e2 0x24aa043c4c10966))) (q (q (w 0x38e18680b1852e 0x3c202810b8d2a 0x1efc39b41298982 0xa84136823d049e) (w 0x6dc355816102ca 0x11fc259800f010e 0x4ae47881290982 0x4ac0a5c2970cc1)) (q (w 0x1aac20286950786 0x12cc0078087036e 0x462095c4c108fe 0x11fc33e83750662) (w 0xac20a6c00f04a2 0x362095c14d0256 0x22a42d085d305ce 0xf0c0958607014e)))) (q (q (q (w 0x4a4478814d0562 0x1a5404381b70d56 0x3c259847f080a 0x21e26080230cf2) (w 0x4a6103835d114d 0x572095c2c1114d 0x33c0ab83c301e2 0x4a434a8679001e)) (q (w 0x8c095835b021a 0x21c33e847f0966 0x245c3c8414d8982 0x18a4423866082af) (w 0x15e42a7829d052e 0x1aac1e180b107fe 0x1a54196800f01e2 0x4ac1ad810d0252))) (q (q (w 0x19f423f84b30046 0x13040a68607010e 0x52c136816a801f 0xac20a6c5790a9e) (w 0x4ac1ad800f059e 0x19f401180870252 0xb9c2ba400f88fe 0x35c186844310f2)) (q (w 0xfdc06d85450fee 0xb1c1e082bf0e4a 0x227c17f87910f9e 0x464199840d0d62) (w 0x3c07382510cf2 0x11fc33e83750966 0x1512011c4c10d2a 0x162c22583110eb2))))) (q (q (q (q (w 0x202c20682c50d96 0xdd43b7889f0232 0x19f41288023010f 0x1b2a011c4c108fe) (w 0x124c20682130132 0x1f8409587f10ede 0x94401182c1093e 0x19f41ba84b3001e)) (q (w 0x4ec472402388fe 0x15441c486610a26 0xf4c08985ef01d6 0xbfc204823b0782) (w 0x10340ab885f0d56 0xb140508499093a 0xe6c0308119010e 0xdd401183cf06ca))) (q (q (w 0x3c128847f0cfa 0x1ec2011c4c10966 0x9442f780eb078e 0x1984003860680c3) (w 0x126403088db0502 0xb8c11d80a109a2 0x3c07388a50dce 0x3c435586790562)) (q (w 0xd64086815706d6 0x4ac0118003080a 0x130433e847f0966 0x23c4136816e800f) (w 0x236c09b86610c0e 0x1c3b5849900c2 0x1014203815706d6 0x3c435582b1001e)))) (q (q (q (w 0x11fc33e80230006 0x21e2003c4c10966 0x138c2d186f71256 0x39c260866104da) (w 0x8c15883c3001e 0x15c4186887880c3 0xf0c303891b0e02 0x126403040878d2a)) (q (w 0x3c0738087052e 0x3c435586790562 0x1a5433e80230006 0x12cc23f84c1000e) (w 0x4bc0a6887880c3 0x23c404f81a1021a 0x3c07387f70a8a 0x1a541e1812b0cf2))) (q (q (w 0x3c435582b1000e 0x128426080230006 0x1841b5878b0966 0x238a043c47f0cfa) (w 0x2840438607061a 0xac4030836b0736 0x8c00180f10d56 0xccc259847f0cfa)) (q (w 0x3c07380070d2a 0x104a030c4c10cf2 0x3ac27185a30096 0x94424c80610bde) (w 0xf0c33c800f01ce 0x1aac15880070d2a 0x19f4011800301e2 0x12e26084b308fe))))))) (q (q (q (q (q (q (w 0x18626080070215 0x18ac0f2822f0051 0x1914152821d1182 0x1a7c00780e704da) (w 0x8c15883c30982 0x21e14b86068053 0x13443e7836b1236 0x1c042cf80290cc2)) (q (w 0x15c42b9854f0a0e 0x12c03088790af2 0x1c34a83330786 0x3c07380f10d56) (w 0xc26086790562 0x19f423f84b30046 0x12441bb87fa800f 0x181a025c49d06be))) (q (q (w 0x11041b5891d021e 0x10341cc80618142 0xf0416f884505c6 0x3c4392876b044e) (w 0x130400782510cfa 0x127400380230562 0xc3204cc4b308fe 0xb8c2068441021e)) (q (w 0x1c943b58227108a 0x94433e83f90132 0x127400384c1001e 0x103204cc4b308fe) (w 0x19a41e083e500c2 0x1dac07882270226 0x1a541b283450e1a 0x11fc33e849d0132)))) (q (q (q (w 0x1304259800f04a2 0x18600380230562 0x1242a483df0d79 0x181c48080cf06c6) (w 0x9b401182b108fe 0x130403086ab0cc2 0x1b3417d814e8133 0x201c171840d0b26)) (q (w 0x1dac113818109a2 0x3c128847f0cfa 0x27e03080070966 0x21c06bc0a70d79) (w 0x23c43e68606810f 0x50409d85ef10ca 0x153c28c85590cc2 0x44c11d84df0b4a))) (q (q (w 0x202420484d90782 0x18435580070046 0x27c24f84990982 0x23c2085c47f0966) (w 0xac42ac8661010e 0x130403086ab0046 0x12cc26c80e30476 0x137c2d285190a9e)) (q (w 0xac408586950786 0x1aac04f84990046 0x1c2043c4c100c2 0xd0414a82af01ee) (w 0x99413680eb0cc2 0x111c023818511ba 0x23c17980cf064e 0xb1430380a10126))))) (q (q (q (q (w 0xddc40387f70736 0x174c22486cd0a8a 0x19f4043844d089e 0xac400780e704a2) (w 0x18435580070046 0x12cc04f849f0982 0x584022407188fe 0x201c162842d05e6)) (q (w 0x112414a86cd0a8a 0x19f4226844f0ba6 0x1c00780e704a2 0x127c26080610d56) (w 0x27c259807108fe 0x4240238378808b 0x217c050840d058a 0x246c1b5839b0232))) (q (q (w 0x167436485190e02 0x11426f87990b4a 0x19f43038099019e 0x1c00780e704a2) (w 0x107c23f849f0932 0x27c2598071099e 0x1aac01182b10786 0xa5c043c4c100c2)) (q (w 0x39c1f4873c811f 0x1b342a240998966 0x26422785d30fda 0x1fdc047866104da) (w 0x39c23f867d010e 0x1843558007001e 0x12cc03884cf0982 0x79c1a44071813e)))) (q (q (q (w 0x198408680eb10ca 0x4ec09c813702e2 0x3c07382510fee 0x18435580230562) (w 0x127c40483c10942 0x1a542048113000e 0x27c25984c100e2 0x1af2043c47f0cfa)) (q (w 0x9b402487370466 0x126426080610d56 0x8c15880cf013e 0x169428c80d68093) (w 0x198402284df11e2 0x44c04386070092 0x1a5440484090782 0x1c01182b100e2))) (q (q (w 0x126426080610d56 0x11fc259809f093e 0x1c041b5891a808b 0xffc05085710736) (w 0x181c0678123063a 0x434196800f0cfa 0xd1434a83c30da2 0x12cc04f849f008a)) (q (w 0x8c158800708fe 0x3e26080610d56 0x141c2cf80290295 0xffc2bc85730a9e) (w 0xd1434a83c3065a 0x12cc04f849f008a 0x8c158800708fe 0x3c26080610d56)))))) (q (q (q (q (w 0xd1434a800f0162 0x127c00384c1008a 0x1e23f84b3013e 0x15f2007c04b11cd) (w 0x153c4704023827e 0xecc226856d0902 0x9b41e3873f0192 0x22041b781568053)) (q (w 0x642022c553080a 0x6c16540498582 0x654080401b816e 0xa1c113404b80a2) (w 0x18646f849d0876 0x682038c36f08fd 0xe3c23f408781f2 0x266001847e811f))) (q (q (w 0x1b4416282c900cd 0x27e06d847e80cf 0x11fa058c83d08fd 0x14431940d786c6) (w 0x29c47840518b62 0x45c3be825c81b7 0xc9a071c04f0186 0x125c23f40eb86a2)) (q (w 0x3e6252828281ef 0xe00188bb0799 0x16b2080c6f308fd 0x4842e44109824a) (w 0x166a084c109025a 0x83c23f410b819e 0x466250847e822f 0x11fa090c48f08fd)))) (q (q (w 0x1b8423f41258926 0x4e624e847e825f 0x11fa09fc4a308fd 0xdcc23f414b86e2) (w 0x5861bb847e829b 0x11fa0b2c49f08fd 0x1d5423f416b8422 0x6063b9847e82df)) (w 0x11fa0c1c4af08fd 0x1898f36 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,8966167082245910356174),(3,483383),(4,98967590600806),(6,9335169526511544369340),(7,76473745663672971687551162),(8,1139547611097325760),(9,8377647825138995449960361045000223),(10,62871522110316105037914252),(13,64987437582176615702651026),(15,1085481322133446801),(16,15637487750),(17,15100780689),(18,557105359801759038414996586510),(19,454634856505781752285016908601761049657410),(20,4888575735318684794046332956573725),(21,105563720744993),(24,1121529912308179130),(26,1094495120404078731),(28,9335169526510000931016),(29,936862535705043083),(31,309517350985362219609727647761),(34,1094507215703474391),(36,1085485721589457035),(37,827030392371196752716760342545),(38,64985297241889629805297678),(40,927820691699654671),(42,122406174417886809864421391),(48,1139547611231428794),(50,968388282986668167),(51,7933054828629254725777),(54,9187573041627999568058),(56,14430150867),(57,34564106502593652944883161886815764614),(62,111527207249060129654824974),(64,139104932995150),(66,9187564032779678744752),(67,544757696257681158551681245323),(69,106394327000142494650777632),(71,139104932700348),(72,66498742345067554189582476),(76,121510666363086),(77,136905372598441),(78,27808651491859996669722653),(79,1058466323385000075),(84,14361550871),(85,14362591255),(86,8892389103253648261258),(88,124259512541362),(92,14362591383),(94,118211594018951),(99,1121528814205796553),(104,139104933011625),(107,126035128817742714512039967),(108,1085496716772851885),(109,3691241495),(111,1094495119531794579),(113,18136064221712409658892305),(114,9335174030109292626078),(115,1966192),(116,1523770),(117,1085491219147604110),(118,86446239720617418101612566),(119,76171218979794943164678300),(120,139104933011676),(121,1441288224562872352),(123,15168323762),(124,9335147007963584536757),(125,4929207431702367910972120286478471),(128,139104932741298),(132,86871082803233),(133,94905288935630121780789279),(134,1179664),(139,12148170899),(140,16712114357),(144,16376414418),(146,16376283314),(148,8966203111042526617806),(149,133605092925646),(151,102816350814342),(156,16980582645),(159,16980549845),(165,14698586323),(166,14295916691),(167,9298240006262598221958),(168,98416089710726),(169,124804368777350),(171,118211594559694),(172,14905419600110310195234),(173,92918531571846),(174,2064508),(175,99515601338502),(176,14430134419),(177,136905506963637),(178,16712114389),(179,11585118278274758623261),(180,2089335797133173826439968242941962),(181,12550824083),(182,10551830369978246414353),(183,120410953302170),(184,102266662445202),(185,71946493676246668789299004826024402958),(186,1621361843598065703),(187,297137347494716231541116469282),(188,1135030266232520905),(191,136904768487561),(192,124259512524954),(193,1135043460707549394),(196,139104932954332),(201,10994736881380184383498),(203,123314123386405014953541657),(204,136904768487592),(206,19647258389713345988214801),(207,37782916774041237999403034),(211,517249969260297448407461202620828797698114),(213,279807093454505574191325200401),(214,123158188392481),(215,279807093454649707523289243680),(217,12953460790),(220,123158188507169),(222,11142342363015744405542),(226,118211594313886),(227,71335294263840300300902575),(228,11879440430),(245,1364634672860545038),(247,869293696008462390),(251,15348200029416728420384),(254,34458075608697675058839570),(255,1080969475833340078),(256,123709756276893),(258,1121528812594897041),(261,11289920815357093109778),(262,15200626076826045120544),(268,9335174029561348718773),(271,517249969341432039186687935647780430217282),(274,1094498968963571893),(276,1121528812528042168),(278,8782530966338704681682979587874833),(280,23878388113937700028153887),(282,1835104),(283,1080992018103337110),(287,1085497266461343889),(288,16644571193),(291,16643530809),(297,128107131838632),(303,75264598474127206478651599),(304,14508844018487257410486286),(316,1531950),(317,7932964730244871307328),(319,12987070831177367224352),(322,1121530462063968462),(324,132506252337312),(325,12987016787981905428497),(326,111230030769548350676860982),(337,14698602707),(341,5111761502066994175337067939487770),(342,927828388281180175),(344,1785946),(345,1058466322848489614),(346,2398324453952106733582),(348,139104932954300),(357,936862535436583047),(366,23879015370789649801011222),(370,124806650757288),(374,20771479611373918284407259527203119136),(375,13282196222757367775272),(376,986405980098650317),(384,74962293200712710636560582),(386,1630361895557537869),(387,8264843959344669401113),(388,34155069282443883503108113),(389,113813212414094),(393,12987016787981637378080),(395,8276094665860160089353458796740640),(399,37782510941182860168790047),(401,8302003220902328230038),(402,1085484072322023622),(418,123709286916303),(421,5387070839943407804471),(425,1013423729169260689),(427,309517351944682983435171766286),(428,123709286916241),(429,132505379938449),(431,1139547611231699154),(432,123155906691105),(434,136905507078357),(435,1134992874849968189),(436,34155991763780352531103776),(438,139103053611165),(444,1058459725644046478),(447,86441553765684210439553055),(450,616568195162869804197345689739),(453,4169432591649756012561),(454,10551893420373096783894),(457,968390482009923719),(458,2398346971400487747601),(462,601676641603635984366515249166),(465,12987070831177098764368),(469,309519165923766780676683456544),(476,309512515282083774287235506198),(486,123709890977992),(490,27808651527870649867649038),(491,121510733349021),(492,119852807479319),(493,1094498968694907027),(496,12766097227253968789533),(497,1032515441575152628214060523546),(499,1058470170803470504),(502,75264192123261402676158496),(504,86441110935733452277014553),(505,3023201),(506,8043618172539943247899),(517,1581102),(518,1917155),(530,13724918087124272185396),(533,981886976972283931),(535,1117025214578426056),(541,1139547611231322284),(543,8670938105125499658439),(544,76473745627638126549262478),(546,114363102060679),(548,1062978718636040331),(549,1058466322848080019),(553,11142306355109513519118),(557,1139539912234213546),(560,139104932995265),(562,9187564032779745624237),(575,242),(581,136905506840755),(582,1002758937318736161087940681743),(601,248),(602,2031830),(612,1753174),(614,1085496716705767594),(635,963884133267914886),(639,15089733908562725388294),(640,15089887040847405711394),(647,1687630),(648,3383583),(654,11585037196439035723823),(657,139104933011640),(658,940931153109499728499986358304),(662,3481903),(664,3547439),(668,3383607),(670,3383611),(671,132506251952273),(674,80273610948710),(679,3547457),(683,15052993570294320398402),(684,11806479192865622130720),(685,3383631),(686,3481935),(687,1292586425543950368),(689,3514715),(693,1058466323049701515),(695,1302574),(698,1589814654229102662),(702,123705796829329),(703,34156139382775536758947882),(704,3416427),(705,2974043),(706,1445724207648178236),(709,1058466323049865370),(710,10551803340134145040406),(719,3416445),(720,27808651491856696322809878),(723,3383659),(727,864786795631353905),(741,9298172442926768193692),(745,1917034),(750,1085466478256726161),(776,80273610948662),(778,837749804301860922),(783,1094498968695120058),(787,12322934001327489499206),(788,1425454),(802,309514329630138468605683433504),(811,309514329630174494103362068497),(820,118211393167510),(830,214),(831,16913186940),(833,7708172341677700124820318760296474),(834,10551947470165694996494),(846,1572928),(851,1053944571010342955),(855,56826155070416369027793036),(856,133605361377478),(858,2629919),(862,10551947470165694996502),(864,1589806406348177440),(865,1292568830941724704),(866,3383599),(870,118211460325511),(872,116562259992721),(873,954876934080757899),(875,11806425149669892284448),(881,2170465435547780508135207559380998),(884,14508844018487257410519054),(885,123617277192009961460531234),(886,139104596893867),(888,1139543212648366288),(890,19647258394216945615552526),(891,3514721),(892,9335137998014275797193),(896,3383643),(897,1589821252104241226),(899,3416379),(903,34154552733070276633559054),(906,12885614656),(907,11806479192865622065184),(909,1139547611231699122),(912,3416411),(913,968388282987126926),(914,139104933011688),(917,19647110820264355939139598),(918,23878056036510077672480790),(919,3481969),(921,11806208971939372072977),(922,19647110820272602746191886),(923,37783211921949166198521888),(927,4612172457219889520669),(929,11142315338119445266446),(931,72543814313632103021019278),(935,132505379938511),(937,1058466322848465038),(939,13577366650333239574576),(941,123709018071191),(943,120410617782426),(944,968389382498762887),(946,123709823377559),(947,16710967353),(949,136905574187208),(950,117661905379462),(951,133605361377430),(954,648548036309671951),(955,783705503623798799),(958,1292566082363932698),(959,11806479192865420607517),(961,13356005721448725102666),(962,12765709902292852490266),(967,1032515441575152628765896966170),(968,118211594535112),(969,8670956120623587909832),(971,15906644173),(977,96718234826095207838384153),(979,10588994112040552849437),(982,1121528812259319953),(987,73450582456301171074187318),(990,14429634643),(992,2398328957001978265617),(995,29319845686869884500394006),(996,1139544311555875029),(999,128107534762190),(1006,1085497818096500936),(1013,113808983597131),(1014,1058460275534192779),(1015,1121529913046376658),(1016,1121529913046393045),(1018,76171514199766512648708300),(1019,133605092483219),(1023,121510196502728),(1027,1094492920844198035),(1028,123709823811791),(1029,1094495120404373705),(1031,136345952133174),(1033,14020088505352482938909),(1034,118211392749703),(1036,122407096840658888262115334),(1037,123709890822301),(1038,123709018407069),(1039,98967590600758),(1040,11744493598),(1041,5111523776171343925250159546908719),(1042,4295409694),(1043,12952453150),(1044,932325396946477110),(1045,86865781137438),(1046,14362534027),(1048,7674777865008324853814),(1050,309519165923766777377276010522),(1051,98416425255046),(1052,7084252339176946802713),(1055,8966135553749580988562),(1058,128107534688406),(1060,1013431426086076573),(1061,936862535705018507),(1062,1058463574068936843),(1071,1121514518809747640),(1073,1085495068646342832),(1080,118211594141842),(1082,15237573604870793191453),(1084,12987016787981905813536),(1087,1058460275534078091),(1091,1085491220086784157),(1096,1294366),(1099,1080977166776803382),(1100,279807093454708262015361998880),(1101,37783211917454912755327005),(1102,1099011914909573335),(1103,133605361377415),(1104,1012654900665982928595003260938),(1106,136903225057464),(1112,80273610948663),(1113,225322920576877649162462814222),(1115,264946673646399610962649014289),(1118,1094495120404390089),(1119,1094502817254269082),(1120,11806425149670160719904),(1122,11806208974138932191257),(1123,1094495670428688586),(1127,10551749296938616569873),(1131,106390084321065885076029457),(1132,1058466322915647623),(1137,309514329630138465305336471574),(1139,1139547611231649980),(1144,24),(1147,9335174031210683146397),(1149,115),(1151,1139544310817661106),(1154,1085496716705276043),(1158,8966131047950527881366),(1166,27808651527885493341773846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x11fa0c7c7c908fd 0x1ac423f41918fe2 0x37e06f847e832b 0x11fa0cdc80708fd) (w 0x20fc23f41a19016 0x6d6112847e8353 0x11fa0dbc7b708fd 0x227c23f41cd8e36)) (q (w 0x78e44e847e83bf 0x11fa0f4c61f08fd 0x22fc23f4035806a 0x7ce45e847e83e3) (w 0x11fa103c76f08fd 0x148c23f420991ce 0x8463c7847e841f 0x11fa109c36508fd))) (q (q (w 0x243423f421591fe 0x896463847e843b 0x11fa113c8f708fd 0x122c23f422b8fee) (w 0x8ce1af847e845f 0x11fa124c72508fd 0x1fbc23f424f87c6 0x95e21d847e84ab)) (q (w 0x11fa0b1c16308fd 0x97c23f40d181a2 0x97e1ed847e84bb 0x11fa131c39d08fd) (w 0x4a423f400f801e 0x3c6078847e8253 0x11fa018c03108fd 0x3ec23f412b8256)))) (q (q (q (w 0x116022847e81f7 0x11fa030c06108fd 0x3e423f406d80da 0xe001847e81f3) (w 0x18b2133c5830871 0xada13ec2710536 0x4dc10042818366 0x47c09888248403)) (q (w 0x49c08a8824823f 0xa4208ac5cd0bc6 0x44c2be41278362 0x4b44124115822a) (w 0x173408a85b10236 0x4b64438406822b 0x173408a811f0c71 0x47e4108624822b))) (q (q (w 0x21240d8c0990cf9 0x4de09b8201080e 0x12e288855b0095 0x113c38b826d0b09) (w 0x45424c81390c8e 0x6c61e981b08403 0x2620bdc17b0331 0xa0e33e804507a6)) (q (w 0x26e04d84270331 0x6c2143c351103a 0x151a0d8c4071092 0xa1c14142918096) (w 0xa0e0d881410966 0x12cc14182131011 0x19a40cd801a850f 0xa1c40d84030cfa))))) (q (q (q (q (w 0x3ca00dc1b1026e 0x4dc2fc81150522 0x6c40a0862f03ce 0x190400d8633066e) (w 0x3ce01185b10506 0x161c15487670519 0x454079804b0a8e 0x18bc0f381370bf2)) (q (w 0x18cc19b81b10282 0x16c414186410036 0xc1a00dc67d0046 0x20e432f404b8262) (w 0x81a025c8f10096 0x3ce0d480b1012a 0x19042d885dd00f5 0xffa03dc333066a))) (q (q (w 0x1ee08a807b0aea 0x4ec13e87370c5d 0x1364204823b10e2 0xf442f186470306) (w 0xb403d86390036 0xb1c17086330066 0x77c0ca81a10c22 0xb141e082e703e6)) (q (w 0x6041dd816f0ebe 0x6d4151811503e2 0x2c40b581e30932 0x77c0db407b81e6) (w 0x1ee03d80f301c2 0x77c3088093040d 0xa8c11283bb006e 0xcb43e385f88263)))) (q (q (q (w 0x304308883101ba 0x103431c858b0896 0xa8c08a81a1079a 0x77c09883c100f6) (w 0x18e209bc2070142 0x191c1e886f10116 0x14442cf85711026 0x111c2c6844d0a26)) (q (w 0xd431685f90bc6 0x18442b580dd013e 0xf0408a83b70126 0x81c05081df0262) (w 0x4dc0ab87cf0c66 0x13fc0cb40358546 0xff4197805b00ae 0x15742b8831b0642))) (q (q (w 0x69a02bc5150a22 0xffc1fe8879074e 0x190202dc5710b3a 0x156c31384b3018e) (w 0x178c1ee864700b6 0x189414c862d0b1a 0x183c31d8057071a 0x4c41e081150c62)) (q (w 0x55c21880a1058e 0x65416882d50c66 0x20c21e82e7026e 0x54c05985f90b9a) (w 0x20dc092849900f6 0x81c01a816f05fa 0x163202bc2a303be 0x189414c862d0f4e)))))) (q (q (q (q (q (w 0xf442f1864705ba 0x126402b86390036 0x20dc05981250bf2 0x5bc17382fd02a6) (w 0x1ec1518115006a 0xb1c0ef81310782 0x18cc10380a1032a 0x103403d4035826e)) (q (w 0x15e0548035806a 0x153c02dc59d0a49 0x22e0d1819280f7 0xffa049c3c110f1) (w 0x1b4c19240a98e06 0xdc07a40498092 0xb9c054402d805a 0x74222832b065a))) (q (q (w 0xe4c05b40378032 0x2a605c8071012e 0x12ca01bc3c3006d 0xdc0ae40b38492) (w 0xdac11a80b30562 0xb1417180a906c2 0x1c41cb80190616 0x25c05b80b90d9a)) (q (w 0x1daa01bc0b90546 0x1c07440a98272 0x31e45886108167 0x6604b8019016d) (w 0x6419480710689 0x6601b80b9072e 0xde1a283830eca 0xde01b875b0031)))) (q (q (q (w 0x8d2024c0710091 0xcc45840b7806e 0x1c43a740338652 0x25c05a83970066) (w 0x191a019c67d0032 0x10041e1880f0102 0x2e62b186f7075e 0x2e42a687330add)) (q (w 0x18dc19683550b62 0x184403582f90652 0xdac18c80b5072e 0x19f41738019012e) (w 0x8a2019c0b70066 0x2ec037801d0616 0x1842037c019012e 0xe5c26a83850696))) (q (q (w 0x8ec120806f016a 0xce00c80970066 0x641cb804904f5 0x31a019c67d0066) (w 0x12600c80b5012e 0x5743ab83f311ad 0xb8c08685af0492 0xca4259832d0da2)) (q (w 0x39c03882c5053a 0xbec17a85d30562 0xe5c024806b05f2 0x19f401980b70032) (w 0x19f2019c019052e 0xe5c3b640498546 0x43c195401d803a 0x7600c8033003a))))) (q (q (q (q (w 0x7408a80971161 0xcc05a867c8067 0xe1c01640338032 0x12c1a780670ffe) (w 0xca41858297035a 0xdc41683970656 0xcc035801d0226 0x238c32340198032)) (q (w 0x45431c86370c5a 0x1bac152401d8bf2 0xe6c05087c6805b 0xde260866e8067) (w 0xca025c14b04a9 0x1012019c3c1065a 0xdc31840678132 0xdc05188a0806f))) (q (q (w 0x25e1ac840480df 0x120205bc09901e1 0x1b0c08240b986b6 0xfc435a88c48177) (w 0xd5403240dd823a 0x43e3be810281eb 0x173c2da811b0bf9 0x1b0414541098212)) (q (w 0x1234081411b8266 0x21fa08ec037020e 0xdc37141318da2 0x4de01b85568267) (w 0x9a09dc037043d 0xdc40c4027806e 0x52e01b81688283 0x1520a9c03705d9)))) (q (q (q (w 0xdc0d34055806e 0x5ae01b817282d3 0x4a0b7c037032d 0xdc18b4013806e) (w 0xde01b822c82e7 0xfd200fc299003d 0x1184008418381fa 0x48e09181aa8023)) (q (w 0x16c2094c3510251 0x65632086390516 0x12617c8049077d 0xbc42680b30069) (w 0x13da0cbc04901c2 0xbc17c800501e6 0x65c206804901c2 0x126079867c805f))) (q (q (w 0x112405640e1881a 0x702056c34708ae 0x11d420c841703d6 0x5bc13f407d80fa) (w 0x9240688236832f 0x68617283e681a3 0x68e1e1855f0d09 0xc4c10d82db02ed)) (q (w 0x151c2b882a70552 0x45c08c812482ef 0x4660598114822f 0x77c03941a78526) (w 0xf5c20681f3013e 0xc4048809901e6 0x7d412682b680e7 0x1fc18a8076813f))))))) (q (q (q (q (q (q (w 0x3ce14d811880ff 0x6e401580230211 0x3ce07981a70213 0x492043c0d3010d) (w 0x596038812582ca 0x19a416480190731 0x1a60348628834f 0x18520d4c501026d)) (q (w 0x6ae14d8611000e 0xfb403c817d04a5 0x1b41e1804300fe 0x3c400b82cd0c8e) (w 0xa5c31780f3073e 0x44406a88150132 0x12cc0318135016a 0xa6c00382350562))) (q (q (w 0x4d405a811101aa 0xa6c07481ab00c6 0x85404340178456 0x5c4357812706da) (w 0x34c005813503fe 0x840bf400b807a 0xb8c0bd88a48043 0x8403b80790016)) (q (w 0xa5c14d81350966 0xf402f8005053a 0x11ec0cc400b802e 0x8403b807903f2) (w 0xa5c09a800b0966 0x5c01e805f000a 0x2e13482a6800b 0x5e0a481470385)))) (q (q (q (w 0x11d2010c0af00ad 0xffa01ec33302ee 0x5ca021c32f0796 0x90c280805f82de) (w 0x161c01e40638086 0x1882005c5470016 0x27201ec147037a 0x79c08d4077878a)) (q (w 0x1fe179832280f3 0xffc1fe82d702d1 0x27600d8638810f 0x2be36887230589) (w 0x1d3c18082c90071 0xe2069c40d031e 0x10ba01cc13f0596 0x54206ac4550df2))) (q (q (w 0xe607b81210072 0x85c0f081e50001 0x151c08587171182 0x43c28985110e0e) (w 0x33c13683b90d7a 0x87403f83268003 0x1c843de83b080ff 0x168207bc3c30a26)) (q (w 0x42e1e188e30fd6 0x5aa00fc01f0c51 0x18b2087c531002e 0x191c02886370346) (w 0x46e1e080f08223 0x120c22b842700d9 0x12fc33c41218902 0x7b41ad8120824f))))) (q (q (q (q (w 0x5740288262826b 0x2dc09a82b1000e 0xa7c074867d0256 0x7da05bc4b301fa) (w 0x57413683c301ae 0x264078850f01ce 0x2dc15880e90cfa 0x1c0403d40b78966)) (q (w 0xba41e187850ada 0x33c2e9850f02ba 0x103404c800f01d2 0x12cc05b82b10cfa) (w 0x1df4082400f846a 0xa8c09c828480f7 0x33e01a867c816f 0x5204ec09d0bc5))) (q (q (w 0x24403986d102f2 0x7bc40f804103d2 0x4f404f82810496 0x67c2d882650966) (w 0x113c26482ab0246 0x3f4323831f0786 0x18a42e9818b081a 0x38421586370c72)) (q (w 0x5840b840158c82 0x10633e8233039a 0x103400a80f90966 0x5614a80f30166) (w 0x10aa039c379015d 0x3c40ae4091819e 0x225c15680990346 0x27e259863701fa)))) (q (q (q (w 0x12cc07b80d102b9 0x16c4023807281ef 0x27c07b88cf020a 0x18dc05084b30062) (w 0x18e4314809100ae 0x19f40598015052a 0x7f4041882880af 0xce419e8195123a)) (q (w 0x741e1810b04fe 0x18e431d80fd0c8e 0x54200ec6370c82 0x2540ca887f00ca) (w 0x3c408083c10066 0x27c07b8019003a 0x144401a85710c6e 0x15c08184b30cfa))) (q (q (w 0x2cc31c88fb0122 0x5614a8629002a 0x1d4c16280fb05a5 0x3cc00a401d8566) (w 0x1034024842a802b 0xcfc0d440578166 0x75c1be826f0676 0xf5403d81a303a6)) (q (w 0x16c43bb88b70cae 0x183c31d86290316 0x99c3c240658786 0x8fc193844d05ce) (w 0x1ce02382ad06aa 0x1d0c04682eb0295 0x1c8429682590f0a 0x14540d2826f0e0e)))))) (q (q (q (q (q (w 0x22cc1ea807b0a26 0x1940fd80730d0a 0x118431b86470786 0x18ec02b84b30092) (w 0x18a40c580b30c7a 0x3f420685d3052a 0xd6c0884049802a 0xc4090832d0e9e)) (q (w 0xd425981b308c2 0x19f402480150166 0x1f7200ac0f3046a 0x540744049884e) (w 0x15e05980ce802b 0xe6c39083e102b9 0x196259851300c2 0x2ac03f80470d0a))) (q (q (w 0x36c00d86370bc6 0x3a400a80fd0142 0xf1c271407380ae 0x1dac0ae849904e2) (w 0x19f42cf81a700c2 0x178c07685130966 0x1cc059801b0c6e 0x1ce074801500ae)) (q (w 0x28401082070991 0x18a4032837e8043 0x178c31980ab052a 0x8406d801b0c6e) (w 0x3a400a80fd0142 0x8bc108402180e6 0x55c2898271078e 0x101435e815d0bc6)))) (q (q (q (w 0x18400d842b0132 0x12cc003867d0562 0x54039802100ae 0x1c4162400781d2) (w 0x28405581a70736 0x6cc09084b28043 0x5400383510166 0x4a403340658cfa)) (q (w 0x54039c67d00cf 0x3cc0328057000e 0x54059801a800f 0xf1c41a840a80cb) (w 0xac403085e302ba 0x2cc07380e90ba6 0x1940c180070966 0x14fc00a406180ae))) (q (q (w 0x144012407b80c2 0x2cc31f86370c66 0xa24032818300f6 0x1c00a805700c2) (w 0x9c40ae402581e6 0x1a9c25980e308c2 0x2cc31685e30b62 0x18400382950c52)) (q (w 0x54012814300ca 0x1c0598826800f 0x7740298452800f 0x6ec14f40158716) (w 0x1460e58628804b 0x18a2029c3530c51 0x2dc04c4061838e 0x1c012406581e2))))) (q (q (q (q (w 0x1b43a7809a804b 0x120203dc0070062 0x115c1a382f300c2 0x14f42a3805a80c3) (w 0x724160808480b7 0x2b412e801d0f26 0x11c085401d8ade 0x124241408384c6)) (q (w 0x11c2024c35b0172 0x88c10c408583b6 0x622046c1cd0082 0x153422686f70126) (w 0x2262048c8c1035e 0x82415c83c1089a 0x1e2048c09104ca 0x88410740798236))) (q (q (w 0x1fd2020c1cd0082 0x342049c74f05e2 0x110401980958032 0x19f401a80f10856) (w 0x10420685f90c72 0x83a019c4b30166 0x1a42d880790476 0x1c31784b30066)) (q (w 0xce05986390c82 0x156413f80bf0b99 0x20c06b85490ae6 0x18e433e80350c6e) (w 0xcc323826d0bf2 0x2cc003862f0c5a 0xce05981150ade 0x2a405080010c8d)))) (q (q (q (w 0xd40d3807f0c6e 0x6320863b0862 0xbcc3cb8051088d 0x19f40d3806d0002) (w 0x1c31784b30972 0x2cc019863d0c5a 0x2cc08a80b3023e 0x16c417380528003)) (q (w 0xfc07082b10e7e 0x30c0208647089e 0x6c2f1840d0966 0x18bc31686410c7e) (w 0x2cc0198001000e 0x608c80b3023e 0x20a019c1450811 0x1ec00e86370156))) (q (q (w 0x191c316862f0c72 0x12cc18c80610102 0x2cc00080070bf2 0xd4400d8032803b) (w 0x4003801f003a 0x24a00ec56f0166 0x3042158181006a 0x16c40208647007e)) (q (w 0x18bc00084b3003e 0x103431f862d000e 0x2cc08f801d0166 0x178c17380288003) (w 0x761a8801b01d6 0x200fc14d0249 0x94000c0b3022a 0xfbc1138256804b)))))))) (q (q (q (q (q (q (q (w 0x1bb4147402981e2 0xa422d808f07d6 0x4e400380f10062 0x106c2bf40298966) (w 0xce0ed81bd0832 0x167c01fc13b07f9 0x162419e83390dee 0x10623883690b1e)) (q (w 0x1c0408e80890761 0x1640a080550a22 0x1674106803e80a3 0x1c317403f8ae2) (w 0x4c43a340538166 0x45a02ac2fb00d6 0x2d440a405982c2 0x15402c861080c3))) (q (q (w 0xc401a80f10052 0x9425980610166 0x1fb411580c68053 0xa43238645065a) (w 0x76c01a863700c2 0x18b431c86410cfa 0x14c01280010166 0x54c04686468053)) (q (w 0x18ec31c86410c7e 0x2cc003862f0c5a 0xa420684b30002 0xc600884b28053) (w 0x12cc33e80ad00f5 0x1fd43a7884a80ab 0x16c28e820302ca 0x1ac01786370786)))) (q (q (q (w 0x1a6323826d0c7e 0x184034822b0c21 0x18e402a80310cfa 0x2cc003862f0c5a) (w 0x12cc01480250002 0x31c1a287ec8053 0x19f410980610456 0xc62598029004a)) (q (w 0x80433e81a70ed5 0x18b4320863f03b6 0x405980070c5e 0x72000c0310966) (w 0x18dc308864700d6 0xd4030822b0102 0x1c317862d0cfa 0x9425983190166))) (q (q (w 0x2cc08a80010052 0x3e067800e8003 0x2cc003862f0bf2 0x191a00ec56f0002) (w 0x18dc25986450122 0x18cc44b803503b6 0x2cc003862f0c5a 0x12d4012c01d0002)) (q (w 0x132400387148053 0x40934031804a 0xe941c8802680ab 0x114437b83130746) (w 0x1c5c2ad81af0a9a 0x54c322800b04da 0x19fc329861d0d3e 0x1541998091097e))))) (q (q (q (q (w 0xa4262803103b6 0x190400e80250992 0x2e05986390166 0x19f41098099012d) (w 0x9ac184801d8b62 0x18cc259842b0bc6 0x18b42fc86410036 0x2c05980070c5e)) (q (w 0x962b780570002 0x15c25980150039 0x9ac46085470d8a 0x6c319863d0bc6) (w 0x1c317862d0c82 0x94000800b0166 0x3a005c0b3022a 0x3e00080b3000e))) (q (q (w 0x433e805700cd 0x3c02940158016 0x3e05985f9002a 0x6e200ac04300bd) (w 0x3c089802b025a 0x15bc007c00b000e 0x1940028822803b 0x1c31784b3001e)) (q (w 0x18e400086330c5a 0x7405980570c6e 0xcb409040058cfa 0x15cc38b83ff039e) (w 0x59c101824f0a92 0x19f4032864700b6 0x9ac259800b0002 0xf1408a80070c5e)))) (q (q (q (w 0x15c31b80c90c72 0x2cc00285e30c5a 0x1dc353856e803b 0x18dc00e863f05d2) (w 0x18e400285e300ae 0x18b4003862f001e 0x1605980010c66 0x2c002800100e5)) (q (w 0x16128800180ae 0x2003c2930001 0x140c9400b825e 0x76002820a801f) (w 0x2012c2790001 0x96c00040278536 0xae06f80008053 0x22a000c25f0001))) (q (q (w 0x9dc1534005800a 0x18bc00d85e30c8e 0xa8c42f87908063 0x28410380aa8087) (w 0x52401e861680a7 0x754031802c807b 0x15c4016c01503a2 0xba402640558a8e)) (q (w 0x214350404d80ba 0x19f202bc40f0822 0x18ca02dc4b300ca 0x143a02fc5d1047a) (w 0x1b5c2a38511071a 0x4e009801480c3 0x143c0ae823511e2 0x153437b854703b6)))))) (q (q (q (q (q (w 0xf402b88910dae 0x151c2a586c50e5e 0x9402d869d0dae 0x1f201ec0e70372) (w 0x8c411a863d112e 0x9407381db00ba 0xf434e882b00be 0xb4323403d8372)) (q (w 0xb631d86390b9a 0x8d4478869f00a9 0x5c01684c102ba 0x144429685470ae2) (w 0x174395838d0a2a 0x76402485b0802f 0x4a016c025039e 0xaa408785470af2))) (q (q (w 0x29c307863b005a 0x57411a88f10256 0x9402e80170966 0x1bd2009c8910a1e) (w 0xff400a80bf0dd6 0xac408783c30af2 0x183c31d8035005a 0x8d4478823d048a)) (q (w 0x91c012805d02ba 0x4c02f812b1056 0x16c34e81b9007a 0x1dfc2f140138cfa) (w 0x218a00ac6470036 0x39c0e780450006 0xe01280610e56 0xdac2f188750a8d)))) (q (q (q (w 0xe6c00d80150562 0xc05080db00a6 0x1740ae867d0256 0x1a7402d850f004a) (w 0x226a001c8910026 0x12643e785e306d6 0x135426c82b10036 0x19f44788043047a)) (q (w 0x91c11d805b02ba 0x20ac009869d0006 0xe079869d0006 0x5a009c0650965) (w 0x1cb200bc23d014e 0xb74288841d00aa 0x284026403d871a 0xac41e182e9007a))) (q (q (w 0x183c31d80350c7a 0x57411a88f1002e 0x4c28780250ba6 0x19f434e81b90006) (w 0x8c1b340179122 0x130406e87c1021a 0x8e01280db047a 0x6c31b83570bc5)) (q (w 0x8c31f8647006a 0x1a74287802500ba 0x5c00188f10026 0x9c44880f30cfa) (w 0x2540e281008007 0xca2009c0030966 0x19f200bc327087e 0x6442240238026))))) (q (q (q (q (w 0x115421786f101aa 0x3401482148033 0x4400c834d0e9e 0x3600180230cfa) (w 0x2c401c80bd0015 0x394069802f0546 0x10340c780010e9e 0x3600680030026)) (q (w 0x12d400180e50045 0xa8c3b0400d801a 0xbdc015814f0cfa 0x46001802f001a) (w 0x4e151800110e1 0x46008840d0cfa 0x23640af815b0341 0xbdc12e80d90056))) (q (q (w 0x4c0494019805e 0x4400c840d0096 0x592008c00d0006 0x2bc009c071038a) (w 0x11c2de801986f2 0x130411e82b50f82 0x62011c8f1004a 0x1f0439585b1008e)) (q (w 0x8340cb4029804a 0x5ac28886eb0af2 0xae0ed81070dea 0x9402380190ee9) (w 0xac13b809c8033 0xa412280190dea 0xac4011860f0c76 0x940ed815d11e2)))) (q (q (q (w 0x149c00281be805f 0x3340a086c5010a 0x1c3c05d85470832 0x53a01ac1db0552) (w 0x1b340a2803b02c2 0x6c2e580210736 0x9fc31c8213068a 0x15e42c88035017e)) (q (w 0x18ec31e801902d6 0x23c405280a70c1e 0xbc05083d902ba 0xc2188011001a) (w 0x9434e80e703b6 0x55400e40219122 0xb640ba82ef0472 0x21406585350af6))) (q (q (w 0x1cbc081811d0eae 0x151c2a585110a72 0x130411e87a30c3a 0x940ed88fb014e) (w 0xeb41d5401d889e 0x108c0ac878304e6 0xcc0428187082a 0x169c3978103023a)) (q (w 0x151c2a585110d8a 0x108401f402f889e 0xf0c015804100a2 0x90c13a863902b2) (w 0xaa41538031048a 0x940ed88fb005e 0xae31d860f089e 0x9cc1a183c90d05))))))) (q (q (q (q (q (w 0x158409b804f01fe 0x1bc18287350266 0x108420a84190846 0xcc3ab8085031a) (w 0x1c042d3859f0e5e 0x151c2a4854b0d8a 0x29422781db0552 0x1054042402f8146)) (q (w 0x1b142c08587086e 0x90c09980330a56 0x294051802f048a 0x183c31d863d0056) (w 0x23c4158844f003a 0xc18c85d302ba 0x39c0108891004a 0x1314006869d0cfa))) (q (q (w 0x814004401d8022 0x644102881e8013 0x1194172402182c6 0x73c0008059003e) (w 0x241401185450016 0xd543d680f50982 0x29c11e87c1021a 0x22000c02511e2)) (q (w 0x420681630322 0x8f43e0810d0f5a 0x23c401284c1014e 0xf0c21280868003) (w 0x1bac31c837b0b2a 0x540ea802d04e6 0x13140128029054a 0x23ec31d860f08da)))) (q (q (q (w 0x151c289859f0862 0x6408385110ae2 0x8a40cd88708013 0x8ec0c284cd058a) (w 0x64012800904c2 0x1392004c013005a 0x1400783c304ea 0x1b1400d81bf0c72)) (q (w 0x5042a385e30a4e 0x2ec15480cd018a 0x18ec08785a50c1e 0x51403a80ee800b) (w 0x9fc31c801b0512 0x240528005017e 0x5c016810f0af2 0x1d3c01284310032))) (q (q (w 0xac4478815d0026 0x3400880010c76 0x16001801d0d3a 0x18e2004c7ad0041) (w 0x151c018800b832e 0xe5428882450dd6 0x18ec307816d0f82 0x6c005400f83b2)) (q (w 0x334062806f0bc6 0x4ca005c63b0c1e 0x2ec374821b048a 0x294051800b033a) (w 0xdc0ec8579001e 0xc0c004810d0eea 0x14206863f0fea 0xac4000860f0c76))))) (q (w 0x34012815d11e2 0x4c34e801d0022 0x12cc33e88910006 0x380270212) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h76 h91 h95 h97 h108 h114 h115
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1231,(R (R Z2460 u47 47) u64 64),Z3970⟩,⟨Z405,Z1536,(R (R Z2909 u119 119) u128 128),Z4113⟩,⟨(R Z746 u47 47),(R Z1903 u97 97),Z3328,(R Z746 u47 47)⟩,⟨(R u82 Z1011 82),(R u34 Z2134 34),Z3803,(R u82 Z1011 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1316 82),Z2653,Z4009⟩,⟨Z512,Z1606,Z2995,Z4145⟩,⟨Z785,(R (R Z1984 u47 47) u55 55),Z3495,Z785⟩,⟨(R u18 Z1081 18),(R (R Z2222 u111 111) u123 123),Z3875,(R u18 Z1081 18)⟩⟩,⟨⟨Z287,Z1404,Z2736,(R Z4046 u91 91)⟩,⟨Z618,(R u98 Z1736 98),(R u63 (R u59 Z3036 59) 63),Z618⟩,⟨Z819,Z2031,Z3595,Z819⟩,⟨(R (R Z1154 u31 31) u55 55),Z2329,Z3914,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z330,(R u95 Z1487 95),Z2793,(R Z4073 u115 115)⟩,⟨Z664,(R u98 Z1829 98),(R (R Z3199 u61 61) u64 64),Z664⟩,⟨(R u82 Z906 82),Z2056,Z3696,(R u82 Z906 82)⟩,⟨Z1197,Z2368,Z3940,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1259,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3976⟩,⟨(R u1 Z421 1),Z1542,Z2946,Z4124⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1922 34),Z3341,(R (R Z750 u31 31) u47 47)⟩,⟨Z1032,(R u98 Z2160 98),Z3827,Z1032⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1328 82),Z2691,(R Z4028 u115 115)⟩,⟨Z519,(R (R Z1631 u31 31) u64 64),Z3004,(R Z4156 u115 115)⟩,⟨Z790,(R (R Z2009 u111 111) u119 119),Z3536,Z790⟩,⟨(R u82 Z1103 82),Z2241,(R Z3895 u76 76),(R u82 Z1103 82)⟩⟩,⟨⟨Z302,Z1418,(R Z2751 u125 125),Z4050⟩,⟨Z628,Z1777,(R u59 Z3074 59),Z628⟩,⟨(R u18 (R u1 Z836 1) 18),Z2041,Z3615,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u95 Z1163 95),Z2341,(R Z3919 u76 76),(R u95 Z1163 95)⟩⟩,⟨⟨Z336,Z1502,(R Z2804 u114 114),Z4077⟩,⟨Z671,Z1866,Z3222,Z671⟩,⟨Z924,Z2063,Z3738,Z924⟩,⟨Z1212,Z2374,Z3949,Z1212⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1280,(R u34 (R u18 Z2560 18) 34),(R Z3984 u91 91)⟩,⟨(R u65 Z437 65),Z1548,(R (R Z2960 u123 123) u125 125),Z4131⟩,⟨(R Z772 u111 111),(R u98 Z1942 98),Z3460,(R Z772 u111 111)⟩,⟨Z1046,(R u59 Z2178 59),Z3832,Z1046⟩⟩,⟨⟨(R u65 Z232 65),(R u59 Z1350 59),Z2700,(R Z4036 u91 91)⟩,⟨Z536,(R u95 Z1640 95),(R u63 (R u59 Z3019 59) 63),Z536⟩,⟨Z796,Z2016,Z3543,Z796⟩,⟨(R u82 Z1113 82),(R (R Z2299 u47 47) u61 61),(R Z3901 u91 91),(R u82 Z1113 82)⟩⟩,⟨⟨Z309,Z1447,Z2767,Z4056⟩,⟨Z639,(R (R Z1795 u97 97) u115 115),(R (R (R Z3118 u108 108) u123 123) u128 128),Z639⟩,⟨(R u82 (R u65 Z864 65) 82),Z2045,Z3620,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1184,Z2358,(R Z3928 u76 76),Z1184⟩⟩,⟨⟨Z347,Z1510,(R (R Z2881 u55 55) u64 64),Z4093⟩,⟨Z713,Z1880,(R (R Z3226 u125 125) u128 128),Z713⟩,⟨(R (R Z967 u91 91) u115 115),Z2096,Z3758,(R (R Z967 u91 91) u115 115)⟩,⟨Z1223,Z2378,Z3956,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1297 18),(R u59 Z2603 59),Z3988⟩,⟨(R u65 Z449 65),(R u127 (R u95 Z1594 95) 127),Z2965,Z4137⟩,⟨Z780,Z1958,Z3467,Z780⟩,⟨Z1069,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3866,Z1069⟩⟩,⟨⟨(R u65 Z239 65),(R Z1362 u31 31),(R (R Z2724 u55 55) u61 61),(R Z4041 u91 91)⟩,⟨(R (R Z561 u76 76) u91 91),(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3029 59) 63),(R (R Z561 u76 76) u91 91)⟩,⟨Z812,Z2025,Z3572,Z812⟩,⟨(R u82 Z1121 82),(R (R Z2323 u111 111) u125 125),Z3908,(R u82 Z1121 82)⟩⟩,⟨⟨Z317,(R (R Z1473 u31 31) u61 61),Z2783,Z4064⟩,⟨Z652,(R u34 Z1811 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z652⟩,⟨(R u18 (R Z900 u2 2) 18),Z2052,Z3661,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,Z2363,(R (R Z3934 u76 76) u115 115),Z1190⟩⟩,⟨⟨Z401,Z1529,Z2898,(R Z4108 u115 115)⟩,⟨Z721,Z1893,Z3319,Z721⟩,⟨(R u82 Z1000 82),Z2109,Z3764,(R u82 Z1000 82)⟩,⟨Z1227,Z2435,(R Z3964 u91 91),Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1235,Z2476,Z3971⟩,⟨Z406,Z1539,(R (R Z2910 u119 119) u128 128),(R Z4118 u115 115)⟩,⟨(R (R Z747 u31 31) u47 47),Z1905,Z3335,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1012 82),(R u98 Z2148 98),Z3806,(R u82 Z1012 82)⟩⟩,⟨⟨Z194,(R u82 Z1319 82),Z2654,Z4012⟩,⟨Z513,(R (R Z1628 u31 31) u64 64),Z2997,(R Z4153 u115 115)⟩,⟨Z786,Z1985,Z3496,Z786⟩,⟨(R u18 Z1083 18),Z2224,Z3878,(R u18 Z1083 18)⟩⟩,⟨⟨Z288,Z1406,(R (R Z2747 u119 119) u125 125),(R Z4047 u91 91)⟩,⟨Z621,(R u98 Z1739 98),(R u63 (R u59 Z3037 59) 63),Z621⟩,⟨Z823,Z2033,Z3596,Z823⟩,⟨(R (R Z1155 u31 31) u55 55),Z2332,Z3916,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z331,(R Z1498 u125 125),Z2794,Z4074⟩,⟨Z665,(R u98 Z1837 98),(R (R Z3200 u61 61) u64 64),Z665⟩,⟨(R u82 Z907 82),Z2057,Z3697,(R u82 Z907 82)⟩,⟨Z1199,Z2369,(R Z3944 u91 91),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1260,Z2488,Z3977⟩,⟨(R u1 Z424 1),Z1545,Z2948,(R Z4127 u115 115)⟩,⟨(R u95 Z756 95),(R u98 Z1932 98),Z3424,(R u95 Z756 95)⟩,⟨Z1038,(R u98 Z2161 98),Z3829,Z1038⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1329 82),Z2693,Z4030⟩,⟨Z522,(R u95 Z1634 95),Z3007,(R Z4157 u115 115)⟩,⟨Z791,(R (R Z2010 u111 111) u119 119),Z3538,Z791⟩,⟨(R u82 Z1107 82),Z2242,Z3896,(R u82 Z1107 82)⟩⟩,⟨⟨Z305,Z1433,(R (R Z2752 u119 119) u125 125),Z4051⟩,⟨Z631,Z1779,(R u59 Z3075 59),Z631⟩,⟨(R u18 (R u1 Z838 1) 18),Z2042,Z3617,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u95 Z1169 95),Z2343,(R Z3921 u76 76),(R u95 Z1169 95)⟩⟩,⟨⟨Z341,Z1503,(R Z2805 u114 114),Z4078⟩,⟨Z694,Z1872,Z3223,Z694⟩,⟨Z934,Z2064,Z3739,Z934⟩,⟨Z1215,Z2375,Z3951,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1282 u91 91),(R u34 (R u18 Z2561 18) 34),Z3985⟩,⟨(R u65 Z443 65),(R u127 (R u95 Z1583 95) 127),(R (R Z2961 u123 123) u125 125),Z4132⟩,⟨Z777,(R u98 Z1943 98),Z3462,Z777⟩,⟨Z1048,(R u59 Z2180 59),Z3848,Z1048⟩⟩,⟨⟨(R u65 Z233 65),(R u59 Z1351 59),Z2710,(R Z4038 u91 91)⟩,⟨Z551,Z1644,(R u63 (R u59 Z3023 59) 63),Z551⟩,⟨Z797,Z2019,Z3553,Z797⟩,⟨(R u82 Z1114 82),(R (R Z2300 u47 47) u61 61),Z3902,(R u82 Z1114 82)⟩⟩,⟨⟨Z310,(R (R Z1469 u31 31) u61 61),Z2776,(R Z4059 u115 115)⟩,⟨Z646,(R (R Z1796 u97 97) u115 115),(R (R Z3119 u123 123) u128 128),Z646⟩,⟨(R u82 (R u65 Z866 65) 82),Z2046,Z3632,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1185,Z2359,(R Z3929 u76 76),Z1185⟩⟩,⟨⟨Z352,Z1513,(R (R Z2883 u55 55) u64 64),Z4104⟩,⟨Z718,Z1881,(R (R Z3227 u125 125) u128 128),Z718⟩,⟨(R u18 Z972 18),Z2100,Z3759,(R u18 Z972 18)⟩,⟨Z1224,Z2379,Z3957,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1299 18),(R u59 Z2609 59),Z4000⟩,⟨(R u65 Z452 65),(R u127 (R u95 Z1595 95) 127),Z2989,Z4138⟩,⟨Z782,(R (R Z1979 u47 47) u55 55),Z3488,Z782⟩,⟨Z1070,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3868,Z1070⟩⟩,⟨⟨Z244,Z1394,(R (R Z2726 u55 55) u61 61),(R Z4042 u91 91)⟩,⟨(R (R Z562 u76 76) u91 91),(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3030 59) 63),(R (R Z562 u76 76) u91 91)⟩,⟨Z813,Z2026,Z3582,Z813⟩,⟨Z1129,(R (R Z2325 u111 111) u125 125),Z3909,Z1129⟩⟩,⟨⟨Z318,(R u95 Z1474 95),Z2787,Z4067⟩,⟨Z653,(R u34 Z1813 34),(R (R Z3123 u108 108) u128 128),Z653⟩,⟨(R u82 Z901 82),Z2053,Z3680,(R u82 Z901 82)⟩,⟨Z1191,Z2364,(R Z3935 u76 76),Z1191⟩⟩,⟨⟨Z402,Z1533,Z2904,Z4109⟩,⟨Z723,Z1894,Z3321,Z723⟩,⟨(R u82 Z1007 82),Z2117,Z3799,(R u82 Z1007 82)⟩,⟨Z1228,(R (R Z2456 u47 47) u64 64),Z3965,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1236,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3972⟩,⟨(R u1 Z417 1),Z1540,Z2912,Z4122⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1906 34),Z3337,(R (R Z748 u31 31) u47 47)⟩,⟨Z1023,(R u98 Z2151 98),Z3816,Z1023⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),Z2671,(R Z4017 u91 91)⟩,⟨Z517,(R (R Z1629 u31 31) u64 64),Z2998,(R Z4154 u115 115)⟩,⟨Z787,(R (R Z2005 u111 111) u119 119),Z3521,Z787⟩,⟨(R u18 Z1087 18),Z2228,Z3879,(R u18 Z1087 18)⟩⟩,⟨⟨Z293,Z1411,(R (R Z2748 u119 119) u125 125),(R Z4048 u91 91)⟩,⟨Z622,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3071,Z622⟩,⟨(R Z824 u76 76),Z2039,Z3613,(R Z824 u76 76)⟩,⟨(R u95 Z1157 95),Z2333,Z3917,(R u95 Z1157 95)⟩⟩,⟨⟨Z333,Z1500,Z2795,Z4075⟩,⟨Z666,(R u98 Z1841 98),(R (R Z3201 u61 61) u64 64),Z666⟩,⟨(R u82 Z910 82),Z2058,Z3733,(R u82 Z910 82)⟩,⟨Z1200,Z2370,Z3945,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1268,(R (R (R Z2537 u97 97) u114 114) u115 115),Z3980⟩,⟨(R u1 Z426 1),Z1546,Z2958,Z4128⟩,⟨(R u95 Z762 95),(R u98 Z1936 98),Z3445,(R u95 Z762 95)⟩,⟨Z1039,Z2170,Z3830,Z1039⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1331 82),(R (R Z2696 u114 114) u115 115),(R Z4034 u91 91)⟩,⟨Z525,(R u95 Z1637 95),(R Z3016 u114 114),Z4161⟩,⟨Z794,Z2011,Z3540,Z794⟩,⟨(R u82 Z1108 82),Z2285,Z3897,(R u82 Z1108 82)⟩⟩,⟨⟨Z307,Z1438,Z2753,Z4053⟩,⟨Z633,Z1781,(R u59 Z3081 59),Z633⟩,⟨(R u82 (R u65 Z859 65) 82),Z2043,Z3618,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1178 u119 119),Z2356,(R (R Z3923 u76 76) u91 91),(R Z1178 u119 119)⟩⟩,⟨⟨Z342,Z1504,Z2859,Z4079⟩,⟨Z701,Z1874,(R (R Z3224 u125 125) u128 128),Z701⟩,⟨Z935,Z2088,Z3741,Z935⟩,⟨Z1218,Z2376,Z3952,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1288,(R u59 Z2596 59),Z3986⟩,⟨(R u65 Z446 65),(R u127 (R u95 Z1588 95) 127),(R Z2962 u123 123),(R Z4135 u115 115)⟩,⟨Z778,(R u98 Z1944 98),Z3464,Z778⟩,⟨Z1058,(R u59 Z2186 59),Z3849,Z1058⟩⟩,⟨⟨(R u65 Z237 65),(R u59 Z1356 59),(R (R Z2721 u55 55) u61 61),(R Z4039 u91 91)⟩,⟨Z556,Z1649,(R u63 (R u59 Z3024 59) 63),Z556⟩,⟨Z805,Z2020,Z3560,Z805⟩,⟨(R u82 Z1115 82),(R (R Z2302 u47 47) u61 61),Z3903,(R u82 Z1115 82)⟩⟩,⟨⟨Z314,(R (R Z1470 u31 31) u61 61),Z2781,Z4060⟩,⟨Z648,Z1799,(R (R (R Z3120 u108 108) u123 123) u128 128),Z648⟩,⟨(R u18 Z891 18),Z2047,Z3639,(R u18 Z891 18)⟩,⟨Z1187,Z2361,(R Z3930 u76 76),Z1187⟩⟩,⟨⟨Z387,Z1515,(R (R Z2884 u55 55) u64 64),Z4105⟩,⟨Z719,Z1882,Z3317,Z719⟩,⟨(R u18 Z974 18),Z2102,Z3762,(R u18 Z974 18)⟩,⟨Z1225,Z2380,Z3960,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u18 Z1303 18),(R u59 Z2614 59),(R Z4005 u115 115)⟩,⟨Z460,(R u127 (R u95 Z1599 95) 127),Z2992,Z4139⟩,⟨Z783,(R (R Z1982 u47 47) u55 55),Z3489,Z783⟩,⟨Z1074,(R (R Z2220 u108 108) u123 123),Z3873,Z1074⟩⟩,⟨⟨Z275,Z1400,Z2732,(R (R Z4044 u91 91) u115 115)⟩,⟨(R (R Z563 u76 76) u91 91),(R u34 (R Z1729 u2 2) 34),(R u63 (R u59 Z3031 59) 63),(R (R Z563 u76 76) u91 91)⟩,⟨Z817,Z2028,Z3589,Z817⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2326 u111 111) u125 125),(R Z3912 u115 115),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R u95 Z1475 95),Z2788,Z4069⟩,⟨Z659,(R u98 Z1826 98),Z3177,Z659⟩,⟨(R u82 Z902 82),Z2054,Z3684,(R u82 Z902 82)⟩,⟨Z1192,Z2365,(R Z3938 u76 76),Z1192⟩⟩,⟨⟨Z403,Z1534,(R (R Z2906 u119 119) u128 128),Z4110⟩,⟨Z724,Z1898,Z3325,Z724⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3800,(R u82 Z1009 82)⟩,⟨Z1229,(R (R Z2458 u47 47) u64 64),Z3966,Z1229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1247,(R (R (R Z2484 u108 108) u111 111) u128 128),(R Z3975 u115 115)⟩,⟨(R u1 Z420 1),Z1541,(R u59 Z2916 59),Z4123⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1917 34),Z3339,(R (R Z749 u31 31) u47 47)⟩,⟨Z1027,(R u98 Z2152 98),Z3826,Z1027⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1325 82),Z2690,Z4019⟩,⟨Z518,(R (R Z1630 u31 31) u64 64),Z3003,(R Z4155 u115 115)⟩,⟨Z789,(R (R Z2008 u111 111) u119 119),Z3524,Z789⟩,⟨(R u18 Z1094 18),Z2236,Z3881,(R u18 Z1094 18)⟩⟩,⟨⟨Z300,Z1413,(R (R Z2750 u119 119) u125 125),(R Z4049 u91 91)⟩,⟨Z625,Z1746,(R u59 Z3073 59),Z625⟩,⟨(R u18 (R u1 Z833 1) 18),Z2040,Z3614,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1158,Z2339,(R Z3918 u76 76),Z1158⟩⟩,⟨⟨Z335,Z1501,(R Z2802 u114 114),Z4076⟩,⟨Z670,Z1852,Z3221,Z670⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2059,Z3735,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1202,Z2371,Z3946,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1271,(R u34 (R u18 Z2557 18) 34),(R Z3983 u91 91)⟩,⟨(R u65 Z434 65),Z1547,(R (R Z2959 u123 123) u125 125),Z4129⟩,⟨(R u95 Z767 95),(R u98 Z1937 98),Z3458,(R u95 Z767 95)⟩,⟨Z1043,(R u59 Z2173 59),Z3831,Z1043⟩⟩,⟨⟨(R u65 Z231 65),(R u59 Z1345 59),(R (R Z2697 u114 114) u115 115),(R Z4035 u91 91)⟩,⟨Z531,(R u95 Z1638 95),(R Z3017 u114 114),Z4167⟩,⟨Z795,Z2013,Z3542,Z795⟩,⟨(R u82 Z1109 82),(R (R Z2297 u47 47) u61 61),Z3900,(R u82 Z1109 82)⟩⟩,⟨⟨Z308,(R (R Z1441 u76 76) u91 91),Z2755,Z4055⟩,⟨Z634,Z1790,Z3112,Z634⟩,⟨(R u82 (R u65 Z862 65) 82),Z2044,Z3619,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1182,Z2357,(R Z3925 u76 76),Z1182⟩⟩,⟨⟨Z344,Z1507,(R (R Z2880 u55 55) u64 64),(R Z4091 u115 115)⟩,⟨Z706,Z1877,(R (R Z3225 u125 125) u128 128),Z706⟩,⟨Z936,Z2093,Z3756,Z936⟩,⟨Z1222,Z2377,(R Z3955 u115 115),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1290 18),(R u59 Z2602 59),Z3987⟩,⟨(R u65 Z447 65),(R u127 (R u95 Z1589 95) 127),(R (R Z2964 u123 123) u125 125),Z4136⟩,⟨Z779,(R u98 Z1948 98),Z3465,Z779⟩,⟨Z1064,Z2211,Z3854,Z1064⟩⟩,⟨⟨(R u65 Z238 65),(R u59 Z1357 59),(R (R Z2722 u55 55) u61 61),(R Z4040 u91 91)⟩,⟨(R (R Z559 u76 76) u91 91),(R Z1658 u128 128),(R u63 (R u59 Z3025 59) 63),(R (R Z559 u76 76) u91 91)⟩,⟨Z807,Z2021,Z3561,Z807⟩,⟨(R u82 Z1120 82),Z2311,Z3906,(R u82 Z1120 82)⟩⟩,⟨⟨Z315,(R (R Z1471 u31 31) u61 61),Z2782,Z4063⟩,⟨Z651,(R u34 Z1810 34),(R (R Z3121 u108 108) u123 123),Z651⟩,⟨(R u18 Z894 18),Z2051,Z3641,(R u18 Z894 18)⟩,⟨Z1188,Z2362,(R Z3931 u76 76),Z1188⟩⟩,⟨⟨Z400,Z1516,Z2897,Z4106⟩,⟨Z720,Z1892,Z3318,Z720⟩,⟨(R u18 Z985 18),Z2106,Z3763,(R u18 Z985 18)⟩,⟨Z1226,Z2381,Z3962,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u18 Z1306 18),Z2647,(R Z4006 u115 115)⟩,⟨(R (R Z509 u66 66) u76 76),(R u95 (R Z1600 u91 91) 95),Z2994,(R Z4141 u115 115)⟩,⟨Z784,(R (R Z1983 u47 47) u55 55),Z3491,Z784⟩,⟨(R u18 Z1077 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3874,(R u18 Z1077 18)⟩⟩,⟨⟨Z277,Z1401,Z2733,(R Z4045 u91 91)⟩,⟨Z575,(R u98 Z1735 98),(R u63 (R u59 Z3035 59) 63),Z575⟩,⟨Z818,Z2029,Z3591,Z818⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3913,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z328,(R u95 Z1485 95),Z2789,Z4070⟩,⟨Z663,(R u98 Z1828 98),(R (R Z3198 u61 61) u64 64),Z663⟩,⟨(R u82 Z903 82),Z2055,Z3686,(R u82 Z903 82)⟩,⟨Z1196,Z2367,(R Z3939 u76 76),Z1196⟩⟩,⟨⟨Z404,Z1535,(R (R Z2907 u119 119) u128 128),Z4112⟩,⟨Z735,(R Z1900 u97 97),Z3327,Z735⟩,⟨(R u82 Z1010 82),(R u34 Z2131 34),Z3801,(R u82 Z1010 82)⟩,⟨Z1230,(R (R Z2459 u47 47) u64 64),Z3969,Z1230⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
