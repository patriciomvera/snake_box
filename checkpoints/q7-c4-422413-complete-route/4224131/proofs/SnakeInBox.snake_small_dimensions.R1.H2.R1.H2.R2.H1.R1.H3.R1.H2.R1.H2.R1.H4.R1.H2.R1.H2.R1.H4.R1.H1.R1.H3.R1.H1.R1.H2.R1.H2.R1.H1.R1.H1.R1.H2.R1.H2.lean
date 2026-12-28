import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2576215 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 35737953558553) (lf 132507057873069) (lf 123156980039726)) (node (lf 87421443301511) (lf 21475369020) (lf 942171) (lf 15436636262)) (node (lf 352291) (lf 7584096333) (lf 3178821) (lf 136355548954736)) (node (lf 1433647) (lf 105181121517887267174711324) (lf 86871887822876) (lf 1433647))) (node (node (lf 13355835527) (lf 106115288604825) (lf 1990771) (lf 123157516910646)) (node (lf 972878685320454294) (lf 1630403) (lf 3162371) (lf 131955220676686)) (node (lf 1876149) (lf 16443449557) (lf 3375457) (lf 1876149)) (node (lf 132503030849705) (lf 1859683) (lf 102265185058846) (lf 132503030849705))) (node (node (lf 113810124955787) (lf 103366643826858) (lf 139104933028021) (lf 15369453626)) (node (lf 1279072875734867994) (lf 12027736546106338197510) (lf 3440927) (lf 15435874394)) (node (lf 1384489) (lf 66526963769369) (lf 3482023) (lf 1384489)) (node (lf 133603213631667) (lf 1612345848116297798) (lf 11677319203) (lf 133603213631667))) (node (node (lf 12013756563) (lf 103916399665309) (lf 1693419988130267224) (lf 128655746220096)) (node (lf 87971601793166) (lf 761933) (lf 3309875) (lf 16241279077)) (node (lf 102815948431499) (lf 136903761928345) (lf 102264782405656) (lf 102815948431499)) (node (lf 16443154581) (lf 9150634525732254580904) (lf 15704809578) (lf 16443154581)))) (node (node (node (lf 1597575) (lf 66524816023605) (lf 139104396091565) (lf 128654538260526)) (node (lf 118208171532435) (lf 106115557171361) (lf 745531) (lf 16107724912)) (node (lf 1400995) (lf 63227757764691) (lf 3162439) (lf 138555109113976)) (node (lf 166029410254886) (lf 123709890863261) (lf 105563585773596) (lf 166029410254886))) (node (node (lf 335897) (lf 9150449853405433594008) (lf 16443662563) (lf 128655075131446)) (node (lf 50029859676187) (lf 1459221260487196738) (lf 3449251) (lf 14362034262)) (node (lf 56628540203047) (lf 16443416725) (lf 3514795) (lf 56628540203047)) (node (lf 864788446912544936) (lf 8634112179769926238370) (lf 113260301500446) (lf 864788446912544936))) (node (node (lf 113811198697607) (lf 1548349) (lf 2040051) (lf 133053390143546)) (node (lf 1302559) (lf 127007486173319) (lf 3178789) (lf 16643981402)) (node (lf 15637749927) (lf 123709622509769) (lf 3252619) (lf 15637749927)) (node (lf 3557187605) (lf 15638257891) (lf 12483584058) (lf 3557187605))) (node (node (lf 46731190542357) (lf 106115557138589) (lf 1693419987324829752) (lf 138551351017536)) (node (lf 106113677910173) (lf 15906611405) (lf 3473719) (lf 16912449637)) (node (lf 129204361715851) (lf 6241869851) (lf 113259898847256) (lf 129204361715851)) (node (lf 1396146674501730326) (lf 130307900334251) (lf 16643981347) (lf 1396146674501730326)))) (node (node (node (lf 1335443) (lf 101717107974297) (lf 9298240007367613317292) (lf 138550143057966)) (node (lf 7895918115861830975622) (lf 106115490054304) (lf 8389369917) (lf 16644595832)) (node (lf 1384611) (lf 5704933397) (lf 3440975) (lf 1384611)) (node (lf 792729753094504590) (lf 1008927826794610844) (lf 128653330300956) (lf 792729753094504590))) (node (node (lf 5033517067) (lf 4094124059) (lf 16309182643) (lf 138550679928886)) (node (lf 102815008792731) (lf 1679561) (lf 3383707) (lf 128657222615126)) (node (lf 96218610196615) (lf 1540279456911376406) (lf 3359079) (lf 96218610196615)) (node (lf 1080969475564880040) (lf 860261) (lf 10604027934) (lf 1080969475564880040))) (node (node (lf 927837190347636870) (lf 35738221912093) (lf 1990887) (lf 13087801408)) (node (lf 19193389082) (lf 15638012103) (lf 3326245) (lf 128657893703776)) (node (lf 1044936280432255142) (lf 119311441666201) (lf 3539321) (lf 1044936280432255142)) (node (lf 12416622771) (lf 1908841) (lf 1597603) (lf 12416622771))) (node (node (lf 30238650343447) (lf 139101174472861) (lf 16712016057) (lf 14362894422)) (node (lf 123708011454623) (lf 13893189774) (lf 3277117) (lf 133056342933606)) (node (lf 1417261) (lf 53332555817045) (lf 10201374744) (lf 1417261)) (node (lf 12416639127) (lf 129758144512170) (lf 100067235512366) (lf 12416639127)))) (node (node (node (lf 2617434119) (lf 101717107875993) (lf 16175169768) (lf 13087719478)) (node (lf 10330573028832560988180) (lf 581699) (lf 139104597409980) (lf 13825163342)) (node (lf 1482921) (lf 14564368595) (lf 3490135) (lf 1482921)) (node (lf 96218677297294) (lf 15101296856) (lf 138548935098396) (lf 96218677297294))) (node (node (lf 11476885643) (lf 103916399648939) (lf 112434676543674628493180980) (lf 113262180548666)) (node (lf 102815008776331) (lf 1026937276964864194) (lf 3522841) (lf 138552827412566)) (node (lf 127005338427527) (lf 66526963769431) (lf 3285391) (lf 127005338427527)) (node (lf 102816619602099) (lf 1941733) (lf 131951999451166) (lf 102816619602099))) (node (node (lf 10403094675) (lf 106115557187765) (lf 1892535) (lf 123158187999296)) (node (lf 88521357615247) (lf 129206509461643) (lf 3440943) (lf 138553498501216)) (node (lf 58827026554891) (lf 136903762026649) (lf 86871619387416) (lf 58827026554891)) (node (lf 12685090997) (lf 132506789404841) (lf 1335386) (lf 12685090997))) (node (node (lf 30238650327047) (lf 9298023808193998979228) (lf 1024107) (lf 15033983072)) (node (lf 123708011454617) (lf 7583948877) (lf 3473729) (lf 133056611369066)) (node (lf 15906218155) (lf 68725718605853) (lf 131951596797976) (lf 15906218155)) (node (lf 828762948696850582) (lf 1941613) (lf 13087653934) (lf 828762948696850582))))) (node (node (node (node (lf 1138823) (lf 66524816023607) (lf 139104127639757) (lf 11677769774)) (node (lf 100615985504407) (lf 21475369016) (lf 942139) (lf 15704342595)) (node (lf 417827) (lf 925773) (lf 3227973) (lf 138554572243056)) (node (lf 166029410254886) (lf 139103322218709) (lf 95667980976156) (lf 166029410254886))) (node (node (lf 11208417415) (lf 136902151184553) (lf 7852679251) (lf 12214640694)) (node (lf 972878685320454292) (lf 1663171) (lf 3187075) (lf 133054732320846)) (node (lf 1026919682631073954) (lf 14564368533) (lf 3440993) (lf 1026919682631073954)) (node (lf 132504104607919) (lf 63229100089443) (lf 105563719991326) (lf 132504104607919))) (node (node (lf 113811198697611) (lf 103366643826842) (lf 139104664330421) (lf 126456320278586)) (node (lf 103914654638235) (lf 127007486189767) (lf 3473695) (lf 15704342618)) (node (lf 3825541159) (lf 123709622509781) (lf 3539313) (lf 3825541159)) (node (lf 133603213598867) (lf 1612345848116297766) (lf 11678277678) (lf 133603213598867))) (node (node (lf 14161240211) (lf 139100906021045) (lf 1693419988130267192) (lf 131954281152576)) (node (lf 87971601760398) (lf 893005) (lf 3326259) (lf 16242221170)) (node (lf 129205167038635) (lf 9150593986187843240136) (lf 105563317338136) (lf 129205167038635)) (node (lf 1499191) (lf 1925227) (lf 16107462768) (lf 1499191)))) (node (node (node (lf 1204363) (lf 66524816023593) (lf 139104127393965) (lf 131953073193006)) (node (lf 100615985488007) (lf 106115557105825) (lf 2072701) (lf 16241279043)) (node (lf 1466531) (lf 63228026216531) (lf 3293511) (lf 1466531)) (node (lf 97318524510375) (lf 139103322218653) (lf 117658213859356) (lf 97318524510375))) (node (node (lf 145138219417606) (lf 9150418326558640242840) (lf 16443662515) (lf 131953610063926)) (node (lf 50031738724379) (lf 1646787) (lf 3482023) (lf 123159664394326)) (node (lf 56628003266567) (lf 1761367) (lf 3539297) (lf 56628003266567)) (node (lf 8855301943827497320616) (lf 8929260084949279064226) (lf 117658348077086) (lf 8855301943827497320616))) (node (node (lf 113811198828687) (lf 35738222026781) (lf 2040039) (lf 136351925076026)) (node (lf 157232243359766) (lf 7896134315035445444742) (lf 3227941) (lf 16912449626)) (node (lf 12416589993) (lf 136904298930391) (lf 3375481) (lf 12416589993)) (node (lf 7852171315) (lf 15504007367) (lf 12885426211) (lf 7852171315))) (node (node (lf 117110136316053) (lf 139101174472885) (lf 16712114409) (lf 13825065027)) (node (lf 123705863954589) (lf 1695823) (lf 3506487) (lf 16913309820)) (node (lf 129205167022219) (lf 6107586635) (lf 117657945423896) (lf 129205167022219)) (node (lf 1396146124410372118) (lf 130307900137643) (lf 16644333688) (lf 1396146124410372118)))) (node (node (node (lf 1597587) (lf 106115288719529) (lf 1974385) (lf 102266795671606)) (node (lf 7896026202252887867526) (lf 106115489988768) (lf 139104664527037) (lf 16912449603)) (node (lf 1417379) (lf 7852466261) (lf 3490127) (lf 1417379)) (node (lf 96768768688294) (lf 1135028616360984732) (lf 131951865233436) (lf 96768768688294))) (node (node (lf 10403045515) (lf 3959840811) (lf 1099011914909499570) (lf 105565599039546)) (node (lf 102814874558611) (lf 1745097) (lf 3293449) (lf 131955757547606)) (node (lf 127005338443943) (lf 1540278906820018198) (lf 3424615) (lf 127005338443943)) (node (lf 1080969475564863656) (lf 958565) (lf 15369224222) (lf 1080969475564863656))) (node (node (lf 3422724115) (lf 68723839311901) (lf 1990871) (lf 113262583201856)) (node (lf 19193389078) (lf 15638143177) (lf 3326247) (lf 131956428636256)) (node (lf 1400875) (lf 136903762043033) (lf 3187075) (lf 1400875)) (node (lf 12685058227) (lf 66528037642343) (lf 13825761358) (lf 12685058227))) (node (node (lf 47830836387863) (lf 139100905971869) (lf 136905641238745) (lf 737347)) (node (lf 106113677893785) (lf 13893157006) (lf 3350935) (lf 136354877866086)) (node (lf 4094009387) (lf 53332555817037) (lf 15369175064) (lf 4094009387)) (node (lf 100617327796375) (lf 129758144315562) (lf 102266258800686) (lf 100617327796375)))) (node (node (node (lf 4765048839) (lf 106115288703129) (lf 132506990739632) (lf 113261912113206)) (node (lf 828750302635278484) (lf 614467) (lf 139104597278908) (lf 123159127523406)) (node (lf 1876137) (lf 14832804051) (lf 3539287) (lf 1876137)) (node (lf 106114751783085) (lf 123709823844512) (lf 10940039198) (lf 106114751783085))) (node (node (lf 13624369291) (lf 103916399648923) (lf 139104933028083) (lf 117660227125306)) (node (lf 711654513434574986) (lf 1630279) (lf 3391773) (lf 15033172058)) (node (lf 8486322024707362447522) (lf 53332287348761) (lf 3375473) (lf 8486322024707362447522)) (node (lf 102816485367955) (lf 2007269) (lf 133051511095326) (lf 102816485367955))) (node (node (lf 12013707411) (lf 106115557187757) (lf 1761463) (lf 12885729344)) (node (lf 88521357582479) (lf 927853687049044106) (lf 3457327) (lf 15436914790)) (node (lf 90068884532266470469812234) (lf 136904298930377) (lf 10939990040) (lf 90068884532266470469812234)) (node (lf 16443187381) (lf 136905372803273) (lf 15033720928) (lf 16443187381))) (node (node (lf 47832447049751) (lf 1581121) (lf 1024091) (lf 1597541)) (node (lf 864779649745649816) (lf 7584096335) (lf 3506497) (lf 136355146301546)) (node (lf 12685025453) (lf 53332555767837) (lf 133051108442136) (lf 12685025453)) (node (lf 1515577) (lf 68727060930667) (lf 113261375242286) (lf 1515577))))) (node (node (node (node (lf 1204359) (lf 66524279136297) (lf 139104127639725) (lf 15369355310)) (node (lf 100615582834823) (lf 175926223011896) (lf 876635) (lf 15705071722)) (node (lf 811043) (lf 925793) (lf 3293509) (lf 136355683172466)) (node (lf 20267261994) (lf 123709890928797) (lf 100066027552796) (lf 20267261994))) (node (node (lf 13355901063) (lf 136902151184537) (lf 7852679219) (lf 15369420854)) (node (lf 1269787) (lf 1728707) (lf 3326211) (lf 136353267253326)) (node (lf 1368103) (lf 16443482325) (lf 3473761) (lf 1368103)) (node (lf 132504104607917) (lf 106994141370980030466244642) (lf 10603749406) (lf 132504104607917))) (node (node (lf 96217938911367) (lf 103366643761306) (lf 9298276040563618513076) (lf 128655343566906)) (node (lf 121506840682651) (lf 113812943986823) (lf 3490079) (lf 16107044954)) (node (lf 11879653543) (lf 136903762043093) (lf 3309941) (lf 11879653543)) (node (lf 6863008549520194945170) (lf 1612345848116068390) (lf 12214255651) (lf 6863008549520194945170))) (node (node (lf 15944596496403) (lf 139100906021037) (lf 1693419988130136120) (lf 133053792796736)) (node (lf 87421510402190) (lf 14832738507) (lf 3359031) (lf 16643981413)) (node (lf 102816082649227) (lf 9150562459341049888920) (lf 10201096216) (lf 102816082649227)) (node (lf 1396146674501828646) (lf 7315742819) (lf 16241279011) (lf 1396146674501828646)))) (node (node (node (lf 1335435) (lf 66524816023577) (lf 8855504637150434525356) (lf 133052584837166)) (node (lf 118208171532423) (lf 106115288670369) (lf 8389566557) (lf 16241942642)) (node (lf 1859747) (lf 963886882651390098) (lf 3342667) (lf 1859747)) (node (lf 97318524510351) (lf 139103053717661) (lf 10469720092) (lf 97318524510351))) (node (node (lf 1138699) (lf 9150449853405433495704) (lf 134706483716275) (lf 133053121708086)) (node (lf 50029859659787) (lf 1679555) (lf 3514795) (lf 15369683030)) (node (lf 88859811120682653817520134) (lf 1540279456911474758) (lf 3162467) (lf 88859811120682653817520134)) (node (lf 1080961229026328744) (lf 8929278099347788546210) (lf 10603937822) (lf 1080961229026328744))) (node (node (lf 783713206178758790) (lf 68723839311931) (lf 2040023) (lf 138550948364346)) (node (lf 157232243359766) (lf 8486466154191170060422) (lf 3260709) (lf 15033213024)) (node (lf 15637815465) (lf 123709622509721) (lf 3424633) (lf 15637815465)) (node (lf 4094107701) (lf 15504007335) (lf 12886237248) (lf 4094107701))) (node (node (lf 954862087519248530) (lf 106115557073053) (lf 16712114393) (lf 13826023502)) (node (lf 106113677910169) (lf 183623744045126) (lf 3522871) (lf 128658296356966)) (node (lf 6862972516324592599178) (lf 6107586587) (lf 10201284632) (lf 6862972516324592599178)) (node (lf 101717107957927) (lf 129207851638955) (lf 16912449571) (lf 101717107957927)))) (node (node (node (lf 873787397950750854) (lf 106115288719513) (lf 202317723697256) (lf 105565330604086)) (node (lf 7896026205551422750854) (lf 106115221553312) (lf 139104127525053) (lf 16913031292)) (node (lf 1482915) (lf 7852499029) (lf 3359063) (lf 1482915)) (node (lf 96768768688270) (lf 1843297) (lf 133051376877596) (lf 96768768688270))) (node (node (lf 11476787339) (lf 3959840795) (lf 2007157) (lf 12482797626)) (node (lf 102814874558603) (lf 1745101) (lf 3424537) (lf 133055269191766)) (node (lf 100616656707719) (lf 1777753) (lf 3506535) (lf 100616656707719)) (node (lf 1466419) (lf 1876195) (lf 126454441230366) (lf 1466419))) (node (node (lf 5570207763) (lf 95509714830349899919687724) (lf 1990839) (lf 117660629778496)) (node (lf 157232243359766) (lf 99740291233316286277107722) (lf 3162411) (lf 133055940280416)) (node (lf 58827026571307) (lf 136904298930389) (lf 3416479) (lf 58827026571307)) (node (lf 12148170901) (lf 136905372803303) (lf 14362632278) (lf 12148170901))) (node (node (lf 47832447000599) (lf 139100905906333) (lf 1121530463204868280) (lf 1597530)) (node (lf 123705863938201) (lf 113813011087502) (lf 3375425) (lf 138553901154406)) (node (lf 11879686315) (lf 68725987057755) (lf 126454038577176) (lf 11879686315)) (node (lf 12282388647) (lf 1062978719843958954) (lf 105564793733166) (lf 12282388647)))) (node (node (node (lf 10134610055) (lf 136902151184565) (lf 16175169712) (lf 117659958689846)) (node (lf 972865490711134356) (lf 680003) (lf 139104060407996) (lf 126457662455886)) (node (lf 1482925) (lf 14295916693) (lf 3244381) (lf 1482925)) (node (lf 132503030849709) (lf 15101296800) (lf 95668115193886) (lf 132503030849709))) (node (node (lf 13624500363) (lf 103916399583387) (lf 139104664576213) (lf 12482986042)) (node (lf 837755303000948874) (lf 56630687948871) (lf 3359007) (lf 827482)) (node (lf 8486285992611741450374) (lf 66526426882073) (lf 3441009) (lf 8486285992611741450374)) (node (lf 133603213615283) (lf 1892455) (lf 136350046027806) (lf 133603213615283))) (node (node (lf 10403111059) (lf 106115557187741) (lf 1117025763931635894) (lf 15369502784)) (node (lf 87421577519247) (lf 1053954476615417994) (lf 3506479) (lf 15705350250)) (node (lf 102816082665643) (lf 123709622395033) (lf 95667712540696) (lf 102816082665643)) (node (lf 12685058197) (lf 136905372803241) (lf 1335397) (lf 12685058197))) (node (node (lf 87421443301523) (lf 175926223011896) (lf 1024059) (lf 1876163)) (node (lf 1008894837821505688) (lf 794703) (lf 3522881) (lf 138554169589866)) (node (lf 15906250925) (lf 53332555702301) (lf 136349643374616) (lf 15906250925)) (node (lf 35737953558581) (lf 139104396091627) (lf 117659421818926) (lf 35737953558581))))) (node (node (node (node (lf 1335431) (lf 66524279136281) (lf 139104396091597) (lf 126455514972206)) (node (lf 100615985488019) (lf 106115557171377) (lf 876603) (lf 16107044931)) (node (lf 1368227) (lf 1728595) (lf 3342661) (lf 138554706460786)) (node (lf 20267261990) (lf 139103322218701) (lf 102265050841116) (lf 20267261990))) (node (node (lf 13356032135) (lf 136901614182553) (lf 7718199347) (lf 126456051843126)) (node (lf 32437673631771) (lf 1859779) (lf 3350935) (lf 138552290541646)) (node (lf 30239724199943) (lf 14832803989) (lf 3490145) (lf 30239724199943)) (node (lf 132504104607913) (lf 133606435250403) (lf 13087522846) (lf 132504104607913))) (node (node (lf 113810124955783) (lf 102816283967642) (lf 9150688575524852891828) (lf 131953878499386)) (node (lf 121506572230805) (lf 127008023109831) (lf 3522847) (lf 16241279066)) (node (lf 12416524455) (lf 119311441764505) (lf 3342709) (lf 12416524455)) (node (lf 8929043885775664726162) (lf 1612345298024710182) (lf 12215148598) (lf 8929043885775664726162))) (node (node (lf 29139004497941) (lf 139100906021021) (lf 13872496542763149099064) (lf 136352327729216)) (node (lf 88521357631641) (lf 15906480331) (lf 3424567) (lf 16644874360)) (node (lf 129205167055019) (lf 6241869907) (lf 13087473688) (lf 129205167055019)) (node (lf 1396146674501828630) (lf 130307900334283) (lf 16241680498) (lf 1396146674501828630)))) (node (node (node (lf 1597579) (lf 106115288719541) (lf 9298226494919463764140) (lf 136351119769646)) (node (lf 118209782210711) (lf 106115490054320) (lf 8389566525) (lf 16643981379)) (node (lf 10773348927599370633250) (lf 1744981) (lf 3359055) (lf 10773348927599370633250)) (node (lf 96218744414351) (lf 139103053652125) (lf 123155772080156) (lf 96218744414351))) (node (node (lf 2885902347) (lf 1531963) (lf 16309313715) (lf 136351656640566)) (node (lf 50031738740763) (lf 1745091) (lf 3547567) (lf 126458199326806)) (node (lf 100617059377319) (lf 1540279456911474710) (lf 3309923) (lf 100617059377319)) (node (lf 1080969475564880044) (lf 827491) (lf 123155906297886) (lf 1080969475564880044))) (node (node (lf 927828394254614662) (lf 35738221977629) (lf 2039991) (lf 12885450816)) (node (lf 157232243359766) (lf 14564270279) (lf 3309861) (lf 126458870415456)) (node (lf 15637881001) (lf 136903762043081) (lf 3449251) (lf 15637881001)) (node (lf 7852204085) (lf 1044962122311188646) (lf 1335363) (lf 7852204085))) (node (node (lf 1237015) (lf 139101174472877) (lf 16712114361) (lf 14362001475)) (node (lf 123705863954585) (lf 13893189830) (lf 3244349) (lf 131956831289446)) (node (lf 8633859947400709554314) (lf 1810525) (lf 123155503644696) (lf 8633859947400709554314)) (node (lf 12416639155) (lf 129758144512202) (lf 16912769148) (lf 12416639155)))) (node (node (node (lf 581639) (lf 136902151184567) (lf 132507057856689) (lf 12214362166)) (node (lf 1253401) (lf 1597507) (lf 139104597410012) (lf 117661569302606)) (node (lf 1417385) (lf 7852433429) (lf 3424599) (lf 1417385)) (node (lf 96768768655502) (lf 193520556802136) (lf 136349911810076) (lf 96768768655502))) (node (node (lf 13624270987) (lf 3959775259) (lf 68727597867093) (lf 13087752250)) (node (lf 102815008776339) (lf 1876173) (lf 3490073) (lf 136353804124246)) (node (lf 127005875364007) (lf 66526426882133) (lf 3539303) (lf 127005875364007)) (node (lf 92487031319405306755432466) (lf 1908965) (lf 128653464518686) (lf 92487031319405306755432466))) (node (node (lf 1812127763) (lf 95509714816837451367415836) (lf 1892567) (lf 12885639232)) (node (lf 88521357615255) (lf 129206509478091) (lf 3359023) (lf 136354475212896)) (node (lf 58827831894059) (lf 123709622493337) (lf 3383707) (lf 58827831894059)) (node (lf 16443154611) (lf 132506789404873) (lf 737315) (lf 16443154611))) (node (node (lf 30238650327059) (lf 9298010295745849426076) (lf 1024115) (lf 15033172035)) (node (lf 123708011454621) (lf 6510207053) (lf 3440961) (lf 131957099724906)) (node (lf 12684992683) (lf 53332555816989) (lf 128653061865496) (lf 12684992683)) (node (lf 12282388631) (lf 129207784521898) (lf 11677491246) (lf 12282388631)))) (node (node (node (lf 11208351879) (lf 136901614280857) (lf 16175136944) (lf 12214550582)) (node (lf 972878684850667668) (lf 811075) (lf 1139544861982818492) (lf 128656685744206)) (node (lf 1876141) (lf 14832836821) (lf 3318163) (lf 1876141)) (node (lf 106114751783081) (lf 15101264032) (lf 100066161770526) (lf 106114751783081))) (node (node (lf 96217938911371) (lf 102816351084699) (lf 139104664576181) (lf 123157785346106)) (node (lf 1286173) (lf 12027664488512300269574) (lf 3408159) (lf 1876058)) (node (lf 8486322021408760414342) (lf 66526963769429) (lf 3457393) (lf 8486322021408760414342)) (node (lf 102816619585683) (lf 57731273252903) (lf 138549069316126) (lf 102816619585683))) (node (node (lf 12013723795) (lf 139101174472891) (lf 2039929) (lf 126456722931776)) (node (lf 87971601793174) (lf 630859) (lf 3522863) (lf 16108003440)) (node (lf 129204361732267) (lf 136904298930329) (lf 100065759117336) (lf 129204361732267)) (node (lf 16443220149) (lf 132506789159081) (lf 15436374118) (lf 16443220149))) (node (node (lf 100615582834835) (lf 175926223011896) (lf 942187) (lf 15435874371)) (node (lf 319523) (lf 925775) (lf 3547567) (lf 133057014022256)) (node (lf 15906349229) (lf 68725987057693) (lf 138548666662936) (lf 15906349229)) (node (lf 35737953558569) (lf 132507057873101) (lf 11677679662) (lf 35737953558569))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13d4298c5570a61 0x1c362ab84bc8e17 0x153c26c470f89ea 0x1c460c1853309b3) (w 0x1c4e36783d30dad 0xa0238ac55709e9 0xd402647178e1e 0x13f625784fc8e33)) (q (w 0x1c7629b871b8506 0x131414184ad09f5 0x1c862a7854c8e3f 0xa0c231872389ee) (w 0x15342a7853c8e4b 0xd461a882b88a7b 0x152a393c55709ad 0x153c29147298e1a))) (q (q (w 0xf4c230472b8a9a 0x1cbe2ab854a8e5b 0x152a398c5570a41 0xc1437747338a62) (w 0x1cde18285b88e6b 0x153425484f70505 0x153c27b473988ca 0x135e38a84d68e77)) (q (w 0xfba38ac72f09c9 0xcb2397c2a3054e 0x12f428a80d106da 0x1cf601982f0897b) (w 0x66239fc4af098d 0x4a40c1474182ce 0x1d1618286c48e87 0x90229dc7270a75)))) (q (q (q (w 0xddc2c947478382 0x1d2e18287498d8a 0x150626d85410985 0x191a125c24b0b19) (w 0x1d3e31f874d860a 0x38a3a8c129030d 0x121c31e47538102 0x70c00a4755890a)) (q (w 0xb1c36047578216 0x23c07247598d52 0x1d6e10181e4811f 0x1d76234853d0829) (w 0x3421fdc3fb07a6 0x1c4069475f8a82 0x5dc0bc84988ec3 0x1d9607880e28ec7))) (q (q (w 0x1d9e07980f50cb1 0xfba3b4c3fd0831 0x1c3c069476b87fa 0x86c091470f8502) (w 0x1dbe1ae839e8edb 0x523b8c04b01c1 0x149a3b9c6710baa 0x1dd627d85278a52)) (q (w 0x144a3bbc1a70529 0x12a427345138a52 0x18f423d864c8953 0x19d42ec80148ef3) (w 0x18f405980b50bb3 0x17bc34a80148ef7 0x19442e680148efb 0x176c33c80148b9b))))) (q (q (q (q (w 0x18dc2e480148bb7 0xaa425385068b93 0xe1c1ce465189a2 0xe7c1ae83570572) (w 0xe1c1c182b88eff 0x12740be82928f03 0x8843b6478384de 0xd1e1a383508edb)) (q (w 0xd462ff804b0d31 0x1e162ec80410d31 0x61c26dc4ab09b5 0x155c272478789f2) (w 0x1e2e38a81e88f13 0x13d23c6c72308c9 0x1e460f4878f8f12 0x7a43c9c4ad09d5))) (q (q (w 0x153c28b4795898a 0xcc43cbc4c10a2f 0x1e6e2ab85148f33 0x12a4260479d8a96) (w 0x13143c981ea8f3f 0x1e8602e80948f27 0x171e30c85c70029 0x61c257c4af09bd)) (q (w 0x187410186b689bf 0xce431747a38caa 0x13123d2c6210c3a 0x80c36b47a7895a) (w 0x48a3d4c6210cb2 0x17542fe8259033e 0x1eae0bd863b0d5a 0x1eb605c804101c1)))) (q (q (q (w 0x1864312877f0c61 0x1bac2f7876c8f5f 0x48a3d8c25b04be 0x1bac2f786110336) (w 0x1ed602581948f67 0x13723dbc7990199 0x12b62628187095a 0x13163d9819f0c21)) (q (w 0x175635685d50245 0x9023d9c5010551 0x12623dcc1090216 0x1db43ddc3b90776) (w 0x17bc091476d8f72 0x8843b685ef8dd6 0x129c26846eb8436 0xfc07044a7821e))) (q (q (w 0x2dc03e80de89a3 0xa3c0ba82408f73 0x97c12147bd84b6 0x1f0639385208f7f) (w 0x176a3e1c7750501 0x17622edc60102ca 0x64a3e2c0b9016e 0xfc07247c782ce)) (q (w 0x59c1f947c98172 0x1f3602580e48f97 0xfc23e7c1a3051d 0x1e1c14043a7874e) (w 0x143e2ab850e8fa3 0xe623e9c79f0195 0x1cfc06547d58f02 0x136626c84e68197)))))) (q (q (q (q (q (w 0x9bc273c1a50525 0xbbc01b804c8faf 0xa8416647d985e6 0x1e663cc80d28fb7) (w 0x1d5432284890d85 0x1f761e983c48eab 0x523efc71f01a5 0x1b23f0c5c30bf2)) (q (w 0x31e02c8327018e 0x174e33685d30029 0x34a3f1c1d500d9 0x4f23f2c1870a82) (w 0x67c0cb413d820e 0x6e412047e7825e 0x12ac29f47e984b2 0x17f419c860e8fd7))) (q (q (w 0x1b641bc86ba8fdb 0x52c14943798b1e 0x76c23782290456 0xb2616482f28b1f) (w 0x8a611681190451 0x8b608b811d0455 0xa0a3c3c7870505 0x1052258c4b109ea)) (q (w 0x52c0d4453b8a76 0xa8415182ee8fdf 0x187c09486c08fe3 0x1fd60da82408fe7) (w 0x103a3fbc3050d65 0x94179440f8772 0x7440ec82428ff3 0x136626c81888ff7)))) (q (q (q (w 0x426485530941 0x5540ac87fd821e 0x5661e8846282ab 0x1ad2191c32300d9) (w 0x1ada3ffc449089a 0x1ffc382880188a6 0x187422a86b48fff 0x116c229862c9007)) (q (w 0x135c14048039006 0x12840004805830a 0x9c17944a18946 0x7a438a84688947) (w 0x20262518198900f 0x79c258c4b109c9 0x41c08481989017 0x804101857c901b))) (q (q (w 0x4ee083813a901f 0x20462f882030be9 0xf1a409c20708c9 0xed41d548158252) (w 0x11c0714817821a 0xe401d83f69033 0x20761fc83f09037 0xfda40fc2ff0da5)) (q (w 0xa0a410c035006e 0xc1435048238406 0x209e1fe83f0904b 0x652255c4ab09f1) (w 0x12ac29f482982ce 0x126a29fc2830957 0x125a415c4350492 0xc142bc482d87fa))))) (q (q (q (q (w 0x20c610185a2905f 0x20ce227844d0c39 0x20d622584490755 0x20de22a84590755) (w 0x61234dc8250d35 0x1e3c0f3453b8a76 0x79a41cc27f0f1f 0x81c038883b8fa6)) (q (w 0x20fe0eb849a907b 0x5de0bb817b0329 0x4fa420c1450329 0x6540cc81450046) (w 0x211621a84989087 0x1272423c213051d 0xf5c20c484987f2 0x1cee39d827e9097))) (q (q (w 0x1272426c3050dfd 0x3c406f484f864a 0x11c02587e090a3 0x1d4e023875290a7) (w 0x54242ac25f0935 0x81c333415185a2 0x14ce2a7853290af 0x81c1e9878b08c5)) (q (w 0x216618f82b88f17 0x6ca42dc04b05e1 0x5341f0485d823a 0xae242fc419083a) (w 0xd2415c48618642 0x3ac1ce48638686 0x219e1ad82b890cb 0xf0a434c2cf0571)))) (q (q (q (w 0xcf4232486b8e66 0x6c408b81ae90db 0x6c60da8246835f 0x612437c1690331) (w 0x12c17a487189b6 0x159c2ad801490e7 0xa540ec82928ab7 0x46408e81ad10eb)) (q (w 0x97c12e839290ef 0x446088801490f3 0xa4c148814b0455 0x21f617f86c490f7) (w 0x91243fc1c1048d 0x1944087488184b6 0x220e19084968ca3 0xb3226cc4d903d5))) (q (q (w 0xed41d4415182a2 0x1f0e3e183968753 0x182a442c4550be1 0x22262fd888785fe) (w 0x1d4445c4530bf9 0x120430684550be2 0x37c077855d0bfe 0x1124307488d80de)) (q (w 0x17c42fa88390406 0x6d40e0824904be 0x18340b58247048a 0x184424286090902) (w 0x1ee2446c88d08f6 0xcec1cb488f81de 0x183c408880a9123 0x1b12405c5f10bea))))))) (q (q (q (q (q (q (w 0x1e5c19748938912 0x1cc0674895819e 0x114c22b83aa912f 0x79c3cf80d28757) (w 0x1e363c6827e9133 0x107a44dc1a70835 0x3cc148489d87aa 0xd741ab82b8913f)) (q (w 0x228e10682829143 0x902433c35510cd 0x662452c1d703be 0xec39e48419082) (w 0x229e23d86108e7b 0x79a454c1b503cd 0xff4308479f8f3e 0xdb419748ab8c16))) (q (q (w 0x155c2638515019e 0x131e295852109fe 0x22b6197879701a5 0x18441fe82fb0c15) (w 0x1ec3db48af88f6 0x11ec1e988aa8f6f 0xaa2455c5350782 0x12242f945078a0e)) (q (w 0x22ce13882909163 0x184445ac47b0bfd 0x227a45cc43d116f 0xe6430048bb84ba) (w 0xf043998468917b 0x1cce303860b07a6 0x1dfa272c73109c9 0xb34177473181f2)))) (q (q (q (w 0x182a45fc5f908a6 0x14a428c48c1860a 0x1ec19888ab1187 0x23161fe88a69157) (w 0x231e19083250731 0x8e40e2800b02d9 0x10443c0849b03a6 0x232621983f702f2)) (q (w 0x15740788357073d 0x1ccc2ce82071022 0x170c46483a11156 0x181c15a85f90c0a) (w 0x3bc04947338be2 0x1cca455c0e101ca 0x183c15e88c7118a 0x17f422488af0c02))) (q (q (w 0x17fc45f85fb08a6 0x229a399c4550c0e 0x1ccc19a83990706 0x22fc2fd88af0c02) (w 0xbec2fd47338bfe 0x17cc3ab82d9115f 0x18441fe860b0912 0x17fc2fc8601116a)) (q (w 0x1ccc1f388b90866 0x13b627f84ec917f 0x1674464c07b1071 0x8ec44685f51022) (w 0x12242f9875704be 0x18443c0849b0492 0x17c430288bf08f6 0x183c2fc85fd08aa))))) (q (q (q (q (w 0x6d422985ff0892 0x1ccc1f388b90866 0xcd43f688bc8e67 0xbc401082ee911b) (w 0x232e0a78294917f 0x17fc30088c51181 0x1ccc45f8888919b 0x233e07c82909113)) (q (w 0x2222468c0810139 0x1532444c5ff118a 0x234e234873b8e76 0x92412f85f51022) (w 0x22d430887810936 0x126a45ac5f90c0a 0x4740e984110f02 0x182c1e988b5038a))) (q (q (w 0x181c2fc86050b86 0x115415a88c5000a 0x7162ff84490c1e 0x202a2e1c0ef0ea5) (w 0x167403d839f01f2 0xcd419e855d0b86 0xb6c21981b5038a 0x17e4466888907ce)) (q (w 0x11542f88003056a 0x112430784530bfa 0xe620e2c7331172 0x69c14745c3866a) (w 0x71622881c48e67 0xb3617788bf0599 0x71415c8403114d 0x7162ff86050bf2)))) (q (q (q (w 0x202e30583050c01 0x1402444c07b019d 0xe94154852d0aa6 0x14d439683c1086e) (w 0x14642ab85290a96 0xaf41e9832d0a2a 0x141428f8544886f 0xf02280c2a90872)) (q (w 0xbe421b451587a6 0x14661fe88b6886f 0x10da281c5030551 0xb3430885fb111a) (w 0x17dc173840305d2 0xf8c2fc86030b82 0x182c30785fd0c0e 0x81c07c855c886f))) (q (q (w 0x22f22e0c5f11022 0xae418c831b1182 0x10842fc8605086e 0x114c22881c5060e) (w 0xb320e2c5190892 0x22bc2fc843785ae 0x10de21b82b88a33 0xaa228cc5190c15)) (q (w 0x3c41cf42a98a0a 0x180e408827e8a0b 0x17d2446c07b03cd 0x217c30546038c06) (w 0xfbc01e82da915f 0x148c1cb48b587e2 0xe0c24b48b986ea 0x229a462c43d117b)))))) (q (q (q (q (q (w 0x22f60e285ff117a 0x23361ce831f073d 0xbca45ec8bd1015 0x97412148d5808e) (w 0xf4420d48d78162 0x181442f88bc91b3 0x229a45ec449038a 0x125a453c5c3070e)) (q (w 0x17e40e288b70f02 0x217c28c48db8c0a 0x22f415c88db0c02 0x114c0e285f90c0a) (w 0x155c25e45198892 0x1cb4077854b0b3a 0xe6415e88a706ca 0xb942fd85ff073a))) (q (q (w 0x182c46382b9086e 0x17f430385f90c0a 0xfbc21a84490c1e 0x71422985190852) (w 0x714224860510be 0x10f445c8610886f 0x17ec16b82b90bfe 0x1cb42a6854f05f6)) (q (w 0x22bc21a85f90c0a 0xfbc21b86010fda 0x71430285190852 0x114c224860f0c0e) (w 0xf5420c41c588a2 0x10de100828287ab 0x1f8a25ec2a7102d 0x4341d4405b80b6)))) (q (q (q (w 0xa96152830c8753 0xeb2186c3bb088d 0xa8416543ad821a 0x71e08581c68597) (w 0x5ba0b6c10902d9 0xa8c16d416f8212 0x4fe083813e85b7 0xb72222c3bb0889)) (q (w 0xee420642dd8546 0x10461dc8410881b 0x214a1f0c3b707c1 0x43441a44478082) (w 0x153608688368a33 0x10e21d5c10d0755 0xa6c16a44398766 0x56e080815a85ab))) (q (q (w 0x4b2081c103036d 0xa6416040ff81fe 0x6de14c82be825b 0x1baa082c1050749) (w 0x203442142bf8f62 0x54615081508583 0x2080c10102a9 0x13240874001894a)) (q (w 0xe96265810e82ab 0x43a252c4cd021d 0x155425d410f899e 0x12d62a784b48977) (w 0x12e225bc529096d 0x154c29644b989fe 0x132e2a985088993 0xe92266c55309a9))))) (q (q (q (q (w 0x152428143a58a92 0x129629c84a4899f 0x142a259c51f0965 0x147c15444d58a3e) (w 0x134e27984d28553 0x2271c4f309c5 0x41c00a400189e6 0x45608a8014820f)) (q (w 0x52086c10d0029 0x42c00a41098212 0x44e08980148217 0x52279c5cf0029) (w 0x166c00a44ff8bba 0x14262ef80148a07 0x52285c5e70029 0x17ac00a451f8bc6))) (q (q (w 0x562f080148a53 0x48a003c0070245 0x44091400d801a 0x48e2e881228023) (w 0x4161d7829f0209 0xeb21d7c2a70751 0xa9c28c43ad876a 0x14b6153854c8a33)) (q (w 0x4321d5c2a70755 0xa5c279410d854e 0x13ce33d84fe852f 0x140a091c67d0245) (w 0x1a0428444ff8b4e 0x1426346850a8a07 0x14a2285c6890a3d 0x1a1400a451f8d22)))) (q (q (q (w 0x14a612f876c802b 0x41229cc3370551 0xf8420f452f8a5e 0xf86207817d022e) (w 0x103e00680070215 0x22622a4c2e90839 0xe40b7454d80e2 0x154e01c80ba8a9f)) (q (w 0x1556232879d065d 0x16742abc0a91111 0x101c42f459b8b06 0x174603d88988b9f) (w 0xbcc177803705b9 0x126c0bf840c8bbb 0x178605882428bbf 0x3422f1c03502dd))) (q (q (w 0x11a22f3c4f50e1a 0xf442f5c2830e46 0x1c3f0467b8832 0x69433ec00d0022) (w 0xa4414982210436 0x121430446898c0a 0x2f2391c1c50dd7 0x2a444b476d800a)) (q (w 0x1f8612f849c8f63 0x17fa3f1c07b0fbd 0x1d42aa47238e46 0x183424085fe8aab) (w 0xc3ed82f2901b 0xb3416e8817806e 0x20de200841c906b 0xcba421c2670935)))))))) (q (q (q (q (q (q (q (w 0x7c083485380ea 0x15561038554914f 0x152c13f882b08c9 0x146c3cd84fd115f) (w 0x22f627a88a29173 0x125a463c14d1195 0x84c0d645df8bbe 0x236e0ef849c9197)) (q (w 0x125c24e81df0619 0x237617283ee83bf 0xae233ec6050cf9 0x12721c7c38d071e) (w 0xc7c44148df82f6 0x90a470c1df1107 0x239618688e383ae 0x10e2168c2d10831))) (q (q (w 0x73e2308469039e 0xe06267851d0701 0x133e13f8775072d 0x5ba28ec1d70619) (w 0x9123bac24704ca 0x1ec06948e784be 0x23ae21483f091d3 0x180e124825f0c05)) (q (w 0x23b642f83df0831 0x914477c1d3038d 0x1da2479c24711e3 0x81c0f348f585a6) (w 0x23de0da81c10be2 0x5ac47cc0b50489 0x23f615e832c91f7 0x10ca47fc1630821)))) (q (q (q (w 0x23fc1f7490187d2 0x58c12248ff87ee 0xe7a482c25b1207 0xf5c25e490791ea) (w 0xff43b488b507af 0x17fc48386ea916b 0xbf4300880d0e46 0x8342f54909916e)) (q (w 0x182c303890b87a6 0xcc403a8884921b 0x7ec234854b0f36 0x24342fa88790522) (w 0x114430383d3057a 0xd241ae85fd0aba 0x12242f9839f066a 0x17fc15982b10c1e))) (q (q (w 0x18044068723073a 0x21e6484860b05fa 0xf7c21f82650cf9 0xff43b4882d093a) (w 0x122424285f30c12 0x203439188b70bfe 0x20ae415827e9213 0x243630484850bfd)) (q (w 0x19ea484c909110d 0xcf4443890f87fa 0x22dc2ff84850c12 0x183c07885f5041a) (w 0x180443c80ef0aba 0x1826406888b05fa 0x115427a85c10505 0x3e42fa80d10e1a))))) (q (q (q (q (w 0x2a443c880d0c1e 0xe2c2c186090b3a 0xbf430089090bfe 0x11443034879916e) (w 0x130428b8331057a 0x157419e8073112e 0x2a4406860f10f2 0xe2c2c186090b3a)) (q (w 0xbf430089090bfe 0x1826406888b116e 0xd161a783450571 0xd3e1b083590571) (w 0x12721acc3ff0831 0x126a1b0c40504ca 0x71a43cc44104c6 0x221e120824500c2))) (q (q (w 0x19f2445c1750351 0x1f0a484c27304ea 0x1c6c295424d849a 0x102424c471b872e) (w 0x244e12d828e9223 0x182630484491019 0xb3248ac2d705dd 0xae248bc2ef059e)) (q (w 0x5e40b6491985ae 0x247620284989237 0x166a429c33b10a5 0x166e344889f01da) (w 0x1a2615c840303bd 0xe5a161c2c305dd 0xacc1c8472b8e56 0x248612f8240923f)))) (q (q (q (w 0xa42491c0a501a1 0xf243b4492584be 0x85c1484927897a 0x216617288589253) (w 0x6da16cc2d905e1 0xae20dbc3c30036 0x220e1fe88f51106 0xf8642f82e707c1)) (q (w 0x91a44dc3d91135 0x774051492b8386 0x81c2ae859b0516 0xb4c33e846903f6) (w 0x10640d381a507a2 0x1c842348811083a 0x17fc29585230e7e 0x71420c83d1072e))) (q (q (w 0x17f422a85f107fa 0x112430784530fda 0x203445b88c1121a 0xaa42a240a38c02) (w 0x18441ba85fe8a47 0x1da22cdc0a30c02 0x127448481c507be 0xddc2c1836f07fa)) (q (w 0x166c40685ff1016 0x17fc37586010146 0x6de0db83c08147 0xbca0e2c2b50819) (w 0xc2c19742c5858a 0x18063ab82428b37 0xc2e039830b1159 0x1772308c7810d11)))))) (q (q (q (q (q (w 0x23d42ee4689859e 0x22123f6c2b1059e 0x15741ad860f040e 0x90a408c72306ba) (w 0x167422380b70c06 0x23dc197836d01aa 0x17cc22a85f100ea 0x1cfc276879b0912)) (q (w 0x11a42a8854b09fa 0x114430383d31022 0x17fc30485fb05e6 0xb3c19a860b116e) (w 0xd6c1a485fd0c1e 0x2034391835d0aba 0x18c48040d58146 0x90c24c816b0176))) (q (q (w 0x180c0da84350482 0x1c8427a81e708c6 0x1ec260870d0952 0x160c2ff859d0aae) (w 0xcf42f544478be2 0x3c42ae85f50aaf 0x181c1e9844701de 0x112430785c108a2)) (q (w 0x17f424485f308aa 0x182c40685ff08a6 0x3541cc838b073e 0x17fc37588b70146) (w 0xac4441868881ab 0x17fc22388b08b07 0x17d419e890e888f 0x111c07780f10aba)))) (q (q (q (w 0xe2c1cf84550b82 0x114c2fe83d10732 0x1da41ed860f0b06 0x35439185f90c0a) (w 0x28c30485fb101a 0x28e2ff86eb116e 0xe7c1ce835b0f01 0x111e21f849881ab)) (q (w 0x157615c82e90831 0x101c24b84730831 0x160e0be849888e7 0x167608c811d0359) (w 0x186a2e0c42d07e9 0x11ec30f45f185fa 0x17d60b582448be7 0x9322fdc4850c51))) (q (q (w 0xbfc315424d86ea 0x180e0a981848bff 0x94e129837f0f85 0x91a302c20d0c5d) (w 0x5ac123460782ce 0xd0410684ce8c13 0x182e26b8184899f 0xae2307c71701a1)) (q (w 0x91a1c2c389070a 0x171a344c24503a6 0x1c3128011001a 0x1c5e0b382448dd7) (w 0xa92391c04305e9 0x4fc0cc43198632 0x9cc24d480d9082 0x1e6603987989023))))) (q (q (q (q (w 0x221605880eb01c1 0x1172456c04b05e5 0x902458c3a90866 0x9c45648b7837a) (w 0x2e405b85c69183 0xfc417382da91ef 0x148c0e7490187ee 0x148e31286ea839f)) (q (w 0x1bae134821b0521 0x21a2484c1c30485 0x21a617882f305ca 0x18ba134c2690521) (w 0x20ce1a0833b1066 0x4fa2f5c3d30bd5 0x4cc0c9490d8292 0x9140308240925b))) (q (q (w 0x24c605480d0925f 0x1514081847d0871 0x1072270c1cb09c2 0xc142d749338346) (w 0x13417849358b72 0x24e60928186926f 0x42a49dc1d7038d 0x107249ec05f003a)) (q (w 0x137c29b493f833a 0x250609484df878e 0x42a3c8c7910505 0x8043c8494380be) (w 0x1ff60b987fc8f23 0x6624a2c16511e5 0x21ca4a3c109020e 0x1762439c2a10546)))) (q (q (q (w 0xfba4a4c08d0112 0xe4248dc3f71236 0x252e24d849905d2 0x60a4a6c3050d75) (w 0x69448944d789ae 0x2546182850a929f 0x24a3bac7750485 0x1b3a049c0030016)) (q (w 0x2042ec49538252 0x11c164495580fa 0x102e205849c8593 0xfda4abc3db0831) (w 0x1a624acc3f105ce 0x2576353895b88f6 0x1c0e381847b0d89 0x257e36c847b0d75))) (q (q (w 0x1c0a4a9c9530c41 0x1ec387496185fe 0x259603d87e492c7 0x259e31f847d0db1) (w 0x25a6334847b0cad 0x19624b5c30512bd 0x25be331896d860a 0x25c62df847b0b59)) (q (w 0x16ba39ac7350d9d 0x1c28449738ba2 0x1a4bac6e3001a 0x25d24bbc19f0336) (w 0x103a4bcc19f0336 0x17224bdc19f0336 0x25f6320800d000e 0x25fe040804501c5))))))) (q (q (q (q (q (q (w 0x1c08481070325 0x229a4c0c123001a 0x229e0ca81930066 0x9124bec01112f9) (w 0x24bc45349838172 0x26060088980930b 0x5744c2c9850489 0x1c00684fe930f)) (q (w 0x16ce2d980110b66 0x262624c83250619 0x442e6498b893a 0x173632e8007001a) (w 0x197603e80b701c9 0x263601f80450229 0x263e32c82fd0ca5 0x902395c72b08c9))) (q (q (w 0x14b40f783f102fe 0xaf432a499182c6 0x14b448049938cbe 0x265e0ec8240932b) (w 0x26660a581470325 0x994202898906c1 0x266e29883c29313 0xa924cec265110d)) (q (w 0x213c186499f8636 0x26863b18179109f 0x1a8a4d1c2fd0d4d 0xbfc38049a585fa) (w 0x24fe204893e934f 0x57c4d4c40507e1 0x5740bb82449357 0x265e0e88996935b)))) (q (q (q (w 0x2092222c84f0889 0xddc2cc482585fa 0x3bc071459986ea 0x26be20f8824909f) (w 0x3924d8c3fd0835 0xbf436849b3808a 0xbf435d49b58d3e 0x26e64d186d8936f)) (q (w 0x19b407882fd0cf1 0x1a6c412881e8cf3 0x16341bf86ca8d37 0xc14380437f8b32) (w 0x38401a82448b33 0x24f4121481f8172 0x10ec24c493d81c2 0x24f640f893c9377))) (q (q (w 0x20405083230135 0x26f612c82908647 0x59c4dfc2e90819 0x265c4e0c49b0932) (w 0x98c12049c383b6 0x271e0b38900938b 0x22c24e4c16707ed 0xacc1c948b188a2)) (q (w 0xdfc1bc49cb8562 0xdfe4e5839c86f3 0x10cc0b384510751 0x4c4848063125e) (w 0x12644df849a8753 0x9644e18290937f 0x10cc229899e9387 0x7401181969397))))) (q (q (q (q (w 0x6840ce85b2939b 0x27461e98414939f 0xa3a4e9c42d0979 0x12042d649d584be) (w 0x236c41649d78b76 0x98c24c48db87fa 0x12142db49d98882 0x27641fe89db8b5a)) (q (w 0x1da423f85b693bb 0x277e22485bb07ba 0x27524f0c3dd083d 0x277c2d949e3834e) (w 0x120c2dd49dd93ba 0x27742d0844913bf 0x30625d80c093bb 0x16b225dc3fd0931))) (q (q (w 0x15524f2c5a10912 0xcf42b04555867a 0xcf42af49e78c96 0xcf428f49e98c5e) (w 0xcf42b749eb8ab6 0xcec36b49ed8672 0x15aa4f6c9ed0afa 0x27b435b86ab0682)) (q (w 0x65c01a819293db 0x27be450839e806b 0x16ce0d381a50b65 0xbc24f8c4510b75) (w 0x17724f9c2b105ba 0x21cc2e945dd8562 0x59c45249f5820e 0x27e6201849c93ef)))) (q (q (q (w 0xeb249bc8bf126d 0xed428c43ad854e 0x14b61da852c8a33 0x1baa1d5c3b50755) (w 0xa8c42c46eb81e6 0x103e008840e90b3 0x2642270c42509c1 0x4744c44991823e)) (q (w 0x21a618f88689313 0xc8a4e1c11d1385 0xaac45a43238232 0xfc401e82da916b) (w 0x48c20749fb87de 0x70e0e183a8881f 0xc8a1d4c00b1289 0xac445a4323800a))) (q (q (w 0xf3421784bc916b 0x244e1168912928b 0xb7228ec42b0a39 0x19044be49fd8076) (w 0x1db6001876c92fb 0xa3a4ffc22d051d 0x280e4c08a01841e 0x2816109820f1301)) (q (w 0x19f21e2c2bd0789 0x106a503c213041e 0x1bd2504c3b70772 0x1f6a505c6a7057a) (w 0x283645689f393e6 0x1a92507c03d05e1 0xf40b64a1185fe 0x22ca01ec3f107de)))))) (q (q (q (q (q (w 0xa1c24c416d81d2 0x22ce02382c4850f 0x13fe024804309fd 0x1042509c0490ff1) (w 0x1c12208c3f112b2 0x251a50ac6f107a6 0x25dc0068a178022 0x28660cd819f0246)) (q (w 0x25dc00680110a05 0x197c107819f0336 0x4428f49778db6 0x286e3738007001a) (w 0x52c0cd820f042e 0x287e0788290943b 0x1072510c23903f1 0x17405d4a238812))) (q (q (w 0x289e06280fc944b 0x2602514c033009d 0x90a515c25b04b2 0x153c1214a2d80ba) (w 0x96408e87e9145f 0x17409e81f89463 0xff43f04a33800a 0x211e0d38846946b)) (q (w 0x107a51bc4090939 0x11144884a3987be 0xed45024a3b8812 0x6440f68240940b) (w 0x28f617f86a283db 0x440864a3f8dfe 0x29061da8007001a 0x41a521c1b9081d)))) (q (q (q (w 0x62c14741078022 0x13c2522c2590fd2 0xec05d44a5894a 0x1872278c92f048a) (w 0xa841774a4793d2 0xf4c2314917922e 0x292e0b389849493 0xa9c15182ad11fd)) (q (w 0x2026024880891ff 0x96c0b187471311 0x293e1b28398949b 0x26fc4c581c50619) (w 0x289e5138290838b 0x29460e2817d1315 0x294e208817d07e1 0x16a252ac19f1259))) (q (q (w 0x59c52a4a57857a 0xcf403a880694ab 0x26645204807840e 0x98c1214a59932e) (w 0x34008855a94b7 0x156e2b980070ae6 0x4400680070029 0x1c08445738dba)) (q (w 0x4a430d4a5d8022 0xaf426f4a5f8d3a 0x1dcc09485d30746 0x113428182ef0a12) (w 0x113c22585c70892 0xa8400483fd0d0a 0x17e41518013001e 0x29c2c643a38932))))) (q (q (q (q (w 0x137e18f8390814f 0x149c23f83970da9 0x15822e9c18509ba 0x192431e863b0616) (w 0x174c0a98157048a 0x17744ee80a3136a 0xb3c26f816d018a 0x126c1b7831f0572)) (q (w 0x113419a834f10ce 0x101c20b84750892 0xe8c24c83b907fa 0xa3c0d287cf0522) (w 0x209c23f857282af 0x3400389750212 0x110452081230022 0x1ccc0ab83bb0876))) (q (q (w 0x25f20abc28f034a 0x25d412f83a38906 0x97c13783a289bf 0xee420c43a384d6) (w 0x112426f43b7876e 0x137e0ab826f04d6 0x9bc26f83b70021 0x27820abc15704d6)) (q (w 0x29a0abc157034e 0x121c4be40a7815e 0x25d408483a30482 0x4400385730246) (w 0xff4204800d081e 0x55c111821d0772 0xa1c20d43a38892 0x55c238846f0746)))) (q (q (q (w 0xa1e12f849882af 0x19121d1ca091301 0x15aa238c48308fe 0x160226fc07b00e2) (w 0x1872055c0ab015e 0x174e26f855f00e6 0x3400880070a05 0x9ac14845dd8db6)) (q (w 0x191600889748bf3 0x24c236dc1290fc9 0x4a437944ad895a 0x1ec30947338c5e) (w 0x25d622984550c76 0x27424dac07b03d1 0x58c4d4453f8a7e 0x27860a981829353))) (q (q (w 0x151a438c8710985 0xd7c1cf44e389c6 0x10da2a3c0ef06bf 0x1dba3c7c2010f1e) (w 0x5043284a6181de 0x298e09881968ca3 0x14ea532c4890d51 0xc14355453b87a6)) (q (w 0x24f649e80de94cf 0x24f2534c4810d51 0x1aba535c0b101d6 0x54c4024a6d8ea2) (w 0x29be09c8772900b 0x1dca538c0430329 0xfac1784a73808a 0x6840ce85d494eb))))))))) (q (q (q (q (q (q (q (q (w 0x29e616b83f294ef 0xe8440e4a7b87fe 0x29f611085d4903b 0x1e8a53fc2ff0d2d) (w 0x1e42504a818892 0x66c0e885d480f3 0x12861498291033e 0x18ea541c4950839)) (q (w 0x243420f4a6594ca 0x2a1e24286a8950b 0x33a486c01f1219 0xae2544c70d046a) (w 0xe7251cc4071472 0x1e32545c38b01ea 0x30425f4a8d8b86 0x74e0e9883e8183))) (q (q (w 0x233a25fc43b0935 0x170c234483f8436 0x233e21a8a488b87 0x562524c73f01a1) (w 0x1dc03c41598e42 0xe24433839e80ef 0x4a426b4079873a 0x2a3e21e849a8713)) (q (w 0x16aa548c3fd0839 0x18c4e54a938ba6 0x32c2a84a958866 0x5d40be83f28197) (w 0x76c0ec8498952f 0x2a660a6876883b3 0x274254dc3d90ed1 0xf7c15c44ab8956)))) (q (q (q (w 0x2a7e45a8780953b 0x1c22432c38b10c9 0x1b0a550c6fb08f2 0x1612551c47b08f2) (w 0x11dc3634aa58406 0x12043834aa788f6 0x1b22554caa70d96 0x23a2555c70908f6)) (q (w 0x2ab64da84eb0f4e 0x23a2246c48d0f19 0x59447c4aaf8e7e 0x2ac62a0818891f3) (w 0x11fc37e4ab381a6 0x2ade0248196956b 0xcca2f3c5e70505 0x23a255cc299053a))) (q (q (w 0x7fc1414abb90e2 0x2af619a809e83ff 0x1e7e03d879f1111 0x225212bc4a504ad) (w 0x10c42044a586ce 0x11e423b86f8912b 0x205615e8814957f 0x1742438c87101a5)) (q (w 0x1240cc4ac1836a 0x1df423b85089587 0x2b1e19c86c8958b 0x208a564c2030e35) (w 0x2b362958acb89fa 0x16ea55acab50e0d 0x1d441c4acf88ee 0x12143654ad18402))))) (q (q (q (q (w 0x157a37ecaa30dfa 0x158a302c80f0c0a 0x18c2407c80f10ae 0x1d42ac45f38be6) (w 0x256a42bc32b0ba6 0x29724d1c9a305fa 0x199252ec123001a 0x100c53c4aa38902)) (q (w 0x4400680ba94f3 0x120424286f895a7 0xfbc151891895ab 0x2b5e24086fe9233) (w 0x120456a88fb0a11 0x1aec24086d491f7 0xae4203849c95b3 0x11ec35c4adb871e))) (q (q (w 0x2b7e24086b495bb 0x1b0a56ecadd0d51 0x1b141fe86c388fe 0x195a570c6c7060a) (w 0x12044264aa39546 0x10d41b7872a95c7 0x2b9e242857295cb 0x902368c4850da1)) (q (w 0x1e5c4744ae98c06 0x28be51782408f2f 0x1a7a322c6e30c89 0x1b1a34fc699090a) (w 0x1a8a361cad50d86 0x9244024ad58902 0x2bae1218247100b 0x1a62576c265146d)))) (q (q (q (w 0xca40364ad595aa 0xcc05d432980b2 0x2bc623b86b495df 0x7340b9814304ad) (w 0x1b1424286f695e7 0x2b5e56b86c48def 0x2bd652e8ad3048d 0x2bde1be837b0a0d)) (q (w 0x2be635d84890c7d 0x1de4244847d0d95 0x2bee10187de8ef3 0x2bf631984890cad) (w 0x118251bc275146d 0x6121d9c3b30762 0x1ec30f475f8ebe 0xda42524aff8d52))) (q (q (w 0x1236248848c894b 0x124626384a5072d 0x129600180050175 0x2bd2263cadf0d51) (w 0x2bc3094adf881e 0x18e423e86a695eb 0x2c0e24486c89603 0x2ba2582c2fb0dfd)) (q (w 0x226426181b509b6 0x2c1e03d88e915d3 0x11a21e2c1290789 0x187a584c2030672) (w 0x12143584b0b8bf6 0x2a942cb4b0d8d52 0x2a9610186c88b2f 0x2c3e30d82030d49)))))) (q (q (q (q (q (w 0x2c4629182031435 0x2c4e2f7847b0d7d 0x3400380110a15 0x2c560bd8a228a17) (w 0x12f258bc47b0db1 0x1b4435d43d587aa 0x2c6619c84908da3 0x198633084850cad)) (q (w 0x2c6e12081b503d5 0x53458ec17514b9 0x192424386f8963f 0x69c207447188e2) (w 0x121e12f87bb038a 0x1ad437cc47f0d61 0x2c8e1378a3a9643 0x2c96137826b1481))) (q (q (w 0x9ac4df4b27834e 0x12143644b29823a 0x12143604b2b8df6 0xbf45804b2d8dda) (w 0x120c23e87069603 0x193423b86488e0f 0x11ec360464d8e0e 0x1d36244874c8e0f)) (q (w 0x1d1258cc07b1631 0xc143814b2f8912 0x1d363a687449663 0x1922599c1a5051d) (w 0x1582324c4810912 0x1b1a59ac56d0912 0x2cde324863d0906 0x2ce62b684810af5)))) (q (q (q (w 0x2cee30f84890c25 0xcee039833b0921 0x1c2ec44918e8a 0x1b0259ec011001a) (w 0x15da59fc6430912 0x142a5a0c56d090a 0xaf4377450b8dbe 0x15a41a086a48dbf)) (q (w 0x2d1652e82409687 0x122459ec6bf1679 0x29744904b4792fa 0x2d2e23b86449693) (w 0x2c8a3bbc2130eed 0xff401e4b23823a 0x2d3622a8b36807b 0x2aa255acabf1569))) (q (q (w 0x6b45004abf88aa 0x28c451388da969f 0x9041218a5d041e 0x1eec0ab8b231486) (w 0x2d3c59e4a2784be 0x1b0c12f844f1312 0x2afc22a8a270676 0x25c1ca8181169a)) (q (w 0x27540d384908677 0xcec1098b4d157e 0x12465738b3c8677 0x1ae22f7cb4b0bdd) (w 0x6e45184ae795e2 0x200c23b86b89463 0x11de19d81e308b6 0x41a578c26f1665))))) (q (q (q (q (w 0x41e0068123000e 0x278e513821313c5 0x2c8c4f1803d08e1 0xe540c084550a5a) (w 0x11c623b8157012e 0x247223bc583137d 0x122434c458384de 0x224c32346398c72)) (q (w 0x101422285828d33 0x116c3fb489384de 0x277a19dc4710676 0x11c619d85a108aa) (w 0x16fc2d0c455159d 0x278c39b47f78676 0x25c23887f708aa 0xcee19d8181072a))) (q (q (w 0x4f2238c17d0359 0x2943af413d804e 0x247612187f782a6 0x5d43f080c511cd) (w 0x11544f181ad08e2 0x97c14880fd13aa 0x277c0d3882e93bf 0x275419d83950302)) (q (w 0x154a4efcb4d157e 0x290c49082431466 0x154e12f87bb129e 0x5d427883f30d85) (w 0x11642a981ad08e2 0x97c4ea818108aa 0x2d3455f89df1176 0x28ce27883f6944f)))) (q (q (q (w 0x24dc4124acf84be 0x294456783eb02d6 0x116425e844f1316 0x289c08c81a708aa) (w 0x27540c089df1176 0x24de5a68abf04be 0x97c0e0891d0e8d 0x1d1c4f1882e8e8f)) (q (w 0x2afc5a683950302 0x1d1e19d8937042a 0x16863a385bf0b42 0x275422c81a70aa5) (w 0x168445d87370aa7 0x2d343a38559042a 0x139a19dc1810676 0xb944fe426d84da))) (q (q (w 0x7860f0832889cf 0x215a194c04b09fd 0x47444944ff83c6 0x16fe02f8a2c8b43) (w 0x19223a3c11d1475 0xecc0e7482f91f6 0xece1078a44839f 0xfc412083b9081d)) (q (w 0x26445a248578fd2 0x422449ca0903de 0x2092043c08b010e 0x7dc0728951008e) (w 0x121c521816b034e 0x90c0ba81b9037e 0x2afc12f87bb11ce 0x121c12048258676))))))) (q (q (q (q (q (q (w 0x28c44c5817d02de 0x274436448fb84be 0x1fac360891d8d8a 0x1d2c1cb85250902) (w 0x16744c583f9109a 0xe42292c39513da 0xfbc24c82e50886 0x69c1fe8a3514ba)) (q (w 0x116425e8525104e 0x209405c88fb149a 0x97c3dd83950302 0x275419d80ed01d2) (w 0x29721cac44f157e 0x2624361452582f2 0x262c29282411486 0xe54109820f042e))) (q (q (w 0x85e55f825f0f76 0x29341cac40f1691 0x24a447d8213041e 0x85c40f82910526) (w 0xcec0c0825f0f76 0x120c3224217957e 0x85c59b433b92fa 0x9ac2ce8a00842f)) (q (w 0x1d2e0ba816e84d7 0x85a2fcc20f0bf1 0x2b6410bc45b08aa 0x18fa412c45501e2) (w 0x84c4ea44838906 0x24a652b85b491f7 0x84c107828d1125 0x275a449c25f0aa6)))) (q (q (q (w 0x23ea49bc455104a 0x90c2928179090e 0x97c4c587bb11ce 0x15bc18586ba890f) (w 0xc2e36a86ab13da 0x3440a980a511cd 0x150c257873f030a 0x262c38983f9082a)) (q (w 0x27542a9859d0da6 0x60418582150ece 0x97c412821704f6 0x120c49b8459157e) (w 0x1182185c2170daa 0x105438086ff0846 0x134c18185068a87 0x1bc437780ff0612))) (q (q (w 0x6c2a183b1077e 0x1fac3908799065e 0x130428b8ab90986 0x1b2200dc07301a6) (w 0x6c19e87050902 0x24845218141030e 0x34c26184db0c06 0xfe43dd81e300e6)) (q (w 0x97c0c0826b1316 0x116444984c71672 0x168449b88250302 0x3e407b8abf0d86) (w 0x113c22a8b370616 0x3fe10789bc8037 0xd920a0c1ef0481 0x18ea135c39f119a))))) (q (q (q (q (w 0x24c42ca430993ce 0x1b52185c5bb0d8e 0xaf436043658906 0x2cda1d8c3310b36) (w 0x2aa400d829104be 0x149452189208907 0x1eec4c58a51080a 0xe0c186847689a7)) (q (w 0xe740c081ad0b42 0xa4c269821706ca 0x6c2fc84830426 0x9bc19d43659552) (w 0x120c109836504be 0x9be00d8aa90bf2 0xcee32284811679 0x9bc2fc87770fae))) (q (q (w 0x6e227801b1552 0x1042137c3030551 0xcf42bb430382fe 0x115400d43658d62) (w 0x274429e872c8037 0x1fe03f8ac48907 0x6c269c19f0145 0x14f6581864a8a0f)) (q (w 0x4bc0c981670c99 0x4bc3e345439016 0x3dc13b80a30aa7 0x45c08c801b0a86) (w 0x84c283828f156a 0x141e178869a84ef 0x18fa2a1c16710ad 0x26122cdc63b0672)))) (q (q (q (w 0x7e22fcc16711fe 0x62c0b280bb00ba 0x17e231dc2410486 0x28c396c5430336) (w 0x6c25e8ab50c9a 0x10423b3c45904ee 0x19f43e3c25b02ce 0x2ad4326825904b6)) (q (w 0x9dc3b38459097a 0x100455a42778036 0x83c20e8a091302 0x211c05187cf0346) (w 0x2882200c01b04ee 0x4bc3f3819301b6 0xa2c1448a091456 0x9dc00d80a301fa))) (q (q (w 0x1fa06dc40104ba 0xd411c81f9139a 0x2824515812f0326 0x36c14582890146) (w 0x193420082770036 0x26040ae814080ff 0x282442387cf1402 0xf8417740db8346)) (q (w 0x7e44e68151009e 0x64c01a83df0472 0x154c09787e7083e 0x36c1448a2b08b2) (w 0x19340d18a0901e2 0x6c13b807f0146 0x1fe3e38ab4806b 0xfea06dc01b0145)))))) (q (q (q (q (q (w 0x156c28585d5067a 0x28744bb8573098a 0xa4439681fb041e 0x1fc0cd819f04f6) (w 0xd400d84bd01b6 0x67c2f7412f88b2 0xa4406d817b04b2 0x4be01a812f042a)) (q (w 0x96c5038a0500fd 0x6c0978293052a 0xe8a03fc64d006a 0x1ddc05181a310ea) (w 0xa4c0bf841c825f 0xd403f812f034a 0xce435c401b8036 0x115400d40358db2))) (q (q (w 0x3dc39a401b88b6 0x36e22d80da80ff 0x121c29280d903d9 0x275450082131316) (w 0x7e2097c25f0f76 0x290c52d83b301ae 0xa340cd819f14a2 0x4be12f87bb025e)) (q (w 0x1fc56b84831421 0x31424e83f91426 0x10d404889ed01fa 0x1fe02e825f08ee) (w 0x1fc04289510bb5 0x1fa40b2812f0302 0xa341d981f900ba 0x66c5218a5114b6)))) (q (q (q (w 0x97c3dd80db033e 0x3dc31d407f8036 0x66c0cf8a4300fe 0x4bc12f87bb051a) (w 0x50203fc01b01b6 0x2804109898b0a4a 0x97c3dd807f13aa 0x67c2a9407f8036)) (q (w 0x21612f85a10a86 0x1fc14980ff14a1 0x12f4042825f08b6 0x280a03fc01b01b6) (w 0x21642381a3127e 0x36c042845500fd 0x2cdc00d825f0f76 0x1fe1c5839c8037))) (q (q (w 0x1c0435983390da5 0x2462cd864a810b 0x6e22c84550035 0x251a06dc1090821) (w 0x135c14040ff90e6 0x172424485d8825f 0x59c0df824682a3 0x7b62e782b882ff)) (q (w 0x27a10ac47b0ef9 0x264c3294277859e 0xe8e42489d08513 0x3fa03fc0f700fd) (w 0xac452740ff8096 0xf7e0b381a88767 0x1842020c04105b1 0x13fc54943498692))))) (q (q (q (q (w 0xfee0d28a5c87c3 0x2382200c49509e1 0x44c06d448385ce 0x24e04980e481b7) (w 0xf7a06dc10d01b5 0xfc420c814d02ea 0x59440643df883a 0x13162248886890f)) (q (w 0x246a27fc82101c1 0xff44fd450b90e6 0x156e40786148a87 0x15ce03882010fbd) (w 0x1522174c2e910bd 0x33a2a4c2e5152e 0xac448f459b8f2a 0x173e1fe885e8b93))) (q (q (w 0x1a122edc4850db9 0x29457545ef890a 0x1936054875e8c77 0x103a33ec1290fa1) (w 0x180236ec1bd02ba 0x1b74121460191f2 0xd341cf46dd848a 0x2cc0848240869b)) (q (w 0x180647c86010eae 0x1e2396c0f30455 0x594084407981ea 0x1bbc094862a8e6b) (w 0x1d9e03887908ddf 0x1bb22edc5db0d7d 0xf944e84777890a 0x1e5625a84f687cb)))) (q (q (q (w 0x244a3e3c7330959 0x11de12f89bf08ee 0x14a23efc87710f5 0x97c3e781a3130e) (w 0xfee0d383fa8f9f 0x103a2e7c7bb0b9d 0x24844c281bd033e 0x1f9e12f87bb02ce)) (q (w 0x662405c3fd1265 0x6fc0f9810b003a 0x11ce2398866904b 0xf862e983e10b3d) (w 0x34a26cc12909b1 0x17442d445d38e7e 0x189a2d4c6970c36 0x1a5e35785b50ba2))) (q (q (w 0x17462ac85d10abd 0x2602423c01f027d 0x2a12424c223043a 0x215e0c98195003e) (w 0x21ce0c9890d0329 0x1aba43bc54d0c3d 0x1b6e2d5861d0db6 0x1b52449c1671465)) (q (w 0x1e5404c48f9860a 0x50c3fe47958506 0x61402b802f0032 0x12bc06980d1030e) (w 0x23fec1cd0e7e 0x61402b8019005e 0x1c9c06980d1030e 0x1ff414040018e1a)))))))) (q (q (q (q (q (q (q (w 0xcc200cc4fd0506 0x31c04e402f8576 0x2e430440578736 0xc844218b36813b) (w 0xff4554439b9552 0x2aa2304c3050dfe 0x29ac36a8609093a 0x99c55447fd8d1a)) (q (w 0x1ff659b86c30ffa 0x1b8c36188831099 0x99c36189f90d1a 0x23ee55486d5166e) (w 0x1bfc45184730e09 0x34c38684f5147a 0x11ce039868d0dc6 0x21b2451c2d70d85))) (q (q (w 0x1c3439084f51056 0x1b1a415c20d0982 0x22e444b832f06da 0x219c382820d1056) (w 0x15ec03984731146 0xe7407b80f50cca 0x1a3435a88fb1552 0x1b8c3fe85bb066a)) (q (w 0x218c1a5848288e7 0x22ba241c68d0dc6 0x99c32448a389ea 0xb8418a849b0702) (w 0x149c2328397086a 0xa0c27b84fb0e42 0x2fc34586e1041a 0x120c36a848b066a)))) (q (q (q (w 0xb9c1a3857b0e0a 0x11cc34686e311c2 0x154439f876085c3 0x18b421a820708ca) (w 0x1994138801b0936 0xb9c1a3857b05c2 0x1a34371870511c2 0x11cc3fe85bb066a)) (q (w 0x12741338b3684e3 0x1b8c138834505ce 0x9c655484730d1a 0x1b8c1a288e50935) (w 0x1b52170c9f90d1a 0x1cc17d857b1142 0x54c17786a310e2 0x1ad415c82cf048a))) (q (q (w 0x1bfc38b860d05c2 0x1a3437189f91106 0xa0c579828085c3 0x1c3426d84f5030e) (w 0xc56068875f0986 0x904225851d0935 0x28c4e38167097a 0x179437088bf062a)) (q (w 0xb84052822f0916 0xb8405985090d86 0x16ec55482670d86 0xe6c13880bf0ffa) (w 0xa3c0b3859c84e3 0x11b418681db114a 0x9c43328a350936 0x2aa41cd82670d86))))) (q (q (q (q (w 0x99c2fa4271966e 0x1b0c59b80b51552 0x151421c427184e2 0x1b8c1a5834885c3) (w 0x40a18ac3430d1a 0x154081c43909c6 0x2b4419787950392 0x122422c862d00ea)) (q (w 0x17ac3c688b90de2 0x1c142bd8249041a 0xd541ab849b0d6a 0xc3c245833510c6) (w 0xad444186ff0642 0xc7c363868d0dc6 0x104c18286d50bbe 0x156190831f056a))) (q (q (w 0x15437f882d0d85 0x37a02ac31f0642 0x115c35a41c981da 0xd1448b430f8672) (w 0x1a3437183ef0806 0xf7a190c44b097a 0x255c4c581d904d2 0x31447c86ff07fa)) (q (w 0x1a34371838f0716 0x238c4c5426984ce 0x21341fe89570932 0xe3c1c586d504d2) (w 0x9a6133868d0dc6 0x9a425e83ed0585 0x9a634686e3071e 0x1b8c3228a431389)))) (q (q (q (w 0xd0e1318a2e8587 0x271c3e481f70139 0x10c08543458a5a 0x7d456143479586) (w 0x320fac1bf0216 0xd260b289ad1082 0xad41ac83d903d9 0x2a743b442b58562)) (q (w 0xd5654d84bc8697 0xcca1acc15310e1 0x27742de43818f2e 0xe6e17282da871f) (w 0x360068007142d 0x11ce497873d0175 0x120e0b785e3141d 0x87e113821f14b9))) (q (q (w 0x20d2271c997110d 0x227420f840707b6 0x177e3f88a91083a 0x17d6219852d1161) (w 0x1a122adc6050ab5 0x276459b46058e5e 0x2c5416e882714ba 0x125c24c881705ca)) (q (w 0xf742358417059a 0x146422483b707b6 0x1b0a166c44d0bbe 0x112c22482cd0ed2) (w 0x112456a42cd8fe2 0x109c19942cd859a 0xf6e38386f48667 0x194a01dc03b0735)))))) (q (q (q (q (q (w 0x1f4c0f543dd961e 0x102e132840a83d7 0x131a235c47b1679 0x1dcc53280b71256) (w 0x29ca2efc03f008a 0x11545404649816e 0x1dbc1c2839c8ca7 0x19961ba8396870b)) (q (w 0x1b2110c2211175 0x9741224327864e 0x46408e81aa8d47 0x5bc2f180928357) (w 0x96c0cd89848127 0x96c2ea46f582ba 0x3c4533425b84b2 0x1dbe30582828e0f))) (q (q (w 0x64a031c0630549 0x1dfa152c195108e 0x24c4354479781de 0x4a40c384dd0f4e) (w 0x1f4e2d5861d0bfa 0x1e8c18280790d55 0x162c45d86550f0e 0x299436d83e10fa6)) (q (w 0x4a41de86ad0ce2 0x249203cc5fd0c3a 0x15ac21b865501e2 0x2b7435686710f2e) (w 0x13d403c83050d56 0x299409481870e4e 0x131a03cc5fd0c3a 0x1e43e9c6af08a2)))) (q (q (q (w 0x131c2288a6c80f3 0xa0c27a87270c3a 0x1ff62fe807903f6 0x21c4228815309c5) (w 0x195412f80790db6 0x17f40648a650ffa 0x1b6e4d084e28bfb 0x19c418287310d55)) (q (w 0xf842fe48178d5a 0x3243fe8655102e 0x1ac41cd83f48bfb 0x2a1c040881913a6) (w 0x5f43b98921050e 0x1ee440f845102ea 0x3b436d82930f06 0x1e4112821b057e))) (q (q (w 0x1ff432a825f0916 0x1b6e2fe85ab14ca 0x2ca405b83e91395 0x265c0ed87fb10aa) (w 0x1c1c43d81d103b2 0x205e532825f0826 0x131a40cc7070525 0x16ac36d8079102e)) (q (w 0x1b6e3fe86550bfa 0x5d40be89bb09c5 0x8742ea8819102f 0x17f42d586db0446) (w 0x29943fe865504be 0x29f203ccadd00f2 0xf941e1421b8436 0x13d427c85310fd6))))) (q (q (q (q (w 0x112435b83d30506 0x87635786b10d6a 0x1fac1e1881d13a1 0x13d427c83d30a62) (w 0x8740b382830ffe 0x11e435c421d8d5e 0x1144329821c8447 0x195453280790d6a)) (q (w 0x1924428421d94d2 0x1f2418286ab0eca 0x17f612f822287cb 0x192610e8a650d62) (w 0x11dc35b84350f15 0x15ac22886af0826 0x3e41f084790d72 0x87418286ab01e2))) (q (q (w 0x187435886f90d6a 0x1be435a844914ca 0x70c4e5839c8ca7 0x9040a58b1d03b6) (w 0x194c25082910526 0xebc18286ab0c92 0x1ab437c86b508a2 0x192610e8a6500f2)) (q (w 0x36435489310b55 0x65414a858b0e7e 0xf0c3d5825d0a6e 0x29641e986070482) (w 0x10443ff842f0742 0x108422887e70d5e 0x59c0c08413045e 0x87403c86490dea)))) (q (q (q (w 0x12f22c5ca650ce2 0x97c12d841114aa 0x96e33886f502ce 0x662208c58b15cd) (w 0x194e05c80d914de 0x13c41fb83cd0e81 0x314497865315de 0x59c12084a10e2e)) (q (w 0x36446081988ca7 0xfdc3b984f10736 0x31432984bd1036 0x221c250841103a6) (w 0x96c38b8241125e 0x87432481670b16 0x87653280790826 0x29fa12dc3f9050d))) (q (q (w 0xcc208c7731586 0x64c3d58717125e 0x60411781670e82 0x8740928a6500f2) (w 0x8fc03084108b17 0x8740928a6500f2 0x233c35744118066 0x2c8435c8451137e)) (q (w 0x7ec42486b708f2 0x9040ae818d051e 0x34426087210822 0x299403c84130d5a) (w 0x16ac052858b0d62 0x118c1f080ca8823 0x67c14781fb0436 0x10d421f83d314ba))))))) (q (q (q (q (q (q (w 0x1ab422489bf0d6e 0x114435785ab0826 0x2994120815d0b16 0x162c358822300f2) (w 0x6f44bd81908197 0x19c4065823f00c2 0x49453280790d5a 0x2c8420880a5043a)) (q (w 0x22b453f40cb8b16 0x2dc05c8773004a 0x1e40658a6507ca 0x90c38384a08197) (w 0x64603c8a650196 0x7ec10d854d0ad5 0x187436e819f051e 0x57412181b50d5a))) (q (q (w 0x299403c80cb048a 0x162c59081910b56 0x29942c586b10bfa 0x64622484c68197) (w 0x29406885df0b55 0x86e0b387410c0e 0x49410d842f098d 0xa0c27a870d043a)) (q (w 0x2a1c35881910f46 0x299403c80cb0caa 0x87608c885c8437 0xfc41fc89d10fa5) (w 0xa0c27c87eb0436 0x59c0c886b70f46 0x32c32a8a870d62 0x126203cca6500f2)))) (q (q (q (w 0x209a065c263114a 0x7644c5419182ce 0x88e1a784748437 0x1c921a7c0f50709) (w 0x1adc3d1838587a2 0xe1420c43e58832 0x175422083e4870b 0xff424c84350caa)) (q (w 0xeb2208c0790d66 0x98c208435586aa 0x13da208ca650baa 0x110c143415982b2) (w 0x110e4f088268883 0x265c3fd83fd0a9d 0x26c458641d983b2 0x17540d3828f029e))) (q (q (w 0x1e43598a6504be 0x10240d2841c88eb 0x128603c86b308f3 0x5bc2fa81c3133d) (w 0xa1c42a803907fa 0x6f421f892114b6 0x55c12f84a108ea 0x131c03c86b30ce2)) (q (w 0xff458641c394ca 0x28e2250c49908eb 0x10fc53b843d0d5a 0x175453b841d0ce2) (w 0x1acc26384a1087e 0x20b4586456b80f2 0x2a0c03c86b30b17 0x1acc532826314ee))))) (q (q (q (q (w 0x56413f45ab80f2 0x124c35b87a30836 0x29dc2d584350876 0x29942b5824904c6) (w 0x195426380790d66 0x11d41c241598386 0x10d421d86b70f46 0x195426380790d66)) (q (w 0x1144476441b8386 0x162c22f86ad092a 0x1e435984c70942 0x106c26384210ffe) (w 0x153c120441b8baa 0x6f4131841114b6 0x2994263841b0232 0x7920acc1590386))) (q (q (w 0x10d41f244118962 0x99420489111376 0x131c03c86b302b2 0x1e60e1865514ca) (w 0x2b72031c31b00c5 0x2b2c2a8407980f2 0x13d41d0899a82b3 0xc6e28a865e8387)) (q (w 0x187a1f2c4511551 0x1e4568862d0902 0x32c44382490756 0xfb459b83e507ce) (w 0xf2c59c852d05de 0x6c420dc451075a 0x16b402387970f8a 0xed4153861f11d2)))) (q (q (q (w 0x1c3417983ab00f2 0x2a8c124828109ea 0xf9c065888704be 0xf9459b82ef07da) (w 0x14b422883ad0796 0x106c05b81b088bf 0xc2c0238797021a 0x13d4386845f0902)) (q (w 0xdc1da82a70502 0x2a8c133824905e6 0xf9c065888704be 0x2cdc29682ef07da) (w 0x11441d683cb07ca 0x14640ef82670722 0x32c44389150566 0x14b417783ed07ce))) (q (q (w 0xeb41e583e5166e 0x8c4a141b188a2 0x2c721f2c7410c0e 0xfb614982910296) (w 0x23404483a90b8d 0x1144160408988a6 0x2832046c1650752 0x18b2160c04b08a2)) (q (w 0x18a404482c108fe 0x1f34025808d07ca 0xf3a044c61911ee 0x1f32160c451075a) (w 0xfac42d43a99426 0x20cc1268631093a 0x39c31086150abe 0x3ac06280e90186)))))) (q (q (q (q (q (w 0x14001861f017a 0x2b0c50980e30752 0x230402587410c26 0x22459d40c39616) (w 0xf942fd40898186 0x187c59d88f701ca 0x1f22061c00b0c32 0x171c59d88f7011a)) (q (w 0xf94585408d8186 0x39459d80030c32 0x1d0458540c3811a 0x30c0028003017a) (w 0x298a05ec08d0046 0x1db4046424d8342 0x10fc22e40c38186 0xf9641485fa8753))) (q (q (w 0x9241e3870b0509 0x156c03c8241057a 0xe8428c83ab128a 0xf940c585fb138e) (w 0x186c09281390c4e 0x62e30f86150006 0x187c0c587410bf5 0x2f43b2884f0186)) (q (w 0x2cea046c089011a 0x11401f85c7016e 0x122430f40bd811a 0x18b40b3892a8187) (w 0x62e24284810c52 0x2f406186130c3e 0x23401f80450b8e 0x37c0228942811b)))) (q (q (q (w 0x2c4442860709a2 0x99c37e40bd81d6 0x23459d8a6b017a 0x2242f8408d8c32) (w 0x1f2a044c08d0c42 0x17042c1408d87fa 0xcc41240bd880a 0x18ca061c1f30332)) (q (w 0x191a0f9c64b0406 0x23c2057c6c5015e 0x6a1f2c09d02d6 0xa94051441b889e) (w 0x11d60d0892c88bf 0x11fe43a89c30b39 0x86c271814b0a49 0x97c149829108fe))) (q (q (w 0xa1c1f489208943 0x1144214842f075e 0x1bc450a81b6875f 0x132419c8105061e) (w 0x1a2c19f87b30996 0x1c1417d83010dc2 0xf40ba8a90820b 0x1a3454f41b7904e)) (q (w 0x132651f830f8dc6 0x6960d281a70c89 0xa440a581db0c89 0x2a6454844cb8526) (w 0x5b43fd83ec89a3 0x2c4133824501d2 0x153e1fe874482db 0x1b0c1fe8ae315c1))))) (q (q (q (q (w 0x6143e088908ad7 0x28c0a9844d098e 0x1274222836f0e2e 0x2ce412286c303ae) (w 0x2c4121856b01ce 0x19d2222cb3704ce 0x131e0048013105e 0x131c49e84450931)) (q (w 0x2cdc13380b10ad6 0x131e10b893a888b 0x12044d2456b850e 0x162e30183f28b07) (w 0xb449780bb0489 0x50c0aa84cd02b6 0xa0c124824f02e6 0x61c38684f50502))) (q (q (w 0xf8c59b822f1262 0x54c37085e50d86 0x150424085950192 0x2aa41c585951262) (w 0xf5c413402d8902 0x1b8c34687810ed2 0x12543fa81e48287 0x12f437883f10252)) (q (w 0x5563618aa9166e 0x14241f88495125d 0x2aa40aa82c90362 0xf3a0aacb370d86) (w 0xbbc22e83e71272 0xd6c167831511c2 0x2aa402081550732 0x18b4361818502a6)))) (q (q (q (w 0x56c3b089d682b7 0x1e24393870d0402 0x5ce316843709ea 0x2aa436188b5147d) (w 0x11b424b43d78902 0x15415c86110806 0x1b0c1eb87810732 0x1204554868d0dc6)) (q (w 0x2154201886087af 0x134451f43e78fc2 0x15430888790676 0xd841cc83e71546) (w 0x1b8c3618b370f02 0x18321f3caa90d1a 0x116451e815b115a 0x1ec42dd875d142a))) (q (q (w 0x16541fc87270f12 0x9c40ef88a31056 0xb4c19a82b30d8e 0x1bfc18a86b5059e) (w 0x83455486c311ea 0xd6c382835d1672 0x11640b983d682b7 0xcd4363890b0de2)) (q (w 0x2ce41ad870505a6 0x1b0c47a86ff06ba 0x1a408141739552 0x79c04c81cb00ca) (w 0x22b41a2862d00ea 0x12d43d884650b76 0x13dc38687890e42 0x5cc306828309ea)))))))))) (q (q (q (q (w 0x8340ad838b0b2a 0xc543828b390d6a 0xcd41ad835d059e 0x2cdc11786c3154e) (w 0xe62034caa90d8e 0xfdc1f880f50802 0x16520adc77f0f2e 0xb43af41738c9a)) (q (w 0x56c0d884bc805b 0x2a4016860d02ce 0x3d44eb83990b2a 0x1cc43bf87971546) (w 0x228436386c3166e 0x2aa434682b10dc6 0x56e493819081eb 0x29e407a88a10fa9))) (q (q (w 0x59c34686e3147a 0x2aa4361815b0dfe 0xb5c19040f5966e 0x1541f382b90c22) (w 0x1b8c3618aa900d2 0x132455440558d1a 0x2a4016415b8d86 0x18b42278704805b)) (q (w 0x6c61418437041a 0x1c140efc33d1215 0x116422788030de2 0x180c0aa42cf83c6) (w 0x1e24167862d0402 0x1040d884f50e4e 0x222c54841558d86 0x1bfa0d8c14309a2)))) (q (q (w 0x1b0c0c081b102aa 0x2a8c02a83990f02 0x556371868d1552 0xe2c2ca802d0d8d) (w 0xb655480550732 0x298459c815502b5 0xe643c0802d0b76 0x2aa434686e300aa)) (q (w 0x12943ec402d9546 0x220c16882430a0a 0x1e0418782870a3a 0x55c1c583870706) (w 0x1a343718a3507fa 0x5584be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15238852613418722279455),(3,1026919682631073927),(6,68915929865478614002499726),(8,1026919682631073939),(10,1053922586415644778),(12,130869909619371662761017375),(13,16644579511),(22,1089994817767620655),(23,1540340479873966102),(26,9298167937122211668057),(29,121509860958363),(30,76473450479738993033724076),(32,129206509101195),(42,5132048865549338356223788598018162),(43,68010047157498637863559318),(45,116560246309013),(49,121510397894811),(52,8929237560902082773057),(59,117570471175457090184601610),(60,14362787926),(63,139103321989277),(66,9150666047630171045977),(67,7158160953350030549130),(68,100067303481398),(70,9335137998013403193519),(71,968374535870169230),(72,9150593984536695742522),(73,4746613740603850056077746822660248),(78,1058448728715944075),(81,1425454),(83,85765866643483),(85,711654509138894875),(87,1080966172666748955),(94,626471110792823555704424341674),(96,1292583674616979482),(97,480377259277109102104450130071),(99,121508115734677),(101,1139540460647653546),(106,9335174022963675021472),(109,76171182131329593450250374),(122,1089994816627089522),(127,7637740263871517638790),(128,2170465435547780508135207559380998),(129,307044495029234019142147137554),(130,886440030457885987999069249625),(131,1026919682631073959),(132,873792345753075846),(133,873796743799586950),(134,124804368777350),(135,14905419600110310195234),(136,873791246241448070),(137,873793445264703622),(138,873797843311214726),(145,107214464712872),(150,1468229558850871302),(151,292766964282376230),(157,1035927981531660455),(158,1035937327380496551),(159,1035927981128999046),(160,846779546699489450),(161,626470808782878217314353102962),(168,102264380407942),(171,139104932995265),(172,207266062540855),(182,9335079428127496331421),(183,1053937981860438154),(185,73145767984296450903588895),(187,103915594293390),(191,8670811988390866796691),(197,56523997470041351245226038),(200,9335137998015013806255),(210,8929309605300572397682),(213,1080969475833340078),(215,131954281685166),(219,9335137998015013798062),(225,1445780281935847462),(226,626472622208523650349258932396),(227,1089971177462849682),(228,869282149592932502),(231,7626493056676983223126425174900802),(233,139102986346675),(236,76473450263543670596026540),(239,4464621029226292191257),(240,134700644655253),(245,2029367048982220718102),(246,626472622171585122908642017474),(249,9150449853946866901047),(250,512565816066305284040427913354),(255,175926222970921),(266,1134987379708313691),(267,106115153797167),(269,9335169527061367193785),(270,131954281717937),(271,9187505471138766872729),(272,869297543762387097),(273,616567892599432052358900023449),(276,1116998273120780440),(278,1116994424628682904),(293,702611024255623227),(294,1085463728806281351),(297,563003285641371677),(299,2515266397298923014271456770277404),(301,1139544859096866925),(308,5132048863735433036899688067080306),(309,9150598488137263218840),(310,1085473624679514269),(311,1824019978203594818),(312,1089992070666625138),(315,7416487435122425118868),(323,1139544861982597307),(324,8486466157489234174016),(331,80273610948675),(338,8486322025807343861928),(340,1824012830304206914),(346,626472622171607640906309058729),(351,7121285487298574753916),(352,1053969871657287846),(353,626470806790395641032617558130),(354,113812943519879),(356,127007485845639),(357,963883583378350214),(358,139104932995150),(362,12175328519691929477130),(364,129206508961931),(365,113263389532298),(366,128656552321162),(368,14905527722240192970804),(372,74962293182703810289180872),(385,76171182140359338062487722),(388,9150548933144977547322),(389,1288162544939401330),(390,1117027414004367540),(396,119311374639250),(397,886434588447054839993682411584),(401,55616823422433217888854151),(403,995394484165582994),(404,932341339932188702),(409,12618090908207934758934),(413,133052987965608),(417,76473192009124439437721772),(419,512565815771121345115649622159),(420,68915671611061580860604555),(421,626470506330030852427186978985),(422,123709487841433),(423,1026944423119003801),(424,716150961873731630),(426,1139543762806792361),(428,94011398545430),(431,136904298463385),(432,1139539913106481325),(434,8634040080387332194393),(444,138553498763357),(447,1135030814645682332),(448,3210102802481504575510),(450,8892393559568301957176),(452,1445712108926132266),(455,9335137963375833579550),(458,76472970675220451356410024),(461,121509860958346),(465,111230510447942461341704295),(466,14647165183078376472610),(467,1094504467595583658),(468,76473708779194222143520949),(469,1859799),(470,16242262243),(471,1139544311622803643),(472,103371643597287042329468950),(473,74961702841849758124449944),(475,1974501),(482,108202698242195238399959087),(490,1121529364297384163),(493,16913317990),(494,9150512907648506642489),(495,8892393622247847755963),(496,963870386419859479),(498,599234010305928438636254216331),(502,8412584595705812050080),(509,8892357570357997478059),(517,1139531665762640045),(518,1080994218401956012),(519,1026919683100868776),(520,292764765796057126),(525,1581239),(539,175926222970905),(540,13724936101522781667380),(544,9335115467920034455733),(545,91283234518902517702975526),(546,1139543757303292001),(547,1139544312226742453),(559,8486322025807008301102),(565,98967590600829),(568,1080994214576505000),(569,62568847983095373993574555),(570,1085494515534741673),(571,5132063721736688653471193010454680),(572,139104395731117),(575,9335133471323024957600),(577,1053956123936522411),(579,69520134529876093897367686),(582,4612231005115496538168),(584,128654941454504),(592,5132063721132225716642280658878624),(593,113810661818503),(594,86871888846983),(595,15089887040847405711394),(596,3449143),(597,1445722008423596135),(598,409853407164358685),(599,3547439),(600,20871389240),(601,3318025),(603,3514649),(604,3547417),(605,1139544862318485692),(606,16242229475),(607,1139547611231649980),(610,9187325328253854843050),(611,74055635544820856545615919),(613,74055635544825806093287538),(615,4464548965583463874585),(616,139104396075177),(617,106114751733806),(618,3318087),(619,176474770718758),(620,3800277004654618165270),(621,3481903),(623,963853886832238615),(624,1819518576525467666),(625,8929070911222122463402),(626,2892087),(627,128657693171867),(630,3547447),(632,7490224873471770607772),(633,80273610948709),(638,3547457),(639,8670987616130876784779),(640,307044495029306091031446962228),(641,1035908187906162790),(642,123709555220639),(643,131956429373582),(645,581900130410798836606309752970),(647,3383631),(649,3514703),(650,13208413754460270772294),(651,3449175),(652,2040035),(655,1116972981198831736),(657,819754099772031030),(658,1067478468093370536),(659,3514721),(660,9334921798841869369497),(662,1859767),(663,222109000089699),(664,3383655),(665,3449191),(668,122408203798455938494070850),(669,4464621031976144855082),(670,16644522104),(671,4464621031976145002552),(673,9335137998015013961932),(675,136904298455193),(676,1085496717645291693),(678,252231819058208793),(679,1139541013624004698),(681,8670811988390934077609),(682,4464634531228745654297),(683,4464580488032076365849),(685,1116998272919207993),(686,72846340947973834312057026),(693,5132048864036631384058825353732143),(697,35737819144217),(705,133054732181595),(709,1360216845610205231),(711,9039751374564666638488),(715,9150404801458388541468),(716,136355548954721),(717,2066283055127776673814),(718,131953543487662),(720,9335169527061300125869),(724,64685132227683028017020978),(729,8892199937224012447774),(735,103366643605651),(737,13872964974300141256760),(739,819735405792378934),(740,123160135016604),(742,864790096045736000),(743,76473708761182573486997692),(744,55011954648187895542071320),(745,29058392086),(748,80273610948698),(749,1917157),(750,1035926881885814886),(752,846779546229530781),(753,1053937981860438159),(755,35737886253082),(757,4464621029226359300152),(759,15705071707),(761,16912924726),(762,614092012926716688527108096178),(764,76171182131326297667141807),(767,131953609793590),(768,73449401725068867697614982),(770,15839289450),(771,1058448728716075162),(772,1090001417723068513),(773,21542330410),(775,35738154688538),(776,5132063721132041249219137427275970),(796,13825949774),(797,842270991215616027),(802,1089970077414260850),(808,418453959523344212887530209314),(814,842260551761551502),(816,15705047104),(818,1585335794821455960),(828,927848738575360159),(829,8892393559566422908984),(830,463906499774046255),(836,102816485294234),(843,69521130654046725679284274),(844,16107651184),(845,16107962574),(847,15705161806),(849,869297543829495962),(865,1982698),(872,15705309280),(878,73450656103665879947215002),(879,8855473044873370263623),(885,106115020071065),(887,8855473083357954695207),(890,873804443132747949),(891,16108044400),(894,2064618),(897,16913399920),(901,2941249),(902,3383583),(903,35738154688534),(904,197365491646502),(905,9150621011627119288416),(906,3088695),(907,1058449279075868826),(908,783720354011013254),(909,436899747295928376),(910,24092614712),(911,19260776504),(912,3449209),(913,932356186829086859),(914,544999333566095416),(915,3383599),(916,3088671),(917,4464634536726975152184),(918,614076596982460083579682824349),(919,15839617219),(920,9335079445720152416409),(921,9150620988537844391975),(922,7158178969948368552070),(923,131951999328286),(924,544999332492353592),(925,207262304403512),(926,13892804747),(927,3547423),(928,1058448728514674830),(929,1360143716006092842),(930,16106922074),(931,9335169527061702738093),(932,1080949679992873053),(933,1053939631262097546),(934,16107651169),(935,131956429242426),(936,166033168457775),(937,932333094467477639),(938,1917114),(939,8965991420966902775942),(940,932354531118497878),(941,11437526296992653131814),(943,25841342079002),(945,139104596893867),(946,1013416029701980302),(947,292764214899236889),(948,139104396075240),(949,1139543212648317130),(950,102265051635847),(951,35737886384170),(952,932341340871843994),(953,963850593868234838),(954,76473192009122789901680778),(955,128658296324187),(956,2064570),(957,707150362641645626),(958,1134987379708313724),(960,9335079445721964413122),(961,1139531664957218976),(962,5866722219609308217422),(963,35737886384166),(964,3383607),(966,4464634531777360658488),(967,292764215704494102),(968,292764214899187734),(969,1292563332980850710),(970,3246919721736663646228),(971,9335079445720152137881),(972,396364600662286361),(973,3383639),(974,3088727),(975,3209985700644520189978),(976,7896026205551691227270),(978,9150593984536427307062),(979,3514655),(980,9150593972441799458873),(982,932347937941610635),(983,8301854576272678551606),(985,1747451636638908482),(986,932341891634380959),(987,3247018808627060531226),(988,842261101920067731),(989,16980418748),(990,869297544769192109),(991,1139516821147631770),(993,436899747295928380),(994,842260551895662682),(995,614087779435331782344005902365),(996,842269348257251467),(998,932341340804694166),(999,76473450295073266436792473),(1000,35738154819622),(1002,9335079445721628868802),(1003,1139543209829310624),(1004,932353986195079302),(1005,1035945575462789254),(1006,13208413754460270542886),(1007,614090802156015483349516943512),(1008,1139540462862344379),(1009,391848905467682847),(1010,25841073643542),(1012,869297544702107818),(1013,3481969),(1014,1139543211440201929),(1015,864792845160399020),(1016,1695939),(1017,1035927975893524519),(1019,94018646433823),(1020,113809588076679),(1021,102816753819802),(1023,8053997654),(1024,136355750281302),(1025,7651115062),(1026,103915324973103),(1027,4464580488031405129753),(1028,113811198918791),(1029,1139543212648046767),(1030,8486322025257252274310),(1031,1116998270905163831),(1032,1139544860908757149),(1033,13872496542762075086873),(1034,108202661326189092844003375),(1035,626472922447491476327232839853),(1037,129207784136843),(1039,846779545021571211),(1040,129207784038539),(1041,175929981149239),(1043,1139543212648317098),(1044,1058448728581857422),(1045,86749762600709384632279065),(1046,1139544862318485724),(1048,7084261359569871495198),(1051,132506923172013),(1052,2398346976349900914710),(1053,2066283061724846440470),(1054,4464359791307088150553),(1055,1013416031648391321),(1056,96218677321870),(1057,1139544860908806301),(1058,139104060145781),(1060,75264044855604722401665196),(1061,132506990731465),(1062,133057014022241),(1063,1013397337601654926),(1065,12618009843415447429145),(1066,1139544860908855483),(1067,8892366571509669814442),(1068,1026942225639629000),(1071,9150670557827942875336),(1074,139103321710749),(1075,9187505493132019597506),(1076,8412710712440109154446),(1077,1697914241036337190),(1078,13872496542762007986201),(1079,1058442130840731787),(1080,25841342078998),(1081,8597218666330316988586),(1083,6715020197586421407769),(1085,74960522106096258303393944),(1086,16106864719),(1087,1094477526070542490),(1088,869297544030929050),(1091,8929070911221921120426),(1092,1288077325875011610),(1093,864788446912536744),(1094,11437373169657520209951),(1095,1013412731167121555),(1096,1585320401323089945),(1097,71032730677460326759514268),(1098,932341341543014539),(1099,1288077324264357913),(1100,252231819058208790),(1101,1085497268072095913),(1103,869298094524833945),(1104,8412728726838417309849),(1106,134702725243050),(1107,7158129430352400441490),(1108,1396214294534086678),(1109,557137701925101506208675774598),(1110,113812742463647),(1113,113812943659143),(1115,1094478076094881962),(1116,103674724075314193145274424),(1118,226507516026905),(1121,3514711),(1122,1139544312227045589),(1123,128106058031264),(1124,26296534923594534450774047),(1125,72542670453356750626472108),(1126,15101239456),(1128,7969714103204348854407),(1129,4464580488581832212536),(1130,113812742332551),(1131,869297544366383261),(1132,132506990280809),(1133,1139543212648267957),(1134,1062978719844114637),(1135,1139540462862213293),(1139,1139516821147566234),(1140,157236001693727),(1141,1103515515208163498),(1143,1089975025887764626),(1145,8929066404872709161106),(1148,133055940280433),(1150,12618036865563303231567),(1152,1058470171071824010),(1153,1058449279075852442),(1154,1058452027854921882),(1155,9335137998014946812064),(1156,1094478076094660755),(1157,4464621029226359300121),(1159,76473450479681262095704120),(1160,1139544862318100653),(1164,71335294353922738880110792),(1166,13577920662906461806682),(1168,1139516821147631786),(1169,19194404895),(1172,8486430102296889712670),(1173,1094477525197996179),(1174,1040428282691272873),(1175,103366643761299),(1176,157236269932573),(1178,131956429013022),(1181,1103514961828012178),(1182,7158183480144327598234),(1183,139104395583661),(1184,463924642386993199),(1186,15235178663),(1187,7158124910807975280774),(1188,968361341193633882),(1189,9335151502765642449052),(1190,15033311322),(1191,1085473625619234989),(1193,8486511180284925698087),(1194,716156463526002778),(1196,129207784546474),(1197,13825450062),(1198,16913121358),(1199,16913268832),(1200,16913399887),(1201,391848905736118303),(1202,391843407305424927),(1203,138553499009120),(1204,16913006656),(1205,16913268849),(1206,123158188138560),(1207,131956429291584),(1208,16912728094),(1209,67705675501939922743779378),(1210,1094476967924981783),(1212,73147133340642768407642226),(1213,564559297937638673671957897362),(1214,837768498281513018),(1215,788217906391621767),(1217,846779545692659851),(1218,7158183480145401471146),(1220,9335169527061300076717),(1221,9335169527061367193780),(1222,7158151948349799022735),(1223,123159128309824),(1226,8670996648620509708426),(1227,102816753819818),(1228,101716571013289),(1230,76473487157030168680571050),(1233,16913121377),(1235,136355548954703),(1236,1139539913509134509),(1237,1139539913509036205),(1238,842269349196808334),(1239,127557174689889),(1240,1139543212648366256),(1241,788217356300238983),(1242,11437373169657520111647),(1243,15033122895),(1244,138553499172988),(1245,1139547611231781052),(1247,9335151511563211866284),(1248,626471413208682846405227020459),(1249,76473413397078220452782240),(1251,8670987641421523443850),(1252,1058470170803527855),(1255,8892141388779454971934),(1256,1657391190910009447),(1258,1139516821147680944),(1259,16241639454),(1261,15704768542),(1264,166037731794982),(1266,12483543070),(1268,9150404799260976144438),(1269,74959009283906837427200087),(1270,1117015867252736089),(1271,8412728719690920362137),(1272,127004197142558),(1273,579425459516324627911827079302),(1274,52896666536813259746492494),(1275,1103511113872875695),(1279,74960522106096258035064984),(1285,9298194954321929101383),(1292,8412584591307564245134),(1293,1116991675178483832),(1295,1013416031648415903),(1297,139104395591853),(1298,711654513434615946),(1300,927828395059961990),(1303,8633923006042299809964),(1306,9335137998014611202235),(1307,1139543211641249949),(1310,133054732320881),(1312,124806650757288),(1313,8412557571359201657000),(1315,9150548930945954291766),(1316,29058392090),(1317,8670843516337842946223),(1321,9298240006267967250602),(1326,1026919682631098536),(1327,8486430115490425069607),(1328,123708548309145),(1329,792729753027199111),(1330,14362820694),(1336,932341891634380939),(1338,1067482318196007054),(1340,1139539912234213546),(1341,1085496716705767594),(1348,1860019085119840278),(1349,139103321694361),(1350,68010194465714654228742200),(1351,1139544311153205436),(1352,139104396075184),(1354,9003105606939358675099),(1355,129206173704365),(1360,138555110015096),(1361,16241918016),(1362,1116942189973676087),(1363,1982589),(1364,2064626),(1365,16913465464),(1366,391843957598109727),(1367,238050106335263),(1368,157783073046566),(1369,211692274780987414),(1371,932341891634348167),(1373,391843407305457695),(1374,828746454143238233),(1376,806192165813674015),(1377,932341341542989959),(1379,1116946039942357079),(1380,4464548965585007419447),(1382,194071923007543),(1384,3210026235790281293849),(1385,68915413320611903885770907),(1386,16242032718),(1389,626470506071704371203474423965),(1391,68915671611059932532818076),(1394,9039899958162292932664),(1396,710634408962664680749537681430),(1397,842270997188452399),(1398,1139543211641364653),(1399,711654513434574991),(1400,1139543209829400749),(1402,6863008500583537827867),(1403,15052993577442286780445),(1404,15033909344),(1405,544971292730974230),(1406,12886425664),(1407,963870381855465495),(1408,138552291049569),(1410,1090003058870198351),(1411,56826412996015096181678111),(1412,113643491624268673533354039),(1413,15704965174),(1416,74960116241692341310070841),(1417,1135033012259750056),(1418,139104395698349),(1419,138553498271835),(1420,4464548965035184414751),(1421,93698687838172068329078806),(1422,1026919682966642856),(1423,1049464069583937707),(1426,1139535513248047272),(1427,9335137993614752719025),(1428,9335151511563211907253),(1429,16644915320),(1430,15705358438),(1431,16106922043),(1432,16913399905),(1434,12483493912),(1435,1982650),(1436,16241590296),(1437,12483739702),(1438,98967590600794),(1439,15436562534),(1440,15704719384),(1441,9150512885652569923662),(1443,102266662387880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576215,get4 s2576215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136c0a984f10b15 0xc2c05484c30ebe 0x97c36386c313ae 0x2cdc3f0838b0b2a) (w 0x168426541559552 0x1b8c28280f110ce 0x1f841c381550d1a 0x2cdc12f86c3050e)) (q (w 0x232c25041559552 0x1b8c149829101aa 0x239a06ac25f0d1a 0x2a43af815308e6) (w 0x2cdc12f86c70b2a 0x3c407b89d71552 0xb402a840501aa 0x2cdc55486c30302))) (q (q (w 0xb402a86ff147a 0x2cdc55486c30302 0x21ba016c02d02aa 0x2ec25e83cd0066) (w 0x11fc07b80f11126 0x292c49781a312f6 0x1b8c12f88e71242 0x1c8a02ac1670d1a)) (q (w 0x13c451e84bd0796 0x24bc38b88930176 0x35659b86c302ce 0x21044a289ab0365) (w 0x5560b380d90e82 0x3541c582710731 0x2aa402a86ff02aa 0x1a3452582410e2e)))) (q (q (q (w 0xb430686c302ce 0x50c24e4155966e 0x18340b3815507fa 0x2aa43618b37005a) (w 0x15407a80fa8287 0x99c361802d0c1a 0x3d659b8aa90286 0xeac0da8ad10d69)) (q (w 0x265448086070316 0x11402580d90222 0x3bc4208b39007e 0x98c132864501ea) (w 0x1a3437181430492 0x15455181670d8e 0x2aa4361802d0c1a 0x5143a040f5966e))) (q (q (w 0xe720a1c167032a 0x1a4551415581ea 0x1b0c016860d00aa 0x2aa40aa8781166e) (w 0x3d41cf86e30d1a 0x80c258875a805b 0x12f423a8b0480ab 0xfc0258ad5138e)) (q (w 0x59c01686d50286 0x23e2034cb370d86 0x55637f80f5805a 0x56e55486c311b6) (w 0x2cdc1b084d10c89 0x56c0aa86c31552 0x56e1fe884c82ab 0x1b545548a911099))))) (q (q (q (q (w 0x1b0a0c5c6c3005a 0x6c601686d50c12 0x2cdc2c1826902e5 0xb436a86c70d86) (w 0x55455481530146 0x172428c891882e7 0x1b8c3618aa9088a 0x9a60aa802d0daa)) (q (w 0xe6c1f783551609 0x5cc2dd826915aa 0x1b0c0b5802d0daa 0xc9408c8b371316) (w 0x55455481b10932 0x149c08283968363 0x41627a84fb0a62 0x1b0c443815b0195))) (q (q (w 0x2aa412f802d0daa 0x18320adcb371546 0x56c10b87e912f2 0x62c01686d5125e) (w 0x2aa459b8aa304be 0x62c0d2884c82b7 0x696551802d0daa 0x2ce410383410e55)) (q (w 0x62c20981ac84d3 0x1b0c0ad816702c6 0x9c60d28119166e 0x16ec21a80ed04d1) (w 0x5cc14387050522 0x1bfc1fe815703b2 0x85c31681a504e2 0x56c0b381630146)))) (q (q (q (w 0x2aa459b8aa304be 0xdbc01686d50d86 0x6c40d4415b82aa 0x5ce0ad827b0316) (w 0x5cc13184d114b9 0x2aa436186e3166e 0x32c1aa8a4082e7 0xff459b8173104e)) (q (w 0xb320b9caa90d86 0x5cc132874705fa 0xb436a8aa9166e 0x56c13d818b035e) (w 0x354062809a82e7 0xb0c06180c700d2 0x834316857b0372 0x41414181fb0406))) (q (q (w 0xb436a868d07c6 0x1c140ad815506de 0x90438b8aa91312 0x2cdc361817302ce) (w 0xff4065898a80d3 0x59c55480690dfe 0x1a659b86c302e6 0x191408281a10dfd)) (q (w 0x1a412482630502 0xf8c5548b371312 0xdbc01686d50d86 0x5cc0ad818b02aa) (w 0x6441fe83d4805b 0x2aa459b80f50dfe 0xb601681730d86 0x6840ce80cb0675)))))) (q (q (q (q (q (w 0x1b0c0b38aa907fa 0x20fc4a64069966e 0x292c49786c512f6 0x1afc12f89210f9e) (w 0x265206ac1670cea 0x3d60a1803303ea 0x1b0c52580690e89 0xb42408b370cea)) (q (w 0x6cc07a893a820b 0x1c5c52583610936 0x3d60b3892f0482 0x229449d844f0619) (w 0x5560b3892f0482 0x266444380c3013d 0x126420281b30232 0xe0c450805b02aa))) (q (q (w 0x1aec07a838b070e 0x2aa406a86bf020a 0x1a40b382410e2e 0x120433a86c31496) (w 0x2472061cb37005a 0x13e457f87eb089a 0x1ed44eb82810e1e 0xfc441089c707f2)) (q (w 0x52425e86c11362 0x59c0c98553125a 0x50c12480d51546 0x30c13182650676) (w 0x120459b86c31552 0x88c48e40f5805a 0x25641f883f90926 0x19d435f84bd0d82)))) (q (q (q (w 0x115c57f410582ce 0x12c4eb870f08b2 0x13e43f581050286 0x35455182490502) (w 0x266407a8069029a 0x59c13182650676 0x1b0c01684810186 0x2b52061cb371552)) (q (w 0x1b1406180d585fe 0xb424080f500d2 0x98c132833a80d3 0xb6a061caa9166e) (w 0xfdc41085ad0096 0x187c25e876712b2 0x64c2a9892d024a 0x2ce40b3802d0902))) (q (q (w 0x2cdc361814300d2 0x2940bf861e81eb 0x275c2ec80d10ae6 0x2b541a880430092) (w 0x2cdc36181430302 0x1a459c802d0902 0x1b1427a82ff0e1a 0xb424080f50342)) (q (w 0x1b24227888681eb 0xa041418249041a 0xb4240811901ea 0x2ce459b86c302ce) (w 0x116430f40f580d2 0x275c4e38573097a 0xcc2ec80450092 0xb424080691672))))) (q (q (q (q (w 0x3d4061892f0e2e 0x41659b86c302ce 0x290c09b84bd1355 0x5261008410826f) (w 0x1d0409281370c3e 0x30c12081b5020a 0x120435f8aa901ea 0x2cdc3618167005a)) (q (w 0x2532034c0691672 0x224a07ac6c501e2 0x74c06280f5128a 0x25ec0d189c311ce) (w 0x292c49086bf125e 0x3d60b3867504be 0x664019898d0175 0x270c0e980c501ea))) (q (q (w 0x292c49781a312f6 0x2a8c12f88e71242 0x2aa459b816700d2 0x120433a86bf0d86) (w 0x1845774069805a 0x41622d86a881eb 0x21c403880730c3e 0xff42ce81c6826f)) (q (w 0x1aec0aac56b042e 0xafc4ea829101f2 0x120455381371672 0x97c03480a3005a) (w 0x1b0c59b81531552 0x56e0028718826f 0x3d448288e7026e 0x2aa459b80690d86)))) (q (q (q (w 0xafc44f413793ae 0x1c410b861e82e7 0x5fe07b88710d76 0x62e14881d107d9) (w 0x54c0b98b3902fe 0x1b0c55386a3120a 0x28c01684810d7e 0x2aa459b825f00d2)) (q (w 0x97c0a084e282ff 0x126a0a0caa9166e 0x3dc06286bb098e 0x18411f81410522) (w 0x12044eb813702fe 0x97c03480a3005a 0x1d1209bcaa9166e 0x5fe0aa81bb07f6))) (q (q (w 0x36407888e70d76 0x1afc36189d50522 0x1a4051802d0902 0x6465548b3704be) (w 0xcec0a789b10e89 0xa3407889050d76 0xb424086c301b2 0x5020d2caa9166e)) (q (w 0x6440e881a507da 0xb424086bf026e 0x4de5548b3704be 0xcec59c821310ed) (w 0x12045548b370a52 0x28a0c8c1fb005a 0x2940a980690ebe 0x2aa4490825f0486))))))) (q (q (q (q (q (q (w 0x7640d641a5966e 0x6c614983ed0296 0x1afc0d285ad01b2 0x90c034802d0902) (w 0x2aa4490816304be 0x275a0d9c6c3166e 0x6cc14880d90ebe 0x24841218153014a)) (q (w 0x2cdc12f80690146 0xcea09bc1371552 0x1b0c59b80c31206 0x7d622b86c08367) (w 0x1e1c44c812915fe 0x1a405189d70c3e 0xb424081371546 0x9a622582288447))) (q (q (w 0x9a4138c88f1299 0x2cdc3c381290d82 0x28c09b8aa30c3e 0x53c4d886c50446) (w 0x1a403081b30296 0xb424086c31552 0x6d40fd81d1038e 0x6ce02380d48297)) (q (w 0x25320a5c1ef0295 0x14b441386c51516 0x12ac14041ef81ea 0x1b2436086c507f2) (w 0x113c22c882707e2 0x7bc12282490a5a 0xb424086c31552 0x7be59b81371546)))) (q (q (q (w 0xfe41fe853b0d89 0x113c36086c91316 0x6e40a9823908b2 0x1b040ef86c48373) (w 0x116441386c90d52 0x77e296844f08b6 0x2a8c0dc81ef1672 0x120403480a3026e)) (q (w 0x2cdc55486c3005a 0xfcc1fe887c83df 0x2aa42ec8785006e 0xde01684810d86) (w 0xdc00180471329 0x2cdc0df81b903de 0x120435f86c31552 0xde03480a3005a))) (q (q (w 0xeac3c780750d51 0x11c04d89011672 0xcc3e280d901ba 0x23bc0e3824503aa) (w 0x4dc55186c3166e 0xdc30f814b036a 0x1b120dcc02d0902 0x2c2418283d10ed2)) (q (w 0x2b4459c888f0d76 0x115c22586a90d92 0x4a427b86c10e42 0x24bc12487d10502) (w 0x1b0c5548b370372 0x4dc55180690146 0x120401b861f036a 0x2c02641b9805a))))) (q (q (q (q (w 0x6fe0dc8069000a 0x7404d85731671 0xcc07a80c50bb2 0x71c12281d503a6) (w 0x6e44eb81bf11de 0x4dc5518aa9166e 0x120401b861f0296 0x8042a640f5805a)) (q (w 0x6fe03a878e8373 0x12ec02380d50d89 0x19d4554893b0212 0x5ac0168481006e) (w 0x2cdc07a82390d86 0x10dc1388b3881ab 0x28c0c2872709ea 0x54c01b861f1546))) (q (q (w 0x4dc59b80f501aa 0x7be016848100d2 0x7bc111c4d10d89 0x2aa406a81bb0022) (w 0x58c01684810d7e 0x4659b80f50d86 0x4407a806902b5 0xd4c552828281ab)) (q (w 0x21c43938aff09ea 0x75400e809f030a 0x2ce406a81c70212 0x5ac00889d70372) (w 0xdc30f80f502a6 0x1b0c59b81b50296 0x28c01684810cea 0x4609b8aa300d2)))) (q (q (q (w 0xde57587f70481 0x275c00880d5966e 0x1a405181371546 0x1c3431d80d081eb) (w 0x3d4124828109ea 0x2a8c03480a3166e 0x3d64eb8011026e 0x2aa436184d10185)) (q (w 0x294124860e8297 0x2baa01bcaeb006e 0x187a0adc0a3016e 0x26dc56a41b983f2) (w 0x2740ad85d9008e 0x2a8c00880690d86 0x120459b80f5026e 0xe1c24d41ef805a))) (q (q (w 0x28406181e11142 0x19d435f83230136 0x2cdc058802d0902 0xd74308409b9552) (w 0x15c11380a186ae 0x54c12089970186 0xa0c27a8727030a 0x3640f7809b03f6)) (q (w 0x19d435f8aa915d6 0x2744aa815b0bb2 0x3d459b86c30022 0x1a4051802d0902) (w 0x178204dc1371546 0x8040dc415b84ce 0x1c9c27a828303f6 0x3740a9801f030a)))))) (q (q (q (q (q (w 0x37612182410f8a 0x1b1457581b30f89 0x26c59c80dd0296 0x4dc551801101ea) (w 0x28c0168481166e 0xbfc111401180d2 0x187c227891c8137 0x1b041f8812907f2)) (q (w 0x2b5426882c9097a 0xa0427c87eb0136 0x1a405186c30fa2 0x1f1411e80c30492) (w 0xb4240825f1546 0x88a04dcb371552 0x255407240dd860a 0x4de22586c881eb))) (q (q (w 0x4a421286c110da 0x1aa430f8ad10402 0x19d40728949010e 0x1c840a9812f0902) (w 0x3d459c828109ee 0x1b0c04e809b048e 0x1a4051802d0902 0x97c55182490022)) (q (w 0x1b22043caa9166e 0x2b541d8833d089e 0x1aa400886c305b2 0xcba04dc02d0902) (w 0x83419e886d0846 0x1aa404d844b0d92 0x23bc045808f0bb2 0x44072806f00be)))) (q (q (q (w 0x1c8427a879b0476 0x92459c828109ee 0x2a8c0168481010e 0x17e5548b3704be) (w 0x1974072808307c9 0x21c11d805f01ea 0x4401684810d86 0x5ac4c1405f966e)) (q (w 0x14b441387448107 0x255442786bb1552 0x120400886c30106 0x21e59b805f005a) (w 0x21c49d84bb0e89 0x213c35d8aa90482 0x1b0c02f808312aa 0x120459b80110cba))) (q (q (w 0x1ac4a54087805a 0x126a035cabd03c2 0x1ac04f81e1064e 0x86a035c3351552) (w 0x1afc554821f0a9e 0x2cdc0b1802d0902 0x2bdc1cb408b8d86 0x1b043a884dd0a4e)) (q (w 0x94436484a70896 0xa0441181ff03fa 0x19cc35e860b0506 0x22c035408f8bae) (w 0x1aec058858d011e 0x38c0768aa3109e 0x54c32e80a312aa 0x17c04180f5010e))))) (q (q (q (q (w 0x1a40088b370d86 0x2cf2035c02d0902 0x2b52045c2190422 0x4f417e808f85e6) (w 0x22c0fc8459026a 0x58c11f806b0c3e 0x255442786bb010e 0x120432e80f50bb2)) (q (w 0x20c0088069005a 0x1ae59b86c300be 0xcf4485890f0d89 0x1aa43648aa3041a) (w 0x2aa422d844f0036 0x1164360806b1672 0x6e01684810d86 0x1aa2043c1ad13a9))) (q (q (w 0x52403a812903ea 0x12ec0438aa30f1e 0x6d449d8119023a 0x2aa4120892f110e) (w 0x2cdc03480a30d86 0x187c0358b3900be 0x21e01684810036 0x12ea04dc1550485)) (q (w 0x1aec3a28a3515ca 0x1b0c5548b370eca 0x1b24103805f0022 0x6c30f806b1672) (w 0x155207ac02d0902 0x1e3c097c425084e 0x1d419e80f51546 0x112c36484570d52)))) (q (q (q (w 0x6c30f806b1672 0x10da07ac02d0902 0x22cc48c413589ae 0x12ec1f783250736) (w 0x4f604183fd093a 0x4d455187651299 0x1b04094813d0d8a 0x1afc55480f5097a)) (q (w 0x2ce400880690146 0x54c00d861f00d6 0xb424085d9010e 0x2cdc361805f0106) (w 0x109c3cd885281eb 0x52621b878f09ea 0x275414880d70135 0x28c55481491546))) (q (q (w 0x187c0358b3900d2 0x2524354806f0036 0x1b0c02f808301ea 0x1aec0168481166e) (w 0x1b0204dc02d0902 0x1e3c094812f026e 0x2a8a06bc481026a 0x28c04d80d7143e)) (q (w 0x187c0358b3900d2 0x1bc04381530036 0x20c07a89490d52 0x120459b86c300be) (w 0x16fc072401b805a 0x4400d8087816e 0x86a00dc05f166e 0x1afc1fe813d07aa)))))))) (q (q (q (q (q (q (q (w 0xfe44e886c08137 0x1b24114821b08b2 0x138c0a9874281af 0x112c360844f0c3e) (w 0x13e439387eb01ae 0x26c362828309ea 0x2aa455180870bb2 0x1a4051802d0902)) (q (w 0x1b0c02f80830022 0x6c0fd806b166e 0xe7c434849a810f 0x1d9407881f10b1e) (w 0x35e53a84988137 0x76c23780dd0455 0x1aec10b84e301ae 0x19d43618ad50136))) (q (q (w 0x17c00880690146 0x1afc043801b00d6 0xb42408aa9166e 0x120407889b680d7) (w 0x6c40358087005a 0x1b0c02f806902c6 0x120435f80870036 0x17e5548b37005a)) (q (w 0x17c04381410035 0x84c1078b3c8037 0x6940da819080bf 0x2cdc0b1801b13ae) (w 0x7440d2406b8d86 0x1ae00d89d700d6 0x1a4051807110e1 0x21e0a9801b13ae)))) (q (q (q (w 0x1d7c052817f0485 0x21c59c80f90d76 0x1a405186bf0d86 0x27540a9801b13ae) (w 0x2cdc12f806b0522 0xb4240861f1552 0x21c40398104810f 0x85c35d80f91672)) (q (w 0x54c0358291010e 0x1a4051802d0902 0x2cdc12f801b13ae 0x1cf456a406b9552) (w 0xfcc1fe86c505fe 0x120436184f10176 0x24bc122801b005a 0x2cdc554825f00d6))) (q (q (w 0xa441b0805e810f 0x17e12f80f70716 0x3dc02f84e30521 0x1b0c0aa86bb010e) (w 0x24bc12080690146 0x2cdc554825f00d6 0x50202fc02d0902 0x17c4ea406b80d6)) (q (w 0x17e5548b3700d6 0x24ec035c4bb0355 0x21e120892f110e 0x1ae49d806b038d) (w 0x134402f8069035d 0x1afc03581bb163a 0x17c043802d0902 0x2cdc55486c300d2))))) (q (q (q (q (w 0x1a406a80a280d7 0x17c551801b13ae 0x1344554406b80d6 0xc416a40878d86) (w 0xbb417c876f0a1a 0x21c0d740018002 0x1ac02f80c300d2 0x1ae57f87e48063)) (q (w 0x4617f8011011d 0x2aa40088a910d89 0xc401684810d86 0x1b0c5488aa88023) (w 0x1c743ee40318062 0x4a400882bb0406 0xc436280690146 0x120430f805f1546))) (q (q (w 0x11343644087805a 0xb424086c1010e 0x187c360812900d6 0x1a4051802d0902) (w 0x2035c01b13ae 0x614184f50a1e 0x1d6457f83331119 0x1e6c0008ad5058e)) (q (w 0xf8c14184f50f12 0x275c2eb86730d86 0x4415d861f0036 0xb424080310d8a) (w 0x1a4051805f1546 0x4da000c06b077a 0x17c55180010406 0x1ac01684810c3e)))) (q (q (q (w 0x12f2008c44f0003 0xf7a018c00108b2 0x2aa459b803107fa 0x1f52018c05f0d86) (w 0x1afc33a80110142 0x2aa4361802d0902 0x16c0fb809e80d7 0xacc1cc838b006e)) (q (w 0x19d435f80a100d6 0x2624045801b13ae 0x2cdc3618aa90022 0x2a8c01684810002) (w 0x253403480a300be 0xb424080310d8a 0x2aa41ac81de8023 0x28c01684810d86))) (q (q (w 0x4459c800100d2 0x17c551801b13ae 0x622d80008063 0x435480730061) (w 0xb424080111672 0xe02000c01b13ae 0x674207401180f6 0xb62e4849c8037)) (q (w 0x102a018c38705b9 0x59c1f84037870e 0x17e3f8866c80b7 0x1a60a387fb14b9) (w 0x24b41e783e90581 0x1ae44d813307b2 0x38a039c0750661 0x176025877100ba)))))) (q (q (q (q (q (w 0x239c0e980c509e1 0x1e02043c25f1242 0xedc1cf839d0fda 0x23e08e899c8117) (w 0x26e27b87211611 0x2232050c339072d 0x6d402a40c38962 0x1ac41b2832e81ab)) (q (w 0x3761dc852481af 0x2a3207ac4550d85 0x9740b94105886a 0x4ce22784c4825f) (w 0xba209ac3b710bd 0x46c1a541378562 0x50615b82b4827b 0x762006c1230019))) (q (q (w 0x5ec40b4123823a 0x52e00187d88293 0x4da0aac0b90691 0xab40a04137856e) (w 0x55601f81548283 0x21b40b5c4350be9 0x1b0c06b8577060e 0x298a06bc6fb0656)) (q (w 0x2044d941738092 0x61617e869e82ff 0x72c18b80530205 0x81c409809903ce) (w 0x13b425c833d00ea 0x40e3cd854b0a36 0x64636184510dd9 0x12140d2c4510d81)))) (q (q (q (w 0x22b434f82bd0322 0xcf408183310576 0x122c21084491656 0x1d4361822f0dfa) (w 0x520c8c0f51616 0x6445a04015890a 0x1c8422480d68323 0x9fc27a84f70f36)) (q (w 0x90433082490402 0x1d437e86c31242 0x1a145a080f51616 0x35c0ac86608357) (w 0x8b4103810313aa 0x5bc0bc89bb1656 0x1a140d5823d0e96 0x122c3618421090a))) (q (q (w 0x1d40c8822f0dfa 0x2e45a080f51616 0x10d40ac846481af 0xcbc33083070bea) (w 0xcf4103810313aa 0x5e44dd8b2b045a 0x108411e874b02de 0x8bc195848b0d86)) (q (w 0x3d458580750322 0x19d437e80b91682 0x4a40d2415981ae 0x9fc27a878903d2) (w 0x90433082490402 0x1b0c06b81591242 0x1d40c880a30dfa 0x35e5a080f51616))))) (q (q (q (q (w 0x1dd412381610125 0xcac37e80f501ae 0xf444d740938322 0x9fc27b87211612) (w 0x63406bc6d10406 0x1f3412480ef0cc2 0x90c06f81c901ca 0x112459580f51616)) (q (w 0x1f12072c0930d86 0x1c6a0acc0b7002a 0x80c242859106ee 0x58659580f51616) (w 0x1b0c2fa80630935 0xdf432840638dfa 0x2974128824f06f6 0x10d421f878d0e56))) (q (q (w 0x19cc35e858d00c6 0x80c0b086bf0bae 0x3b436886610672 0x24022897f109e) (w 0xcac072823d02b2 0x3d4585809302b6 0x5740b284491656 0x52031c6c30dfa)) (q (w 0x18c03e89550102 0x124200ac09302ca 0x99413180451082 0x91c12080b902b2) (w 0x107c37b40638dfa 0x1c8458482fb07a2 0x1f6101827f09ee 0x208a00ac01500c5)))) (q (q (q (w 0x28c07a8b0b0c16 0x1b0c4dd8b2b002a 0x3b414940638dfa 0x28bc0bc80630cc2) (w 0x18e0a980150126 0xc00588ab01ad 0x5bc2f184830cc2 0x924132823d04be)) (q (w 0x1b0c2248b2b00c6 0x3d4585832b0dfa 0x2bac3304063802a 0x5d401c8a2f04be) (w 0x5405186fd0e96 0x1bf408e834281af 0x18e06b806281cb 0xbc424b82e705b9))) (q (q (w 0xe5c34f843506de 0x1b4419c807d0f1a 0x1e3206bc203109e 0x58619a831902d6) (w 0x1a7c03e86d100ae 0x149c06b80d9008e 0x2cac140820309f6 0x2c2c19586c30892)) (q (w 0x198405b80e501ea 0x90412486fd1242 0x2e40ac80810012 0x24c00a8063048e) (w 0x2cac0b086c2808f 0x78418e85f480af 0x80c02b809f00da 0x11240238b2b0fde))))))) (q (q (q (q (q (q (w 0x92413280090102 0x2e405b81590cc2 0x18c12389210482 0x24c585801501ca) (w 0x1bf407a86c302b6 0xa9c21940158656 0x22e419740478bea 0x5600a875480af)) (q (w 0x4a4031c3d3100d 0x10fc0d18b2880db 0xa4c0ba83ed145e 0x1d5412f89210f76) (w 0x2a5203ec6fd0d86 0x97c1218855075e 0x24e19c872a8103 0xcc439f88891251))) (q (q (w 0xcf443681030aa2 0x10845858b2b1682 0x35e19583e10d86 0x3f420f83b30819) (w 0x17bc33a40e58c02 0x35c0b980e501fb 0x27540fd82bf029e 0x5e406e8a2f033e)) (q (w 0x5424580f50fc2 0x294490822f00fa 0x10fc21a825f0486 0x204228843d0876) (w 0x35e36186fd0656 0xbbc19e8103005d 0x10845858b2b1682 0xcac1f0848b0d86)))) (q (q (q (w 0x314252804e805f 0xafc0a38197005e 0x28bc52e819f13aa 0x8bc00a848b01ea) (w 0x10fc49080390f76 0x1f436180810876 0x97c12180d709ce 0x1ec2cd402f8dfa)) (q (w 0x24c2de862f0e66 0x7ec05180f90da2 0x45c3de815d0456 0x114406b836f005e) (w 0x20421a843f0876 0x97c4908243014a 0x1bf400a80f50d86 0x2902017c75500fa))) (q (q (w 0x1b0a03ec26504c6 0x1f9206bcb2b0892 0x20c42cf40dd8e66 0x4b61df812c81cb) (w 0x276a0adc7291111 0x2c2c10180150fc6 0x35c017866101ea 0x542298078802b)) (q (w 0xe52017c6c301ea 0x206bc25f0f76 0x20840a1416188aa 0x5be0e9840e82d7) (w 0x6520b5c16b138d 0x2c7c20c418d94a6 0x6464ac83ff083a 0x187a0cac47b0c61))))) (q (q (q (q (w 0x1802038c56d00e2 0x57c15241a584ce 0x18dc23e869482bf 0x14005804e8357) (w 0x13e07285bc8017 0x1c020d7c1f30c25 0x6c631586630406 0x242a0c8c1910a85)) (q (w 0x1a842b486a51686 0x6543f941b38d3a 0x20420dcc3db0252 0x68400d41c7887e) (w 0x72622980008037 0x1fca037c06f1071 0x6620ecc1290eee 0x76458541df868e))) (q (q (w 0x1d54000802f0382 0xdd441686688383 0x9c4fa41d986de 0x1a82013c741016e) (w 0xc7c2ae41e18dbe 0x7c6119818883df 0x20f9c1290e21 0x7de29e81f58892)) (q (w 0xa5414882590b65 0x13c103855901f2 0x7e62de859f03f6 0xe12100c9bb0001) (w 0x2ac2c3420f8406 0x29e053863d0152 0x4f2055c4210001 0x225a09ec3fd118a)))) (q (q (q (w 0x15e02b882b06da 0x23ca108caf50c3d 0x1562002c005094a 0xfb2109c5bd067a) (w 0x85e1218245037a 0x86636181bd005d 0x16ba10dc38d151d 0x203210fc6210f3e)) (q (w 0x66602581990946 0x6a2111c7690cc5 0x181a0d4ca9109a2 0xf4c11142278eae) (w 0x23742a1422387a2 0x96445b422987fa 0x8ee00e87f88473 0x28a11ec4510001))) (q (q (w 0x8342ab42599082 0x9c61828af884d3 0x9fe2b6847b0afd 0x10e0018043090d) (w 0x12f2146c30307e1 0x68c50c818d0472 0x1b5a0c6c1671052 0xa56310856f100e)) (q (w 0x59c1468a530bf1 0xace1ac8826851b 0xad615e83390661 0xff454888df0351) (w 0x221c04389c28353 0xade20d81671392 0x8e011801d0e81 0x1ca160c20703d1)))))) (q (q (q (q (q (w 0x3040684073867a 0xb0e0b386c28183 0x1eca163c0f913dd 0x24f2164c37106e6) (w 0x1efa167c0b104ce 0xb4606c80450eae 0x292c4c2823f005d 0x106c2ff42d384be)) (q (w 0x1e6415e869685ab 0x15344f482d500d6 0x6d42e887bb1092 0xa3c0fd845300f2) (w 0x24a2035c41b04be 0x13ac461833108a2 0x16f42cf833d03ce 0x842d485d100d6))) (q (q (w 0x1b740da8757156e 0x7ec0c782d30f7e 0x212403c898502ca 0x97c14787bb0dea) (w 0x86229841b07c2 0x8fc06b843f0101 0x97c3dd8069028e 0x65c168802080d3)) (q (w 0x1bd44c2816500d2 0xafc12f8293051e 0x97c147848b0dea 0xefc39084668043) (w 0x3343db859b0982 0x36434084350b4e 0x8fc0cb84510102 0x1a4414981fb00d2)))) (q (q (q (w 0x1124004800f13d6 0xafc2b380750026 0x1e412f828f0916 0x29420d80210c32) (w 0x266411c840e80d7 0xca433c41478482 0x1efc0da854d0b4e 0x51c034806b032e)) (q (w 0x1eec24582bf0ace 0x97c149828f03f6 0x8420d86190026 0x6d43cf85a680d3) (w 0x1b7412080ed014a 0x7ec08b815d045a 0x1124034841b0c32 0x1e414782930042))) (q (q (w 0x8612f87bb0836 0x35c11c843f1381 0x840d1819f0336 0xa8c4e4402184be) (w 0x9c1794069854e 0xadc1cd80d905d6 0x97c38b881b1392 0x2514437406b90aa)) (q (w 0x59c12087170066 0x364002403384be 0xcc08581390e82 0x24bc034806b097a) (w 0x1c5c0b380c50482 0x97c20d8855137e 0x67c06b89c30042 0x27dc01740058346))))) (q (q (q (q (w 0x67c06b800503ae 0x106c16184e2800b 0x97c0108005051e 0x140ae808e800b) (w 0x1b0a002c41b0042 0x8620d808f02c6 0x1d8c0ba843b13fd 0x2caa019c25f0836)) (q (w 0x2d0458589db107a 0x112423b406b8876 0x6d4052841b00d6 0xcc440825f0482) (w 0x52443d406b8042 0x97c20d82910526 0x11c44ff408f823a 0x97c20d87e1097e))) (q (q (w 0x13c405e4139822e 0x23c09c80c500d6 0x97c01988810482 0xb1a035c021000a) (w 0xe2c49780bb001e 0x3e410b878307da 0x8408e825f0f76 0x8b44a740bd806e)) (q (w 0x106c05e806b02ae 0x241fa815880d7 0xe7c53082c710b2 0x5f41208499085a) (w 0x207c10b83ed011e 0x1ac07887830526 0x47412f87bb006e 0x23443ab40378042)))) (q (q (q (w 0x10f41b18391055a 0x31c12084990b92 0x85c1f6822502fa 0x1e0c1488293103e) (w 0x97c3dd80ed02da 0x1ae01b8021023a 0x24c317879f0b79 0x29242a840bd843e)) (q (w 0xdbc2328aed0e6e 0x2f610f80bd0672 0x6d41208163005d 0xdc12f8079017a) (w 0x106c11281fb00d6 0x24c4b98620817b 0x5e40da87e106de 0x2f405288e70f7e))) (q (q (w 0x7ec035803700f2 0x34439b40bd8836 0x87c050852b0e7e 0xdbc0da8881014a) (w 0x215448880810ec6 0x97c03c80bd086a 0x1ac20d80370042 0x2ba406940bd83f6)) (q (w 0x18bc58385bc818f 0x1e40fd8225017a 0x1420d80a304be 0x10ac24c406b80d6) (w 0x1ac3de89d502fa 0x2c2a035c02104be 0x1b440498b41040e 0xb941fa80bd9656))))))))) (q (q (q (q (q (q (q (q (w 0x10d421e842d0722 0x12644dd836f018a 0x2754578817d0272 0xdc002841b00f2) (w 0xcc1208881011e 0xce12f802100d6 0x45c08e84490455 0x106c010806b0066)) (q (w 0x138c2ce89d48043 0xce12f841b110e 0x15d201bc41b0fbd 0x31c3998129040e) (w 0x1b42da406b8fca 0x15642cf85b90b7a 0x1ae20d806b011f 0x118420a843504b5))) (q (q (w 0x130426187210fd6 0x18ac31380d307a6 0x23c03589e90c5e 0xdc07880a307c2) (w 0x7d4002825f00f2 0x10ac42a40378836 0xebc1598a2f0062 0x186c177845d0296)) (q (w 0x189c3cc82bb057a 0x97c03c89e90abe 0x28c01b81f50042 0x106c07883e1000a) (w 0x54c2548b1a8063 0x4a40698ab30982 0x12ec1d483fa80d7 0x6d451782411522)))) (q (q (q (w 0x1bcc2ba82070a9a 0x97c3dd803100d6 0x28c01b81f50042 0x106c07883e1000a) (w 0x62408085b68063 0x5c22e83af0886 0x264198806500ce 0x136c25b88c30052)) (q (w 0x4a40f484e909d6 0xe3c2da81f9067a 0x16942ac859f0b02 0x28c1f080310b62) (w 0x1403c80f701e2 0xdc20d81f50042 0xa44091887a802f 0x97c20d8037002e))) (q (q (w 0x200bc1f5000a 0x21ec0ed81d10102 0x7d412f841b0522 0x10fc0de80808053) (w 0x2841b387f28063 0x1ccc28b8521065e 0x1f94260870d12a6 0xf8400b89ed01a6)) (q (w 0x7d400280a3011e 0xa5201bc41b00f2 0x254c36786d307a6 0x10ac22e40658dae) (w 0x90c06c82f280cf 0x19c42a406b84be 0x10d405e40818836 0x23543ab408f937e))))) (q (q (q (q (w 0x20c215894b055e 0x2041b78001011e 0x7d400b802100d6 0x1eec0b6841b00f2) (w 0xa601b802904be 0x14841828749072d 0xa415d83310f36 0x14051806513da)) (q (w 0x106c03c81f5002e 0xdc12f87bb02da 0x15e403a862a8053 0x28c0328029060a) (w 0x1e40fa8017000a 0x5e00b869b0836 0x69c147814f083d 0x106c22e803101ae))) (q (q (w 0x7d400b802104be 0x7140eb89be802f 0xfac0434029945e 0x11041728390806f) (w 0x5a01bc0370fc2 0xdc1f74017847a 0xf34361803787fa 0x35c09d81ad0062)) (q (w 0x106c245812f028a 0xa4407680f913aa 0x1412f80210a52 0x7bc04f406b802e) (w 0xa8425287a104ee 0x7540658417079e 0xdc517823f03a6 0x69c06b803108ba)))) (q (q (q (w 0x4bc3dd841b02ae 0x3b407c89d50916 0x84294829100d6 0xc600b800504be) (w 0xfac38c82f10595 0x11740148887079e 0x134179869a8053 0x19c4df40379036)) (q (w 0x11443ed8037145e 0xbd434d40298052 0x24bc02c83eb04ee 0x103440d804d0222) (w 0x1e8401482ab0562 0x1d2c1f585068053 0xa409980390e32 0x12940d6814d0b3a))) (q (q (w 0x2754245812f0836 0xa4403580ed01f2 0x1412f80210a52 0x24ea014c031002e) (w 0xae2018c0610856 0xfbc39782e50b92 0x12641928031145e 0x1eec20d80290fc2)) (q (w 0xa4407c848b025e 0x1412f80210a52 0x1da42ce4029802e 0x8429489d51316) (w 0xde00b800504be 0xdc1fe83e90065 0xeb428c84bd0792 0xa60028029075e)))))) (q (q (q (q (q (w 0x106c1828abb0c55 0xce47381530146 0x24d40198abb0c41 0x239c0a980a30836) (w 0x25418f809e8067 0x101c3a580030722 0x6ec0ea82870976 0x69c1fd816f03ae)) (q (w 0xa447387bf0066 0x275414880f901da 0x8400b812f0a52 0x1e412f87bb000a) (w 0x1f5a002c48b0836 0x47408b8af10e5a 0x1692010c1570836 0x4614c829d0022))) (q (q (w 0xa61d284ef04a9 0x2019c1c909bd 0x23ac24b40378852 0x13607c835e8073) (w 0x97c33389630ffd 0x24bc384862f0492 0x1b2423d848102c2 0x147a030c0b70b7a)) (q (w 0x2033c73d1012 0x186030806b9256 0x210444a80490a3e 0x29c402481128103) (w 0x91450d817b02ee 0x18404086910d12 0x20403080668103 0x19e00d89a680c3)))) (q (q (q (w 0x91c03086a50326 0x34a040c6e70d12 0x1ec40040838f26 0x16f412381b50106) (w 0x18bc373868902aa 0x206040887f024a 0x286c41482651541 0x1a240c98131003e)) (q (w 0x1a943738067048a 0x1d5c344824700c2 0x434882470102 0x19e30380a2803f) (w 0x198a040c45500f1 0xe9c00040838636 0x23e0de8000810f 0x204ac43f0001))) (q (q (w 0x10b400040998eae 0x3162178000817b 0x2063c43d0001 0x231400040d98862) (w 0x406484800081ef 0x2091c9750001 0x11c000412f8dba 0x4ce0d28000808f)) (q (w 0x209cc13d0001 0x85c000413b838e 0x51610d8000827b 0x20a3c2390001) (w 0x111c0004149844e 0xe601c80008297 0x7da000c0810001 0x912040cb3b0406))))) (q (q (q (q (w 0x2032080c1010e6a 0xe001803f02d2 0xca01fcac70d75 0x2b4068403381f2) (w 0x18542ad8056815b 0x11ec318838b000a 0x167c1f084890c26 0x291c03c855f0c5e)) (q (w 0x1864167819480af 0x187c02b8b3b01d6 0x1864312834f0392 0x97409e405783ea) (w 0x19841078b2a81d7 0x9d42048200827b 0x1e41018092829b 0x78c0e486d10cc2))) (q (q (w 0x12741c5836f029f 0x102413a8499086a 0x2bf20aac14d1656 0x95a0abc20f0482) (w 0x7fc141848903fa 0xf0c29b84fd0502 0x1bcc399841907a2 0x1b942f486670d92)) (q (w 0x21c1d080bd02ae 0x67458e80a3104e 0x78c24581551522 0x5c408f8117023a) (w 0x126421a814d017e 0x86010840904ea 0x21e08b815d0549 0x536101873b08c5)))) (q (q (q (w 0x1d5457e89b107a2 0x556117847903ee 0xc941c885490ea9 0x5540bd849d0932) (w 0x5560108409045e 0x5320a7c14f1655 0x1274325817b11b2 0x4f20a6c40915da)) (q (w 0x12ea09ec4790812 0x15241c880c7162a 0x554010814d027a 0xe442a48660818f) (w 0x99424e8499064a 0x8420480c70c66 0x31e0fa815508f2 0x31c21a8b151221))) (q (q (w 0x2bf40408384818f 0x8bc23c81e303ee 0x288c0bd8499086a 0x414319413d8812) (w 0x2bb424b864b035e 0xe12082c1f50812 0x6bc3198b15108a 0x118a0a6c4090c96)) (q (w 0x26a411183a110d6 0x55632f81290cc2 0x99424c8435041e 0x212c49f80a3029a) (w 0x102409e81050f02 0x78c06381f5023e 0x2a4060415788f2 0x55c4078a61009e))))))) (q (q (q (q (q (q (w 0x8410786570b12 0x99424c843506de 0x47c0828781029a 0x11e406381f5027a) (w 0x1bca060c40903c6 0x28c06086670cfa 0x47c3c0884b127e 0x4f408281f50812)) (q (w 0x3060f18479018e 0x31e33a84850c09 0x31a060c4090182 0x55457e40c78812) (w 0x24fc05184350cce 0x126406387811096 0x924100811f093a 0x41623c84090182))) (q (q (w 0x1ccc14181c3104d 0xe1458e83d10de6 0x45c08e88370ed2 0xba08ec409023e) (w 0x4740e08b2b01aa 0x24fc0518435020a 0x126406387811096 0x924100811f093a)) (q (w 0x4160f184090182 0x80c2cb87c70d91 0x814014411d83c6 0x172c32b86670912) (w 0x2984027811d0cb6 0x28c08281cd101e 0x31c3c0884b127e 0x5c408f81e30916)))) (q (q (q (w 0x127410084790042 0xa620480c10492 0xa41c88549029d 0x8041b78435064a) (w 0x304124849d0932 0x86204802108f2 0x26c425d8b270079 0xf627280a08053)) (q (w 0x48408f811b1625 0x2c441c4827c8183 0x35c02d85cd0146 0xfc40a984890c82) (w 0x126412481f5076a 0x30435f83b90776 0x46c08f823d0bba 0x176c0b086250242))) (q (q (w 0x3063ce846880b7 0xd438440c7865e 0x35e02d80ea806b 0x2282075c05b0f01) (w 0x16c003410580b6 0x46e02d840e800f 0x2b7a08ec05b0e61 0x16c569411f80b6)) (q (w 0x4f602d81ec8243 0x32097c05b025d 0x16c1a7400d80b6 0x53e02d8796829b) (w 0x2b6a083c05b020d 0x16c00d415580b6 0x55e02d81908037 0x62a0aec05b0319))))) (q (q (q (q (w 0x1d4160405b80b6 0x596242867282c7 0x5a6349847b0ce5 0x5b631a84890ce5) (w 0x174071823b052d 0xa0c327416f8096 0x11a41e8841f0346 0x146c3cd84fd0a96)) (q (w 0xa7414c8339065a 0x1cc3cd88bc82eb 0x3bc07885650c9e 0x1a3c0b781750cee) (w 0x78c14c800303ea 0x463378011047a 0xf041e8876902d1 0xa6c17685110a66))) (q (q (w 0x443358299053e 0x1a3a008c23d0cfe 0xbb4335416f9046 0x460e4801082eb) (w 0x5ba0bbc1f10c69 0x193c27e82eb059a 0x19cc23d86931242 0x7940da84af02ee)) (q (w 0xa7c1e3853709da 0x442fb81290532 0xa6c0ba823d0cfe 0x4a41e385350a26) (w 0x442fb8299053e 0x12bc4f0823d0cfe 0x17dc09483c70a6e 0x19fc14f82990022)))) (q (q (q (w 0x78c42b4011847a 0x1a3a0b7c167047a 0x68c327820303ea 0xa7c4a0416f82de) (w 0x8f433f85f70532 0x460b6801102de 0x4600881650d05 0xa7c14c871d0a29)) (q (w 0x4610180110d0e 0x1a3c008823d0cfd 0x12008c64f03ea 0x440b481658392) (w 0x58430b401182da 0x8543bd40118022 0x2d605a80b3045e 0x4fe3a08143027d))) (q (q (w 0x50c4d686890019 0x45c0af416982ce 0x57e474861e822f 0xa0a0b6c0750f21) (w 0xdc4280409b8136 0x236a0b7c01106e6 0x11920abc1570452 0x4a40b141758e2a)) (q (w 0x1a640e4801682ef 0x72c0b740178e06 0x148423283970cca 0x20ec260870d0e42) (w 0x4429c40cf819e 0x5e600882a882df 0x73a0bec0110f65 0x4403b41898022)))))) (q (q (q (q (q (w 0x62e008826e80ef 0xb2200cc0110031 0x32405340118022 0x9e0138168814f) (w 0x235c12e805b0489 0x1a407e405b8162 0x32607e810880d3 0x1a441b5816f11f9)) (q (w 0xb7c27981f50bb2 0xaf4461851305da 0x7243b988150a5e 0x171c06481f307c6) (w 0x140c05180ab02c2 0x3260a98109047a 0x54c06484dd0305 0x140c0b085c70252))) (q (q (w 0x42402f80a3047a 0x17c034815080bf 0x1dc008405f8212 0x17b437487a7015a) (w 0xcfc0be401186ea 0x1d5400286fc80d3 0x22a402340c98392 0x24c295843509da)) (q (w 0x94c35d4047872e 0x4262c686570d96 0x28a0a8c9ad0145 0xdbc45c41438286) (w 0x133c247809282a7 0x79a049c20d091a 0x15442a584ed1512 0x5f6487862a82df)))) (q (q (q (w 0x28a02dc0e900b5 0x32433040e982d2 0x106c0cd811682d3 0x21e0ce80868307) (w 0x33e03d8203019d 0x25604a82730975 0x4ee51b813b12f9 0xd436c80cf0c61)) (q (w 0x158a01ac7090dd2 0x28431f40cf80e6 0x80c2f3418d8c96 0x27e082809e831f) (w 0xa1427b87210b85 0xc14057410587a6 0x4e60a081388323 0x13f441181610c25))) (q (q (w 0x72453280a10a56 0x4e409d414183ee 0x1d540a0863f0716 0x64409dc6370ef2) (w 0x506053863d06d2 0x13e412487eb0745 0x5840d78283020a 0xe2c11e8b3f03ee)) (q (w 0x2bc0a0863f0ef2 0x29c31e83690276 0x2bfc0408838814f 0x8c40e481610422) (w 0x29e0538489046a 0x179a057c16f08d1 0x29e05381610102 0x19ea082c4d11481))))) (q (q (q (q (w 0x29c57e413b8672 0x50620d8b3a814f 0x7ac06682331561 0x12243a686ba819b) (w 0x3363f980cc82df 0x5bc064880b0ef1 0x72420d8afe82df 0x2cfc26c8b3a8323)) (q (w 0x644051823d0836 0x65e2448235046e 0x2cea0c8c4890321 0x8f420d8489019a) (w 0x5bc0cb80a30322 0x5be0e48a64819b 0x632091c0cd0245 0x2994048832f06ce))) (q (q (w 0x174c28d852b0392 0x33409181f50c7a 0x184c03d816e8123 0xdb40ad40cd8836) (w 0xc2410380c708d2 0x18f43bc811d0ac2 0x106c30981c914ca 0x190c0fa864b07a6)) (q (w 0x18dc11e8647019a 0xcc1a640c78122 0x106c59d8aff00e2 0x81c05740338122) (w 0x1c419e816e80e3 0xcc048811d166a 0x19d43bc841b1676 0x7dc1e980c70912)))) (q (q (q (w 0xce34c823d167e 0x52a038c20708d1 0x22c5488b470516 0x1de41fe80210272) (w 0xcc048841b1676 0x52c5a3408b83ea 0x840ab8139164a 0x22c59d877907fa)) (q (w 0x7d401980910836 0xa8c3b581aa8117 0x1d54019808b054e 0x38c3fc89468067) (w 0x106c025805d0006 0xc07f408b847a 0x231c592405d80ba 0x6dc01b84bb0052))) (q (q (w 0x9c434c80210116 0x1de4019875513ca 0x22e34d80298282 0x12ea048c81b09fd) (w 0x2be01b81a7164a 0x31e28d84ed02ed 0x202c54880af036d 0xa40458b01015f)) (q (w 0x1d5404580af12ce 0xa8c15383f68053 0x4c004800f00be 0x17c1fb80c88117) (w 0x2400780130546 0x1cda014c029054e 0xa6014803301da 0x2be40148305002d)))))))) (q (q (q (q (q (q (w 0x1c459a4029815e 0xa43bc407183ee 0xcc4f240298192 0x3c151850a8067) (w 0x1db43b840af854e 0x18c0fb405d80ba 0x29940948017166a 0x47402e80a3167e)) (q (w 0x3c420d80af00fe 0xe7202ec1c90066 0x3c4282835d01d6 0x17c48040638066) (w 0xa9c004800f0026 0x26014805d00c6 0xf4c3cd854b00e1 0x7dc15e833d00e6))) (q (q (w 0x299400b8639166a 0x72402e8009167e 0x263bc87550052 0xcc07889070269) (w 0x24014875507fa 0x28a004c1f50ef2 0x124051400f82ce 0x5e09880a28027)) (q (w 0x142014c0450145 0x64c05140338302 0x1260d080a2808b 0x28a028c1a30145) (w 0x22b4051404b8096 0x17e4bf80a280bb 0x28a031c9cf0145 0x26640514071914e)))) (q (q (q (w 0x2be4e380a280ff 0x28a066c7410145 0x1f3405140e38652 0x3fe56180a281d7) (w 0x28a08ec7c90145 0x6044454123825e 0x4c643980a2825f 0x28a006c00d0145)) (q (w 0x292c05140898112 0x23604680a28297 0x28a0adc24d0145 0x5cc051416782fe) (w 0x5ae0b580a282df 0x28a0b9c1df0145 0x9c051401b8036 0x5fe0c081a8804f))) (q (q (w 0x28a0c0c1990145 0x10c05141498292 0x63614680a28087 0x28a0aec15d0145) (w 0x7c05140238046 0x18603080a2803f 0x28a099c1330145 0x4040514087810e)) (q (w 0xe00180a28203 0x28a09fc13f0145 0x60c0514117822e 0x50411e80088147) (w 0x2405389e48013 0x2be4597874e814f 0x60e0048afc8283 0x72403c813b15f1))))) (q (q (q (q (w 0x60c10183fd03c6 0x5063bc81f70282 0xe4a067c289019d 0x4de1ce88cd026e) (w 0x306039833d0181 0x1c8423481c90611 0x191c1e9828309ee 0xcf446941918c86)) (q (w 0x92c34c8b3507a6 0x72403c8b3f0912 0x22c0f1814f0322 0x80c0a080a710ca) (w 0x72403c41838306 0x298459a833d0323 0x20407b813d0cf6 0x60c1fe808b15fa))) (q (q (w 0x29c0a081e30012 0x20615e80c08013 0x260fb80090ef1 0x2202fc0ef00bd) (w 0x1512004c23d03ea 0x243aa40a782f2 0x3064f982f28013 0x6ca004c0091675)) (q (w 0x58400440ef85f6 0x2207bc22f0013 0x1f8c359413d82ca 0x18ac0e485b90362) (w 0x23c004414184f6 0x5961318008811f 0x220bcc2610011 0x264004400f801e)))) (q (q (q (w 0x2e605c80088133 0x220c1c23f0011 0x2dc00440b18162 0x2ce0598008816f) (w 0x220c9c2410011 0x90c0044197848a 0x66e13380088333 0x220cec2470011)) (q (w 0x1ee4004419f84ca 0x68e44780088343 0x22035c06b0011 0x2bc00441a5925e) (w 0x3360668008815f 0x220a8c1510011 0x3dc12b41a7932e 0x47608e80088353))) (q (q (w 0x22091c1230011 0x47c004405b80b6 0x27604e8008823f 0x22033c0670011) (w 0x88400440cb8196 0x52e0a580088357 0x22046c08d0011 0x1f400441438286)) (q (w 0x3de07b810280fb 0x22081c1590011 0x864004415982d6 0x9e013800882d7) (w 0x220d6c8430011 0x5240044147828e 0x10e02180088293 0x220c6c18d0011)))))) (q (q (q (w 0x8c004415d82ba 0x1600280088047 0x2200fc01f0011 0x18400441af8d12) (w 0x6de167800880c3 0x22099c1330011 0x21c00440d781ae 0x4060808008810f)) (q (w 0x220ddc7ad0011 0x4fc00440b5816a 0x260748008827f 0x544006c2590019) (w 0x5cc00984a281d3 0x5be024816e82a3 0xa0430a88890b45 0x148a0dec4fd0e7e))) (q (q (w 0x14403185cd031e 0xf4c04d40638092 0x72459682030002 0x3c37b8b0b02d2) (w 0x26e00786d10b32 0x5cc0cf8017020d 0x6bc0cb819d0216 0x5e021809b00d6)) (w 0x72410188c90001 0x6585816913b6 0x1a6a04dc1410cc5 0x17802e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8633895968497790844978),(1,8671005642624014049326),(2,16980295873),(3,98967590600839),(4,129202952192046),(5,113260302065807),(6,810742502336348206),(7,15771983918),(8,1062228719612579232597923848215),(9,113809051148334),(10,15704932439),(11,5132063720527393853939642791051310),(12,15975330763532491046943),(13,1085466478256726062),(15,1116986176411992110),(16,139104395567159),(17,129202750808110),(19,71031734422651215754674222),(20,87420772081710),(22,9335115473967885287580),(23,1917106),(24,134702389682331),(25,927820147581829167),(26,2810231492345568855069737275295586036127883290),(27,2007267),(28,1139540463869198506),(29,121509860958363),(30,1400686011076018263),(31,1117015858930720855),(32,129206509101195),(33,1035941725963640878),(34,96768433111086),(35,2765610944474343760826306588191776192411918358),(36,132503030800430),(37,113810124955694),(38,136904298733721),(39,9150449851754554531870),(40,132504104607790),(42,544971292731129894),(43,123707273224246),(45,12953313437),(46,113812742332462),(47,1013397337601531950),(48,1117006518450847790),(49,4888511379062545255357762331066394),(50,5030631862445970836595770831593519),(51,129204562903086),(52,14315218391735615561804),(53,11409768595),(54,36574175471421784959868953),(55,5571209477225171050546),(56,7158129427602614665262),(57,12618117929805699014681),(59,14351814606019314769930),(60,14362787926),(62,139103456174248),(63,101716235460654),(64,299612925378793142670347132953),(65,886437612163876186140134916160),(66,9150666047630171045977),(67,1085493966248714286),(68,100066228879406),(69,1925315),(70,1139543212648120366),(71,1482931),(72,1058470167984726155),(73,37783396411920547626623001),(74,1139543212647948445),(76,106664641511558),(77,9150666030035837894768),(78,129204562944139),(79,68009604498704457622798484),(80,1585333595798208599),(81,1058472369222688814),(83,205065630154828),(85,115),(86,157236269932555),(87,1058470171071561774),(88,10671595675),(89,10537361555),(90,138549002461318),(91,10671579283),(92,10671579275),(94,16443531443),(96,70730646913613842355404934),(97,3210026233591258038303),(98,1859763),(99,103669853607938883508887577),(100,1917121),(101,139104060088490),(102,129203757498414),(103,56829162303914597028922508728223662135),(106,806210858115325990),(107,106113610784922),(108,1728691),(109,76171182131329593450250374),(110,74961887138102021258993686),(113,932325396811464734),(114,7084369466306188484638),(116,810741401750978606),(117,932332544376094766),(119,614090803521155593100547858497),(122,1917111),(123,103669964369482964613390361),(126,1917123),(127,932338592495231022),(128,873801692138749998),(129,1053929734382108806),(130,9335137998015080857772),(132,9298167925029730992216),(133,873796743799586950),(134,124804368777350),(135,14905419600110310195234),(136,873791246241448070),(137,873793445264703622),(138,873797843311214726),(139,8671005642625155178542),(141,98968060395688),(142,87421241876526),(143,810742502202261660),(144,6641602578040927518875),(145,103365368561710),(150,12027750056905220087814),(151,864788446711185455),(152,8597218666330316947502),(153,1139517368889819182),(154,1117025214578606280),(155,76171477306276167078379676),(156,76473708761182573151404201),(157,72846488039973085749190712),(158,2072769),(159,8671005642622873157678),(161,129203958825006),(162,139102516641949),(163,12953493674),(164,8670843497642856595502),(165,1058452577677869102),(166,123708078530713),(167,1139534413803282585),(168,62569069307995460683751470),(169,103674723629442436872806456),(170,76473450376141908490027165),(171,1139543212648317134),(172,1058470171071815726),(173,1085460428459401262),(174,9298217485518836449326),(175,1288129555026599967),(176,183),(177,11437526309087280939033),(178,16980091061),(179,716157013416009774),(180,1916992),(181,1917109),(182,391848905400434713),(183,1085481320992268334),(186,1400686012351053880),(187,93696215596118192817561625),(188,12685058205),(190,5132031516552926154970863464022070),(191,9335137998014611193903),(192,8486434619096227373102),(193,12013887643),(194,15705161825),(196,930968390707639553604299948108),(197,222658688745556),(198,1135039063265132590),(200,1491030),(201,12617924778),(202,138550679658550),(203,12617859226),(204,12617924762),(205,16980091037),(206,11946770586),(207,16980091053),(208,87971601784979),(209,123705729687699),(210,12617859219),(211,12416622762),(212,307039355139001662269479469084),(213,106114214764697),(214,139104597278877),(215,12148097178),(216,9150666030035837517881),(217,614090803521155593099473961025),(219,1139517369091350685),(220,1135033562148757543),(221,113810192195723),(222,130873304342749912068751386),(223,391848905400533017),(224,128658295873575),(228,215),(236,604187585622731814663048880192),(240,8855473096552094556231),(250,249),(265,9150296712869919252510),(270,131954281717937),(286,231),(308,544992735355478041),(309,9150598488137263218840),(310,1085473624679514269),(319,16912678936),(324,8486466157489234174016),(346,103367622153040725921095702),(354,113812943519879),(368,14905527722240192970804),(422,123709487841433),(444,138553498763357),(447,1135030814645682332),(461,121509860958346),(482,108202698242195238399959087),(493,16913317990),(494,9150512907648506642489),(520,292764765796057126),(525,1581239),(540,13724936101522781667380),(559,8486322025807008301102),(565,98967590600829),(594,86871888846983),(598,409853407164358685),(601,3318025),(605,1139544862318485692),(616,139104396075177),(617,106114751733806),(618,3318087),(621,3481903),(624,1819518576525467666),(659,3514721),(665,3449191),(671,4464621031976145002552),(675,136904298455193),(685,1116998272919207993),(740,123160135016604),(743,76473708761182573486997692),(755,35737886253082),(757,4464621029226359300152),(761,16912924726),(775,35738154688538),(829,8892393559566422908984),(845,16107962574),(847,15705161806),(872,15705309280),(885,106115020071065),(887,8855473083357954695207),(891,16108044400),(894,2064618),(897,16913399920),(901,2941249),(902,3383583),(905,9150621011627119288416),(911,19260776504),(912,3449209),(914,544999333566095416),(921,9150620988537844391975),(924,544999332492353592),(927,3547423),(937,932333094467477639),(946,1013416029701980302),(958,1134987379708313724),(963,35737886384166),(964,3383607),(967,292764215704494102),(968,292764214899187734),(970,3246919721736663646228),(975,3209985700644520189978),(978,9150593984536427307062),(980,9150593972441799458873),(983,8301854576272678551606),(993,436899747295928380),(1009,391848905467682847),(1010,25841073643542),(1025,7651115062),(1026,103915324973103),(1037,129207784136843),(1040,129207784038539),(1041,175929981149239),(1043,1139543212648317098),(1046,1139544862318485724),(1063,1013397337601654926),(1096,1585320401323089945),(1121,3514711),(1129,4464580488581832212536),(1140,157236001693727),(1157,4464621029226359300121),(1159,76473450479681262095704120),(1169,19194404895),(1176,157236269932573),(1193,8486511180284925698087),(1197,13825450062),(1198,16913121358),(1199,16913268832),(1200,16913399887),(1202,391843407305424927),(1204,16913006656),(1205,16913268849),(1206,123158188138560),(1207,131956429291584),(1208,16912728094),(1223,123159128309824),(1233,16913121377),(1242,11437373169657520111647),(1244,138553499172988),(1261,15704768542),(1268,9150404799260976144438),(1270,1117015867252736089),(1272,127004197142558),(1285,9298194954321929101383),(1298,711654513434615946),(1300,927828395059961990),(1312,124806650757288),(1315,9150548930945954291766),(1327,8486430115490425069607),(1340,1139539912234213546),(1341,1085496716705767594),(1355,129206173704365),(1365,16913465464),(1366,391843957598109727),(1367,238050106335263),(1376,806192165813674015),(1380,4464548965585007419447),(1382,194071923007543),(1384,3210026235790281293849),(1405,544971292730974230),(1407,963870381855465495),(1413,15704965174),(1416,74960116241692341310070841),(1419,138553498271835),(1420,4464548965035184414751),(1429,16644915320),(1430,15705358438),(1432,16913399905),(1440,15704719384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x674085801301d1 0x1bf2035c06b035e 0x5c021806b001e 0x4f459840178d36) (w 0x3a4182809a81d3 0x41e40d80ae81d3 0x6d4101879f00f1 0x5a458589db0392)) (q (w 0x1962085cb2b005e 0x4f406887a90e3e 0x16bc35d8b17014a 0x5e0fa801701d2) (w 0x209c1fe80cb0209 0x4c420f40e9801e 0x4c60078051020b 0x195c10187e30321))) (q (q (w 0x5ce30f81310283 0x19a40e4803500f1 0x5cc052847b0262 0x3a402180ab00d6) (w 0x3c0308017010e 0x5c04380e912e2 0xec033403583ea 0xff404680c50072)) (q (w 0xe5a01cc00f104e 0xbdc008807700d2 0x1c3429380d3015a 0x80c14184f509f6) (w 0x1ba435387090cd2 0x4631885ed0d96 0x11ec30f81410d91 0x4c401c89710022)))) (q (q (q (w 0xe44af8017006a 0x4600b803503ea 0x51400982c502a9 0x47a009c19b0266) (w 0x5ac009809902de 0x440438043005e 0x4e00886fd002e 0x80c15a8153008d)) (q (w 0x2cac06c807b0672 0x5a4585869f165a 0x276c0e48079005e 0x4437e80110026) (w 0x5840fa80110da2 0x12c013805c8023 0x2200bc2eb0027 0x9e00181490052))) (q (q (w 0x4417580030025 0x2a5c1cd849e8027 0x23c05e8a41080a 0x25a201ac07d0326) (w 0x257c55580a1159a 0x50c01a837902ba 0x4c083810d0052 0x9c05880b700e2)) (q (w 0x1e4044800f0006 0xba009c0110392 0x94075803b8306 0x10c02e81810182) (w 0x4c00881c90096 0x11e07b80728023 0x264124806f0239 0x19e0da81670202))))) (q (q (q (q (w 0x1b4400980110309 0x302008c1610026 0x3ac004805d004a 0x4e0e4804b0086) (w 0x2b02008c1f50021 0xbc0b48b0b0406 0x72403c800f1656 0x1aa012c00f13b6)) (q (w 0x46c06281591042 0x65c0ce81af033e 0x3140c640098012 0x4012819d0012) (w 0x9240ce81b5003e 0x412000c025032e 0x6bc0ce80010036 0x3440714001804a))) (q (q (w 0x248c0004009801a 0x156c19e8468801b 0x197c1e9809f0ac6 0x289403f80590502) (w 0x66c0cf81210176 0x10c000824902ca 0x3c53c813d00c2 0x1c8400881c900f2)) (q (w 0x6e38684f50982 0x2ec018838b0359 0x234a00fc1a50326 0x168c04f83d30426) (w 0x1fc02c85b501ca 0x4840048a251246 0x5940cd819f0036 0x26c03c801f0492)))) (q (q (q (w 0x4409e81c914f2 0x1840218001014a 0x134c0904009801e 0x87413c401b828e) (w 0x3fc0bd80b50036 0xf4c1e18125008a 0x130429983db0e06 0x3c0308001001a)) (q (w 0x36004818d0742 0x6940c9815101b5 0x10c004800f001a 0x3ea004c00912e2) (w 0x77409b8a25013e 0x23c0d3819302f2 0x29ec082805100c6 0x184004808701d2))) (q (q (w 0x40528011001e 0x29408540098086 0xf72004c0090002 0xa24041400d85fe) (w 0x6f429b82810cce 0x343cf401b80f2 0x12945148142801b 0x3140c9819b00fa)) (q (w 0x240008107001e 0x134c0058070803f 0x57405181471482 0x46413c400b801e) (w 0x52c038845f0166 0x32012c00f022e 0x6c1248193036a 0x3c474870d09ea)))))) (q (q (q (q (q (w 0x17cc4b8809b00f2 0xe8400f81c90016 0x2400080a5020e 0x1294514813e8017) (w 0x64c0248a4102f2 0xe409880c5004a 0x3c0058087020e 0x29408580090002)) (q (w 0x602000c1f50002 0x10c00980170076 0x1e444b440098002 0x49401a827f00ea) (w 0x3340a18765109e 0x43403880290046 0x22401380af016e 0x1e4008800f0006))) (q (q (w 0xe00480010392 0xf4c03380811681 0x1a7c37b8b0b0406 0x2cac0178169165a) (w 0xc00081c900f2 0xa40ad400b8012 0x3e0808123001b 0x80c56880671681)) (q (w 0x2cac0178169036a 0x2c044800f0492 0xc00081c900f2 0x3e1bf826a8017) (w 0xf4c040805f1681 0x40c37b8b0b0406 0x2cac0b48b2d0d3e 0x240e480790022)))) (q (q (q (w 0x400580b90006 0x4606786668013 0x40c0b5800d0235 0x2e40048087005e) (w 0x7d400080030016 0xfc084400182c2 0xff40658a408007 0x8f40004009904e)) (q (w 0x2e17f8a5e8003 0x58c19e820702e9 0x37c00e8032801b 0x3b43a9401381c2) (w 0x197c0638010802f 0x7d4333823d0ac6 0x185400081c900f2 0x20140ce401182c2))) (q (q (w 0x1c0200dc0010332 0x15e400ec1e1008e 0x2ac0d982fb0c56 0x1c0200fc00100ca) (w 0x7c07785790126 0x1e44f6823d00ca 0x400881f50392 0x12ec268807c803f)) (q (w 0x256a011c157006e 0x230c1988a0b057a 0x9fc03a81e909d6 0x401181b907b6) (w 0x8f44f680790ab6 0x8e00f81f50392 0x18bc049890f0c61 0x44011855f0c42))))) (q (q (q (q (w 0x7244f680790ab6 0x11a00fc01f03ea 0x2cac34f8b41057a 0x2ac245823d165a) (w 0x1e400f8b0b0dfa 0x9fa00fc1f50392 0x1e1a011c1b902da 0x2c3c840258372)) (q (w 0x40558075003a 0x1c2c1e2400b8916 0x15e42ba83d30506 0x8c00585690afa) (w 0x4bc20e400b8002 0xff409c80210012 0x6e43c840098002 0x2413f80750002))) (q (q (w 0x8f40e480790016 0x7d42ad801f0022 0x242c0e48a468017 0x65200ec62f0abe) (w 0x18ac40189e9121e 0x8f4313861f003a 0x7d42ad800b0c5e 0x6fa005c0110156)) (q (w 0x5600a8b41036a 0x440e480791616 0x199a005c1610016 0x1854331865f00da) (w 0x4ec2de40118ac6 0x64200ec3fd0b5e 0x7d40b080010022 0x7644484011847a)))) (q (q (q (w 0x3427584350a4e 0x2403c865902c6 0x158c32b80110392 0x197c09481f50cce) (w 0x40b08615047a 0x1e42006c96902d2 0x135409640118e66 0x14c18884e1024e)) (q (w 0x1e543c787910e72 0xcbc19e807504d2 0x4419e804701ee 0x7d42ad800100ea) (w 0x2c1758161047a 0x29a005c00d0156 0x1c940e5843905c6 0x17ac1e98055066e))) (q (q (w 0x15e42ba81290a7e 0x1e400585710afa 0x156c11e80010392 0x34055816103ea) (w 0x19ec008400b8916 0x4603c83fd00ea 0x442be813b0add 0x241fe807913da)) (q (w 0x7d42ad80010392 0x2c0068161047a 0x291c2f5817c8013 0x24313862f0392) (w 0x58411e81f50ab6 0x5403c4009801a 0x2400681610392 0x2c0b08b0a8017))))))) (q (q (q (q (q (q (w 0x8c0c840098012 0x340b0823d0002 0x240b085f30012 0x2ab2005c13d0013) (w 0x2aac13f81b9040e 0x1e411e800b0002 0x7d40e480090836 0x2c2f9800b12e2)) (q (w 0x5da005c0090836 0x9fc1bc895f007a 0x1403c83db1556 0x106c000823d0392) (w 0x7d4004800b00b6 0x724002800e801b 0x24078805b03ea 0x17ca005c00b001a))) (q (q (w 0x106c00581c9000a 0xce42f540098012 0x16bc2da85b90b7a 0x1f92005c5a3009e) (w 0x1e403d80010372 0x360e489710be6 0x2bec03d80dd0001 0x8f40e4807900f6)) (q (w 0x464b6800f83ea 0x154405083710311 0x1e9418080190a56 0x18bc1e981c900f2) (w 0x188c310861f0c4e 0x2ac4b680110b8a 0x122c0fa823d0002 0x4400581908023)))) (q (q (q (w 0x1e2005c23d03ea 0x18ac0d886ef155a 0x4600085b90392 0x8f4008800b0019) (w 0x1e2005c16103ea 0x199c32b81c91632 0x360fa86150cb2 0x46317873312c9)) (q (w 0x1e244da813b12a5 0xff4101882309ea 0x2c440b881a8802b 0x13443e1820b0412) (w 0x66c24e836f0cf6 0xff42458585012a 0x6631185c503ea 0x1f0c124802d0b9d))) (q (q (w 0xff400c80bf06ee 0x1e9430f8621047a 0x4400a81f50392 0x400681c900f2) (w 0x3600581f5047a 0x168c027801d0321 0x2e00581f5001a 0x92006c9a312bd)) (q (w 0x4008caab0406 0x8f400589690be6 0x1622005c16103ea 0x24000814d095a) (w 0x185432f86570252 0x56005823d0002 0x4ac015400f801e 0x136c08781870966))))) (q (q (q (q (w 0x130c128824f0416 0x25c498860f0bce 0x18bc31185c50012 0x161405480010c4e) (w 0x54007861f00ae 0x2e00581f5047a 0x168c0fa804f0f0d 0x2ac4f885b50252)) (q (w 0x584000800b0b3e 0x1e40da80c28017 0x2cac0e4802f0406 0x3c0058168801f) (w 0x2c58581f50016 0x3d2007c00b13b6 0x257a005c00f0016 0x39c0db400f9662))) (q (q (w 0x26400d40158012 0x72c0c582e08033 0x1c942f584110626 0x1ea438986cf12a6) (w 0xc1436686210dae 0x7d44b7848b0156 0x2b2200dc23d0002 0x214380859306ee)) (q (w 0x6c362862b0da6 0x540fa896f0392 0x354585401b8016 0x760178b2b0382) (w 0x6200fc1bb01b5 0x2405880e70ea6 0x3e00d800e8033 0x20b400dc5c90269)))) (q (q (q (w 0x541fe8157006e 0xa010c00b03ea 0x31404e400388f6 0x2c407380130122) (w 0x72403c89b90006 0x2c00481f50042 0x7411e8001001e 0x411e81f5131e)) (q (w 0x6c0bf80008007 0x8f40fa801507fa 0x5a2007c00b001e 0x40fa800f003a) (w 0x4e4b4800f847a 0x11ec0508acd0c61 0xce400c810906f2 0x4c0fa8aab12be))) (q (q (w 0x3c0e4804100f2 0x3c37e800b0006 0x24005814f0007 0xc2a38008801f) (w 0x442f940038016 0x411e800312d2 0x4f4001c161001e 0x1612006c00d0017)) (q (w 0xc20d8581155e 0x1c0c005896a801f 0x24c40af40118016 0x284295873f001e) (w 0x106c0e4807906f2 0xc0fa8aab12be 0x2d2007c00b12e2 0x35c37581ab000e)))))) (q (q (q (w 0x2400780f304da 0x1e00180110016 0x44408a846b0ef9 0x5c0d081bb0226) (w 0x2c006800701da 0x1eba003c0030012 0x1f9457f807b08f6 0x106c11e81b900f2)) (q (w 0x3e41a6800512e2 0x40018009000e 0xd3400289608003 0xc004800701f2) (w 0x257400b801e8017 0x32400081a30016 0x1c07c834d000a 0x1409b80030012))) (q (w 0x3e411e834d009a 0x402d8009000e 0x3f404580018006 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h61 h95 h109 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1400,Z2783,Z4025⟩,⟨Z543,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u63 (R u61 Z3136 61) 63),Z4092⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2025 40),Z3632,Z4163⟩,⟨Z1129,Z2354,Z3940,Z1129⟩⟩,⟨⟨(R u65 Z127 65),Z1437,Z2912,Z4041⟩,⟨(R Z616 u68 68),(R u98 (R u65 Z1689 65) 98),Z3317,Z4110⟩,⟨(R u82 Z914 82),(R u98 Z2157 98),Z3758,(R u82 Z914 82)⟩,⟨Z1215,Z2488,Z3965,Z1215⟩⟩,⟨⟨Z341,(R (R Z1495 u95 95) u125 125),Z3004,Z4058⟩,⟨(R (R Z695 u6 6) u16 16),(R Z1769 u36 36),Z3463,(R Z4127 u109 109)⟩,⟨Z970,Z2242,Z3830,Z970⟩,⟨Z1274,(R (R Z2615 u55 55) u59 59),Z3981,Z1274⟩⟩,⟨⟨(R u65 Z449 65),Z1532,(R (R Z3092 u59 59) u64 64),Z4074⟩,⟨(R (R Z774 u95 95) u111 111),(R u40 (R u34 Z1916 34) 40),Z3560,Z4147⟩,⟨Z1057,Z2269,Z3924,Z1057⟩,⟨(R u82 Z1334 82),Z2697,Z4008,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1407,Z2794,Z4029⟩,⟨Z551,Z1644,(R u63 (R u61 Z3140 61) 63),Z4096⟩,⟨(R u82 (R u65 Z862 65) 82),Z2067,Z3642,Z4167⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2370,Z3946,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1443,(R u123 Z2940 123),Z4045⟩,⟨Z622,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3333,(R Z4114 u109 109)⟩,⟨Z935,(R u98 Z2163 98),Z3763,Z935⟩,⟨(R Z1229 u72 72),Z2537,Z3969,(R Z1229 u72 72)⟩⟩,⟨⟨Z345,Z1500,(R u127 (R u123 Z3045 123) 127),Z4062⟩,⟨Z724,Z1791,Z3488,(R Z4131 u109 109)⟩,⟨(R u82 Z1000 82),Z2254,Z3854,(R u82 Z1000 82)⟩,⟨(R u18 Z1296 18),(R u123 Z2622 123),Z3986,(R u18 Z1296 18)⟩⟩,⟨⟨Z472,Z1538,(R (R Z3096 u59 59) u64 64),Z4078⟩,⟨Z806,(R u98 Z1948 98),Z3577,Z4151⟩,⟨Z1065,(R u61 Z2286 61),Z3928,Z1065⟩,⟨(R (R Z1366 u31 31) u59 59),Z2733,Z4013,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1423,Z2805,Z4033⟩,⟨Z560,(R (R Z1655 u95 95) u128 128),(R u61 Z3187 61),Z4100⟩,⟨(R u82 Z901 82),(R u34 Z2126 34),Z3683,(R u82 Z901 82)⟩,⟨(R Z1176 u95 95),(R Z2377 u109 109),Z3956,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z213 1),(R u61 Z1457 61),(R u123 Z2954 123),Z4049⟩,⟨Z647,(R u98 Z1735 98),Z3341,Z4119⟩,⟨Z949,(R (R Z2195 u47 47) u59 59),Z3784,Z949⟩,⟨(R Z1233 u72 72),(R u34 (R u18 Z2557 18) 34),Z3973,(R Z1233 u72 72)⟩⟩,⟨⟨(R Z349 u72 72),Z1514,(R u127 (R u123 Z3055 123) 127),Z4066⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z1828 98),Z3496,Z4136⟩,⟨(R Z1021 u68 68),Z2258,Z3864,(R Z1021 u68 68)⟩,⟨(R u82 Z1316 82),Z2647,Z3992,(R u82 Z1316 82)⟩⟩,⟨⟨Z518,Z1542,(R u123 Z3106 123),Z4082⟩,⟨Z813,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3602,Z4155⟩,⟨Z1076,Z2330,Z3932,Z1076⟩,⟨(R u123 Z1377 123),(R (R Z2748 u119 119) u125 125),Z4017,(R u123 Z1377 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1428,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4037⟩,⟨(R Z588 u16 16),(R u34 (R u1 Z1663 1) 34),(R (R Z3225 u125 125) u128 128),(R Z4104 u109 109)⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3722,(R u82 Z907 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3960,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),Z1478,Z2990,Z4053⟩,⟨Z658,(R u98 (R Z1745 u66 66) 98),Z3439,Z4123⟩,⟨Z962,Z2229,Z3823,Z962⟩,⟨Z1262,(R u98 (R u82 Z2586 82) 98),Z3977,Z1262⟩⟩,⟨⟨(R u65 Z437 65),Z1527,(R u127 (R u123 Z3062 123) 127),Z4070⟩,⟨Z752,Z1894,Z3539,Z4140⟩,⟨Z1039,Z2265,Z3919,Z1039⟩,⟨(R u82 Z1325 82),Z2680,(R Z3998 u109 109),(R u82 Z1325 82)⟩⟩,⟨⟨Z529,Z1552,(R u63 (R u61 Z3126 61) 63),Z4086⟩,⟨Z822,(R u40 Z2014 40),Z3617,Z4159⟩,⟨(R u82 Z1109 82),Z2339,Z3936,(R u82 Z1109 82)⟩,⟨(R Z1388 u95 95),Z2753,Z4021,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1401,Z2787,Z4026⟩,⟨Z544,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u63 (R u61 Z3137 61) 63),Z4093⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u8 Z2027 8) 40),Z3635,Z4164⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2367,Z3943,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z128 65),Z1438,(R u61 Z2918 61),Z4042⟩,⟨(R Z617 u68 68),(R u98 (R u65 Z1692 65) 98),Z3318,Z4111⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2158 98),Z3760,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1217,Z2499,Z3966,Z1217⟩⟩,⟨⟨Z342,(R (R Z1496 u95 95) u125 125),Z3010,Z4059⟩,⟨Z700,Z1778,Z3464,(R Z4128 u109 109)⟩,⟨(R u18 Z972 18),Z2250,Z3832,(R u18 Z972 18)⟩,⟨Z1280,(R (R Z2616 u55 55) u59 59),Z3982,Z1280⟩⟩,⟨⟨(R u65 Z450 65),Z1533,(R (R Z3093 u59 59) u64 64),Z4075⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 (R u34 Z1917 34) 40),Z3561,Z4148⟩,⟨Z1058,Z2270,Z3925,Z1058⟩,⟨Z1341,Z2700,Z4010,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1412,Z2799,Z4030⟩,⟨Z555,Z1646,Z3177,Z4097⟩,⟨(R u82 (R u65 Z864 65) 82),Z2076,Z3649,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1156,Z2371,Z3950,Z1156⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1444,(R u123 Z2942 123),Z4046⟩,⟨Z628,(R u98 Z1730 98),Z3335,Z4115⟩,⟨Z936,Z2170,Z3764,Z936⟩,⟨Z1230,Z2538,Z3970,Z1230⟩⟩,⟨⟨Z346,Z1503,(R u127 (R u123 Z3049 123) 127),Z4063⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1794,Z3491,(R Z4132 u109 109)⟩,⟨(R u82 Z1007 82),Z2255,Z3858,(R u82 Z1007 82)⟩,⟨(R u18 Z1297 18),(R u123 Z2634 123),Z3987,(R u18 Z1297 18)⟩⟩,⟨⟨Z501,Z1539,(R u123 Z3099 123),Z4079⟩,⟨Z807,Z1958,Z3578,Z4152⟩,⟨Z1069,(R u61 Z2293 61),Z3929,Z1069⟩,⟨(R (R Z1367 u31 31) u59 59),Z2736,Z4014,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1425,Z2859,Z4034⟩,⟨Z562,(R (R Z1656 u95 95) u128 128),Z3221,Z4101⟩,⟨(R u82 Z902 82),(R u34 Z2131 34),Z3686,(R u82 Z902 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2380 u109 109),Z3957,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R u61 Z1465 61),(R Z2963 u125 125),Z4050⟩,⟨Z650,(R u98 Z1736 98),Z3357,Z4120⟩,⟨Z950,(R (R Z2196 u47 47) u59 59),Z3787,Z950⟩,⟨(R Z1234 u72 72),(R u34 (R u18 Z2561 18) 34),Z3974,(R Z1234 u72 72)⟩⟩,⟨⟨(R u1 Z414 1),Z1516,(R u127 (R u123 Z3056 123) 127),Z4067⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z1839 98),Z3506,Z4137⟩,⟨Z1023,Z2259,Z3866,Z1023⟩,⟨(R u82 Z1319 82),Z2652,Z3994,(R u82 Z1319 82)⟩⟩,⟨⟨Z519,Z1545,Z3111,(R Z4083 u109 109)⟩,⟨Z815,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3613,Z4156⟩,⟨(R u18 Z1081 18),Z2331,Z3933,(R u18 Z1081 18)⟩,⟨Z1381,(R (R Z2750 u119 119) u125 125),Z4018,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1432,(R (R Z2907 u119 119) u128 128),Z4038⟩,⟨(R Z612 u68 68),(R u34 (R u1 Z1666 1) 34),(R (R Z3226 u125 125) u128 128),Z4105⟩,⟨(R u82 Z909 82),(R u98 Z2148 98),Z3724,(R u82 Z909 82)⟩,⟨Z1210,(R (R Z2484 u111 111) u128 128),Z3962,Z1210⟩⟩,⟨⟨(R u65 Z238 65),Z1479,Z2992,Z4054⟩,⟨(R Z666 u109 109),Z1746,Z3452,(R Z4124 u109 109)⟩,⟨Z965,Z2230,Z3826,Z965⟩,⟨Z1267,(R u98 (R u82 Z2587 82) 98),Z3978,Z1267⟩⟩,⟨⟨(R u65 Z440 65),Z1528,(R u127 (R u123 Z3063 123) 127),Z4071⟩,⟨Z755,(R Z1900 u109 109),Z3540,Z4142⟩,⟨Z1048,Z2266,Z3921,Z1048⟩,⟨(R u82 Z1329 82),Z2690,Z4000,(R u82 Z1329 82)⟩⟩,⟨⟨Z531,Z1606,(R u63 (R u61 Z3127 61) 63),Z4089⟩,⟨(R Z824 u72 72),(R u40 Z2019 40),Z3618,Z4160⟩,⟨(R u82 Z1113 82),Z2342,Z3937,(R u82 Z1113 82)⟩,⟨Z1394,Z2755,Z4022,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1403,Z2788,Z4027⟩,⟨Z546,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u63 (R u61 Z3138 61) 63),Z4094⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u8 Z2031 8) 40),Z3639,Z4165⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2368,Z3944,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z129 65),Z1439,(R u61 Z2919 61),Z4043⟩,⟨Z618,(R u98 (R u65 Z1694 65) 98),Z3327,Z4112⟩,⟨Z917,(R u98 Z2160 98),Z3761,Z917⟩,⟨Z1223,Z2513,Z3967,Z1223⟩⟩,⟨⟨Z343,(R (R Z1497 u95 95) u125 125),Z3013,Z4060⟩,⟨Z701,Z1779,Z3465,(R Z4129 u109 109)⟩,⟨(R u82 Z997 82),Z2252,Z3848,(R u82 Z997 82)⟩,⟨Z1282,(R (R Z2619 u55 55) u59 59),Z3983,Z1282⟩⟩,⟨⟨Z460,Z1535,(R (R Z3094 u59 59) u64 64),Z4076⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1936 98),Z3572,Z4149⟩,⟨Z1063,Z2273,Z3926,Z1063⟩,⟨(R (R Z1363 u31 31) u59 59),(R u61 Z2705 61),Z4011,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1413,Z2802,Z4031⟩,⟨Z556,Z1649,(R u61 Z3183 61),Z4098⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2112 u109 109),Z3670,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1158,Z2374,(R Z3951 u109 109),Z1158⟩⟩,⟨⟨Z194,Z1445,Z2947,Z4047⟩,⟨Z633,(R u98 Z1731 98),Z3337,Z4117⟩,⟨Z941,(R (R Z2191 u47 47) u59 59),Z3765,Z941⟩,⟨(R Z1231 u72 72),Z2539,(R Z3971 u109 109),(R Z1231 u72 72)⟩⟩,⟨⟨(R Z347 u72 72),Z1504,(R u127 (R u123 Z3050 123) 127),Z4064⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z1796,Z3493,Z4133⟩,⟨(R u82 Z1009 82),Z2256,Z3860,(R u82 Z1009 82)⟩,⟨(R u18 Z1299 18),(R u123 Z2635 123),Z3988,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z510 u66 66),Z1540,(R u123 Z3100 123),Z4080⟩,⟨Z809,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3579,Z4153⟩,⟨Z1070,(R u61 Z2295 61),(R Z3930 u109 109),Z1070⟩,⟨Z1369,Z2745,Z4015,Z1369⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1426,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4035⟩,⟨Z564,(R (R Z1657 u95 95) u128 128),Z3223,Z4102⟩,⟨(R u82 Z903 82),(R u34 Z2134 34),Z3716,(R u82 Z903 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2435,Z3958,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R u61 Z1466 61),Z2965,Z4051⟩,⟨Z652,(R u98 Z1739 98),Z3434,Z4121⟩,⟨Z951,Z2223,Z3791,Z951⟩,⟨Z1235,(R u98 (R u82 Z2577 82) 98),Z3975,Z1235⟩⟩,⟨⟨(R u1 Z415 1),Z1522,(R u127 (R u123 Z3057 123) 127),Z4068⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z1877,Z3517,Z4138⟩,⟨Z1027,Z2261,Z3875,Z1027⟩,⟨(R u82 Z1322 82),Z2678,Z3996,(R u82 Z1322 82)⟩⟩,⟨⟨Z522,Z1546,(R Z3123 u128 128),(R Z4084 u109 109)⟩,⟨Z816,(R (R Z2010 u111 111) u119 119),Z3614,Z4157⟩,⟨(R u82 Z1103 82),Z2332,Z3934,(R u82 Z1103 82)⟩,⟨(R u123 Z1382 123),(R Z2751 u125 125),Z4019,(R u123 Z1382 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1433,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4039⟩,⟨(R Z613 u68 68),(R u34 (R u1 Z1668 1) 34),(R (R Z3227 u125 125) u128 128),Z4108⟩,⟨(R u82 Z910 82),(R u98 Z2152 98),Z3745,(R u82 Z910 82)⟩,⟨Z1212,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3963,Z1212⟩⟩,⟨⟨(R u65 Z239 65),Z1481,Z2997,(R Z4055 u109 109)⟩,⟨(R Z669 u109 109),Z1763,Z3460,(R Z4125 u109 109)⟩,⟨Z966,Z2233,Z3828,Z966⟩,⟨Z1268,Z2594,Z3979,Z1268⟩⟩,⟨⟨(R u65 Z443 65),Z1529,(R u123 Z3068 123),Z4072⟩,⟨Z761,(R Z1903 u109 109),Z3542,Z4144⟩,⟨Z1051,Z2267,Z3922,Z1051⟩,⟨(R u82 Z1331 82),Z2691,Z4003,(R u82 Z1331 82)⟩⟩,⟨⟨Z539,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u63 (R u61 Z3128 61) 63),Z4090⟩,⟨(R Z825 u72 72),(R u40 (R u8 Z2020 8) 40),Z3619,Z4161⟩,⟨(R u82 Z1115 82),Z2344,Z3938,(R u82 Z1115 82)⟩,⟨Z1395,Z2781,Z4023,Z1395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1404,Z2793,Z4028⟩,⟨Z550,Z1643,(R u63 (R u61 Z3139 61) 63),Z4095⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,Z3641,Z4166⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2369,Z3945,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1440,(R u61 Z2931 61),Z4044⟩,⟨Z621,(R u98 (R u65 Z1695 65) 98),Z3328,Z4113⟩,⟨Z934,(R u98 Z2161 98),Z3762,Z934⟩,⟨Z1226,Z2525,Z3968,Z1226⟩⟩,⟨⟨Z344,(R (R Z1499 u95 95) u125 125),Z3015,Z4061⟩,⟨Z704,Z1789,Z3467,(R Z4130 u109 109)⟩,⟨(R u82 Z998 82),Z2253,Z3849,(R u82 Z998 82)⟩,⟨Z1285,(R (R Z2620 u55 55) u59 59),Z3984,Z1285⟩⟩,⟨⟨Z471,Z1536,(R Z3095 u59 59),Z4077⟩,⟨Z804,(R u98 Z1937 98),Z3575,Z4150⟩,⟨Z1064,(R u61 Z2282 61),Z3927,Z1064⟩,⟨(R (R Z1364 u31 31) u59 59),Z2732,Z4012,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1421,Z2804,Z4032⟩,⟨Z557,(R (R Z1654 u95 95) u128 128),(R u61 Z3184 61),Z4099⟩,⟨(R u18 (R Z900 u2 2) 18),Z2117,Z3680,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1167,Z2375,Z3952,Z1167⟩⟩,⟨⟨(R u1 Z211 1),Z1447,(R u123 Z2953 123),Z4048⟩,⟨Z634,(R u98 Z1732 98),Z3339,Z4118⟩,⟨Z948,(R (R Z2193 u47 47) u59 59),Z3773,Z948⟩,⟨(R Z1232 u72 72),(R u34 (R u18 Z2551 18) 34),Z3972,(R Z1232 u72 72)⟩⟩,⟨⟨(R Z348 u72 72),Z1512,(R u127 (R u123 Z3051 123) 127),Z4065⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1827 98),Z3495,Z4135⟩,⟨(R u82 Z1011 82),Z2257,Z3861,(R u82 Z1011 82)⟩,⟨(R u18 Z1303 18),(R Z2643 u119 119),Z3991,(R u18 Z1303 18)⟩⟩,⟨⟨Z512,Z1541,(R u123 Z3101 123),Z4081⟩,⟨Z810,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3601,Z4154⟩,⟨Z1072,Z2329,Z3931,Z1072⟩,⟨(R u123 Z1371 123),(R (R Z2747 u119 119) u125 125),Z4016,(R u123 Z1371 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z1427,Z2898,Z4036⟩,⟨Z565,Z1659,(R (R Z3224 u125 125) u128 128),Z4103⟩,⟨(R u82 Z906 82),(R u34 Z2137 34),Z3719,(R u82 Z906 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3959,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R u61 Z1467 61),Z2977,Z4052⟩,⟨Z656,(R u98 Z1740 98),Z3437,Z4122⟩,⟨Z961,Z2226,Z3792,Z961⟩,⟨Z1260,(R u98 (R u82 Z2583 82) 98),Z3976,Z1260⟩⟩,⟨⟨(R u1 Z417 1),Z1525,(R u127 (R u123 Z3061 123) 127),(R Z4069 u109 109)⟩,⟨Z751,Z1881,Z3536,Z4139⟩,⟨Z1038,Z2262,Z3881,Z1038⟩,⟨(R u82 Z1323 82),Z2679,(R Z3997 u109 109),(R u82 Z1323 82)⟩⟩,⟨⟨Z524,Z1551,(R u63 (R u61 Z3125 61) 63),Z4085⟩,⟨Z819,(R u40 Z2013 40),Z3616,Z4158⟩,⟨(R u82 Z1107 82),Z2333,Z3935,(R u82 Z1107 82)⟩,⟨(R u123 Z1383 123),(R (R Z2752 u119 119) u125 125),Z4020,(R u123 Z1383 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1436,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4040 u109 109)⟩,⟨(R Z615 u68 68),(R u34 (R u1 Z1669 1) 34),(R Z3228 u125 125),Z4109⟩,⟨(R u82 Z912 82),(R u98 Z2154 98),Z3756,(R u82 Z912 82)⟩,⟨Z1213,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3964,Z1213⟩⟩,⟨⟨Z340,Z1490,Z2998,Z4056⟩,⟨Z671,(R Z1768 u36 36),Z3462,(R Z4126 u109 109)⟩,⟨Z967,Z2235,Z3829,Z967⟩,⟨Z1273,Z2604,Z3980,Z1273⟩⟩,⟨⟨(R u65 Z446 65),Z1530,Z3071,Z4073⟩,⟨(R (R Z773 u95 95) u111 111),(R u40 (R u34 Z1906 34) 40),Z3543,Z4146⟩,⟨Z1053,Z2268,Z3923,Z1053⟩,⟨(R u82 Z1332 82),Z2692,Z4006,(R u82 Z1332 82)⟩⟩,⟨⟨Z541,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u61 Z3135 61) 63),Z4091⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u8 Z2021 8) 40),Z3620,Z4162⟩,⟨(R u82 Z1120 82),Z2345,Z3939,(R u82 Z1120 82)⟩,⟨Z1399,Z2782,(R Z4024 u109 109),Z1399⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
