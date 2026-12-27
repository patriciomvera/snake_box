import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2577123 : Store4 := (node (node (node (node (node (lf 548871) (lf 31339772698647) (lf 139104396091565) (lf 128655343566906)) (node (lf 47830836371463) (lf 12953551008) (lf 1711436585663037532) (lf 15369764960)) (node (lf 157232243359766) (lf 14564368595) (lf 3539291) (lf 157232243359766)) (node (lf 58827831894059) (lf 123709890928797) (lf 10603905054) (lf 58827831894059))) (node (node (lf 13355901063) (lf 1414163272302936090) (lf 132507124990184) (lf 138551351017536)) (node (lf 972865490711134356) (lf 1026937276964864194) (lf 3350935) (lf 15704342630)) (node (lf 88521357631641) (lf 66526963769431) (lf 3539313) (lf 88521357631641)) (node (lf 15906218155) (lf 14967070879) (lf 1597603) (lf 15906218155))) (node (node (lf 112711552966797) (lf 35738221912093) (lf 68727597867123) (lf 16912449603)) (node (lf 102815008792731) (lf 8043708269824413548682) (lf 3260709) (lf 102815008792731)) (node (lf 1368227) (lf 122610379350227) (lf 102264782405656) (lf 1368227)) (node (lf 106114751783085) (lf 893029) (lf 16912449571) (lf 106114751783085))) (node (node (lf 12013723795) (lf 139101174472877) (lf 991287) (lf 1876054)) (node (lf 8043618172539877081226) (lf 1071978770998050958) (lf 3277117) (lf 8043618172539877081226)) (node (lf 88859811120682653817520134) (lf 68725987057749) (lf 10469687324) (lf 88859811120682653817520134)) (node (lf 102816619585683) (lf 130307900334251) (lf 12214640694) (lf 102816619585683)))) (node (node (node (lf 1335431) (lf 12282380438) (lf 9298226494919463764140) (lf 138550948364346)) (node (lf 100615985504407) (lf 1663171) (lf 14020088509751603462204) (lf 133055940280416)) (node (lf 88521357582479) (lf 14832836821) (lf 3490145) (lf 88521357582479)) (node (lf 129205167038635) (lf 139103053717661) (lf 10604036126) (lf 129205167038635))) (node (node (lf 9597722763) (lf 103366643826858) (lf 132506990739632) (lf 1597526)) (node (lf 1269787) (lf 14564270279) (lf 3383707) (lf 16912449638)) (node (lf 123708011454623) (lf 66526963769369) (lf 3187075) (lf 123708011454623)) (node (lf 8707709976289488486540) (lf 193520556802136) (lf 1335382) (lf 8707709976289488486540))) (node (node (lf 113811198697611) (lf 106115557187765) (lf 136905641320629) (lf 123159127523406)) (node (lf 102814874558603) (lf 893005) (lf 3359023) (lf 102814874558603)) (node (lf 434221) (lf 122610245001371) (lf 119856968712216) (lf 434221)) (node (lf 132504104607919) (lf 1941733) (lf 11677646894) (lf 132504104607919))) (node (node (lf 14161436819) (lf 7084401006900703232156) (lf 843863) (lf 16241279062)) (node (lf 88521223397525) (lf 794703) (lf 3473729) (lf 88521223397525)) (node (lf 100617059360903) (lf 68725987057693) (lf 10469818396) (lf 100617059360903)) (node (lf 6863008549520194945170) (lf 1071986469458690218) (lf 136351656640566) (lf 6863008549520194945170)))) (node (node (node (lf 1597579) (lf 35737953558569) (lf 16175194287) (lf 119859653066816)) (node (lf 711652314142883974) (lf 1646787) (lf 139104597409980) (lf 1876070)) (node (lf 122606218076311) (lf 16443416725) (lf 3211625) (lf 122606218076311)) (node (lf 6862972516324592599178) (lf 9298167940976811344028) (lf 136350046027806) (lf 6862972516324592599178))) (node (node (lf 10403045515) (lf 1548349) (lf 134706483585203) (lf 1876163)) (node (lf 50029859676187) (lf 58829979639883) (lf 3359007) (lf 138554169589866)) (node (lf 123708011454617) (lf 136904298930329) (lf 3416479) (lf 123708011454617)) (node (lf 20267261990) (lf 123709958095064) (lf 1876131) (lf 20267261990))) (node (node (lf 113811198828687) (lf 103916399665309) (lf 139104933028021) (lf 128656685744206)) (node (lf 102815008776331) (lf 15906611405) (lf 3522863) (lf 102815008776331)) (node (lf 1482915) (lf 990912328639266970) (lf 131951596797976) (lf 1482915)) (node (lf 1080961229026328744) (lf 13282196222757368004648) (lf 102266795671606) (lf 1080961229026328744))) (node (node (lf 117108525703317) (lf 9298010295745849426076) (lf 8121131097) (lf 14630559834)) (node (lf 121508719730837) (lf 1728595) (lf 3195205) (lf 121508719730837)) (node (lf 3825541159) (lf 139103322218715) (lf 138548935098396) (lf 3825541159)) (node (lf 7852204085) (lf 68727060930667) (lf 13087752250) (lf 7852204085)))) (node (node (node (lf 10134610055) (lf 94300641405253634983526424) (lf 1080995317913600174) (lf 128655746220096)) (node (lf 119307280507029) (lf 1745097) (lf 1949918) (lf 16643981413)) (node (lf 999887088878043286) (lf 5839151127) (lf 3285391) (lf 999887088878043286)) (node (lf 4094009387) (lf 15101321435) (lf 12215148598) (lf 4094009387))) (node (node (lf 13624369291) (lf 68723839311931) (lf 134156727763122) (lf 16107724912)) (node (lf 50029859659795) (lf 129207314800843) (lf 3490079) (lf 136355683172466)) (node (lf 1008911880453079192) (lf 1558296054712647754) (lf 85772107743256) (lf 1008911880453079192)) (node (lf 1071953480082866342) (lf 63229100089443) (lf 16241279011) (lf 1071953480082866342))) (node (node (lf 927837191354310790) (lf 139100906021021) (lf 9298276040562678857908) (lf 138552290541646)) (node (lf 120409073868939) (lf 122609439694991) (lf 3391803) (lf 120409073868939)) (node (lf 1482925) (lf 53332555817037) (lf 100066027552796) (lf 1482925)) (node (lf 92487031301390908245950482) (lf 1080992018976014504) (lf 113261912113206) (lf 92487031301390908245950482))) (node (node (lf 47830836387863) (lf 21475369020) (lf 16712106216) (lf 131956025983066)) (node (lf 8117414157133615939724) (lf 133605361344659) (lf 3424599) (lf 8117414157133615939724)) (node (lf 15637749927) (lf 139103053766861) (lf 102265185058846) (lf 15637749927)) (node (lf 16443154611) (lf 132507057873069) (lf 123157785346106) (lf 16443154611))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825655847) (lf 132507057627309) (lf 131953878499386)) (node (lf 47832447049751) (lf 106115489988768) (lf 1711436585663037500) (lf 15033221216)) (node (lf 19193389082) (lf 14832804051) (lf 3318163) (lf 19193389082)) (node (lf 102816082665643) (lf 139103322218701) (lf 119857371365406) (lf 102816082665643))) (node (node (lf 13356032135) (lf 1414162721943142426) (lf 1085498367919587504) (lf 13825065027)) (node (lf 118757524684948) (lf 1630279) (lf 3482023) (lf 16107044966)) (node (lf 106113677910173) (lf 53332287348761) (lf 3309941) (lf 106113677910173)) (node (lf 12685025453) (lf 14966972575) (lf 13825064995) (lf 12685025453))) (node (node (lf 112161729912970) (lf 68723839311917) (lf 112434528969722038816768052) (lf 16913031292)) (node (lf 120407194837147) (lf 8634004080183119200394) (lf 3309861) (lf 120407194837147)) (node (lf 1400995) (lf 122610379350219) (lf 13087473688) (lf 1400995)) (node (lf 132503030849709) (lf 958565) (lf 16912769148) (lf 132503030849709))) (node (node (lf 14161207443) (lf 139101174472861) (lf 942183) (lf 835670)) (node (lf 1286173) (lf 1071978770998018190) (lf 3350935) (lf 1286173)) (node (lf 100617059377319) (lf 53332555767837) (lf 119857237147676) (lf 100617059377319)) (node (lf 133603213631667) (lf 130307900137643) (lf 15369420854) (lf 133603213631667)))) (node (node (node (lf 1597575) (lf 12282282134) (lf 9298240007367613317292) (lf 13087801408)) (node (lf 100615582834823) (lf 1728707) (lf 139104664527037) (lf 136354475212896)) (node (lf 122606352326807) (lf 16443449557) (lf 3514795) (lf 122606352326807)) (node (lf 102816082649227) (lf 139103053652125) (lf 128653464518686) (lf 102816082649227))) (node (node (lf 10403029131) (lf 103366643826842) (lf 1990771) (lf 14630469699)) (node (lf 17044376608787) (lf 15638012103) (lf 3211529) (lf 131957099724906)) (node (lf 106113677893785) (lf 136904298930389) (lf 3219847) (lf 106113677893785)) (node (lf 1433647) (lf 123710025212121) (lf 14630469667) (lf 1433647))) (node (node (lf 96217938911367) (lf 106115557187757) (lf 139104664576213) (lf 13825253454)) (node (lf 120407060603019) (lf 14832738507) (lf 3408175) (lf 120407060603019)) (node (lf 10773348927599370633250) (lf 999920078253867210) (lf 123155503644696) (lf 10773348927599370633250)) (node (lf 132504104607917) (lf 2007269) (lf 123156980039726) (lf 132504104607917))) (node (node (lf 15944596496403) (lf 9298023808194401697964) (lf 843831) (lf 16643981398)) (node (lf 121506840682651) (lf 925775) (lf 3506497) (lf 121506840682651)) (node (lf 783718705347707014) (lf 68725718556701) (lf 128653330300956) (lf 783718705347707014)) (node (lf 8929061900174174208146) (lf 1071986469458493610) (lf 138550679928886) (lf 8929061900174174208146)))) (node (node (node (lf 1335443) (lf 66524816023607) (lf 16040943823) (lf 123158187999296)) (node (lf 1253401) (lf 1679555) (lf 139104597278908) (lf 15705350250)) (node (lf 122606218076303) (lf 5973401683) (lf 3391851) (lf 122606218076303)) (node (lf 8633859947400709554314) (lf 9298167940976811278492) (lf 138549069316126) (lf 8633859947400709554314))) (node (node (lf 11476787339) (lf 35738222026805) (lf 133605898215603) (lf 835651)) (node (lf 50029725442067) (lf 120410416455883) (lf 3408159) (lf 133057014022256)) (node (lf 864779649745649816) (lf 136903761928345) (lf 3506557) (lf 864779649745649816)) (node (lf 166029410254886) (lf 123709958095008) (lf 1335398) (lf 166029410254886))) (node (node (lf 927828394254614662) (lf 139100906021045) (lf 9298276040563618513076) (lf 131955220676686)) (node (lf 120407194820747) (lf 15906480269) (lf 3326259) (lf 120407194820747)) (node (lf 1417385) (lf 999919527894007962) (lf 136349643374616) (lf 1417385)) (node (lf 1080969475564880044) (lf 136905372803273) (lf 105565330604086) (lf 1080969475564880044))) (node (node (lf 954862087250813074) (lf 9298023808193998979228) (lf 8121131065) (lf 15369715802)) (node (lf 6936696433977169445004) (lf 50033618231379) (lf 3293509) (lf 6936696433977169445004)) (node (lf 7046766631) (lf 123709890977949) (lf 10940039198) (lf 7046766631)) (node (lf 7852236853) (lf 110016382146554406048989228) (lf 113262180548666) (lf 7852236853)))) (node (node (node (lf 11208351879) (lf 1531963) (lf 1974385) (lf 131954281152576)) (node (lf 119307817394327) (lf 1745101) (lf 3162371) (lf 16644874360)) (node (lf 999887088878043278) (lf 12617969311018801217558) (lf 3408241) (lf 999887088878043278)) (node (lf 11879686315) (lf 15101321423) (lf 12482723875) (lf 11879686315))) (node (node (lf 13624500363) (lf 68723570860061) (lf 1099011914909499570) (lf 16241942642)) (node (lf 32437673615371) (lf 120410416439435) (lf 3522847) (lf 138554706460786)) (node (lf 1008911880453062808) (lf 1558296054712647706) (lf 86871619387416) (lf 1008911880453062808)) (node (lf 1071953480082866318) (lf 1053967672365564066) (lf 16241680498) (lf 1071953480082866318))) (node (node (lf 10134659219) (lf 106115557138589) (lf 991347) (lf 14630469718)) (node (lf 6862900449933387776138) (lf 1071978770998051014) (lf 3473723) (lf 6862900449933387776138)) (node (lf 1876149) (lf 68725987057755) (lf 102265050841116) (lf 1876149)) (node (lf 102816619602099) (lf 1630362445917274154) (lf 12214517814) (lf 102816619602099))) (node (node (lf 30238650327059) (lf 21475369016) (lf 16712106200) (lf 133055537627226)) (node (lf 8117414155484147122316) (lf 981901281160872082) (lf 3359067) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 121510733389981) (lf 105563719991326) (lf 15637815465)) (node (lf 12685058197) (lf 139104127639757) (lf 12483076154) (lf 12685058197))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 139104127393965) (lf 133053390143546)) (node (lf 100615582834835) (lf 12953452704) (lf 1711436585662906428) (lf 128657893703776)) (node (lf 19193389078) (lf 16443416787) (lf 3375457) (lf 19193389078)) (node (lf 96218878664843) (lf 123709890863261) (lf 123155906297886) (lf 96218878664843))) (node (node (lf 145138219417606) (lf 103916399648939) (lf 132507124990128) (lf 13826023502)) (node (lf 118757994471574) (lf 113812943986823) (lf 3514795) (lf 16241279078)) (node (lf 123705863954589) (lf 66526426882073) (lf 3342709) (lf 123705863954589)) (node (lf 15906250925) (lf 1008928926708908190) (lf 13825761358) (lf 15906250925))) (node (node (lf 96217938911371) (lf 68723839311901) (lf 139104933028083) (lf 13825130574)) (node (lf 102814874558611) (lf 8634058123378647646346) (lf 3326245) (lf 102814874558611)) (node (lf 1466531) (lf 122610379350171) (lf 113259898847256) (lf 1466531)) (node (lf 106114751783081) (lf 1876195) (lf 13087653934) (lf 106114751783081))) (node (node (lf 12013756563) (lf 139100905971869) (lf 942167) (lf 15704342614)) (node (lf 10478164998020038606868) (lf 8781650092016033906830) (lf 3375425) (lf 10478164998020038606868)) (node (lf 96218610196615) (lf 68725987057741) (lf 123155772080156) (lf 96218610196615)) (node (lf 133602945163411) (lf 131407411962027) (lf 12214648886) (lf 133602945163411)))) (node (node (node (lf 1204363) (lf 100617260679318) (lf 16175194347) (lf 113262583201856)) (node (lf 100615985488019) (lf 1859779) (lf 139104664395965) (lf 138553498501216)) (node (lf 122606352326799) (lf 16443482325) (lf 3539297) (lf 122606352326799)) (node (lf 129205167055019) (lf 9298167940976811344076) (lf 131951999451166) (lf 129205167055019))) (node (node (lf 11476770955) (lf 103366643761306) (lf 64329148424243) (lf 14631329882)) (node (lf 17044376608779) (lf 15638143177) (lf 3391773) (lf 133056611369066)) (node (lf 123705863938201) (lf 136903762026649) (lf 3375485) (lf 123705863938201)) (node (lf 166029410254886) (lf 123710025179297) (lf 14631067738) (lf 166029410254886))) (node (node (lf 113810124955783) (lf 106115557187741) (lf 139104664576181) (lf 15369617486)) (node (lf 120409073885339) (lf 15906480331) (lf 3457327) (lf 120409073885339)) (node (lf 1384611) (lf 999920078253867162) (lf 15369175064) (lf 1384611)) (node (lf 132504104607913) (lf 7047274535) (lf 11677777966) (lf 132504104607913))) (node (node (lf 86321931657363) (lf 9298023808194401697948) (lf 712759) (lf 16912449622)) (node (lf 121506840682645) (lf 794701) (lf 3522881) (lf 121506840682645)) (node (lf 819747502366670982) (lf 123709890978005) (lf 133051376877596) (lf 819747502366670982)) (node (lf 7852171315) (lf 1071985919098699946) (lf 105565599039546) (lf 7852171315)))) (node (node (node (lf 1597587) (lf 66524816023605) (lf 16040943791) (lf 15369502784)) (node (lf 48932092846103) (lf 1745091) (lf 139104060407996) (lf 16241279077)) (node (lf 122606218043535) (lf 5973401623) (lf 3539307) (lf 122606218043535)) (node (lf 8633913990596238000266) (lf 9298154428528259072156) (lf 11678277678) (lf 8633913990596238000266))) (node (node (lf 13624270987) (lf 35738222026797) (lf 134156727894226) (lf 1597542)) (node (lf 50031738724379) (lf 129206509478091) (lf 3440927) (lf 136355548954736)) (node (lf 1008894837821505688) (lf 1008925627771322520) (lf 3539325) (lf 1008894837821505688)) (node (lf 97318524510375) (lf 123709958062240) (lf 15704809578) (lf 97318524510375))) (node (node (lf 927837190347636870) (lf 103916399599773) (lf 9150688575524852891828) (lf 133054732320846)) (node (lf 120409073901723) (lf 1695823) (lf 3211577) (lf 120409073901723)) (node (lf 1482921) (lf 1810525) (lf 138548666662936) (lf 1482921)) (node (lf 1080969475564880040) (lf 136905372803241) (lf 12214362166) (lf 1080969475564880040))) (node (node (lf 954862087519248530) (lf 1581121) (lf 8120901689) (lf 14630568026)) (node (lf 8117288054694580748428) (lf 63228026216531) (lf 3342661) (lf 8117288054694580748428)) (node (lf 466985) (lf 139103053766869) (lf 95668115193886) (lf 466985)) (node (lf 12685058227) (lf 139104396091627) (lf 12482953274) (lf 12685058227)))) (node (node (node (lf 13355835527) (lf 1414163272303001642) (lf 202317723697256) (lf 133053792796736)) (node (lf 119307817394325) (lf 1876173) (lf 3195139) (lf 16912449637)) (node (lf 999887088878010510) (lf 1777753) (lf 3457393) (lf 999887088878010510)) (node (lf 12684992683) (lf 15101321375) (lf 12483584058) (lf 12684992683))) (node (node (lf 7453250302387237781643) (lf 35738221977629) (lf 133605831098546) (lf 16643981379)) (node (lf 50029859659787) (lf 129206509461643) (lf 3178789) (lf 138555109113976)) (node (lf 319523) (lf 1558296054712582170) (lf 10939990040) (lf 319523)) (node (lf 1071953480082833550) (lf 1089996469384528034) (lf 16643981347) (lf 1071953480082833550))) (node (node (lf 12013707411) (lf 139101174472885) (lf 991335) (lf 15033172054)) (node (lf 8043492070650799079562) (lf 999912930287337614) (lf 3506491) (lf 8043492070650799079562)) (node (lf 1026919682631073954) (lf 53332555816989) (lf 105563585773596) (lf 1026919682631073954)) (node (lf 133602945179827) (lf 1630361895557480490) (lf 119858981978166) (lf 133602945179827))) (node (node (lf 47830836371475) (lf 106115557105825) (lf 16712007896) (lf 136354072559706)) (node (lf 8117414157133615890572) (lf 1089987672217763986) (lf 3391835) (lf 8117414157133615890572)) (node (lf 1400875) (lf 139103053766813) (lf 13087522846) (lf 1400875)) (node (lf 16443220149) (lf 139104127639725) (lf 15369453626) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 12282380454) (lf 8855504637150434525356) (lf 136351925076026)) (node (lf 87421443301511) (lf 1630403) (lf 1711436585126035516) (lf 131956428636256)) (node (lf 122606352326811) (lf 14295916693) (lf 3408225) (lf 122606352326811)) (node (lf 129204361732267) (lf 139103322218653) (lf 15369224222) (lf 129204361732267))) (node (node (lf 1138699) (lf 846779546229620890) (lf 132507124957360) (lf 704579)) (node (lf 118757994471572) (lf 109964519030918) (lf 3547567) (lf 16643981414)) (node (lf 106113677910169) (lf 66526963769429) (lf 3449251) (lf 106113677910169)) (node (lf 15906349229) (lf 1843297) (lf 704547) (lf 15906349229))) (node (node (lf 113810124955787) (lf 95509714816837451367415836) (lf 136905641320661) (lf 119860592590926)) (node (lf 120407060603027) (lf 761933) (lf 3162407) (lf 120407060603027)) (node (lf 1859747) (lf 122610245066907) (lf 10201251864) (lf 1859747)) (node (lf 132503030849705) (lf 1908965) (lf 113261375242286) (lf 132503030849705))) (node (node (lf 14161240211) (lf 139100905906333) (lf 942135) (lf 16107044950)) (node (lf 1279072875734867994) (lf 7584096335) (lf 3408193) (lf 1279072875734867994)) (node (lf 100616656707719) (lf 53332555702301) (lf 15369207836) (lf 100616656707719)) (node (lf 133603213598867) (lf 1071986469458690250) (lf 128655075131446) (lf 133603213598867)))) (node (node (node (lf 1335435) (lf 35737953558581) (lf 16175194319) (lf 12885606464)) (node (lf 100615985488007) (lf 1459221260487196738) (lf 139104597410012) (lf 835685)) (node (lf 87421577519247) (lf 14832803989) (lf 3178857) (lf 87421577519247)) (node (lf 129205167022219) (lf 8265136760400524181660) (lf 133051511095326) (lf 129205167022219))) (node (node (lf 13624254603) (lf 102816283967642) (lf 134706483716275) (lf 15033983072)) (node (lf 32437673631771) (lf 1663051) (lf 3490077) (lf 136355146301546)) (node (lf 123708011454621) (lf 136904298930377) (lf 3391869) (lf 123708011454621)) (node (lf 20267261994) (lf 123709890961569) (lf 15033720928) (lf 20267261994))) (node (node (lf 113811198697607) (lf 139101174472891) (lf 139104933028053) (lf 13825261646)) (node (lf 102815008776339) (lf 13758980237) (lf 3506479) (lf 102815008776339)) (node (lf 1417379) (lf 999920078253801626) (lf 10201382936) (lf 1417379)) (node (lf 864788446912544936) (lf 1908841) (lf 138550143057966) (lf 864788446912544936))) (node (node (lf 99516339658901) (lf 9298023808194401632412) (lf 2039929) (lf 123159932829786)) (node (lf 121508719763613) (lf 925793) (lf 3178821) (lf 121508719763613)) (node (lf 1384489) (lf 123709890977997) (lf 136349911810076) (lf 1384489)) (node (lf 4094107701) (lf 1941613) (lf 12482797626) (lf 4094107701)))) (node (node (node (lf 873787397950750854) (lf 66524816023593) (lf 16040714415) (lf 12885737536)) (node (lf 88520954929301) (lf 1679561) (lf 1958111) (lf 16242221170)) (node (lf 720663361889681550) (lf 5839151175) (lf 3309933) (lf 720663361889681550)) (node (lf 8633913991695749628042) (lf 9298167940976408625308) (lf 12214255651) (lf 8633913991695749628042))) (node (node (lf 11476885643) (lf 35738222026781) (lf 134156727894194) (lf 15705071722)) (node (lf 32437673615379) (lf 129207314784459) (lf 3473695) (lf 138554572243056)) (node (lf 1008911880453079196) (lf 1794139) (lf 3383707) (lf 1008911880453079196)) (node (lf 792729753094504590) (lf 123709823844512) (lf 16107462768) (lf 792729753094504590))) (node (node (lf 927837191354310794) (lf 139100906021037) (lf 9298262528114529304756) (lf 136353267253326)) (node (lf 120409073868947) (lf 183623744045126) (lf 3359035) (lf 120409073868947)) (node (lf 1876137) (lf 53332555817045) (lf 86871887822876) (lf 1876137)) (node (lf 1466419) (lf 136904835670185) (lf 13087719478) (lf 1466419))) (node (node (lf 1237015) (lf 175926223011896) (lf 136905574121688) (lf 128657491050586)) (node (lf 8117414157133615939732) (lf 133605361361107) (lf 3457359) (lf 8117414157133615939732)) (node (lf 11879653543) (lf 121510733455517) (lf 100066161770526) (lf 11879653543)) (node (lf 12148170901) (lf 132507057873101) (lf 119859250413626) (lf 12148170901)))) (node (node (node (lf 11208417415) (lf 1414163272303001626) (lf 132507057856689) (lf 136352327729216)) (node (lf 87971199107220) (lf 1876181) (lf 3326211) (lf 16913309820)) (node (lf 999886538786652302) (lf 53332287348821) (lf 3482023) (lf 999886538786652302)) (node (lf 11611234445) (lf 14967070927) (lf 12886237248) (lf 11611234445))) (node (node (lf 112710479093899) (lf 68723839311925) (lf 2007157) (lf 16644595832)) (node (lf 50031738740763) (lf 129207314768011) (lf 3195173) (lf 50031738740763)) (node (lf 417827) (lf 1558295504352788506) (lf 100065759117336) (lf 417827)) (node (lf 1071952929991475342) (lf 860261) (lf 16644333688) (lf 1071952929991475342))) (node (node (lf 10403111059) (lf 106115557073053) (lf 991319) (lf 827478)) (node (lf 8043618171440365453450) (lf 1071970524325265550) (lf 3522875) (lf 8043618171440365453450)) (node (lf 1368103) (lf 68725718605853) (lf 113260167282716) (lf 1368103)) (node (lf 133603213615283) (lf 131407546245323) (lf 123157516910646) (lf 133603213615283))) (node (node (lf 30238650327047) (lf 12953551024) (lf 136905574121688) (lf 138553095848026)) (node (lf 1302559) (lf 7852466261) (lf 3490139) (lf 1302559)) (node (lf 58827026571307) (lf 139103322218709) (lf 113260301500446) (lf 58827026571307)) (node (lf 1499191) (lf 139104396091597) (lf 12483084346) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139435fc5370961 0x1b0e29b84e48d83 0x402362c6c104f1 0x129c27646c7817e) (w 0x9ec25284ea89db 0x2a411546c98972 0x1b3629b84c88d97 0x414367c6bf0a09)) (q (w 0x135e29b84d68da3 0x1632369c2ef0d45 0x1b0c26446d585de 0xa2414683e68d87) (w 0x1b6601882e08daf 0x6fa25dc4a70975 0x5f411646db831a 0x132408181af0152))) (q (q (w 0x82a258c4a90962 0x19e236ec08b02d2 0x6c17146df85de 0x12a426481ae8dc3) (w 0x133428f84b68dc7 0x1b9e17786028dcb 0x21410446e98bf2 0x1bb603b82088dd7)) (q (w 0x1bbe22e845f0cc5 0x1bbc35384690cd5 0x1bbe05f81028d4f 0x1bc622f846d0bd1) (w 0x1bc433584610bb5 0x1bce0c081ae88c3 0x1bd60a281e7002d 0x1b2a37bc02302d5)))) (q (q (q (w 0x12dc13b81030462 0x133425484a309ca 0x68424846cb8992 0x135c27246f9833a) (w 0x1bf61fa84208df7 0x10e237fc3990765 0x1b040824701888a 0x141a381c2790d83)) (q (w 0x5a382c52f0a62 0x1422383c6290b52 0x1c2627585098a16 0x11fa27bc51f09ed) (w 0xf1c1e5869b0662 0x147e0e6828488ff 0x1c2e297853109cd 0x32c00b470d84f2))) (q (q (w 0x14dc27d470f818e 0x137229bc50509f7 0x14c426c4711894a 0x13fa38ac4b30e27) (w 0x1c3c2fb44ff8e22 0x5a387c5f10b3a 0x3242d6c62d0b5a 0x1c3e38780cd018a)) (q (w 0x1c462e18643002d 0x167e305859f002d 0x16be2d7862f002d 0x16762f8859d002d) (w 0x131414784a109e9 0xe0c1bf82a08c17 0x1c66159834e8e2f 0x133238dc3710dfd))))) (q (q (q (q (w 0x1c760d884cd8946 0x13240d8471f89d2 0x16c400b44a98952 0xd2a2d8c2a10993) (w 0x87a390c2890516 0xf2c247472383ae 0x149c27c47258792 0x19b422f86bc89f3)) (q (w 0x1c9e23685d28a4f 0x16662eb8599002d 0x19aa268c4a709a1 0x1ca630785db0426) (w 0xa82395c46d0bd5 0xc842f4472d86f2 0x14ba397c5df0bb6 0x129425c47318a62))) (q (q (w 0x12e60bc815c894b 0x52c26a852b097d 0x1cce22f868a897f 0x16a40ae47358cba) (w 0xf2c24845a98cc2 0x170c0ae47378792 0xe7424c45c38d3e 0x17d422f86068e73)) (q (w 0x160422f85908c0f 0x52c25084c48e77 0x1316222847a8943 0x92c13f819b0451) (w 0xf2c22484b88e7b 0x12e60a0847b08fa 0x1cfe11580370451 0x16ba3a0c70904f1)))) (q (q (q (w 0x167a2e5c5cb0316 0x6340dc4743808e 0x1d0e3a1860c8e8b 0x18723a3c18d07d5) (w 0x9fa30ec60f08ca 0x111421b47498392 0x1c7e38f82788e97 0x13f23a6c39b0931)) (q (w 0x1c5c1d8474f8a62 0x1ada3a8c47d07a6 0x12da2e7c5cf0392 0x5ec0ae44f789ee) (w 0x68c23d847d03fa 0x9840e582828ea7 0x5040a282068eab 0x11bc198847f0ea6))) (q (q (w 0x11fe0988281050a 0x7ec18780f100e9 0xa1e14382a681e3 0x1d4e34d845f0cc1) (w 0x12420b82a705c5 0x8e411b85708eaf 0x17fc11b85688eb3 0x15b411b86048eb7)) (q (w 0x1b2636481048c0b 0x5a25fc4bf0431 0x5a2cac5950b8a 0x1d22d2c6250b4a) (w 0x2c433745c583ee 0xf2c21a475d8aca 0x62c0dd475f878a 0x1b9408247618092)))))) (q (q (q (q (q (w 0x5040b547638362 0x1d9e0bc84268ecb 0x1da60b181c50379 0x1dae23484630cd1) (w 0x1db612481db0451 0x1dbe1e383cb08f1 0x1dc604281e10411 0x14723b9c2ad084d)) (q (w 0xd7c33747758946 0xfaa3bbc5650d1a 0x8823bcc19d034e 0x9da3bdc23b0302) (w 0xbbc333477d8e16 0x10261e484088eff 0x12f424dc5290935 0x9e225ec14b0006))) (q (q (w 0x91413c478189ca 0x6bc36182788f07 0x146e398851a8f0b 0x132a3c3c19b0329) (w 0x9e226cc4d90a62 0x3bc09d47898472 0x1bee37d82208277 0x7343c5c27104fd)) (q (w 0x137a3c6c15302aa 0xf141de44a7894e 0x135c29643bd828e 0x476026811c89bf) (w 0x1a1a3c7c2b905c9 0x84c13d479185d6 0x1e5617786528f27 0x13a23cbc3f507d1)))) (q (q (q (w 0xc341c744a38946 0x128e251851c8f33 0x154228ec3f5091d 0xdd4396479b85de) (w 0x1cb63ca864886eb 0x1e760ce81a30375 0x144a3cfc1770375 0xc1417e45138a62)) (q (w 0x1e8e18684948f43 0x1e96144828b06a5 0x186a3d3c3f1090d 0xdbc15047a985d6) (w 0x157611d855c8f57 0x1eb600d802305b9 0x1d0e306804d0e85 0xa823d7c40f0931))) (q (q (w 0xdb43d547b1865e 0x7540a981d28f57 0x75626681ae83a7 0x14f62a1853d002d) (w 0xa3c001849b09dd 0x13be20a83ba8937 0x150e24681fd08b1 0x8ba0a6c14d002d)) (q (w 0x5ac10347b383c6 0x92c116416b82aa 0x182e305814a8f6b 0x15823dbc30b091d) (w 0x9ca3dcc65b016a 0xeea3ddc48d03fa 0x1d041d443bb878a 0xe4414d83928e83))))) (q (q (q (q (w 0xe4e0f1820c8723 0x124a3dec30d0869 0x1b3c1d447bf86e2 0xd323e1c1010f83) (w 0x4023e2c3530596 0x78c21e47c780f2 0x1f2e29884b28f93 0xb0a3e6c1a7091d)) (q (w 0x1f3e1a6834b0072 0x1f460fc843108a9 0xea23e9c0d50455 0x4ac14047d5862a) (w 0x1f2e3e584fc8faf 0x8a23d8c32b0f61 0x4023ecc1f903fa 0x1e7c0df47db815e))) (q (q (w 0x1b623eec4170f3f 0x14dc1d446d98072 0x78c21b45378676 0x1f86061811a8fbf) (w 0x1eca3f1c2a705bd 0x13d414747e5831e 0x171e17485c689eb 0x1d923f3c4690b91)) (q (w 0x98c14047e982ee 0xb7e24b82de8fd7 0x14bc29885070751 0x1fb60b3820a8a5f) (w 0x1f5a3f7c24d0fad 0x104c24c47f184c6 0x1fd6023811e8fe7 0x402385c70b090d)))) (q (q (q (w 0x7416d47f78d9e 0x8ec10f401d85c2 0x1fee0e6827e8ff3 0x7616d801d054d) (w 0x1d92153c4970fc5 0xb6e1038209003e 0x8223f1c0830201 0x77421b47fd80c6)) (q (w 0x111424747ff8892 0x104c15a801c9003 0x5e41ec401d8542 0x201604582089007) (w 0x10e2403c43f0909 0xa3a404c44903ba 0x7e422c44f389e6 0x1262405c435087a))) (q (q (w 0x1f9c2e6480d881a 0x1f9e3d8847a8b9b 0x123a2e3c3a30b8d 0x75c10e480f86fe) (w 0x204e054833a9023 0x40a40ac717091d 0x13f627e85310966 0x205e104801f040d)) (q (w 0x17121dec28d0779 0x51c1dd405d80ba 0x7ae0a281ea8777 0x115217dc28b05f5) (w 0xf2c22b44558796 0x6460a1819088af 0x64a0cac1430329 0xa2416041938286))))))) (q (q (q (q (q (q (w 0xbf614582fc8583 0x114a0b6c14102d9 0x5140f444538796 0x11661e5845883d3) (w 0xb120cbc143032d 0xf2420342c58512 0xb0e14482c2880f 0x102a1ecc3c707b1)) (q (w 0xa2c3d0440b8792 0x1e1e0a187868b8b 0x1f42277c14709dd 0xc342a147a18796) (w 0x1bde0a086f68a87 0x110a1e8c3bf07a1 0x4fc0ec44438786 0x7661e083f2827f))) (q (q (w 0x1d820b0c13d02c1 0x22c3f643f3882e 0x5ae0a8816a8ec3 0x1d423abc0110ead) (w 0x127c00147518ede 0xe24e8002893f 0x52a24ec4c10295 0x13c4147414b8986)) (q (w 0x12b629884ac851f 0x131a257c50b095d 0x14ac00144c18a52 0xa3e295828e8007) (w 0x13ca24ec5190939 0x138c26944c38a06 0x127e271849e898f 0x5a0a0c141002d)))) (q (q (q (w 0x51c00b415182a2 0x50e0a18016828f 0x5a0a2c145002d 0x15cc00b414f829e) (w 0x138e2d9801689a7 0x5a278c5bb002d 0x16fc00b44f38b6e 0x5e2da80168a07)) (q (w 0x572004c00902b9 0x4c0ae400f801e 0x5762d0815c8027 0xeea264c6310991) (w 0xf1427743bb851a 0x142e18287a089df 0x51a28cc3cb0a85 0x18c40ae4147851a))) (q (q (w 0x134e2be84d282bb 0x13c2271c63509c5 0x18e427944f18c76 0x140e31f850289e7) (w 0x1d5a00bc637002d 0x1c4c10f4529800a 0x14c605a87f88a57 0x120a2a1c7750839)) (q (w 0x240a2457389be 0xdc0c9457d801e 0x8ac0ce81928b43 0x3403385b3845e) (w 0x16de13882808b6b 0x12ca2ddc0790209 0x2c43f1452b8a56 0x18c618187bc8b7f))))) (q (q (q (q (w 0x18e621b83050879 0xb5e16b84f70205 0x108421381a50811 0x124c0d3840689ef) (w 0x127a3abc80f0c77 0x1f6082808100fa 0x1e86047808d028d 0xbea3dec06305f5)) (q (w 0xcc0c947d180d2 0x146e28d84828fc7 0x8223f6c2f10871 0x1b223fcc1e5011a) (w 0x5dc10348198106 0x207629684849037 0xcea40fc7cb0675 0x10b62428531085a))) (q (q (w 0x102a1fcc3f90849 0x6c0a048218342 0x76426185169047 0x145e057810283b3) (w 0xa1414081a303a1 0x72c1258282904b 0x113c31d848e8507 0xd7c05a842c8c77)) (q (w 0x2c41af833a885b 0x1ff603487fc904f 0xa82414c1fd0929 0x1eda415c3890716) (w 0x14241d447b78612 0x20be2268436905b 0x182a418c2cd0585 0xadc1f348338486)))) (q (q (q (w 0x103437e42b787ee 0x14be297848487ef 0x1bf613b87090751 0xea2384c0770209) (w 0x20c08248358da2 0x20e611b8740906f 0xfda41dc3690751 0x324116483d855a)) (q (w 0xd3c03382fc907f 0x16d603485b49083 0xfb41f381890815 0x92c0c4822c9087) (w 0x19c161834e908b 0xbf63e782fd001a 0x1d23e7c1e3040d 0x16e05280a700b6))) (q (q (w 0xa8240fc81f0201 0x20821bbc37b06ee 0x20861f383ed05a2 0x123a1fbc3d307ed) (w 0xc7423d484787fe 0x212e1e982a09093 0x2136199832d0541 0xd2a427c3d308f9)) (q (w 0x114423c48419082 0x1144129849290a3 0x9440ed822a90a7 0x215e0fe845690ab) (w 0x21661fe82670929 0x11ea42dc2390e81 0x1df4242485d8892 0x78c0c482288efb)))))) (q (q (q (q (q (w 0x218617c843c90bf 0x8aa431c3751001 0x77c21c486583c6 0x100424848678892) (w 0xa841ff880090d3 0x10da1bac2f706ea 0x9fa3e8c4350fa2 0x78c16d486b8496)) (q (w 0x10b611d842c90db 0x11e2437c17b07b1 0x6840c84871887e 0x21d61ea876490e7) (w 0xa8243bc44f0541 0x2b403e463b8c76 0xddc1a748798206 0x21ee09a828486ef))) (q (q (w 0x40a220c4410909 0x148c221487d8152 0x7cc17f85238986 0x21fe15e82e083e7) (w 0x1202440c4470869 0x13da0f9c48703e6 0x220e20782a107a6 0xa82442c7c10ddd)) (q (w 0x20f61fa883d0f6e 0x1262443c23704f1 0xa6c2034889873e 0x223637a822a9117) (w 0x81a27fc4ff0441 0x114423d488f83ae 0xfee1fd848e9123 0x115a449c1a50921)))) (q (q (q (w 0x225e23c88958616 0x74244cc3690a5d 0x10a44dc15502b2 0x18c0a0489d859e) (w 0xba42ec489f803e 0x216e1ad885a9143 0x6ba451c35d1071 0x63411748a582fa)) (q (w 0x1c2e3858788914f 0x40a454c18f045d 0x2ec24f48ab8d8a 0x7c424240b7816e) (w 0xa8205dc23f04ee 0x16620f8c3850702 0xe062f18013001e 0xe0224fc0cd0459))) (q (q (w 0xc0421a43818012 0x70c0dd48ad8616 0x22c602482e4915f 0xbea170c39f05c1) (w 0x5b40df48b38602 0x7d424947dd8fba 0x6f43c381be916b 0x22de18087bc8f0f)) (q (w 0xfb41f482cd0581 0xe062f183809173 0x21822f1c25b0501 0x16662eb85990dea) (w 0x175e0ef8449086d 0x22ee11680650451 0x40a45ec1a30849 0xbbc2c248bf8162))))) (q (q (q (q (w 0x137c3d348c18b1a 0x6c226fc23b0ef6 0x230e268877b82be 0x109236cc4170db1) (w 0x1840a248c58386 0x10d40fc81e8918f 0xbac32448c9887a 0x5040df48cb8d0e)) (q (w 0x1fcc34248cd8286 0xfb443983e6919f 0x136e38e84da90e7 0x87c26e84af01cd) (w 0x1376168838e895f 0x107238ec41310fd 0x11ec1e7843f0a36 0x1dbc34d451b88fa))) (q (q (w 0x1b0e36181ac91a3 0xeea469c1cb10d5 0x103443948d5881a 0x215e246885691af) (w 0x13ca46cc033032d 0x223a46dc5af05de 0x129c0d6821d02be 0x23c463488f89a2)) (q (w 0xb8a46ec20b040e 0xaae20784f70556 0x1e2a171c15f0359 0x1d940aa815302ee) (w 0x1e2e1048207011e 0x1f4246fc4050929 0xa1a407c445101e 0x1ac07242a98552)))) (q (q (q (w 0x11143ef406b8166 0x3961e984208167 0x23861f482cd07d9 0x157a471c4690bc9) (w 0x23962f9857f015e 0x239e2ee846d0cb5 0x184a474c4690d45 0x15fa30dc61b05de)) (q (w 0x1912475c58d05ce 0x23be33388ed85ce 0xb9c474c8e90ccd 0x3c00484f091e3) (w 0x70400444f18d2e 0x242ce48f3838a 0x8ba47ac5fd001e 0xc441148f781aa))) (q (q (w 0x17ca411c1bb0372 0x4c47a48f985d2 0x4761d1811c91eb 0x208a47dc15d0285) (w 0x134a411c22d1176 0x4c2c38009001e 0x4c2cf45878b0e 0x23f630a8009001e)) (q (w 0x8360b4808b0419 0x1832462c4111189 0x240630988ff85d2 0x240e117819d0455) (w 0x1152482c30305f5 0x61c3c347a38f46 0xba432c4187837e 0x24261748654920f)))))))) (q (q (q (q (q (q (q (w 0x8b2485c4011189 0x2282486c1830f3a 0xb4c021490f8746 0x114e3d184528087) (w 0x15c23cac2e90f29 0x10da3d1c35b06ba 0x109c3ca491189de 0xd4c3e282c29227)) (q (w 0x1cb43ca87908587 0x1e4617486568e5b 0x1e8c2b183690cfd 0x1f1622284908f47) (w 0xa0248ac2ef0a95 0xb4420349178492 0x101e174854485a3 0x94c11449198a96))) (q (q (w 0x246e1d1879484a7 0xfb236dc4150db5 0x10fc3f6491d831a 0x247e17486448fdb) (w 0x1dda490c3a30e59 0xba432847778f46 0x248e1f8858a8f47 0xb4624882d10925)) (q (w 0x125c00c801f0379 0x24961058207118e 0x11e423d82ad1005 0xa64401847c924f) (w 0x24a649384570616 0x7f43ec80370455 0x6940dc492b83f2 0xef2496c4970342)))) (q (q (q (w 0x96424f492f885e 0x24c6127827e893f 0x14761fa88290a39 0x15fa414c03901b5) (w 0xf54213493385d2 0x24de1ea8478926b 0x11f249cc1c7084d 0x11a42c0493b87aa)) (q (w 0x15da49fc589127b 0x11942c7494188da 0x2516158833c9287 0x1b8a4a3c4690b11) (w 0xd6c2c146e38302 0xbac2c649498752 0x253601c80e09297 0x9ba16ec2df05b9))) (q (q (w 0xf62136c26d02b2 0x69c212426f881e 0x1a0419088d085bf 0xc84192854a929f) (w 0x154c191868a864b 0xca42a34325864a 0x71414249518cba 0x10c403481ea92a7)) (q (w 0x2544335495583f2 0xac43584325864a 0x1514191864492a3 0x2566173855092af) (w 0x256e0e0826104fd 0x7aa4aec0330371 0x257e105820700c2 0x6f24b0c4150931))))) (q (q (q (q (w 0xac021495d92ba 0xae07b80fd092a 0x10e0e681cb0b0d 0x258e0bd81790379) (w 0xc92155c2970555 0x5824b2c31d08fa 0x1444260828f0002 0xefc0b983d10a1e)) (q (w 0x7340e583808003 0x5ce1b986fe82c3 0xcd21dfc0770149 0x13ba1e8c2970536) (w 0xa2c44f44c1851a 0x143e186885689df 0x200a288c02f1139 0x103415b4803878e))) (q (q (w 0x1d1e20a8746856f 0x1f8242bc12b0bc5 0x4c2be47e18742 0x22761cf87f28afb) (w 0x148a3afc75f1015 0xa2c1ba43c38786 0x148e20b87dc86eb 0x82a3eec76f124d)) (q (w 0xe6c00e480b82f2 0x227e2088498803b 0x16217ec72105f9 0xb0202bc057000a) (w 0x1661f383e90076 0x23d2160c15d0af9 0x116421b457d8bfa 0x1c06d44598c72)))) (q (q (q (w 0x11a42ff40db800a 0xb82390c5f50bfb 0xba42af42b98572 0xa741e4805891eb) (w 0x7ac0038764924f 0xf1c1e4842292cf 0x25a60d388c48847 0x82a4b5c4110849)) (q (w 0x1f74105496d8032 0x25c6175864e92df 0x6424b9c3a10931 0x25d61f483e70076) (w 0x178a4bbc1230fd5 0x5a40a045e38246 0x7f423c497991ba 0x25f60ee820692f7))) (q (q (w 0x23861f488e10815 0x23cc007801309c5 0x140a479c1c50382 0x1a6c004800f0026) (w 0x260615d82e092ff 0x3724c1c4010849 0x25a43a4498580be 0x261e1cc834e92d3)) (q (w 0x8aa4c4c05f0455 0x5643b685a18b42 0x1034212476d8492 0x78c1dd84589317) (w 0x263e0d08228931b 0x240078013028d 0x76c1604991878a 0x265600981409327)))))) (q (q (q (q (q (w 0x13824cbc1c110d5 0x71413f449d893a 0x1d3620b874c89c3 0x26660c684151045) (w 0xa3414482931085 0x266e4c9876c9087 0x26763b886dd09a5 0x8bc11682551325)) (q (w 0x9440ed8226933f 0x26860f18228844f 0x8224d1c0210415 0x26960f187cf003e) (w 0x59c4d3c9930411 0x114c24849a9803e 0x26ac44584549357 0x4d4140445585a2))) (q (q (w 0x25b600d896c9117 0x242152c2a505b9 0x76c22b49ab8662 0x32411349ad83c6) (w 0x26be02f8208844f 0x26c647081a507d1 0x25b410389631325 0x26c04849b382d2)) (q (w 0x5ec0bb847d0416 0x8ac13f82811326 0x26de0068090936b 0x1fb619d87ed0909) (w 0x1c161d487050881 0xf5444bc89708f9 0x26ee09882849373 0x153400780130a79)))) (q (q (q (w 0x124a29ec54d0012 0x2400b454d8f9a 0x1a4e3498013001e 0x22ea3e6c1630415) (w 0x240a148bb8306 0x242d249bd8026 0x19363268013001e 0x26fe248841f08f1)) (q (w 0x1bca4e0c4d10de5 0x22c09a49c3899a 0x158a4e2c8dd0416 0x40c37789c7815e) (w 0x26fe4df827e9393 0x504233820702c1 0x2427881cb02ba 0x11441608013001e))) (q (q (w 0x1fec4df83cb088a 0x21c20b0c27f0396 0x119c2784871879e 0x4c4c882c10e96) (w 0x974130846f11a2 0x81c1c0446782c2 0x4c004814108ce 0x11bc468800f0582)) (q (w 0x58412e826102ba 0xf1c1e484208703 0x26fe057856a88cf 0xf5423c848b0851) (w 0x5861c081cd02c2 0x271a1c0c44508f1 0x242d74429817e 0x155a4e3c00f0026))))) (q (q (q (q (w 0x156a4e5c0b5017e 0x1e42fa49cd8162 0x1bba4e7c5410af2 0x271a4e8c1af0dca) (w 0x2427149c78d02 0x274e348800f0026 0x13c24eac25d0501 0xabc1ed49d78026)) (q (w 0x27660c089d087b7 0x462356c6ad0b1e 0xb4c20549db8032 0x24ac4c4814085a7) (w 0x81c104801f03fa 0x75425b440b83f2 0x110c263852483ab 0x212209fc1ed027e))) (q (q (w 0x110e24283a9087e 0xa3414582950ebd 0x14964ae88dc898f 0x1d7e26083e50325) (w 0xae219ec4ff0679 0x21c08b42b98826 0xbbc32e40878096 0x13fe2728788822f)) (q (w 0xd861b2836109e9 0x82a1b2c2c90901 0x1bbc32d48498116 0x277608b866691bb) (w 0x198a4efc1630b51 0x5f43c249e188d6 0x27961b4856093c7 0x20b2171c17d05c5)))) (q (q (q (w 0x12143be853308ea 0x11cc23886fc8a67 0x27842ed44718a66 0x14ce198847a88e7) (w 0x16a237ec0af0ac1 0x199a3bec1c70386 0x1afc377482d85ce 0xbea4f4c78113cf)) (q (w 0x19724f5c43d0c72 0x1fb24f6c64505d2 0x19123f6c7310e9e 0xe8c48f49ef85d6) (w 0x27724f9c49913e3 0xda425749f58822 0x402257c23b015e 0x7d43a449f78a56))) (q (q (w 0x7ee0fd809e93f3 0x22ae05782371155 0x124a4fdc0af043d 0x49c14249fd888a) (w 0x280613085a893ff 0x87a371c6e309c9 0x8040824a03817e 0x136e26d821e8403)) (q (w 0xdbc502c7b10769 0xe1450246ff8dfe 0x11ac2ed43858766 0x280612e8a008767) (w 0xa6414d86310c75 0x1a603481e88c77 0x262a0f4c44b0925 0xe1c2b0498b87ea))))))) (q (q (q (q (q (q (w 0x2816118823713fa 0x8dc2b081250709 0x281e1ce86290cc2 0x28261ad80bf0fd9) (w 0x82a505c45b0cd1 0x41403b877b8ef6 0x13fc35f86cd141b 0x19a422d866a941f)) (q (w 0x2fc3918a089423 0x285620b84989427 0x139427384d71425 0x28541cf865b0f12) (w 0x19742fa866d0472 0x21c42414a1593da 0x285650a858090e3 0x285e0cd81a507d5))) (q (q (w 0x8e4371c6e304f1 0x109c201884a9433 0x1b343bd4403884a 0x9e438184e500ee) (w 0x160450a85c91097 0x17d4239866d0472 0x286e50c8664942b 0x197450a89f11019)) (q (w 0x16a418e885c93e3 0x17d40e181c710b6 0x81445b843a943b 0x287c0ee8208943f) (w 0x6142d484b90892 0x287429289350376 0xeec3fc8979008a 0x25cc32d862913e2)))) (q (q (q (w 0x19b432e8473142a 0x60410e45258d4e 0x5240f681d913e3 0x121416482ff0786) (w 0x139c26b8731090e 0x8e413c885b09ca 0x14942e4814986b6 0x197c31389730cb6)) (q (w 0x11bc2fa866d0cba 0x106c50a842b0d4e 0x103450d85c883b3 0x19b40ec81ed8822) (w 0xe8c24c41d98bea 0x19744f98a148593 0x23b21e1c9f505ff 0x172450c86650826))) (q (q (w 0x19b432e82ff0786 0x7660ec86670bea 0xbfe33484630cc5 0x1dc38141d983b2) (w 0x7660ec860e8787 0x8241a083030f79 0xc0e0ee844d0872 0x71c2d4851d1416)) (q (w 0x20341fa896b118a 0x20ba215c66b08e6 0x2492292c1dd0776 0x16a40b187bd92ba) (w 0x1264292877d1216 0x277c4af45258c52 0x10ac2928a0a918b 0x764333866b08e6))))) (q (q (q (q (w 0xc7441c85608857 0xf4c23d83551056 0x1df442884510a3a 0x262c2fa86290cc2) (w 0xeec3ff876a8a3b 0x11cc333877d0cc6 0x1dcc1ba82fa8a4b 0x131421a88ad03ca)) (q (w 0x1dac3308445086e 0x149423986630776 0x197421586670a3a 0x1c1a1bac1d90c1e) (w 0x45c1ba442b810a 0xab443741178b92 0x20aa1bac4c50702 0x13141c089fd055a))) (q (q (w 0x14960ee882e8a3b 0xd543a0831d0989 0xfd43e288010462 0x6440cd89828ee7) (w 0xef43cb83e70076 0x1dce0d583f50ee6 0x1dac26b88110e95 0x14723bec27909ca)) (q (w 0x15843b586290cc2 0x6043be8231046e 0x19943bec3bb0bea 0x277432e86630ee6) (w 0x45c30781d90d4e 0x103420988ee822f 0x1e5e1e783808ee7 0x198a3ffc9f5022d)))) (q (q (q (w 0x1ffc2e486650efa 0x183c32e87730d4e 0x160208bc11703b2 0x81a0ecc39911ba) (w 0xe740ec477383ea 0x139435f85f50932 0x17d433681170f12 0x1afc27f41d98c1e)) (q (w 0x39e1af80e689ff 0x21023bec9e70cb5 0x125422783ef07b6 0x1d421edc3710f7e) (w 0x18a433083ff0f62 0x1ffe1dd880e87ff 0x203e50389d10b01 0x183c3c0877d0be9))) (q (q (w 0x45c1cc839d0b02 0xfdc3ff477d8932 0x18a43308445102a 0x198431d87d08f03) (w 0x257a31dc4450c52 0x231423947ff82c6 0x1df450282fe9023 0x45c0ec860f0bea)) (q (w 0x7b430741d98d4e 0x105c4f741ed8cda 0x205620989ee8efb 0x1df42e486f30cca) (w 0x199c3c484e50d9a 0x183c2fa866d03da 0x18ec17f41ed83b2 0x130620884c1082a)))))) (q (q (q (q (q (w 0xee41ee89c10a29 0x1e0415881810cd2 0xffc32286630cca 0x125c08b840f081a) (w 0x17d432d81ed03b2 0x60440787848c77 0x18ec33388150cca 0x17d435384c10b92)) (q (w 0x7b40ec81170c1e 0x14541ee44c18cb6 0xee442082af111e 0x6041188669089e) (w 0x199424a8801091e 0x10341ff85c90cc6 0x125c23985f50822 0x1e5c20e43b986e2))) (q (q (w 0x13a4400877507de 0x20421eec2790ed6 0x113c22882fd080a 0x8c450287bf092a) (w 0x105c20a866307ba 0xdc424b860f0bea 0x130435383b90cce 0xbf608b81d903da)) (q (w 0x125422783df1081 0x125c1188a050f7e 0x17d433183dd06e2 0xee433383710c1e) (w 0x7640f684c10d4e 0x144c1ed43b9822e 0x1e142658231140a 0xee433281810de6)))) (q (q (q (w 0x183c2fa82fd0b92 0x7b40ec8497022e 0x88208bc6a70982 0x7660c086f309b2) (w 0x22120f6c06f04d5 0x72416d42fd86b6 0xf6e19087908773 0xf7622f84650d71)) (q (w 0xffe10483df83c6 0x101609b810b0de2 0xba433e839f0cad 0x1afc28283a906b6) (w 0x1af42f48591106e 0x20dc1ad87c0891f 0x142441b89488983 0x13a627284eb0d7e))) (q (q (w 0x1e4c2bd84c10c21 0xe7c45044c189d2 0x1afc41b893289d3 0x1e4c47f451389ca) (w 0x1306260839f0a26 0x17ac2c982131031 0x84441945138c42 0x1b2438182ed041e)) (q (w 0x187c35e85910106 0x1cbc31e86990b7a 0x177228ac321063e 0x20425e45c989d2) (w 0x41410b80bd0172 0x13b425d827b0206 0x1d042868243047e 0x15dc2e4835b0752))))) (q (q (q (q (w 0x17842cb85d50ba6 0x145424785130982 0x264a05cc4050242 0x5a4264899f0306) (w 0x1dc104820b0f9a 0x1dc408181050152 0x5a449689b2891f 0x19cc2d68425084e)) (q (w 0xea4177835b0cf2 0xfcc24786bf0a0a 0xb8c10543f38ee2 0x8c40548077045a) (w 0x12ec13c8103020a 0x1734171c4ed09a2 0xd6c1d4850d07e6 0xfce2c883a50cfa))) (q (q (w 0xfcc25ec39f0f21 0x1ef21f9c45f0c3e 0x149a260c00b02d2 0x6d44cf43f387e6) (w 0x264c10682070e1e 0x19e433981c3038e 0x86c1d482ef06b6 0x144e0c5883e8993)) (q (w 0x71c0c582270c99 0xe7c32985a50386 0x1dc417784c905d2 0x123c4ce41c38dba) (w 0x1c243e642278a26 0x68c13c88fd0af6 0x12ec113823104a2 0x70e0e1850d09da)))) (q (q (q (w 0x267c11883c30f99 0x89e0c580c90a26 0x1c44310869f0b26 0x70e3b886dd0386) (w 0xd6c247c45f0cf9 0x73c0cd899e8993 0x145622f8656839f 0xea417484c9073e)) (q (w 0x1cec2e682e30a1a 0x70e29383f30386 0x70e0e1845f0c3d 0x58c0c580c9133d) (w 0x18fc26087bd0a06 0xfbc23281f287e7 0xbbc35a82ed084a 0x1a6431e867d06b6))) (q (q (w 0xb8c25e85350642 0x16444a783f30b9a 0x89c28141f38642 0x204a113c7710dba) (w 0x1d8435c81cf05ea 0x2ec10c43f3934a 0x1afc0b784e504f6 0x9c064807d039e)) (q (w 0x13d426a83f30a06 0x19f426482ed051e 0x18f43b881ff0126 0x14d428085bd0d32) (w 0x187c11385cd05c6 0x16440f984bd004f 0xc7c4a7861f0d7a 0x2e43b881c30642))))))))) (q (q (q (q (q (q (q (q (w 0x193203ec4050242 0x67c07d40b985d2 0xea205dc255133e 0x674139416f87b6) (w 0x6ca0cfc22b045e 0x5f40d9c1050dca 0x824117815f00ee 0x68411641cf840e)) (q (w 0x1dc0af87628433 0x1dc410482070b96 0x94412a89c70ec2 0x1cca113c22f0456) (w 0x1fb4344407d80fa 0x1ddc3378441051f 0x16bc25980d90e62 0x82403b808b0202))) (q (q (w 0xf6e3b880a90d1a 0x141425987310885 0xe7c3ca43f38d7e 0xc7c17684f4880b) (w 0x110e1b083a88883 0xc7c1b0836509e9 0xd9618e80a286c3 0x14dc1d483190fed)) (q (w 0xc4c18a881e897b 0x11b42744315897a 0x135623688e28993 0x1c0a123c49d048d) (w 0xe7c483449d8462 0x11a423286a489d3 0x1402281c1e30a03 0x22c27781470f92)))) (q (q (q (w 0x3242818209040e 0x2ec4c945378ee2 0x26c04e820b02f2 0x2763b7847b08f2) (w 0x16463b080bb0011 0xb6116802d01f5 0x264c0bc83c30415 0x514016823104aa)) (q (w 0xa54038847d0b22 0x76c04e89ad112a 0xb63b8876f03c6 0x11f40bc800f11f5) (w 0x94412a809b0116 0x8bc1158209040e 0x1dc43b78537005a 0x1402016c4d500fa))) (q (q (w 0x1dc406484d3134a 0x4840f18942813b 0x161c0bc847c852b 0x81c12882550136) (w 0x27414a822b0412 0x1f426a8121005a 0x27603388b2805b 0xd8214ac107026d)) (q (w 0x120412183c10942 0x10fc259873107e6 0x14141d4831d08f6 0x75408242438d7e) (w 0xb407f813686c3 0x10fc18e88988783 0x15da1e1c47908fa 0xf061e0846d121e))))) (q (q (q (q (w 0x67c104809b10b9 0x26c23d448183c6 0x67c115820903fa 0xa5424085008a6f) (w 0xb603e802d0782 0x1c9a14ac3a311fd 0x78c30e43c1805a 0x24ac05d88fc8aef)) (q (w 0x11ec2cf81790192 0x26c04b808b08fa 0x1dc430a8209040e 0xf0403e81370aee) (w 0xb60168295005a 0xb404bc46d0bbd 0xf0623286888177 0x22c2d7457783c6))) (q (q (w 0x1dc411382090192 0xb409085850aee 0x12041e042278176 0x1f41138137020e) (w 0x209a016c02d0176 0x1f625983130e9e 0x156405888bf097a 0x1ddc395846d11ce)) (q (w 0x1b5205dc12b0992 0x2ec4a042278086 0x1b3c45f40bb824e 0x15642ee83138752) (w 0xda448343c18e5e 0x24d2240c16f11ea 0xba432744bd839a 0x17261b488f48b23)))) (q (q (q (w 0x175646983d51325 0x119435945e988fa 0xbbc18e85e90c2b 0x18760f1876f0752) (w 0x175430ac2ef0c29 0x18ee0f1876f08fa 0x18fe435819b0f69 0x82c23c81791326)) (q (w 0x21f431d809b112a 0x76c30e850d0976 0x3a30ec76f03c6 0x9240ae463b9256) (w 0x18ec06e81410456 0x22c23e847b02f2 0x824103873d0136 0x1dbc3b881270256))) (q (q (w 0x4ac3bb861d0ca7 0xc742f4461d8176 0x202a2f4c3a90f2a 0x10fc23d84790136) (w 0x1d844da8231090a 0x1dc4093863f1326 0x12ec398887d0ede 0x1dbc2f4850d0a0e)) (q (w 0xe7c09585c9073e 0x14022e4c39f120e 0x81c39e809b0972 0x2ec30e85c90412) (w 0x1f408045c9805a 0xc842b7867d0162 0x5043f2898c80fb 0x20d2263c207098e)))))) (q (q (q (q (q (w 0x1f6104807700fa 0x12022f4c3df0eee 0x187610480770da2 0xc84352c0b10f85) (w 0x17a42b886bd0cfe 0x1dc30e839f0eee 0x4ac2e483df0412 0x89a2e4c02d0176)) (q (w 0x172449f422783b6 0x1ad22e4c02d024e 0x17a61d482ef0642 0x18ea35cc5c9012d) (w 0x18ee23e847b02f2 0x8bc2e5c1cf0b95 0x16bc39f823107b6 0x1a2c3b882090116))) (q (q (w 0x26c04585af0c76 0x15dc10482070e7a 0x1a042c286b90ee2 0xb409581270b92) (w 0xf6e176849a805b 0x5bc190839f0cf9 0xe841c845c98752 0x3ac115463b8242)) (q (w 0x1a2e09b80eb81de 0x1352186c30d1359 0xc840e146b98a06 0x14341cf816e8d9b) (w 0x253c0f982e3004e 0x1af2013c321063e 0x1ae4345416f8d9a 0x82a0f9c02d0c76)))) (q (q (q (w 0x26c19985d51006 0xf7c23d84790ede 0x7cc05d802d061a 0x12e4287847a861b) (w 0x8ac04d893f0c3a 0x18fc1868209040e 0x2ec1c8839f068a 0xb431d81f30256)) (q (w 0x11b42bb85de8177 0x1dc43b085ca861b 0x92412589c7012e 0xd14186822f0456) (w 0x16140f9812b0722 0xb6016863b0176 0xcd205dc3d50f29 0x11ec23c8309055a))) (q (q (w 0x57400789bc83e7 0xe4622287d0868b 0x13764fe84dd0f89 0x143e2df835d0f81) (w 0x16fe009800f01b9 0x11f40d0817902b9 0x26c42984950286 0x205c07582290e7e)) (q (w 0x96435c8209040e 0x13543b88497005a 0x3a2e5c3a3026e 0xbfa2eac73f04ae) (w 0xbfe2e5847303c6 0x95408080a90a6d 0x5e411885a907e6 0x11ec23e873f0816))))) (q (q (q (q (w 0x205c03b809b0e0e 0x176c3b88209040e 0x18a4336835b13c2 0xe8c2c0839f0cb6) (w 0x14de17f85cb0cba 0x224423e81790ba9 0x81c40b809b0e0e 0x14dc23987710412)) (q (w 0xbfe2e5866105fe 0x9040a545378de2 0x9ec13c8217042a 0x1ad41fa86ae842b) (w 0x17563b080088b97 0x14de17f83df0a6d 0xf722efc257131d 0x6840c983e113d6))) (q (q (w 0x8a439f8495018a 0x68607582590456 0x4da30ec35d0d49 0xe8c1cf85370342) (w 0x68624b802d05fe 0xf6a29bc4a5117d 0x40c1d480bd064e 0x1fc03d86bf0a12)) (q (w 0x1e4c36484e509d6 0x189c2ed872907b7 0x19ac30785a70cbe 0x282a31dc66d06b6) (w 0x2294114468b83c6 0x11c423a82310d96 0xb8c28683a90d16 0x18ec238c66d06b6)))) (q (q (q (w 0x126a23ac66b0c1e 0x1ec35f8103017a 0x13941ac835700fe 0x189c3c983db0d92) (w 0x183c32e85a70cbe 0x19ac2ed87290b02 0xbfc0d0839f0cb6 0x102c2ea407b8746)) (q (w 0x124c06287070bbe 0x3ac115873f092a 0x96422d866903c6 0x19ac3148661026e) (w 0xe7c32d858108ea 0x173417f81a10cba 0x213203dc07b0746 0x8a203fc435051a))) (q (q (w 0x1a5c4eb40bd8b42 0x68612b821881d7 0x21a40cd844f0805 0x86624b8257045a) (w 0xd4401d83e30325 0x8ac24a850b0342 0xdf412c80cd0926 0x20c20c9c137093e)) (q (w 0x17141a8803b07c6 0x33424989fd092a 0xbfe24f837d04b2 0xd6624b82bf07d5) (w 0x3c1f1c141040d 0xbfc09b43eb8012 0x125c016807b074a 0x244a17fc4d50ee2))))))) (q (q (q (q (q (q (w 0x125c201c17702f2 0xa4c10c87948817 0x1be424a844f071e 0x8b420589930342) (w 0x100c16041a18ede 0x1dbc24b81a104ae 0x824105857703b6 0x4841d081070216)) (q (w 0x125c016807b05fe 0xe3c392410789aa 0xffa0d0c29d053e 0x135403d83a50216) (w 0x41c0c94219820e 0x8641d08497005a 0x8b40c78454820f 0x8663d4860c8327))) (q (q (w 0xa4e35b835b0cf1 0x6c217fc24507e5 0x134425d827b0402 0x84c1ed420189da) (w 0xf6e25884e4871f 0xffe1a285bf045d 0x13d21edc3db04f5 0x82a1b1c36706c6)) (q (w 0x27b21b3c50d1186 0x219203dc10700f6 0x2fc18a41078152 0x102e26a81168807) (w 0x8dc47a445580f6 0x19f410986c888eb 0xd5e1ab860a8937 0x1d8c11f81710485)))) (q (q (q (w 0x8fe38186c9020a 0x8fc03b83670fa9 0x17f408b423f86b6 0xc521b3c07b0487) (w 0x127e2ad83158162 0x8f41208171097d 0x13ac13c827b0362 0x11a435444b1899e)) (q (w 0x1734425823909db 0xcb414687d089eb 0x1dbc26284450a3a 0x12541fa86b28a17) (w 0x100c356835505de 0x8c4232850b0cf6 0x4dc27a80ff1096 0x115403d81170b9a))) (q (q (w 0x15de1cf80ff06ce 0xfcc0eb86ed0fb5 0x212c11c89068b43 0x27f448445bf8b9a) (w 0xdf442584650462 0x3fc1d281370b8b 0xd9c2bb85bf0b9a 0x15de03d811708aa)) (q (w 0x11141a0837900fd 0x8c430289fd098a 0x1fe3b7884b08ca 0x15b21bcc3a3128d) (w 0x11d438f45bf88ca 0x42c105815f08eb 0x15dc1bc893f0242 0x173408b845506ce))))) (q (q (q (q (w 0x1474344436780f6 0x4dc42584650462 0x1a3407f862f0ede 0x115408b85cd141e) (w 0x4de03d83670bf2 0x2d40af81d709b5 0x19bc1058209046e 0x4841d0810b0aca)) (q (w 0xd9c2fc81370b0a 0x4de22a807b0b9a 0xd9e09b807b0c0d 0x9ec1d4821706ad) (w 0x1afc272850505da 0x1af433f83210dde 0x8d4320869d0b82 0x110a119c2390466))) (q (q (w 0x18ac33f80b70642 0x40c33e86710b56 0x13ac35f85090dde 0x1c0c13c808109ca) (w 0x27642e540b78466 0x8c4177849508be 0x123c201835513d2 0x17341b380b70467)) (q (w 0xe7c09b807b022e 0x20d211ac1370e6a 0x1284105836300ee 0x8f4120821702be) (w 0x85e13c827b0362 0x45c1abc45f0f21 0x8d603d8137046a 0x1cd21b3c45f0add)))) (q (q (q (w 0x1cea11ac137046a 0x8d409b83798746 0x157c45186468887 0x17cc19081210742) (w 0x110c17486570afe 0x1ec08b8137046a 0x11f209bc1370e6a 0x81c40b809b10ea)) (q (w 0x11a430b42358412 0x4dc22ac1170887 0xef44ba407b80f6 0x125c1fa88591002) (w 0x12dc266877a826f 0x27ac39f814689b7 0x12fa275c1e3134a 0x6640f782030bc2))) (q (q (w 0x9ec13c813d02e2 0x133427281b1035e 0x4f623784b70d7e 0x66632d80830bb9) (w 0x1792101c4690765 0x24c09e81050106 0x173410186630406 0x1dac2808662827b)) (q (w 0x212c11884eb0407 0xe7c2e6813d0ee2 0x17740cc849a827b 0x5bc1ad80268767) (w 0x3fc24b87710386 0x13ac1ee4027891e 0x118401382590ee2 0x1dc427540278b9a)))))) (q (q (q (q (q (w 0x11c422d82590cd2 0x1184013865b0cd6 0x9e1cf813d0b9a 0x3343228503039d) (w 0xe9432284c90b9a 0x16a013c0ff004e 0x16e448847b089e 0x13942ac86bf117d)) (q (w 0x4f6364827b0106 0xd8c261831f0751 0x844250814b05da 0x14340a5c23d0482) (w 0x66410087030d92 0x16ac31585630bba 0x14dc258416f8ce2 0x17842cb85590333))) (q (q (w 0x1734049816f08da 0x11cc1cf846f004e 0x1b24282814a82df 0x20dc04186bf0e06) (w 0x168c325855f0bb2 0xf020a5c6450c46 0x11020e1c55906ba 0x15bc120850f0942)) (q (w 0x1c0c31e86990b7a 0x20c1098211041e 0xd741c74083827a 0x197c2d3866b0ac2) (w 0xecc0e180830c4e 0x9c0a5839f02de 0x12ac0ba80248107 0x2ac05680810006)))) (q (q (q (w 0x8c4081810507b6 0xe258884b094a 0x19c42d5862b0ac6 0x17341cf81ff0126) (w 0x1a540cc402588de 0x13ac23285b90ada 0x24c012884b0462 0x11bc2e6839f03fe)) (q (w 0x16c33640258ee2 0x22fc1d482ff063a 0x9432d856106ba 0x1734171850d073e) (w 0x13342728216804b 0xd8c43c84b70d7e 0x19f402dc5c90642 0x19c42d5862b0ac6))) (q (q (w 0x16f425840818b9a 0xea425283210d32 0x2041b3835d117e 0x14341cf81ff0126) (w 0x852040c5cd05c6 0xc9c17684e50986 0xd7445f83a90d7e 0x169c32d866b0ac2)) (q (w 0x9404086270cbe 0xe7c2e682e30a1a 0x24c2378002804b 0x168c311864503fe) (w 0x195a001c5cd0c96 0xb8c286800300b6 0x168c325855f066e 0x941d286450c46))))) (q (q (q (q (w 0x3fc03d80270106 0xcb426e40038b9a 0x51c4f54025898a 0x16e0f189a5004f) (w 0x20633d83150ad9 0x20e002800701b9 0x1692055c2c107fd 0xa056c0d901ae)) (q (w 0x914425400385d2 0x52e118884a827b 0x5be002800701c1 0xa820bac0030815) (w 0x3d20e1c84d109e 0x29a0e7c0f903da 0x1dbc42681c300e2 0x7b603286ea80e3))) (q (q (w 0x17bc304823f0bed 0xe7c2e684f50b36 0xf5c16082da8403 0x80408b420f8ede) (w 0x1732100c1750006 0x19642f982391096 0x84e037809e8423 0x5d400182010421)) (q (w 0xb6c10280a48403 0x237a108c76f109a 0x18da10ac2670716 0x21cc2ce85ad13b2) (w 0x2c00880150512 0x257a10bc497051a 0x99c10a850b0422 0x21da11ec15902a6)))) (q (q (q (w 0x224423e847b041e 0x257a107c76f109a 0x8fe23e84c502f2 0xc44a6816f054d) (w 0x3fc1cf81ed01c2 0x1bc132802a83db 0x3c00481408057 0x1dbc262823f12be)) (q (w 0x90616083ea847f 0x82c0f581790701 0xfc07a80990412 0x8fc1208761029a) (w 0x27a04cc38b0ede 0x26604c806d010a 0xa5c1c5802b03da 0xe7c10b823d041e))) (q (q (w 0x14744af409f8b9a 0x54c13382150422 0xe9207ac76f02b2 0x1ec100809f0b8a) (w 0xc08b85cd01fe 0x22c26d409f82ea 0x32c0638103029e 0x1c43ca41ed8152)) (q (w 0x52c2e6407185aa 0xdec02080f88297 0x52c2e6807103da 0x167450787108083) (w 0x52e0058011002a 0x1732020c5cd0082 0x84c004414b8296 0x1c20f6c08b0ec2)))))))) (q (q (q (q (q (q (q (w 0x5141f140718296 0x31e06580c70403 0x1bc036814d0481 0xfc425823101ee) (w 0x1734038837b039e 0x1dbc02081ed018e 0xac04c403f8296 0x3d410781ed018e)) (q (w 0x1d2a015c37d0ede 0x1c4c111850103ae 0x60405481030966 0x21cc2ce801706a2) (w 0xa2c00880150512 0xdf4015828d0016 0x27c16a83a5007e 0x3fc03d849702ea))) (q (q (w 0xae00181170b9a 0xfe304813d0ab5 0x173401f87591095 0x17dc0cc855a807f) (w 0x16fa020c59b0bf6 0x212c1188237004a 0x11bc2e680930082 0x260a020c39f03fe)) (q (w 0x1fc2e6406d892e 0x5d401f8041074a 0xc08b80ff0056 0xfe1ad84028057) (w 0x181a020c67d0d7a 0x181a037c39f016e 0x17341cf806f0466 0xd5c001802b022e)))) (q (q (q (w 0xe00181170056 0x1a0a015c1e30411 0x1c632e806f88d2 0x1bb438140038006) (w 0x1cfc40b814280ff 0x2144f540938452 0x75408140998412 0x2de2e38574813f)) (q (w 0x31e1cf83a30b05 0x31c2bf83a10c8d 0x125c45c40f585d2 0x52e1ee8a10827b) (w 0x2820bac08509a5 0x21340e1847b0622 0x4f64c8813c8143 0xb7a0ccc2e70cb1))) (q (q (w 0x3c09e41c38346 0x4f61d083a3068a 0x11ca0e7c49705bd 0x78c10141d589aa) (w 0x224107c20903db 0x90c0ea8003127e 0x84e0d189828423 0x125c1f4819d12e9)) (q (w 0x4414488d6842b 0xeec21a4217851a 0x11143fc84c51166 0x4da111c3a10406) (w 0x28414b84751056 0x82c0af8223042e 0x86c0ea80890ede 0x2861d187950746))))) (q (q (q (q (w 0x19d434786330291 0x117c23284690d52 0x207209bc41b0742 0x8e41ad843f0952) (w 0xe8435487dd0cea 0x224105813702be 0x28623480a103aa 0x28422f83a30f21)) (q (w 0x2dc108821b022e 0x11a42c4807b0006 0x84410d8003022e 0xf9c16584948007) (w 0x1c202cc21500b2 0x125c02c40038006 0x1ee26781b080b3 0x183a050c44908f1))) (q (q (w 0xc05bc61708d2 0x8541a184948007 0x12da09bc49707ce 0x117c30741499386) (w 0x16609b80588423 0x27aa111c1cd0f29 0x2642119c2c10026 0x27a11ec26104ba)) (q (w 0xb0405e409f815e 0x27aa11fc1cd0396 0xe8411942438582 0x9960fe84368467) (w 0x1bcc328426783ea 0xf1c27b427b8be6 0x2644119429d853a 0xb8e016865c8467)))) (q (q (q (w 0x9060ae80130481 0xbb600181610d4d 0x52c22683030925 0xbfc3a9824085ff) (w 0xc0e176879485ff 0x24d40fa82df0481 0x9fc24b8423046a 0x1a9c00181d5050a)) (q (w 0xa7624b829c8623 0x1dc04487631265 0x9f43b981fb02be 0xc0c14e82410b9a) (w 0x75418881cd0396 0x77410143158006 0x1c2211ac235063f 0x7742678209094a))) (q (q (w 0x181c0a5873b0de6 0x49c2e687a3046a 0xa7412083150502 0x75418881cb039a) (w 0x82a11ac3030006 0xa14412830382ee 0x1e52188c1270112 0x76c05e4235846a)) (q (w 0x24c439b81cb047e 0xb448f423f849e 0x90218ac497050a 0x72c0e689930eda) (w 0x75411f829d062a 0x8d63ca82350006 0x49c2b285170b09 0x2bc2c243158256)))))) (q (q (q (q (q (w 0x215c0fd85650112 0x68c0e681d9138e 0xc5414082850462 0xb8c14241d98292) (w 0x266c4e341fb892e 0x8fc0fd81cb039a 0xc2e681d90bf2 0x75446586850d02)) (q (w 0xc3410341d9846a 0x7ee001882502ee 0x264411ac3c90429 0x11341de423f827a) (w 0xfe2171c4911322 0x125c25e430d892e 0x4f44c889268643 0x125c09383a1122e))) (q (q (w 0x4f41258280827b 0x7d411f413d824e 0xa1414082090346 0x902193c1270112) (w 0xc3624b8423061a 0x68c4c882350581 0x75416d81f5061a 0xf24120423583b2)) (q (w 0x98412e823d026e 0x205c0428140826f 0x231a042c209040e 0x1e520a0c20b138a) (w 0x8d611a88cb046a 0x7540ec83270749 0xb8c02c423d8006 0x16613f81cb07ea)))) (q (q (q (w 0x52a171c2db03a9 0x264420f81dd08fa 0x6bc0be83ed06b2 0x133415f81cb092e) (w 0xc364998105096e 0x8ec08280af0a55 0x16143468565015f 0x1dc04d830d0bf2)) (q (w 0xc360eb820b0282 0x11ec42683bd056d 0xd4637e85f4856f 0xb040fc81dd056d) (w 0x12041a842b78ede 0x1ec25285090206 0x57c15b87351266 0x72c02c82e3061a))) (q (q (w 0xa0413f87d7042e 0x7640ea8327046a 0x16611e85cd0006 0x12943ca83150bf1) (w 0x5040af81b1099e 0x285c1ac8289010a 0x1640e8819b034a 0xa043eb827f047a)) (q (w 0x76424b85cd046a 0xb6a02cc00303aa 0x26441e483e9044a 0x125c124824b0482) (w 0x16543b184d280f7 0x205c39f807702be 0xb20a0c209040e 0x125c4c985a90e6e))))) (q (q (q (q (w 0xd2450b421783b6 0xe940a08217108a 0x4f403d828104fe 0x76424b80590ee2) (w 0xc4202cc00303aa 0x1cb203dc9ff039a 0x4ac142813d839a 0xa2415f814c8283)) (q (w 0x9c44c5872c842f 0x54c00181d90282 0x16409e805902aa 0x4f413f41418006) (w 0x4f600180590282 0xf20a0c3210d4d 0x3640c7835905a6 0x93c0a08843029a))) (q (q (w 0xe9410b8153092e 0x64a01ec7610ee2 0xe943ca85af01b2 0xb4477865c8283) (w 0x82c04d847d0282 0x7340bd81770f9e 0x1dc401e828104fe 0x1d8403d8057027a)) (q (w 0x75402c815502a6 0xf6001849703b2 0x1e6202bc9d90cdd 0x285c24a8491056a) (w 0x125c13f81d1034a 0xb43bf4059873e 0x245c14180aa80f7 0x5061d186d4827b)))) (q (q (q (w 0xa1414081a30155 0x1ea055c76f122e 0xb4138407b892e 0x125c142827f0256) (w 0x98412e82408327 0x9fc0e582fe83b3 0xe7c3f881a103b2 0xc01e81d502c2)) (q (w 0x1b542328080842f 0x100c24f4025804a 0x19dc0a489c88103 0x268439d80810bee) (w 0x12441aa802508a6 0x1fc40d081d9092a 0x66c44d83a30b9a 0x9fc0e881a500b2))) (q (q (w 0x1fc40d081d9042e 0xc0ea803d073e 0x15a2012c2170efe 0x166040846906ba) (w 0x1b7a0d2c6cf1391 0x26c105405980b2 0xa040bd817708fa 0x1fc402c824f1262)) (q (w 0x117c1ae856e80b3 0x7661cf86df0102 0x1dc412784eb0295 0xe7c0a0805903b2) (w 0xc0ea80250fe2 0xbb43bf803d05da 0xb409e402580e2 0xe8c49f4059892e))))))) (q (q (q (q (q (q (w 0x52a0ecc03d0283 0xf2c14f876f0fa2 0x1f5c12f82411322 0x8ec1f9421790ae) (w 0x158433685f50dde 0xfcc4e442258102 0x17dc2b1867f0476 0x194a112c39f044a)) (q (w 0x89409e88d31326 0xe7c1d182170ede 0x75c50484b2827b 0x2844257823b0dde) (w 0x2042b0866d0bea 0x196c0d285c8844b 0x1a7a0d2c2250bee 0x1ddc02c83df00fa))) (q (q (w 0x13ac11887ec80fb 0x40c2598a1103c6 0x196c33685610162 0x6943b8807d044b) (w 0x85c3bb81d9027a 0x9400181d50746 0x168203ec03d073e 0x19fc09ec4af0476)) (q (w 0x17d211ac5f70ac6 0x2042b0866d027a 0x85c3bb81d9046a 0xe7c012800303aa) (w 0x1ec0554081807a 0x941d182170102 0xc01e839f03aa 0x284a03ec6a700fa)))) (q (q (q (w 0x12cc2ff86a90e26 0x19d2040c10508d2 0x20604080ab88d2 0x19b432d82fd0be9) (w 0x11f418e81410102 0x280c3044081873e 0x1c4c28285e906b6 0x1b7c08284b30d7e)) (q (w 0x75c04086d50efe 0x82c103895f00ee 0x8c40e6817b02ee 0x4ac3f787d7050a) (w 0x2060aa83a3073e 0x82c118809b0501 0x5ec0bb83c308fa 0x164c1bc85570326))) (q (q (w 0xe8c0a981550b02 0x26c3e785b6827b 0x11f423c820b112a 0x54c0aa817b02ee) (w 0x9c4190807a83b3 0x5540ec827f050a 0xf7c0d2407b82a6 0x5540c98177040e)) (q (w 0x1ec09e877702a6 0x1dc41124217873e 0x4f403d8217034a 0xe7c03e80810eee) (w 0xf4012800303aa 0x1dc0eb89f680f7 0x271c0bb820b040e 0x17e4118825f017e))))) (q (q (q (q (w 0x4ac3f787d7050a 0x75c147407d90ae 0x1d3c3988531085a 0x1bba040c23b0e26) (w 0xa12040c0810966 0x17e402c802d03f6 0x197434084970102 0x1f42b2875d0eee)) (q (w 0x16141cf866f0d1a 0xe8c012807b03aa 0x1cd2016c003007a 0x5540a9819303b2) (w 0x19bc03e865d005a 0x1ec0ea8585073e 0xc01e83a3004a 0x960f984928007))) (q (q (w 0xb622281f313f9 0xc01686150efd 0x98c0b083a70356 0x11343fd897e807b) (w 0x1ad424a84930802 0x14341d482ef06aa 0x1e422f81050976 0x1fec2d4405984c6)) (q (w 0x12542498401089a 0xea417783550cce 0x40c08385f480f7 0x1ec28684bb0dde) (w 0x98c0a580590cb6 0xe9c0d58003064a 0x4c4c8824280b3 0x3c00485ac80f7)))) (q (q (q (w 0x117c2a9407d8026 0xc01e80590a8e 0xf61cf83a70356 0x1cec232802d0b1d) (w 0x6ac001803d0b02 0x21ea016c263074e 0x5841d3820306ea 0x19f430e856e807b)) (q (w 0x158430e865a80b3 0x154a02cc05908be 0xc4a040c45f00f2 0x2042b0865b06ba) (w 0xc01e832500b2 0x82202cc3a70356 0xb402c4081930a 0x902016c93f073e))) (q (q (w 0xb405b40598e6e 0x41e1738514805b 0x23bc083845f0d69 0x4f61a88102820f) (w 0xc08381cd10f5 0x16ea083c3a70356 0x15f429e86930292 0x9740838a01026e)) (q (w 0x6ac001824f04c2 0xc44583a7074a 0xc01e83a70356 0x1b201ec3a70356) (w 0xca432b406d8396 0x222a083c2e90a8a 0x118c32a41378006 0xe9c09b41938c9e)))))) (q (q (q (q (q (w 0x23ac021887a826f 0xc01e813704ba 0x1f201ec3a70356 0x1b43ca407d8ce6) (w 0x134425d8a0c80db 0x1661318058826f 0x69624981f905b5 0x692083c1070751)) (q (w 0x58402c810706aa 0xe9c0d5800303a2 0x98c13f850d00da 0x98c13f81370446) (w 0xb447f8933007a 0xf61d1806c805b 0xa0402cc10b0ef5 0x4c23284f080db))) (q (q (w 0xf4083c5a90466 0xe841d389770342 0x226c0b082fe807b 0xf40ac825d04fe) (w 0x42c181403d8356 0x87a0d0c28104fe 0x82a0d2c5f50f72 0x734142810b0ece)) (q (w 0xa5401e84971236 0x104303402d805a 0x273c082403d88be 0xf41bc40418dde) (w 0x16ec2a941d9874a 0x143425d845f0e76 0x85e1ab891e83f7 0xc9201ec03d0cb5)))) (q (q (q (w 0x4f42c04223874e 0x8964f2866c827b 0xea428684bb0279 0x1e43ed413d844a) (w 0x88c0fd813c8467 0x7ee1d381ab0006 0x15ba11ac5bb0a71 0x8f622f852706d2)) (q (w 0x90e28681370e75 0x90c1d4835b0cd9 0xc9419b83a703b2 0x7661d381ab0006) (w 0x143409bc1371265 0x17d437785808487 0x98c020894684c7 0x6ac001850d0976))) (q (q (w 0x7e41204263874e 0x11ec3b781cb0772 0xbbc18e86670507 0x17d42c0866d05fa) (w 0x170c0ee82da851f 0x119435b86bb0396 0x6ac1d4835b05de 0xc8c141879a852b)) (q (w 0x98c1478295063a 0xe9c0d5800303b2 0x19540af897c84c7 0x151403c84650ec6) (w 0x1e540e5824105d2 0xe9c0d580030ede 0x9fc10b891f1266 0x2ae055865a842f))))) (q (q (q (q (w 0x9fc1318217073e 0xc7423e8222842f 0x98e1d381ab0006 0x1e541cf82ef0525) (w 0xb14152428f8752 0x10bc19a89b1052e 0x1a9c23c847d0616 0x244002896d0322)) (q (w 0xa3c2868137073e 0x81c4af806104c6 0x7340bb817b0416 0x85c0aa815304fe) (w 0xe9c0d58003092e 0x33442a80b8826f 0x2e60e583a7074a 0x74431f80cd0749))) (q (q (w 0x6ac00181350172 0x9fc1408137074e 0x215406280928173 0x72c03e80939326) (w 0x196c4458323051e 0xe9c339862d0a92 0x24c2e1407d84fe 0xc92049c69f0c86)) (q (w 0xd6c1d4831d0506 0x9fc1d381cb0126 0x1554191866c8127 0x115c14c83d88323) (w 0x259419281e308f6 0x744147873d063a 0xa0409a80931136 0x2e41cf807d04fe)))) (q (q (q (w 0xe9c0d58003026e 0x82440b809080fb 0x24e42a81db018a 0x16a402185bb0a79) (w 0x40c11340438396 0x74439e863f0152 0xc09a80930086 0xa0413f83a70356)) (q (w 0x16ec2d440438976 0x1432049c5870a7a 0x10e09b807d0086 0x5ec3e788970295) (w 0x10c0aa827f02ee 0x7d416d4043826e 0x2564191882c80fb 0x6ac001887a8173))) (w 0x10944754103874e 0x68c12f8102826f 0x1dbc03e82410086 0x3ec0430356))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,123160269013145),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(14,71032804631083553853604034),(18,9335174031759700885656),(19,8966099502407942750342),(21,133603213631638),(22,9335056904625760763951),(30,76171477202669177802539039),(31,4612122917624860860447),(32,10552375366564174323743),(33,623989184535565163923398991919),(43,67707889160773311794634783),(44,11142837823853592567855),(45,8966099507358228168842),(46,116560246309013),(52,950361788171845811),(53,85837127803408787347546131),(54,91282127498059471608078383),(55,15033172055),(56,1835104),(61,8966144560396730990760),(62,5111783781664520777190736854261807),(63,824256592706240543),(64,65893209479055873278173322),(65,981871590655615111),(66,873798944970449034),(67,6457081089160232771719),(73,10552348352664065786008),(75,123157516910679),(76,8966135553197677625497),(78,119861331779739),(79,265738219356938269),(80,136905507012789),(85,1785946),(86,8080601748622762098766),(87,4611951758295274070038),(89,9335174031210079281335),(91,1572928),(92,1080947479962918991),(93,1121524414145699937),(94,8633923006042299809964),(99,122609438769182),(109,837756402579759239),(114,1121528814340243657),(115,10478313633852252463130),(117,1089970077414260850),(120,121508719665298),(122,122602056794142),(131,8412719699296049758367),(139,12886425686),(142,932333094467453063),(155,71939794058111517668941854),(157,8265136746105329164440),(158,76169189536171567501475926),(159,36272091640008663909163026),(160,14966972446),(161,873792345753075846),(162,873796743799586950),(163,124804368777350),(164,157787099717679),(165,2031858),(166,873791246241448070),(167,873793445264703622),(168,873797843311214726),(174,107214464712872),(176,139104932995265),(181,824258249557917830),(182,100066833784966),(183,981886983952621703),(185,123709756276893),(186,55314186107630342338822174),(195,71937949244090909535092874),(200,1134990677303369817),(201,16242032718),(202,1053944578930204810),(203,1053944579064422538),(204,1135020364117450849),(207,76169411027718040785748122),(208,8228117154968917844127),(210,94908720457919825948672050),(217,211692274780987414),(225,132507124605101),(231,1085490118427803821),(233,131954281685166),(234,182),(236,5111781305784183952007653470461999),(244,1139544311153205436),(245,1089973376486105234),(246,12550856883),(248,8412728729037172129949),(249,1121530462668038296),(253,7160314586830468393032214733660207),(256,873798942822842502),(257,242),(262,824256600088977543),(263,12550856854),(264,12885893184),(265,1139543212849340589),(266,71335294344913888814252206),(268,131955221332032),(273,136349643186265),(274,1134992874514653270),(281,10551929455767118389273),(282,10552240255272455757852),(286,9298275991625619185751),(287,4766918435244271805560459502092447),(288,1026921332435419304),(289,13024329158178099699759),(291,2515266397298923014271456770277404),(297,1139513522210095274),(306,1094498966950027442),(307,133605830926517),(310,1135012671898730652),(311,1076488417939357864),(317,11142887376095554420783),(321,75264524574537828795818152),(323,13423403142),(327,12987642866953983107160),(334,1135039612953862367),(339,67405252305399181156139142),(340,14564253830),(341,76171219020329538498928782),(348,129207314800782),(352,1026919683100868776),(353,70730351788228314701971594),(354,1053962173263995018),(356,15973605535),(360,9335151511563211866284),(363,355825057190371354),(365,100617260744872),(366,113813011087502),(367,1085498364765012141),(368,1071977121730609294),(381,119860996235410),(385,100617193595030),(399,12282405043),(400,1121528813333258409),(402,136354475475033),(414,27808651491857247890653210),(418,1026919682631098536),(424,837755298369495067),(432,25841342078998),(434,84122707066969),(442,1139547611231813809),(443,564567761377705758646892470426),(444,136354408816670),(448,139104933011688),(450,75264044999740252650471581),(456,9335174031210079535316),(457,1094477526070509718),(476,8892199938873347154088),(477,1917155),(479,118757994471447),(488,123159866613912),(492,131957033337000),(497,7158160957197448724614),(505,10589552563342484930620),(507,1139547611097555145),(509,1139544861915709645),(513,3579082731498989117471),(514,131956362403937),(515,113259899002904),(516,1135037413930401964),(532,981870484633411611),(533,6752197464743073595478),(545,12885614656),(554,12886425664),(556,9298276039463032750258),(560,2031798),(563,16175186149),(569,1491030),(575,1121520015226888345),(590,103908211154966),(593,3023169),(594,3514655),(595,3547451),(598,3416349),(604,1121529912374952103),(606,1121528814339891369),(608,8781654582419776725127),(610,139104933011672),(611,41875712506501938737815935609535086726),(614,3481903),(616,3547439),(617,711649014735487006),(618,1491031),(619,3383611),(620,2580783),(623,309519165923766777377276010522),(624,106115489980585),(625,80273610948710),(628,1135029716341719137),(630,16912449623),(631,116009685147786),(633,1080944184179867760),(636,3449175),(637,3383643),(638,23287029786),(639,157788307726395),(640,1982551),(648,13624508557),(649,846779546028187787),(651,157234122448925),(652,136355885326525),(653,9187451394953929654332),(655,132504104542368),(657,7637771797866612899974),(658,1139544311555612853),(660,999912930152931467),(661,1292566082363998234),(663,4612208489316651565116),(665,136905574064281),(670,810742502202212376),(673,233653805088872),(678,139104597278893),(686,7084252354570109820987),(697,1418702609883955260),(702,837768498281513018),(712,13825261665),(714,783706608773414958),(716,601707171482019217629267410998),(719,864771402066083904),(724,98967590600790),(727,1008886590141939808),(728,64080595611984007657504902),(729,8633918497494601515146),(730,1053958323832209555),(733,157236001497113),(737,1135006073687965820),(742,1425454),(743,9298028305192797995054),(747,1121529913046163637),(753,106115020087453),(766,12482961466),(781,131956429291584),(782,3579078226246335963158),(792,133605831188693),(796,133605831123122),(806,927840490828922958),(841,1053941280395296874),(851,248),(863,3383583),(864,21542199318),(865,176474770718758),(866,19260776508),(867,1288079525166702614),(868,35737886253078),(872,23689682966),(873,16106963041),(874,131951999328286),(875,130857723322563),(876,999912928475046027),(877,1058448728514674830),(878,100617059246215),(880,8781650092015765217415),(881,481920898283561007),(883,131953878376506),(884,131956429242426),(887,157236270161951),(889,166033436925999),(890,8965991420966902775942),(891,109413085282471),(893,1445688469694529562),(895,75264044999740254328471712),(896,1139547611231568050),(897,35738154688534),(898,37783396492990289057349692),(899,80273610948694),(901,4612172457769041363003),(902,25569009724),(904,1134987379708313724),(905,3416379),(906,2580767),(907,9335079445721964413122),(908,8191345281055478882458),(909,139103322202272),(910,1058467972115447947),(912,1523770),(913,1414228693312036890),(914,16980418780),(918,16107962574),(920,3416445),(922,16644833376),(924,15973752991),(925,16644292638),(926,106115422896301),(927,103366643826827),(928,436899747295928380),(929,7084265876919165763648),(930,8781708627814328426662),(931,1062978718233223343),(932,132504104698031),(933,1139547611231699122),(934,15101190319),(935,3416411),(936,76473745654665222811222210),(937,2031845),(938,1139543209829310624),(939,626471413208890032881827225804),(940,1134992872366907451),(941,837755299443515453),(943,1076485117055426698),(945,25841073643542),(946,95668787273862),(948,8781519474430888452238),(950,70729281732942006387622062),(951,2040037),(952,102816619372691),(953,103916131229862),(955,1135030266030686301),(956,1071985917487980717),(959,16106922070),(961,175930249584669),(963,71939720181062681064751242),(964,175930249584699),(965,623980117333641116426813300892),(966,9298244486775166017692),(967,71939757236704607076925582),(974,1071960626908471438),(975,1071952929991499918),(976,1022417731398590602),(978,122060489121946),(979,14020088508102268911676),(981,8412728729038447247554),(982,999912930287083655),(983,16175055055),(984,9187505493132019597506),(985,1094477526070542490),(987,139104060383445),(989,9039899997201130422428),(990,71939314388726255191449766),(994,1139547611231781052),(995,1288077324264357913),(996,1094498968359362743),(997,2842911),(999,133603213631654),(1000,1099011914909565140),(1001,986391685037965471),(1004,134702725243050),(1005,1288061931101593622),(1006,136905574187175),(1007,1099011914909311159),(1008,986376289995956366),(1009,1053937981860438159),(1010,8966176068551893532811),(1011,9187577552375861838018),(1012,97318457368710),(1013,139101174235293),(1014,1032515441575152628765896966170),(1017,15772401871),(1018,8191286701271417012363),(1020,133602944999571),(1022,14161469587),(1023,8929061901823508865193),(1024,1139547611231781084),(1026,100617260572807),(1027,1711502556964552764),(1028,1121529911972389045),(1030,16175161566),(1035,12282380423),(1037,100617260769449),(1040,76171182144862937690120394),(1041,71938244450550581296488618),(1042,1080970025119318176),(1043,12765709898993713274909),(1044,7490215850328657715346),(1051,157236001693727),(1053,1585335794821431325),(1054,76473450479740094625972418),(1057,9298240007917838819515),(1059,1139544862318362829),(1060,100616455266439),(1062,9187505488733100589209),(1063,136905372664009),(1064,139104932921525),(1069,4612122917624928018491),(1070,136905506881717),(1071,8966176069101918019757),(1072,1094498968963268755),(1073,626472924476854024459007885506),(1074,1094478076094898330),(1075,1121529911972421813),(1077,106115422879917),(1078,1094477526070575272),(1080,14020646961053199835196),(1082,9187564044322335940742),(1085,8265010636517589352600),(1087,8781708647057862017163),(1088,1121529913046376658),(1089,5111783787106199801156788100366530),(1091,175926223003677),(1092,15973703887),(1094,73449401725068866288173190),(1095,15975704559553589141546),(1096,139104932790453),(1097,1139544858761240749),(1099,1135044011537268916),(1101,131953543487662),(1102,15772377295),(1103,16175055023),(1107,1058448728716075162),(1108,1058448728715903115),(1109,35738087579677),(1110,133605831155925),(1111,8892402596458196713614),(1112,71939277553795349765021835),(1113,119861331779730),(1114,1139544860908757171),(1115,119861331779735),(1117,846779546028318867),(1118,1085498367919235245),(1119,157236269932573),(1120,131956429013022),(1124,8966135548799832473746),(1126,71938244391981243870298246),(1127,1008928376214077536),(1128,1876088),(1129,132504104689837),(1130,16175194339),(1132,1053944579064422543),(1133,1080987065670254726),(1136,76171182144862937689718954),(1138,7600896314770914394139),(1139,14631223386),(1140,1966192),(1144,16106922063),(1145,8412584591307564245094),(1146,113260167438364),(1147,986391134678106271),(1148,113262180704314),(1152,123159128309824),(1153,102816283992218),(1154,121510666330258),(1158,8781492448434943377550),(1160,9003105614084372316335),(1162,123155503783960),(1164,123159127982104),(1165,131956361912417),(1166,8781708649256550097071),(1167,13825220694),(1168,131956429545631),(1169,8633787863964255625246),(1172,76171514204273411884482727),(1175,16443531443),(1178,1121528814339752105),(1179,136905574195369),(1180,1085498367650685097),(1181,136905372663977),(1182,10604044318),(1183,1294366),(1186,12765628834750780792858),(1189,131951999180830),(1192,9298212923638247186507),(1193,106114617516192),(1194,134704335896755),(1195,927825092632322126),(1197,139101174358189),(1198,1071953480082833547),(1199,1089973376687440038),(1200,15772401839),(1201,1071984816164249742),(1203,73146875086226835918618791),(1204,132504104591533),(1205,132506990280879),(1206,12282093703),(1207,1121530463741468822),(1208,13825351782),(1209,15973703839),(1212,7158160955549053763722),(1213,136904768463029),(1214,133602945179814),(1216,1071977121730117771),(1219,1013430877135913114),(1220,846779546229465235),(1224,124806650757288),(1225,8412557571359201657000),(1226,564559297457987292910505246854),(1227,106115422871725),(1228,8670843516337842946223),(1232,1094478076094898346),(1233,109413689245831),(1234,133603213631623),(1235,8412557571358731862166),(1236,8412557571358731853959),(1237,75263934283211826116313222),(1239,100617260589203),(1240,76171182144862937689759914),(1243,711652314142826630),(1244,9298280542513910939817),(1245,123708011577497),(1247,8633778846316015902747),(1252,1288149350664855583),(1253,711654509138894875),(1254,6862891406993494630427),(1255,837756402310529047),(1257,98967590600806),(1258,139101174407328),(1260,481935191867514911),(1261,8191075032088930541703),(1265,94012606742575),(1269,1094498968896159890),(1272,11585037196439035723823),(1276,1085473625216540847),(1277,11584825526706189361181),(1278,1139547611231649980),(1292,563008781655957551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577123,get4 s2577123 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577123 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88c09e823d0751 0x7ec1d381ab0006 0x24a081c04304b6 0xf2410a86930292) (w 0x6ac12089910afa 0x97c0d1887a8127 0xc03e81030126 0x1f602183a70356)) (q (w 0xda419487050d2d 0xf2c2b388d10fbe 0x9042e1853d1322 0x1f4124824d0496) (w 0x8c41d381ab0006 0x116c075407d8086 0x125c25e828e8127 0x4f603e82430207))) (q (q (w 0x4f418e80bb08f9 0xa3a05dc6a700fa 0x12f419180790da2 0x125c06385490cb6) (w 0xe7c1d381ab0006 0x6441ad83f2818f 0x40e35f85050206 0x40c02084bd0da9)) (q (w 0x6ac0018497018e 0x76401e4041874e 0x2ec1cf804106f2 0x1f40218231049a) (w 0x5ec3e78896807b 0x21ec020c15502ee 0xf413881ab0006 0xe9c03e815302aa)))) (q (q (q (w 0x90201ec6a70086 0x93412f823f053a 0x6ac09182810bc6 0xf4091851f007a) (w 0x19b2021c03d1236 0xc7c120407d89da 0x9fc08581cb0412 0x9c205dc76f0502)) (q (w 0xfbc3c581f5117a 0x1e2a063c231090e 0x15c405a821f03ae 0x2ec11880c70c12) (w 0x141c25387310156 0x6ac24b83a90a1a 0xe841d380430eee 0xc8c2a740bb807a))) (q (q (w 0x129c0d284690207 0x8c406381d70a6a 0x644141827f0f16 0xc24b80bb063a) (w 0xe9c02187770356 0xa0205dc03d0742 0x90410482490216 0x1dbc05d88d31326)) (q (w 0x202205dc6a7007a 0x31e1d0885d1166 0x9040d180590509 0x80c3b787f9018e) (w 0xea428684d100da 0xe841d380430eee 0x2e44ab4059807a 0xe9c0d5800300b2))))) (q (q (q (q (w 0x1a9c01e83a30176 0x8240f1892880b3 0x104142810b0416 0x1b60ab81550642) (w 0x269402d80d1098d 0x1b40a587f903c6 0x5540a981a104e2 0xf41d0804300b2)) (q (w 0x10e3b9895e807b 0x3cc07c830f00e5 0xb401e80b680b3 0xf62348590805b) (w 0x1b4a036c8d10581 0x2e601e87af08d2 0x2e205dc1990d6d 0x9ba05cc275005a))) (q (q (w 0x31e1c084c5055a 0x131445683d70669 0x10cc41040f38702 0x4d207cc34f06a6) (w 0x2e448f413d849a 0xb43d7877e8293 0x2e605c814904ea 0xbbc369845d0d69)) (q (w 0x18240c086b08293 0x6860ed876c8333 0x26520d2c1551371 0x746007815d0012) (w 0x10d20ecc89305a1 0x76e22284c5116e 0x9fa0fdc4450fb9 0x85610382db02ee)))) (q (q (q (w 0xf8a10bc1f903d5 0x259c4af42238026 0x1b1c2b1422785b6 0x11a4332423d8fb6) (w 0xaec100423f8d42 0x199a125c2890487 0x1582126c5510646 0x17d2131c56908d2)) (q (w 0x1582137c5410646 0x1e3a13ac5390646 0x1a444794283873e 0xa4e24b84c0851f) (w 0xee214ac0611311 0x125c3de429787aa 0x6960b081a4853b 0xdda14fc37f0ead))) (q (q (w 0x1dbc49442a58f4a 0xa0e2098282856f 0x50a14fc44b053d 0x9fa046c08f011a) (w 0xd3a15fc25d1136 0xfc4342424b8496 0xb8e05c873485a7 0x1072173c28b0869)) (q (w 0x223c290853510e2 0x476047811c85db 0x1b4004800f0445 0x11bc124804102ba) (w 0x11e2020c1a30ede 0x88e0fa81fd052e 0x238214bc0b509bd 0x210c41142fd834e)))))) (q (q (q (q (q (w 0xa1217fc415031a 0x1622185c5cd0392 0x17fc2a785690466 0xd6c1d4430d8cc6) (w 0xc460bb8824861f 0x1ffa189c2ef0d19 0x70413f431582aa 0xd7c3f6425f84be)) (q (w 0xc8611d89fa863f 0x133419086f30ad5 0x41425984b70e26 0x160c1af8296864f) (w 0x16342bc858b0aae 0x1aac4ec8678852f 0x17dc45f855a8653 0x161402b86848693))) (q (q (w 0xd5e40d82da80af 0x160a1acc9710d45 0x17321aec9cb0852 0x6d411442e385c6) (w 0xa920dac993040e 0x12341a742a58196 0xeec01d87df13d6 0xd8e3f2822b045e)) (q (w 0xd8a1b3c1630f9d 0x5d21b1c00d03c6 0x1b0c13c41758112 0x21821bcc15f06ef) (w 0x4e407b438b83ca 0xece0fc88b4871f 0x8dc11041eb83d6 0x194033843c8443)))) (q (q (q (w 0xc0618082a0846f 0x37a1dcc4fd1289 0xacc3d840df824a 0x60437d8886877b) (w 0xf0e06987f48783 0xef21e3c18b045d 0x11c43f43bd8512 0x157c19085f287b7)) (q (w 0x119c44143dd8afe 0xf9e0c5852287bf 0xa3414580151191 0x1f2c05f833a87d7) (w 0x11ac30b433b8d8e 0x8ec19e43ed8ba6 0x84430f40b5816a 0xcf6491858c8423))) (q (q (w 0x1a1a1fcc12f0709 0x128c20e42d385a6 0x102e4e5821e87ff 0xb0220dc8b70411) (w 0x223220ec1df0306 0x1074115441f8a26 0x3140a1441d845a 0x108e4d08865006e)) (q (w 0x8a2216c0c5028d 0x107c37a80c50286 0x324216441f8a26 0xb4e169868c885b) (w 0x50a217c70d0f4d 0xdc4d044338316 0xa34173444190ca 0x112e0ee806c85cf))))) (q (q (q (q (w 0x2d220dc41b0875 0x8c4d140b586be 0xac40c080b48047 0x1bcc26c89f0816b) (w 0x1c5c3d8884e8877 0xe0c1b887d1078a 0xdfe22282e706fe 0xe0e2b4823b0bfd)) (q (w 0x5b2227c7630afd 0xeb423d401b8036 0x40436389cc82db 0x12b405880e688a7) (w 0x4fe179813e81cf 0x26da179c411115d 0x1141794457800a 0x117606888a888b7))) (q (q (w 0x8ba238c0d5069d 0x82423ac1e100be 0x1d3c19f41e183c2 0x24343cf800e8903) (w 0x3bc1a744878316 0xeec1b189eb04e6 0x184a077c86503c6 0x5ec212402d805a)) (q (w 0x1f2c19f43638842 0x8d611a85608843 0x123605f84210ddd 0x274c3a5846301d5) (w 0x1004075c9910582 0x11f41ea840f08ce 0xf5423380ea88c7 0x80a247c40f08fa)))) (q (q (q (w 0x118c24782130f8a 0x18d2109c891081e 0x17da231c62908d2 0x64a11ec23d08a6) (w 0x64e109847b088a 0x193a109c1630539 0xe6c229c64508d2 0x8e436287c6891f)) (q (w 0xeac1fd87b08923 0x26bc02d43fb88f6 0xc64080449583c6 0x13840da827e8633) (w 0x257402941b5932e 0x6d224dc76902c6 0xbea0dac15b0492 0x10f431c8067068e))) (q (q (w 0x99e0ef82670456 0x6e0dd801b0371 0xb460ac845105a1 0x127e114818d0775) (w 0x103446a82650179 0xd32132c1df02b2 0x1f221a5c34b1052 0x6343e784ef0776)) (q (w 0x10414244a18316 0x16d416140418502 0x1b6a161c00d01ae 0x63420a81bb02ee) (w 0x10ae045842a8947 0x4c44b583130d6d 0x4c60d181a7050a 0x2472189c5330121))))))) (q (q (q (q (q (q (w 0x213404844a7882a 0x93612686868953 0x12ae30b87030b11 0x92a257c0030121) (w 0x902125c00501b2 0x1d940dac1b502c6 0x852258c46f11a2 0x824020810b027a)) (q (w 0x234439e81b50006 0x4f60f6820708de 0xa542d780b90b29 0x6d409e824f0e7e) (w 0x234439e8209102e 0x4f60f6846f040e 0x1cf409e81b505c5 0x24a171c1ed040e))) (q (q (w 0x56c1e583c50fbe 0xb8c39e869b02ae 0x1f42049c13d03da 0x4f631884350682) (w 0x6520abc1c50425 0x25740dc829d0dae 0x56e24b81c502c6 0x58c18a82e70539)) (q (w 0x122c12e8241038a 0x1e7212ec3c904c2 0x125c142827f021a 0xfcc098410d8382) (w 0x97c1cf8777026a 0x256c118810d050a 0x2ea098c1c104fe 0xda435440bb890a)))) (q (q (q (w 0x2ec112846904c6 0x1cc40e787dd087e 0x256c118825f0966 0x125c13f819d0372) (w 0x2ee35381310382 0x18242b885170b25 0x145c24b81368263 0x23e40d3810d0382)) (q (w 0xd9209bc25f11ea 0x264297805d040a 0xadc1dd843f088e 0x4d421287790fba) (w 0x4dc1cf82d90eee 0x69c3ce81b90262 0xa140868231033a 0x125c13f895b04be))) (q (q (w 0x2ec0e081590126 0x52a02ec0710d4e 0x27e40fc81dd12de 0x101403840998412) (w 0xd6c19d40bb8392 0x1634359866705ea 0x1b9c17785cf0cf2 0x202445b885c821b)) (q (w 0x1c40d58093021a 0x2640e4810b00ee 0x9205dc6a70176 0x2ec44884510136) (w 0x9604c827d0d4e 0x26e23d809b0269 0x96c04c810b0d4e 0x96012827f03fa))))) (q (q (q (q (w 0x1dcc0fe87dd0d4d 0x6ac012830b0502 0x2663b78240804b 0x1a9c05dc02500ba) (w 0x4ac048410d92a6 0xa4c1058115002a 0x56c0ab825d04e2 0x13840e281630ed2)) (q (w 0x9408686a70176 0x96049849700ba 0x173402ec0b900e1 0x102a086c0250177) (w 0x161433782330e2a 0x17e42a5865d0aca 0x2c418c8826822b 0x202098c4fb0d7e))) (q (q (w 0x21944d081e3006e 0x9e43c482310ab6 0x4c42c440378d82 0x185a040c46909ca) (w 0x20623480810f06 0x78c3e487fd13d5 0x5f411883788263 0x1dc01b8556826b)) (q (w 0x78c4d28209085a 0xde28081310a02 0x82425081350b99 0xdc43287b30f9e) (w 0xcdc28084d503c6 0x217201bc4430102 0x4d60ee84490836 0xde23480370bfd)))) (q (q (q (w 0x72414783d90141 0x39a050c28512a6 0x28409782630706 0x1a9c2348501065e) (w 0x12141af82628143 0x9fc1428231025e 0x217423d828f087e 0x1a9c23485010142)) (q (w 0x4fc24240a18e62 0xd7c0358321104e 0x11b410d82630706 0x12b422f846908ca) (w 0x12cc398874f0e26 0xd5a035c0bf0f8e 0xa0414282310e46 0x1c4c050806b025e))) (q (q (w 0x11fc2a787c70966 0x1a0c05f81d50436 0x1ae3538469007e 0x1b1a050c0bf0921) (w 0x153c19884ff077e 0xfc34186a70142 0x39e234806b0c2e 0x39c09680a10a9d)) (q (w 0x1ac30b808104c6 0x11a42c4803f0d06 0xec077811a80d7 0xa0412780408143) (w 0x1d3401284988083 0x80a012c453082e 0x1ac35440e78892 0x80a035c4690156)))))) (q (q (q (q (q (w 0x4bc138813783f6 0xb6c142815300e2 0x1a9c0b582150fd2 0x81400f85cd0172) (w 0x8c44f888ce827f 0x11140ec414b8bf2 0xb4c11d82ec82af 0x161409185650d1a)) (q (w 0x1a1c342818106c2 0x146a0adc0b90bf2 0x155c1a5823b075e 0x5ae2c68297067a) (w 0x5aa0e0c18106c1 0xf342a1416b864e 0xfc40828763096e 0x180c2ff86010af2))) (q (q (w 0xd842c9416b82d6 0x36c38c41998332 0xc4c3f383af116e 0x5ac145895508f6) (w 0x75c03b86a70ede 0x664094812f00c2 0x55c0ad812902d7 0x9fc44d895f0fe6)) (q (w 0x4fc353820700ee 0x1dc0b5415b8b9a 0x36c1a7416b8252 0x76c18983af077a) (w 0xeec0b58445098a 0x1a9c3b7812f0252 0x10c03887f300c2 0x4fc10380b902b6)))) (q (q (q (w 0xb4c2b940618b9a 0x75c05c814b0d1a 0x36e3f98231040e 0x120c47483f1047d) (w 0xe120a5c4d70a5a 0x52c11f89f10be2 0x10fc13880db00fa 0x5ec3f984790702)) (q (w 0x8c402187730346 0x1841408285104a 0x1dbc09f820703ae 0x162a030c5cd0d4e) (w 0x1c4c4f8821f137e 0x1d8a06dc1b10996 0x36c09fc579139e 0x1b20a5c12f0252))) (q (q (w 0x52c14281770346 0x75c0af846f0462 0x52e11a855680db 0x15542c982330cd9) (w 0x12940a580db0476 0x4a409f81b1099e 0x56e23f8281025e 0x17340ad81f500d9)) (q (w 0x8240eb820b02be 0x1b603086a708fe 0x89a0adc12f0fd5 0x8c413f817702ae) (w 0x57c2e682bf01b6 0x184105820903ae 0x1b6353806d02b6 0x4fa06dc3110509))))) (q (q (q (q (w 0x173406d812900da 0x1a9c23f820b02be 0x1a32036c7f300c2 0x1c4c0fd821d0476) (w 0x6040d684cb0406 0x48c2b288cf02be 0x8240eb820b01b6 0x1b42fc86a700c2)) (q (w 0x197209fc5cd0172 0x1594095854b00f2 0x6c426784a50a2e 0x4fc2c280db0ec6) (w 0x82c0af806d0bf2 0x1862e680b900c2 0x257c1ba83dd0cb1 0x1c4c26681b102be))) (q (q (w 0x15fc28b84b3096e 0x1a9c09781290abe 0x18405c86490be6 0x9c2036c0250b9a) (w 0x68c0bd838107f2 0xa0441280db0086 0x1924312876f00da 0x942e680b900c2)) (q (w 0x145a021c1d70d4e 0x157c2bf88e50a56 0x9fc09781290462 0x10a036c5f3050a) (w 0x19240eb806d1136 0x942e680610172 0x1b6094844e8087 0x81c03b815f01b6)))) (q (q (q (w 0x18432480430412 0x10e01285cd0172 0x26aa030c06d0c91 0x31c113406d8252) (w 0x36e3d78042818f 0x1b8209fc5170295 0x273a0a5c7650dee 0x9ea09fc105027e)) (q (w 0x15fc28b84b7099a 0x203409781290abe 0x36c2f985cd0086 0x1d544ea864c82af) (w 0x36c02181570a3e 0x88c0e5864c82af 0x56e28f8281050a 0x1c4c1ee81d705b5))) (q (q (w 0x1e342bf85170966 0x56c09781290abe 0x10c0ab86590d4e 0x19220abc0db0be6) (w 0x173406d81570172 0x432021c043113e 0x81a021c043091e 0x2ec4cb81ed036a)) (q (w 0x10c05cc6a70ede 0x36e0f682068177 0xada0abc1ed0085 0x1fcc0d080bd049e) (w 0x1cf4104807700c2 0x173424783a702ae 0x57c05d8041004a 0x2f602186a701b6)))))))) (q (q (q (q (q (q (q (w 0x115c02f87f30b65 0x12e403b806d00c2 0x78c4d2873d0412 0x4a406d815f017a) (w 0x1734353804108fe 0x2ec1d3848f004a 0x103c22940258086 0x24a05dc02500c3)) (q (w 0x12e405d8499075a 0x9446980db0082 0x69425840418086 0x36c46989a90082) (w 0x1a9c01280430ede 0x1060308498804b 0xa52021c7030afd 0x1f22030c475033a))) (q (q (w 0x24e0a181470516 0x1f2205dc9a1052a 0x11d403180610ebe 0x2b2030c02b001a) (w 0x12cc18f8647134a 0x157c32c857f0202 0x9540cf80a90462 0x940ac825703c6)) (q (w 0x2b420b82da815b 0x2b60f1815300ee 0x34406a808f004d 0x95c12a819f015a) (w 0x1840f1802502b2 0xb9c4888764815b 0x2f60aa81fd0ee6 0x78c22e80330141)))) (q (q (q (w 0xce3d980930f66 0xcc06880d5004d 0x78c012808f017a 0x126401580ad00c2) (w 0x167c38184d2804f 0xce0308077004a 0xeec3f980430c19 0x9401980d913d6)) (q (w 0xac118807700c2 0xce0f18499004e 0x3c41bd84a9014d 0x27ac12585190f76) (w 0x10dc1e5809101de 0x1f940c583bb0832 0x1ecc049803b0022 0x2b403080250066))) (q (q (w 0x2f401380410056 0x464d281e30932 0x4422089a50175 0x28a008c2030056) (w 0xf5c16d4027909a 0x10441ea89388067 0x10e17481928083 0x36a026c04d023d)) (q (w 0xe8425740a182ce 0x5d2051c987069e 0x111421a40a78116 0x2f61d08470815b) (w 0xa7a077c41104c9 0x105c45840f18536 0x50e1cf83c2823f 0x116a0abc41307b5))))) (q (q (q (q (w 0x110405d415b830a 0x1361d1804c8177 0x9a0b5c0d1090d 0x103c1ef40278522) (w 0x61601082a882eb 0x5aa0abc3a302ad 0x22c0134045808a 0x5ae0e2849a804f)) (q (w 0xf1a0c9c12d02e5 0x3a403a419981b2 0x3a6175802480eb 0x12cc16b83170901) (w 0x26604c86a68343 0x15a435480af0b11 0x23a20d2c54f00f2 0x92404c40e981d2))) (q (q (w 0x112a0d6c86b04fe 0x1a9c23781cb039a 0xb7c04c41b581d2 0x1744b485cc8397) (w 0x26c10441cd81d2 0x9c44fc809b83fa 0x724142874902c2 0x1a9c05c805d0b9a)) (q (w 0x2620e7c1cd01d2 0x25b40e7825b02d6 0x1d24208802505aa 0x734074805d0b9a) (w 0x27e412d809a839f 0x73c0dd8769068a 0x104423788d1039a 0x17340e482850e92)))) (q (q (q (w 0x26e35380e900ba 0xa6c40684090849 0x7f41e9847b066a 0x6ec3ce834512f6) (w 0x1044086846f11a2 0x48c3c681270e92 0x17340e482850136 0x1a9c0b080b900ba)) (q (w 0x27e40e5410d81d2 0x4340848209024f 0xa1404d81230f1a 0x173420881c90e92) (w 0x3a40b080b900ba 0x1044093405d8d4e 0x26e07481c90e92 0x3404d80910411))) (q (q (w 0xa14094816b00a6 0x9416a84110392 0x25b402e847f01d2 0x88c04c40258d4e) (w 0xa0428f82850346 0xd5a029c0e90d4e 0x80a04dc0e90392 0xbca04dc09b036a)) (q (w 0x9fc0ce80e9004a 0x4fc49e40b98136 0xd4410f410d861a 0x6942ff41238bea) (w 0x1c4c49f812308d2 0x11fc0b0810d0966 0x1740298129025e 0x9fc0eb823101d2)))))) (q (q (q (q (q (w 0x4360f686a70136 0x1b41388061084d 0x58423e897b112e 0x174029812f01d2) (w 0x81c00f809b04fe 0x1b6353810d0412 0xc4c006880d0329 0x940fe81bb02da)) (q (w 0x21d40d680990822 0x4a4074806d07aa 0x26c13f805d00a6 0x4341048207003e) (w 0x2e416d400d8d4e 0x36086800d02a6 0x7e2a780790955 0x8fc234843b0bfd))) (q (q (w 0x21b42e6800d022e 0xb6c0eb81c3081a 0x96101823102a6 0x14e234806b0bfd) (w 0x68c0d3896b0049 0x1760e38212804b 0x3f2036c259083d 0x27241a440998272)) (q (w 0x2e601880e08137 0x262070c9510cfd 0x69c400409980e6 0x25408040e993fa) (w 0x125c1b1409584ee 0xae03b802a81fb 0x1d642ad82450c11 0xa405c80fa8203)))) (q (q (q (w 0x2e611c870a8053 0x11ca086c2bb0549 0x1f1208bc117001a 0x292091c3fd0ef2) (w 0x1d6013808b00ea 0x19603380650e01 0xecc17383010871 0x18e42d84127889a)) (q (w 0x244c8801302ba 0x3e093800f0582 0x17dc05889cb0ab5 0x131435340138852) (w 0x153a093c3ab0406 0x11a408b412988d2 0x1f441fd83ba825f 0x1314101413f85ce))) (q (q (w 0xe64222813e82bb 0xcac10181270e4a 0x1562093c6a702ba 0x8a209fc8bf106e) (w 0xe240f4416183da 0x27f4059826882d7 0x229a0b6c52501d2 0x10bc35141958dea)) (q (w 0x1aa415c86a10556 0xdc444e8174834b 0x1a820bac36f06da 0x5d4351842f113a) (w 0x1aa4122863506aa 0x25c41b9856906e2 0x1aa4403847682eb 0xf4c13c84e70e62))))) (q (q (q (q (w 0x5d435186a9048a 0xdbc3d585690f62 0x1a4431a837106e6 0x276c3f0417586aa) (w 0x110a0d3c0c30742 0x6b6006860f001a 0x36c10381f303d5 0x136047804c836b)) (q (w 0x840ddc7ad0415 0x640dd41c385ba 0x269410140198386 0x61c3b780088387) (w 0x13c0b480050386 0x1d0408a41c9882e 0x9320e5c7770202 0x4040e5811505de))) (q (q (w 0x16428882dc839b 0xa0c135816f039a 0x8c1c0813903ae 0x71c18a8979040e) (w 0x2c00681c902f6 0x1e1c0c38007035a 0x5a40de80050386 0xe3a02cc417009e)) (q (w 0x7e43b9800d03e6 0xa0c0b7820703ee 0x5a420b87870046 0x2c02c8979009e) (w 0x4e60e18005000e 0xc8c13780af0a75 0x72c08a819104ea 0x45c0d681390202)))) (q (q (q (w 0x1dc003800b12f2 0xa0c10381d70416 0x105c0e187870046 0x6d4027800502d2) (w 0x16410381dd03f2 0x5a44248169000e 0x2be029811680b3 0xe5c01380ed0149)) (q (w 0x2c426808b0542 0x164001814a804f 0x472052c84902ce 0x6a4057826d0242) (w 0x140cb800d03a6 0xb3c16682b30386 0x1dbc0e880190826 0x103c3ee81f9018e))) (q (q (w 0x59c052808b0412 0x16400181c31092 0x1d4013834c81db 0x3b442682a1058a) (w 0x31c15b84470032 0x1dbc3ee895503f2 0x294209840f0412 0x22c001884902ce)) (q (w 0x70c00280070016 0x2864354401980b2 0x45c11f84690bfe 0x4b41658394804f) (w 0x22040dd83b50762 0x24bc4aa8217015a 0x22c2998331100a 0x2ba02cc39b000e))))))) (q (q (q (q (q (q (w 0xe440294075888a 0x45c197801d0776 0xe1c029401d8016 0x741da83b10266) (w 0x45c02c839b001a 0x74195847a803b 0x76101876f00ea 0x7408e80df0099)) (q (w 0x17fa00ec007000a 0x1d6c3a685cd0782 0x2a42348263047e 0x4740268125113a) (w 0x70c00e8117035a 0x98c0c9854e809b 0x11a41b0809f00f2 0x17fc3a685cd0302))) (q (q (w 0x45c234893f047e 0x70c00e889d009a 0x1362078888803b 0x2bc029c40f0591) (w 0x1f1202cc1c3009a 0x2401280590802 0x205c207846703ba 0x1660b38203004b)) (q (w 0x9ac1c680990395 0xc741c08447059a 0xf5449b80fd0a22 0x25f401281531276) (w 0x75c16e80590406 0x3440b802312da 0x6400381ad0386 0x1ebc029804d003a)))) (q (q (q (w 0x70c08b40078da6 0x74038800708d2 0x124c2a68268800f 0x1402483e68033) (w 0x8c41168100803b 0x9617e83e88047 0x7fc02cc46d08e5 0x2661ad868280eb)) (q (w 0x1c4400b8a190b3d 0x2960818682813f 0x105401289b105fd 0xe6437f4025831a) (w 0x37e0c687d8818f 0x129a076c00d03a9 0x80a07ec28d0512 0x1c041014103887a))) (q (q (w 0x157c0408644822b 0x199208ec6590c8e 0x2c4040835f0772 0x19b40d088be8273) (w 0xe64058813901c2 0xac08240b1824e 0x1e0c27286bf0136 0x2dc05888e70cfe)) (q (w 0xe6c1cc8127023a 0x123418b82d68057 0x15ac01b82b106ba 0xac2b085630ae2) (w 0x49c1cc839b023a 0x160c04085928057 0xe6401585570b02 0x554436402b824e))))) (q (q (q (q (w 0x1ecc0f1818d033e 0xe43bc84b88103 0x125402f80bb1356 0xe6424b87cf0412) (w 0x2bc040808303c6 0x49c1cc81d50d4e 0x4c4239402b8056 0x77c1014081822e)) (q (w 0x26e21b82028107 0x80a058c4350405 0x111410140e18872 0x4e617b8202823b) (w 0x80a0a5c2f90405 0x111c101416f8862 0x64e0f38202830f 0x80a0cbc1e50405))) (q (q (w 0x1f2410141a18972 0x6b63f282028353 0x80a0dac8010405 0x202410141bb8726) (w 0x3c607882028393 0x80a0e5c7f90405 0x1f4410141cd8c62 0x74642e8202839f)) (q (w 0x80a0e9c8ad0405 0x175c10140b38166 0x7662cc820283af 0x80a0edc74b0405) (w 0x1f7c10141dd88b2 0x78e1c0820283bf 0x80a0f2c8670405 0x217c10141e790c6)))) (q (q (q (w 0x7ae4fe820283d3 0x80a0fbc9eb0405 0x16c10141f98fda 0x3e607c820280b7) (w 0x80a079c0f30405 0x8dc10141fb8716 0x7fe211820283fb 0x80a105c41d0405)) (q (w 0xdd4101421587d6 0x8763d98202842f 0x80a03dc07b0405 0x2b4101421f8722) (w 0x88e1738202815b 0x80a112c37f0405 0x1284101422784ce 0x3be07782028467))) (q (q (w 0x80a09ec13d0405 0x24c1014235863e 0x2ee05d82028127 0x80a030c0610405) (w 0x3a41014135826a 0x196032820281d3 0x80a036c06d0405 0x3c10141238246)) (q (w 0x8de1b38202801f 0x80a0b5c16b0405 0x5b41014195832a 0x4c6098820282db) (w 0x80a015c02b0405 0xeec09a40818102 0x5ce0928172826b 0x2ba058c2f10161)))))) (q (q (q (q (q (w 0xffc13c4203824e 0xfd41fb81e68477 0x90607e899883cf 0x926080855d0c41) (w 0x242125c76f0ea5 0x42005c00b002a 0x5740a4424f85aa 0x1b1c05f842084b3)) (q (w 0xca05fc6110bda 0xce23d847d02de 0x10ac0b7c46909c5 0x1a9a045c0630116) (w 0x18c0458091000e 0x8141dd81f68117 0xc02482dc83ef 0x816045839b08ae))) (q (q (w 0xaf401d81f7037d 0xe6c0018049040a 0x18c0458457092e 0x7de14c8528837f) (w 0x22c03181bf05f6 0x158c0c08220840b 0xcfc30886770bee 0x4c25987130e9e)) (q (w 0x1c0c05f4013847a 0x173400980fb0462 0xaf40178039040a 0x341788077055e) (w 0xbec1838905127e 0x18c04581bf049e 0x5fc01b82468027 0x1d8c1b081ef02e2)))) (q (q (q (w 0x17b430087030d92 0x45c2fb85fb0b36 0x1732017c11f0b9a 0x5ac35840398382) (w 0x186438187890462 0x1afc272811f0072 0x34017800d020a 0x11a4255402f81c6)) (q (w 0x104c17280290462 0xa608b800d005e 0x11a430b875b0955 0xbec1838029005f) (w 0x93c08b8013120a 0x24fc0458063037e 0xca009c077001a 0x4343538333023e))) (q (q (w 0x115c0068077005e 0xe7c15d824f022e 0x4e125808b0026 0x1aa430b87890bfd) (w 0xc6c18e86a702ba 0x1afc23484f909ca 0x341788105096a 0xe7c12781170546)) (q (w 0xa6009893f00ee 0xa417d8299050d 0x4e00980630042 0x8612481010bd9) (w 0x692014c01303a9 0x8408b844308d2 0x24143d583710022 0xec4092810906aa))))) (q (q (q (q (w 0x18c14582d5076a 0xa40ea800d0746 0x10bc2e1402f8496 0x13cc38d802306aa) (w 0x53c0a68151002e 0x42446c87430146 0x90c16e810f008e 0x5cc3a68185081e)) (q (w 0x22cc00889730fe6 0x18c14582d5005e 0x754047800d0746 0x93c08b40178052) (w 0xbea011c0290746 0x14446681f71302 0xe8c031828b082e 0x185a017c029011e))) (q (q (w 0x11ea019c469004e 0x18c45b82fb060a 0x61412c80328073 0x52401c82bb05ba) (w 0x11c2e68023001a 0xa40ab83a3049e 0x8c00b806f005e 0x23c00b806311b6)) (q (w 0x75401480530052 0x8e12582a0802f 0x22014c24b0f61 0x92c41e40098496) (w 0xce125884c805f 0x26a201cc24b1325 0x92c1c240478496 0x14e12589a680a3)))) (q (q (q (w 0x41a031c24b0689 0x92c105408b8496 0x38e12581f0817f 0x11203dc24b00f5) (w 0x92c25440458496 0x3ae12580ea81f7 0x31a007c24b001d 0x92c0f340c78496)) (q (w 0x11e02380da820f 0x10b4139410982b2 0x4240508062821b 0x286050800880c7) (w 0x10b4081828b07c5 0x70c0f680c9018a 0x3261d4868c818b 0x38a081c4970e89))) (q (q (w 0xcc423e83b707ae 0x652071c39d0056 0x71c39641098226 0x1cb2087c0030746) (w 0x43c1d18497126a 0x44e1dd81ce821f 0x47e0ae811d065a 0x526057813103a9)) (q (w 0x47e087811f0776 0xccc01982b5054d 0x11f40b18165042a 0x125c4b181bd0946) (w 0xc08f810f074a 0x90408681948067 0x54c0aa80fd094e 0x1224064414d815e))))))))) (q (q (q (q (q (q (q (w 0x1cc4282831d087e 0x1afc0d087dd07de 0x4fc08187470966 0x4ac11882710eee) (w 0xa1413f88c108e6 0x54c0aa814d001a 0x124027811f0156 0xe94019804105b2)) (q (w 0x752019c003021e 0xcc08e82230426 0x43411440338006 0x13c024892f032a) (w 0x3f4251818d004a 0x5ec10b8479015e 0x47c01981c7038a 0x554001810f074a))) (q (q (w 0xa340a4402582a6 0x26ec015812d01c6 0x49c198847d02f6 0x13b2012c025073a) (w 0xe74093806b006e 0x1dc24e40338156 0x7b405082090176 0x45c23985810c1e)) (q (w 0xe740a981550066 0xeec079403381da 0x13e0e9821e8083 0x23a2035c15d0776) (w 0x17340ea802d0476 0x78c09b83cf0372 0x7ac1f783e10462 0x3b424b83090f6e)))) (q (q (q (w 0x1ac0178217009e 0x88c012803307a2 0x78a017c15d023a 0x5740178335055a) (w 0x1f4017c033004a 0x16c22e83ba8143 0x2ba02dc13103da 0x3260ea802f03da)) (q (w 0x784118817d06ed 0x17c01680af0456 0x58c00580fb0b9a 0x324103820902be) (w 0xbc07683a5000e 0x9401983d103aa 0x16e0e5805a8017 0x17e01989210015))) (q (q (w 0x40429780b90bf1 0x42c01680f70eee 0xc0c2e683ef0222 0x17c213805d01ca) (w 0xcd41c680730522 0x125c23c843f030e 0x9ac0e580a1063a 0xcc1e8800b00b6)) (q (w 0x3b401781d5004a 0x1cb2012c15302aa 0x2c1d1802507aa 0x2484057400b8066) (w 0x54c49d81a101b6 0x2e005802f0066 0x752012c46d0a7d 0xbe230802d8016))))) (q (q (q (q (w 0x1ea025c04b0211 0x16e0ff825104aa 0x240c11880a903f1 0x198a02ec1ed03d2) (w 0x5e406d405f814a 0x7ec383407388fa 0x11a4235811703b2 0x2401c82528143)) (q (w 0xe603084988013 0xaa052c0c50439 0x340b6402b873a 0x3260938750818b) (w 0x34c0a1801706a5 0x1a82069c2bb073e 0x15a438e875b0782 0x2a400685ff0c2e))) (q (q (w 0x1b642e680310196 0x4408b8469073e 0x17f2018c39f05aa 0x24fc08b82631156) (w 0x1152065c1170886 0x341cf82d50022 0x105c01385cc81c7 0xdf407182e10572)) (q (w 0xb5400882bb069e 0x4401340e5873e 0x822013c5cd05aa 0x124013841301f2) (w 0x134009837d01ca 0xaec1a7835301c6 0x32a009c0d3073e 0x4c16a8011001a)))) (q (q (q (w 0x75401880d3073e 0xe64274868c8027 0x7243fe88b2804f 0x8c403f403183a2) (w 0x126006862103da 0x7b40e180bb0411 0x1732024c049009b 0x8bc0be818b06ee)) (q (w 0x57c388823101a2 0x72c06d81c3009a 0x18840f680490b26 0xe641014049801a) (w 0xeec098407f873a 0x2940c480468197 0xe6400680cb0056 0x10fc05840cb80fe))) (q (q (w 0x138c23487068163 0x66c0d1822c81a7 0x3960db85cc81c7 0x152c18e80430649) (w 0x152c0c88915049a 0x3ce1cf89188087 0x14ec01f800d006d 0x15242a380250a8e)) (q (w 0x101a012c0430a96 0x3cc2a580250746 0xfe0c185cc804b 0x240c06b80d9029d) (w 0x12cc04a404383da 0x9d4122823509ce 0xe942c0800700b6 0x2a4006860f0c52)))))) (q (q (q (q (q (w 0x1cc0e885a91206 0x64408b847303da 0x196c18e832502ba 0x82204ac0250646) (w 0x16a448180950222 0x11cc0f6807303a2 0xc940128323022e 0x70c0214095863a)) (q (w 0x1cc2d480950087 0x11cc08b862903a2 0x94192831d0646 0x1974234805e804b) (w 0x18bc0214025804a 0x1ce06f847a80bf 0x256065805b0055 0x11cc08b8629001a))) (q (q (w 0x1fc01240d78732 0x1ec216890281e7 0x7440f681310056 0xe64019800d0196) (w 0xcc26a80d68197 0x1a9c07980cb0732 0x1c0a012c025063a 0x2fa019c23900f2)) (q (w 0x16c2b0407984aa 0x19741d2861d000e 0x9432d800b01ae 0x45c23980ff0d4e) (w 0x6cc2e640bf8c52 0x2440f0817d0466 0x11c06d820902be 0x11cc08b81ed01fe)))) (q (q (q (w 0x45c31480bf0086 0x1dc107404388e6 0x10e23981170086 0x3a2023c0310d4d) (w 0x246353811d03e6 0x3fc023807b015e 0x3fc10186a70016 0x45403288b2817f)) (q (w 0xea4337406582ba 0x1940248777006e 0x2a43e386bf0a0a 0x1c03d805b1206) (w 0x3fc01283a5008e 0x86c353800b0086 0x2fc098828d03da 0x2fc098828d012a))) (q (q (w 0x3a005c6a70016 0x21441e88341055a 0x1a9c07581d10392 0x41c478400f8732) (w 0xe7c02086830c9e 0x1a9c08e82230732 0x4f409183ba8083 0x10400780e90686)) (q (w 0x3e3538497023a 0x11e409c82ad0045 0x74407381c907a2 0xe6435389d30c6a) (w 0x10c01985fe8047 0x11a40078027016e 0x23c2019c00b0086 0x36c0bb8179084e))))) (q (q (q (q (w 0x125c01186830c9e 0x8e2348399073e 0x1afc282883b04c5 0x240c05480cd0f8e) (w 0xcc0f6802300be 0x2c1cc800f004e 0x7540218469004a 0x229c04e80728017)) (q (w 0x20c0f281d70776 0xce40588484801f 0x9e005893e8047 0x45c234885b0bfd) (w 0xd6c187850700ba 0xc403d802500fa 0x8a019c6a7005a 0xac411c84fb0e62))) (q (q (w 0x193c2ff85050a0e 0x1f4234835b061e 0x20409883bb047e 0x3d401280330776) (w 0x1ec0058091016e 0xe74353802d0062 0x9c1ce8071004e 0x8c1d0893e8047)) (q (w 0x2c0a081d50016 0x4a42a3400b81da 0xb643ce400b8016 0x3a405740238ef2) (w 0x1ec08b840306aa 0x1a9c3908031005a 0x754055811700de 0xc40ea4025927e)))) (q (q (q (w 0x72c0b740278d4e 0x75408b800b0dba 0xb4013808b02b6 0x1a9c0058003004a) (w 0x9601283a30e5a 0x5c06e80530039 0x37c45380e100ce 0x56411380830776)) (q (w 0x8c1dd401782aa 0x60c24b813102c2 0x68c45d80dc8047 0x8c00e801b01c6) (w 0x5c24b807b0306 0x8740678146802f 0x2c09881ed041a 0xeec02584a28037))) (q (q (w 0x5c1d2401d851a 0x5e012800b0006 0x5c022801b03a9 0xb4007807b0306) (w 0x2c00184970d4e 0x94424f400f804a 0x75200bc2270106 0x3c00b807b0046)) (q (w 0xe940058003004a 0x6c11b802e8037 0x6e0058003004a 0x540c9806d03b9) (w 0x8e03c807a802b 0x34a013c0870015 0xb400e8027002a 0x48406080450046))))))) (q (q (q (q (q (q (w 0x125c00780170036 0x3e012800b0006 0x3c08b839f0079 0x87200ac11700de) (w 0x51c04981a9068e 0x7b40cc820d0ee2 0xe007800b0006 0xe7c17485d900b2)) (q (w 0x25c00a8003001e 0xe00a800308e6 0x63c042400f80fe 0x7b4052828d0776) (w 0xc1cc800b0262 0x3c001802b03aa 0x2e44f800381da 0x1fca007c00312c1))) (q (q (w 0x3c2e640158006 0x5e0018498801f 0x57200dc0030f5d 0x4bc341401d809e) (w 0x961fa81b48047 0x8c174812f0c9d 0x9e00183b08047 0xae0ed80690159)) (q (w 0x462016c0031019 0xc08d402f8006 0xce00180508063 0x4201ec0030585) (w 0xc01c40118006 0xe60b485cc8007 0x1062020c1ab00a9 0x105c2e640438356)))) (q (q (q (w 0x11e0d587e2808b 0xf2005c00b0b99 0x6642e6403d8356 0x13e0d580a28097) (w 0x186a028c4330b99 0x494019405381da 0x9611280248067 0x76c01581f505a1)) (q (w 0x11602280168057 0x17ac35383bb0055 0x542f38a1900ea 0x1d407685d10ba6) (w 0x15600d802b808a 0x4c0fd80a109c5 0xeec3538055000e 0xbbc02b4059802a))) (q (q (w 0x11400a80590dd2 0x11402c86e90652 0x45202bc8c1002a 0x26a02dc1970296) (w 0x4c02d8147028a 0x16e08e8223000e 0x16c08e80f10225 0x5402b80af00bb)) (q (w 0x15602c86a700aa 0x15200ec05b0039 0x7435340558036 0x8e404c842e803b) (w 0x8fc03e80ab08d2 0x27c009811711d2 0x1c02280ed0e42 0xeec015801d0d4e))))) (q (q (q (q (w 0xac0e58053002a 0x2003c01b00aa 0xddc2b482c706d6 0x604019823b0172) (w 0x18d430b83f10472 0x23a4234807d0bfe 0xac02e8117047e 0x11403a80ed002a)) (q (w 0x1c02a86a708de 0xdc406240018036 0x45c2348358800f 0x5607684548027) (w 0x45c1188469003d 0x3b408e81eb0a66 0x4a00dc6a706e6 0xd402040138002))) (q (q (w 0x1f840d3802f009e 0x7609283730186 0x8a005c00b0025 0x5d4013401f8002) (w 0x32408b80af08d2 0x1a9c00f8331002a 0x1e2403e40238026 0x1afc27285ff0036)) (q (w 0x11a430b854f0b76 0x3b408b8023003e 0x3b435380c70266 0x1aa00dc023003e) (w 0x7c00d80af004a 0x6e49f86a70026 0x6446a81cd043d 0x4d4076811d002e)))) (q (q (q (w 0x75400986a7005a 0x54371823e8033 0x235400380210e42 0xcc01680ed12e6) (w 0x6c0ea800b003e 0x15a2003c0130d4e 0x193c33a86a1016a 0x403e8721025e)) (q (w 0x1c00c800b005a 0x1a9c00d801f0066 0x86c000c4630026 0x2e06c8000800f) (w 0x2009c0d50001 0x7b4000401581a2 0x6e01f80008033 0x200fc2570001))) (q (q (w 0x6ec0004021835a 0x9605980008047 0x2013c1d70001 0x584000402b83be) (w 0xd606d8000805f 0x201fc20f0001 0x8740004041833e 0x14e22e8000808b)) (q (w 0x202ac0bd0001 0x3bc000403d807a 0x1e003803680af 0x2008c0110001) (w 0x2ec00040378096 0x1663e980008097 0x202dc0610001 0x23dc000405d8262)))))) (q (q (q (q (q (w 0x146028800080bf 0x2030c0630001 0x240004063814a 0xe00180008013) (w 0x2024c0490001 0x7c0044001809a 0xe44b680e48013 0x14200fc14f0346)) (q (w 0x17200dc01b00c2 0xc00d40398776 0x754022800383aa 0x7e00f802e8037) (w 0x9cc00f803700b9 0x9c0ed806303fa 0x3c1dd800d005e 0xc0ea86a70036))) (q (q (w 0xc00c81d48007 0x41403b803e8007 0x3e1dd8024801b 0xc0d8815f0069) (w 0x75400684b7099a 0x57200fc93f0037 0x47411288470052 0x17c046803e804f)) (q (w 0x4c02040298032 0x9c46a805700ba 0x6439c82190066 0x7c1f689010422) (w 0x15409d8030804f 0x840ce803b008e 0x4c014805f00b2 0x75400c801f0006)))) (q (q (q (w 0xc601f81d48043 0x8c400a89e30089 0xc4047804b0f42 0x754013801f00ba) (w 0x13a00ac0210006 0xfc002803b0a32 0x4c014805f00b2 0x16c015805d004a)) (q (w 0xc01680170776 0x160ea8019003e 0x8c01781670011 0x80402e808f07ca) (w 0x16c00c80530052 0x75400f80170086 0x1e8410440098006 0x64029802900ba))) (q (q (w 0xddc0af87728043 0x674118801d04e6 0x17c02c803d02fa 0xe401080030032) (w 0x9c00f80090042 0x102004c01503aa 0x15c02e801302e6 0x7c002801711aa)) (q (w 0x2400a81d50032 0xb5400881d4800b 0x862002c0ed000a 0x8c11880770e06) (w 0x6c40be815f005e 0x3425b84cd035e 0x252c001801105aa 0x260ea8011005a))))) (q (q (w 0xe11889e30005 0x11400580070b05 0x42c080490006 0x14104800f014e) (w 0x1cec2bd80090032 0xfa000c1d50036 0x1400081d50112 0x46301da)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h92 h95 h107 h115 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577123 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1349,Z2794,Z4060⟩,⟨Z530,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3198 u61 61) u64 64),Z4134⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z2145 98),Z3741,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1038,Z2368,(R Z3970 u107 107),Z1038⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1471 u31 31) u61 61),(R (R Z2906 u104 104) u128 128),Z4078⟩,⟨(R Z614 u92 92),(R u98 (R Z1745 u66 66) 98),Z3328,(R Z4153 u115 115)⟩,⟨Z804,Z2229,Z3832,Z804⟩,⟨(R u82 Z1109 82),(R u127 Z2424 127),Z3992,(R u82 Z1109 82)⟩⟩,⟨⟨Z293,Z1514,Z2966,Z4101⟩,⟨Z647,Z1900,Z3493,Z647⟩,⟨(R u82 (R u65 Z859 65) 82),Z2303,Z3924,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1210,(R u34 (R u18 Z2560 18) 34),Z4015,Z1210⟩⟩,⟨⟨(R u65 Z446 65),Z1541,(R u63 (R u59 Z3025 59) 63),(R Z4117 u107 107)⟩,⟨Z670,(R Z2008 u104 104),Z3602,Z670⟩,⟨Z941,Z2341,(R Z3950 u107 107),Z941⟩,⟨Z1273,Z2733,Z4042,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2804,Z4064⟩,⟨Z544,(R u98 (R u65 Z1692 65) 98),(R Z3203 u64 64),Z4138⟩,⟨Z755,(R u98 Z2154 98),Z3762,Z755⟩,⟨Z1058,Z2374,(R Z3975 u115 115),Z1058⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1495 u95 95) u125 125),(R (R Z2911 u104 104) u128 128),(R Z4082 u107 107)⟩,⟨Z618,(R u98 Z1827 98),Z3341,(R Z4157 u115 115)⟩,⟨Z813,Z2242,Z3866,Z813⟩,⟨Z1126,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3996 u107 107),Z1126⟩⟩,⟨⟨Z342,Z1527,Z2995,Z4105⟩,⟨Z652,(R u40 (R u34 Z1917 34) 40),Z3536,Z652⟩,⟨(R u18 Z894 18),Z2317,Z3930,(R u18 Z894 18)⟩,⟨Z1217,(R u98 (R u82 Z2586 82) 98),(R Z4023 u107 107),Z1217⟩⟩,⟨⟨(R u65 Z452 65),Z1547,(R u63 (R u59 Z3035 59) 63),(R Z4121 u107 107)⟩,⟨Z698,(R u40 (R u8 Z2020 8) 40),Z3617,Z698⟩,⟨Z960,Z2345,(R Z3955 u115 115),Z960⟩,⟨Z1282,(R Z2748 u125 125),Z4048,Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1399,(R u127 Z2841 127),Z4069⟩,⟨(R Z560 u107 107),(R u98 Z1730 98),(R (R Z3225 u125 125) u128 128),(R Z4142 u115 115)⟩,⟨Z763,(R u98 Z2163 98),Z3794,Z763⟩,⟨Z1070,Z2378,Z3979,Z1070⟩⟩,⟨⟨(R u65 Z231 65),Z1500,Z2948,Z4090⟩,⟨Z622,Z1866,Z3460,Z4161⟩,⟨Z822,Z2268,Z3875,Z822⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2482 u104 104) u128 128),Z4004,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z346,Z1532,Z3004,Z4109⟩,⟨Z658,(R u98 Z1948 98),Z3543,Z658⟩,⟨(R u82 Z903 82),(R Z2327 u125 125),Z3936,(R u82 Z903 82)⟩,⟨(R Z1231 u72 72),(R Z2671 u36 36),Z4034,(R Z1231 u72 72)⟩⟩,⟨⟨Z498,Z1551,(R u59 Z3074 59),Z4125⟩,⟨Z716,Z2064,Z3633,Z716⟩,⟨(R u18 Z972 18),Z2358,Z3960,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),Z2755,Z4052,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1418,(R Z2855 u115 115),Z4074⟩,⟨Z595,(R u98 Z1736 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4149⟩,⟨(R Z773 u95 95),(R u59 Z2186 59),Z3823,(R Z773 u95 95)⟩,⟨(R u18 Z1081 18),(R u127 Z2411 127),Z3984,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1504,(R (R Z2961 u123 123) u125 125),Z4096⟩,⟨Z631,Z1892,Z3465,Z4165⟩,⟨(R Z828 u72 72),(R (R Z2297 u47 47) u61 61),Z3918,(R Z828 u72 72)⟩,⟨(R Z1177 u95 95),Z2499,Z4011,(R Z1177 u95 95)⟩⟩,⟨⟨(R Z351 u72 72),Z1536,Z3017,Z4113⟩,⟨Z664,Z1999,Z3591,Z664⟩,⟨(R u82 Z910 82),Z2331,Z3944,(R u82 Z910 82)⟩,⟨Z1259,(R Z2696 u115 115),Z4038,Z1259⟩⟩,⟨⟨Z519,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4129⟩,⟨Z721,Z2109,Z3719,Z721⟩,⟨(R u82 Z1000 82),Z2363,Z3965,(R u82 Z1000 82)⟩,⟨(R u82 Z1323 82),Z2783,Z4056,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u59 Z1350 59),Z2795,Z4061⟩,⟨Z531,(R (R Z1656 u95 95) u128 128),(R (R Z3199 u61 61) u64 64),(R Z4135 u115 115)⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z2148 98),Z3756,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨Z1051,Z2369,Z3971,Z1051⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1473 u31 31) u61 61),(R Z2907 u128 128),Z4079⟩,⟨(R (R Z615 u68 68) u92 92),Z1746,Z3335,(R Z4154 u115 115)⟩,⟨Z806,Z2230,Z3848,Z806⟩,⟨(R u82 Z1113 82),(R u127 Z2428 127),Z3993,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1515,Z2989,Z4102⟩,⟨Z648,Z1901,Z3495,Z648⟩,⟨(R u82 (R u65 Z862 65) 82),Z2304,Z3927,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,(R u34 (R u18 Z2561 18) 34),Z4016,Z1212⟩⟩,⟨⟨(R u65 Z447 65),Z1542,(R u63 (R u59 Z3029 59) 63),(R (R Z4118 u107 107) u115 115)⟩,⟨Z671,(R Z2009 u104 104),Z3613,Z671⟩,⟨Z948,Z2342,Z3951,Z948⟩,⟨Z1274,Z2736,Z4043,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2805,Z4066⟩,⟨Z546,(R u98 (R u65 Z1694 65) 98),Z3221,Z4139⟩,⟨Z757,(R u98 Z2157 98),Z3763,Z757⟩,⟨Z1063,Z2375,Z3976,Z1063⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1496 u95 95) u125 125),Z2912,Z4083⟩,⟨Z619,(R u98 Z1828 98),Z3352,Z4158⟩,⟨Z815,Z2261,Z3868,Z815⟩,⟨Z1129,Z2462,Z3997,Z1129⟩⟩,⟨⟨Z343,Z1528,Z2997,Z4106⟩,⟨Z653,(R u98 Z1936 98),Z3538,Z653⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2323 u125 125),Z3931,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1223,(R u98 (R u82 Z2587 82) 98),Z4025,Z1223⟩⟩,⟨⟨Z460,Z1548,(R u63 (R u59 Z3036 59) 63),(R Z4122 u107 107)⟩,⟨Z701,(R u40 (R u8 Z2021 8) 40),Z3618,Z701⟩,⟨(R Z966 u115 115),Z2348,Z3956,(R Z966 u115 115)⟩,⟨Z1286,(R Z2750 u125 125),Z4049,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1401,(R u127 Z2846 127),Z4070⟩,⟨Z565,(R u98 Z1731 98),(R (R Z3226 u125 125) u128 128),Z4144⟩,⟨Z765,(R u59 Z2173 59),Z3803,Z765⟩,⟨Z1072,Z2379,Z3980,Z1072⟩⟩,⟨⟨(R u65 Z232 65),Z1501,Z2958,(R Z4091 u115 115)⟩,⟨Z625,Z1880,Z3462,Z4162⟩,⟨(R Z824 u72 72),Z2269,Z3878,(R Z824 u72 72)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2485 u104 104) u128 128),(R Z4006 u115 115),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨(R Z348 u72 72),Z1533,Z3013,Z4110⟩,⟨Z659,(R u98 Z1950 98),Z3561,Z659⟩,⟨(R u82 Z906 82),(R Z2328 u125 125),Z3938,(R u82 Z906 82)⟩,⟨(R Z1232 u72 72),Z2690,Z4035,(R Z1232 u72 72)⟩⟩,⟨⟨(R Z509 u66 66),Z1552,(R u59 Z3075 59),Z4126⟩,⟨Z718,Z2065,Z3639,Z718⟩,⟨(R u18 Z974 18),Z2359,Z3962,(R u18 Z974 18)⟩,⟨(R u18 Z1306 18),Z2776,Z4053,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1447,Z2859,Z4075⟩,⟨Z598,(R u98 Z1739 98),Z3317,Z4150⟩,⟨(R Z774 u95 95),(R Z2192 u47 47),Z3827,(R Z774 u95 95)⟩,⟨(R u82 Z1103 82),(R u127 Z2416 127),Z3985,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1510,(R Z2962 u123 123),Z4098⟩,⟨Z632,Z1893,Z3467,Z4166⟩,⟨(R Z829 u72 72),(R (R Z2299 u47 47) u61 61),Z3919,(R Z829 u72 72)⟩,⟨(R Z1179 u95 95),(R Z2537 u115 115),Z4012,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z434 65),Z1538,(R u63 (R u59 Z3019 59) 63),(R Z4114 u107 107)⟩,⟨Z665,(R Z2005 u104 104),Z3594,Z665⟩,⟨(R u82 Z914 82),Z2332,Z3945,(R u82 Z914 82)⟩,⟨Z1262,(R (R Z2724 u55 55) u61 61),(R Z4039 u107 107),Z1262⟩⟩,⟨⟨Z524,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4130⟩,⟨Z722,(R Z2112 u107 107),Z3733,Z722⟩,⟨(R u82 Z1009 82),Z2364,Z3966,(R u82 Z1009 82)⟩,⟨(R u82 Z1331 82),Z2787,Z4057,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,Z2799,Z4062⟩,⟨Z541,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R Z3200 u61 61) u64 64),Z4136⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z2151 98),Z3758,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨Z1052,Z2370,Z3972,Z1052⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1478,(R (R Z2909 u104 104) u128 128),Z4080⟩,⟨(R (R Z616 u68 68) u92 92),Z1779,Z3337,(R Z4155 u115 115)⟩,⟨Z807,Z2233,Z3849,Z807⟩,⟨(R u82 Z1115 82),(R Z2430 u107 107),Z3994,(R u82 Z1115 82)⟩⟩,⟨⟨Z340,Z1516,Z2992,(R Z4103 u107 107)⟩,⟨Z650,Z1903,Z3496,Z650⟩,⟨(R u82 (R u65 Z864 65) 82),Z2306,Z3928,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1213,(R u98 (R u82 Z2577 82) 98),Z4021,Z1213⟩⟩,⟨⟨(R u65 Z449 65),Z1545,(R u63 (R u59 Z3030 59) 63),(R Z4119 u107 107)⟩,⟨(R Z694 u16 16),Z2010,Z3614,(R Z694 u16 16)⟩,⟨Z949,Z2343,Z3952,Z949⟩,⟨Z1277,Z2739,(R Z4044 u115 115),Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1393 u95 95) u123 123),(R u127 Z2834 127),Z4067⟩,⟨Z550,(R u98 (R u65 Z1695 65) 98),Z3222,Z4140⟩,⟨Z759,(R u98 Z2160 98),Z3764,Z759⟩,⟨Z1064,Z2376,Z3977,Z1064⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1497 u95 95) u125 125),Z2922,Z4084⟩,⟨Z620,(R u98 Z1839 98),Z3452,Z4159⟩,⟨Z816,Z2265,Z3873,Z816⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2468,Z3998,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z344,Z1529,Z2998,Z4107⟩,⟨Z654,(R u98 Z1937 98),Z3540,Z654⟩,⟨(R u82 Z901 82),(R Z2325 u125 125),Z3933,(R u82 Z901 82)⟩,⟨Z1226,(R u59 Z2603 59),(R Z4028 u115 115),Z1226⟩⟩,⟨⟨Z486,Z1549,(R u63 (R u59 Z3037 59) 63),(R Z4123 u107 107)⟩,⟨Z710,(R u40 (R u8 Z2026 8) 40),Z3619,Z710⟩,⟨(R Z967 u115 115),Z2356,Z3958,(R Z967 u115 115)⟩,⟨(R u18 Z1297 18),(R Z2752 u125 125),Z4050,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1407,(R u127 Z2847 127),Z4072⟩,⟨Z575,(R u98 Z1732 98),(R (R Z3227 u125 125) u128 128),Z4147⟩,⟨Z768,(R u59 Z2180 59),Z3809,Z768⟩,⟨Z1074,Z2380,Z3982,Z1074⟩⟩,⟨⟨(R u65 Z233 65),Z1502,(R (R Z2959 u123 123) u125 125),(R Z4092 u115 115)⟩,⟨Z628,Z1881,Z3463,Z4163⟩,⟨(R Z825 u72 72),(R Z2271 u107 107),Z3879,(R Z825 u72 72)⟩,⟨Z1156,(R (R Z2486 u104 104) u128 128),Z4008,Z1156⟩⟩,⟨⟨(R Z349 u72 72),Z1534,Z3015,Z4111⟩,⟨Z660,Z1958,Z3582,Z660⟩,⟨(R u82 Z907 82),Z2329,Z3939,(R u82 Z907 82)⟩,⟨(R Z1233 u72 72),Z2691,Z4036,(R Z1233 u72 72)⟩⟩,⟨⟨(R Z510 u66 66),Z1606,(R u59 Z3081 59),(R Z4127 u115 115)⟩,⟨Z719,Z2076,Z3641,Z719⟩,⟨(R u18 (R u4 Z984 4) 18),Z2361,Z3963,(R u18 (R u4 Z984 4) 18)⟩,⟨(R u82 Z1319 82),Z2781,(R Z4054 u107 107),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1469 u31 31) u61 61),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4076⟩,⟨Z604,(R u98 Z1740 98),Z3319,Z4151⟩,⟨(R Z775 u95 95),Z2223,Z3829,(R Z775 u95 95)⟩,⟨(R u82 Z1107 82),(R u127 Z2418 127),Z3986,(R u82 Z1107 82)⟩⟩,⟨⟨Z244,Z1512,(R (R Z2964 u123 123) u125 125),Z4099⟩,⟨Z633,Z1894,Z3488,Z4167⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2300 u47 47) u61 61),Z3921,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1180 u95 95),(R Z2538 u115 115),Z4013,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z440 65),Z1539,(R u63 (R u59 Z3023 59) 63),(R Z4115 u107 107)⟩,⟨Z666,(R Z2006 u104 104),Z3595,Z666⟩,⟨(R u82 (R Z916 u66 66) 82),Z2333,Z3946,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1265,(R (R Z2726 u55 55) u61 61),Z4040,Z1265⟩⟩,⟨⟨Z525,Z1646,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4131⟩,⟨Z723,(R Z2114 u107 107),Z3735,Z723⟩,⟨Z1023,Z2365,Z3968,Z1023⟩,⟨(R u82 Z1332 82),Z2788,Z4058,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2802,Z4063⟩,⟨Z543,(R u98 (R u65 Z1689 65) 98),(R (R Z3201 u61 61) u64 64),Z4137⟩,⟨Z754,(R u98 Z2152 98),Z3759,Z754⟩,⟨Z1053,Z2371,Z3974,Z1053⟩⟩,⟨⟨Z194,(R Z1494 u95 95),(R (R Z2910 u104 104) u128 128),(R Z4081 u107 107)⟩,⟨(R (R Z617 u68 68) u92 92),(R (R Z1796 u107 107) u115 115),Z3339,(R Z4156 u115 115)⟩,⟨Z809,Z2235,Z3861,Z809⟩,⟨(R u82 Z1120 82),Z2435,(R Z3995 u107 107),(R u82 Z1120 82)⟩⟩,⟨⟨Z341,Z1525,Z2994,Z4104⟩,⟨Z651,(R u40 (R u34 Z1916 34) 40),Z3498,Z651⟩,⟨(R u82 (R u65 Z866 65) 82),Z2315,(R Z3929 u107 107),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1215,(R u98 (R u82 Z2583 82) 98),Z4022,Z1215⟩⟩,⟨⟨(R u65 Z450 65),Z1546,(R u63 (R u59 Z3031 59) 63),(R Z4120 u107 107)⟩,⟨(R (R Z695 u6 6) u16 16),(R u40 Z2019 40),Z3615,(R (R Z695 u6 6) u16 16)⟩,⟨Z951,Z2344,Z3954,Z951⟩,⟨Z1280,(R Z2747 u125 125),Z4045,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1395,(R u127 Z2840 127),(R Z4068 u107 107)⟩,⟨Z555,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z3224 u125 125) u128 128),(R Z4141 u115 115)⟩,⟨Z761,(R u98 Z2161 98),Z3793,Z761⟩,⟨Z1069,Z2377,Z3978,Z1069⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1499 u95 95) u125 125),Z2947,Z4086⟩,⟨Z621,Z1852,Z3456,Z4160⟩,⟨Z819,Z2266,Z3874,Z819⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2474,Z4000,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z345,Z1530,Z3003,(R Z4108 u115 115)⟩,⟨Z656,(R u98 Z1938 98),Z3542,Z656⟩,⟨(R u82 Z902 82),(R Z2326 u125 125),(R Z3934 u115 115),(R u82 Z902 82)⟩,⟨(R Z1229 u72 72),Z2647,Z4033,(R Z1229 u72 72)⟩⟩,⟨⟨Z497,Z1550,Z3071,Z4124⟩,⟨Z713,(R u40 (R u8 Z2031 8) 40),Z3632,Z713⟩,⟨Z970,Z2357,Z3959,Z970⟩,⟨(R u18 Z1299 18),Z2753,Z4051,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1412,(R u127 Z2852 127),(R Z4073 u115 115)⟩,⟨Z592,(R u98 Z1735 98),(R u127 Z3260 127),Z4148⟩,⟨(R Z771 u95 95),(R u59 Z2184 59),Z3816,(R Z771 u95 95)⟩,⟨Z1075,Z2381,Z3983,Z1075⟩⟩,⟨⟨(R u65 Z237 65),Z1503,(R (R Z2960 u123 123) u125 125),Z4094⟩,⟨Z630,Z1886,Z3464,Z4164⟩,⟨(R Z827 u72 72),Z2276,Z3881,(R Z827 u72 72)⟩,⟨(R Z1176 u95 95),(R (R Z2487 u104 104) u128 128),Z4010,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z350 u72 72),Z1535,Z3016,Z4112⟩,⟨Z663,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3589,Z663⟩,⟨(R u82 Z909 82),Z2330,Z3940,(R u82 Z909 82)⟩,⟨Z1235,Z2693,Z4037,Z1235⟩⟩,⟨⟨Z512,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z3118 u123 123) u128 128),Z4128⟩,⟨Z720,Z2096,Z3684,Z720⟩,⟨(R u82 Z997 82),Z2362,Z3964,(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),Z2782,Z4055,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1470 u31 31) u61 61),Z2898,Z4077⟩,⟨(R (R Z612 u68 68) u92 92),(R u98 Z1742 98),Z3327,Z4152⟩,⟨(R Z776 u95 95),Z2224,Z3830,(R Z776 u95 95)⟩,⟨(R u82 Z1108 82),(R u127 Z2422 127),Z3988,(R u82 Z1108 82)⟩⟩,⟨⟨Z282,Z1513,Z2965,Z4100⟩,⟨Z634,Z1898,Z3489,Z634⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2302 u47 47) u61 61),Z3923,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1181 u95 95),(R u34 (R u18 Z2557 18) 34),Z4014,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),Z1540,(R u63 (R u59 Z3024 59) 63),(R Z4116 u107 107)⟩,⟨Z669,(R Z2007 u104 104),Z3596,Z669⟩,⟨Z917,Z2339,Z3949,Z917⟩,⟨Z1268,Z2729,Z4041,Z1268⟩⟩,⟨⟨Z529,(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3123 u92 92) u128 128),Z4132⟩,⟨Z724,(R u34 Z2131 34),Z3739,Z724⟩,⟨Z1027,Z2367,Z3969,Z1027⟩,⟨Z1341,Z2793,(R Z4059 u115 115),Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
