import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2081339 : Store4 := (node (node (node (node (node (lf 90119) (lf 62125695688749) (lf 1558296054712647706) (lf 3408241)) (node (lf 43433863553039) (lf 1414163272302936090) (lf 15839346858) (lf 119857237147676)) (node (lf 119307280507017) (lf 7047094345) (lf 16712106216) (lf 119859250413626)) (node (lf 106113677861009) (lf 63228026183699) (lf 3359023) (lf 106113677861009))) (node (node (lf 4764917767) (lf 131954281685166) (lf 53332555767837) (lf 3391869)) (node (lf 7674566190327676371080) (lf 12953559227) (lf 1657386792259289136) (lf 786462)) (node (lf 50029859659787) (lf 12175202411205714526218) (lf 3162371) (lf 138551351017536)) (node (lf 10846928731713944436742) (lf 14564368595) (lf 3408193) (lf 10846928731713944436742))) (node (node (lf 110511187435657) (lf 1548467) (lf 1794263) (lf 119856431841296)) (node (lf 1243039678253408274) (lf 1441187618644951072) (lf 133605831098546) (lf 16241279011)) (node (lf 6936696433977169445004) (lf 14027432139) (lf 3293453) (lf 16912449614)) (node (lf 32438747488267) (lf 14564384919) (lf 3359055) (lf 32438747488267))) (node (node (lf 11476787339) (lf 12282380438) (lf 15571108038) (lf 119856968712216)) (node (lf 118207768879251) (lf 1679561) (lf 991347) (lf 102266795671606)) (node (lf 18144022437905) (lf 53331750412361) (lf 3408159) (lf 16241279072)) (node (lf 1433647) (lf 53332287234073) (lf 3408225) (lf 1433647)))) (node (node (node (lf 9518817198302440800262) (lf 62126769446959) (lf 14832853195) (lf 3539313)) (node (lf 43432789794823) (lf 103366643826842) (lf 13429734148748914294828) (lf 133051376877596)) (node (lf 972861642219094152) (lf 99135754527527676485877768) (lf 2072701) (lf 133053390143546)) (node (lf 352291) (lf 133605361377491) (lf 3522863) (lf 352291))) (node (node (lf 13355786375) (lf 32439284424723) (lf 105181121517887267174711324) (lf 3383707)) (node (lf 1543675923) (lf 16980091067) (lf 132506990543024) (lf 16643981342)) (node (lf 102814874558603) (lf 14698504331) (lf 3293443) (lf 786499)) (node (lf 12282290311) (lf 16443449557) (lf 3547567) (lf 12282290311))) (node (node (lf 2885787659) (lf 2007229) (lf 1585320401323098144) (lf 133050571571216)) (node (lf 1237015) (lf 106115489988768) (lf 13724918087124272316500) (lf 102266258800686)) (node (lf 8117414157133615890572) (lf 14832771277) (lf 3522833) (lf 131955757547606)) (node (lf 12550791339) (lf 118211661586583) (lf 3539279) (lf 12550791339))) (node (node (lf 13624500363) (lf 35737953558553) (lf 1908841) (lf 133051108442136)) (node (lf 118209782145171) (lf 1630279) (lf 942135) (lf 117659958689846)) (node (lf 53328528793617) (lf 62128917192781) (lf 3522847) (lf 16241279077)) (node (lf 1360113478899417102) (lf 119311441764505) (lf 3514795) (lf 1360113478899417102)))) (node (node (node (lf 9799024774) (lf 62125695672337) (lf 990912328639266970) (lf 3252619)) (node (lf 79174434898054) (lf 35738222026797) (lf 16980484301) (lf 11677319198)) (node (lf 17044376608787) (lf 13490512009) (lf 1711436585126035516) (lf 12885540928)) (node (lf 368681) (lf 1089988771796639890) (lf 3391803) (lf 368681))) (node (node (lf 11208417415) (lf 12282388627) (lf 121510733389981) (lf 9663963152)) (node (lf 82814444134824463330082835) (lf 139101174472861) (lf 7852679219) (lf 12482723875)) (node (lf 120409073868939) (lf 6241755211) (lf 3514795) (lf 16912449603)) (node (lf 7046766631) (lf 1761367) (lf 3260741) (lf 7046766631))) (node (node (lf 2885902347) (lf 3825655859) (lf 1990883) (lf 10200793112)) (node (lf 47830836387863) (lf 680003) (lf 16712114419) (lf 117659421818926)) (node (lf 1288047087694594062) (lf 14832738445) (lf 3211543) (lf 14630518874)) (node (lf 4094009387) (lf 53332287348821) (lf 3277145) (lf 4094009387))) (node (node (lf 9887797121271134789642) (lf 66524816023593) (lf 16175145161) (lf 10469269532)) (node (lf 48929945346057) (lf 13490512007) (lf 8121131097) (lf 131953610063926)) (node (lf 53328528777233) (lf 101553901283135817486237712) (lf 3260709) (lf 136355548954736)) (node (lf 97318524510351) (lf 136903761928345) (lf 3211625) (lf 97318524510351)))) (node (node (node (lf 4764803079) (lf 132504104607919) (lf 68725987057755) (lf 3449251)) (node (lf 82209907356971112272592904) (lf 35738221912093) (lf 1657386792527921232) (lf 548894)) (node (lf 50031738724379) (lf 15638012041) (lf 139104597409980) (lf 12885729344)) (node (lf 1368103) (lf 6241853525) (lf 3277117) (lf 1368103))) (node (node (lf 22541666164743) (lf 102816619585683) (lf 1135028616763703500) (lf 105562780467216)) (node (lf 12013756563) (lf 35738222010417) (lf 133605898215603) (lf 14362001443)) (node (lf 33537051025421) (lf 5436448781) (lf 3211529) (lf 827470)) (node (lf 7046897705) (lf 14564384979) (lf 3211591) (lf 7046897705))) (node (node (lf 10403029131) (lf 3691405335) (lf 958565) (lf 102264782405656)) (node (lf 47830836371463) (lf 827465) (lf 139104933028053) (lf 131953073193006)) (node (lf 18144022470681) (lf 1504246261309030414) (lf 3391773) (lf 136354072559706)) (node (lf 7315267629) (lf 66526426882073) (lf 3539291) (lf 7315267629))) (node (node (lf 1171471) (lf 33539064422427) (lf 15906660523) (lf 105563585773596)) (node (lf 84626873552489231146975240) (lf 5973286983) (lf 8120901689) (lf 105565599039546)) (node (lf 53330676293649) (lf 131955422757008) (lf 3326247) (lf 138555109113976)) (node (lf 96768768655502) (lf 51133398278219) (lf 3309933) (lf 96768768655502))))) (node (node (node (node (lf 286727) (lf 35737416622121) (lf 1558296054712582170) (lf 3457393)) (node (lf 25840603750411) (lf 1414162721943142426) (lf 15168258218) (lf 10469769244)) (node (lf 119307817394325) (lf 7047159881) (lf 16712106200) (lf 12483035194)) (node (lf 88521156264080) (lf 102158438002440724053245970) (lf 3408175) (lf 88521156264080))) (node (node (lf 4765048839) (lf 131953275027600) (lf 68725987057741) (lf 3416479)) (node (lf 7674638256168252850316) (lf 106115557187741) (lf 132507057856689) (lf 827422)) (node (lf 50031738740763) (lf 12175256454401242972170) (lf 3187075) (lf 639043)) (node (lf 100617059360903) (lf 14832804051) (lf 3473729) (lf 100617059360903))) (node (node (lf 109960827576454) (lf 1466517) (lf 1786070) (lf 9664462864)) (node (lf 1243039678521843730) (lf 106115557105825) (lf 2007157) (lf 16643981347)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 3326221) (lf 119861129461846)) (node (lf 10994466657705893576714) (lf 119311441649815) (lf 3408207) (lf 10994466657705893576714))) (node (node (lf 13624270987) (lf 12282282134) (lf 15571108006) (lf 10201333784)) (node (lf 100615582834823) (lf 1745097) (lf 991319) (lf 105565330604086)) (node (lf 35736342749209) (lf 62128917192783) (lf 3440927) (lf 16643981408)) (node (lf 26941189349391) (lf 66526963769369) (lf 3440993) (lf 26941189349391)))) (node (node (node (lf 1138823) (lf 62125695688721) (lf 14832853147) (lf 3391859)) (node (lf 43433863667727) (lf 103366643761306) (lf 13429788191944442740780) (lf 136349911810076)) (node (lf 972865490711134344) (lf 14027399367) (lf 1711436585663037532) (lf 136351925076026)) (node (lf 417827) (lf 133605092909203) (lf 3162419) (lf 417827))) (node (node (lf 10134610055) (lf 63225878470707) (lf 139103053766869) (lf 83572547584016)) (node (lf 1812111379) (lf 139100906021021) (lf 132506722107568) (lf 16912449566)) (node (lf 120407060603019) (lf 119860459298954) (lf 3326211) (lf 16107044931)) (node (lf 100067236438150) (lf 16443482325) (lf 3178821) (lf 100067236438150))) (node (node (lf 5033271307) (lf 2007189) (lf 1585320401323032608) (lf 136349106503696)) (node (lf 17044108140563) (lf 12953452704) (lf 13724936103172250566740) (lf 105564793733166)) (node (lf 18144022454287) (lf 15906513101) (lf 3424531) (lf 133055269191766)) (node (lf 11745452171) (lf 14430036119) (lf 3211601) (lf 11745452171))) (node (node (lf 15944059559947) (lf 66524816023607) (lf 62129453998121) (lf 136349643374616)) (node (lf 118209782145159) (lf 43435608825863) (lf 712759) (lf 119858981978166)) (node (lf 53330676293663) (lf 53331750395921) (lf 3178789) (lf 16643981413)) (node (lf 1360113478899384334) (lf 136903762043081) (lf 3539297) (lf 1360113478899384334)))) (node (node (node (lf 1105927) (lf 62126769446953) (lf 1810525) (lf 3277175)) (node (lf 1187857) (lf 35738222026781) (lf 139104396091597) (lf 12214255646)) (node (lf 17044376608779) (lf 14564335817) (lf 139104664527069) (lf 117660629778496)) (node (lf 827433) (lf 1089990970819895442) (lf 3473723) (lf 827433))) (node (node (lf 13355901063) (lf 16308953267) (lf 139103053766813) (lf 95667175669776)) (node (lf 10403111059) (lf 16980091037) (lf 7718199347) (lf 12885426211)) (node (lf 981870491076804746) (lf 7315497035) (lf 3547567) (lf 14362001486)) (node (lf 3825606697) (lf 5973401671) (lf 3293509) (lf 3825606697))) (node (node (lf 5033385995) (lf 31339772698647) (lf 827491) (lf 10200834072)) (node (lf 30238650327059) (lf 811075) (lf 139104664576213) (lf 119858445107246)) (node (lf 1288047087694561294) (lf 15906480269) (lf 3424537) (lf 14630559834)) (node (lf 3020251149) (lf 53332287348809) (lf 3359067) (lf 3020251149))) (node (node (lf 86321394720907) (lf 66524816023577) (lf 16712016073) (lf 95667980976156)) (node (lf 48932092846103) (lf 14430036103) (lf 8121131065) (lf 133053121708086)) (node (lf 53330676293661) (lf 132505178579089) (lf 3309861) (lf 138554572243056)) (node (lf 97318524477583) (lf 977398781112287384) (lf 3309929) (lf 97318524477583)))) (node (node (node (lf 1543626759) (lf 132503030849681) (lf 53332555816989) (lf 3187075)) (node (lf 82209907429036952849072140) (lf 68723839311917) (lf 1657386792527921200) (lf 639006)) (node (lf 32437673615379) (lf 1663051) (lf 139104597278908) (lf 131954281152576)) (node (lf 30239724216359) (lf 7852466261) (lf 3326269) (lf 30239724216359))) (node (node (lf 40133852209159) (lf 133603213631667) (lf 995415378645057692) (lf 9664225296)) (node (lf 14161240211) (lf 1441187618913452080) (lf 134156727894226) (lf 14630469667)) (node (lf 51131384569883) (lf 7315628109) (lf 3227913) (lf 16107044942)) (node (lf 7046766601) (lf 119311441748167) (lf 3342663) (lf 7046766601))) (node (node (lf 11476770955) (lf 3691307031) (lf 15638225095) (lf 105563317338136)) (node (lf 47832447049751) (lf 827469) (lf 16980582645) (lf 133052584837166)) (node (lf 18144022470673) (lf 1504245711217672206) (lf 3490077) (lf 138553095848026)) (node (lf 4094009357) (lf 66526963769429) (lf 3244381) (lf 4094009357))) (node (node (lf 17043571204107) (lf 11584825526706189451290) (lf 15906463915) (lf 10469531676)) (node (lf 84628054252200188107210772) (lf 7047028807) (lf 66527500640313) (lf 12482797626)) (node (lf 88521223381137) (lf 131955422724240) (lf 3162411) (lf 88521223381137)) (node (lf 96218677297294) (lf 51133398212635) (lf 3342701) (lf 96218677297294))))) (node (node (node (node (lf 548871) (lf 62125695688745) (lf 1558295504352788506) (lf 3482023)) (node (lf 43432789794827) (lf 846779546229620890) (lf 1941613) (lf 10469810204)) (node (lf 720660063086346376) (lf 5973286921) (lf 136905574121688) (lf 12483076154)) (node (lf 105563922071696) (lf 133605092925651) (lf 3457327) (lf 105563922071696))) (node (node (lf 79187223900077411688054791) (lf 131954281685136) (lf 53332555702301) (lf 3506557)) (node (lf 7674638256168252833928) (lf 139101174472891) (lf 132506990739664) (lf 16107044894)) (node (lf 102814874558611) (lf 14698520779) (lf 3195139) (lf 14362001475)) (node (lf 12282355879) (lf 16443416787) (lf 3506497) (lf 12282355879))) (node (node (lf 109961364447366) (lf 2007219) (lf 53332555800657) (lf 9664503824)) (node (lf 10537345173) (lf 12953551024) (lf 68727597867123) (lf 16912449571)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 3457297) (lf 14362083414)) (node (lf 10994520700901422022666) (lf 14430134471) (lf 3457359) (lf 10994520700901422022666))) (node (node (lf 11476885643) (lf 100617260679318) (lf 15570878630) (lf 10201374744)) (node (lf 118207768879239) (lf 1745101) (lf 991287) (lf 12214362166)) (node (lf 53328528793625) (lf 53331750412305) (lf 3473695) (lf 16912449632)) (node (lf 11142049619144025096206) (lf 103972048106303450790821912) (lf 3473761) (lf 11142049619144025096206)))) (node (node (node (lf 1204359) (lf 35737416605713) (lf 14698569931) (lf 3277173)) (node (lf 96216999387275) (lf 102816283967642) (lf 16980517101) (lf 138548935098396)) (node (lf 972865490711117960) (lf 14564270279) (lf 1711436585663037500) (lf 138550948364346)) (node (lf 811043) (lf 133605361344659) (lf 3211577) (lf 811043))) (node (node (lf 11208351879) (lf 11289920813158002606098) (lf 121510733455517) (lf 85771570872336)) (node (lf 1812127763) (lf 12953559197) (lf 1990771) (lf 11677319203)) (node (lf 120409073885339) (lf 1679437) (lf 3350935) (lf 16241279043)) (node (lf 3825541159) (lf 16443416725) (lf 3195205) (lf 3825541159))) (node (node (lf 1812062219) (lf 134153036513428) (lf 1585320401054597152) (lf 138548129792016)) (node (lf 17044108140551) (lf 581699) (lf 139104933028083) (lf 11677491246)) (node (lf 17044242358287) (lf 14027432077) (lf 3178773) (lf 136353804124246)) (node (lf 12550758539) (lf 972895731106496662) (lf 3162451) (lf 12550758539))) (node (node (lf 24740957921293) (lf 66524279136281) (lf 13282196222757233557544) (lf 138548666662936)) (node (lf 963853893275631750) (lf 12027664485213765386246) (lf 1684412238985347126) (lf 12214599734)) (node (lf 53328528777241) (lf 53331750363153) (lf 3195173) (lf 16912449637)) (node (lf 1360112928808026126) (lf 136903762043033) (lf 3162467) (lf 1360112928808026126)))) (node (node (node (lf 1006706695) (lf 62126769446929) (lf 53332555817045) (lf 3309943)) (node (lf 26940249612303) (lf 68723839311931) (lf 138554573168844) (lf 12482723870)) (node (lf 32437673631771) (lf 15638077641) (lf 139104664527037) (lf 119859653066816)) (node (lf 827437) (lf 1744981) (lf 3506491) (lf 827437))) (node (node (lf 13356032135) (lf 16308986035) (lf 139103053717661) (lf 100065222246416)) (node (lf 12013723795) (lf 1135012671898730652) (lf 13651113095330339110962) (lf 548899)) (node (lf 1286173) (lf 5167996941) (lf 3383707) (lf 14630469710)) (node (lf 3288670217) (lf 5973401623) (lf 3342661) (lf 3288670217))) (node (node (lf 5033517067) (lf 3825655847) (lf 860261) (lf 95667712540696)) (node (lf 47830836371475) (lf 598083) (lf 16980549875) (lf 11677728814)) (node (lf 1288046537603203086) (lf 1504246261309063238) (lf 3522841) (lf 131956025983066)) (node (lf 4094042157) (lf 66526963769431) (lf 3391835) (lf 4094042157))) (node (node (lf 112710479126669) (lf 11511308765289750265880) (lf 136905372803273) (lf 100066027552796)) (node (lf 48932092846101) (lf 117661167575174) (lf 8121032793) (lf 136351656640566)) (node (lf 53328528744465) (lf 132505178546321) (lf 3326245) (lf 136355683172466)) (node (lf 96768768688294) (lf 1117012018828214424) (lf 3342697) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 132504104607889) (lf 68725718605853) (lf 3219847)) (node (lf 82209907429036952849072136) (lf 68723839311901) (lf 13577312604388730732592) (lf 14362001438)) (node (lf 50029859659795) (lf 50033081294923) (lf 139104060407996) (lf 133053792796736)) (node (lf 30239724199943) (lf 5973385237) (lf 3350935) (lf 30239724199943))) (node (node (lf 9740205152083657170950) (lf 133602945163411) (lf 1135028616763703452) (lf 9664315408)) (node (lf 14161436819) (lf 1441187618913452064) (lf 134156727894194) (lf 786467)) (node (lf 85837127663781805736280084) (lf 6241755149) (lf 3195149) (lf 16241279054)) (node (lf 1400875) (lf 119311441748119) (lf 3424585) (lf 1400875))) (node (node (lf 13624254603) (lf 100617327796375) (lf 15638225063) (lf 10201186328)) (node (lf 84023517546404981246148614) (lf 827477) (lf 16712114389) (lf 136351119769646)) (node (lf 35736342749213) (lf 1712209) (lf 3522845) (lf 827488)) (node (lf 7315365933) (lf 53332287332377) (lf 3318163) (lf 7315365933))) (node (node (lf 25840603766799) (lf 1414163272303001642) (lf 15839543498) (lf 10469621788)) (node (lf 84628054252200188107210760) (lf 4899528713) (lf 136905641238745) (lf 12482887738)) (node (lf 106113677893785) (lf 1728595) (lf 3244331) (lf 106113677893785)) (node (lf 1450033) (lf 50033349713947) (lf 3285391) (lf 1450033))))) (node (node (node (node (lf 155659) (lf 35737416622097) (lf 14832853203) (lf 3506545)) (node (lf 25840603750407) (lf 103366643826858) (lf 68727060930605) (lf 131951865233436)) (node (lf 972865490711134356) (lf 7047028745) (lf 16712007896) (lf 131953878499386)) (node (lf 319523) (lf 133605361361107) (lf 3506479) (lf 319523))) (node (node (lf 11208302727) (lf 1466419) (lf 68725987057693) (lf 3539325)) (node (lf 1204243) (lf 12685107357) (lf 132506990739632) (lf 16241279006)) (node (lf 120407060603027) (lf 13758980235) (lf 3227907) (lf 14630469699)) (node (lf 11745419399) (lf 14832836821) (lf 3522881) (lf 11745419399))) (node (node (lf 1006739467) (lf 1548437) (lf 1585320401323098192) (lf 131951059927056)) (node (lf 117108525703317) (lf 12953551008) (lf 68727597867093) (lf 100067235512366)) (node (lf 8117414155484147122316) (lf 13758980237) (lf 3490065) (lf 14362124374)) (node (lf 102816082649227) (lf 14430134423) (lf 3490127) (lf 102816082649227))) (node (node (lf 13624369291) (lf 35737953558569) (lf 15168225446) (lf 131951596797976)) (node (lf 118209782161559) (lf 14228750536) (lf 942167) (lf 12214452278)) (node (lf 35736342749201) (lf 62127843434513) (lf 3490079) (lf 16107044965)) (node (lf 1360113478899417126) (lf 136903762043093) (lf 3490145) (lf 1360113478899417126)))) (node (node (node (lf 1204363) (lf 62126769446957) (lf 14698569883) (lf 3309941)) (node (lf 96216999387271) (lf 1548349) (lf 16175177933) (lf 286750)) (node (lf 1269787) (lf 15638012103) (lf 1711436585662906428) (lf 12885450816)) (node (lf 368675) (lf 981902380739747986) (lf 3359035) (lf 368675))) (node (node (lf 13355835527) (lf 12550856883) (lf 139103053766861) (lf 9663922192)) (node (lf 5570453523) (lf 16980123837) (lf 7852679251) (lf 12214255651)) (node (lf 120409073868947) (lf 5436448843) (lf 3482023) (lf 16643981379)) (node (lf 2751782921) (lf 9003002018649834406036) (lf 3227973) (lf 2751782921))) (node (node (lf 2885804043) (lf 1499191) (lf 1594329250314862626) (lf 85772107743256)) (node (lf 30238650343447) (lf 614467) (lf 136905641320661) (lf 11677581358)) (node (lf 1288047087694594070) (lf 15906611405) (lf 3326229) (lf 138552827412566)) (node (lf 102266259726474) (lf 1777753) (lf 3211609) (lf 102266259726474))) (node (node (lf 9887797121270329483274) (lf 35737953443865) (lf 16712081641) (lf 10469228572)) (node (lf 1253401) (lf 14430052551) (lf 2039929) (lf 12214640694)) (node (lf 35736342732817) (lf 62128917192721) (lf 3227941) (lf 133057014022256)) (node (lf 97318524510375) (lf 136903762026649) (lf 3178857) (lf 97318524510375)))) (node (node (node (lf 2617319431) (lf 106114751783057) (lf 53332555817037) (lf 3342711)) (node (lf 82208726765350394861289480) (lf 68723570860061) (lf 1974385) (lf 12885426206)) (node (lf 50029859676187) (lf 15638143177) (lf 139104597410012) (lf 12885688384)) (node (lf 1315106069726691362) (lf 5973385299) (lf 3522875) (lf 1315106069726691362))) (node (node (lf 13745036271623) (lf 16308920467) (lf 139103053652125) (lf 102264245534736)) (node (lf 14161207443) (lf 1581121) (lf 134706483716307) (lf 639011)) (node (lf 33537051025429) (lf 7315529805) (lf 3457287) (lf 786510)) (node (lf 3825541129) (lf 5839052823) (lf 3162439) (lf 3825541129))) (node (node (lf 9597722763) (lf 3825655831) (lf 893029) (lf 100065759117336)) (node (lf 30238650327047) (lf 630857) (lf 16443662549) (lf 11677769774)) (node (lf 1318945) (lf 1504246261309063182) (lf 3375389) (lf 133055537627226)) (node (lf 3288702989) (lf 53332287348761) (lf 3473755) (lf 3288702989))) (node (node (lf 112159850864778) (lf 1531963) (lf 136355549880520) (lf 102265050841116)) (node (lf 48932092846089) (lf 5436416071) (lf 8121032761) (lf 138550679928886)) (node (lf 53330676293657) (lf 114912656949392) (lf 3162407) (lf 138554706460786)) (node (lf 96768768688270) (lf 1794139) (lf 3244397) (lf 96768768688270)))) (node (node (node (lf 2617434119) (lf 105564995960976) (lf 68725987057749) (lf 3375485)) (node (lf 6493974569610265067656) (lf 11658900734477227884572) (lf 1657386792527724592) (lf 14630469662)) (node (lf 32437673615371) (lf 50033081278475) (lf 1139544861982818492) (lf 136352327729216)) (node (lf 10846928735012546469922) (lf 7852433429) (lf 3375425) (lf 10846928735012546469922))) (node (node (lf 84122371432583) (lf 133603213598867) (lf 1135028616763637916) (lf 117657408552976)) (node (lf 1220629) (lf 1441187618913386528) (lf 134156727763122) (lf 16107044899)) (node (lf 85837127663781805736280076) (lf 7315496973) (lf 3244301) (lf 16643981390)) (node (lf 32438747504683) (lf 14564384967) (lf 3162443) (lf 32438747504683))) (node (node (lf 10403045515) (lf 12282380454) (lf 15637995687) (lf 117657945423896)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 16980549845) (lf 138550143057966)) (node (lf 53328528793629) (lf 53331750412365) (lf 3359007) (lf 16107044960)) (node (lf 7315234829) (lf 66526963769417) (lf 3375457) (lf 7315234829))) (node (node (lf 43432789811215) (lf 1414163272303001626) (lf 15839543466) (lf 117658213859356)) (node (lf 119307817394327) (lf 5973352521) (lf 136905574121688) (lf 117660227125306)) (node (lf 106113677893777) (lf 63228026200147) (lf 3309867) (lf 106113677893777)) (node (lf 35737416622125) (lf 1558296054712647754) (lf 3375473) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dee321820b0da9 0x1b2a3bec4570915 0x18e23bfc20b042a 0x1dfe3bf86330412) (w 0xb9a3c0c36306a9 0x18a42af47838626 0x53c3c3c59f0f0b 0x1e2e314859e8f13)) (q (w 0x1dc43af83e30ccd 0x1e3e091814e8f1b 0xb042d3c5330b4d 0xb0429885a48f23) (w 0x114423047938ace 0x1e5e31485808f2b 0x177a3ccc16b0899 0x1e760a9879b8f0a))) (q (q (w 0x16022c7c6290b1d 0x18a42ff478b8f16 0x15a629985688f3f 0x122c2d786110bed) (w 0x17a42a3448b85be 0x1e860e481fa8a8f 0x43c3d1c1bd0515 0x157c2c0815103d2)) (q (w 0x68c13145818a6a 0x11f23d3c0e30f4b 0x82416044b7896e 0x1d5420d86868f53) (w 0x161430285648f57 0x1ebe06482608f5b 0x5ac3d8c12302a1 0x1b7427186d08f67)))) (q (q (q (w 0x138c27586f48f6b 0x1d3427286e88f6f 0x59c32147b98f6e 0x13ec25047bb82d6) (w 0x177c2ff82c1089a 0x8fc00844fb8b3e 0x15ac30d858a847f 0x112116c197045a)) (q (w 0x18c240458b804e 0x59406781528f7b 0x1f062c7859e8f7f 0x5ac14a82bd04fa) (w 0x1f1624684a48f87 0x12fa3e3c3ed0a0d 0x1e1c0a947c9899a 0x188c2f047cb857e))) (q (q (w 0x14d430f47cd8c42 0x1f3e2f485e68a6b 0x1f4e22587d18b4a 0x171a2e2c6050b89) (w 0x14d42af45c78bd2 0x1f563cd844a8a6b 0x1f5e31086230b41 0x1f66093812b0021)) (q (w 0x177c2e9c6290ba5 0x164631185908fb7 0x4a400847dd8ac2 0x174c30f47df824a) (w 0x1f8e0d281f48fc3 0x16123f2c7d1057d 0x168c0f585858a5e 0x1fa6113827e8fcf))))) (q (q (q (q (w 0x1fae3a784e30ef1 0x18222afc79f0abd 0x1b9a3f6c4a10a66 0x1fc639f87ef89ca) (w 0x1c4c3f9c4eb0dc5 0x1a4c275869c8feb 0x1fe629985888fef 0x1c4c374826b0e99)) (q (w 0x1ff627586f68ff7 0xb9a3ffc1a504c9 0x188c3104801885e 0x200e29885668c43) (w 0x1d8a402c3ed0a05 0x201e376871704d6 0x65c2c6861d0ad9 0x1d1427187629013))) (q (q (w 0x14c42f3844a9017 0x7ac2988586901b 0x16ac16f45318ace 0x1bfc271870a8acf) (w 0x1a7427186a8901f 0x1a4c27286a89023 0x65c29685749027 0x15d616f85b50a5b)) (q (w 0xa2a40ac4cd0a05 0x134428148178262 0xa2403282869033 0x20760e481f49037) (w 0x1c7240fc1c90901 0x1c7a410c71f09c2 0x1d8a411c6e309ca 0x1c72412c6ed09ca)))) (q (q (q (w 0xb12413c71309ce 0x133425e48298432 0x20b625086669057 0xafa417c45108fd) (w 0x18a42e048318fce 0xd64419c5df0c53 0x20de31185d4906b 0x1dca41cc4510981)) (q (w 0x17142b2483b88de 0x1d2241fc359107b 0x124c254484188de 0x211641f81529087) (w 0x694423c24104bd 0x212e0d284649093 0x1a32426c1a503f5 0x1c22427c2950526))) (q (q (w 0x54a428c6890526 0x202413a47938f26 0x1d42429c76b1013 0x54a42ac683022e) (w 0xa1a42bc1eb0f5a 0x98242cc2a1045e 0x12aa42dc0df0472 0x180a189c313062e)) (q (w 0xf5436e485d8a5e 0x10743a8485f8da2 0xb02430c6830eca 0x8e41444863840e) (w 0x219e3eb82bc90cb 0x15ac434c61b0a41 0x182a435c1970012 0x7f4254460b8c46)))))) (q (q (q (q (q (w 0x7a43c582be90db 0x21be10382950f17 0x148629185210011 0x19aa291c6210c01) (w 0xa02300c26904d6 0xa3c3d147c18f82 0x14ce29985968f47 0x120a2cbc4850a21)) (q (w 0xb02438c06500ce 0x1e7c2e0487384d6 0x14be29785a28b83 0x180a3cfc3ab0875) (w 0x123428b452f8a5e 0x10ae21588008c07 0x9fa400c2af0a35 0x121428e48758456))) (q (q (w 0x129243cc28f10ef 0x186c2e6487b88e2 0x16fa43ec5ab0b9b 0x136428d45bf8c36) (w 0x1b64103864690ff 0x220e0f082091103 0x1c7a440c77f1101 0x1214240426d84da)) (q (w 0x11a426184fe910b 0x22262348506910f 0x16aa2c4c7ed0b11 0x16ae16f800910d2) (w 0x992114c22910d5 0x11a428047ed8476 0x222e11d828c90d3 0x22363a181190cfd)))) (q (q (q (w 0x1122447c30d05e9 0xb9421f47e58fca 0xdbc226443d887a 0x22462f48606887f) (w 0x12ea449c23b04c1 0x77c2ba48958756 0x1444138839f067e 0xaf409e813f0a1e)) (q (w 0x155e2cf85570c3e 0x53c44bc79b0891 0x226e068814e9133 0x158244ec23104c1) (w 0xc7c2d5489f8c46 0x45c2ab48a1863a 0x11922abc15d053a 0x12ea185c3150616))) (q (q (w 0xa7415e48a388a2 0xd5c4198446914b 0xc4402248a786c6 0x11bc25540458052) (w 0x22a61da84488623 0x1bda455c17d058d 0x227c2ea48ad852a 0x91412482868bab)) (q (w 0x22be3cd844c913f 0x1fc1b288b182a2 0x22d608a814e9167 0x112245bc4190805) (w 0x179a45cc4010fb6 0x91426045e79122 0x8cc25e48918976 0x22f626b84ba9177))))) (q (q (q (q (w 0x22fe226883306a9 0x1262460c8af029d 0x73444548c386c6 0x23161b0844c9117) (w 0x22aa463c2ab0ce5 0x16d416f48c98546 0x1f5e3eb85108b6b 0x11242f585a71149)) (q (w 0x233614b827e9197 0x233e24c85e7088d 0x141a2e0c5c10931 0x234e23488d1879e) (w 0x55c0fe80a30c65 0x127a04ac079012a 0xf3c22440a386c6 0x235e1b188ce91ab))) (q (q (w 0x53a46cc4511121 0xcc13248db81b6 0x73c24148dd88ce 0xe3c1a2800f11bf) (w 0x11a446b48e185ce 0x235e1e284610d9e 0xe3c47080b71125 0xe8440c48e188a2)) (q (w 0x1b4427586c711c2 0x12141fb841911ae 0x22ea46bc45111b2 0x13ac36388bb89a2) (w 0x114446c83890da2 0xb9c1d085028713 0x2062470c491099a 0x1b7c36a88d7079e)))) (q (q (q (w 0x23641c486d311c2 0x16bc16f43898db2 0x1264291850a8b5f 0xbd246bc4f509e2) (w 0x1184470c463006a 0x239623b846091c7 0x239446c83c50f69 0x13fa1c4c4510712)) (q (w 0xcac46f48e788de 0x23a60d5846691bf 0x237c475c00b05ea 0x12f42288233046a) (w 0xb9c1c38385074a 0x114446c8389091e 0x237e26685168713 0x6f4476c31b0901))) (q (q (w 0x23c6113826091df 0xb7a479c1230805 0x20cc22545b38b66 0xd940b4807f06ae) (w 0x45c46386c89067 0x21f416f48c78246 0x20d641a844c90fb 0xcaa1d7c0c7075d)) (q (w 0x23d623f847d00d2 0x104c20c85170dbd 0x23e622087b491ef 0x54247dc46f0949) (w 0xc412f48fd80fe 0x20fc0a848ff84c2 0x2202480c07f107f 0x6240e14881856e))))))) (q (q (q (q (q (q (w 0xbb616682ec8387 0xc82191c2cf0645 0x6240e24321859e 0x11b622a846c838b) (w 0x1322265c4590995 0x115c24444c988b2 0xe0e16883828913 0x67a0d0c1870341)) (q (w 0x634227419f830e 0x62e0c5822c831b 0x2282116c6c310a5 0x5843c7444f859e) (w 0x14a6294800890a7 0x22295c52b0011 0x149c00445258a4a 0x9629b80248013))) (q (q (w 0x65a058c54b0161 0x15b40cb45278ad6 0x152e2b781968a6f 0x65a2b5c571032d) (w 0x16b416f41978ae6 0xb7e2d882de8adb 0x13b2184c5bd0611 0x1854276456f8c26)) (q (w 0x13b630b84ec8ae3 0x154a2acc6230ab1 0x186405845538c32 0xc2630c83088163) (w 0x922a2c6050a89 0x17a42ad40258c0a 0x15262d485488ab7 0x15722aac5a90aa9)))) (q (q (q (w 0x186c2f6455d8b52 0x16a630d85b68ae7 0x15ea2bbc61b0aed 0x187429e457b8c36) (w 0x149630e85248a7b 0x15b229bc61d0a6d 0x184429d456d8c3a 0x2630880088a77)) (q (w 0x16ba2a5c6110a95 0x17f42b545ad8c22 0xb7e2fe82de8ad7 0x14a22a0c5dd0a81) (w 0x17742d945298bba 0x150e2ce85428b5f 0x15e22a7c59d0a9d 0x16742cd45798b3a))) (q (q (w 0x14ae2ce852a8b37 0x63622982d30319 0x9fa169c1691165 0x46446644538b22) (w 0x18242b488528b3b 0x16ce0cc82628b63 0x2252229c4530ac1 0xe9426045b78746)) (q (w 0x20f40a845bd897a 0x14aa2f4c35b0bbb 0x3560a980d901aa 0x100a2f6c29b0a59) (w 0x107408c85110fc2 0x133c47345fd852e 0xa5429782be899f 0x184642e849e8c0b))))) (q (q (q (q (w 0xe3a309c7d7057d 0x2f41c74615816e 0x186614785108c2f 0x12fa291c5230a19) (w 0x664232461b86fa 0x188e0de889e8c3b 0x1fc1b385dd06ad 0x12140fe86128bbb)) (q (w 0x184e23784a50956 0x3a43ebc0eb0021 0x2256179801090a7 0x113a450c6210a1d) (w 0x1e1c15e444f8702 0x145c24284989167 0x240e0168010919b 0x17ca482c2270f5d))) (q (q (w 0x16bc2fc49078b5e 0x242e0ee89098912 0x1282486c4c30a05 0x1002297c2c10a5e) (w 0x1472487c117083a 0x244e28b89118492 0x1ed448ac38511b1 0xb1a48bc6db05ce)) (q (w 0x24660b586cb0562 0x11f447283271129 0xe2446c84510716 0x225648b86db0f6a) (w 0xe0a472c1730fc9 0x1354301487d90fa 0xb9c228847d0686 0x1b6c1c488d9070a)))) (q (q (q (w 0x245e36f88950f6a 0x1e0448dc01d05d9 0x1b7248ec36306ae 0x245e48b891f89c2) (w 0x13400e852b0b75 0x1e041ab891d0702 0x761b183ff0806 0x13621a843705cd)) (q (w 0x231c339891d8a3a 0x174c2018691022e 0x11f418d83fe918f 0x248646c845106fa) (w 0xebe2698385075d 0x231e22388c70bbd 0x225636e84e11129 0x1182244c5f70911))) (q (q (w 0xa222fbc2ef08e2 0xdf42004923848a 0x57c48c8672924b 0x112c348891982ae) (w 0x13d424c86070f9e 0x23d2303c363090a 0x181c48b82e108a2 0x247c36d83f70dbe)) (q (w 0x23d2303c6d90dba 0x1214228889505c2 0xfdc36e860711ae 0x1b641b1891f0db6) (w 0x17de22885f68c0f 0xc562548315094d 0x1b6c44ac5f70711 0xbcc0d4846691af)))))) (q (q (q (q (q (w 0x2364193838b0022 0xc9e228847d11ea 0x245e1ab891b06a9 0x139436388d7064d) (w 0x247c36d885f07ee 0x1e52303c6070dba 0xe2446782ef08d2 0x174c4908363090a)) (q (w 0xd8c22387b50bbe 0x181e303891f0db6 0xc9a42fc21d0955 0x13943da86c7112a) (w 0xfdc36e86070db2 0x11f2193c91f0db6 0x1ed618d860788a2 0x134e26983850975))) (q (q (w 0x8cc44ac4d50979 0x1b6c48dc45111af 0xc9c20c86df123e 0xc9e36e84e50d8e) (w 0x236236ec271032d 0x10a248fc2e7070e 0x11f2214c5ad0bb6 0x17d22edc48f064a)) (q (w 0xc9448f49278a5a 0x24a63e68448923f 0x1f44224492b8a1e 0x23e4369492d857a) (w 0xb8424a4327864e 0x118a47cc6070712 0x2392187c467061e 0x12dc301492f8526)))) (q (q (q (w 0xd0c47a44b7891a 0xa2a498c4510c0e 0x53a499c28d0482 0x8d425e49358faa) (w 0xa2a49cc4d5126f 0xe3a49dc1cd0252 0x155a49ec32b001e 0x11c43e2441d883a)) (q (w 0x24fe11d825e8aaf 0xb9a193c3270da9 0xb2a4a0c431085a 0x130c2804943843a) (w 0x112c2f086210a1e 0x184e237861306ba 0x1442483c90708d9 0x87425449458f9a))) (q (q (w 0xd601a81aa928f 0x11824a4c4930a2d 0x140a01ac463006a 0xf9c173494b879e) (w 0xc34471494d87d6 0xfbc17348e388c2 0x139c36843ef87e2 0x253e36986db0882)) (q (w 0x1e0a4a8c46f0a0d 0x141a1a4c3a70692 0x123c252478388ea 0xa54486850e92a7) (w 0x274078815292ab 0x255e14a82bc81e3 0x23324acc295057d 0x1402466c46909fa))))) (q (q (q (q (w 0xaa428d495b89b6 0x139c36d495d89b6 0x2196432801092bf 0xc424b0c23904c9) (w 0x2544193496386ba 0x117e22f83cc92cb 0x141c2818263074a 0x221c24c43a581ce)) (q (w 0x18842f2885d0a16 0x24ec00848878bc2 0x143c07580e9051e 0x1b1c1be84af079a) (w 0x1374281496789d2 0x19cc4b386c892d3 0x1e0408b812305d2 0x18a420c83ff0806))) (q (q (w 0x178431085df0ba6 0x3241be83cc92cf 0xa224b5c14f0802 0x1b244b6c2a7045e) (w 0x43c08b81230ce6 0xc6c23e845b12d6 0x221c242850712ce 0x17ac2ef85690ba6)) (q (w 0x13a436384190896 0x1a4419386d906c6 0x116e36d86df129e 0x19cc28182491155) (w 0x5ac0af86550d96 0x1a444b2845b02ca 0xc9c36a895f0da2 0x221e26d850288b7)))) (q (q (q (w 0x128222dc32708b6 0xdfc22746058c0a 0x53415c80fc889f 0xb1434886cb0296) (w 0x12bc17e850f051e 0x22dc1ff8355003a 0x139c35686cd114e 0x174c31485eb0aaa)) (q (w 0x111c2f086210bbe 0x760fe841906c6 0x11f40a5c45d04c5 0x128400e831b0782) (w 0x233c2f2848510ba 0x11bc36c8363088e 0x253c20c83cf08d2 0xfb432a84e90d8e))) (q (q (w 0xc9c36d84e70da2 0x254c4a6401d88b6 0xd741b186d9029b 0xa3c49d886485fb) (w 0x12bc33986c90a1e 0x6a408b8123021e 0x119434888b707fe 0x1b1c27386d1077e)) (q (w 0x177c2e986db09d2 0x106422385e10c42 0x11ac1844673879e 0x16b42a5803b05d6) (w 0x121c0e1857d0012 0x12cc1fe850b0506 0x1b5c257837f0702 0xee18f86ad0d9a)))))))) (q (q (q (q (q (q (q (w 0x214c175c22f04c1 0x121430c4309839a 0x12021bfc4810516 0x142c36484850612) (w 0x139c36884af0076 0xee18d84e90d8e 0x48c364830906fd 0xdcc0a6437f821e)) (q (w 0x23f401d86330db2 0x1a440b2837f0802 0x174c31086730636 0x17842f185690a66) (w 0xbf422385eb0bbe 0xfb41968655003a 0x13a436886c7129a 0x1b6c4a7841909ce))) (q (q (w 0x76193845b079e 0x2334209834f118d 0xd8c22685e510ba 0x25341e7846f0db2) (w 0x1a4448c895b07d6 0x1b5400e86df129e 0xc9c36d84e70da2 0x52c4ad403b88b6)) (q (w 0xc6c248847d0782 0x1b44363894d0076 0x116c36d84e709d2 0xc9c36a801d0dbe) (w 0xd8c2f08446803b 0x11bc49086d9106e 0xf3c20c803b8712 0xc94303414b862e)))) (q (q (q (w 0xe84173814b0da6 0x52e18b88d90712 0x114447183bb11b1 0x74193814b0f2a) (w 0x128404a844a8297 0x171442e85e106ae 0x175c41b83470682 0x24841b1831b11ea)) (q (w 0x11cc36c88f90712 0x10641fb845108de 0x7419384690dbe 0x536433850e812b) (w 0x52c19380950a0d 0x247c47c40958dbe 0x130217ec46f08e6 0xbf42834347871a))) (q (q (w 0x1b7c0a580950da6 0x25600e86d5064e 0xc5c1c488f70075 0x140c2668501079e) (w 0x237a01dc4cd0daa 0x1e520a5c3890856 0x13fa17ec30d062e 0x1b4c0a582fd08e6)) (q (w 0x7404a84cd0076 0xa54309401d864e 0x25611d82888077 0x52e2688235097d) (w 0xc9e25d86170979 0xc821bfc48f05cd 0x352190c5670b7e 0x127a1c4c1510226))))) (q (q (q (q (w 0xfae22583bb8bce 0x14b21fec4c50a1d 0x54a223c20f0426 0x5fc163445b81b6) (w 0x16bc30784c888d7 0x222a2bec39b09ff 0x15f428545ad8262 0x175e3c885ea8afb)) (q (w 0x12642f1c5e70899 0x18661ea844c8c2f 0x1282319c4931225 0xdbc21f86558bce) (w 0x1ab606881528ce7 0x146a00ec01d0d9d 0x13f425246c989b6 0x1122252c4930a2e))) (q (q (w 0xeec21f46cf928a 0x114425e43bb86de 0x1b4e08c8400887f 0x2de01880b70021) (w 0x75c19c839d0ae9 0x75e09f813d0366 0x232a36bc16b0d25 0x109c3f246d9884e)) (q (w 0x9cc37a46df853a 0x21962f5844a8f23 0x2562433c0650021 0x120a445c4190fa6) (w 0x153406048a788a2 0x9cc49640c18a42 0xf6c2ba454d87c6 0x46c08f852a918f)))) (q (q (q (w 0x7fc10185269197 0xa543e08958919b 0x47409085288f83 0x237e20d892e919f) (w 0x65a421c3731085 0x14b247bc1ff0406 0x7cc0d548f984e2 0x106c45c41f3805a)) (q (w 0xea41d084ba9173 0x247e09182d29233 0x1e62490c1c90515 0x90428d49458bbe) (w 0xe861d08614929f 0x1f6e22487db07fd 0x120c23f83450655 0x1a4c0b286ec92a7))) (q (q (w 0x259615682c692bf 0x1b9a022c0450141 0x1254303496786c6 0x25be18b82e692d7) (w 0x8fe008823f068d 0x8d41a3c4d10979 0xa2c05c828692e3 0x25ce08b81508173)) (q (w 0xa024bac1710cdd 0x6640f54977851e 0x1fe40f449798ff2 0x7aa4bec1bd12f7) (w 0xd041bb45898b12 0x260605a801092ff 0x24ca4c1c1d110d5 0x6941314933838e)))))) (q (q (q (q (q (w 0xa4c0b782be930b 0x261e1a7843a82df 0x22124c4c51b0a32 0x148c24d48858636) (w 0x141c28184690986 0x2429f806e8a47 0xb401784668013 0x262e1038958805f)) (q (w 0x21aa189c31306fd 0x1402035c06b00da 0x90428c406d92de 0x133425e806d0922) (w 0xdfe26685031232 0xd1623f83450905 0x25be040808b0c5d 0x25bc34d807d0c79))) (q (q (w 0x263e1b384a0931b 0x18e230bc3630c2d 0x264638b869702d2 0x73c005888f11d1) (w 0x179442e849a911f 0x1a6c08a867c9327 0x45434349958dfa 0x1d124cbc7070d4a)) (q (w 0x109c224499989d6 0x1d0433e89931337 0x13ac42049938c2e 0x264e23489991326) (w 0x1b9c37886170dd9 0xa408281571326 0x7e423381fd0066 0x72c008802f034e)))) (q (q (q (w 0x8d41218147111e 0xb8423483f30482 0x120c471848506a6 0x103c203860712d6) (w 0xdfc1dc8327081a 0xf3c25e84bb017a 0x176c03640299232 0x246401483b9064e)) (q (w 0x23ac19540298976 0xa6014850280db 0x11fa193c36306ad 0x1a5a206c345092a) (w 0x7ea30bc7110116 0x85c38e488f8396 0x17c48148e38c92 0x2e4475c1f703ea))) (q (q (w 0xc3c17a40b98516 0xd941b7873a9207 0x106420d868c9233 0x1a2c1f1864e9327) (w 0x1d641f186609333 0x1c0c20d8676933b 0x26860d18264933f 0x1d6a4d1c3650899)) (q (w 0x26964c98681084e 0x165a4d3c4cd0a31 0xa8416345978c42 0x26ae0e489529353) (w 0x218230dc4c30c35 0x69c0fc4861934a 0x5e435049a5805e 0xac01881f8935b))))) (q (q (q (q (w 0x10ea4d7c25f1302 0x5c01e49b18856 0xb841bd4017860a 0x194144437986f2) (w 0xdee1228249113e 0x1a9a4d9c3630895 0x6401e49b589ce 0x2742268359060a)) (q (w 0x244430149b786ca 0x11bc2534911891a 0x23b647683569373 0x26ee26d82a90a31) (w 0xd243e249bd891a 0x26fe24685188f8b 0x237a4e0c4fd0c05 0x1464157869710da))) (q (q (w 0x1a7c33782e70926 0x10ac0268349074e 0x11d427e86a11382 0x221c1e789bd0d2a) (w 0x21b43e2888690db 0x1f1426d86028f8b 0x1f161ba82e68c07 0x18ba436c2b30a35)) (q (w 0x106434f48df935a 0x26f611e8812935b 0x26f400882f31021 0x341c749bd80d2) (w 0xe2c00849c185ea 0xc944e049c385e6 0xe34008432585ce 0xc9417082f111ea)))) (q (q (q (w 0x26f426085bd1386 0xc96228847b00d2 0x24f41c683290021 0xb8c17782f11122) (w 0xbc62288325068a 0x22f223dc44105e9 0xd1417882e7070e 0x22f247ac451064a)) (q (w 0xcac00582f5070a 0xd1417882e711ea 0x982178c451064a 0x11dc01a83258466) (w 0xb9c24788910792 0x2c0e582f5122a 0x114417884830c0e 0x11444e1889085e3))) (q (q (w 0x2042178c2f11022 0x1344178c2f105de 0xcae275869285eb 0xa21bfc45106fd) (w 0xbc4228823305ea 0xbc622882f1068e 0xbd6247847105cd 0xbd423b82e112d5)) (q (w 0x12f42de84d109aa 0x72c30388e90466 0x1e54228800b00d2 0x69c008434785e2) (w 0x12ec25e81cf017a 0x73a1e4c4d112e2 0x2f411a8011034e 0x204a05ec4bb097a))))))) (q (q (q (q (q (q (w 0x91444880b704c2 0x114423383c9017a 0x147205bc34705e2 0x8cc40940bd8826) (w 0x11441bf84d5097a 0x114405b840c868f 0x19c0a343c9868e 0x1b40d3801100ba)) (q (w 0xe1c34f85fd0cde 0x90c25d8695070a 0x135c11982350482 0x11c417a85b70b7a) (w 0x119c1a386ab0792 0xc6c1a282f10f2a 0x2dc23f84850906 0x8dc2de405d88a2))) (q (q (w 0x11fc178879505ea 0x1b602e8451016e 0x125202ec23700b9 0x1b402e84bd09aa) (w 0x114405b847f068a 0xf541ec866280bb 0x19ac1eb876280db 0xf8c32f406d80da)) (q (w 0x1b6036874d0e8a 0x1d8205bc24504bd 0x7d211bc66907ae 0x1da178c1f900c2) (w 0x52428e805906a6 0x23bc1ab4059828a 0x1a6c4c6836503d2 0x204a1a3c6910c5e)))) (q (q (q (w 0x174353438788de 0x21ba1ecc4e10793 0xea4189417982f2 0x1b2189c5070a02) (w 0x26021d4c3cf0a0e 0x17f6144828b038e 0x15dc2b680050341 0x6c423685ef0be2)) (q (w 0x1eec46f400588aa 0x1a4643b849e8bdf 0x1b9a3ddc3650dcd 0x124428e486f8116) (w 0x22464b386f090ef 0xb9a45ec89702a5 0x31408648df89ba 0x89c261824c91d3))) (q (q (w 0x4f413f850f017e 0xa5c2ac85910c42 0x24561b1844c91eb 0xe8249ec3ef11d1) (w 0x17bc4c843a1877a 0x5e0d78016877b 0xeba4b3c0eb1341 0xb4443e43af87d2)) (q (w 0x13fe22c84fe90fb 0x1b7a190c2cf0641 0xf9c1d246df82e6 0xebe21a83ae874b) (w 0x1bc22a6c1770a99 0x1144470496b891a 0xd2c1bb48e18f2a 0x26863e784489323))))) (q (q (q (q (w 0x19324dec2af0589 0x19f24e0c74106ca 0x9824e1c62d06ca 0xac13149c58482) (w 0x118c1878476938f 0x118e1b186a0861f 0x11f44e4c069039d 0x2724303447d88fe)) (q (w 0x249c236447f905e 0x190c1b38736924f 0x140412282609393 0x27360d2888e9397) (w 0x97a4e7c23304bd 0x274e11989d1834a 0x1d12481c90308cd 0x275e3b089d589ce))) (q (q (w 0xa224ecc0b30265 0x39c13049db8166 0x19241b3873c93bb 0x278603f86e693bf) (w 0x207a2b5c56b0b31 0x72405c4599890a 0x44c088852a8173 0x278e066852a903f)) (q (w 0xa324f2c7a70021 0x8bc14249e7845e 0x23c0fd4285854e 0x27a611d8286811f) (w 0x9824f5c0b30519 0x24fe11d893f0062 0x140a4f6c03105d5 0x271a4f7c4d9074e)))) (q (q (q (w 0x68c0fd49c7805a 0xa16094828493e3 0x9824f9c20b0c5d 0x186c28749f581d2) (w 0x1384354461b8802 0x235646a850693ef 0x1a4c02e84e90d4d 0x11bc1e0850693f3)) (q (w 0xaee3f382ba93f7 0x15d21dbc3b702a5 0x112c19e81db036e 0x26c04e82bf0582) (w 0xf442a2859f0bbe 0xb4c2b2878507a6 0x1f9e03f836511fa 0x6dc18283d10ae9))) (q (q (w 0x1e64225833d03b6 0x26c04e82bf0582 0x1e142a2859f0bbe 0x110439a41db8aca) (w 0x12ac2498376860b 0x8c412f44a7894e 0x1ec408a868093fb 0x136c4df49ff82a2)) (q (w 0x133428049bf855e 0x464091866e9403 0x281608b86769407 0x281e0b081650c85) (w 0x28260f487ad0f61 0x1e72505c2af058d 0x283e4d98a0d8116 0x260a508c08b06b5)))))) (q (q (q (q (q (w 0x284e0f581e7009e 0x1cda50ac15d0d41 0xafa50bc6a10116 0x58c15e4a198412) (w 0x27b41314a1b84d2 0x28760d8846c93db 0x9241bd89db0021 0x91412f82610062)) (q (w 0x139c26887608063 0x1d8250fc7451016 0x27ec3b184e111b2 0x58c42b82090ebe) (w 0x1cdc35086630116 0x1c5c50f89dd078e 0x32412f81990daa 0x215a50fc24504c2))) (q (q (w 0x1a8439b8a218116 0xb1c162815703fa 0x66436a8249143e 0x91413080c904be) (w 0x1d8426887628dab 0x1b5437684e909ca 0x81c03e87928dab 0x13a4275874a943f)) (q (w 0x1124261894a9447 0x1dfc38d494b8a1e 0x85c164477f9106 0x289611d84be9107) (w 0x289e091807d02a1 0x1a72514c3630e65 0x107c2d74a2b82d6 0x13e02781c4945b)))) (q (q (q (w 0x16d2517c41f09fd 0x13fa518c423083e 0xca42414a338736 0x79c02781ea8653) (w 0x79e1ef88c4809f 0x98a241c4231459 0xc3a462c1a901c6 0x4c40084a2d834a)) (q (w 0x28de1ed85ae946b 0x53a51cc08b0e65 0x6f41414a3b8192 0x205e0e68816947b) (w 0x1d2a51fc4511445 0x29063a684e108a2 0x122a521c0e3020d 0x1064225448b8676))) (q (q (w 0x291e213867e948b 0x2682524c08b02a1 0x143c0a6862509f2 0x14340f389088c4b) (w 0x16842d286210f9e 0x13cc278892c9213 0x47c29044f38c4a 0x24b623785008c4b)) (q (w 0x19fa244c54b0911 0x104173454b822a 0x292e10a898e9343 0x165e25485970ac1) (w 0x13fa526c2ff10f9 0x1124197839705fe 0x22dc200850f0896 0x1e1441b86210bbe))))) (q (q (q (q (w 0x186a197c4190ac2 0x22aa27fc621106e 0x177c4d9461b855a 0x1f740aa4a4f8f0a) (w 0x2912529c28114a3 0x35c2904a4586de 0xfbc26782e694ab 0x133e188837306ea)) (q (w 0x16aa52bc0890a41 0x2a400d8a5985fe 0x143c19c8047073e 0x5440a784490896) (w 0x1f3c30f813f027a 0x16542c7855b1006 0xa5c08a842704fe 0x48c20c89348037))) (q (q (w 0x112c24280bc873f 0x169442e87cf093e 0xf6c2da40bd8b46 0x296e20989108c3f) (w 0x9fa52ec3150855 0x1b4a12cc58f04b2 0x12344dc46d38836 0x298608a827e94bf)) (q (w 0x146a531c0630021 0x94413f4a65899a 0xd7447d4a67857a 0xf3c2868799090a) (w 0x210449685070986 0xc4c4dc4a698e92 0x29ae3a488410627 0x114423f84a30069)))) (q (q (q (w 0x128e1298152806b 0x28fc536c4d10051 0x46c3124a3f8dd2 0x288a312c5270237) (w 0x28fe37487b9147e 0x7b252ac0d314a9 0x294c2c9825b0b0a 0x66c1144a538502)) (q (w 0x6760df81c1033a 0xb9a114c4190a1d 0x20c2944a6f8926 0xc042364a71810e) (w 0x7540ee849f0936 0x29ce24684a88603 0xaee103807d0575 0x29d620c812309fd))) (q (q (w 0x46c0fe81bd0f81 0xbc00989a5109a 0x1bfc35c87251206 0x232a017ca3f034a) (w 0x46e0a781530112 0x4c2098a630821 0x6f408788cb109a 0x8f425c87c304fe)) (q (w 0x46c0648265044e 0x79c5188567005e 0x108c20f87430e66 0x1f3c27981a50832) (w 0x167c2d287850b1e 0x1d1c392816b057a 0x1bfc14a87450d72 0xbe34e8a3f0e9a))))))))) (q (q (q (q (q (q (q (q (w 0x16fc010832306b5 0x28c42b3811f1196 0x22c0f3815102a6 0x1064211841f0e66) (w 0x1e1431487cf09e6 0x5ac15e859f0b4a 0x1d1435c87470e4a 0x1b443a686ff052a)) (q (w 0xbe34e874f005e 0xbc08dc4e10e95 0x18c426402f8e9a 0x4ac25c841100d2) (w 0x274407189811206 0x1d0c33f81a5130a 0x13cc2098419084e 0x9cc32f86ff052a))) (q (q (w 0x1a740b58a3f0e9a 0x120c47b40698e8a 0x177c4ac81e704cb 0x32419243238b3e) (w 0xc8c3c28153064b 0x1b4427987330116 0x1c9434e816b00d2 0xa543a286b90e8e)) (q (w 0x1d3401786ff0e9e 0x13843a6402f947e 0xbe01780698e96 0xc8e09187e914e9) (w 0xf92241c2df0add 0x1f1225cc56d0b9e 0x16cc0f5456f86e6 0x167c06487970b7f)))) (q (q (q (w 0x28ca2e7c2bf0f96 0x1124287836106be 0x6f442647c18896 0x89c3e5827d00f2) (w 0x6944c2825f0192 0xa5415f859f0b1e 0x9f651f86ff0e9e 0x1f0e4c282f1135d)) (q (w 0x9f40fe87c5834a 0x9f634e8a3f0da2 0x169431087cf14d1 0x1d140fe82bf0b42) (w 0xbc37f874f052a 0xbc535869d0e26 0x28e42e7402f8e26 0x28fc37f874f052a))) (q (q (w 0x1c4c13e802f0412 0x1d143898a2b0d3a 0x9f6482827e805f 0x167c3c2858f0f1e) (w 0x18523f4c123057e 0x12fc13084070746 0xb0230ac23309aa 0x185408d46dd8dba)) (q (w 0x1d243a68a3f1222 0x24bc33f48cb805e 0x140c209804d079e 0x256c26d891108ea) (w 0x28fc3e286ff03fa 0x1c4c3a288cb0e92 0x29045164475805e 0x11d424b8a3f0da2))))) (q (q (q (q (w 0xc5c02644758da2 0x232e40a8a0114ca 0x12444f7804d1361 0x90423985190a36) (w 0x28fc4e8895b09b6 0x11d601786d108ea 0x174c14088ef0805 0xa4c15f859f0b1e)) (q (w 0x1343a1888d0cfe 0x21ea368c4130856 0x246c08d474386ea 0x46e3a6802f147e) (w 0xdd623883750955 0x145a238c46f12b5 0x256c26d84730da2 0x11d423887490412))) (q (q (w 0x46c37f8713005e 0x1454434849a8a2f 0x168c42e8517090a 0x1d24104828f057e) (w 0x11d4017811b08e2 0x28a405e45158e26 0x136c28c45178e8a 0xb9c026887e8da3)) (q (w 0x1b44248895b08e6 0x145c15f82930cfe 0x1d2410485150dfe 0x1c4c017811b08e2) (w 0x1d0c48e411b88ea 0x11cc1f8850688e3 0x1d14515811a88eb 0x22c3d8411b8e26)))) (q (q (q (w 0x66406482628a2b 0x77c004451782a6 0x32c066833f0092 0x22d409f82810a22) (w 0x15a42ae85330c42 0x45414b85eb0bc2 0x138c27387748013 0x1de420c87588093)) (q (w 0xcfe1b2873e83bf 0x7a22aec20710e5 0x1132368c2bf0f46 0x6640f247438f3a) (w 0x3241458263037a 0x5440a9828f021e 0x169c3fc8569057e 0x1e8e0e380108f3b))) (q (q (w 0x216c3e181a313ce 0x81c3ce4869825a 0x21a42f5801d10e7 0x1cfc1b2807f089a) (w 0x138c38f86a90886 0x68c3e148698762 0x440e3828490ff 0x22363d3885b050b)) (q (w 0xd94481c4e30e7d 0x1f43ce85eb089a 0xec4408801d03fa 0x1c7a434c869111a) (w 0x21a6434890589c6 0xd62142c87f0509 0x1cfc1b2887f8766 0x81c03e879d0b92)))))) (q (q (q (q (q (w 0xf543548285003a 0x1e76446821e850b 0xa12446c2e908c9 0x21a41ea871f0f3a) (w 0x55c0c287b710b6 0x1e76271864a850b 0xf5419f4285850a 0x4219fc4490896)) (q (w 0x24fc1468869839a 0x1eb40f6491d8476 0x66406481bd02a6 0x24be12f8261051a) (w 0x247642d891d0091 0x53c3ac84ff0ac1 0x98400880c90262 0x124087823b127e))) (q (q (w 0x1aa4213829d123a 0x55c27187790d16 0x1edc482885b02f6 0xa9c1444285850a) (w 0x26be3c38150923b 0x1d441fe84ff0ec1 0x1584098862110c2 0x324071814f0022)) (q (w 0x216c087876504c2 0x131c02380c087fb 0xa740a6813f027a 0x11e45285a10ab2) (w 0x3061d882851015 0x252a142c7bb0c69 0x1e142ef85610c42 0x16860e4801c898f)))) (q (q (q (w 0xd621c8c3910821 0x177c2b48629076e 0xecc42243b78bd6 0x10461db844d076a) (w 0x18d414286e700fe 0x13ac349828589d6 0xa7a3ddc17b02ae 0x261400e456b8ad6)) (q (w 0x231400848458192 0x424d8c85b1297 0x4a44d849ef81c6 0x26d23ddc7bb12da) (w 0x1f43e549b18476 0xd1622883449453 0x28ae27584e70de5 0x26cc1e7883b0a0d))) (q (q (w 0x7240474a338892 0x6cc1078808811f 0x17ac2d388a5057e 0x1b9c30986f11366) (w 0x109c35786ef09de 0x13ac0d9c675053a 0x30407781571473 0x11bc39d4a418f76)) (q (w 0x29a6213866e94c7 0x2062520ca410ff9 0x29d611d826101fe 0x140a53bc6130edd) (w 0xa24130824901fe 0x29ee273868894f3 0x71c4264a7d853a 0x22c1db4a7f811a))))) (q (q (q (q (w 0x29fc1b189b3003a 0x252c353873d14ee 0x29de42d815709ce 0x61453b842714f5) (w 0x1dda53bca7514fa 0x38c4334a7d89ce 0x29d453e4867850e 0x3043dd8a4114ee)) (q (w 0x209a3f9c7f30f77 0x42520c3b10476 0x3fc071850306f6 0x290442d8a7584c2) (w 0x1eee3dd87f30182 0x1bb23f9c2071451 0x29063dd8a2989d6 0x2474130812913dd))) (q (q (w 0x139c3b0491d90b6 0x1eec48e89ef8476 0x143a48ec1851482 0x130c098862110c2) (w 0x53c28180110ac2 0x32407f80e3021e 0x55c4f7826114f2 0x1a0c14e86a110b6)) (q (w 0x24743b2871702f6 0x30652080c10f76 0xcac0c081570509 0x11241ea864a8f77) (w 0x270c30c491d867e 0x270430c4a418d16 0x247452084270ef2 0x247623786f08c33)))) (q (q (q (w 0x246431e83630c8d 0x290618d88a69233 0x1eec42d822f14e9 0x8ec0244a758182) (w 0x743d1828c94ef 0x54c0a7898d021e 0x32430c85eb0ad2 0x45c44c47a384c2)) (q (w 0x98407187a29133 0x5f40ab8a7514ee 0x3043dd885b0302 0x98443382888f47) (w 0x216c3d182a11362 0x25c23d1c0c10f76 0x40c12647bb88a2 0x1e8c51441038a06))) (q (q (w 0x25c61bd850290cf 0xa3c1fe81cd0519 0x98407180111036 0x444b8876310b6) (w 0x27bc13080ff01c6 0x1e8c350886710b6 0x3060ab80c102fa 0x140a1fec36b0b55)) (q (w 0xd9439a47a38492 0x219e224844d0832 0x14041d3831707e5 0x21bc34943178a06) (w 0x18043c88656874f 0x1804136865a8f23 0x18060cc888c84db 0x344437c08b02a5))))))) (q (q (q (q (q (q (w 0x216c49d894a911b 0x252e12a81ea9277 0x169c3fc897190c6 0x1f41038a450bd6) (w 0x37429285509363 0x1546246877081bb 0x2262323c48d0c8d 0xf7c1fe48998836)) (q (w 0x1124225812107b6 0x34c3c287cf02a2 0x287c2cf85a501ae 0x25721fec07d0aba) (w 0x221a522c1850866 0x3042488a7587de 0xa2253bc0c11376 0x29ca205c51d0816))) (q (q (w 0xfc42154a7986ba 0x29fe4ae888714fb 0x1592540c3630de1 0x2f43d44a838c22) (w 0x1eda542c20906c6 0x8240514a7794ee 0x1284469844c8147 0x168c2d2885d0f9e)) (q (w 0x234e1048363057e 0x424f6c0e313d9 0xaa442d89ed102e 0x3041d8844314ee) (w 0x24be045892e902f 0x26ca4f6c22f11fd 0x230a53bc0a30bce 0x1cf22f3c9b30bce)))) (q (q (q (w 0x26ca543c6e709d2 0x53a32ac3630caa 0xa740a684c704ae 0x1a6c37387110cfa) (w 0x131c0a84a898e82 0x26c64d88a629517 0x298e32684190c81 0x1a6c33e81171511)) (q (w 0x82432a4a89860a 0x2a3e14e84c6951b 0x1a1c04589730ee6 0x2a4654687550d4a) (w 0x19e438d8a4f12e5 0x2a4434b87150c2e 0x26b43554a4f88de 0x1e5c12d81ea935b))) (q (q (w 0xd943e94a918b3e 0x1a1c14e87728fa7 0x1a1c08b87549527 0x1c444d8863c952b) (w 0xc143a0869b0dce 0x112c23789189363 0x248a54bc7850bbe 0x5440878923854e)) (q (w 0x1a9254bca971533 0x26345468a97070e 0xe1e00e89b108d2 0x7a42c388031531) (w 0x26b4103889f037a 0x140c4c6838714c6 0x740ab87c707da 0x13a4268871c870f))))) (q (q (q (q (w 0xfb428183870dc6 0x128c0f543878886 0x169c3fc856910c6 0xbe425c44a3840e) (w 0x112c2268331083e 0x17242f5835706b2 0x1a7431f83650946 0x1c4c39986e90e9e)) (q (w 0xe1c22087250e8e 0x13bc40b815701de 0x40a1c3c01d131a 0x1d8415386d5046a) (w 0x6141c386ed09d2 0x140c2618a888207 0x11a4527438787da 0x110c43083870f8e))) (q (q (w 0x11a45468840870f 0x29aa25cc4270a0e 0xf3c36f81fd0412 0x19fc25cc74f0972) (w 0xe1c22087130e66 0x13a43dd8760870f 0x5ec1c386ed1083 0x7440b81570206)) (q (w 0x106413583fc8207 0x1c8c35b87390c7a 0x1a6c37387110e7e 0x192a1fec3050e82) (w 0x293e1b289b189ca 0x112c2f584a31361 0x6f45204a4f949e 0x1fe431481e906ae)))) (q (q (q (w 0x13842f585df0de6 0x1bd41b282070896 0x26344098a4f0c6a 0x29ae27286ea9483) (w 0x2a3620c8a898eb2 0x2a5e3bc84e50ded 0xff44118a41151a 0xff60ab8443104a)) (q (w 0xff4520c4410f71 0x35c1af85aa87fb 0x54c22581110226 0xf7c3c287cf02a2) (w 0x16ae2cf85a507b6 0x22c45284270db2 0x1a743a687fb0cfe 0x1c4c39986e90e9e))) (q (q (w 0x2a3639287470d72 0x53c04380d3008d 0x22942cf878502a2 0x1adc33e826b022e) (w 0x1b9c388873f0e46 0x11e18287410d36 0x9ac36c85ab1149 0x1d4c35d87270d02)) (q (w 0x177c3e045ab8eb2 0x13a42b087850c42 0x1cbc345829d12e6 0x22c2d584e50116) (w 0x1b6614e84f28b57 0x16ae2d586750dea 0x7fc101835f118d 0x1f060f3844b0892)))))) (q (q (q (q (q (w 0x1e142cf85df0582 0x1bdc346826b12e6 0x1db436287790eb6 0x16ae04585ab0e62) (w 0x1aac35486d90cdd 0x218402388230b56 0x2094023ca8d0882 0x3bc08183fd02f6)) (q (w 0x40e00e881702ae 0xff60818a450885 0x16ae1b284a310c9 0x7ac0e881ad0ad5) (w 0x1fe443182bf03d2 0x81c22585eb0b4e 0x1bbc357863506ca 0x15ae0e8856a8db3))) (q (q (w 0x174416f84e90ed1 0xcc41cc82f907ca 0xd5c1ac844d059e 0xd9425185c90bd6) (w 0x21961f688868733 0x1b621fec10307fa 0x4d42848277149e 0x157236cc01d1046)) (q (w 0x1a4c354862f0fa6 0x1fc44c686d90d2e 0x1d4c21446d9803a 0x28c27285508853) (w 0x1f4e24284a30c12 0x192c1358a850c8d 0x1f4e209851d0fa6 0x121430480a312d5)))) (q (q (q (w 0x7a4138856a914b 0x169c3fc8863057e 0x1bd410388a50ad7 0x1f4c37786af0c6a) (w 0x208c209851d0a12 0xaac3f886d91026 0x55c0c2898d026a 0x40c1fe801d04ee)) (q (w 0x16062c0859e8db3 0xaac1fe87630aba 0x20410381850d42 0x1c5c39b86ed0c86) (w 0x40c00e81570db2 0x94c3fc8a1287fb 0x283c2f580d301ae 0x2a0a36cc3630896))) (q (q (w 0x4ec28e8151090a 0x99c15f86d90826 0xd8c0458a85017a 0x29fc22140bd8412) (w 0x1f4e44484a08db3 0x218e37884e90edd 0x1b62463c4e90e39 0x1604160486590ca)) (q (w 0x187e1af861e8b03 0x7f42468a5d0a39 0x1c9405e87490b02 0x22c37486b90e8e) (w 0x10842da496b803a 0x187c2244421884a 0x35c40f84210896 0x1f3c0a9815103ce))))) (q (q (q (q (w 0xaf42cf85a50f0a 0x19fc045896b051e 0x1d343fd84430d3a 0x1d1438987330dd2) (w 0x7439287470d72 0x1b0c05e868a81af 0x2a14135872f0ed6 0x25cc3c284fa817b)) (q (w 0x2f437586750dea 0x2f604583630412 0x1e142c085df0f81 0x1dc40a8841b04d6) (w 0x2a543aa86bf0ece 0x22c34386f10e56 0x14641b9879e884b 0x13ee2468a730a3a))) (q (q (w 0x9ac2c0861f83fa 0x22c220868b0f3f 0x188c0f447c1803a 0x154427d851903fa) (w 0x1d644b985650b0a 0x22c3e0879f0116 0x146227dc441003a 0x1bcc2a8c48d09aa)) (q (w 0x109427d86f509c2 0x204c00e8441017a 0x26cc2a8871a817b 0x13843c2871d0bbe) (w 0x185c38a841b12e6 0x2f438f86790d2e 0x28a05ec01d0882 0x18a442e8327110a)))) (q (q (q (w 0x1e2c2cf85a3037a 0x28e0458209057e 0x1dc40a8826b1165 0x2f2193c6f1152a) (w 0x187c3af40bd8552 0xaf43d482c1051e 0x22c0a887850b3e 0x1a844038751022e)) (q (w 0x1fc405e87170d06 0x5ec43280d70882 0x55c00e810307fa 0x8bc4ee40d7902e) (w 0x35c40b87330207 0xff6209844a8553 0x4b4212c22f125d 0x6140ab84430d3a))) (q (q (w 0x7406b88170206 0xe4c22f42a98552 0x8ec13183a50727 0x27741f680e70f8e) (w 0xf3c4a843a58882 0x13ee49f8a3488bf 0x19fc38981570971 0x110c53f801d02f6)) (q (w 0xaa440b87450e66 0xaa606b885b074a 0x17ac1d2c97904c5 0x216c27d892e8973) (w 0x1d34270874b0476 0x1ccc221869d003a 0xaa440b80d702ae 0x49609280108553)))))))) (q (q (q (q (q (q (q (w 0x138439e823b13b9 0x15ae103856a89f7 0x35a2d1c4e10ec1 0x1a9a06bc2a90206) (w 0x36c3f942a989c2 0x1bb43218703052a 0xa74309461f8eca 0x1e2e38686770e0e)) (q (w 0x187e08d82850c3d 0x46c0ab82851451 0xcae06b811b0656 0x1bda3cfc4eb0dc1) (w 0x23520d9c4eb0366 0x66c296842108de 0x1c1437d86b110ae 0xdfc52f876e8f83))) (q (q (w 0xafc0fe820909ce 0x4540a887850b3e 0x1a4c33a808b0526 0x6cc3cf84eb0dce) (w 0x5ec00e815701de 0x35c08d832b1452 0x1fd406b811b0f6e 0x3fc25c87988657)) (q (w 0x76c0a944b9879e 0x1e7e1db8799076a 0x1bf41b280810d2a 0x740ab8637040e) (w 0x1c1437d86b10236 0xf3c44347fb81ae 0x11241b08420900f 0x200c3e783890f32)))) (q (q (q (w 0x207e0d68808902f 0xafc16081eb0532 0x1e2a432c5870b4a 0x1c34213829d11a6) (w 0x824383478b8cee 0x133440b892d10ca 0x139c384878b100e 0x19dc34a86fd0116)) (q (w 0x1bec38287fb02f6 0x740ab80ef0d62 0x13bc12780d70236 0x19cc41d478b8656) (w 0x141c0a98469076a 0x19344e084b903b6 0xa54398876d0d8a 0x12e64c681570b9e))) (q (q (w 0x11d418889911371 0x12e625c81fd1102 0x1f3c21388a91169 0x16943a0867d0f0a) (w 0x173c15f808b0b3e 0x109c01d47fb909e 0x22163a0867d0e76 0x265c454c4271515)) (q (w 0x28ca459c6870ee6 0x23563c285df098e 0x23824b5c4cf0d11 0x109c41d877708ea) (w 0x238642788d512d6 0xc441ae83b70f31 0x22cc4708153076a 0x22c0fe884f09ce))))) (q (q (q (q (w 0xede3fd8209110a 0x740ab84b902f6 0x1e7e1b2879e8973 0x1924360872d0ed2) (w 0x139c1478a650e7a 0x21b23fdc98d0b9e 0x25441f884a709fa 0x10cc3fd81fd1102)) (q (w 0x742218157030a 0x46c195878b0972 0x9f445a44a781ae 0xafc2cf87850b1e) (w 0x9f633e89950526 0x21445328a7d1029 0x22c2e784e7051e 0x133c39e427d84fa))) (q (q (w 0x7f4045873b09ce 0x114441544fd8412 0x9fc27382270ede 0xa4c0a885610b22) (w 0x13f452f8687132e 0x13f613e81fd0412 0x110c25c84a702f6 0x35c08d801d02ae)) (q (w 0x19ca253c78b0656 0x139c1e444b988d2 0x1cd408c867c8b1f 0x46c253858e8f17) (w 0x202415e44a781ae 0x4540a887850b3e 0x80c321817b0d06 0xa542e781ff040e)))) (q (q (q (w 0x1d74127815701de 0x232c3b0482b8d7a 0x81c2e784e7051e 0x21460ab8643030a) (w 0x7f41048a5f0ebd 0x5ec34182930b9e 0x22c415876510a2 0x46c00e81570e6e)) (q (w 0x129c381832b09de 0x129e25386a101ae 0x1fe42b4851703d5 0xd943cc85eb0a2f) (w 0x1b7c33b817b0c6e 0x17aa415c08b02ae 0xd9409a87990ad6 0x1ac40ab8637030a))) (q (q (w 0x22f2428c08b0e0a 0x14b413184210192 0x7ac14c82710332 0x1cfa138c2bf0582) (w 0x1dac361864b0f3e 0x55c4c684e30e5e 0x1e7c103879c8f3f 0x35c00e84a70236)) (q (w 0x1e7e271868a8f3b 0x4543cf48858526 0xafc2cf878502a2 0x22ce04589028f3f) (w 0xaf23cfc8850f3e 0x1e142cf822d845a 0x22f6345811502a2 0x80c44288b309c6)))))) (q (q (q (q (q (w 0x1e740bd879f03fe 0x740ab80ef101e 0xcac12780d70236 0x2044253880b094e) (w 0x3fc4a844a7894e 0x6c390479d84c2 0x18e41b284109167 0x22ca465c71702ae)) (q (w 0x97c07f8227102a 0x7ac38e819904c6 0x1c3c359871909ce 0x4540a885650b0a) (w 0x133c38d48b382ae 0x7f4413841106c6 0x232c0bd86791166 0x740ab87110c2e))) (q (q (w 0x1be438b832b0236 0x46c48280d7094e 0x129c34b80d7094e 0x29cc18a897e8657) (w 0x1c32253c48d0902 0x16ac20c8399102a 0x22ce277870101de 0x39c13082450a05)) (q (w 0xfb445986e11197 0x22ce37e84410762 0x20ac22584f90bad 0x1c1a2ebc1570832) (w 0xf3427a84b70942 0x1c24174831b0826 0x13841ac83570896 0xf3c2e485eb0c12)))) (q (q (q (w 0x175c38688510ad6 0x1c2c27286e101ce 0x18dc10383651166 0x1ac438286fd0e02) (w 0x4d44c6844102ae 0x167c4b843cd830a 0x15943c284b78b0a 0xc1431e87b3040e)) (q (w 0x28a27ac98d0dce 0x15ae3ad8755052a 0x1fcc12b825b0575 0xaee375875b052a) (w 0x15943c284b70ded 0x81c15d85151116 0x20541cc42bb86ca 0x23b21ccc4ef0b56))) (q (q (w 0x15a40de85c5114a 0x1bac28a8a090aca 0x81c1b282bb0732 0xa54197439981de) (w 0xcbc1bf864c865f 0x48c28a84e90c92 0xe6431a86410c76 0x263422083b109ea)) (q (w 0xfb446583ed09de 0x1e1c3d94399803a 0x1cfc182863d0aba 0x10a225bc98d0dce) (w 0x1e64198842987b6 0x17242f5835703ce 0x1bac39385ab0946 0x14fa251c3650eb2))))) (q (q (q (q (w 0xcf403880170a76 0x27404d81eb0896 0x6fc2a285850bbe 0xb4c2b287850382) (w 0x128c09185151412 0x81c1b282bb0a12 0xaee4d88634802f 0x263422084b7002e)) (q (w 0x128e2c285be802f 0x1ecc10384b78aca 0x13d64c683050c7a 0x1f3c48484f10f31) (w 0x16940df841f0846 0x262c0bc849709e6 0xd943ad856b052a 0x10a20bcc7270ea6))) (q (q (w 0x79c2258799067a 0x15142ef81bf8136 0x1c9c1b285650f0a 0x151c3e781be867b) (w 0x7a20dfc72706ca 0x16942c382bf04f2 0x142419e8151037e 0x5e6103875902f2)) (q (w 0x81c0bc84b70a29 0x164414a832282f3 0x12a44bf8606837f 0x6fc3268647062a) (w 0x16fc0fe82091102 0x15942c284e10c92 0x190432585150ac2 0x5c07384f502f2)))) (q (q (q (w 0x55c07783cd0732 0x35c00e898d0882 0x6161958185026a 0x6fe1bf84e90ec1) (w 0x98a19ec7650dda 0x66419e83cd81ce 0x1bb407385be867b 0x262c19e876309ca)) (q (w 0x1e142c2859f03d6 0x190c28a82070aca 0x61438187370ea2 0x35c00e8157131a) (w 0x1f020c2c32b0882 0xb0415f81d104a6 0xc42129c1e903d6 0x15942c2825303fa))) (q (q (w 0x177c225835d0b3e 0x1c32129c9730f0a 0x21940fe8a8f14e6 0x1ac407784ef04a6) (w 0x112c1ae88030e0a 0x94e4b987850bbe 0xb0415f81d111f1 0x1c3453981fd03d2)) (q (w 0x1c2c1ed841d0b6a 0xd7c1b0870704a6 0x112c22489b306ba 0x1e142c2859f0bbe) (w 0x22c4cf89730aca 0x1c1437e87010cee 0xa02129c6b10df6 0x16942ca82bf03c6))))))) (q (q (q (q (q (q (w 0x2a419c8a5883c7 0x1e3c2258449073a 0x200c3e7813d027e 0xa4c20d81e30ab6) (w 0x1ce4182878b0cfa 0x22c04187230d6e 0x2932043c441010e 0xe5c05783390966)) (q (w 0x4fc13f844b0892 0x19f4149841b0da6 0xec439c83050f16 0x11bc3e340a98882) (w 0xa4c0518755027b 0x1e142ef80a90d02 0x15842ac8591106e 0xce6220808713fe))) (q (q (w 0x1a24197837f0d19 0x13bc33d867509d2 0x944377818a865f 0x2bc0ff82030966) (w 0x1b4c15f82bd04fe 0x20dc2c8832f0526 0x232c3c2859f0ac2 0x27fc1f683390246)) (q (w 0xcbe220801d010e 0x4fc0e0835f00dd 0x1504210827b0896 0x277447b852d044e) (w 0xafc37581ff0406 0x79c149811509ca 0x1d4c35d87270d02 0x16442ac8759060a)))) (q (q (q (w 0x1e142ef859f0ac2 0x1be220808713fe 0x20dc2c885590151 0x27fc3c285df0ac2) (w 0x1a2a054c441010e 0x29e209fc67509ca 0xafc225832703fa 0x4fc149841b0146)) (q (w 0x1e142ef859f008e 0xc7451b404793fe 0x79c47981c18892 0x105c20a85ae84f7) (w 0x23dc13dc1e704f6 0x1a14338868b064f 0x89c4ee43398cf6 0xce4149833d84fe))) (q (q (w 0x2a402380e70b7e 0x177c197806f0246 0x1e142c888370b0a 0x21c4ff85610aca) (w 0x740ab80ef04a6 0xcac22083b101ae 0x1be0c2817b0126 0xaf412889dd0dd9)) (q (w 0x16442cf827f044e 0x145414985610f0a 0x1cdc3a8868310aa 0x6140bd806f0e06) (w 0x110406b801d02ae 0x2054353406f8656 0x232c349408789d2 0x222c35583ed010e))))) (q (q (q (q (w 0x110434f869b06ca 0x21e34a801d040e 0x1aa20c2c539136d 0x18bc043825187b2) (w 0x35c03786a102ae 0x11bc35240878656 0xa4c34d88d30f8e 0x21c0bd82510cde)) (q (w 0x55c03786a10d2a 0x1be19580d7003a 0x13bc411891b1041 0xb7c39085d107ca) (w 0x112c17c84150832 0x2404387871905a6 0xd941ab831d06ca 0xec40ab80ef0c72))) (q (q (w 0x1c5438886970e2e 0x28f445340878882 0x1384410887d015e 0xb7c2e883e509de) (w 0x112c2248361072e 0x106c091870f0e32 0x1b4c479831b063a 0x21c0bd86790836)) (q (w 0x164441b85c50bbe 0x48c2b085650f0a 0x1c4430b87150f62 0x1bc38b86f90d2e) (w 0x7419583b10882 0x1be077815701ae 0x173a043c6ef1011 0x1f410380af82d6)))) (q (q (q (w 0xbe60b5828481af 0x7406b828f1275 0xcae399863d05f2 0x10842d783d10891) (w 0x14b40cb836b06da 0x76e14c826703b6 0x19d4432880312e5 0xa660b586ef0d5e)) (q (w 0x1fcc50f85df03b5 0x116c10380db0f0a 0x263431e867d0dce 0x1ccc39186b70e72) (w 0x36e195801d02d6 0x14e41b681b70079 0x364292809b012e 0x160408881390226))) (q (q (w 0x200c147815102a6 0x13bc43280d70a8e 0x1c8c399824f01de 0x7410387390d6e) (w 0x167c138403d82d6 0xe242b287850b0a 0xf543cc836d0842 0x17ac01e873f067e)) (q (w 0x18f433e820710e6 0x1c8c35b8739131a 0x7419580db0e66 0xcdc485403d82d6) (w 0x1f4a04bc50b0a1e 0x182406cc3cf088a 0x140c1a883ee81b7 0xa9c49181450282)))))) (q (q (q (w 0x1d40504139818a 0x8244a587a8836f 0x1e142cf85650b0a 0xaac246847083b7) (w 0xcae27586e684e3 0x23dc36e432f8e66 0x2c0068132866f 0xcfe1218104801b)) (q (w 0xd4601f80e311fe 0x421c4c12d12d9 0x27a097c131025e 0xbac49681010442) (w 0xa3402d80610a06 0x44097822f0062 0xcbc221835110b6 0x1ccc481806f007a))) (q (q (w 0x1860968138807b 0x27e221806f0f72 0x28c2057c08b015d 0xe2404f41018bda) (w 0x109c344409f8886 0x3bc0b58a38825b 0x28041b1891c8273 0x13ac51584110dee)) (w 0x22c0b58139065f 0x4e604f803d003a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(4,480499473145944359174848778923432426545168),(6,119857237680263),(11,2765585077696207087898784359933445701965676568),(13,20771215915279992755492794126762762269),(14,1425454),(18,128450951049373550557331463),(20,1121530463943147702),(23,1135024766727962710),(24,16443203767),(26,8966203089599835021486),(29,616566981956874076480680189984),(30,4340911080680245279775912417042463),(34,62871485144761566481203340),(35,12455106322806892967426584351508150006584163563765697974829070),(36,16644980823),(38,139103053611165),(39,91284893901607603404111910),(44,76472675504782428916056208),(46,1990686),(48,9187464939840826744985),(52,136355683942486),(53,2028404380540865417948601748922374),(54,136353804386393),(55,105564794527897),(67,450646444177638901913229738008),(71,842269348726972551),(74,1094478076094898330),(75,63140865388219903148654454255768895554),(79,7896071257492158652569),(81,279803768244499927495080149023),(84,4361104331396695290291098256408607),(87,453115373744453165981024772127),(88,127242468005662085500534803),(91,16443170982),(92,103366643810479),(94,2821381863449006470768126471806070015472033824),(96,1135009921240342615),(106,8296213655892576140887563882840074),(107,55311935208486548678107153),(108,111230362392054681878339632),(109,130573175505888748673638448),(110,1744450650320982378149293051691014),(120,47525417885100442990887960881211252750),(128,20771215915288153484462613428554760226),(129,118210050842777),(141,117660630597718),(146,842259452384067718),(150,8928926761944420720733),(151,120409073868934),(156,338956798196827644597479687968941670932511),(158,136905372655769),(159,136351656935452),(165,136905506832571),(166,37783211921949166198521888),(183,11806208973588706598929),(188,185595546902259733698288111254256696770737758428864526),(194,4371425231985412696714233838344356115507191822),(197,34458075451054093767082002),(198,2900067),(203,1819509227992186914),(206,2028404386284037923464322595741730),(207,1324087980348211239),(208,1324087979945549830),(217,5111783769271665679725228890259480),(219,62871706505693199774892168),(223,139104931807287),(224,4516380040381677784912933399249190470139002912),(225,1342097980676988938),(226,1342104577746755594),(235,212523165492200682788326650029407069528578917757329434),(237,86744596814274517147058190),(239,9298276025712023183453),(241,1059696320886729280101571313679),(243,12987052816778052313120),(249,100067437764751),(276,14020088509750865256508),(278,53174150166103597217329932446376132632),(283,1089954680358510679),(287,8966135553747701547142),(296,2031646),(297,36225235799608773995927618080261537823),(300,15237280853301016084503),(306,20771215915288153484462613427749511202),(310,1116998270905163831),(312,1139543209426526353),(317,4516380077766641104394520402734461919988809759),(318,189339823154711602318444313864992295457742024276705311),(322,6715263414508770820127),(332,2029580169203632927310978001126773447066845198),(340,16241336350),(349,136351656837136),(361,3579064710499651502097),(367,14794739153262386675778),(373,12550856854),(374,1468220762355195910),(376,96768768655499),(378,132507057856724),(380,6715263414508771090463),(382,16309231817),(384,111234457600773036735569960),(386,14429143118),(388,118210050842795),(389,14027399334),(391,136355549823142),(392,136905372598448),(393,136905372795056),(394,132506990485680),(395,1121530462466654360),(400,30226244894692669982834698),(401,8458542304514273450104985848602655),(402,16308953111),(403,2158012640530949258301878019725527681567972943620307419167),(404,124259512172683),(405,12214526030),(407,5050770638963845282243333358608398),(411,8194885798074113179567716659642400),(412,263429278824736685239438328907807781680768980328112156),(414,94908609763942933796970522),(415,806232304498425992),(418,16309133482),(419,827035228849661836432723279902),(420,14832836817),(424,824246703007867015),(442,132504641470609),(444,16107839632),(445,16443203723),(447,16980582643),(449,12470512451469814947858),(451,41875732662640146228857231525567389728),(452,120409074098333),(456,599229478014840648822615654546),(457,4908920070036438360630949676499090),(460,41376582517719672050283916771373350943),(463,309514329630138465305336471574),(464,119861331779735),(466,15975704609030874193934),(467,100059182391311),(468,127557711364185),(471,9335146994218279608473),(475,1544941848663214629093355269278374854428264527584729235487),(477,34156139337730741036646417),(478,12886081569),(484,933918),(486,118209782268057),(501,34156139337732942207516704),(503,136903761952921),(510,1585388571379499040),(517,9335115471218233794738),(518,138554573078698),(520,29319661219454985995280398),(530,56524034268912668092137503),(533,139103053766856),(542,138553297944732),(543,16376553650),(547,15089945614032249954338),(551,2332724719933924086383570313297926),(553,1292566082363998234),(557,10551929453568162258958),(559,16712081497),(561,62127843434526),(565,106115489833105),(566,1621361843598065704),(568,9335137998562219237521),(570,16711753881),(573,120409946644614),(574,129757540204718),(575,133606501990574),(577,2434171432993476226266909538533430),(580,33853944789819432706048034),(581,307042076661126502511570075692),(593,15680556703851521368078),(594,76473745654662473696542925),(595,1139543208688435344),(603,10589255339507685122062),(604,70424098393610353373347857),(611,86749614598901636551639072),(612,1675405039932162132),(613,1675407239156768852),(615,9187573055919771295889),(617,1139544311555875029),(630,1837534626315943990),(633,37783396411922745173442592),(634,35726714439102619034117273020721913887),(637,7932942225441008066638),(638,189339823154711602318444313882522531525921035608391711),(639,1032515441575152628765896966170),(650,86441553765684210439553055),(651,130872971697813208642609166),(656,14351864145614343323654),(657,75263601827462591728287792),(659,1747451633954258978),(660,14942159955973048975366),(661,15089733908562725388294),(662,1842027226129039394),(663,34155991687204313848217632),(664,1292559484488826894),(665,3547451),(666,3121439),(667,1769969632091111458),(670,3219725),(672,3318029),(673,3350797),(674,3481873),(676,3547409),(677,7895909072372517560347),(678,4464548965583463874585),(679,3350805),(680,139104530342076),(681,3449113),(682,3547417),(683,139104395854025),(684,3416349),(687,3023135),(691,14315123807345938333762),(692,3547423),(694,14499591248083033849922),(695,132505379938449),(696,1819520227806462006),(697,3187043),(698,247613398103517356856353030178),(699,3186983),(700,3350823),(701,3186987),(702,517249969341432039186687935647780430217282),(704,3813556014708317592197497857761294),(706,3481903),(708,34155991687194967395319822),(709,109962371203209),(711,712734),(712,3416379),(715,86749319824838659194716220),(716,111063225196653),(717,3350845),(718,11585118278274758623261),(720,12550758446),(721,16241336416),(723,3547457),(724,3187015),(726,1094495118525128843),(727,14942313105852063088706),(728,111526764432600378628030481),(729,12282150951),(730,15052993570294320398402),(731,133605831188693),(734,133605831123122),(736,1508768004824694864),(738,3481935),(739,3514703),(742,3187027),(743,453105701636843405805099409422),(745,3383643),(746,2842911),(749,132506319544525),(750,34155069322960886986653713),(753,1661881594719895584),(755,34156139369260889183739936),(756,23879015370781403396653070),(758,123617277192009961460531234),(759,9664208929),(763,133606837772489),(766,6936818041062713122950),(768,15569838119),(769,139104932995102),(770,309519165813032273038830600224),(773,3416435),(776,1914091971287842864),(777,616566981956874076480680198176),(778,1139544311220322487),(779,105557411618831),(780,871585959133831136440144814112),(781,12953297049),(782,15570878503),(783,41875022778305228305402149842394021919),(784,3416445),(785,16443203627),(786,2028404386283632045547957453545478),(788,3383631),(793,139104395952333),(810,34155991763780352463994912),(825,34155991763778151360233489),(840,111230510447942460804562992),(854,10551929440923711381518),(868,139104932823228),(871,37782916796576830268604448),(872,6491118845475226862268143154495502),(874,16443097184),(875,819708462857895969),(876,1139547609285222553),(879,4612122915974116933661),(929,29319698112917294823948302),(957,783705507583754289),(958,1639378441399271468),(959,8855301942176215605295),(960,12322934001327489499206),(961,136905372664009),(962,3383583),(964,1445673074652561430),(966,1117024659184681049),(967,10551947470165694996502),(968,1116992773347090489),(969,19647110820264355939139598),(970,16309354694),(971,3383599),(972,12986944725439260139551),(973,2892063),(974,9187564016834813632665),(975,5030423845294406222871223085563935),(976,102816082608270),(977,16711876797),(978,100617059221639),(979,100617059246215),(980,11806425149669892284448),(981,8855419025868775497821),(982,2482463),(983,12282380311),(984,10551947470165694996494),(985,86441775180659589822799886),(986,16309387339),(987,16644489303),(988,16644751542),(989,16712097979),(990,129753781756043),(991,10551974489564368805902),(993,100617126535334),(994,12282364079),(995,136904768675993),(996,1139547611231568050),(997,19647258394216945615552526),(998,3121505),(999,3514721),(1000,2892097),(1002,1292586425543950368),(1003,968374535333232778),(1004,120407060603014),(1005,29319845736440270149992480),(1006,2580767),(1007,102814874558598),(1008,3121499),(1009,100617126535338),(1010,29319845722916825407553568),(1011,1115169303941853409147990304052000283252965393),(1012,453113559839192391425502478367),(1013,138555109851260),(1014,1094477526070509718),(1015,12214804558),(1016,16644489294),(1017,19647258389713345988182033),(1018,117660630564928),(1019,14362787870),(1020,3547439),(1021,2821383225409059003712583618482699397448859679),(1022,138550679928919),(1023,100617260753046),(1024,139104597278913),(1025,3514655),(1026,136905573982361),(1027,16980582489),(1029,16644751456),(1030,1932097572630560800),(1031,136353804664890),(1032,16644751390),(1033,16644489246),(1034,139104933011672),(1035,39187627820238942663536384255086930921579285291022),(1036,16712098008),(1037,103366643826827),(1038,102816149790886),(1039,297135834677153674679797694488),(1040,136355683762240),(1041,136352328237120),(1042,16644489312),(1043,133055269830720),(1044,132504104698031),(1046,111230030526305587991805976),(1047,16309387434),(1048,19647258394225192422604814),(1049,3579082724901046706193),(1050,29319698112943135964528654),(1051,3416411),(1052,16309174450),(1053,1135044010932404336),(1054,2744607),(1055,24181431293125797785845774),(1056,136901747802167),(1057,1139543210634641553),(1058,12281298967),(1059,12685074598),(1060,12685074607),(1061,127556637876399),(1062,100617059385486),(1063,1134992872366907451),(1065,118209782145162),(1066,981870487116439579),(1067,14508844000472858901004302),(1068,106115422937258),(1069,102816619372691),(1070,3481969),(1071,1085495067505336465),(1072,138553096110173),(1073,133057014579312),(1074,4772522824638343840398824986836989585221943310),(1075,106393515469506790379749393),(1076,102815814008966),(1077,247607956756593337525648572422),(1078,139104597278877),(1079,10551893420373096783894),(1080,15167873163),(1082,11585073225236054728730),(1083,139102986543292),(1084,139102985756733),(1085,132506990543049),(1087,12322825909438941618190),(1088,1080959577744744497),(1089,869298093920878737),(1090,9150287669934925783099),(1091,16980582616),(1092,16711876713),(1093,309514329630138468605683433504),(1094,86441406191725022686732313),(1095,96218408665227),(1096,1080963972637270070),(1097,133603213631638),(1098,139104530219186),(1099,1292586425544015904),(1100,29319808829410534100279318),(1101,10551929440923711389721),(1102,12282151059),(1103,16443203754),(1104,1878069771875614780),(1105,16376553682),(1107,16309108906),(1108,5050629505637752159707425436549134),(1109,106115489833113),(1110,9297978704020017471542),(1111,1292586425275514912),(1112,29319698112917294823981070),(1114,10551803340134145040406),(1115,12765709902292852490266),(1116,29319808829438021958082586),(1117,136905506963639),(1118,22655015000100817937369039062872767123310774517774),(1119,29319698112943136233275424),(1120,29319698112917294823981078),(1121,13577312604388730871887),(1122,12282175623),(1123,133053792387127),(1124,106115422724249),(1125,1121515068900958361),(1126,14315123796898765725730),(1127,122407096840658888262115334),(1128,16712007769),(1129,616528295297547660582319415328),(1130,710653754063359447884152406048),(1131,139104530219191),(1132,1990866),(1133,10551929453568162258970),(1134,1017914133046411399),(1135,136905641001160),(1137,8929021365024385925136),(1138,29319845722916825407553565),(1139,136905574195416),(1140,972865490979594376),(1141,792729753094414482),(1143,15838306347),(1144,12282150963),(1146,1032498816889629418867927523354),(1147,14905419607257471377442),(1149,136905372827856),(1150,10551893412126692425745),(1151,12282380423),(1152,24181431293125797785845777),(1153,16643711054),(1155,297137347420983308888509530152),(1158,16711876725),(1159,12765709898993713274909),(1160,16980517084),(1161,16980476124),(1162,12987016787981637378080),(1163,100957333602311148436799560),(1164,131951059804241),(1165,16980533431),(1166,1121524412534620214),(1167,29319808829436374502596625),(1168,103366643802266),(1170,1558361475721682970),(1171,36271648855093902355791906),(1172,1715924790516842528),(1173,37783211944482009621430304),(1174,16712106225),(1175,463044889616714080114094374943),(1176,133606502277338),(1177,102816082509963),(1178,29319845686869884500394006),(1179,134156727894203),(1180,139104530219195),(1182,9187397371002807853192),(1183,133603213631623),(1184,121510733349021),(1185,132504104468625),(1186,15200554014284406333471),(1187,1085497266528592017),(1188,1139544862318362829),(1190,136903762043084),(1191,139104597278899),(1192,16712081624),(1193,124259445063818),(1194,114857140314784724117102651),(1195,11806479192865622130720),(1196,11806479192865622065184),(1197,16980582632),(1198,139104932823227),(1199,100059182276633),(1200,842273746773524627),(1201,136905372336209),(1202,12953321629),(1203,968374537145409671),(1204,16711876821),(1206,102816619405466),(1207,79170139185167),(1209,10551947455322220896270),(1210,702614870398582801),(1211,1414234190802927642),(1213,1950085030084952078),(1214,1950152650117210126),(1216,98416425255046),(1217,2028404386888058061867123749240838),(1218,12282355862),(1219,1067474622353146012),(1220,9335151499467107565724),(1222,9664061455),(1223,13577312602188029493265),(1225,1134992874514653275),(1226,102265051004955),(1227,1080966175620202523),(1228,9150287705671201398812),(1229,12987070831177165439005),(1230,9150566928848098377817),(1232,954875281457422473),(1233,12986944725439192760337),(1234,124256626532487),(1235,1139547611231781052),(1236,12953542816),(1237,1017933375103950986),(1238,1135026959375114270),(1239,1445673074652561422),(1241,12987016787981905813536),(1242,16241057822),(1244,136905372827824),(1245,139104932954299),(1246,16980123824),(1247,139104932995265),(1248,1134986279256858705),(1249,702640713217220636),(1250,12685074582),(1251,12282093703),(1252,79172421288017),(1253,136904768413846),(1254,100617059156107),(1255,16308953254),(1256,12282380463),(1257,16308953263),(1258,14362239072),(1259,16242098272),(1260,981870491076845706),(1261,846779546229465235),(1262,118209782366361),(1263,1089950282312196177),(1264,819684821075894287),(1265,1012654900665982928595003260938),(1266,824254949345083530),(1267,102816619511962),(1268,1094478076094898346),(1269,842270998262898835),(1270,12550856839),(1271,842273747645497431),(1272,824254950485901447),(1273,648580472037040158),(1274,118209782366355),(1275,16643940382),(1276,1490974),(1277,136905372655767),(1278,12282282131),(1279,86446239585456102966550542),(1281,85768014356507),(1282,6862891406993494630427),(1283,79167052046361),(1285,16980123808),(1286,13023757126250176700438),(1287,279803768724178316658479456278),(1288,12322780866295170981919),(1290,52780920479773),(1291,6442835983),(1292,11806425149670160719904),(1293,11806208974138932191257),(1294,1621361843598065703),(1295,19647110815760756311769105),(1296,23878056036510077672480790),(1297,16242098231),(1298,1099011913835569335),(1299,86441553675605619815735313),(1300,12214599767),(1301,16241836119),(1302,1117024664151318703),(1303,2535598341431173812536387584983106),(1304,123315045737123898500644930),(1306,986391133134405766),(1309,1288112508703596570),(1311,14362787926),(1312,16644792502),(1313,7969817686545534189703),(1315,7895909093815544946774),(1316,10551893420373096783898),(1317,13577312602188029632529),(1320,1418650926796947470),(1321,148570638399438489150583685134),(1322,117570471175457090184601610),(1323,963141229284086599958348816394),(1325,16980516957),(1327,139104932995248),(1328,11584825526706189361181),(1329,9298140877039728304144),(1331,792376528217830102324822147098),(1332,702630267856855070),(1333,119858982232154),(1334,136905506963638),(1335,1139543212782420168),(1336,122406174417886809864421391),(1337,139104395854000),(1338,139104932692121),(1339,279807093454708262015361998880),(1341,133051376656412),(1344,8855256863844516618294),(1347,16241836110),(1348,136354073067610),(1352,11843057419692470886414),(1353,9298239962829606625341),(1355,138555109589116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2081339,get4 s2081339 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2081339 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac09c86d9070d 0x27e3dc809f003a 0x23fc1318027067d 0xa7406b413981c6) (w 0x28d40b58424867f 0x216c01e801d0886 0xf6037809f0272 0x4401f81b71279)) (q (w 0x10446f8502813f 0x1d409cc93d07de 0xe1e0628141036f 0xe7601e832b0235) (w 0xacc09c84370a35 0x2a0420843d589b6 0x22c08d83d989d6 0xe7401e816b003a))) (q (q (w 0xfbc3c182e687cb 0xfc0158104883b 0x27e062809f0022 0xf9404f83730271) (w 0x187c221812b024e 0x1bc00e803d02d6 0xf660b583d8813f 0xf621f2c0c50285)) (q (w 0x6dc1f243d9883a 0x10c421683d8836f 0x187c04f808b036e 0x110c00e816b00de) (w 0x27e01e811b073a 0x1bc04f83d505f1 0x43204fc03d0236 0x107417180c70086)))) (q (q (q (w 0x31c52141b787de 0x31e1f7841d036e 0x18f20dbc21f0951 0x1bf414a801d01ae) (w 0x314082421f8e82 0x44071803f05f3 0x1d41f2812b024e 0x87c01fc1390862)) (q (w 0x27c01e806f0886 0x3141598058824f 0x18f410387fa80b3 0x110c21983d502d6) (w 0x46c00e806f024e 0x1042093c09f007a 0x22c0b580c71232 0x9c17c40c7803a))) (q (q (w 0x512013c0e304c6 0x1dfc057828f018a 0xf941a9834d036e 0x1f6400e80c70862) (w 0x10c41f240c7804e 0x1f64063813900ea 0xf5402c4027804e 0x9c22140598866)) (q (w 0x46c037809f024e 0x5ac0d94027807a 0x22c197409f8236 0x3bc04f85090656) (w 0xf408d816b003a 0xcfc33b409f804e 0x22a2063c70d0c6e 0x35c316864d022a))))) (q (q (q (q (w 0x744c680c7109e 0xedc37e40c782d6 0x11bc189412782d6 0x2bc38381fd0273) (w 0x1c3433b829d11a6 0x49c1db801d02d6 0x31e0b5801d018e 0x1f3c3f3813b0895)) (q (w 0x81c1b280d710ca 0x1c1437e86370cee 0x93c0b586b10df6 0x10bc31940d7931a) (w 0x9f4440812794ea 0x5ac00e80ef01ae 0x49c38340d789de 0x201c40b88650412))) (q (q (w 0x1c1437e86770116 0x5ac07786b10df6 0x13f400e824f09de 0x27c063844301ae) (w 0x46c0b5801d004e 0x8cc1264027807a 0x31e26a851a813f 0xa3c14a87790866)) (q (w 0x5ac3cf8049015e 0x1de2057c01d0e7e 0x221414a8941018e 0x14d42be40c7851e) (w 0x139c1da844502a6 0x1444517850c81af 0x1b3a093c5610c42 0x54408f80d51462)))) (q (q (q (w 0x139c0b580d7024e 0xacc26a809e81af 0x22f406b8779018a 0xd842548485018e) (w 0x10441ba835d06be 0x80c3b8864b0092 0x7f410481ff040e 0x1b0c39f808b015e)) (q (w 0x5ac077872f0ed6 0x138c00e880f049e 0x46c01387b90886 0x1eec39e4027807a) (w 0x1d0201ec6e709d2 0x90c083409f910e 0x1bc01e80e704c2 0x1b4201ec02707da))) (q (q (w 0x2882057c151021e 0x1e4a063c25504ae 0x31c16080d79522 0x41a093c08b02d6) (w 0x2884064813b818a 0xa6c2c08087035a 0x1abc0b580ef051e 0x1bc20d9c08b024e)) (q (w 0x6cc05181b78c26 0x49c37582990832 0x74045816b01de 0x87e44386f68367) (w 0x11040d983ed024e 0x1d5a0d9c01d07da 0x1904126c4e9099e 0x9c22086eb0eaa)))))) (q (q (q (q (q (w 0xd84244857c84ab 0x177c224844b06be 0x10642b087850c42 0x5440908a5484fb) (w 0x233413ec27d02a6 0x5ac3b386bf0e56 0x80c0ff82090116 0xbe64b1844a8533)) (q (w 0xbe2195c7850bbe 0x6f40f685870f9e 0x54412d810f0516 0x13a414c832b02a6) (w 0x22c20c81fd02d6 0x10641954299851e 0x43c1c342f98de2 0x19d431a82f902a2))) (q (q (w 0x5ac147829d0532 0x22c103820903fa 0x95c486814c8533 0x22c0b588d502a6) (w 0x106414c81b70a12 0x6de10483ed02d6 0xa6625588871075 0x20ea17cc8870ee5)) (q (w 0x112c1ae84ab14e6 0x20ea195c7850bbe 0xcaa197c7c712ba 0xfb417c832f0826) (w 0xcbc1ae83fc8657 0x161c3e782f90532 0xfb400e825b03da 0x43c10f828b037a)))) (q (q (q (w 0xfb4195815302a2 0x1e8a12dc01d0116 0x9540db825b07da 0x81c10481fd02d6) (w 0x1bc013803d0366 0xeb41c9403d803a 0x1f1c28181070476 0x39c131826110b6)) (q (w 0x110403783ed007a 0x13a413e403d804e 0x1dac397816b119a 0x82439f808b0d86) (w 0xb9a0d9c20303fe 0x1dd424981b7875e 0x1bd4274837508e2 0x192c05e82ab04ab))) (q (q (w 0x1dc40d982070ef2 0x5ac09381fd0412 0x9c39f84410eb2 0xf601e86f5003a) (w 0x16d4242839b0a15 0xd741af83610952 0x18842ef844b0892 0xf212dc5610f0a)) (q (w 0x37201ec0270206 0x138439e40dd803e 0x139427d86e684fb 0xdd453784708533) (w 0xcbe2208a6a8657 0x2ba19fc027007a 0x5ac2d387f90ad2 0x19d413886f6815f))))) (q (q (q (q (w 0x106c20c86350de2 0x1e64224836506c6 0xa3c2c0826b09f2 0x7404580af0bd6) (w 0x139401e40af82d6 0xd6c0f381c084d7 0x7b42c385c70f9e 0x7c1458021037a)) (q (w 0x5440a9810f119e 0x10642f6825b11ee 0x7f4147808b02d6 0xebc19541c18406) (w 0x96e27086f303cf 0x5ac0e086f7017a 0x1bbc0fe828f09de 0x82437886e50d5e))) (q (q (w 0x2bc103826b0c6a 0xf40138299067e 0x47406e40af803a 0x1e5c0a881eb0242) (w 0xafc3e5859f0f0a 0x70620c84f281bb 0x1bdc05e82ab04b5 0x28c37884ef0382)) (q (w 0x374103863503fa 0x5ac04586af0dca 0xcfc05784e501de 0x9c1d8803d0532) (w 0x61c0f6403d803a 0x40c01e40af8312 0x9343aa403d804e 0xe6409381fd0412)))) (q (q (q (w 0xc14380816b003a 0x232c22086eb0882 0x2f6220875907da 0xafa04fc295013d) (w 0x34c2cf8a7111ee 0x78c401878f04b2 0x299a069c12302d6 0x15843c285910b3e)) (q (w 0x27c06987b3030f 0x1cfc373812307da 0x1bf439186b70e72 0x18da04fc16b003a) (w 0x1c1a069c16b0732 0x1dda0c4c709099e 0x62414a8773099e 0x7f4104820701a6))) (q (q (w 0x34e00e812709d2 0x221c06988ad0dc1 0xf405e809f07da 0x9543b840d3804e) (w 0x76c00b877903fa 0x14541498295024e 0x34c38586f5008e 0xec40b580ef051e)) (q (w 0x2f404f808b0882 0x5e00e8027007a 0x1452069c1890c6d 0x81c0698123030e) (w 0x7409384e903fa 0x21c15e40d382d6 0x7fc10187850b3e 0x1b9437080dd0a2a))))))) (q (q (q (q (q (q (w 0x34a043c08b0d5e 0x34e0b5801d0146 0xebc0de834505cd 0x48c52983750ef2) (w 0x6cc3ba864b008e 0x81c069870b0ee2 0x21c09384e903fa 0x5ac07780170146)) (q (w 0x27c04584410762 0x74013803d017a 0x11e1f688ca802f 0xcaa043c23313b9) (w 0x1a2c3bc813b07d2 0x39c1478293052a 0x80c3b8864b045a 0x7f410481ff040e))) (q (q (w 0x22c3c284b70b3e 0x11c385873f0a2a 0x2f400b824f01ce 0x5ac00e806f01de) (w 0x1b8200bc03d004e 0x9ec19b409f89ca 0x139437786af0dca 0x1e1441b859f0bbe)) (q (w 0x27c28a82910ac2 0x27e197816b0fde 0x1e1441b85df064d 0x37405ec5150ac2) (w 0x1bbc35786e50dc2 0x27c3f7808b09ca 0x3bc1d8816b065e 0x21c3ab409f803a)))) (q (q (q (w 0x28c2069c44109c2 0x210c17341278a5a 0x21c384413b875e 0x1cf20c3c09f09c2) (w 0xc9a0c4c4e1010e 0x20dc362876d0e62 0x14543c285df0ac2 0x5ac05e41b382d6)) (q (w 0x1d9c0f38768817b 0xb3c2f441db8c8a 0x2bc05e41e7859a 0xce40d981db03ce) (w 0x177c27081fd0412 0x1e1425b88370b0a 0x14540bc85610aca 0xa4c14a81890116))) (q (q (w 0x5ac14781870246 0x34c07384ef0882 0x9c01e8017013e 0xdd409d40af803a) (w 0x81c31b84e10e12 0x374383870d03fa 0x94c04580a30382 0x3bc35886fb0dfa)) (q (w 0x93c22083b102d6 0x28e00e809f01a6 0x210c39e8375036d 0x1fa40fe82090e76) (w 0x39c054874109ea 0x2a6270816b0382 0x14542b085910679 0x2bc05181230152))))) (q (q (q (q (w 0x27c0b5801d01a6 0x5e013803d002e 0x231411d881b0021 0x1bb442d84e70ec2) (w 0x1d1400b828f09d6 0x28a43a24027802e 0x27bc3d7403d802e 0x27bc497409f8fe6)) (q (w 0x190c1a880110262 0x1cdc42d8745013e 0x1bc01e8443003a 0x110a013c027002e) (w 0x9c0ae868300c2 0x138c00b806f0ec6 0x190a013c0170e8a 0x824103875f099e))) (q (q (w 0x1643b2403d83fa 0x173c14982950d06 0x202c2738761007a 0x110c39b8a290116) (w 0x5c3a280270e06 0x202a013c06f003a 0x5742f78683007e 0x1bc2218a29004e)) (q (w 0x1d8a013c0170e8a 0x5c37684e51082 0x1d8c01e8760807f 0x1c0a01ec4e509d2) (w 0x9a01fc017007e 0x21c3b040598206 0x1c0a030c76309c2 0xfe00b803f00b2)))) (q (q (q (w 0x1d8422886d50051 0x5c376882509d2 0x1be251859280b3 0x1bc04fc8f104fd) (w 0x22c3b2829501ce 0x11043a881230e6e 0x5c0138059003a 0x11c030403f807e)) (q (w 0xfc01e86ed00b3 0xf600b8027003a 0x16437681bf1049 0x5e01e8017004e) (w 0x1002013c04900d1 0x26ca01ec403089e 0x1ff43a7403f8fa2 0x18600b89f880b3))) (q (q (w 0x19fa034c58f0d39 0x40c034406f94f6 0x5c34a8061002e 0x1d9c395857480c3) (w 0x134449640a38d7e 0x5c2c7811a8153 0x942030c06104ee 0x5c03089f9008e)) (q (w 0x18636a8518802f 0x1b8c2748a6d0e39 0x114446340af802e 0x208c00b86e3015e) (w 0x110438a40af802e 0x57c33c40bd8e26 0x209c22888ba81a7 0x3760578017008e)))))) (q (q (q (q (q (w 0x2082098c49311f5 0x1c4a09dc01701ba 0x5c06e871f09c6 0x5e057813b010e) (w 0x1a4a043c8750c91 0x37635380af89d2 0x18f209dc11502a1 0x27fa0bcc69b144e)) (q (w 0x1a7c340808b02be 0x25ca0c3c7010e6a 0x18b20c4c41b0faa 0x1a920d9c15f02d2) (w 0x92425e41b793e6 0xee408341bf8482 0x25cc0c341c1878e 0x79e237861c83b7))) (q (q (w 0x1aaa116c2850fed 0x146a126c70d0f62 0x94e01384d50c2a 0x18ba12ac1811285) (w 0x1a520d9c1b312ea 0x1c1a12cc6fd0116 0x109c507425b931e 0x1d243a7867f0e66)) (q (w 0x39c34e80c901ce 0x1a8408a88fc84d7 0x9c60ab817d0d06 0xb1c124892d0f6d) (w 0x18dc043863484f7 0x45c2b083650b22 0x4fc54481db0312 0x20140e084bf01ba)))) (q (q (q (w 0xa3c13d8a3f0882 0x91c12082490366 0x7412a898d0c36 0x1cf2043c017058e) (w 0x19f400d822b006a 0x1ce437387410d36 0xd637e87230d6e 0xb2c30d81b3010e)) (q (w 0x21e00b8a0b04aa 0xa0413f819d03d5 0x15842b285910b0a 0x1a0c0ad811511fa) (w 0x1c0c32186a10c36 0x1af439487370dda 0x9544c680870eba 0x7f4163828f003a))) (q (q (w 0x5a043c0170596 0x11440df422b9416 0xa1651f8a2b04f7 0x62214cc017058e) (w 0x57c045886306c6 0x12fc09f88131512 0x90412388050382 0x1104163861b0492)) (q (w 0x21c00b801d0532 0xa660af88b4848f 0x11fc1f684850a45 0x13a439e84e50e7e) (w 0x1d0439d84eb147e 0xb1c14782470dce 0x5c04382cb03fa 0x9ec3b040878456))))) (q (q (q (q (w 0xb1c04386ed09d2 0x18cc1bb4087802e 0x123453983150856 0x2c0d5830a8457) (w 0x10ac24081cf10f6 0x8ac161851d0812 0x25cc317422b891a 0x2a1c22589c306ca)) (q (w 0x200c3e78187131a 0x12040de81e90b0e 0x137c26a843b0686 0xb0c28e85190826) (w 0x123411589bd03fa 0x8ae00e898d02ae 0x6244b9835d0b2d 0x2a5c4098a89027e))) (q (q (w 0xa14402844110c2 0x55c14782c30492 0x91e0c0898d02fa 0x55c116c22d147d) (w 0xaea142c0170302 0x27041b28297098e 0x1e142ef844b1386 0xd940c4430b93fe)) (q (w 0xc2c31b86770e02 0xa14220886113f2 0x55c12382c5006a 0x604115801d131a) (w 0xd600b808702fa 0x19da115c2af002d 0xc2e4ff824783b6 0x8ae00b822b0589)))) (q (q (q (w 0x112c20986910f55 0x15943c2885d0bbe 0x11044fc830b062b 0x26340be8157050a) (w 0x7f40c08919003a 0xd411580170586 0x15a4185422b810e 0x218422589f90bd6)) (q (w 0x24644c6822d0882 0x5f40ab80350456 0x5c00e80870302 0x8ae0de8976806b) (w 0x182116c4a7058a 0x1c0c246822d0586 0x7f413d82c480c3 0x21d40ce876103d6))) (q (q (w 0x1d9414b828104fe 0x1ca435e875d00c2 0x18634187030dda 0x11940cec4690939) (w 0x6641748481090a 0x7ac480831b037a 0x1dec4e485dd03d2 0x21742c280610ebe)) (q (w 0x4542b085650b22 0x1a0c32186a104e2 0x263401a87370e06 0x21c0ab817d0302) (w 0x1c2a01ac017003a 0x26a2030c6e109ca 0xa8416240878302 0x4f609e8442845b)))))))) (q (q (q (q (q (q (q (w 0x66c00f80ad00d5 0x7ac0a881530136 0x17ac3fc85690a92 0x1d1421383650896) (w 0x18fc35c87250e8e 0x19fc3a786e90e66 0xb1c0ab80c10d3a 0x26fc09e84410542)) (q (w 0x21c116898d03fa 0x17ac224406b9192 0x10c08483cf12f6 0x10ec09982e113b6) (w 0x6f4144840b001a 0x137c125824502ae 0x104c36a889f06f6 0x123428e8519058e))) (q (q (w 0x8b44c681fd054a 0x7401a88c9010e 0x1e6c30c400d802e 0x6241b282ba8267) (w 0xe0a09ec13f1512 0x159c00384c50b9a 0x11241cb8321012e 0x18842ef88b70802)) (q (w 0xdb42b08785106e 0x6244b9811706d6 0x1d0433e863d060a 0x4f439187390e7e) (w 0x2184412898d1026 0x55c0608a410886 0x1ac00682a1058e 0xd404384971192)))) (q (q (q (w 0x88a003c017003a 0xa8416382c50302 0x1e0038035002e 0x9a006c1bf004d) (w 0x54a006c00d08a2 0x1e7400640358266 0x1c12089dd0596 0x186c0d9400d802e)) (q (w 0x21e42b806880d7 0x30612a898d00d6 0x186c099c15b0d05 0x1cdc35086431442) (w 0x66400681fd0182 0x2774130825f0192 0x1c00e82550482 0x121423f400d802e))) (q (q (w 0x1e5c2ff849f00de 0x1a1c045836303d6 0x74034815f0cfa 0x131c481406f83fa) (w 0x1d0433e88b5084e 0x21c12c80691442 0x74003806f04d6 0x552034c0c903fa)) (q (w 0x22c08a81eb0f5a 0x1c0c350868300df 0x98406480690e6e 0x186c42382410332) (w 0xa3c00b8007055e 0x1a60fe801d001a 0x1a4060c24113b9 0xd40db4069800e))))) (q (q (q (q (w 0x3fc13580870a06 0x9040cc82610192 0x5f40ab88470492 0x3400e8181131a) (w 0x1c15780690596 0x11a430e4035802e 0x161417484a103d6 0x4542b2890110ba)) (q (w 0x1a0c3bd89c904e2 0x1c0c350875f0c86 0x55c00680350e6e 0xb2c0c0898d02fa) (w 0x30400e801700d2 0x91428c400d800e 0x167434a4035891a 0x93422589c303b6))) (q (q (w 0x164440187cf030e 0x7ac4c685830b0e 0x114c4ff4069931a 0x21543b28683052e) (w 0x218403487030d42 0xd41114069931a 0x98c113819900d2 0x7422180e713ba)) (q (w 0xb1c0c081571156 0x1c00682c503fa 0x20342c34035802e 0x21ec0cc81e506ba) (w 0x914240825f037a 0x104c204842b0daa 0x74246851d0a32 0xb140fe82c702ae)))) (q (q (q (w 0x3240cc808680d3 0x7f40ab826104be 0x263401a82c50882 0x3400e82c70302) (w 0x9a043c017000e 0x110412282330a06 0x26d2060c26301fe 0x1bfa09ec69d0466)) (q (w 0x91449641558a96 0x54430c815482b7 0x7aa0cdc8030f9e 0x263409e819b0b0e) (w 0x3040cc815b1016 0x55c4558069010e 0x6044c682c503fa 0x5c003800d058e))) (q (q (w 0x88c01a8441003a 0x3416382c50302 0x40c221400d802e 0x23fc0978288806b) (w 0xa8401a8069845e 0x1e00b8007001a 0x3626d83170a35 0x5e0b581650cb5)) (q (w 0xd60b581770ca1 0x198432c85150ca1 0x13943b840878cba 0xabc00640c18de2) (w 0x206c4ec82608207 0x193a097c22f0512 0x19ba09ec16502be 0x4f609e865102da)))))) (q (q (q (q (q (w 0xb1c162821d0305 0x22341b188ae82b7 0xd8c08a88b082ef 0x199c32e86590116) (w 0x554524419b8c9e 0x40c157825282ab 0x1cfa081c1e1000e 0x26720dbc65d07c6)) (q (w 0x6dc04583630312 0x1cf20edc9990f1a 0xc142708899064a 0x11220f2c67d0e7e) (w 0xc542ef83630f56 0x794045830b0f0a 0x4bc0fe81db0882 0x784003815b058a))) (q (q (w 0x76e15781030882 0x146c28c83e7130d 0x79622084db0a06 0x40e08181db055e) (w 0x121428c84d50551 0x11342f2885d093e 0x76e003865107c6 0x76c35481e50019)) (q (w 0xb1435281fd08c6 0x1a6c157800702b6 0x1c09e81e10206 0xf8c385400d83c2) (w 0x6dc04385150207 0xf8c31541db933a 0x112c0db83650c96 0x26fc52d81e58892)))) (q (q (q (w 0x17ac0f080070446 0xac416282c702fe 0x5fc0fe898d0a2e 0x3415882c7058a) (w 0x9560ab82c684a7 0x94e00682b104a6 0xcd40388541032d 0xd5c02a81d3035e)) (q (w 0x7ac0f4809d0136 0x177c3fc85490c52 0x1aa41f1844d0bd6 0x18bc1b28223137e) (w 0xb140bf81fd131a 0x341588135058e 0x1a3c0f080070ca2 0x954129869b0d46))) (q (q (w 0x3c2006c00d0562 0x1be202ac5690a92 0x11044b687150f62 0x22340a88713021e) (w 0x104c488871a81e3 0x6be226844906c6 0xf3c1f188870e3d 0x1e142ef81af03a7)) (q (w 0x185c32d871101e2 0x1c0068697002e 0x25cc05e425383c2 0x177c0d740bd911a) (w 0x94c33c80bd0f0a 0x1c32d8617002e 0x3434b871103c2 0x1c006865b03a6))))) (q (q (q (q (w 0xf8c3bc400d83c2 0x145412840bd8cda 0x91a0d7c5eb0ad2 0x15a40e9c69504b2) (w 0x6be1fb85eb035e 0x189c2b481db04a1 0x26641fb82970a22 0x40e081865883b7)) (q (w 0x12141ae89470f19 0x76c0f2844b1366 0x1c08181b7035e 0x78400380bd03c2) (w 0x1cca0edc3f710c2 0x22343354247860a 0x15a41d884e31022 0x11ac32542538bd6))) (q (q (w 0x2672135c36509c6 0x1a72138c06d0882 0x91c0c3844102aa 0x1104523874e82ab) (w 0x15a40aa418790c2 0x9ee0c384490bd6 0xa0632e89951135 0x17ac2b482530d36)) (q (w 0x784003827104f6 0xaa6213868a850b 0xaee1d884e30fd6 0xb0e33e84270e81) (w 0x94215dc2bb0891 0x9462f5896f0a2e 0x15a412881790df9 0x10644e041798bd6)))) (q (q (q (w 0x5e4128c44d0892 0x5e420c81e4860b 0x7840038305017a 0x130c4a6850282f3) (w 0x12142858223091e 0x93420c8517068e 0xfdc0f08443131a 0x15a43fc81fd02f2)) (q (w 0x18842ef86290bd6 0x145c06d424d8bc2 0x112c20c89ad0ee6 0x9441e789511232) (w 0x36e1fb81fd131a 0x5e60fe8179049a 0x145c34e84410d3d 0x1a6c356865c849b))) (q (q (w 0x15a44c6824d04a6 0x94e0f080070bd6 0x88c0f582e903cd 0x18bc34d836506b2) (w 0x7f40f0898d0a2e 0x177c31482530ff2 0x18fa0f3c1fd0bd6 0x91c1b286410882)) (q (w 0x94c135890284a7 0x9c422682c702fe 0xb1c0ab81e1000e 0x1d24220875484d7) (w 0x112c06c83cf12a2 0x9341298609089a 0x192206cc98d03fa 0x9361b284e70152))))))) (q (q (q (q (q (q (w 0x215c39e8199139d 0x93432e80d109ce 0x1c0fe844d1232 0x2464416424d83c2) (w 0xf5c1d4895108d2 0x145c304824d079e 0xec40fe81e1000e 0x1a6c1eb89a2849b)) (q (w 0x36412686510c5e 0x784003898d04d6 0x55c0bf817903ce 0x1a1a06cc2c5058e) (w 0xb0c0bb8773084e 0x19a20bbc4490336 0xf3c1eb881909ce 0x5e60f0800702ee))) (q (q (w 0x1a6c3528a691365 0x5e4036419b8d56 0x78400383b102ee 0x1c1c47a868682ef) (w 0x26cc2b08773132e 0x5dc0c38155048e 0x22c14041778336 0x1a9a0bcc5690a2e)) (q (w 0x127c273848508fe 0x5e434d86a506c6 0x5540fe81e1000e 0x17ac2f2856910ba) (w 0x131c3c7415582ee 0x96433e8741052e 0x264c0cd88571442 0x97c13081990192)))) (q (q (q (w 0xf3c0ed8503048a 0x220bbc9930892 0x145433e87410d6e 0x19ba004c5eb0ad2) (w 0xb4400486ab11ea 0x21c0e98a030802 0x15a42f083f71326 0x5dc2ef85d30bd6)) (q (w 0x56c0c1809302aa 0xb140ab81fd01b2 0x260f08007058e 0x94c1d883890885) (w 0xf3c4a88270810f 0x60c1118087089a 0x4ba043c1e1000e 0x21c034c17f00d2))) (q (q (w 0x21e16282c70012 0x3660f284190179 0x784003825101b6 0x36c0bf812e81b7) (w 0xb1c004808707ee 0xf5c3a74087858a 0xaa43bc40db8cda 0x36606c825082ab)) (q (w 0x2162034c069058d 0x7f4034898d12fa 0x9f439f4069858a 0x21c03485ea82b7) (w 0x11f2004c2550012 0xf041f982e5092a 0x140422e892d08e6 0x92442382610a06))))) (q (q (q (q (w 0x240f080070482 0x9c415d827a80d3 0x1122043c1e1000e 0x21e043899303b6) (w 0x74c3c781af0d35 0x17ac142856907ee 0x90413080c9010e 0xa840348009055a)) (q (w 0xab409e40698012 0x240f0800700d2 0x6dc1b1878c8013 0x1942034c4490896) (w 0x18aa043c16902ea 0x21e043862f02ca 0x1a1a0bac9030e65 0x1c7a0bbc66702da))) (q (q (w 0xbc41384e30152 0xd8c38a871b0882 0x177c224844d0832 0x1c4430b80f10f0a) (w 0x1a5c00b87210cb6 0x784003800d0012 0x27ec507871a805f 0x91420c82610192)) (q (w 0x110428187150e22 0xf5c1f187130e3e 0x196c390802f079e 0x340048697002e) (w 0x28ea017c1e1000e 0x45447a82610ac2 0x19e4213801b044e 0x1c3c3598721005e)))) (q (q (q (w 0x1a5c00b86f90e32 0x784003800d0012 0x34004802f056a 0x1c541c48678805f) (w 0x22320bcc419084e 0x1c4c38883d7112e 0x1a5c00b865b0882 0x19e20c3c1e1000e)) (q (w 0x1c7a078c0f112e6 0x11241e783e30a06 0x185c07887850bbe 0x5e40c387150e22) (w 0x5c32d87210062 0x1c00680090d2e 0x11aa004c02f03c2 0xadc004400d8562))) (q (q (w 0x3c601587ec805f 0x298c3ad899d10cd 0x1d6a06cc1e501b2 0x25920bcc70d0246) (w 0xb941fa418782fe 0x1cf41b286488337 0x22c1b18742835f 0x19dc08b8700836f)) (q (w 0x76e270866a83a7 0xb120f2c0df1139 0x19ca0f3c2230492 0x1e3c340424d8416) (w 0x139c34e4251916a 0x270421389c284a7 0x2d605a89da84ab 0x122a135c455124d)))))) (q (q (q (q (q (w 0x59c50f427188ae 0x6e0af801a82cf 0x15213dc1910601 0x57c44c405582c2) (w 0x6260af818884fb 0x22e2140c36506ad 0xbc40542858232 0xad62d187628553)) (q (w 0x6cc32181330d41 0x6ce0ac86828267 0x298215dc07f0e79 0x8e44fa4301852e) (w 0xc2e117825e860b 0xd434b4315834a 0x24a41144035802e 0xa5438443218832))) (q (q (w 0xc9e2d387a8864b 0xc9a195c5e30941 0x113419585eb09ee 0x34c34b43278412) (w 0xcbe045873a81a7 0x2582194c1cb0651 0x5ec0a040e981d2 0x5cc0b5866e866b)) (q (w 0x5ac35440d381a6 0xcde122894e82e7 0x27a19cc5b70871 0xa5c54b409f8b2a) (w 0x9b4371433d827e 0xcfe03f862c84db 0x19321a2c1230801 0x281c350434780fe)))) (q (q (q (w 0x7aa043c0870cc6 0x1fc3df43518c02 0x286c067878886d7 0xb84171843886db) (w 0x11441a7833885c7 0x1f5447e43399262 0x1644191437786ca 0x283a1c1c5610647)) (q (w 0x1d521c3c165019e 0x14f42f843938412 0x1d4428a86a0872f 0x1c5c50a86828733) (w 0x86c0fc439b81a6 0xd3c269843a873b 0xea619c893108a2 0xce422888d71049))) (q (q (w 0x1a6c1b186a4875b 0x1cd44618754875f 0x17942e9885d068a 0x90c08480690bbe) (w 0x11a418c837d078e 0x144c3ca88a3097a 0x1742fb82ef090a 0xb9c209893108a2)) (q (w 0xeb41d48437086a 0xeb406981098672 0xd402088e881a7 0x134020c157077a) (w 0xce408483ad01a6 0x21a069c339102a 0x42603481571106 0x118442e84691185))))) (q (q (q (q (w 0x114417785e5090a 0x1fc406081091262 0x15444558413104a 0x30619c82b1009a) (w 0x304162800d0445 0xea419c82b10aa2 0xac42a8400d81a6 0xea406983390183)) (q (w 0xac60bf88828213 0xeb218cc4511459 0xadc18c801d0012 0x205408480d3001a) (w 0xbf4026400d8672 0x3600683390752 0x27a404a80650249 0x34e1d08260812b))) (q (q (w 0x42617981a708cd 0x224a092c7cf1365 0xbce24081cd10a6 0xe861d183ab1449) (w 0x966104825903d1 0x1e5438384690bcd 0xbbc2fb84850082 0x1bf4209893105fa)) (q (w 0x10619c800d009a 0xce41bf800d00c1 0x1fc10a879285df 0x5ce0b9876285fb) (w 0x24e21bfc6d70dd9 0xbbe19c82ef08a2 0x1c0a1d1c3b90f91 0x10600683a90082)))) (q (q (q (w 0xeae155893f0129 0x10ec1a7834305e5 0xeac179c2ef0742 0xd0e17783390082) (w 0x741d480c10631 0xadc00687030012 0x3617783430672 0xbcc04a80eb05d5)) (q (w 0xce41a1800d054a 0x34c40a400d85de 0x256266823b144a 0x25341a782af134d) (w 0x133404a80410a06 0x3619c82ef001a 0x10627284e90ee9 0x10437984e10de9))) (q (q (w 0x4401581fa812b 0x27c2060c23904ba 0x7dc00e402b8056 0x7de12082c481a7) (w 0xbbe0a7878f1409 0x9aa179c07f02a5 0xc66250849f03ba 0x45c19cc4410ead)) (q (w 0x33c39e8363126a 0x1d8406e86890cd2 0x93c511817f0302 0x35c3d4434382ae) (w 0x5ac3b040d78412 0x82406380d68743 0xd8c3b040c78116 0x140c12482c681af))))))))) (q (q (q (q (q (q (q (q (w 0x10451183ed0753 0x1fc0c483388757 0x277c3b080dd0d12 0xeac0c0817d0c92) (w 0x1cf412789510ede 0x5f60208a2307da 0x95c2b482f30d4d 0x854525852f0c12)) (q (w 0x1c7439e864913be 0x25443b7815702fa 0xeae0208a2307da 0x143a1d6c41b0671) (w 0x44452b43b7853a 0x53c0a985270226 0x136c3bb411184ae 0x26cc2f08621076e))) (q (q (w 0x5ec3448761075a 0x5f438e873d0756 0x130c4a8876f02ae 0xfb428384690a06) (w 0x442089c0411446 0x44613384270faa 0x17142ef85370309 0x15943c2829b0a8a)) (q (w 0x1fc10a82f30f96 0x41c125880482f7 0x44c0208a2307da 0xaf401f876e820f) (w 0xfe39e80410c26 0x1a2438481290bf9 0x4a6147829d052a 0x5ea0c2c2a70bf9)))) (q (q (q (w 0x1cc01f864904ce 0x1da40a281410826 0x32408980ef0d82 0x1dbc063801d0252) (w 0x4439e80dd12a2 0x1c7408380e501c2 0x10451183ed02fa 0x1cc0a14141849e)) (q (w 0x141423980431282 0xe7c3ab81410492 0x4406481850e12 0xd8c08380e501c2) (w 0x25443b780c7003a 0x93c06e817d0e3a 0x44c47480c50e7a 0x10e0208a2307da))) (q (q (w 0x4ac49a84190ead 0x32406e8043021e 0x41c07280e10022 0xfb44a8876f06c6) (w 0x1cf4020824f1446 0x121c10786108087 0xfc4d981110bca 0x1b043968769084e)) (q (w 0x1a2201fc73d06c6 0x74094803f0086 0x444a8876f018e 0x1cf408380e101ca) (w 0x1c740208a2307da 0x1d8412780dd02fa 0x10e4438776807f 0x10451183ed007e))))) (q (q (q (q (w 0xfc1d080dc807f 0xfe127817d0e3a 0x13641f081010eed 0xb9c225879911ce) (w 0x286c1a5835d129a 0x177c1ba89b90956 0x11bc0fe82030b3e 0x1dbc3c986490f0a)) (q (w 0x31c045816710de 0x104360872d0ed2 0x9a4067873d1446 0x1d8401f866902c6) (w 0x31e4a6895080e7 0x86c4dc84ab0696 0x74511804108de 0x1ce12780dd00e6))) (q (q (w 0x2fc09b81470d11 0x155450d80fb051e 0xd3408785eb0b4e 0x25341a488c1089a) (w 0x33c5118041079e 0xfc334816304d2 0xf8422385b4817f 0xf842da40e187ba)) (q (w 0x2ac43540e587ba 0x1efc07d80850112 0x11342f585690aaa 0x384080c0cf1182) (w 0x1cb43b4820f0426 0x19a40b182690d82 0x1cf43b08363007e 0x23443cc4107865a)))) (q (q (q (w 0x14bc2d284690f9e 0x9a402081070582 0xd8c01f866902c6 0x14ba083c73d0ec2) (w 0x4461b181631112 0x253408886c101c1 0x9a43b08a23020e 0x10439e803f0cd2)) (q (w 0x230a070c7690e5a 0x18a442e89170666 0x44e1b185df0bca 0xcc419d85c1122d) (w 0x17d423681131366 0x84c22383630b76 0x44436084eb02c6 0x1d843b78a23129a))) (q (q (w 0x1cf401f866904d2 0x3843b4804109ca 0x19a43b0810707c2 0x84c080876f007e) (w 0x41c4a68111041e 0x1da4039876f06c6 0x288c02086c10e5a 0x19a40b182690e7a)) (q (w 0x93c06e8761007e 0x12ac05f895080e7 0x1e4c3b781fd08de 0x19240d7807f05fa) (w 0x9a40b1876100e6 0x374067873d0082 0x1ce01f8669049e 0xd9405fc45f0899)))))) (q (q (q (q (q (w 0x177c3b080410e7a 0x1fc0b081530f0a 0xfc33480cf0e7a 0xb9c4a6896881c3) (w 0x87442f837506e6 0x10423780e10c92 0x4b41a140e19446 0x238c165410182fe)) (q (w 0x1c740458107803a 0x1c741d480408223 0x10408087608083 0x1c74070876f0eee) (w 0x192412780dd00e6 0x4061d686888083 0x288c0bf83430ec2 0x1cc38e80e10ede))) (q (q (w 0x230a089c24f01ba 0x814100846d0efa 0xbb401181071442 0x15b42f985f90b72) (w 0xcc41ee83e10b5e 0xd641ab89b3089a 0x1e1442e85c50bbe 0x1d843df81650aca)) (q (w 0x142408980d70222 0x139439687690082 0x19a4067873d09d6 0x1c74070876f007e) (w 0x192412780dd00e6 0x5fc08083428083 0x17ac2b487bf0222 0x1d840b28363089a)))) (q (q (q (w 0x288c3248041079e 0x1dbc01f86690e7a 0x374039871d01c2 0x8440384041849e) (w 0x400c809d0132 0x15b42a185b905da 0xf741f083310b6a 0x60c22689b3026a)) (q (w 0x19a439687690ec2 0x1a2200cc3670126 0x644d983ad12ca 0x15142758a230ec2) (w 0xd641ab87850bbe 0x5840a985650b8a 0x1fc01f8669019e 0x3843b7804106ce))) (q (q (w 0x93c06e80730e3a 0x1f1400e40198e7a 0xfa020c1fd007f 0x102039c1fd0416) (w 0x207a020c2bf1432 0x7ac15f82c103ba 0x21742c2859f0936 0x35e10485650f0a)) (q (w 0x5ba06ec0b70a05 0x1cf2070c115135e 0x29cc3bb41018116 0x44611889f4820f) (w 0x1bcc01782090e39 0x241a089c7610032 0x274225833b0376 0x15142ef849f0942))))) (q (q (q (q (w 0x54c2b2878510ba 0x1cc15d836f02d2 0x1d8439687690c92 0x6437989510ede) (w 0x38c0e589808253 0x694426898504be 0x1cf4045801d01c7 0x1a22095c0190de6)) (q (w 0x5ac0af871d0c36 0x212400e412d8ec2 0x4de0c082c7005e 0x221c38489590eed) (w 0x1f1412f81fd045e 0x1d8409b871d034a 0xc620a0c0190de6 0x35c0d8800506d2))) (q (q (w 0x50436d811310ae 0x1e1442e859f0082 0x1b043b481530aca 0x1c7409689510ede) (w 0x643798761026e 0x1403c812a800b 0x138c35383cf0252 0x1d841e883d707a6)) (q (w 0x160248237076a 0x19a2024c3630e79 0x1dd41f180d7800e 0x4ae3b081e10253) (w 0x10a096c08b06b1 0xb0415f826f0bda 0x279a021c6c10ed2 0x7a4384810f037a)))) (q (q (q (w 0x1e143cb87b302a2 0x1bcc017871d02d6 0x112a09bc7610032 0x16d40a0c35f082e) (w 0x4dc2cf85df0086 0x110439e87570116 0x5ac09580070cd2 0x1da40f0802f0e3a)) (q (w 0x1d8400c86f30e5a 0x143a586a7079e 0xf8c1e686688087 0x1d2c3b08775034a) (w 0x4ae00c86f3000a 0x37209bc0e71309 0x1d84017801d034a 0x50e00c86f30e3a))) (q (q (w 0x9140ab84b90a01 0x7f44718849058e 0x740d287c504be 0x1bcc38e8761005e) (w 0x50e0a183cf0032 0x238c384812b123d 0xbc00e87c5062a 0x11043ab873d0ec2)) (q (w 0x64379871d0d4e 0x1f12095c143004e 0x4ac3b781438432 0x1bcc38e802f003a) (w 0x1132095c7610032 0x15142ef809d01ee 0x15943c2821505fa 0x54c32481af0e7a))))))) (q (q (q (q (q (q (w 0x4ac3b08079011a 0x643e286f2828b 0x5ee1e1850682cf 0x104c302851f0eed) (w 0x914384865506c6 0x8bc3b78479108e 0x212c233846908de 0x97c4c080330056)) (q (w 0x7f400c86f3034a 0x4ac353816b02ce 0x25120b3c73d0ec2 0x2340a981af0f0a) (w 0x140e5884d00f2 0x5ac00c86f30e96 0x5f63b0812b0d4e 0x11bc4a883c31095))) (q (q (w 0x1dbc0a289cc830b 0x4ac353816b030a 0x5f407386690ec2 0x6437980c902ce) (w 0x59e0d7844c828b 0x6437981451309 0x5f6065852a828b 0xd433482730f25)) (q (w 0x261406480e70d4e 0x9c09582b70ec2 0x7f442680790eea 0x1bcc0a281a503ea) (w 0xd43c941858032 0x1bcc06480e70d4e 0x4ac15b87610032 0x644c286f28363)))) (q (q (q (w 0x7d60b586a68377 0x6140dd81cb10a5 0x643798145004e 0x2de05b892c828b) (w 0x1a9c0a281010db5 0x2c00780ec830b 0x4ac0fa8760801f 0x1cf4506844c8377)) (q (w 0x1b6c3b084ab06ba 0x1a9c0dd80c9028a 0xd4c1a781488423 0x3fe1f982e701fe) (w 0x11940cc8a210e79 0x15bc47d80ff061a 0x137412586df0d12 0x24b44a887770492))) (q (q (w 0x11bc10881fd12b6 0x51436d812b0ec2 0x1401381bb0192 0x1cf207fc6a70e96) (w 0x6ec3538005036e 0x1d840a286db0192 0x3fe3a580ff0ede 0x1d841f083dd0085)) (q (w 0x120a108c1450db6 0xf8c1f0821587ba 0xd5c226844b0662 0x8561f18214846f) (w 0x15c413988f70361 0x51436d812b0d82 0x1bcc0738669030a 0x1da400c80ff0762))))) (q (q (q (q (w 0x16bc20a83388363 0xd7c10a84490362 0x1da439e823706c2 0x19a41d887610e5a) (w 0x6437980ff01ce 0x1e142ef85650b8a 0x6ec064818502a6 0x8440b340ff8d4e)) (q (w 0x6437980e70cd2 0x177c09582070ec2 0x192403e81530f0a 0x3240a286db01fe) (w 0x59a0c2c6a70376 0x1d840c2874b000a 0x1f40a987850bbe 0x1a9c07f86490376))) (q (q (w 0x3fe0a286db0192 0x14400f81ad1305 0x5440f581e9015a 0x59e2b487f902a6) (w 0x1da416082bf0202 0x1b6c09586c10e5a 0x11342f585a7028a 0x148446641018ec2)) (q (w 0x544056802100a6 0x22c437812d06ae 0x15a431481010e7a 0x1da422685eb0bbe) (w 0x4ac3b086c10e5a 0x7b2010c1450db6 0x22c29480510342 0x15a443780ad0ff2)))) (q (q (q (w 0x9e40e240538aee 0x14c000801f03da 0xaf447b88cd0af6 0x64360872d0ed2) (w 0x4ac0ff82030116 0x1b6c2b4886f0ff2 0x13ca000c73d028a 0xdd453740539462)) (q (w 0x1da402987770952 0x40609587610e5a 0x14a402885b303d9 0xe540808275019a) (w 0x14b429b85af0b1a 0x1b04396876911ee 0x7f407f80190de6 0x51436d81ff0406))) (q (q (w 0x409582b9015a 0xd743fc856910de 0x51436d808b035e 0x8439e835f06c2) (w 0x16bc47b40018ec2 0xdd424982e7072a 0x9943bb81018952 0x1da400085eb0892)) (q (w 0x1b6c09586c10e5a 0xd840d7835d028a 0x1d84010873d06be 0x1da4080400183fa) (w 0x1b6c09586c10e5a 0x1dda080c1fd028a 0x1cb43b48101024e 0x7fc10187610d82)))))) (q (q (q (q (q (w 0x112409581450db6 0x42d287cf0203 0xd7c1b081af06ba 0x63b080210e7a) (w 0x5443c285df0201 0x22c0d7835d0002 0xd7c1b081450db6 0x63b080210e7a)) (q (w 0x2b400f80510a55 0x21bc0a881eb03d2 0x7e04587850f2e 0x1462f6826f01ad) (w 0x7c2cf82c1057e 0x1da424687771462 0x1b6c09586c10e5a 0x8439e8361028a))) (q (q (w 0x142056c0010ec2 0xafc0a286c10ed2 0x1ddc518812b0582 0x1da415f828f0a3a) (w 0x104c09587610e5a 0x28c4489877680a3 0x2b4028859f003e 0x1b0439687690826)) (q (w 0x1cf41b081450db6 0x7e00087610042 0x17ac2d381670581 0x400f84490fca) (w 0x1cb43b4873d0116 0x1b6c09587610d82 0x10a000c6a7028a 0x25443ba83df07b6)))) (q (q (q (w 0xf3c0a286db0ec2 0xbac1928052803f 0x1b0439687690a5a 0x4ac3b080190de6) (w 0x7fc101810701fe 0x1d84188877507be 0x7f409581450db6 0x35a00fc001003e)) (q (w 0x184a010c1450422 0x10643ba84ed0bda 0x1104334875707c6 0x643608769000e) (w 0x80c002874b0ec2 0x51436d80010042 0x136447340058256 0x1d8400287770252))) (q (q (w 0x81c324856f079e 0x51436d80010042 0x1df2000c01f0256 0x9dc027400592b2) (w 0x16cc0a286db0226 0x15ec2fd80050e12 0xc64293852d05ae 0xafc24f81b903ba)) (q (w 0x169c3fc885d0582 0xcac22685eb0bca 0x6437986c10ed2 0x44c07f812b0ec2) (w 0x51436d80010ede 0x660dc826a800b 0x1dbc3b080490009 0x12419340058002))))) (q (q (q (q (w 0x1dbc0958761000a 0x160a286db0002 0x43b781130041 0x600281450db6) (w 0x169c1608167057d 0x3ec055814e800b 0x7d4000401f8196 0x1202000c7610256)) (q (w 0xd8c41a40218696 0x12620c83fe8087 0x3b2027c23913d5 0x2438b40518056) (w 0x2ae0d488dc80a7 0x9b2056c6030d51 0x58c38b40d78f22 0xbbc38040fb806a))) (q (q (w 0x58c1b640ff84a2 0x92412084be8203 0x44e20c8448820f 0xe3a093c1d90a21) (w 0x13042de80bb081e 0x2ee11a81bf0512 0x16d2094c41b0805 0x4a2095c3d107a6)) (q (w 0x75443541298232 0xb0400f81b5002a 0x254a00ac15301fa 0x88c162401f88a2) (w 0x5600a82bc81fb 0xbc40fd808d0449 0x5743c482be825b 0x23ac0fe82a10e36)))) (q (q (q (w 0x1a1c08786a5051e 0xa3412f81a30fbe 0x8bc4c2804f0192 0x7ec02f80c0809f) (w 0x13c143828b04ba 0x1c1a027c1c9130a 0xc02060c7550246 0x45452841458fba)) (q (w 0x1f442b41638602 0x198c07d86a080fb 0x139c0004035806a 0x861a0802081f7) (w 0x28420b3c9ad0d41 0x1d7a0c2c86f107a 0x275a0d0c9191392 0x2d400841a38882))) (q (q (w 0x23fc42c82a1039a 0x274205ac22f04c2 0x320d6c519048a 0xabc0d6400d8882) (w 0x121448c83ea835b 0x26f410b81fd02ae 0x6b415788291416 0x6b612f83370826)) (q (w 0x1e448c87d502a5 0x139c3a441af911e 0x1dbc35281af10a6 0x26f410b8157035a) (w 0x8cc50582630192 0xcdc20982af1052 0x26120d6c1a504be 0x85c3e241af8192)))))))) (q (q (q (q (q (w 0x1a3409d86aa8363 0x110440541b58e1a 0x6ee17987368373 0x7ec01587bd1301) (w 0x1d440918283037a 0x6ec2b085910346 0x261411380c90d42 0x190c4e981a513a2)) (q (w 0xb14163821702ae 0xae05a87031092 0xba4039819d1095 0x50c3af89c906b2) (w 0x21742e2873700fe 0x121432181bb0aca 0x1a840ab80c90056 0x2124163402b8362))) (q (q (w 0x1cc015898480e7 0xb941a783908057 0x18c2218481092a 0x273402f81ad03e2) (w 0xac3d380e70022 0x1f1410c89fd130a 0x18e4e88233034a 0xa0c37e825b0c6d)) (q (w 0x17ac2f2853310ba 0x51c48c810f089a 0xf3c1f982e500ee 0x9c281831708e6) (w 0xcc0de884b08d2 0x2d4076800f00a2 0x7f44fe88490056 0x90c12282270432)))) (q (q (q (w 0x18c0c189d10466 0x1f1410b8157130a 0x15c0a34051834a 0x11dc4e6805f05c6) (w 0x212c06e8011035a 0x11041e583c101d6 0x90c031818300a2 0x21244fe8219042e)) (q (w 0x26140d287c513a2 0x1f2015c0730056 0x146321877b010e 0x15e015802f0039) (w 0x1b52031c02f0d41 0x24b415a4073805e 0x1f601580570daa 0x1b5403e8233087d))) (q (q (w 0xc4a02bc02b00ae 0x1f63e286f1123a 0x7403e87c50de9 0x1f60fe820f03fe) (w 0x39e17b82fb0931 0x1cda075c1451169 0x3f20a1c01d005e 0x3f6156896502fe)) (q (w 0x3c20a1c02b0285 0x5a41bb402d805a 0x3860ae80e081e3 0xabc00e80730a35) (w 0xaa400e40738056 0x27fa0a2c4410056 0x56411984ff0ac2 0xa5c03182b50116))))) (q (q (q (q (w 0x1d9438187510232 0xbc43086830cc6 0xac00e80fd000e 0x1cc0a18057016a) (w 0xf2c0764063828a 0x11944fe82630066 0x126c0f584690332 0x4ec2b2885d0b0a)) (q (w 0x7f424286a10116 0x282c4de851902ae 0x1a0c0a18007055e 0x1c0c36a875f01fa) (w 0x2d4015801d005e 0xcc0dc843c8067 0xac00e80fd005e 0x1aaa031c05700c6))) (q (q (w 0x3f43414073868e 0x324350808b02c6 0xc2c13182270e06 0xbc3b2814304be) (w 0x1a0a076c033003a 0x55c0ac82c7055a 0x1a0c0c5830081fb 0x8b42c8817f0e06)) (q (w 0x8142b084ad0596 0x54c4eb81fd0402 0x22c02880fd1442 0x32406f86630d42) (w 0x29c118826113ea 0x3b40cc81a90022 0xbc3af875d0eca 0xcc0a1824f003a)))) (q (w 0x16c44c740518056 0x190c33186a10ea2 0x3b2053c75f0e06 0x79c280402b8056) (w 0x2724040858908d2 0x664031877b0c86 0x74017875f0286 0x6fc02b034a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(2,71946493676246668789299004826024402958),(3,1425561),(4,100611824025647),(6,16309264599),(7,117657945956491),(10,239478555724302879372056982676053456799775627191435274),(11,864774697848676383),(12,4427691495237410455586),(13,2535548817783202240660741470543901),(14,1425454),(15,133605293899914),(16,14027432106),(18,128450951049373550557331463),(19,16644980950),(20,1121530463943147702),(21,131954348843174),(22,1094477526070321287),(23,106115153797167),(24,16443203767),(25,139104328622263),(26,12886147105),(29,616566981956874076480680189984),(30,57491443542417847953778846112267059206),(31,12282363950),(32,11806740428032691372064),(33,34155733468823776454246414),(34,62871485144761566481203340),(35,136903627563161),(36,12765709902292852555850),(38,139103053611165),(39,1080966727188471920),(40,131954348843146),(41,105565397712943),(42,1072082975572320985181528924174),(43,16174817463),(44,138552827887740),(46,1990686),(48,136351925583930),(49,16644579511),(52,106394622792095407274688544),(53,869278850386501665),(54,136353804386393),(55,195612359634028520365793452054),(57,1134986279256711183),(62,540467693036642349),(67,10201727009),(71,842269348726972551),(74,16644980918),(75,63140865388219903148654454255768895554),(79,15791237168294584082458),(81,72539681625894416395108392),(83,39881261899400711359704170851761258518),(84,16712098033),(85,124257096319111),(86,139104395132958),(87,12214755358),(88,127242468005662085500534803),(90,12953542839),(91,136905372393638),(92,103366643810479),(93,133605831131323),(94,9298275989428407902297),(95,12987629356696400953376),(96,8855419042361449373723),(99,136905372655820),(105,96768432914478),(106,8296213655892576140887563882840074),(107,1116998272919207993),(108,871585959134110364018242494496),(109,9298122867041077305433),(110,136903694672038),(111,131954348843152),(112,19647221500728248306376718),(113,100617059246222),(114,123314123386405014953541657),(115,1657386792527667271),(116,968376736504135827),(117,37781108803955435071840278),(120,3579082724898160984081),(125,1982551),(127,86446239720617418101612566),(128,2398346975798534291481),(129,9150422813660022513722),(131,16309174461),(132,124259243778183),(136,14429905043),(137,12987070831177367224352),(141,117660630597718),(146,15827815375333176762400),(147,14020088496554242351149),(148,12765583798203610259485),(149,123314123386405015691821122),(150,8855301942727717208203),(151,981888085410635932),(152,1139547611097333965),(153,10470162465),(155,118209782341785),(156,16712081584),(157,10551803340134145040398),(158,85772108308513),(159,136351656935452),(160,12986944727088460570656),(161,12953509966),(165,136905506832571),(166,37783211921949166198521888),(170,9298275991627162722397),(173,16644980814),(179,138553095594014),(183,11806208973588706598929),(185,136347495440417),(186,16644751438),(187,8855139800492855271457),(188,9298140900131283918875),(189,1121523864994111639),(190,1012654900665982928595003195398),(194,23879015370789649801011222),(195,12953297041),(196,3579078221848289452046),(198,2900067),(203,1819509227992186914),(205,1117012018358452376),(207,1324087980348211239),(208,16107307089),(215,12282355735),(217,702614320642777113),(218,86447494099214436525146126),(219,279803768576604364068803043350),(223,16309305533),(224,968389929100058772),(225,1342097980676988938),(226,1342104577746755594),(233,8043618171433854951451),(235,212523165492200682788326650029407069528578917757329434),(237,136349643333656),(239,9298276025712023183453),(241,1059696320886729280101571313679),(242,12282175635),(249,100067437764751),(251,12953477296),(271,1121515066685882422),(276,14020088509750865256508),(277,1414234198319259674),(287,8966135553747701547142),(291,6040502350),(294,34155991763778151293124625),(297,14362239006),(298,9297861653862831333457),(300,91280762078642418556985386),(312,37480722217142522764345388),(317,13578425000094364835885),(318,3579078226246335963158),(320,12322861933837510909966),(322,29319808829438023770046493),(332,10551974491763392094230),(344,869298093920854161),(353,1134992874514653262),(361,3579064710499651502097),(367,14794739153262386675778),(373,12550856854),(374,1468220762355195910),(376,96768768655499),(377,10551893412126692392977),(378,132507057856724),(380,1121528263107117168),(384,11585118260681968443421),(386,118210050842771),(388,118210050842795),(389,12550856870),(391,136355549823142),(392,136905372598448),(394,12550856879),(396,7464223873908349414736343473651746),(400,37783211944481459865616416),(401,1032515439619671655611281924127),(404,124259512213643),(405,34155991763778153507848224),(407,1080925486374445071),(410,56825306493165181198278796),(411,16980345011),(414,9298276005923229507643),(415,5756032712776511356943),(418,12765561280206010277919),(424,11142878294670003527694),(437,86441775126610894857117713),(444,16107839632),(445,16443203723),(447,100059920646177),(449,710651029405472784137509625887),(451,279803768724178321057532600345),(452,120409074098333),(457,8855418989581737271343),(459,2957581),(460,86446239315251122252668960),(461,12886179873),(462,1085463728604979342),(465,9335174031209475530930),(466,15975704609030874193934),(467,100059182391311),(471,131947905556510),(477,34156139337730741036646417),(478,12886081569),(484,933918),(503,136903761952921),(518,138554573078698),(533,139103053766856),(542,138553297944732),(543,16376553650),(557,10551929453568162258958),(559,16712081497),(566,1621361843598065704),(570,16711753881),(573,120409946644614),(594,76473745654662473696542925),(612,1675405039932162132),(613,1675407239156768852),(633,37783396411922745173442592),(650,86441553765684210439553055),(656,14351864145614343323654),(660,14942159955973048975366),(661,15089733908562725388294),(662,1842027226129039394),(664,1292559484488826894),(665,3547451),(673,3350797),(674,3481873),(676,3547409),(678,4464548965583463874585),(679,3350805),(681,3449113),(682,3547417),(683,139104395854025),(684,3416349),(687,3023135),(691,14315123807345938333762),(692,3547423),(694,14499591248083033849922),(697,3187043),(700,3350823),(706,3481903),(709,109962371203209),(712,3416379),(716,111063225196653),(717,3350845),(720,12550758446),(723,3547457),(724,3187015),(726,1094495118525128843),(727,14942313105852063088706),(738,3481935),(745,3383643),(746,2842911),(749,132506319544525),(758,123617277192009961460531234),(773,3416435),(777,616566981956874076480680198176),(781,12953297049),(784,3416445),(785,16443203627),(786,2028404386283632045547957453545478),(788,3383631),(810,34155991763780352463994912),(868,139104932823228),(874,16443097184),(960,12322934001327489499206),(962,3383583),(967,10551947470165694996502),(970,16309354694),(972,12986944725439260139551),(976,102816082608270),(977,16711876797),(978,100617059221639),(979,100617059246215),(981,8855419025868775497821),(984,10551947470165694996494),(986,16309387339),(988,16644751542),(993,100617126535334),(994,12282364079),(997,19647258394216945615552526),(998,3121505),(999,3514721),(1003,968374535333232778),(1005,29319845736440270149992480),(1007,102814874558598),(1008,3121499),(1009,100617126535338),(1010,29319845722916825407553568),(1012,453113559839192391425502478367),(1013,138555109851260),(1016,16644489294),(1018,117660630564928),(1019,14362787870),(1020,3547439),(1023,100617260753046),(1024,139104597278913),(1025,3514655),(1026,136905573982361),(1027,16980582489),(1029,16644751456),(1033,16644489246),(1034,139104933011672),(1036,16712098008),(1037,103366643826827),(1038,102816149790886),(1040,136355683762240),(1041,136352328237120),(1042,16644489312),(1043,133055269830720),(1044,132504104698031),(1047,16309387434),(1048,19647258394225192422604814),(1049,3579082724901046706193),(1051,3416411),(1052,16309174450),(1053,1135044010932404336),(1055,24181431293125797785845774),(1058,12281298967),(1061,127556637876399),(1062,100617059385486),(1065,118209782145162),(1066,981870487116439579),(1070,3481969),(1072,138553096110173),(1076,102815814008966),(1078,139104597278877),(1080,15167873163),(1083,139102986543292),(1084,139102985756733),(1087,12322825909438941618190),(1091,16980582616),(1093,309514329630138468605683433504),(1094,86441406191725022686732313),(1096,1080963972637270070),(1098,139104530219186),(1104,1878069771875614780),(1105,16376553682),(1107,16309108906),(1112,29319698112917294823981070),(1117,136905506963639),(1119,29319698112943136233275424),(1120,29319698112917294823981078),(1121,13577312604388730871887),(1127,122407096840658888262115334),(1132,1990866),(1133,10551929453568162258970),(1138,29319845722916825407553565),(1143,15838306347),(1147,14905419607257471377442),(1149,136905372827856),(1150,10551893412126692425745),(1159,12765709898993713274909),(1160,16980517084),(1162,12987016787981637378080),(1164,131951059804241),(1165,16980533431),(1166,1121524412534620214),(1168,103366643802266),(1170,1558361475721682970),(1173,37783211944482009621430304),(1174,16712106225),(1177,102816082509963),(1179,134156727894203),(1188,1139544862318362829),(1190,136903762043084),(1192,16712081624),(1194,114857140314784724117102651),(1195,11806479192865622130720),(1196,11806479192865622065184),(1197,16980582632),(1198,139104932823227),(1199,100059182276633),(1202,12953321629),(1203,968374537145409671),(1206,102816619405466),(1209,10551947455322220896270),(1216,98416425255046),(1218,12282355862),(1220,9335151499467107565724),(1226,102265051004955),(1228,9150287705671201398812),(1229,12987070831177165439005),(1232,954875281457422473),(1234,124256626532487),(1236,12953542816),(1237,1017933375103950986),(1238,1135026959375114270),(1241,12987016787981905813536),(1244,136905372827824),(1245,139104932954299),(1248,1134986279256858705),(1249,702640713217220636),(1250,12685074582),(1251,12282093703),(1253,136904768413846),(1256,12282380463),(1257,16308953263),(1258,14362239072),(1262,118209782366361),(1264,819684821075894287),(1265,1012654900665982928595003260938),(1266,824254949345083530),(1267,102816619511962),(1270,12550856839),(1275,16643940382),(1277,136905372655767),(1279,86446239585456102966550542),(1288,12322780866295170981919),(1291,6442835983),(1292,11806425149670160719904),(1293,11806208974138932191257),(1294,1621361843598065703),(1296,23878056036510077672480790),(1304,123315045737123898500644930),(1311,14362787926),(1327,139104932995248),(1328,11584825526706189361181),(1332,702630267856855070),(1339,279807093454708262015361998880),(1348,136354073067610),(1353,9298239962829606625341),(1355,138555109589116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2081339 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1a8404585310275 0x1bc35040ed82ae 0x3b416389c50192 0x1c0c06f81870d06) (w 0x6640d2801d005e 0x1e8a037c1430056 0x89c130800f0782 0x4ec2b085910602)) (q (w 0x1a840ab81810116 0x1bc0fe82c50596 0x1a0c38187650286 0x18c02880df030e) (w 0xac0d2801d005e 0x3e02b80b50066 0xae09e81b30cc5 0x20bc17a83370819))) (q (q (w 0x4243ca80110396 0xe2c1e28385097a 0xbe00688a308a2 0x72c41782f50819) (w 0xe2c1e280110f2a 0x42426b84d511b2 0x17540a8403388a2 0x13cc32d40518802)) (q (w 0x208a02bc66d0cd6 0x53438f40638a9a 0x35c02b80630ef2 0x1cd409186fc80af) (w 0x73c00f40638d36 0x27fc0e98150803f 0x2d60b9871e80df 0x1a9206bc2950201)))) (q (q (q (w 0x1b5421f40df865e 0x3b6412823313a6 0x3419b83a3110d 0x4061dc881881fb) (w 0x42607684d1097e 0x29a06bc0d70e2d 0x198c067846908de 0x1a0c0bf86ed0d42)) (q (w 0xb1c0fe815701d6 0x198c06780d703ee 0x1bb440285010246 0x8d411982410e06) (w 0x3f43b28109044e 0x1d4439b80ed09a2 0x1a32053c4410d42 0xb4c13e864d02fe))) (q (q (w 0x19b41638179019e 0xee41f681070296 0x1d6c37b8741079e 0x110407e88190d56) (w 0x200454b40d7814e 0x2a5a06bc00d01ae 0x35e06b84d109aa 0x15a40f4862300dd)) (q (w 0x22c03485eb0ff2 0x5fc10e801d10c2 0x7f41638157042e 0x1ed2034c249058a) (w 0x18d42858833090a 0x2a2427286210832 0x142403480d90bc2 0xb1c0ab84d10986))))) (q (q (q (q (w 0x1be26887f10492 0x11040378033000d 0x134440980d7014e 0x68403f818880df) (w 0x604414868b0c96 0x1cfc16380070c36 0x17ac2b4836a81d7 0x1a4076c0d90c96)) (q (w 0x1bd439f80eb0cd6 0x55c03786a90eb2 0x11042688249058e 0x1a606b8509014e) (w 0x19ac0b280ed0e7d 0x741c3877080df 0x3ae3548217043a 0xab407f83830e15))) (q (q (w 0x3ac162828f0542 0x19ac0b280cf00de 0x1d6437a873f03be 0x1394037c5090d52) (w 0xa8419186e0819f 0xac400e40eb851e 0x14241918515067a 0x12fc087892481db)) (q (w 0x3b437082350512 0x17842b485d301d6 0xf8c08985eb0bbe 0x1bac32b841902ca) (w 0x1b82067c06f019e 0x1fc3d88451126e 0x1902075c4e50c6a 0x3ac375866106d6)))) (q (q (q (w 0x21c06c85eb0ad2 0x1fc40378509019e 0xee4451406f9026 0x1a403780879032) (w 0x1be22080a701ae 0x1bc067c02f000d 0xf04086406980d2 0xf1c085406f820a)) (q (w 0x92c12184bf0772 0xa74495406f80de 0x35e54b8823027e 0xce0038033019d) (w 0x2f44cc829d1045 0x14202bc05701ae 0x45c00e837d0116 0x1fc409f802f1146))) (q (q (w 0x29c54480570986 0xcc02e80690736 0x2252019c44110c2 0x34019833708a2) (w 0xcc26880868067 0x15e26a886c8067 0x114445183c508cd 0x2c00f4087848a)) (q (w 0x11040f080870356 0x914017400b846a 0x20e2005c00b003a 0x168200fc40106fa) (w 0x17642b481510116 0x2a2454b8419003e 0x3402b805d0fe2 0xa240878441014e)))))) (q (q (q (q (q (w 0x2c01982a7050e 0xbc080814a805f 0x13444028660805f 0x1c0414a8a891436) (w 0x17437587150eb6 0x1a4019800d00ae 0x10fa043c02f0882 0x1f8411440cf8016)) (q (w 0x1840918295003e 0x130c2688a971046 0x15c005805d019e 0x29c0348033001a) (w 0x4943aa401f805e 0x2a24043803b0b4a 0x1cd438a875b0e02 0x1a40538441003e))) (q (q (w 0xbc006803300ae 0xbe268843e803f 0xee220800b1512 0xec20c802f152d) (w 0xcc02b80a7003e 0x1ba00fc00b001a 0x52426b80751342 0x55c0058107097e)) (q (w 0x7c01a80c5077a 0x704006803300d2 0x7c0ab8035018a 0x982005c0690066) (w 0x20e40058233078e 0x2792005c00b0466 0x3c51f400d83ca 0x22ec014401f8236)))) (q (q (q (w 0x72c096402989a2 0x11341b08a30805f 0xbfc0eb40338892 0x19f414987108077) (w 0x1e404580d280af 0x3ec185801e80bb 0x112c01d844880c3 0x167c2ef82bf057a)) (q (w 0xa4c2b087850ab2 0x26e41a583108077 0x8f405987fe80d3 0x21e06a812a80df) (w 0xc3a053c2090655 0x28740f540b3834e 0x2067c20b0942 0x7bc01040d388a2))) (q (q (w 0x356247806911f6 0x248206bc17d01c9 0x69c04740d9821e 0x3ae0078826811f) (w 0x260401780b71041 0x27440d28263138e 0x2de426800f13a6 0x72c11887d704c5)) (q (w 0x3ac4e881a5016e 0x2de00786cb13a6 0x159a075c16105e5 0x18d2076c415082e) (w 0x130400040fb93c2 0x3fe005800081fb 0x252080c94d110d 0x19c02f884d114e))))) (q (q (q (q (w 0x1bc016801080bf 0x3a44e38010805b 0x21340d2802d004e 0x2c3dc402d80be) (w 0xb6016805f812a 0x3a4008822f12cd 0x17c01689e680cf 0x14c05b402d8392)) (q (w 0x2e00587f500a7 0x17e0ab89650279 0x2014c4510051 0x1334000406f8976) (w 0x4161c6800081d3 0x2083c23b0001 0x8fc00041099032 0x43640a80008217))) (q (q (w 0x208dc91b0001 0x12b401341259176 0x4ae0df8000804f 0x252096c4ad02b5) (w 0x2ec0004095895a 0x2a605480008177 0x2030c4ad00c1 0x274c000413d8b5a)) (q (w 0x2e0058000827f 0x20a1c8d90001 0xd8c45f40018052 0x26ec220843c8053) (w 0x51604a894d069e 0x243c0a4c4410dd5 0x24ac2ef84af0ba6 0x1bdc14e84271336)))) (q (q (q (w 0x51433a83cf12ba 0x1bb434983ed0056 0x85c162402b812a 0x1b8c15089a90306) (w 0xae04a83ed0056 0x28640fe80690de1 0xa3c15286e30fca 0x21dc22485eb0b4e)) (q (w 0xf3c22086eb0836 0x2534015801d028a 0xfb432b86ed02da 0xe9c4b941458cea) (w 0x15a40a4801d0d26 0x51437b899b0bd6 0xfb432b86ed02da 0x2540158675079e))) (q (q (w 0x516170819a8057 0x174c14188ef0251 0x11242f585df0a66 0x464142841b0966) (w 0x1b841e784910292 0x19d4376816d0056 0x1a4a08cc095129a 0x24ac29984b10602)) (q (w 0xa5c4cd84270bd6 0xf3c0b681190dee 0x1bb401586e10cea 0x4661f680948057) (w 0x28fa015c02b0cae 0xae015812989ce 0x257208cc1190251 0x720a4c94d086e))))))) (q (q (q (q (q (q (w 0x1bc418d8a190b32 0x1b8c25786130fb6 0xa3c15183210a22 0x17ac2d380950832) (w 0x52e08985e10c42 0x1bb20a6c95f0cad 0x56633a869302be 0x5620adc37f0dc5)) (q (w 0x5340ad81598c36 0x2544a68a3e829b 0x1104094415b89ce 0xd8c09886f082bb) (w 0x1b9c1ae815b0dda 0x2ba0afc6f7012a 0x17ac2b486e70a2a 0x574375815f089a))) (q (q (w 0x1bb40a683cf0dc2 0xaac43b415f8d8e 0xac21b815f02c3 0xd620afc15b0dee) (w 0x2043fc862906a2 0x113431a85eb0bbe 0x7f447d835d06e6 0x2474034848f0dce)) (q (w 0x1bb40a683cf0de2 0x58e04a86c702b6 0x11a405381870dc5 0x820b2c14d079e) (w 0x11940cc81ed037a 0x17ac3fc86c7074e 0xd62010c14d122a 0x59401082e9074e)))) (q (q (q (w 0x1b1c0ad802b06f2 0x177c3148363092e 0x5340b186ed122a 0x162c2324021879e) (w 0x292022c0450142 0xba423281f30b16 0x10e02280790086 0x1a4c1d382090009)) (q (w 0x594021817f0dc6 0x1b9435786ef00ea 0x24542f5836305c2 0x33a021c3cf029a) (w 0x121c0258071072e 0x26c04e8281060e 0x93410583bb0102 0x217401080430c6a))) (q (q (w 0x17943fc85490c52 0xd8c48a85eb0bbe 0xac09a814d079e 0x1b1c0ad832d0dda) (w 0x28fc1f684ef02be 0x1b9c0b1809509ce 0x248404787de8043 0x10e375814d0296)) (q (w 0x10c37b843702c1 0x1bb401583cf0882 0x1a2021c02102b6 0x52c06c40458436) (w 0x1b9c375863505a6 0x52422080430dee 0xac0a683cf0252 0xae34980210dda))))) (q (q (q (q (w 0xac0ad81190289 0x39c43c827e8057 0x14cc20280290966 0x21742ef85d30bd6) (w 0x1202014c9150bca 0xc6c248851d0456 0x106407686f70052 0x1b8437286ef0826)) (q (w 0x53448a85eb0a66 0xa0c0e881c28053 0xa41a284b304fe 0x174c29085290afe) (w 0x17ac2ef80cb0a66 0x1bc41b189151182 0x3ec0448085008a 0x53437286af0dce))) (q (q (w 0x4a41f686570246 0x784349802b0dc2 0x841e786ed02b6 0x1bdc09888908043) (w 0x1e141ae85df0226 0x48c01087b11162 0x56c376814d079e 0x8601586e10d26)) (q (w 0x254010815d0dd5 0x27040b8844a8043 0x1c92014c7650c9a 0xae27484eb01fe) (w 0x10e16882cf0091 0x138c39780d30249 0x3fc01586e50e4a 0x12607f8442808b)))) (q (q (q (w 0x1c92025c29314c1 0x1d602284e70882 0x10c3958a5f0e61 0xe9441b81fd0412) (w 0x13842e485c30e5e 0xb3c1668a110116 0x3c3878699008a 0x1c9c01586e50e52)) (q (w 0x612021c72300ea 0x1a640b582cf059a 0xac372800f0e1e 0x10c06487230e52) (w 0x1cac1ce863a8087 0x1e0403f807580f2 0xb342e4872306b6 0x69434c8729059e))) (q (q (w 0x10c366802b0dca 0x1e041b280748103 0xb3c166835506b6 0x23e1b184a080eb) (w 0xa44160872b0032 0x1bec0fe839d057e 0x1fc3d081f90c76 0x5ac16a86b500f2)) (q (w 0x2042d3870f0d32 0x1d427086290bfe 0x1ca402186cd034a 0x11401586e5001e) (w 0x1140d78152808b 0x3c387869902d6 0x1b3401586e50e52 0x1c8c04085690086)))))) (q (q (q (q (q (w 0x19402d83348057 0x2e274800a8087 0x2e00580530dc5 0x116042812102a1) (w 0x16e01580cb13c5 0x142a027c04f0e0d 0x19620c81130f9a 0x2dc3e181fd01c1)) (q (w 0x78427586ed034a 0x1fc220801f000e 0x190c35086830e06 0x91407e40758e6e) (w 0xca4008810500de 0x1c037c0d30166 0x1104273801e8103 0x24440aa40818102))) (q (q (w 0x192c08a80f10826 0x1d438586a90d16 0x110400f84e30102 0x1c42040c44102ea) (w 0x98400782270096 0xa6446d80c90dce 0xfba04dc5690a66 0x1d042098951094a)) (q (w 0xd7422f899b0892 0xb0a050c67d017e 0x113422583cf110e 0x26c2f580a10342) (w 0x1a6c37e867d132a 0x1d40998441003e 0x139c086409b8102 0x109c19f8a688143)))) (q (q (q (w 0xecc1ac807380e6 0x113422583cf0142 0x2862e481330342 0x9542e4887f0899) (w 0x25241f740a580e6 0x29427380e9021a 0x26c05081330826 0x110400f80750102)) (q (w 0x143c27384c88143 0x183c4438029052e 0xd7c31b86450b5e 0xf4c1e889c306ca) (w 0x284224844b079e 0x4cc220801f0c4e 0x26c04084ef00ea 0x98407d40298056))) (q (q (w 0x4ec11388db0192 0x191400d81150532 0x270431b862f0c62 0x6e01589c306ca) (w 0x54408f80870899 0x108c34286770ce2 0x1cc0da842714d2 0x110400f801b0896)) (q (w 0x15a404d80750266 0x113200dc02b0052 0x20403a8133100e 0x10ac25240298036) (w 0x246444383f107de 0x1d400d802906ba 0x89c025401b8102 0x3ec00782610c72))))) (q (q (q (q (w 0xa6409d88db0192 0x18dc317862d022a 0x3244c286e08053 0x1fc179845b0276) (w 0x1f140fe816e8097 0x11043fb81e1016e 0x1c0258695000e 0x14cc01485a70136)) (q (w 0x1d400d85eb0ad2 0x12e220801f0266 0x116c06489850ce9 0x12c337807f05e6) (w 0x17ac2b485330052 0x1c03a809b0036 0x6e0998441003e 0xa64d588711265))) (q (q (w 0x1bc2025c4e901fd 0x1ce07f84e913da 0x2a4c2b084af1141 0x43c3ef815100a2) (w 0x1dcc20c89e70ee6 0x177c403844880a3 0x1f7c0a887ab0f0a 0xc2402889e7021e)) (q (w 0x37c3aa875f0de2 0x3fc22080730096 0x1122025c01d0d4a 0x14aa028c7ab02ee) (w 0xac16f40738056 0x20601585ae80eb 0x15b2043c02b0acd 0xac290409b8056)))) (q (q (q (w 0x29601588ce8143 0x25a05bc02b04e1 0xac00240978056 0x2fe01580e4800b) (w 0xca00ac02b0029 0xac01d40338056 0x33e01586248077 0x35a06cc02b01d9)) (q (w 0x3fc05d402b8056 0x14e00780528177 0x1e642258417017d 0x37e0bd89ca81af) (w 0x1dcc3f584e70151 0x2a600f874106c6 0x33c148807d057d 0x54044826f04e6))) (q (q (w 0x169c2b4855502a6 0x1e6446085eb023e 0x19b406d80d10152 0x1d04362876d049e) (w 0x1c840b58277003e 0x38c0034015801e 0x1e4064815280fb 0x1f6003807d130a)) (q (w 0x2174234808f1075 0x11ec0fe85651096 0x5ac23a87c500fa 0x1d0400787210f4e) (w 0x1f600387650d56 0x24b202cc44100b1 0x6dc3b9808f8062 0x3443868315003a)))))))) (q (q (q (q (q (q (q (w 0x5c33680db002a 0x1d3c02c800f00fa 0x1d943a086ab0882 0xdc200ac4410fd6) (w 0x2842e5807b010a 0x105420b80d90136 0x88406f884a802f 0x11a405786a9001e)) (q (w 0x124352865509c2 0x7f4350869b0882 0x11bc1e089ca80b3 0x1384354807b92a2) (w 0x16405784410092 0x27da02cc4410092 0x106c33782b30d92 0x104c02486a10d3e))) (q (q (w 0x166220805902ce 0x13841e788870d51 0x4bc057407d91ca 0x1f414782930d2a) (w 0x1a8434f866f0836 0x40203ec4410092 0x2a615986c9086e 0x12403e84e10d52)) (q (w 0xc0c00c407d8882 0x167c2ef82c1122a 0x1a5c00780ae8033 0x1104024807d019f) (w 0x33e067804880fb 0x82400e87c5015d 0x1f406780490d4a 0x2b203ec44100b2)))) (q (q (q (w 0x110403e804909c2 0x138409c86a880fb 0x2b622080590092 0x2b43528209007d) (w 0x2bc02c800f0d2e 0x206a01fc4410092 0x6a4008828f045e 0x169c182830b057e)) (q (w 0x112c44585eb0d2a 0x26b4355803f0d3e 0x2bc02986a100fa 0xeba01fc4410092) (w 0x1aa401f835d0622 0x124350805909c2 0x117440e403f8882 0x1a406340298052))) (q (q (w 0x253406a846480b3 0x1a62378951077e 0x19a017c02f10a5 0x19e3f181a5038e) (w 0x110402480690259 0x694017898480d3 0x13a4373802f801e 0x1a603484410092)) (q (w 0xa5403ec0a90e81 0x24007812d00ae 0x12437e84e90dce 0x1cdc034801d0882) (w 0x13a43f486e6815b 0x824188873a818f 0xd7406380cf83fa 0x2b404f87cf01ae))))) (q (q (q (q (w 0x1adc39c80c900b6 0x13a43738009025a 0x1c32e86fd00c6 0x110402483b1048e) (w 0x7401f80830e6e 0xf0406e408380d2 0x78a063c263013f 0x20c0a78803015a)) (q (w 0x18c27486e70012 0x1104024803f0dfa 0x18e39b8069003a 0x33c296835d01ad) (w 0x1adc39c820303fe 0x256403e80568107 0x167c2ef8083057e 0x2403187b10f0a))) (q (q (w 0x13a409686e7001e 0xfc22080490dfa 0x7439b83b1048e 0x2603480070cba) (w 0x15e0f581990615 0xbac1bd83c10a05 0xc2c18281a90022 0x1104024812d0012)) (q (w 0x2427486e68013 0x282004c4410092 0x1ec3bc4063823a 0x110402484e11222) (w 0x144054877280d3 0x110402484e10ee2 0x1124089841300d2 0x5c01e405181de)))) (q (q (q (w 0x5440a780890196 0x104c20c8068802f 0x20e044803c80fb 0x132056c11712e6) (w 0x1a2c3bc80690aae 0x1ec220804909c2 0x48c4b6870a809b 0x20c0a84069821e)) (q (w 0x2b434580690107 0xfc03d86c300fa 0x110402484e10012 0x304027804a80fb) (w 0x3c005804b8246 0x1242708771007e 0xd8400b40c18882 0x174c03e86bf0182))) (q (q (w 0x1442f585df0ad2 0xfc220804906c2 0x110402540178012 0x22c422404b807e) (w 0x17ac2b488b1029e 0x1dc40258051889a 0x1242708009007e 0x12e007800b0882)) (q (w 0x138401f807b00d1 0x144034c4410092 0x1a2a03ec009007e 0x1384028811700f6) (w 0x1104024803f0012 0x5e00b804b00fa 0x964017c02f0039 0x17d42bf827b038a)))))) (q (q (q (q (q (w 0x1ac402d80a50082 0x54c06480cd05d6 0x2c220804909c2 0x1fe42d38497001e) (w 0x15a402285e510ba 0x48c00489150bd6 0x22c0174041807e 0x125c01f80510082)) (q (w 0x5e00b800906c6 0x7e417887a50121 0x81c064801d034a 0x15a402a80eb03fa) (w 0x1fc049800f0016 0x1c2017c03f0012 0x151404e8099041a 0x23f41768565006e))) (q (q (w 0x21c1fd85430b52 0x50422580d7063e 0x17242f5828106b2 0xbc1b2807f0312) (w 0x2401f83b106ca 0xf841ee800f0016 0x166c14f402f802e 0xde20c8417017e)) (q (w 0xbb418e85a9010d 0x177c314835906ae 0xaf410780370896 0x54c06680f30582) (w 0xf742d385690f62 0xde1b1818907c2 0x83c23680b71185 0x77400c40418426)))) (q (q (q (w 0x10415f84a1093e 0xbb43c280030b3e 0xfec2d485f102a2 0x112c043809b0832) (w 0x18241ac83570282 0xf7401b85c90bd6 0x127a001c36307c2 0xa7a00cc609016e)) (q (w 0xafc16080f30f1e 0x6600c85a70ad2 0x474250855f029d 0x64402d807308da) (w 0x166c2f88019031e 0x106c20b80bf0136 0xd8c1f083dd0832 0x660018089010a))) (q (q (w 0x9bc28386c30631 0x169c42e82bf0582 0x19542f585e508d2 0xf841e780190896) (w 0x6940fc401986c6 0x22c00e801903fa 0xe270800300f2 0x3d44e882270161)) (q (w 0x6940fc81fd0582 0xe042b187850b3e 0x7401580a1029e 0x105c03c808b010a) (w 0x6641f83e101b2 0xbb400c812100c5 0x661f080d90b52 0x274426582270969))))) (q (q (q (q (w 0x72015c1eb003a 0xde0fe87c511ee 0x8c1fc818d0056 0x16142e2835906ae) (w 0x54c2b085650c16 0x138400c8089019a 0xfc004800f0016 0x10641d884410092)) (q (w 0x183406c85730102 0xf741f0841700ea 0x221c3614019802e 0x138420c80190d8a) (w 0x11040248017079e 0x1a44a8868a8033 0x138404180ad0182 0x5c00183e1079e))) (q (q (w 0xfc004800f0016 0x15a41d884410092 0x112c2ef85d30bd6 0x254436140198032) (w 0xf3c27080190d7e 0x3c00580170006 0x1104024803f0012 0x16c0a740198762)) (q (w 0x21a40814023808a 0x123401d84810222 0x3bc03d80bd009a 0x1dc2015c00f0016) (w 0xc6c04b802b05f2 0x10042018013095e 0x158441b8621007a 0xd741e784e10046)))) (q (q (q (w 0x64222835f017e 0xec4007800b0006 0x2400b83dd07c2 0x4e2208049007e) (w 0x13c237821b0c95 0x1f2a011c84b0f8a 0x18842f68197024e 0x3e2015c1530ac2)) (q (w 0x30c015826f0072 0x54c2b185530a9e 0xaf40ea829e8057 0xba401240398582) (w 0x7a400e819f0046 0x65c01b82bf03a2 0xac01c826f01ee 0x15943c285850b3e))) (q (q (w 0x16c039808902a6 0x48c090811d022e 0xbc27084e90026 0xfc007800b0006) (w 0x11141d884410092 0x15e41f083dd0102 0x641af80bf0b36 0x1b0a009c0170012)) (q (w 0xc00986bf00f6 0xec4007800b002e 0x1242708009007e 0x254437840038882) (w 0x255c05c86e08027 0xa3c16081fd09d2 0x1bdc28782b9057a 0x1284104801d110e))))))) (q (q (q (q (q (q (w 0x140c28384c308d2 0x17842d3885d0c42 0x25422585eb0bca 0x5e1b184e90042) (w 0x2400b8419043d 0xc04a80210026 0x4e220804909d2 0x744aa80290dc1)) (q (w 0x17840fe82090c42 0x1bdc20c844b0caa 0xd8c2748021012a 0xa3c287401788d2) (w 0x17840fe8621058a 0x1bdc20c844b0caa 0x130c2348363110e 0x254428185070de2))) (q (q (w 0x4c00580198042 0x13a40048003012a 0x72001c4410092 0xf042348985014e) (w 0xd8c443895b079e 0x13a437580530012 0x12427080030eb2 0x1ec3aa40138882)) (q (w 0x1bac27087590026 0x110402484e90006 0x69404f89848027 0x1d5410488308047) (w 0x272c380846f052a 0xe4c510402585d6 0x66401280c913f6 0x740458053018e)))) (q (q (q (w 0xfc00484410046 0x1bac3ac80130eb6 0x12427084e90006 0x254405140038882) (w 0x10640328a77079e 0xf9c4e289888027 0x221c05484db0782 0x8c00e80130eda)) (q (w 0xb6c22b84590012 0xb7416c8193032a 0x14c270876b0ea6 0x12427480030dde) (w 0x142f540038882 0x1ec33382091366 0x110433080530832 0xc02386530cca))) (q (q (w 0x24011801d0116 0x2a43274005807e 0x110433083630312 0xfc004808b0006) (w 0x4c03d86668027 0x8c00e80050cda 0x1a002c003008e 0x12400281db026e)) (q (w 0x221a001c0030882 0x12427480950042 0x1b8a002c0030882 0x141c00c891d002e) (w 0x2543758021000a 0x124004800309d2 0x8c3b140038882 0x13a4376800589c2))))) (q (q (q (q (w 0x4e00184410092 0x1bb40f58199018d 0x15942c28a1709d2 0x7427087630732) (w 0x12400487030026 0x1d7a00bc0030882 0x5c0fe820900b2 0x4c00e84e10ec6)) (q (w 0x13a4376800f0e2e 0x4e22080030092 0x19c3af82090039 0x124270876300b2) (w 0x3c38b80130882 0x25b442a40178006 0x43c2208003007e 0x7ac00e40198026))) (q (q (w 0x161418587c50332 0x5c00c81510aca 0x17200bc013007e 0xfc00b808b0b42) (w 0x1bb2004c0130012 0x124004801789d2 0x15a004c0030882 0x640a885650b0a)) (q (w 0x7450b84e90dda 0x1104001803f0092 0x2600481fd0026 0x2422080050091) (w 0x12400180170006 0x13a40a640038882 0x1d8a002c035001e 0x13a427086ed008e)))) (q (q (q (w 0x11040248003000a 0xb2410b806a800b 0x34057400982ae 0x3600384410092) (w 0x7ec27481a50d25 0x1240068043011a 0xef41cd80c50882 0xc00280070012)) (q (w 0x340b5800a801b 0xc00280070012 0x3c27481588013 0x53427280b48017) (w 0x90412489dd100a 0x110402480090016 0x17c01a40098006 0xe00480050006))) (q (q (w 0x28fc00f80310a05 0xc22140058006 0xc273865e8013 0x1b41e781088017) (w 0x2e0058003001b 0xf5c03683cf0009 0xc4ea80030016 0x72002c003001a)) (q (w 0x9a005c88d005a 0x4e024800d8006 0xca00bc00d0235 0x7fc10185df0a5a) (w 0x22c44687cb0f0a 0x7200cc29501a2 0x5c00a8019027e 0x1dac00680050e16)))))) (q (q (q (q (w 0x1cfc007871f0d86 0xc3a680130d52 0x11241c48154802b 0x1cfc00587850bbe) (w 0x46c001874d0d52 0x4c0068005002a 0x34c055810a8017 0xc00f813d020e)) (q (w 0x2c271800d0026 0x2c001880a8017 0x72005c00f006a 0x2c3dc400d836e) (w 0x138c335400b8006 0x2e00580030cbe 0x139c00f808f147d 0x343a440138006))) (q (q (w 0x141858013034a 0x139c00f8a3f0016 0x139c39987450006 0xbac51f40058006) (w 0x139c00280c9003e 0x1600580010006 0x36002800304a5 0xd400680050791)) (q (w 0x3c0018128800b 0x40054005800a 0x6940304005800a 0x4a400280070006) (w 0x86c4d240038006 0xca408280110166 0x1c00180d30286 0x6c005c009000a)))) (q (q (w 0xc00080050012 0x51c2ed8076801b 0xca4207840700de 0x34c0a1800b0256) (w 0x31400480070006 0xc000800d000a 0xc06980ba8003 0x2)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h79 h90 h92 h95 h97 h103 h112 h115 h117 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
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
  have u119 := (R u127 (R u117 (R u115 Z2843 115) 117) 127)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2081339 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1186,(R (R Z2299 u47 47) u61 61),Z3827⟩,⟨Z310,(R (R Z1471 u31 31) u61 61),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3951⟩,⟨Z600,(R u34 Z1811 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4055⟩,⟨Z820,Z2083,Z3536,Z820⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1230 u84 84) u86 86),Z2342,Z3874⟩,⟨Z401,(R u90 Z1527 90),(R (R Z2884 u55 55) u64 64),(R (R Z3972 u79 79) u112 112)⟩,⟨Z633,(R Z1875 u53 53),Z3317,Z4078⟩,⟨(R Z941 u51 51),(R u98 Z2145 98),Z3615,(R Z941 u51 51)⟩⟩,⟨⟨Z185,(R u90 (R u82 Z1319 82) 90),(R u127 (R u111 Z2420 111) 127),Z3908⟩,⟨(R (R Z483 u2 2) u26 26),(R (R Z1631 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),Z4011⟩,⟨Z718,(R u98 Z1932 98),Z3378,(R Z4113 u103 103)⟩,⟨Z1037,(R u111 Z2203 111),Z3680,Z1037⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3930⟩,⟨Z542,(R u98 Z1735 98),(R u63 (R u59 Z3019 59) 63),Z4034⟩,⟨Z782,Z2016,Z3462,(R Z4138 u112 112)⟩,⟨Z1129,Z2241,Z3759,Z1129⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1191,(R u111 Z2304 111),Z3832⟩,⟨Z318,(R (R Z1496 u95 95) u125 125),(R Z2776 u53 53),Z3958⟩,⟨(R Z615 u92 92),Z1824,Z3177,Z4062⟩,⟨(R u18 (R u1 Z836 1) 18),Z2102,Z3543,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1247,Z2354,Z3881⟩,⟨(R u1 Z408 1),(R u90 Z1533 90),(R (R Z2909 u119 119) u128 128),(R Z3979 u79 79)⟩,⟨Z652,(R u117 Z1898 117),Z3325,(R Z4085 u112 112)⟩,⟨(R u115 Z963 115),(R u98 Z2157 98),Z3620,(R u115 Z963 115)⟩⟩,⟨⟨(R u1 Z200 1),(R u90 (R u82 Z1332 82) 90),(R (R Z2458 u47 47) u64 64),Z3915⟩,⟨Z512,(R (R Z1656 u95 95) u128 128),(R Z2989 u26 26),Z4018⟩,⟨Z723,(R u98 Z1942 98),Z3399,Z4120⟩,⟨(R u117 Z1064 117),Z2211,Z3688,(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1400,Z2647,Z3937⟩,⟨Z554,Z1746,(R u63 (R u59 Z3031 59) 63),Z4039⟩,⟨Z786,Z2025,Z3467,Z4147⟩,⟨(R (R Z1153 u31 31) u55 55),Z2253,Z3763,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1198,(R Z2327 u125 125),Z3854⟩,⟨(R (R Z348 u79 79) u103 103),Z1502,(R u117 Z2787 117),(R Z3963 u79 79)⟩,⟨Z619,(R u98 Z1829 98),(R (R Z3201 u61 61) u64 64),(R Z4067 u103 103)⟩,⟨(R u18 Z890 18),(R Z2114 u97 97),Z3591,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u90 Z1264 90),Z2364,Z3898⟩,⟨Z429,Z1542,(R u59 Z2916 59),Z3985⟩,⟨Z664,(R u34 Z1910 34),Z3337,Z4101⟩,⟨(R u18 Z974 18),Z2170,Z3637,(R u18 Z974 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u59 Z1345 59),(R u117 (R u115 Z2525 115) 117),(R Z3919 u79 79)⟩,⟨Z519,(R u34 (R u1 Z1668 1) 34),(R u90 Z2995 90),Z4023⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1949 98),Z3424,(R Z4124 u112 112)⟩,⟨(R u18 Z1081 18),Z2224,Z3729,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z272 u2 2),Z1412,(R u115 Z2679 115),Z3941⟩,⟨Z574,(R u115 Z1782 115),(R u59 Z3074 59),Z4046⟩,⟨Z792,Z2034,Z3493,Z4163⟩,⟨Z1158,Z2269,Z3794,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1217,Z2332,Z3861⟩,⟨Z375,Z1514,(R (R Z2880 u55 55) u64 64),(R Z3967 u79 79)⟩,⟨Z628,(R u98 Z1841 98),(R (R Z3225 u125 125) u128 128),Z4071⟩,⟨Z917,(R u34 Z2128 34),Z3602,Z917⟩⟩,⟨⟨Z149,Z1273,(R Z2376 u112 112),Z3903⟩,⟨(R u65 Z449 65),Z1617,Z2958,Z3995⟩,⟨Z679,(R u34 Z1918 34),Z3352,(R Z4106 u103 103)⟩,⟨(R u18 Z985 18),(R u111 Z2197 111),Z3644,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u59 Z1357 59),(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z530,(R u34 Z1721 34),Z3003,Z4030⟩,⟨Z778,(R (R Z1983 u47 47) u55 55),Z3452,Z4131⟩,⟨(R u18 Z1089 18),Z2233,Z3741,(R u18 Z1089 18)⟩⟩,⟨⟨Z300,Z1455,(R u117 Z2733 117),Z3946⟩,⟨Z586,(R u34 Z1801 34),(R u59 Z3081 59),Z4050⟩,⟨Z797,(R (R Z2061 u103 103) u112 112),Z3506,Z4167⟩,⟨(R (R Z1180 u95 95) u119 119),Z2281,Z3816,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1187,(R (R Z2300 u47 47) u61 61),Z3829⟩,⟨Z314,(R (R Z1473 u31 31) u61 61),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3952 u112 112)⟩,⟨Z604,(R u34 Z1813 34),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4056 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),Z2088,Z3538,(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1231 u84 84) u86 86),Z2343,Z3875⟩,⟨Z403,Z1529,Z2898,(R Z3973 u79 79)⟩,⟨Z634,(R Z1877 u53 53),Z3318,(R Z4079 u103 103)⟩,⟨Z960,(R u98 Z2148 98),Z3617,Z960⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u90 (R u82 Z1322 82) 90),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),(R Z3909 u112 112)⟩,⟨(R (R Z484 u2 2) u26 26),Z1646,Z2965,Z4013⟩,⟨Z719,(R u98 Z1936 98),Z3380,Z4114⟩,⟨(R Z1046 u53 53),Z2205,Z3682,(R Z1046 u53 53)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z3931 u112 112)⟩,⟨Z546,(R u98 Z1736 98),(R u63 (R u59 Z3024 59) 63),Z4035⟩,⟨Z783,Z2019,Z3463,(R Z4139 u112 112)⟩,⟨Z1132,Z2242,Z3760,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1192,(R u111 Z2306 111),Z3835⟩,⟨Z320,(R (R Z1497 u95 95) u125 125),(R Z2778 u53 53),Z3959⟩,⟨(R Z616 u92 92),(R u98 Z1826 98),(R (R Z3198 u61 61) u64 64),Z4063⟩,⟨(R u18 (R u1 Z838 1) 18),Z2106,Z3553,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1248,Z2361,Z3895⟩,⟨(R u1 Z411 1),Z1536,(R (R Z2910 u119 119) u128 128),(R Z3980 u79 79)⟩,⟨Z653,(R (R Z1900 u97 97) u103 103),Z3327,Z4095⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z2160 98),Z3632,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z201 1),(R u90 (R u82 Z1334 82) 90),(R (R Z2459 u47 47) u64 64),Z3916⟩,⟨Z513,(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2991 u26 26),Z4019⟩,⟨Z726,(R u98 Z1943 98),Z3405,Z4121⟩,⟨(R u117 Z1065 117),(R u111 Z2214 111),Z3690,(R u117 Z1065 117)⟩⟩,⟨⟨Z249,Z1401,Z2666,Z3938⟩,⟨Z558,Z1753,(R u63 (R u59 Z3037 59) 63),Z4040⟩,⟨Z787,Z2026,Z3488,Z4149⟩,⟨(R (R Z1154 u31 31) u55 55),Z2257,Z3764,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1200,Z2329,Z3855⟩,⟨Z353,Z1503,Z2793,(R Z3964 u79 79)⟩,⟨Z620,(R u98 Z1836 98),Z3220,Z4068⟩,⟨(R u18 Z893 18),(R Z2115 u97 97),Z3594,(R u18 Z893 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u90 Z1265 90),Z2365,Z3900⟩,⟨(R u65 Z443 65),(R u90 Z1545 90),(R u59 Z2928 59),Z3987⟩,⟨(R Z666 u79 79),(R u34 Z1911 34),Z3339,(R Z4103 u103 103)⟩,⟨(R u18 Z981 18),(R u59 Z2178 59),Z3639,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1349,(R u34 (R u18 Z2551 18) 34),Z3920⟩,⟨Z524,(R u34 (R u1 Z1669 1) 34),Z2997,Z4024⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1950 98),Z3434,Z4125⟩,⟨(R u18 Z1082 18),Z2228,Z3733,(R u18 Z1082 18)⟩⟩,⟨⟨Z275,Z1413,(R u115 Z2681 115),Z3943⟩,⟨Z575,(R u115 Z1792 115),(R u59 Z3075 59),Z4047⟩,⟨Z793,Z2053,Z3495,Z4164⟩,⟨Z1161,(R Z2271 u112 112),Z3799,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1218,Z2333,Z3866⟩,⟨Z377,Z1515,(R (R Z2881 u55 55) u64 64),(R (R Z3969 u79 79) u103 103)⟩,⟨Z630,Z1852,(R (R Z3226 u125 125) u128 128),Z4075⟩,⟨Z922,(R u34 Z2131 34),Z3604,Z922⟩⟩,⟨⟨Z150,Z1274,(R Z2377 u112 112),Z3904⟩,⟨(R u65 Z450 65),(R (R Z1628 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),Z3997⟩,⟨Z681,(R u34 Z1922 34),Z3353,(R Z4110 u103 103)⟩,⟨(R u18 Z986 18),Z2198,Z3651,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u59 Z1361 59),(R u115 Z2623 115),Z3925⟩,⟨Z531,(R u34 Z1724 34),(R u90 Z3004 90),Z4031⟩,⟨Z779,(R (R Z1984 u47 47) u55 55),Z3456,Z4132⟩,⟨(R u18 Z1093 18),Z2235,Z3745,(R u18 Z1093 18)⟩⟩,⟨⟨Z302,(R Z1468 u31 31),(R u117 Z2736 117),Z3947⟩,⟨Z588,(R u34 Z1802 34),Z3091,Z4051⟩,⟨Z814,(R (R Z2062 u103 103) u112 112),Z3517,Z814⟩,⟨(R (R Z1181 u95 95) u119 119),Z2285,Z3817,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1189,(R (R Z2302 u47 47) u61 61),Z3830⟩,⟨Z315,(R Z1494 u95 95),Z2753,Z3953⟩,⟨(R Z612 u92 92),(R u34 Z1814 34),(R (R Z3121 u92 92) u123 123),Z4057⟩,⟨(R (R Z827 u79 79) u112 112),Z2093,Z3540,(R (R Z827 u79 79) u112 112)⟩⟩,⟨⟨Z113,(R (R Z1234 u84 84) u86 86),Z2344,Z3878⟩,⟨Z405,Z1530,(R (R Z2906 u119 119) u128 128),(R Z3977 u79 79)⟩,⟨Z650,(R u117 Z1886 117),Z3319,Z4081⟩,⟨(R u115 Z961 115),(R u98 Z2151 98),Z3618,(R u115 Z961 115)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u90 (R u82 Z1323 82) 90),Z2446,Z3910⟩,⟨(R u90 Z497 90),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2966,Z4015⟩,⟨Z720,(R u98 Z1937 98),Z3395,(R Z4115 u112 112)⟩,⟨(R Z1048 u53 53),(R u111 Z2207 111),Z3684,(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1393 u95 95) u123 123),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3932⟩,⟨Z547,(R u98 Z1739 98),(R u63 (R u59 Z3025 59) 63),Z4036⟩,⟨Z784,Z2020,Z3464,(R Z4140 u112 112)⟩,⟨(R Z1150 u31 31),Z2247,Z3761,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1196,(R u111 Z2313 111),Z3847⟩,⟨Z329,(R (R Z1499 u95 95) u125 125),(R u117 Z2781 117),Z3960⟩,⟨(R Z617 u92 92),(R u98 Z1827 98),(R (R Z3199 u61 61) u64 64),Z4064⟩,⟨(R u18 (R u1 Z840 1) 18),Z2109,Z3582,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1259 u26 26),Z2362,Z3896⟩,⟨(R u1 Z417 1),(R u90 Z1538 90),Z2912,Z3981⟩,⟨Z654,Z1905,Z3328,Z4097⟩,⟨(R u18 Z972 18),(R u98 Z2163 98),Z3633,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z205 1),(R (R u90 Z1337 90) u92 92),(R (R Z2460 u47 47) u64 64),Z3917⟩,⟨Z517,(R u34 (R u1 Z1663 1) 34),Z2992,Z4020⟩,⟨Z735,(R u98 Z1944 98),Z3412,Z4122⟩,⟨(R u117 Z1069 117),(R Z2220 u123 123),Z3697,(R u117 Z1069 117)⟩⟩,⟨⟨Z261,Z1404,(R Z2671 u51 51),Z3939⟩,⟨(R Z560 u79 79),(R Z1770 u51 51),(R u59 (R Z3042 u51 51) 59),(R Z4041 u112 112)⟩,⟨Z790,Z2029,Z3489,Z4151⟩,⟨(R (R Z1155 u31 31) u55 55),Z2259,Z3765,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1202,Z2330,Z3856⟩,⟨Z361,Z1504,(R (R Z2805 u86 86) u114 114),(R Z3965 u79 79)⟩,⟨Z621,(R u98 Z1837 98),Z3221,Z4069⟩,⟨(R u18 Z896 18),Z2117,Z3595,(R u18 Z896 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u90 Z1268 90),Z2374,Z3901⟩,⟨(R u65 Z446 65),(R Z1550 u86 86),(R Z2937 u61 61),Z3989⟩,⟨Z671,(R u34 Z1912 34),Z3341,(R Z4104 u103 103)⟩,⟨(R u18 Z982 18),(R u59 Z2180 59),Z3641,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u59 Z1350 59),(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨Z525,(R u34 Z1714 34),(R u90 Z2998 90),(R Z4025 u112 112)⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1979 u47 47) u55 55),Z3439,Z4129⟩,⟨(R u18 Z1087 18),Z2229,Z3735,(R u18 Z1087 18)⟩⟩,⟨⟨Z288,(R Z1418 u26 26),Z2690,Z3944⟩,⟨Z581,(R (R Z1794 u97 97) u103 103),(R u59 Z3079 59),Z4048⟩,⟨Z795,Z2056,Z3496,Z4165⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2275 u112 112),Z3800,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1228,Z2339,Z3868⟩,⟨Z378,Z1516,(R Z2882 u55 55),(R Z3970 u79 79)⟩,⟨Z631,Z1854,(R (R Z3227 u125 125) u128 128),Z4076⟩,⟨Z934,(R u34 Z2132 34),Z3613,Z934⟩⟩,⟨⟨(R Z165 u2 2),Z1277,(R Z2378 u112 112),(R Z3906 u103 103)⟩,⟨(R u65 Z452 65),(R (R Z1629 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),(R Z3999 u112 112)⟩,⟨Z694,(R u34 Z1923 34),Z3373,(R Z4111 u103 103)⟩,⟨Z1023,Z2200,Z3654,Z1023⟩⟩,⟨⟨(R u65 Z227 65),Z1381,(R u115 Z2624 115),(R Z3928 u103 103)⟩,⟨Z536,(R u34 Z1726 34),(R u90 Z3007 90),Z4032⟩,⟨Z780,Z2011,Z3458,(R Z4133 u112 112)⟩,⟨(R u18 Z1094 18),Z2236,Z3756,(R u18 Z1094 18)⟩⟩,⟨⟨Z308,(R (R Z1469 u31 31) u61 61),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3949 u103 103)⟩,⟨Z590,(R u34 Z1803 34),Z3111,(R Z4053 u103 103)⟩,⟨Z815,Z2064,Z3521,Z815⟩,⟨Z1182,Z2294,Z3823,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1190,(R u111 Z2303 111),Z3831⟩,⟨Z317,(R (R Z1495 u95 95) u125 125),Z2768,Z3957⟩,⟨(R Z614 u92 92),(R u34 Z1815 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4061⟩,⟨(R u18 (R u1 Z833 1) 18),Z2096,Z3542,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z117 65),Z1235,Z2345,Z3879⟩,⟨Z406,(R u90 Z1532 90),(R (R Z2907 u119 119) u128 128),(R Z3978 u79 79)⟩,⟨Z651,(R u117 Z1888 117),Z3321,Z4083⟩,⟨(R u115 Z962 115),(R u98 Z2154 98),Z3619,(R u115 Z962 115)⟩⟩,⟨⟨(R u1 Z195 1),(R u90 (R u82 Z1331 82) 90),(R (R Z2456 u47 47) u64 64),Z3914⟩,⟨Z498,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2977,Z4017⟩,⟨Z722,(R u98 Z1938 98),Z3397,Z4116⟩,⟨Z1063,(R u111 Z2209 111),Z3686,Z1063⟩⟩,⟨⟨(R u65 Z238 65),Z1399,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3936⟩,⟨Z548,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u59 Z3030 59) 63),(R Z4038 u103 103)⟩,⟨Z785,Z2021,Z3465,Z4145⟩,⟨(R (R Z1151 u31 31) u55 55),Z2252,Z3762,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1197,(R u111 Z2315 111),Z3848⟩,⟨Z332,Z1500,(R u117 Z2782 117),(R Z3961 u79 79)⟩,⟨Z618,(R u98 Z1828 98),(R (R Z3200 u61 61) u64 64),Z4065⟩,⟨(R u18 Z886 18),(R Z2112 u97 97),Z3589,(R u18 Z886 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1262 90),Z2363,(R Z3897 u79 79)⟩,⟨(R u1 Z426 1),(R u90 Z1539 90),(R u59 Z2915 59),Z3983⟩,⟨Z663,(R u34 Z1906 34),Z3335,Z4099⟩,⟨(R u18 Z973 18),Z2166,Z3635,(R u18 Z973 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1341,(R (R Z2511 u51 51) u53 53),Z3918⟩,⟨Z518,(R u34 (R u1 Z1666 1) 34),Z2994,(R Z4022 u103 103)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1948 98),Z3420,Z4123⟩,⟨(R (R Z1070 u81 81) u86 86),Z2223,Z3726,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R Z270 u2 2),Z1411,(R u115 Z2678 115),(R Z3940 u79 79)⟩,⟨Z565,(R u115 Z1780 115),Z3071,Z4042⟩,⟨Z791,Z2031,Z3491,Z4162⟩,⟨Z1156,Z2265,Z3793,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1216,Z2331,Z3857⟩,⟨Z374,Z1510,Z2859,(R Z3966 u79 79)⟩,⟨Z622,(R u98 Z1839 98),(R (R Z3224 u125 125) u128 128),(R Z4070 u112 112)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u34 Z2119 34),Z3596,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩⟩,⟨⟨Z146,(R u90 Z1271 90),Z2375,Z3902⟩,⟨(R u65 Z447 65),Z1606,Z2946,(R Z3993 u103 103)⟩,⟨Z677,(R u34 Z1917 34),Z3345,(R (R Z4105 u103 103) u112 112)⟩,⟨(R u18 Z984 18),(R u59 Z2190 59),Z3642,(R u18 Z984 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u59 Z1351 59),(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨Z529,(R u34 Z1719 34),(R u90 Z3001 90),Z4026⟩,⟨Z777,(R (R Z1982 u47 47) u55 55),Z3451,Z4130⟩,⟨(R u18 Z1088 18),Z2230,Z3738,(R u18 Z1088 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1447,(R (R Z2699 u84 84) u114 114),Z3945⟩,⟨Z585,(R u34 Z1800 34),(R u59 Z3080 59),Z4049⟩,⟨Z796,(R (R Z2059 u103 103) u112 112),Z3498,Z4166⟩,⟨(R (R Z1179 u95 95) u119 119),Z2276,Z3813,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1229 u84 84) u86 86),Z2341,Z3873⟩,⟨Z400,(R Z1525 u26 26),(R (R Z2883 u55 55) u64 64),(R Z3971 u79 79)⟩,⟨Z632,Z1867,(R Z3228 u125 125),Z4077⟩,⟨(R Z939 u51 51),(R u34 Z2137 34),Z3614,(R Z939 u51 51)⟩⟩,⟨⟨Z172,Z1280,(R Z2379 u112 112),Z3907⟩,⟨Z459,(R (R Z1630 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),Z4009⟩,⟨Z695,(R u34 Z1924 34),Z3375,(R Z4112 u103 103)⟩,⟨Z1025,(R u111 Z2201 111),Z3661,Z1025⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u115 Z2630 115),Z3929⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),(R u90 Z3010 90),Z4033⟩,⟨Z781,Z2013,Z3460,(R Z4137 u112 112)⟩,⟨(R u18 Z1095 18),Z2240,Z3758,(R u18 Z1095 18)⟩⟩,⟨⟨Z309,(R (R Z1470 u31 31) u61 61),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3950⟩,⟨Z598,(R u34 Z1810 34),(R (R Z3118 u123 123) u128 128),Z4054⟩,⟨Z817,Z2070,Z3524,Z817⟩,⟨Z1184,(R (R Z2297 u47 47) u61 61),Z3826,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
