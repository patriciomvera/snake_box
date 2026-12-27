import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2554812 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131955220676686) (lf 141838208024582) (lf 141838208024582)) (lf 11142112670088899641358) (lf 8855378520966094717072) (lf 1117027414004367540)) (node (lf 44532435656719) (lf 12416622741) (lf 14564384969) (lf 3547567)) (node (lf 7969822190145161560200) (lf 139100906021037) (lf 16242229475) (lf 3342681)) (node (lf 1035927981128999046) (lf 58829174300683) (lf 132507057873101) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 7583703087) (lf 1089988771796639890) (lf 66527500640313)) (node (lf 1204243) (lf 828762948696850582) (lf 121510733439131) (lf 3309863)) (node (lf 981870491076804746) (lf 11806492702015303909424) (lf 15503777959) (lf 3539303)) (node (lf 15637881001) (lf 6241755211) (lf 13577380161132188991568) (lf 117657945423896))) (node (node (lf 5033287691) (lf 1080961229026295952) (lf 14832803989) (lf 14020102025498287898684)) (node (lf 1220629) (lf 136901614182553) (lf 14832853149) (lf 3473719)) (node (lf 2214797329) (lf 127007486189767) (lf 136905372803241) (lf 3457393)) (node (lf 102816082649227) (lf 12322848423588720623686) (lf 63228563054643) (lf 138548935098396))) (node (node (lf 918828891648401546) (lf 102816619585683) (lf 119311441748167) (lf 1056893)) (node (lf 100615582834823) (lf 846779546229620890) (lf 1576312102422495310) (lf 3293509)) (node (lf 30239724199943) (lf 7047159881) (lf 129758144512202) (lf 3473785)) (node (lf 11611234445) (lf 62127843434513) (lf 68727597867123) (lf 117659958689846)))) (node (node (node (node (lf 9799024774) (lf 128657222615126) (lf 9799024774) (lf 9799024774)) (lf 97318524477583) (lf 63227623530515) (lf 2040039)) (node (lf 88520417992841) (lf 9002857885867424759956) (lf 16711885013) (lf 3244315)) (node (lf 50029725442059) (lf 851282596235411612) (lf 57731273252903) (lf 3244381)) (node (lf 3825606697) (lf 129206509478091) (lf 139104396091597) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 3288670225) (lf 6241820755) (lf 13872528070709319761976)) (node (lf 5570256915) (lf 3825655849) (lf 120960977617050) (lf 3359023)) (node (lf 103914386186389) (lf 11806492700915523780640) (lf 62129454243913) (lf 3441003)) (node (lf 58827026571307) (lf 7315529805) (lf 132507057856721) (lf 133051108442136))) (node (node (lf 13624254603) (lf 63225610018867) (lf 52232775721043) (lf 139104127525053)) (node (lf 99516339658901) (lf 11584834534455804051498) (lf 139103053766813) (lf 3440955)) (node (lf 10805813393) (lf 127008023109831) (lf 1117020816129196200) (lf 3391859)) (node (lf 837765199746654346) (lf 114912858300615) (lf 1666395090623021106) (lf 1687630))) (node (node (lf 43433863536651) (lf 1089973376486105234) (lf 14430134423) (lf 3162371)) (node (lf 963870385950048390) (lf 4094124077) (lf 14564335777) (lf 3359055)) (node (lf 10847144907794660253702) (lf 13490512009) (lf 129207784521898) (lf 3375485)) (node (lf 15906250925) (lf 14027448521) (lf 68727597867093) (lf 133053121708086)))) (node (node (node (node (lf 4764852231) (lf 126458467762266) (lf 4764852231) (lf 4764852231)) (lf 96768768688270) (lf 12470512453668838203410) (lf 1990871)) (node (lf 97317584773257) (lf 11437260579666835947558) (lf 16711884953) (lf 3178789)) (node (lf 102814874558611) (lf 516143) (lf 1612345298024710182) (lf 3162467)) (node (lf 11879653543) (lf 129206509461643) (lf 1135039063399416012) (lf 131951059927056))) (node (node (node (lf 110511187370119) (lf 138554572243056) (lf 110511187370119) (lf 110511187370119)) (lf 132503030849709) (lf 14564368595) (lf 136905641238745)) (node (lf 14161191059) (lf 66524279136281) (lf 68725718605909) (lf 3506479)) (node (lf 8117288054694580748428) (lf 1745101) (lf 66528037642313) (lf 3178861)) (node (lf 58827026554891) (lf 15906480331) (lf 132506990739664) (lf 102265050841116))) (node (node (lf 11476885643) (lf 63225610002451) (lf 48934106488855) (lf 139104060407996)) (node (lf 954862087250813074) (lf 103916399648939) (lf 14832738461) (lf 3408193)) (node (lf 160532187676712) (lf 963883583378350214) (lf 59930564976683) (lf 3277173)) (node (lf 3288703019) (lf 114363102478534) (lf 134706483716275) (lf 1917034))) (node (node (lf 96216999387271) (lf 7852171315) (lf 66526426882133) (lf 3285391)) (node (lf 84628054252200188107210760) (lf 68723570860061) (lf 14765654176) (lf 3162451)) (node (lf 127005338443943) (lf 15638143177) (lf 62129722712109) (lf 3539325)) (node (lf 8707709976289488486540) (lf 132505178595473) (lf 139104933028083) (lf 126456320278586)))) (node (node (node (node (lf 9597689991) (lf 138553095848026) (lf 9597689991) (lf 9597689991)) (lf 3288719405) (lf 120410819158163) (lf 1761463)) (node (lf 7674638247921714299016) (lf 12416639155) (lf 12765570287955625000986) (lf 3309861)) (node (lf 120409073885339) (lf 4094107697) (lf 15638257831) (lf 3408231)) (node (lf 12416589993) (lf 1053955576194228362) (lf 1135039063399170220) (lf 1245208))) (node (node (lf 900812294652559497) (lf 132503030833297) (lf 14832836821) (lf 68727329366077)) (node (lf 12013756563) (lf 101717107974297) (lf 12839352759550854397980) (lf 3309875)) (node (lf 1318945) (lf 56630687948871) (lf 136905372803303) (lf 3285391)) (node (lf 10994736881380184383498) (lf 15906611405) (lf 1085497268139327664) (lf 126454307012636))) (node (node (lf 95117487743115) (lf 102816619602099) (lf 12617996333166656897094) (lf 778303)) (node (lf 47832446984211) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3547567)) (node (lf 12081004712) (lf 5973286983) (lf 1630362445917274154) (lf 3375481)) (node (lf 7315267629) (lf 113813011087502) (lf 16309182643) (lf 2064508))) (node (node (lf 113811198697607) (lf 12685058227) (lf 66526426767385) (lf 3416479)) (node (lf 7969714099905612644488) (lf 8389107741) (lf 194620672491619) (lf 3473751)) (node (lf 127005875364007) (lf 50033081294923) (lf 13429734148749316948012) (lf 3441023)) (node (lf 26941189316623) (lf 16174948553) (lf 139104933028021) (lf 138550948364346))))) (node (node (node (node (node (lf 1138823) (lf 136353267253326) (lf 1138823) (lf 1138823)) (lf 11142112669538808283150) (lf 1728595) (lf 1135041812513849524)) (node (lf 44533509398543) (lf 16443187381) (lf 16711885015) (lf 3383707)) (node (lf 1269787) (lf 139100906021021) (lf 16242262243) (lf 3359067)) (node (lf 1384489) (lf 58829979607051) (lf 132507057873069) (lf 1179664))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 62125695688721) (lf 1089990970819895442) (lf 13872528070710125199448)) (node (lf 3422740499) (lf 1515577) (lf 121510733373595) (lf 3162411)) (node (lf 1286173) (lf 11806492702015303909408) (lf 1044962122311188646) (lf 3342697)) (node (lf 8560118009301034123400) (lf 7315497035) (lf 13577380161132188991536) (lf 119856968712216))) (node (node (lf 2885902347) (lf 1080961228892078224) (lf 16443416725) (lf 139104664527069)) (node (lf 86321931657363) (lf 1116994424494424216) (lf 139103053766869) (lf 3522871)) (node (lf 1297054836503805968) (lf 113812943986823) (lf 132506789159081) (lf 3482023)) (node (lf 129205167055019) (lf 12322848423588720623630) (lf 1666395641519816786) (lf 1425454))) (node (node (lf 918828892453707914) (lf 133603213631667) (lf 14564384979) (lf 8658034801)) (node (lf 118207768879239) (lf 102816283967642) (lf 14832836817) (lf 3342661)) (node (lf 56628540203047) (lf 14027399367) (lf 129758144512170) (lf 3539321)) (node (lf 15906218155) (lf 12396576851988690042896) (lf 66528306159701) (lf 126456051843126)))) (node (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 96218744414351) (lf 63228026216531) (lf 2040023)) (node (lf 114908697059465) (lf 1499191) (lf 14564368537) (lf 3178785)) (node (lf 50031738724379) (lf 1135011022027194524) (lf 1612345848116297798) (lf 3293535)) (node (lf 7046832169) (lf 129207314784459) (lf 139104396091565) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 138554169589866) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7583703081) (lf 7852433491) (lf 16712114409)) (node (lf 5570453523) (lf 3825655833) (lf 120960977551514) (lf 3408175)) (node (lf 121508719763613) (lf 178126521466952) (lf 62129454243881) (lf 3457387)) (node (lf 58827831877675) (lf 7315628109) (lf 132507057856689) (lf 136349643374616))) (node (node (lf 10403045515) (lf 63225475784723) (lf 48934106587159) (lf 139104597410012)) (node (lf 117108525703317) (lf 11584834534455804051482) (lf 16980353237) (lf 3522875)) (node (lf 10805780625) (lf 118211393151111) (lf 1117024664621220008) (lf 3424627)) (node (lf 1053937981860438154) (lf 114912858300559) (lf 16443662563) (lf 1753174))) (node (node (lf 43433863536647) (lf 1482805) (lf 14430036119) (lf 3187075)) (node (lf 1253401) (lf 4094124061) (lf 14765719760) (lf 3457359)) (node (lf 10847144912192706764806) (lf 14564335817) (lf 1941613) (lf 3391869)) (node (lf 12684992653) (lf 132505178595529) (lf 68727597867061) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 128657491050586) (lf 2617434119) (lf 2617434119)) (lf 96768768655502) (lf 120410953392339) (lf 1990839)) (node (lf 114910844690577) (lf 11437260579666835947542) (lf 9150562459341049888920) (lf 3195173)) (node (lf 120407060603027) (lf 4228341815) (lf 15638257891) (lf 3309923)) (node (lf 12416524455) (lf 129207314768011) (lf 1135039063399415980) (lf 133050571571216))) (node (node (node (lf 92919001391241) (lf 136355683172466) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 14832804051) (lf 1121530463204868280)) (node (lf 10403111059) (lf 8120639541) (lf 68725718605853) (lf 3522863)) (node (lf 8117414157133615939732) (lf 14228750536) (lf 66528037642281) (lf 3244397)) (node (lf 58827831861259) (lf 13758980237) (lf 132506990739632) (lf 113260167282716))) (node (node (lf 13624369291) (lf 63225878437907) (lf 52232641470535) (lf 1139544861982818492)) (node (lf 954862087519248530) (lf 103916399648923) (lf 16980353181) (lf 3440961)) (node (lf 1417385) (lf 1035941177416278150) (lf 58830516477995) (lf 3309941)) (node (lf 4094009387) (lf 936862535504150670) (lf 134706483585203) (lf 1966192))) (node (node (lf 113809185431687) (lf 4094107701) (lf 66526426882121) (lf 3293443)) (node (lf 119309428072601) (lf 8389107765) (lf 14497218720) (lf 3359063)) (node (lf 100616656707719) (lf 14564270217) (lf 68726792478765) (lf 3359103)) (node (lf 1433647) (lf 16174948557) (lf 139104664576213) (lf 128655343566906)))) (node (node (node (node (lf 11208302727) (lf 128658296356966) (lf 11208302727) (lf 11208302727)) (lf 3288719401) (lf 120410953375891) (lf 1117025763931635894)) (node (lf 7674638256168252850316) (lf 12416639143) (lf 12765570287955624935450) (lf 3326245)) (node (lf 120409073868947) (lf 4094107681) (lf 128108608413863) (lf 3424615)) (node (lf 11879653513) (lf 1053962173263995018) (lf 1974385) (lf 100065759117336))) (node (node (lf 1138699) (lf 132503030800529) (lf 16443449557) (lf 14020102025498824900700)) (node (lf 14161240211) (lf 136901614297269) (lf 14832853205) (lf 3359031)) (node (lf 18143888220177) (lf 56630151012359) (lf 132506789404873) (lf 3375473)) (node (lf 102816082665643) (lf 15906480269) (lf 1990771) (lf 128653330300956))) (node (node (lf 95118293082253) (lf 102816485367955) (lf 12617996333166656897046) (lf 210015311609918)) (node (lf 47832446984199) (lf 103366643826858) (lf 6376087639) (lf 3178821)) (node (lf 1368103) (lf 7047028807) (lf 1630361895557480490) (lf 3408249)) (node (lf 7315365933) (lf 1712209) (lf 133605898215603) (lf 131953073193006))) (node (node (lf 783705509597364358) (lf 12148170901) (lf 12691760790363645214744) (lf 3449251)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 194621209362531) (lf 3490135)) (node (lf 127005338427527) (lf 58829174317131) (lf 13429788191944845393964) (lf 3473791)) (node (lf 25841409253391) (lf 14027399313) (lf 139104664330421) (lf 119860592590926))))) (node (node (node (node (node (lf 1204359) (lf 138552290541646) (lf 1204359) (lf 1204359)) (lf 97318524510375) (lf 63227757764691) (lf 1135043461982617780)) (node (lf 44533509529617) (lf 12685058197) (lf 14564384921) (lf 3490065)) (node (lf 32437539397651) (lf 139100905971869) (lf 1892455) (lf 3391835)) (node (lf 3288670247) (lf 12175256455500821782538) (lf 139104127639757) (lf 95667175669776))) (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 3288702993) (lf 1744981) (lf 13872528070710125199416)) (node (lf 5570224147) (lf 3825655861) (lf 120410684874907) (lf 3244331)) (node (lf 103914654638235) (lf 11806492702015303843872) (lf 1908841) (lf 3359083)) (node (lf 1400875) (lf 5167996941) (lf 13577380161132188794928) (lf 126454038577176))) (node (node (lf 5033517067) (lf 1466419) (lf 9003002018649834406036) (lf 139104664527037)) (node (lf 99516071190675) (lf 1531963) (lf 121510733455517) (lf 3359035)) (node (lf 88521223381137) (lf 118210990497927) (lf 1117024664621465800) (lf 3539313)) (node (lf 129204361715851) (lf 12322848423588720590862) (lf 1666395641519816754) (lf 1490998))) (node (node (lf 1171471) (lf 133603213598867) (lf 14564384967) (lf 1056889)) (node (lf 118209782145159) (lf 1548349) (lf 14832836769) (lf 3244363)) (node (lf 56628540137479) (lf 14564270279) (lf 1062978719843958954) (lf 3187075)) (node (lf 12685025453) (lf 14027448525) (lf 66528306159669) (lf 128655075131446)))) (node (node (node (node (lf 1543626759) (lf 133055269191766) (lf 1543626759) (lf 1543626759)) (lf 792729753094504590) (lf 63227757748243) (lf 2039991)) (node (lf 97317584773263) (lf 31339772796967) (lf 16711885001) (lf 3244321)) (node (lf 50031738707979) (lf 516155) (lf 1612345848116297766) (lf 3318163)) (node (lf 3825541129) (lf 129207314800843) (lf 132507057627309) (lf 126453501706256))) (node (node (node (lf 1122313) (lf 133057014022256) (lf 1122313) (lf 1122313)) (lf 7583703057) (lf 6241853525) (lf 16712114393)) (node (lf 10403094675) (lf 8120639543) (lf 120410617757850) (lf 3440943)) (node (lf 121508719730829) (lf 1679561) (lf 66527500755017) (lf 3506539)) (node (lf 32438747488267) (lf 14027432139) (lf 132507057660081) (lf 138548666662936))) (node (node (lf 11476787339) (lf 32439284424723) (lf 52232775721031) (lf 139104597409980)) (node (lf 117110136316053) (lf 11584834534455803985946) (lf 14832803997) (lf 3350935)) (node (lf 88521156264080) (lf 127007486173319) (lf 1925227) (lf 3473779)) (node (lf 1053944578930204810) (lf 114912858267791) (lf 16443662547) (lf 1785946))) (node (node (lf 96216999387275) (lf 3825639475) (lf 972895731106496662) (lf 3195139)) (node (lf 48930482233367) (lf 8389107771) (lf 120960776274080) (lf 3490127)) (node (lf 100617059377319) (lf 15638077641) (lf 68727060930667) (lf 3416479)) (node (lf 15906349229) (lf 16174948559) (lf 13724918087124272185396) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 131956025983066) (lf 4764917767) (lf 4764917767)) (lf 96218677297294) (lf 118211795902611) (lf 1892567)) (node (lf 6493974569610265067656) (lf 11437260579666835849238) (lf 1794139) (lf 3227941)) (node (lf 102814874558603) (lf 4228309039) (lf 128108608643239) (lf 3342691)) (node (lf 11342766217) (lf 1053962173398221003) (lf 1080994218401956012) (lf 136349106503696))) (node (node (node (lf 110511187435657) (lf 138554706460786) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849705) (lf 16443416787) (lf 2072701)) (node (lf 12013723795) (lf 8120639529) (lf 68725718556701) (lf 3162419)) (node (lf 8117414155484147122316) (lf 1630279) (lf 13282160193960348811304) (lf 3309933)) (node (lf 10994520702001000833034) (lf 14832771277) (lf 132506990543024) (lf 117658213859356))) (node (node (lf 13624500363) (lf 11289668611578937106450) (lf 52232641470487) (lf 1056863)) (node (lf 1237015) (lf 103916399583387) (lf 139103053717661) (lf 3473729)) (node (lf 1482921) (lf 1035945575462789254) (lf 1630362445917470794) (lf 3342709)) (node (lf 7315234859) (lf 114363102478478) (lf 16309313747) (lf 1982578))) (node (node (lf 113811198713999) (lf 7852204085) (lf 66526426882073) (lf 3326211)) (node (lf 119309428007049) (lf 4094009373) (lf 1859683) (lf 3408215)) (node (lf 127004935774343) (lf 15638012041) (lf 68727060930637) (lf 3383707)) (node (lf 26941189349415) (lf 14027432081) (lf 134706483601589) (lf 131953878499386)))) (node (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 133605361344659) (lf 2039929)) (node (lf 7674638256168252850312) (lf 12282388647) (lf 12765570287405265141786) (lf 3162407)) (node (lf 120409073868939) (lf 4094042145) (lf 15504007335) (lf 3457383)) (node (lf 15637815465) (lf 1053962173398212746) (lf 62129722695761) (lf 102264782405656))) (node (node (lf 1812062219) (lf 797232803100295312) (lf 14564368533) (lf 14020102025498824900668)) (node (lf 14161436819) (lf 101717107875993) (lf 14832853197) (lf 3408183)) (node (lf 2214830105) (lf 56630687883271) (lf 132506789404841) (lf 3408241)) (node (lf 129204361732267) (lf 1695823) (lf 64329148555315) (lf 131951865233436))) (node (node (lf 112710479126669) (lf 133603213615283) (lf 12617996333166656798742) (lf 8658067577)) (node (lf 100615582834835) (lf 103366643826842) (lf 6376087631) (lf 3227973)) (node (lf 30239724216359) (lf 5973352521) (lf 130307900334283) (lf 3424633)) (node (lf 11879686315) (lf 62127843434573) (lf 1099011914909499570) (lf 133052584837166))) (node (node (lf 927820697673220230) (lf 16443154611) (lf 14564384981) (lf 3482023)) (node (lf 7969822186296669536392) (lf 139100906021045) (lf 133606435250403) (lf 3539287)) (node (lf 819750800968704134) (lf 58829979639883) (lf 13429788193594314162220) (lf 3506559)) (node (lf 11142112670088899674150) (lf 132505178546321) (lf 1135043461982863572) (lf 126457662455886))))) (node (node (node (node (node (lf 1204363) (lf 126458199326806) (lf 1204363) (lf 1204363)) (lf 97318524510351) (lf 63228026200147) (lf 2040051)) (node (lf 82209907429036952849055752) (lf 16443220149) (lf 119311441666201) (lf 3375385)) (node (lf 32437539397643) (lf 139100905906333) (lf 57731273482279) (lf 3490139)) (node (lf 3825541159) (lf 120410416455883) (lf 139104127639725) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 133056611369066) (lf 13355901063) (lf 13355901063)) (lf 7583703085) (lf 5973385299) (lf 13872528070710125068344)) (node (lf 3422773267) (lf 66524279136309) (lf 120960977617098) (lf 3309867)) (node (lf 121506840682651) (lf 11806492702015035408416) (lf 66528037642343) (lf 3391851)) (node (lf 32438747504683) (lf 6241787981) (lf 13577380161131920359472) (lf 131951596797976))) (node (node (lf 10403029131) (lf 32439284441139) (lf 1761367) (lf 139104664395965)) (node (lf 117108257235091) (lf 33539064487979) (lf 139103053766861) (lf 3391803)) (node (lf 10805813401) (lf 127007083520135) (lf 1117024664621465768) (lf 3359091)) (node (lf 129205167022219) (lf 12322848423038629232654) (lf 1666395641519685682) (lf 1523770))) (node (node (lf 43433863553039) (lf 1089971177462849682) (lf 14430134471) (lf 1056881)) (node (lf 819738705199775878) (lf 4094124085) (lf 14832771233) (lf 3342667)) (node (lf 10846928735012546469894) (lf 15638012103) (lf 129758144315562) (lf 3219847)) (node (lf 11879686285) (lf 132505178595533) (lf 68727329415221) (lf 131953610063926)))) (node (node (node (node (lf 2617368583) (lf 138552827412566) (lf 2617368583) (lf 2617368583)) (lf 96768768688294) (lf 63228026183699) (lf 1990887)) (node (lf 97316510998665) (lf 31339772796951) (lf 14564270233) (lf 3326241)) (node (lf 10404368996933625331722) (lf 516151) (lf 1612345848116068390) (lf 3514795)) (node (lf 7046897705) (lf 120410416439435) (lf 139104127393965) (lf 128652524994576))) (node (node (node (lf 84122371432583) (lf 136355548954736) (lf 84122371432583) (lf 84122371432583)) (lf 97318524526737) (lf 7852499029) (lf 16712016089)) (node (lf 12013707411) (lf 66524279136297) (lf 1810525) (lf 3457327)) (node (lf 6936696433977169445004) (lf 1745097) (lf 66527500754985) (lf 3539307)) (node (lf 58827831894059) (lf 14832738507) (lf 132506789224625) (lf 1277980))) (node (node (lf 13624270987) (lf 63225878470707) (lf 52232775720983) (lf 139104597278908)) (node (lf 117110136348821) (lf 11584834533905444192282) (lf 16980353229) (lf 3375425)) (node (lf 368681) (lf 1035945575865450695) (lf 59930565173291) (lf 3539315)) (node (lf 1417261) (lf 113813078204559) (lf 16443662515) (lf 1884262))) (node (node (lf 113809185431691) (lf 4094074931) (lf 1777753) (lf 3227907)) (node (lf 84628054252200188107210772) (lf 68723570860085) (lf 14765719712) (lf 3244369)) (node (lf 96218610196615) (lf 14027399305) (lf 62129722712141) (lf 3441021)) (node (lf 15906218125) (lf 14027448465) (lf 13724936103172250435636) (lf 113262180548666)))) (node (node (node (node (lf 4765048839) (lf 136354072559706) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 133605361361107) (lf 1892535)) (node (lf 7674566190327676371080) (lf 11437260579116744491030) (lf 12765570287955625001034) (lf 3260709)) (node (lf 120407060603019) (lf 4228325425) (lf 15638257863) (lf 3359079)) (node (lf 15637749927) (lf 981897982156300426) (lf 1135037413930401964) (lf 138548129792016))) (node (node (node (lf 900812294115631238) (lf 138555109113976) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849681) (lf 14295916693) (lf 68727329366109)) (node (lf 14161207443) (lf 8120639513) (lf 68725718491165) (lf 3277107)) (node (lf 8117414157133615890572) (lf 56630687899719) (lf 13282196226605859799080) (lf 3342701)) (node (lf 10994736874783114616842) (lf 15906513101) (lf 132506722107568) (lf 119857237147676))) (node (node (lf 86321394720907) (lf 11289920815357093109778) (lf 47834326425623) (lf 1056831)) (node (lf 47832447000599) (lf 102816351084699) (lf 139103053652125) (lf 3522881)) (node (lf 1482925) (lf 1646665) (lf 1630362445917470762) (lf 3252619)) (node (lf 4094042157) (lf 114363102445710) (lf 16309313715) (lf 2031736))) (node (node (lf 113811198697611) (lf 12416622771) (lf 66526426865689) (lf 3350935)) (node (lf 6789122479188201341064) (lf 8389107757) (lf 63229100089443) (lf 3424599)) (node (lf 100617059360903) (lf 1663051) (lf 68727060930605) (lf 3408255)) (node (lf 26941189349391) (lf 132505178579089) (lf 139104933028053) (lf 136351925076026)))) (node (node (node (node (lf 10134610055) (lf 133056342933606) (lf 10134610055) (lf 10134610055)) (lf 3288719377) (lf 981902380739747986) (lf 66528306077753)) (node (lf 7674638256168252833928) (lf 12282290327) (lf 121510733439179) (lf 3211559)) (node (lf 837755303000948874) (lf 3825606689) (lf 127008828350631) (lf 3506535)) (node (lf 12416524425) (lf 5436448843) (lf 62129722695729) (lf 113259898847256))) (node (node (lf 2885804043) (lf 1080961229026328720) (lf 16443482325) (lf 14020102025498824769596)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 16980353243) (lf 3424567)) (node (lf 2214830097) (lf 118211393167559) (lf 136905372803273) (lf 3441009)) (node (lf 129205167038635) (lf 43435743043599) (lf 64329148424243) (lf 136349911810076))) (node (node (lf 112711552868493) (lf 133602810945683) (lf 12617996332616565440534) (lf 8658067569)) (node (lf 118207768879251) (lf 103366643761306) (lf 6376054863) (lf 3260741)) (node (lf 56628540153895) (lf 7047094345) (lf 130307900137643) (lf 3449251)) (node (lf 12684992683) (lf 62127843434569) (lf 2007157) (lf 102266795671606))) (node (node (lf 1187857) (lf 12685090997) (lf 119311441764505) (lf 3514795)) (node (lf 7969822190145161576584) (lf 103916399599773) (lf 15705358563) (lf 3277145)) (node (lf 1035923583082487942) (lf 50033081278475) (lf 139104396091627) (lf 3539327)) (node (lf 11142112670088899674126) (lf 16174948497) (lf 1135043461982863540) (lf 128656685744206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1611682210f09 0xf5241cc36b0665 0x2241dc3d906c6 0x1e142d3483d81c6) (w 0x1c5e3ba8716907f 0x1b5a420c7750d9d 0x210e19386d78d02 0x1b4c422c75f0eb9)) (q (w 0x21261938625108f 0x212e3ae875f0e7d 0xcca426c22d064d 0x1dd43544487890e) (w 0x214611685a6909f 0x196a429c5270c45 0x1d6242ac6830ee6 0x1dd43b948578eea))) (q (q (w 0x216e38b875890b3 0x217629388530a16 0x1a62362c7750d89 0xcac0a886e10e1a) (w 0x218633e871c90bf 0x21643ac48638a22 0x2196429865b10b3 0x1aea354c8410d51)) (q (w 0xe34253485790ae 0x21a60e182da90cf 0x20e2435c36d0a95 0x21be1eb886d875a) (w 0x1dcc438c7750e75 0x1a543ab873290e7 0x1a122bdc1510af6 0x70c10a46858e1e)))) (q (q (q (w 0x21de0b181fc90eb 0x1cea43cc1a505bd 0x884193484f909e 0x21f63be865a90f7) (w 0xf5a43fc2eb0f79 0x70c3e34881866a 0x21bc1ec48838f86 0x20fe293883e90df)) (q (w 0x22442c1af03fd 0xfbc1eb488784ca 0x1ad63b286b49113 0x1522445c2ad0521) (w 0xc82446c3670a36 0xa0c302488f85da 0x18a442585a29123 0x19742b685271127))) (q (q (w 0xd4c1f38332912b 0x1b14367489786c6 0x226e2bf85b09133 0x13bc278843110d9) (w 0x1b7244ec4ab0952 0xcac384889f8eae 0x15fc2b044b98972 0x22861f684f28e13)) (q (w 0xc92451c30305b9 0x1d0c37548a5861a 0x229e1fc84f28dd7 0x1ac4454c70f0dd9) (w 0x22b633d86be9157 0x22be3b5876d0da1 0x136c3e648b1864a 0x22d618987c69167))))) (q (q (q (q (w 0x22de08881150011 0x1b1a381c7750e05 0x1c0c3b446c78eda 0x22e61f483328e07) (w 0x13bc27984cf0996 0x22f61a483d09177 0x196a45cc4bd1171 0xf9427847798ef2)) (q (w 0x123c2458333099e 0x132c19948bf9176 0x11fc24348c1899e 0x121e30987c488ff) (w 0x804461c67d0d5d 0xf9419948c58daa 0x1f2426f87ca918f 0x232e3ba86ba9193))) (q (q (w 0x1b3a466c8470c4d 0x234614a88cf9196 0x1bca37bc75f0ded 0x2cc07446f38eea) (w 0x1abc3a1877a91a7 0x235610086af8cb6 0xcca359c6810d65 0x1db43b548d7898e)) (q (w 0x95c33886b691b3 0x19dc34d46718d2e 0xc3c3e2467782a2 0x236e0e080088d37) (w 0x159a46ec1c3041d 0x12fc25448df8386 0x238e3ba86e891c3 0x1c12472c3f91181)))) (q (q (q (w 0x126437a87058eda 0x1f6447287d28deb 0x23a633287d691cf 0x1f32475c3c50f91) (w 0x1bb447548ed8816 0x1ea33fc6b10cfe 0x1ac61eb83d1009e 0x13c41e883af0665)) (q (w 0x22cc3e546ed87ca 0x23be1c784a691d7 0x2042478c1790429 0x1f02479c81f0816) (w 0x1dca3e0c2ed05d6 0x1dce32d83251082 0xc443e1484185f2 0x23de293850e91eb))) (q (q (w 0x1f5447cc4f70fa1 0x23f613d80d291f7 0x1dc47fc1c10421 0x225e44b85b69203) (w 0x16d42d9836d0a91 0x1df6387877c9207 0x16da482c25905b5 0x1d02483c36b06e2)) (q (w 0x1dd439249098cfa 0x18a2486c7591217 0xf5a487c5a11096 0x87c1934911869a) (w 0x87c46283269227 0x11b2462c6590caa 0xf242d849158806 0xb7c05c8266922f)))))) (q (q (q (q (q (w 0x1d7c3a5491985b6 0x1c92364c6c90e97 0x24762d1891b90e2 0x1dd43a3491f8aae) (w 0x16cc1db85968eeb 0x248e0d089218b6e 0xedc492c5490b6d 0x240c493c597065a)) (q (w 0x8f2491c9231253 0x22bc191492b8332 0x58c462492d8c7e 0x1cc0378008918b) (w 0x15544858768925f 0x24ce3ba873a9263 0x1dba49ac7590c51 0x1d763ae863f0cf6))) (q (q (w 0x1e2e3c986110f15 0x19542b68527121d 0x9dc13f82dc8f27 0x24de46c875a921f) (w 0x56249cc1dd02b1 0x77c0e5493b8332 0x19a249ec2dd05c6 0x4348893f8eca)) (q (w 0x6a40d8894182a2 0x25162f087d69287 0x1d624a3c76d0e91 0xa4a4a4c5c50eea) (w 0x1d6435e8627089e 0x1d1c3a486830cf2 0x189a227c6590caa 0x1154224829310ae)))) (q (q (q (w 0x196432a844f0b8e 0x1d243b68718889f 0x19e630587d688ab 0x1f623a3c2ad1051) (w 0x18443ea4749928a 0x1f84309880c90af 0x186430887e8928b 0x1aa41924945928a)) (q (w 0x19a400046a983fe 0xd8c1aa46698cd6 0x1c9639285588cd7 0x1c924a5c8d90e79) (w 0x9c1eb47258d06 0x253e2f085c6929b 0x19ae1ec866b07a9 0x1aaa4a8c1dd0399))) (q (q (w 0x254410946ab8eda 0xab43d54951842a 0x8543e149538556 0x255e2b687d292ab) (w 0xb3a4acc3eb0665 0x80a4adc659049e 0x1a04365495d82c6 0x1b2e0b185108d03)) (q (w 0x257e02880530ad1 0x15a24b0c38d07b1 0x113a4b1c04d009e 0xab419349658bc2) (w 0x25a6293862892cf 0x1ba24b5c57f0ac5 0x19f436a46e990e2 0x25b62ef864a90e3))))) (q (q (q (q (w 0x8424b7c0290425 0x21c43a049718386 0x193a438c3270e83 0x192a4b9c5df05ca) (w 0xab43eb49758afe 0x1824303850092ef 0x184c30b850092f3 0x235e26188d692f7)) (q (w 0x106c256497d894e 0x19644ae497f8236 0x260621d860092bb 0x260e23f80df08d9) (w 0x25b24c2c6cf064d 0x193a4b6c5c30ad6 0x12a24c3c4af0bbe 0x1d0c39549898236))) (q (q (w 0x1944143864a8e57 0x78c0f482108e87 0x77c0f282109317 0x263e4c58651131b) (w 0x8524c8c1910421 0xa1c300499380a2 0xb2a4cac6510c96 0x1db43934997849e)) (q (w 0x266e21a84209333 0xb224cec3eb07ad 0x14ec2d8499f8d02 0x213e42781fe9343) (w 0x156c0ff86ab0e4d 0x1afc14846ab8cb2 0x1942393c2450cf6 0x1d9437849a3887e)))) (q (q (q (w 0x22e625d88b88de3 0x13aa4d2c4ef09e6 0x195442649a787da 0xd9c0d1484d8cb2) (w 0x87c3c8436986d2 0x11d431447918fb6 0x7cc11087908fb7 0x1e463c287909353)) (q (w 0x19024d5c65512d1 0x15b42d249ad8ada 0x1c6e3af871a935f 0xcca3afc34907b1) (w 0x10e419949b1897a 0x26d619f83d09367 0x168a4dbc1570485 0x153e0fe850d0a9e))) (q (q (w 0x16c42da819d0a91 0x11f424083329373 0x26f624683329377 0x26c24dfc3650665) (w 0x11d431349c18976 0x9040a9823e9387 0x90629281a2847f 0x153a4b6c96d0aa9)) (q (w 0x19f439d86ad0e3a 0x1afc36086830cf6 0xac429382950d76 0x88c0b186590caa) (w 0x195449886408a9f 0x19f639585588cf7 0x1692356c3e9118d 0xfb41e846bf909e))))))) (q (q (q (q (q (q (w 0x449f86da8d83 0x9344a046db8656 0xa1c302471d848e 0xfe419946058c8e) (w 0x13cc1da84ee909f 0xcb41988493118f 0x24fe13182e29263 0x2716278836b09dd)) (q (w 0x1f724e3c43b0c95 0xa54127881f02c6 0x1b3c34186bb0526 0x1a0e32c8655064e) (w 0x193a35dc38d07a1 0x233c19347dd897e 0x19c40a848cf8526 0x12b41d784a88ce3))) (q (q (w 0x2e4169811e9393 0x147e28f85009397 0x216632d88590c4d 0x1c143bb49cd8bc2) (w 0x274632d8497139f 0x274e30886150a01 0xde61bc837f0db5 0xe624eac1ed0c95)) (q (w 0x275e25484a700a6 0x276633082f90645 0x233633288cd0645 0x13ac27781490801) (w 0x165a4edc331065e 0x15b42aa49dd8772 0x278629c85b693bf 0xf8c195889f0ddd)))) (q (q (q (w 0x123c245833287c7 0x85c29285b68ddf 0xadc1938629113f 0x26f624489bc93c7) (w 0x2772427c3f3109d 0x27962db85b103d2 0x21b419983b70ac9 0xa1c16d456586d6)) (q (w 0x264410a49e784fa 0xf5c01086b09323 0x14c02583d493d3 0x27b62c2856093d7) (w 0x5624f7c2e505bd 0x6440bf49f18b06 0x196c3be86fa93e7 0x27d63bb865a8efb))) (q (q (w 0x1dda4fbc1e30391 0x1dae32d876b0eda 0x33407e476d8c76 0x1b8e371832a819b) (w 0x18a23bbc7690c79 0x216e293850b10b6 0x15a2457c8af0c81 0x1bea4fcc59903c6)) (q (w 0x1a043bf46fb8e1e 0x27f632d82cf13f7 0x1b0a4ffc6d713b1 0xa4c3bf86c38db2) (w 0xf6c2d046d98cb6 0xf5401183d09403 0x281617882ca9407 0xd52503c3ed1405))))) (q (q (q (q (w 0x13aa504c3d11406 0xedc2754a0b8906 0x21cc32d4a0d8772 0x283e293850a90e7) (w 0x18ea36ec6dd0655 0xf5a508c5a11296 0xe245044a138042 0x285e19986ad142b)) (q (w 0x28661c584bd094d 0xc8a370c6e10655 0x1c3c3834a1b827a 0x1c3e08e84ac8e0f) (w 0xe5a4fdc9fb0cb5 0x28762b1856100aa 0x192a4fdc9fb0595 0x28862f98a1f8996))) (q (q (w 0x273e32d89cf0931 0x288e278843909e5 0x192a512c4bb10cd 0xce41e04a279182) (w 0xb440ef81c89453 0x28b605a80089457 0x23f229cc5390b61 0x10fc30248fd815e)) (q (w 0x214e33188528c0b 0x2172447c30d111d 0xc3c445485d8cc6 0x276e26689da9117) (w 0x2102376c32d0dd9 0x19cc00048418cc2 0x19d633a80008ce7 0x2336c66d0001)))) (q (q (q (w 0x1a440a840018cde 0x1a4634981508cdf 0x542349c69502a1 0x1a640a846958d2e) (w 0xcae36f832a82a3 0x196a270c70b09c1 0x1dec32d46978efe 0x1a663b287108cb7)) (q (w 0x1a8a34ec7650d39 0x1d9c33646a38eca 0x1a463b386908cdb 0x1a4a000c7570001) (w 0x1d5c36e46938eae 0x1a5639c86948dbb 0x19ca195c7390655 0x1c3437046738e1a))) (q (q (w 0x138638684e08dbf 0x19d2347c6cd0d1d 0x65c44646758d9a 0x1b86330888e8d9b) (w 0x1b7a385c663107d 0xf42386c47308e2 0xdf45144711866a 0x7a40a989248e73)) (q (w 0x1d964dc87578b2e 0xc8a3b3c10b1409 0xee42da477b85d6 0xd761ae885e8eff) (w 0x20fe296852f10bd 0x24f2446c0510395 0x1b3a447c0070176 0x21cc2d2492590aa)))))) (q (q (q (q (q (w 0x28a63a085a4940b 0x282235cc6730d71 0x16244dc4a2f870e 0x28ce027839a9463) (w 0x165a51ac3d707a2 0x28de2d885b703d2 0x193c51cc1ed0b29 0x19da51eca1f1477)) (q (w 0x5242784a3f85ee 0x290e26883f51483 0x18f2522c04d0395 0xc9a523c5a51296) (w 0x211c3144a49924a 0x217a526c3271497 0x15b45024a4f8356 0x29461d684a6940b))) (q (q (w 0x1262529c6d70645 0x24941914a558e06 0x29662b585b494af 0x13c001835507ad) (w 0x282452ec39b14b7 0x1d9c2df849894bf 0x15ac2b047678c7e 0x298e21a864e94c3)) (q (w 0x12cc17c88b10c7d 0xc0c32748b18bc2 0x299e0f1859894cb 0x224fcc9f90ac1) (w 0x1d743134a698042 0x29ae2bf8a1c8ebb 0x1cd62bc86df0e69 0x11642aa872b0df1)))) (q (q (q (w 0x102c1be833909ee 0x214c48689de94db 0x2202486c5e109ee 0x280c0044a6f80ca) (w 0x29ce01b80fc94e3 0x15de2bb857510bd 0x192a53ac27f02b1 0x29de2fb8a3b9476)) (q (w 0x129a53cc5f70c95 0x29f62018a7b86ee 0x1d9a4fcc38d13f1 0x169a3b3c4b30216) (w 0x142a53fc3270e82 0xa1c3284a818672 0x2a161d785609507 0xcca4e8c37d13a1))) (q (q (w 0x1cda543c4d509ae 0x10e44e34a898cee 0x8ec11c8158938f 0x2a364e389949517) (w 0x15e2547c56d0c75 0x18544dc45798e66 0xd9c1b185b09523 0x16d41b685b29527)) (q (w 0x2a5e27e8560952b 0x2a661d383a10781 0x95254dc3b10731 0xe2c2b0428f851e) (w 0xe842aa4a9d8b02 0x19dc39143a18756 0x2a3e2f08a8e953f 0x2a8608e83930955))))) (q (q (q (q (w 0x2a8e32785d305b9 0x59a552c5cb0ac5 0x9e41334aa78d3a 0x2aae17182df1553) (w 0x2ab61b583711135 0x71c557c11505bd 0x38c06f80089563 0x12ac05d84209567)) (q (w 0x12f41c58a19156b 0x213c2784ab78662 0x2aee1b88a369573 0x2af611582b50dc1) (w 0x2afe17689251149 0x223a560c33908b1 0x8ac190488f817a 0x17ac2f48577056a))) (q (q (w 0x28da561c6410c7e 0x229a562c32d0a76 0xe642554ac7955a 0x108400380bb1593) (w 0xb943ee4acb93ae 0x1402567c5df159b 0x15fc44d8a1d0a76 0x2b4e180815895a3)) (q (w 0x21644b9c9730645 0x15a41dc8a6695ab 0x1a940db4a678ac2 0x16243254ad78d26) (w 0x100c1bb896c95b3 0x15824b6c4a90956 0x14fc1994adb8b02 0x10e41da883895bb)))) (q (q (q (w 0x2b7e2c085b09073 0xc8a55acab5094d 0x44c2544ae185da 0x2b9617688a495c7) (w 0x19424f6c38b13d9 0x193a573c5870602 0x6d2574c5f905fa 0x170a575c66f0d46)) (q (w 0x2982576c7790e96 0xa1c3014a6186ee 0x180e0ee823c850f 0x2b02577c25902b1) (w 0x213c56f4ac18816 0x1df63be8ac095bf 0x129a560c2390b71 0xcca578c3b90762))) (q (q (w 0x16c04a4af3876a 0x2bd62c5864c812b 0x1d9a388c3770e21 0xcc455a476785e2) (w 0x2ad257bc9f914ce 0x282257cc8670862 0x219a57dc3d106ca 0xe1c55a4afd8862)) (q (w 0x10fc21a886695ff 0x29de53b83329603 0xcca581c33115fd 0x2bda53cc8d714f2) (w 0x9242e24af7871a 0x16144ca45e78bce 0x1341ea4b058666 0x2bf2583c3910ad2)))))))) (q (q (q (q (q (q (q (w 0xe2456d4afd8872 0x2c262f0863e95b7 0x2c2e113822b0ced 0x14be297815f0a19) (w 0x188a586c28d0c49 0xcd42854b0f926e 0x1b7c3a985ec9623 0x1d4e1d789b28dbf)) (q (w 0x2c4e20e811b0959 0xf4258ac3b10b61 0xf9c4ac4b178712 0xfac29f8a3692b3) (w 0xfac4da4b198666 0x28561968a149637 0x15fc55689c70665 0x22f451983d6963b))) (q (q (w 0xcfc51a43498692 0x1d5e1d887569467 0x28da58fc9b907aa 0x1d5c4dc4b15962a) (w 0x2c8613282e28eaf 0x1774591c2d30951 0x2c962f984170c9e 0x142a593c2450b91)) (q (w 0xd341ec4b2986be 0x6ce0d9855a9657 0x2652571c41d15c5 0x5f2596c3310b12) (w 0xedc199417d8322 0x192c1db8a38965f 0xcc42ca4a398c9e 0x2cce1a183d69663)))) (q (q (q (w 0x116259ac40b08b5 0x17844664b378816 0x2cee44382dc9673 0x1400f842308d9) (w 0x12f455a4b3d8d62 0x2c1259fc9bd0906 0xd9451a4b059182 0xd945568a349683)) (q (w 0x12344604b43865a 0xb325a2c4f309e2 0x1b0c14a4b478d02 0x2d2e05e84209693) (w 0x269a5a6c3e51379 0x195c5234b4f897e 0x17ac2f48576948f 0x19bc35181b88bd3))) (q (q (w 0x2d4e0e082de96a3 0xb8a5aac2b70fd5 0x15b448f4b578386 0x2d661788640923f) (w 0x2d6e29885330aed 0x26ba5aec8af15c9 0xbec0ac47418e82 0xbcc1914b5f85fe)) (q (w 0x86c3374b618566 0x13341994b638432 0x2d9e2758b6589a2 0x2da610c821b02a1) (w 0x2dae16f827905c5 0x5f2421c8430ee1 0x5320bec0210412 0xc0c32842098dde))))) (q (q (q (q (w 0x2dbe038821296db 0x15a25b8c1c305bd 0x16b41084b738a02 0x84a5bac1c311be) (w 0xf6228cc5190b5e 0x10c420f4b7780ee 0x26440c0821496f3 0x2df613c864e96f7)) (q (w 0x1bd659b840b0de9 0x147a5bfc0290429 0xe3457c451f8b76 0x26c621c89b09703) (w 0x2e0e25580bb094d 0x2e1615b82ed1671 0x2e1e21c84310951 0x2e2627f85dd0c35))) (q (q (w 0xe5a5c5c3ad0735 0x2e362b485630762 0x4641818aa30951 0xfbc2784aa38992) (w 0x2e4613282dc971f 0xf541eb83af137d 0x2e4e52186ee937f 0x2e5618181110265)) (q (w 0x15225cbc0750425 0x145c1b38a090c16 0x8842938a4c9733 0x7940f48650949b) (w 0x2e760cb81809737 0xb6a5cfc171041d 0x16d25d0c2df0172 0x7ac0304ba383ca)))) (q (q (q (w 0x18025d2c1310266 0x225d3c5cd086a 0x2eae0598ba98096 0x1eba5d6c9510f85) (w 0x235c2544baf85e2 0x26644a3896c9763 0x2ece17c87ae92db 0x1f0a5dacabb0ead)) (q (w 0x24cc2d04bb78426 0x1dc03c80089773 0xf425dec7c31777 0x15ac2ab4bbf87d6) (w 0x115622a85c29783 0x9f41334bc38a22 0x1b9634986e4978b 0x2f1e2ad891b0b4d))) (q (q (w 0x2f260a982311205 0x168c28681f50aad 0x195448488610e56 0x2f3613c830a9797) (w 0xc9a467c2ab119d 0x10cc57948d191a2 0x732579c4ad0956 0x25445bd818102a6)) (q (w 0xf5a5e7cb7b00a2 0x21143124b8b9716 0x2f4e0e9894097a3 0x233a5eac1c11555) (w 0x2b92467c6590caa 0x23423a0c22d0e82 0xee42cc4bd78556 0x15a44fb856097b3)))))) (q (q (q (q (q (w 0x2f6e19a851093ef 0xf641ea836315e5 0x2f7e1c6856897bb 0x170a5f0c4030b91) (w 0x15ac2b34be389ee 0x1a8e351866e97cb 0x7f25f3c9470b8d 0x93c1484be98d66)) (q (w 0x24de49b862497d7 0x1662143c647050d 0x6945f2464783da 0x108421984aa97cb) (w 0x25925f7c70f17db 0xd0c4ce4965849e 0x28dc1b383d6933b 0x298c5d84bf187d6))) (q (q (w 0xb22531c32f0986 0xbbe189824705de 0xc4e27984cd0d59 0x23025f9c5e11031) (w 0x2d342784bf58682 0x13dc4094bf789de 0x1f6e32a87da9027 0x9a25fcc36706a9)) (q (w 0xd941aa4bfb84f2 0xc9c42389aa97fb 0x196432a82b708ea 0x300627b85c497ff) (w 0x15a2601c53f0b61 0x1e0a602c5630762 0x30263e48c0780ce 0x158a605c3e10b4d)))) (q (q (q (w 0x49c26c4c0d8b06 0xf1a607c4eb09e6 0x2006400881d0672 0x30142b1864705bd) (w 0x267e4cf86968c8f 0x19cc3534c1185da 0x1f1260ac1b51827 0x2e8400448b5916a)) (q (w 0x84410780210096 0x30660dd8c1785be 0x844107804b14d1 0x1284219842294d3) (w 0x30760dd81589837 0x307e326843f0c01 0xa6416d4c218ca2 0x5643e381dd03ca))) (q (q (w 0x308c14d820e9847 0x308e3e381590376 0x308a4a4c9490c49 0xaf415c88f5061a) (w 0x149c5e84c238d36 0x102c5e14bd18ede 0x2f42564bc38672 0x158c0f682da984b)) (q (w 0x309e0df897b0532 0xb6a614c97b1719 0x64c1074c2b84fe 0x307c5734c2d8332) (w 0x246260fc3010b0e 0x10cc20f4c2f8602 0x268e4d18600883f 0x30c610a81bd12a1))))) (q (q (q (q (w 0x158a619c58b1791 0xb7a61ac1bd0b0e 0x30aa4c6c1bb131a 0x268c2ff4c2b84ee) (w 0x268e2c189028bff 0x16ca61bc84f0b6d 0x1c5427d4c398afe 0xdf41e044fb8cee)) (q (w 0x12b44e483988e2b 0x2f064858bc09393 0x30ee27788c709b1 0x16522f8c5f10c99) (w 0x70c5c64c3d8772 0x30fe0e18568971b 0x186a620c60f1711 0x30b40ac4c438a46))) (q (q (w 0xcb419784d8988b 0x1f2a624c9c5188f 0x183c27f4c4b88ea 0x2ec5d085dd0386) (w 0x30f43274c4d9722 0x313e1418c3d8c9a 0x314610781c31241 0x177430884a1083d)) (q (w 0x5640b78b6e8943 0x314e0dd81c10012 0x3156038806d0011 0x1f32629cc530422) (w 0x315e25784b3113a 0x8cc0b780710419 0x316e2b387d098b3 0xfd61fa83fb0665)))) (q (q (q (w 0x317600f80250425 0x56262fc1e302b1 0x318e11a8c618462 0x31960f681e91831) (w 0xd72633c1bd1819 0x75c0c48273074e 0x168c31e863b0b42 0x1340e6435d8cbe)) (q (w 0x54c6168c698426 0x168a0c9c1990326 0x31b61108c6b8a4e 0xa3a637c03501f1) (w 0x2b12147c26d0146 0x25d2562c32f109e 0x16e2541c57f1506 0x23043284c718a7e))) (q (q (w 0x268c28985b298e7 0x1aa40d787d1181a 0x213c32585f711d2 0x54c604821f1182) (w 0xc340f281df05ca 0x1e0c09f83010f8e 0xfe463983070f5e 0x145410745138b16)) (q (w 0x7942d981df181a 0x213c2fb8bc918e6 0x1f0c1fc88c10c96 0xf0a28ac58b0a26) (w 0x13741be887d1152 0x268c03282109347 0x14543e889d70f9a 0x192c21a85f711d2))))))) (q (q (q (q (q (q (w 0xf6c460884f07e6 0xc043e3830d03be 0x79428987c30f92 0xfb42c583f918e6) (w 0xbf4326451387fe 0x14fc46045158bf2 0x239a63acae90b6e 0x29b43e44c778b36)) (q (w 0x14411b81ca94db 0x243c4538c2b029a 0x12342698633057e 0x31dc63a85ab1182) (w 0x17e457485150afe 0x66431945158c6a 0x15042d885b70c86 0x18d446088e7091a))) (q (q (w 0xc0c0a64ae98b36 0x17dc319864f0582 0x16dc42783ff09de 0x213c2754c758a82) (w 0x18cc63cc5f718ef 0x150463a819918f7 0x16244de4c7595d2 0x18b6316864b18fb)) (q (w 0x1e0a63acae918ea 0x31d40ac4c7f843e 0x19fc10045158a2a 0x302419c8163043e) (w 0x1f2c46487c30f06 0x1f3c0c983db07fe 0x18244ba85b70c16 0x1f140cc8c770bee)))) (q (q (q (w 0x1f242a0860d116a 0x2ba463d8ae9134e 0x23b20c9c5150a82 0x1af44a385c90fba) (w 0x93c2bf829311f6 0x1f54326879901ae 0xafc3e288b50f96 0x182c30382a304fe)) (q (w 0x1f3c3e386330c1a 0x193215fc5f90c12 0x16a4325467f8afe 0xafc29f88c109d6) (w 0x14540c981590bf2 0x16c215fc62f0327 0x31f432645158c92 0x145641c85150bf2))) (q (q (w 0x64c28a8ae902b1 0x18b40c942bf857e 0x4f452b4193857e 0x23a415b82eb057f) (w 0x1f5c26987af061a 0xadc15f45158f8e 0xc1418687af11d2 0x1f1c28a864f05ca)) (q (w 0x278a15fc7990fae 0x239c26987af027a 0x18d442a86cf0eb2 0x193c3e584750b36) (w 0x145617e87d711d2 0x1440908c4d0395 0x16a612e82db05ba 0x64c15f85150f31))))) (q (q (q (q (w 0x18b61be87cc8a2b 0x1f3a45ac5dd0fa9 0x29b43e748ed91f6 0x1bd419a8617146a) (w 0x134c3e685a90faa 0xb7408187dd11ce 0x1f4428a869b04b2 0x12bc2b5857f0b12)) (q (w 0xafc17e864f0c9a 0x166c31a87cb08ea 0xafe3cc81930fae 0x30dc11b814d09e5) (w 0x26ec47384cb09a6 0x1624327859b0c6a 0xb6c16e80510396 0x126a28ac64d0afe))) (q (q (w 0xff419945a986fa 0xbf428a82be8deb 0x145608c84a8857f 0x1f0a22ac4550a15) (w 0xdc42a54a6d837a 0x31d60d7855695d3 0x26f2289c5130b69 0xf5263dc48d145e)) (q (w 0x1d41ea4c81871a 0x218c32d4c8387de 0x18643e5486389ee 0x1fac23a879a990b) (w 0x32260f68902990f 0x1002645c56d148d 0x83a646c32f0662 0x5b40ac4c8f809a)))) (q (q (q (w 0xde1b780369923 0x182647cc8f0425 0x4dc32880470776 0x1bbc45340478266) (w 0xffc6044c93865a 0x183c3ea4c9587da 0x6740cb8212992f 0x2fc61968bf09933)) (q (w 0x326e196839b1075 0xb8a64ec5411241 0x1240314c9f8416 0x328e260889c9943) (w 0x402652c9bb09e5 0x177c1444ca78192 0x32ae2fd83329953 0x306a143c43f050d))) (q (q (w 0x19845724c1b8176 0x26be32f89ae95cb 0x2c22656c3eb1805 0x197c4d64b098cba) (w 0x2cd626d8b34935b 0x2d0a39cc4dd0e71 0x19745b04b4386d6 0x307e0ab8c1e96c3)) (q (w 0x1bb2636c66318d9 0x182c54846ed8662 0x1df626e877c9523 0x26fa3a0c6670e81) (w 0x195c3ae49bf8872 0x32760a98c9c8ebb 0x2732432c66310c9 0x197c50849cd8cba)))))) (q (q (q (q (q (w 0x28be1968a2e9423 0x24b2458c65d1161 0x130c592492d8cc2 0x1aa618886a8964b) (w 0x2f5a55fc30d157d 0xc346084bd7861e 0x2cfe2448b3e9823 0x278a526c3111499)) (q (w 0x136c59b49e38cca 0x9961328c4c89b7 0x2f52547c663151d 0x13744e84b37800e) (w 0x2b461968ad093a3 0x304255fc661157d 0x199c5264bd58cc2 0x30461758772949b))) (q (q (w 0x47a626c1e30b29 0x24b2657c003000a 0x1432658c7f905f2 0xe345ee4cb389ee) (w 0x15be2b7885e996b 0x146e014851b1739 0x157c02a81e30399 0x143e19c850e90bf)) (q (w 0x32de0bc816d1205 0x7c150861317f5 0x1543354bfb800a 0x32ee0288a689973) (w 0x13aa65ec75309e1 0xcbc19884330802 0x330630987d4997f 0x158c2b080550391)))) (q (q (q (w 0x330e34f81668393 0x22662c1770011 0x1e44a64cc780ee 0x332626d87cc929b) (w 0xce4665c6170f9d 0x158c6028598999b 0x207c2938832999f 0x206c29388289067)) (q (w 0xc1c8866a99a3 0x20342f0880e99a7 0x33561be855a901f 0xf4266bc32f06a5) (w 0x70c60b4cd988ca 0x144e2c5851299b7 0x83a66ec0b30241 0xeec0314cdf837a))) (q (q (w 0x338e025807c99c3 0xa82672c0b305b9 0x339e00280b302fe 0x2bd2674c40b0b85) (w 0x19422ffc58b0bfe 0x1ba41e24af5897e 0x20c42f0882c99d7 0x33be27b87ce99db)) (q (w 0x149c2e289330b45 0x2baa499c65709ee 0x182c3e54cf183a6 0x1e44b783d899e7) (w 0x1fa42f087ea92df 0x33de3a487d499eb 0x46c4c480bd05b9 0x704056812099f3))))) (q (q (q (q (w 0x33ee16d82dd0512 0x2e8416f80530241 0x1f8664387e099fb 0x1f2c3e788fb1501) (w 0x13a62748afa9503 0xb72643c5270c49 0x2caa612c11b184a 0x9743ea4b2b80f2)) (q (w 0x34060bd850099ff 0x33da681c02907ad 0x1c3a67bc6130c1a 0x252c4d7470f8726) (w 0x8dc108494b935a 0x341e03882149a0b 0xa84109823315dd 0x3426070817700e2))) (q (q (w 0xb6a685c3770acd 0x25ec2b14d0d84c6 0xc343e381c318ca 0x344663188f49a1f) (w 0x2eaa689c0710011 0x18343004bab803e 0x165419883b90c9e 0x3456309815302aa)) (q (w 0xf0c1bb861716e5 0x34540e1887500ca 0xf842d2873b11c6 0x184c10b86590cae) (w 0xc343e3869b02da 0x15ac47a82350fa6 0x21d45d08bba91c7 0x345418687c70386)))) (q (q (q (w 0x1a6c0b688e30f92 0x333a471c8f5046a 0x238c2c981c312f6 0x1a6c0a9830d0f8e) (w 0xd72471c8f5046a 0x188c31285c3084e 0x21143a5873b0ed2 0x149c2ab87291216)) (q (w 0x1f442b6865711f6 0x31740044b738faa 0x33dc5b987d69a2b 0x1f4a5b9c7d90c1a) (w 0x18a42b585270b66 0x1bcc39587590aae 0x1be63eb86570df2 0x1d2429382bf0fa5))) (q (q (w 0x196432b86270c52 0x308c151830d0f8e 0x1f4a15fc2830fae 0x15ac32685b316e6) (w 0xafc3ac890b0aae 0x23ec3ea82990fa2 0x11d430986170f9e 0x308c3cc860d0fae)) (q (w 0x9fc14186190f96 0x240c5e087589a2f 0x345c29285470c52 0x23ec15187d10cae) (w 0x11d430986170f9e 0x308c3cc860d0fae 0x2f060ac86190f96 0xf5c38b8a810f91))))))))) (q (q (q (q (q (q (q (q (w 0x18a41b683670eb2 0x1f5c32b85250a92 0x142c19b832a9a2f 0x101412a883f0d6e) (w 0x15cc2e185c50156 0xe8c32687d90e92 0x1dd42ad85570ad6 0xafc3ac87171216)) (q (w 0x9fc5e082071a2e 0xc3c0ac826b0506 0xa8c3e881bb034a 0x1f3c47d87d50532) (w 0xc343e381c30c2e 0x1f5c23a861311ea 0x1f2c61187990c1a 0x214214cc69b0c32))) (q (q (w 0x2e5c1e8878307b6 0xcd43b087c91212 0x149c42d86291502 0xddc2b585b30fa6) (w 0x1c5c485855b0aae 0x237447d87d10cae 0xafe3e7830d0f8e 0xcd466686c10f91)) (q (w 0x2eea35bc6190f96 0x1f343e484ad0236 0x116426d83c50806 0xc343e386590d6e) (w 0x18643e586130faa 0x16dc1ed821300ca 0x1adc1e583988d6f 0x15ac2ab872d1152)))) (q (q (q (w 0x1f4c2d985b70b12 0x189c3148cf70a4e 0x23ec37c82bf0eb2 0x237464782130fa2) (w 0x195c0d0819911ea 0xa6c151830d0f8e 0x11d430986170f9e 0x308c3cc86190f96)) (q (w 0xa660d282990fae 0x30ac1618c2d11e9 0x1f1c34d860d0532 0x252214ccc23061a) (w 0x11d459a429b8cae 0x1ade24984ea857f 0x30f46108b310c01 0x33f2396c2830df3))) (q (q (w 0x23b42e2483f8946 0x23b6631820e90a3 0x2c224a4c60d0d35 0x295632c84b314aa) (w 0x1f64598c2fd15a5 0x5b43ea840b14aa 0x1ebc3e686130f96 0x44408d86190542)) (q (w 0xb8c17281030166 0x25243eb82991742 0xc343e3869b04c2 0x29562058a54972f) (w 0x23d25cbcb9711e9 0x1f1c08a8bc1998a 0x2f02611c69b061a 0x1f6452a87cd023a))))) (q (q (q (q (w 0x40c17289490fae 0x18643e586130faa 0xb8c61187af0d36 0x29565cb830d0f8e) (w 0x23d417e83011921 0x1a6c18687c714aa 0x2ea600f8ba894ab 0xa845d4821511e9)) (q (w 0x2e5c34d829914aa 0x295618687c705c6 0x8b4106806d0f05 0xf846754ba9842e) (w 0x1f243c18c0b0672 0x2eec10b82330a4e 0x83c3e787cb00ca 0x1f4c30b8619042a))) (q (q (w 0xc04577816d11da 0x25243eb86590cae 0x295434d8259172e 0x316a5e0c30d0f8e) (w 0xf84523856b0ada 0x2ea4027806d0f06 0x291e5cb8bbb0f92 0x8b41f08c8b0fa1)) (q (w 0x31644bd87830c8e 0xb4c1728a470012 0x1f545e087490fb2 0x23b43e9894904c6) (w 0x1f1c34d8a5504b2 0x2e5c5dd87c9061a 0x2bbc0f2820e948f 0x1f1c34d8a55148e)))) (q (q (q (w 0x15b44994a47861a 0x21d43e782170fa2 0x1f4c52388f1041a 0x96412287d711da) (w 0x1f545e087490fb2 0x1f1c34d8a5504c6 0x1f4a106c949061a 0x218428685271792)) (q (w 0x7b447d85c50e9a 0x5e457787cf1a1e 0x1d24106815b02da 0x9144a487d71782) (w 0x1a6c52a82630faa 0x1a6a0bcc30d0f8e 0x5e447a420d8c2e 0x1f1c6318c1682f3))) (q (q (w 0x98e47a8179061a 0x1a6c18689050f8d 0x1f4c131c26302f2 0x23b64a487d70a4e) (w 0xc343e3817905b5 0x1be40f48c2091e3 0x333c0f48562920b 0x8cc4718782948f)) (q (w 0x343c577856314d2 0x1f1c16f8b970d36 0x238e47a8179061a 0x15c400b86911985) (w 0x2184499850d141e 0x1d3418b82b3056a 0x1f4447d85c50536 0x23c4122831111c6)))))) (q (q (q (q (q (w 0x140447682630fa6 0x25243eb828b0a0a 0x1a6c0bc8d0d0faa 0x1a6c665830d0f8e) (w 0x238c4828a68802f 0x166c47a820d0a02 0xb6c12c82df172e 0x34343ea80170e92)) (q (w 0x1f1c34d81791292 0x29a447a4017861a 0x96400b87d31a22 0x2e5c0bc82db05be) (w 0x5e34d830d0f8e 0x5e61bb84ad0f99 0x6943e986f916e5 0xc343e381c30376))) (q (q (w 0x185c3e7860d002e 0x640d1420d8d36 0x241068d110426 0x9641308aef053a) (w 0x7040dd869b0532 0x98e18687c7002e 0x84c14dcbab0541 0xa640ac8d1102da)) (q (w 0x1f1c00b81bb0d36 0x82c14d4317861a 0x15c600b869b0532 0xce41bb83d90f91) (w 0x1bcc485845d0ab6 0x238e00b81a50cb2 0x3bc31380c11951 0x50447186870eb2)))) (q (q (q (w 0x1e643c182b708ea 0x35401380e1046e 0x195c0bb82a10426 0x70c3e8869b0532) (w 0x5c18687c711ea 0x17ec4ac87c88183 0x177c49085b71786 0x1f3467d815b040a)) (q (w 0x2cc088811b0542 0xa6418b80c10012 0x70c0e081bb0d36 0x1f1c16e8571002e) (w 0x1f32077c8f5061a 0x1c6408d894719d2 0x56c0bb850d0012 0x1f1c00b81c10d36))) (q (q (w 0x238c3ac4317861a 0x1e6415b84750c4e 0x90c0048d09004e 0xa8410980d50166) (w 0x55461e85df062e 0x1f4c1068b730a4e 0x98c16e857101de 0x6ec0d282990cae)) (q (w 0x1f5c3ea87d10382 0x23ec30c87cb0c1a 0x70c34d86170f9e 0x5c18687c711ea) (w 0x33ec2ef831681df 0x2cc088811b0542 0x151c0ac80c10012 0xa6416e85711932))))) (q (q (q (q (w 0x23d40e081bb0d36 0x1f3c18687c7002e 0x26e2060c5250fae 0xf142ab83db0ad6) (w 0x1c7c38c88a91332 0x1943e48a810672 0x2464c854300f2 0x9641308aef041a)) (q (w 0x23ec07785250182 0x183430c87cf0f96 0x69434d86590c2e 0x70c3e881c10376) (w 0x5c18687c711ea 0xc0c3d740c18faa 0xca4313813d0e92 0x11d447186cf0eb2))) (q (q (w 0x85c3cc88fb056e 0x9c07087cf0fae 0x183406a8c5d003e 0x186415087cb0c2e) (w 0x1a6c14c865702ee 0x1f5447a81c30fa2 0x5c06082d105ca 0x238a077c30d0f8e)) (q (w 0xca442d86cf066a 0x1ebc688813d0fa6 0x1f4432b830305fa 0xc343e388f50386) (w 0xadc10b82e5002e 0x1a6c30687d708ea 0x1bcc15f87cc841b 0x189c25787591312)))) (q (q (q (w 0x98e3ec8cf70eba 0x1e6415b8475041a 0xa7c05b80dd0426 0xb943ea865701aa) (w 0x70407780090182 0x1f1c47a81c311f6 0x18343eb8017061a 0x249c65b420d8d36)) (q (w 0x56417e8b730fa6 0x6ec0d2816d040a 0x5c18687c70386 0xa7e34d860d0a0a) (w 0xc343e3865704c5 0x1a6c30687d708ea 0xc5e1bb84ac84c7 0x242c15f81790ab5))) (q (q (w 0x5e600b81a50de6 0x3c4314802d0481 0x4f40bc86870eb2 0xc0c17e87af02b2) (w 0x81c15b847504c6 0x2dc06e820d0f32 0x1f5c14f82a101aa 0x1a6c14c86570c1a)) (q (w 0xb943ea87d10376 0x2406082d505a2 0x70c47d81c101de 0x5c18687c711ea) (w 0x1a6c30c87cb1996 0xf5200bc69b0c26 0x2c22016c04d00aa 0x1432026c65d0ed6))))))) (q (q (q (q (q (q (w 0x16da060c8fb0a4e 0x2e7c3e140ef87da 0x5e608d8a6881e3 0x1f5a106c3390f91) (w 0x181c3ea42418c0e 0xa1c272863284c7 0xa661278292850f 0xb7214fcc2b1889)) (q (w 0x22a41e3432985fa 0x195446844e590fa 0x275432745718cb2 0x1a1e0dd8ba08caf) (w 0x204234dc58918e5 0xc345f546f389ee 0x1d7608587ae8e3f 0xf0a3b5c4dd0f91))) (q (q (w 0x1a5a42dc1ff1156 0xfc42db48ab97d2 0xc3432f865a91a3 0x7f401f8bd291c7) (w 0xc344fd48ed8402 0x8844388c6c91e3 0x23d60dd893a90e3 0xa5a493c2210649)) (q (w 0x10c0db4933849a 0x6de18682c90596 0x22ba2fec43b0bf9 0x31d2457c6e10cc2) (w 0xab452449498ada 0x27ee21d849293ab 0x26a524c3390789 0x148a52ac1ef03d2)))) (q (q (q (w 0x5bc1094a8182f6 0x28fe1798a3e96e7 0x6e25cbc1ed182d 0x8cc0ac4ba9807e) (w 0x15a25e0c22f1757 0x2ea41004bc38726 0x17ac27d4ba983fa 0x3c0b544fb8bc2)) (q (w 0x5a20b5c1fd03fe 0x4440044bc98026 0x168c30f863c97a7 0x189431c85a297d3) (w 0x19bc34e816a8c73 0x2fae039891082d7 0x23fa611c0751191 0x1cac2ab48ff80da))) (q (q (w 0x316e0bb8212988b 0x281a62ec38d1405 0x1a4c2bc4c75871a 0x1a4e1ff85b48af3) (w 0x159a5a3cb470d2d 0xe2c2b34c8b8712 0x4e44524ca98b02 0x23241c688ea9987)) (q (w 0x332e1f784f2998b 0x13341fa4b939726 0x290c37784f309de 0x26e41b385b0999b) (w 0x33ae1168c0a99d3 0x2bfa67dc3e5145d 0x1bba57fc331097a 0x14f461c4d0987ca))))) (q (q (q (q (w 0x343654a88d69873 0x1bba5cec0211739 0x1ab42754d0f876e 0x10ae21585ee9a23) (w 0xa422f7c69d0cdd 0x12fc4754d1782b6 0x346e29f8c369a33 0x347655c848909dd)) (q (w 0xfd24cbc30d132d 0x347e27784f10916 0x348636786c5132d 0x14da691c663190d) (w 0x3496286851106b6 0x16d448383b90665 0xabc0ae82909a4f 0xc340d7899e855f))) (q (q (w 0x34a64de88a6933f 0x1ab4695c9bd09e5 0x26f2696c4cd09a2 0x34be27884f309a2) (w 0x1722698c6cf0641 0x13e4215c5c50856 0x19bc33b86990eaa 0x13e42f285c48d33)) (q (w 0x7f227cc71302a2 0x17cc3274713834e 0x34d62bf85b49a67 0x349a520c3ff1481) (w 0x11bc2754d378872 0x177405d84a09a73 0x13bc6878a8c8943 0x13ba687c4bf09e2)))) (q (q (q (w 0x1445ee4d3b9182 0x159a69ec56912c6 0x2b7269fc1dd03d2 0x16362da85b70b1a) (w 0x163437ac3f70de9 0x2b7627b85c88b1b 0x226a0ca9518e5 0x2a242be4d4381ba)) (q (w 0x35161d1857c9513 0x351e29d83fd0b6d 0x156a6a4c37707a5 0x352e27b89f51332) (w 0x353633b87231a49 0x13ca6a7c221157d 0x349e2788a231a4e 0xcca6a8c30d10a9))) (q (q (w 0x21144f14d538a86 0x155439787290dae 0x355e4de84ee9aab 0x189268fc14b1a3d) (w 0xae46534acf959e 0x95e35c82569ab3 0x259a35cc1bb1241 0x7045574967843e)) (q (w 0xb8c0ef830a955f 0x1e41094d5b85ba 0x56c0fc8bb69abb 0x95a6afc21700ca) (w 0x29a43e140a7814e 0x29a6114832684af 0x1eca6b0c0771321 0xce436547b385f2)))))) (q (q (q (q (q (w 0x35960e18d069ac7 0x8522c6c2390b19 0x8ec2db4d6780f2 0x8426b4c3f10a82) (w 0x1e6a6b5c1bb045e 0x1e625aac95316aa 0x5b41094d6d81ae 0x8843b94d6f8466)) (q (w 0x322e2c28c8a9ae3 0x19426b9c8730b4d 0x35d654383330b12 0x350a46ac16311a9) (w 0xce44314d4381c2 0xab43c34d7782c6 0xc8c10f87878f2a 0x157c54d4d79864a))) (q (q (w 0xbe44184a9b80aa 0x12c09047bd8f7a 0x35f664b87ce9af7 0x295a6bfc19d0479) (w 0x295e3eb87c5055a 0x360600180050241 0x1ef6191887b0f79 0x16c2098c05d0261)) (q (w 0x3da6bfc5b51afe 0xbac3c04d838192 0x1b7e1af86de8f03 0x3616332822113a9) (w 0x35c25adcb5b0b4d 0x93c4784d718cce 0x36262d187d29b0f 0x143a6c5c1630f9d)))) (q (q (q (w 0x21e42ac450f82c6 0x93c20585c890f3 0x144e0f285129b1b 0x28426c7c06507a5) (w 0x67449c4d918ada 0x36560b18cb29b27 0x365e12787490b89 0x36663fa81af1049)) (q (w 0x1afe0d2856b0d7d 0x16d2068c0af01a1 0xe344fb4d9b87da 0x255e4ab87d093ef) (w 0x2d2a0e4c57f0391 0x132428a82dd14c6 0x71c2b44a638232 0x24d642a8934838f))) (q (q (w 0x10d44eb4b4b8a4e 0x193c32886010b1e 0x367613e82688b1f 0x16926cfc53d1241) (w 0x21cc6054b5b96b6 0xa40bf48738446 0x35ce2938d729b43 0x20b44128ced1801)) (q (w 0x3f447e82a09b47 0xd9c1b8837513d2 0x23f651b8765065e 0xcc41c58a671569) (w 0x16441db8a5493d3 0x7bc67045938b26 0xb2e18682ca83df 0xb3a166c30d0599))))) (q (q (q (q (w 0xc3416442cf861a 0x221618688848593 0x1c52524c4df1491 0x199c675471589ba) (w 0x2fee0108bfa94ab 0x21ea670c0b519c9 0x198c635487b8cce 0x244e188891298d7)) (q (w 0x17fa51ec4cb1479 0x10c465f45ff82ae 0x339605c8ce6997f 0x346a5c9c1451725) (w 0x5146664ce7865e 0x259e1888966999b 0x361246ac31511a9 0xc344fe4ceb862a))) (q (q (w 0x21c6333887093fb 0x2d1a4eac30f13a9 0x137c6bb4b47861a 0x298e1818a6289bf) (w 0x1d9a41fc83f05bd 0xc346084767861a 0x139626e84e49823 0x2d6a52bc01714ad)) (q (w 0x199c5614b5b8cba 0xa6618682989587 0xaba43dc31110f5 0x13742d442af862a) (w 0x16a62f98a3c89bb 0x259a457c2ed115d 0xc4443849678cca 0x275633289d490e3)))) (q (q (q (w 0x137a502c65f1409 0x2a744f444df862a 0x28f6613815893d3 0x309e4178da31039) (w 0x108421983311591 0x33b44e14ac99392 0x33b63d3882f1016 0x32aa40acc6b1029)) (q (w 0x346e46b864f165a 0x72a6bbc15b0541 0x7541644d8583ba 0x369623a87989b47) (w 0x3232106c20d0f9d 0x260430084eb1602 0x124a300c4bf0fba 0x10046d3c4f31446))) (q (q (w 0x2c243ec4da99262 0x36b62578d1e9b57 0x21b6278886d1569 0x12f41fa86ef09e5) (w 0x2ae26d7cd1f0976 0x13ba6d8c4ef0916 0x2d026d9c4bf151a 0x12fc46088bb0d5a)) (q (w 0x2d046d34db58996 0xf845244b4189e6 0x2d064988b409b6f 0x20426dcc3db1b4d) (w 0x13c26ddc7b90216 0x212c4294dbd897e 0x5b446e484b98d6 0x36fe130800891bb)))))))) (q (q (q (q (q (q (q (w 0x37063ec85e10fa9 0x24a26e1c35d0c49 0x3043e74c899912 0x81c1ea40c18fa6) (w 0xd722b3c5671b8b 0x205440b435d8aee 0x4ec3c148119022 0x83a09dc7990f5e)) (q (w 0x31a60b6881598d2 0x1f5a6e3c56b1095 0x1d743e64da59b4a 0x2b8e57180089b93) (w 0x2e0a6e5c22103f9 0x36fc16e4dcd871a 0x2f0e0e28bc29b9f 0x37460e1826105c5))) (q (q (w 0x19aa6e9c4c90951 0x24944894dd5871a 0x102c56e49138622 0x2b766e88008924b) (w 0x1f42534c2b514d1 0xcca6e8c7c913a2 0xec44dc4dd79462 0x376651a83d1065a)) (q (w 0x376e11a816d041d 0x2b5642a86cf15a9 0x37764b581df0391 0xb8a5a9cb531b9d) (w 0x26340ac4ddf95de 0x34363248d0c9bc3 0x2df26f1c32f0ead 0xc1409a4b7d84fa)))) (q (q (q (w 0x65c4f985b69bcb 0x2cc05c8ce50542 0x14c025866a93e7 0x379e1e5839699cb) (w 0x37a63e884dd0f91 0x35da682c0751a09 0x105c3564d778546 0x25242b6891c9bd7)) (q (w 0x1dac3e6491d8caa 0x6660cc82428ed7 0x1e624a4c27f0541 0x37b609c814717fe) (w 0x11bc2b582b71125 0x371a6f7cdb30f32 0x371e32786510bbe 0x330a6f8c4310841))) (q (q (w 0x25b444e82eb0da2 0x1f1c32a8caf0f5e 0x16540f68dc6913b 0x37b44d28db308de) (w 0x24743ec8d19113a 0x1f5c3e982210a4e 0x13dc3e388c915fe 0x1e6244ec7d10faa)) (q (w 0x211423786ef13c6 0x1ca44d381390dae 0x156c68c8a230e5e 0x26741bb87571bae) (w 0x13dc44e8a0707da 0x1f1c3ea87cf035e 0x19644fb87d10f96 0x25ec30687d70006))))) (q (q (q (q (w 0x23243098aff0c2e 0xddc355472f8f86 0x13dc44e821f140e 0x1f543e78783035e) (w 0x27dc3e887cb0f8e 0x1f0c397806500e6 0x25ec464860d0006 0x1f72355c6170c26)) (q (w 0x2bf458089a5024a 0x281c3568caf15ee 0x25441c68c81196a 0x184c355817700f2) (w 0x1aae464800312f6 0x1126224844d08a9 0x212a22ac3011b8d 0x212e2b6872f8892))) (q (q (w 0x283c172844d1b8d 0x1cec36b8717064a 0x13ac1ed870b0e8a 0x2ffc3cc814b0dde) (w 0x113632c86550272 0x36cc23784550b29 0x232468c844d134a 0x1f0c3e982210fae)) (q (w 0x212c3ec445591f6 0x149c47d845519ee 0x1f4c3e787d50442 0x1f44355860d0fae) (w 0x232430b8cfb0c26 0x3552425c7cb0f86 0x4e43cc889d8ad6 0x13c423786ef151a)))) (q (q (q (w 0x1f5c32c8d19134e 0x281c1bb83ed0c1a 0x114c2e14bff9192 0x1d6438b87750a16) (w 0x2c5429284490c46 0x1f5447d8bff19ee 0x18343eb86550f9e 0x281c30b86130fa2)) (q (w 0x1e825ffc8c907da 0x1bbc5468139113a 0x34644d384f108de 0xfb430687d70cb2) (w 0x22764648a0706ee 0xbe447e82a31259 0x12bc26087b5029a 0x7c4d28c770272))) (q (q (w 0x378c4ce837100e6 0x1f643b28b15101e 0x251440384f7113a 0x212c50383ed17fe) (w 0x18343eb828b0cb2 0x185c67d86130fa2 0xcbc5d847b59192 0x265416a82fd174e)) (q (w 0x212e68c86510c96 0x15b429388fb0e5d 0x1f4c3e787d519ee 0x247a397c6170c26) (w 0x201c40584f70a4e 0x212c3ec872f128a 0x1f5c1458655189a 0x33ec30987d10c1a)))))) (q (q (q (q (q (w 0x85c6b381a50c2e 0x1e435581770426 0x346a397c8c90f6a 0x8d43b2815905fa) (w 0x6ec39783ed133a 0x5dc03c8d670426 0x184c30b8cfb0f6a 0x1cbe35588c90c1a)) (q (w 0x15a44fc82d50fb9 0x2c044bd87b5871a 0xfa41f286ad15e6 0x1cbc1c68a071406) (w 0x32ba355c8c90d56 0x23d410a472f824a 0x1ab450148078426 0x23ac30c86aa9017))) (q (q (w 0xcb42c28a268d57 0x1aae30c86aa913b 0x1ec632c8cb10f61 0x1ec63d887c11259) (w 0xc8247ac3a907c5 0x1b5c39d87590c72 0x29fa47ec7210e2e 0x196432a8527056e)) (q (w 0x21343c08788923f 0x24343e947818646 0x20324a2c7cf0faa 0x11d44a24af3921a) (w 0x1f6430687cb0fae 0x12a41bb84bf0f32 0x2cc05b80dd095a 0x1aac00488eb0c26)))) (q (q (q (w 0x1dd45f14ba78fa2 0x214c42e875908a6 0x23ec3a484538892 0x2ffe3eb85270faa) (w 0x11346878def1349 0x149c48e87d91a32 0x232457f86550fae 0x1f1c3e1822111d6)) (q (w 0x232457f845511f6 0x1f2c3e887d311d6 0x1d84429444d8c1a 0x23ec67b8bcb0892) (w 0x15b43e585270faa 0x184c3e1844d0fb2 0x1f4c30687d70fa2 0x35dc060444d8f9e))) (q (q (w 0x1d6c38c80bd0fb6 0x184c3ea896d0952 0x1b5c09e877a8183 0x1f6c08987630f5e) (w 0x196432a82b70182 0x263c2fd8c908183 0x1064063844512a2 0x1bbc27586ad0796)) (q (w 0x2bfc3e380c10f32 0x1f5c29387d11192 0x34645c187d30c1a 0x184c3e788fb11d6) (w 0x1aac0048ba7089a 0xb8c626884a8183 0x232457f811b04c2 0x1f2a226c60d11d6))))) (q (q (q (q (w 0x24309844d0182 0x33dc22940c18d56 0x113629387d511f6 0x211439d87691b85) (w 0x277c23b87291216 0x15b42938655121a 0x1c5c507445389ee 0x2a3c1e88769066a)) (q (w 0x13dc5c184af1172 0x31ac18c863c88ab 0x211439d87690c4a 0xddc4ef87291216) (w 0x203440784f708aa 0x3043ec856d089a 0x1f4430687d70a4e 0x23ac30988c90caa))) (q (q (w 0x1aac00487d30f9e 0x2bdc68c8b828183 0x1aac00480c1071a 0x232447586130a02) (w 0x23bc4cd8a3a8183 0x23ac4648aff1a32 0x4745f7444d800e 0x2ffc3e84455800e)) (q (w 0x1ca65f684ac8e33 0x23ac003838f19ca 0x232435580c10c26 0x1f6e0a587988183) (w 0x163a407c4bf0b31 0x26542ca815703da 0x163e25f89d70826 0x1cec48588fb13bd)))) (q (q (q (w 0x212e32a856d0b42 0x129c3ba840317c5 0x212c2d083770e76 0x15b432a85270bc2) (w 0x1ec2425c7d50fa2 0x3023d8c659056e 0x242450040c18c32 0x214c1bb876115f6)) (q (w 0x15b432a846f121a 0x8443e1491d8a4e 0x263e52687c292db 0x19542aa891b0b41) (w 0x15b45dc8be29237 0x26043ee4a018caa 0x12fc546815703da 0x29345c08594949b))) (q (q (w 0x2e0657f84bf151a 0x2e9e19883b11569 0x1e0632c86550f01 0xe3c4f586130e51) (w 0x3041f686ab0012 0x6844f94bb991d6 0x241c6eb8549170e 0xf5c358808d11a2)) (q (w 0x2c46f2815893e7 0x44c0e68dd31bb6 0x308c030814d14c6 0x29345fe83d713e6) (w 0x26f43778b1d0c26 0x1aac25f89a709e2 0x23ac06083ed145e 0x2ed24f9cbb9000e))))))) (q (q (q (q (q (q (w 0x28bc4de84e9198a 0x1ea5dac8eb07da 0x1d245f887b10fb6 0x4e428087d513ee) (w 0x2aea3d8c4c1095e 0x13c457d89b1198a 0x23ac1f68a2f1142 0x78c41f87b08fb7)) (q (w 0x2346cd892903da 0x2fe42a1807b177e 0x13043ec8a3717e2 0x2ed44d384bb0666) (w 0x23ac1f68a2f0fb6 0x23461b47b18fae 0x375435d807b17f2 0x1aac30686130f62))) (q (q (w 0x12ec5dc800707da 0x27cc3ed8bb5134e 0x2c3a3d8c8eb0182 0x23ec176863f0892) (w 0x1f2c3e38cf70faa 0x18343eb87d90caa 0x6ec06281588893 0x112413082e3017e)) (q (w 0x127c251814d01ba 0x2fe42a18c23177e 0x1aac51b8bf10a4a 0x13042578bb90f9e) (w 0x2ed44d384bb0666 0xfb451789f30fb6 0x30447587b10c26 0x2fe41038c36818b)))) (q (q (q (w 0x33146ea86bb0ad2 0x12ec3d8897b018a 0x27cc3ed8bb5134e 0x23ac06083ed0d56) (w 0x11f42408dd68183 0x1d92062c3ed0906 0x376419f89b90772 0x30630c80c081bb)) (q (w 0xe343ab83711629 0x70c11e444995f6 0x1ec64ee85b48d57 0x30630c80c11191) (w 0x1f1c3ea8b850f31 0x185c06049f38cb2 0xe3c4f584aa8183 0x1f063e087c69577))) (q (q (w 0x1f1a587c41b1311 0xe4c2534b85975e 0xedc5464baf93ae 0x1ab25dcc4831376) (w 0x3043e24bcb8826 0x1e64158879297db 0x100c3ab84a68f27 0x189c3ac877517c6)) (q (w 0x195459687d90bc2 0xac44dd848108de 0x1f5c27584850f32 0x1f445f688c91416) (w 0x1f0a5f1c7cf0faa 0x29444eb4bef8386 0x2654506858e94a3 0x2ff61568bec8b1f))))) (q (q (q (q (w 0x233e3cc822d119d 0x118c3e98a7b1219 0x1f542758be308de 0x18543e7860b0fae) (w 0x1f4a486c7d11192 0x29444258413109e 0x182c3eb890d07b6 0x212e46486150f9e)) (q (w 0x26ec546846315e1 0x213c2c7490d8c16 0x24342758a510826 0x2324305884b0fb2) (w 0x26ec2318a188b1f 0x24059846c9097 0xc8a486c8c906a6 0x196432a82ed1a42))) (q (q (w 0x231250cc1030272 0x5e4528c7c3192a 0x4e45f685ad0abe 0x29ee1ff878317fa) (w 0x29ec2b181c314a1 0xffc3c18a190f8e 0x4e427587cf17da 0x129c25484ef17fa)) (q (w 0x29460b18dca9433 0x256c3e381c30f86 0x16842b58563034a 0x1d8435986811212) (w 0x1f4c29386250ec6 0x195425481031432 0xf6c3e78bed0cb2 0x256e2f08bfd09d6)))) (q (q (q (w 0x1f1c50ccbef0ac5 0x169c127856b0446 0x1dd4484894f0b42 0x149c31287590ec2) (w 0x213c1fa87d30f06 0x17844ad84030826 0x1f3c5f688c90caa 0x88e5fe84eb07b6)) (q (w 0x243432882d50e5d 0x1cbe1fc857f12d6 0x1a044228acf132d 0x243632a87450e7e) (w 0x276c2fd81df0611 0x26542b1864b0ca2 0xb1448685a10ad6 0xc2627583db0caa))) (q (q (w 0x1b5c42289730c49 0x196432a87450e7e 0x158c16a8650921b 0x1f1c48685a10ad6) (w 0x1cbc3e985270612 0x19542548baf0206 0x13ac1ed87cf17da 0x27b42778bfd0272)) (q (w 0x1f5c42582230fb2 0x274c3ea86150c16 0x2132184c58f1192 0x16843a2872f8dae) (w 0x1e0c2b5895b8a4e 0x213c1fa89950fa6 0x88c3ec83090826 0x13bc1ed813917fa)))))) (q (q (q (q (q (w 0x1f3c2c7884b09d6 0x274c30586150fae 0x88e32a88c90faa 0x2592184c3871375) (w 0x163e06087c5055a 0x15c615681630ae1 0xc24253846107a1 0x27ca230c4eb0446)) (q (w 0x1034270484b8272 0xabc135894302a2 0xb6c1228267129e 0x156417281a503a6) (w 0x178406086550c7a 0x2ed45f5814c89c3 0x13843d449738012 0x1b0c485877511b2))) (q (q (w 0x1d1439d873d0562 0x26a429285a31126 0x1e401087c30a46 0x19544888beb069a) (w 0x2c2818bed077a 0x13863e887d30ada 0x13843e7871915e5 0x212c28a89730fa6)) (q (w 0x1bbc23784950012 0x1f6457f89bd0fae 0x23bc27884610fa2 0x138625383770446) (w 0x1f2c3e3858f0fa9 0x163c4c484e08b1f 0x2bfc4de87d70fb2 0x223a270c4610446)))) (q (q (q (w 0x2f429183d7193e 0x212e1b283710176 0xddc42584491289 0x10c42108ab50926) (w 0x1bbc237858f09c2 0x88c57f89bd0fae 0x11843e885030fb2 0x88c6628af889c3)) (q (w 0xc1417e8cae9097 0x14ec29e81591a36 0x24441a680210a46 0x293428180c10c36) (w 0x26f442584e11702 0x12a4111846115fe 0x1b1c1728996911f 0xa4c2ef86bd0c9e))) (q (q (w 0x1e6412782b1089e 0x1f2c3e38d6d0faa 0x40c44780091312 0x1bbc5f686590952) (w 0x212c2708abb0fae 0x88c2308aff137a 0xf5c0be8c428d7b 0x124c1b88365120e)) (q (w 0x13845c086bd0862 0x1bbc4de884b0a06 0x88c2308aff0182 0x247c3f1417d89d6) (w 0x118606087e70f36 0x254c2b886830fe1 0x25443e1879108c2 0x47c0a380e7004a))))) (q (q (q (q (w 0x2cc06a81390182 0x33d422987e288c3 0x1f943f687e90f36 0x246a229c0c10fce) (w 0x1f44270c56d09ee 0xf6c3e987cf0a4e 0x85c5e3457187da 0x1f0c10a8213034a)) (q (w 0x1e5c27b85270a9e 0x20ac41187ad1062 0xfb41ed86550ae2 0x694392457187de) (w 0x1f0c2d082150e76 0x209c41a854f0ada 0x207c3c587a91066 0x942298571105a))) (q (q (w 0xf6c060865501ce 0x1f5c06a83ef07da 0xf2423680b3107a 0x12a425383770796) (w 0xf944dd844711de 0x2f2c111817d0c2a 0x219a073c22302fa 0x182c07344539796)) (q (w 0x39e111817d08a6 0x118428a883d0299 0x185427783ef07b6 0xfa45128a7711de) (w 0x2cc1e583e507da 0x2ee425383c908da 0x39c35684130952 0x29dc3eb822302fa)))) (q (q (q (w 0x39c3568413144a 0x5f41f283e907da 0xac44b240e78446 0x1f2c3e387d50f32) (w 0x254c313445397da 0x118632a873f108a 0x26a42928a810f85 0x15b432a89af0b42)) (q (w 0x2fb4230854f8fa6 0x2032230c46f0fae 0x11843e78719123a 0xf2422989890012) (w 0x1bbc21888ef094e 0x1f4c1f283ef07b6 0x88c0be86ad07da 0x140c3eb8dc10fb2))) (q (q (w 0x1112229c0e70fa2 0xb6c13389e704f6 0x156431e81a505ca 0x1cec39e890b11b2) (w 0xddc1e480090a9e 0x195447784a71312 0x1ab41f783db0182 0x1f4c3e8856d0a06)) (q (w 0x1186111817d07da 0xd341e484550011 0x11561c784548ae3 0x21ac16d815504cd) (w 0x26a40ff8523034a 0xf643e180650042 0xfbc06086591656 0x129443c468387da)))))))))) (q (q (q (w 0x18f4172868306ee 0x1cf4359890b11b2 0x242a787450e76 0x195423084190ae2) (w 0x140c35683ef07b6 0xfb43e987d10ada 0x88c073845502fa 0x138453e8a0088c3)) (q (w 0xf6c38c8527101a 0x88c0be83ed0fa6 0x1f443eb8dc10fb2 0x11842c744a581ce) (w 0x1f6425287cf08a6 0x114e07387d71b82 0x24240ff8be50b49 0x19543a7874d0d66))) (q (q (w 0x170c3ea44618cb2 0x1e43e189a908c2 0x15c4004896100ca 0xfbc1ed858f1542) (w 0x2e0c0be83ed0fa6 0x219c20180e7198a 0x2bdc28084f50446 0xfb43eb8dc108a6)) (q (w 0x39c3ec822302fa 0x1f1a230c60908a7 0x26ba252c1390e82 0x277c485873b045a) (w 0x129c1bb87d509ee 0x1e0c1f687d307b6 0x88c0be87d907de 0x138623087cf0fa2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(11,63),(22,114363102224523),(27,941344690761965702),(35,626464157735231702525732356240),(38,37783396492988639789695036),(74,53199119357155448965939336),(83,34456525915544701768908806),(96,1499231),(98,9335137995265630986447),(102,65289853400927223210492040),(104,954862089062776981),(110,41875712501564385193233498910488133839),(115,1089992070801317983),(119,132506722099376),(120,1040428282355720238),(152,66498483964537087903039633),(157,85772108693537),(168,222104838832168),(181,50180425800181033961131493015947657256),(188,8080516174183870578843),(190,1089992070801260639),(201,139104932995244),(204,1080965627274166416),(217,13355924648406880313355),(219,777516413555760094553181634604),(227,1058470170803527819),(228,76473450479738993033724076),(247,130302598029450),(260,977393280131235984),(262,126457662332999),(273,1089992070801244255),(287,131953275027600),(288,1990776),(299,792727003308638254),(305,2039922),(306,9003105586046356021395),(323,75264561540098963818348705),(327,1378133375638200343),(332,11437499272096421175318),(333,6789226075724600008847),(335,842274846889312426),(343,11437526291494759424041),(351,103367622207080622914215958),(356,1414163272303001642),(357,1414163272303001626),(358,1414163272302936090),(359,1414162721943142426),(375,11585118260682304167978),(388,986407629835854027),(393,995414278797525149),(395,120410617364555),(404,1139513522210095258),(405,220457719136328),(420,70730683825120790760251596),(430,4237642504136466491769222900821201007961079848),(436,7416487435123968778406),(444,27506161805062804009533446),(464,1630361895557636173),(497,3099417838839076028432),(506,14228791441),(527,995415378779332754),(533,921139219441970303187357696050),(548,5111781311225973615914001228234959),(550,76473487395749538514952287),(551,299616552599009877521965965362),(553,9298276038912874602591),(554,8929210537655454359691),(560,9298249011267796426847),(575,119311441690777),(579,1990710),(592,9003105606939358675099),(594,56220991026684074109042705),(604,3431499767861029175324),(621,12618090910408166268998),(622,12765628834750780792858),(623,316947410622438421332469669935),(624,76171255913816587211784287),(626,38688983890914605919617038),(628,8486479672687170502817),(636,8195009592078595304595239553302568),(637,37783396502000237560561704),(647,108202698242195238399959087),(649,139104395698349),(650,990912328639144093),(652,8892380109248801398926),(653,128106460790951),(655,124807925784691),(663,13208413748962376736809),(668,1121528814205984976),(690,8670987647470515396778),(691,71335294263840300300902575),(695,279807396055062014500664606760),(699,37783101318056363772248104),(700,33853944816841031007174696),(701,37480722275684918531293224),(710,1121528812594897041),(711,8929188004258651250783),(713,76171182140358783877128334),(724,9335147007963584700620),(755,13651153627726985224245),(756,37783396502006285545832488),(759,162181455118376),(760,1139547611231781052),(766,1135043461982863577),(767,9335169527061702738093),(768,5132063721132225748181771768725648),(769,797232803033186448),(770,136355885326525),(790,119853948723275),(796,62481180045575623294736281731837919280),(803,76171182131347188388020378),(811,139104597278893),(813,233105055793214),(820,213856219643910),(821,8486466158039661658246),(822,216055242899462),(823,213308745809960),(824,34456525915544702910005266),(825,222652312666118),(826,224851335921670),(827,224853617901608),(828,1761400),(829,309517654766519300482801418300),(830,1914089222441615402),(831,1139544862318485692),(832,3547451),(834,3514641),(835,846779546028318867),(839,3350817),(840,216057524879400),(841,132506990280849),(842,220455571390504),(843,237503102304318),(844,61479310120983581885907971940762877992),(845,1139543210634838204),(846,3186983),(849,164380478373928),(852,38687840053155602192662542),(853,71031291781874734907850896),(854,14228791503),(855,166584602312766),(856,7674777888649368436870),(857,3547439),(858,3186995),(859,74961518347386323484606616),(860,623994626214584604382704558251),(861,1058466322915647686),(863,4807354490248677042680364276244494),(864,132505044336838),(865,3547447),(866,3383611),(867,3416379),(868,3039547),(869,13208332681418425950255),(870,136355079839911),(875,3547457),(876,38689094494807957900247062),(877,3099395317538511470598),(878,218258695880776),(879,297140974715045566830726447156),(880,1441220604195176496),(881,224306009833544),(882,181972664418344),(884,3023183),(885,3481935),(886,113813212414112),(887,14564294809),(888,3187027),(889,8486484121854260568154),(890,132505379938449),(891,3449175),(892,626472622208523650349258932396),(893,3514711),(897,3121499),(898,3416411),(899,3514715),(900,1139543212648317130),(901,111227595520068409375907920),(902,1824024375511933004),(903,1058466323049701515),(904,114363101438023),(905,91276187042908412123127846),(906,12322906976431257542726),(907,3383655),(909,3449191),(910,17833685210871661313736710),(911,11437499272096421175334),(915,15532964688485360787494),(916,8929210537655118545042),(917,3481963),(918,5132063722038993922395282962063532),(919,15975389326820925243409),(922,33853944816845430664527916),(924,100949254004974105169363023),(929,139104060407989),(931,1117021357562339383),(932,138555109056627),(933,3449203),(937,121510599155912),(939,623996742093032377856596467912),(942,85768014356507),(943,1040449725315760270),(946,623996742093032377856596476104),(947,63145348290971402350547985950191345693),(949,14631419999),(950,38690238436163497690366014),(953,4722789855323505426464),(954,3383667),(955,15200693646216236204092),(956,230906032537662),(957,96718788214908819870056477),(958,316947410474810426097557692478),(959,1085489020191482032),(960,792337845949288187664567566368),(962,95667176218673),(963,1116992772810154000),(968,131953073455153),(969,25257867520729503653508622119682572343),(984,76171219020328988810018988),(985,927827293534535741),(986,4949502225542595383057993164087451),(990,6490995067489639504845258354974752),(992,138550948626493),(1005,76171219002310741942599775),(1006,139104597270716),(1008,9150548930945954291766),(1024,6774919088359350094984720541106190),(1027,6899915548466227757198),(1029,116562125734023),(1031,8855504630003004965036),(1032,911198831170329092483483123760),(1033,8634058074443668545626),(1034,8633913992795529773222),(1052,14832836817),(1053,113813011112078),(1055,8154375214670621786268),(1056,4612109390880442679325),(1057,14056995479007600705568),(1058,3449209),(1059,3088705),(1060,316949224343213726457192120352),(1062,11806425166162566578193),(1063,16174973137),(1064,111834567592453638510764082),(1065,13872496542763753201752),(1066,227057741840446),(1067,1761394),(1068,38690090862203211029659704),(1069,1906744597028558015456429025345550),(1070,36574286196931022469922886),(1071,130305752514731),(1072,3481959),(1073,316947410622438425180156444710),(1074,36574286196931022201487422),(1075,1058466873409683663),(1076,1058449279075893423),(1077,1117024664621293736),(1078,73148129640485127041220768),(1079,977397681265098894),(1080,36574175493948579256852512),(1081,316946806048807612779791245329),(1082,1058448728514674830),(1083,91277699689437103546294314),(1085,1441214006924009504),(1086,235304079048766),(1087,1080949679992578107),(1088,114363101986887),(1089,129204092354606),(1090,11142315338119512449038),(1091,1094477525801844870),(1092,113812742217870),(1093,1396182408629731366),(1094,1053937981860438171),(1096,1135043461982617785),(1098,309521583996834513706558095408),(1099,72846340956976084891861126),(1100,2629947),(1101,1139543212648366288),(1102,139104597401805),(1103,132505110650929),(1104,132505648357536),(1105,1139513522008596634),(1106,11806492700915725107232),(1107,132505648308384),(1108,3514703),(1109,38689094494803559316799526),(1110,3449143),(1111,4612172457768638677040),(1112,309521584070549409864685453341),(1113,14630510679),(1114,1099002567986659442),(1115,102814874558598),(1116,121510733422799),(1117,139102718124192),(1118,1040449725382910154),(1119,139102113759385),(1120,16980353224),(1121,3481903),(1122,255044362147287244147764895758),(1123,14497194144),(1124,14362984543),(1125,3383607),(1126,36574286084318489246892064),(1127,376367927602288816317777756177),(1128,1085495067438088337),(1129,963870386218524806),(1130,38689426680315922522431502),(1131,139103053766856),(1132,3416445),(1133,842269349062525062),(1134,8670811988390934077609),(1135,1062978718233223343),(1136,139102919475354),(1137,1909594969065898043),(1138,139104395960529),(1139,121510061637744),(1140,2031745),(1141,14631485535),(1142,50179614501320403205255507223513284614),(1144,4722789854223926706202),(1145,8929260079443331440723),(1146,4021768554972837380112),(1147,13208413754460270542886),(1148,128650578813027),(1149,133056611278947),(1150,7281701998144403223534373467258928),(1151,842269899086766219),(1152,932347939015483531),(1153,9150670557827942449320),(1154,626472622208523650349258932401),(1155,132505715417264),(1156,3481969),(1157,3383659),(1158,913676221667813653338948829216),(1159,102816753819802),(1160,1040445877024571527),(1161,4722789852024097996817),(1162,972895730300797011),(1163,8892393620597305336007),(1164,8929070911221921120426),(1168,9298244509318241452204),(1169,623996742093032377855052742828),(1170,111829881547431942942285874),(1171,96718788444594050401951776),(1172,623996742093032377854448730280),(1173,833263249520951440),(1174,37783211921947516931080224),(1175,113809252556943),(1176,1117010369090683032),(1177,93694038682141518159069203),(1178,38690090808160015501213752),(1179,14056995511447220715576),(1180,98967926169768),(1181,101716906614956),(1182,8633918497494601515146),(1183,1094477526070542490),(1184,1918659564040838266886),(1185,32340684347767820887670790),(1186,599235523049366221189108400202),(1187,3416435),(1188,6973693518111768363158),(1189,37783101309053563100954672),(1190,936862533691826311),(1191,13651153631026661179442),(1194,93469629595694),(1195,131957099831405),(1196,132505379938511),(1197,21270102383927789494664912829801562129),(1198,91277699838055891182370830),(1199,129207784136843),(1201,129207784038539),(1203,11806461172968749006865),(1204,113643749955255696299327544),(1205,1139543212648317098),(1206,96768432914478),(1207,932356185352691847),(1208,1058448728581857422),(1210,1139544862318485724),(1211,16643465271),(1212,2040035),(1213,1859767),(1214,1139531116342493384),(1215,986406529451647123),(1216,1117027414004408500),(1217,7933045819780329840787),(1218,15200693611577592905760),(1219,139100838338653),(1220,990912328639144083),(1221,130303873360014),(1222,842269349196808334),(1223,52592737774265595458945056),(1224,96218677321870),(1225,788221204657979531),(1226,9335169527061367455956),(1227,11585073225236054728730),(1228,3416427),(1229,1103514963975757970),(1230,1085481323139809415),(1231,38689574254271261716135983),(1232,1085497268072218825),(1233,38689574240771459292577806),(1234,120411020452000),(1235,132505916866767),(1236,131951059410991),(1237,113643491664804369251631160),(1238,14020088508102268911676),(1239,13577366650333239574576),(1240,121510733488328),(1241,121510599164104),(1242,968388282987135177),(1243,1080963428250878096),(1244,9150670557827942711496),(1245,14564384972),(1246,16711885004),(1247,995414828620832910),(1248,14832853192),(1249,113643749955257344492765209),(1250,14765596832),(1251,139104060383445),(1252,8634062630277010899082),(1253,851278746333962378),(1254,37783396492988639521259576),(1255,38689094629935189986885658),(1256,38689574245281106435366974),(1257,1859799),(1258,544987235649716256),(1259,8634067138824709456076),(1260,11806479191216153165853),(1261,1080982672120594589),(1262,1135037413930541228),(1263,13356005721448725102666),(1264,1121528813870252208),(1265,7626978365443625745080110457028633),(1266,9298244509318241820880),(1267,134702725243050),(1268,76171255918323485374070989),(1269,114363102093451),(1270,1139539913509396685),(1271,102815746965565),(1272,1085497818096238760),(1274,228707009282110),(1275,71032730817082911062605962),(1276,76171182131347190535807180),(1277,9150688561780017922200),(1278,4722789853673566847002),(1279,15975443351874511831069),(1281,114363102478471),(1282,37783101309054662612598832),(1283,132505044336775),(1284,8486466158589753508040),(1285,136903963369680),(1286,15906570445),(1287,13208413754460270772294),(1288,37783212016548400826384464),(1289,936862535235461255),(1290,8671005660219488985293),(1291,8671005660219757420744),(1292,1062978719843835950),(1293,96718788214909369625845785),(1294,8707921672962785788108),(1295,139104597410005),(1296,139104530301141),(1297,14295892128),(1299,139104597409992),(1300,11843386218203490943024),(1301,851278747542053002),(1302,98416425255046),(1303,8486488679886492393677),(1304,76473708761179823231574216),(1305,70730204196260227071967433),(1306,8634058125577939419334),(1307,9298244509318241714380),(1308,9335151511563212128465),(1309,9335151511563212128460),(1310,8670811989490915508392),(1311,224858516987944),(1312,132505916383377),(1313,13758603409),(1314,1053937981860438159),(1315,9298240006267967250602),(1316,12322888959833724805134),(1317,11843386222601269084216),(1319,264944558653512676857186967592),(1320,91278068808970011219976234),(1321,15975456862673662574624),(1322,1657386792259280913),(1323,9150404786067171934240),(1324,132505111232621),(1325,69521130771167260804972683),(1326,4746653365566915466453483746058440),(1327,579425459663930110651060027592),(1328,129207783759947),(1329,9335142492817742848157),(1330,1139544860908806301),(1331,9298240006267967611082),(1332,96718788480622846145724433),(1333,76473450479738995181469900),(1334,129204227498030),(1335,114363101405199),(1336,936862535503724682),(1337,4381495706021261461097490666356870),(1338,103916265373864),(1339,76473745650166570851860680),(1340,9335174027361318961352),(1343,316946806048744553038756577312),(1345,1139543212648267957),(1346,1062978719844114637),(1347,139103053611165),(1348,37480832969660159670714408),(1349,132503232192657),(1350,9335169527061367455961),(1351,114852565094406983399596124),(1352,1085497266998477000),(1353,132506990485703),(1354,132506990485680),(1355,1094504467595583690),(1356,12322848430735546228806),(1357,130305953980587),(1358,1085496717980950733),(1359,198465338834984),(1360,1058466873409495179),(1361,1139544311085883549),(1362,1103515515208163498),(1363,14351810109017361276934),(1364,1089975025887764626),(1365,8929066404872709161106),(1366,1139543212648243401),(1367,846779546028187787),(1368,1058449279075721355),(1369,118207768879242),(1370,8929215044004330766538),(1371,1090000317138518221),(1372,132505916833952),(1373,990912328505090187),(1374,11806479223655571611689),(1375,563001634427633696),(1376,8892393620597372199057),(1377,7708107968796173888456230609338428),(1378,1135039612953878729),(1379,1139543212648112288),(1380,599233709255209296722970951818),(1381,599233709292125307270466224332),(1382,139104597270589),(1384,626470808782878213465190285513),(1385,1139514622124392616),(1386,5131994362031248947700329137766432),(1387,32038452888361113923944458),(1388,1139544862318362829),(1389,1085496717980852429),(1390,71031291808897980798419078),(1391,1085496718383546573),(1392,96718788498637245863362592),(1393,8966108532147924058246),(1394,1441220604195110944),(1395,1139539913106481325),(1396,1117024664621359272),(1397,17531343052985563827470346),(1398,38689906390261073732845630),(1399,842273747646120104),(1400,130306826453197),(1402,139104060399804),(1403,623994928667413969166757707983),(1405,8486479672687237652682),(1406,1058466323519676623),(1407,1089991520709894349),(1408,1103511116020621519),(1409,8929215044004330725581),(1410,9335169527061300281544),(1411,1058470171206344843),(1412,14020088512500852293692),(1413,224857711607857),(1414,930969599633468175430514532391),(1415,990912328974688403),(1416,1612398074985767010),(1417,1094495119531794579),(1418,9298244509318241714379),(1419,1058460275534569670),(1420,76171514199766512648708300),(1421,1085485721589465289),(1422,1139543212648243404),(1423,5111781311226121239401238533570702),(1424,1094477525197996179),(1425,8117553796212002873523),(1426,9335147000265996673211),(1427,1666430276136091730),(1428,13208332681419164295238),(1430,9335169527061703000269),(1431,130306356682952),(1432,139100906021032),(1433,936862535436583047),(1434,12618090910408166268950),(1435,8929066404873044705419),(1436,309521584070535899066608844832),(1437,8965964399367460831366),(1438,329429557023886424276479991291152797139087),(1439,1121529362820833482),(1440,614088989689740372977409851544),(1441,9335137988668561154249),(1442,139104932724896),(1443,4722789854223926640666),(1444,15975159621799385546774),(1445,316949224232528776009641082936),(1446,136903761993935),(1447,1139543211574493391),(1448,32038674276311596202786826),(1449,6936818045462168944774),(1450,136351656902713),(1451,1058448728716075162),(1452,114852675792881974466011165),(1453,911161652310523858267926855728),(1454,316950432973831391612175253536),(1455,103916399558813),(1456,11806479223652149010464),(1457,213308745850927),(1458,14832697501),(1459,118761216082077),(1460,222104838873135),(1461,102816485294234),(1462,1139540462862295197),(1463,792729752825897095),(1464,1058449279075868826),(1465,792729753027199111),(1466,72846451542859436610936974),(1467,932356186829086859),(1468,981904030141407378),(1469,8486322025257252274310),(1470,139102986346675),(1471,896312544523829383),(1472,626472622208523642104868159695),(1473,120960977551507),(1474,102265051390013),(1475,120411087610010),(1476,614092012594657280801826586802),(1477,70730204160228680669446282),(1478,71032730812578761746538634),(1479,120960171901073),(1480,1094478076094660755),(1481,113809990819985),(1482,76472675500278829288685715),(1483,8744598960837414461610),(1484,8597119600884155211944),(1485,139102986313901),(1486,1049465169229701263),(1487,1040428282691272873),(1488,103366643761299),(1489,1085497266528559277),(1490,544755278406032920444406988938),(1491,8929291605748087439565),(1492,6126025544605040431963892701560870),(1493,810745251451207825),(1494,8633913987295756763182),(1496,1139531116342476954),(1497,10470006845),(1499,96768164479022),(1500,9335142493367700218065),(1501,113811198722191),(1502,113809252540462),(1503,1085481323207401670),(1504,98967926202513),(1505,1058470171944280203),(1506,1103514961828012178),(1508,10847144907794660253719),(1510,1135011021960085660),(1511,579425458483194356600140841094),(1512,115154907229775632706363448),(1513,842259452384067718),(1514,563001634427650090),(1515,38687655585709916623675414),(1516,1135039063399309484),(1517,1612398074918617126),(1518,986402131404865678),(1519,1058470171944542378),(1520,1666447868322136114),(1522,129206173147179),(1523,1878064824006098994),(1524,63145794043468081231188187460934246448),(1526,778294),(1527,129205167022126),(1528,9298244509316563935374),(1529,9298140864396686942298),(1530,1139537714150498503),(1531,136903963304096),(1532,1049465171377447046),(1533,6973707030560253272199),(1534,8120950841),(1536,13651113095330943262770),(1537,1121528814205796553),(1538,129207784546474),(1539,79170139185167),(1540,113259361722383),(1541,111225898279992691517685777),(1542,1085496717980573866),(1543,76170370389031857075880091),(1544,4722789853673432547357),(1545,164378196393990),(1546,17531121683048928624328710),(1547,846779546095444138),(1548,846779546095444141),(1549,133055739748507),(1550,842272098110234792),(1551,9335169527061300076717),(1552,9335169527061367193780),(1554,986399381686542483),(1555,7505115550093248009750285254524978),(1556,8670951612624236003466),(1557,102816753819818),(1558,101716571013289),(1559,76473487157030168680571050),(1560,6862977020473640075402),(1561,9335169526511208620205),(1562,1139539913509036205),(1563,132506722140336),(1564,9335137998015349260457),(1565,9298140916629864972444),(1566,9335151511563211866284),(1567,1058470170803527855),(1568,614092012926716688527107997874),(1570,1914089222441812010),(1571,1135028616763613340),(1572,1135026966354985116),(1573,117655865073689),(1574,1080994218401956011),(1575,76473413581726355199271084),(1576,623994626140594960057253593254),(1577,6899893028269067485329),(1578,96217066512527),(1579,720660611163987997),(1580,788223404620783751),(1581,824255500577259655),(1582,1058466322915647623),(1583,130304208887976),(1584,1085466478122492072),(1585,132503232192687),(1586,130304678682797),(1587,1085496717980590253),(1588,70729023460506727251017897),(1589,13577348635934797389872),(1590,13577348635934797389871),(1591,65289410570967669760229521),(1592,9187564045973885362352),(1593,139104060244156),(1594,1085496717511090311),(1595,132505916866772),(1596,9335174032310597812440),(1597,75264118759692202287956175),(1598,1139547611097571545),(1599,9664077871),(1600,1058466322915647630),(1601,113813010899089),(1602,1499222),(1603,113643749955257346237980728),(1604,623996742093032377855321178280),(1605,1139539912234213546),(1606,1080981022584717456),(1607,96768768655499),(1609,132504641339545),(1610,132505177284623),(1611,1892466),(1612,128104850071694),(1613,8634058125027780444298),(1614,9298280541963685331113),(1616,918845935957803149),(1617,120407261946010),(1618,118211460300960),(1619,65288783476248604570755208),(1620,1085496717511073962),(1621,1139545409590984885),(1622,1121528814205788361),(1623,102265051635847),(1625,13208386729564038815782),(1627,74962293209700666021634215),(1628,69521130766643865874161798),(1629,792729752087707787),(1630,977395481973424288),(1631,1080981022718935184),(1632,1499250),(1634,129206979223647),(1635,932341339932188806),(1636,12618554794363924963398),(1637,118761148645521),(1638,10537345169),(1639,9298240006267967209642),(1640,9150639029324163661929),(1641,8671005660219421343883),(1642,13355924648408021327914),(1643,1035945026109628550),(1644,977399330599723210),(1645,1058449279075877039),(1646,981870491076845706),(1647,1058442681200779430),(1648,103366643605651),(1649,927826745054322822),(1650,8486466158036507517062),(1651,136905372541104),(1652,9150670557827942711495),(1653,4464621024276342235168),(1654,62478827583202574600462077227852234808),(1655,126451555590243),(1656,18438258805648117498970122),(1657,2039894),(1659,16912932981),(1660,990912327162749075),(1661,1035948325181448397),(1662,8043694750228364476572),(1663,102816485367922),(1664,1089995916138832007),(1665,936862533154881671),(1666,1085481321395208337),(1667,788223404419457159),(1668,119311039062169),(1669,129758144053323),(1670,9335137990317962666160),(1672,120960776306895),(1673,788210208870621322),(1674,792729751819272330),(1675,11437733460926311882802),(1677,626472622208528145703354466485),(1678,136905372696736),(1679,14765203601),(1681,13872496542763753201720),(1682,891425031574052344718489354278),(1683,132505111232672),(1684,1121528812058255520),(1685,136903157973152),(1686,1121517817142968477),(1687,136903157612701),(1688,15200693611577861406768),(1689,1139544311153205436),(1690,1139543212648169648),(1691,1085489020795486384),(1692,14765654105),(1693,139102718066848),(1694,8670987648569691422859),(1695,129206173704365),(1696,1139543212715114672),(1697,100615582834826),(1698,13429788193594314154028),(1699,1085494517279621265),(1700,936862535235256395),(1701,316947410622438425180424880170),(1702,7261399777570449922909246547361830),(1703,4612194976866287083552),(1704,227057741840443),(1705,1085495617529675945),(1707,136903963279520),(1708,65288746582760457151651976),(1709,9298001285247925452954),(1710,932341891634348167),(1711,3288653839),(1712,932341341543014539),(1713,108202661326189092844003375),(1714,8670811983992216232071),(1715,932341341542989959),(1716,1121528812259319953),(1717,842269349196734606),(1718,83568722632727),(1719,824254950418817166),(1720,4169387533112218869792),(1721,316949224232528776009104212016),(1722,9335137985368885264541),(1723,824256598410469415),(1724,6490985146439458115533167367938080),(1725,981870491076804751),(1726,933990),(1727,8892393607400950956176),(1728,119857237680263),(1729,55617266144289887205113992),(1730,1053939631262097546),(1731,38689869402176441069002778),(1732,13577884572536791695408),(1733,126447528566823),(1734,111829881506892948957519927),(1735,936862535504150543),(1736,37783212016547851070570576),(1737,128105185681579),(1738,108203104088588605979025455),(1739,111834936590322284357967927),(1740,8855491099955487432747),(1742,1103514962096447634),(1743,76171219020334484220641449),(1744,1035937327380496551),(1745,11585046203638290464813),(1746,136349643120727),(1747,9150548945242827260056),(1748,614090802930859809133275840656),(1749,14020660469653528346684),(1750,10268844125),(1751,120407261913233),(1752,132505916407961),(1754,9335106465119765889184),(1755,100949475365900790123339790),(1756,9150548940842096328785),(1757,8486484144393913065499),(1758,139102919458976),(1759,842273747645841542),(1760,138554706436213),(1762,7674777890848593273003),(1764,119857236893723),(1765,11142342361366476963878),(1766,1058466873409659027),(1767,6936818045460759527558),(1768,70729761082525511001456702),(1771,76473708761179823500034248),(1772,614091105900292572028834799814),(1773,1085468127255675049),(1774,76473450479738993235148974),(1775,6899906536868590977178),(1776,6899893027718841974926),(1779,8043721780623295242378),(1780,12766200854575686836250),(1781,1094495120135954639),(1784,1089990421198299282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2554812,get4 s2554812 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2554812 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c4d4896f0f85 0x252c1d083848a9f 0xb6c33a82e50dce 0x694022824504a2) (w 0x1dd44ef85570b92 0x15b44d7873b1216 0x1154004800b045a 0x10643ea84f7094a)) (q (w 0x11843e784e10806 0xf6c1de84950fa2 0x1ab41f687d317da 0x5f43ec83ef0f06) (w 0x114c073822317ee 0x2bdc304850088ab 0x39c1f6845308aa 0x233a229c22302fa))) (q (q (w 0x115609c81471ada 0x11142ef82ad089d 0x93c22a811f015a 0x2fb43e587c70faa) (w 0xfbc3c186ad0fa6 0xfb45c088bb0fae 0x88c073845302fa 0x17ec56944458952)) (q (w 0x5d42b5864b0ca2 0x149448485230b4a 0x8b44268a7f0daa 0x11144c48009055a) (w 0x196432a84a70792 0x1ab43e98bed07b6 0x4e43eb83ef0f06 0x11342818b811176)))) (q (q (q (w 0x5f41f6845301ce 0x28ec21a861b0446 0xfb435683e50182 0x88c073845302fa) (w 0x265c36485c882eb 0x257c3ea84f5049e 0x40c5f687c7023e 0xab4514884c823f)) (q (w 0x47c55080090a9e 0x193c2b582e5024a 0x2e0c25584030c96 0x5d466288671602) (w 0x1f5c5c088bb0272 0x1f4c5f683db0caa 0x39c3c186ad07da 0x114c111817d07de))) (q (q (w 0x47c4bc87b482eb 0x12ac20182e5024a 0x3314433864f1706 0x5d45fb8a770bee) (w 0xf9407386ad08a6 0x88c0be83ed07d2 0x1140b18cf081cf 0x924288863d0aaa)) (q (w 0x15ac2978557049e 0x26e427b8c01066a 0x236430a87cf1bb2 0x1d6c38b890b0eea) (w 0x1e6415886270eb2 0x269c23784850902 0x2fb43b588eb0caa 0x1f443ea87d70bc2))))) (q (q (q (q (w 0x1c4442e411f81ce 0x1f4c2f0876b128a 0x34e43ea87cf09ee 0x1f5c475811f0c2a) (w 0x300208fc0e70fa2 0x1dd4422850d161a 0x168439d873f0e2e 0x15b43e7852709ee)) (q (w 0xf6c1f687d30c2a 0x23ac32a87d1023e 0x1f5c2f08bed0ed6 0x26ea08fc0e70faa) (w 0x16044dd41758712 0x12040ba88bd1372 0x5d466c417d934e 0x47c275876b11d6))) (q (q (w 0x23aa111c0e70fb2 0x1f1a1f4c0e70c2a 0x84c0ad84458e3e 0x15841e585630386) (w 0x15ac10b89a90f86 0x1b0c48485a10b4e 0x2ff431287630ec2 0x149c2808bed0caa)) (q (w 0xf6c1f783e90f9e 0x1f543ec85e1023e 0x88c1f687d30fae 0x1e0a08fc0e70ed6) (w 0x182c08f4223845a 0xc9a08fc0e711d6 0x694107844d842e 0x1f0c1e883770ab6)))) (q (q (q (w 0x283c0ad8163066a 0x1b5c38b890b0a1a 0x26ac29387630eb2 0x1f3c27b80c50fa6) (w 0x11bc09c8bfd0c2a 0x196432a84eb09e2 0x2fb43b587d511d6 0x39c3eb87d1023e)) (q (w 0x31607388eb1416 0x24045b68ab30299 0x85c3e1846d0f8e 0x58c19a824f0ad6) (w 0x283c60085a10b4e 0x1c5c3ba89090a1a 0x10d431287590ec2 0x2fb432a8a3b0bbe))) (q (q (w 0x2ff435683ef07b6 0x47c1f289bb1176 0x149c3ea87d109ee 0x1f5c47586150f9e) (w 0x1dac06283ed0fa6 0x39c475860b01ce 0x11f42408b04818b 0x1682227ca0b09d6)) (q (w 0x1584229c56b121a 0x2ff409c83db0caa 0x149c2808bb91176 0x1f4c3eb83e90f9e) (w 0x47c062844f07da 0x1156073876b11d6 0x4e432a84530c95 0x2ff41f487cf0a4e)))))) (q (q (q (q (q (w 0xfb43e988bb0fae 0x31422783db1772 0x39c475876b023e 0x11864b887c288a7) (w 0x169c3e38163042e 0x1b0c4848299052a 0x11b43b1876101aa 0x114c2ef84350c4a)) (q (w 0x149c22a83cb0792 0x1f5c5fe83e90f9e 0x2fb43ea86590caa 0xfb43e986ad07b6) (w 0x23ac062844f1772 0x182c073876b023e 0x1844062c0e711d6 0x2ff409c887081cf))) (q (q (w 0x2e0c538411f8fa6 0x1f2a1f4c8c91576 0x56c14a844f9ada 0x242c2ac81a5041e) (w 0x1d8c3ac87c30d86 0x22544d58217023e 0xddc3e986ef0ada 0x1f3c2248cfb17fa)) (q (w 0x196430784f107d2 0x1f445f688c9018a 0x11bc07387d90fae 0x183c3c987ce823f) (w 0xfb41f287d30dde 0x314237811f07b6 0x1f5c3e88bed1192 0x1f3a08fc0e70fb2)))) (q (q (q (w 0x2ff43c1860f12b6 0x13bc1ed83ef0272 0x1f5c062865509d6 0x47c4d387d30ada) (w 0x39c3e887d91192 0x2fb446287c2823f 0x532224c7830272 0x194224807915c6)) (q (w 0xd94483886f011a 0x1f5c2788bfd1bae 0x33ec37787cf1576 0x31407388c90c1e) (w 0x272a224c11f09d6 0x2e1c3278b89024a 0x114e30784170be6 0x1b5c09c884d0f05))) (q (q (w 0x1f4c5fe89ab0ec6 0x115403a898e88ab 0x11241b287d310de 0x1f3c67d84530666) (w 0x4e45fe860f1576 0x30427584f108de 0x1f5c464811f018a 0x16a4356444981ce)) (q (w 0x232422483ed07ca 0x181c062811f01ce 0x37ac1f4411f818a 0x39c4648cc510ce) (w 0x1f0a073c0c5023e 0x1844475411f96f6 0x19e2062c0c501ce 0x11342da40e797fa))))) (q (q (q (q (w 0x1b5c46c863b0ad6 0x149431287630eb6 0x12bc32c865513ca 0x2a3a1f4c7d9018a) (w 0x1f3c1f487d317a2 0x12bc32a85e10c2a 0x4e43e884bf0fb2 0x31425e89bb09e6)) (q (w 0xfa607387d50cf2 0x85c2b588430c75 0x196432a85b70b62 0x4e406284af0893) (w 0x1d8c06a8b4888a7 0x14941b3862508da 0x196432a816308a6 0x21a2229c4f317da))) (q (q (w 0x18fc12287c705ca 0x1b0c46c82930532 0x11b43b1875b01aa 0x112429283670c4a) (w 0x196432a84530f86 0x4e45f680c5095e 0x1122229c5e109e6 0x1dbc42286250a4a)) (q (w 0x127c2b0856b0c76 0xccc257865508a6 0x26ec27981390976 0x12fc3ec85e1097a) (w 0x19645284449818a 0x70c5c2445397da 0x158c0d284530f86 0x236431f863b0ad6)))) (q (q (q (w 0x18943b1875b0d66 0x1f3c22487d30a4e 0x19542f089d30c2a 0x1f643ea84c1095e) (w 0x31407383e9097e 0x1d8a073c6110cf2 0x4ec15886250e5e 0xe4c2368ab30f32)) (q (w 0x15b43e88a67093e 0x1f3c2f085271422 0x274c30586150fae 0xfd43e983630f06) (w 0x2fb43ec884f0666 0x12fc25786550faa 0xf6c26084bb097a 0x184406280e709c6))) (q (q (w 0x31426087ae81cf 0x148c1228d168277 0x18942c7852505c6 0x21142ac81a517fa) (w 0x1da43b786c31216 0x1f4c2b6863b0ee2 0x1f4456283770946 0xd0435d83d10a06)) (q (w 0x19543eb861b1b82 0x2fb425780c10cb2 0x232445c84bf0fb2 0x31425d84bd0666) (w 0x81c03d40c181ce 0x2c1c2b4808d0727 0x339c1c68c811016 0xccc45c84bf1632))))))) (q (q (q (q (q (q (w 0x26f44d289790976 0x232406284bd0182 0x2f6c1e843e981ce 0x277c2e28377051a) (w 0x1da438b890b0eea 0x15b427b86550c76 0xddc17c867a8893 0x177c319836707a2)) (q (w 0x15b427b82a30892 0x115610787c288a7 0x11f632c89ff0ee1 0x1f4422989a50272) (w 0xfa43e9897915ee 0x4ec3ea86090f9e 0x2fb425f87d91172 0x12ec19984af1192))) (q (q (w 0x39c06284bd137a 0xbe44d644538182 0x2bdc3e88453094b 0x3041f487d312f2) (w 0x232425f87d90276 0x30606284af01ce 0x19541f4c2f90c81 0x12fc09d87d9095e)) (q (w 0x11f43ec4453818a 0x2ff409d80c5097e 0xbe43ec447d8fae 0x138609d80c5097e) (w 0x8c4004825f02b1 0x177446287c300f2 0x1e0c270863f0bbe 0x114c2b585b5011a)))) (q (q (q (w 0x1b0424f838f08fa 0x4e41b3854300ca 0x19543ed89e517e2 0x12fc3ec8bed095e) (w 0x12f419988c91172 0x1f5c5fe80c50976 0x183c27f80e70f9e 0xbe450d425f8182)) (q (w 0x26ac3cc87630dae 0x196432a846f0dde 0x4e423e84a488a7 0x97c3e98453134a) (w 0x1f6425e84af0fa2 0x4ec46480c5097e 0x183c3e787d717fa 0x15a212fc0e70182))) (q (q (w 0x1f1a1c9cb070726 0x27ac0048b13115e 0x2341c985d5095a 0x2a4c44b856b042e) (w 0x2ff425f87d9095e 0xd9c4058c810fae 0x12ec25e83330d76 0x97c1c68afb134a)) (q (w 0x31445c80c10c1e 0x1c821c9c0e71192 0x149c27a850b13fe 0x4e41c987d313f2) (w 0x1aec57d8335134a 0x183c3e7825f071a 0x12f432c87d717fa 0x31445c84bf0fb2))))) (q (q (q (q (w 0x30409d80e71192 0xd22060c0c10c0e 0xfb406e88bd075e 0x3043b588eb018a) (w 0x39e19f88c081bb 0x3141f680dd1bb2 0x30447586150ed6 0x2a3c224893681bb)) (q (w 0x31425786550bc2 0x149c0608bed0ed6 0x23042678a328277 0x23ac062813b0fb2) (w 0x4ee06087d10ed6 0x36d43ec85e11b21 0x4ec1ed83e509ce 0x1f4406e87d30a4e))) (q (q (w 0x1f5c3b580c5095e 0x23ac30a87cf0faa 0x33f42b440dd8182 0x149422685b68277) (w 0x1dbc36b88450c4a 0x15ac2f0863b0ee2 0x19544608a910fb2 0xfb406284af0cb2)) (q (w 0x26ec4508bfd0272 0x1dac47589d315b6 0x70c6bf425f8182 0x1f1c16f855f037e) (w 0x4ac0a4892d05da 0x1f646078c470bc2 0xfb406284af0cb2 0x26ec4508bfd0272)))) (q (q (q (w 0x1dac4758b1b065e 0x23459e43498182 0xd2469a896b040e 0x97c197833f07ae) (w 0xfb456d89bb1142 0x23ac4e987d50ed6 0x1d743db425f8182 0xd2612782cf05e2)) (q (w 0x58c4ae8a6f11ed 0xd243e381c30f86 0x18ec2b58563034a 0x1a0438b88d91612) (w 0x1d8c3ac875b0d66 0x1d4c5b38bfd0c4a 0x23043ec8a670bc2 0x1dac06284af0caa))) (q (q (w 0x3043e9852717da 0x191c0e187908693 0xbb436b87c7064e 0x5243128763125a) (w 0x1f646238c0f0bc2 0x31425786590caa 0x2ff409c832f065a 0x304475848109e6)) (q (w 0xf9636b887a8727 0xa642e380d51229 0x3045f688eb049e 0x158c3248cfc8893) (w 0x11243e3844d8386 0x1b0c3ba83e50f86 0x195431287630eb2 0x134c29380c10faa)))))) (q (q (q (q (q (w 0x1b3c43d4449818a 0x58c38f84539196 0x11f609c87d317da 0x2c2c2d183a90b4d) (w 0x11ec37f87010656 0x1d8c4d5814d01d6 0xd5c45986550e8a 0x17942f180c509a6)) (q (w 0x4e429383930892 0x1f0c03a87d307a2 0x12042798bfd08fa 0x97c1a4833f07ae) (w 0x274c30a87cf01ba 0x1dac47587d70faa 0x1b5c3c0432b8182 0x11f43e180750656))) (q (q (w 0x13cc5fe81390f8e 0x1dac19f83d70902 0x149c1a4839309a6 0x97c30a87cf0fa6) (w 0x1f5447589d301ba 0xcae06280c10fae 0x14342de84530521 0x19640b183e50e42)) (q (w 0xf9609c87d317da 0xcac1f2844d0f85 0x2ff41c984d30892 0xcfc27983d10272) (w 0x1dac06283490902 0x1f4c29389d30faa 0x18543e780dd04be 0xcae06087d711d6)))) (q (q (q (w 0xa543e3816317dd 0x18943b186c30532 0x35455987990562 0xf242b5846d0ac6) (w 0x299c2f08a110722 0x1ab445d84330fb2 0xcac1ed84e709c6 0x37412f87d30a4e)) (q (w 0x1f544e986150f9e 0x31425786590caa 0x1f5c5f6876b11d6 0x30447586110182) (w 0x30606088eb0c16 0x31617c85e11259 0x18a06ec34508d9 0x18e04b809d03ce))) (q (q (w 0x1aaa0f3c49f09d5 0x158c2d8819d03ba 0x2d94277425f8b6a 0xd160e08b7a8657) (w 0xe621a4c22d0f11 0xa8c3194393875a 0x198c32e88308793 0x197432f882e87cb)) (q (w 0x11266e887cc8867 0x2b820a0c1410f31 0x1abc101444d861a 0x27c2229c0c102c6) (w 0x11ee2db85b50a82 0x26e223ec3b50efd 0x11f21dac3b50772 0x137224fc3af1a7e))))) (q (q (q (q (w 0x20da270c9ad0e06 0x52c27943e587ca 0x8dc109451187f6 0x15c611b8d468a9f) (w 0x163e06180df01f1 0x19ba2e3c57f1529 0x884190463b8566 0x196650787ce8cab)) (q (w 0xc9a33cc75d0595 0x4f43d7467b96aa 0x2ecc3ec46838f32 0x1abe3d988048d57) (w 0x1f5a35ec311124d 0xf92364c7d90cba 0x19843ec43e58866 0x1bfe12e8c1c8867))) (q (q (w 0x2cea380c1531b3d 0x1bfc16e4703955e 0x5ec5b746ff85be 0x1c5e24284f28e23) (w 0x1c0e5578bd30e05 0xc8c10b82e5182d 0xee41d788de8e33 0x1c9660481fe8e43)) (q (w 0x1cbe3d7813f0f05 0x273a38cc719064d 0x18b43e8473d8182 0x1cfe2bf8c728c5b) (w 0x126a22cc0c108b1 0x30424c449b8182 0x125e06084968933 0x117a22ec0c108b9)))) (q (q (q (w 0x30422d445f8182 0x1276060849c88b7 0xf121e1c0c10785 0x3041e043c58182) (w 0xf1e06083c68783 0x27323a0c0c11081 0x30436c474d8182 0x1d6e06088548db3)) (q (w 0x1a5a3b0c0c110b1 0x3043bc46978182 0x1dae06089f48ec7 0x196a3bac0c110f9) (w 0x3044fe465b8182 0x1d9e06087668ef3 0x35423bfc0c11531 0x30440047818182))) (q (q (w 0x1e2e0608abe8f13 0x218a3c9c0c117a9 0x30457647978182 0x1ea60608c108f37) (w 0x216a3d9c0c110c9 0x3043b647db8182 0x136060804c8edb 0x27523f4c0c111e1)) (q (w 0x30447148018182 0x202e060899e900b 0x353a406c0c11409 0x3043b9481f8182) (w 0x209e0608d4a8ee7 0x295a416c0c11155 0x30446a48318182 0x20d60608b469067)))))))) (q (q (q (q (q (q (q (w 0x35c241ec0c119d5 0x3046c348418182 0x212e0608b4a9087 0x24d2426c0c110e5) (w 0x30448948558182 0x216e0608d7290b3 0x2972060c0c115a9 0xfb42da8a090762)) (q (w 0x31dc63e85b890bb 0x1bec22e4863909e 0x113e22787c490cb 0x219e24183ed18f5) (w 0x2922434c1ed0b69 0x2704275486f9abe 0x21ce010818090e3 0x604647807d0425))) (q (q (w 0x83c5ce821090f3 0x223e10683c690fb 0xf5a09dc1c30275 0x2a1c09b489380de) (w 0x2c60588134826f 0x2a621480a90db5 0x2e8a0fec18703f9 0x7f40b544298b16)) (q (w 0xa94173832082d7 0x69c0d6867302a2 0x8040ff815d02c2 0x7f618786d70d66) (w 0x1d6c36b87691585 0x198418682ed0d2e 0x22ae46c876a912b 0x32ea457c0171019)))) (q (q (q (w 0x1d6c69848b3800e 0x21061888840917b 0x379a462c1af0ef1 0xd9435d48c9875a) (w 0x5dc43a436b86d6 0x23566b38cc6919f 0xb0a471cb8b07b1 0x17844e142c3921e)) (q (w 0x158c2c1864691d7 0x23be205873c8b07 0x193a478c40b0939 0x7ac04f490b84fe) (w 0x199c3e941eb83ca 0x244e0c987d6921b 0x1f0a48ac4f71051 0x81c301491b846a))) (q (q (w 0xe346408569011a 0x24761d783968c07 0x7ba48fc2010f85 0x1261ea80990092) (w 0xb41cd8dc50395 0xc65c402d83ba 0x28d20f7c1cb148a 0x14e450a492797ea)) (q (w 0x14e665689590666 0x16dc2c4853f14bd 0x24d669a85b513c2 0x12a249bc0651a91) (w 0x23a2058c1130162 0x741eb41138912 0x2a4c04683d6928b 0xd9c51a408d8b6a))))) (q (q (q (q (w 0x254e38384dc92a3 0x256e2ee897b1881 0xb360ed81d50599 0x23a24aec4cf1659) (w 0x7940c94961937a 0x23a456c863110c6 0x162426786510226 0x44e486843312c2)) (q (w 0x218e269814909dd 0x34ea4b0c8750f85 0x17dc50f48a7914e 0x23042738ad092cb) (w 0x162c601496f897e 0x10cc27389131182 0x25ce474861d121a 0x244c199858b12c9))) (q (q (w 0x13ac1fc83f30c3a 0x23a4089843312e6 0x239c27748e9921a 0x10cc31a88e909e6) (w 0x44e486859b0226 0x2612219c40b1011 0x22143e848098eb6 0x23a60ab819291cf)) (q (w 0x16ac32684290325 0x18ae30589350c56 0x16c4486c58b0325 0x102c22f462b8c56) (w 0x24346568a78926b 0x1824305862b145e 0xeb450e462b87da 0x8c460c490d8ac2)))) (q (q (q (w 0x127c0ef865092cb 0x1f2224fc58b12d6 0x14c48e49738c56 0x26160ce854680a7) (w 0x1c1426e84330fa9 0x5c089876b0e7a 0x13765f3876a8867 0x1cf66b2825d1a01)) (q (w 0x1a5a4c7c3f10b69 0xbc04e499f94a6 0x19f432d49a580e2 0x4c626881308cfb) (w 0x13466498b651b61 0x34a4d5c53d0b6d 0x8c1a840d38882 0x270e395865a86a3))) (q (q (w 0x15b432f875b0eed 0x273622786d88eef 0x21ce1088873041d 0x14424e7c0bd04cd) (w 0x347c4608511891e 0x19c6051867093ab 0x237a4f0c1c30e31 0x359a1c5c5850716)) (q (w 0x17e461e458582f6 0xf3429149f182ae 0x8521e6c2130b6e 0x279c32648d591aa) (w 0x14ec61b49f385fa 0xd424fac8c10996 0x26ac109852306c6 0x24821a8c53d02e2)))))) (q (q (q (q (q (w 0x13421b1c5b3172e 0xa3469244d1828e 0x27e645487749357 0x16c410b85251091) (w 0xdf433e48498b6a 0xb7444682da8cfb 0xd8e35c8362911b 0x1ae610888b300f9)) (q (w 0x1f54205837d0939 0x22ce3e487cd0fa2 0x25424fec8ab0c81 0x11946ec4951865a) (w 0x270427749ff8c2a 0x28241d78a5c9403 0xebe1d783d0940b 0x1f8a1cfc39f0709))) (q (q (w 0x25a63f5866312d2 0x278a39cc9f90e71 0x1b8a4f1c6cf0eb2 0x269a1eec3df07ba) (w 0x140c2914a0b9376 0x44c3b94a118c1e 0x287e09f82eb1437 0x1dd2512cd3709e1)) (q (w 0x28a619c886590ca 0x23e01a808f026d 0x1db209bc2ed13f9 0xfe44e0476d8bc2) (w 0x29162bf88de9467 0xc8c11282290c75 0x5c0264229864a 0x44c00b876a8c77)))) (q (q (q (w 0x1d44df8cca949b 0x29461f784f107de 0x294e41584b30f75 0x1fda4e1c9c30ab5) (w 0x20043eb4a57855a 0x5c089880894bb 0x297652e87c494bf 0x332c1f7848f1979)) (q (w 0x347c28889b094cf 0x33243ea49b19996 0x5c08987750df6 0x2c5c19a87cb08de) (w 0x26c45338a15152e 0x1bbc1dc848507de 0x1db2537cd1f1996 0x125c3eb87d90aa2))) (q (q (w 0x1f343ea87cb0816 0x1dac359870503fe 0x12bc08987d10d2e 0xab42434551802e) (w 0xbe434b86d70642 0x5c08987d70f5e 0x29bc2a884910fb2 0x2e4c4d88217117e)) (q (w 0x347c6658491090a 0xf5452887c300ca 0x298a2a8ca6707de 0x1814254476d9546) (w 0x181c2e785cd05ba 0x26c611887c28c0b 0x29460a9858b1205 0x1de2531c8730f85))))) (q (q (q (q (w 0xd1c2914a6f849e 0x29c632f8774868f 0x104253dc235173d 0x104622e845f084e) (w 0x17b2213c5810a71 0xbb409b863d085e 0x15a229cc75b0ed2 0x25d20e2c391038a)) (q (w 0xfac4ac88d71602 0x29f61c68d3c8bdb 0x31ba018c03101f9 0x67444d4a7f828a) (w 0xe3441d4a819a6a 0x2a460a384f0951f 0x64443a4a9789a6 0x19d2108c1c30422))) (q (q (w 0x2e46bd40a18142 0x3ec1b989b29533 0x22407d49b381ee 0x13c464408981fa) (w 0x122c2478b049193 0xfdc4c78a1c9543 0x34da1fbc57f1a6a 0x31841074aa39072)) (q (w 0x214255dc2591bb6 0x21463ea8a4d128e 0x1c9600b89a90e49 0x2afe3e98c0b0f05) (w 0x355a4d7c221135d 0x2b165b28a430292 0x1f4c3ec89570b45 0xece1d98ca0959f)))) (q (q (q (w 0x26604c81e10395 0x116a0f0cc010f75 0x1dd2479ca2911e6 0x158a568c1130622) (w 0x10dc2104ad38386 0xf861f083c4886f 0x285a22ec0d708b9 0x238a56ac6ad1666)) (q (w 0xc6724ad98052 0x2b8e634815895c3 0x284a576ccaf0955 0x23020bfc17f1b42) (w 0x22ec6de84f11686 0x27ec3274a1387da 0x1c2c3eb49fb8c32 0x2bce2638b028e17))) (q (q (w 0x30ba57cc2d502f1 0x354c61b4b0382ae 0xccc4838c76960b 0x12fc4dd8c76920f) (w 0x31345818594960f 0xd2c1c383d8961b 0x15042db4b1780f2 0x10ec5dc886c9633)) (q (w 0x267221dc4ef1b7a 0x224c358486d80e6 0x224e1108d988d63 0x2c6e3418d1f0e5d) (w 0x303256fc33115bd 0xcc42d441bf837e 0x131e2638b2c8b53 0x1af2226c6610899))))))) (q (q (q (q (q (q (w 0xc5443b46678cce 0x4c60a481308d7b 0x2e9a43bc36d12a1 0x197447543b98772) (w 0x15460a585508cbb 0x372a3bdc30d0ef5 0x199453448eb8622 0x29a66328ad292a3)) (q (w 0x27a252dca5b1411 0xfb40be49e993da 0xed619683b482fb 0x4da4f6c30d143d) (w 0x182c4ff4137861a 0x287e2488aa093ff 0x1ac22c8cb0d0b21 0xf9467646b18006))) (q (q (w 0x216e331885a87cb 0x232224c0170891 0xc446bc408d87e2 0xd4611a83509543) (w 0x18e2188c3110f79 0x199442446398cc6 0x30633280c08f7b 0x212a192c1130649)) (q (w 0xc5422946638cc6 0x4de3308136862b 0x165a229c1c30b05 0x18142ee458383da) (w 0x181603c8b728bbb 0x1f0a330c2ad0f89 0x2cbc1ea46658e4a 0x104c58347259076)))) (q (q (q (w 0x10c458e89d69093 0x212e6de8ab907e6 0x23da55ccae30f85 0x1f5c3e987cf041a) (w 0x102c4a74ae38f96 0x1f2c583c7cd0fae 0x1dac4a387d90faa 0x2cae0b687c2961b)) (q (w 0xe52596c9f91b6d 0x83422c4395875a 0x2cbe5be815888b3 0x16c250ec5991439) (w 0x160448685b51b26 0x4cc3414b3b980a 0xadc3fb4b3d8272 0xac43b0479d8f3a))) (q (q (w 0x1c0e18187029687 0xe725a3c1bd10e5 0x1c03e439d809e 0x9b40534b49800a) (w 0x1dca053c297052a 0x19843eb426d802e 0x295e52b87de9697 0x2d9e3e78c870fad)) (q (w 0x29aa5b7c75d1069 0xab42264b3b9676 0x88e11187d296e7 0x15a25aec2ed16b9) (w 0x13aa5c0c56118be 0x2c62240c9b90902 0x74456b4b19846a 0x74616582c90086))))) (q (q (q (q (w 0x2b5e3cc82b70fad 0x2e163d782eb0cf1 0x328a5c3c3030d05 0x110c0684b898232) (w 0x314a068c13305ba 0x134c53280d10222 0x2f0409c8b870d06 0x102c03a844881a3)) (q (w 0x11fc3e6809d0f96 0x12bc26484d71072 0x1c0c5ca80f90faa 0x336c00280c319c2) (w 0x2754068447f8606 0x30ec220810081a3 0x1343eb84910582 0x347c28884af1382))) (q (q (w 0xcc3ec80170faa 0x122c24888908583 0x338405680f901ee 0xbe41608b9104ca) (w 0xcc3ec8ccd0f5e 0xc2a019cbc118a6 0xce0a98033199a 0xca160c95b0fa9)) (q (w 0x2732019c0d10272 0xaac26683f5194a 0x2bc3e28b3d0262 0x5c16e8dcf048a) (w 0x44408980070f32 0x34600281390d06 0xaac5ab87270ec5 0x83c3e288b702b6)))) (q (q (q (w 0x25c444188dd00e2 0x4c6162801703e6 0x23ec1ff89570aad 0x6941058611013a) (w 0x1f443ec88b705c6 0x26640ca816f1782 0x2d7c0b887cf0ed6 0x113c00b811305f6)) (q (w 0x22b41488295048a 0x5b43e282ab0ec6 0x2f04098801702b6 0x1e640898b5f05f6) (w 0x1f2c32e8c9682db 0x1f5c00b875b0eb2 0x18243eb82b70c2a 0xeac25c416f8fb2))) (q (q (w 0x155c66a847908ee 0x1f5447d874d1612 0x28a2220c7d1002e 0x11de3e5844f08ea) (w 0xadc22086110c26 0x11060d28799002e 0x2e244ab867d0f99 0x1f3c22087d7193a)) (q (w 0x1dac4cc88d902de 0x84c0d280750f92 0x4c43e8816d041e 0x4f417d8b5f1782) (w 0x2e1c3ec81130d06 0x1e6400b813905ca 0x34bc1fd8ac48263 0x1f4c076866282db)))))) (q (q (q (q (q (w 0x1f141ff82b1052a 0x56c00d8177013a 0x84c03880170272 0x1f5c3648763115a) (w 0x344004807102da 0x1f3c3cc80170272 0x1f5a0b7c131155e 0x11bc43144418cc6)) (q (w 0x177c3eb82b70ec2 0x44c2698a6502da 0x1e6400b813902de 0x23fc068800882df) (w 0x5be098816f0e22 0x4ba068c13101a1 0x70402b82d904f6 0x11043e74057822a))) (q (q (w 0x113c076861502da 0x9643e282ab0db2 0x1f4c3cc8017048a 0x5bc5e08113046e) (w 0x134c3a140ed8272 0xb662b589570fb2 0x18541a386091b71 0x23ec29287cf0b4a)) (q (w 0x266448485570b46 0x5c281876b0cb6 0x312c33144418fa2 0x1f5c30887cf1696) (w 0x5c0b6860f0c26 0x69410282d90882 0x15c00480ed05b6 0x2f043e9811301a2)))) (q (q (q (w 0x4e40b78217046e 0x1a5a02bc1310f32 0x56c15582910d86 0x91412c8d650f8a) (w 0x44416d80090226 0x336c5b88ab11782 0x5c0f980571106 0x1a0c0988799058a)) (q (w 0x1f443908d1e80af 0x22425986ef09c2 0x46c05980ad0f9a 0x1f2462987d90206) (w 0x5646b580750fa6 0x22424887d681a3 0x1f5405a80af009a 0x34462b8b2105c6))) (q (q (w 0x314c3ec81bb002e 0x13ca044c1591ad6 0xb8a068c1eb01ea 0x350c06f88d3016a) (w 0x22c24580c701f2 0x1a4c04480d107ea 0x23fc6298d6b000a 0xc040f681bb05ca)) (q (w 0x4e402b87af02b2 0x22e5338c828113 0x15ac34988df12ad 0x24743b588d90c82) (w 0x347c28884af1382 0x1f6417288ff002e 0x26a063c1130116 0xbf406340d18766))))) (q (q (q (q (w 0x22609c80570112 0x320c03a8d6b01a1 0x1641cc40c787de 0x2202cc3b300be) (w 0x1b41ce89c119f2 0x269404f809b006a 0x122c277405f99b6 0xfec1fa83951382)) (q (w 0x336c063805900be 0x17e1fd8a0080b3 0x12cc036c8ab1359 0x1f6417c805f0f9a) (w 0xffc24587d313aa 0x1f44089801707ea 0x5c036405f99b6 0x1a4c2b589fc8137))) (q (q (w 0xbe4259809b0fa6 0x336c3e687d1002e 0x31c4ea87d8818f 0x23fc00440c78226) (w 0x17c4d280c7184a 0x15c3d7808900b2 0x55401940598272 0x2704278403380ae)) (q (w 0x12cc04d405f8a22 0x2246d787cc8113 0xbe43e981130fa2 0x18243a440898fb2) (w 0x14043b589470b8a 0x13d4122825d0faa 0x2244418ccf05b6 0x44c162801703e6)))) (q (q (q (w 0x2f04117823713aa 0x5c62b806c8113 0x1f6408982d505ca 0x17c3e6406d85fa) (w 0x36b44a584e107b6 0x85c03682e30206 0xb942a887c90fa6 0xbf43ec87d104f2)) (q (w 0x22f202fc2371782 0x44c00b897b1696 0x17c4418ccf12f2 0x2f0404482e505fa) (w 0x16410b8237045e 0x15c16281f30f5e 0x291a02cc0330272 0x2f0416d80090e7a))) (q (q (w 0x336c5588ba1046e 0x17e16281f31106 0x35414984911695 0xbc4568ca701ee) (w 0x9dc3e280090ec6 0x4e4122825904b6 0x1b60648113002e 0x1f242ac83771905)) (q (w 0x5c3b5867d1332 0x1f644ab87d10226 0x1640198b5f00be 0xb740d281190f9a) (w 0x2d7c557806d05b6 0x1b602b80590066 0x8dc45b83ff1349 0x96c68a89b28113))))))))) (q (q (q (q (q (q (q (q (w 0xb74487813300ba 0x1b411b8089025e 0x2abc02b81390192 0x176019805916be) (w 0x1a1c4b28d130b25 0x5640dd805b03e2 0x4e4557805d1782 0x1640198b5f00be)) (q (w 0x3845a5876080bb 0x40407b85df08de 0x1f5c08980170512 0x27c40ab8c4f00bf) (w 0x3dc06a86d880db 0x9dc044c7c51696 0x24036824504b2 0x2abc08980170222))) (q (q (w 0x1b65af89f10192 0x243c12282590111 0x5c4f8806d0652 0x1b60648b5f0226) (w 0x2407b80251ac9 0x7cc4418ba11856 0x8dc047806d058a 0x1b60648b5f155e)) (q (w 0xca445b802f00bd 0x27c4064827d0506 0x336c0ab8c3d19b6 0x11fc55980e880bf) (w 0xd453f8d59134a 0x13545438aa30dea 0x269201ac0c90226 0x2e542fd80090dea)))) (q (q (q (w 0x1b402f803514ca 0xd65af8aaf0192 0x24038802f0129 0xd45e081590d0e) (w 0x1645af805d155e 0xce09c80570066 0xd63cc801708ed 0xfbc1fa83ff13b5)) (q (w 0x15e5218ca51376 0x1dca02cc86710e1 0x98c364405d8446 0x1b6045868280bf) (w 0x1f4c25288d91499 0x1ebc46087d9095e 0x1244665408996ca 0x12bc31d87d48117))) (q (q (w 0x1f6430786090fae 0x23043ec82f91182 0x132047cb650f5e 0x1f64257801705f2) (w 0x23043eb8b650f5e 0x2bec3e440958faa 0x20e43a987cb0efa 0x1f3400b846f0906)) (q (w 0x1f5404787cf1382 0x183404a409b812a 0x125c0d28d0a818f 0x1f0c20582210d7a) (w 0x15ac3058ad30f96 0xbe425286410fa2 0x1d9c3e386b30a02 0x1da43ea8a710e0e))))) (q (q (q (q (w 0x5c34b86810eb6 0x1f143e787d30cbe 0x1f342578095018e 0x23c46087d91382) (w 0x1f0a063cb650f5e 0x298424b40c98276 0x11243b487050c82 0x1f2c205875b0ed6)) (q (w 0x12bc00b860b1142 0x14043ea89c10f9a 0x44c04d8095011e 0x2d943d782f9018e) (w 0x190204ac8c10fb2 0x1d043b4821714b2 0x4e427382f90eb6 0x5c0638113012a))) (q (q (w 0x1ebc46087d9095e 0x26e303809596ca 0xbc45b78be516b1 0xddc3e18b750f8e) (w 0x1e0c3e8806500ce 0xffc39c8a490782 0x31e3d7801707b6 0x3461da8a230665)) (q (w 0x196c375820d018e 0x1f2c00b875b0ed2 0x17c04d87c90c22 0x23c3e780950b76) (w 0x27043e688c10fb2 0x342063c4af16ca 0x26c04780c707da 0x1f6425783e8818f)))) (q (q (q (w 0x16ec02f8b650f5e 0x26c4dc856b012a 0x22ac27388c1011e 0x230400b85bb00be) (w 0x25202fc0c7012a 0x340c46a409b8c22 0x2d5c59088871776 0x31e3e387c31106)) (q (w 0x29a068c8f70481 0x58c068833d08ae 0x42430987c5018e 0x125c24d81030eba) (w 0x12bc5048a5b06ee 0x2d943d789c10f9a 0x1f3c53887070b76 0x218434b86c3011e))) (q (q (w 0x1f643e9865f0cb6 0x25402f80171182 0x342053c09b0f96 0x23c3e7848702c6) (w 0x1f4c32f865b10c2 0x17c00b88c10fb2 0x28462a40c7812a 0xf1c3c183dd06fe)) (q (w 0x1942128b2d078a 0x5c39088750666 0x126c022871c8143 0x2dbc33c8b59059a) (w 0x2843e382f10eba 0x3440ad815f02ca 0x31c3e186130f8a 0x1f2c05387c9041a)))))) (q (q (q (q (q (w 0x27043e684af0136 0x1c1c4548b650f5e 0x1da404787cf14e2 0x218434b86810eb6) (w 0x1f643e9865f0cb6 0x25402f80171182 0x26c04487d08137 0x88c2d3408980be)) (q (w 0x1f4c32f875b0e76 0x21bc571409b802e 0x1f2c04d8ccb0f92 0x196c4308a711152) (w 0x1f3c3eb85270b4e 0x1f4c32f875b0e76 0x20e43038611002e 0x17c04483db09ce))) (q (q (w 0x23043ec808f012a 0x134c4ea86828113 0x26e269808f8e5e 0x25a2050c4d30e5d) (w 0x15bc41440a78fc2 0x1694293852b0a52 0x17c43ea40c78b4e 0x3560f281e901a3)) (q (w 0x3a65cd84d30f5d 0xc34257810b11dd 0x35408980e90f9a 0x2c0a06acb9b097e) (w 0x7940f485f103ba 0x1f2c06a860d0f8e 0xbac3d740d58c16 0xce427b8a0e81d3)))) (q (q (q (w 0x3fc14080f881db 0xb7c54c82da81eb 0x40623a89e281ff 0x1e8a084c1af1069) (w 0x56c571412f8556 0x4ce66d87c28263 0x1f343ea820d1269 0x57e11a8c388277)) (q (w 0x17600b811300b9 0x1f4c3eb820d0cb1 0x177c30b885082df 0x78c16d824515ce) (w 0x7ae32b83010ca2 0x4820f8c2210b49 0x2e8416f861915c2 0x12fc30b81e30602))) (q (q (w 0x3082117c1eb09a6 0x55c11782418c1a 0x183460f422f8602 0xc040ab824084bb) (w 0xb7c5d081208483 0x884219881084ef 0x196c3e189090fa6 0x44c30c860d1316)) (q (w 0xb7c0258103095e 0x15ac0f18277002e 0x134c25f825d0482 0x8bc3e4830103d6) (w 0x213c63841e38c2e 0x162c06a84cb1182 0xc040f581e30bfe 0x21ac27940d58c26))))) (q (q (q (q (w 0x2b7c4dd41e395d2 0x8be141890a83d7 0x4fc3d589d50f29 0xbac41a413f827a) (w 0x1c4c33742418216 0x97615282a916c6 0x9de0d680690629 0x285a13ec0d91265)) (q (w 0xa06244848d0c12 0xb360c781870a19 0x109a16cc13909e1 0x1354699437f8662) (w 0x1b3c14686e0872b 0x6bc3ad880b105a 0x13dc3f8439d85da 0x6bc35e43b38fe6))) (q (q (w 0x2bf41b583328783 0xf164e9856886d7 0x8f21f4c8a9078d 0x1f0a1fdcd351502) (w 0x221c5ab442780f2 0x110628889c08867 0x11262bf8a8514d5 0x15a223bc5271b29)) (q (w 0x288a23fc5610d7e 0x2c42243c3ef0292 0x1e4467448b8a4a 0x4643978808891b) (w 0x44c1518807121e 0x2532252c213042e 0x96412182a107da 0x84c6b381bb02aa)))) (q (q (q (w 0xa8225cc17700f2 0x1ca41ec82d7004e 0x5dc6b380790c26 0x209c2b688228997) (w 0x24143e884d58ab2 0x44c00b82a105a2 0x135e30b860d034a 0x169c66888270f9d)) (q (w 0x1cac26b894d07b6 0x1f4c3ad865b0e76 0x5c25c8159046a 0x359c0dd81a50226) (w 0x185c03c8213042e 0x5dc3068613091a 0x129426583770faa 0x184c03c8177002e))) (q (q (w 0x76c3728384894b 0xbd43dc44b98746 0x12e42ab84f702d6 0x7fc4168041030e) (w 0x196c39586970d66 0x21a0c3c273002e 0xe7c1c2878d074a 0x250c37382cd031a)) (q (w 0x9142e4840d0cea 0x6942a981b105b6 0x251c32d8861030e 0xb9440482730ed6) (w 0x1cbc3ea80170ee6 0xb6c2068b26810f 0x209c16681a51286 0x251c32d886109ee))))))) (q (q (q (q (q (q (w 0x9cc3e781878ed6 0x1f543b982e51012 0x1f2c39780870f96 0x21e00b84950232) (w 0x1f2c0b581870fa9 0xb7c0d281cb039e 0x20243b9827305ca 0x1a5c35987c30516)) (q (w 0x10dc5d2416b8226 0x4e439784c10952 0x1ca41bb838702d6 0x2c089828b010e) (w 0x1f0c30b8ad10d0a 0xef43098017094a 0x1f4425287c318fe 0x1c9458087b4810f))) (q (q (w 0x17b43e9847f00ca 0x1ebc10f87410fb2 0x14044f485610f06 0x4641ed872f0c2e) (w 0x21c1c687291406 0x44c00b84a50f86 0x2c0432740878c26 0x2bdc39282d511ae)) (q (w 0x14041f885610ad2 0x185c6408a8f0e52 0x5ae0398613071a 0x13042768df10951) (w 0x184c09c8119030f 0x2bfc0178062831b 0x1cc09c818d0d06 0x63604383ef0c26)))) (q (q (q (w 0x142a0e5c0731289 0x13dc06385550b3a 0x1d6c39d84d50352 0x1f5432d872b10c2) (w 0x124c21287cf0fa2 0xddc089883f09d6 0x361404c40c78442 0x280c44080c68133)) (q (w 0x26f43098617002e 0xb94139883f09d6 0x1cc3e98a031082 0x44c34b86d70622) (w 0x1f0c04c8b33002e 0x1cc0e580630296 0xa8c57782a0818f 0x8cc10b81cb9012))) (q (q (w 0x5dc1098d6b129a 0x1cc0898017018e 0x18343ab8a06818f 0x5240c342cd90da) (w 0x2bfc16680c70232 0xfbc309816b0c2e 0x3612063c18d010e 0xa8416f82591756)) (q (w 0x20243b982a305ca 0x27404b821700b6 0x44c014801d004e 0x16e00b807307ae) (w 0x210204bc2171011 0x2663e1809913de 0x2641098d6b1755 0x1cc1228259184e))))) (q (q (q (q (w 0x5c30b876b128e 0x8cc16141878226 0x61c49e82a10426 0xf5c014801d004e) (w 0x1cc02d81450c1a 0x18343ab405b8c26 0x464394805b10da 0xfbc309816b0c2e)) (q (w 0xb3202dc18d010e 0x1406341458c2e 0x241402440c78006 0x166c04c82d31842) (w 0x26e454580488133 0x7cc04c87d2830f 0x84c16889048133 0x61c04c87c31ace))) (q (q (w 0x31c3b680630272 0x9c30682a104b2 0x184c1a18029003a 0x280c1c3891102d6) (w 0x21c03983ef0546 0xfbc1eb8003000a 0xc002808700e6 0x26662d87c280c7)) (q (w 0x202436b82170622 0x63402d81450d2e 0x18c0398113002e 0x14001816b07de) (w 0x27ec172899e80b7 0x26f4546859510da 0x3540a584eb0272 0x44c00b84bf1b7a)))) (q (q (q (w 0x140b583ef00c6 0x21c309805b15e6 0x2fca02dc0050006 0x18e2e485c50816) (w 0x97c0ac855f1855 0xfac5df839b037e 0x21e001832d0686 0x16c043860d0a91)) (q (w 0x185c0d086130a02 0x21c3068546810f 0x3622043c6170342 0x7fc0d285630ad6) (w 0x1d6c03286b30e76 0x1e441eb8a350d2e 0xcb41a1836d0f86 0x151c2a289850c0a))) (q (q (w 0x140408980170c1a 0x2172063c5250c26 0x183464d8549033a 0x16c0018617018e) (w 0x8c1f68dd8828b 0x185c063860d028a 0x2c1c3ec414580b6 0x1dac4a387d502d7)) (q (w 0xa841228b0c830f 0xfec1eb801f0042 0x6fc306811307da 0x140402d8087018e) (w 0x51424686130c2e 0x5c0c3418d802e 0x25ac515873e830f 0x61c3e541a18006)))))) (q (q (q (q (q (w 0x9c15082450342 0x12340c683430052 0x44c063860d028a 0x184c30b850100b6) (w 0x7c43e94087810e 0x1d245b340c78ad6 0x34b45a684ee828b 0x1ab20c3c1391a5e)) (q (w 0xb642778047087a 0x61c0a280a101aa 0xc8417287d30e5e 0x1b5c3ac81390faa) (w 0x26a434b875b1012 0x185c3098113002e 0x6ec0cc40478546 0x1e40bb8d670426))) (q (q (w 0x2142023c0470f86 0x914168890519ee 0x90c01381550542 0x84c30681bb11c6) (w 0x1e40bb8d67091a 0x185c02d86130006 0x24943e840a1808e 0x1f2c0c6c7cf0f9a)) (q (w 0x5c3b589470333 0x1f5402d86170226 0x9c47141a18c26 0x2b6212fc003003e) (w 0x91412f82a10042 0x11c02d80030342 0x69406385628343 0x5cc0bf882d07b6)))) (q (q (q (w 0x184c28082a102b6 0x1d6c39d87910f86 0x2e1a063c0170226 0x1dcc3238139117e) (w 0x5c1728a2b05a6 0x5ce3c880030226 0xb7c1bb810311e1 0x740d1417f8ad2)) (q (w 0x5aa0d1cb8107b2 0x1f540d1855f1842 0x6940ff80650f96 0x1dac4a386970d66) (w 0x5fc3ea41a3802e 0x158c2b587cb1022 0x1f0c02380870346 0x1dd4383823f0f22))) (q (q (w 0x44c00b875b0e76 0xa7412c82450c1a 0x140405081a102e6 0x5ce02d86130c2e) (w 0xf6c3e9870b0f9d 0x31c00f802707ae 0x1cec0d0860d02e6 0x5c02380a10eb6)) (q (w 0xf5a023c6170226 0x7c01380a187da 0xfb402340c7808e 0x5c0898b0c82e7) (w 0x5043c1417f8c26 0xa84122817e8283 0xe6c30681911502 0x7a41d8892b047a))))) (q (q (q (q (w 0x5cc50185b70b62 0x21c02d8003018e 0x284c58a40c7808e 0x5ce09c8a0707da) (w 0x6ec00b81130395 0x84c11a82171ace 0xc471802702ee 0x12340b9807900b6)) (q (w 0x9e0438047018e 0x178c1f1404787de 0x31b442983370752 0x21e26d822110b6) (w 0x88442d88f518d9 0x1e843d3847308e2 0x198c3e940c7802e 0x21a0b9c475056e))) (q (q (w 0x5cc3d187a7018e 0x1f2c3ea87cf0fae 0x1d6c37d873b0eb2 0x9c03f811315a2) (w 0x184c1de80170f86 0x8ec6ef407f80b6 0x360402481bf0abe 0x741d881490736)) (q (w 0x26741eb89b91b4e 0x1cc02d8003140e 0x1404023807f004e 0x154404e401d8c26) (w 0x1cc01783ef0296 0x7630b801d004e 0xb450283310d6d 0x359c0018c9b07de)))) (q (q (q (w 0x5dc6b286170426 0x16c0138073003a 0x2bbc15c82a0805b 0x35ac01680e11272) (w 0x5dc6b38d6f0426 0x18340138073003a 0x1f1c22687d8803b 0xb637d845a804f)) (q (w 0x9a2023c2b91b05 0x25646ec40498c26 0x12602482a080b7 0xadc23a8a4b10f5) (w 0xc03b834480e7 0x6ec118820e80ff 0x2f345b8408782ee 0x2bb4004409d96ae))) (q (q (w 0x88440440c79706 0x5fe0aa89b682e7 0x18f20c8c0171259 0xd720d0c3210b3e) (w 0x68e15982b50c42 0x13ba0e5ca69199d 0x302a11ec4f11a12 0x1d5429c423f8dd2)) (q (w 0x1e4c58585bd04bf 0x1cac2b682ef0aae 0x1ddc34b8681100a 0x97a134c30d05da) (w 0x168a12fc30d1616 0x1e4c13485bd0dbe 0x1cac48482ef0aae 0x10bc34b8681100a)))))))) (q (q (q (q (q (q (q (w 0xe9c18682ed0eee 0x293a134c56d026e 0xaa41d3826906be 0x2424370880d0b46) (w 0x10bc34b86d7100a 0x4dc18682ed0eee 0x52402b41378ada 0x72e0e181ca80af)) (q (w 0x347425e8d291381 0xa7653e89f684d3 0x2a8a161ca251141 0x52c68f8ccb0aa2) (w 0xfec21485fe859b 0xbbe1d4857a85b3 0x14f40b882350799 0x9400f8874846b))) (q (q (w 0xbd61588294804b 0x25d2186c47508b9 0x26fc27943119a1a 0xd0e2e3873e866f) (w 0xd160dd80d51605 0x1561ec805511c5 0xd76109851b07ad 0x16da1afca8302b1)) (q (w 0xd045df435d86ba 0xe7e0bd8d64870b 0xd9c63b83d712dd 0x25ac44d8aad040e) (w 0x21f21d2c32f1a6a 0x18344dc43a98b56 0xe96280857f074a 0x30615b84750181)))) (q (q (q (w 0xf821e6c32d1461 0x10242e4423f847e 0x1ccc33486dd0496 0x167c2be8a890e62) (w 0x10400881d90316 0x32cc101882d06b6 0x196c43086970d66 0x270c1d1876b128e)) (q (w 0x5c3d9424b89ee 0x136178804c87c7 0x24321f5c5e10eed 0x27e438a43fb87da) (w 0x109626984ee8813 0x1fa2214c1390d06 0x124a178c65f05e2 0x10de2bf8aad138e))) (q (q (w 0x93c38f81f50591 0x10f63968c3c83eb 0x2f1222ec4bf124d 0x34ba05cc0b90b9e) (w 0x229a23fc4cd109e 0x123625f8a131096 0xb0a249c32d0d35 0xfb41ea42c387da)) (q (w 0xcbc1b3805a894b 0x1704131405b8a92 0x132e2e587d48973 0x1b0226acaa50c95) (w 0x18dc3cd44d78762 0x196c395855513a2 0x136e089837d002e 0xcec36e8b290811))))) (q (q (q (q (w 0x270c0da8c150d4a 0x44c3b1871b06fa 0x2dac1088de0836b 0x2c843ea44e18386) (w 0x13b61118a5e89cf 0x133c22e450d9696 0x169c18f885488bb 0x14c423983df87be)) (q (w 0x1b3c39d87691586 0x1f646d682f90eb6 0x1f4c3e487d713aa 0x332c30887cb0f5e) (w 0x1a0c3978139002e 0x347a28dc1130c0e 0x123c39785398112 0xf7a28dc6830a36))) (q (q (w 0x44c3ad873b0a62 0xad42bb8be887bf 0x14f608983210566 0x14e22a2c6e31616) (w 0x1cbc09c85479926 0x146e28d86830a93 0x1f0a2a9cb570f85 0x1b843e345639632)) (q (w 0x1d6c367856f8fb2 0x19522bbc113002e 0x21e43e1457b8226 0x164e66888248afb) (w 0x62412782a503a1 0x7461188cde8313 0x1f522cec5f50fa9 0x221c3ea44fd89fa)))) (q (q (q (w 0x140e2dd85028b3f 0x1f522d1c5d10fa9 0x17543ea45ab8bb6 0x17062eb87d48b7b) (w 0xc82193c113064d 0x16ec13343218226 0x108e2dd842284cf 0x189a2e5c5f30fa9)) (q (w 0x44c31445cf8226 0x175608986228ba3 0x1f522ebc1130c49 0x16ec2104417882e) (w 0x107620e87d48843 0x1f522ecc5d90fa9 0x44c2d245d38ba6 0x168608985a08b4b))) (q (q (w 0x18f22edc1130c81 0x44c31f45e38226 0x17c62dd861a8bdb 0xc8a2e6c5cd0fa9) (w 0x44c2d343238226 0x17ce08988a48b4f 0x14022fac5bb1335 0x16ec4c045018b76)) (q (w 0x183e08986d88c0f 0x1f52308ca210fa9 0x16ec4ca45a98b52 0x186e089875a8c27) (w 0x1a5a311c1130ec1 0x44c3b146258226 0x18a6089876a8c4f 0x196a31bc1130ee9)))))) (q (q (q (q (q (w 0x44c3bc463d8226 0x19062dd8aca8c7f 0x1f52323c5bb1569 0x16ec55b46559626) (w 0x196e089877c8cb3 0x1e0232fc5bb1519 0x16ec59f46758226 0x1a1659287d48cf3)) (q (w 0x2f5a349c1130d51 0x16ec59b46978226 0x1a962dd8c1a8d37 0x268a250c4a10fa9) (w 0x44c3cb46a98226 0x1afe089879a8d6f 0x1ea2132c2650fa9 0x16ec2ff46c98226))) (q (q (w 0x1b662dd8c208bff 0x1be2143c5bb050d 0x44c3f446df8b76 0x139608984e48dcb) (w 0x2bfa373c1131015 0x44c41646e98b76 0x1c2e08988308df3 0x20d2389c1131065)) (q (w 0x44c26f47158226 0x1c86089884289bf 0x21321f2c5bb07c9 0x16ec30047258226) (w 0x1c9e2dd8d1a8c03 0x27a2396c11310a9 0x44c42c47318b76 0xee62dd83b88e67)))) (q (q (q (w 0xc52263c5bb098d 0x44c33d43158226 0x1c6608987188cf7 0x2aa237fc6ff0fa9) (w 0x16ec4ae473d8b76 0x1d4e08988ee8e7f 0x2b223abc93f0fa9 0x16ec48c475b8b76)) (q (w 0x7f608981fc8ec3 0x29ba3b1c5bb1789 0x44c3bd47678226 0x1db60898aa08ed7) (w 0x28a2114c1130451 0x44c4e147738226 0x19f6089867c8eeb 0x22ca3bcc11313c1))) (q (q (w 0x44c39c477b8b76 0x44c2dd88f28e73 0x16462dd85908efb 0x17f23c0c11310c9) (w 0x44c55f45fd8b76 0x1e460898ace8f1b 0x10ea3cbc5bb1555 0x16ec50f443b8b76)) (q (w 0x1e862dd88508f37 0x1f5226ec11309b9 0x16ec58145dd8bba 0x1ca62dd87288f47) (w 0x902381c7030fa9 0x44c4cf42418226 0xd608980348f53 0x23123d5c11316b9))))) (q (q (q (q (w 0x44c5b347b38226 0x1f860898b428f6b 0x252136c11304d9 0x16ec09d40958b76) (w 0x9de08982768277 0x1f5204bc113012d 0x44c0394395872a 0x426089810880e7)) (q (w 0x4da0b9c11302e5 0x16ec16c41378226 0x516089814485b3 0x1f520d0c1130341) (w 0x44c0f844338866 0x1fa62dd8d9c83e3 0xe72403c5bb139d 0x44c12f439d8226))) (q (q (w 0x202608988fc84bf 0xe921a2c5bb0689 0x44c11f43a58b76 0x92e089824a847f) (w 0x10f2089c1130811 0x13543ea44098b76 0x135628d87d4887b 0x347a28dc785123d)) (q (w 0x21fc3fa44418882 0x1e1627b8cd48b77 0x5c25989530c6d 0x31615680c48fab) (w 0x1ea2405c5e10bad 0x232c14c480d8556 0x162465548278d9e 0x3112327c6510c9e)))) (q (q (q (w 0x1ffc416c63d09ee 0x155a3fec0170ffa 0x18f4395867d0de6 0x5c33e46f3802e) (w 0x33e06781348cfb 0x1fc23ffc0170c6d 0x1afa418c7f30d6e 0x93c0c646bf802e)) (q (w 0x1fc46ca87de9067 0x1d4421548358fe6 0x1ece12787b29087 0x10c625384310c8d) (w 0x189a323c491089d 0x2212425cb350dee 0xc4c277484d842e 0x85c2b587aa8627))) (q (q (w 0x1b4446c85e28f57 0x21462478b648da3 0xc0c54b83b70ca1 0x79464b8a5090ab) (w 0x98c2c584bf0ca2 0x1f0c033871290b3 0x2b02432c2170462 0x18c463c43fd87fa)) (q (w 0x7942d984bf0cae 0x18c62c584bf0ca2 0x18c4289c5130bfd 0x4fc3df463190b2) (w 0x1efe09c88a6827f 0xdc42dc81e50bfd 0x20e421c84cf0666 0x1efc30386570b16))))))) (q (q (q (w 0xc0436c443982ae 0x11bc31144cf82ae 0x134c09f884f09e6 0x19342ef85cb061e) (w 0x10e409c858b0ca2 0x16e418384d48b73 0x10e61458b4b0872 0x4e468e88e51689)) (q (w 0x134c32844398872 0x1f2a183c3070b16 0x200c42b85250a1e 0x8e611c898f07fa) (w 0x1d4439189ab0855 0xa9415486950cee 0x1ea41728d4087fb 0x18d42cd83fd012e))) (q (w 0x1c6c21c858b039e 0x25e18786270e96 0x21ca287c21b1a99 0x29aa2dcc1530376) (w 0x24fc49f0c56 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(11,63),(14,963884132261617799),(18,1058448728514551943),(19,1441290431706365984),(22,1932092624492707862),(24,65289410679054060817121415),(25,102816082436129),(26,7896026202250874249295),(27,941344690761965702),(35,55315034689386229911437448),(36,56221839838157080735432850),(38,37783396492987538264776733),(41,995415378242396315),(42,8634058125027579355278),(43,14429692049),(44,75264524637602518908133576),(45,614091105900306089425457766568),(46,131951059501088),(47,16175046856),(49,916151799441142539984130727986),(54,7637740264421944598561),(57,36574175475925384050245657),(63,8486434621845811880075),(67,8892172917275381571719),(68,1810632),(69,1121510117407400081),(70,8892393606853006991505),(71,139103053250593),(74,14832697459),(75,626470504042148145194353836087),(76,824255498362609710),(77,16980353057),(78,76170997447705630625464474),(80,132505044304014),(83,7626800098753644282063944331755574),(84,28110587807869520008265734),(88,8117553784115227156620),(92,134702389682331),(96,76472675203001115331526681),(98,309521584070553913464782585885),(99,8117553791813754781834),(100,71032730812568866141732910),(102,65289853400927223210492040),(103,66498779238556251163148428),(104,1139547610761625714),(105,995394484165582994),(106,139100771770541),(110,7969961829224621981831),(115,1139532216189706439),(116,10469482555),(118,886401642377635721902182555727),(119,132506722099376),(120,1040428282355720238),(122,7969808679346279465096),(127,8043627195683057139855),(128,1020135437826175645975656529945),(132,481918149437284378),(137,3948013103325702045758),(143,8486322022506594091054),(151,981868287690743863),(152,108208011521560239842902183),(153,1058449279075876910),(155,309521281765379585857793982512),(157,103371644061222677013782550),(159,1139547055636545569),(160,10201727009),(162,113648325319807451179917368),(168,222104838832168),(175,9335137998015349252265),(181,111834936590378910347878450),(182,136899936362641),(183,108208011521560239305146455),(185,508940846511808544),(186,1058465223873781963),(188,8080516174183870578843),(190,9150670557277515866319),(191,131953543487632),(195,136903090479137),(196,6368961373794408245402899765927982),(198,111834272426527463511351346),(200,4612208486565724749856),(201,139104932995244),(204,111834272426527470155358258),(208,7708107968795989421022639668297784),(209,63145794036039231885188840001519550521),(217,13355924648406880313355),(218,9774940821433947097956886708803946875298016018442),(219,777516413555760094553181634604),(223,1085496717980688557),(226,1058470171138973835),(227,1058470170803527819),(228,76473450479738993033724076),(229,9298240006267967332527),(232,1085496714558021798),(240,916146356987535491015058538524),(241,1117024664620957856),(243,986407079811612875),(245,1085496718383587543),(247,70730646913613844503167147),(248,1657386792527724591),(250,6369444173129812637842476311650351),(254,130868396936808676827742222),(260,977393280131235984),(262,126457662332999),(264,1058448728514699406),(273,16107307057),(276,117277610963795847858618385),(279,139102986379445),(282,8892371099300633370793),(284,3992170990692747632681888888379347497268994095),(286,120960171901081),(287,34155991682703462462791694),(288,50031738830877),(293,20605366681673887102344423472401563686),(299,792727003308638254),(302,960732746672498006682182737958),(303,309521281802300122541280624689),(305,2039922),(306,9002857887516289294450),(307,819754100241612915),(308,136905372688544),(310,4026925088),(315,3800385095994014294027),(318,93694961032858202682998803),(320,1121525514395893967),(323,75264192555660301204463731),(327,1378133375638200343),(332,11437499272096421175318),(333,6789226075724600008847),(334,8670987648569691291822),(335,842274846889312426),(343,11437526291494759424041),(351,103367622207080622914215958),(352,74962403881174953736159346),(353,132505044123808),(356,1414163272303001642),(357,1414163272303001626),(358,132505043935377),(359,1414162721943142426),(364,626472622171607629909111996531),(375,37480722275687667310362664),(376,4612194957624229470234),(378,93696215411453014768295958),(387,139104395567261),(388,986407629835854027),(390,12618117929805699014681),(392,76473561187229983072297136),(393,118761148645533),(394,463901001343385614),(395,120410617364555),(400,1441185969646010416),(401,1441185969646010400),(402,1441185969645944864),(403,1441185969377509408),(404,1139513522210095258),(405,118760678883485),(411,995409880751014030),(417,1139543212648005808),(418,1139513521807401075),(419,8560329705973458714759),(420,837748703111888945),(424,72846304045474638944657577),(430,72845455409661261185933454),(431,9335137998014611030184),(433,76171219020335034714685615),(436,7416487435123968778406),(437,1058466323519627468),(444,27506161805062804009533446),(447,9187564045424532250829),(450,1085494517682487497),(453,9335110967619747274927),(457,1053957225595887754),(458,1139527816330846322),(462,37782879745444551734984751),(463,8671010148973494280327),(464,1630361895557636173),(466,5132046387855686512033865913344115),(468,72846525437937515333279914),(471,995409880751382726),(473,8634112156672665083962),(474,1117025214175879373),(476,1067473522573025395),(480,91277847448039477437923375),(481,1504246261309063182),(482,129207046324394),(483,1504245711217672206),(484,1121530463204868153),(486,9335169526511208890573),(494,1837530776011939919),(495,36574175403863393710882849),(496,12322933991431280402446),(497,544999334170386520),(498,7626810007715084128178995918143544),(500,1932087675817869326),(501,37783396492999086156791868),(506,14228791441),(507,76473450479738995181224081),(509,8892393622247847968977),(510,503677388511116232134092336718140674596908),(516,626472622134709627167687671923),(520,846853145309220564801958363154),(523,120410819158130),(526,120410684416114),(527,995415378779332754),(528,963886882650996851),(529,981901281160478835),(530,139102717739165),(531,113809051148334),(532,139102717673505),(533,921139219441970303187357696050),(536,8117553800061971415155),(537,71031291772857637833588850),(539,76473708761182572614697112),(540,1139543208486166561),(541,9335156004166716096627),(542,9335115480016474161266),(544,14698094737),(546,11437819058456290058278),(548,76473450479738995382894798),(550,1441220604195176480),(551,117659959230487),(553,76170997623352613364146330),(554,96768433111086),(556,12618608887587232473170),(557,1540279456911474710),(558,9335106470618263584975),(559,1540278906820018198),(560,1058448728581586990),(571,886401642377635721902182293551),(573,9187564045424129376432),(574,132505983885488),(575,1121528813198770333),(576,74962293209726507498004688),(579,117111881179281),(581,1612416773058781282),(582,139104395944096),(585,139104395829436),(587,1558296054712647754),(588,1558296054712647706),(589,1558296054712582170),(590,1558295504352788506),(591,76473745654670720637812909),(592,9003029042994028437618),(594,132505044336782),(604,136895842115635),(611,9335169526510470668403),(613,16443531378),(615,9335169523759543853171),(616,16174522521),(618,10469916705),(619,1085497816217395398),(621,37783175096033157212422223),(622,522480784197009458),(623,34760565381070958293868591),(624,1058448728514576526),(626,3357663246472329019406),(627,842266599142613106),(628,8486479672687170502817),(630,131951059468320),(636,8195009592078595304595239553302568),(637,37783396502000237560561704),(638,129208120270962),(640,15436898419),(641,15705333875),(646,1117024661198209056),(647,59485386977857125768472550465236992038),(648,13490135185),(649,1139547061341233267),(650,990912328639144093),(652,8892380109248801398926),(653,91280319496422626523660302),(655,124807925784691),(663,13208413748962376736809),(668,13423026321),(670,517290348698313165347014244998051942334512),(674,4237642536536581450522740695042061407806259252),(675,132501889818769),(676,132501621383201),(679,1085463728604979342),(680,113811332997265),(681,1058448728715903022),(689,1121528812326428718),(690,8670987647470515396778),(691,71335294263840300300902575),(695,1441290431706366000),(696,1085494517279613073),(699,138550947807280),(700,33853944816841031007174696),(701,11806425148020893351983),(702,569514684466392648589430013998),(705,1135037413930401981),(706,1040445325121503367),(710,1121528812594897041),(711,65289927079803932852248712),(712,72544293987523164351414387),(713,9150666053128802877545),(718,134704470073458),(719,842271545871089778),(720,1657386792527921232),(721,134705409581170),(722,1657386792527724592),(723,1657386792259289136),(724,1139542662825287794),(725,124808731189362),(732,8486344547104082747565),(733,1080966175620202557),(734,15235440754),(736,15235178610),(739,1139543212648112304),(742,16443400306),(743,1693419988130136120),(744,1693419987324829752),(745,134704335839346),(746,1693419988130267224),(747,1693419988130267192),(748,14161436786),(749,1711436585126035516),(750,68312389427989571186147442),(753,1711436585663037500),(755,13651153627726985224245),(756,37783396502006285545832488),(758,1711436585662906428),(759,162181455118376),(760,1117019165787865203),(761,1441184870067208224),(762,1103499570611110003),(766,1135043461982658675),(767,9335169526508390031475),(768,5132063720527578298859083080532083),(769,581900130853547722569569075361),(770,932341891634372743),(775,279253966913945622),(776,139104060350578),(777,9335169523761758765171),(781,3383358),(785,544999332492329016),(786,3539006),(787,3440702),(788,3407934),(789,139104932995279),(790,128657490829387),(792,139104395944109),(795,3506238),(796,7627097172625338603273428251639856),(797,563016481593065532),(798,3473470),(799,32438948806682),(800,579422437386274564424498511987),(803,1121515618589655063),(807,9335137989766931775669),(810,986399381619105906),(812,1058466323318284403),(813,34760417753075723381891134),(814,113643639274792352479641625),(815,9335169523761758806131),(816,12214804537),(817,4464621029226359275576),(818,11142914397692513878058),(819,1441214007192444960),(820,213856219643910),(821,8486466158039661658246),(822,216055242899462),(823,213308745809960),(824,34456525915544702910005271),(825,222652312666118),(826,3383355),(827,224853617901608),(828,1121516718302773363),(829,96723215973969593140379680),(830,486447589735653418),(831,1139544862318485692),(832,3547451),(833,10470228001),(834,9335070435223637811314),(835,846779546028318867),(839,3350817),(840,216057524879400),(841,2213825487468602064910),(842,220455571390504),(843,2029358041783033077782),(844,61479310120983581885907971940762877992),(845,6899902034917157068915),(846,3186983),(849,164380478373928),(850,121510196109427),(852,3948013103325701980174),(853,16912711741),(854,14228791503),(855,1135020366264647741),(856,936862535235518603),(857,3547439),(858,3186995),(859,4243233078742872473638),(860,62266173752290751940788358),(861,1058466322915647686),(862,11142297321521979711530),(863,63779392733266),(864,132505044336838),(865,3547447),(866,3383611),(867,3416379),(868,32438814507037),(869,13208332681418425950255),(870,136355079839911),(872,1445724207648178236),(875,3547457),(876,9335169523759611019379),(877,3099395317538511470598),(878,218258695880776),(879,626472622134709627167352127603),(880,1441220604195176496),(881,224306009833544),(882,32989308665882),(883,481918149437308975),(884,986405980031524979),(885,3481935),(886,113813212414112),(887,14564294809),(888,3187027),(889,69521277926230652866912298),(890,132505379938449),(891,3449175),(892,279249568330498086),(893,3514711),(895,6936818041063652671602),(896,9298244509318174343337),(897,9334894770645156020338),(898,3416411),(899,3514715),(900,1139543212648317130),(901,136351656149024),(902,1824024375511933004),(903,1058466323049701515),(904,1040428282691068039),(905,463901001410535438),(906,32989308600346),(907,118211459940505),(908,96720965439677298788204576),(909,3449191),(910,17833685210871661313736710),(911,11437499272096421175334),(912,517946946456313882),(914,4169432578454475628561),(915,626472622171535567917967384691),(916,8080637785666051260531),(917,3481963),(918,544992735422562360),(919,10470162465),(920,8670987648570161209459),(921,30789479956497),(922,33853944816845430664527916),(924,32342566113845914806902846),(926,851280397144834163),(927,1139547061341495411),(928,562984041503260701),(929,139104060407989),(931,1117021357562339383),(932,138555109056627),(933,3449203),(934,4612231017210124419128),(937,4243165518152533000218),(939,842273747041992818),(941,579422134970316159343226077299),(942,85768014356507),(943,1040449725315760270),(944,6936818044912748806259),(945,1103481976277581939),(946,623996742093032377856596476104),(947,517946396431958042),(949,1441184320109936669),(950,96723215973965194959642656),(953,3800425643785434152982),(954,481939041164967978),(955,4612208498113751007292),(956,96722736381154319212675104),(957,104580717454789895864901658),(958,6937153602757642876415258021838870),(959,1504253408134668358),(960,396364600662540310),(962,109412029908202684592807978),(963,1116992772810154000),(964,827016490278240978391219650574),(965,68723436552224),(966,13577884581332616077360),(968,13577938677313427013680),(969,68723436568618),(971,6899902032168378056819),(973,1139539912904876147),(974,1116994972370288697),(976,1053968764427460658),(977,9334894774494520754291),(980,34088887451680),(981,8744553896798023278624),(984,76171219020328988810018988),(985,4243233054552609906714),(986,13873068562588793446456),(990,596758433233301089616606461984),(992,138550948626493),(1002,4612167953620597448730),(1005,198094285300995605387404460046),(1006,139104597270716),(1008,4464634531777159290905),(1012,1103484175300837491),(1022,70730646877534465519370282),(1023,428),(1024,66524144861216),(1026,233104854622267),(1027,950359589014364275),(1028,888878731603387024313650970672),(1029,13872514559911175979064),(1030,279256165937053721),(1031,8855504630003004965036),(1032,911198831170329092483483123760),(1033,8634058074443668545626),(1034,8633913992795529773222),(1039,563012079788089376),(1043,11843327641718031310870),(1046,4243237584543737692202),(1048,579425458482892557694504747046),(1049,916146359718112981084990300215),(1050,7261682063565781206096727329161263),(1053,113813011112078),(1054,544997681010171936),(1055,8154375214670621786268),(1056,62126433886240),(1057,990463861641951598581708652594),(1058,3449209),(1059,3088705),(1060,9335137989218182783180),(1061,4243161012903638188054),(1062,11142630616482445647886),(1063,16174973137),(1064,121510598779033),(1065,13872496542763753201752),(1066,9335043405927547117721),(1067,1761394),(1069,4464621029225822404656),(1070,596757829582484924594896044208),(1071,130305752514731),(1072,3481959),(1073,139102717714577),(1074,72844311558362866643296273),(1075,9187564042676088807631),(1076,1085481872090595501),(1077,1117024664621293736),(1082,1058448728514674830),(1083,1053970420540760265),(1085,1441214006924009504),(1086,8597218666330316988586),(1092,113812742217870),(1093,1396182408629731366),(1094,8633923006042299809964),(1095,100953792367884799778045966),(1097,8855491099951259574315),(1098,4612231016110881308731),(1099,72846340956976084891861126),(1100,2629947),(1102,139104597401805),(1103,132505110650929),(1104,132505648357536),(1105,1139513522008596634),(1108,3514703),(1110,3449143),(1111,563012083009585200),(1112,309521584070549409864685453341),(1114,1099002567986659442),(1115,102814874558598),(1116,121510733422799),(1117,139102718124192),(1119,139102113759385),(1120,16980353224),(1121,3481903),(1123,14497194144),(1124,119860794843279),(1125,3383607),(1126,36574286084318489246892064),(1128,1085495067438088337),(1130,932341341542989970),(1132,3416445),(1133,842269349062525062),(1135,1062978718233223343),(1136,139102919475354),(1137,8634058125027579117706),(1139,11142887295272188502030),(1140,139104932995253),(1141,1360149213027319846),(1142,50179614501320403205255507223513284614),(1144,12765664862997775466522),(1148,128650578813027),(1152,932347939015483531),(1153,9150670557827942449320),(1155,1085488470704095408),(1156,3481969),(1158,8707921672962785812686),(1159,102816753819802),(1160,1040445877024571527),(1161,139104395559032),(1162,9150638968851158327395),(1163,8892393620597305336007),(1165,132503030800430),(1166,995415378242396298),(1168,9298244509318241452204),(1169,623996742093032377855052742828),(1170,111829881547431942942285874),(1172,623996742093032377854448730280),(1175,113809252556943),(1176,1117010369090683032),(1179,936862535234707471),(1180,98967926169768),(1181,101716906614956),(1182,8633918497494601515146),(1184,1918659564040838266886),(1185,32340684347767820887670790),(1187,3416435),(1188,6973693518111768363158),(1191,13651153631026661179442),(1192,11806461176816637050897),(1194,93469629595694),(1195,131957099831405),(1196,132505379938511),(1199,129207784136843),(1200,1058448727910498350),(1201,129207784038539),(1203,11806461172968749006865),(1205,1139543212648317098),(1206,96768432914478),(1209,139104932995150),(1211,16643465271),(1213,1859767),(1214,1139531116342493384),(1215,986406529451647123),(1217,7933045819780329840787),(1219,139100838338653),(1220,990912328639144083),(1222,842269349196808334),(1223,1085497266461343889),(1224,96218677321870),(1225,788221204657979531),(1227,11585073225236054728730),(1228,3416427),(1230,1085481323139809415),(1232,1085497268072218825),(1235,132505916866767),(1236,131951059410991),(1238,14020088508102268911676),(1239,13577366650333239574575),(1240,132503030833198),(1242,968388282987135177),(1244,9150670557827942711496),(1245,14564384972),(1246,16711885004),(1248,14832853192),(1250,14765596832),(1251,139104060383445),(1252,8634062630277010899082),(1253,851278746333962378),(1257,1859799),(1258,16979796113),(1259,8634067138824709456076),(1260,11806479191216153165853),(1262,1135037413930541228),(1263,13356005721448725102666),(1266,9298244509318241820880),(1267,134702725243050),(1269,114363102093451),(1270,32438814482449),(1273,1139540460647653546),(1274,1139543212379840688),(1277,626472621396763309622911492248),(1279,72846414689911934054695119),(1282,579425459774628592790428836040),(1285,1085488470905446604),(1286,15906570445),(1288,1053969871657287846),(1289,139104395845792),(1290,8671005660219488985293),(1292,1062978719843835950),(1293,34088887386144),(1294,623994324019996184319509495980),(1297,14295892128),(1299,139104597409992),(1302,98416425255046),(1303,8486488679886492393677),(1305,132505984000209),(1306,8634058125577939419334),(1307,9298244509318241714380),(1308,9335151511563212128465),(1309,9335151511563212128460),(1310,8670811989490915508392),(1311,224858516987944),(1312,132505916383377),(1313,13758603409),(1314,9335137998013403193519),(1318,416),(1320,9335169526511208628397),(1321,9298212941231439978587),(1322,1657386792259280913),(1323,1116994974383554617),(1326,136351656050720),(1327,3758489632),(1329,8486322025807008301102),(1330,1139544860908806301),(1334,129204227498030),(1337,4381495706021261461097490666356870),(1338,103916265373864),(1339,76473745650166570851860680),(1340,9335174027361318961352),(1341,1085494515534741673),(1342,1058470171944542347),(1344,1139543212648169641),(1345,1139543212648267957),(1348,37480832969660159670714408),(1349,132503232192657),(1352,120960238985369),(1353,132506990485703),(1354,132506990485680),(1355,139102180843673),(1357,130305953980587),(1358,1085496717980950733),(1359,198465338834984),(1363,14351810109017361276934),(1372,70729023460508926341382190),(1373,72844680538322124993282214),(1374,11806479223655571611689),(1378,136902620717201),(1379,1139543212648112288),(1382,139104597270589),(1384,3506223),(1386,71032878368520252790259847),(1387,16644243513),(1388,70730204160208885702017159),(1389,1085496717980852429),(1390,71031291808897980798419078),(1392,1035945575932190859),(1393,108208011521560239842902054),(1394,1441220604195110944),(1397,17531343052985563827470346),(1399,842273747646120104),(1400,130306826453197),(1402,139104060399804),(1404,8080525187430506422427),(1405,8486479672687237652682),(1410,1085484072120484009),(1413,224857711607857),(1415,990912328974688403),(1418,9298244509318241714379),(1419,8080642292017880490119),(1421,14765228065),(1422,1139543212648243404),(1423,5111781311226121239401238533570702),(1425,8117553796212002873523),(1429,100616656707630),(1431,1139531664017686696),(1432,139100906021032),(1433,936862535436583047),(1434,12618090910408166268950),(1436,309521584070535899066608844832),(1437,76473450479738995181469876),(1440,614088989689740372977409851544),(1443,71032878224385271357874344),(1444,113259563843727),(1445,16644489273),(1447,1139543211574493391),(1448,32038674276311596202786826),(1449,6936818045462168944774),(1450,136351656902713),(1453,911161652310523858267926855728),(1455,103916399558813),(1456,11806479223652149010464),(1457,213308745850927),(1458,14832697501),(1460,222104838873135),(1461,102816485294234),(1462,1139540462862295197),(1464,1058449279075868826),(1465,11806479223651947700256),(1467,932356186829086859),(1468,981904030141407378),(1469,8486322025257252274310),(1470,139102986346675),(1471,896312544523829383),(1473,120960977551507),(1474,1414216051008692274),(1475,1139514622124163105),(1476,120409073909917),(1478,71032730812578761746538634),(1479,120960171901073),(1484,8597119600884155211944),(1488,103366643761299),(1492,6126025544605040431963892701560870),(1494,8633913987295756763182),(1496,1139531116342476954),(1499,96768164479022),(1502,113809252540462),(1505,1058470171944280203),(1508,10847144907794660253719),(1511,579425458483194356600140841094),(1516,1135039063399309484),(1518,986402131404865678),(1519,1058470171944542378),(1520,1666447868322136114),(1527,129205167022126),(1528,9298244509316563935374),(1532,1049465171377447046),(1533,6973707030560253272199),(1538,129207784546474),(1539,79170139185167),(1540,113259361722383),(1543,76170370389031857075880091),(1545,164378196393990),(1547,846779546095444138),(1556,8670951612624236003466),(1557,102816753819818),(1558,101716571013289),(1560,6862977020473640075402),(1561,9335169526511208620205),(1562,1139539913509036205),(1566,9335151511563211866284),(1567,1058470170803527855),(1571,1135028616763613340),(1572,1135026966354985116),(1574,1080994218401956011),(1576,623994626140594960057253593254),(1580,788223404620783751),(1582,1058466322915647623),(1585,132503232192687),(1587,1085496717980590253),(1589,13577348635934797389872),(1594,1085496717511090311),(1595,132505916866772),(1600,1058466322915647630),(1601,113813010899089),(1602,1499222),(1604,623996742093032377855321178280),(1605,1139539912234213546),(1606,1080981022584717456),(1610,132505177284623),(1611,1892466),(1612,128104850071694),(1613,8634058125027780444298),(1614,9298280541963685331113),(1617,120407261946010),(1618,118211460300960),(1620,1085496717511073962),(1622,1121528814205788361),(1623,102265051635847),(1625,13208386729564038815782),(1627,74962293209700666021634215),(1631,1080981022718935184),(1632,1499250),(1636,12618554794363924963398),(1637,118761148645521),(1639,9298240006267967209642),(1641,8671005660219421343883),(1643,1035945026109628550),(1646,981870491076845706),(1648,103366643605651),(1649,927826745054322822),(1651,136905372541104),(1652,9150670557827942711495),(1655,126451555590243),(1656,18438258805648117498970122),(1657,2039894),(1659,16912932981),(1661,1035948325181448397),(1662,8043694750228364476572),(1663,102816485367922),(1666,1085481321395208337),(1667,788223404419457159),(1670,9335137990317962666160),(1672,120960776306895),(1678,136905372696736),(1681,13872496542763753201720),(1683,132505111232672),(1685,136903157973152),(1686,1121517817142968477),(1687,136903157612701),(1690,1139543212648169648),(1692,14765654105),(1695,129206173704365),(1696,1139543212715114672),(1698,13429788193594314154028),(1702,7261399777570449922909246547361830),(1709,9298001285247925452954),(1710,932341891634348167),(1711,3288653839),(1712,932341341543014539),(1713,108202661326189092844003375),(1715,932341341542989959),(1716,1121528812259319953),(1718,83568722632727),(1719,824254950418817166),(1722,9335137985368885264541),(1723,824256598410469415),(1726,933990),(1728,119857237680263),(1733,126447528566823),(1734,111829881506892948957519927),(1735,936862535504150543),(1738,108203104088588605979025455),(1739,111834936590322284357967927),(1745,11585046203638290464813),(1746,136349643120727),(1747,9150548945242827260056),(1748,614090802930859809133275840656),(1749,14020660469653528346684),(1757,8486484144393913065499),(1758,139102919458976),(1759,842273747645841542),(1764,119857236893723),(1766,1058466873409659027),(1771,76473708761179823500034248),(1772,614091105900292572028834799814),(1773,1085468127255675049),(1774,76473450479738993235148974),(1780,12766200854575686836250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2554812 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35042c688650f1d 0x19342fb89730b16 0x25c27b83b30602 0x140424f861d0b16) (w 0xb943d440978c62 0x162c2ff84cf14ae 0x133c04b87ce899f 0x25e18784390516)) (q (w 0x36ec3dc82eb0e41 0x25ac40983fc899f 0xb24156810b034a 0x166c175876b132e) (w 0x140421c81cf0c6a 0x189434086d7049e 0xc3c313874b0e36 0x18c41838097099e))) (q (q (w 0x163627b87ba8217 0x17fc2ef849f03c1 0xff20f0c58b0c9a 0x1ea44b582ad0b1a) (w 0x42c0f082e503be 0x189c38d874b099e 0x166c2808097049e 0xc1c21c81cf0c6a)) (q (w 0x144a04bc631061e 0x294204bc0970c12 0x42e04b826313ea 0x85c18784391435) (w 0x213c2da410b8216 0x1844085865103ca 0x16c2085c0970b16 0x1e520e7c5d70a4a)))) (q (q (q (w 0x1c6c41082390e66 0x21140e7830f0c4e 0x177c18784390c4e 0x23044d08c330f86) (w 0x1944326843f109e 0x162c08582e501a2 0x3441458b4b012e 0x162c08582e5012e)) (q (w 0xa4c5e48290812f 0x42e269868281a3 0x22086c10d0ecd 0xab419141cf873e) (w 0x78620584dc83bf 0x8e631286d70641 0xc1e4d688d90c51 0x6e2187c56d1059))) (q (q (w 0xf6c2d0432183aa 0x127e26085148873 0x852267c1730fe9 0x26a4389451380aa) (w 0x1dc49787c30a2b 0x79c1e9458b80ca 0x5ca0f3c4130d5a 0x2f722c6c7d31696)) (q (w 0x108c42b45cb871e 0x145628a87ce8847 0x35f217ac0d705e9 0xc3415f872d0a12) (w 0x1e6422782b105ea 0x1bec31286c30516 0x17ca15fc0170c6e 0x369415f45f78446))))) (q (q (q (q (w 0x1cba15fc61d0f96 0xb941a146078066 0xab419381df042e 0x12fc2ec84a88c23) (w 0x18c60e98b508c53 0x341a261c4c314ed 0x10843258cbf10be 0x238425586190bea)) (q (w 0x100231bc005097e 0x22fc42a84f109a2 0x195e26989c513aa 0x16d2321c64309d5) (w 0x252416d47518dea 0x21d410881808f1f 0x2df413341818f86 0x1efe25186508f77))) (q (q (w 0x1a0c401c0570281 0x54e0a98b469027 0x1f0a41cc2230f19 0x86c54442338466) (w 0x1daa0ecc1d90442 0x1a4334413d827a 0xd642ea485580d6 0x189a1acc52d0a16)) (q (w 0x1124541452d802e 0x189e54d86128893 0xf1c0408083064d 0x18f4375837d0226) (w 0x20e00b86250dae 0x127401e877f0db5 0x11c41bc84e5092e 0x44e00b840b08e6)))) (q (q (q (w 0x2c21bcc4491675 0x3ea058c4c9060a 0x12140a3858f033e 0x1c8c29a40c38186) (w 0x67e00b880c81f7 0xbd21e3c8270ed5 0x8f217ac01702c6 0x8f60a3831310a2)) (q (w 0x802272c3350dd9 0x5c0ff4201802e 0x80e00b820283ff 0xc92193c017064d) (w 0x5c1494325802e 0xa5600b82948527 0xa42191c0170645 0x5c14b4291802e))) (q (q (w 0x14d600b8740852f 0x276236dc0171199 0x5c3a646ed802e 0x183e00b860e8e47) (w 0x188a30dc0170c35 0x5c4584623802e 0x189600b86248e83 0x196a31ec0170c79)) (q (w 0x5c5b0465b802e 0x1dfe00b8b388e9b 0x1ada354c0170d51 0x5c5d446b7802e) (w 0x1f6e00b87da901b 0x1be2413c01711d9 0x5c33146f9802e 0x1c9600b87248cc7)))))) (q (q (q (q (q (w 0x216a396c0170e59 0x5c33d4851802e 0x1c6600b87188cf7 0x1ef23a9c0170ea5) (w 0x5c4a847bd802e 0x8a600b822890b3 0x1dda3b9c0170ee5 0x5c3ba4777802e)) (q (w 0x1de600b87788eeb 0x1df239cc0170e71 0x5c3c0477d802e 0x137600b84dc8f03) (w 0x1f823d4c0170f51 0x5c13e47e1802e 0x97600b825c84fb 0x6820b9c01702e5))) (q (q (w 0x5c1ce41a1802e 0x202600b8808873b 0x92a060c0170181 0x5c0da424b802e) (w 0x151600b8544836b 0x146a29ec0170a79 0x5c1f5451b802e 0x15ee00b857a87d7)) (q (w 0xf7a080c0170201 0x5c2c643df802e 0x77e00b81de8b1b 0x312187c017061d) (w 0x5c02640c5802e 0xc1e00b8306809b 0x20c2416c0171059 0x5c11c4831802e)))) (q (q (q (w 0x34600b80d08473 0x1842267c017099d 0x5c4254611802e 0x5e00b81e09097) (w 0xa020f0c423083d 0x11fc68e42818c16 0x108e61a8452883f 0x1ac2229c60d13f5)) (q (w 0x2b8439443418682 0x33041c78007088e 0x1cba223c617190a 0x2f3a036c13900da) (w 0x1fc4e98bdd14fa 0x111c1c780030ebe 0x264c5ee447f80ee 0x11fc3358b770a42))) (q (q (w 0x11fe1c7800300ee 0x1f943f98b731051 0xe3c25545219056 0x270445c83408d63) (w 0x162c3e7434188fe 0xe3c00386c10f8a 0x172c3588341088e 0x1bc28a87c48b17)) (q (w 0x1f0c2e580650682 0x1be358844708fe 0x1bc51b85bd14f9 0x2704210858b06ce) (w 0x12fc25e84bb1172 0xe3c25680070d62 0x1ac44e088b9136a 0xf14669406f871e))))) (q (q (q (q (w 0x1bc0258051071e 0x12c1c784a480a3 0x34208434180de 0x19bc38e86f1067a) (w 0x75c37d821d0f96 0x1be442b826f049a 0x18fc08487ff062a 0x1f4c0d781630f66)) (q (w 0x1f143e887cf0f8e 0xec0288341092a 0x40c23f87c3088e 0xee64b806f023a) (w 0x1f6427a8be112f9 0x1f44178874b14fa 0x1f1c3d9824f0a5a 0xd043e9803b0f5e))) (q (q (w 0x40c23f87c30f8a 0xe3c41d811d022e 0xee223806f0096 0x14601d8dcd0011) (w 0x19e10f806703fd 0x1be65988610c79 0x183c3ff85bf0059 0xb615880d70fc2)) (q (w 0xab42e785bf0525 0x4266d2866281af 0x15dc10b82210131 0x75e111856e8133) (w 0x2b5c396889f0dc1 0x186c36787d71b4a 0xbdc15a866e83ff 0x1b3c3a6826d14be)))) (q (q (q (w 0x1f04136421d8c36 0x4ee09d87ca849b 0x2e32137c0710a9d 0xa4e03c800312f6) (w 0x134c3e38b850f99 0x18943408245165e 0xbc60a084ec8563 0xac415082a30572)) (q (w 0xd0615181d68563 0xd9e296874b02d5 0x4e40a080470e5d 0xd9e1228366808f) (w 0x56415883410542 0x18643e5860d00e2 0x1b3c0018c29037a 0x7c0bb80790c36))) (q (q (w 0xaf417842b18526 0xac40aa80490546 0x1400f817700e2 0x1b3c01342b18526) (w 0xaf40a080278c36 0xbc60aa80490546 0x1e7415082450f25 0x178a013c0270546)) (q (w 0x9c26887c119ee 0x186c3b4860d0fb2 0x564481856b008e 0x81c158837905e2) (w 0x183461481a5037a 0x5dc00280030a02 0x185c03c80710032 0x11e660801f0526))))))) (q (q (q (q (q (q (w 0x186c367807103ad 0x27146d441bd8546 0x18040ac8125057a 0x30d425f8caf045e) (w 0x1e403881bd0c6e 0x5dc30c85010c1a 0x4966608617008e 0x10820dec2cf0f8d)) (q (w 0x40c0de4293997e 0xb241a441bd8952 0x130439787c104da 0x15841bb8789037a) (w 0x1f746678599034a 0x12412287e902ae 0x1940928bfb0542 0x1f2c02385010e62))) (q (q (w 0x1ffc45486250d02 0x5dc30c82930c2e 0x1c403c8cc1003e 0x19743ec4125800a) (w 0x1f5c56b80c1037b 0x130426881410f32 0x1f22158c61b0eb2 0x32bc3948377111e)) (q (w 0x143ff88a90562 0x186409280470f96 0x1e466086170c1a 0x562092c06500e2) (w 0x21c6ed8abb0f1e 0x30b451e408782ee 0x1c400f808702fe 0x5dc09281c3041e)))) (q (q (q (w 0x12fc59186008563 0x140430c81cb0526 0xac430b82a10c1a 0x3304107808702fe) (w 0x1e402381250386 0x5dc002801f00e2 0x84c49d8048803f 0x1d6404c83e4808f)) (q (w 0x186466080498c36 0xaec13f82830fba 0x30c402382a30572 0x1e60bb80050006) (w 0x1e7415b87930f59 0x11043ee80490fae 0x330412287e904f2 0x1e4150860d0c32))) (q (q (w 0x11c0bf8215034a 0x1443a80031862 0x1e60bb801f0426 0xac048802f1261) (w 0x21e50e832d069e 0x154424386830499 0x5fc10b808715aa 0x140018c31008e)) (q (w 0x25ec30686170426 0x5dc00f88750c32 0x369432d408780f2 0x1cec40887cf0f92) (w 0x15ac42f883b0c36 0x2754597864d1182 0x1fa413c87cb010e 0xa8430686191982))))) (q (q (q (q (w 0x5fc0aa8217042a 0x140018c31008e 0x21d403c86170426 0x297a03cc177003e) (w 0x124151822f0216 0xae415d86191982 0x84c10b80790546 0x21d40018c31008e)) (q (w 0x1260028177003e 0x1e61f685ad1219 0x369c1b983650055 0x9c3ec408789e6) (w 0x21c09c8215034a 0x84c30b850100f2 0x21d4660860d0c32 0x9e0bb801f0092))) (q (q (w 0x12944ce855f1371 0x1344397824c8123 0x9bc10b80270133 0x5dc02488750426) (w 0x1e40488449003e 0x30c40238213042a 0x183430b85010006 0x21d400280491982)) (q (w 0x2a0a013c177003e 0xdc42d84079897e 0x13ac218855f1372 0xac04c80388123) (w 0x85404883f9069e 0x9bc0aa8213042e 0x31d430c860d0c2e 0x30c4023802700f2)))) (q (q (q (w 0x7c43a80050006 0xe60248cc102ee 0x1bbc150827b0061 0x21a018c1770572) (w 0x27042608031029a 0x9c32c80391466 0x9bc660860d0c32 0x30c400280470092)) (q (w 0x5dc00f800310ea 0x1e640de87d6804f 0x1b4c422860d0f96 0x3841098217064e) (w 0x5dc00f802701ca 0xc43068ad68063 0x15ba018c02701c2 0x5b430d86cf15ae))) (q (q (w 0xc409c81410d06 0x9c0708213042e 0xc60bb801f10ea 0x27140ac830508a5) (w 0x42c34184291ade 0x297a01cc1390282 0xc618803915ae 0x85c07080310c1a)) (q (w 0x7c43a80270426 0x6ca00fccc102ee 0x10c16540278702 0x317402840318592) (w 0xa6418d82c88073 0x14b431288ad0d02 0x92c4164043849e 0xce41f487fe808f)))))) (q (q (q (q (q (w 0x14628385c48093 0x1e64cb889903bd 0x14b2043c63b0fb1 0xfac3ec4091915a) (w 0x4e427940998fa2 0xcaa070c813090a 0x4e40a0872f090a 0x1a0a070c0e106de)) (q (w 0x38401780e580ae 0x3860a287d2805f 0x13045b281e101b9 0x3e400280cb09de) (w 0x4e4409848501c6 0x34c27740cb805e 0x121407a80f90196 0x1409c881301c6))) (q (q (w 0x1214277402f805e 0x32e40184c10272 0x34e34184410e5d 0x372439040cb8196) (w 0x18643e287c701bb 0x275402b84d50f82 0xda065c0cb01ca 0x4e406f858f0186)) (q (w 0x189201bc485005e 0x22543eb40c38dae 0x134c30583570fb2 0x231c2778401095e) (w 0x1f4c24281390f8e 0x32c0a0872f09a2 0x50411e872e81bf 0x37e06f83ef01c7)))) (q (q (q (w 0x39609c87170281 0x1f0a07acd050f85 0x32c07240f980ea 0x8dc3e140cb81be) (w 0x144404a84ee81bf 0x396242813910ae 0x1cbc004803709e5 0xbc09c848501ca)) (q (w 0xde0d085d6805f 0x1cba017c02f1025 0x204c11e84851996 0x144404a40e58272) (w 0x121427788570e5e 0x199204ac1391026 0x1e5c34d86b3034a 0x134402b86190c4a))) (q (q (w 0x204c42b8095022a 0x39401780070196 0x69c14682c8800f 0x7f442a866f04ba) (w 0xc7c15482a50636 0x4435b402f8d66 0x6ec3e1400f801e 0x32e4c687c2812b)) (q (w 0x67a072c2110f85 0x12e414b410b85da 0x1e32092c1631ac6 0x2cd440b41778a4a) (w 0x6ce176877e8343 0x1f0a0ddc7190f85 0xafc3e641bd89c2 0x1bdc06b845a8387))))) (q (q (q (q (w 0x183a06bc845115a 0x1de43e141e196aa 0x1f2432d87cc841f 0x14b2108c7cb0f9e) (w 0x1df43fd42138dee 0x30fc3e142159096 0x62618c8188845f 0x35e37b80d70341)) (q (w 0x8720d0c2310b71 0x102c26d421d96c6 0x23e43e687d90fa2 0x62422642318f96) (w 0x1b1c30d86cf0f16 0x93640f824b949a 0x1c2a11bc2370ea1 0x97c09b427985da))) (q (q (w 0xc8c1168786826f 0x17bc068422d864a 0x9e613c87d884bf 0x80e10188930401) (w 0x1f2a09ec2b70279 0xebc51a427f80ae 0x2b9442385d48507 0x16d42d882170a4a)) (q (w 0x227c2ea428d8bc2 0x1dbc36b884515ca 0xa342b585e30ee2 0x2e3a146c5e105da) (w 0x10d45d842b189a6 0xd0c2e383330622 0x8ac12f42b9898e 0xaee0ef82e905ce)))) (q (q (q (w 0x36f20d5c1ab0591 0x12fc246843b1472 0x10c408b8392857b 0x130427884ef1946) (w 0x5341c386ee822f 0x502063c03b018e 0xb2e09c823d171e 0xaea167c6f30ff9)) (q (w 0x93c40082ad107a 0x186c367881d0fc6 0xd6215dc52d115a 0x35143ba42f189ee) (w 0x1d5421582c70aae 0xb9c17486770e6e 0x1ba182c52d0e96 0x297c182818b030a))) (q (q (w 0xfea037c4f70f52 0x85c0818d350572 0x6942bf826d0e2a 0x1bbc07e431192d6) (w 0x1884009877281fb 0xce435b850b02ce 0xcbc327416789ee 0xcae2c484d3120e)) (q (w 0x31ac2d381db05dd 0x149c15982b50632 0xadc3d387a503b7 0x1e6c0a38424856f) (w 0x16ea196c7b905df 0xadc19682ef03b6 0x15ac21c42b78a9a 0x177c237864b09d6)))))))) (q (q (q (q (q (q (q (w 0x21144848d230ba2 0x149c19186d30daa 0xcb6368832285df 0x225c36683691731) (w 0x15a410384bb1382 0xe3464080390d76 0x34e4146403987da 0xfd44e28da6851b)) (q (w 0x134c4ea80570292 0xd064ea8b5480af 0x1f0a1a4c8c11a21 0x1c43e14237846e) (w 0xfb45f88b1e80e3 0x11cc23881a2869f 0xd661d385a086af 0x1c3e5847307bd))) (q (q (w 0xacc2f5803686cb 0x198c18f85a6806f 0x1094278846f07b6 0xda6293813909a6) (w 0xdbe154822b064d 0x25ac0e481dd0685 0x92c41541c99bba 0xdc63c9882283bb)) (q (w 0x100c51d8af10c95 0xdce2e285c90bbe 0x10021c7c4c9011d 0x2dea1d3c4f1138a) (w 0xd721d7c3d916fe 0x11a03ac3f100ea 0xcf44a1435d861e 0x14ac128824906ba)))) (q (q (q (w 0x58c41a82971062 0x22b43f987df0fe2 0x113a1aec52d0e36 0x105c25443c590ae) (w 0xcd458a83d087bf 0x20d43f886cb0a4a 0xc5c3ba43d18766 0x14b43a585c90806)) (q (w 0x1c7c02885d6862f 0xd2028c24f0bc2 0x11d401643e590ae 0x26a46048712805b) (w 0x1f3c47c8d9687d3 0x14b43a583f98f8e 0x9a4624808887f7 0x34aa208c41f1a3a))) (q (q (w 0x27921bfc3ed06fe 0x219c02c84eb0a7e 0x5ec3e1442187da 0x1ee0f9807a82f7) (w 0x1f0a0e0c1c10f85 0x1dc3e1420b8416 0x81e10387c280ef 0x1f0a0b8c1710f85)) (q (w 0x24043e14205840a 0x10ae4c887c28853 0x1f0a218c8df0f85 0x1a6c3e144358a32) (w 0x10ee61987c28873 0x1f0a223cc170f85 0x318c3e1444998a2 0x11d662c87c288a7))))) (q (q (q (q (w 0x1f0a23fcc2d0f85 0x319c3e14487971a 0x99613287c2892b 0x1f0a25ccc830f85) (w 0x32643e144bd996e 0x136e34387c28993 0x1f0a14fc29f0f85 0x35843e1417982f2)) (q (w 0x141e6b387c289c3 0xa7228ac5670f85 0x376c3e1429d83e6 0x153e5a987c28a33) (w 0x1f0a0e4c1f30391 0x2b743e145519786 0x159e37f87c28aaf 0x1f0a2bbc1f31279))) (q (q (w 0x15c43e145898e22 0x162e43e87c28ae3 0x1f0a0f7c1f303dd 0x108c3e1458f96e2) (w 0x16660f9888c8847 0x1f0a2d0c6b90f85 0x7143e1435186a2 0xd8e1b187c2838b)) (q (w 0x1f0a2d3ca450f85 0x16143e145b994f6 0xe2e1c587c28b0b 0x1f0a2ddcaf90f85) (w 0x18143e145bf962e 0xce01987c28b97 0x1f0a2eac8d50f85 0x7cc16c4235846a)))) (q (q (q (w 0x10ce21987c285b3 0x1f0a03fc07f0f85 0x2743e141cb8396 0x17ae6ae87c2813b) (w 0x1f0a012c0250f85 0xe943e14345868a 0xea61d487c2874b 0x1f0a1cfc39f0f85)) (q (w 0x7443e145ef8e06 0x7ce0f9851a83a3 0x1f0a28dc8db0f85 0x73c3e141a18342) (w 0x180640a87c2839f 0x1f0a302c6070f85 0x1b43e1415382a6 0x9be13787c280db))) (q (q (w 0x1f0a00fc01f0f85 0x1d43e1415f82be 0x144e28987c280eb 0x1f0a01cc0390f85) (w 0x1c3e543af875e 0x21404082008c0f 0x13d46c684fc8103 0x13f62498906810b)) (q (w 0x1842310c7070ffd 0xbb43d440c38186 0x11bc43187ae8c6f 0x1ea433184ed05d6) (w 0x1f3c061863f8fa6 0x1f1c13c828b1696 0x23c27742798516 0x375a212c139084a)))))) (q (q (q (q (q (w 0x2b1c58e89c707e6 0x11bc33187d30afe 0x196e09c87cf084a 0xdc2f483590a89) (w 0x1d6411588950f6a 0x11cc48488d90d9e 0x293430d823908e2 0x1f3c2938663100a)) (q (w 0x13440a0422b85da 0x14469384d507fe 0x251c3ac86c3042e 0x293430d86250472) (w 0x1f4c028c2ed0272 0x1f3c32d87d90456 0x9e4303828b1696 0xcdc27842798f8e))) (q (q (w 0xed41b584d8866f 0xfb445084f11446 0x9e613c87d686b3 0x9e21b5c4270011) (w 0x36c41343b58c16 0x13660b1829704fa 0xfc3184545858e 0x17a63f887130d7a)) (q (w 0x93c17484d90d31 0xdbc0b982730bd2 0x186c36782211082 0x1d2c31286c30d66) (w 0x136630587cb0a5a 0x18c613e80db0cd1 0x74c0dc80a31825 0xa4414a803f001a)))) (q (q (q (w 0x58c38986bd0e3e 0xb9c0ae86988147 0x1fc412782e90e3e 0x6e6110857b0146) (w 0x28e11080a30af5 0x35b232dc26304f1 0x1b0c14c84ed13aa 0x124427742998c4a)) (q (w 0x1ebc3cc84d3028e 0xaac0c4826d05d6 0x1f1c31286810532 0x9e42a683b50f96) (w 0x5045218682828f 0x6262128491137a 0x9e41318279028e 0x18742a684d8828f))) (q (q (w 0x51c3e982790c6a 0xdbc15285e8828f 0x1fd426782211082 0x1894359861b0d9e) (w 0xa5c0068668876b 0x19bc0b1871304fa 0xc416481a70d32 0x6e418d82a9054a)) (q (w 0x3612786070442 0x98c13c8189028d 0x92c3ec414784f2 0x1f1c0a3854d0373) (w 0x1f4c40f87d88497 0x92c1da81470637 0x207c26c43b58a9a 0x5240b644cf8c3a))))) (q (q (q (q (w 0x17a669682ca89b3 0x1f64176818701b9 0x17a403646638f8e 0x17a6125813904f2) (w 0x12ec332c3f50e5d 0x26f469584ef0982 0x1a1e00381390cb2 0x75c2ef836d0791)) (q (w 0x159400b84ef0112 0x5b469787cd191a 0x3740d2861b0d9e 0x1a1c3ec82ed0f26) (w 0x51c3e3824f0bd2 0x181c09c82790a02 0xc433440178496 0x97414b827d01b6))) (q (q (w 0xbc06c813a8113 0x198c17682390f92 0x1a1c3e3800d0442 0x51c30e854d0fa6) (w 0x1b0c359861b0d9e 0x1ffc37d86250d02 0x9e400b852d0e96 0x5e1da8607000e)) (q (w 0x42c2fb84410f31 0x196a017c7d905da 0x6b40864017802e 0x1f2c13e80db0cd2) (w 0x1c7c14b825d0c16 0x1acc411881902c6 0x42e12786250d86 0x1af413982a90a89)))) (q (q (q (w 0x1b0c359826d14be 0x14542da410d8c4a 0x51e2c083e70712 0x5b639a86c51b45) (w 0x339a03ac0df00e9 0x34ac2b180590c06 0x17a02cc3ed028e 0x1eac67341ad988e)) (q (w 0x1f640d68b65195a 0x34ac09c89730f8e 0x26f44d384af07da 0x140402c83bd028e) (w 0x9e41318279002e 0x339c562878280b3 0xbb410b821f01ba 0x18ac3e3810b0f16))) (q (q (w 0x140414e8279002e 0x1c1bf405980b2 0x9e400b80590272 0x19fa02cc27904c6) (w 0x246c49c82e50bf2 0x29e40d285c70592 0x42e54e857f12d6 0xa5a0a3c0970325)) (q (w 0x113413b825d0c62 0x1f3c3ec87c902c6 0x1b0c359861b0d9e 0x93c30587cb0c4a) (w 0x72413c80590f8e 0x1fba0d6c0170a02 0xde20ebc7f11ac6 0x1f1c12781b90216))))))) (q (q (q (q (q (q (w 0x9e42a686250d02 0x6b400b850100b2 0x372085c27904c6 0x9a41bc87c70f82) (w 0x42c09c80590a02 0x4e420f8279002e 0x16600b82790216 0x4e402c841f09a9)) (q (w 0x5e13c80170216 0x9343ec40598c2a 0x19843e387d30532 0x1643e5854d0fae) (w 0x61412f40598516 0x297c38f82e905ce 0x93c31286c30f52 0x1a44174803081bb))) (q (q (w 0x11140b4869f0cda 0x36c06c85330bca 0x1cb431186c70d86 0x93c52686250c1e) (w 0x253c21287d88217 0x42c4a3846f0896 0x19843038a4d0c1e 0x1f4c3e3824f0516)) (q (w 0x5a6282810b8fae 0xd7a02cc059002e 0x57e04b84d302be 0x10b423c83ab02d9) (w 0x6cc19681910d9e 0x1f643a48b7305da 0x1534268879902be 0x57e12787d70b36)))) (q (q (q (w 0x1a9c068814f036d 0x222c00986730d42 0x41c08288cb0d8a 0x1dac1e380790d9e) (w 0x15340af87af05d6 0x1e612787d70a0a 0x5041ff85711b4d 0x1cba068c0070272)) (q (w 0x34606884d10a8e 0x19843e380790272 0x16400b828b0fae 0x19cc01e876680b3) (w 0xabc0fe815103f6 0x36417482e70e3e 0x181c11c86c301b6 0x88412786250c1e))) (q (q (w 0x19843e987c702e6 0x1b8203cc28b0fae 0x1b5c361868103ea 0x1e402c410585da) (w 0x18445b987d880f3 0x1f1c33a86cf0fae 0x58414b410780f2 0xabc27c414f81b6)) (q (w 0x1a240878123027e 0x69c0a780010ce6 0xb9437282c90062 0x171420685df0cfe) (w 0x1a043a585c9010a 0x1534312852d0d86 0x13d412786070a0a 0x41c3e380590392))))) (q (q (q (q (w 0x1f62000c01700f2 0x2d2c03cc625020a 0x1f1c02c828b0002 0x1b2000c017192e) (w 0x18240004059830e 0xcbc2614001802e 0x2160c68cf2802f 0x33c2083c2bb1041)) (q (w 0x43e8410f85e6 0x1d2c25f837319de 0x1f1c12780010a5a 0x1f6417685f6827f) (w 0x186c367802e82bf 0x33ca017c13f0f8e 0x524158413f924a 0x1d2409f87cc8293))) (q (q (w 0x1d2c3e784f70b8a 0xbc12781dd0a5a 0x1f5c5a5863e827f 0x93c0cc41618516) (w 0x41a0b6c52d0e96 0x5b2083c28b02c2 0xbc3e381070c16 0x77c3eb402f8002)) (q (w 0x4fa083c61b0d9e 0x4fe3e38001005e 0xaf430388330f8d 0x4296874b0272) (w 0x1641fc4161827e 0x14a4054416d8002 0x1c844d6837b02ca 0xbb44ef86b70a16)))) (q (q (q (w 0x1f243ec820d004e 0x186c3b484f70b92 0x181c52689990e36 0x1f4c296874b049e) (w 0x1d2c0b687d10f9e 0x4fc0b087c70a5a 0x94442140278002 0x1c7a054c9430d2a)) (q (w 0x1b9c0b183c10632 0x9c435f413f849e 0x23ac22b89430b92 0x1b2c29580db01b2) (w 0x1fcc3fa835d02c6 0xa2c3f883b3106a 0x1d2c38d86250d66 0x58601380010a5a))) (q (q (w 0x206c00682ad0145 0x1acc30d86cf104a 0x1d2c31286810d86 0x18d401380010a5a) (w 0x36017860702c2 0x584006813f0f9d 0x1b0c359802f0c0e 0x1fba006c0270c4a)) (q (w 0xefc1ed806507a6 0x26bc101833506ee 0x1fe40b186cb13be 0x1fc41d987f30fea) (w 0x1894359861b0e76 0x29344cc852d0e36 0xbe00680270002 0xa2c41284cf0a41)))))) (q (q (q (q (q (w 0x9c000861b0d9e 0xdc20b0c02f001a 0x4fe12781af027e 0xbb40b180890c0d) (w 0x20ac40d8161020a 0x34017824f027e 0x1acc3618681004e 0x372006c0010c4a)) (q (w 0x1824013c50512ee 0x42a017c00d0f8e 0xbc00685050312 0xbc0b4800c8113) (w 0x12241fa814081bb 0x12bc27784f10922 0x1f4c3ec82ed135a 0x2243e380dd0fa2))) (q (q (w 0x186c3b4802f0272 0x18242c6402f8002 0xbc145800d0113 0x3640ae8940801b) (w 0x10c47582e705d2 0x6bc3d986e7007a 0x53c35987d111ce 0x431286c3049e)) (q (w 0x1f1c3e982210c0e 0x98c006c00d005e 0x1c2c02b80e8805f 0x342d487c70a1a) (w 0xbe017828b0002 0x25dc01ec6370fb1 0x98c01787c70087 0x3760c4802f801a)))) (q (q (q (w 0xe9c2ef83b7144d 0x188c16589c509e2 0x1f5c23784d300ae 0x4e421284d51696) (w 0x400685a9005e 0x1cb206ec0dd0516 0xe8438686e30a62 0x2c2c0a8842f09f6)) (q (w 0x26b428282270eee 0x15bc55e82ed006e 0x1f4c3e887d90456 0x1f1c1458b4b0fae) (w 0x1b3c52688d91332 0xbc303861b0eb2 0x191c30740378002 0x12bc13a824709de))) (q (q (w 0x15b42ed8777026e 0x1f4c3ec87d105da 0x293446c80370c3a 0x4e43e3800d0516) (w 0x406e802f000e 0x131c42489d6801b 0x85c300402f897e 0x4445880102b6)) (q (w 0x13dc1fe806e806f 0xba401b88291042 0x25c31a859b020e 0x266438d86250d86) (w 0x93c296874b149a 0x9c00680010f8e 0x13445c240278f8e 0x1f3431282bf0d02))))) (q (q (q (q (w 0x9c09c8007091a 0x1f1c127800d0fae 0x134c1ca8906804f 0xbac10b84930f5e) (w 0x2d2c3858a5f05ca 0x3414580270f8e 0x1f3426882be806f 0x123400387d709aa)) (q (w 0x3401380370272 0x1ebc2698a40804f 0x259c3b580378f06 0x904033803680df) (w 0x123450987cd0f92 0x1b3c359806f0272 0x1f440d7861b0c4a 0xa2c3e38b4b0fae))) (q (q (w 0x9e013800d0002 0x1af201bca9f0a6d 0xff2033c1a90432 0x25c489406f8356) (w 0x9c0a3800c81bb 0x13dc182806e804f 0x266438d86250d02 0x14b43a5824f149a)) (q (w 0xc64018406f8552 0x36c13e810d0cd2 0xa5c12e860b0f96 0x1a0436186b302c6) (w 0xfea06dc24f0c4a 0x208a074c001004e 0x3274531406f80de 0x1e2c3c98217034a)))) (q (q (q (w 0xa2c0ee803d00de 0x1f1c127861d0b36 0x3a40008027001a 0x297c179850e80df) (w 0x1c6c30d86cf0646 0xaa46a641078a5a 0x58c0338107054a 0x1fcc1d987f10ff2)) (q (w 0x1894359800d0b36 0x4013852d0e36 0x206c06d810480cf 0x1bc033813f1056) (w 0x1acc36180e90c3a 0x19e00080270c4a 0x1044000802707f1 0x9c296874b001a))) (q (q (w 0xf42037c06f0272 0xa2c1d981d707da 0x9c296871b001a 0x19c303806f0002) (w 0xc413e866881b7 0x414176816304ba 0x53c09f882b1036 0x19c30380db049e)) (q (w 0x1acc361868100de 0xc600080270c4a 0xa54179821b0ce1 0x1b3c1918a5f0522) (w 0x19e31286c30c36 0x98c021c0270085 0x1f3a037c7c70062 0x2d2c3eb87d900a2))))))))) (q (q (q (q (q (q (q (q (w 0x1f1c00680270516 0xc426a841f00de 0xc6006806f0272 0x1461ff80df1a4d) (w 0x1cba021c0430f8d 0x344018406f89a2 0x3460218139001a 0x325a06dca3f01f5)) (q (w 0x34415687c700f2 0x1e5203cc0270062 0x85c10f8d2707fe 0x1fdc41b8829073a) (w 0x10c09c80d100f2 0x60068001004e 0x600086090061 0x360008cc10f89))) (q (q (w 0x9e00086170f89 0x5a018c0010f89 0x36942e840178662 0x23c43ae823d15ae) (w 0x19ac1bb838d0f9a 0x1f1c00f86190f96 0x1f3c3e987d70a4e 0x186c3ac87ff0e0e)) (q (w 0x27b415b40438062 0x57c2fb84ed0f16 0x10c07c82230f06 0x189430d86d70e76) (w 0xc430687d70f8e 0x68a021c0311982 0x51442984b108e6 0x1d741b487490fb2)))) (q (q (q (w 0x1f3420588f1092e 0x1f5c3038377071a 0x19d43b487590e76 0x1e63ff87070f9e) (w 0x1f4c03c84b901c5 0x330402187c700b2 0x144a021c0010f8a 0x1eba068cbad0076)) (q (w 0x13b41758ad7047a 0xcd406880f900ba 0x1c6c659850b02b6 0x1f4c296852709ee) (w 0x1f5c3e387d10f9e 0x3304018860d0086 0x326c1aa40d18062 0xda43c840e391c6))) (q (q (w 0x1f4c293872f0446 0xfbc07c833681d3 0x1f3c30d873b01d2 0x3ee09c80590fae) (w 0x10e013804301a2 0x3461f683a51425 0x2b5c01c84d1188d 0x12bc02f81910546)) (q (w 0x1f643a482ed051a 0x1f1c1f6801f01a2 0x140401880430fae 0x33a201cc0310c1a) (w 0xf5c1bb85550ad6 0x31a068c3ed094a 0x284c5a784bf0162 0xb1c30f87a08163))))) (q (q (q (q (w 0x15ac2f98327105a 0x3bc2d8850b042e 0x2c46ec805b066a 0x1840e6851902b2) (w 0xfb43eb843b079a 0x1c6c3e386750d9e 0x2ef403b80f90a5a 0x13dc526899901a2)) (q (w 0xc401c87d10f9e 0x12bc14640398086 0xe43ec82ed0c76 0x10c3eb87c707da) (w 0xc466080310c1a 0xcda01cc0310c2e 0x123c02f407787da 0x14445084f10282))) (q (q (w 0xe409c804307da 0x186c39d81da8073 0x1f3c40f884102e6 0xe43e987d70f8e) (w 0x2bec27940438a9a 0x1f1c003813900f2 0x15bc11e8ad680bf 0xf6c02f84d506d2)) (q (w 0x1f5c3e7822110a2 0x186c39d86cf0fa6 0x1eba021c0390086 0x1b2456b83db152e) (w 0x8840b9831b10a2 0x1f4c3eb87c70f9e 0x23aa03cc03900bf 0x1a0a058c1731aee)))) (q (q (q (w 0x149c3c88369117e 0x1f4c3eb87cf0442 0x1e430d873b0272 0x1e0a021c0390086) (w 0x1e64399810104fe 0x186c3eb84d115ae 0x87c166878280f3 0xbac09e83250f32)) (q (w 0xe41f680790f5e 0x186c36787c70fae 0x7fc3ec40798086 0x22845098a150dde) (w 0x4e402187c707da 0x31e03c80070c0e 0x1dc16180651099 0x4e402187c70fa2))) (q (q (w 0xe406386250d66 0x1a0a01cc02700f2 0x4e445f81410292 0x1e630680308087) (w 0x2c541ea40398072 0x15844078b82818f 0x11540248a6d06ee 0x4160ad82171abe)) (q (w 0x1e2c13681db14bd 0x1f2c5718659020a 0x7c2a880090c32 0x1f243eb85010a9a) (w 0x1f3c33a873b0fa6 0xc431e88610f8e 0x3b464241058072 0x1f5c3e481050fa2)))))) (q (q (q (q (q (w 0x18f443087d30f9e 0x5aa076c0390062 0x369408989d504a6 0x2b8c10880130672) (w 0x1f3430c813b0f96 0x29344a3870501da 0x1bec31e88610dd6 0x29543c180310ffe)) (q (w 0x1cec3e487d70a4e 0xe43e387cf0cea 0x3600680790fa6 0x4e3eb8ad70211) (w 0x4c018c5110a71 0x416018878281db 0xf8202fc05f0019 0x1e0c3c681f30a12))) (q (q (w 0xbac3d784d91812 0x1f243e982211082 0x230c37587c70f9e 0xe402f863d1212) (w 0x1e0a006c027001a 0x3b4303405f847e 0x20e2006c00d0f9e 0x1f1c33a800d0e76)) (q (w 0x1f3c29380390f92 0x302402f400d8fae 0x9c006405f8f92 0x1344006c0790fa6) (w 0x2904269803c81db 0x3b456b87c7001a 0x2ae419584bc807b 0x1f6452883430c02)))) (q (q (q (w 0x1ea4226821705ca 0x1b3c0768ad714be 0x43e2800d0c36 0x2b5c39940ed8f8e) (w 0x1e0c00680ed09a2 0x151a01ec027007a 0x59c64240ed8296 0x1f243e383110fa2)) (q (w 0xad431e88610f9e 0x3b43c182290d3a 0x1f5c00680010f8a 0x1ea456b861b0d9e) (w 0x1b8a083c5010072 0x12dc25a857905e2 0x1f643a4804d0bc6 0x23643e7859b020e))) (q (q (w 0x211431e8861149a 0x1e0c11286770a5a 0x9b40068ad701da 0xbac3d482b50566) (w 0x1f1466087d70f8e 0xf43d786170002 0x1e0a026c0010f8a 0x34136821f01da)) (q (w 0x1ea456b87c705d6 0x1f1c01e87af05d6 0x13442a4403d809a 0x3302026c03d001a) (w 0x369452084c10422 0x3402681410d06 0x1c30380010f8a 0x1e40138039007a))))) (q (q (q (q (w 0x3615981d88003 0x9e3ff86fb0429 0x1eea01cc2c50001 0x19541b5403d8946) (w 0x2fbc03f838d075e 0x8bc2808cc10002 0x1e5a026c001071a 0x262201ec001007a)) (q (w 0xf45d080bd0c92 0x1d8c61e403d8002 0x1644251861280f3 0xd2c21385bf07b2) (w 0x30f436f80090bf6 0x70404a82d50236 0xc3c41b41078002 0x1d1c40541099042))) (q (q (w 0x1f94414882b0b26 0x17c2085c61b0eb2 0xc3c3ec410d800e 0x426084882e8227) (w 0x4de1f581df0fd9 0xb8c21c88071391 0x1f3a09dc00116d6 0x13dc41141138226)) (q (w 0x1f4408987d2827b 0x4fe12c80008227 0x20a2c25b0001 0xbf4000414799fe) (w 0x53e17d80008297 0x20a8cbef0001 0x474000415b8b3e 0x46e08d8000823b)))) (q (q (q (w 0x208cc1190001 0xb4c000415d85ae 0x45608a800082bf 0x2088c1110001) (w 0xb7c000416185b6 0x59e170800082cb 0x20b4c2dd0001 0xb8c000416b8606)) (q (w 0x5ce01c825482db 0x204ac0950001 0x98400041858382 0x68e16880008333) (w 0x20d3c3010001 0xb5400041ab85fe 0x6be2148000835b 0x20d9c9e70001))) (q (q (w 0x1a1400041b78862 0x7064c480008373 0x20e4c4e70001 0x2e8400041cd96da) (w 0x76621c800083af 0x20edc4470001 0x121c00041dd8892 0x7d6132800083e7)) (q (w 0x20fec039051d 0x32c00041ff92c2 0x80e48780008197 0x2108cc2b0001) (w 0x1c3c000421595de 0x8ae6708000844b 0x2baa117ccfd0001 0xe467842398072))))))) (q (q (q (q (q (q (w 0x90601c880c847f 0x2123c3290001 0xa7c000424b89b6 0x5e60bc8000849b) (w 0x2127cb310001 0x2d7c0004253916e 0x96641f800084ab 0x212dc54f0001)) (q (w 0x6ec000425d8aae 0x97e2b380008377 0x2130cd5b0001 0x71c00042658aee) (w 0x9c63ab8000838f 0x2139c7610001 0x163c00040c98192 0x9de2a9800084eb))) (q (q (w 0x213cc4230001 0x1664000427d93e6 0xa3650c800084ff 0x2099c1330001) (w 0x169c000428f86c6 0x39607280008533 0x2107c20f0001 0x1644000429d8716)) (q (w 0xa8e5878000853f 0x2157c5bb0001 0x1e5c00042b188c2 0x6fe0df80008567) (w 0x215ac5dd0001 0xcc00042b78f46 0x35606a80008067 0x215dcb890001)))) (q (q (q (w 0x2e1c00040ff81fe 0xb0e5328000857b 0x2162c4330001 0x72c000407f80fe) (w 0x27604e80008397 0x200ec01d0001 0xd140004025804a 0xb261cf8000858f)) (q (w 0x6d2168cb6b0001 0x17bc00041b58072 0xb5628d800085a7 0x216bc0390641) (w 0x73c00041a18342 0xb6e24f8000839f 0x216ec6050001 0x195c00042df9b7e))) (q (q (w 0xb8e4bf800085c3 0x20c0c1810001 0x228c00041bd837a 0x43e01c810e8003) (w 0x56201cc03900cd 0x3e402e40678856 0x32e065806685cf 0xb540ad841d0569)) (q (w 0xba630c801c856b 0x172a175c4090541 0x85c13642ed9236 0xbee0aa830a85e3) (w 0xbf610b8b4b064d 0x25644ce8a2f0665 0x167445a42ff884e 0xbb417f8159082e))))) (q (q (q (q (w 0x245441042ed90ae 0xb9417882ae85ff 0x27a157c16102da 0x27e185812d0256) (w 0x27c37a84c50139 0x5640e08455032a 0xb445a480bd08a6 0x27e0de82750566)) (q (w 0x562095c6d70649 0x1b3c17e412d8296 0xc060bc81c18c36 0x1902181c2e504d9) (w 0x34342d98b830762 0x91c0ac891b0a82 0xc160b482630c16 0x14fc11b83b90665))) (q (q (w 0x1464e828f0afa 0x272405e8419060a 0x98c30581d90eb6 0x2cac15042378342) (w 0x582182c9291246 0x51436f430f85ca 0x17aa18cc1a30623 0x1f3218dc42715b2)) (q (w 0x1f443e487cf0f0a 0x18f439581a50643 0x4dc0ef87e6864f 0x4dc1728164826f) (w 0xcae172870a8653 0xb4400484270195 0x257c0f9432d8392 0xce640087c4866f)))) (q (q (q (w 0xd160eb807902c1 0xd7619b81d903e5 0xd7e66e802504a5 0x170421e805304ed) (w 0x25ac2bf82990a02 0x14041ae405382a2 0xab436b820e8533 0x26746ba435d8c4a)) (q (w 0x5ac1698395084e 0x6842c5892085a7 0xda6122816886c7 0x13dc063848b07ad) (w 0x5640d3824a86d7 0x83e156820e834f 0x161c69f891d0ca5 0x5840a385a302b2))) (q (q (w 0xb94043424b849e 0xcfc23687d70456 0x238418484af1382 0x21e20d82e30546) (w 0x17c2171c66101c1 0x36aa043c2d5010e 0x12a44708769095e 0x5b417288070c36)) (q (w 0x21c3eb82d104e6 0x79c45c84a8810f 0x2f74184834b07ae 0x21e04384270be2) (w 0x54416a841b1391 0x2f641198b0483cf 0x56403e88e10976 0xa3413c841b0546)))))) (q (q (q (q (q (w 0xacc16881bd180a 0x17c40ec81e70276 0x12aa0f3c0870a02 0x4f213cc4bf0c4e) (w 0x5a41228317129e 0x42c084813705ca 0x9e430d86cf034a 0x14b43a584030826)) (q (w 0xacc0a8875b1392 0x79c002808703b2 0x81c102802a8213 0x27744f28a9506ea) (w 0x4244278c771382 0x254234846308ce 0x1d6c4e4841304f2 0x1415981d902a2))) (q (q (w 0xcca015c08703ce 0xf7a043c6ad1666 0x109c04341098976 0x13fc42b82b519f6) (w 0x42401d804d065a 0x8942de8550810f 0x72c2d582da826f 0x11540f28453013a)) (q (w 0x18a409b82c50042 0x6f413b827505a2 0x61415a402182a2 0x32e16880ca813b) (w 0x27409bc5d902d9 0x4f6015802109fe 0x12b4027c04f0195 0x2740e48009027a)))) (q (q (q (w 0x4f6015802109fe 0x1ffc23786fb08b1 0x12ac1cc83ad09d6 0x7264e48403097e) (w 0x79e255839309d5 0x18f44308131176d 0xbc4494413185e2 0x130413081550262)) (q (w 0x1bec22c846f03ce 0x100c0b482e50ffe 0x8400181c91392 0x25404388570f96) (w 0x27242ec802b027a 0x21c010813d0006 0x1ec463b41318056 0x1164237850d109e))) (q (q (w 0x4c410380710426 0x2544e484030212 0x8409e80030392 0xac04388570f96) (w 0x4f400189c9026e 0xe01580870042 0x192427581750be1 0x21e2c580ee8057)) (q (w 0x232401581cb08a6 0x9d42b4828d05a2 0x14040a88299037a 0x110c0d180be8213) (w 0xcc414f8a3b0ca2 0x119c23584651a22 0x61464d80551182 0x4c607c850c817f))))) (q (q (q (q (w 0xc08485f1017e 0x4de0d186de817f 0x1cfc50580e71469 0xd2c02a40e787da) (w 0x39c05f82d5084e 0x2fe00181090be2 0x4f611683410645 0x186c367816905ca)) (q (w 0x260a0e4c7d30632 0xcbc20a8b5506a6 0x56448d8b050646 0x1b3c0b4824705ca) (w 0x7242f8873f0c36 0x84e084809505aa 0x8962368cd71609 0x2f4516815908a6))) (q (q (w 0x17c44dd8213028a 0x42416a81c90e7e 0x5a20e4c185012a 0xb3c3e842138656) (w 0x1cf43b1864d0ad6 0x2fc0e480050426 0x2fe0d280030212 0x2fc0e4c1a50225)) (q (w 0x2832116c0030212 0x16d45fc859713fe 0x109c105820703ba 0x8b41f6834f1bb2) (w 0x2fc04a80030212 0x24a40cb8bb6817f 0x1cac19041979242 0x69405f81dd8c7a)))) (q (q (q (w 0x141a05fc0030212 0x1b3c09e422d95b2 0x5943e982e50c36 0xca4085413d817e) (w 0x42430d86cf027a 0x42e05f87d70006 0x69c22980e70449 0x26ec00280bd016a)) (q (w 0xacc168816d0be2 0xce209ec1090e7e 0x9861b18225842e 0x2fc3eb810b027a) (w 0x1f1205fc0030212 0x215c085c7d70386 0x4f44ea850c827b 0x91a09ec0bf0006))) (q (q (w 0x27541f241c3828e 0x1f3c3eb850d0f92 0x215c09880e284f3 0xc0a88185017e) (w 0xa8c0e0831a8547 0xa8e0a88003030a 0x1f243e689570cf9 0xa8c15ac7d10fb2)) (q (w 0x5440d28003027a 0x3bc2a1885c827b 0x20c4ea87828547 0x1f243e6820d006a) (w 0x1f3c3eb87d10cc2 0x70c0ac891b0546 0x1f2c04a81510006 0x20e05f813d10ae)))))))) (q (q (q (q (q (q (w 0x1f3c3e4862d0091 0x24a40cb82a300ca 0xc0c12f41978f96 0x20c0cb82171236) (w 0x54404a813d10ae 0xcb2001c0bf0006 0xcac0b2408380fe 0xee414f40038006)) (q (w 0x54425f8651020e 0x6940018113035a 0x11941a440bf82a2 0x6140a888e31936) (w 0x1b7c2fd85f10262 0xc0d68095187a 0x69408980bf02a2 0xd2c1eb40bf82a2))) (q (q (w 0x11f43b24107884e 0xd3c19f89a7040e 0x46c0738dd913fe 0xfb42f8810705aa) (w 0x2fe0018151017e 0x170c3cc87e105fd 0x100c23787c5090a 0xa7c1dc8af1141a)) (q (w 0x12fc61e86510bbe 0x4f6089852d0e96 0x2ac12483811281 0x17143ba852f0ae6) (w 0x1f2447c882d0d7e 0x1f5c3e887d90e92 0x17c401787cf0f8a 0x46c16a800b027a)))) (q (q (q (w 0xc0d68095034a 0x14b43a5863d10c2 0x1cac1908151017e 0x6940a880bf0c7a) (w 0x1fb41f587e6817f 0x1f5a09ec7eb0fca 0xc0400141c385c6 0x524121425f817e)) (q (w 0x60421582b11b02 0x13ac26980c88293 0x5d40a488c90056 0x15a40e582c70be2) (w 0x11b2015c501051a 0x1a9409383cf19ba 0x41c0f5817d023e 0xfb41d485f1194a))) (q (q (w 0x15a4602828d0056 0x238a015c07f0a02 0x4c403f811f0696 0x8b408f41078be2) (w 0x39c2f8411f80fe 0x1f5c015810704c2 0x39e12f80bf0006 0x2fc163832b0689)) (q (w 0x70c12f80e70532 0x1682083c61b0eb2 0x1d0c6c083ff08a6 0x12bc2f881cd0902) (w 0x1ffc38387cd1bd2 0x18b42aa856b0206 0x1cac3e788f90f92 0x49e14c87d10c7a))))) (q (q (q (q (w 0x8c424083db0d51 0x7540da803f024e 0xeac203840f0ad6 0x23e424e8555095e) (w 0x1f3431683211bd2 0x41c3e787d10f92 0x1ffc31e87070e56 0x2fc12f80e70532)) (q (w 0x115205fc0030206 0xb0a073c19b032a 0x58409080b909a6 0x5fc185410783ae) (w 0x1f5c1ae87c4824f 0x1f5c33087b482eb 0x30f40bec5df0fa6 0x186c3ac81ad012a))) (q (q (w 0xddc25c850c832b 0x1f443ec89570ab2 0x69431e872b032a 0xb520cac1750006) (w 0x57404a811b05da 0x7d43218a928337 0x360409086ef06aa 0x284c16983cd029a)) (q (w 0x65a0dac85707da 0x37640da834f040e 0x1d41f688570336 0xc04a81ad032a) (w 0x5d427f807f017e 0xa4444850c832b 0x5840ad85d5084e 0x46c0bc82170606)))) (q (q (q (w 0x65403f80bf0006 0xa4098811e8053 0x269a014c19502ea 0xb0425080bb16f2) (w 0x114c0a381b3055e 0x654014808710ae 0x2fc001817509fe 0x58405c87dc8053)) (q (w 0x1f3c63587d68173 0x2e4172812b0e8a 0x12fc3e9843d0ad6 0x5440bc8217017e) (w 0x149c40440bb8006 0x1f5c0b786610fb2 0x1f4c3e5815b8f9e 0x2ec0e584f510ae))) (q (q (w 0x2fc0018179042e 0x1f3a05dc02902a2 0x6dc5aa864905de 0x12c03e839713aa) (w 0x93c6c080e50fae 0x58444e82e502d6 0x2fc3e985c10996 0xc05d833702a2)) (q (w 0x44417d407d8052 0x54c099825714c6 0x1f40e080bb82a2 0x824278407d8006) (w 0xa3425185ad09d6 0x37c65481190ad2 0x7fa0a9c15102f2 0x1e6200cc0190036)))))) (q (q (q (q (q (w 0x1f143eb820d061a 0x6409580fd0dfa 0x584012828505ca 0x9342e0800902b2) (w 0x32a410b891b02a6 0xc08e811b02f2 0x1f2c0d081510052 0x6e05f807d10ae)) (q (w 0x53c6c08ce30301 0x58406f891b02b2 0xcdc02985c10176 0x54403e81a10036) (w 0x6e01480bf0006 0x186c3ac817d0fb9 0x1f6437687ae80a7 0x14c03ec7d70cc2))) (q (q (w 0x4640d686250dae 0x2bc44eb40538006 0x272c3ee86510ba6 0x2ee25f811d0232) (w 0x1f5c3e9866105dd 0x2ec0b082e50f9e 0xbe43d440bb897e 0x1f5c33087d90f5e)) (q (w 0x46402980bb02df 0xc05f80290036 0x12fc0dc84fc80a7 0x189436b807d05fa) (w 0x6c27f8119035a 0x2ee0298003017e 0xabc0bc814708a5 0x2fc00180530176)))) (q (q (q (w 0x2ee05f885680a7 0x13ac13c83cd0ddd 0x12bc3eb8035017e 0xf6c3ff87071bd2) (w 0x1f343e487cf0e72 0x40c01480530fa2 0x2ec3e5801b0006 0x1f5454887ae817f)) (q (w 0x12bc1ed80bf0fb2 0x1f346f48739006a 0x1f3c3eb87d10f92 0x1ffc38380bb0f96) (w 0x40c014801b00a6 0x46426a40038006 0xc00385f10042 0xa6401581088037))) (q (q (w 0x7ca010c01b02a2 0x9dc04185c112c6 0x8400d8151037a 0x2b5426682ca8053) (w 0x1c26a8253084e 0xae01480210006 0xb84029c2330281 0x13540a881390496)) (q (w 0x56407b80528107 0x53c09481ab049a 0x56c3e940538272 0x114c19b84f50c0e) (w 0x20c0298161028e 0x9400c8257042e 0x13541298111022a 0x84014802b066e))))) (q (q (q (q (w 0x6e00181510036 0xc4c11e84e31681 0x8600381390596 0x4e408b866509e5) (w 0x1bc0a04029800e 0xb72015c13900a2 0xcc07440518232 0x1cec037c7cf0fae)) (q (w 0x6c001802b0c36 0x1f3c11887c88007 0xa3401e81ca8037 0xf60a882770ad2) (w 0x5e00b84bf1a21 0x8f422086ab00b9 0x182c67d89bd002e 0x20e0018501007a))) (q (q (w 0x1e640d282ab0375 0x5c04187c50226 0x1b5c3058cfb137a 0xc280803d0c4a) (w 0x120c22c87ca8107 0x12fc08940bb88de 0x100c0d280bb03ce 0x1bec04189c90276)) (q (w 0x1404001803d0ffe 0x18ac210403d83b2 0x2fe001804d0107 0x54413b896b013d) (w 0x27e05f81a10a02 0x31dc143853f1381 0x1bec05d81690406 0x100c20c80bd02b2)))) (q (q (q (w 0x27243ad891b0ffe 0x182c05f809f046e 0x76401e81a104d2 0x5c0e4403d8006) (w 0x1343058cfb137a 0x1aac095409f8006 0x5c04f8257042e 0x182c67d8625137a)) (q (w 0x46c08c8003009a 0x11fc3194017807a 0x24c200836d0486 0x2e427584ef0c8a) (w 0x95c25189bd03d2 0x15a4602828d0396 0x2832049c11b02a2 0x27e14f8a9b0cf2))) (q (w 0x6b404f8af50225 0xf400b8093034a 0x2204fc0030a02 0x52c0ac805d08ea) (w 0x46c163834505ca 0xf400b8093023a 0x27e04f80030a02 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139100167577754),(1,136354878373934),(3,1761313),(6,37481165011053486778228783),(7,517972787932028935),(9,1116976278055739479),(11,594280740172216622600050556960),(12,129201811284014),(13,76170960747895909502271603),(14,117661637206151),(15,129204898291758),(16,9150639022733402546209),(18,129202750808110),(19,69521278336062065973321750),(20,70730241094254173073858593),(21,16173613089),(22,544998782669348889),(23,626472622171603132359550550131),(24,1253521),(25,9731162145),(26,7896026202250874249295),(27,36271907132028932963270696),(28,309519466273487145732711694368),(29,14698537099),(30,69521315121485264623878176),(33,16980238369),(35,307043890308155370335036063782),(36,463918595677175822),(38,1058472370967797806),(39,914324193180475438),(40,120406925492257),(41,3833813697249213044144644248944673),(42,8634058125027579355278),(43,1139547059394945169),(44,136903089569825),(45,614091105900306089425457766568),(46,131951059501088),(47,62264992881410568043757615),(49,916151799441142539984130727986),(51,810742502336348206),(54,113809922834465),(55,111230326070599012875354145),(56,79724190687278),(57,36574175475925384050245657),(58,1085481321864765486),(59,132505043992718),(60,5132043911671826842771677682745459),(61,648596970684858415),(62,11807051250631867334688),(63,1035941725963640878),(64,11142198237931459846161),(65,9187564044875850277071),(66,111834825846870677289590834),(67,72846267066400504406163502),(68,1080990916376125472),(69,1121510117407400081),(70,8892393606853006991505),(71,139103053250593),(72,311),(73,5050914273560853735177178188046382),(74,11611234350),(75,139104395567159),(76,9298212921990590636092),(77,16980353057),(78,68312389252331040823722030),(79,626470203914067959137503133728),(80,132505044304014),(81,53175408126124311449108911534423597103),(83,7626800098753644282063944331755574),(84,33798608172834084827045338062267115496124772057094),(88,747771098652333547634081218592),(96,9335043359741346840601),(97,9335137998007966294048),(98,37783396492987537794793501),(99,76171219020335036124225678),(100,8670987648018660163630),(101,93468824289326),(102,65289853400927223210492040),(103,66498779238556251163148428),(104,896343550735798011287080624226),(105,14698119201),(106,16980041901),(107,1042420474522404676952757035030),(109,37783064406563713448386600),(110,139104395132983),(111,132503030603822),(112,113648325319812956455591992),(113,579425459663930110096941596806),(114,129203958825006),(115,93469830881326),(118,16174489745),(119,132506722099376),(120,1040428282355720238),(122,1085481321059459118),(124,113809185431598),(125,8855491124151118577697),(126,7527100328527640297608),(127,981888084269564047),(128,124528251687765581783891993),(130,1253392),(131,76472601717818229578227850),(133,1117012568718098584),(134,1117019163639832609),(135,4611960763296310951946),(136,10537361555),(137,9298240005718479364138),(138,10537361547),(140,14698127515),(141,14698111123),(142,14698111115),(143,579425459663898571157533737006),(146,59489240974877389944358554225391034390),(147,76171181924154666487349392),(150,139100905898152),(151,981868287690743863),(152,74962256185607577437323296),(153,129205234171950),(155,5132063720527541229725601855004787),(157,579422134675060176569446064174),(158,623996742056138863314656002102),(159,12282405043),(160,10201727009),(162,12148170899),(164,2821370977737105798524362606840404842405543982),(165,16980091061),(167,12685058205),(168,15771983918),(169,8892389113699947995182),(174,12013887643),(175,12685041819),(176,12617924778),(178,12617859226),(179,103366039781530),(180,12617924762),(181,16980091037),(182,11946770586),(183,1135043457754300448),(184,127004935774254),(185,1378131176279400466),(187,13577884630263567867952),(188,986385086827159598),(189,127004801294382),(191,131953543487632),(194,11476754478),(195,136903090479137),(196,16980582433),(198,111834272426527463511351346),(200,4612208486565724749856),(201,139104932995244),(204,12282388627),(207,32989040082969),(208,1085493966248714286),(209,12685041835),(211,1139509673046728750),(213,12684992669),(214,12684976283),(215,113811265773614),(220,1139534965237260402),(222,129202952192046),(223,132506923581613),(224,136351657107488),(226,1058470171138678830),(227,129207784521867),(228,9298240005718479822963),(229,1135039063265132590),(231,8671010126431492587566),(232,1085496714423746606),(235,12617859219),(237,103365905563694),(238,8634112174270958166058),(239,1441218405239021600),(240,9150404799258694139926),(241,1117024664620957856),(243,70730278001255318398648458),(247,70730646913613844368941103),(248,1657386792527724591),(254,168229104672791),(255,129203757498414),(256,1360113478899384334),(257,12416622746),(258,97318256042030),(259,97318255845422),(261,94019452526638),(262,126457662332999),(263,11806974619610689945632),(264,12416622762),(265,1116992775092650016),(266,100617327837352),(270,14315236417675976892448),(273,16107307057),(274,100067437387808),(276,14316114619603850887185),(277,12617703571),(279,981896331814846620),(281,97318121644078),(282,8892371099300633321518),(284,1918668573440794230794),(286,13892821145),(287,2250736989464842010634),(288,91284894117780385517895718),(291,139100369076378),(295,16980091048),(297,10537361542),(298,12684951709),(299,792727003308638254),(300,995407130696958108),(301,846777345595457582),(302,8670793958046955520046),(305,2039922),(306,1053940179675463727),(307,819754100241612915),(308,136905372688544),(310,4026925088),(311,1085458779393286190),(312,100616723710066),(313,846776797584769139),(314,129205233991726),(315,129204562903086),(318,139104060088490),(319,1053945678844493871),(320,136904970019023),(321,8634071641874446803142),(326,129758144512046),(327,9298244509318241452078),(328,1396146674501828646),(329,72543445333714079042371699),(330,1396146674501730326),(331,1396146124410372118),(332,71032878386531351086915630),(333,6789226075724600008847),(334,1139539913039519790),(345,819748601005752435),(346,9298240005717674803242),(347,1139510772894089331),(348,626472622171607635956560248947),(349,14698152093),(350,139100905734177),(351,963853891261915191),(353,139104597278877),(356,1058472915756965934),(358,132505043935377),(360,12148097178),(362,94018043166766),(363,1342132619454013450),(364,626472622171607629907098492975),(366,10469359649),(367,100617327558790),(368,139098959618201),(371,8855369479122558763040),(372,13893034119),(373,344406966260216775058047412409662939775091),(378,93696215596118192817561625),(384,74961481309759894687432736),(385,12683968544),(386,343045836812815443501566690359688878538798),(387,563012083009683516),(391,11946770493),(392,5132063720527541265754398873772147),(394,463901001343385614),(400,109416420787298211269074986),(401,175925887434784),(402,175925887369248),(403,8634112174270958624883),(405,136352126910496),(411,8670987648019868114990),(412,100063678693408),(417,1139543212648005808),(419,8560329705973458714759),(423,76171477306278366437564558),(424,72846304045474638944608302),(427,7708226811039945298484965820522553),(428,623996742093036881456156377244),(431,8670951584584541749294),(434,544997682620997665),(435,9298276025715982753879),(436,12617728051),(437,59488064575352934304170806822050816103),(439,1441214006856851488),(444,9335137998015014060238),(450,1085494517682487497),(455,139103053766689),(458,1139527816330846322),(467,8855428060561995464848),(468,72846525437937515333238830),(476,1067473522573025395),(481,1504246261309063182),(482,100065759608855),(494,1837530776011939919),(497,544999334170386520),(500,8855364976075572961327),(507,76473450479738995181224081),(520,138555177181344),(527,136905372205213),(531,113809051148334),(538,8892380109248801128494),(539,76473708761182572614697112),(551,117659959230487),(553,132503232192558),(554,96768433111086),(557,1540279456911474710),(558,9335106470618263584975),(559,1540278906820018198),(571,886401642377635721902182293551),(573,9187564045424129376432),(575,101716235460654),(586,1085496717980573742),(588,1558296054712647706),(589,1558296054712582170),(611,9335169526510470668403),(612,128104447197230),(616,16174522521),(618,10469916705),(619,1085497816217395398),(620,16711393425),(622,63779392602162),(623,34760565381070958293868591),(624,932338592696590382),(626,113813212102727),(628,8486479672687170502817),(640,15436898419),(641,15705333875),(646,1117024661198209056),(652,1085468126920122414),(655,124807925784691),(662,420),(663,13208413748962376736809),(666,68722698223645),(670,63145794518837056316774199828863746096),(689,1121528812326428718),(701,1441214007192518703),(705,1135037413930401981),(706,1040445324785672238),(708,1040428280677720110),(722,1657386792527724592),(732,1085494515199189038),(742,16443400306),(743,1693419988130136120),(746,932338592495321134),(747,1693419988130267192),(755,13651153627726985224245),(758,1711436585662906428),(762,1103499570611110003),(766,1135043461982658675),(767,9335169526508390031475),(771,704545),(775,30790016974870),(776,96723400707168341942788128),(777,9335169523761758765171),(781,413),(784,347),(786,432),(789,139104932995279),(790,128657490829387),(796,7627097172625338603273428251639856),(798,424),(807,9335137989766931775669),(814,113643639274792352479641625),(815,9335169523761758806131),(816,12214804537),(819,1441214007192444960),(823,213308745809960),(825,222652312666118),(827,224853617901608),(829,11807033199947459985440),(833,10470228001),(839,3350817),(841,2213825487468602064910),(843,2029358041783033077782),(849,164380478373928),(855,1135020366264647741),(857,3547439),(858,3186995),(859,517972787932479526),(862,11142297321521979711530),(863,63779392733266),(865,3547447),(869,13208332681418425950255),(875,3547457),(876,9335169523759611019379),(877,4464634531777025081376),(878,218258695880776),(879,626472622134709627167352127603),(884,986405980031524979),(886,1441220603993653277),(887,14564294809),(892,26391433527334),(893,3514711),(896,9298244509318174343337),(898,3416411),(899,3514715),(900,1139543212648317130),(901,136351656149024),(905,463901001410535438),(909,3449191),(913,563016481593032760),(914,508963937799495697),(915,626472622171535567917967384691),(916,8080637785666051260531),(917,3481963),(919,10470162465),(921,30789479956497),(927,1139547061341495411),(928,37783396492986987569217565),(932,138555109056627),(933,3449203),(934,1441220608355901472),(937,517964540790104090),(941,579422134970316159343226077299),(950,96723215973965194959642656),(954,58830449360938),(957,104580717454789895864901658),(960,48384350666774),(966,13577884581332616077360),(976,1053968764427460658),(980,4026990624),(990,72846488431799449416040480),(991,9335115471219240435867),(1005,24181431311148993462222862),(1006,139104597270716),(1023,428),(1024,66524144861216),(1027,950359589014364275),(1028,108505704541429080116363312),(1046,517973337956999210),(1056,62126433886240),(1058,3449209),(1063,16174973137),(1066,1751943688910684175),(1067,1761394),(1068,1441218403963764753),(1072,3481959),(1076,1085481872090595501),(1077,1117024664621293736),(1083,1053970420540760265),(1085,1441214006924009504),(1093,1396182408629731366),(1108,3514703),(1110,3449143),(1111,563012083009585200),(1116,121510733422799),(1117,139102718124192),(1120,16980353224),(1121,3481903),(1125,3383607),(1128,1085495067438088337),(1136,139102919475354),(1137,8634058125027579117706),(1140,139104932995253),(1141,1360149213027319846),(1144,12765664862997775466522),(1148,128650578813027),(1160,1040445877024571527),(1161,139104395559032),(1163,8892393620597305336007),(1165,132503030800430),(1172,623996742093032377854448730280),(1179,936862535234707471),(1184,1918659564040838266886),(1185,32340684347767820887670790),(1187,3416435),(1194,93469629595694),(1196,132505379938511),(1199,129207784136843),(1201,129207784038539),(1203,11806461172968749006865),(1205,1139543212648317098),(1206,96768432914478),(1219,139100838338653),(1223,1085497266461343889),(1228,3416427),(1235,132505916866767),(1239,13577366650333239574575),(1240,132503030833198),(1244,9150670557827942711496),(1246,16711885004),(1252,8634062630277010899082),(1258,16979796113),(1259,8634067138824709456076),(1263,13356005721448725102666),(1266,9298244509318241820880),(1269,114363102093451),(1282,579425459774628592790428836040),(1285,1085488470905446604),(1288,1053969871657287846),(1289,139104395845792),(1312,132505916383377),(1318,416),(1321,9298212941231439978587),(1326,136351656050720),(1327,3758489632),(1337,4381495706021261461097490666356870),(1338,103916265373864),(1339,76473745650166570851860680),(1344,1139543212648169641),(1349,132503232192657),(1357,130305953980587),(1363,14351810109017361276934),(1382,139104597270589),(1384,3506223),(1387,16644243513),(1389,1085496717980852429),(1392,1035945575932190859),(1393,108208011521560239842902054),(1402,139104060399804),(1410,1085484072120484009),(1418,9298244509318241714379),(1421,14765228065),(1429,100616656707630),(1431,1139531664017686696),(1444,113259563843727),(1445,16644489273),(1450,136351656902713),(1453,911161652310523858267926855728),(1457,213308745850927),(1458,14832697501),(1460,222104838873135),(1518,986402131404865678),(1519,1058470171944542378),(1532,1049465171377447046),(1538,129207784546474),(1539,79170139185167),(1540,113259361722383),(1543,76170370389031857075880091),(1571,1135028616763613340),(1574,1080994218401956011),(1595,132505916866772),(1602,1499222),(1604,623996742093032377855321178280),(1605,1139539912234213546),(1610,132505177284623),(1611,1892466),(1613,8634058125027780444298),(1625,13208386729564038815782),(1632,1499250),(1636,12618554794363924963398),(1646,981870491076845706),(1649,927826745054322822),(1657,2039894),(1661,1035948325181448397),(1672,120960776306895),(1678,136905372696736),(1702,7261399777570449922909246547361830),(1716,1121528812259319953),(1718,83568722632727),(1728,119857237680263),(1733,126447528566823),(1735,936862535504150543),(1738,108203104088588605979025455),(1746,136349643120727),(1772,614091105900292572028834799814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2554812 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa9411380450471 0xdbc376853513be 0x1f4c3ec87af11f2 0x1f3c3e287d10226) (w 0x18944cc86d7013e 0xc00b8093149a 0x5e01e81190a02 0x142c10b8525051d)) (q (w 0x83443088f90a6a 0x1f3c48987d90f5e 0x182c3e580830c7a 0x46400b81a102a6) (w 0x1404001861d007a 0xf2c32484ea802f 0x1160de8275007b 0x1140a4803d020d))) (q (q (w 0x72c1c889bd0b0e 0x15a4602828d0532 0xf6280800302a2 0x29dc23783311a21) (w 0x326c19a88c11992 0x11630587cb11c6 0x1740c682e506d1 0x182c3e5804501f2)) (q (w 0x1bec52689470006 0x1fc00b803d0ffe 0x5c01e81c90107 0x43c1c189de8127) (w 0x1f6402e88f906de 0x1f443e681130fa6 0x47c07c87cf0f8a 0x29344cc80830126)))) (q (q (q (w 0x5c01e86250dae 0x5c01e83268107 0x91404240838106 0x251c001808302da) (w 0x20e00b803d149a 0x1afa042c60b0035 0x102c24c8303130e 0x1f3c3e6822311f2)) (q (w 0x11430580f90f96 0x2934382800300fe 0x5c01e87ff0df6 0x1f2a022c0830206) (w 0x24e305807f8ef6 0x29343828003008a 0x20c0818017007a 0xe0c11f805c808b))) (q (q (w 0x23c41b7824901f2 0x1f343e9818d023e 0x44c0d287c50fa2 0x251c382860b0f96) (w 0x40c31286d7149a 0x20c08180450126 0xc01e8a4d0e0a 0x64c001403d802e)) (q (w 0xa022c03d0342 0xb44229405d8c16 0x2792041c151010e 0x2c52043ca0510ee) (w 0x34744d384e90c5e 0x11400b83ed010e 0x17602e803d0006 0x10fc3198a7504b1))))) (q (q (q (q (w 0x303c1d489a7099a 0x301414682810106 0x158c02e81510ad2 0x5c280800307da) (w 0xf6022803d0342 0x11401e82990109 0xc1318003002e 0x12ec0e58028802f)) (q (w 0x13cc27788b9071e 0x1a0a014c13904d2 0x4e415d80290922 0xc02c80168053) (w 0x22bc18e8306807b 0x6243e987d10fb2 0x13bc25784f307b6 0xf414c802b0272))) (q (q (w 0xc00b85010052 0x9c2728780807b 0x11bc24889bd089e 0xc280803d0052) (w 0x5c00386070272 0x1a0c26c8140802f 0xc00b8262804f 0x5e05387e68007)) (q (w 0xa6357819f0f3d 0x1d4c478837d14a5 0x1edc09786ec807b 0x1c1c014803d1032) (w 0xa631286d70ffe 0x564595847f0541 0x5840b5814b19ba 0x311c539403d82a2)))) (q (q (q (w 0x56427580ad0422 0x1bbc1668cdd0242 0xd62022c3ed047a 0x11407a8255029a) (w 0x7b401e81cb0a32 0x71416f825d02c2 0x1404306828d180a 0xc00f804d1982)) (q (w 0x14044b1403d82a2 0x6f413b827105be 0x1160a88003003e 0x13608d811d0011) (w 0x7e0228003003e 0x7c19b85011981 0x7e022803d0006 0x12fc47084190c25))) (q (q (w 0x33ec62681a50226 0xb7c0b682d50c32 0xc66082e90076 0xf6001860d003e) (w 0xba40c282e701c5 0x138416f404585ca 0x56430c804502da 0xf400f80d50296)) (q (w 0xf600182e904b6 0x6bc16f81c902d9 0xb9401e826d042e 0x330400f82e904b6) (w 0x7c0e4403d8006 0x7c07d803c808b 0x106448d8b04807b 0x166470814b034e)))))) (q (q (q (q (q (w 0xd3c2c182070b69 0x5b467d82d500b2 0xec12d82df0c32 0x1661f6800305d2) (w 0x16da02ec6190005 0x1740718bf9040e 0x376400182e9030a 0x8540b6408387da)) (q (w 0x16c2db89b1010b 0xc02c80830a32 0x1834001405987da 0x7c01e805900b7) (w 0x192c32f85cc807b 0x12fc25581e71536 0x72402cc1851392 0x7c27f809d007a))) (q (q (w 0x143ad8cc0810f 0x1740018185010e 0x1d6a043c01f007a 0x5b40cc8729009e) (w 0xf402e808704e2 0x3302027c003003e 0x7c01e800303ba 0x1ba043c1a5009e)) (q (w 0x85c22a4093803e 0x854595809304da 0x3540b2816d05ca 0xc043861b0e76) (w 0x27630c801a8127 0x13c04382710126 0x13e001801f007a 0x13a042c0d50109)))) (q (q (q (w 0xc82027c0030c1a 0x330431e872b00b2 0x69400f803d0006 0x56410182a080b3) (w 0x66418282051236 0x1744e4875b016e 0x61404a80031982 0x2cac102892880bb)) (q (w 0x1741904087812a 0x18f439581a500b2 0xf4001804f1982 0x85c644403d803e) (w 0x59402cc2e504da 0x7c01e8519010a 0x1834001804f0056 0xee4660403d8006))) (q (q (w 0xc57a85950c32 0xf40d68095003e 0x38c10582ea809f 0xba416a86190166) (w 0x61404a801f0006 0x13c01e81ad02ba 0x69431e872b0642 0xc660804f003e)) (q (w 0x1160018cc1008a 0xb542fa82e913ad 0xc08d84bf0fba 0x13e01e81ad003e) (w 0x1cfc027808303b9 0x186466081a5003e 0x8a2027c003008a 0xbe435b8859154e))))) (q (q (q (q (w 0x1f6410687d10f06 0x1f3c3eb87af0f96 0xba413786250dae 0x46408d82d50016) (w 0x1864660802b0516 0x1140278087007a 0x6a005c003003e 0x1864027800b0106)) (q (w 0xc00f80451982 0x9b410b81788017 0xf4005816105ca 0x4fc0af86de8037) (w 0x19c23f829a808b 0x5840a581591656 0x7c005803d008a 0xc660800301aa))) (q (q (w 0xf4028801a808b 0x85c173896c8037 0x1bc005830f04da 0x27400f861b0e76) (w 0xc00f80450036 0x13e3a487a08037 0x11400f801b048a 0x58200dc0031982)) (q (w 0x162022c0d5025a 0x146402281610a32 0x7c005801b0056 0x114c12b401f8006) (w 0x6c00f813f0332 0x16c01e80030016 0x2e04c87d68007 0x6e09c82bb00d9)))) (q (q (q (w 0x152a00fc02100d9 0xf5c291836d0992 0x860bd834d084e 0x6000808f1635) (w 0xb9400082770015 0x610987d302d2 0x325a005c2170b11 0x2842000c0030002)) (q (w 0x109c488815510d6 0xb54133817b069a 0xad201ec1510006 0x14630a80458eb6) (w 0x16605e89c90569 0xf40a28151026d 0x78201ec0950002 0x1f43e2823d089e))) (q (q (w 0xf431286d70c2a 0xf60018001048a 0x5440d1809500f1 0x5440d180950622) (w 0x61401e805100b7 0xc00081a502a2 0x69401e805b00b2 0xf60a88001030a)) (q (w 0x7a028c05b0001 0x3dc0a0401b8036 0x6e0a8801a803f 0x1c0c281a50089) (w 0x14400d805902a2 0x6140a881a5007a 0x6e0018c970002 0x9d201ec2d102b1))))))) (q (q (q (q (q (q (w 0x4c406540458656 0xadc01e40518036 0x1f5c0ef813c807b 0x6c01e816505ca) (w 0x11602286250dae 0x99c4aa82331691 0x1140aa817101e2 0x6c000800300a2)) (q (w 0x3e40d5872e808b 0x59416880cb02b2 0x2d22028c01b008a 0x14406582b30066) (w 0x7a019c0450036 0x99c11980af016a 0x554078847f01ce 0xc02281390066))) (q (q (w 0xc64b801b0002 0x148c21a83d68003 0x6e0bd834d084e 0xf5a00fc9170a45) (w 0x160c00f85af0a2e 0x81c1028bdd070e 0x16d200fc1510006 0x7c1f686e90b06)) (q (w 0x40a885030c2a 0x135c2c1401f8006 0xfb407785b50a2e 0x15428b80c68067) (w 0x7c1f68033040e 0x8d40ac824702d2 0x40a885030006 0x6c16a8145012a)))) (q (q (q (w 0x4001823502b2 0x7e0a88503012a 0x33a019c91b0e01 0x1ef41f9884f00c2) (w 0x2d5452087d90bc2 0xd1a022c4d116ca 0x5ec46080518a76 0x564597814505aa)) (q (w 0x4001861506a2 0x7c0a88503012a 0xeec2cb401f8426 0x6145b28045026a) (w 0x5ec028827b0346 0x5640a282d50fae 0xc00085030066 0x54400f8213012a))) (q (q (w 0x4015801f02de 0x74428e8494803f 0x42dc82d102b2 0x21a2019c01f0006) (w 0x12cc0c840459362 0x1f343ec87490f5e 0x7c0b640559696 0x12b41e5804480b3)) (q (w 0xb44065880702b2 0x1162dc813b02ca 0xb940ac81ab00a9 0x16e401e816505a2) (w 0x1854001403d808a 0xc00f803c808b 0xac000803300b2 0x60018c970002))))) (q (q (q (q (w 0x14343e689d5057d 0xb5408d86150f8a 0x40a885030042 0x12cc3a9401f8006) (w 0xce3d787cd0fb2 0xb54088811b003e 0x18543e587d70042 0x40c0a885030006)) (q (w 0x2c19c401f8002 0x46c16a87d70a1a 0x1fa005c0010006 0x1ffc383800b008a) (w 0x5440008103003e 0x44402180328017 0xc01082d50236 0x181c0a885030206))) (q (q (w 0x1dec08c80d2803f 0x181c00f87ff0e0e 0x54400081030016 0x564393816e8017) (w 0x185400d805106a2 0x46408d82d502f6 0x40d680950006 0x7e00581510a06)) (q (w 0xe6c22e83850c9d 0x6b40c2873f07da 0x7c04a823502b2 0xc00581510a06) (w 0x145c4f240218002 0x3cc144403d8506 0x269c27885fd029a 0x2b401083ed007a)))) (q (q (q (w 0x6c0ac82d50222 0x2540018075046a 0x140c000815d035a 0x6e00f800b02a2) (w 0x18543e586210ef5 0x408180030043 0xac00d801f02a2 0x2e0018c970016)) (q (w 0x8bc2ea851f07b1 0x6e06481d701fe 0x1b4c23780d70f89 0x113c0a6867b1176) (w 0x185405687cb01fa 0x39c0048cdd042e 0x12c07c80f108fe 0x322c0a5806702b2))) (q (q (w 0x134129801b056e 0x2c00080030b0a 0x94c00d82e500aa 0x40018585009a) (w 0x134000401b8016 0x184c22180fc803f 0xe9c2ae814d0c96 0x185425f8293094e)) (q (w 0x90c23f819d0a46 0x46c08c82b7053a 0x94164800102f2 0x5ec4aa80230032) (w 0x6c00f80030016 0x12e0f28126807b 0x12c028c17f04e5 0x5e400f82c9007a)))))) (q (q (q (q (q (w 0x2c00080030232 0x8cc67180e4803f 0x704099403d81e2 0x2c00d803d049e) (w 0x15201ec0030002 0x94c00f804b85ca 0x7fa01ec03d0002 0xf407f80558a3a)) (q (w 0xcdc005800304a6 0xf6000801b003e 0x582028c16b00a1 0x1f2c028832b06ce) (w 0xb246c082570c2a 0xc00f803d000a 0x2200fc00b0002 0x5dc3e4403d8b0a))) (q (q (w 0x255401180711422 0x186c39d800902f6 0x4740bc8217007a 0x2c00080030236) (w 0x4c40334051803e 0xf202cc2b70296 0xca01ec111022a 0xce30a87cb00b2)) (q (w 0xcc3eb822503b5 0x40c0058051007a 0x14401080030002 0x40818003003e) (w 0x15fc13e8158803f 0x36940668c768043 0xbe436d84af08de 0x1d243d78b4b018a)))) (q (q (q (w 0x18543e587c50fb2 0x640ac82110fae 0x26c40108009004a 0x46408d811d02f2) (w 0x2c00f85b90002 0xadc01040258006 0x8402581328043 0x7c01282530b72)) (q (w 0xce00180010016 0xcc06f8ce300a9 0x400d8025066e 0x1f12019c01f0006) (w 0x18c3a786d7041e 0x1f2c0a78161048a 0x7443eb861502b2 0x84019817b1b02))) (q (q (w 0x6c012833709ea 0x2c00f85b90002 0x1614026401b8006 0x4b40ed40218006) (w 0x16b44f58008804b 0x114c0a5827d03ae 0x16142dc82b7004a 0x12c0ed40338006)) (q (w 0x94c00f80330042 0x4001800b0b0a 0x1f643a087ae807b 0xf410b82530f9a) (w 0x16143eb80210066 0xc005801f0002 0x2c18080008043 0xadc0e080248067))))) (q (q (q (q (w 0xc005801f0b72 0x1f2c0768028804b 0x4445a487c5008a 0x4081896d04ae) (w 0x8400d801f0016 0x6e0e080250066 0x640bf805304e5 0x94c12b81cf06be)) (q (w 0xc08c8111022a 0x6c005800105ba 0x7e12982dc8033 0x8c508819d03c5) (w 0x140bd825712aa 0x40018019003e 0xac00d81390016 0x185c0018c970036))) (q (q (w 0x600186090006 0x1f3c3eb86610145 0x14b436788c3115a 0x1f14000861b0c7a) (w 0x1f3c23b87d68007 0x18f443087d30006 0x59a001c0010f8a 0x1a8c1204005848a)) (q (w 0x59200cc1d30017 0x1f1435e801b834a 0x210411082e50f9e 0x7e000863d1186) (w 0x860ea86a305ad 0x1f2200fc01f0fa5 0xa9414840239b1e 0x20408240258492)))) (q (q (q (w 0xfc3cc802103e2 0x23ac10082ab0552 0x58c0518221004a 0x1f4c3e2854d0f9e) (w 0x230c30d873b0d9e 0x429688ad0c7a 0x8341ed89368043 0x8844ef8201066a)) (q (w 0x23e40b186b7135e 0x843e787d10fb2 0x266439d88c30312 0x4526861b0c7a) (w 0x7c3e987c50c0e 0xae41fb40038006 0x9b436782170eda 0xb9428080010c36))) (q (q (w 0x7e001857f0db2 0xb94136800d0645 0x1dd42b583a30db2 0x186c3678635105a) (w 0xb940d28004801b 0x23e40b1800d0522 0x1f5c3e886610e16 0x14b445687cf0f8a)) (q (w 0x1f12002c001003e 0xc002861d01ba 0x173c1b080da800b 0x1b3c3ac81df0bae) (w 0x21543e4401f855a 0x59c0d2831511a2 0x149412282510043 0x22b433785d71116)))))))) (q (q (q (q (q (q (q (w 0x1e0c17282f30eb2 0x186c29682170432 0xce439987a90306 0x1f64330815902c6) (w 0x43e787490fae 0x140400181bf000a 0xa9c14840298f8a 0x1044a0402b8492)) (q (w 0x20b43ba800f0ae6 0x85c0774033862a 0x4419d87130f92 0x149412880331286) (w 0x14bc36585c50056 0x1f6447c81631b2a 0x1f3c3a487d70fa2 0x1d2c456863d10c2))) (q (q (w 0x1f14008c0010a5a 0xa600280030052 0xddc1e180ef0f91 0x69423d856907b6) (w 0x1f3c3898315042e 0xce0df81590a82 0xc9437c82e50035 0x1e0c30d86cf043e)) (q (w 0x325423d401b9ad2 0x56400d8c091516 0x22a40198163037e 0xc01487cf0ffe) (w 0xda00dc0010a02 0x1c4c18a818b0352 0x218464a836a8067 0x1f3c3e880010c7a)))) (q (q (q (w 0x834679403780ca 0x179c0198037806e 0x23e46ca86cb06b6 0x1d2c3e787d10fb2) (w 0x6c31e852d10c2 0x1874002859b0002 0x163e280030052 0x6fc08681930821)) (q (w 0x11a00dc1390a02 0x36422889430e46 0xac2978661052a 0x14b4456863d10c2) (w 0xa60b186b7067a 0x94019806500ed 0x1adc1ad87c90052 0x1f4447c8d9509be))) (q (q (w 0x14b443088ad0036 0x1f143e781630c7a 0x400281390c0e 0x23aa002c0030b36) (w 0x210443d82a90032 0x1f4c0b180198442 0x1b3c002826b0f9e 0x431e88c30c36)) (q (w 0xb4200dc7c50a9a 0x2942e44029834a 0x3c4a18251052e 0x14ac11088eb0e26) (w 0x1f4447c81631b2a 0x230c13587cf0fa6 0x1d2c456863d10c2 0x400d87c50a5a))))) (q (q (q (q (w 0x58c37c401b800a 0x4014c0290057 0xfc42af83d4807b 0x364679403f931e) (w 0x1f2442a8251052e 0x69418a8065007e 0x87c5b1878305a2 0x14135803d042e)) (q (w 0x14b445681630036 0x8201ec0010f9e 0x91412887830a4a 0x53c2eb821716c6) (w 0x1d2452e888b12ce 0xf43eb8b4b00fa 0x58c00d800504d6 0x22b430d87590d9e))) (q (q (w 0x8600087cf0a5a 0xd0c0d282170055 0x1f3c010814b12d6 0x6c00285010002) (w 0xdc35b40218f8a 0x1f3c0b187130fa2 0x6c01080110002 0x86c10c8d4c806f)) (q (w 0x4430e803711f2 0x6c2cd800504d6 0x58c010863d10c2 0x2d2a008c0010f9e) (w 0x59c122829111d2 0x14b4456802b034a 0x250a01bc14b02c6 0xa540238251002a)))) (q (q (q (w 0x244c5a586b71116 0xdc474821b0fa2 0x1f3c0b180110c6a 0x6c002826b02ae) (w 0x4010852d115a 0xa43e740118f8a 0x1600287c50002 0xa5400dc0ed089d)) (q (w 0xc7c2968783115a 0x43e78163043e 0x1400887c5000e 0x178400f40038006) (w 0x1f2c2578a0a800b 0xddc3e688f10936 0xc081856917be 0x1e0a008c50115b6))) (q (q (w 0x85c10f8065007e 0x440d2802b062a 0x1f2008c7cf0002 0x12408c87cb0c16) (w 0x30142b48377072e 0xc4af8315034a 0x1f2430d86cf0a02 0x1f3c56887070022)) (q (w 0x49422f40038002 0x860768d6c803f 0x8414a801f1695 0x1f243e78163041a) (w 0xa441288672803f 0x182c52e8b4b16d2 0x1a4035801f0f96 0x443e48003180e)))))) (q (q (q (q (q (w 0x1c1c43088ad004a 0x2b4431e852d0df6 0x1f1400087cf02c6 0xdbc17b800a8007) (w 0x58c01286670442 0x15343e787d90fa6 0x18f4461861b0d9e 0x4001852d115a)) (q (w 0x6b43df40038f8a 0xde44b5857f0e12 0x6fc30889128017 0x22b401280190fa6) (w 0x18f429686cf1186 0x1f3c0b1854d0c36 0x1f1400185010002 0x171412889428007))) (q (q (w 0xc5401985e10a5e 0xd6c296874b0bce 0x21846ca81630d6e 0x5414a40118c7a) (w 0x22b401980110cc2 0xd6c296874b0bce 0x21846ca81630d6e 0x182c52e40118c7a)) (q (w 0xefc3e5855b03ee 0x19405087c9041a 0x23e4395859b0022 0x1adc19a863d0fb2) (w 0x463e781630fa2 0xddc1df83db0045 0x8844ef89af0e26 0x1adc19a80110fa6)))) (q (q (q (w 0x1f4447c87d902c6 0x1cac30d873b0f9e 0x4600080030c7a 0x2a200cc0470d6d) (w 0x7dc4008a5f031e 0x1c6c6ca874b001e 0x9400c81a90a5a 0x3e31286c302c6)) (q (w 0xa5412880150ce5 0x2da401982ad1116 0x9400782010442 0x6c431286c30d66) (w 0x1c6c6ca835b0032 0x23e40b186b70a5a 0x4431a87cf0fa2 0xe3e280030002))) (q (q (w 0x6a007c0010112 0x244c4b387830c2a 0x430d86cf012e 0x9fa008c00f0006) (w 0x2d2c008860f048a 0x25c304870b05ca 0x4600780030002 0x1f1200ac0890001)) (q (w 0x30c48940118022 0xc00a8011012e 0x86c00240118f8a 0x563048002800b) (w 0x1f5c30d800514b9 0x1f64007859b002a 0x4400185050002 0x1630b80038f8a))))) (q (q (q (q (w 0x8343cc803100bd 0x186429387cb00e6 0x143e7860d0fae 0x400187d30442) (w 0x2a0410a8168801f 0x1f6c34983db05ca 0xae41bb81a5042e 0x4384896b0016)) (q (w 0x91a008c379037e 0x7e400c4015842a 0x1834001401983ee 0x8ec00a8a8a8037) (w 0xde400882b91812 0x43e480030016 0x1428081bf0036 0x4043cc400b801e))) (q (q (w 0x186407683ff0f96 0x2b5a008c21f0f06 0x14d452f87af09a2 0x186c00587d90022) (w 0x1f5c0008003001e 0x12fc4eb400b8036 0x1f3c47c86bf0806 0x1e6406087ca8023)) (q (w 0x1e0c4ea802f097e 0x2c00787d7043e 0x9b200ac0010036 0x442ef8015159a) (w 0x2c00d8005098e 0x1246424011801e 0x2c00180110c5a 0x4600287cf0f92)))) (q (q (q (w 0x3430f81fb1965 0x9fc122813f0f42 0x9b452f82e50bfe 0x3c3ec80110032) (w 0x1f4400d87d70006 0x2c296871b11f2 0x3600287cf0002 0x2ac0b986b50439)) (q (w 0x17843a6804f0d7e 0x23e436b800d0c6a 0x6c3eb800b0c4a 0xa2c00080050f9e) (w 0x46c132400b8006 0x401d800905be 0x3e1c881c6801b 0x694004822b0161))) (q (q (w 0x442082e502c2 0x4fc36f400985be 0x22008c0d504fe 0x14d43ec400985d2) (w 0x1e0c16c87af043e 0x4043cc82cd09a2 0x1f5c30c87cb07da 0x1acc00487d30c1a)) (q (w 0x140400786250c36 0xc0058001000a 0x183400887488013 0x343e6840b0b86) (w 0xb9430c87cb003a 0x1d2c47c87d31082 0x2400287cf0a5a 0x3e001800b0002))))))) (q (q (q (q (q (w 0x5b41668ae100f5 0x35408081ef0f32 0x1f5c3a483ed01a2 0x102c12285c30c1a) (w 0x7400687cd031a 0x266400786190f96 0x186c2968a4d0e96 0x1f4400287cf11f2)) (q (w 0x4001800b0012 0x1a0c045872e8007 0xb0a002c139030e 0x173c3ec85df0136) (w 0x2630d87590e46 0x2e34180310e5d 0xbe42f684b50a79 0x1ebc4ea87d90e92))) (q (q (w 0x1b5c11086830e5e 0x186c3b4873b0c4a 0x363eb80030002 0x14cc33b83dd16b5) (w 0xbcc31c82f708e2 0x1e6417087d90e46 0x1f145a5802d0af6 0x189436b82210272)) (q (w 0x3430d87590e76 0x181c00087d706ca 0x2b5c32e400f8006 0x1692008c7d70f32) (w 0x1a3436e83dd0aea 0x7f422d40158d1e 0x11c4202872309ba 0x1bec34586b5002a)))) (q (q (q (w 0x5630d873b0ffe 0x1f243048617001d 0x2c001400f8fa6 0x143ec8011047a) (w 0x186c3ac800f0086 0x1f12007c0030c0e 0x2c26c860d07d2 0x540a140118002)) (q (w 0x275409187d90e92 0x3ac3c68725001a 0x1f5c009852706ca 0x1cec11087c90022) (w 0x181c00087d30c36 0x3600787cf0006 0x3843eb835707c5 0x10c00287d90e92))) (q (q (w 0x1da400787cf001a 0x1f4c30d873b0eb2 0x22002c0030c0e 0x13443eb8ad71b4a) (w 0x4e4002800b083e 0x3304001c0030c0e 0x260018262800b 0x325a005c00310ad)) (q (w 0xe5402b400d8006 0xc26a8141057a 0x4610c8038801f 0x1f6400180010d2e) (w 0x460088a5e8027 0x1f3c0b183c50025 0x1f3a009c7990f8a 0x98c3eb8c97006a))))) (q (q (q (q (w 0x33043e480030016 0x362c14a40158006 0x1b4c4658845002e 0x2d54227887b0d9e) (w 0x400580090fa6 0x5e00680031982 0x26e404684d30299 0x10dc1f68a13134e)) (q (w 0x5c2bf800b0c56 0xbd200cc015001a 0x1f3c3eb81011196 0x6e44ac87990f8a) (w 0x13fc00080170f96 0x54660800d0032 0x42c004800b0006 0xc66080090016))) (q (q (w 0x2c0c4800e8017 0x2d5400680128017 0xc66080010012 0x24417a400b8016) (w 0x1f5c3cc8c970f9e 0x2c30387c5004e 0x2e0018cc10002 0x1e0c10f800914b9)) (q (w 0x36000800b13aa 0x1f6400882631695 0x325c3e78163001a 0x330400180010f8a) (w 0x8f4571400d8006 0x58c11085271012 0x1f645a587d30fae 0xb840048c970f9e)))) (q (w 0x135400287c509a2 0x40068139000e 0xb0006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h55 h61 h79 h95 h96 h112 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2554812 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4110,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1154 u55 55),Z2060,(R Z3015 u114 114)⟩,⟨Z362,(R u82 Z1328 82),(R u112 Z2254 112),Z3339⟩,⟨Z617,Z1535,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3732⟩,⟨(R Z967 u81 81),Z1868,Z2782,Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1191 32),(R Z2114 u97 97),Z3091⟩,⟨Z406,(R Z1388 u95 95),Z2309,Z3505⟩,⟨(R Z666 u79 79),(R u32 Z1628 32),(R u123 Z2640 123),Z3792⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),(R Z2880 u55 55),Z3929⟩⟩,⟨⟨(R u1 Z207 1),(R Z1233 u96 96),(R u98 Z2161 98),(R Z3201 u61 61)⟩,⟨Z459,Z1440,(R u112 Z2359 112),Z3577⟩,⟨(R u32 Z794 32),Z1778,Z2691,Z3829⟩,⟨Z1063,(R Z1979 u55 55),Z2932,Z3960⟩⟩,⟨⟨(R Z296 u66 66),Z1273,Z2198,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z546,(R Z1498 u125 125),(R (R Z2404 u15 15) u48 48),Z3639⟩,⟨Z934,(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),Z3862⟩,⟨(R u82 Z1108 82),Z2021,Z2966,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4119,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1161,Z2074,(R u127 (R u123 Z3049 123) 127)⟩,⟨Z384,Z1337,(R u112 Z2261 112),Z3445⟩,⟨Z627,(R Z1547 u96 96),Z2604,Z3745⟩,⟨(R u18 Z981 18),Z1881,Z2793,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1199 32),(R u34 Z2122 34),(R Z3096 u59 59)⟩,⟨(R u1 Z424 1),(R u32 Z1399 32),(R (R Z2325 u111 111) u125 125),Z3536⟩,⟨Z703,(R u32 Z1632 32),Z2653,Z3805⟩,⟨Z1027,(R u34 Z1917 34),Z2897,Z3937⟩⟩,⟨⟨(R u65 Z227 65),Z1239,Z2171,Z3223⟩,⟨Z497,(R Z1469 u61 61),Z2365,Z3593⟩,⟨(R u112 Z818 112),Z1789,(R Z2697 u114 114),Z3835⟩,⟨(R Z1070 u81 81),Z1985,(R (R Z2938 u59 59) u61 61),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨Z316,(R Z1286 u81 81),(R u123 Z2212 123),Z3317⟩,⟨(R Z564 u79 79),(R u32 Z1502 32),(R u112 Z2479 112),Z3680⟩,⟨(R Z940 u17 17),(R u98 Z1829 98),(R (R Z2752 u119 119) u125 125),Z3873⟩,⟨(R u82 Z1115 82),(R u112 Z2042 112),Z2977,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4127,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2089 u33 33),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z396,(R Z1363 u59 59),(R u112 Z2268 112),Z3488⟩,⟨Z650,(R u63 (R u32 Z1562 32) 63),(R (R Z2620 u55 55) u59 59),Z3765⟩,⟨(R u82 Z997 82),Z1894,(R Z2800 u114 114),Z3914⟩⟩,⟨⟨⟨Z176,Z4164,Z176,Z176⟩,Z1212,(R u98 Z2145 98),Z3111⟩,⟨(R u65 Z441 65),Z1404,Z2335,Z3542⟩,⟨Z719,(R u98 Z1739 98),Z2664,Z3810⟩,⟨Z1039,(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128),Z3945⟩⟩,⟨⟨(R u65 Z237 65),Z1251,Z2179,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z509 u66 66),Z1478,(R u112 Z2370 112),Z3615⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1794 u97 97),Z2710,Z3847⟩,⟨(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),Z2947,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨Z332,(R u18 Z1297 18),Z2226,Z3324⟩,⟨Z590,Z1510,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3697⟩,⟨Z950,(R u98 Z1839 98),Z2757,Z3879⟩,⟨Z1126,Z2047,Z2992,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1184 32),Z2097,(R u127 (R u123 Z3063 123) 127)⟩,⟨Z402,(R u123 Z1371 123),(R Z2299 u61 61),Z3495⟩,⟨Z654,(R u32 Z1617 32),(R u123 Z2629 123),Z3786⟩,⟨(R u82 Z1007 82),(R Z1901 u97 97),(R Z2805 u114 114),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨(R Z193 u66 66),Z1224,(R u98 Z2154 98),Z3195⟩,⟨(R u65 Z449 65),Z1423,(R Z2351 u48 48),Z3560⟩,⟨Z777,Z1763,Z2678,Z3823⟩,⟨(R Z1048 u17 17),(R u98 Z1948 98),(R Z2911 u128 128),Z3955⟩⟩,⟨⟨Z276,Z1262,(R Z2191 u59 59),(R u63 Z3246 63)⟩,⟨Z528,(R Z1494 u95 95),Z2380,Z3620⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R u123 Z2954 123),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z345,(R u82 Z1319 82),Z2243,Z3331⟩,⟨Z613,(R u32 Z1516 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3721⟩,⟨Z961,Z1854,(R Z2776 u50 50),Z3883⟩,⟨Z1135,(R u112 Z2054 112),Z3004,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4112,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1155 u55 55),Z2064,(R Z3016 u114 114)⟩,⟨Z363,(R u82 Z1329 82),(R u112 Z2255 112),Z3341⟩,⟨Z618,Z1536,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3733⟩,⟨Z970,Z1872,Z2783,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1192,(R Z2115 u97 97),(R Z3092 u59 59)⟩,⟨(R u1 Z420 1),Z1394,Z2311,Z3517⟩,⟨Z671,(R u32 Z1629 32),(R Z2643 u119 119),Z3800⟩,⟨Z1021,(R u34 Z1911 34),(R Z2881 u55 55),Z3930⟩⟩,⟨⟨(R u1 Z211 1),(R Z1234 u96 96),(R u98 Z2163 98),Z3220⟩,⟨Z486,(R Z1446 u96 96),Z2361,Z3579⟩,⟨(R (R Z799 u15 15) u48 48),Z1779,Z2692,Z3830⟩,⟨Z1064,(R Z1982 u55 55),(R (R Z2933 u59 59) u61 61),(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨(R Z298 u66 66),Z1274,(R u123 Z2199 123),(R u63 Z3269 63)⟩,⟨Z547,(R (R Z1499 u95 95) u125 125),(R u112 Z2472 112),Z3641⟩,⟨Z935,(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),Z3864⟩,⟨(R u82 Z1109 82),(R Z2033 u48 48),Z2968,Z4044⟩⟩⟩,⟨⟨⟨⟨Z88,Z4120,Z88,Z88⟩,Z1167,Z2076,(R u127 (R u123 Z3050 123) 127)⟩,⟨Z386,Z1341,(R u112 Z2262 112),Z3469⟩,⟨Z628,(R Z1552 u96 96),(R (R Z2615 u55 55) u59 59),Z3755⟩,⟨(R u18 Z983 18),Z1886,Z2794,Z3907⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,(R u32 Z1200 32),(R u34 Z2125 34),(R u123 Z3099 123)⟩,⟨(R u1 Z426 1),(R u32 Z1400 32),(R (R Z2326 u111 111) u125 125),Z3538⟩,⟨Z713,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2654,Z3806⟩,⟨Z1032,(R u34 Z1922 34),Z2898,Z3938⟩⟩,⟨⟨(R u65 Z231 65),Z1245,Z2174,(R (R Z3224 u125 125) u128 128)⟩,⟨Z498,(R Z1470 u61 61),(R u112 Z2367 112),Z3596⟩,⟨(R u112 Z821 112),Z1790,(R Z2699 u114 114),Z3837⟩,⟨(R Z1072 u81 81),Z1988,(R u123 Z2940 123),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z319,Z1288,(R u123 Z2216 123),Z3318⟩,⟨Z565,(R u32 Z1503 32),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3684⟩,⟨(R Z941 u17 17),(R u98 Z1836 98),Z2753,Z3874⟩,⟨(R u82 Z1119 82),Z2043,Z2978,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1180 u95 95) u119 119),Z2091,(R u127 (R u123 Z3057 123) 127)⟩,⟨Z399,(R Z1364 u59 59),Z2273,Z3489⟩,⟨Z651,(R u63 Z1566 63),(R u123 Z2622 123),Z3773⟩,⟨(R u82 Z998 82),Z1898,(R Z2801 u114 114),Z3915⟩⟩,⟨⟨⟨Z184,Z4165,Z184,Z184⟩,Z1214,(R u98 Z2148 98),(R Z3123 u128 128)⟩,⟨(R u65 Z443 65),(R u32 Z1407 32),Z2339,Z3543⟩,⟨Z720,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2665,Z3813⟩,⟨Z1043,(R u98 Z1938 98),(R (R Z2907 u119 119) u128 128),Z3949⟩⟩,⟨⟨(R u65 Z238 65),Z1254,Z2181,(R Z3228 u125 125)⟩,⟨(R Z510 u66 66),Z1479,(R u112 Z2371 112),Z3616⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),Z2719,Z3848⟩,⟨(R u18 Z1081 18),(R Z2006 u111 111),Z2948,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z333,(R u18 Z1299 18),Z2231,Z3325⟩,⟨Z610,(R u32 Z1513 32),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3716⟩,⟨Z951,(R u98 Z1840 98),Z2762,Z3880⟩,⟨Z1129,(R u112 Z2051 112),Z2997,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1187 32),Z2103,(R u123 Z3068 123)⟩,⟨Z403,(R u123 Z1376 123),(R Z2300 u61 61),Z3496⟩,⟨Z663,(R u32 Z1618 32),Z2630,Z3787⟩,⟨(R u82 Z1008 82),(R Z1903 u97 97),Z2859,Z3923⟩⟩,⟨⟨Z194,Z1227,(R u98 Z2157 98),(R Z3198 u61 61)⟩,⟨(R u65 Z450 65),Z1424,(R u112 Z2356 112),Z3572⟩,⟨Z788,Z1765,Z2679,Z3826⟩,⟨Z1051,(R u98 Z1950 98),Z2912,Z3956⟩⟩,⟨⟨Z287,Z1267,(R Z2193 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z532,(R (R Z1495 u95 95) u125 125),(R u63 Z2394 63),Z3632⟩,⟨Z917,(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3859⟩,⟨(R u18 Z1094 18),Z2011,Z2958,Z4030⟩⟩,⟨⟨(R Z347 u79 79),(R u82 Z1322 82),(R Z2245 u48 48),Z3333⟩,⟨Z614,Z1532,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3722⟩,⟨Z962,Z1855,(R Z2778 u50 50),Z3884⟩,⟨Z1141,(R u112 Z2055 112),Z3010,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4113,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1156,Z2067,(R Z3017 u114 114)⟩,⟨Z373,(R u82 Z1331 82),(R u112 Z2256 112),Z3397⟩,⟨Z624,Z1545,Z2594,Z3735⟩,⟨(R u18 Z971 18),(R Z1874 u33 33),Z2787,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1196 32),Z2117,(R Z3093 u59 59)⟩,⟨(R u1 Z421 1),(R u32 Z1395 32),Z2320,Z3521⟩,⟨Z700,(R u32 Z1630 32),Z2647,Z3801⟩,⟨Z1023,(R u34 Z1912 34),(R Z2883 u55 55),Z3934⟩⟩,⟨⟨(R u1 Z213 1),Z1235,Z2166,Z3221⟩,⟨Z488,Z1447,Z2362,Z3589⟩,⟨Z814,Z1781,(R Z2694 u114 114),Z3832⟩,⟨Z1065,(R Z1983 u55 55),(R (R Z2934 u59 59) u61 61),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z300,Z1280,(R u123 Z2204 123),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z558,Z1500,(R u112 Z2474 112),Z3665⟩,⟨Z937,(R u98 Z1827 98),(R Z2749 u119 119),Z3866⟩,⟨(R u82 Z1113 82),(R u112 Z2039 112),Z2969,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4121,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1176 u95 95),Z2080,(R u127 (R u123 Z3051 123) 127)⟩,⟨Z387,Z1343,(R u112 Z2266 112),Z3471⟩,⟨Z638,(R u63 (R u32 Z1557 32) 63),(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u18 Z984 18),Z1892,Z2795,Z3912⟩⟩,⟨⟨⟨Z141,Z4162,Z141,Z141⟩,(R u32 Z1202 32),(R u34 Z2128 34),(R u123 Z3100 123)⟩,⟨(R u65 Z437 65),(R u32 Z1401 32),(R (R Z2328 u111 111) u125 125),Z3539⟩,⟨Z717,(R u98 Z1735 98),Z2655,Z3808⟩,⟨Z1037,(R u98 Z1932 98),Z2901,Z3939⟩⟩,⟨⟨(R u65 Z232 65),Z1247,Z2175,(R (R Z3225 u125 125) u128 128)⟩,⟨Z501,(R Z1471 u61 61),(R u112 Z2368 112),Z3613⟩,⟨(R (R Z824 u79 79) u96 96),Z1791,Z2700,Z3839⟩,⟨(R Z1074 u81 81),Z1991,(R u123 Z2941 123),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z329,(R u18 Z1290 18),(R Z2218 u111 111),Z3319⟩,⟨Z572,(R u32 Z1504 32),(R u112 (R Z2483 u111 111) 112),Z3686⟩,⟨Z948,(R u98 Z1837 98),Z2755,Z3875⟩,⟨(R u82 Z1120 82),(R u112 Z2045 112),(R Z2989 u50 50),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4129,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1181 u95 95) u119 119),Z2094,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z400,(R Z1366 u59 59),Z2276,Z3491⟩,⟨Z652,(R u63 Z1571 63),Z2624,Z3774⟩,⟨(R u82 Z999 82),(R Z1899 u97 97),(R Z2802 u114 114),Z3916⟩⟩,⟨⟨⟨Z185,Z4166,Z185,Z185⟩,Z1215,(R u98 Z2151 98),Z3177⟩,⟨(R u65 Z446 65),(R u32 Z1412 32),Z2348,Z3553⟩,⟨Z722,Z1746,(R Z2670 u50 50),Z3816⟩,⟨(R Z1044 u17 17),(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z3950⟩⟩,⟨⟨(R u65 Z239 65),(R Z1256 u17 17),Z2183,(R u63 Z3235 63)⟩,⟨Z512,Z1481,Z2374,Z3617⟩,⟨(R u82 Z907 82),(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),(R u123 Z2952 123),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z336,(R u18 Z1303 18),Z2233,Z3327⟩,⟨Z611,(R u32 Z1514 32),Z2488,Z3718⟩,⟨Z953,(R u98 Z1841 98),Z2767,Z3881⟩,⟨Z1130,(R u112 Z2052 112),Z3001,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,Z2109,Z3071⟩,⟨Z404,(R u123 Z1382 123),(R Z2302 u61 61),Z3498⟩,⟨Z664,(R u32 Z1620 32),(R u123 Z2635 123),Z3789⟩,⟨(R u82 Z1009 82),(R Z1904 u97 97),Z2871,Z3924⟩⟩,⟨⟨(R u1 Z205 1),(R Z1229 u96 96),(R u98 Z2158 98),(R Z3199 u61 61)⟩,⟨(R u65 Z452 65),Z1428,(R u112 Z2357 112),Z3574⟩,⟨(R u32 Z789 32),Z1766,Z2680,Z3827⟩,⟨Z1053,Z1958,Z2921,Z3957⟩⟩,⟨⟨Z288,Z1268,(R Z2195 u59 59),(R u63 Z3265 63)⟩,⟨Z541,(R (R Z1496 u95 95) u125 125),(R u63 Z2396 63),Z3635⟩,⟨Z922,(R u34 Z1810 34),Z2732,Z3860⟩,⟨(R u82 Z1103 82),Z2014,(R Z2963 u125 125),Z4031⟩⟩,⟨⟨(R Z348 u79 79),(R u82 Z1323 82),(R u112 Z2250 112),Z3335⟩,⟨Z615,Z1533,Z2525,Z3724⟩,⟨(R Z964 u81 81),Z1866,(R Z2779 u50 50),Z3885⟩,⟨(R Z1151 u55 55),Z2056,(R Z3012 u114 114),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1158,Z2070,(R u127 (R u123 Z3045 123) 127)⟩,⟨Z379,(R u82 Z1332 82),Z2258,Z3432⟩,⟨Z626,Z1546,Z2598,Z3739⟩,⟨(R u18 Z972 18),Z1880,Z2788,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1197 32),(R u34 Z2119 34),(R Z3094 u59 59)⟩,⟨(R u1 Z423 1),Z1398,(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨Z701,(R u32 Z1631 32),Z2652,Z3803⟩,⟨Z1025,(R u34 Z1916 34),(R Z2884 u55 55),Z3936⟩⟩,⟨⟨(R u65 Z225 65),Z1236,Z2170,Z3222⟩,⟨Z489,Z1452,Z2363,Z3591⟩,⟨(R u112 Z816 112),Z1782,(R Z2695 u114 114),Z3833⟩,⟨Z1069,(R Z1984 u55 55),(R (R Z2935 u59 59) u61 61),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z310,(R Z1285 u81 81),(R u123 Z2210 123),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R Z559 u79 79),(R u32 Z1501 32),(R u112 Z2476 112),Z3670⟩,⟨(R Z938 u17 17),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3868⟩,⟨(R u82 Z1114 82),Z2040,Z2972,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4123,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1177 u95 95) u119 119),Z2083,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z391,Z1344,(R u112 Z2267 112),Z3475⟩,⟨(R Z640 u15 15),(R u63 (R u32 Z1560 32) 63),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R u18 Z985 18),Z1893,Z2799,Z3913⟩⟩,⟨⟨⟨Z172,Z4163,Z172,Z172⟩,Z1211,(R u34 Z2134 34),(R u123 Z3105 123)⟩,⟨(R u65 Z440 65),Z1403,Z2329,Z3540⟩,⟨Z718,(R u98 Z1736 98),Z2656,Z3809⟩,⟨Z1038,(R u98 Z1936 98),Z2904,(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z233 65),Z1248,Z2177,(R (R Z3226 u125 125) u128 128)⟩,⟨Z504,(R Z1473 u61 61),(R u112 Z2369 112),Z3614⟩,⟨(R u18 Z890 18),(R Z1793 u97 97),Z2707,Z3841⟩,⟨Z1076,Z1997,(R u123 Z2942 123),(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨Z330,(R u18 Z1293 18),Z2223,Z3321⟩,⟨Z588,Z1507,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3691⟩,⟨Z949,(R u98 Z1838 98),Z2756,Z3876⟩,⟨(R u82 Z1121 82),(R u112 Z2046 112),(R Z2991 u50 50),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2096,(R u127 (R u123 Z3062 123) 127)⟩,⟨Z401,(R Z1367 u59 59),(R Z2297 u61 61),Z3493⟩,⟨Z653,(R u32 Z1611 32),(R u123 Z2628 123),Z3784⟩,⟨(R u82 Z1000 82),(R Z1900 u97 97),(R Z2804 u114 114),Z3917⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4167,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1218,(R u98 Z2152 98),Z3194⟩,⟨(R u65 Z447 65),(R u32 Z1413 32),Z2349,Z3559⟩,⟨Z723,Z1754,(R Z2673 u50 50),Z3817⟩,⟨(R Z1046 u17 17),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z3951⟩⟩,⟨⟨Z275,(R Z1260 u17 17),Z2185,(R u63 Z3236 63)⟩,⟨Z522,Z1490,Z2375,Z3619⟩,⟨(R u82 Z910 82),Z1799,(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R u123 Z2953 123),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z342,(R u82 Z1316 82),Z2239,Z3328⟩,⟨Z612,(R u32 Z1515 32),Z2499,Z3719⟩,⟨Z960,Z1852,Z2768,Z3882⟩,⟨Z1132,Z2053,Z3003,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1190 32),(R Z2112 u97 97),Z3086⟩,⟨Z405,(R u123 Z1387 123),Z2307,Z3500⟩,⟨(R Z665 u79 79),(R u32 Z1623 32),Z2636,Z3791⟩,⟨(R u82 Z1010 82),(R u34 Z1906 34),Z2872,Z3928⟩⟩,⟨⟨(R u1 Z206 1),(R Z1232 u96 96),(R u98 Z2160 98),(R Z3200 u61 61)⟩,⟨Z455,Z1436,(R u112 Z2358 112),Z3575⟩,⟨(R u32 Z791 32),Z1777,Z2690,Z3828⟩,⟨Z1058,Z1971,Z2922,Z3959⟩⟩,⟨⟨Z289,Z1271,(R Z2196 u59 59),(R u63 Z3266 63)⟩,⟨Z542,(R (R Z1497 u95 95) u125 125),(R u63 Z2399 63),Z3637⟩,⟨Z926,(R u34 Z1811 34),Z2736,Z3861⟩,⟨(R u82 Z1107 82),Z2017,Z2965,Z4034⟩⟩,⟨⟨Z353,(R u82 Z1325 82),Z2253,Z3337⟩,⟨Z616,Z1534,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3729⟩,⟨(R Z966 u81 81),Z1867,Z2781,Z3886⟩,⟨(R Z1153 u55 55),(R u112 Z2057 112),(R Z3013 u114 114),Z4109⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
