import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2259379 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138554572243056) (lf 90119) (lf 90119)) (lf 2886000655) (lf 5973385299) (lf 1117027414004367540)) (node (lf 1140973579) (lf 12416622745) (lf 68725987057755) (lf 3244321)) (node (lf 117657878806662) (lf 963883583378350214) (lf 57731273252903) (lf 3473755)) (node (lf 10805813393) (lf 113813078204559) (lf 132507057873101) (lf 3506559))) (node (node (lf 11208351879) (lf 11879653521) (lf 48934106488855) (lf 2072701)) (node (lf 44533509398543) (lf 4094009373) (lf 121510733455517) (lf 3309873)) (node (lf 720660063086346376) (lf 50033081294923) (lf 62129454243913) (lf 3424615)) (node (lf 843815) (lf 53331750363153) (lf 13577380161132188991536) (lf 1277980))) (node (node (lf 900812294652502150) (lf 3825639475) (lf 66526963769431) (lf 1139544861982818492)) (node (lf 3422773267) (lf 1515697) (lf 6510338135) (lf 3522875)) (node (lf 119857237680266) (lf 120410416439435) (lf 136904835670185) (lf 3375473)) (node (lf 15637749927) (lf 132505178546321) (lf 1666395641519816754) (lf 1982578))) (node (node (lf 13624500363) (lf 16443154581) (lf 12765570287955625001034) (lf 3416479)) (node (lf 99516339626131) (lf 56630687948871) (lf 15101296848) (lf 3342667)) (node (lf 121508719730837) (lf 13758980237) (lf 1062978719843958954) (lf 3424633)) (node (lf 15704875146) (lf 12470512451469814947858) (lf 68727597867061) (lf 131956025983066)))) (node (node (node (lf 1204359) (lf 166029074677774) (lf 7852499029) (lf 66528306077785)) (node (lf 5301723147) (lf 16711622825) (lf 53332555767837) (lf 3227941)) (node (lf 48929945346057) (lf 5973286983) (lf 1612345848116068390) (lf 3318163)) (node (lf 123705863905425) (lf 114363102445710) (lf 139104396091597) (lf 119856431841296))) (node (node (lf 13356032135) (lf 1080961228892078224) (lf 12617996333166656798742) (lf 68726792364093)) (node (lf 88520417992841) (lf 11658900734476825231388) (lf 139103322218709) (lf 3424567)) (node (lf 828750302635262088) (lf 58829174300683) (lf 66528037642313) (lf 3309929)) (node (lf 126455112851590) (lf 114912858316945) (lf 132507057856689) (lf 126454307012636))) (node (node (lf 2885902347) (lf 7852204085) (lf 66526963769429) (lf 8658067569)) (node (lf 10403094675) (lf 103366442483872) (lf 6376054863) (lf 3178821)) (node (lf 51129505521691) (lf 1053955576194228362) (lf 1117024664621220008) (lf 3482023)) (node (lf 15637881001) (lf 8855446076609906966672) (lf 134706483585203) (lf 123159127523406))) (node (node (lf 86321394720907) (lf 3422871575) (lf 121510733439179) (lf 3547567)) (node (lf 954862087519248530) (lf 12027664488512367419398) (lf 15101198496) (lf 3490127)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 1941613) (lf 3187075)) (node (lf 7315365933) (lf 118211795902611) (lf 139104933028083) (lf 128657893703776)))) (node (node (node (lf 2617368583) (lf 3288670225) (lf 16443482325) (lf 13872528070710125068344)) (node (lf 113809185431687) (lf 3422904347) (lf 68725718556701) (lf 3457325)) (node (lf 84628054252200188107210760) (lf 14027399367) (lf 127558852821190) (lf 3473761)) (node (lf 1417385) (lf 62127843434573) (lf 1080994218401956012) (lf 136349106503696))) (node (node (lf 84122371432583) (lf 63225475784723) (lf 118211594469526) (lf 14020102025498287898684)) (node (lf 7674566190327676371080) (lf 16980091053) (lf 139103322218653) (lf 3211577)) (node (lf 6107144219) (lf 12175328519691929477130) (lf 132506789404873) (lf 3457387)) (node (lf 3825606697) (lf 132506252353743) (lf 132506990739632) (lf 138548935098396))) (node (node (lf 10403029131) (lf 12685058227) (lf 53332287234073) (lf 8657969249)) (node (lf 12013723795) (lf 1679561) (lf 53332555735073) (lf 3293509)) (node (lf 51131384602653) (lf 6241755211) (lf 1630362445917470762) (lf 3424627)) (node (lf 368683) (lf 50033618231379) (lf 134156727763122) (lf 136353267253326))) (node (node (lf 112710479093899) (lf 170427658059798) (lf 120960977617098) (lf 3490065)) (node (lf 5838659603) (lf 113812943986823) (lf 194621209362531) (lf 3359063)) (node (lf 18143888220177) (lf 1695823) (lf 68726792478765) (lf 3416479)) (node (lf 11611234445) (lf 133605361377491) (lf 139104664576181) (lf 128658296356966)))) (node (node (node (lf 10134560903) (lf 62125695639569) (lf 52232775721043) (lf 136905574121656)) (node (lf 113259295359110) (lf 172626681348122) (lf 123709890977997) (lf 3457327)) (node (lf 101715094462601) (lf 14027399305) (lf 127558852591782) (lf 3309923)) (node (lf 1368103) (lf 62127843434513) (lf 70926084186217) (lf 119856968712216))) (node (node (lf 110511187435657) (lf 12081062034) (lf 118211594469526) (lf 139104597410012)) (node (lf 7674638256168252833928) (lf 1135011022027194524) (lf 8265136760400524181660) (lf 3391803)) (node (lf 120407060603027) (lf 129207314784459) (lf 128108608430249) (lf 3244397)) (node (lf 89464347826477860678582280) (lf 123709085556881) (lf 1990771) (lf 1835104))) (node (node (lf 11476787339) (lf 12416622741) (lf 1794139) (lf 3227907)) (node (lf 14161436819) (lf 1630279) (lf 106390194929471084095471648) (lf 3162443)) (node (lf 103914386186381) (lf 7315628109) (lf 130307900334251) (lf 3342709)) (node (lf 7181000715) (lf 63228026216531) (lf 68727597867123) (lf 136353804124246))) (node (node (lf 918820095555379338) (lf 3825541145) (lf 120410617757850) (lf 3490073)) (node (lf 118207768879239) (lf 127008023109831) (lf 16242229475) (lf 3539287)) (node (lf 1297054836503805968) (lf 12322848423588720590862) (lf 13429734148749316948012) (lf 3383707)) (node (lf 15906349229) (lf 981902380739747986) (lf 136905641074869) (lf 131957099724906))))) (node (node (node (node (node (lf 155659) (lf 138555109113976) (lf 155659) (lf 155659)) (lf 166029477363750) (lf 7852433491) (lf 1135041812513849524)) (node (lf 1140973575) (lf 16711622837) (lf 53332555816989) (lf 3293473)) (node (lf 1253401) (lf 1035941177416278150) (lf 56631493189671) (lf 3490139)) (node (lf 123705863938193) (lf 114363102478534) (lf 132507057873069) (lf 3539327))) (node (node (lf 13355835527) (lf 16174686377) (lf 52232641470487) (lf 68727329366109)) (node (lf 44533509529617) (lf 8389107757) (lf 139103053766861) (lf 3391797)) (node (lf 828750302635278484) (lf 58829174317131) (lf 62129454243881) (lf 3457383)) (node (lf 6912532487) (lf 62128917192721) (lf 13577380161132188794928) (lf 113260167282716))) (node (node (lf 1138699) (lf 4094074931) (lf 53332287348761) (lf 1056863)) (node (lf 5570256915) (lf 1515681) (lf 6510338127) (lf 3244349)) (node (lf 119857170497674) (lf 129206509461643) (lf 1117024664621465768) (lf 3408241)) (node (lf 12416589993) (lf 132506252353681) (lf 1666395641519685682) (lf 2031736))) (node (node (lf 7453250302387237781643) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3449251)) (node (lf 99516339658901) (lf 47834057990151) (lf 123709823778976) (lf 3359055)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 129758144315562) (lf 3449251)) (node (lf 3288703019) (lf 12470512453668838203410) (lf 13724918087124272185396) (lf 136354072559706)))) (node (node (node (lf 1204363) (lf 1450033) (lf 14832804051) (lf 66528305946681)) (node (lf 5301723143) (lf 16711622809) (lf 68725987057741) (lf 3309861)) (node (lf 48932092846103) (lf 7047028807) (lf 1612345298024710182) (lf 3375457)) (node (lf 15100813465) (lf 113813011087502) (lf 139104396091565) (lf 123154966773776))) (node (node (lf 13745036271623) (lf 1466419) (lf 12617996332616565440534) (lf 14020102025498824900700)) (node (lf 97317584773263) (lf 12685058205) (lf 123709890928797) (lf 3473719)) (node (lf 1269787) (lf 58829979607051) (lf 66528037642281) (lf 3359083)) (node (lf 15436406918) (lf 123709085573321) (lf 132507057660081) (lf 128653330300956))) (node (node (lf 5033385995) (lf 7852236853) (lf 53332287332377) (lf 8658067553)) (node (lf 12013707411) (lf 630857) (lf 1843297) (lf 3195205)) (node (lf 51129237069845) (lf 1053962173263995018) (lf 1925227) (lf 3539313)) (node (lf 15637749897) (lf 8855446076609906933904) (lf 133605898215603) (lf 126457662455886))) (node (node (lf 95117487743115) (lf 170428060811302) (lf 121510733439131) (lf 3383707)) (node (lf 1237015) (lf 12027736550504451858438) (lf 1859683) (lf 3539279)) (node (lf 8117414155484147122316) (lf 14832738445) (lf 68727060930667) (lf 3219847)) (node (lf 90673421238059478307651596) (lf 133605361361107) (lf 136905641320661) (lf 131956428636256)))) (node (node (node (lf 4764852231) (lf 7583703081) (lf 14832803989) (lf 13872528070709319761976)) (node (lf 79174434898054) (lf 172627352502314) (lf 68725718491165) (lf 3359023)) (node (lf 84122774184073) (lf 15638012103) (lf 127558852821158) (lf 3490145)) (node (lf 1482921) (lf 53331750412361) (lf 1135037413930401964) (lf 138548129792016))) (node (node (lf 92919001325703) (lf 417811) (lf 14430126230) (lf 139104664527069)) (node (lf 7674638247921714299016) (lf 16980091037) (lf 139103053717661) (lf 3277113)) (node (lf 6107127827) (lf 120410416455883) (lf 132506789404841) (lf 3506539)) (node (lf 7046832169) (lf 123709085573265) (lf 132506990543024) (lf 1687630))) (node (node (lf 11476770955) (lf 12148170901) (lf 66526963769369) (lf 3162371)) (node (lf 14161207443) (lf 1745097) (lf 53332287299617) (lf 3342661)) (node (lf 51131384569877) (lf 7315497035) (lf 1630362445917274154) (lf 3539315)) (node (lf 7181017131) (lf 63227757764691) (lf 1099011914909499570) (lf 138552290541646))) (node (node (lf 95118293082253) (lf 1515577) (lf 990912328639266970) (lf 3522833)) (node (lf 5838659591) (lf 127008023060679) (lf 194621209395299) (lf 3408215)) (node (lf 53328528777241) (lf 44535523139655) (lf 68727060930637) (lf 3441021)) (node (lf 15906218155) (lf 120410953375891) (lf 134706483601589) (lf 131956831289446)))) (node (node (node (lf 11208302727) (lf 11216124826914660876304) (lf 48934106587207) (lf 16712106168)) (node (lf 1187857) (lf 1548349) (lf 139103322218715) (lf 3506479)) (node (lf 101715094446217) (lf 15638012041) (lf 127008761233574) (lf 3342691)) (node (lf 335911) (lf 62128917192781) (lf 62129722695729) (lf 123155503644696))) (node (node (lf 110512261243017) (lf 16241819827) (lf 53332287348821) (lf 139104597409980)) (node (lf 1204243) (lf 1548473) (lf 9298154428528259072156) (lf 3440955)) (node (lf 120407060603019) (lf 120410282221707) (lf 136905372803273) (lf 3309933)) (node (lf 11879653543) (lf 132505178579089) (lf 64329148424243) (lf 1884262))) (node (node (lf 13624270987) (lf 16443187381) (lf 51133398278219) (lf 3293443)) (node (lf 29139004497941) (lf 47834058006599) (lf 106390194929471083827036192) (lf 3195211)) (node (lf 121508719730843) (lf 14027432139) (lf 130307900137643) (lf 3252619)) (node (lf 129204227498123) (lf 50033618214931) (lf 66528306159669) (lf 123159932829786))) (node (node (lf 918828891648401546) (lf 8120639529) (lf 1810525) (lf 3244315)) (node (lf 83573018345606) (lf 118211393151111) (lf 16242262243) (lf 3211609)) (node (lf 88521223381137) (lf 12322848423038629232654) (lf 13429788191944845393964) (lf 3408255)) (node (lf 15906218125) (lf 1089988771796639890) (lf 139104664330421) (lf 136355146301546))))) (node (node (node (node (lf 141838208024582) (lf 166029477363726) (lf 6241853525) (lf 1135043461982617780)) (node (lf 43431850270727) (lf 136901614280857) (lf 68725718605853) (lf 3178789)) (node (lf 31338296188951) (lf 1035945575462789254) (lf 1612345848116297798) (lf 3539291)) (node (lf 15100813469) (lf 936862535504150670) (lf 139104127639757) (lf 1179664))) (node (node (lf 11208417415) (lf 132503030800529) (lf 12617996333166656897094) (lf 68727329366077)) (node (lf 82209907429036952849072140) (lf 8389107741) (lf 121510733389981) (lf 3359031)) (node (lf 828746454143238280) (lf 58829979639883) (lf 66527500755017) (lf 3506535)) (node (lf 127004935774343) (lf 123709085573325) (lf 13577380161131920359472) (lf 119857237147676))) (node (node (lf 1812062219) (lf 7852171315) (lf 66526426882121) (lf 25636634718)) (node (lf 82814444134824463330082835) (lf 1450145) (lf 6376087639) (lf 3350935)) (node (lf 1286173) (lf 129207314768011) (lf 1080992019110232232) (lf 3441009)) (node (lf 11879653513) (lf 8265082710607389065360) (lf 1666395090623021106) (lf 2064508))) (node (node (lf 15944059559947) (lf 3825623079) (lf 12765570287955624935450) (lf 3482023)) (node (lf 117108525703317) (lf 56630151012359) (lf 15101296800) (lf 3440975)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 1062978719843958954) (lf 3473785)) (node (lf 4094042157) (lf 120410953392339) (lf 13724936101522781667380) (lf 138553095848026)))) (node (node (node (lf 9799024774) (lf 3288702993) (lf 16443416787) (lf 13872528070710125199448)) (node (lf 9961593089371192508422) (lf 4094058523) (lf 53332555702301) (lf 3326245)) (node (lf 48932092846089) (lf 5973352521) (lf 128108608643271) (lf 3408225)) (node (lf 15100813457) (lf 1712209) (lf 132507057627309) (lf 128652524994576))) (node (node (lf 22541666230281) (lf 434227) (lf 118211661586583) (lf 14020102025498824900668)) (node (lf 114910844559497) (lf 16980091061) (lf 139103322218701) (lf 3506487)) (node (lf 1946378259) (lf 12175256455500821782538) (lf 13282196226605859799080) (lf 3391851)) (node (lf 3288670247) (lf 132505178595529) (lf 132506789224625) (lf 131951865233436))) (node (node (lf 5033517067) (lf 93091568025198314593337364) (lf 66526426865689) (lf 8658034801)) (node (lf 14161191059) (lf 696397) (lf 53332555800657) (lf 3227973)) (node (lf 51131384569883) (lf 1679437) (lf 59930564976683) (lf 3359091)) (node (lf 8560118009301034123400) (lf 8855446076609772716176) (lf 134156727894226) (lf 128656685744206))) (node (node (lf 112709673787531) (lf 170428060811286) (lf 121510733373595) (lf 3211535)) (node (lf 1677910035) (lf 118211393167559) (lf 63229100089443) (lf 3162451)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 62129722712141) (lf 3375485)) (node (lf 11879686315) (lf 120410819158163) (lf 136905641320629) (lf 136354475212896)))) (node (node (node (lf 4765048839) (lf 7583703057) (lf 16443416725) (lf 136905641238713)) (node (lf 113259362508938) (lf 172627352502298) (lf 105181121517887267174711324) (lf 3408175)) (node (lf 101715094462613) (lf 13490512009) (lf 1044962122311188646) (lf 3514795)) (node (lf 1482925) (lf 62128917192783) (lf 1135039063399170220) (lf 1245208))) (node (node (lf 110511187370119) (lf 942131) (lf 118211594469526) (lf 139104664527037)) (node (lf 7674638256168252850316) (lf 139100905971869) (lf 139103053652125) (lf 3309881)) (node (lf 6107127819) (lf 129206509478091) (lf 136904835915977) (lf 3539307)) (node (lf 7046897705) (lf 132505178595473) (lf 132506722107568) (lf 1753174))) (node (node (lf 13624254603) (lf 16443154611) (lf 66526426767385) (lf 3187075)) (node (lf 12013756563) (lf 1745101) (lf 106390194929471084095537232) (lf 3162439)) (node (lf 103914654638235) (lf 6241787981) (lf 1630361895557480490) (lf 3277173)) (node (lf 352267) (lf 63228026200147) (lf 133605831098546) (lf 119861129461846))) (node (node (lf 112710479126669) (lf 3825639449) (lf 120960977617050) (lf 3490067)) (node (lf 10256777027746147745798) (lf 118210990497927) (lf 133606435250403) (lf 3424599)) (node (lf 53328528777233) (lf 12322848423588720623686) (lf 68727060930605) (lf 3539325)) (node (lf 11879686285) (lf 133605092909203) (lf 139104933028053) (lf 136354877866086)))) (node (node (node (lf 13355786375) (lf 11879686289) (lf 48934106587159) (lf 136905574121656)) (node (lf 26940249612303) (lf 4094074909) (lf 123709890977949) (lf 3522863)) (node (lf 101715631349897) (lf 1044949476249747592) (lf 1908841) (lf 3359079)) (node (lf 6912548903) (lf 53331750395921) (lf 62129722499121) (lf 136349643374616))) (node (node (lf 756688309946753158) (lf 16241811602) (lf 66526426882133) (lf 139104597278908)) (node (lf 1812127763) (lf 1548465) (lf 9298167940976408625308) (lf 3473723)) (node (lf 85772310036618) (lf 129206375243915) (lf 136905372803241) (lf 3342701)) (node (lf 12416524455) (lf 132506252353737) (lf 63228563054643) (lf 1917034))) (node (node (lf 11476885643) (lf 12685058197) (lf 51133398278171) (lf 3326211)) (node (lf 86321931657363) (lf 56630151028807) (lf 106390194929469984315408416) (lf 3244363)) (node (lf 103914386137229) (lf 14832738507) (lf 129758144512202) (lf 3375481)) (node (lf 11544125578) (lf 63227757748243) (lf 68727329415221) (lf 126458467762266))) (node (node (lf 918828892453707914) (lf 8120639513) (lf 53332555817045) (lf 3293467)) (node (lf 117657945956498) (lf 127007486173319) (lf 1892455) (lf 3359067)) (node (lf 10805813401) (lf 114912858300615) (lf 13429788193594314162220) (lf 3441023)) (node (lf 8707709976289488486540) (lf 1089990970819895442) (lf 1135043461982863572) (lf 138554169589866))))) (node (node (node (node (lf 1138823) (lf 166029477330958) (lf 7852466261) (lf 2039929)) (node (lf 5301739535) (lf 12416524441) (lf 68725987057749) (lf 3195173)) (node (lf 48930482233367) (lf 1646665) (lf 1612345848116297766) (lf 3244381)) (node (lf 10805780625) (lf 114363102478478) (lf 139104127639725) (lf 113259361976336))) (node (node (lf 13355901063) (lf 16174686353) (lf 12617996333166656897046) (lf 68727329235005)) (node (lf 82209907429036952849072136) (lf 68723570810909) (lf 139103053766813) (lf 3408183)) (node (lf 828750302635278472) (lf 50033081278475) (lf 66527500754985) (lf 3539303)) (node (lf 11275657350) (lf 132505178595533) (lf 132507057856721) (lf 123155772080156))) (node (node (lf 5033287691) (lf 4094107701) (lf 66526426882073) (lf 8658067577)) (node (lf 10134659219) (lf 12416589985) (lf 6376087631) (lf 3547567)) (node (lf 33537319477275) (lf 981897982156300426) (lf 1117020816129196200) (lf 3457393)) (node (lf 15637815465) (lf 8855378520966094717072) (lf 134706483716307) (lf 119860592590926))) (node (node (lf 24740957921293) (lf 3825623063) (lf 12765570287405265141786) (lf 3514795)) (node (lf 954862087250813074) (lf 56630687883271) (lf 123709823778976) (lf 3457359)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 129207784521898) (lf 3539321)) (node (lf 7315267629) (lf 133605092925651) (lf 13724936103172250435636) (lf 126458870415456)))) (node (node (node (lf 1543626759) (lf 7583703085) (lf 14295916693) (lf 13872528070710125199416)) (node (lf 113809185431691) (lf 4093992987) (lf 68725987057693) (lf 3375401)) (node (lf 84628054252200188107210772) (lf 7047159881) (lf 128108608413863) (lf 3440993)) (node (lf 160532187676712) (lf 53331750412365) (lf 1135039063399416012) (lf 131951059927056))) (node (node (lf 40133852274697) (lf 7717953587) (lf 14430126278) (lf 14020102025498824769596)) (node (lf 6493974569610265067656) (lf 12684992669) (lf 123709890863261) (lf 3522871)) (node (lf 1946378251) (lf 12175328513094859710474) (lf 136905372803303) (lf 3441003)) (node (lf 3825541159) (lf 114912858284177) (lf 132506990739664) (lf 136349911810076))) (node (node (lf 9597722763) (lf 12416622771) (lf 66526963769417) (lf 8658034785)) (node (lf 10403111059) (lf 178126521466952) (lf 53332555800609) (lf 3260741)) (node (lf 33537319477269) (lf 5436448843) (lf 1630362445917470794) (lf 3391859)) (node (lf 1400875) (lf 1728595) (lf 134156727894194) (lf 131955220676686))) (node (node (lf 95118293049483) (lf 170428060712982) (lf 120410684874907) (lf 3244303)) (node (lf 5838675991) (lf 127007486189767) (lf 194620672491619) (lf 3342675)) (node (lf 1318945) (lf 8707854109071898132620) (lf 62129722712109) (lf 3391869)) (node (lf 12684992683) (lf 133604958691475) (lf 139104664576213) (lf 138553498501216)))) (node (node (node (lf 9597689991) (lf 62125695672337) (lf 1098999269653364884) (lf 16712106216)) (node (lf 113259362508934) (lf 172627352436762) (lf 123709890978005) (lf 3440943)) (node (lf 101715631349911) (lf 15638077641) (lf 1044962122311188646) (lf 3162467)) (node (lf 12081004712) (lf 53331750412305) (lf 1974385) (lf 117657945423896))) (node (node (lf 92919001391241) (lf 133602810945683) (lf 14430027926) (lf 139104664395965)) (node (lf 7674638256168252850312) (lf 139100905906333) (lf 9298167940976811344076) (lf 3359035)) (node (lf 10404368996933625331722) (lf 113813212455051) (lf 136904835915945) (lf 3178861)) (node (lf 7046766601) (lf 132506252353741) (lf 1085497268139327664) (lf 1785946))) (node (node (lf 10403045515) (lf 12685090997) (lf 103972048106303450790821912) (lf 3195139)) (node (lf 14161240211) (lf 14228750536) (lf 106390194929471084095537184) (lf 3211591)) (node (lf 121506572230805) (lf 7315529805) (lf 130307900334283) (lf 3309941)) (node (lf 876587) (lf 63227623530515) (lf 2007157) (lf 123159664394326))) (node (node (lf 112711552966797) (lf 8120639541) (lf 120960977551514) (lf 3293463)) (node (lf 118207768879251) (lf 127007083520135) (lf 15705358563) (lf 3490135)) (node (lf 53328528744465) (lf 12322848423588720623630) (lf 68726792233005) (lf 3359103)) (node (lf 15906250925) (lf 133605361344659) (lf 139104933028021) (lf 138553901154406)))) (node (node (node (lf 10134610055) (lf 16174686381) (lf 52232775720983) (lf 16712007864)) (node (lf 44532435656719) (lf 8389107765) (lf 139103053766869) (lf 3211569)) (node (lf 6789122479188201341064) (lf 1663051) (lf 66528037642343) (lf 3408231)) (node (lf 319495) (lf 62128917192777) (lf 13577380161132188991568) (lf 138548666662936))) (node (node (lf 900812294115631238) (lf 1482805) (lf 53332287348809) (lf 139104060407996)) (node (lf 5570224147) (lf 1548449) (lf 6510338139) (lf 3506491)) (node (lf 119857237680274) (lf 129207314800843) (lf 132506789159081) (lf 3285391)) (node (lf 11342766217) (lf 123709085524113) (lf 1666395641519816786) (lf 1966192))) (node (node (lf 13624369291) (lf 16443220149) (lf 51133398212635) (lf 3350935)) (node (lf 117108257235091) (lf 56630687899719) (lf 123709890896033) (lf 3293515)) (node (lf 121506572181645) (lf 15906480331) (lf 129758144512170) (lf 3408249)) (node (lf 15704883371) (lf 63228026183699) (lf 68727597867093) (lf 128657491050586))) (node (node (lf 1171471) (lf 11511308765289616048152) (lf 53332555817037) (lf 3178785)) (node (lf 117657945956486) (lf 127008023044231) (lf 57731273482279) (lf 3391835)) (node (lf 123705863938201) (lf 114912858267791) (lf 139104396091627) (lf 3473791)) (node (lf 3288686631) (lf 1089990970954113170) (lf 1135043461982863540) (lf 136355548954736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2a402c3f1085d 0x130c1ba4807842a 0xc441c34809872a 0x1de438e480b8716) (w 0x203e3b18696901b 0x16404948118e42 0x20561d483869027 0x144240bc7630ec1)) (q (w 0x1de4349481989ea 0x1d843b1870e8d27 0x147c306470f89b6 0x19ac3bb86448ec3) (w 0x20763bc875c9037 0x1c2c3bbc7790eed 0x208626d881f8c8a 0x1ada411c80d0eb9))) (q (q (w 0xe8c3c246b78ef2 0x199439148258f7e 0x1d72414c50b104f 0x20ae32287778eee) (w 0x11c240ec81d0d49 0x7042a4482d867e 0x20c600f8388905f 0xb5a419c7790e81)) (q (w 0xb5a41ac3a9075e 0x1d6c39c4837866e 0x20e6167857b0d9a 0x80a338c7150ce1) (w 0x1a4c3a0483b8342 0x1e063c08644907b 0x1eda41fc0f9086d 0x812420c7b9097e)))) (q (q (q (w 0x96c302484383ae 0x178414f862c908b 0x14ac2d048478c8e 0xc4421b48498426) (w 0x167c419871c9097 0xc0c1d382d68e3b 0x93c11c484d8622 0x21462bf85ae909f)) (q (w 0x1392429c2b302d1 0x17a42e848558316 0x1dbc3b8870c90af 0x21661d884e88e1b) (w 0x1f1242dc66b0ed9 0x1c54389485d8566 0x1b9e3a486e690bf 0x1ba2430c3bd09d1))) (q (q (w 0x218e34d86e98e2a 0x1eda331c6630d51 0x1de437e4865898a 0x1afa433c70b0dfb) (w 0x1dc435c46bf8cce 0x1afe35f870290d3 0x1b4a435c6fd0ed9 0x21b634682cf0cbe)) (q (w 0x12a4437c3ab05ad 0x21c627284e9095a 0x21ba439c2f90705 0x1df4322486f8932) (w 0x12b425482d68efb 0x128c199847690eb 0x21e624d84e490ef 0x4fa43dc6650d31))))) (q (q (q (q (w 0xb5a09fc1410016 0x13243da4141874a 0x1de4352487d8f66 0x21fe11582948d4b) (w 0x1bc237ac7630de9 0x33c08046f18ef2 0x1a643a4877e9103 0x220e10386998c8a)) (q (w 0x81c34ec6690d39 0x221e25182d6910b 0x1dba444c6f10e15 0x1dac343488b8ee2) (w 0x1362358c18f0d62 0xb3a333c6670e26 0x197c34647138d92 0x17a430d465f831e))) (q (q (w 0x223626087b88d1b 0x223e10386930e15 0x157a448c5e90b9d 0x1de4371489389ea) (w 0x225e1de8874912b 0x1bcc44cc7710dfd 0x226e32387c48de7 0x185a44ec2ed0711)) (q (w 0x191c3f6489f8bd2 0x193c3e148a18c96 0x19443f648a38f72 0x16242d948a58c9a) (w 0x1aa640786a8914f 0x974209816101d1 0xe0c02d8092901f 0x1d8c37248a98712)))) (q (q (q (w 0x219643287b48dcb 0x1422455c34108e1 0x22343da48ad8a3e 0x22be27687bc911b) (w 0x13b43f448b18f82 0x22d625281649167 0x10ca45bc84d0b69 0x7042da43e987d2)) (q (w 0xc5c2a348b98376 0x1ffa45dc5b30b62 0x229645287eb0c9e 0x13ea45ec6650e8d) (w 0x1f6a45fc05f0ac6 0x23063d387ef090a 0x230e0f781f90ac5 0xf32462c3650b29))) (q (q (w 0x1caa463c2d305aa 0x23263ae872b8ef2 0xa5a465c2fd0711 0x1d42466c2a503ae) (w 0x234635d88cf8ec6 0x234e0298059015d 0x10c23bcc7790e99 0x1cac3b648d587ca)) (q (w 0x1de43a048d78a9e 0x236e1f282d691b3 0x1d3c46ec7710d4d 0x216e42d874c91bf) (w 0x8d415285c10c5e 0x1adc3ae48e18c86 0x23961c6838891c7 0x183c315888b0ebd)))))) (q (q (q (q (q (w 0x23a6354820891cf 0x1a14475c7690ca5 0x1842476c18f000a 0x17643e148ef88a6) (w 0x23ce3b8874e91e3 0x1a9c308841f04d9 0x1d3c33586610eba 0x184220fc6430e9a)) (q (w 0x108c20c826d103a 0x1066321841f0b86 0x82220fc20b0b65 0x23c43e2442383ae) (w 0x195432980048cc3 0x195618883048ca7 0xe22335c88b0e85 0x17642e1474d804e))) (q (q (w 0x9bc40e861291e3 0xe2c32a8386903b 0x23d63b886948cab 0xeb416b46b98d72) (w 0x19a633486c091ef 0x190c24782a50c5d 0x23e619f855c8d83 0x142a477c27d11dd)) (q (w 0x1adc3b648fb8342 0x1aaa47fc29511fb 0x17c2b346658cca 0xcfc1c5490180ba) (w 0x241646f85c29207 0x16c42d983170789 0x16402d8566920f 0x242e2ec84189213)))) (q (q (q (w 0x24361d182150b49 0x147c309490f8c86 0x244e2bf855e9223 0x1eca371c8330dc5) (w 0xcfc419c7b90986 0x175c31c49159082 0x246614d863c922f 0x15fc31c491b8bae)) (q (w 0x221e24f8886923b 0x3dc218491f88e2 0x248628e831c8863 0x245a3a7c8f50e9d) (w 0x18f2491c5bf0ad2 0x249e23d89258bae 0x1af4494c7490e61 0x18fc12f86389257))) (q (q (w 0x19963328722925b 0xa52391c50b04d6 0x75c2a9492f846a 0x24ce3b8872c9263) (w 0x24ac2a849358d4e 0x10341fd492b852e 0x16ae2d58590926f 0x1cba49cc5690c7d)) (q (w 0x16fc2aa87510ec6 0x24ee33482928ea3 0x81249ec5310b5d 0x854487883d907a) (w 0x25060cc8514927f 0x18fa396c8f50e59 0x1da437648f58822 0x1b624a1c6c90ddb))))) (q (q (q (q (w 0x125c43746d98ed2 0x25161d884e090df 0x24424a3c33f08f1 0x15ac31849118c86) (w 0x252e17684369293 0x168a4a6c3f108f1 0x1d8c390494f8ad6 0x254617c838a8ec7)) (q (w 0xe0a4a9c49905ad 0x71c2a3495585da 0x10e24abc5af0b66 0x1aa4101495985f6) (w 0x237437f46a984de 0x237620582d68dff 0x185c30f825b0c05 0x254e24b895292b7))) (q (q (w 0x10ba4aec4470c21 0x248c2a7495f86fa 0x2586332826e9247 0x147430f49638a12) (w 0x186c0e4854492cb 0x235c31849678c2e 0x24a42a948d78c86 0x5061d5814092d3)) (q (w 0x15742b381f31189 0x25b61d8838292d7 0xb3c00288eb0d91 0x8b411988ec91d7) (w 0x1bc157816292df 0x25ce1de82d692e3 0x24aa4bac31705ad 0xd8c272497783ae)))) (q (q (q (w 0x21b40c7497989d2 0x25f61d184da92f7 0x17324bfc3f10865 0xfac23a89818822) (w 0x261619f83829307 0x186a4c3c49b0c79 0x18424c4c6170392 0x1764308c6450eee)) (q (w 0x262e40f84d68eef 0x11844c6c8990ef5 0x192c240898f8c8a 0x1bfc1364991897e) (w 0x1bfe1ec823508c6 0xc86190832711d5 0xc9e18b83110a31 0xd224c9c1f90c71))) (q (q (w 0xd2623a847100be 0x16c24cac3690b25 0x15ac2a749978446 0x7418a80409333) (w 0x267629785b49337 0xf6e1ed83d111d5 0x26524b9c3b712e5 0x26562da85af03ee)) (q (w 0x118439887490e01 0x184a398c3250aaa 0x1c3e28f84530e1e 0x2e405a80170081) (w 0x268617c8438933f 0xe1a4d1c48108c9 0x135a4d2c05f00ae 0x15724d3c46310ce))))))) (q (q (q (q (q (q (w 0xe7c2cf49a98b0a 0x101c43649ab8a42 0x8ac2e8486d831e 0xe542cf49ad8bae) (w 0x26c62998512935f 0x19124d9c39309b5 0x123c4c549b58ef6 0x26e6240898a936f)) (q (w 0x1dbe3b787710ef5 0x26ee315877b8c8a 0x47a369c6d3059d 0x1db431649bd8062) (w 0x16540d289b0937f 0x34407d41a5832e 0x27060c588709363 0x1d243bfc77f0c89))) (q (q (w 0x27160c584e89387 0x185a38ec71d0a09 0x1c5437b49c78b4e 0x19143b786308def) (w 0x272633487828edf 0x1d824e5c6450532 0x1b1c35749cd9056 0x191413687830d5f)) (q (w 0x2746077827d139f 0x10ca3b7c2a50edd 0xe0a4e9c42f004e 0xe0a4eac2d9071a) (w 0x13524ebc3870046 0x7c1c5481f903e 0x4f24acc95905f6 0xa524ecc009000e)))) (q (q (q (w 0xec44eb49db854a 0x274c181842e93bb 0x278616c842e93bf 0x278e1c189d70609) (w 0x27961b2836909c1 0x270c3a349e785ae 0x1b224e1c59f0e8f 0x1b2616787170ed2)) (q (w 0x187a4f4c51f0a09 0x27ae29b8513037a 0x207a366c6cd059d 0x19ac315481f872a) (w 0x144c01483008cd7 0x146a4f7c51113db 0x1392417c511105e 0x185a4f8c63d057e))) (q (q (w 0x17a431c49f38a5e 0x27de19a89e293eb 0x27e619c849908e1 0x1812368c6d1059d) (w 0x27ee2e685d504aa 0x13a241cc1e71071 0xb3a4fec5b3058a 0x17ac4b349439286)) (q (w 0x1c0e38a870293ff 0x280630d82c309c9 0xf1a4e4c9c90c89 0x272414a4a03831a) (w 0x281624f86389393 0x157c2ae8061068d 0x1b963728720940f 0x17bc390c4a90c71))))) (q (q (q (q (w 0x19144c684629413 0x282e24b882c931b 0xdd2506c51d0b61 0xb844044a0f85c2) (w 0x284e0f781dc9423 0x28561ae835b09c1 0xbe42174a1785ae 0x286e29785ae9433)) (q (w 0xfa23b0c64d0ec1 0x193c47743e981ee 0x268e25f89a291df 0x25f2424c64d1091) (w 0x12fc4dc497d8ca2 0x269e25f89a69373 0x12387c64f0e1d 0x1974002465b8cb6))) (q (q (w 0x195e32b80048cbb 0x312002c6590009 0x1a140c740c58cea 0x19d6343818e8cb3) (w 0x63a342c689031d 0x1a3c0dc418f8d16 0x7ae34881ea8373 0xb3a126c6a30499)) (q (w 0x1b3c16746878d96 0x19163c18644859f 0x7aa126c7710499 0x1c5433c41eb8e92) (w 0x31638a80c48cf3 0x1c5a339c6c70ce5 0x1da436a46898ed2 0x1a3e3b586da8d17)))) (q (q (q (w 0x19d232bc76b0cad 0x1dac34346758ed6 0x163ad80048d0f 0x1b32342c75b0d09) (w 0x1cfc16746918eb6 0x19de3848676859f 0x1a0a33ec7090cf9 0x1c2436f46838e12)) (q (w 0x196e384865a8d47 0x1972363c7090da1 0xd942d5465d8d8a 0x1b1602e88be8b57) (w 0x1bfa365c64b1371 0x22644da46cd898a 0x1b46427861a8d9f 0xfe236ac2c50b65))) (q (q (w 0x1b6e06c800d05fe 0x16d236fc325141d 0x164c0fb81910a8e 0x276a384c9570dff) (w 0xafc31e47158262 0xfe406c85ce8e2f 0x1d261b485b28e7f 0x255a3adc30d12f5)) (q (w 0x1d1c2d147698b12 0x1dc619989e28ed7 0x26023c1c6af04d9 0x10342ea48bf8816) (w 0x16c1a549818b9e 0x276e1c483831373 0x16bc2da81f70b25 0x287615f84e6941f)))))) (q (q (q (q (q (w 0x8e250fc1850279 0x7e42c84a2184a2 0x1c863908a238c7a 0x4c4318886b08c9) (w 0x27ca512c2a5090a 0xf9c50c4a278bd6 0x28ae32e871a9453 0x6142734a2d89e2)) (q (w 0x28c61e785d0945f 0x14bc4ca4a338456 0x1dae2b5876a946b 0x11d251bc2c50b69) (w 0x11c251cc12b079e 0xb941bc4a3b86b6 0x21ac2314a3d810a 0x9f43074a3f8c5e))) (q (q (w 0x1c18283889483 0x16ec2314a4380b6 0x13922ddc62f0e2a 0x103431e4a45830a) (w 0x29260f98594948f 0x29362ae8a4b8ace 0x10bc50c837d09f2 0x29460778426949f)) (q (w 0x16fa529c0210019 0x1b1c3944a558bae 0x29662bf8a0694af 0x15e62bc86c70e75) (w 0x28ac277473b83d2 0x23e62b488f894b7 0x13b43b088c91331 0xe3427348c98bb2)))) (q (q (q (w 0x15d42b9897a94bb 0x29862b5859e94bf 0x187a531c6690e29 0x299e2978a658586) (w 0x17d4511ca230c71 0x29ae161861a94d3 0xcfc5264a6d881a 0x29be1e78432949b)) (q (w 0x16ee24281310b75 0x1802538c25f0c7d 0x3240734a7384be 0x18fa53ac16d02d2) (w 0x10ba539c63914e6 0x157253bc2d9079e 0xacc31f4a7986ba 0x29f6159863c94f7))) (q (q (w 0x263a1f0c94307c1 0x4c175498f864a 0x2a062b48a7a94ff 0x15fc541c2270b65) (w 0x12cc25a82d6950b 0x1712544c63f150f 0x197c39e4a8b89d6 0x2a3e445862a951b)) (q (w 0xff2548c56b0c55 0x2a4e21b842f01a6 0x14c42884a9585e6 0xb4c54a4a9785e6) (w 0x2a6627585c0952b 0x144254dc025034d 0x9dc3074a9d85e6 0xc4c18885ae953f))))) (q (q (q (q (w 0x16cc18b85b09543 0x2a960f681dc9547 0x29fe1bb8a7f06e9 0x16d2553c2ff107d) (w 0x2aae28e8aa9844e 0xb8c214800f06f5 0x2abe27a855c955b 0x2ac630982490bc9)) (q (w 0x2ace2f783e70b99 0xdd2558cab10c19 0x197255ac35506a2 0xde41ba8047001e) (w 0x2ae6156863c956f 0x109421480bf07c5 0xf8c55b86ee9577 0x1bbe2128429017e))) (q (q (w 0x2af609d834508ed 0x125634887070929 0x1c1e2c083390ab9 0xcc255fc2ab032d) (w 0x2b061bc8375008e 0x167c2d283591071 0xb6421b4ac38a3e 0xd641a8854e958b)) (q (w 0x2b1e11382c88a9f 0x27ea564c2f3085d 0x6ec0d34acb917e 0x2a462ec8a90959b) (w 0x8e2567c13b1299 0xc4c2894ad184aa 0xd745034ad38a36 0x10da56ac4f5155e)))) (q (q (q (w 0x2a842174ad785fe 0x171c31d4ad98afe 0x35c1fd4adb940e 0x25cc2704add88ee) (w 0x2b863bd862e95bf 0x21fa571c97309cd 0x21fe23a85d10256 0x2b961a3800b07f1)) (q (w 0x2a4a2b9c5730b3d 0x283a573c2d30622 0x2a6a574c2d10a62 0xbcc28c84371172) (w 0x2b9c2744aeb8a62 0x2bbe2c48a7295db 0x49c09480c701d1 0x2bc624784d8818f))) (q (q (w 0x2bce25284a105ad 0x15742b383691491 0x2b0436c87129493 0x199e333878095eb) (w 0xa9426c870d0c61 0xa40d3470d891e 0xf3c18f892295ef 0x1442491c47508ee)) (q (w 0x10da57bc51315ee 0x9cc30d4af985e6 0x2bf64f58af695f7 0x2bfe2c083bb0b5d) (w 0xb5a580c5810ab9 0x2c164ad8b038a76 0x1442583c05d03b9 0x14d454e4b098a6a)))))))) (q (q (q (q (q (q (q (w 0x2c2e1f9842e953b 0x2c36243843b09a9 0x27cc587c41112b5 0x14ec4ad4b118a5e) (w 0x16042d74b1385a6 0x2b7656e8470962b 0x230e2c388c30c7d 0x2c5e31f858505ad)) (q (w 0x2bf258cc28b0c3d 0x4e423a4b1b8a5e 0x940de81a6963b 0x26a258fc4370a2e) (w 0xc5c4ad49a98672 0x97c3014b2185a6 0xade15b863e9647 0xa2430f4b258b0e))) (q (q (w 0x15140c98602964f 0x2cae4b988509653 0x16ca58ac9731629 0x13d457e4b2d871a) (w 0x93c06a8238965f 0xda41af84709663 0x2cd636484f09667 0xb5a59bc85f0e65)) (q (w 0xe545304b3986c6 0x2cee03980ae94c3 0x173259ec58b0c75 0x13d454e473f8e7e) (w 0x16ee15285ba953b 0x293452482d515b9 0x2d062eb8618967f 0xe0a5a1c2f90a21)))) (q (q (q (w 0xccc56e4b45863e 0x2d2619a82d6968f 0x186a5a5c1f303b9 0x20c421b45f98bf2) (w 0x17d44b3483185f6 0x23c1c54b4d85a6 0x2d4620682d6969f 0x1b6638986d9065d)) (q (w 0x20b25a9c5870c75 0x29425aac411081a 0x29a416b4a518886 0x2d5e02586d894d3) (w 0x11da59fc33f167d 0x16145394b5995e6 0xbb45494b5b85ae 0x1641c34b5d85a6))) (q (q (w 0x2d861a1856716bf 0x2c025b1c2ef0705 0x840d34b01866a 0x2d9e1f28a1896cb) (w 0x1b5a5b4c5d90c5d 0xb4c25c4b6b8d0e 0x149c0ce850696db 0x2dbe132860e833b)) (q (w 0x178a5b8c3ef05ad 0x11d22f1c6c70eae 0xc4c1c14b7381aa 0x2dde1a1838696eb) (w 0x167a5bcc5eb0b99 0x206c31587410c12 0x20525bdc56b0ef6 0xd7c2d74815866a))))) (q (q (q (q (w 0x2dfe1da8aa896fb 0x283a47bc3a711ed 0x2e0616b83ad0a76 0x10ca4aac3ad12a9) (w 0x14bc5974b8387ea 0x27de16889f6965f 0xe220e1c1c30b69 0x26e617c88731372)) (q (w 0xb445c2c2ed13b5 0x1bfe1af86fe970f 0x283a070c0e102c5 0x1bfc4ab4b7d96fa) (w 0x2e2629989968dff 0x23725c5c57f1545 0x1b1c3ab48dd86ba 0x2e3628e8a0e8eaf))) (q (q (w 0xe1c16c83330a0a 0x14bc57b4b8f8712 0x7660ec85549723 0x286258ec3f71639) (w 0x2e4e17c843701a6 0x2e5606b80cf1341 0x144421b81c11535 0x2e662eb85c2972f)) (q (w 0x2c22577c2d515dd 0x22e42894b0985de 0xd9416b4b9b8a66 0x2e7e1af8382973b) (w 0x10ba5d0c3d9084d 0xa5a5d1c2ed07ea 0x12645a34ba58d7e 0xe0c234842e968f)))) (q (q (q (w 0x16e45894ba785da 0x2ae05588129753 0xfc45d5c2ed085d 0x2d6e43a8b5a975b) (w 0x1382415c82b0c25 0x17c431e4baf8936 0x2ece2f8863a9763 0xa5a399c6e90e65)) (q (w 0x3bc3664bb58cd2 0x2ee624d8944976f 0x297a5ddc1f70c75 0x1ea5dec5e10bbe) (w 0x4c42314bbf86c2 0x2f0e27a882e9783 0x2f1601280d30019 0x159a5e3c4530d95))) (q (q (w 0xa943184bc989ea 0x2f3617d84369797 0x14a6294852b14bd 0x2f3e25784ab05ad) (w 0xeec4534bd189c2 0x2b360108acc914f 0x269a5e9c0d50ba1 0x94431e49a78906)) (q (w 0x11dc06b847097ab 0x2f66566851297af 0x2ac2596c5691659 0xecc27347578eae) (w 0x2d40e2899a9563 0x208c2844bdb8162 0x3240b648238c26 0xc6c4cf4bdd82d2)))))) (q (q (q (q (q (w 0x6a25efc0b90396 0x205c3b041a98382 0x2abc27a8a4a97c3 0x2f8e304862a9497) (w 0x167a5f2c2ef05ad 0x1ba41c8837506a6 0xe4640687410e4a 0x10ca5f3c19503b9)) (q (w 0x2fae1f98be9819e 0x24fa3c1c0eb0f05 0xd942b187bf039e 0xb5c27d851d074e) (w 0x212c28d85190f0a 0x8404883f107ca 0x15c0068959003e 0x21cc17c838b00fe))) (q (q (w 0x2104419888d172a 0x15744258b9c927f 0x245c3e24b95930a 0x1d2c3a9894f0b7e) (w 0x5d43d04bed8c86 0x20cc5e6888c97df 0x19a414d829697e3 0xe1a5f6cbed0c7e)) (q (w 0x8ac47f4bf38126 0x15a447fc5d10c62 0x2332527c563149e 0x2fd64a4876d0d6e) (w 0x1741528a4f0f7a 0x274c3e287a1001a 0x221c579812b019e 0x11c423c847b0822)))) (q (q (q (w 0xf9421987bf0c86 0x2234419884105ae 0xb5c1f2883312be 0xebc1da8841111a) (w 0x32527c8330752 0x10444b34bf7819e 0x25de152897697f3 0x29525fac2a517e9)) (q (w 0xa6c397863d119e 0x25dc49585510f8a 0xdbc3d0856903ae 0xf3c095846b0276) (w 0x20cc04783869257 0x2441c24977949e 0x11e44204a5585f6 0x21041f98be917f7))) (q (q (w 0x25dc0064bfd911a 0x20cc4468a5517fa 0x2441c44977949e 0x2fac0064a5585f6) (w 0xd044468a4f14aa 0x2ff6419884112ee 0x9ba5ffc88708e9 0x9cc3578c018342)) (q (w 0x1bfc5c7861b0e4e 0x104421980eb0dff 0xb5c4c188b108ea 0x1eec48a84f70666) (w 0xbb45fe8bff05f2 0x295400683f30712 0x20cc4bb8341149e 0x10ba5c7c841111a))))) (q (q (q (q (w 0x341f98b8f0702 0xd04527888d14aa 0x2e3e419884112ee 0x2ff64468bab1065) (w 0x248e49988f31245 0xfcc601ca550019 0xd04527888d17fa 0x2ff64bb88331082)) (q (w 0x32602c42f1119 0x301417d8c0797d2 0x221c1f28c0988ea 0xccc4468bfd05ae) (w 0x20cc42089770682 0x302e3b188fa97fb 0x260c45889990e5e 0x13dc00682d717d6))) (q (q (w 0xbe417d82ed0f76 0xccc18f888d05b2 0x1f1441988410682 0x1ef45c787bf17fa) (w 0x27ea397c977122a 0x23243e083f11306 0x23263e287c308a6 0x293c4468b0b1805)) (q (w 0x25dc41988410682 0x33c23c472f8e5e 0xbec420800d0866 0x25de4468833180a) (w 0x198430d828b01f5 0x1c7c44586c10bae 0x2c3c30b46c18f8a 0x260c33088e09307)))) (q (q (q (w 0x1f1436085050a3a 0x1e8423d82fb05b2 0x223441982ed15e6 0x22c43e087b91082) (w 0xd8c21982d7117e 0x13f427b8bfb134a 0x22344198c0505da 0x25dc45589770016)) (q (w 0x2322360c8411066 0x1bfc27e87bf12ce 0x104421988b101d6 0x13dc3de846d117e) (w 0xe041be831f09fa 0xccc16b83e90f2a 0x1b041a0800d05da 0x223460282fb1082))) (q (q (w 0x11d21c0c7b91066 0x341c083e997d2 0xbec42086c10682 0xe06419888d180a) (w 0x259a236c2350b81 0x167a360c95b1652 0x198428f85bf11b2 0xe0a37fc6430f86)) (q (w 0x1a7442148c9875a 0x147410585050e4e 0x1fc1b489950b66 0xcdc4d2838708ee) (w 0xbb4006884d05ae 0x1ef427e82d905f6 0xfc445883e507e6 0x20cc44688410702))))))) (q (q (q (q (q (q (w 0x2386418800c91b3 0x210444683830682 0x20cc46c88f71066 0x21041c083e507e6) (w 0x2c8416b48d9911a 0x293e00f8bf092ef 0xf944bb82d10d81 0x25de446884107e2)) (q (w 0x210441983330705 0x1cac5a289989617 0x20cc321859f0e82 0x1ee439787850746) (w 0xd040064b0f8ad6 0x2c3c49080190706 0x25dc58582d7086e 0xf941f984fd1066))) (q (q (w 0x1cbc3c283a30dfe 0x1ef43e2856b0f72 0x1f0445888d90f7e 0xf3c446884107e2) (w 0xbb436049218702 0xe8c2b586ff1242 0x1f0445888d90f7e 0xe041e783f107ca)) (q (w 0x2104419888d0f7a 0x13f439787850f72 0xd945b043818f8a 0xbb400682d70dff) (w 0x20cc2ae888d05f6 0x255416b48d9922a 0x23644c28365118a 0x13e42ae856703e6)))) (q (q (q (w 0x22341f983f107ca 0x248648a88411066 0x13e42b482a511fd 0x2d5402e85670ac6) (w 0xd8c06782d7001a 0x11ec4ac86430866 0x1e8448a84790256 0x223421782ed15e6)) (q (w 0x23fe4208833105a 0x11e447f89a5180d 0xe0448a892112b2 0x2104419888d0f8a) (w 0xbb448f438189fa 0x16400648ff885e 0x23645ca838b003e 0xfc41f284f90ace))) (q (q (w 0x223448a88ff07e6 0x21b246cc8411066 0x15b42b78245036e 0x171405384dd121e) (w 0x217c3a085510b7e 0x1a4c49988f30ce2 0x210c0eb86950d36 0x1e843df8175042a)) (q (w 0x11ec2538307075a 0x15c43b847705ae 0xe3403f8a4f001a 0x20cc32183830716) (w 0x1ef439787850f72 0x1f041f283f3079e 0x223442083f11162 0x6de27e838111b2))))) (q (q (q (q (w 0x168a122c6850db9 0x237c13744dd8ad2 0x175c13986dd8b7e 0x2fb2436c6170c3e) (w 0x21341b287bf042a 0x4ac1e7892b071a 0x1e1423b81d700a2 0x22c43e087bd0e5e)) (q (w 0x3427e88d907e2 0xe0444383f305f6 0x20cc0db82ed05ae 0x6de420888d07ca) (w 0x18e42eb81d70ea1 0xe8c10a85a30ad2 0xeb441842fb8c86 0x248c3a182fb0f7e))) (q (q (w 0x11bc23482d7001a 0x6dc18f83330682 0xfc41f287c11162 0x20cc44683cf07e6) (w 0x210439787850f72 0x13f41c088d90f7a 0x22344558c08836f 0xbee0db88411066)) (q (w 0x223417d8bab110d 0x6dc1c088411066 0x6dc50c87ba836f 0x137217dc88d1066) (w 0x13ec34985630e82 0x1efc5a18215040e 0x255418b81990703 0x3416b8059064e)))) (q (q (q (w 0x293c1c6807f10ee 0x190c439838b127e 0xbe439787850f72 0xfcc41981b70f76) (w 0x223417d83e507e2 0x2f14569446f9082 0xccc1a084fb05ae 0xf9421b846f122a)) (q (w 0xbe442082fb07e2 0x223441981b70f76 0x10bc5e2843685f7 0xbe427d851b08df) (w 0x245444681b70f76 0x201441988410682 0x6dc3dd82f91082 0x323a1c88d1066))) (q (q (w 0xe2c2178a4f07e6 0x6dc3dd883305f2 0x1d4644688410e86 0xf941b48af30979) (w 0x13ec217856308ee 0x21cc17d83270a36 0x21043dc893f129a 0x1d0c1c5875100b2)) (q (w 0x6dc3dd888d05f2 0xc5c1c042fb9066 0x11dc1b182d712aa 0xe2c03f8873071a) (w 0x1e14321894d05f2 0x21043dc893f0e5e 0x1d0c1c5875100b2 0x6dc3dd888d05f2)))))) (q (q (q (q (q (w 0x2d9c17d81991066 0x20cc44681b70f76 0x66440e41b79082 0xbee288851b0a3a) (w 0xe0613786650a15 0x11da25ec5d70c35 0x75c41e46658682 0x344006472f929e)) (q (w 0x11dc2058b388e87 0x2b442e6475188f2 0x15c431648338baa 0x21061f885d4907b) (w 0xfc42e682550ba9 0x213411c85d4909b 0x7040d3484d87e2 0x23b2446c5110a36))) (q (q (w 0x1ae414948d9833e 0x2d2c2ae46b9840a 0xbe428d48df8ace 0xe1c188875091ff) (w 0xbcc16b490f8716 0x248617c888c922b 0x16fa491c3cf0b89 0x23442e1492b89da)) (q (w 0x256611a85c2927f 0x170a174cb6b05d1 0x1a74101497791e6 0x2c2e11a826a949f) (w 0x1462587c2f9086d 0x8c28d4b2985f2 0x8d44854b398042 0x2d1620583fa9217)))) (q (q (q (w 0x2ffa5b3c1a10fcd 0xe225b5c2d707d6 0x2e3e1d68a0f0626 0xb4c24f8a4717fd) (w 0xe3428e85b4948f 0x8b414f8292972b 0x13a4255814097d3 0x2fb6177887497d7)) (q (w 0xc125f8c4e5036d 0x19c4764bfb8626 0x13b42e0406580ca 0x300e29d85ae97fb) (w 0x173c2e680d90da1 0x159a602c5e90da3 0x1e12604c55f06be 0x303e3d98c0d810e))) (q (q (w 0x11da608c3990b49 0x135a609c3390932 0x160c2af4c15891e 0x1c180888c982f) (w 0x19242cf4c19868e 0x30761ca83769837 0x19124d7c651135d 0x1a24279493b9276)) (q (w 0x16d41b28592983f 0x2b4c1804c218b62 0x309627a851a9847 0x1802613c40b07f1) (w 0xd409048f591ea 0x17fe47a85fe9853 0x23d61cb83a30f9d 0x30ae24084830f61))))) (q (q (q (q (w 0x1c3a616c9730b69 0xdda387c1770746 0x15fc2d84c2f912a 0x197c38d84f09863) (w 0x30d619283749867 0x30de1418289032d 0x30ac3d2848f0fc9 0x13944bc84ba9857)) (q (w 0x30ee2f4863a9873 0x2bc05b836700f9 0x16461b48590987b 0x12ea518c5d71461) (w 0x230261fc2d105a6 0x30fc27248c19856 0x31062b587bc9857 0x164631d85910c79))) (q (q (w 0x310e21989d301f5 0xee61dc83bf05ad 0x12e2622c1f3032d 0x2a1c1b18875110e) (w 0xd543ad4c478822 0x167c0f281b1048e 0x19242d0862d0c56 0xf2416883ca86ab)) (q (w 0x23c048800c8793 0x1d6e1ca84d88797 0x173a624c8bf09c1 0x168212dc25b049e) (w 0xe40904c4b8a3e 0x2bf2627c187189b 0x25cc5744c518a6a 0x6ec1644c5385a6)))) (q (q (q (w 0x87c5514c55837a 0x260416b4c578b16 0x15fc538891c98b3 0x18ec623863e94e3) (w 0x316e29785b0988f 0x4f262ec2b1188d 0x315c62e4c5f80be 0x14f45934c578b16)) (q (w 0x22166078884964f 0x186a62ec57f0c75 0x65c2fb8c618506 0xa2430c4c63964e) (w 0x2ae62fb8ab898cb 0x1eda633c2ef13b5 0xc942324c69864a 0x31b61e082d698d7))) (q (q (w 0xc0a637c6e50a09 0x31c61fe8a930012 0x270e324856b1385 0x1b4215ac2b50c79) (w 0x75c2a84c7389ea 0x31de24087b698eb 0x31e611c800b11bd 0x13d42e685d50bda)) (q (w 0x31f64f5819698f7 0x1bfa63fc4f50bda 0x1bfe1a18aaf09ea 0xd0c37f8c051495) (w 0x173c4f980d9001a 0x1bfe17e84f518fe 0x2abc006833516e1 0xbf437f81f303b6))))))))) (q (q (q (q (q (q (q (q (w 0xfbc00646ff85de 0x159c604834305ae 0xbbc17e84f50dfe 0xb5c19a8c7a8dff) (w 0x13d437f85cd0bd6 0x11145ab46ff85de 0x10942308463087a 0x18ac3b686f10dfa)) (q (w 0x21940b587a1090a 0x1ed41fb80d70f6e 0x2d84006443d879e 0x181412f843c888b) (w 0xfdc066873f0bae 0x16143e289fb088a 0x15a41b4836d06ca 0xcd43df8aaf0c9a))) (q (q (w 0x152c16a834d1602 0x10f63e1837109ea 0x135c3d0816f02c9 0x1bc4334870b0e2a) (w 0x120422084250df2 0x292c32389450f72 0xa6c0b544458f8a 0x4c414986f98f42)) (q (w 0x19344da89cb10d2 0x14c222857f0f7e 0x2abc2b381cf00ba 0x1edc432800d0686) (w 0xf3c1f5840f07de 0x260411588bf0f6a 0x13d463c444589ea 0x1c54471860c9603)))) (q (q (q (w 0x5ac57b87a10a3a 0x774509819103e2 0x65a471c6470456 0x11044718c171736) (w 0x238e1a189450f72 0x7ec0fc816b0f41 0x1f142b48595144a 0x2d5e2a48af69427)) (q (w 0x284c44981dd0322 0xd0c00680d511c6 0x191c580831f06fa 0x17bc3db88650f8a) (w 0x20b42eb85f3082a 0x22fc4c084450b9a 0x1bfc3e1843d05ae 0xbe417e82ef0f6a))) (q (q (w 0x77221ec2d909ea 0x10cc180444580c2 0x64457b83130dff 0x2406c80d1088a) (w 0x8e2471c43d09ea 0x1b6c4fd873f0be2 0x3417f834705aa 0x13d421e806111c6)) (q (w 0x17342f982388db7 0x1b6c19c82d707d6 0x13d4471800d05ee 0x241fc46db80c2) (w 0xfd400648e38602 0xce44714a1385fe 0xfdc00648e385ae 0x238c16882f7140e))))) (q (q (q (q (w 0x1b6c2ea89811426 0x10f427a855b00c2 0x2dc61a2800c8db7 0x81a572cae507ee) (w 0x2c11c4b9b90c6 0xd1c5b9800c98f3 0x27ec12a863318f2 0xbdc57285cd0baa)) (q (w 0x157c21e82d305e6 0x2dce27a86db1812 0x1bfe00480d10dfd 0x27bc0c88c170a91) (w 0x1bfc00682ff034a 0xfac2e685f30bde 0x26042af843d068a 0x1b6c6048b7305ae))) (q (q (w 0x121437c41a589ea 0x206c3b6862b0c5a 0x1f142eb84150c8e 0xc041f38ab30b9a) (w 0x131c003805500be 0x22fc0d287b7068e 0x30242b48b7305ae 0x1ecc27a86db0abe)) (q (w 0x2c020d2c7c3087a 0x26041f385cd0be6 0x64c5ab441589ea 0x181411c85ce8db7) (w 0xb5c2c085850db6 0x1c0058301082a 0x13d40d28aaf087a 0x159c5a58aae882b)))) (q (q (q (w 0x69420a86db89ea 0x303c10580b2882b 0x1efa37cc2090406 0x30341bc83990b6a) (w 0x2bda37fc0b30f0a 0x1ba437f8b018376 0x242402986f90d36 0x159c0e787b305b2)) (q (w 0xc541898311034a 0x664179843d10fa 0x1b6c27a841515a6 0x7cc63e41a5834a) (w 0xbdc5728aaf0ace 0x17ac21e84f505a2 0x311217bc1a50bda 0x27bc6048aaf0a6e))) (q (q (w 0x284c17b82d711c6 0x17b42f5843d09ea 0x31ec0d242f7834a 0x1e8453186ea882b) (w 0x32c3dc816b1012 0xb6400684e101aa 0x8e236dc22b0f66 0x7740f786db0012)) (q (w 0xd843db8a1b0f7e 0xce41ad835d06be 0xb5c6048415063e 0x6942f685eb087a) (w 0x2bda20ac4f50baa 0x14d463e84f50322 0x13d42f682f7082a 0x8e217bc7c5034a)))))) (q (q (q (q (q (w 0xbdc639441581b2 0x13d460242f7834a 0x2c2f682388db7 0x1b440d286db05ee) (w 0x2b9237cc1a509ea 0x159c60482d705e6 0x1b6c17b8007087a 0x1be44c085d5034a)) (q (w 0x13840db443d89ea 0x10f40ed8c7c8dff 0xbdc37c85cf0bda 0x69627a81a50db6) (w 0xbde2c0853105ad 0x69427a80071119 0x2f9a37ccb4b087b 0x2444648e3887a))) (q (q (w 0x69420683f913df 0xb5c19c846f09ea 0x173c4c086050a6a 0x1be4557843d082a) (w 0x13d428d88e30c42 0x8e2509c1a51032 0x11ec31f49ef93de 0x19343c0870308c2)) (q (w 0x1be4557831f0f7e 0x21943e183cf03de 0x284c3e285e907ea 0x17541fb87b70b9e) (w 0x704471819713de 0x69440c84f50a36 0x2b9662b85b294c7 0x1ecc3ca89c10f71)))) (q (q (q (w 0x1694608827d0746 0x1a4c40b87410c1e 0x1e1410a82030d2e 0xc6c0068b390166) (w 0x1524531864d062e 0x17a43e18ae50f7e 0x17542eb8a130f8a 0x7b40f889ef0b9e)) (q (w 0x10f437c88e3032e 0x7040cc851d039e 0x69440c84f50a36 0x11343ac85e4887b) (w 0x184c307820f0cbe 0x22f43ae85a11092 0x9f413586ab0d4a 0x223401281250f2a))) (q (q (w 0x94c326851b0332 0x17c42e7822b049e 0x15240cb831b047e 0x15fc2c387c30f7e) (w 0x14742dc86210db6 0x69440c851b0382 0x13d421e855f0ad2 0x13d40d289ee889b)) (q (w 0x152416986050b9e 0x69440c851b0382 0x11346048595032a 0x179627a843d0abe) (w 0x14d416b85eb0da1 0x10f460481a51032 0xbea2f2c5e509ea 0x1e54220827d01de))))) (q (q (q (q (w 0x6c4a281250f72 0x146c4468c19004a 0x17341f383eb0f6a 0x17cc323824f04a6) (w 0x1f0c0cb88bf1302 0x14bc2988c1705ee 0x70422687c50bca 0x30240d288190a36)) (q (w 0x13d421e855f0ace 0x69629a82d6824b 0xb6017802d12f5 0x1f0a017c33f070d) (w 0x200a17dc4410c3e 0x10f645087ef0c9e 0x113627688290efd 0x1e6a2f2c3170a91))) (q (q (w 0x1fb22f9c441088e 0x17ce2f9879d0886 0x1a4e3eb84530f2d 0xf1a352c4530f29) (w 0x1f6237cc2d305aa 0x1ff22f9c5f30d26 0x1d042cf4693864a 0x10bc18989de8f2f)) (q (w 0x1f5e18c803e8f37 0x2bc23ecc31909d1 0x5f43c287a10746 0x2afa3f6c16f030e) (w 0x3e40934829855e 0x87c0cb48a18066 0x303a4f7c22311c7 0x2b42509c3b10786)))) (q (q (q (w 0xf9c21985cd01a2 0xa0c0cb4a639302 0x2b4609287c0957f 0x202a572c2d1171d) (w 0x3082578c2d10696 0xc4c30f4b4b8a7a 0xc5401f4b57885e 0x11ec49c85a296e7)) (q (w 0xe5440d881f0e82 0xad62f882b4971f 0x158a5f3c5850c7d 0x21bc2744c17839e) (w 0x6401f4c1989ca 0x25cc1dc822898af 0x31e6071812898e7 0xb5a63dc5d704c5))) (q (q (w 0x10442724c7d8bf6 0x7dc2d54c7f8c36 0x2efe02a8bbe8b57 0x253a502c5ef1409) (w 0xeb4601494f8c92 0x2da63238b689807 0x2e824a4c6491291 0x131c36f44c5898a)) (q (w 0x2c362608b0c8dbf 0x29823adc6510eb5 0x19245fa4a618ca2 0x2d2e0c88b4a9743) (w 0x1dda4e6c64d1399 0x131c39847778c8e 0x2ab62648aac8e63 0x207a3b8c2d10ee1))))))) (q (q (q (q (q (q (w 0x19443f6481f8ca2 0x2e3e2618b8e8fdb 0x25604a8007012d 0x25e07e800901fd) (w 0x2c3207ec6511355 0x130452840ff8c96 0x29462618c1c9357 0x2a423adc4c30eb5)) (q (w 0x130c40f4a918c9a 0x263e263898e903f 0x1cba386c64b0e19 0x1934561472f8c92) (w 0x2c363288b8e9587 0xb841cb808706f1 0x18142e744c18982 0x11ec23a4b8f9302))) (q (q (w 0x206427a89ec97eb 0x3076276850693db 0x6a2640c33f121d 0x164a0d4c0290a1e) (w 0xc94512450f85a2 0x320e17085088b27 0x1522287c50f0a8d 0x1e12642c51315a6)) (q (w 0xe64643c7b9031a 0xf1c2704c89872a 0x322e16982d50816 0x11162af84450ab9) (w 0x224c55780611549 0x21604280a6954b 0x32363c583990f91 0x1f0a335c66b0b41)))) (q (q (q (w 0x323e28e851f0c32 0x146a648c2a516d1 0xd0c32a4c239846 0x22f426e4c93800e) (w 0x325e1928554992b 0x10ca2e9c5d70ba5 0x6043d04c99881a 0x162c2ff8b3c9937)) (q (w 0x1e603c81fc993b 0x1b0264fc40d0c05 0xc5c5ba46c18822 0x147c30745458a8a) (w 0x32861f889d296eb 0x187a651c5f50c35 0x8543c24ca5862e 0x143e2878c20994f))) (q (q (w 0x2da25fac3cf17e9 0x18ba3bdc6470ef6 0x1c0c3b684631462 0x1eca518c7811036) (w 0xb843774ca985c2 0x32ae19f89e28ddf 0x1f04656c1250f79 0xa2429b861e995f)) (q (w 0x111c077881c9963 0x8d4136481d84fa 0x18646328abe9967 0x264e4c9863c957f) (w 0x4ac1e7893f0531 0x1f2a49fc47708e2 0x18d42d847cb8342 0x14f430f46358c32))))) (q (q (q (q (w 0x162462385b298cb 0x32de2fa82d7196b 0x162465ccca305ad 0x187c29d8cb70c76) (w 0x18ec2d48618996f 0x32f640882069977 0x80a65dccbb196d 0x65a3a7c5c10e9e)) (q (w 0x319465d8cbf8bee 0x2d0265bccb7043e 0x65a5a0c5c10a3a 0x32dc65dc2ad0562) (w 0x88c29e86349983 0x139231accb71982 0x24d41354cb790ea 0x65a49ac1a118ea))) (q (q (w 0xa0c1448cc18b16 0x13b449a4cc38c6a 0x100c52b4935846a 0xc2c0d9852d06a6) (w 0x142c2aa85c50b82 0x75c49a82030a0e 0x24a4413887b09da 0x9ac35388f30d56)) (q (w 0x2cf252bc1a1046a 0x87c31a85b10c2a 0x18566618c630562 0x258a03cc1e100f1) (w 0x193c33346358342 0x59c028807a92c7 0x193c4104b3d82da 0x331609887a09987)))) (q (q (q (w 0x1352663c4c70f65 0xdda664c4530c9e 0x154a431c20510c6 0x1912665c569063e) (w 0xc4c4024a4f949e 0x333e1888804999b 0xb22668c6490efd 0x8cc1384cd384e6)) (q (w 0x335e07c800c99ab 0x59c0b18075096d 0x25661ec895899b3 0x81c42181a10fe1) (w 0x336e2b58c748fe3 0xde266ec0d10865 0x2e942324cdf85c2 0x33860c284e8974b))) (q (q (w 0x15ca671c4870d8d 0x121c36945738736 0x113c4d94ce58916 0x338e2458ce29367) (w 0x339e2ec85e11865 0x197a5f1cbe309a9 0x141a674c27b04ee 0x2444654ceb8342)) (q (w 0x33b624084d88123 0x63a677c33f17ad 0xd045e24cf1908e 0x33d619f89d699e7) (w 0x33de0478341070d 0x18624eec33f13b9 0x2ed43224cf98a5e 0x33ee19a8562976b)))))) (q (q (q (q (q (w 0xce42b14cfd8b02 0xcfc4324cff8b02 0xecc2744d0190fa 0x139425583b89a07) (w 0x1940524d0589d2 0x18c42a6846480cb 0xf3c2eb8a3e814b 0x28fe51389728a9b)) (q (w 0x2d1a683c49d1489 0x17b46304b4785aa 0x19241d18cec98c3 0x34260a084e099db) (w 0x179a685c4831781 0x126c4324d0d8806 0x14ec6164d0f836e 0x344e2f4863c9a23))) (q (q (w 0x199a68ac2a10cb1 0x13ac63a4d178906 0x142c185852c9a33 0x66c135452d8a0e) (w 0x6346814d1b84f6 0x347627985069a07 0x7540cf819b12dd 0x113c26a4d1f83a2)) (q (w 0x24ee0eb893a9a43 0x1c6c00984f30a15 0x196434484ee9a47 0x170468685c49a4b) (w 0x197c344875909de 0x176c2e047598cb2 0x343638c818f09de 0x18f2693c537157d)))) (q (q (q (w 0x15fc2d94d298bde 0x2ac60c68ab09a57 0x1392696c3b10b69 0x1744874d2f8962) (w 0x115a698c5671212 0x158a22bc6870df6 0x31b237dc1ed03ee 0x75c1494c6d8776)) (q (w 0xb741c983749a67 0xb7637086d30662 0x18f2198c3c11279 0x15f2370c29b08f6) (w 0xf042da4a8d951a 0xcc454443c18a62 0x2a2629f82d68663 0x24c269acca509c1))) (q (q (w 0xefc43a4d37864a 0x34ee0c484e49a73 0x5aa69ec2d90a31 0xb8447d4d3f80a6) (w 0x17242e586d09a83 0x350e25e85c28b93 0x1e3a6a2c31b007d 0x1e1e47a8787072a)) (q (w 0x2b8247ac6490fd5 0x8942da4ae18902 0x1e52112c3b50a7a 0xa1430d4d4781de) (w 0x161467d4d498bee 0x352e3a385a499f7 0xbea441c1a11105 0xd8c1e24d4d8a3a))))) (q (q (q (q (w 0x31de63b87c49a9f 0x1b4a21ac3030869 0x1422244c48d0912 0x337a284c1a1197a) (w 0x27225cdc1a11736 0x14bc30f4cbd8456 0x18bc1ab873a9aa3 0xd3c232473b8c56)) (q (w 0x11fc4da86671132 0x354e0398168869f 0x50a6aac255032d 0x5926abc0070012) (w 0x326acc4a101ca 0x34726adc13b0272 0x38c0914d1d8d12 0x23a647482709abb))) (q (q (w 0x34826afc2351391 0x17b430d4d218726 0x225437886ee9ac3 0x22560d08c828ddf) (w 0x1f363e6856b0f9d 0x1712641c0e50245 0x30826b1c23507b2 0x1f7a6b2c5b103f2)) (q (w 0x196a6b3c7fd0902 0x86a6b4c133026a 0x1ac413f4d6b8b36 0x35b62b48a1a8d63) (w 0x23aa6b7c5ed0c31 0x21ac31548eb87a6 0x71c0f6819690d7 0x35ce0d08c1c9ae3)))) (q (q (q (w 0x1fea6bac2b11939 0x35de3fe87f90c2a 0x16426bcc2231975 0x1efa6bdc195055a) (w 0x1a741038ca7994e 0x194432588009afb 0x1fe60eb87f89aff 0x36060c981950451)) (q (w 0x1f125f7cbef0f09 0x1cbc3df494f929e 0x66428c4d838f8a 0x5cc3d04d858a3a) (w 0x15fc5c441738f2a 0x2f240f98aae9b0f 0x362610e819683e7 0x362e3c281770f29))) (q (q (w 0x1f363e987cd0c61 0x58c0b4841301cd 0x60410e82c89b1b 0x364619f88de9b1f) (w 0x35d2204c4090ead 0x15fc2224757832a 0x237c4848c929aeb 0x364e1ca88209213)) (q (w 0x1bc0fe82c702d9 0xd1c2b24d95855e 0x7c60f8807703f6 0x363a2b2c35d00c5) (w 0xd8c25b4d8f855e 0xabc037816a9b2f 0x11ca0b5cd9500ba 0xd0c5a74d958276)))))))) (q (q (q (q (q (q (q (w 0x2a546798872969f 0x2d0c41785e51432 0x30ba2f2cc8505f2 0x2a4a617c70b072e) (w 0x33ce17c8a19081a 0x2d4a5ddcbbb0b21 0x147c4154b538562 0x161c2ff8b529b33)) (q (w 0x326430045ff8562 0x206c31187968c03 0xe5428f89cd103e 0x88c2998c208f2f) (w 0xe7c2044c218322 0x262c4e6875d0736 0x102628f881b1986 0xb2264cc1f70451))) (q (q (w 0x36760be8d9b9052 0xb226cfc0990169 0x1d1c6084da18416 0x147c4864747842a) (w 0x352e28f8d4a921b 0x1f826d1c56b1375 0xc640204da59292 0x3622020c0af016a)) (q (w 0x132466f4d898442 0x30d62638c3499bf 0x1d5a685c4bf1a15 0x6542ff47578c2a) (w 0x15ce32485728bff 0x312a4d9c4c31365 0x12fc6764c4b8c9a 0x34863278d2099db)))) (q (q (q (w 0x1c82486c64d1219 0x65464e47218952 0x34461698d10993b 0x2b82681cd03036d) (w 0x193c5f14ae18c96 0x132626486ee97c7 0x3482377c64f1365 0x131c63549b38986)) (q (w 0x1c862f78720898f 0x2b823b5c6490ed5 0x130c16e44bf897e 0x130e09889a685bb) (w 0x221c31e8aef18f9 0x2b862b587e8934f 0x1e32635cca90f75 0x1e360eb87f9042a))) (q (q (w 0x30ca3d8c1310f61 0x15ac66d8849108e 0x21261cc8cde8ff3 0x2e82397c3990e5d) (w 0x143c45d4ba18262 0x2f862208be08a1f 0x4a2619cbef0f71 0xba23ebc4e90fae)) (q (w 0x183200ac507002a 0x205c053860f021a 0x30443a587450ce6 0x18aa053c51f0732) (w 0x2f02086c5df0922 0x1adc37e82951466 0x30ac66784e885d3 0x1ade1f889de8ce7))))) (q (q (q (q (w 0x23fc58781c10bc9 0x85439745e59686 0x1cbe1f884708dfb 0x1e143d983991b05) (w 0x28ce60787bd194e 0x1e843db84851741 0x28cc3df4ba18f7a 0x304656482d69467)) (q (w 0x31f621b89791229 0x1ef2648c4851921 0x21d431f4ca99086 0x1e1405387b29a43) (w 0x1efc3e187bb0f2a 0x1e12053cc0f194e 0x360e3ca87a102e2 0x120c3ad8867098d))) (q (q (w 0x33143db4da78262 0x36861398da09b53 0x337a6d5c2d913d1 0x23c6494dad872a) (w 0x36c609d8b589b5f 0x36ce176887705ad 0x47a5bbc08f16ed 0xdea6dac0dd02f6)) (q (w 0x65a281c2090a06 0xf9c2e84db7806e 0x36ee0bd81629b73 0x2d7a6dec4a708e9) (w 0x1da416b406180c2 0x244c0f78c9c96bf 0xd7c4ab49139aea 0x32764ed838305a2)))) (q (q (q (w 0x2f526dfc3150605 0x23dc1c14bd584aa 0x35406b85d49b83 0x1ef426387b29b87) (w 0x371e45f84b69b8b 0x33da475c3dd11d5 0xfac0a04cf7876a 0x331e66387b69b93)) (q (w 0x261a517c49d145d 0x5044eb4dcb82aa 0x5041c14dcd836e 0x36e62f78db89b9f) (w 0x373a6e8c05b0711 0x373e0db83e7085a 0x2e860db81851741 0x5042168dd11b9d))) (q (q (w 0x13826e7c1b707ce 0x10ca6e9c1b710ea 0x375e0a08dd587ce 0x343c45589371445) (w 0x21940db887d168e 0x29dc4954b478016 0x1db4406877913d2 0x257c2384a7789da)) (q (w 0x29de53b8a9092bf 0x11c2687c42d08f1 0x176453b4dd98676 0x18ac42d892a94ef) (w 0x190c3354ddb8c86 0x2d340a08dd28cd7 0x32542b14dd3836e 0x377659083c6992b)))))) (q (q (q (q (q (w 0x373e2178dcf0019 0xbb44ab83690e11 0x2ac2d94ddf993a 0x378667e83870157) (w 0x11da6f1c3130605 0x326f2c341134a 0x37641a44de79726 0xd241a284709bb3)) (q (w 0x250628e89409bd3 0x37ae3bc823511e1 0x28ca51dca3b0691 0xf941dc89730c42) (w 0x28ce0db887d1476 0xa6c4798b99130d 0x85442186b90d2a 0x1e140db81d7181e))) (q (q (w 0x1f0451987c5046a 0x1efc1dc83cf0f7a 0x21f451d83e512e6 0x2fda35cc6ff036e) (w 0x10cc519c4751bd2 0xedc4b983e513a6 0x28ca5ccc87d036e 0x6dc4e9843313f2)) (q (w 0x305c49f4a3390fa 0x24fe0db835b13ca 0x305e13e818b0f29 0x1e0c4254de9836e) (w 0x24fc47882d70ea6 0x1f0c6f485d9046a 0xf941e784e50f82 0x1bfc43e86b91466)))) (q (q (q (w 0x17450f4783836e 0xd6c4f28c130ac6 0xf941dc87831bba 0x13945cc8a3307e6) (w 0x1ae437f887d036e 0x176c69247838c42 0x17140d982170a3e 0x23cc2d1859f0b86)) (q (w 0x32cc35586a7117a 0x37a42b4884b01d6 0x190c3e18a7316b6 0x21f4272854b071a) (w 0x8d40db83b90f0a 0x245c49f43b98f82 0x24122e1c1b713ca 0x185c1398cb30bae))) (q (q (w 0x212c18b8ca501d6 0x8d41dc85c305ae 0xf3c5cc87bf0f82 0x1e0c3e28a3307ca) (w 0xee643e86b90dfe 0x1f040db8c171215 0x257c37f45c38f6a 0xf940a046b98772)) (q (w 0x6dc37f86b90f07 0x17643e046b98772 0x170c27249058f8a 0x1ae43e187c5036e) (w 0x1d0439589309217 0xdf4288851d0b3e 0xe343218471063e 0x6dc1d887bf0ad6))))) (q (q (q (q (w 0xfb449b8a6a922f 0x2fc43e28141122e 0x1ae43de84fb1216 0x245e1dc81b70dfe) (w 0x1e8433482a5125d 0x22c44cc81850e6a 0xc7c3de81b70f82 0x1efc23a84710256)) (q (w 0x2fc437f87c50762 0x245c3dd81b70772 0xfb449b8966927f 0xec41d58917127e) (w 0x1ae41dc86ff0282 0x29aa1f6c1b71216 0x242c5f883ed16aa 0xee40db86ff0282))) (q (q (w 0x242e0c281b687db 0x106413e89c10f29 0x4f406484170bae 0x1ed43e082351216) (w 0x1bfc43887c30282 0xee40db86b907da 0x2d1c511840d08ea 0x1bfc1d88141074a)) (q (w 0xee40db86b907da 0x24bc46885c48833 0x24043e084eb046a 0xa6c0aa812b027a) (w 0x2f5c23b83cf0c7a 0x34044168b5502ab 0x1ae40a088710832 0x6dc1f683b90dfe)))) (q (q (q (w 0x34040aa882c8833 0x10645f88a690bea 0xe9435c814107da 0xee437f83b10756) (w 0x2dbc5fe4155836e 0x20343bc88170a0e 0x13b42cf87410e8a 0x17942b587bb0a3e)) (q (w 0x1bfc1c683b10f7e 0x6dc32187bd09f6 0x1f0c2ec8cc710ca 0x379a1dcc1550f82) (w 0xfb643983431062 0x6dc00f818b01f5 0x331c17c84371726 0x1474520441990ca))) (q (q (w 0x11bc41f85190f2a 0x2e4c17c8643001a 0x139235cc865198e 0x1ae41a189510832) (w 0xf3c2df87790eba 0x6dc2f28a1909d6 0x331c3e187c110ca 0x329c2d2441982aa)) (q (w 0x37a43078765117a 0x1eec28f864309ca 0xee41c683b30832 0x1f0c3e087c50bb2) (w 0x6dc37f83b10f7e 0x3ea1dcc155198e 0x10dc30d8025022e 0xbe46798b9311fe))))))) (q (q (q (q (q (q (w 0xe0220cc865198e 0x187c1c0c2730342 0x3ac16c871d0a3a 0x13b42068433085e) (w 0x15ac20c87bb12ce 0x1f0432187bd09f6 0x1efc1c68b210f8a 0x331c0db88650282)) (q (w 0x21946798a6a8d73 0x73c64a471d998e 0x329c13786a90d56 0x1eec3df86430342) (w 0x10bc1be896a8d53 0x1c7427c8967081a 0x13944a281410d72 0x6dc1dc84e11642))) (q (q (w 0xee60aa8cc710ca 0x183c3ae880d19d5 0x37a43218a230bae 0x13b41dc83a510e2) (w 0x1eec28f87c10f7a 0x1f0c27d88650bca 0x6dc37f83b10f7e 0x374a355c155198e)) (q (w 0xeac43886ab0832 0x331c27d86ff0762 0x10660aa81b70772 0x21944388cf30e2d) (w 0x55466381b70772 0x175c48c82928d57 0x19a440b860f046a 0x73c2cf874b0e8a)))) (q (q (q (w 0x190c2ae85670ad2 0x21c46f4838d0f82 0x1aac3dd851f09f2 0x1bfc1d887bf0f86) (w 0x331c0db83b90832 0x103438b441982aa 0x50420c837d085e 0xee443286ff10e2)) (q (w 0x10660aa8cc7036e 0x21c420c871d1ba5 0xee437f83b10756 0x5560db8155198e) (w 0xfc437f895f1475 0x351c13643b982aa 0x106639a87b50d5e 0x6dc355c18d194d))) (q (q (w 0x2f5c4eb800c8d73 0x168a38ec87d1bca 0x190c3958741194e 0x1efc2b589310f7e) (w 0x5041f58471063e 0x554270838d0766 0x1f140db887d128a 0x1ed239ac3b90f7a)) (q (w 0x1c840a047659a8e 0x1bfc468c3b1074a 0x6dc39a83b910fa 0x20b451943b982aa) (w 0x1cd61dc815507e2 0x34044168dc90e39 0x6dc1dc873510fa 0xcdc6f343b982aa))))) (q (q (q (q (w 0x174a38ec8731372 0x190c136860f0456 0x1cd66f484e48ba7 0x1d1435788170ba6) (w 0x1f0c28f859f0e96 0x1eec27b89ff0ad6 0x1c840758a190f8a 0x5046eb87bf07ce)) (q (w 0xe341d883ab074a 0x6dc32187bd0dfe 0x5541dc8865198e 0x27fc39a87c2874b) (w 0x21940a083e71432 0x331c37f83b10756 0x1aa41dc81b702aa 0x3ac2178a1906fa))) (q (q (w 0xecc0a08dd707ce 0xe9437f838d0762 0x5541dc8865198e 0x376c3dd4155836e) (w 0xf3c2eb85350ad6 0x2d5c30d861f0f7e 0x13a46f487c31626 0x1f040aa847b036e)) (q (w 0x183a1d2c2730f8a 0x1abc40b826f1282 0x2a4407587750ee6 0x314c17987bf086e) (w 0x55423d81b70c86 0xee63e285d90f7a 0x126424d879b141d 0x183a2e9c1b702aa)))) (q (q (q (w 0x24ac3bc875d171a 0x29dc3df85d3079e 0x176424c847b0c86 0x5540db849b0f8a) (w 0x126c1dc87bd0f76 0x55424c849705ae 0x175c53545d3836e 0x15ac3dd83cf1bb6)) (q (w 0x256c3df85350f36 0x13a42e987c31626 0x13ec3e287c108f6 0x125c16b87bd074a) (w 0x5540db849b0932 0x174e27c8a48874b 0x2d5c30f84690a6a 0x13a46f487c31626))) (q (q (w 0x125c24c82d70936 0x9cc1d281b702aa 0x22e400d81a68d53 0x6e2988519063a) (w 0x1d741378d850c1d 0x16fc3a987790d5e 0x3ac00d8a4909d6 0x10bc21b83cf08d2)) (q (w 0x6dc24d864305e6 0x1bfe16288b68b7f 0x1c8621789d30f36 0x15a43158deb0ed9) (w 0x1c841e784690aba 0x16fc274847b0c86 0xb5c24d87c50bb2 0x5540db8499092e)))))) (q (q (q (q (q (w 0x10cc0758cb28e43 0x126c52484690e6b 0x1d9c35781b702aa 0x1c843df851f0c1e) (w 0x190c2df87bb09f2 0xe9424b849905ae 0x126c3e285d90d52 0x16fe3e08155036e)) (q (w 0x1e6c27c84691491 0x1f0c589895b0a6a 0x126416b849b0b7e 0xe940db8155092e) (w 0x12645d382d6874b 0x6dc0aa83a5092e 0x2d5c08b8c42874b 0x10cc42089fb01a2))) (q (q (w 0x126416b849b0ce6 0x55424e83f1092e 0x333451b45bf836e 0xb5c24e849b0ce6) (w 0x6dc0aa84970932 0x26b430746a9874a 0x2034357875d04da 0x37a428f89e90e4e)) (q (w 0xe045ab426d8c86 0x1aa43df826d0f86 0x127433985bf09d6 0xb6424d843301d6) (w 0xb5c40282f30f76 0x6dc0aa84970932 0xb22136c3a507e2 0x64c0ca880f18e6)))) (q (q (q (w 0x9f43ca80c70252 0xc6426f849d04e6 0x6dc24b849905ae 0x1f0427d83b88703) (w 0x66427586dc874b 0x5541d285191492 0x1f142ec842f079e 0x29243de43a58f82)) (q (w 0xe943dd84f914ee 0x1f0c1f984690702 0x212c590842f01d6 0x126c3e287c108f6) (w 0xc4418b89730f7e 0x55424b849905ae 0xb5a1c0c26d036e 0x12641368381199e))) (q (q (w 0x9b60db8155092e 0x5540db849d0f41 0x21f42e188588703 0x5540db849b0f8a) (w 0x37a427443a584da 0x9b443e815510de 0x15ac54743b9836e 0x2cfc30787bd0ebe)) (q (w 0x190c3dd84f90a3e 0x24143e2887d08f6 0x1efc0aa81b70936 0x147447345bf84da) (w 0x13ec3de85110ad6 0xee42df82ef130a 0x190c48283a50f7e 0x21bc24d87c508f6))))) (q (q (q (q (w 0x125c24c82d710fa 0xe9613681b702aa 0x151418f88b11331 0x2c4c3df85410f8a) (w 0x26143de85350f76 0x1f0c24d895b0626 0x125c24c82d7074a 0x6dc43e815510de)) (q (w 0x1db45e5451184da 0x190c288872b0a8b 0x1ef42b5838108f6 0x21bc4ad8313130a) (w 0x1f0c58987bf10fa 0x125c24c82d7074a 0x6dc24d826d0f8a 0x11a44b643a582aa))) (q (q (w 0x283c27b831313f6 0x125c24c849b18a6 0x16fe18986fe8a23 0xcfc4c28dcd05de) (w 0x21f443788590a22 0x55424b849905ae 0x144613683a5036e 0x27ec27582a511ad)) (q (w 0xbbc1c1831f08d2 0xb5c43e886f08f6 0xe941c084970932 0x1f1428887bf0ad6) (w 0x5540db849b04da 0x13a435c8c4a8703 0x684456880d0e82 0x55443e886f05b2)))) (q (q (q (w 0x9b43df87bb036e 0x27ec23483830b87 0x1ef42b5838109ee 0x21bc24d87c5092e) (w 0xe940db887d02aa 0x9b428887bf0f86 0xfdc5e984788703 0x15a42b18061001a)) (q (w 0x1d7430785d70b86 0x1eec4f4851f101a 0x373452584eb05b2 0xe0419f8a4d130a) (w 0x126c32185110f7e 0x55443784970932 0xee41d281b710fa 0x29921c0c26d0f86))) (q (q (w 0xee60db84e90a6a 0x21bc1c08a6509d1 0x9b443e81b702aa 0x340c15f80788a23) (w 0x17b40cb866b0416 0x11a41a085cd0bae 0x13a424e847b0706 0xe941dc84f70b1e)) (q (w 0x1504189851d10de 0x2e043df856b0a22 0x126c3e287bd10fa 0x125c24c82d70702) (w 0x1e613681b702aa 0x1e44c2831314c9 0x21bc16b838109d2 0x126424b826d10fa)))))))))) (q (q (q (q (w 0x26e203cc155036e 0xec46ef887306ba 0x331c4328155036e 0x29dc3dd426d80f2) (w 0x13ec13687bf0bca 0x1f043e1847b0f7a 0x331c5ae88750f8a 0x1e40db815510ca)) (q (w 0xda443989568703 0x1abc65943a586ba 0x3ac2b4862b0eea 0xfb42198de912ae) (w 0xe9416b840b09d2 0x219423d86430762 0x55443a87c50bb2 0x1e466387c3036e))) (q (q (w 0x21d41ae8a488773 0x18d224cc1b702aa 0xb640db84e91bd2 0x102c219842f01d6) (w 0x13e428f849905ae 0x1f0c0aa83ed0f76 0x2d741c083b90f7e 0x1e43e08865198e)) (q (w 0x28641be85d28933 0x12640a0840b085e 0x2d7443a83810772 0x331c4328155036e) (w 0x2e121c0c0790f82 0x6dc1368875095a 0x1e4663886502aa 0x1f1403c8ba084db)))) (w 0x1efc0db815510ea 0x2e1c0db84e904da 0x9b603c8cc710ca 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,218254266155014),(10,59485062437019035034756677438475403335),(13,1085494517749588166),(22,25390246351217788077613065),(23,1058466322915647630),(32,435805674616520401644369838214),(48,114363102224523),(50,370240508544743051130977787889309098033158),(60,1794143),(66,673463562802440916150167601159),(72,1040445877024596103),(74,13825605775),(75,14362542231),(82,517286689427102108695301729244003095109658),(83,5030631862445306618696732567830560),(85,72846488431826940227346566),(98,129660319644891343849947155),(99,64079857652130375701569672),(112,56826191963904516446904460),(126,13577312604388663763017),(127,12987070831177098764368),(134,114852675792889122365546525),(146,16309379303),(159,14631010459),(160,123709286916303),(170,1802335),(181,71334740757916602867024011),(185,85772108308513),(199,222104838832168),(206,1612355193965133865),(210,1121524415823773900),(212,15637995687),(219,1835103),(220,124523196595302106745061384),(225,1085495067505270953),(236,1630361895557480459),(245,128452353101016640017219596),(248,581900130816645208529855160458),(249,1094503917571096749),(274,1121528812259319953),(290,181972664418344),(294,126034796609696959604080660),(301,133605830893749),(310,136355147022431),(346,1139544311152943261),(347,1139540462862180509),(359,220457719136328),(366,67797402372312750923445173886997069834),(372,8377239354493023094520142836768794),(379,8892398125847945208020),(381,1044936275129999447),(400,27506161805062804009533446),(403,127007620407462),(408,76473450484245341574242449),(420,8634067138824709456076),(423,38689205319406831163146266),(426,63145794036037720617211347521329856569),(448,16644980831),(456,888879638002563292213115723846),(466,614091105420609666620350636232),(480,1085494517279621265),(484,1080987069898670224),(485,113809252556943),(493,27506272503542194532073478),(496,34457559077345613054541842),(500,990912328974876819),(502,1058472920455184591),(516,21270163250965454835942610633312895008),(522,14161445043),(524,1634924322680668210),(527,132506990542897),(529,166033436753934),(536,968389381894381715),(538,69521167673662057521266822),(542,138555109933185),(546,129758144512172),(550,38689869460746878073749542),(555,36271058496239748084465688),(566,203417436708962),(567,118210788909194),(580,1837521980522823709),(586,37480131907821365445066780),(606,16711614581),(607,563013731606028348),(608,12322888965331752706065),(609,38689205305894383349137437),(610,12618090910408166268950),(611,12765628834750780792858),(612,8376917447770257617167462351634511),(622,13577871061738244931632),(641,6775072554536879025069517388988430),(644,468430990793375758),(647,623996742093032377854448730280),(660,37783396483989687744757812),(662,891425031574052344718489354278),(674,15200693646215699202077),(678,4969712802281476021418593589100570),(679,1630361895557636173),(690,66800715464475091397607563),(697,13577366650333038387277),(700,33853944816845430664527916),(712,9335151511563211866284),(713,316950432973898964300431220765),(725,130307833077937),(733,7708172398800220013494627191185437),(735,72846267088928949446910086),(740,136905506840755),(753,36272091640008665385730100),(754,74962330121229603585056975),(761,1117015867252736089),(764,136903493353653),(767,1139547061408850093),(768,9150688575523980214422),(776,4722911482202540408888),(778,16980582641),(794,468430990793441302),(802,28992077918),(809,213856219643910),(810,8486466158039661658246),(811,216055242899462),(812,213308745809960),(813,222652312666118),(814,224851335921670),(815,224853617901608),(816,138555109056627),(817,3449143),(818,990912328437547147),(819,4722803383716721328160),(820,3547451),(824,3514641),(825,76171292766769587997114524),(826,216057524879400),(827,3318039),(828,3514649),(830,3318043),(833,3318049),(834,218256548134952),(835,216059672625224),(836,3187043),(837,3187015),(838,139104933011640),(839,3219787),(840,218258695880776),(841,9298212923638247186507),(844,20335034462),(846,3547439),(849,3318091),(850,83571004678233),(853,131956496146481),(855,3547447),(856,4427475311459307946008),(859,8966153568148090634440),(863,2842939),(864,623997044472097268399620202696),(866,1090000867430719627),(867,222656742391880),(868,195168951697480),(869,563003285842886688),(870,34760011924705549935132694),(871,23287824478),(872,136905574211810),(873,224306009833544),(874,132506990543009),(876,32039633624114613744893962),(877,1139547611231772903),(879,100949254004974105169363023),(880,139104596238397),(881,3023183),(882,2941263),(883,3481935),(884,3514703),(886,3187027),(887,12987052816778052313120),(888,3383639),(889,2842967),(890,3449175),(891,3514711),(892,1080981022584717456),(893,129206173704365),(894,4612194984014454595598),(897,3514715),(899,1085496717980950733),(900,623996742093032377856596476104),(902,37782916796577929243131933),(903,299615645461932319828600889361),(905,213310893555784),(906,1414199008578387997),(907,139104597278881),(910,70730683825120790760251526),(913,3800470670434315419686),(918,2973999),(919,1094495670428688586),(920,32342381650910976496230442),(921,2974031),(922,1396234096078643256),(925,63140926257732844179407098236942032968),(927,9003105606939157643476),(929,98416425255046),(931,4722875446808451604497),(932,1085489020191482032),(934,936862532081139847),(935,35063091961341453757923366),(936,986403230916870298),(939,139104463233197),(940,61479310120983581885907971940762877992),(941,12987016787981905813536),(944,13872496542763753201752),(945,3449191),(946,14362542103),(948,76473708761179823231574216),(949,4612194984015461744688),(951,4722929492203003412509),(952,8486488679886492393677),(955,4612231017210527285304),(957,4612231017210527318076),(958,28186771550),(959,28455207006),(960,28723642462),(961,8302021239699354034383),(963,1080977169931051089),(966,1080992563093446699),(971,2596457950851410630761258081255503),(973,1049465171444646094),(984,1134992876326576155),(997,126457662259239),(998,7707939643711617773674649356976188),(1003,557128634464950065476003823750),(1004,123708548317321),(1014,106391412666798571898282078),(1016,1360215745761771534),(1020,63145794622824019616750662465285308460),(1026,133605361377478),(1027,1008885488952279089),(1028,12322934001327489499206),(1029,113813011112078),(1030,3383655),(1032,2941231),(1033,94017909022854),(1034,1058459725644046478),(1035,3449209),(1036,1094503917638443206),(1037,27717009502),(1038,4722911475605000470553),(1039,508960090381549647),(1040,4722803383716452892704),(1041,316949223900487379383126261798),(1042,131951059804241),(1043,3481959),(1044,12684951709),(1045,4722911475605470642232),(1046,1058466873409683663),(1047,9150666051479267770566),(1048,118211460325511),(1049,133605831098514),(1050,116562259992721),(1051,954876934080757899),(1052,37480722275689318188646449),(1053,166033168400426),(1054,114852675792886373519163437),(1055,118210788794503),(1056,1094498968963571890),(1057,166033436835854),(1058,1135043461982617785),(1059,1711436585998581813),(1060,100949475365900790123339790),(1061,118211527385238),(1062,1094498968963571858),(1063,12416606354),(1064,1139543212648366288),(1065,9335043381186522202252),(1066,15101296793),(1067,1139547611231568050),(1068,132506252337312),(1069,3121523),(1070,12684861564),(1071,3514721),(1072,132506252288160),(1073,28412708595820634847920142),(1074,14631485535),(1075,2892123),(1076,3416379),(1077,12802616916633994494044),(1078,75264192078228706078015510),(1079,1013431426891784399),(1080,139103322103968),(1081,1040449725382910154),(1082,139103322218696),(1083,1139531116141191322),(1084,139103322202272),(1085,3481903),(1087,94909679945352030904270908),(1088,117658147283078),(1089,576517383460880398),(1090,1950171898013155366),(1091,139103053766856),(1092,2892119),(1093,3416445),(1094,127008761233542),(1095,194067023839246),(1096,1139547611231699122),(1097,1094504467595583658),(1098,1612345848116207695),(1099,1139543211977187537),(1100,3416411),(1101,16912490617),(1102,968388282987126926),(1103,139104933011688),(1104,7932928706946014584967),(1105,16644833409),(1106,136355549806721),(1107,1139543210634641553),(1108,936862535235272838),(1109,990912328639307915),(1110,13208413754460270542886),(1111,128650578813027),(1113,8634085096041432768608),(1114,66196252509633430609363084),(1117,9150670557827942449320),(1118,3481969),(1119,133605831188693),(1120,1135030266030686301),(1121,1139539913106604205),(1122,1135039063399211180),(1123,1080987070167130256),(1124,1085481323207401670),(1125,1040445877024571527),(1126,1414199009651957786),(1127,3449203),(1128,9335147004664445804751),(1129,6494024117452704669832),(1130,986406530189934742),(1132,1918659564042247618570),(1133,986406530055766216),(1134,121510196502728),(1135,129207784521866),(1136,968388282986676362),(1137,132503232192680),(1138,113812742193233),(1139,316950433453554850310979813432),(1140,225203073663025166),(1141,34759827421229969580310534),(1142,1918659564040838266886),(1143,1693419988130209817),(1144,13651153631026661179442),(1145,3416435),(1146,1080987064529297504),(1147,132505379938511),(1148,1058470171944542317),(1149,196819494387782),(1150,3121467),(1151,1040455773166624934),(1152,129207784136843),(1153,1058466322848465038),(1155,72846488503903778604712080),(1156,8671005666816961405130),(1158,13577348635934461796369),(1159,986402131404865678),(1160,113643491664804369251631160),(1161,9335169527061703123170),(1162,1040449725651321031),(1165,139102985822269),(1166,1139544862318485724),(1167,1139531116342493384),(1168,1040455773166624902),(1169,1666447868322136114),(1170,139102986403957),(1171,139100838338653),(1172,3481963),(1174,139104060407989),(1175,172631043571738),(1177,3416427),(1178,517973337956999224),(1179,1103514963975757970),(1180,139102986403949),(1181,576519582484234290),(1182,1085497268072218825),(1185,186372858675272),(1186,132506252443855),(1187,1058466323049865370),(1188,14020088508102268911676),(1189,118211393167510),(1190,1094495120404332698),(1191,13577938607485915627568),(1192,1040449725315760270),(1193,123709890977992),(1194,1085485721589465289),(1195,9150670557827942711496),(1196,1666395641519759447),(1197,1135044011537268948),(1198,113643749955257344492765209),(1200,197366095593494),(1201,4464548966684787605536),(1202,16711614569),(1203,1121530463741853896),(1204,1914089222441615402),(1206,1085491219147604166),(1207,229707772936142854),(1208,6383294111765882896523),(1209,132506252378321),(1210,128107333427404),(1211,1878064824006098994),(1212,15101173920),(1213,3099395317540793450536),(1214,106389641527148872540094481),(1215,133605361377430),(1216,133605831123122),(1217,1135044011537268957),(1218,1058466322915647686),(1219,1139544861244612796),(1220,16712106153),(1221,4722803383716721393696),(1222,4722789871818260496410),(1223,4722848418613416312911),(1224,563003285842837578),(1225,139104597278893),(1226,9298244509318241820880),(1227,132506990739625),(1228,13356005721448725102666),(1229,109412682498185),(1230,1121528813870252208),(1231,515043509127709532471063355532),(1232,1040449725517127830),(1233,12765709902292852490266),(1234,114363102093451),(1235,626472622208528145703354466485),(1236,1139539913509396685),(1237,1540284404713799705),(1239,13577312604388730871887),(1240,98416492470406),(1241,12987052816778924777545),(1242,27918336094),(1243,38690238350587407785787421),(1245,4722929496601989464156),(1246,55616491349509745386070151),(1247,15200693646216236204092),(1248,139103322103961),(1249,4612194984016132948048),(1250,15101198489),(1251,1121530463809020113),(1252,576512433376870426),(1253,576512432705716250),(1254,4464634545523806421080),(1255,576512433108434966),(1256,4722911470107442429977),(1257,14430126215),(1258,113813010128967),(1260,10470252679),(1261,8634058125577939419334),(1262,8892389113150192607367),(1263,1035946125889749192),(1264,14430126151),(1265,8486466158589753508040),(1266,15906644173),(1267,130307229122760),(1268,13208413754460270772294),(1269,136904701657257),(1270,73450914556265487358607560),(1271,16174710961),(1272,139104597319900),(1273,136905574195431),(1274,1139547611231781084),(1275,8671005660219488985293),(1276,1058469622188753101),(1277,9298276039463033012434),(1278,132506990682320),(1280,136905574064348),(1281,72543851153076505290539169),(1282,1139544312226996437),(1283,8707921672962785788108),(1284,1139544312227045589),(1285,8670983144970466771151),(1286,132506990280809),(1287,9298244509318241714380),(1288,100949475365906288218857546),(1289,132506252353551),(1290,15101173963),(1291,123709286867144),(1292,127008023134415),(1293,1121528814205984976),(1294,123709823779005),(1296,12685041810),(1297,9335151511563212128460),(1298,38690238400127003888533533),(1299,1121529914053157077),(1300,1094501717474189519),(1301,195164521971718),(1302,4206317070394803175430),(1303,123709756670109),(1304,4929066279031579845472555744329754),(1306,76171514199766513923891408),(1307,132506722107553),(1308,120960976576539),(1310,100949106390483070995275783),(1311,9187573055923462873297),(1313,69521130771167260804972683),(1314,15101296797),(1315,1139531116543705242),(1316,9298240006267967611082),(1317,76171292834334579537576138),(1318,76171182131347190535807180),(1319,576512432571498534),(1320,12322934001327489499150),(1321,91819019985034),(1322,968388282986668167),(1323,4427736553227272642616),(1324,76473450479738995181469900),(1325,3911169165215450349574),(1326,123709823385681),(1327,37783101318056363772248104),(1328,111225787599529900205940815),(1329,133605831139541),(1330,16712007841),(1331,136905372786849),(1332,76473745650166570851860680),(1333,16712106145),(1334,136903493574817),(1335,14429634643),(1336,1139543212648267957),(1338,544757697290793403921059741836),(1340,1062978719844114637),(1341,139104060407965),(1342,139104597278877),(1343,6775131975356348764950071230414920),(1344,139102986149997),(1345,132506990542993),(1346,1139543212648169617),(1347,139103053611165),(1348,1085495617529675945),(1349,1666456664415027250),(1350,37480832969660159670714408),(1353,1089990971021230278),(1354,1089998118048161993),(1355,1085494518957662409),(1356,1666456664482406450),(1357,11275657367),(1358,9187573052624927908041),(1359,13872528070710125199413),(1360,132506990485703),(1361,132506990485680),(1362,1094504467595583665),(1363,127008022667399),(1364,132506722107537),(1365,132505110978665),(1366,103375480398456633684475911),(1367,1094504467595583690),(1368,123709823770769),(1369,1139544311555875029),(1370,12322848430735546228806),(1371,1012735900909727103666564030482),(1372,139104932823221),(1373,6937420966373282454330931436748870),(1374,1058466873409249419),(1375,136905574121644),(1376,6775141880085588885621298107613254),(1377,61147003124512628533347499552801423432),(1378,14429634631),(1379,1085470876638642321),(1380,127008023134409),(1381,9298276039463033086162),(1382,11879637135),(1383,8966104026352293486731),(1384,15772475506),(1385,127008761258150),(1386,73450951463264434129682638),(1387,127008022642823),(1388,9335137998014275797193),(1389,5132051339918259620950751416254652),(1390,8929215044004330766538),(1391,132506252443860),(1392,8634085101539662078048),(1393,1085491220020101280),(1394,9298244509316563935374),(1395,1089990971021205705),(1396,9298244509318174605513),(1397,1085494518219407561),(1398,8929237561452778823840),(1399,9335169527061703000269),(1400,8634058125027780444298),(1401,121510733349021),(1402,55497418992198156086805039802011418694),(1403,127558852821160),(1404,127008023060630),(1405,16712106041),(1406,136904768807138),(1407,1085496718383489169),(1408,1044962122311016615),(1409,1121528814004502732),(1410,9298280542513911201996),(1411,11544125595),(1412,1121523315976560841),(1413,170432020283430),(1414,76471494575357100204613680),(1415,127008023109782),(1416,9298280542513911357661),(1417,1135044011537342665),(1418,8892389116998885998797),(1419,9335110968169972957372),(1420,16712007833),(1421,136905372786914),(1422,1094495670428213395),(1423,8560329705974398501049),(1424,1135044011537080521),(1425,1135041812513849533),(1426,1139539913106366621),(1427,16712081577),(1428,1044962121573064870),(1429,9335137998015416770772),(1430,132502963200081),(1431,1121529914053189863),(1432,12416606363),(1433,130306826453197),(1434,4206317070399232901192),(1435,2974049),(1436,127008760782983),(1437,53199119357155448965939336),(1438,544755279439118145865691332752),(1439,623994928667413969166757707983),(1440,111834825621627466419028018),(1441,1044962122311327951),(1442,1089992620221554834),(1444,1058462474557808840),(1445,9298280541963685331113),(1446,1139547611030405333),(1447,1058459725174284427),(1448,134704336044232),(1449,139104597401773),(1450,1103511116020621519),(1451,1121514518809747640),(1452,986399382491603098),(1453,76473708765686172778922184),(1454,1089990971021189321),(1455,76473708761179823500034248),(1456,1058470171206344843),(1457,1040445877025063113),(1458,11275657359),(1459,126458870366247),(1460,14020088512500852293692),(1461,9335146996416699236506),(1462,8265136760399987286172),(1464,1058466322579603590),(1465,896308694488260742),(1466,113643749955257346237980728),(1467,1058460275534078091),(1468,1121529913046376658),(1469,2596457950851410648774007189086288),(1470,9298244509318241714379),(1471,132506722099345),(1473,133605092409491),(1476,132506990731433),(1477,1139543212648112304),(1479,9298276039463032750258),(1480,1121528813870399656),(1482,132502963167313),(1483,1040455773166551207),(1485,31133308234819711992725518),(1486,130306356682952),(1487,1067467474789310662),(1489,1094492920844198035),(1490,28413151371721600210911258),(1492,1135044011469906035),(1493,118211594543305),(1494,1094495120404373705),(1495,139103322202320),(1496,1139544311153000629),(1497,1139544312226742453),(1498,576512433376804890),(1499,34760011924705549935132697),(1500,1139543211977171151),(1501,9335151511563211866289),(1502,37783396502006285545832488),(1503,111611974123661),(1504,12765570287955625000989),(1505,74962367014719950362837190),(1506,116009685147786),(1507,4612231007314720849945),(1508,1094503917571096746),(1509,14020102025498287898653),(1510,118211392749703),(1511,123709890822301),(1512,123709018407069),(1514,139102986346675),(1515,120960977551507),(1516,1044962122311016591),(1517,62871485144761566481203340),(1518,8117414157133615882380),(1519,70427603630808318149271692),(1520,127243907148985244444270679),(1521,63145469517485573163278127267844948048),(1522,1040448076048335047),(1523,1139539913106628796),(1524,172631714603050),(1525,1013431426086076573),(1526,9335092956520846581959),(1527,85771571437601),(1529,7674777890846378377350),(1530,120406858768467),(1531,85222285721734),(1532,9187559539076595622088),(1533,1049465171377447046),(1534,13651113095330943262770),(1535,1139531116342476954),(1536,170431214977046),(1537,1121528814205788361),(1538,139104933011682),(1539,968389379008577670),(1540,129207784546474),(1541,231454110662726),(1542,9664323599),(1543,13825605647),(1544,1040449725651370188),(1546,871548477895258300936769241117),(1548,123709756661920),(1549,13577366650333306880080),(1550,13208386729564038815782),(1551,213862662881379),(1552,1135039612953878697),(1553,8523413693231168536710),(1554,1094503917571063974),(1555,995415378779332754),(1556,7416311777694326096007),(1557,9298172442926029996188),(1558,1085495068646342832),(1559,106691282672723124969152526),(1560,1139543212648366256),(1561,123155772473377),(1562,12322906976431257542726),(1563,16711622828),(1564,9298172442926768193692),(1565,1139547611231781052),(1566,435806883542358030672054009992),(1567,1135028616763613340),(1568,128651249983597),(1569,118211594092690),(1570,130304208887976),(1571,1139540462124204220),(1572,1094498969366208720),(1573,13577348635934797389872),(1574,7416311777694326096017),(1575,905307647808536721),(1576,136904701657289),(1577,9298244509318174744777),(1578,103365435777184),(1579,900812294585450633),(1580,1094498967956816050),(1581,1121528814205984944),(1582,1139544862318485692),(1583,111610900471954),(1584,16712097973),(1585,139104932995244),(1586,136905372401833),(1587,70730683825116942402420937),(1588,119853948723275),(1589,126457662332999),(1590,132505379938449),(1591,1508763056686776390),(1592,599232500292500700848365093064),(1594,199018853261410),(1595,138553095626845),(1596,6789217058629136621704),(1597,6936804533563976482933),(1598,8523409190181699584150),(1599,1121520016569073824),(1600,1058466322848104590),(1601,7859141725703172726934),(1602,9150666051479267508390),(1603,10805313552),(1604,88518270001231),(1605,8855450582408893153424),(1606,8265069165717538734161),(1607,1098979471732318311),(1608,14020088512500852285469),(1609,8671005660219421343883),(1611,13355924648408021327914),(1612,1080994214576455824),(1613,10805714972),(1614,614091105900292572028834799814),(1615,1135041812513841332),(1616,133605361377415),(1617,139104932765880),(1618,136903225057464),(1619,16107307057),(1620,166041959661582),(1621,71032878391039350506381512),(1622,16309346410),(1623,15503081578),(1624,16711999657),(1625,170432020283414),(1626,9335137981520594567344),(1627,139103322046624),(1628,1139547608614240440),(1629,16980091048),(1630,806214708352221210),(1631,1139547611365474472),(1632,1139543212782157992),(1633,4464548966684519170080),(1634,10469728283),(1635,14631419999),(1636,106389936675054052161749017),(1637,1630433370859986986),(1638,1094502817254269129),(1639,1094495120404390089),(1640,233104854622302),(1641,103365905481785),(1642,170426852622355),(1643,968358042658816138),(1644,41875225666782005104206695762565955729),(1645,1630371792169033826),(1646,118211594313875),(1647,12322888959833724805134),(1648,15101198493),(1649,1824026575072108616),(1650,1837537373954220104),(1651,37783396502000237560561704),(1652,224858248519724),(1653,196819561537634),(1654,106390084321065885076029457),(1655,1058466873409659027),(1656,122115527869590047027462184),(1658,1058466322915647623),(1659,1085487920612253835),(1660,1121530463808970936),(1661,1139539912234213546),(1662,1085496716705767594),(1663,1085496717511073962),(1666,123705796829329),(1667,15101288605),(1668,123709823811791),(1669,1558298803491717149),(1670,8195009592078595304595239553302568),(1671,8080642289268698595479),(1672,1121528813467541680),(1673,1139547611231649980),(1674,1747430194014388253),(1675,38689205319406831364472861),(1676,199026839224427),(1677,170432422887465),(1678,117581244339748101895807014),(1679,3422904359),(1680,1139540463197946044),(1681,1010267275124060900622499700743),(1682,3911169165217732329512),(1683,1121530463137398953),(1684,1139544311153205436),(1685,1139543212648169648),(1686,1085495068646301872),(1687,139103321718941),(1688,8670987648569691422859),(1689,172630506700850),(1690,1121520017038975160),(1691,1630362445917413455),(1692,1139534415615631505),(1693,123709823328401),(1694,127558852329543),(1695,66497856824778177679360139),(1696,1612345298024849487),(1697,13651712112015071395890),(1698,1049431081818857606),(1699,10201260055),(1700,139104932503705),(1701,38690090848697360352673840),(1702,828720062306918487),(1703,8265136755452319170704),(1704,136905372786872),(1705,66497856833787026402918545),(1706,134702188298408),(1707,14631002247),(1708,66196547657538609962229900),(1709,120407060603014),(1710,6789217058629136621718),(1711,576523980530745370),(1712,136905506619573),(1713,1666395090623094871),(1714,9298244509318241558704),(1715,9298212975316300472413),(1716,222657211752454),(1717,91882384153824787821821968),(1718,1121528813870252141),(1719,1121529913448792245),(1720,128105185681579),(1721,1612351895698735207),(1722,1139543212648317100),(1723,1053910490579599466),(1724,139104395698353),(1725,1139544862251368629),(1726,1950190589710745614),(1727,138554572284001),(1728,131953543487632),(1729,85772108693537),(1731,1139543212648358057),(1732,12081045649),(1733,83572548182049),(1734,465519862336850895076083253388),(1735,101166680875153),(1736,1058470171944542346),(1737,38689795628729638756933664),(1738,8117553796212875042955),(1739,9298167940976811344081),(1740,38690090848697360352739384),(1741,828759099735015581),(1742,828759099734991001),(1743,515045322516402917370663878790),(1744,103364830896177),(1745,38690238436166247341867100),(1746,940906973449409311594649436220),(1747,34156102444244244965359645),(1748,14631010331),(1749,13208765039629923311714),(1750,100949475365906288218857486),(1751,8671005660219421368459),(1752,986399382491603083),(1753,76472638732920062094139546),(1754,55616380669045303061651592),(1755,810742501195522185),(1756,1139544310817661106),(1757,56825306493165181198278796),(1758,1139531116342124698),(1759,1035941177348661382),(1760,1085484072322023622),(1761,133605830647955),(1762,12766200854575686836250),(1763,76171292771278136769462476),(1765,76473561115163589048770715),(1767,601703846493342942184015446111),(1768,936862535571259531),(1770,133605092925590),(1771,8966131047950527881366),(1772,8634067138824709456011),(1774,623997044361407779714067169424),(1776,4888645093210661951913003498872966),(1777,1049465170840576134),(1779,1040449725315235974),(1780,88518806986809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2259379,get4 s2259379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2259379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9c50c84f7117d 0x5540db826d0282 0x1e44328381198e 0x8ac0d0872284db) (w 0x10bc2e884eb05b2 0xb5c1f38411117e 0x1eec3e18de9074a 0xe04136815507da)) (q (w 0xe9603c8865198e 0x22fc4fd88dd1491 0x16840dc8bbc8773 0x1e5465384550212) (w 0x2444307818b031a 0x1abc3a0875d04de 0x6842838727101a 0x147c6f481b70c86))) (q (q (w 0xe941dc84eb0f7e 0xe043e183ed0f76 0x1f14663826d10ca 0x1e40db815510ea) (w 0x373a084c1b709d2 0xbb45d1894b1062 0x331c43283810212 0x684138410980f2)) (q (w 0x27a439386af0373 0x17443dd82d90456 0x3ac27584f5085e 0x1efc1dc83e70822) (w 0xeac0a08dd710e2 0x9b408484df0762 0x5540db87c30702 0x42603c8cc710ca)))) (q (q (q (w 0x1c7c479823517f9 0x104454982d90a0a 0x13b4139861b0bae 0x4244c1851d0f82) (w 0x55403c887510ca 0x107c103426d836e 0xe1c16b807f06d2 0x3ac21988dd0816)) (q (w 0x1c9c34e86af04de 0x331c0aa81a10a0e 0x13b4136807910ca 0x14743de87bb0f82) (w 0x1c740aa88751306 0x331c08481b71062 0x259a136c07910ca 0x55443a826d0d82))) (q (q (w 0x4240db88310e3a 0x9b603c8865198e 0xb6403f820b0a11 0xda44b683870b66) (w 0x265428e87bb06ba 0x20c438e815510ea 0x1e44328cc7036e 0xe9645f81548703)) (q (w 0x6dc0d086ab040d 0x175c31587750d3a 0x1efc4b3807f0ad6 0xb5c1ae8381070e) (w 0x1eec27b826d074a 0x11ec32188310e3a 0x219408484e9198e 0x6dc0aa88750f8a))))) (q (q (q (q (w 0x772136c0790f7a 0xd741b4856100c2 0x104430182d7032a 0xe1c05585608703) (w 0x18d2055c35d06d2 0x10cc21780eb05b2 0x9cc05582d70816 0x20c427483810c36)) (q (w 0x9b41f684f90f76 0x4244c1851d198e 0x55403c887510ca 0xda46f040ab836e) (w 0x8ac39143a586ba 0x174427582d904e6 0x104445f842f0c36 0x6841d282d707ce))) (q (q (w 0x1eec41884e902aa 0x331c0db810907da 0x9b4055807910ca 0x158c0c688128157) (w 0xb5c1ae8369070e 0x20c405589670822 0x331c0aa826d07da 0x42403c886509d2)) (q (w 0x1a3461f40ab836e 0x3ea08bc17f022e 0x2e8c4a581171062 0x55427480ab16ba) (w 0x21940db8109198e 0x28644b340ab80f2 0xeac0a0840b0822 0x331c08480ab0762)))) (q (q (q (w 0x6dc0aa807910ca 0x2ae04386fc80f3 0x42616a83eb0691 0xb208bc9151009) (w 0xb6087811101b6 0x2d2a088c56b0aa5 0x2e4429785130376 0x289c1f389de82ab)) (q (w 0x9b6188842e836f 0x9321d2c9530211 0x3a206dc0db045a 0x3a6090812704b2) (w 0x93632686471001 0x1f7a1f6c7b10fc9 0x7c21b441f9b4a 0x19242c940238046))) (q (q (w 0x1ef43d087bf0ad6 0x115603c87b70f66 0x126632386490ffd 0x1edc3d9898f0f79) (w 0x12ac4b98ce08a13 0x163e6c587b88a23 0x1e409882a51749 0x1e942b5876e8b27)) (q (w 0x170e03c84990fc2 0x154c263828f1291 0x206c49487030eda 0x15ac3248cd10f02) (w 0x32f451845d380f2 0x22fc25d460380f2 0x18d656a84f506d2 0x164c3d786471369)))))) (q (q (q (q (q (w 0xc9426381d71132 0x180a2c9c079198a 0x1eac3fd82a50c8e 0x1e822c9ccc50b26) (w 0x19a43de8643919a 0x277c1e784630e0a 0x164c0db8973146a 0x11ec61f87b3198a)) (q (w 0x6de3e287b700f2 0x12ec26f89e50da9 0x18d44ef840b1872 0x6de2888c3f036e) (w 0x144616882d3096d 0xe5c0438c2f09b1 0x17b44f9459380f2 0x68434c82088cd7))) (q (q (w 0xda46e3469980f2 0x65a354cad509ea 0x16d42d9853d0b06 0x1ae61b187488d57) (w 0xf3c2aa84eb1595 0x75c4da85091266 0xc9403c87bd08f6 0x365a360c7b30f7a)) (q (w 0x358236eca35144e 0x1bf610f89ef186e 0x13dc45f84b70d72 0x1b060db86c10dba) (w 0xd8c36ec36912ad 0x1b0432587b88dff 0x102c4ef46c1836e 0x1bfc25bc4b70e3b)))) (q (q (q (w 0x6dc36086a90a22 0x1bf435c84b68e3f 0x1b0435485110e3e 0x34421a41b7836e) (w 0x6dc3db44358012 0x186c21a884e836f 0x10d620584110ba2 0x174a0dbc1b70f89)) (q (w 0x4c430144b7864a 0xf3c28445d3854a 0x1ef425b87be8c07 0x6dc25bc47b0f66) (w 0x339c19189988d83 0x1dac10c851f12f6 0xe343c482a31386 0x13a418383bf083e))) (q (q (w 0x24cc44585e10bbe 0x26d46d18185179e 0x1f8424c847b0b86 0xc8e03c87df0fc6) (w 0x1e41ca8b7b103d 0x1f8c3ef83230fb6 0x11ec36087c70fc2 0x22b2191c1b70932)) (q (w 0x174c3d041a38346 0x107e0db849908f6 0x2b4c63e81911535 0x2b5427a85950772) (w 0xee60c284af0956 0x63a2e1c3f50471 0x15d410c85df153e 0x167c2d2865b0642))))) (q (q (q (q (w 0x4d4099851f147a 0x11843dd87b30f0a 0xc4421783cf08c6 0x1efc5e78307077e) (w 0x226437487410eba 0xee44da87811036 0x107c0c284e9071a 0x6dc24c832308f6)) (q (w 0x68a1dcc7c300f2 0x68e224832105ca 0x1eec3d987971366 0x118409987b90f7e) (w 0x11ec4ef83cf08c6 0x217c4da88990a22 0x1aa43be87630f02 0x6dc24c83230772))) (q (q (w 0xb963db87c300f2 0x12ac25781a50c2d 0xc8e068884e834b 0xee62198b570baa) (w 0x33144ef854d12cd 0x107e03c847b187e 0x15362b5886b098d 0xbcc65285c7163d)) (q (w 0x18d422a45758a6a 0x15d42744455836e 0x6145e781a51822 0xb9422a84ab095e) (w 0x115662087be834b 0x6dc0d286a9096d 0x173c14185c2834b 0x1eaa255c61b0b9a)))) (q (q (q (w 0xa943d187ad0a9a 0x12be23d8cc5083e 0x12bc5e786030771 0x11ec27b84ab0bae) (w 0xee60db81a505ca 0x185c61f831719c1 0xa943d044af92ce 0x6dc17281a5083e)) (q (w 0x7c41578d8c883f 0x3ec0038d57186e 0xa2c21783f50b8e 0x13a465283111096) (w 0x17b420f8185179e 0xb940db83b9095e 0x157428441f1834a 0x259c4ef83cf0b8e))) (q (q (w 0x10d416b836906ba 0x11ec0d281f10a22 0x1efa0d2c2e5036e 0x1edc0d28649036e) (w 0x93440141a58f8a 0x7c657087ea836f 0x1eaa126c56b1a6d 0x226403c898f1782)) (q (w 0x13a2172c079136a 0xbd441f43b9877e 0xefe03c881a85eb 0xb643d688090f4d) (w 0xf3c263842f0262 0x1e0417288990dd2 0xb9603c8325136a 0x1f243e38d0b0f45))))))) (q (q (q (q (q (q (w 0x20cc06885d4883f 0x304427b84358866 0x26d444c8dc4895f 0x48225bc079198a) (w 0x12e2288c0dd01ee 0x2b5427a83691566 0x15d61688b6c8a9b 0x170e3d983950f7d)) (q (w 0x277c37f840b0971 0x1b3c5e045e190ea 0x1692301c0790f4e 0x147c22489af1072) (w 0x1ea44d98395103e 0x2f0420f87af0f5a 0x1e0438587410e06 0x107e03c84cb1036))) (q (q (w 0x11ec45184b70f6d 0x21d44b98aea896f 0x12de0d284b70952 0x19a43de81d70531) (w 0x1e466284630e0a 0x173411583cf0f6e 0x11ec25b84f70b9e 0x174407b8238896f)) (q (w 0x75c39846358866 0x1f4432687ce8d53 0x174431a89b08d83 0x263231ac43313a6) (w 0x1b3e3db8079198a 0xf3c367864d0f85 0x18d66bd87bf0c6a 0xb442e68c1109ed)))) (q (q (q (w 0x12dc31a46fd85a6 0x142225bc1a508f6 0x12c423d85099146 0x69454386fd079e) (w 0x27bc35c44b7896e 0x12dc2f885ef05ae 0x140c3dd4635834a 0x1ecc0eb83250d52)) (q (w 0x1c0434e86e70f7a 0x303c66284630e0a 0x10d41e787b700f2 0x2184575818d09ee) (w 0x11ec31a857512e6 0x140e0d284b70bde 0x22943d982e50f79 0x69423d88750f6e))) (q (q (w 0x19343df42e58a06 0xf3c36786358f86 0x140c17282d1095e 0x69425b85ef08f6) (w 0x12bc1e7850885cb 0x12d425885ef08f6 0xb9625b81a505ca 0x178443082c51715)) (q (w 0x1782257c57f15aa 0x15fc56a84af0aea 0x175c06885d0895f 0x6340c580a71886) (w 0x304418884e902de 0x2b4a053c433085e 0x12de27a82f3172e 0x1b3a281c18d0771))))) (q (q (q (q (w 0x1fca053c0a7079e 0x29a284c7f50c9a 0x12b425488750c6a 0x69417284af08f6) (w 0x229420f8602814f 0x102c25c834d0f6e 0x15d42a689df079e 0x188423d84af014e)) (q (w 0x29e0d282e50a96 0x15fc56d8ad905ad 0x1efc4f487ba869b 0x1e43be87630f86) (w 0x10bc21a82d909d6 0x12dc258834d114a 0x12d425982b305ae 0x107e17281a5014e))) (q (q (w 0x1ee409981a3103d 0x118c3e187bf0f76 0x1df4381876308c2 0x1e445287b30f02) (w 0x8e44278c788347 0xf3c0d187b6895f 0xb5c18384b7083e 0x12d425982b3069a)) (q (w 0xb9423d80a70962 0xe643c840a7834a 0x331414a41a38c9a 0xb5c205842e85cb) (w 0x13dc1b485350a1a 0x65c65d8b531876 0x185c4c484ab0506 0x69405385e90d1a)))) (q (q (q (w 0x1e409882e8814f 0x6de24c81b6834b 0x1fba174ccdd1885 0x6843f941f183e2) (w 0x35fc47a87ee869b 0x126603c898c883f 0x31c2255cc690f79 0x12de05389df0e3a)) (q (w 0x12e664888fd0e29 0x10922a6ca95179d 0x1e426d442580f2 0x135e03c84d689b7) (w 0x118a232c07908c9 0x1e4230446380f2 0x136603c84d888c3 0x10a226ac07909a9))) (q (q (w 0x1e4215442980f2 0x109e03c84268857 0xdda233c07908cd 0x1e41bc437780f2) (w 0xdd603c837486f3 0x262a1bdc07906f5 0x1e44be457580f2 0x180e03c87768bc3)) (q (w 0x2742354c079139d 0x1e430846cf80f2 0x191603c86448c23 0x26d237ec0790ef9) (w 0x1e43c0471580f2 0x1c7e03c877e8e3b 0x29fa390c0791581 0x1e455b472380f2)))))) (q (q (q (q (q (w 0x1cae03c89ca8e4f 0x16ea398c0791575 0x1e451245bb80f2 0x1d2e03c8ab48e93) (w 0x2bd2386c0790e19 0x1e4410475f80f2 0xe4603c83908ecf 0x270a3b7c0791781)) (q (w 0x1e4226477580f2 0x1c3e03c870e889b 0x2732333c0790ccd 0x1e43f6477780f2) (w 0x1df603c88628ef3 0x1dea3bfc0791375 0x1e44e4477b80f2 0x1e5e03c8ba48f03))) (q (q (w 0x33223d1c0791461 0x1e466147a580f2 0x1eae03c89628f53 0x2923d6c07919a1) (w 0x1e449d40a580f2 0x1dae03c876a8f63 0x345a3edc07917c5 0x1e452747ed80f2)) (q (w 0x200e03c88828fff 0xd3a404c0791735 0x1e45da434f80f2 0x204e03c8d5e901f) (w 0x3662204c0790811 0x1e46d1481b80f2 0x1d1e03c87469043 0x20aa41cc0791829)))) (q (q (q (w 0x1e44db482b80f2 0x218e03c8d92907f 0x12da03cc0791a95 0x2f3c272486592a6) (w 0x17e614185f890d7 0x158a43ec6f70851 0x14e19e836f00a6 0x16ca441c1a111d1)) (q (w 0x280237dc5830df6 0x22c63e08adf0bd6 0x17a430b853b10e9 0x14ec5328860916f) (w 0x235e2c184f69173 0x12ec2d9852f117e 0x22dc0c284df14ca 0x31ba25dc21f0d72))) (q (q (w 0x1ecc3dd8cdf05c2 0x160c2d9838d1426 0x13ac27b87b50a3a 0x17ac51388bf0c2e) (w 0x12ec42c80a7043e 0x1f045938c61032e 0x87c35c82d71162 0x318445c8b27032e)) (q (w 0x12ee4a987c11162 0x186a458c8b91162 0xafc63f88b79646 0x16b427448b98c2a) (w 0x1b9444a48e9858a 0x1ed43dd87b319be 0x1034607838d13be 0x254c56f894509c2))))) (q (q (q (q (w 0x147447482c9031a 0x22e4589861b0c3e 0x1b9645885b90c2a 0x344445cc95309c9) (w 0x1b92474c2c30582 0x1382372c8e91aa2 0x169c50348e992a6 0x19a449745a7876e)) (q (w 0xa94382c76f0e0a 0x1f141ec8cc5090a 0x22c430a87b70f42 0x118247ac6e5030a) (w 0x23d43da48fd863e 0x12dc46e8bf2920b 0x25cc56f80090016 0x186c297840d07fa))) (q (q (w 0x1854589818d0c3e 0x1b9448284330586 0xff225bc8b10b72 0x16e437280d314da) (w 0xc0a46ec4b71162 0x274c2178b1314ce 0x1ed445885b90c2a 0x29aa181c8dd11ea)) (q (w 0xe1c50a834b0702 0x274c07d800b0126 0x237425b818d0316 0x13e43728185187e) (w 0xc0c1d889451622 0x1ed445885b90c2a 0x8c6f3430391ea 0x12de24d8ae68703)))) (q (q (q (w 0x1df22a6c49d0a99 0xe2246ec32503ae 0xd642d148f5811e 0xe6c385874109b2) (w 0x186c29d8b5086b3 0x11fc26c49058c3e 0x1ac0fe490b871e 0x286c0fb899c9223)) (q (w 0x160e2c18c5a83ef 0x110426a83bf0e15 0x34411e49178c9e 0x24ae0eb872a9233) (w 0x1262498c45309ad 0x2e2c690493b87b2 0x14cc5af493f8afe 0xb4416a83b7162a))) (q (q (w 0x257e5448b2a9283 0x276a4b1cc630f85 0x286c4fb496b97da 0x25f660188f705ae) (w 0x1d3e0d082350e9d 0x32da4c1c23504e1 0x14ec2da498b90c2 0xade2c582b6931b)) (q (w 0x281a4c7c57f188d 0x1c7a4d6c55d06b6 0x12142e949b1917a 0x26ce32487d28ba7) (w 0x1c524dac6f70855 0xed42d9497792ee 0x25a64b4871e936f 0x135a435c86110d5)))))))) (q (q (q (q (q (q (q (w 0x14cc2da49b98902 0x1d41dd80b89377 0x1edc6d387bc9387 0x1e843d987b90f7e) (w 0x272e28686169393 0x1c7a4e6c2831add 0xefc4df49cf9252 0x3d24dfc56b0c92)) (q (w 0x2f92000c0030002 0x20d41c383890666 0x3d61d184d88007 0x34ec4e8c50310e9) (w 0x18f42fa814093af 0x120c23245f589c2 0x27fe0c684e493d3 0x28060ca85f70b21))) (q (q (w 0x21d425485311859 0x5fe0bf886a942b 0xe2250fc6e90e39 0x25a228ac515159a) (w 0x35c1fc4969864a 0x3162512c40b08d6 0x28c640c84f50622 0x294a44dc89b0f85)) (q (w 0x1d4423c832707ee 0x174420888349467 0x11ac00680d50126 0x11ae1c1838b1466) (w 0x841938af313b1 0xe0c1c58a3308d6 0x11ae43d871e8043 0x1e36103878d0411)))) (q (q (q (w 0x6f430e88a508d6 0xc5c1938199034e 0x1d4423c85c7075a 0x15c446886f1792) (w 0x840038059011e 0x861c5807f0706 0x187621d843f0da5 0x131236fca1f0dbd)) (q (w 0x21ee22184db1112 0x2226325848f0ccd 0x1c724f4c13113d1 0x28ce170887d90fa) (w 0x254a3bfc5d90efd 0xf6c2124a35877a 0xe741d0871287b7 0x28f61c684e89477))) (q (q (w 0x29062388c5f08e9 0x2a400b811d0079 0xc7428c8389037a 0x14d417784e90c3e) (w 0xf64e78554802f 0x1c72054c2350e55 0xf3c233411d8c92 0x10ac20083e2837b)) (q (w 0x62c4c543e38852 0x25f62c0897c939f 0x292631f81ef0abd 0x34ba527c4f91225) (w 0xb0c69a4a53830a 0xafc4c54a6b89ca 0x221c5aa891c94db 0x1f2539c3ad11ee))))) (q (q (q (q (w 0xcfc6984a77809e 0x2a3e0bd8c4c94ff 0x214669581c710a1 0x202a53dc4a714f5) (w 0x14e418e4a91867e 0x2a6e0c380b88a73 0x29463f78a510fa5 0x1ee23b5c3950ed5)) (q (w 0x1f9a54fc7bf0ca2 0x29843e248b39166 0x29863de87b30f7e 0x1bd42ba8bf5084d) (w 0x11542d04ab58dfa 0x50255bc7bf0f8a 0x10341fe4abb969a 0x1ee2565c61b1583))) (q (q (w 0x32343f54acd98ee 0xd0c27d47878f0e 0x10256cc8ff12a2 0x1f12020c00700d6) (w 0x25cc2d7406b8c96 0x28fe51f81f695b7 0x110c570c0ef0851 0xe2c1ad838895d7)) (q (w 0x2c4e2f48bba95eb 0x24a3e7c9b30f9d 0x191c3e849b39672 0x2c565448c2c8fa3) (w 0x135a58fc4410ec1 0xf945ff4b238882 0xfac2e84b2b85a6 0x23d44544b398bde)))) (q (q (q (w 0x88414382c8968f 0x2d462f485cc9697 0x2d2a00bc3ab002d 0x192c41c4b4b830e) (w 0x2bbe2518aee9073 0x26e207ac65101e9 0x191c08649b98c96 0x22ae4558dd8821b)) (q (w 0x1021acc65106b1 0x290c4f140418322 0x36e14e80da9487 0x2d1a37fc2d10dfd) (w 0x1f3c3e64b47800e 0x1f3e32488208f9b 0x1e2410c64b107d 0x5c401640798c9a))) (q (q (w 0x5c6326881a805b 0x1dfa06dc27501b5 0x1944431477f8c8e 0x169e1d885a69037) (w 0xa1c41fc281032d 0xd7e1af834a90c7 0xe1a5abc83514a9 0x10ba5b6c80b173a)) (q (w 0xa8c41e4b6f8b8e 0x68e0d187be907b 0x19363c8864d0f1d 0x1f923c7c58d0b65) (w 0x1e425bdc7e30c8e 0x2ec23c8c7930c8e 0x31ac4564793855a 0x1ed43e187bf0f76)))))) (q (q (q (q (q (w 0xfb432387ae9703 0x1f721f6cb7b0262 0x1f543c487e11092 0x10602b80408f13) (w 0x1d423d7c0a70e7d 0x17423eac05700b6 0x24c43e148498646 0x16ba498c7b91146)) (q (w 0x16044d685b31ae2 0x2f1c3e14b859812 0x1e543db87b90f8a 0x4fc028816c970f) (w 0x9f4308413f8286 0x2e4e02b8142971b 0x1f925cbcacd0ccd 0x1ac3dc46938d26))) (q (q (w 0x20043498a5080d7 0x2dd43e146938fa6 0x331440748018f76 0x2dd65c28a5894a3) (w 0x1efc3c2827d0e1d 0x1ee43dd87c30f2a 0x2cde59b875a8e1f 0x2e1668981f913e9)) (q (w 0x325a399c73306ed 0x1ecc3db8cad03ae 0x2e6e07b8db49733 0x16ba5cbcb970f71) (w 0x1f4a5cec5b3038e 0x4fc0b34ba18902 0x2e865d087c6827f 0x11e25d2c2e10849)))) (q (q (q (w 0x159a5a2c477168a 0x36c25d3c55d188a 0x5ec4cd4bb18682 0xa62059c0b50166) (w 0xf6411a84670d7e 0xa6601d80c682f7 0x1b4235fc345159d 0x2fdc23a499b8bda)) (q (w 0xfc44e983450866 0xd443af4acf8e5e 0x266c5d3435186ea 0x266e635842486eb) (w 0x135c26d839319c9 0x2ed64e98c06974f 0xbb447b8dd112a9 0x2f062c4863e92ab))) (q (q (w 0x1ed25e3ca8705ae 0x28ca5e9c4411942 0x1e543da8765088e 0x5046e8887297c7) (w 0x2f9617c8a190816 0x174c5f6c8b11135 0x21d43e289530f6e 0x2fc62dc8bcf0f42)) (q (w 0x115432483bf0a89 0x11ec0928bf10f7e 0x2f3c3d088750f8a 0x151644c85ba824b) (w 0x1c12366ccc50d99 0x1ed41ec82a5198a 0x12e611a84b88e0b 0x151438a4bf18f86))))) (q (q (q (q (w 0x1edc1df876d0f82 0x1924322866912a6 0x49443a87c50f7e 0x239a2a2cbcf0f42) (w 0x16d42d9851d0ad2 0x15145888bf091cf 0x254c3db81250f82 0x2f3c3d088750f8a)) (q (w 0x254c25c87b6824b 0x1f0c5e787a10f8a 0x16ea2a2c7c110ea 0x1914381876d0cd2) (w 0x1efc324811d077e 0x21d43e289530f6e 0x2fc63e08bcf0f42 0xc0c382885910c9))) (q (q (w 0x1f144a987b708f6 0x4945e787a110ea 0x15165f885450f82 0x12ee2a285b90975) (w 0xe341e18c0d19bd 0x255c2b48bca8787 0x1c7c37383c30f42 0x29c3da83bf0eda)) (q (w 0x16e45f684bb0f66 0x1f1409287bb0a8a 0x11ec5e7895310ea 0x11ec5e543c390b2) (w 0x2fb45e787a10f8a 0x255c2b485450b72 0x137c43a81250976 0x1db415281a48e0b)))) (q (q (q (w 0x254c3db847b0e0a 0x21d45e787a10f8a 0x1b720d2c3c30a8a 0x69420882d712e6) (w 0x1eda092c1250976 0x2f3c3d089530ba6 0x21d43e287bf0c92 0x16920d2c545024a)) (q (w 0xf0e28f8cdf0dc6 0x65c15682810591 0x21d225dcd830452 0x12c40c982870532) (w 0x1f6406342998952 0x126c0538aec8dbb 0xf0c3e146e390ea 0x1ecc3dd87bf0c6a))) (q (q (w 0x1ed451e8ca7181e 0x21d436e828b0dc6 0x21c414c84bb032a 0xf0e25484b11b06) (w 0x12ee04382151011 0x306a366c6cd0f6d 0x96409046dd8ad6 0x29dc05b4705824e)) (q (w 0x28f629a88748fb3 0x203a4c4c5e91311 0x88c4dd480f83ae 0x24bc48d895894ef) (w 0x257a576c8f310d2 0x65a4afc57f1412 0x111c3ca4bed9312 0x62c4304bf18f86))))))) (q (q (q (q (q (q (w 0xe2402d8de697e7 0x1412439c83110e6 0x1bcc3b74015802a 0x1a62282c3d9098a) (w 0x3352379c1d50112 0x6bc2834bf581e2 0x161c5244bf7836a 0x316c1b2899c8b0f)) (q (w 0x25f616a897c86cb 0x263616b88f71319 0xfac2e88b310c35 0xeb447b87510bd6) (w 0x95c0cb4751867e 0x2626689868d1312 0x13d4179846f15a5 0x2cc62598d289493))) (q (q (w 0x1d9a5fecc2111c5 0x75c41d4bff8882 0x3046374837a980f 0x2962609cb851311) (w 0x9ba52cc57f14f2 0x1c6c674882b0842 0x1c7c413850709e6 0x351253cc6450d5e)) (q (w 0x120448b4c158396 0xe5c0bb8766982f 0x2764579882c82ef 0x27661698c8107d6) (w 0xcb24d8c9b10b49 0x7a61a981e9048a 0x2002122c8590a85 0xcd446f432d8cc2)))) (q (q (q (w 0x1d3600f874c9837 0x2e72617c8f71939 0x158a5ceca0511ee 0x251a620c34300c2) (w 0x35da622c0d3019e 0x18a626c64f0c96 0x269419b806d00c2 0x140c45c4061811e)) (q (w 0x144c0e48c8480db 0x144e1e788f08393 0x1dd63e287750f7d 0xb5c1888b6f152d) (w 0x227c16b8a9d141e 0x14bc1b28a2713e6 0x22e657a82d686cb 0x29c513c2f910e5))) (q (q (w 0x2a7451488f6953b 0x212430d4a29814e 0x21261f385eb0866 0x33f419a86fb03b9) (w 0x70c30f46fb874e 0x9b44ef41c38a7a 0x14f617c88b884db 0x14f2433c86708c1)) (q (w 0x10ba45cca1907ce 0xabc0cb49cb9396 0x1434068843896df 0x185a21cc5cd0ba2) (w 0x30e62728c390822 0x3412015c02b0109 0x28d427440858306 0x110441c418389ca))))) (q (q (q (q (w 0x85444780f49073 0x67c0418208911f 0x316653f8d908107 0x318e17084410851) (w 0x2222634c27d04dd 0x111c5704c6f872a 0x34ac5c5898e95c3 0x2e2e4308bce931f)) (q (w 0x17023b4c2d10ed1 0xf5c2e24c718c4a 0x1ce432986910462 0x166c2be8a8d0e6e) (w 0x11c00981e70366 0x307410487ff0616 0x1c7c41386450d3a 0xf41a9871511e6))) (q (q (w 0xa943bd41b389da 0xd4e16989548463 0xf5e208840b0ba1 0x28a22beca1f1869) (w 0x34411c47378936 0x36e41f38bd50866 0x227a39bc73715be 0x45a39ccc13147a)) (q (w 0x125e5f280a7092e 0x310a50fcccf12a5 0x287c0534a3d87fa 0x377425b83c6943f) (w 0xa943c044b786c6 0x2d4c27b4a8d8c92 0x1ce42f48bed0da2 0x198c659473998c2)))) (q (q (q (w 0x2fb62b48d3697cb 0x1dec409845d12ed 0x1f0260ec5d9046a 0x10742314c25984a) (w 0x2fb431d4463899e 0x1e5c380829b1252 0x1c060eb8325098e 0xc8404582e306f1)) (q (w 0x134c21d84cf08c2 0x11fc38942e3887e 0x2f4231432188fa 0xb845d282e30856) (w 0x11fc1c784d485c7 0x2bd403a8bda8857 0x30143e044638752 0x1c4e253885288ff))) (q (q (w 0x1e5e25284a1022d 0x25da420c8410f81 0x214e11a80a91472 0x133c22485290fb5) (w 0x1764301860f09a6 0xefc3b6875d0e16 0x1ea43dc464b8c96 0x193c26d47a98f86)) (q (w 0x25ae24d896a8c9f 0x313251cc68d0f81 0x29c2724bdb8ca2 0x1f463e887d297db) (w 0x1f4e4328a1f1621 0x19263e286490f7d 0x1ef2602c7390f81 0x2f6c3f44c4383ae)))))) (q (q (q (q (q (w 0x20ec4088d7297b7 0x204428e86189023 0xa0c12a861a989b 0x87c111843d032e) (w 0x31ce30a88a2887b 0x16ac274443d887a 0xb140cb82550c76 0x10f621e821f0446)) (q (w 0x31f603f8389181d 0x87c111824f032d 0x3246181889a991b 0x226a64ac18316f5) (w 0x355421e8c8d0c36 0x192421ec223043e 0x8ec5898634991b 0x10f46468bbb04aa))) (q (q (w 0x162458a8d54887b 0x18d44b985b30b16 0x285431a4b138bde 0x2c4c2e6863d09ee) (w 0x10f411d823901b2 0x13dc64e87ae9627 0x12a443a8a150626 0x31f444187ba8f5f)) (q (w 0x21d450a87650626 0x8f448c80d90866 0x63426f85b50f5e 0x164416489870316) (w 0x654127825517aa 0x10f41158c431626 0x280439c823a84ab 0x154212ac2550c2a)))) (q (q (q (w 0x13ac139828b0832 0x15a421985cd0d1a 0x17a461d80d101b2 0x2294500823b0472) (w 0x32d220ccbdb0456 0x31cc20c459185a2 0x1ac12acc4304aa 0x226c18184e88833)) (q (w 0x8ea3d7c6491426 0x22c416485b9049e 0x1064324889b0606 0x18d2127c43d04aa) (w 0xaec11d86490d1a 0x8ea12ac24f04a2 0x93c12888b10b72 0x65a20cc89b04aa))) (q (q (w 0x17bc20b443d8446 0x1a361de897310ea 0x13dc2e6863709c1 0x65c065868d1376) (w 0x8ec51080d9087a 0x94420c82b104aa 0x31cc03540cb849e 0x349c0cb42558196)) (q (w 0x17a45a8841989ee 0xac4510823b01b2 0x95412888a5083e 0x13ea065c24f0196) (w 0x3662978155139a 0x22c463f85b9116d 0x1ac64882bb1136 0x1fdc32387f48477))))) (q (q (q (q (w 0x956648806a849f 0x82434b86631615 0x1eea20fc8b11886 0x55420f843d8342) (w 0x226c45885b909f6 0x1ebc12a82c904e6 0x1eea11dc06b0476 0x22c42dc84fb02aa)) (q (w 0xec41c3425580d6 0x18de0d08254883f 0x65c1418c7f15b5 0x20442a8851d0ad2) (w 0x1a5449988b109da 0x18dc3de82550406 0x82c648821f0446 0x956621823b00d6))) (q (q (w 0x18de3fe86470ff5 0xec4122899509cd 0x1f045f687b4848b 0x325c1bd84ed05c2) (w 0x1f021bdc459064a 0xdec64a45d58baa 0x1ba412287d1010e 0x20ec34a869b1266)) (q (w 0x82c6488223049e 0x89c3c88c4300d6 0x91612a86370476 0x2f3c5bd83ed098d) (w 0x2372127c47b12a6 0x13ec57b437b94ba 0x139c57185ad074a 0x2264127837b16f6)))) (q (q (q (w 0xdc404382050d2a 0x310c1058c910446 0x18dc11d82270f22 0x1ac1228c5304aa) (w 0x8ec42c87d08477 0x8ee0358c9104aa 0x276c4b582f10b7d 0x21d4254849b10e2)) (q (w 0x225c3d9823b095a 0xb1469642458476 0x95639b87c0849f 0x91612289450f65) (w 0x8ea1bdc92d032d 0x91612283ed98e6 0x151c1698313185d 0xbbc28a85b48b7f))) (q (q (w 0x2a8c62345158a62 0x1ccc2a945318b66 0x82439685508c6f 0x14c2323c1a109da) (w 0x98a346cbb311c6 0x17441fc80cd0582 0x1e4c4c384a9014e 0x162c06581970be2)) (q (w 0x9141b883ed0d1a 0x96c13146978476 0xfe450a80cd09ee 0x261c25480a70ba2) (w 0xdc406585f10f26 0x65c11d83ed048a 0x8ec346858b0d2e 0x1a36660823a84b7))))))))) (q (q (q (q (q (q (q (q (w 0xfb431e85fb15bd 0x1c043de45fb8476 0x1a5e122823b198a 0x1f743cc827d1269) (w 0x185434b87df0fc6 0x28544e285690476 0x12a4258863312e6 0x8ec2fd847b0936)) (q (w 0x96c3e0868d07da 0x1ef469b87b684b7 0x303c10286951266 0x15a412283711886) (w 0x2ebc12d82270416 0xfb411d825b0b56 0x8ec1de8c4684b7 0x37122d5c3ed04b6))) (q (q (w 0x27f22fdc7b7198a 0x32ec1f6825b0b56 0x321c273425b8476 0x16ae26580871426) (w 0x1a3611d8a6d07d9 0x18dc20683490955 0x15a42c4838d0c7a 0x2e244dd8a15185a)) (q (w 0x88c3de83710a66 0xe961d287c08b13 0x34dc32382d30f6e 0x14c42c88569162a) (w 0x1a5449987bd06e2 0x16243dd81a10412 0x88c346823b048a 0x82662183ed04b6)))) (q (q (q (w 0x82458a84a90b55 0xfb411182450b22 0x82611d825b0d1a 0x25bc149423b8c92) (w 0x13ac2de85d4848b 0x21c4324425b879e 0x175c62643ed981e 0x166452b874f04e6)) (q (w 0x204434a89330aa2 0x1626303883b09da 0x16463f386510fe5 0x310c3dd8ca70b11) (w 0x82454f45898412 0x140c62885888b33 0x2794534458990ea 0x13ec2c4863f14d6))) (q (q (w 0x8242cc87390f82 0x34e427245898f7a 0x12aa2d5c18d09d2 0xfb43d9877d10f2) (w 0x21c4274838d194e 0x16221f6c2091886 0x17a420c45bd857e 0x16f41f644199122)) (q (w 0x2d046b943ed8b32 0x233c4f5859109da 0xa4c35e86bb104e 0x10643e084fb046a) (w 0x310c5ed81970512 0xac414d82090196 0xfb2065c589055a 0x1f02065c0cb0b56))))) (q (q (q (q (w 0x17c46bd43ed8832 0x82406586348833 0x31fc4ba40cb8476 0xa2c58c897909d2) (w 0x1ed43b286cc8413 0x1ce41398a930f82 0x126c43a8ca50622 0x21c437c84e508f6)) (q (w 0x19242d58d2f09d2 0x13a42d38c388477 0x2e2c2dc8b1109f2 0x185445886e509ca) (w 0xb5a11dc0cb0476 0x21d458b458994d6 0xafc6518a650a6a 0x1924065823b0586))) (q (q (w 0x1eda2c8c23b0606 0x1ed42af81cf02f6 0xb5c30d8b5d0c66 0x237c60d831f0bea) (w 0x2aec62c8b611b52 0x1f041618ca3030a 0x32c15f873909f2 0x164411d83030c92)) (q (w 0x10f621e8d7c82f7 0xf6421e87531a85 0x166660782350f6a 0x28f453280091bc5) (w 0x1e243e345bd9526 0x16f421e85990dd6 0x1ce43e082c31946 0x303c18185910c92)))) (q (q (q (w 0x5ee11d818d02f6 0x5ec24d89a90b11 0xb0c651873909f2 0xc0c06585910c92) (w 0x8ee44d817b8476 0xc0e0538ccd12a5 0x32c21ec93f0c69 0x21822c4c2ad02f6)) (q (w 0x32c5388875058a 0x36022c8c23b0b12 0x8ec2c4859113a2 0x16446c0818d09ca) (w 0x1f022c4c23b0b12 0x13d4222459195aa 0x16f669e83788b33 0x263a2f8c17b0c69))) (q (q (w 0x17c40cb821f0562 0x5ec44d85890196 0x17d623d8aec8b13 0x162411d8d870be1) (w 0x257c52746358196 0x8ec31a85f11282 0x5ee065817b0b12 0x62c11dc29909c9)) (q (w 0x10f22c4c17b036e 0x1ed221ec1b71976 0x3264404863f0dc6 0x162465d843d0416) (w 0x1934043818b0a12 0x275c4e086c10346 0x68e065817b036e 0x8a464c8aa50bfd)))))) (q (q (q (q (q (w 0x68c0bd89d7087a 0x6dc11d80cb036e 0x5ea065c17b0316 0x32e44d80cb139e) (w 0x32a0d1c1a510a9 0x32e0bd818b0412 0x65463084f90889 0x6de0658a9e82f7)) (q (w 0x32c0db861500d5 0x31842fc8b0480d7 0x14bc4ad41b78c2a 0x215c3e04209965e) (w 0x5bc563858e8477 0x32c03588a2887b 0x32e30a8a0080d7 0x1f0225dc3990975))) (q (q (w 0x12b44b545099706 0x7dc3358196895b 0x5a40ed814283ef 0x1bf22c4cbdd03fa) (w 0x26c22f8c06b17ca 0xd9c59e45f980d6 0x95e12c825702da 0x38c18c8c570245)) (q (w 0x27b231ac19318f2 0x365231bc4f50b4e 0x2cd2323c34115e6 0x154c1ec83d10ada) (w 0x1c74381803d08c2 0x15b6035871f1252 0x1f02324c21d181d 0xa943e2464d9126)))) (q (q (q (w 0x1152328c7a10b56 0x17043e284eb088a 0x15a430c85d70bee 0x170c4d885a30a3a) (w 0x1ac37e88cf0f7e 0xa0c682866b8f72 0x1ac1df8741046a 0x1e04328866a8d1b)) (q (w 0xa0c1df8741046a 0x1372328c06b0d1a 0x17dc3dc863b0b86 0x1ac3df85ab055a) (w 0x1b41ca87b889bb 0x2c2c0c781b50bf2 0xa94149820103a2 0x4b432d84dd0f8a))) (q (q (w 0x1efc3d086511b52 0x1a343d980890116 0x19143a086630cd2 0x8fc1df82350dfa) (w 0x13743e241b580d6 0x5bc1df874118de 0x1ecc3df818d0f72 0x6d403581810f42)) (q (w 0x1f04324820b044e 0x175c62e41b5981e 0x2e3449385748403 0x1f0a26ec06b08a6) (w 0xfc43e045f78d4a 0x8de11b87c087e3 0x1f022f6c5ed0f81 0x17343e045cf8b9e))))) (q (q (q (q (w 0x17462e887c08b9b 0x17f227ac4f50f81 0x16e427d45fd8b72 0x172e2e587c089f7) (w 0xff22e3c5c70f81 0x1ac26d43fd8b72 0x135e03584d689b7 0x1f022f4c5e90f81)) (q (w 0x1ac30945ef8bde 0x1836035860c8c27 0x1f02307c06b0c1d 0xfac3e043e787ce) (w 0xfbe1f787c087d7 0xffa1fdc5b907f5 0xfdc3e043ff8b72 0xfd61fa87c087ef))) (q (q (w 0x167a2d1c06b0b45 0x1ac315459f80d6 0x18c603586308c57 0x18b22d0c06b0b41) (w 0x1ac26c462d80d6 0x135603584d489b3 0x8f2317c06b0c5d 0x17ac3e0423d8b72)) (q (w 0x169603585a48bd7 0x1f0231dc5b90d89 0x16e449b4649929a 0x13e62dc84f88ca3) (w 0x1f022bac06b0ae9 0x1ac354466b93f6 0x1a564fa87c08d1b 0x1f0234bc06b0d9d)))) (q (q (q (w 0x16e4549469b9412 0x1aa655987c08d4b 0xefa35dc8190f81 0x1ac30843bf80d6) (w 0x191603586448c23 0x1c5235ec06b0df9 0x1ac38e46c180d6 0x1b36035871e8d8b)) (q (w 0x1f02367c06b0e55 0x26043e046e3917e 0x1bae50287c08dcb 0x1d222ddc06b0b75) (w 0x16e458846fd80d6 0x1c5655787c08e03 0x1f0238ec5b91529 0x21fc3e0471f900a))) (q (q (w 0x1cb62dc8adc8e57 0x2b9a399c5b91641 0x1cfc3e047378b72 0x1cfe2dc8b5a8e73) (w 0x1f023a4cbc30f81 0x2eb43e0474f9746 0x1df62dc8b5c8ea7 0x1f023c4c5b9167d)) (q (w 0x21343e04791963a 0x1b4636887c08f5f 0x1f023b3c06b0ecd 0x2dac3e047c79496) (w 0xe4603583908fa3 0x1f02226c06b0899 0x22443e047dd9892 0x1fce5c787c08fbf))))))) (q (q (q (q (q (q (w 0x1f023fac9ed0f81 0x1ac33347f79942 0x1fee61d87c08ccf 0x20723feca630f81) (w 0x1ac4ae480580d6 0x204641987c09013 0x1f023c0c06b0f01 0x1f023d1c06b0f46)) (q (w 0x25fc3e04819999e 0x29603580a4903b 0x1f023d8c06b0f61 0x1b6c3e048339a26) (w 0x1fb603587ec8db7 0x1ffa426cbc90f81 0x1ac40147ff80d6 0x1cee035873a9007))) (q (q (w 0x208a1a7c06b069d 0x7cc3e0482380d6 0x204e035881283e7 0x1792204c06b0811) (w 0x16e430045e58b72 0x1d1e03587468c03 0x269a2ffc5b90bfd 0x1adc3e048578b72)) (q (w 0x19ce33987c08d6f 0x1d5a261c06b0985 0x1ac41547578b72 0x21860358bca9057) (w 0x244a43fcdb90f81 0x16e457748838b72 0x224e6eb87c09123 0x164a44bcdc30f81)))) (q (q (q (w 0x29c3e0459380d6 0x1a660358698814f 0x1f0221ac4350f81 0x1cbc3e041098212) (w 0x45e08b87c08e5f 0x174a24cc06b0931 0x1f022e9c7c100d6 0x1ac48545c98b92)) (q (w 0x228e035893a9137 0x1f02452cb510f81 0x31843e0489f913e 0x22de2dc8c9e9163) (w 0x11aa45fca310f81 0x1ac054446b80d6 0x21ee035887a8153 0x1f0246ec06b1465))) (q (q (w 0x1ac01e48e3939a 0x8601087c0807b 0x1b7a485c06b12d1 0x1ac59146df80d6) (w 0x24660358ab49227 0x2b2a43ec06b10f9 0x28fc3e049278b72 0x24de0358ab6926b)) (q (w 0x1f0249dc06b12ed 0x16e456c493f9672 0x25362dc8ac09283 0x1f0241ec06b1079) (w 0x16e45a2495b96f2 0x257e5c287c092bb 0x1f024b4c9890f81 0x2b3c3e0496b9732))))) (q (q (q (q (w 0x1e4e3c987c092e7 0x2f8a15ac2b50f81 0x1ac473497580d6 0x24ae035892a91cf) (w 0x2e32400c06b1001 0x1ac5d3497780d6 0x26065e987c092ff 0x2e5a2a2c5b90a89)) (q (w 0x1afc3e0498780d6 0x1d463a887c08d7f 0x1f024c4c06b14a1 0x1ac379437586ea) (w 0x269e51487c08de7 0x1f024d4cb310f81 0x29243e049b1973a 0x273654e87c09377))) (q (q (w 0x1f02407c06b101d 0x1ac19644398872 0x22e645c87c0865b 0x1f024e7cc130f81) (w 0x37543e048499092 0xd961b287c093d7 0x5da468c8d10f81 0x27643e0417780d6)) (q (w 0x27b60358a7893b3 0x2ffa2a6c5b90a99 0x1ac0d949f580d6 0xf5e1eb87c08367) (w 0x1f022bec06b0af9 0x287c3e04497892e 0x12de2dc84b693f7 0x10aa4fec06b1839)))) (q (q (q (w 0x1e5c3e0442b80d6 0x1ae03588528f2f 0x1f02429cbb30f81 0xc0c3e044198832) (w 0x16662cc87c08607 0x1f020fbc1f70f81 0x16e40da46378c6e 0x16e6607878c836b)) (q (w 0x18c23e0cc8b07f9 0x29414b4a018ad2 0x2960988485054a 0x168a502c05d1a7d) (w 0x28263df87b9104a 0x1eec3de88af18e9 0x2f740a181689427 0x239603f88e4942b))) (q (q (w 0x184250fc2351255 0x228a514c5d10bae 0xa6c49c41318262 0x28ce30a81549463) (w 0x1cb251ec48f0461 0x128e16a83390946 0x131451fc6f50d79 0x292635280a6898b)) (q (w 0x81a525c4130245 0x16da527c19908d6 0x2fac52245b78ad2 0x12740534a51830a) (w 0x2976240866694af 0x162e2c5821f0a61 0xe5c48b4a638562 0x15de2bb863094cb)))))) (q (q (q (q (q (w 0x31721cdc39b09a9 0x2da535cc311af2 0x14fc18d85bf0132 0x2f1c63683c11552) (w 0x2c0048227131e 0x65a04cc2b30c2a 0x218c09145bf850e 0x3740b180cf14db)) (q (w 0x298c04c858f00f6 0x12cc25384b50566 0x2a6a03dc00b02de 0x89c63682d70072) (w 0x33e11388a68133 0x1ed422085050ba1 0x1edc075874301ee 0x102c208849f14da))) (q (q (w 0x1e840b9809901be 0x33c03e89630f72 0x2c03d8c3314c6 0x1ee23d816f0012) (w 0xb2409482ad1b6d 0x1f6203ec41310c6 0x31b416b80990072 0x89c3dc817300fa)) (q (w 0x298c0b78c33019e 0x6843578b0a80fb 0x13dc3dd85cf0c8a 0xb5c29883c10c66) (w 0x213c13984b50966 0x89c4c7843d00f6 0x26603e82b30b1e 0xc5408088a91491)))) (q (q (q (w 0x31e40918635006a 0x89c4f780e30502 0x218c16440cf85ae 0x26453180cf0783) (w 0x12cc03d816f0566 0x1ee03e84b5094e 0x6640d08ad30f75 0x9ac6d087fe80fb)) (q (w 0x191435781d700fa 0xacc0b784fb046a 0x1ef425984b505ae 0xc9c633896a8133) (w 0x1f449487bb09d6 0x1ffc36681990342 0x75c15982c90416 0x319c3d9407d8f7a))) (q (q (w 0x27343da856d0956 0x6640d087bb064e 0x1ef418387b708f6 0x4d45788dc4819f) (w 0x1fc007896f0086 0x83c211826b04de 0x1a7435787030426 0x1edc32286c50ffe)) (q (w 0xb2413987bd03ae 0x1ef40eb87ff0416 0x75c23d816f019e 0x1efc15980990f7a) (w 0x129c25984b505ae 0x11040b8409980f6 0x1d9414587c2819f 0x1416139826f019e))))) (q (q (q (q (w 0x147c45681d113d9 0x28e410587c30ffe 0x5bc3da85050592 0x191435781a10566) (w 0x1e2282c6bd0ec6 0x82c3e1880311ca 0x15b615982c91472 0x10cc1c183cf11f9)) (q (w 0x9cc13780eb1096 0x141405382ed0ada 0x191436286af0e06 0x5bc56887bb0342) (w 0x1efc25387b708f6 0x152c25984b505ae 0xff406681228a0b 0x3ac08284330f2a))) (q (q (w 0x684585827104e6 0x8d40b786450d5e 0x15b662a81a6819b 0x3343dd82f30d49) (w 0x20c0bc40cd85ae 0x159c3418d69039e 0x13ac2a584ef0e32 0xb8c48487b28107)) (q (w 0x13ac18f808309fa 0xf646b189ab08c2 0x11ec06687b51146 0x191434e87b7028a) (w 0x1b1438186f70dd2 0x26428286bd119e 0x12d425384b300f6 0x1c48a888c8107)))) (q (q (q (w 0x33604f88428133 0xb8e25880830f71 0x5bc2a283b91b05 0x5cc3dc43b985c6) (w 0xb8e17183b90967 0x17fc0cc84fb0a2d 0x9cc14586af1616 0xc4418c80c70c8a)) (q (w 0x21d44e283c3062e 0xb8c0b781950eae 0xb221dccc330952 0x20fc06382ad1b02) (w 0xa642548bf30632 0x30cc1dc82e302de 0xb8c6198875138a 0x31a1dcc9d10533))) (q (q (w 0x1edc1438037093e 0xac415682e5032e 0x9ec46c43c38536 0x3ac3e1868d04e2) (w 0x191435781271a92 0x221c01c84a9847e 0x1edc097812d03a2 0x1e8417287810526)) (q (w 0x9c2172c6450cd2 0x10cc32d80eb033e 0x4c41e783df0f6a 0x191435782350932) (w 0x1ed2098c0a903aa 0xf3c1ee87bb1592 0x3ac13880c50342 0x221c01c84a9024e)))))))) (q (q (q (q (q (q (q (w 0x346c0c781310f6e 0x2a40ea8d490f86 0xb941508147029e 0x1e8423d823f0502) (w 0x8d432286af0d8a 0x3160b782e30532 0x68427d81c90f75 0xa2c58585ff0332)) (q (w 0x65c10e82c904e6 0x19a41e18b4b018a 0x1ec11a86450d5e 0xa64171816f0772) (w 0x13242018ba4818b 0x2072098c6f1072a 0x3463d7884101a2 0x180a0a7c18b0305))) (q (q (w 0x1f943f181c984fa 0x24ea14cc0ef098a 0x13142ec860304ce 0x1e643cf879d07b2) (w 0xf0e46786bc85cb 0x24ea019c033023d 0x1474307440387b2 0x1db431744a9902e)) (q (w 0x228c313893a898b 0x132611a83d91026 0x2524282c88b0d81 0x151618f89908a2f) (w 0x1104213ca3f084d 0x1362313c7b50f86 0x20dc6e046f190ce 0x20d41c2435386a6)))) (q (q (q (w 0x14742d24743811e 0x250419388b88f33 0xc9c1f582d68f3b 0x240c3a68af509f6) (w 0x1b123cfc01f0a36 0x62427147d9936a 0x21bc42a47e38766 0x34c08080970e9a)) (q (w 0x25c14589048fcb 0x1d341fd82d3079a 0x9c00f8af50fca 0x259a41bc0d30202) (w 0x19441698837076a 0x34c080874d07f6 0xb5c18b8b188ca3 0x2bd404b865107d6))) (q (q (w 0x40400f80270e9a 0x11043dc465181a6 0xf3c07587c3084e 0x109e32887e50f6a) (w 0x109a328c2350b89 0x40401380250f3e 0xe8c3dc442781a6 0x1ef43c287bf0eea)) (q (w 0x25c61388548f3f 0x1d323f2c0d3084e 0xb4c08087e5079a 0x34c21383f905aa) (w 0x1c1a5838a879b 0xe2a3f2c01f004e 0xc7c37845458a8a 0x9c3a6838b071a))))) (q (q (q (q (w 0x15143e246f1803e 0x24743dc85458f6e 0xf3c1e689450fca 0x309c080801f004e) (w 0x109c1fc840d05aa 0x273c31343cd81a6 0x1ee43db89910f8a 0xf3c1c5831f01d6)) (q (w 0x1f8c1ff801f004e 0x25c21383cd184e 0x3204bc0d30202 0x34c41a8b5711ea) (w 0xf3604b83e7085a 0xffe10385a30699 0x19143a0869d194e 0xe342b18569077e))) (q (q (w 0xd0c1a980590706 0x109e03f83e7001a 0x109a3a6c4f51119 0x3e43a683cd01a6) (w 0x32213c097085a 0x3e4213838b0686 0x109e04b842d01a6 0x1c3a3f1c58f130d)) (q (w 0x30941e687e3113e 0xc5c47b838d004a 0x10b400f8af505ae 0x109c07d883107ce) (w 0x1bc21e6c09701a6 0x109e3dc87b718ee 0xf3c06980fb0b1e 0x3ec41888c7123a)))) (q (q (q (w 0x1a9420580d3129a 0x1bc604b842d079a 0x29720b2c17d02c9 0x341a18383071a) (w 0x1f8e3dc87b70f8a 0xe2c02b804f02c9 0x1f96619800d0686 0x1f8c48e88c71151)) (q (w 0x253437880f90fca 0x1a94205840f01a6 0x1bc604b842d079a 0x1f8e04b80d319ad) (w 0x34c3f1842701f5 0x155c31c4427879e 0x1d9a2abcb4d11fe 0x109c2ab87b90bee))) (q (q (w 0x7c1c683b50716 0x25343f180fb14aa 0xf34352840b01a6 0x2f143788097085a) (w 0xaf41598c3c884f 0x6400f8b530c7a 0x6666b816f01f6 0x1f8c07d801f0a89)) (q (w 0x253420586f10032 0x10b4352842701a6 0x1ee41e78097079a 0x25c21686f1169e) (w 0xaf66538a088033 0x1ee426c8711117a 0x64446284a71866 0xc9c23d8569034e)))))) (q (q (q (q (q (w 0x1f5427c84770ac6 0xcfc53f805700b2 0x344c2838d1206 0x261400f8dc1106a) (w 0xfc41f28903067e 0x25c21680d30032 0x34c00f800c8033 0xf3604b842d0716)) (q (w 0x6843e1851d10d9 0x1eec48685f909da 0x1ee43df8825194e 0xefc3a087bd0f0a) (w 0xf3400387431242 0x10b41e780eb1b82 0x25c1f884fb07ca 0x233c32843cd8032))) (q (q (w 0x23fc3dd86bd115e 0x13ec1e68341178a 0x6404b83cf07e2 0x31dc3e787c4879b) (w 0x186c51c85d7084f 0x9cc13e87c3124e 0x3e43ca81a104de 0x1ef406980eb001a)) (q (w 0x1eec32286af0f72 0x151600c8097079a 0x1d0c1c68ca70b49 0x1f21c2c7bf070a) (w 0xb5c24187a102fa 0xe1418f833708c2 0x1f0c400851f04e6 0x13dc3db83cf0fbe)))) (q (q (q (w 0x1c0c1df875d0e82 0x1eec3df84270d8a 0x8ac0dc407d8f7a 0x10b4075807d0373) (w 0x1eec32286af0f72 0x1c07d8019079a 0xf9c06987bf0a8a 0x6e42e7407d812e)) (q (w 0x13dc03e85d701d6 0x643dd86450d5e 0x6e6653880280fb 0x194219bc07f0796) (w 0xcdc03e8385915e 0x1af446780d3079e 0xe1203ec0190f76 0xe1635e88cf079e))) (q (q (w 0xf9c1a988f711c1 0x34c3dd807d070a 0x1f600c8097085a 0x2f141c083270a79) (w 0x9c21a9c42d10e6 0x1abc23383818522 0x1b14322803d0e06 0xc7c18b8b4309d6)) (q (w 0x1e744a8853d0332 0xc5e1f387b7079e 0x14641c2c51d0bf1 0xc5c03f8ca7149e) (w 0x23dc41a87bf06a6 0x1ef41e680eb07ce 0x10b4439838d0032 0x248218bc09700fa))))) (q (q (q (q (w 0xc5c27d88ff004a 0x6600c809700fa 0x1f665380790f85 0x3ec27481890125) (w 0x6260698019003e 0x7c0c483b30125 0x329c2fc41898032 0xec41d9838d0f7e)) (q (w 0x1eea18bc5190a3a 0xc5c4b387bf00fa 0xecc0a083b1081a 0x6241c4838d0756) (w 0x6404b842d178a 0x13a4205814080fb 0x1c07d818b10aa 0x6600c80d300fa))) (q (q (w 0x1f9c3f58215180d 0x199c34e87e90f16 0xe8c1a6407d8c8a 0x39e0738a04812f) (w 0x10ba0c4c0191755 0x18b43e243178032 0x1af21a6c3bf0eda 0x10d427587bb1816)) (q (w 0x1eec0d0898286a7 0xd4c1d5c6bd0cc6 0x17421a9c2d91432 0x44c0718605095e) (w 0xf360b481630826 0xc5c00c80eb06a5 0xde218bc0070202 0xd4e36287b30dd2)))) (q (q (q (w 0x10bc206c2d9181e 0x4a401b8787084f 0x2f3c431819707fa 0x59415582af014e) (w 0xb5403888b502c6 0xeaa0b2c17d05a2 0x109c075842d0a32 0x10d61bc87b2885b)) (q (w 0xb5c21683e7084d 0x3ec18b810102ca 0xf1c5e88787000e 0xec01b81cb037e) (w 0x3ec080831702ca 0x17f41314165800e 0x109e38f823d094e 0x8a2216c3fd014d))) (q (q (w 0x20a40b1806f00d2 0x5f408c81651b3a 0x218a034c00701f6 0x5f4034812912e2) (w 0xeaa034c00701f6 0x118605381658e3a 0x13ec04c846b0fe1 0x1ebc08b84f68133)) (q (w 0xb5c23083450132 0x5a4607806306ba 0x1bc0f68d8f012a 0x45e0be82c90416) (w 0x36f402a8b190799 0x1560be83f10c92 0x1c19d8b710131 0x7b60af84768133))))))) (q (q (q (q (q (w 0x2bcc1e48d0f0639 0x2640f68169093a 0x82c072811300aa 0x38c0cb81c71696) (w 0x1560be81150592 0x266038856502d1 0x73c04c816505ad 0x3ac322869d040a)) (q (w 0x1f2c103416582fa 0x1914374869d06f2 0xc7416c82f30d8a 0x1c41e4878705ae) (w 0x594053816909ca 0x71c04a8c0f00aa 0x82c08b81971696 0x5f408080eb0592))) (q (q (w 0x38c0898115062e 0x1c07d806901ca 0x45e0dc87ba80ab 0xbcc29c4165981e) (w 0x13941e4882902ca 0xddc3d9416582fa 0x18c18f86c50dd2 0x1e1c607809503be)) (q (w 0x1564206882e8373 0x6e419e806306de 0x1e1c1e480951962 0x13940b282d7022e) (w 0x20a4157817d181e 0x39408983170202 0x5740b0800701f6 0x1fca031c06900aa)))) (q (q (q (w 0x59613684f707fa 0x13ac360893312d5 0x6e61598a210fe6 0xde43e48ba10f99) (w 0xefc16c86e90eda 0x5940dc86a50d8a 0xe3451082b30536 0x359c4df87e082cb)) (q (w 0x1a4c0f8862f097e 0xefc374834d0eda 0x59430d86c50bae 0x16c46284770ac6) (w 0x2bc54d84e500fe 0x574031822111a6 0xacc157882902c2 0x38c07280550536))) (q (q (w 0x40403481150226 0xc5c00380fb02fa 0x16e6538ca880ab 0x191434e8063981e) (w 0x1f1456687a280d3 0x288427288130f6e 0x5f414d82b302b6 0x1eea089c13b0256)) (q (w 0xb641a9415b9006 0x303c3c3815b0a32 0x13940aec2c90416 0x71c0dd812902ae) (w 0xa1c5a582c9038a 0x17c4053416582fa 0x9cc08a816b0373 0x125a0b5c13b01d6))))) (q (q (q (q (w 0x57427289790a9a 0x8a464c815b02d6 0x1c0d3817d0416 0x6e409f415d82ca) (w 0x5ae0758273022a 0x5f40b5815d0591 0xc5c02a813b0226 0x576003810101f6)) (q (w 0xb5c38e81f300d1 0x13940ad83c906de 0x31e40ab80e5032e 0x1440ae8c150252) (w 0x5ac1648c990416 0x17c0b2817d181e 0x4ec18b81130202 0x55e00380fb00aa))) (q (q (w 0x363c0568c79032d 0x2ba056c17d0592 0x24da0adc1190582 0x147410583bf0e82) (w 0x17f41b48b190ac6 0x8f4131841105ae 0xe409f8a87014e 0x2b40cb80b101c6)) (q (w 0x55c0ad82c91b1e 0x594028805702fa 0x17c09d805d0226 0x40407d831700aa) (w 0xec16b4055800e 0x6ac13681cd07ce 0xdc1e2405f917e 0x2af438e403b8076)))) (q (q (w 0x3940b081ab05ae 0x17c01d8129039a 0x265c6b285b50b02 0xb24159817f000e) (w 0xee0be82870446 0xb5c4ef840f0251 0x73c34c87ba80bf 0x2b62c0833d0ac6)) (q (w 0x2b427b83ab0fe5 0x72c02f89c3181e 0x319401d85330a7e 0x88c11c82c90566) (w 0x17e0be8193050e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252047977019793419),(1,8523382166934332252302),(2,218254266155014),(10,7261360160768925175141195976376392),(11,1121523315909451977),(12,14161666199),(13,1085494517749588166),(16,69823620530027545866322034),(17,14429577351),(21,673463562802440916150704545799),(22,46524764912514075155380629188968103953),(23,1058466322915647630),(25,55616823422429918951276679),(29,4888635183645644653197180171133067),(30,58830449360938),(32,53199119357154349924098187),(41,8707921669663579807883),(42,1080950232366334091),(45,1360219044565876750),(47,4888593090962860702489074444886038),(48,936862535705043083),(49,1360219044566384784),(50,370240508544743051130977787889309098033158),(52,131957100494992),(53,990912322330320938),(54,123709756276881),(60,544997684231667760),(61,1139543211910078497),(62,594281949503941147152236544032),(65,9335061429120135864353),(66,15100780689),(72,1040445877024596103),(74,13825605775),(75,8855473036626630074385),(76,507612241893141447603477659787),(82,114860719424487788259270685),(83,995415378846400626),(84,7717863450),(85,563012083009576977),(86,8892389115898031595534),(89,515043206896254627164032450700),(98,1139532212229529633),(99,64079857652130375701569672),(101,1139547610627408053),(102,11142315350214140239889),(103,4464621029226963460152),(104,124259512541298),(108,9298280541963685781685),(109,1878064819844915225),(112,56826191963904516446904460),(115,4462655056206179614460917306245259),(116,64078972100324597892792456),(122,12987016787981905428497),(126,13577312604388663763017),(127,12987070831177098764368),(132,8634067138824910782578),(134,14020088512500382474269),(136,13356005721448724906026),(139,131956831551502),(142,28723617905),(146,132506252452040),(152,68623768606604394096035635098511138895),(159,66498963705985443386523794),(160,123709286916303),(167,132506252435609),(170,9298280541963685781730),(181,36225824113291865170884421416161304722),(184,544997684231733304),(185,85772108308513),(187,436897547668365329),(189,1121526065359798453),(191,132506251927705),(193,132506252435616),(196,118211393167511),(199,222104838832168),(206,1612355193965133865),(209,15101132953),(210,15101305032),(212,15637995687),(217,307043890381960378622180409382),(218,9187406389748276551695),(219,136905372565685),(222,1558361475654434842),(225,136905372598441),(228,563016481593032729),(236,1630361895557480459),(244,269898132273184108093777444874),(245,128452353101016640017219596),(248,9298240005718076661856),(251,9187564043225106022514),(256,1139543212648005749),(260,9298280541963752890580),(274,1121528812259319953),(280,563016481593065501),(283,99517816004722),(285,1139547609016713330),(286,12013682803),(290,94902890647218711393550342),(294,13356005721448725045327),(295,1085495068646301857),(298,9335137995815923671154),(299,544756790485752738703819907216),(301,97863179329587),(332,76171477202630144535748633),(346,1139531664151781490),(347,1139543211641249949),(350,1657456619301240940),(359,220457719136328),(366,67797402372312750923445173886997069834),(369,1139532211961094177),(370,623996741244112792066540101656),(372,118211594313880),(378,118210990121095),(379,8892398125847945208020),(381,1044936275129999447),(385,8597196169775274377330),(395,113809588109451),(400,1747449987975569480),(401,12416606359),(403,127007620407462),(406,113648325319807451179917368),(408,76473450484245341574242449),(411,1080977719821459559),(420,8634067138824709456076),(423,436899196801646618),(424,6774587279018832520536411041497158),(426,63145794036037720617211347521329856569),(428,15200626076826045120544),(431,1067481769178652810),(434,9187564043225575850098),(442,9187537018878160076914),(445,1139540462862172328),(448,1396139526535208982),(450,128100688592944),(456,13245271208861257801798),(461,12987016787981905887309),(466,70730462468694406227099762),(469,15435980822),(476,9335065932719696273441),(479,413),(480,846773498512933017),(481,371),(485,113809252556943),(491,121510330515570),(493,6936809416135599331503817682403334),(496,34457559077345613054541842),(497,846853145309220564801958363154),(499,118211795902578),(500,990912328974876819),(501,120410819158130),(502,76473745623115283454853234),(503,117112149532786),(504,120410953375858),(506,118211661160562),(507,120410684416114),(509,963886882650996851),(510,981901281160478835),(511,911215151668893829502322737166),(513,522480784801194034),(516,307045703955184262902547415072),(522,14161445043),(524,1139542662825025650),(527,1085491219147604110),(529,166033436753934),(530,1540279456911474758),(531,2765593250622133006775413240720927707985248402),(532,1540279456911376406),(533,12986944727089064566861),(534,66801195282514881545879698),(536,968389381894381715),(538,1504315530608689166),(540,73753072219680453824766066),(542,8892339553210977157153),(546,129758144512172),(550,517972787932479526),(554,131957099831405),(555,36271058496239748084465688),(561,62569475050789542951002254),(562,1558296054712582170),(565,303),(566,203417436708962),(567,118210788909194),(575,139104932872306),(580,1837521980522823709),(586,37480131907821365445066780),(588,50583642456090),(593,9335110967620351402099),(596,1896143544348737592),(597,128657490829387),(598,76473192207307015183794383),(599,6604655040650330390664),(601,123155772538913),(603,5050914270538354700687120524247155),(604,563016481593057309),(605,508963388580814865),(606,16711614581),(607,563013731606028348),(608,12322888965331752706065),(609,3579078226249758539805),(610,1855551773738762300),(611,12765628834750780792858),(612,563013181447528474),(618,1585320401323098192),(619,1585320401323098144),(620,1585320401323032608),(621,1585320401054597152),(622,9334899244553942073369),(634,129208120270962),(636,15436898419),(637,15705333875),(641,15101141137),(642,381),(644,118207567519858),(647,623996742093032377854448730280),(648,7932820613957418115208),(649,13651540942794041221170),(650,8892371099300700741833),(651,563012083009683516),(660,37783396483989687744757812),(662,891425031574052344718489354278),(664,1139543212715114672),(679,1630361895557636173),(694,103365301502086),(697,13577366650333038387277),(698,53332488683552),(699,14020088496555383291949),(700,33853944816845430664527916),(702,481935193277063238),(705,9187564045425672847533),(707,1139539913509404845),(708,39216992786671387072716754495661645964),(709,139104395690157),(711,123155504037921),(712,71335294367430789385797746),(713,3579082724901046714385),(716,1062978720179257458),(719,1657386792527921232),(720,1657386792527921200),(721,1657386792527724592),(722,1657386792259289136),(723,72846451650959024357851345),(725,16980385937),(731,1085495067505197165),(732,11142914413087824150566),(733,114860719424487788796141597),(734,100953866267494516076961806),(735,101716906573977),(737,131955220553809),(739,134705409843314),(740,136903359094898),(741,124808731189362),(742,134155586912370),(743,134155586650226),(744,134154512908402),(745,68727127891997),(746,124258908258418),(752,12987016787981636993041),(753,36272091640008665385730100),(754,74962256293718162583183475),(756,139104933027954),(757,136905641074802),(758,136905640812658),(759,139104664330354),(760,7717978134),(761,1117015867252736089),(762,126039851265291479042154522),(763,136349643186265),(764,62129386946608),(765,12766200861180407545948),(767,1139547060938580083),(768,9150688560678224183411),(769,563016481593032760),(774,1693419988130267224),(775,1693419988130267192),(776,66528238829624),(777,1693419987324829752),(778,16980582641),(782,1837521980254511180),(787,1117010361842286614),(789,1711436585663037532),(790,1711436585663037500),(791,1711436585662906428),(792,1711436585126035516),(794,63173163291923003515019408),(795,40047760311273757084720126559883165810),(797,1062974317032202355),(801,1414216053290786842),(802,432),(803,8080619774019407945867),(804,986406529451376754),(805,309521584070648508298478125089),(806,1062978720179241074),(807,12987052816778656350240),(809,213856219643910),(810,8486466158039661658246),(811,216055242899462),(812,213308745809960),(813,222652312666118),(814,224851335921670),(815,224853617901608),(816,138555109056627),(818,990912328437547147),(819,53332488618016),(820,3547451),(821,9298276030116244635762),(824,3514641),(825,76170628638939238846660722),(826,216057524879400),(827,3318039),(828,3514649),(830,3318043),(833,3318049),(834,218256548134952),(835,216059672625224),(836,3187043),(837,3187015),(838,3758506006),(839,3219787),(840,218258695880776),(842,1139547610761887858),(843,66526292361241),(844,6912557070),(845,1139540463198052466),(846,3547439),(849,3318091),(850,981902930495455347),(852,1139534964968824946),(853,9187564045424129376432),(855,3547447),(856,4427475311459307946008),(859,8486488680436113932402),(860,132505983885488),(861,1058473471284658290),(862,420),(863,8670956121169920614514),(864,416),(866,428),(867,222656742391880),(868,195168951697480),(869,563003285842886688),(870,424),(871,3355787290),(872,136905574072434),(873,224306009833544),(874,132506990543009),(876,32039633624114613744893962),(877,1139547610694869106),(878,13577366650333239771216),(879,3948067152569081397327),(880,139104596238397),(881,124259646742642),(882,124259109585010),(883,3481935),(884,3514703),(885,1139540462795399282),(886,3187027),(887,12987052816778052313120),(889,6912860171),(890,3449175),(891,3514711),(892,1080981022584717456),(893,1085496716705767562),(894,563009333156724765),(895,1117025214175879373),(896,9298280541963484373107),(897,3514715),(898,815239503753166984),(899,1085496717980950733),(900,623996742093032377856596476104),(902,4612172460518826835997),(903,9150666050929377345680),(905,9335038877586894831756),(906,1062978720179503218),(907,139104597278881),(911,120410953269362),(912,827043686533867342118183862342),(913,827042477460455760500823244872),(915,123624987840968476690931730),(917,94909679841768689114169404),(918,8117553798412569755763),(919,990912328974811250),(920,846853145309220565352855535686),(921,1135044009322422387),(922,1396234096078643256),(923,981902930294153331),(924,9003029041347177382002),(925,7707625169460437423097580949741640),(927,76473708734155476956676211),(931,62129386938385),(932,74962256311735308865028210),(933,1504253408134668358),(934,1058472919313727602),(935,968387732828217458),(936,75264524660120517112094834),(937,986406529787306098),(939,139104395567219),(940,61479310120983581885907971940762877992),(941,12987016787981905813536),(943,6774587278111916776881606179225670),(944,13872496542763753201752),(945,3449191),(946,14362542103),(947,53332220182560),(948,9335169526511208890573),(949,4612194984015663063088),(951,1558296054712647709),(952,8486488679886492393677),(954,1135039054674198608),(955,544999334170386520),(956,12987232991552560046177),(957,563016481593065532),(958,981902930159935603),(959,563016481593196636),(960,4026941466),(961,8302021239699354034383),(963,1080987069696835665),(964,623994324019996184869802205299),(966,11142914413083662532622),(967,1085481873164337325),(968,990912325082046578),(969,139102986346610),(971,8523391177982414659698),(972,1657452763560935472),(973,1049465171444646094),(975,9298240005718076948584),(978,12987052816778924785689),(980,1117015858796429344),(981,544988887400448032),(982,28455182449),(984,7181140018),(992,594279228978066643760893263987),(995,76171182131349938308202610),(1000,9335038901779036323954),(1001,5111783787105867728239913338519752),(1003,557128634464950065476003823750),(1004,47834259308566),(1005,7708187196958688130282974519984208),(1006,1017937225139748978),(1007,1139547610090455154),(1014,436899197002973213),(1016,1360215745761771534),(1017,9298276030114096889970),(1018,71032952232058840738758770),(1019,120410952753266),(1020,63145794622824019616750662465285308460),(1021,1139547610761625714),(1022,124259244089458),(1023,3221569574),(1024,13873068562588793446456),(1025,6912606222),(1026,544992735355256857),(1027,1008885488952279089),(1028,13872496542762007986201),(1029,113813011112078),(1030,3383655),(1031,7181139994),(1032,124258907996274),(1033,7718010906),(1034,1058459725644046478),(1035,3449209),(1036,986406529921523826),(1037,508960090113040416),(1038,120410952876146),(1039,508960090381549647),(1040,563003285641101341),(1041,36573843430029008950460454),(1042,131951059804241),(1043,3481959),(1044,12684951709),(1045,66527433523256),(1046,1058466873409683663),(1048,118211460325511),(1049,1139547609687883890),(1050,116562259992721),(1052,106390084357094681826557981),(1053,166033168400426),(1054,1711436585663029293),(1055,101716369670297),(1056,1017933926738837618),(1057,166033436835854),(1058,1135043461982617785),(1059,1711436585998581813),(1060,136903627808882),(1061,118211527385238),(1062,1058472919582457970),(1063,12416606354),(1064,1139543212648169641),(1065,1139540460714762354),(1066,15101296793),(1067,626472622171535567917967384691),(1068,132506252337312),(1069,3121523),(1070,12684861564),(1071,3514721),(1072,1711436585126035485),(1073,12416549017),(1074,8486515705333017067720),(1076,3416379),(1077,132506251952285),(1079,1013431426891784399),(1080,139103322103968),(1082,139103322218696),(1083,1139531116141191322),(1084,139103322202272),(1085,284755528844462396549617623062),(1086,48384350666774),(1087,1139528917520367730),(1088,117658147283078),(1089,9335169526511544582259),(1090,1950171898013155366),(1091,139103053766856),(1092,563003285104230429),(1093,3416445),(1095,34155733486815632425099278),(1096,9335169526510470668403),(1097,8302003222002040750194),(1098,1612345848116207695),(1099,124255217016946),(1100,3416411),(1101,12986944727088460570656),(1102,968388282987126926),(1103,139104932921458),(1104,7932928706946014584967),(1105,517964540790104090),(1106,1139547610090717298),(1107,1139543210634641553),(1109,1053963273782313099),(1110,13208413754460270542886),(1111,128650578813027),(1112,16711590002),(1113,8634112177563386011744),(1115,1135041810433212531),(1117,9150670557827942449320),(1118,3481969),(1120,1135030266030686301),(1121,1139539913106604205),(1122,1135039063399211180),(1124,1085481323207401670),(1125,1040445877024571527),(1126,1414199009651957786),(1127,3449203),(1128,9335106467318923386994),(1129,6494024117452704669832),(1130,986406530189934742),(1131,1085497817761079469),(1133,986406530055766216),(1134,463919145969901590),(1135,129207784521866),(1137,136904768397426),(1139,596749969571990183645884940344),(1140,123709756670152),(1141,34759827421229969580310534),(1142,1918659564040838266886),(1143,1693419988130209817),(1144,13651153631026661179442),(1145,3416435),(1147,132505379938511),(1148,1058470171944542317),(1149,196819494387782),(1151,1040455773166624934),(1152,129207784136843),(1153,1058466322848465038),(1154,1121528812528042168),(1155,72846488503903778604712080),(1157,486447589735653418),(1158,13577348635934461796369),(1159,986402131404865678),(1160,71333560125763489681776779),(1161,12987052816778924843040),(1162,1040449725651321031),(1163,544988887400505424),(1164,66194370657973198062354454),(1165,139102985822269),(1167,1139531116342493384),(1168,1040455773166624902),(1169,1666447868322136114),(1170,139102986403957),(1172,3481963),(1173,7181058074),(1174,139104060407989),(1175,172631043571738),(1176,12987624843750588809241),(1177,3416427),(1178,9187564043226246914162),(1179,13577938677313427013680),(1180,139102986403949),(1181,63779392602162),(1182,1085497268072218825),(1183,1139531116543623282),(1185,186372858675272),(1186,132506252443855),(1187,1058466323049865370),(1188,14020088508102268911676),(1189,118211393167510),(1191,13577938607485915627568),(1192,1040449725315760270),(1193,123709890977992),(1194,8892299034010014261387),(1195,9150670557827942711496),(1196,1666395641519759447),(1197,1121520566325100658),(1198,8080637785666051260531),(1199,1139547609687761010),(1200,197366095593494),(1201,139104395559032),(1202,16711614569),(1203,1121530463741853896),(1204,1139547609687752818),(1206,1085491219147604166),(1207,229707772936142854),(1209,1058466873409724530),(1210,963853891262013519),(1211,66528238829593),(1212,15101173920),(1213,3099395317540793450536),(1214,9187564045424532250829),(1215,123323420671523352985853984),(1216,8080281956762583310425),(1218,1058466322915647686),(1219,1135030266030063648),(1220,85768014364714),(1221,139104395993248),(1222,9187564032779678744752),(1223,1139543212648005808),(1224,563003285842837578),(1225,139104597278893),(1226,9298244509318241820880),(1227,132506990739625),(1228,13356005721448725102666),(1229,12618608887587232473170),(1230,1121528813870252208),(1231,515043509127709532471063355532),(1232,1040449725517127830),(1233,12765709902292852490266),(1234,114363102093451),(1235,8892371096552592826482),(1236,1139527816330846322),(1237,1540284404713799705),(1238,8707921672962785812686),(1239,13577312604388730871887),(1240,76473450484238745779642482),(1241,1040455768401371274),(1243,1085497266461343889),(1244,12987070831177367224352),(1245,8671010164368401842290),(1246,55616491349509745386070151),(1247,563013732679901244),(1248,139103322103961),(1250,15101198489),(1251,1121530463809020113),(1252,72544183262030423676649504),(1253,9187577554025263587538),(1255,139104932823154),(1257,14430126215),(1258,113813010128967),(1259,139103321661585),(1260,71032472535644278411550834),(1261,8634058125577939419334),(1262,8892389113150192607367),(1263,1035946125889749192),(1264,14430126151),(1265,8486466158589753508040),(1266,15906644173),(1267,130307229122760),(1268,1558298803491651613),(1269,118211795402866),(1271,16174710961),(1272,139104597319900),(1273,136905574195431),(1274,544988887064903712),(1275,8671005660219488985293),(1276,1058469622188753101),(1277,8302030246898474532978),(1278,563016481593057340),(1279,15101296785),(1280,1711498158918041660),(1281,72543851153076505290539169),(1283,8707921672962785788108),(1285,8670983144970466771151),(1286,132506990280809),(1287,9298244509318241714380),(1288,100949475365906288218857546),(1289,1630431723404550252),(1290,66498963705985443386458250),(1291,123709286867144),(1292,127008023134415),(1293,1121528814205984976),(1294,123709823779005),(1295,7718395930),(1296,12685041810),(1297,9335151511563212128460),(1298,121510397894811),(1299,127008023118031),(1300,7748434218219788238904),(1301,195164521971718),(1302,4206317070394803175430),(1303,123709756670109),(1304,139102985756733),(1305,1121528814071767266),(1306,1085491220087267537),(1307,132506722107553),(1308,139104932528242),(1309,1747449987371507729),(1310,563016481593106461),(1311,343),(1312,990912328638890130),(1313,8486466158589753491595),(1314,15101296797),(1315,1139531116543705242),(1317,8154420248466060157078),(1318,76171182131347190535807180),(1320,15101190301),(1321,16980385949),(1323,8302030246898272804978),(1324,76473450479738995382894798),(1325,3911169165215450349574),(1326,563003285842821152),(1327,37783101318056363772248104),(1328,111230473644551600941629537),(1329,16980517037),(1330,4464548965584940425233),(1331,136905372786849),(1332,76473745650166570851860680),(1333,1139544862318485736),(1335,14429634643),(1336,1139543212648267957),(1337,9335137998014544224463),(1338,544757697290793403921059741836),(1339,132506654998697),(1341,139104060399773),(1342,139104597278877),(1343,1058470171944542347),(1344,139102986149997),(1345,132506990542993),(1346,1139543212648169617),(1347,139103053611165),(1348,1085495617529675945),(1349,1666456664415027250),(1350,563012079183962138),(1351,7416298266895443984529),(1352,1058466322848489614),(1355,1085494518957662409),(1356,1666456664482406450),(1360,132506990485703),(1361,132506990485680),(1363,127008022667399),(1364,132506722107537),(1365,132505110978665),(1366,103375480398456633684475911),(1368,123709823770769),(1372,139104932823221),(1374,1058466873409249419),(1375,136905574121644),(1377,61147003124512628533347499552801423432),(1378,14429634631),(1382,138553499271261),(1384,15772475506),(1385,127008761258150),(1387,127008022642823),(1391,132506252443860),(1392,1540297598853234713),(1394,9298244509316563935374),(1396,9298244509318174605513),(1397,1540284404713701401),(1401,121510733349021),(1402,113813212414094),(1403,127558852821160),(1404,127008023060630),(1405,16712106041),(1406,136904768807138),(1407,1085496718383489169),(1408,1044962122311016615),(1409,1121528814004502732),(1411,11544125595),(1412,1121523315976560841),(1413,170432020283430),(1414,76471494575357100204613680),(1415,127008023109782),(1420,16712007833),(1421,136905372786914),(1423,113643491678320666228826199),(1426,1139539913106366621),(1427,16712081577),(1428,1044962121573064870),(1429,1139531116678127770),(1430,132502963200081),(1433,130306826453197),(1435,13392845157603515949088),(1437,53199119357155448965939336),(1438,544755279439118145865691332752),(1441,1044962122311327951),(1443,114363102445707),(1444,1058462474557808840),(1445,103365435662481),(1446,1139547611030405333),(1449,139104597401773),(1450,1103511116020621519),(1452,986399382491603098),(1455,76473708761179823500034248),(1457,1040445877025063113),(1458,11275657359),(1459,126458870366247),(1460,14020088512500852293692),(1462,1067469673812541582),(1463,103915929796765),(1465,896308694488260742),(1466,76473450479738995181469876),(1467,1058460275534078091),(1470,9298244509318241714379),(1471,132506722099345),(1472,108208011521560239842902054),(1475,9298276029017135185952),(1476,132506990731433),(1480,1121528813870399656),(1481,119857170497679),(1482,132502963167313),(1485,64986551913254707258335368),(1487,1067467474789310662),(1492,1135044011469906035),(1496,986402131270672523),(1498,118211594117258),(1499,34760011924705549935132697),(1500,1139543211977171151),(1502,37783396502006285545832488),(1503,111611974123661),(1504,1139543211641512124),(1510,118211392749703),(1511,123709890822301),(1515,120960977551507),(1516,1044962122311016591),(1518,8117414157133615882380),(1519,70427603630808318149271692),(1520,127243907148985244444270679),(1523,1139539913106628796),(1524,172631714603050),(1527,85771571437601),(1528,136349643120727),(1530,170430141087763),(1531,1612345298024603689),(1532,9187559539076595622088),(1533,1049465171377447046),(1534,9298244509318174376113),(1536,170431214977046),(1537,1121528814205788361),(1538,139104932864114),(1539,166033437286448),(1540,129207784546474),(1542,9664323599),(1543,13825605647),(1544,1932087675817869326),(1546,128102769434758),(1547,4612231007314721300560),(1548,123709756661920),(1551,213862662881379),(1552,1135039612953878697),(1553,8523413693231168536710),(1554,1058472919313989746),(1555,995415378779332754),(1556,7416311777694326096007),(1557,9298172442926029996188),(1558,1085495068646342832),(1559,614091105900292572029103235270),(1561,123155772473377),(1562,12322906976431257542726),(1563,16711622828),(1567,1135028616763613340),(1568,1062978718636040331),(1570,1058466322848080019),(1573,13577348635934797389872),(1575,905307647808536721),(1577,9298244509318174744777),(1580,129207784661199),(1581,1121528814205984944),(1583,111610900471954),(1585,103367622153040725921095702),(1586,136905372401833),(1588,1396182407488675862),(1589,126457662332999),(1590,132505379938449),(1592,111830250518345513156714546),(1594,199018853261410),(1595,138553095626845),(1596,6789217058629136621704),(1597,6936804533563976482933),(1598,114362498023439),(1600,1058466322848104590),(1601,7859141725703172726934),(1602,9150666051479267508390),(1603,10805313552),(1604,88518270001231),(1607,1098979471732318311),(1609,8671005660219421343883),(1613,10805714972),(1619,16107307057),(1620,166041959661582),(1621,71032878391039350506381512),(1623,15503081578),(1624,16711999657),(1625,170432020283414),(1628,1139547608614240440),(1629,16980091048),(1631,1139547611365474472),(1634,10469728283),(1637,1630433370859986986),(1641,103365905481785),(1643,968358042658816138),(1644,41875225666782005104206695762565955729),(1645,1630371792169033826),(1648,15101198493),(1649,1824026575072108616),(1650,1837537373954220104),(1652,224858248519724),(1653,196819561537634),(1654,106390084321065885076029457),(1655,1058466873409659027),(1656,122115527869590047027462184),(1658,1058466322915647623),(1659,1085487920612253835),(1660,1121530463808970936),(1661,1139539912234213546),(1663,1085496717511073962),(1666,123705796829329),(1667,15101288605),(1668,123709823811791),(1669,1558298803491717149),(1670,8195009592078595304595239553302568),(1674,1747430194014388253),(1676,199026839224427),(1677,170432422887465),(1678,117581244339748101895807014),(1679,3422904359),(1681,1010267275124060900622499700743),(1682,3911169165217732329512),(1687,139103321718941),(1689,172630506700850),(1691,1630362445917413455),(1696,1612345298024849487),(1699,10201260055),(1700,139104932503705),(1702,828720062306918487),(1703,8265136755452319170704),(1705,66497856833787026402918545),(1707,14631002247),(1708,66196547657538609962229900),(1709,120407060603014),(1710,6789217058629136621718),(1713,1666395090623094871),(1714,9298244509318241558704),(1716,222657211752454),(1717,91882384153824787821821968),(1718,1121528813870252141),(1721,1612351895698735207),(1722,1139543212648317100),(1726,1950190589710745614),(1729,85772108693537),(1731,1139543212648358057),(1732,12081045649),(1733,83572548182049),(1735,101166680875153),(1741,828759099735015581),(1742,828759099734991001),(1743,515045322516402917370663878790),(1748,14631010331),(1749,13208765039629923311714),(1750,100949475365906288218857486),(1751,8671005660219421368459),(1753,76472638732920062094139546),(1757,56825306493165181198278796),(1759,1035941177348661382),(1760,1085484072322023622),(1765,76473561115163589048770715)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2259379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c60038c1518f1 0x44e003803f18f1 0xc5421784270859 0xb441698b3d0252) (w 0x38c058861f0226 0x3674113821f032e 0x5aa058c82902fa 0x218c03781630276)) (q (w 0x17c41480b1022a 0x3ec0be831700aa 0x15607580070202 0x28940b1405f99ae) (w 0x241c42281fb0ba2 0x241a058c6b90942 0x2c207dc07703f6 0x58c0b681430be2))) (q (q (w 0x2cec191817f01f6 0x7c43182af0b16 0x154075805f0202 0x46408a817d04e6) (w 0x191200fc2c10516 0x146c1d540b18d5e 0x235c45d40fb9022 0x50e2f88c248227)) (q (w 0x205c2eb860f0f85 0x50c27d86bd0ba2 0x3ec08985190a3a 0x335c0808025004e) (w 0x644f7883f0646 0x3ac1458281003e 0x143a00fc27300aa 0x1e3a012c8bb0b02)))) (q (q (q (w 0x163401240fb843e 0xa6417240259176 0xb5419c872c8287 0x56e2c78b8682af) (w 0x25e20a1c5f30285 0x5ec4f7415d830a 0x5862c086b90dfe 0x1dc164828b14e9)) (q (w 0x5ec4f78197055e 0x584593858105aa 0xaac583816882cb 0xd6c2b18367032a) (w 0x5ae2c082d112ae 0x6440ee8c0f0159 0x158c0b589ef1176 0x255c47b83bb06b6))) (q (q (w 0xb54168816102ca 0x2e240cb40ad8b02 0x2b5c0ab41618b02 0x76c006801f0e2a) (w 0x2f7453a835b0b12 0x3ec35c82c903fa 0x58410f82af00ee 0x16040568b8905aa)) (q (w 0xb241dd825681f7 0xaac0ca86b90b66 0x158c31d81dc82af 0xd8c2d6816915ee) (w 0x16045c4835b06ce 0x28520b0c2ab032a 0x77467f856306c2 0x6542c080530b02))))) (q (q (q (q (w 0x50c3da40538556 0x58402941438d4a 0x3ec0ab81950b32 0x50a029c581015a) (w 0x2c1c2b0414385aa 0x9640b181430a1a 0x59615581950502 0x50c00580551ab9)) (q (w 0x11142b1850d03ba 0x12941b5835d02ca 0x5842d78053096a 0x3ec0ca81570b32) (w 0x14e2c080ad02ba 0x2b402986150411 0x1a74654405385aa 0x3ee60780ad8c8a))) (q (q (w 0x2f720a1c4fb1242 0x308c1c3836106ba 0x13ec00689b30286 0x1d9443e41438556) (w 0x9c3da87050be6 0x9e16c801d05fe 0x191c0b180e302b5 0xb4461183fb134a)) (q (w 0x2c15584fb05aa 0x4ec04c407180e2 0x81421981cf07fa 0xb5404a8c0f00aa) (w 0x2484322869d0016 0x6a4013814300e2 0x5740cb82ab09f6 0x2bd44428644804f)))) (q (q (q (w 0x9c28d819916ca 0x12d431f402789f6 0x16a42d680270566 0x14c27d8af71466) (w 0x87c11382230416 0xacc25a8bc0804f 0x3446580fa80e3 0x59c02888971366)) (q (w 0x94c2e7409582da 0x2bdc2d6809504c2 0x189c3dc40958416 0x1c7c5c340998eca) (w 0x163c2e883cf0132 0x4fa0a1c0e304a6 0x2efc06a85cb08e2 0x50c0b6816704c6))) (q (q (w 0xfc63c815a8287 0x59c5df84711aae 0x50c2e3826102da 0x3ea0a1c5af0a1a) (w 0xb4404a814311ee 0xb040cb820b05aa 0x89c111805302ba 0x9e0138071043e)) (q (w 0x303c1d38b7d070d 0x191434e87f100fe 0x2894070409595ee 0x12941b589a7184e) (w 0x2542d48547004e 0x82c16a82d10cd6 0x22c402982270446 0x2b204ac0710556)))))) (q (q (q (q (q (w 0x14c113820b18fa 0x14c27b85ad0a1a 0x38c21e8b86815b 0x574013836d02da) (w 0xd8c4ca40e18556 0x5b4071809881f7 0x2ccc1b683cf07e2 0xb0407d802701c2)) (q (w 0xaac0ae84f7015a 0x254458807100a6 0x5a402e81e0804f 0x2c0734095855e) (w 0x7f404a817d03c2 0x1ae415780770b1a 0x1c46108bfd032e 0x3452038c4f705aa))) (q (q (w 0x4b43d88653053a 0x67c50f8235025e 0x3bc63440998336 0x147428c87ba815b) (w 0x20ac0cc82d90a02 0x1e5413e80ad15c2 0x1b1437b86450d5e 0x1ee4619891281c3)) (q (w 0x1ed43b2887a81cf 0x11ec4e740fb8f2a 0x3820abc7c30287 0x38630387b517e2) (w 0x36662d80d917f9 0x6650c8019161d 0x56e579813902cd 0x1b320aeca631ae9)))) (q (q (q (w 0x1d4c48f4161904e 0x13820b2c3f1067e 0x24408416b895a 0x169c3a4417b89ea) (w 0xb4c37287dd0b92 0x1b520d4c6bb09ea 0x1d241db84e505ee 0x6405389bb05ae)) (q (w 0x1aec0bd81a907f2 0x285a004c0070012 0x1b4429a83750bd6 0x1aec0e084f50012) (w 0x2042004c74d184a 0xbcc1a3800b07f2 0x302442682d705de 0x256a0bdc00909ea))) (q (q (w 0x13d40bd86e50b92 0x341a187f48353 0x64464285490052 0xc02014c4f50b2a) (w 0xa44a28347000e 0x213432683ef07ce 0x1b8c16980091812 0xa60d484f502f6)) (q (w 0xa601484f51021 0x2c1a3837d0fb9 0x24604884d0052 0x27c2014c4f502f6) (w 0x5ec37180290bde 0xc44501402989ea 0x1ce20bdc4e109ca 0x5ec3718633014e))))) (q (q (q (q (w 0x21d42f7871682f7 0x5ec177887105ae 0x242c2857f09ea 0x6a60a089ac82f7) (w 0x18fa0d5c2ef1691 0x6a40d58591143a 0x13d40bd869b0e2a 0x1644270417b8012)) (q (w 0x2427a81a90356 0xdf427041a98e2a 0x6a416a86e3140e 0x6a600484f50e2a) (w 0x18da0d5c4f50fb9 0x1f1c4a281ab0ffa 0x13d416982d50dc6 0xa40d4855b02f6))) (q (q (w 0x6ac4f381a88357 0x1f1c5808c2c8373 0x13d41688ad30626 0x6a42ad817b0012) (w 0x260dc81ab0052 0x24ec34685d715f5 0x5ee63685b28053 0x1cf20d4c49d09c5)) (q (w 0x4f20d5c57b19d2 0x19220dcc47717ae 0x24c43ca41bb867e 0x22c04486528383) (w 0x90c1258402838f 0x76e1f289de839b 0x173a0efca5914e1 0x58428341e18bae)))) (q (q (q (w 0x7b6220864e82c3 0x136a0f9c9f50f85 0xc242be41fb8886 0x2dd2104c4cd0642) (w 0x20d45bb41df83be 0x88e14d8292843f 0x2a2a032c02b00c9 0x92e4908229879e)) (q (w 0x10ca056c1a10159 0x2c02a425381ee 0x32e15680ca80ab 0x2d1a12bc42d184d) (w 0x23c3c6425985de 0xd04487426380fe 0x185c22087c284db 0x1ed416c8bfb084a))) (q (q (w 0x1eec48687c28533 0x253a168c7bf0f0a 0x1efc3de8ca7104a 0x1fbc43087a685ab) (w 0x13dc3f941f183e2 0x110451f842485cb 0x49c14587c30f72 0x4043da816f0b1e)) (q (w 0x2c1e7831505b2 0x9b40478007060a 0x5bc0748d8285ef 0x6a417b847881d3) (w 0xc14169831501d2 0x5bc047834106fe 0x9b4003800b0202 0x1fac40383fe81d3))))))) (q (q (q (q (q (q (w 0xefc48b869d0e82 0xb942b185690c8a 0xc741c6895d095e 0x150c0b4847b15e6) (w 0x218c14387c3055e 0x1fc38281270516 0x1c4c3da810100b2 0x35646e0800b000e)) (q (w 0x13c047858f1866 0x3a41a0816f04da 0xb4e18c8b468353 0x23c6198bb10352) (w 0x341c074c0e904da 0x215443789c48353 0x3a40d482e59b06 0x962074c26d011e))) (q (q (w 0x11dc0d4c95310de 0x2d9419342598682 0xe0c1698127050e 0x163c6198bb105de) (w 0x1c08080e904b2 0x9b404783410016 0xb545b340e982de 0x11dc579895504c6)) (q (w 0x19141df869d0e82 0x356400c84f918b2 0x23c2c78c330e26 0x19240b7826d009e) (w 0x360a027c34101d2 0x40624e886f138a 0x404239878309cd 0xd040b780e9009e)))) (q (q (q (w 0x1eea027c26d011e 0xd04005896d066e 0x3a613686650352 0x1fc0d4808f022d) (w 0xc4c127866504da 0x21bc4a984e901d2 0xe3403e40e98cca 0xf940478dc10706)) (q (w 0x11ec00c84f914fe 0x3a41a0864908ee 0x1e1208bc26d009e 0x1f413181f1012e) (w 0x3a4027826d011e 0xefc3b686450d3a 0xd0432484f914fe 0x1fc410586b880fb))) (q (q (w 0xb5c03e86450d3a 0x45c6d982ed1762 0x11ec00c84f914fe 0x1924136807f08ee) (w 0x329a03ec3e50682 0x1f423c4097811e 0x39c3e1407d8682 0x39e3da86c510be)) (q (w 0x39c50d846b00b5 0xbbc5d882d706d2 0x23c03f802106fe 0x2c4ae80e904da) (w 0x11dc205847b00fa 0x16d2010c34108f2 0x25c47b8dc117f6 0x191434e87f10416))))) (q (q (q (q (w 0x1f4136807f000e 0xd0423c84770816 0x68444740218042 0x16e3df87850f76) (w 0x142c39286f70531 0x16c0d08dc105b2 0x13ac2e387b90f76 0x102c0108a7f109a)) (q (w 0x11dc4ae83cf08f6 0x13c074807d08f2 0x9b403f808f00b2 0x861a0800b000e) (w 0x30cc3e187ab0f71 0x6544628cf7138e 0x127c1eb847b0472 0x1cbc1f88b551416))) (q (q (w 0x324c27c8b6d071a 0x2c53f8563005e 0x15c09d805d0682 0x22243e2404f8042) (w 0x247c02cc7b90f42 0x19541c688f707ca 0x107c619880b070e 0x4ec1a0800719ee)) (q (w 0xf8a02dc02100ae 0x25bc37682e7001e 0x1bdc10987b50cb2 0x344121823303ca) (w 0x203c36286990ffe 0x75c0d08a1f0d9e 0x11643de87bb0f7e 0x10c027805b09ee)))) (q (q (q (w 0x30ca027c0210256 0x4ec1a08cf7083e 0x174202dc02100ae 0x22ac2088a4b109e) (w 0x30cc259800307d6 0x2544440813b0016 0x21340b7800700ae 0x13c010805d0682)) (q (w 0x1c1d982e4800f 0x8402b83870276 0x248c48f40078682 0x233c53f87c509d6) (w 0x8d435e87bd151a 0x1efc00387a1143e 0x202c09d812b00b6 0x1e01080570682))) (q (q (w 0x282c3e2870d0f71 0xf0c2e283cf123e 0x158c275856916da 0x287c11a87bd14fe) (w 0xe34405805d0256 0x15c1a08007070e 0x1e010813b0f42 0x24fc4438b6d0c7d)) (q (w 0xa6c152822b0f8a 0x1c657880f1256 0x202c09d812b0f42 0xd040108057009e) (w 0x1c677800c800f 0x861f884748017 0x22b2027cac51159 0x207416c80eb12c2)))))) (q (q (q (q (q (w 0x310437d40578e3e 0x175202dc3a70b02 0x1d2c30e405d837a 0x1f607884210e4e) (w 0x762047c8c913c5 0x16dc31840978652 0x33d400540e7871a 0xb8460886c48017)) (q (w 0x11ec31f8acc81d3 0x168c42e8938822f 0x11ec24187410f42 0x1efc2e18667077e) (w 0x13743ca41a98c42 0x76627f85c0837b 0xb8c0f8c92512ed 0x5cc30187c510ba))) (q (q (w 0x20c0f8424384fa 0x132c3e185f702e6 0xfc417485d083e3 0xe3455485c2849f) (w 0x14741278acd0f4a 0x25dc415870b0bae 0x132c2c781f1077e 0x1f0c2fb824304fa)) (q (w 0x175c1278c7683e3 0x17dc3d98977103e 0x1e9212cc7bf0f86 0x14741278acd01ce) (w 0x964385876d0bae 0x8841df89771056 0xa6c159885d1052 0x17dc13e824303e2)))) (q (q (q (w 0x132c2c781730f86 0xfcc09c894681cf 0x14745bf87be83e3 0x1ffa121c82b02e2) (w 0x32bc0eb85510b36 0x1efc27581991616 0x1eec5bf8b431652 0x90c35789290a3a)) (q (w 0x163c32286cd1056 0x39c3e185f704fa 0x1d3c1e540e78996 0x20d2127c0b5133e) (w 0x1eea127c24f1092 0x2c2a12cc1a10032 0x87412782590162 0x9cc1448c3700e6))) (q (q (w 0x9c2058c16f0b1e 0x41611a8b0b020a 0x93e12c86450d5e 0xa6c42e8acd1401) (w 0x7c419a8cfb0ac6 0x108c10587bd0592 0x1fc1e581dd1006 0x363c1d4846300c2)) (q (w 0x1a741df876d0f76 0x150416b40618c8a 0x186c30f81970bd6 0x17b42e841f19162) (w 0x6840304237846e 0x2f7c0df8b290f76 0x8dc0cb82210172 0x1d423183cb07ea))))) (q (q (q (q (w 0x363c12781f10752 0x5bc2c781730162 0x16f2030c0e70996 0x1b142fc86e90a3a) (w 0x65c1c288e28163 0x2c20dfc7bf0416 0x1eec058c2070332 0x6d432288030d3a)) (q (w 0x82c3df85c3037e 0x20a40cb82c9087a 0x132c0b980610f66 0x6d60738c3702de) (w 0x1eec35781a10209 0x18b20dfccb10c8a 0x2bfc2eb87bf0b36 0x13ac283851d0c32))) (q (q (w 0x108c0e787bd1812 0xefc3b688030d32 0x1af43b186450d3a 0x175c25f42378342) (w 0x72c39786190f6e 0x2d4057836306b6 0x18642eb89be816b 0xd9429b8caf0f7e)) (q (w 0x2d403f82370f76 0x132c2c7807502de 0x21740df81f102e6 0x6d411082c90536) (w 0x132c2c78173186e 0x367a05ac16f01ce 0x13dc40c86bf0fee 0x29c068879715e6)))) (q (q (q (w 0x2ed20dac84914ea 0x5b453a8041081e 0xe3426a847b02d2 0x6843dd8af9133e) (w 0x3ac08386af020a 0xefc2f886450e16 0x8746c78273036a 0x6540c882af00e6)) (q (w 0x1842c78173016a 0x106265816f01ce 0x18611082890591 0x23b2020c0410f29) (w 0x12da05ac1d103aa 0x1e82073c7330fa6 0x297c2d141078972 0x21402087b882e7))) (q (q (w 0x139428181a48083 0x104259816f0323 0x127439b84e88083 0x29440b78a57179e) (w 0x1394020858f1b06 0x1060b780410b1e 0x29445e7873714ad 0x6d6272849d09d2)) (q (w 0x13941dc8c3f0349 0x1f120dfc16f036a 0x39c3d087c30462 0x11ec27481bf0202) (w 0x5bc0da84e50772 0x8e40c987d681cf 0x3e420983d7109e 0x27ec449814101ee)))))))) (q (q (q (q (q (q (q (w 0x39c080c4e909ca 0x5bc0c8816f0082 0x50602a800c81cf 0xa1c5cd805f024d) (w 0x6fe0b78041006e 0x2dc03a884b05ad 0x39408d8115015e 0x3208ac2c9027e)) (q (w 0x6fc41440238046 0xa040df81968397 0x1040b781cb0592 0xc40118b3a83e3) (w 0x212c05c4023801a 0x5a40b18af30236 0x1cc01180550276 0x72c164804103e2))) (q (q (w 0x313c0ad402382de 0x72c01180f701ba 0x10ca011c16f0082 0x65c0398dbb01ae) (w 0x2ca039c0f701ba 0x20d403a8cd91726 0x102c12b82d7150e 0x4fc2198437151e)) (q (w 0x95c41a80b880eb 0x354c0cb40b382be 0x10cc05981151726 0x1cc03a80e50236) (w 0x1cc02f82c90502 0x10407382c90502 0x20a401181bf02de 0x3e44de4023837e)))) (q (q (q (w 0x38c07b812280e7 0x3402a812280eb 0xa04071807300ea 0x8c0b780411b12) (w 0x15a446989108047 0x133c3ed811919ae 0x184430789eb09a6 0x5bc2e885d7108a)) (q (w 0x1d74385862104e6 0x15642783bf0eda 0x1eda03ac4cf0c21 0x1dea02bc5d300ae) (w 0x2ce247864b054e 0x32bc3dd81a100ad 0x123c05982a50a2e 0x13c075826e80af))) (q (q (w 0x221c520404f8342 0x1c7c40e82f301ee 0x27a43db40b387e2 0x643d980b30956) (w 0x1d8c02787bb15a2 0x191435e87030d5e 0x1802059c7a10d8a 0x314346863d01d6)) (q (w 0x15c3e280b3046a 0xa2c3e187a104e6 0x65c0b7821d0592 0x1ee401180411696) (w 0x10e42d840b381ce 0x15a42eb811300aa 0x218431780d107e2 0xefc2e9876d0f6e))))) (q (q (q (q (w 0x1f1424782a5147a 0x1f0c05987bf14c6 0xb2414587b90f42 0x5bc5a58197043a) (w 0x15601180e70082 0x216c2e040b38576 0x2e63e1866116d2 0x186c28688b7085d)) (q (w 0x13ac27c80b91632 0x8d43d887bd0abe 0x288407b881c8173 0x18bc1f885d70ba2) (w 0xefc2e9876d0f6e 0x123c05c81158536 0xac40f781f90f8a 0x1ee402a829b0082))) (q (q (w 0x2cc01187a101ce 0x21fc06f8a208173 0xae401b80c70252 0x154011816f032e) (w 0x37e02080b30172 0x4ac6d48b2b018d 0xae401b829b1026 0x154011816f032e)) (q (w 0x37c02080b30172 0x35d46c384f8806f 0x15a4282863080ab 0xf9c4608c6d0b66) (w 0x1dfa059c5d107e2 0x1ee43d087c3091e 0x2cc63685b30ad2 0x97c12887c50c36)))) (q (q (q (w 0xab407380230536 0x10414082270592 0x105a05cc03702de 0x31e23d88c107ca) (w 0x2e4063877b0f85 0x9443e2861b0166 0xa6c156825f04ba 0x8c0b782270592)) (q (w 0x10401b828101ce 0x123c51e81148167 0x1043dc87a10f86 0x97c30d80e70f8a) (w 0x8c0b782c9055a 0x2e602080370502 0x1e413d839f14bd 0x18bc3dd85df00ae))) (q (q (w 0x28f43b68caf0c62 0xa943e183bf0a2e 0xefc2624057891e 0x123c02b861b0bae) (w 0x104140823f054a 0x1eea02bc0e70f72 0x170462584eb190a 0x18f431f85d70ad2)) (q (w 0x1e63e18235018a 0x15a45688c4b0f75 0x31e15688530832 0x18f40d3826100e5) (w 0x233c06380c500f2 0x1f0c1df86bd0e82 0x15c3e282ad1a92 0x5bc05c820b0f42)))))) (q (q (q (q (q (w 0x10401b82810326 0x8e01180b30f7e 0xde68d8d250b81 0x2ec2e0823d18f5) (w 0x196438d865309de 0x66c0cf8d1f0cbe 0x81c0ea81d1195e 0x1a7446782051086)) (q (w 0x200c3dd86450d7a 0x3dc0a04057847e 0x18d4091883100e7 0x15c60780e30502) (w 0xaac164820b01c6 0xa0407380231866 0x65a02bc16f0082 0xce07c88630066))) (q (q (w 0x8c61980730081 0x714164407381ce 0x10c203cc287023e 0x35c03c851116e6) (w 0x1446ab8073001a 0x1040b7816702da 0x14607380231866 0x20a403cc2870245)) (q (w 0x2ce157803300e6 0x39c0118c3300a2 0x1460b7804100ae 0x2ca05ccd5b1865) (w 0x8c619804102de 0xb5a059c05701ce 0x48401a801d11aa 0x2e407c803300ee)))) (q (q (q (w 0x144059816702da 0x8c619804102de 0x30a201ac05701ce 0xc5421b405181f2) (w 0x144039812100ef 0x30cc020816f15e6 0x2ce01a80e70046 0x5bc03b8079007d)) (q (w 0x48403980230082 0xfe020807302de 0x2cc0fa8d5702c5 0x5bc02b8033055e) (w 0xfc07380231866 0x3e45e640778082 0x1d7456b880080f3 0x176413987bf077e))) (q (q (w 0x1f140598079014e 0x3e401a8051150e 0x1dc164828b0f86 0x15c01f8033055e) (w 0x8c020816f1866 0x353c47340b981ce 0x1e405385d90172 0xb24139828b0f86)) (q (w 0xabc54387c500ee 0x2cc01f803300a2 0x1040b7803508f6 0x15c07380231866) (w 0xbd401282d68067 0x3e4164828715ae 0xaec4508196804b 0x15c0b78025055e))))) (q (q (q (q (w 0x30cc020803301ca 0x188430380e70046 0xec2548772804b 0xd614d88290c5e) (w 0x14c2c6809503f9 0x1bc42582d71a9e 0x3401a82c910c6 0x239c47b802500e6)) (q (w 0x3740b7823901ca 0x8c61980410066 0x1ee2012c05701ce 0x15c4f7802500ea) (w 0xfc4566402581ce 0xcc06e82390ba2 0x39c0118c330082 0x1c201ac62100ae))) (q (q (w 0xee55182d700a6 0x44c21b858d1229 0xb24143801f032e 0xec2b486310536) (w 0x3941df876d0fe6 0x3740b789ef0472 0x8c61980410066 0x1884303805701ce)) (q (w 0x9400fc5d9006a 0xcc07286210c0a 0x39c0118c330082 0x7a012c0570c0e) (w 0x10401980e50c0a 0x30cc02b86210c0e 0x183200fc0e70046 0x18b42678569141a)))) (q (q (q (w 0x1d743b6801f0c5e 0x9cc164829b077e 0x5bc02b89ef004a 0xb2200fc0e70f72) (w 0x5bc1598a630b7e 0xb22012c9ef1866 0x1f0c1458c6516de 0x27bc01287c5003e)) (q (w 0x30cc020805702de 0x305200fc0e70046 0x17c0938437003a 0x3740b7828b1632) (w 0x8c61980410066 0x3e4039402581ce 0xcec5ac40338082 0x1e1c6078434806b))) (q (q (w 0xec00c82d08077 0xefc36287410dd2 0xcc012843705b2 0x1ee40738023003e) (w 0xcb43df401f81ce 0x9640787bc8047 0x252a019cda91025 0x71c32c403b8312)) (q (w 0x10650f87bc807f 0x63c26881e50c61 0x2ef4363859f0b42 0x167a028c5df0ae6) (w 0x1441cf89170c46 0x1d7413d82770c1a 0xefc415888b0e82 0xb3a028c4410d82))))))) (q (q (q (q (q (q (w 0x1ac435982a30aee 0x924317405784fe 0x187202bc057048e 0x2e54415405f8cba) (w 0x27a2037c27d0ece 0x24ba038c7ed06e6 0x21a4087814b02a6 0x32cc35686a70cf2)) (q (w 0x44009844c80e7 0x124025803c8023 0x6c40d782028027 0x227c29a88868093) (w 0x8ac12d4075939e 0x6846a0827100ef 0xe4c4a1873080f3 0x1bd4373874b090e))) (q (q (w 0x1af436685750ece 0x2ce2f48b52812b 0x1c643638d69069d 0x1b044798d6309de) (w 0x2ee1428d5c8173 0x102206bc39f0ecd 0x17bc47b40df8882 0x14628f805081cf)) (q (w 0x2ba207bc8250ccd 0x2bcc26c80f9871a 0x28ac279410f88f6 0x45600c87b48227) (w 0x46615b82b5032d 0x136208dc4410229 0x2a08fc38f0916 0x372a090ca73110e)))) (q (q (q (w 0x342423b81b916aa 0x1c19f849b10e2 0x254c4378b628253 0xbbc1d78382827f) (w 0x245c3b6873a8283 0xb3424585d9077e 0xd446d414b8596 0xd2201ac13b08ea)) (q (w 0x13ec54b889111b6 0x1b4c224897e8277 0x320a9c11f0dde 0xfc425387911156) (w 0x154427585ce82b7 0x74c41e85710bae 0xbbc1d6801a82bf 0x11242278ac28037))) (q (q (w 0x112456141638e82 0xe5440d875b0dde 0x1124227873a82d3 0x1db42408a5d0d96) (w 0x79c2a8416d877e 0x11f4348418983a6 0xa3428984748327 0x17643bf862d08f6)) (q (w 0xc3439d41a78256 0xb5a0d8c4d909ae 0x2d7a0dfc835113a 0x1aa447b8c2f05da) (w 0x27ac16b41c589ee 0x72e24d8972838f 0x74e3ad847b12e5 0x7b423d838d0015))))) (q (q (q (q (w 0x11ec31741ef9226 0x174427b85d712e6 0x222c14a822b1082 0x23a0f8c3f110d2) (w 0x15fc0908a731542 0x7c2047c33f02ca 0x1eaa090c1bb0256 0x58e1df881b02c6)) (q (w 0x15fc42886eb18d9 0x1d140988be08377 0x7da098c4410e82 0x1b7439041c38386) (w 0x1a3c3438309061e 0x7d63cd861683e3 0x7de30f89050f35 0x17142eb83cf1395))) (q (q (w 0x18e20fcc4eb0b82 0x175c1e78a231666 0x1b20fec5c10b8a 0x29bc478406d831a) (w 0x10dc1f28914843b 0x17ac30d42378866 0x8fe1998a22847b 0x93e0eb8a2d0079)) (q (w 0x552128c3b119c1 0x96630a825789f6 0x812062c4a70189 0x2d6322869d016a) (w 0x82c0ff82230591 0x8162eb893a83ff 0x2bc59d81590781 0xc7c12740318062)))) (q (q (q (w 0x5662788188815f 0xed44db8b9f13b5 0x29ec66584768313 0x83c4b74223894e) (w 0x334c137425b8426 0x97660381a10416 0x35a102c3cf0409 0xe0434c40d7889e)) (q (w 0x1443da425f8342 0x27641824051803e 0x986548890305ae 0x8be117829f0f61) (w 0x2932131c65d05b9 0xcfc2ae812913ca 0x254c281809284db 0x1c4ee802f0016))) (q (q (w 0xec0e3402f8762 0x19ca0e3c0eb0eca 0x28d452b8303146e 0x72e4b986b70396) (w 0x237a0dac1b50f69 0x32041e583f709f2 0xa16003833f128e 0x2b344c3859d0c61)) (q (w 0x9cc16482b310ba 0x82c148828f04d6 0x191435788030d32 0x6846d483bf0eda) (w 0x195c33642878f76 0x3e0078289811a 0x15a43e28acd0c61 0x1efc1da89b7150a)))))) (q (q (q (q (q (w 0x1a64143820b051e 0x1edc09a800f1006 0x1db41b880bd0f76 0x348a143c09b077e) (w 0x124107825b0cbe 0x90411a82911076 0x97c0d0826f04e2 0x1eec3db87bf026a)) (q (w 0x1d8c32286af0d3a 0xa3413840498d7a 0x1f1456681a10c62 0xed44db8a850ad2) (w 0x1abc02487bb044e 0x152c1df876d0c8a 0x1260958285050e 0xf3c2e284eb18b1))) (q (q (w 0x296c6b14241928e 0x2f34125425f81e6 0x3ac12f87b51342 0x2d2125c23509fa) (w 0x13bc04685c10492 0x1974002871b0cde 0x9cc0d7819f03fe 0x4d41258cb304e2)) (q (w 0x8d412087b70266 0x152c02484fd195e 0x233c32286690d5e 0x4ac1b8809b0d7a) (w 0x11405e800e8093 0xb5c01c8794816b 0xf3c19989ab016e 0x175448787b5106a)))) (q (q (q (w 0x8ac11a88410dca 0x82c03f80b504e2 0x75c0d08c070d32 0x1eec3de83710136) (w 0x12fa01cc4f70256 0xa3411a885d03c2 0x2d4138825d0456 0x36a40eb81a10d32)) (q (w 0x1eec27b80390f6e 0x1abc34e86c50dee 0x1ee41b8809b0c8a 0x4420f0c0490f7a) (w 0x1a7c32d821b0096 0x4465f48675031e 0x5040978099015d 0x88c52382d70f42))) (q (q (w 0x79408887c510ee 0x67c1348d330536 0x2d44218423035a 0x19a434e8371017a) (w 0x26c36089330c8a 0x2be0eb84fd0256 0x19a4346827303fd 0x57c08840bd8c8a)) (q (w 0x2f411580c1046a 0x210c21181ad033e 0x1db432286690d3a 0x75c3608933077e) (w 0x19d4336808c8183 0x9c4151819b033e 0x75c5f486af1a66 0xfac23a408d8cd2))))) (q (q (q (q (w 0xc250808d046a 0x1f14060807f008a 0x1b0449986450446 0xdc404d812b03ae) (w 0x25bc38d81588183 0x67c05e80990cba 0x1a744218423035a 0x44636089330c8a)) (q (w 0x23414d8a470f89 0x1742046c6691a66 0x8d41f584750822 0x1fc001808d0456) (w 0x1e84097812d0222 0x26c32280af0182 0x13f409587bd06e2 0x73447f87b4811b))) (q (q (w 0x167433340af89f6 0x93c278845f18ea 0x79410d818f015e 0x35a469987190d42) (w 0x6b40cc819f04d2 0xdc405a88430846 0x24cc32286690d3a 0x4cc27e87bd0d82)) (q (w 0x1c640ac40af826a 0x2f46b4896f046a 0x210c21181ad033e 0x1b0449986450d3a) (w 0xc342f140b5826a 0x18c4305840706ae 0x2b344dc8a5d097e 0x9cc16482b310ba)))) (q (q (q (w 0x82c1468235045a 0x67c101827104de 0x75c05780b50512 0x1edc6d48133026a) (w 0x1ef40f084fd011a 0x1a74362885f0092 0xefc3b686450d5e 0x1263dc83710136)) (q (w 0x1e843c880910019 0x27d441c847b071a 0x199a048c0071226 0xf2c1c68cef08f6) (w 0x1e52057c903130a 0x7bc57587c31632 0x1eec17c850d0f6a 0x1bdc62c84eb11f6))) (q (q (w 0x1af43b186c510be 0x2be05780b585b2 0x3f40c940c18f72 0xc7c2b486c308ca) (w 0x1efc2b3855f0552 0x5740e781d1048e 0x13e440980a91616 0x44631087bb0342)) (q (w 0xbc462780dd0019 0x6fc1c482d70eca 0x87c41a80eb102a 0x96c07987b482b3) (w 0xb24139826b0a12 0x200c34c820b03aa 0x1efc0ac807f0796 0x4444d48835150a))))))))) (q (q (q (q (q (q (q (q (w 0x1b1438181450566 0xefc3a086450d5e 0x44607587bb0342 0x15d420e84330f69) (w 0x1e846858483079e 0xd3c36287030222 0x754054411181d6 0x100405f86d907c2)) (q (w 0x26e424c830d083a 0x1f1456689871346 0x217c38183710222 0x1ee41a7854b0d8a) (w 0x44602480c10f6e 0x1f0c3df80c7032d 0x28e410582270442 0x31e1598d8f0592))) (q (q (w 0xb643e188ad0f7d 0xe341c1823b150a 0x342c3f6831f079e 0x1c0c06387a113d2) (w 0x1d8c1df87410d8a 0x75434c41598d7a 0x10041c386d900fe 0x12641c6830d063e)) (q (w 0x2b344c389a31372 0x8d413981590f8a 0x444138826f0456 0x1c0c1b887bb0342) (w 0x191435786c510be 0x1edc3dc834f0a96 0x452088c0490182 0xaa20acc24b01e2)))) (q (q (q (w 0x1d6401b860b0986 0x91c34286c3046a 0x196c19783df1322 0x6bc123818f0d46) (w 0x5641388cb3033e 0x8d405481d103aa 0x44427e8caf1026 0x233c32286af06e2)) (q (w 0x1ee41a7854b0d7a 0x30602480c10f6e 0xa2c3e184410485 0x99c3da87650592) (w 0x301c12e80d10416 0x1abc34e87bb09ee 0x35ac30741118c8a 0x175c3e1869f18ea))) (q (q (w 0x174411d867509d6 0x7940d682650baa 0xf2c421842307ee 0x1a7449f800300fe) (w 0x24cc1df875d0c8a 0x8b4115809b0d82 0x1efc1da8a2682b3 0x217c04887f90f6a)) (q (w 0xefc3b687410d8a 0x24627e86c11266 0x1f142b480d908a9 0xfdc1e5800281b3) (w 0x31d427585d50dca 0xa8c04887c301b2 0xa6c08881590f8a 0x287c495880f0456))))) (q (q (q (q (w 0x12436089330f72 0x172001c0c10f7a 0x97434c800f0656 0x75c50f87bb09ee) (w 0x17649582330456 0x154c048c569022d 0x3c19584650327 0x75c3db82690846)) (q (w 0x116c0c941998466 0x1ee43da86271226 0x1ef400c87c30f6e 0xf3c23d84988327) (w 0x217c0c9823b1066 0x1edc36089330d8a 0x197c0cd84228327 0x10041c386d300fe))) (q (q (w 0x126418f838d061a 0x268c4dc8a5d0546 0x6640c987c5159a 0x8ac116829b00ba) (w 0x287c0eb892b101e 0xdc43dc87b7069e 0x1a74362885f0e06 0x1b0449986450d5e)) (q (w 0x12400187bd0136 0x33d404940038182 0x11ec333838d0093 0xcfc0038c8108ee) (w 0x15fc38087c280bb 0x199c3da882503de 0xf3c416847b0032 0x158c27584f90b8a)))) (q (q (q (w 0x8d405481cf0ace 0x1af446786c510be 0x25a43e140c1867e 0x1ed423d81ef1186) (w 0x217c047816501ee 0x23e568833f0d8a 0x8444c087290a59 0x199c3b38ce30b2e)) (q (w 0xe341858d7d1006 0x141c47d807f0126 0x6842758903130a 0x23c3e28c59016a) (w 0x4ac0608ad10f76 0x1af43b1864500ba 0x199a02ec785000e 0x53421182030142))) (q (q (w 0x34cc11187a10132 0x1914334869d03ae 0x4ac3c286c11266 0x13b46384093846a) (w 0x205ac7bb1426 0x154c05e86291226 0x20402588430846 0x30c33b867d026e)) (q (w 0x346c47888ef031e 0x1b1442f87c30cc2 0xefc3ae86af0d3a 0x1b0449986bd119e) (w 0xa8c152822f03ae 0x191433482351a66 0x36415e40018f8a 0x34cc05a800104b2)))))) (q (q (q (q (q (w 0x19a411a80930f8a 0x233c1df87410c8a 0x116436089330d7a 0x63de87850f72) (w 0x1ed453189f512c5 0x1a640688ca70142 0x1e143dd84f7180e 0x6c07b404b83ae)) (q (w 0x189c4af83ec8037 0xfdc3da823901e6 0x843c9865d079e 0x6c23d848908ea) (w 0x1e84097812d0096 0x1f4418381d70446 0x24cc322869d10ee 0x6e095805d0d82))) (q (q (w 0x199c3b3843f19c9 0x84405087b50cbe 0x301c34c80d1041a 0x2fa434e87bb09ee) (w 0x206322866903ae 0x1b1442f89130229 0xe3457488248127 0x1ed419989f505ae)) (q (w 0x11d4010847707d6 0x243a061c09308f6 0x154c275831f1366 0x30c3e180d918ea) (w 0x6c3e281d70102 0x1b04499812b0002 0x1743de8785000e 0x2db2000c0030f72)))) (q (q (q (w 0x154c275831f1366 0x6e0eb856918ea 0x18fc3e1847b0125 0xa6c49f801b0ff6) (w 0x24ac407804b0456 0x1b0449986450d3a 0x1b946e0401b800e 0x34275831f05fa)) (q (w 0x4e43df8c750aa6 0x24c06187f90c52 0x24cc1df876d0e82 0xa8c0eb80070d82) (w 0xaf2061c4fd0f8a 0x36463a84eb02aa 0x8ac3d080c30f86 0x24ac40788cd0102))) (q (q (w 0x450f801b0f8a 0x1ee43c2805d0f7a 0xefc3a086450cd2 0x600186c11266) (w 0x168c3d0847b1501 0x1efc65387ed0cce 0x6e1df8741104a 0x1f0c65d81170125)) (q (w 0x18543ab805509f2 0x1ee400d857f02ba 0xc6c2da405d8f6e 0x39407182d713de) (w 0x42c3ca81270246 0x6840758b0b04e6 0x2e2061c7bb0756 0xf64014843b01e6))))) (q (q (q (q (w 0x24c00c87c30f6a 0x1e8402980c309fa 0x16ec3df838d0742 0x2b3467689b914ba) (w 0x1c0c11a805d0f8a 0x19a435786c510be 0x1ee41df876d0c8a 0xc3c280010f6e)) (q (w 0x39c53540538a96 0x13ac283851d0b5e 0x1d8c00d857f02ba 0x2b443dd81a10d7a) (w 0x182468e8a3a8173 0x1af43b1816d0892 0x1b1442f89b919da 0x6dc4f786aa81cb))) (q (q (w 0x16c07287c301cf 0x2b344c380f7071a 0x1eec0d080b90f8a 0x1ee42a5805315a2) (w 0xc3c280010f6e 0x2e62b4864080a7 0x684072c1b311f5 0x1d8c3dd8a1309da)) (q (w 0x75c36089330d7a 0x154c2eb80b8822f 0x11ec22e845f1276 0x1f0a05cc6c11266) (w 0x199c04988250c2a 0x75c31081170172 0x19a411a8d330536 0x5543e141238c8a)))) (q (q (q (w 0x33b405a80930f7e 0x34cc09187c5159a 0x217c27d8235143e 0x233c32286690d8a) (w 0x1ee436089330d7a 0x48e3de87850f6e 0x1a643da80a113e9 0x75c3dd81c5180e)) (q (w 0x26a447b412f8f86 0x1e840cb82b314ee 0x24c23d84830f26 0x185453187c3025e) (w 0x1edc322869d0036 0x28434c412f8f0a 0x1f0a050c1d7180e 0x2843dd80930386))) (q (q (w 0x2b3452e80f7071a 0x1ef4091812f0f8a 0x1ee43db878500a6 0x400186450d3a) (w 0xe2ec816c8003 0x1e7c2cf84eb11f1 0x643dd851f002a 0x35c224848b0f6a)) (q (w 0x1f143d4866713ea 0xdc43e188250f7e 0x1af43b183bf0e82 0x1efc67687c480a7) (w 0x220a091c7b70f0a 0xe340fd41658c2a 0xb841a8416d8f6a 0x10fc21d83950eb6))))))) (q (q (q (q (q (q (w 0x10dc00e8dbe8327 0x64c3ca87b5024e 0x1eec3d9881b0216 0x3ac362885f0dd2) (w 0x7dc3e1412784e6 0x25fa0cfc273043a 0x3cc28e865d05f6 0x67c3da8bf5112a)) (q (w 0x1efc38381650f8a 0x13e42a58459024e 0x1b1442f87b30de6 0x3ac35e88cf0ec6) (w 0x2c2c139823504e2 0x1eec0d086450d5e 0x11142b480fc824f 0x1f42c3816908ae))) (q (q (w 0x2974085847b08fa 0x170c40d875b130e 0x1ba43dd854b0f7e 0x1edc44d83bf0e82) (w 0x1ecc3dc86c510be 0x2ec6c7819681fb 0x1e843c28795164e 0x16ec1cb810b0f86)) (q (w 0x1f144c386cb0006 0x1edc07e859703be 0x2c2c0758273024e 0x1abc334876d04e2) (w 0x19141df82350e06 0x1ecc3dd81a10d8a 0x152c00084f90f72 0x2ee2e181f28007)))) (q (q (q (w 0x13bc38d8ce90e69 0x170415183cf0f6a 0x17644fe88f10806 0x1914357823509fa) (w 0x94a07ec6bd119e 0x2a2c480410b87e6 0xd142388477079e 0x6a2093c10b001a)) (q (w 0x1b1c6868c77041e 0x2a9c09387b71136 0x17dc06b8d1b0f6a 0x13f42a587c30176) (w 0x233c32286af046a 0x11ec40d84050d7a 0x1b1442f87bf0eb6 0x161c0cb41698f66))) (q (q (w 0xfa20cfcab903f2 0x2a2c28d41a987e6 0xbfc4e9846f079e 0x16455e81a9001a) (w 0x67e35e88cf033e 0x9c458c80bd0f31 0x1ba4221807d0f2a 0x1d0432286af0d8a)) (q (w 0x2c940cb407d877e 0x31dc3f68ab90f42 0x1f43da819f0f6e 0x1d6c23d81691962) (w 0xc3df85c31036 0x1b1442f82350f72 0x170203ec0010f66 0x5942758cbb0402))))) (q (q (q (q (w 0x10042ba41659b0e 0x13bc38c8ce30d8e 0x1bbc33088f10b82 0x47c35e88cf0f86) (w 0x5a6362885f0f8a 0x33e455f82c10b05 0x2e4427585c10bae 0x5940b48cb10a5e)) (q (w 0x8d435e88cf00fa 0xc27e87b90f66 0x197a001c0010a96 0x26bc36985db0ade) (w 0x6742a785c1080a 0x206c3ad851f01ae 0x1efc3e18235115e 0x1b1442f87b30f76))) (q (q (w 0x233c3b183bf0e82 0x1f636089330d7a 0x36b421f801111d5 0x175c1e781f50f6a) (w 0x25c2a785c10b8a 0x8d440d875b115e 0x1ba43d987bb0f7e 0x1af446786c510be)) (q (w 0x31d2008c6c11266 0x2d9c0eb8cdb01ca 0x1ef43f587e71166 0x1b0449986bd0ec6) (w 0x46008807c812f 0xc00087bd012e 0x824345872280fb 0x1b1437487b70956)))) (q (q (q (w 0x345698034812f 0x2a9c06e80970ada 0x2ec2fb80d70f6a 0x170c27e84fb0f86) (w 0x1efc3ad847b1036 0x363d986c510be 0x14743ba89390b3d 0x1e840b3800d15fa)) (q (w 0x4ac23d829b029a 0x287c11a875b0526 0x1ecc3df85c303ae 0x1b1442f84fb0f7a) (w 0xefc3a086450cd2 0x1ee403e80030002 0x1ec405a8116801b 0x24cc35e88cf046a))) (q (q (w 0xfc21140358d82 0x26414e82a1025a 0x1a7411a87b1143e 0xcc43c2403f8c8a) (w 0x34dc05c85930ad2 0x75c11187b70956 0xa6c36089330256 0x197c0a9407d8f62)) (q (w 0x1f43e2822f0546 0x287c68d803f0f42 0x1b1442f82350f62 0xfe01a86450d5e) (w 0xd401f8b1b0f85 0x13ec00687b90f66 0xe00080030f7a 0x12043da81d30f6d)))))) (q (q (q (q (q (w 0x199c0b189f510be 0x152c65787bb0d8a 0x74c0c987b4801b 0x1e603c87d8807f) (w 0x1bcc5fa811301e6 0x152c0d082e11a82 0x1af43b186450d5e 0x56c0858c5e80fb)) (q (w 0x11ec3da80210e5e 0x199c4fa85f71302 0x63a010c7c31036 0x18246718847107a) (w 0x1bbc3ad856b0a56 0x1f0c3e28a611036 0x1b1442f87b30f7e 0x2d61df876d0e82))) (q (q (w 0x1ecc00681570ccd 0xfa006c5c30f7e 0x206c52e86e910be 0x343e289870d8a) (w 0x1ecc3dc87bf0b86 0x3656887bb0a96 0xfc427589e111f5 0x1d8c03e87b501a2)) (q (w 0x2b443dd87b30d7a 0x29c4cb8118807f 0x1c43da851d0f42 0x13ac47d8d410a0e) (w 0x6843d9857f02ba 0x1c0c3db8ad10f76 0x1c635e87630d8a 0x18ac27984070d91)))) (q (q (q (w 0x16cc28e85690a0e 0xe5c3c282271552 0x31dc4dc838d061a 0x226c03887c5130e) (w 0x1af442f876d0ec6 0xfc3db86c5077e 0x2b443dd81a1001a 0xfe3d987b90a96)) (q (w 0x8601081430ccd 0x84c1078be912f5 0x19a42458405061e 0x206c33387750ed6) (w 0x1f143df81d70c8a 0x863df802100e3 0x1ee433380911215 0x2463d982b30f6e))) (q (q (w 0x1f1463b8b370499 0x843db89c90122 0x1ecc3dc87bf0b86 0x24f2010c7bd03ae) (w 0x15a418f891f1032 0x13ac27b8c75007a 0x24cc0eb80d107e2 0x2a240cb40918d82)) (q (w 0x1e4c11388a71552 0xe5c23d87850212 0x1ed44fa8913071a 0x185453187c30122) (w 0x246362885f0f66 0x1924087812b0c85 0x13dc01e831f0e5e 0x217c0eb80d109d6))))) (q (q (q (q (w 0x1f1432286690d8a 0x1c64278803c8173 0x254671837305c2 0x1bbc4fa84411226) (w 0x17a06ec6c510be 0x1a6404a8bf50116 0x1eec63581a10de6 0x217c08f86450d5e)) (q (w 0x346202fc7b30d8a 0x1f0c02f815501b2 0x1f1405c87b501ba 0x75c3d984590122) (w 0x14c202fc6c11266 0x246159885313de 0x164c1c68a830f09 0x2443e28c7714ba))) (q (q (w 0x242c4f485690f42 0x1c0c02f87b70956 0x1ef40eb80210d8a 0xc3dc87b3007e) (w 0x60406040018002 0x1c23b81b90256 0x2bc3c24003867e 0x217c001847b01ea)) (q (w 0x1efc3dc80010d8a 0x1341ea86d8812b 0x342c054834f073e 0x1e8466287ed13d2) (w 0x48a026c6c50e06 0x217c026818100ba 0x152c1b880010d8a 0x2543db87bf0f72)))) (q (q (q (w 0x22bc28f8014809b 0x12343da80190f76 0x3d42f081ed080a 0x5f43c288250f42) (w 0x1b1442f8371030e 0x1efc06b86bd0ec6 0x1ed42f287ba802b 0x17dc13e869702e2)) (q (w 0x13ec3e180150f2a 0x1eea00ac2350f7e 0x175c58485c1115e 0x6e41998a2314d2) (w 0x5f43c280f508f6 0x217c3df84fb030e 0x1c35e88cf0d8a 0x1ef400c811680bb))) (q (q (w 0x4ac02040958c42 0x1ed43b284431232 0x8d402e8795012a 0x402687b9002a) (w 0x6046d4804080bb 0x175c45785c08083 0x1df400c89670f76 0x5f407d86bd119e)) (q (w 0x10441287ed0f42 0x5411a805d0f6e 0x56000804d0f72 0xaf2020c48f10c1) (w 0x115402087a10302 0x1d043b680150f8a 0x13400087b9077e 0x1362b58040802b)))))))) (q (q (q (q (w 0x1ed43dd8aa7024d 0x1efc3e180bb02c6 0x11ec35e88cf0f66 0x18842a585c30cce) (w 0x186c1028a4080bb 0x13bc2e240958216 0x1b1c3af87190836 0x2543da8193087e)) (q (w 0x12343db805d0516 0x1ba40be87a10fda 0x1af446786c510be 0x170c333840508f6) (w 0x152c3d987bf1036 0x1254653835880bb 0x2563df81450302 0x24ec65982490bcd))) (q (q (w 0x10bc21b83cf01d6 0xb3c3af875505b2 0x8d404a87a1091a 0x1abc36286e9077e) (w 0x206c33384050c8a 0x326c00d40958f7e 0x114c3da80950fda 0x1743ca844308a2)) (q (w 0x206c11a85c30c42 0x6e2a587b30f7e 0x3034015880305d5 0x114436b875f194e) (w 0x1e540f887850886 0x1de452e848b0302 0x152c00d87c500b2 0x217c37486710002)))) (w 0x10141df87410d8a 0x1efc40d85c30cce 0x6e00a87b30f72 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033696288),(1,581898317464813771733250875424),(2,218254266155014),(3,14698537099),(4,1058472921126355058),(5,1058466873409667279),(6,8855495624452144513056),(7,2877795668186798088202),(8,594281949503860066417032044576),(9,58830448975883),(10,1080987069763706912),(11,1121523315909451977),(12,15503909071),(13,1080993118218510368),(15,1761313),(16,8855491120852517142560),(17,113648325319812956455591992),(18,15703965722),(19,72845344612100478764032114),(20,1121459534637187094),(22,46524764912514075155380629188968103953),(23,1085496717913841871),(24,435803256654214223140893081735),(25,119857237352508),(26,128658296430699),(27,61483082651646043738691925549800374316),(28,465557791658547609270476745569523311845403),(29,14430101705),(30,58830449360938),(31,1058469071559737376),(32,1711436585126076445),(36,71032472513126280408981642),(37,50183488869935757775244270320963297312),(38,14020088508102268952605),(39,108210298805175458980487224),(40,4612231016111619711009),(41,5111781310923520800075957163270176),(42,9335137998011389780083),(43,7707625170668625273859073011679256),(44,1135030261869314080),(45,132506923425997),(47,596757829176602456795464343584),(48,1121499672650973329),(49,1360219044566384784),(50,3033010250484760710086934307056586841747759118),(52,131957100494992),(53,990912322330320938),(54,15101288593),(55,72844274430684240669835289),(56,76171181554815510403211296),(57,284754319807822679501256728598),(58,1139547610426335346),(59,6644457523),(60,108210298300753606735347734),(61,1139543211910078497),(62,1058408591507775567),(64,4746653365865862977518673003282449),(65,9335061429120135864353),(66,15100780689),(70,70730683829619989119377435),(71,626468692350911007143108550688),(72,1139543212714860658),(73,8523328073703642333216),(75,318540519071353937437880835157081662808136),(76,63229099565085),(80,1360145918250852369),(82,114860719424487788259270685),(83,995415378846400626),(85,563012083009576977),(86,1396182411851259929),(88,91282422285617300163133454),(89,1139547610694393970),(90,623996742056138876508258967584),(94,720603431458627606),(97,6288143733751862776914285446455385),(98,1139532216457388065),(99,111230510285797484009758834),(101,139104932937909),(102,11142315350214140239889),(103,4464621029226963460152),(104,124259512541298),(108,1135044011000389741),(109,1878064819844915225),(111,307045703955184262902547406880),(112,14362542201),(115,1121528814138687692),(116,463918595677175822),(123,1080943081916432416),(124,9298244509318174548049),(126,8522958778535406026843),(127,12987070831177098764368),(128,8302003195060381941874),(130,1396179108953858073),(131,702630269467648091),(132,8634067138824910782578),(134,14020088512500382474269),(136,318542515185237485334461720363157955551283),(137,4206335084793312657414),(138,15503843414),(139,1053968764964331627),(141,1040445321497026649),(142,28723617905),(144,8458346706062525965648396431540284),(145,106394770366084283988975648),(146,132506252452040),(148,1139539913442287823),(151,5132029051556352944852138826932256),(152,7484508759695528735564745124012111),(157,42041866001037499714235459890570707059),(159,8523409193480704614602),(160,1040445326933696657),(165,309521584070644009649404829773),(167,132506252435609),(170,9298280541963685781730),(172,5132021624218348691977746352939059),(174,139104396075234),(175,114861309107808598112428077),(176,57181517660198),(178,111834973452351214009081906),(181,9335106470618532020431),(182,12987471713117256548377),(184,544997684231733304),(185,7464236253308889878526526742724648),(187,436897547668365329),(189,1085497266796888209),(191,132506251927705),(193,132506252435616),(196,72846414689906435355443345),(200,15100805265),(204,4036905881912762007881871084001947720958009360),(206,1612355193965133865),(209,15101132953),(210,15101305032),(211,940946263575440282888371535899),(213,37481165011069980727779372),(216,63145469517484062153582065170546065440),(218,123705796829270),(220,990912328102019210),(221,76473450479735143601938546),(222,9334899261597983449120),(224,12987624843754615832608),(227,932357283253207063),(228,563016481593032729),(229,596758131813971356198897303666),(236,111829918476949987696984103),(237,8486488680436583743688),(244,269898132273184108093777444874),(245,128452353101016640017219596),(249,1116946039740956704),(251,75264524637600319750635704),(253,12986944724889504055321),(254,7505118023555179703296150748282930),(273,109417121713999877736587306),(274,1121528812259319953),(276,1666456670857748530),(279,68727195131957),(280,563016481593065501),(283,1040451924875903126),(286,136903493353586),(287,626471413208890030132980998347),(289,7637605134989089505336),(290,94902890647218711393550342),(294,13356005721448725045327),(296,132506252337309),(298,9335137995815923671154),(299,9298280541963685781619),(300,1121528814071767155),(302,93702893700318979666272278),(303,7504776311600451459777816042815498),(304,581901339779394358798319730802),(305,454634856566646314070058218571981205356550),(310,8855495625552932069583),(322,8671005662968200511633),(350,1657456619301240940),(360,13577920662914649423969),(362,13577938677313427341409),(426,63145794036037720617211347521329856569),(431,1067481769178652810),(434,9187564043225575850098),(445,1139540462862172328),(456,13245271208861257801798),(461,12987016787981905887309),(466,70730462468694406227099762),(479,413),(485,113809252556943),(493,6936809416135599331503817682403334),(501,120410819158130),(504,120410953375858),(516,307045703955184262902547415072),(522,14161445043),(524,1139542662825025650),(529,166033436753934),(532,1540279456911376406),(533,12986944727089064566861),(542,8892339553210977157153),(546,129758144512172),(554,131957099831405),(566,203417436708962),(575,139104932872306),(593,9335110967620351402099),(597,128657490829387),(601,123155772538913),(604,563016481593057309),(605,508963388580814865),(606,16711614581),(608,12322888965331752706065),(611,12765628834750780792858),(612,563013181447528474),(618,1585320401323098192),(620,1585320401323032608),(622,9334899244553942073369),(636,15436898419),(637,15705333875),(650,8892371099300700741833),(660,37783396483989687744757812),(698,53332488683552),(700,33853944816845430664527916),(711,123155504037921),(720,1657386792527921200),(722,1657386792259289136),(725,16980385937),(732,11142914413087824150566),(733,114860719424487788796141597),(737,131955220553809),(742,134155586912370),(745,68727127891997),(746,124258908258418),(753,36272091640008665385730100),(756,139104933027954),(759,139104664330354),(760,7717978134),(762,126039851265291479042154522),(763,136349643186265),(764,62129386946608),(765,12766200861180407545948),(767,1139547060938580083),(769,563016481593032760),(774,1693419988130267224),(775,1693419988130267192),(776,66528238829624),(777,1693419987324829752),(778,16980582641),(787,1117010361842286614),(789,1711436585663037532),(791,1711436585662906428),(792,1711436585126035516),(802,432),(809,213856219643910),(810,8486466158039661658246),(812,213308745809960),(813,222652312666118),(814,224851335921670),(815,224853617901608),(816,138555109056627),(819,53332488618016),(820,3547451),(824,3514641),(828,3514649),(833,3318049),(834,218256548134952),(836,3187043),(838,3758506006),(842,1139547610761887858),(843,66526292361241),(844,6912557070),(846,3547439),(852,1139534964968824946),(853,9187564045424129376432),(855,3547447),(862,420),(864,416),(866,428),(869,563003285842886688),(870,424),(872,136905574072434),(877,1139547610694869106),(878,13577366650333239771216),(879,3948067152569081397327),(880,139104596238397),(884,3514703),(887,12987052816778052313120),(889,6912860171),(890,3449175),(892,1080981022584717456),(893,1085496716705767562),(894,563009333156724765),(897,3514715),(899,1085496717980950733),(900,623996742093032377856596476104),(903,9150666050929377345680),(917,94909679841768689114169404),(919,990912328974811250),(921,1135044009322422387),(922,1396234096078643256),(923,981902930294153331),(927,76473708734155476956676211),(931,62129386938385),(936,75264524660120517112094834),(944,13872496542763753201752),(945,3449191),(946,14362542103),(948,9335169526511208890573),(951,1558296054712647709),(952,8486488679886492393677),(954,1135039054674198608),(955,544999334170386520),(956,12987232991552560046177),(960,4026941466),(964,623994324019996184869802205299),(969,139102986346610),(975,9298240005718076948584),(980,1117015858796429344),(982,28455182449),(984,7181140018),(992,594279228978066643760893263987),(1007,1139547610090455154),(1014,436899197002973213),(1017,9298276030114096889970),(1020,63145794622824019616750662465285308460),(1021,1139547610761625714),(1025,6912606222),(1026,544992735355256857),(1028,13872496542762007986201),(1030,3383655),(1031,7181139994),(1032,124258907996274),(1033,7718010906),(1037,508960090113040416),(1039,508960090381549647),(1040,563003285641101341),(1041,36573843430029008950460454),(1042,131951059804241),(1043,3481959),(1044,12684951709),(1045,66527433523256),(1046,1058466873409683663),(1050,116562259992721),(1053,166033168400426),(1054,1711436585663029293),(1057,166033436835854),(1066,15101296793),(1067,626472622171535567917967384691),(1068,132506252337312),(1070,12684861564),(1071,3514721),(1072,1711436585126035485),(1074,8486515705333017067720),(1077,132506251952285),(1080,139103322103968),(1084,139103322202272),(1091,139103053766856),(1098,1612345848116207695),(1100,3416411),(1105,517964540790104090),(1106,1139547610090717298),(1110,13208413754460270542886),(1111,128650578813027),(1118,3481969),(1127,3449203),(1128,9335106467318923386994),(1134,463919145969901590),(1135,129207784521866),(1137,136904768397426),(1140,123709756670152),(1142,1918659564040838266886),(1144,13651153631026661179442),(1147,132505379938511),(1149,196819494387782),(1153,1058466322848465038),(1157,486447589735653418),(1159,986402131404865678),(1163,544988887400505424),(1165,139102985822269),(1173,7181058074),(1174,139104060407989),(1177,3416427),(1178,9187564043226246914162),(1179,13577938677313427013680),(1181,63779392602162),(1186,132506252443855),(1188,14020088508102268911676),(1193,123709890977992),(1196,1666395641519759447),(1201,139104395559032),(1202,16711614569),(1210,963853891262013519),(1211,66528238829593),(1214,9187564045424532250829),(1218,1058466322915647686),(1219,1135030266030063648),(1220,85768014364714),(1221,139104395993248),(1222,9187564032779678744752),(1223,1139543212648005808),(1225,139104597278893),(1226,9298244509318241820880),(1228,13356005721448725102666),(1229,12618608887587232473170),(1230,1121528813870252208),(1236,1139527816330846322),(1237,1540284404713799705),(1239,13577312604388730871887),(1240,76473450484238745779642482),(1243,1085497266461343889),(1247,563013732679901244),(1248,139103322103961),(1250,15101198489),(1252,72544183262030423676649504),(1258,113813010128967),(1259,139103321661585),(1268,1558298803491651613),(1271,16174710961),(1273,136905574195431),(1275,8671005660219488985293),(1276,1058469622188753101),(1279,15101296785),(1287,9298244509318241714380),(1288,100949475365906288218857546),(1295,7718395930),(1297,9335151511563212128460),(1300,7748434218219788238904),(1303,123709756670109),(1304,139102985756733),(1308,139104932528242),(1309,1747449987371507729),(1310,563016481593106461),(1313,8486466158589753491595),(1314,15101296797),(1320,15101190301),(1321,16980385949),(1327,37783101318056363772248104),(1328,111230473644551600941629537),(1329,16980517037),(1330,4464548965584940425233),(1331,136905372786849),(1339,132506654998697),(1341,139104060399773),(1342,139104597278877),(1350,563012079183962138),(1352,1058466322848489614),(1356,1666456664482406450),(1364,132506722107537),(1365,132505110978665),(1366,103375480398456633684475911),(1368,123709823770769),(1382,138553499271261),(1384,15772475506),(1391,132506252443860),(1394,9298244509316563935374),(1397,1540284404713701401),(1401,121510733349021),(1402,113813212414094),(1403,127558852821160),(1409,1121528814004502732),(1413,170432020283430),(1414,76471494575357100204613680),(1420,16712007833),(1423,113643491678320666228826199),(1426,1139539913106366621),(1430,132502963200081),(1438,544755279439118145865691332752),(1446,1139547611030405333),(1449,139104597401773),(1462,1067469673812541582),(1471,132506722099345),(1472,108208011521560239842902054),(1475,9298276029017135185952),(1480,1121528813870399656),(1492,1135044011469906035),(1499,34760011924705549935132697),(1500,1139543211977171151),(1516,1044962122311016591),(1523,1139539913106628796),(1524,172631714603050),(1527,85771571437601),(1528,136349643120727),(1530,170430141087763),(1531,1612345298024603689),(1532,9187559539076595622088),(1533,1049465171377447046),(1536,170431214977046),(1537,1121528814205788361),(1538,139104932864114),(1539,166033437286448),(1543,13825605647),(1547,4612231007314721300560),(1548,123709756661920),(1551,213862662881379),(1552,1135039612953878697),(1557,9298172442926029996188),(1562,12322906976431257542726),(1563,16711622828),(1570,1058466322848080019),(1573,13577348635934797389872),(1575,905307647808536721),(1577,9298244509318174744777),(1580,129207784661199),(1585,103367622153040725921095702),(1589,126457662332999),(1590,132505379938449),(1594,199018853261410),(1595,138553095626845),(1601,7859141725703172726934),(1603,10805313552),(1604,88518270001231),(1607,1098979471732318311),(1613,10805714972),(1619,16107307057),(1621,71032878391039350506381512),(1624,16711999657),(1625,170432020283414),(1628,1139547608614240440),(1631,1139547611365474472),(1645,1630371792169033826),(1650,1837537373954220104),(1653,196819561537634),(1655,1058466873409659027),(1656,122115527869590047027462184),(1666,123705796829329),(1668,123709823811791),(1670,8195009592078595304595239553302568),(1677,170432422887465),(1687,139103321718941),(1691,1630362445917413455),(1696,1612345298024849487),(1699,10201260055),(1702,828720062306918487),(1714,9298244509318241558704),(1716,222657211752454),(1718,1121528813870252141),(1721,1612351895698735207),(1733,83572548182049),(1735,101166680875153),(1741,828759099735015581),(1748,14631010331),(1749,13208765039629923311714),(1750,100949475365906288218857486),(1751,8671005660219421368459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2259379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5f43d080990b71 0x191434e8001030e 0xae00a801b0f7a 0x264c0eb85d700d5) (w 0x32c6588097032e 0x1e542fb844308a2 0x206c00884fd0056 0x199c23d87b30f7e)) (q (w 0x1ef400a87b90b86 0x6c3de80710036 0x543dc87b30b86 0x1ec448d806a8023) (w 0x1eda00ac23503ae 0x209404787a10fda 0x90a00dc18702fa 0x1eec387802b84fa))) (q (q (w 0x2b443e185f70f2a 0x44000801b00bb 0x1eec6478cea8037 0x13ac16187630f7e) (w 0x1b6c23f85e90d7a 0xfc00880010036 0x170c3d4401b8022 0x217c3bc805d0bee)) (q (w 0x43df87c5023a 0x18ba02ec01b0022 0x123c152806b897a 0x1ed2038c3bf0eda) (w 0x7ec23d833f0e5e 0x60441280f70246 0x1e5416180710f42 0x1efc3e2800d0ef2)))) (q (q (q (w 0x217c008801b0002 0x363dc805d0d8a 0x61c0be812f1391 0x10243da85f701a2) (w 0x44000862101be 0x343df84f70f7a 0x326a00dc7bb0f86 0x6c3e2879f009a)) (q (w 0x1eec1df851f0eda 0x1ef400087bf0f86 0x61c15e401b801a 0x18fc26e85690f2a) (w 0x24c3a0847b057e 0x43e18021077e 0x86008801b001a 0x2b343d0818100a5))) (q (q (w 0x1f1405a8093009a 0x1db43de87bf0f86 0x340008021077e 0x1054452401b8036) (w 0xb0c51c40218fbe 0x4400d800100a7 0x17606887b48037 0x2094091807183f6)) (q (w 0x1de43d087950302 0x1363df87c5009a 0x24cc02684eb19b5 0xefc360885f0eda) (w 0x6c3e287bf0d8a 0x343de80110002 0x13e40ae400d8f72 0xb1415f898e8023))))) (q (q (q (q (w 0x13600680010037 0x1e8402c8b2d0081 0x1db43e282270302 0x17dc0e4408f877e) (w 0x7da04ac7950f86 0x2a63838c590586 0x186c16382830d55 0x261c0d8838d0bae)) (q (w 0x165c22580a918ee 0x1b1442f87c50a96 0x1eca057c3bf0eda 0x5dc3db847b0006) (w 0x1ed2001c6cb0aea 0x2540018443015e 0x23c3c287c50f2a 0x13e4000800d009a))) (q (q (w 0x300c0548caa8007 0x1f0c2b480330f66 0x104152838d072e 0x5f43d08059147a) (w 0x1db43e284f90006 0x1340478785077e 0x1eca001c001001a 0x5dc23d838d0016)) (q (w 0x17dc5c381c10f52 0x2e3ca86c510be 0xfc02d823d1319 0x1e1400582c50586) (w 0x4006804d011e 0x74441d40038006 0x16cc203820b0af2 0xc341ce85690c5e)))) (q (q (q (w 0x123c1528821071a 0x5f43d080590082 0x152c2cb87bb0006 0x1db4322869d0f8a) (w 0x1340478785077e 0x252001c001001a 0x3402687c514ce 0x2e0018ad10002)) (q (w 0x1041c68d6d0f85 0x5f43d08059147a 0x1db40018ad10016 0x402687c5077e) (w 0x188408b4003801a 0x5f415981bc8017 0x1a74025812e807f 0xc3de800b0c8a))) (q (q (w 0x1e542fb802a8097 0x18544b1804b030e 0x1eec006800114c6 0x1e1404087c48057) (w 0x12c05089868097 0xd4322869d0f0a 0xc3dd802b0f7a 0x1e842b480408097)) (q (w 0x12c1138181136e 0xefc3b6802b0f8a 0x342015c00d0002 0x1fb43da87b70016) (w 0x1e143d0839703e6 0x1ef4000818702fa 0xac3d9800309ee 0x1e12025c00d0c2a)))))) (q (q (q (q (q (w 0x5dc415838d1556 0x1e542fb827d0f52 0x298c30a89630096 0x12e01587b3001a) (w 0x5f43c2839700b1 0x1c44c3404d830e 0x110c02e85fa80b3 0x6043d08821091e)) (q (w 0xd402c83970f0a 0x12c3e2804d0f2a 0x1ecc362870310be 0xac27b87bd0002) (w 0xfc4b1402b8006 0xfe006800114c6 0x1e4c42b84fb0a29 0xe3453b8197055a))) (q (q (w 0x120c3db811b0f52 0x258c30a809308f6 0x1ed423d813a8097 0x1ea40f984d9012e) (w 0x217c27e8785072e 0x1ba02cc7b30d8a 0x89c0c387950bee 0x136402f809680bb)) (q (w 0x1641cb87a903e6 0x1ecc377805d0f0a 0x4362885f0096 0xac27e80030f7a) (w 0x3453189630c2a 0x31d201fc03f0f42 0x25427889770c46 0x28ec0be86890f2a)))) (q (q (q (w 0x123c24387a90f42 0x174049811b0f0a 0x13f43de80010f86 0x1b04499803f0f8a) (w 0x12e00680030056 0xe3458c81fb0f29 0x238c3da89ef133a 0x12c12c852f0032)) (q (w 0xc01586c510be 0x5dc3c2404b801a 0x1e543e1805d0bee 0x26741b2816c80b3) (w 0x14bc12b88e313de 0x13442f879500b2 0x402587b30d8a 0x34001802b007e))) (q (q (w 0x2c2c0ec860e8003 0x1ee2001c2350bb2 0x1d1c3c240018002 0x1f0c3df851f13ae) (w 0x9f40d08b0a801b 0x1914357800d0f2a 0x1f0c3dd88710f66 0x40425d87b4801b)) (q (w 0xae3dd89d70f0a 0xfe3578763009d 0x9f432286bd12ea 0x1ecc006802b0f2a) (w 0x1f0c3df87bb10e2 0xcc370876e801b 0x1af2015c7a10f6e 0x20aa01fc645007e))))) (q (q (q (q (w 0x147c01f87b5088e 0x62c3ca827d0f76 0x363e187bf001a 0x201fc0350f79) (w 0x1c0dc404b801a 0x303c401404d867e 0x614026804f994e 0x1eec2d5849b10f2)) (q (w 0x1eec438804e80b3 0x694684405d8b56 0x228a01dc03b169a 0x1ed4602805f8bea) (w 0x1bc01d804e80df 0x1edc02e81851b52 0x1eec2d586c100b2 0x22bc11a81fc80b3))) (q (q (w 0x17624d80cb0042 0x294401d8da900dd 0x1eec02e87b70d82 0x16427b86bd119e) (w 0x301406987c08077 0x1ed416c8437085e 0x1ecc1cc86df186a 0x1e1402e87b70076)) (q (w 0x1efc3dd87bd0b56 0x233c36286e909ee 0x12c01dc0590d7a 0xc1c1e3404b8002) (w 0x1b413689c514be 0x10043ca89f906aa 0x9ec13e8277079e 0x8d401188f10ec2)))) (q (q (q (w 0x1f0c28f84f90cc2 0x1d743e287ad117a 0x1af446783bf0eda 0x1ed2011c7bf0f76) (w 0xa940b88121088e 0x6143ca87a104fa 0x1eec3608c190316 0x147c44a87b480b3)) (q (w 0x1ecc3df87bb0f86 0x13ac6d5842e80bb 0x16402e80d107e2 0x1eb441387c30046) (w 0x8e3df87bb0f8a 0x19840c289590369 0x233c3e187c5020e 0x174c3d040598d7a))) (q (q (w 0x1763db87c514a2 0x174c3d08085009d 0x1edc02c805d00df 0x8e3dd87c50046) (w 0x11b202cc04b0002 0x1c63dd88af0cc2 0xb2040c6bd119e 0x1d945f8821704fa)) (q (w 0x2ac442a87850f2a 0x2184086847b0926 0x312c1c68a2f0f42 0x1ef422a851f0dba) (w 0x1efc3dd87c50f86 0x1db43a086c50cf2 0x20406887b5077e 0x29443d0408189ee))))))) (q (q (q (q (q (q (w 0x1ef43db8085814a 0x19a436287030f8a 0x2041df876d0c8a 0xe3464484e88103) (w 0x1ef43d9851f0eea 0x2043df87bb0f86 0x12c00080590103 0x139439981a480b3)) (q (w 0xcc2e9408f89d2 0xa9460c80938f6e 0x13a04aca510f42 0x13a04bc7bb00da) (w 0x1eec2dd87a11a0a 0x1bc04b87b70f8a 0x1c0c04a80970f6e 0x191433487c5023a))) (q (q (w 0x1efc3dd83bf0eda 0x137c0248a9080df 0x614003804d034a 0xa940494049831a) (w 0x12402740938f42 0x1bc0c2818d0126 0x1eda024c7bb0f8a 0x29443d080a51832)) (q (w 0x1b423d85fa80df 0x1bc0278d0509ca 0x11ca027c7c50f7a 0x1714095831f079e) (w 0x22bc11a88131332 0x1b0449986bd119e 0x11ec2eb86d10f7a 0xa9443087b7137e)))) (q (q (q (w 0x13c0c287a1014a 0x1eec3e287bd08aa 0x1b1438184f70f7e 0xefc3b686450cd2) (w 0x12c02c80498092 0x6c4c5404b8002 0x71c13e8c008037 0xec400587950ed2)) (q (w 0x1ef43e187bb1382 0x13e00d86450d5e 0x2b7a005c00b0f79 0x2c06886a9014e) (w 0x1ecc4c5818b12ea 0x13dc3dd87c3009e 0x2e000804b0036 0x6143d084b900b9))) (q (q (w 0x401787b710b2 0x2c3e187c50096 0xef40d284e4809f 0x174c3db405989d2) (w 0x1e8413e80030396 0x62c0c2879512ea 0x1abc3ae88cf00b2 0x1ecc32283bf0d7a)) (q (w 0x1eec3e287c3009e 0xe005804b0002 0x283c5f8851d1055 0x1edc06887710f6a) (w 0x1e543d0827d014a 0xec442c818b030a 0x1b1438187c309ee 0x191433487bd0f8a))))) (q (q (q (q (w 0x233c03883bf0eda 0x3444ba404f8d7a 0x29c522405d829e 0x2943d0817f12ea) (w 0x13c3d9805d0f6e 0x19a43b688cf00e2 0x19141df86bd0e06 0x1f143e187bd0d8a)) (q (w 0xc027c4f70f76 0xe005804b0002 0x13940c18c2b0349 0xbc049400b90d6) (w 0x185400581850f8a 0x76c4328ade805f 0x17630a81cb1752 0x1ed43b28c6b00f1))) (q (q (w 0x1abc3b1805d00df 0x1ecc32286bd0126 0x2c0c58185005e 0xbe30a87bb0f8a) (w 0x23a4270853b1329 0x344037405d8762 0x1edc02e87b3007e 0x1db43b187a1014a)) (q (w 0x61438186af0cd2 0x19141df86bd0316 0x1f143de800b0d8a 0xbc27b86150f76) (w 0x402580030017 0x1cdc37c873e8007 0xbe56884e90322 0x1ed402f8d2f1b51)))) (q (q (q (w 0x1edc43886c1005e 0x1e82017cad110f2 0x139423d849d0462 0x3f43db404b95a2) (w 0x1f0c01787c50096 0x8da017cad10a96 0x1ed407582bf17ce 0x8d424d86970d1a)) (q (w 0x62c3ca827d15a2 0x69c294860e8097 0x1db446780db0922 0x1b041188a8d0eba) (w 0x1f1433083bf0d7a 0x2b4411a87bf0096 0x1e5413e81850f42 0x12e3e1802f0316))) (q (q (w 0x1d945f88073176d 0x1f0c3ca827d0f6a 0x3b468d806480bb 0x303c33886af053a) (w 0xcc3468c89194e 0x643d986c50c8a 0x12c3db8da900ba 0x321c3ca87a104fa)) (q (w 0xbc0c58185031a 0x42658ad1046a 0xce3e187bf0006 0x12e24d89ff00c5) (w 0x176055806d0f09 0x30643d9804b0f8a 0x191434e87bd0f7e 0x21c404287c48097)))))) (q (q (q (q (q (w 0x203c5188d3680cb 0x294c2fd8da908f6 0x1943d986c11266 0xefc3b6804b0f6e) (w 0x1b1438186450cd2 0x9343e2406d8f7a 0x1edc03287b300da 0x1c0c3de87bf0096)) (q (w 0x1db432286690d8a 0x12e3608933077e 0x19613e88090229 0x1c24d823f0371) (w 0x329c03381ea80db 0x124c5f8802d03ae 0x6443087b50eca 0x1f1422a82a50bbe))) (q (q (w 0x1ef403285d700da 0x1d7436286790d9a 0x321c0c683bf0eda 0x9f40c287a10996) (w 0x1f0c025818b0f2a 0x634322869d00c6 0x64070402d8096 0x63403180658f86)) (q (w 0x191434e804b0316 0xce00180010066 0x2e02031c01f0f69 0x1af43b181a118b2) (w 0x19e3dd801f09f2 0x221c62280c9189d 0x9cc063804d027a 0x1d741688613050a)))) (q (q (q (w 0x1e54283880d0e82 0x68462c880509d6 0x18c220816f000e 0x1eec3e187bf0a3e) (w 0x1b600087b900ce 0x225441183910355 0x26bc2d281e70342 0x1ecc63585c30262)) (q (w 0x11042a5862100da 0x1f0c3df851f00c6 0x1ee403384590f76 0x1443e240678002) (w 0x1e8442e82c880a3 0xc7c2d089e90416 0x7742af88df0ad2 0x2e040b08daf09d6))) (q (q (w 0x175c5a981a105a2 0x1d043b1889904e6 0x1af436080cf0eee 0x188403387b7077e) (w 0x5bc3df851f00a2 0x1f0c22087bb003e 0x19e00080630f72 0x2fbc0cb80550375)) (q (w 0x15fc03d8a7b125a 0x1b63dc800114c6 0x2fc1e980f304c5 0x24ec46e86f30dd2) (w 0x31643d986c50296 0x1eec27c82350cc2 0x165c3e184410a96 0x33c2037c7c508b2))))) (q (q (q (q (w 0x158c17385690cb6 0x78c0ea88fb033a 0x200c5fa84eb039e 0x1db40d08c590d32) (w 0x1d8c32286af077e 0x98403f833f0d7a 0x1f0c3dd80070df6 0x19c036806f0f8a)) (q (w 0x400f80630f72 0x3504379811280e3 0x266c46e80bf01e6 0x1bd43b180710f66) (w 0x11042a587bb0d7a 0x19c036806f0f86 0x1b600080630f72 0x17bc4f7817b17dd))) (q (q (w 0x4431c892d0122 0x1ee4033857f00f6 0x19844ac40118002 0x19fc60f816080df) (w 0x26c5bf81790a3a 0x28c04f820680e3 0x147444a87b280e7 0x1cc3c28aa900e2)) (q (w 0xe3403785d30342 0x233c00887c5182e 0x1af4081869d0ec6 0x1b43db80e10c8a) (w 0x18c00f87c300ce 0x152c3dd87b90002 0x9cc4b288948023 0x13e462c8b0b0f66)))) (q (q (q (w 0x1eec0d0806300cf 0x30dc647816080db 0x17a423f80b309d6 0x1eec0d0806d00e3) (w 0x1af43b186450d5e 0x1b63df80110002 0x148432e8ce500ad 0x22c5858bf50a46)) (q (w 0x3fc02381a1112a 0x170c6d68a1115d6 0x13e43c487b318d6 0x1c2c30387bb003e) (w 0x191435783bf0eda 0x1ba435e87630dea 0x1efc03187b90d8a 0x2fe467740578f8a))) (q (q (w 0x329c1e583af106a 0x240c4c2807f1006 0x316427588fb05b2 0x1b402b807d0f66) (w 0x18c35e87630f76 0x18f202bc0110002 0x175c6d4885d0106 0x1ee4031895900be)) (q (w 0x1c402fc6210f6e 0x1af446786c10342 0x8641d185a480db 0x1a0413f81790a46) (w 0x3cc6b480050d6a 0x17740d08b0b04e2 0x25644d581350266 0x18c11a83d90992)))))))) (q (q (q (q (q (q (q (w 0x13ac0b04005828a 0x165458c84450a3a 0x7c41a8d8f13ee 0x35342d240718516) (w 0x1c44128ca709aa 0x1eec031828b047a 0x297c31540718f7e 0x1dc1168bf70bc6)) (q (w 0x9bc1cd82df07a2 0x110c57589ab04e2 0x1ecc03887951a8e 0x24c00281a100fa) (w 0x1edc03687c5159a 0x181c3dd87bf00ae 0xefc3b687410e16 0x1d8c37a86450d5e))) (q (q (w 0x18c3dc86bd119e 0x19a002c0110002 0x1af43b186450d5e 0x400881a100c6) (w 0x1d4407340578f76 0x15c03e87b300b6 0x4400287bb00c6 0x23dc06140578002)) (q (w 0x1cc3d984d512fa 0x320c33f81790982 0x1e5407580f30ca6 0x414138813504e6) (w 0x7c11a84c91616 0x1ba434e83bf0e16 0x5bc0d08bf50d8a 0x1edc32286af0f76)))) (q (q (q (w 0x15c0498145159a 0x1430a87c50f72 0x19e00080630022 0xa2c11e8b031631) (w 0x8941398d9a80db 0x351c6c5826f044e 0x1f43d9805b00da 0x68402b809300ce)) (q (w 0x1abc00286150f8a 0x18c0b780110c8a 0x163dd87b90002 0x10c51184690695) (w 0x23b457a838b0b9a 0x83c03f82d905ce 0x108c5c088ad17ea 0x175c0d08d73180e))) (q (q (w 0x33c58f827b04ee 0x7c3df851f00a2 0x13dc3de87bb0f72 0x1abc34e83bf0eba) (w 0x18c35e87630c8a 0x463e180050002 0x1e140dc80310ca9 0x1fc04e831f121e)) (q (w 0x2b421185530f2a 0x15a40d081d7180e 0x7c0b780071362 0x1abc34e87bd0f76) (w 0x18c36089330c8a 0x298c3c9819713de 0x11d406a85d4800f 0x1c4cd83cf1022))))) (q (q (q (q (w 0x1af437a84f700f6 0x4401f87c30882 0x403187b9000a 0xed43b88708800f) (w 0x1fc04e8ae50f0a 0x7c0d08c070846 0x191434e87bd0f76 0x1c0088001000a)) (q (w 0xa8c67286308063 0x149c476865d03ce 0x22543798be90a4a 0x2fc07981d7180e) (w 0xc43d9899b18c6 0x1ef43dd80070f8a 0x19a434e83bf0eda 0x1af43b186f50c8a))) (q (q (w 0x1ee43e18441000a 0x2fea003c00100c6 0x6245bf80b7003a 0x1fc04e8785076a) (w 0x68460384230416 0x1ef43dd801f02de 0x400286450d3a 0xf6a008c0070022)) (q (w 0x3a455683930112 0x31ac192842b0dbe 0x1c3db80110f66 0x1eec3dc87c30882) (w 0x1bd41df870b0f7a 0x18c36286e90d7a 0x442003c0050002 0xe449582970536)))) (q (q (q (w 0x191433486af0d3a 0xd40eb86bd0dea 0x106401040118f7a 0x11c007825c803b) (w 0x15ac4a485530536 0x4400e87c5159a 0x108c5fa8ca7042a 0x6840eb8c07006a)) (q (w 0x1eec3dc816f06e2 0xefc3b684f70f7a 0x24cc32286af0d3a 0x403180050d82) (w 0x912007c7bf000e 0x83c10982c90536 0x75c603808b0416 0x2bac02387950516))) (q (q (w 0x1ecc6358dad1422 0x1ee40b787bf001e 0x19a434e87bd0f76 0x1ba435e86f50c8a) (w 0x1400080630d8a 0xd7c1c3400f800e 0xed44db80111486 0x27403f878515ca)) (q (w 0x68460384230416 0x1eec3dc801f02de 0x14322869d0f7a 0x1c00786150002) (w 0x14746b282c88023 0xa2c60388950416 0x1ecc6358aeb0f2a 0x1c00786150022)))))) (q (q (q (q (q (w 0x1af434e86f50ec6 0x1eec00287bd0c8a 0x4031816f0f72 0x1e1ec8028800b) (w 0x3e62c82291059 0x2c34341820f1a19 0x11040a2885d02f2 0x1af4467862100c6)) (q (w 0x5440a487808023 0x4410a8b0c8043 0x207c01087a110ba 0x17c062800f0f66) (w 0x1a5c35788cf1a36 0x13f432286bd0d82 0x1456882350a96 0x403187b90882))) (q (q (w 0x1ec1bd40118c42 0x443df857f00aa 0x1456880010bfe 0xa8c14940118f86) (w 0x233c13b803703a2 0x1af430186af0cd2 0x1f1433082350c8a 0x18c3e184410022)) (q (w 0x152c3dc84fd0002 0x18f2008c00515a2 0x21745928061197e 0x14d465c40218c42) (w 0x12ca014c28b1632 0x314014858f0042 0x1b04467805f0946 0x2b4400f816f0d7a)))) (q (q (q (w 0xcfc0a08af28043 0x82c2fc400f801e 0xa2c58c82c90a3a 0x2f413a81728053) (w 0x4142f882db0336 0x5bc3ca8d4715d6 0x19143578741046a 0x1c2c07f86bd0dea)) (q (w 0x170c0148063077e 0x5bc414800f0f66 0x2b4435e88cf046a 0xa2c035400f8f7e) (w 0x1e84259848f054a 0x25942d240298f72 0x2094653828b0063 0x1ee43df800f0b1e))) (q (q (w 0xefc3b680290e82 0x40108cb10f8a 0x17c2007c0050022 0x2c646a3843d04e6) (w 0xa4414800f0a5e 0x440108cb10f8a 0x1456883bf0eda 0x97a007c00100c6)) (q (w 0x1c26480f1026a 0x1af4467800f0f6e 0x8d42a584fd00c6 0x2b4400880210f8a) (w 0x210a007c001000a 0xb2409b820b008a 0x1a141ee82730cf6 0x8bc41e88f10c06))))) (q (q (q (q (w 0x116411187c50cc2 0x1a741df876d03ae 0x24cc35e88cf0c8a 0xa6c09587c30d82) (w 0x1ba008c7a10f62 0x51c00887b700be 0x8d450f87b11a36 0x1abc36087bd02de)) (q (w 0x110435e88cf0c8a 0x4603187b90f86 0x99c40883cf0c4d 0x175c63a861109d6) (w 0x4e431e85691256 0x88c0418a7b0256 0x1ef40eb801f10ba 0x1f0c22086c11266))) (q (q (w 0x3c00880630f72 0x1ec200fc6210002 0x203a010c92b028e 0x92014c08d02b2) (w 0x65a012c1510292 0x29dc531807b0f26 0x9448b838d0b86 0x1e845f780210052)) (q (w 0x14031816f003e 0x443e187bd0f72 0x1ec200fc001001e 0x96151815f0456) (w 0x4c3148a6503d1 0x5e42788c750aaa 0x1a1432c86810d12 0x24ac3d886971a36)))) (q (q (q (w 0x2fa436089330d5e 0x75c03186450cd2 0xfac6368aa88027 0x9cc4158a290a3a) (w 0x1fca014c2270592 0xc7c071803d09d6 0x184201ac47702ce 0x13ac1398c750c4a)) (q (w 0x24cc4f787f30592 0xde3e287c30d82 0x38c16480271679 0x203c01b81950502) (w 0x9e0eb80350256 0x11ec57980f9122d 0x8ac014858f004e 0x5bc0a288290026))) (q (q (w 0x308422c87b90882 0x1f1401287f90f7e 0x1f0c27e80110eda 0x24cc1df87410f7a) (w 0x245a009c0630d82 0x123c4308227165a 0x1efc00987a117de 0x7c3e280250ff2)) (q (w 0x1d043de87b909fa 0x1b0449983bf0eda 0x3c00887c300c6 0xb22009c0050002) (w 0x9cc28e8b6d17b2 0x183427587b3063e 0x31d448585530c22 0x18fc31e85690bae))))))) (q (q (q (q (q (q (w 0x5bc42e80831352 0x24cc1df875d03ae 0x18c3dc84410d82 0x2754214401f8c42) (w 0x66418f89170bf6 0x120c01084c70536 0x36a44c4817513d2 0x1a743de81d70f42)) (q (w 0x226435e86f50c8a 0x1ee422086c11266 0x2522010c7b700c6 0x20aa013c7f90546) (w 0x2aa4164851d04e6 0x28c0664029844e 0x308441480290f0a 0x305c1c680270f7e))) (q (q (w 0x8400f87c5159a 0x110400880130f6e 0x1427e816f0f86 0x1db43a087bd0f72) (w 0x24cc322869d077e 0x4031800f0d82 0x1d406280148023 0x4e00087bd000a)) (q (w 0x23457b851d14c1 0x5543a08a1f1962 0x1b044998c7509d6 0x9ba00fc3bf01b2) (w 0x5e40cd827901de 0x1c6438d86830cbe 0x26c00f84f1004a 0x104275815505aa)))) (q (q (q (w 0x1f1406c8be918ea 0x1ee427e816f0026 0x1db43a087bd03ae 0x191433486af077e) (w 0x18c00786c11266 0x4e00280110002 0x1af4467805f0d81 0x20c14d8988803f)) (q (w 0x31d42b486950ff6 0x185400f801d09d6 0x24cc3de81d70f72 0x44000800f0d82) (w 0x1e5200ec0130f6e 0xb2416c828b15d6 0x24dc1c6820b0706 0x18457b851d0eea))) (q (q (w 0x1ecc18f815505aa 0x242c2a9829b09d6 0x2b3406c863118ea 0x4c3db801d0f8a) (w 0x1db437a89330022 0xefc35e86c10e82 0x1ee400787bd03ae 0x14000806302de)) (q (w 0x14a002c1290003 0x2ee4019400f802a 0x1443c87bd001e 0x132002c0010936) (w 0x419f813f148a 0x4611a87b0801f 0x4439583eb1a11 0xa9433489bf0bae))))) (q (q (q (q (w 0x5c3d089530c8a 0x401687bf14a2 0x2512008c00f0f7a 0x1f140088c5312a6) (w 0xc0028001001e 0xac2588a7c800b 0x24a007c6c50e06 0x175c00787c514a2)) (q (w 0x643da895907b2 0x2435e88cf0f6e 0x2600280030002 0x643da8765000d) (w 0x5aa003c23500ca 0x1e4e0800711a2 0xefc242876d10c1 0x1f1422a8a510f42))) (q (q (w 0x2400287b7000e 0x292007c0010006 0x1e843b687030cd2 0x9441df86c50c8a) (w 0x1edc00387c5001e 0xc00480050f7a 0x21c400040058002 0x2003c00502de)) (q (w 0x1f14002816f012a 0x6c0064005800e 0x5bc01740078002 0x594004c0010066) (w 0x2b4411a86bd119e 0x5bc02c4007800e 0x3e00080030046 0x1a5c13e87350f69)))) (q (q (q (w 0x1edc1e7814f0f2a 0x2411a80fd11e2 0x1abc467800f15a2 0x1c3e286450d7a) (w 0x1e2a580010f86 0x8541cc80870161 0x16ac3df803b0f0a 0x143d980010c2a)) (q (w 0x2600386450d3a 0x2b42007c00b0091 0x4004800f011e 0xb0c0184011800e) (w 0x440c68c89194e 0x1d0400287b30f7e 0x460008007077e 0x27cc2eb8a991721))) (q (q (w 0x2b4411a8cb10022 0x1af44678009001e 0x2003c001000e 0x262c0004009801a) (w 0xc0b78009001b 0x1c02780808007 0x12a001c0030002 0x1c000803302de)) (q (w 0x1d92006c00d0013 0x2b7a007ccb30276 0x1424d800f0212 0x2400386450d5e) (w 0x62c3ca827d0006 0x3e3e18001001a 0x36a40708a1f04a9 0x340c2818b001e)))))) (q (q (q (w 0x400387bd0f86 0x68a006c0090006 0x34000800918a6 0x2c2a007c003000e) (w 0x2b7a008c6af0132 0x6143d08011074a 0x1f0c3ca827d09ca 0x314c4a986450f7a)) (q (w 0x340008009000a 0x3e0078003000e 0x1edc0528a450f41 0x1db43de87c5024a) (w 0x19a43628703077e 0x24629800f0c8a 0x340018001000e 0x1400380688007))) (q (q (w 0x1e12004c0010b56 0x1bf43d08d050156 0x1ef402e87b70956 0x363e284550f7e) (w 0x1f1400680ab190d 0x132c3de87b30f7e 0x40048007000a 0x24d44718196800b)) (q (w 0x185461082570a5e 0x400380050016 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h55 h59 h61 h95 h96 h97 h108 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u23 := (R (R (R Z3963 u15 15) u79 79) u87 87)
  have u27 := (R (R (R Z3964 u15 15) u79 79) u91 91)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2259379 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4164,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u23 Z1141 23),(R u34 Z2119 34),(R Z3015 u114 114)⟩,⟨(R u23 Z303 23),(R u96 Z1432 96),Z2332,Z3471⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1794 u97 97),Z2604,Z3738⟩,⟨(R u96 Z817 96),Z1997,Z2782,Z3885⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1225 96),Z2179,Z3177⟩,⟨Z363,(R u29 Z1508 29),Z2362,Z3550⟩,⟨(R Z613 u108 108),Z1854,Z2653,Z3787⟩,⟨(R u27 (R u23 Z935 23) 27),Z2029,(R Z2881 u55 55),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1290 18),Z2229,(R Z3229 u128 128)⟩,⟨(R u1 Z423 1),(R u96 (R u95 Z1637 95) 96),(R u63 Z2388 63),Z3596⟩,⟨(R (R Z668 u79 79) u93 93),Z1893,Z2693,Z3826⟩,⟨(R u82 Z1000 82),Z2056,(R (R Z2934 u59 59) u61 61),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1334 82),(R Z2297 u61 61),Z3331⟩,⟨Z491,Z1763,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3670⟩,⟨Z716,(R u98 Z1938 98),(R Z2749 u119 119),Z3860⟩,⟨(R (R (R Z1075 u81 81) u87 87) u93 93),(R Z2088 u33 33),Z2978,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2134 34),Z3085⟩,⟨(R u23 Z316 23),(R u96 Z1438 96),Z2342,Z3491⟩,⟨Z574,(R u34 Z1801 34),(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨Z821,(R (R Z2009 u111 111) u119 119),Z2793,Z3908⟩⟩,⟨⟨(R u65 Z130 65),(R Z1231 u87 87),(R Z2195 u59 59),Z3197⟩,⟨Z384,(R Z1526 u32 32),Z2367,Z3575⟩,⟨(R Z617 u108 108),Z1868,Z2664,Z3799⟩,⟨(R (R Z967 u81 81) u91 91),Z2041,Z2898,Z3955⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),Z2235,(R u63 Z3266 63)⟩,⟨(R u65 Z437 65),(R (R u96 Z1658 96) u128 128),(R u63 Z2399 63),Z3632⟩,⟨Z675,(R Z1901 u97 97),(R Z2699 u114 114),Z3830⟩,⟨(R u82 Z1011 82),Z2061,Z2948,Z4105⟩⟩,⟨⟨Z275,(R u27 Z1355 27),Z2307,Z3339⟩,⟨(R Z510 u66 66),(R Z1768 u33 33),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3686⟩,⟨Z721,(R u98 Z1948 98),Z2753,Z3866⟩,⟨(R u18 Z1094 18),Z2094,Z2992,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u23 Z1188 23),(R u98 Z2160 98),(R Z3094 u59 59)⟩,⟨Z333,(R u29 Z1464 29),Z2348,Z3531⟩,⟨Z590,(R u98 Z1826 98),(R (R Z2641 u119 119) u123 123),Z3761⟩,⟨(R u82 Z906 82),Z2014,(R Z2802 u114 114),Z3916⟩⟩,⟨⟨Z172,Z1245,(R (R Z2218 u108 108) u111 111),(R Z3201 u61 61)⟩,⟨Z401,(R u96 Z1541 96),Z2371,Z3582⟩,⟨(R u29 Z628 29),(R Z1877 u33 33),Z2679,Z3806⟩,⟨(R u18 Z981 18),Z2045,(R (R Z2907 u119 119) u128 128),Z3960⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1319 82),Z2241,(R u63 Z3272 63)⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),Z2450,Z3639⟩,⟨Z687,(R u34 Z1910 34),(R (R Z2722 u55 55) u61 61),Z3837⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2065,(R (R Z2961 u123 123) u125 125),Z4112⟩⟩,⟨⟨Z282,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3397⟩,⟨(R u27 Z528 27),Z1779,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3716⟩,⟨Z788,Z1958,Z2762,Z3875⟩,⟨(R u82 Z1108 82),Z2102,Z2998,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1201,Z2171,(R (R Z3119 u123 123) u128 128)⟩,⟨(R (R Z352 u79 79) u87 87),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2357,Z3540⟩,⟨Z599,(R u98 Z1838 98),(R (R Z2645 u119 119) u123 123),Z3773⟩,⟨Z917,Z2021,Z2870,Z3930⟩⟩,⟨⟨Z185,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R Z2222 u111 111) u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨Z405,(R Z1551 u93 93),Z2377,Z3591⟩,⟨Z651,Z1886,Z2683,Z3813⟩,⟨Z995,Z2052,Z2912,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1328 82),Z2276,Z3321⟩,⟨(R u65 Z452 65),Z1746,Z2459,Z3661⟩,⟨Z705,(R u34 Z1922 34),Z2733,Z3849⟩,⟨(R u29 Z1043 29),Z2076,Z2966,Z4122⟩⟩,⟨⟨(R Z295 u66 66),(R u27 Z1402 27),(R (R Z2328 u111 111) u125 125),Z3437⟩,⟨Z547,Z1789,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3724⟩,⟨(R (R Z798 u15 15) u32 32),(R Z1983 u55 55),(R Z2776 u50 50),Z3881⟩,⟨(R u82 Z1120 82),(R Z2112 u97 97),Z3007,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4167,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u34 Z2125 34),(R Z3016 u114 114)⟩,⟨(R u23 Z306 23),(R u96 Z1433 96),Z2333,Z3473⟩,⟨Z565,(R Z1795 u97 97),Z2610,Z3739⟩,⟨Z818,(R (R Z2005 u111 111) u119 119),Z2783,Z3886⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1226 96),Z2183,Z3194⟩,⟨Z373,(R u29 Z1509 29),Z2363,Z3564⟩,⟨(R Z614 u108 108),Z1855,Z2654,Z3789⟩,⟨(R u27 Z937 27),Z2031,(R Z2883 u55 55),Z3949⟩⟩,⟨⟨Z194,(R u18 Z1293 18),Z2230,(R u63 Z3235 63)⟩,⟨(R u1 Z424 1),(R u96 (R u95 Z1638 95) 96),(R u63 Z2390 63),Z3601⟩,⟨(R (R Z670 u79 79) u93 93),Z1894,(R Z2695 u114 114),Z3827⟩,⟨(R u82 Z1007 82),Z2057,(R (R Z2935 u59 59) u61 61),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z244,Z1337,(R Z2299 u61 61),Z3333⟩,⟨Z497,Z1764,(R (R Z2483 u108 108) u111 111),Z3680⟩,⟨Z718,(R u98 Z1942 98),(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨(R u18 Z1077 18),(R Z2089 u33 33),(R Z2989 u50 50),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,(R u98 Z2148 98),Z3087⟩,⟨(R u23 Z319 23),(R u96 Z1439 96),Z2343,Z3495⟩,⟨Z575,(R u34 Z1802 34),(R (R Z2620 u55 55) u59 59),Z3758⟩,⟨(R u96 Z822 96),(R (R Z2010 u111 111) u119 119),Z2794,Z3909⟩⟩,⟨⟨Z146,Z1235,(R Z2196 u59 59),(R Z3198 u61 61)⟩,⟨Z387,(R u96 Z1538 96),Z2368,Z3577⟩,⟨Z618,Z1872,Z2665,Z3801⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),Z2042,Z2901,Z3956⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),Z2236,(R u63 Z3267 63)⟩,⟨(R u65 Z440 65),(R u34 Z1719 34),Z2435,Z3633⟩,⟨Z678,(R Z1903 u97 97),Z2700,Z3832⟩,⟨(R u82 Z1012 82),Z2062,Z2958,Z4108⟩⟩,⟨⟨Z276,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2309,Z3341⟩,⟨Z512,(R Z1770 u33 33),Z2488,Z3688⟩,⟨Z722,(R u98 Z1949 98),Z2755,Z3868⟩,⟨Z1100,Z2096,Z2994,Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u23 Z1189 23),(R u98 Z2161 98),(R Z3096 u59 59)⟩,⟨(R (R Z347 u79 79) u87 87),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2349,Z3536⟩,⟨Z593,(R u98 Z1828 98),(R (R Z2642 u119 119) u123 123),Z3762⟩,⟨(R u82 Z907 82),Z2016,(R Z2804 u114 114),Z3917⟩⟩,⟨⟨Z175,(R u29 (R u27 Z1247 27) 29),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3220⟩,⟨Z402,(R u96 Z1542 96),Z2374,Z3585⟩,⟨(R u29 Z637 29),Z1880,Z2680,Z3808⟩,⟨(R u18 Z983 18),Z2046,(R (R Z2909 u119 119) u128 128),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1322 82),Z2242,Z3317⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),Z2453,Z3641⟩,⟨Z690,(R u34 Z1911 34),(R (R Z2724 u55 55) u61 61),Z3841⟩,⟨(R u29 Z1032 29),Z2067,(R Z2962 u123 123),Z4113⟩⟩,⟨⟨Z287,Z1394,(R Z2324 u111 111),Z3399⟩,⟨(R u27 Z532 27),Z1780,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3718⟩,⟨Z790,Z1959,Z2767,Z3876⟩,⟨(R u82 Z1109 82),Z2103,Z3001,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1208 u32 32),Z2172,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z353,Z1500,Z2358,Z3542⟩,⟨Z605,(R u98 Z1841 98),(R (R Z2646 u119 119) u123 123),Z3774⟩,⟨(R u27 (R u23 Z922 23) 27),Z2025,Z2872,Z3931⟩⟩,⟨⟨Z187,(R (R (R Z1283 u81 81) u91 91) u93 93),Z2224,(R (R Z3225 u125 125) u128 128)⟩,⟨Z406,(R u96 (R u95 Z1633 95) 96),Z2380,Z3593⟩,⟨Z653,Z1887,Z2690,Z3816⟩,⟨(R u82 Z997 82),Z2053,Z2922,(R (R Z3975 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),Z2281,Z3325⟩,⟨Z471,Z1751,Z2460,Z3663⟩,⟨Z707,(R u98 Z1932 98),Z2736,Z3854⟩,⟨Z1059,Z2077,Z2969,Z4124⟩⟩,⟨⟨(R Z296 u66 66),(R u27 Z1403 27),Z2329,Z3445⟩,⟨(R (R Z559 u79 79) u91 91),Z1790,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3726⟩,⟨Z814,(R Z1984 u55 55),(R Z2778 u50 50),Z3882⟩,⟨(R u82 Z1121 82),(R Z2114 u97 97),Z3010,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R u23 Z1153 23) u31 31) u55 55),(R u34 Z2128 34),(R Z3017 u114 114)⟩,⟨Z307,Z1436,Z2339,Z3488⟩,⟨Z571,(R Z1796 u97 97),(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨(R u96 Z819 96),(R Z2006 u111 111),Z2787,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1227,(R Z2191 u59 59),Z3195⟩,⟨Z377,(R u29 Z1510 29),Z2364,Z3572⟩,⟨(R Z615 u108 108),Z1866,Z2655,Z3791⟩,⟨Z953,Z2039,(R Z2884 u55 55),Z3951⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1297 18),Z2231,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z429,(R u96 (R u95 Z1640 95) 96),(R u63 Z2394 63),Z3613⟩,⟨Z671,Z1898,(R Z2696 u114 114),Z3828⟩,⟨(R u82 Z1008 82),Z2059,(R (R Z2938 u59 59) u61 61),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z249,(R u27 Z1343 27),(R Z2300 u61 61),Z3335⟩,⟨Z498,Z1765,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3683⟩,⟨Z719,(R u98 Z1943 98),(R Z2751 u125 125),Z3862⟩,⟨(R u18 Z1087 18),Z2091,(R Z2990 u50 50),Z4132⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u23 Z1185 23),(R u98 Z2151 98),(R Z3092 u59 59)⟩,⟨(R Z322 u15 15),(R u29 Z1453 29),Z2344,Z3496⟩,⟨Z585,(R u34 Z1810 34),Z2623,Z3759⟩,⟨(R u96 Z823 96),Z2011,Z2795,Z3913⟩⟩,⟨⟨Z158,(R u29 (R u27 Z1236 27) 29),Z2211,(R Z3199 u61 61)⟩,⟨Z398,(R u96 Z1539 96),Z2369,Z3578⟩,⟨(R u29 Z624 29),(R Z1874 u33 33),(R Z2673 u50 50),Z3803⟩,⟨(R u18 Z971 18),Z2043,Z2904,Z3957⟩⟩,⟨⟨(R u1 Z213 1),Z1311,Z2239,(R u63 Z3269 63)⟩,⟨(R u65 Z441 65),(R u34 Z1723 34),Z2446,Z3635⟩,⟨Z681,Z1905,Z2710,Z3833⟩,⟨Z1021,Z2063,(R (R Z2959 u123 123) u125 125),Z4109⟩⟩,⟨⟨Z277,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2311,Z3384⟩,⟨(R u27 Z515 27),Z1777,Z2499,Z3697⟩,⟨Z723,(R u98 Z1950 98),Z2756,Z3873⟩,⟨(R u82 Z1103 82),Z2097,Z2995,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u23 Z1192 23),(R u98 Z2163 98),Z3112⟩,⟨(R (R Z350 u79 79) u87 87),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2354,Z3538⟩,⟨Z594,(R u98 Z1829 98),(R Z2643 u119 119),Z3763⟩,⟨(R u82 Z910 82),Z2019,(R Z2805 u114 114),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨Z176,(R u29 (R u27 Z1248 27) 29),(R (R Z2220 u108 108) u123 123),Z3221⟩,⟨Z403,Z1545,Z2375,Z3586⟩,⟨(R u29 Z638 29),Z1881,Z2681,Z3809⟩,⟨(R u18 Z985 18),Z2047,(R (R Z2910 u119 119) u128 128),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),Z2243,Z3318⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),Z2456,Z3642⟩,⟨Z700,(R u34 Z1916 34),(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2070,(R (R Z2964 u123 123) u125 125),Z4114⟩⟩,⟨⟨Z288,(R u27 Z1397 27),(R (R Z2325 u111 111) u125 125),Z3408⟩,⟨(R Z534 u15 15),Z1781,Z2525,Z3719⟩,⟨Z792,(R Z1979 u55 55),Z2768,Z3879⟩,⟨(R u82 Z1114 82),Z2106,Z3003,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1222 96),Z2174,(R (R Z3121 u108 108) u123 123)⟩,⟨Z361,(R u29 Z1506 29),Z2359,Z3543⟩,⟨Z608,(R Z1850 u108 108),Z2647,Z3784⟩,⟨(R u27 Z926 27),Z2026,Z2875,Z3938⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R Z1287 u81 81) u91 91) u93 93),Z2226,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u1 Z417 1),(R u96 (R u95 Z1634 95) 96),Z2381,Z3594⟩,⟨(R (R Z665 u79 79) u93 93),Z1888,Z2691,Z3817⟩,⟨(R u82 Z998 82),Z2054,Z2932,(R (R Z3976 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),Z2283,Z3327⟩,⟨Z486,Z1752,Z2461,Z3665⟩,⟨Z714,(R u98 Z1936 98),(R (R Z2747 u119 119) u125 125),Z3858⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2080,Z2972,Z4127⟩⟩,⟨⟨(R Z298 u66 66),(R u27 Z1404 27),Z2330,Z3447⟩,⟨(R (R Z561 u79 79) u91 91),Z1791,Z2594,Z3733⟩,⟨(R u96 Z815 96),Z1985,(R Z2779 u50 50),Z3883⟩,⟨Z1126,(R Z2115 u97 97),(R Z3012 u114 114),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u23 Z1154 23) u31 31) u55 55),(R u34 Z2131 34),Z3071⟩,⟨(R u23 Z310 23),(R u96 Z1437 96),Z2341,Z3489⟩,⟨Z572,Z1799,(R (R Z2616 u55 55) u59 59),Z3745⟩,⟨(R u96 Z820 96),(R (R Z2008 u111 111) u119 119),Z2788,Z3906⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1228 96),(R Z2193 u59 59),Z3196⟩,⟨Z378,Z1519,Z2365,Z3574⟩,⟨(R Z616 u108 108),Z1867,Z2656,Z3792⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),Z2040,Z2897,Z3952⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1299 18),Z2233,(R u63 Z3265 63)⟩,⟨(R u65 Z434 65),(R u96 Z1649 96),(R u63 Z2396 63),Z3620⟩,⟨Z674,(R Z1900 u97 97),(R Z2697 u114 114),Z3829⟩,⟨(R u82 Z1009 82),Z2060,Z2946,Z4104⟩⟩,⟨⟨Z261,(R u27 Z1344 27),(R Z2302 u61 61),Z3337⟩,⟨(R Z509 u66 66),Z1766,(R (R Z2485 u111 111) u128 128),Z3684⟩,⟨Z720,(R u98 Z1944 98),(R (R Z2752 u119 119) u125 125),Z3864⟩,⟨(R u18 Z1089 18),Z2093,(R Z2991 u50 50),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u23 Z1186 23),(R u98 Z2152 98),(R Z3093 u59 59)⟩,⟨Z330,(R u29 Z1455 29),Z2345,Z3508⟩,⟨Z588,(R u34 Z1813 34),Z2630,Z3760⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2013,(R Z2800 u114 114),Z3914⟩⟩,⟨⟨Z159,(R u29 Z1242 29),(R (R (R Z2217 u108 108) u111 111) u123 123),(R Z3200 u61 61)⟩,⟨Z400,(R u96 Z1540 96),Z2370,Z3579⟩,⟨(R u29 Z626 29),(R Z1875 u33 33),Z2678,Z3805⟩,⟨(R u18 Z972 18),Z2044,(R (R Z2906 u119 119) u128 128),Z3959⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1316 82),Z2240,(R u63 Z3270 63)⟩,⟨(R u65 Z443 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2448,Z3637⟩,⟨Z683,(R u34 Z1906 34),(R (R Z2721 u55 55) u61 61),Z3835⟩,⟨Z1023,Z2064,(R (R Z2960 u123 123) u125 125),Z4110⟩⟩,⟨⟨Z281,(R (R (R u27 Z1366 27) u31 31) u59 59),Z2320,Z3385⟩,⟨(R u27 Z522 27),Z1778,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3706⟩,⟨Z777,Z1955,Z2757,Z3874⟩,⟨(R u82 Z1107 82),Z2100,Z2997,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1198,(R Z2166 u108 108),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R (R Z351 u79 79) u87 87),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2356,Z3539⟩,⟨Z597,(R u98 Z1837 98),(R Z2644 u123 123),Z3765⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2020,Z2859,Z3929⟩⟩,⟨⟨Z184,Z1271,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3222⟩,⟨Z404,Z1546,Z2376,Z3589⟩,⟨(R Z640 u15 15),Z1882,Z2682,Z3810⟩,⟨(R u18 Z986 18),Z2051,(R Z2911 u128 128),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),Z2247,Z3319⟩,⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2458,Z3644⟩,⟨Z704,(R u34 Z1917 34),Z2732,Z3848⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2074,Z2965,Z4115⟩⟩,⟨⟨Z293,(R u27 Z1398 27),(R (R Z2326 u111 111) u125 125),Z3428⟩,⟨Z542,Z1782,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3722⟩,⟨Z795,(R Z1982 u55 55),Z2773,Z3880⟩,⟨(R u82 Z1115 82),Z2109,Z3004,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1223 96),Z2177,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z362,(R u29 Z1507 29),Z2361,Z3546⟩,⟨Z612,Z1852,Z2652,Z3786⟩,⟨(R u27 (R u23 Z934 23) 27),Z2028,(R Z2880 u55 55),Z3939⟩⟩,⟨⟨(R Z190 u66 66),Z1288,Z2228,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z421 1),(R u96 (R u95 Z1635 95) 96),(R u63 Z2385 63),Z3595⟩,⟨(R (R Z667 u79 79) u93 93),Z1892,Z2692,Z3823⟩,⟨(R u82 Z999 82),Z2055,(R (R Z2933 u59 59) u61 61),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),Z2285,Z3328⟩,⟨Z489,Z1754,Z2476,Z3668⟩,⟨Z715,(R u98 Z1937 98),(R (R Z2748 u119 119) u125 125),Z3859⟩,⟨(R (R (R Z1071 u81 81) u87 87) u93 93),Z2083,Z2977,Z4128⟩⟩,⟨⟨Z300,(R Z1420 u32 32),Z2331,Z3469⟩,⟨(R (R Z563 u79 79) u91 91),Z1792,Z2598,Z3735⟩,⟨Z816,Z1991,Z2781,Z3884⟩,⟨(R u23 Z1130 23),(R Z2116 u97 97),(R Z3013 u114 114),Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
